module

/- Source paper attribution (adapted work):
Authors: Michael Evans.
Title: The Concept of Statistical Evidence: Historical Roots and Current Developments.
Source: https://arxiv.org/abs/2406.05843v1 (arXiv:2406.05843v1, source dated 2024-06-09).
Copyright © 2024 Michael Evans.
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
  legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
Disclaimer: provided as-is without warranties (CC BY 4.0 Section 5).
Adaptation: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: no endorsement by the original author or arXiv is implied. -/

public import Papers.arxiv_2406_05843.BirnbaumPrinciples

/-!
# Stable Ancillaries, Maximal Stable Ancillary Conditioning, and Separation from `L`

Formalization of the stable-ancillary resolution of conditionality from Section 3.2
(lines 456–457 and 477–483, citing Evans & Frangakis 2023) of Michael Evans, *The Concept of
Statistical Evidence: Historical Roots and Current Developments* (`arXiv:2406.05843`, source dated
2024-06-09), in the discrete `PMF` setting.

## Main declarations

- **Stable ancillaries and maximal stable ancillary existence (arbitrary discrete models)**:
  `Papers.arxiv_2406_05843.IsStableAncillary`,
  `Papers.arxiv_2406_05843.isStableAncillary_iff_forall_pair_ancillary`,
  `Papers.arxiv_2406_05843.IsStableAncillary.prod`,
  `Papers.arxiv_2406_05843.maximalStableAncillarySetoid`,
  `Papers.arxiv_2406_05843.maximalStableAncillary`,
  `Papers.arxiv_2406_05843.isStableAncillary_maximalStableAncillary`,
  `Papers.arxiv_2406_05843.maximalStableAncillary_isMaximal`,
  `Papers.arxiv_2406_05843.exists_maximal_stable_ancillary`,
  `Papers.arxiv_2406_05843.not_exists_maximal_ancillary_basu`.
- **Stable conditionality principle (`RelCStable`) and separation from `RelL`**:
  `Papers.arxiv_2406_05843.maxStableCondBase`,
  `Papers.arxiv_2406_05843.RelCStableDir`,
  `Papers.arxiv_2406_05843.RelCStable`,
  `Papers.arxiv_2406_05843.relC_of_relCStable`,
  `Papers.arxiv_2406_05843.relL_of_relCStable`,
  `Papers.arxiv_2406_05843.isModelIso_maxStableCondBase_condBase`,
  `Papers.arxiv_2406_05843.isModelIso_condBase_of_maximal_stable`,
  `Papers.arxiv_2406_05843.isStableAncillary_maxStableCondBase_const`,
  `Papers.arxiv_2406_05843.eqvGen_relCStable_iff_isModelIso_maxStableCondBase`,
  `Papers.arxiv_2406_05843.not_eqvGen_relCStable_of_relL`.
- **Concrete 6-point separation witness**:
  `Papers.arxiv_2406_05843.stableExtModel`,
  `Papers.arxiv_2406_05843.stableExtMaxAnc`,
  `Papers.arxiv_2406_05843.stableExtNonStableAnc`,
  `Papers.arxiv_2406_05843.isStableAncillary_stableExtMaxAnc`,
  `Papers.arxiv_2406_05843.isMaximal_stableExtMaxAnc`,
  `Papers.arxiv_2406_05843.not_isStableAncillary_stableExtNonStableAnc`.

## Source correspondence

Corresponds to `Evansarticle.tex`, Section 3.2:
- Lines 456–457 (nonexistence of a unique maximal ancillary):
  `not_exists_maximal_ancillary_basu`.
- Lines 477–481 (stable ancillaries and existence of a maximal stable ancillary):
  `IsStableAncillary`, `isStableAncillary_def`, `isStableAncillary_iff_forall_pair_ancillary`,
  `IsStableAncillary.pair_ancillary`, `IsStableAncillary.prod`,
  `isStableAncillary_maximalStableAncillary`, `maximalStableAncillary_isMaximal`,
  `exists_maximal_stable_ancillary`.
- Lines 481–483 (stable conditionality principle and failure to entail `L`):
  `maxStableCondBase`, `RelCStableDir`, `RelCStable`,
  `isModelIso_maxStableCondBase_condBase`, `isModelIso_condBase_of_maximal_stable`,
  `isStableAncillary_maxStableCondBase_const`,
  `eqvGen_relCStable_iff_isModelIso_maxStableCondBase`, `not_eqvGen_relCStable_of_relL`.
- Concrete witness separating maximal stable and non-stable ancillaries:
  `stableExtModel`, `isStableAncillary_stableExtMaxAnc`, `isMaximal_stableExtMaxAnc`,
  `not_isStableAncillary_stableExtNonStableAnc`.
-/

@[expose] public section

open scoped BigOperators ENNReal
open MeasureTheory Filter Topology

namespace Papers.arxiv_2406_05843

universe u v w w'

/-! ### Private PMF and fiber summation helpers -/

private lemma stable_pmf_map_of_factor {α β γ : Type*} (p : PMF α) (g : α → β) (f : β → γ) :
    PMF.map (f ∘ g) p = PMF.map f (PMF.map g p) := (PMF.map_comp g p f).symm

private lemma stable_pmf_map_apply_eq_of_inj {α β : Type*} (p : PMF α) {f : α → β}
    (hf : Function.Injective f) (a : α) : PMF.map f p (f a) = p a := by
  classical
  rw [PMF.map_apply]
  refine (tsum_eq_single a fun x hx ↦ ?_).trans (by simp)
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (hx (hf h.symm))

private lemma stable_pmf_map_apply_tsum_subtype {α β : Type*} (p : PMF α) (f : α → β) (b : β) :
    PMF.map f p b = ∑' x : {a : α // f a = b}, p x.1 := by
  classical
  rw [PMF.map_apply]
  symm
  refine (tsum_subtype {a : α | f a = b} p).trans (tsum_congr fun a ↦ ?_)
  by_cases h : f a = b <;> simp [Set.indicator_apply, h, eq_comm]

private lemma stable_tsum_fiber_eq {α : Type u} {γ : Type w} (a : α → γ) (y₀ : γ)
    (f : {x : α // a x = y₀} → ℝ≥0∞) (g : α → ℝ≥0∞)
    (hfg : ∀ (x : α) (hx : a x = y₀), g x = f ⟨x, hx⟩)
    (hg0 : ∀ x : α, a x ≠ y₀ → g x = 0) :
    (∑' x : {x : α // a x = y₀}, f x) = ∑' x : α, g x := by
  classical
  have h1 : (∑' x : {x : α // a x = y₀}, f x) = ∑' x : {x : α // a x = y₀}, g x.1 :=
    tsum_congr fun x ↦ (hfg x.1 x.2).symm
  refine h1.trans ((tsum_subtype {x : α | a x = y₀} g).trans (tsum_congr fun x ↦ ?_))
  by_cases hx : a x = y₀ <;> simp [hx, hg0]

private lemma stable_pmf_map_bool_fin_sum {n : ℕ} (p : PMF (Fin n)) (f : Fin n → Bool)
    (b : Bool) : PMF.map f p b = ∑ i : Fin n, if b = f i then p i else 0 := by
  rw [PMF.map_apply, tsum_fintype]
  congr!

private lemma stable_ancillary_fin_bool {n : ℕ} (model : Bool → PMF (Fin n)) (f : Fin n → Bool)
    (h : ∀ b, (∑ i : Fin n, if b = f i then (model true i).toReal else 0) =
      ∑ i : Fin n, if b = f i then (model false i).toReal else 0) :
    IsAncillary model f := by
  rw [isAncillary_iff]
  intro θ₁ θ₂; apply PMF.ext; intro b
  rw [stable_pmf_map_bool_fin_sum, stable_pmf_map_bool_fin_sum]
  have hto : ∀ θ, (∑ i : Fin n, if b = f i then model θ i else 0).toReal =
      ∑ i : Fin n, if b = f i then (model θ i).toReal else 0 := fun θ ↦ by
    rw [ENNReal.toReal_sum (fun i _ ↦ by split_ifs <;> simp [(model θ).apply_ne_top i])]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  have heq : (∑ i : Fin n, if b = f i then model θ₁ i else 0).toReal =
      (∑ i : Fin n, if b = f i then model θ₂ i else 0).toReal := by
    rw [hto, hto]; cases θ₁ <;> cases θ₂ <;> [rfl; exact (h b).symm; exact h b; rfl]
  exact (ENNReal.toReal_eq_toReal_iff'
    (ENNReal.sum_ne_top.mpr fun i _ ↦ by split_ifs <;> simp [(model θ₁).apply_ne_top i])
    (ENNReal.sum_ne_top.mpr fun i _ ↦ by split_ifs <;> simp [(model θ₂).apply_ne_top i])).mp heq

/-! ### Stable ancillaries and existence of a maximal stable ancillary -/

section StableAncillaryTheory

variable {Θ : Type v}

/-- An ancillary statistic `a : α → γ` is stable for `model : Θ → PMF α` if conditioning on `a`
retains the ancillarity of every other ancillary `b`, and conditioning on any other ancillary `b`
retains the ancillarity of `a`. -/
def IsStableAncillary {α : Type u} {γ : Type w} (model : Θ → PMF α) (a : α → γ) : Prop :=
  IsAncillary model a ∧
    ∀ {δ : Type u} (b : α → δ), IsAncillary model b →
      ∀ x₀ : α, (∃ θ, model θ x₀ ≠ 0) →
        IsAncillary (condFiberModel model a x₀) (fun x ↦ b x.1) ∧
        IsAncillary (condFiberModel model b x₀) (fun x ↦ a x.1)

/-- Unfolding formula for `Papers.arxiv_2406_05843.IsStableAncillary`. -/
lemma isStableAncillary_def {α : Type u} {γ : Type w} (model : Θ → PMF α) (a : α → γ) :
    IsStableAncillary model a =
      (IsAncillary model a ∧
        ∀ {δ : Type u} (b : α → δ), IsAncillary model b →
          ∀ x₀ : α, (∃ θ, model θ x₀ ≠ 0) →
            IsAncillary (condFiberModel model a x₀) (fun x ↦ b x.1) ∧
            IsAncillary (condFiberModel model b x₀) (fun x ↦ a x.1)) := rfl

/-- Every stable ancillary is ancillary. -/
lemma IsStableAncillary.isAncillary {α : Type u} {γ : Type w} {model : Θ → PMF α}
    {a : α → γ} (ha : IsStableAncillary model a) : IsAncillary model a := ha.1

private lemma pmf_map_condFiber_pair {α : Type u} {γ : Type w} {δ : Type w'}
    {model : Θ → PMF α} {a : α → γ} (ha : IsAncillary model a)
    (b : α → δ) {x₀ : α} {θ₀ : Θ} (hθ₀ : model θ₀ x₀ ≠ 0) (θ : Θ) (w : δ) :
    PMF.map (fun x : {x : α // a x = a x₀} ↦ b x.1) (condFiberModel model a x₀ θ) w =
      PMF.map (fun x ↦ (a x, b x)) (model θ) (a x₀, w) * (PMF.map a (model θ₀) (a x₀))⁻¹ := by
  classical
  rw [PMF.map_apply, PMF.map_apply]
  have hsub : (∑' x : {x : α // a x = a x₀},
      if w = b x.1 then condFiberModel model a x₀ θ x else 0) =
      ∑' x : α, ({y : α | a y = a x₀} : Set α).indicator
        (fun y ↦ if w = b y then model θ y * (PMF.map a (model θ₀) (a x₀))⁻¹ else 0) x := by
    refine (tsum_congr fun x ↦ ?_).trans (tsum_subtype {y : α | a y = a x₀}
      (fun y ↦ if w = b y then model θ y * (PMF.map a (model θ₀) (a x₀))⁻¹ else 0))
    rw [condFiberModel_apply_of_ancillary ha hθ₀ θ x]
  rw [hsub, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun x ↦ ?_
  by_cases hax : a x = a x₀ <;> by_cases hwb : w = b x <;>
    simp [Set.indicator_apply, hax, hwb, Prod.ext_iff, eq_comm]

/-- Characterization of stable ancillaries: `a` is stable ancillary if and only if `a` is
ancillary and `(a, b)` is jointly ancillary for every ancillary `b`. -/
theorem isStableAncillary_iff_forall_pair_ancillary {α : Type u} {γ : Type w}
    {model : Θ → PMF α} {a : α → γ} :
    IsStableAncillary model a ↔
      IsAncillary model a ∧
        ∀ {δ : Type u} (b : α → δ), IsAncillary model b →
          IsAncillary model (fun x ↦ (a x, b x)) := by
  classical
  simp only [IsStableAncillary, isAncillary_iff]
  constructor
  · rintro ⟨ha, hstab⟩; refine ⟨ha, fun {δ} b hb θ₁ θ₂ ↦ ?_⟩
    apply PMF.ext; rintro ⟨v, w⟩
    by_cases h0 : PMF.map (fun x ↦ (a x, b x)) (model θ₁) (v, w) = 0 ∧
        PMF.map (fun x ↦ (a x, b x)) (model θ₂) (v, w) = 0
    · rw [h0.1, h0.2]
    · have hex : ∃ θ₀ x₀, model θ₀ x₀ ≠ 0 ∧ a x₀ = v ∧ b x₀ = w := by
        rw [not_and_or] at h0
        rcases h0 with h1 | h2
        · change PMF.map (fun x ↦ (a x, b x)) (model θ₁) (v, w) ≠ 0 at h1
          rw [← PMF.mem_support_iff, PMF.mem_support_map_iff] at h1
          rcases h1 with ⟨x₀, hx₀, hp⟩
          exact ⟨θ₁, x₀, ((model θ₁).mem_support_iff x₀).mp hx₀, congr_arg Prod.fst hp,
            congr_arg Prod.snd hp⟩
        · change PMF.map (fun x ↦ (a x, b x)) (model θ₂) (v, w) ≠ 0 at h2
          rw [← PMF.mem_support_iff, PMF.mem_support_map_iff] at h2
          rcases h2 with ⟨x₀, hx₀, hp⟩
          exact ⟨θ₂, x₀, ((model θ₂).mem_support_iff x₀).mp hx₀, congr_arg Prod.fst hp,
            congr_arg Prod.snd hp⟩
      rcases hex with ⟨θ₀, x₀, hθ₀, rfl, _⟩
      have heq := congr_arg (fun r : PMF δ ↦ r w) ((hstab b hb x₀ ⟨θ₀, hθ₀⟩).1 θ₁ θ₂)
      rw [pmf_map_condFiber_pair ha b hθ₀ θ₁ w, pmf_map_condFiber_pair ha b hθ₀ θ₂ w] at heq
      set p₀ := PMF.map a (model θ₀) (a x₀)
      have hp₀_ne : p₀ ≠ 0 := (PMF.mem_support_iff _ _).mp
        ((PMF.mem_support_map_iff _ _ _).mpr ⟨x₀, ((model θ₀).mem_support_iff x₀).mpr hθ₀, rfl⟩)
      have hmul := congr_arg (fun r : ℝ≥0∞ ↦ r * p₀) heq
      rw [mul_assoc, ENNReal.inv_mul_cancel hp₀_ne ((PMF.map a (model θ₀)).apply_ne_top _),
        mul_one, mul_assoc, ENNReal.inv_mul_cancel hp₀_ne ((PMF.map a (model θ₀)).apply_ne_top _),
        mul_one] at hmul
      exact hmul
  · rintro ⟨ha, hpair⟩
    refine ⟨ha, fun b hb x₀ ⟨θ₀, hθ₀⟩ ↦ ⟨fun θ₁ θ₂ ↦ ?_, fun θ₁ θ₂ ↦ ?_⟩⟩
    · apply PMF.ext; intro w
      rw [pmf_map_condFiber_pair ha b hθ₀ θ₁ w, pmf_map_condFiber_pair ha b hθ₀ θ₂ w,
        hpair b hb θ₁ θ₂]
    · apply PMF.ext; intro v
      have hpair' : ∀ θ₁ θ₂, PMF.map (fun x ↦ (b x, a x)) (model θ₁) =
          PMF.map (fun x ↦ (b x, a x)) (model θ₂) := fun θ₁ θ₂ ↦ by
        change PMF.map (Prod.swap ∘ fun x ↦ (a x, b x)) (model θ₁) =
          PMF.map (Prod.swap ∘ fun x ↦ (a x, b x)) (model θ₂)
        rw [stable_pmf_map_of_factor, stable_pmf_map_of_factor, hpair b hb θ₁ θ₂]
      rw [pmf_map_condFiber_pair hb a hθ₀ θ₁ v, pmf_map_condFiber_pair hb a hθ₀ θ₂ v,
        hpair' θ₁ θ₂]

/-- Universe-general pairing property: if `a` is stable ancillary, then `(a, b)` is jointly
ancillary for any ancillary `b : α → δ` regardless of the universe of `δ`. -/
lemma IsStableAncillary.pair_ancillary {α : Type u} {γ : Type w} {δ : Type w'}
    {model : Θ → PMF α} {a : α → γ} (ha : IsStableAncillary model a)
    {b : α → δ} (hb : IsAncillary model b) :
    IsAncillary model (fun x ↦ (a x, b x)) := by
  classical
  let q : α → Quotient (Setoid.ker b) := Quotient.mk (Setoid.ker b)
  have hq : IsAncillary model q := by
    rw [isAncillary_iff] at hb ⊢
    intro θ₁ θ₂; apply PMF.ext; intro z
    induction z using Quotient.inductionOn with
    | h x₀ =>
      have hfib : ∀ θ, PMF.map q (model θ) (q x₀) = PMF.map b (model θ) (b x₀) := fun θ ↦ by
        rw [PMF.map_apply, PMF.map_apply]; exact tsum_congr fun x ↦ by simp [q, Quotient.eq]
      rw [hfib θ₁, hfib θ₂, hb θ₁ θ₂]
  have hpair_q := (isStableAncillary_iff_forall_pair_ancillary.mp ha).2 q hq
  rw [isAncillary_iff] at hpair_q ⊢
  let f : γ × Quotient (Setoid.ker b) → γ × δ := fun ⟨v, z⟩ ↦
    (v, Quotient.lift b (fun _ _ h ↦ h) z)
  intro θ₁ θ₂
  change PMF.map (f ∘ fun x ↦ (a x, q x)) (model θ₁) =
    PMF.map (f ∘ fun x ↦ (a x, q x)) (model θ₂)
  rw [stable_pmf_map_of_factor, stable_pmf_map_of_factor, hpair_q θ₁ θ₂]

/-- Constant statistics are stable ancillary. -/
lemma isStableAncillary_const {α : Type u} {γ : Type w} (model : Θ → PMF α) (c : γ) :
    IsStableAncillary model (fun _ : α ↦ c) := by
  rw [isStableAncillary_iff_forall_pair_ancillary]
  refine ⟨isAncillary_const model c, fun {δ} b hb ↦ ?_⟩
  rw [isAncillary_iff] at hb ⊢
  intro θ₁ θ₂
  change PMF.map ((fun w ↦ (c, w)) ∘ b) (model θ₁) = PMF.map ((fun w ↦ (c, w)) ∘ b) (model θ₂)
  rw [stable_pmf_map_of_factor, stable_pmf_map_of_factor, hb θ₁ θ₂]

/-- Stable ancillaries are closed under pairing `(a₁, a₂)`. -/
theorem IsStableAncillary.prod {α : Type u} {γ₁ : Type w} {γ₂ : Type w'}
    {model : Θ → PMF α} {a₁ : α → γ₁} {a₂ : α → γ₂}
    (ha₁ : IsStableAncillary model a₁) (ha₂ : IsStableAncillary model a₂) :
    IsStableAncillary model (fun x ↦ (a₁ x, a₂ x)) := by
  rw [isStableAncillary_iff_forall_pair_ancillary]
  refine ⟨ha₁.pair_ancillary ha₂.isAncillary, fun {δ} b hb ↦ ?_⟩
  let swapAssoc : γ₁ × (γ₂ × δ) → (γ₁ × γ₂) × δ := fun ⟨v₁, v₂, w⟩ ↦ ((v₁, v₂), w)
  rw [isAncillary_iff]
  intro θ₁ θ₂
  change PMF.map (swapAssoc ∘ fun x ↦ (a₁ x, (a₂ x, b x))) (model θ₁) =
    PMF.map (swapAssoc ∘ fun x ↦ (a₁ x, (a₂ x, b x))) (model θ₂)
  rw [stable_pmf_map_of_factor, stable_pmf_map_of_factor,
    ha₁.pair_ancillary (ha₂.pair_ancillary hb) θ₁ θ₂]

private lemma isStableAncillary_of_fibers_eq {α : Type u} {γ₁ : Type w} {γ₂ : Type w'}
    {model : Θ → PMF α} {a : α → γ₁} {b : α → γ₂}
    (hfib : ∀ x y, a x = a y ↔ b x = b y) (ha : IsStableAncillary model a) :
    IsStableAncillary model b := by
  classical
  have hanc_b : IsAncillary model b := by
    rw [isAncillary_iff]; intro θ₁ θ₂; apply PMF.ext; intro w
    by_cases hw : ∃ x, b x = w
    · rcases hw with ⟨x, rfl⟩
      have hmap : ∀ θ, PMF.map b (model θ) (b x) = PMF.map a (model θ) (a x) := fun θ ↦ by
        rw [PMF.map_apply, PMF.map_apply]; exact tsum_congr fun y ↦ by simp [(hfib x y).symm]
      rw [hmap θ₁, hmap θ₂, ha.isAncillary θ₁ θ₂]
    · push Not at hw
      have hzero : ∀ θ, PMF.map b (model θ) w = 0 := fun θ ↦ by
        rw [PMF.map_apply]; simp [Ne.symm (hw _)]
      rw [hzero θ₁, hzero θ₂]
  rw [isStableAncillary_iff_forall_pair_ancillary]
  refine ⟨hanc_b, fun {δ} c hc ↦ ?_⟩
  rw [isAncillary_iff]; intro θ₁ θ₂; apply PMF.ext; rintro ⟨w, z⟩
  by_cases hw : ∃ x, b x = w
  · rcases hw with ⟨x, rfl⟩
    have hmap : ∀ θ, PMF.map (fun y ↦ (b y, c y)) (model θ) (b x, z) =
        PMF.map (fun y ↦ (a y, c y)) (model θ) (a x, z) := fun θ ↦ by
      rw [PMF.map_apply, PMF.map_apply]
      exact tsum_congr fun y ↦ by simp [Prod.ext_iff, (hfib x y).symm]
    rw [hmap θ₁, hmap θ₂, (isStableAncillary_iff_forall_pair_ancillary.mp ha).2 c hc θ₁ θ₂]
  · push Not at hw
    have hzero : ∀ θ, PMF.map (fun y ↦ (b y, c y)) (model θ) (w, z) = 0 := fun θ ↦ by
      rw [PMF.map_apply]; refine tsum_eq_zero_iff.mpr fun y ↦ ?_
      split_ifs with h
      · exact False.elim (hw y (congr_arg Prod.fst h).symm)
      · rfl
    rw [hzero θ₁, hzero θ₂]

/-- The finest `Setoid` partition induced by all stable ancillaries of `model`. -/
def maximalStableAncillarySetoid {α : Type u} (model : Θ → PMF α) : Setoid α :=
  sInf {s : Setoid α | IsStableAncillary model (Quotient.mk s)}

/-- Canonical maximal stable ancillary statistic `Quotient.mk (maximalStableAncillarySetoid model)`
for any discrete statistical model `model : Θ → PMF α`. -/
def maximalStableAncillary {α : Type u} (model : Θ → PMF α) :
    α → Quotient (maximalStableAncillarySetoid model) :=
  Quotient.mk (maximalStableAncillarySetoid model)

/-- Unfolding formula for `Papers.arxiv_2406_05843.maximalStableAncillary`. -/
lemma maximalStableAncillary_def {α : Type u} (model : Θ → PMF α) :
    maximalStableAncillary model = Quotient.mk (maximalStableAncillarySetoid model) := rfl

/-- `maximalStableAncillary model` is a stable ancillary for `model` on any discrete `PMF` model
without finiteness assumptions on `α`. -/
theorem isStableAncillary_maximalStableAncillary {α : Type u} (model : Θ → PMF α) :
    IsStableAncillary model (maximalStableAncillary model) := by
  classical
  let S : Set (Setoid α) := {s : Setoid α | IsStableAncillary model (Quotient.mk s)}
  let s₀ : Setoid α := maximalStableAncillarySetoid model
  have hS_top : (⊤ : Setoid α) ∈ S :=
    isStableAncillary_of_fibers_eq (fun x y ↦ by simp [Quotient.eq])
      (isStableAncillary_const model ())
  have hS_inf : ∀ s₁ s₂, s₁ ∈ S → s₂ ∈ S → s₁ ⊓ s₂ ∈ S := fun s₁ s₂ hs₁ hs₂ ↦
    isStableAncillary_of_fibers_eq (fun x y ↦ by simp only [Prod.ext_iff, Quotient.eq]; rfl)
      (hs₁.prod hs₂)
  let mα : MeasurableSpace α := ⊤
  have hms : @MeasurableSingletonClass α mα := ⟨fun _ ↦ trivial⟩
  have hpair_eq : ∀ {δ : Type u} (b : α → δ), IsAncillary model b →
      ∀ θ₁ θ₂, PMF.map (fun x ↦ (Quotient.mk s₀ x, b x)) (model θ₁) =
        PMF.map (fun x ↦ (Quotient.mk s₀ x, b x)) (model θ₂) := by
    intro δ b hb θ₁ θ₂
    apply PMF.ext; rintro ⟨z, w⟩
    obtain ⟨x₀, rfl⟩ := Quotient.exists_rep z
    let D : Set α := (model θ₁).support ∪ (model θ₂).support
    have hD_cnt : D.Countable := (model θ₁).support_countable.union (model θ₂).support_countable
    let M : Set α := {y ∈ D | ¬ s₀ x₀ y}
    have hM_cnt : M.Countable := hD_cnt.mono (fun _ hy ↦ hy.1)
    have hs₀_iff : ∀ x y, s₀ x y ↔ ∀ s ∈ S, s x y := fun x y ↦ by
      change (sInf S).r x y ↔ _
      simp [Setoid.sInf_def]
    have hstep_seq : ∃ T : ℕ → Setoid α, Antitone T ∧ (∀ n, T n ∈ S) ∧
        (∀ y ∈ D, (∀ n, T n x₀ y) ↔ s₀ x₀ y) := by
      by_cases hM : M.Nonempty
      · obtain ⟨e, he⟩ := hM_cnt.exists_surjective hM
        have hex_s : ∀ n : ℕ, ∃ s ∈ S, ¬ s x₀ (e n).1 := fun n ↦ by
          have hn : ¬ s₀ x₀ (e n).1 := (e n).2.2
          rw [hs₀_iff] at hn; push Not at hn; exact hn
        let f : ℕ → Setoid α := fun n ↦ (hex_s n).choose
        let T : ℕ → Setoid α := Nat.rec (⊤ : Setoid α) fun n cur ↦ cur ⊓ f n
        have hT_mem : ∀ n, T n ∈ S := fun n ↦ by
          induction n with
          | zero => exact hS_top
          | succ n ih => exact hS_inf _ _ ih (hex_s n).choose_spec.1
        refine ⟨T, antitone_nat_of_succ_le fun _ ↦ inf_le_left, hT_mem,
          fun y hyD ↦ ⟨fun hyT ↦ ?_, fun hys n ↦ ((hs₀_iff x₀ y).mp hys) (T n) (hT_mem n)⟩⟩
        by_contra hy_not
        obtain ⟨n, hn⟩ := he ⟨y, hyD, hy_not⟩
        have hfn : (hex_s n).choose x₀ y := (inf_le_right : T (n + 1) ≤ f n) (hyT (n + 1))
        have hsub : (e n).1 = y := congrArg Subtype.val hn
        rw [← hsub] at hfn
        exact (hex_s n).choose_spec.2 hfn
      · rw [Set.not_nonempty_iff_eq_empty] at hM
        refine ⟨fun _ ↦ ⊤, antitone_const, fun _ ↦ hS_top,
          fun y hyD ↦ ⟨fun _ ↦ ?_, fun _ _ ↦ trivial⟩⟩
        by_contra hy_not; exact (Set.eq_empty_iff_forall_notMem.mp hM y) ⟨hyD, hy_not⟩
    rcases hstep_seq with ⟨T, hT_anti, hT_mem, hT_iff⟩
    let μ₁ : Measure α := @PMF.toMeasure α mα (model θ₁)
    let μ₂ : Measure α := @PMF.toMeasure α mα (model θ₂)
    have hμ_eq_map : ∀ (θ : Θ) (s : Setoid α),
        @PMF.toMeasure α mα (model θ) {y : α | s x₀ y ∧ b y = w} =
          PMF.map (fun y ↦ (Quotient.mk s y, b y)) (model θ) (Quotient.mk s x₀, w) := by
      intro θ s
      rw [@PMF.toMeasure_apply_eq_tsum α mα (model θ) hms, PMF.map_apply]
      refine tsum_congr fun y ↦ ?_
      by_cases hy : s x₀ y ∧ b y = w
      · have heq : (Quotient.mk s x₀, w) = (Quotient.mk s y, b y) := by
          rw [Prod.ext_iff, Quotient.eq]; exact ⟨hy.1, hy.2.symm⟩
        simp [hy, heq]
      · have hne : (Quotient.mk s x₀, w) ≠ (Quotient.mk s y, b y) := by
          intro h; rw [Prod.ext_iff, Quotient.eq] at h; exact hy ⟨h.1, h.2.symm⟩
        simp [hy, hne]
    have hμ_D : ∀ (θ : Θ) (hθ : θ = θ₁ ∨ θ = θ₂) (A : Set α),
        @PMF.toMeasure α mα (model θ) (D ∩ A) = @PMF.toMeasure α mα (model θ) A := by
      intro θ hθ A
      rw [@PMF.toMeasure_apply_eq_tsum α mα (model θ) hms,
        @PMF.toMeasure_apply_eq_tsum α mα (model θ) hms]
      refine tsum_congr fun y ↦ ?_
      by_cases hy : y ∈ D
      · by_cases hA : y ∈ A <;> simp [hy, hA]
      · have hy0 : model θ y = 0 := by
          by_contra hne
          have hsupp : y ∈ (model θ).support := ((model θ).mem_support_iff y).mpr hne
          exact hθ.elim (fun h ↦ hy (Set.mem_union_left _ (h ▸ hsupp)))
            (fun h ↦ hy (Set.mem_union_right _ (h ▸ hsupp)))
        by_cases hA : y ∈ A <;> simp [hy, hA, hy0]
    let A : ℕ → Set α := fun n ↦ D ∩ {y : α | T n x₀ y ∧ b y = w}
    let Ainf : Set α := D ∩ {y : α | s₀ x₀ y ∧ b y = w}
    have hA_eq : Ainf = ⋂ n : ℕ, A n := by
      ext y; simp only [Ainf, A, Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨hyD, hys, hyb⟩ n ↦ ⟨hyD, (hT_iff y hyD).mpr hys n, hyb⟩,
        fun h ↦ ⟨(h 0).1, (hT_iff y (h 0).1).mp fun n ↦ (h n).2.1, (h 0).2.2⟩⟩
    have hA_anti : Antitone A := fun m n hmn y ⟨hyD, hym, hyb⟩ ↦ ⟨hyD, hT_anti hmn hym, hyb⟩
    have hμ_ne_top : ∀ (θ : Θ) (E : Set α), @PMF.toMeasure α mα (model θ) E ≠ ⊤ := fun θ E ↦ by
      rw [@PMF.toMeasure_apply_eq_tsum α mα (model θ) hms]
      refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      rw [← (model θ).tsum_coe, ← tsum_subtype E (model θ)]
      exact tsum_comp_le_tsum_of_injective Subtype.val_injective (model θ)
    have hμ₁_tend : Tendsto (fun n ↦ μ₁ (A n)) atTop (𝓝 (μ₁ Ainf)) := by
      rw [hA_eq]
      exact @MeasureTheory.tendsto_measure_iInter_atTop α ℕ mα μ₁ A _ _
        (fun _ ↦ (@MeasurableSet.of_discrete α mα _ _).nullMeasurableSet)
        hA_anti ⟨0, hμ_ne_top θ₁ _⟩
    have hμ₂_tend : Tendsto (fun n ↦ μ₂ (A n)) atTop (𝓝 (μ₂ Ainf)) := by
      rw [hA_eq]
      exact @MeasureTheory.tendsto_measure_iInter_atTop α ℕ mα μ₂ A _ _
        (fun _ ↦ (@MeasurableSet.of_discrete α mα _ _).nullMeasurableSet)
        hA_anti ⟨0, hμ_ne_top θ₂ _⟩
    have hAn_eq : ∀ n, μ₁ (A n) = μ₂ (A n) := fun n ↦ by
      dsimp only [μ₁, μ₂, A]
      rw [hμ_D θ₁ (Or.inl rfl), hμ_D θ₂ (Or.inr rfl), hμ_eq_map θ₁ (T n), hμ_eq_map θ₂ (T n)]
      have hTn_pair := (isStableAncillary_iff_forall_pair_ancillary.mp (hT_mem n)).2 b hb
      rw [isAncillary_iff] at hTn_pair
      rw [hTn_pair θ₁ θ₂]
    have hAinf_eq : μ₁ Ainf = μ₂ Ainf :=
      tendsto_nhds_unique (hμ₁_tend.congr fun n ↦ hAn_eq n) hμ₂_tend
    dsimp only [μ₁, μ₂, Ainf] at hAinf_eq
    rw [hμ_D θ₁ (Or.inl rfl), hμ_D θ₂ (Or.inr rfl), hμ_eq_map θ₁ s₀, hμ_eq_map θ₂ s₀] at hAinf_eq
    exact hAinf_eq
  rw [isStableAncillary_iff_forall_pair_ancillary]
  refine ⟨?_, fun {δ} b hb ↦ ?_⟩
  · rw [isAncillary_iff]; intro θ₁ θ₂
    let u₀ : ULift.{u} Unit := ULift.up ()
    have hconst := hpair_eq (fun _ : α ↦ u₀) (isAncillary_const model u₀) θ₁ θ₂
    change PMF.map (Prod.fst ∘ fun x ↦ (Quotient.mk s₀ x, u₀)) (model θ₁) =
      PMF.map (Prod.fst ∘ fun x ↦ (Quotient.mk s₀ x, u₀)) (model θ₂)
    rw [stable_pmf_map_of_factor, stable_pmf_map_of_factor, hconst]
  · rw [isAncillary_iff]; exact hpair_eq b hb

/-- Every stable ancillary `a : α → δ` (in any universe `w'`) factors through
`maximalStableAncillary model`. -/
theorem maximalStableAncillary_isMaximal {α : Type u} {δ : Type w'} (model : Θ → PMF α)
    {a : α → δ} (ha : IsStableAncillary model a) :
    ∃ f : Quotient (maximalStableAncillarySetoid model) → δ,
      ∀ x, a x = f (maximalStableAncillary model x) := by
  have ha_ker : Setoid.ker a ∈ {s : Setoid α | IsStableAncillary model (Quotient.mk s)} :=
    isStableAncillary_of_fibers_eq (fun x y ↦ by simp [Quotient.eq]) ha
  have hle : maximalStableAncillarySetoid model ≤ Setoid.ker a := sInf_le ha_ker
  exact ⟨Quotient.lift a fun x y hxy ↦ hle hxy, fun _ ↦ rfl⟩

/-- **Evans & Frangakis (2023)**: Every discrete statistical model `model : Θ → PMF α` admits a
maximal stable ancillary statistic `m` (every stable ancillary is a function of `m`). -/
theorem exists_maximal_stable_ancillary {α : Type u} (model : Θ → PMF α) :
    ∃ (γ : Type u) (m : α → γ), IsStableAncillary model m ∧
      ∀ {δ : Type u} (a : α → δ), IsStableAncillary model a →
        ∃ f : γ → δ, ∀ x, a x = f (m x) :=
  ⟨Quotient (maximalStableAncillarySetoid model), maximalStableAncillary model,
    isStableAncillary_maximalStableAncillary model,
    fun {_} _ ha ↦ maximalStableAncillary_isMaximal model ha⟩

end StableAncillaryTheory

/-! ### Stable conditionality principle (`RelCStable`) and separation from `RelL` -/

section StableConditionality

variable {Θ : Type v}

/-- Canonical reduced discrete inference base obtained by conditioning `I` on its maximal stable
ancillary `maximalStableAncillary I.model`. -/
noncomputable def maxStableCondBase (I : DiscreteInferenceBase.{u, v} Θ) :
    DiscreteInferenceBase.{u, v} Θ :=
  condBase I (maximalStableAncillary I.model)

/-- Unfolding formula for `Papers.arxiv_2406_05843.maxStableCondBase`. -/
lemma maxStableCondBase_def (I : DiscreteInferenceBase.{u, v} Θ) :
    maxStableCondBase I = condBase I (maximalStableAncillary I.model) := rfl

/-- Directed stable conditionality relation: `I₂` is obtained from `I₁` by conditioning on a
stable ancillary statistic `a : I₁.Sample → γ`. -/
def RelCStableDir (I₁ I₂ : DiscreteInferenceBase.{u, v} Θ) : Prop :=
  ∃ (γ : Type u) (a : I₁.Sample → γ), IsStableAncillary I₁.model a ∧ IsModelIso (condBase I₁ a) I₂

/-- Unfolding formula for `Papers.arxiv_2406_05843.RelCStableDir`. -/
lemma relCStableDir_def (I₁ I₂ : DiscreteInferenceBase.{u, v} Θ) :
    RelCStableDir I₁ I₂ =
      (∃ (γ : Type u) (a : I₁.Sample → γ),
        IsStableAncillary I₁.model a ∧ IsModelIso (condBase I₁ a) I₂) := rfl

/-- Stable conditionality relation: symmetric closure of conditioning on a stable ancillary. -/
def RelCStable (I₁ I₂ : DiscreteInferenceBase.{u, v} Θ) : Prop :=
  RelCStableDir I₁ I₂ ∨ RelCStableDir I₂ I₁

/-- Unfolding formula for `Papers.arxiv_2406_05843.RelCStable`. -/
lemma relCStable_def (I₁ I₂ : DiscreteInferenceBase.{u, v} Θ) :
    RelCStable I₁ I₂ = (RelCStableDir I₁ I₂ ∨ RelCStableDir I₂ I₁) := rfl

/-- Reflexivity of `RelCStable`. -/
lemma relCStable_self (I : DiscreteInferenceBase.{u, v} Θ) : RelCStable I I := by
  let u₀ : I.Sample → ULift.{u} Unit := fun _ ↦ ULift.up ()
  refine Or.inl ⟨ULift.{u} Unit, u₀, isStableAncillary_const I.model _, ?_⟩
  let e : (condBase I u₀).Sample ≃ I.Sample :=
    { toFun := fun x ↦ x.1, invFun := fun x ↦ ⟨x, rfl⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [isModelIso_iff]
  refine ⟨e, fun θ ↦ PMF.ext fun x ↦ ?_, rfl⟩
  rw [← e.apply_symm_apply x, stable_pmf_map_apply_eq_of_inj _ e.injective]
  obtain ⟨θ₀, hθ₀⟩ := I.obs_pos
  change condFiberModel I.model u₀ I.obs θ ⟨x, rfl⟩ = I.model θ x
  rw [condFiberModel_apply_of_ancillary (isAncillary_const I.model _) hθ₀ θ ⟨x, rfl⟩]
  have h1 : PMF.map u₀ (I.model θ₀) (u₀ I.obs) = 1 := by
    change PMF.map (Function.const I.Sample (ULift.up.{u} ())) (I.model θ₀) (ULift.up ()) = 1
    rw [PMF.map_const, PMF.pure_apply_self]
  rw [h1, inv_one, mul_one]

/-- Symmetry of `RelCStable`. -/
lemma RelCStable.symm {I₁ I₂ : DiscreteInferenceBase.{u, v} Θ} (h : RelCStable I₁ I₂) :
    RelCStable I₂ I₁ := Or.symm h

private lemma relCDir_of_relCStableDir {I₁ I₂ : DiscreteInferenceBase.{u, v} Θ}
    (h : RelCStableDir I₁ I₂) : RelCDir I₁ I₂ := by
  rcases h with ⟨γ, a, ha, hiso⟩
  rw [relCDir_def]; exact ⟨γ, a, ha.isAncillary, hiso⟩

/-- Stable conditionality `RelCStable` implies the general conditionality relation `RelC`. -/
theorem relC_of_relCStable {I₁ I₂ : DiscreteInferenceBase.{u, v} Θ} (h : RelCStable I₁ I₂) :
    RelC I₁ I₂ := by
  rw [relC_def]
  exact h.elim (fun h₁ ↦ Or.inl (relCDir_of_relCStableDir h₁))
    (fun h₂ ↦ Or.inr (relCDir_of_relCStableDir h₂))

/-- Stable conditionality `RelCStable` implies the likelihood principle `RelL`. -/
theorem relL_of_relCStable {I₁ I₂ : DiscreteInferenceBase.{u, v} Θ} (h : RelCStable I₁ I₂) :
    RelL I₁ I₂ :=
  relL_of_relC (relC_of_relCStable h)

/-- The equivalence closure of `RelCStable` implies the likelihood principle `RelL`. -/
theorem relL_of_eqvGen_relCStable {I₁ I₂ : DiscreteInferenceBase.{u, v} Θ}
    (h : Relation.EqvGen RelCStable I₁ I₂) : RelL I₁ I₂ := by
  induction h with
  | rel _ _ hC => exact relL_of_relCStable hC
  | refl A => exact equivalence_relL.refl A
  | symm _ _ _ ih => exact equivalence_relL.symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact equivalence_relL.trans ih₁ ih₂

private lemma condBase_apply_mul_eq {I : DiscreteInferenceBase.{u, v} Θ} {γ : Type w}
    {a : I.Sample → γ} (ha : IsAncillary I.model a) :
    ∃ p₀ : ℝ≥0∞, p₀ ≠ 0 ∧ p₀ ≠ ⊤ ∧
      ∀ (θ : Θ) (x : {y : I.Sample // a y = a I.obs}),
        I.model θ x.1 = p₀ * condFiberModel I.model a I.obs θ x := by
  obtain ⟨θ₀, hθ₀⟩ := I.obs_pos
  set p₀ : ℝ≥0∞ := PMF.map a (I.model θ₀) (a I.obs)
  have hp₀_ne : p₀ ≠ 0 := (PMF.mem_support_iff _ _).mp
    ((PMF.mem_support_map_iff _ _ _).mpr ⟨I.obs, ((I.model θ₀).mem_support_iff _).mpr hθ₀, rfl⟩)
  have hp₀_top : p₀ ≠ ⊤ := (PMF.map a (I.model θ₀)).apply_ne_top _
  refine ⟨p₀, hp₀_ne, hp₀_top, fun θ x ↦ ?_⟩
  rw [condFiberModel_apply_of_ancillary ha hθ₀ θ x, mul_comm, mul_assoc,
    ENNReal.inv_mul_cancel hp₀_ne hp₀_top, mul_one]

private lemma tsum_condBase_map_eq {I : DiscreteInferenceBase.{u, v} Θ} {γ : Type w}
    (a : I.Sample → γ) {δ₁ δ₂ : Type*} (f : {x : I.Sample // a x = a I.obs} → δ₁)
    (g : I.Sample → δ₂) (y₁ : δ₁) (y₂ : δ₂) (p₀ : ℝ≥0∞) (θ : Θ)
    (h1 : ∀ (x : I.Sample) (hx : a x = a I.obs), f ⟨x, hx⟩ = y₁ ↔ g x = y₂)
    (h2 : ∀ x : I.Sample, a x ≠ a I.obs → g x ≠ y₂)
    (hcond : ∀ x : {y : I.Sample // a y = a I.obs},
      I.model θ x.1 = p₀ * condFiberModel I.model a I.obs θ x) :
    PMF.map g (I.model θ) y₂ = p₀ * PMF.map f (condFiberModel I.model a I.obs θ) y₁ := by
  classical
  rw [PMF.map_apply, PMF.map_apply, ← ENNReal.tsum_mul_left]
  symm
  refine stable_tsum_fiber_eq a (a I.obs)
    (fun x ↦ p₀ * if y₁ = f x then condFiberModel I.model a I.obs θ x else 0)
    (fun x ↦ if y₂ = g x then I.model θ x else 0)
    (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · by_cases h : y₁ = f ⟨x, hx⟩
    · have hg : y₂ = g x := ((h1 x hx).mp h.symm).symm
      simp only [hg, ↓reduceIte, h, hcond ⟨x, hx⟩]
    · have hg : y₂ ≠ g x := fun eq ↦ h ((h1 x hx).mpr eq.symm).symm
      simp only [hg, ↓reduceIte, h, mul_zero]
  · have hg : y₂ ≠ g x := fun eq ↦ h2 x hx eq.symm
    simp only [hg, ↓reduceIte]

private lemma isStableAncillary_extend_condBase {I : DiscreteInferenceBase.{u, v} Θ}
    {γ δ : Type u} [DecidableEq γ] {a : I.Sample → γ} (ha : IsStableAncillary I.model a)
    {c : (condBase I a).Sample → δ} (hc : IsStableAncillary (condBase I a).model c) :
    IsStableAncillary I.model
      (fun x ↦ if h : a x = a I.obs then some (c ⟨x, h⟩) else none) := by
  classical
  let cExt : I.Sample → Option δ := fun x ↦ if h : a x = a I.obs then some (c ⟨x, h⟩) else none
  obtain ⟨θ₀, hθ₀⟩ := I.obs_pos
  obtain ⟨p₀, _, _, hcond_apply⟩ := condBase_apply_mul_eq ha.isAncillary
  have hpair_ext : ∀ {ε : Type u} (d : I.Sample → ε), IsAncillary I.model d →
      IsAncillary I.model (fun x ↦ (cExt x, d x)) := by
    intro ε d hd
    have hd_res : IsAncillary (condBase I a).model (fun x : (condBase I a).Sample ↦ d x.1) :=
      (ha.2 d hd I.obs ⟨θ₀, hθ₀⟩).1
    have hcd := (isStableAncillary_iff_forall_pair_ancillary.mp hc).2
      (fun x : (condBase I a).Sample ↦ d x.1) hd_res
    have had : IsAncillary I.model (fun x ↦ (a x, d x)) := ha.pair_ancillary hd
    have hbool_d : IsAncillary I.model (fun x ↦ (decide (a x = a I.obs), d x)) := by
      have hcomp := had.comp (fun p : γ × ε ↦ (decide (p.1 = a I.obs), p.2))
      simpa [Function.comp_def] using hcomp
    rw [isAncillary_iff] at hcd hbool_d ⊢
    intro θ₁ θ₂; apply PMF.ext; rintro ⟨u, v⟩
    cases u with
    | none =>
      have hmap_none : ∀ θ, PMF.map (fun x ↦ (cExt x, d x)) (I.model θ) (none, v) =
          PMF.map (fun x ↦ (decide (a x = a I.obs), d x)) (I.model θ) (false, v) := fun θ ↦ by
        rw [PMF.map_apply, PMF.map_apply]
        refine tsum_congr fun x ↦ ?_
        by_cases hx : a x = a I.obs
        · simp [cExt, hx]
        · by_cases hdv : v = d x <;> simp [cExt, hx, hdv]
      rw [hmap_none θ₁, hmap_none θ₂, hbool_d θ₁ θ₂]
    | some w =>
      have hmap_some : ∀ θ, PMF.map (fun x ↦ (cExt x, d x)) (I.model θ) (some w, v) =
          p₀ * PMF.map (fun x : (condBase I a).Sample ↦ (c x, d x.1))
            ((condBase I a).model θ) (w, v) := fun θ ↦ by
        change PMF.map (fun x ↦ (cExt x, d x)) (I.model θ) (some w, v) =
          p₀ * PMF.map (fun x : {y : I.Sample // a y = a I.obs} ↦ (c x, d x.1))
            (condFiberModel I.model a I.obs θ) (w, v)
        refine tsum_condBase_map_eq a (fun x ↦ (c x, d x.1)) (fun x ↦ (cExt x, d x))
          (w, v) (some w, v) p₀ θ (fun x hx ↦ ?_) (fun x hx ↦ ?_) (hcond_apply θ)
        · simp [cExt, hx, Prod.ext_iff]
        · simp [cExt, hx, Prod.ext_iff]
      rw [hmap_some θ₁, hmap_some θ₂, hcd θ₁ θ₂]
  rw [isStableAncillary_iff_forall_pair_ancillary]
  refine ⟨?_, fun {ε} d hd ↦ hpair_ext d hd⟩
  let u₀ : ULift.{u} Unit := ULift.up ()
  have hconst := hpair_ext (fun _ : I.Sample ↦ u₀) (isAncillary_const I.model u₀)
  rw [isAncillary_iff] at hconst ⊢
  intro θ₁ θ₂
  change PMF.map (Prod.fst ∘ fun x ↦ (cExt x, u₀)) (I.model θ₁) =
    PMF.map (Prod.fst ∘ fun x ↦ (cExt x, u₀)) (I.model θ₂)
  rw [stable_pmf_map_of_factor, stable_pmf_map_of_factor, hconst θ₁ θ₂]

private lemma isStableAncillary_restrict_condBase {I : DiscreteInferenceBase.{u, v} Θ}
    {γ₁ γ₂ : Type u} {a : I.Sample → γ₁} (ha : IsStableAncillary I.model a)
    {m : I.Sample → γ₂} (hm : IsStableAncillary I.model m) :
    IsStableAncillary (condBase I a).model (fun x : (condBase I a).Sample ↦ m x.1) := by
  classical
  obtain ⟨θ₀, hθ₀⟩ := I.obs_pos
  obtain ⟨p₀, hp₀_ne, hp₀_top, hcond_apply⟩ := condBase_apply_mul_eq ha.isAncillary
  have hm_res_anc : IsAncillary (condBase I a).model (fun x : (condBase I a).Sample ↦ m x.1) :=
    (ha.2 m hm.isAncillary I.obs ⟨θ₀, hθ₀⟩).1
  rw [isStableAncillary_iff_forall_pair_ancillary]
  refine ⟨hm_res_anc, fun {δ} b hb ↦ ?_⟩
  let bExt : I.Sample → Option δ := fun x ↦ if h : a x = a I.obs then some (b ⟨x, h⟩) else none
  have hbExt_anc : IsAncillary I.model bExt := by
    rw [isAncillary_iff] at hb ⊢
    intro θ₁ θ₂; apply PMF.ext; rintro (_ | w)
    · have hmap : ∀ θ, PMF.map bExt (I.model θ) none =
          PMF.map (fun x ↦ decide (a x = a I.obs)) (I.model θ) false := fun θ ↦ by
        rw [PMF.map_apply, PMF.map_apply]
        refine tsum_congr fun x ↦ ?_
        by_cases hx : a x = a I.obs <;> simp [bExt, hx]
      have hdec := ha.isAncillary.comp (fun u ↦ decide (u = a I.obs))
      rw [isAncillary_iff] at hdec
      rw [hmap θ₁, hmap θ₂]
      exact congr_arg (fun r : PMF Bool ↦ r false) (hdec θ₁ θ₂)
    · have hmap : ∀ θ, PMF.map bExt (I.model θ) (some w) =
          p₀ * PMF.map b ((condBase I a).model θ) w := fun θ ↦ by
        change PMF.map bExt (I.model θ) (some w) =
          p₀ * PMF.map (fun x : {y : I.Sample // a y = a I.obs} ↦ b x)
            (condFiberModel I.model a I.obs θ) w
        refine tsum_condBase_map_eq a b bExt w (some w) p₀ θ
          (fun x hx ↦ by simp [bExt, hx]) (fun x hx ↦ by simp [bExt, hx]) (hcond_apply θ)
      rw [hmap θ₁, hmap θ₂, hb θ₁ θ₂]
  have htriple : IsAncillary I.model (fun x ↦ (a x, (m x, bExt x))) :=
    ha.pair_ancillary (hm.pair_ancillary hbExt_anc)
  rw [isAncillary_iff] at htriple ⊢
  intro θ₁ θ₂; apply PMF.ext; rintro ⟨v, w⟩
  have heq := congr_arg (fun r : PMF (γ₁ × γ₂ × Option δ) ↦ r (a I.obs, (v, some w)))
    (htriple θ₁ θ₂)
  have hmap_side : ∀ θ, PMF.map (fun x ↦ (a x, (m x, bExt x))) (I.model θ) (a I.obs, (v, some w)) =
      p₀ * PMF.map (fun x : (condBase I a).Sample ↦ (m x.1, b x))
        ((condBase I a).model θ) (v, w) := by
    intro θ
    change PMF.map (fun x ↦ (a x, (m x, bExt x))) (I.model θ) (a I.obs, (v, some w)) =
      p₀ * PMF.map (fun x : {y : I.Sample // a y = a I.obs} ↦ (m x.1, b x))
        (condFiberModel I.model a I.obs θ) (v, w)
    refine tsum_condBase_map_eq a (fun x ↦ (m x.1, b x)) (fun x ↦ (a x, (m x, bExt x)))
      (v, w) (a I.obs, (v, some w)) p₀ θ
      (fun x hx ↦ by simp [bExt, hx, Prod.ext_iff])
      (fun x hx ↦ by simp [bExt, hx, Prod.ext_iff]) (hcond_apply θ)
  rw [hmap_side θ₁, hmap_side θ₂] at heq
  have hmul := congr_arg (fun r : ℝ≥0∞ ↦ p₀⁻¹ * r) heq
  rw [← mul_assoc, ENNReal.inv_mul_cancel hp₀_ne hp₀_top, one_mul,
    ← mul_assoc, ENNReal.inv_mul_cancel hp₀_ne hp₀_top, one_mul] at hmul
  exact hmul

/-- **Coherence of stable conditioning**: conditioning `I` on any stable ancillary `a` leaves
its maximal-stable-ancillary reduced inference base invariant up to `IsModelIso`. -/
theorem isModelIso_maxStableCondBase_condBase {I : DiscreteInferenceBase.{u, v} Θ}
    {γ : Type u} {a : I.Sample → γ} (ha : IsStableAncillary I.model a) :
    IsModelIso (maxStableCondBase (condBase I a)) (maxStableCondBase I) := by
  classical
  let m := maximalStableAncillary I.model
  let m' := maximalStableAncillary (condBase I a).model
  have hm := isStableAncillary_maximalStableAncillary I.model
  have hm' := isStableAncillary_maximalStableAncillary (condBase I a).model
  obtain ⟨fa, hfa⟩ := maximalStableAncillary_isMaximal I.model ha
  obtain ⟨fm, hfm⟩ := maximalStableAncillary_isMaximal (condBase I a).model
    (isStableAncillary_restrict_condBase ha hm)
  let m'Ext : I.Sample → Option (Quotient (maximalStableAncillarySetoid (condBase I a).model)) :=
    fun x ↦ if h : a x = a I.obs then some (m' ⟨x, h⟩) else none
  obtain ⟨fm', hfm'⟩ := maximalStableAncillary_isMaximal I.model
    (isStableAncillary_extend_condBase ha hm')
  have hm_a : ∀ x : I.Sample, m x = m I.obs → a x = a I.obs := fun x hx ↦ by
    dsimp only [m] at hx; rw [hfa x, hfa I.obs, hx]
  have hm_eq_m' : ∀ x : (condBase I a).Sample,
      m' x = m' (condBase I a).obs ↔ m x.1 = m I.obs := fun x ↦ by
    constructor
    · intro hx
      have hx' : m x.1 = fm (m' x) := hfm x
      have hobs' : m I.obs = fm (m' (condBase I a).obs) := hfm (condBase I a).obs
      rw [hx', hobs', hx]
    · intro hx
      have h1 : m'Ext x.1 = fm' (m x.1) := hfm' x.1
      have h2 : m'Ext I.obs = fm' (m I.obs) := hfm' I.obs
      rw [hx, ← h2] at h1
      have hx2 : a x.1 = a I.obs := x.2
      simp only [m'Ext, hx2, ↓reduceDIte] at h1
      exact Option.some.inj h1
  let e : (maxStableCondBase (condBase I a)).Sample ≃ (maxStableCondBase I).Sample :=
    { toFun := fun x ↦ ⟨x.1.1, (hm_eq_m' x.1).mp x.2⟩
      invFun := fun x ↦ ⟨⟨x.1, hm_a x.1 x.2⟩, (hm_eq_m' ⟨x.1, hm_a x.1 x.2⟩).mpr x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [isModelIso_iff]
  refine ⟨e, fun θ ↦ ?_, rfl⟩
  apply PMF.ext; rintro ⟨x, hmx⟩
  have he_symm : e (e.symm ⟨x, hmx⟩) = ⟨x, hmx⟩ := e.apply_symm_apply ⟨x, hmx⟩
  nth_rw 1 [← he_symm]
  rw [stable_pmf_map_apply_eq_of_inj _ e.injective]
  obtain ⟨θ₀, hθ₀⟩ := I.obs_pos
  obtain ⟨θ₀', hθ₀'⟩ := (condBase I a).obs_pos
  change condFiberModel (condBase I a).model m' (condBase I a).obs θ
      ⟨⟨x, hm_a x hmx⟩, (hm_eq_m' ⟨x, hm_a x hmx⟩).mpr hmx⟩ =
    condFiberModel I.model m I.obs θ ⟨x, hmx⟩
  rw [condFiberModel_apply_of_ancillary hm'.isAncillary hθ₀' θ _,
    condFiberModel_apply_of_ancillary hm.isAncillary hθ₀ θ _]
  obtain ⟨p₀, hp₀_ne, hp₀_top, hcond_apply⟩ := condBase_apply_mul_eq ha.isAncillary
  have hnum : (condBase I a).model θ ⟨x, hm_a x hmx⟩ = p₀⁻¹ * I.model θ x := by
    have hmul := congr_arg (fun r : ℝ≥0∞ ↦ p₀⁻¹ * r) (hcond_apply θ ⟨x, hm_a x hmx⟩)
    rw [← mul_assoc, ENNReal.inv_mul_cancel hp₀_ne hp₀_top, one_mul] at hmul
    exact hmul.symm
  have hden : PMF.map m' ((condBase I a).model θ₀') (m' (condBase I a).obs) =
      p₀⁻¹ * PMF.map m (I.model θ₀) (m I.obs) := by
    rw [← hm'.isAncillary θ₀ θ₀']
    have h := tsum_condBase_map_eq a m' m (m' (condBase I a).obs) (m I.obs) p₀ θ₀
      (fun y hy ↦ hm_eq_m' ⟨y, hy⟩) (fun y hy eq ↦ hy (hm_a y eq)) (hcond_apply θ₀)
    have hmul := congr_arg (fun r : ℝ≥0∞ ↦ p₀⁻¹ * r) h
    rw [← mul_assoc, ENNReal.inv_mul_cancel hp₀_ne hp₀_top, one_mul] at hmul
    exact hmul.symm
  change (condBase I a).model θ ⟨x, hm_a x hmx⟩ *
      (PMF.map m' ((condBase I a).model θ₀') (m' (condBase I a).obs))⁻¹ =
    I.model θ x * (PMF.map m (I.model θ₀) (m I.obs))⁻¹
  rw [hnum, hden,
    ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr hp₀_top))
      (Or.inl (ENNReal.inv_ne_top.mpr hp₀_ne)),
    inv_inv, mul_assoc, mul_left_comm (I.model θ x) p₀, ← mul_assoc p₀⁻¹ p₀,
    ENNReal.inv_mul_cancel hp₀_ne hp₀_top, one_mul]

private lemma isStableAncillary_comp_equiv {α β : Type u} {γ : Type w}
    {model₁ : Θ → PMF α} {model₂ : Θ → PMF β}
    (e : α ≃ β) (he : ∀ θ, PMF.map e (model₁ θ) = model₂ θ)
    {b : β → γ} (hb : IsStableAncillary model₂ b) : IsStableAncillary model₁ (b ∘ e) := by
  have hanc_eq : ∀ {δ : Type u} (c : α → δ),
      IsAncillary model₁ c ↔ IsAncillary model₂ (c ∘ e.symm) := fun {δ} c ↦ by
    rw [isAncillary_iff, isAncillary_iff]
    constructor
    · intro hc θ₁ θ₂
      rw [← he θ₁, ← he θ₂, ← stable_pmf_map_of_factor, ← stable_pmf_map_of_factor]
      have hid : (c ∘ e.symm) ∘ e = c := by ext x; simp
      rw [hid, hc θ₁ θ₂]
    · intro hc θ₁ θ₂
      have h1 : (c ∘ e.symm) ∘ e = c := by ext x; simp
      have h2 := hc θ₁ θ₂
      rw [← he θ₁, ← he θ₂, ← stable_pmf_map_of_factor, ← stable_pmf_map_of_factor, h1] at h2
      exact h2
  rw [isStableAncillary_iff_forall_pair_ancillary]
  refine ⟨?_, fun {δ} c hc ↦ ?_⟩
  · rw [isAncillary_iff]; intro θ₁ θ₂
    rw [stable_pmf_map_of_factor, stable_pmf_map_of_factor, he θ₁, he θ₂]
    exact hb.isAncillary θ₁ θ₂
  · have hc2 : IsAncillary model₂ (c ∘ e.symm) := (hanc_eq c).mp hc
    have hpair2 := (isStableAncillary_iff_forall_pair_ancillary.mp hb).2 (c ∘ e.symm) hc2
    rw [isAncillary_iff] at hpair2 ⊢
    intro θ₁ θ₂
    have hcomp : (fun x ↦ ((b ∘ e) x, c x)) = (fun y ↦ (b y, c (e.symm y))) ∘ e := by
      ext x <;> simp
    rw [hcomp, stable_pmf_map_of_factor, stable_pmf_map_of_factor, he θ₁, he θ₂]
    exact hpair2 θ₁ θ₂

/-- `maxStableCondBase` preserves `IsModelIso` equivalence. -/
theorem isModelIso_maxStableCondBase_of_isModelIso {I₁ I₂ : DiscreteInferenceBase.{u, v} Θ}
    (h : IsModelIso I₁ I₂) : IsModelIso (maxStableCondBase I₁) (maxStableCondBase I₂) := by
  classical
  rcases isModelIso_iff.mp h with ⟨e, hmap, hobs⟩
  have hmap_symm : ∀ θ, PMF.map e.symm (I₂.model θ) = I₁.model θ := fun θ ↦ by
    rw [← hmap θ, ← stable_pmf_map_of_factor, Equiv.symm_comp_self, PMF.map_id]
  let m₁ := maximalStableAncillary I₁.model
  let m₂ := maximalStableAncillary I₂.model
  have hm₁ := isStableAncillary_maximalStableAncillary I₁.model
  have hm₂ := isStableAncillary_maximalStableAncillary I₂.model
  obtain ⟨f₂, hf₂⟩ := maximalStableAncillary_isMaximal I₁.model
    (isStableAncillary_comp_equiv e hmap hm₂)
  obtain ⟨f₁, hf₁⟩ := maximalStableAncillary_isMaximal I₂.model
    (isStableAncillary_comp_equiv e.symm hmap_symm hm₁)
  have hm_iff : ∀ x : I₁.Sample, m₁ x = m₁ I₁.obs ↔ m₂ (e x) = m₂ I₂.obs := fun x ↦ by
    constructor
    · intro hx
      have h1 : (m₂ ∘ e) x = f₂ (m₁ x) := hf₂ x
      have h2 : (m₂ ∘ e) I₁.obs = f₂ (m₁ I₁.obs) := hf₂ I₁.obs
      change m₂ (e x) = f₂ (m₁ x) at h1
      change m₂ (e I₁.obs) = f₂ (m₁ I₁.obs) at h2
      rw [hx, ← h2, hobs] at h1
      exact h1
    · intro hx
      have h1 : (m₁ ∘ e.symm) (e x) = f₁ (m₂ (e x)) := hf₁ (e x)
      have h2 : (m₁ ∘ e.symm) (e I₁.obs) = f₁ (m₂ (e I₁.obs)) := hf₁ (e I₁.obs)
      change m₁ (e.symm (e x)) = f₁ (m₂ (e x)) at h1
      change m₁ (e.symm (e I₁.obs)) = f₁ (m₂ (e I₁.obs)) at h2
      rw [e.symm_apply_apply] at h1 h2
      rw [hobs] at h2
      rw [hx, ← h2] at h1
      exact h1
  let e' : (maxStableCondBase I₁).Sample ≃ (maxStableCondBase I₂).Sample :=
    { toFun := fun x ↦ ⟨e x.1, (hm_iff x.1).mp x.2⟩
      invFun := fun y ↦ ⟨e.symm y.1, (hm_iff (e.symm y.1)).mpr (by simpa using y.2)⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
  rw [isModelIso_iff]
  refine ⟨e', fun θ ↦ ?_, Subtype.ext hobs⟩
  apply PMF.ext; intro y
  nth_rw 1 [← e'.apply_symm_apply y]
  rw [stable_pmf_map_apply_eq_of_inj _ e'.injective]
  obtain ⟨θ₀, hθ₀⟩ := I₁.obs_pos
  have hθ₀' : I₂.model θ₀ I₂.obs ≠ 0 := by
    rw [← hmap θ₀, ← hobs, stable_pmf_map_apply_eq_of_inj _ e.injective]; exact hθ₀
  change condFiberModel I₁.model m₁ I₁.obs θ ⟨e.symm y.1, _⟩ =
    condFiberModel I₂.model m₂ I₂.obs θ ⟨y.1, y.2⟩
  rw [condFiberModel_apply_of_ancillary hm₁.isAncillary hθ₀ θ _,
    condFiberModel_apply_of_ancillary hm₂.isAncillary hθ₀' θ _]
  have hnum : I₁.model θ (e.symm y.1) = I₂.model θ y.1 := by
    rw [← hmap θ, ← e.apply_symm_apply y.1, stable_pmf_map_apply_eq_of_inj _ e.injective,
      e.apply_symm_apply]
  have hden : PMF.map m₁ (I₁.model θ₀) (m₁ I₁.obs) = PMF.map m₂ (I₂.model θ₀) (m₂ I₂.obs) := by
    rw [stable_pmf_map_apply_tsum_subtype, stable_pmf_map_apply_tsum_subtype]
    let e'' : {a : I₁.Sample // m₁ a = m₁ I₁.obs} ≃ {a : I₂.Sample // m₂ a = m₂ I₂.obs} := e'
    rw [← e''.tsum_eq]
    refine tsum_congr fun z ↦ ?_
    change I₁.model θ₀ z.1 = I₂.model θ₀ (e z.1)
    rw [← hmap θ₀, stable_pmf_map_apply_eq_of_inj _ e.injective]
  rw [hnum, hden]

/-- **Uniqueness up to isomorphism**: conditioning `I` on any maximal stable ancillary `m` yields
an inference base isomorphic to `maxStableCondBase I`. -/
theorem isModelIso_condBase_of_maximal_stable {I : DiscreteInferenceBase.{u, v} Θ}
    {γ : Type u} {m : I.Sample → γ} (hm : IsStableAncillary I.model m)
    (hmax : ∀ {δ : Type u} (a : I.Sample → δ), IsStableAncillary I.model a →
      ∃ f : γ → δ, ∀ x, a x = f (m x)) :
    IsModelIso (condBase I m) (maxStableCondBase I) := by
  classical
  let m₀ := maximalStableAncillary I.model
  have hm₀ := isStableAncillary_maximalStableAncillary I.model
  obtain ⟨f₁, hf₁⟩ := maximalStableAncillary_isMaximal I.model hm
  obtain ⟨f₀, hf₀⟩ := hmax m₀ hm₀
  have hm_iff : ∀ x : I.Sample, m x = m I.obs ↔ m₀ x = m₀ I.obs := fun x ↦
    ⟨fun hx ↦ by rw [hf₀ x, hf₀ I.obs, hx], fun hx ↦ by
      have hx' : maximalStableAncillary I.model x = maximalStableAncillary I.model I.obs := hx
      rw [hf₁ x, hf₁ I.obs, hx']⟩
  let e : (condBase I m).Sample ≃ (maxStableCondBase I).Sample :=
    { toFun := fun x ↦ ⟨x.1, (hm_iff x.1).mp x.2⟩
      invFun := fun x ↦ ⟨x.1, (hm_iff x.1).mpr x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [isModelIso_iff]
  refine ⟨e, fun θ ↦ ?_, rfl⟩
  apply PMF.ext; intro y
  nth_rw 1 [← e.apply_symm_apply y]
  rw [stable_pmf_map_apply_eq_of_inj _ e.injective]
  obtain ⟨θ₀, hθ₀⟩ := I.obs_pos
  change condFiberModel I.model m I.obs θ ⟨y.1, (hm_iff y.1).mpr y.2⟩ =
    condFiberModel I.model m₀ I.obs θ ⟨y.1, y.2⟩
  rw [condFiberModel_apply_of_ancillary hm.isAncillary hθ₀ θ _,
    condFiberModel_apply_of_ancillary hm₀.isAncillary hθ₀ θ _]
  have hden : PMF.map m (I.model θ₀) (m I.obs) = PMF.map m₀ (I.model θ₀) (m₀ I.obs) := by
    rw [stable_pmf_map_apply_tsum_subtype, stable_pmf_map_apply_tsum_subtype]
    let e'' : {a : I.Sample // m a = m I.obs} ≃ {a : I.Sample // m₀ a = m₀ I.obs} := e
    rw [← e''.tsum_eq]
    rfl
  rw [hden]

/-- Every stable ancillary statistic on `maxStableCondBase I` is constant. -/
theorem isStableAncillary_maxStableCondBase_const {I : DiscreteInferenceBase.{u, v} Θ}
    {δ : Type u} {c : (maxStableCondBase I).Sample → δ}
    (hc : IsStableAncillary (maxStableCondBase I).model c) :
    ∀ x y : (maxStableCondBase I).Sample, c x = c y := by
  classical
  have hm := isStableAncillary_maximalStableAncillary I.model
  obtain ⟨f, hf⟩ := maximalStableAncillary_isMaximal I.model
    (isStableAncillary_extend_condBase hm hc)
  have hobs : ∀ x : (maxStableCondBase I).Sample, c x = c (maxStableCondBase I).obs := fun x ↦ by
    have h1 := hf x.1
    have h2 := hf I.obs
    have hx : maximalStableAncillary I.model x.1 = maximalStableAncillary I.model I.obs := x.2
    simp only [hx, ↓reduceDIte] at h1
    simp only [↓reduceDIte] at h2
    exact Option.some.inj (h1.trans h2.symm)
  intro x y; rw [hobs x, hobs y]

/-- **Equivalence characterization of stable conditionality (Evans & Frangakis 2023)**: the
equivalence relation generated by `RelCStable` coincides with isomorphism after conditioning on
the maximal stable ancillary (`IsModelIso (maxStableCondBase I₁) (maxStableCondBase I₂)`). -/
theorem eqvGen_relCStable_iff_isModelIso_maxStableCondBase
    {I₁ I₂ : DiscreteInferenceBase.{u, v} Θ} :
    Relation.EqvGen RelCStable I₁ I₂ ↔
      IsModelIso (maxStableCondBase I₁) (maxStableCondBase I₂) := by
  constructor
  · intro h
    induction h with
    | rel A B hAB =>
      rcases hAB with ⟨γ, a, ha, hiso⟩ | ⟨γ, a, ha, hiso⟩
      · exact equivalence_isModelIso.trans
          (equivalence_isModelIso.symm (isModelIso_maxStableCondBase_condBase ha))
          (isModelIso_maxStableCondBase_of_isModelIso hiso)
      · exact equivalence_isModelIso.symm (equivalence_isModelIso.trans
          (equivalence_isModelIso.symm (isModelIso_maxStableCondBase_condBase ha))
          (isModelIso_maxStableCondBase_of_isModelIso hiso))
    | refl _ => exact equivalence_isModelIso.refl _
    | symm _ _ _ ih => exact equivalence_isModelIso.symm ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact equivalence_isModelIso.trans ih₁ ih₂
  · intro hiso
    have h₁ : RelCStableDir I₁ (maxStableCondBase I₁) :=
      ⟨Quotient (maximalStableAncillarySetoid I₁.model), maximalStableAncillary I₁.model,
        isStableAncillary_maximalStableAncillary I₁.model, equivalence_isModelIso.refl _⟩
    have h₂ : RelCStableDir I₂ (maxStableCondBase I₁) :=
      ⟨Quotient (maximalStableAncillarySetoid I₂.model), maximalStableAncillary I₂.model,
        isStableAncillary_maximalStableAncillary I₂.model, equivalence_isModelIso.symm hiso⟩
    exact Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.rel _ _ (Or.inl h₁))
      (Relation.EqvGen.rel _ _ (Or.inr h₂))

/-- **Separation of stable conditionality from `L` (Evans & Frangakis 2023)**: restricting
conditionality to stable ancillaries does not lead to the likelihood principle `RelL` (there exist
`RelL`-equivalent Bernoulli inference bases not related by `EqvGen RelCStable`). -/
theorem not_eqvGen_relCStable_of_relL :
    ∃ I₁ I₂ : DiscreteInferenceBase.{0, 0} Bool,
      RelL I₁ I₂ ∧ ¬ Relation.EqvGen RelCStable I₁ I₂ := by
  let hp12 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let hp14 : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let hp18 : (1 / 8 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let I₁ := bernoulliBase (1 / 2) (1 / 4) hp12 hp14 true
  let I₂ := bernoulliBase (1 / 4) (1 / 8) hp14 hp18 true
  have hL : RelL I₁ I₂ := by
    rw [relL_iff]; refine ⟨2, by norm_num, fun θ ↦ ?_⟩
    cases θ
    · change (bernoulliPMF (1 / 2) hp12.1.le hp12.2.le true).toReal =
        2 * (bernoulliPMF (1 / 4) hp14.1.le hp14.2.le true).toReal
      rw [bernoulliPMF_toReal_true, bernoulliPMF_toReal_true]; norm_num
    · change (bernoulliPMF (1 / 4) hp14.1.le hp14.2.le true).toReal =
        2 * (bernoulliPMF (1 / 8) hp18.1.le hp18.2.le true).toReal
      rw [bernoulliPMF_toReal_true, bernoulliPMF_toReal_true]; norm_num
  have hconst_anc : ∀ (p₀ p₁ : ℝ) (hp₀ : p₀ ∈ Set.Ioo (0 : ℝ) 1) (hp₁ : p₁ ∈ Set.Ioo (0 : ℝ) 1)
      (hp_ne : p₀ ≠ p₁) {γ : Type} (a : (bernoulliBase p₀ p₁ hp₀ hp₁ true).Sample → γ),
      IsAncillary (bernoulliBase p₀ p₁ hp₀ hp₁ true).model a →
        ∀ x : Bool, a x = a true := by
    intro p₀ p₁ hp₀ hp₁ hp_ne γ a ha x
    cases x
    · rw [isAncillary_iff] at ha
      by_contra hne
      let a' : Bool → γ := a
      have ha' : ∀ θ₁ θ₂, PMF.map a' ((bernoulliBase p₀ p₁ hp₀ hp₁ true).model θ₁) =
          PMF.map a' ((bernoulliBase p₀ p₁ hp₀ hp₁ true).model θ₂) := ha
      have heq := congr_arg (fun r : PMF γ ↦ (r (a' true)).toReal) (ha' false true)
      have hmap : ∀ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
          (PMF.map a' (bernoulliPMF p hp0 hp1) (a' true)).toReal = p := by
        intro p hp0 hp1
        rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
        simp [a', Ne.symm hne, hp0]
      rw [bernoulliBase_model_apply, bernoulliBase_model_apply] at heq
      change (PMF.map a' (bernoulliPMF p₀ hp₀.1.le hp₀.2.le) (a' true)).toReal =
          (PMF.map a' (bernoulliPMF p₁ hp₁.1.le hp₁.2.le) (a' true)).toReal at heq
      rw [hmap p₀ hp₀.1.le hp₀.2.le, hmap p₁ hp₁.1.le hp₁.2.le] at heq
      exact hp_ne heq
    · rfl
  have hiso_self : ∀ (p₀ p₁ : ℝ) (hp₀ : p₀ ∈ Set.Ioo (0 : ℝ) 1) (hp₁ : p₁ ∈ Set.Ioo (0 : ℝ) 1)
      (hp_ne : p₀ ≠ p₁),
      IsModelIso (maxStableCondBase (bernoulliBase p₀ p₁ hp₀ hp₁ true))
        (bernoulliBase p₀ p₁ hp₀ hp₁ true) := by
    intro p₀ p₁ hp₀ hp₁ hp_ne
    let I := bernoulliBase p₀ p₁ hp₀ hp₁ true
    let u₀ : I.Sample → ULift.{0} Unit := fun _ ↦ ULift.up ()
    have hconst_iso : IsModelIso (condBase I u₀) I := by
      let e : (condBase I u₀).Sample ≃ I.Sample :=
        { toFun := fun x ↦ x.1, invFun := fun x ↦ ⟨x, rfl⟩,
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      rw [isModelIso_iff]
      refine ⟨e, fun θ ↦ PMF.ext fun x ↦ ?_, rfl⟩
      rw [← e.apply_symm_apply x, stable_pmf_map_apply_eq_of_inj _ e.injective]
      obtain ⟨θ₀, hθ₀⟩ := I.obs_pos
      change condFiberModel I.model u₀ I.obs θ ⟨x, rfl⟩ = I.model θ x
      rw [condFiberModel_apply_of_ancillary (isAncillary_const I.model _) hθ₀ θ ⟨x, rfl⟩]
      have h1 : PMF.map u₀ (I.model θ₀) (u₀ I.obs) = 1 := by
        change PMF.map (Function.const I.Sample (ULift.up.{0} ())) (I.model θ₀) (ULift.up ()) = 1
        rw [PMF.map_const, PMF.pure_apply_self]
      rw [h1, inv_one, mul_one]
    have hm_iso : IsModelIso (condBase I u₀) (maxStableCondBase I) :=
      isModelIso_condBase_of_maximal_stable (isStableAncillary_const I.model _) fun {δ} a ha ↦
        ⟨fun _ ↦ a true, fun x ↦ hconst_anc p₀ p₁ hp₀ hp₁ hp_ne a ha.isAncillary x⟩
    exact equivalence_isModelIso.trans (equivalence_isModelIso.symm hm_iso) hconst_iso
  refine ⟨I₁, I₂, hL, fun hC ↦ ?_⟩
  rw [eqvGen_relCStable_iff_isModelIso_maxStableCondBase] at hC
  have hiso₁₂ : IsModelIso I₁ I₂ :=
    equivalence_isModelIso.trans (equivalence_isModelIso.symm (hiso_self _ _ _ _ (by norm_num)))
      (equivalence_isModelIso.trans hC (hiso_self _ _ _ _ (by norm_num)))
  rcases isModelIso_iff.mp hiso₁₂ with ⟨e, hmap, hobs⟩
  have hfalse := congr_arg (fun r : PMF I₂.Sample ↦ (r I₂.obs).toReal) (hmap false)
  rw [← hobs, stable_pmf_map_apply_eq_of_inj _ e.injective] at hfalse
  have h1 : (I₁.model false I₁.obs).toReal = 1 / 2 := by
    change (bernoulliPMF (1 / 2) hp12.1.le hp12.2.le true).toReal = 1 / 2
    exact bernoulliPMF_toReal_true _ _ _
  have h2 : (I₂.model false I₂.obs).toReal = 1 / 4 := by
    change (bernoulliPMF (1 / 4) hp14.1.le hp14.2.le true).toReal = 1 / 4
    exact bernoulliPMF_toReal_true _ _ _
  rw [hobs] at hfalse
  linarith

/-- **Evans (2013)**: A unique maximal ancillary statistic does not exist in general (witnessed
by `basuModel`: any ancillary refining both `basuAncFst` and `basuAncSnd` forces their pair to
be ancillary, contradicting `basuModel true 0 ≠ basuModel false 0`). -/
theorem not_exists_maximal_ancillary_basu :
    ¬ ∃ (γ : Type) (m : Fin 5 → γ), IsAncillary basuModel m ∧
      ∀ {δ : Type} (a : Fin 5 → δ), IsAncillary basuModel a →
        ∃ f : γ → δ, ∀ x, a x = f (m x) := by
  rintro ⟨γ, m, hm, hmax⟩
  obtain ⟨f₁, hf₁⟩ := hmax basuAncFst isAncillary_basuAncFst
  obtain ⟨f₂, hf₂⟩ := hmax basuAncSnd isAncillary_basuAncSnd
  have hpair : IsAncillary basuModel (fun x ↦ (basuAncFst x, basuAncSnd x)) := by
    have hcomp := hm.comp (fun z ↦ (f₁ z, f₂ z))
    convert hcomp using 2
    exact Prod.ext (hf₁ _) (hf₂ _)
  rw [isAncillary_iff] at hpair
  have heq := congr_arg (fun r : PMF (Bool × Bool) ↦ r (true, true)) (hpair true false)
  rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype, Fin.sum_univ_five,
    Fin.sum_univ_five] at heq
  have hto := congr_arg ENNReal.toReal heq
  have h0f : basuAncFst 0 = true := rfl
  have h1f : basuAncFst 1 = true := rfl
  have h2f : basuAncFst 2 = false := rfl
  have h3f : basuAncFst 3 = false := rfl
  have h4f : basuAncFst 4 = false := rfl
  have h0s : basuAncSnd 0 = true := rfl
  have h1s : basuAncSnd 1 = false := rfl
  have h2s : basuAncSnd 2 = true := rfl
  have h3s : basuAncSnd 3 = true := rfl
  have h4s : basuAncSnd 4 = false := rfl
  simp only [h0f, h1f, h2f, h3f, h4f, h0s, h1s, h2s, h3s, h4s] at hto
  have hwt : basuWeights true 0 = 3 := rfl
  have hwf : basuWeights false 0 = 2 := rfl
  have hw0t : (basuModel true 0).toReal = 3 / 12 := by
    rw [basuModel_apply, hwt, ENNReal.toReal_div, ENNReal.toReal_natCast]; norm_num
  have hw0f : (basuModel false 0).toReal = 2 / 12 := by
    rw [basuModel_apply, hwf, ENNReal.toReal_div, ENNReal.toReal_natCast]; norm_num
  simp only [Prod.mk.injEq, and_self, Bool.true_eq_false, and_false, false_and, ↓reduceIte,
    add_zero] at hto
  linarith [hw0t, hw0f]

end StableConditionality

/-! ### Concrete witness: maximal stable ancillary alongside a non-stable ancillary -/

section ConcreteWitness

/-- Integer weights for the 6-point model `stableExtModel`. -/
def stableExtWeights (θ : Bool) : Fin 6 → ℕ :=
  if θ then ![3, 3, 1, 2, 3, 6] else ![2, 4, 3, 1, 2, 6]

/-- Weight sum identity for `stableExtWeights`. -/
lemma stableExtWeights_sum (θ : Bool) : ∑ i : Fin 6, stableExtWeights θ i = 18 := by
  cases θ <;> decide

/-- Concrete 6-point `PMF (Fin 6)` model extending the 5-point two-ancillary experiment with an
uninformative sixth outcome `5` of fixed probability `1 / 3`. -/
noncomputable def stableExtModel (θ : Bool) : PMF (Fin 6) :=
  PMF.ofFintype (fun i ↦ (stableExtWeights θ i : ℝ≥0∞) / (18 : ℝ≥0∞)) (by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← Nat.cast_sum, stableExtWeights_sum θ, Nat.cast_ofNat,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num)])

/-- Evaluation of `stableExtModel`. -/
@[simp, grind =]
lemma stableExtModel_apply (θ : Bool) (i : Fin 6) :
    stableExtModel θ i = (stableExtWeights θ i : ℝ≥0∞) / (18 : ℝ≥0∞) := rfl

/-- Real-valued evaluation of `stableExtModel`. -/
lemma stableExtModel_toReal_apply (θ : Bool) (i : Fin 6) :
    (stableExtModel θ i).toReal = (stableExtWeights θ i : ℝ) / 18 := by
  rw [stableExtModel_apply, ENNReal.toReal_div, ENNReal.toReal_natCast]
  norm_num

/-- Indicator of `{5}` on `Fin 6`, a nontrivial maximal stable ancillary for `stableExtModel`. -/
def stableExtMaxAnc (i : Fin 6) : Bool := decide (i = 5)

/-- Indicator of `{0, 1}` on `Fin 6`, an ancillary for `stableExtModel` that is not stable. -/
def stableExtNonStableAnc (i : Fin 6) : Bool := decide (i = 0 ∨ i = 1)

private def stableExtWitnessB (i : Fin 6) : Bool := decide (i = 0 ∨ i = 2 ∨ i = 3)

private lemma isAncillary_stableExtMaxAnc : IsAncillary stableExtModel stableExtMaxAnc :=
  stable_ancillary_fin_bool stableExtModel stableExtMaxAnc fun b ↦ by
    cases b <;> norm_num [Fin.sum_univ_six, stableExtWeights, stableExtMaxAnc]

private lemma isAncillary_stableExtNonStableAnc :
    IsAncillary stableExtModel stableExtNonStableAnc :=
  stable_ancillary_fin_bool stableExtModel stableExtNonStableAnc fun b ↦ by
    cases b <;> norm_num [Fin.sum_univ_six, stableExtWeights, stableExtNonStableAnc]

private lemma isAncillary_stableExtWitnessB : IsAncillary stableExtModel stableExtWitnessB :=
  stable_ancillary_fin_bool stableExtModel stableExtWitnessB fun b ↦ by
    cases b <;> norm_num [Fin.sum_univ_six, stableExtWeights, stableExtWitnessB]

/-- `stableExtMaxAnc` is a stable ancillary for `stableExtModel`. -/
theorem isStableAncillary_stableExtMaxAnc :
    IsStableAncillary stableExtModel stableExtMaxAnc := by
  classical
  rw [isStableAncillary_iff_forall_pair_ancillary]
  refine ⟨isAncillary_stableExtMaxAnc, fun {δ} b hb ↦ ?_⟩
  rw [isAncillary_iff] at hb ⊢
  intro θ₁ θ₂; apply PMF.ext; rintro ⟨c, w⟩
  rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
  cases c
  · have htot := congr_arg (fun r : PMF δ ↦ r w) (hb θ₁ θ₂)
    rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype] at htot
    have hsplit : ∀ θ, (∑ x : Fin 6, if w = b x then stableExtModel θ x else 0) =
        (∑ x : Fin 6, if (false, w) = (stableExtMaxAnc x, b x)
          then stableExtModel θ x else 0) +
        (if w = b 5 then stableExtModel θ 5 else 0) := fun θ ↦ by
      rw [Fin.sum_univ_six, Fin.sum_univ_six]; simp [stableExtMaxAnc, Prod.ext_iff]
    rw [hsplit θ₁, hsplit θ₂] at htot
    have h5 : (if w = b 5 then stableExtModel θ₁ 5 else 0) =
        if w = b 5 then stableExtModel θ₂ 5 else 0 := by
      cases θ₁ <;> cases θ₂ <;> split_ifs <;> simp [stableExtWeights]
    rw [h5] at htot
    have hfin : (if w = b 5 then stableExtModel θ₂ 5 else 0) ≠ ⊤ := by
      split_ifs
      · exact (stableExtModel θ₂).apply_ne_top 5
      · exact ENNReal.zero_ne_top
    convert (ENNReal.add_left_inj hfin).mp htot
  · rw [Fin.sum_univ_six, Fin.sum_univ_six]
    cases θ₁ <;> cases θ₂ <;> simp [stableExtMaxAnc, Prod.ext_iff, stableExtWeights]

private lemma stableExt_no_proper_stable_subset (S : Finset (Fin 5)) (hS_ne : S.Nonempty)
    (hS_sub : S ≠ Finset.univ)
    (hS_anc : ∑ i ∈ S, (stableExtWeights true i.castSucc : ℤ) =
      ∑ i ∈ S, (stableExtWeights false i.castSucc : ℤ))
    (hB1 : ∑ i ∈ S with (i = 0 ∨ i = 2 ∨ i = 3), (stableExtWeights true i.castSucc : ℤ) =
      ∑ i ∈ S with (i = 0 ∨ i = 2 ∨ i = 3), (stableExtWeights false i.castSucc : ℤ))
    (hB2 : ∑ i ∈ S with (i = 0 ∨ i = 2 ∨ i = 4), (stableExtWeights true i.castSucc : ℤ) =
      ∑ i ∈ S with (i = 0 ∨ i = 2 ∨ i = 4), (stableExtWeights false i.castSucc : ℤ)) :
    False := by
  have hcheck : ∀ T : Finset (Fin 5), T.Nonempty → T ≠ Finset.univ →
      (∑ i ∈ T, (stableExtWeights true i.castSucc : ℤ) =
        ∑ i ∈ T, (stableExtWeights false i.castSucc : ℤ)) →
      (∑ i ∈ T with (i = 0 ∨ i = 2 ∨ i = 3), (stableExtWeights true i.castSucc : ℤ) =
        ∑ i ∈ T with (i = 0 ∨ i = 2 ∨ i = 3), (stableExtWeights false i.castSucc : ℤ)) →
      (∑ i ∈ T with (i = 0 ∨ i = 2 ∨ i = 4), (stableExtWeights true i.castSucc : ℤ) =
        ∑ i ∈ T with (i = 0 ∨ i = 2 ∨ i = 4), (stableExtWeights false i.castSucc : ℤ)) →
      False := by decide
  exact hcheck S hS_ne hS_sub hS_anc hB1 hB2

/-- `stableExtMaxAnc` is a maximal stable ancillary for `stableExtModel`: every stable ancillary
`a : Fin 6 → δ` is a function of `stableExtMaxAnc`. -/
theorem isMaximal_stableExtMaxAnc {δ : Type} (a : Fin 6 → δ)
    (ha : IsStableAncillary stableExtModel a) :
    ∃ f : Bool → δ, ∀ x, a x = f (stableExtMaxAnc x) := by
  classical
  have hconst : ∀ i j : Fin 5, a i.castSucc = a j.castSucc := by
    intro i j; by_contra hne
    let S : Finset (Fin 5) := Finset.univ.filter fun k ↦ a k.castSucc = a i.castSucc
    have hS_ne : S.Nonempty := ⟨i, by simp [S]⟩
    have hS_sub : S ≠ Finset.univ := fun hEq ↦
      hne (Finset.mem_filter.mp (hEq ▸ Finset.mem_univ j)).2.symm
    have hsum_w : ∀ (P : Fin 5 → Prop) [DecidablePred P],
        (∑ k : Fin 5, if P k then (stableExtWeights true k.castSucc : ℝ≥0∞) / 18 else 0) =
        (∑ k : Fin 5, if P k then (stableExtWeights false k.castSucc : ℝ≥0∞) / 18 else 0) →
        ∑ k ∈ Finset.univ.filter P, (stableExtWeights true k.castSucc : ℤ) =
        ∑ k ∈ Finset.univ.filter P, (stableExtWeights false k.castSucc : ℤ) := by
      intro P _ hP
      have h18 : ∀ θ,
          (∑ k : Fin 5, if P k then (stableExtWeights θ k.castSucc : ℝ≥0∞) / 18 else 0) =
          ((∑ k ∈ Finset.univ.filter P,
            stableExtWeights θ k.castSucc : ℕ) : ℝ≥0∞) / 18 := fun θ ↦ by
        simp_rw [← Finset.sum_filter, div_eq_mul_inv, ← Finset.sum_mul, Nat.cast_sum]
      rw [h18 true, h18 false] at hP
      have hnat := congr_arg (fun r : ℝ≥0∞ ↦ (r * 18).toReal) hP
      rw [ENNReal.div_mul_cancel (by norm_num) (by norm_num),
        ENNReal.div_mul_cancel (by norm_num) (by norm_num)] at hnat
      simp only [ENNReal.toReal_natCast] at hnat
      exact_mod_cast hnat
    have hsub_sum : ∀ (c : Fin 6 → Bool), IsAncillary stableExtModel c →
        ∀ (P : Fin 5 → Prop) [DecidablePred P], (∀ k : Fin 5, P k ↔ c k.castSucc = true) →
        ∑ k ∈ S with P k, (stableExtWeights true k.castSucc : ℤ) =
        ∑ k ∈ S with P k, (stableExtWeights false k.castSucc : ℤ) := by
      intro c hc P _ hP
      have hpair_prod := (isStableAncillary_iff_forall_pair_ancillary.mp
        isStableAncillary_stableExtMaxAnc).2 c hc
      have heq := congr_arg (fun r : PMF (δ × (Bool × Bool)) ↦ r (a i.castSucc, (false, true)))
        (ha.pair_ancillary hpair_prod true false)
      rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype] at heq
      have hP_iff : ∀ k : Fin 5, (a k.castSucc = a i.castSucc ∧ P k) ↔
          ((a i.castSucc, (false, true)) =
            (a k.castSucc, (stableExtMaxAnc k.castSucc, c k.castSucc))) := fun k ↦ by
        rw [Prod.ext_iff, Prod.ext_iff]
        dsimp only
        have hk : stableExtMaxAnc k.castSucc = false := by fin_cases k <;> rfl
        rw [hk, hP k, eq_comm (a := true)]
        simp only [true_and]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2⟩⟩
      have hS_eq : Finset.univ.filter (fun k : Fin 5 ↦ a k.castSucc = a i.castSucc ∧ P k) =
          S.filter P := by ext k; simp [S]
      rw [← hS_eq]
      refine hsum_w (fun k ↦ a k.castSucc = a i.castSucc ∧ P k) ?_
      have hs : ∀ θ, (∑ k : Fin 5, if a k.castSucc = a i.castSucc ∧ P k
            then (stableExtWeights θ k.castSucc : ℝ≥0∞) / 18 else 0) =
          ∑ b : Fin 6, if (a i.castSucc, (false, true)) = (a b, (stableExtMaxAnc b, c b))
            then stableExtModel θ b else 0 := fun θ ↦ by
        symm
        rw [Fin.sum_univ_castSucc]
        have h5 : (if (a i.castSucc, (false, true)) =
              (a (Fin.last 5), (stableExtMaxAnc (Fin.last 5), c (Fin.last 5)))
            then stableExtModel θ (Fin.last 5) else 0) = 0 := by
          split_ifs with h
          · simp [stableExtMaxAnc] at h
          · rfl
        rw [h5, add_zero]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases h1 : a k.castSucc = a i.castSucc ∧ P k <;>
          simp [h1, (hP_iff k).mp, mt (hP_iff k).mpr, stableExtModel]
      rw [hs true, hs false]
      convert heq
    have hanc_a := hsub_sum (fun _ ↦ true) (isAncillary_const stableExtModel true)
      (fun _ ↦ True) (fun _ ↦ by simp)
    have hB1 := hsub_sum stableExtWitnessB isAncillary_stableExtWitnessB
      (fun k ↦ k = 0 ∨ k = 2 ∨ k = 3) (fun k ↦ by fin_cases k <;> simp [stableExtWitnessB])
    let B2 : Fin 6 → Bool := fun x ↦ decide (x = 0 ∨ x = 2 ∨ x = 4)
    have hB2_anc : IsAncillary stableExtModel B2 :=
      stable_ancillary_fin_bool stableExtModel B2 fun b ↦ by
        cases b <;> norm_num [Fin.sum_univ_six, stableExtWeights, B2]
    have hB2 := hsub_sum B2 hB2_anc (fun k ↦ k = 0 ∨ k = 2 ∨ k = 4)
      (fun k ↦ by fin_cases k <;> simp [B2])
    simp only [Finset.filter_true] at hanc_a
    exact stableExt_no_proper_stable_subset S hS_ne hS_sub hanc_a hB1 hB2
  refine ⟨fun b ↦ if b then a 5 else a 0, fun x ↦ ?_⟩
  by_cases hx : x = 5
  · subst hx; simp [stableExtMaxAnc]
  · have hk : (⟨x.1, by omega⟩ : Fin 5).castSucc = x := Fin.ext rfl
    simpa [stableExtMaxAnc, hx, hk] using (hconst ⟨x.1, by omega⟩ 0)

/-- `stableExtNonStableAnc` is ancillary for `stableExtModel`, yet fails to be stable ancillary. -/
theorem not_isStableAncillary_stableExtNonStableAnc :
    IsAncillary stableExtModel stableExtNonStableAnc ∧
      ¬ IsStableAncillary stableExtModel stableExtNonStableAnc := by
  classical
  refine ⟨isAncillary_stableExtNonStableAnc, fun hstab ↦ ?_⟩
  have heq := congr_arg (fun r : PMF (Bool × Bool) ↦ r (true, true))
    ((hstab.pair_ancillary isAncillary_stableExtWitnessB) true false)
  rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype] at heq
  have hto := congr_arg ENNReal.toReal heq
  rw [ENNReal.toReal_sum (fun i _ ↦ by
      split_ifs <;> [exact ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by norm_num);
        exact ENNReal.zero_ne_top]),
    ENNReal.toReal_sum (fun i _ ↦ by
      split_ifs <;> [exact ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by norm_num);
        exact ENNReal.zero_ne_top]),
    Fin.sum_univ_six, Fin.sum_univ_six] at hto
  simp only [apply_ite ENNReal.toReal, ENNReal.toReal_zero, stableExtModel_toReal_apply] at hto
  norm_num [stableExtNonStableAnc, stableExtWitnessB, stableExtWeights] at hto

end ConcreteWitness

end Papers.arxiv_2406_05843
