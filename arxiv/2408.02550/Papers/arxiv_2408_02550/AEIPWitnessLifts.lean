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

public import Papers.arxiv_2408_02550.AEIPWitness

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# AEIP Cardinality Arithmetic, Uniformity, and Cycle Witness Lifts

Constructive product-space witness lifts for `predProd`, `predPow`, `predGesqrt`, `predLe`,
`predUnifK`, `predUnifLeK`, and `predCycs` over arbitrary finite discrete distributions `p : PMF Ω`.

## Main declarations

- `predProd_lift`, `predPow_lift`, `predGesqrt_lift`, `predLe_lift`,
  `predUnifK_lift`, `predUnifLeK_lift`, `predCycs_lift`.

## Source correspondence

- `ci-conexptime.tex`, Section 4.1 (`Preliminaries`) and
  Section 5: constructive witness completeness for $\mathrm{Prod}$,
  $\mathrm{Pow}_l$, $\mathrm{Gesqrt}$, $\mathrm{Le}$, $\mathrm{Unif}_k$, $\mathrm{Unif}'_k$,
  and $\mathrm{Cycs}$.

## Formalization Notes

None (in `Section 5`, line 1203 writes $V = U_1 + U_2 \bmod l$ in the constructive proof for
$\mathrm{Gesqrt}$, which we construct modulo $k = \mathrm{card}(Y)$).
-/

public section

namespace Papers.arxiv_2408_02550

open scoped BigOperators ENNReal NNReal
open InformationTheory

/-! ### Section 1: Product Projections and Coordinate Independence Helpers -/

section Helpers

private lemma uniformFintype_prod_fst {A B : Type*} [Fintype A] [Nonempty A] [Fintype B]
    [Nonempty B] :
    (PMF.uniformFintype (A × B)).map Prod.fst = PMF.uniformFintype A := by
  rw [← prodPMF_uniformFintype (α := A) (β := B), prodPMF_map_fst]

private lemma uniformFintype_prod_snd {A B : Type*} [Fintype A] [Nonempty A] [Fintype B]
    [Nonempty B] :
    (PMF.uniformFintype (A × B)).map Prod.snd = PMF.uniformFintype B := by
  rw [← prodPMF_uniformFintype (α := A) (β := B), prodPMF_map_snd]

private lemma prodPMF_map_snd_proj {Ω α α' : Type*} (p : PMF Ω) {q : PMF α} {q' : PMF α'}
    {π : α' → α} (hπ : q'.map π = q) :
    (prodPMF p q').map (fun z ↦ (z.1, π z.2)) = prodPMF p q := by
  rw [show (fun z : Ω × α' ↦ (z.1, π z.2)) = (fun z ↦ (id z.1, π z.2)) from rfl,
    prodPMF_map_prod, PMF.map_id, hπ]

private lemma prodPMF_assoc_map {Ω A B : Type*} [Fintype A] [Nonempty A]
    [Fintype B] [Nonempty B] (p : PMF Ω) :
    (prodPMF p (PMF.uniformFintype (A × B))).map (fun z ↦ ((z.1, z.2.1), z.2.2)) =
      prodPMF (prodPMF p (PMF.uniformFintype A)) (PMF.uniformFintype B) := by
  ext ⟨⟨ω, a⟩, b⟩
  rw [PMF.map_apply, tsum_eq_single (ω, (a, b))]
  · rw [ite_eq_left rfl, prodPMF_apply, prodPMF_apply, prodPMF_apply,
      PMF.uniformFintype_apply, PMF.uniformFintype_apply, PMF.uniformFintype_apply,
      Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv (by left; simp) (by left; simp), mul_assoc]
  · intro ⟨ω', a', b'⟩ hne
    have : ((ω, a), b) ≠ ((ω', a'), b') := fun h ↦ hne <| by
      obtain ⟨h1, rfl⟩ := Prod.mk.inj h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      rfl
    simp [this]

private lemma card_le_of_uniform_map {A C : Type*} [Fintype A] [Nonempty A] [Fintype C]
    [Nonempty C] {proj : A → C} (h : (PMF.uniformFintype A).map proj = PMF.uniformFintype C) :
    Fintype.card C ≤ Fintype.card A := by
  refine Fintype.card_le_of_surjective proj fun c ↦ ?_
  have hc : (PMF.uniformFintype C) c ≠ 0 := by simp [PMF.uniformFintype_apply]
  have hmem : c ∈ ((PMF.uniformFintype A).map proj).support := by
    rw [h]; exact (PMF.mem_support_iff _ c).2 hc
  obtain ⟨a, _, ha⟩ := (PMF.mem_support_map_iff proj (PMF.uniformFintype A) c).1 hmem
  exact ⟨a, ha⟩

private lemma card_prod_le_prod {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    [Nonempty B] : Fintype.card (Ω × A) ≤ Fintype.card (Ω × (A × B)) := by
  have hb : 0 < Fintype.card B := Fintype.card_pos
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, ← mul_assoc]
  exact Nat.le_mul_of_pos_right _ hb

private lemma card_prod_ge_card {Ω A : Type*} [Fintype Ω] [Fintype A] [Nonempty A] :
    Fintype.card Ω ≤ Fintype.card (Ω × A) := by
  have ha : 0 < Fintype.card A := Fintype.card_pos
  rw [Fintype.card_prod]
  exact Nat.le_mul_of_pos_right _ ha

private lemma card_prod_snd_le {Ω A : Type*} [Fintype Ω] [Fintype A] (p : PMF Ω) :
    Fintype.card A ≤ Fintype.card (Ω × A) := by
  obtain ⟨ω₀, _⟩ := p.support_nonempty
  have hω : 0 < Fintype.card Ω := Fintype.card_pos_iff.2 ⟨ω₀⟩
  rw [Fintype.card_prod]
  exact Nat.le_mul_of_pos_left _ hω

private lemma card_prod_factor_le {Ω A B C : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    [Fintype C] (h : Fintype.card C ≤ Fintype.card B) :
    Fintype.card ((Ω × A) × C) ≤ Fintype.card (Ω × (A × B)) := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)

private lemma supportCardRV_le_card_dom {Ω α : Type*} [Fintype Ω] (p : PMF Ω) (X : Ω → α) :
    supportCardRV p X ≤ Fintype.card Ω := by
  classical
  rw [supportCardRV_def]
  exact Finset.card_image_le.trans (Finset.card_le_univ _ |>.trans (by simp))

private lemma supportCardRV_uniformFintype {α : Type*} [Fintype α] [Nonempty α] :
    supportCardRV (PMF.uniformFintype α) id = Fintype.card α := by
  classical
  rw [supportCardRV_def, Finset.image_id]
  have hf : Finset.univ.filter (fun ω : α ↦ PMF.uniformFintype α ω ≠ 0) = Finset.univ :=
    Finset.filter_eq_self.2 fun a _ ↦ by simp [PMF.uniformFintype_apply]
  convert congrArg Finset.card hf
  simp

private lemma isUniformOnSupport_comp_inj_iff {Ω α β : Type*} {p : PMF Ω} {X : Ω → α}
    {f : α → β} (hf : Function.Injective f) :
    IsUniformOnSupport p (f ∘ X) ↔ IsUniformOnSupport p X := by
  have hmap : ∀ x : α, p.map (f ∘ X) (f x) = p.map X x := fun x ↦ by
    rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun ω ↦ ?_
    by_cases hω : x = X ω
    · simp [hω]
    · have hne : f x ≠ f (X ω) := fun h ↦ hω (hf h)
      simp [hω, hne]
  have hzero : ∀ y : β, (∀ x : α, f x ≠ y) → p.map (f ∘ X) y = 0 := fun y hy ↦ by
    rw [PMF.map_apply]
    have hne : ∀ ω : Ω, y ≠ f (X ω) := fun ω h ↦ hy (X ω) h.symm
    simp [hne]
  rw [isUniformOnSupport_def, isUniformOnSupport_def]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, fun x hx ↦ ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c, fun y hy ↦ ?_⟩⟩
  · rw [← hmap x]; exact hc (f x) (by rwa [hmap x])
  · by_cases hmem : ∃ x : α, f x = y
    · obtain ⟨x, rfl⟩ := hmem
      rw [hmap x] at hy ⊢; exact hc x hy
    · push Not at hmem
      exact absurd (hzero y hmem) hy

private lemma mutualInfoBits_pi_coord_prefix {Ω : Type*} (p : PMF Ω)
    {l : ℕ} {β : Fin l → Type*} [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)]
    (i : Fin l) :
    mutualInfoBits (prodPMF p (PMF.uniformFintype (∀ k, β k)))
      (fun z ↦ z.2 i) (fun z (j : Fin i.1) ↦ z.2 ⟨j.1, by have := i.isLt; omega⟩) = 0 := by
  classical
  have hi : i.1 < l := i.isLt
  let q := prodPMF p (PMF.uniformFintype (∀ k, β k))
  let R := {k : Fin l // k ≠ i ∧ ¬k.1 < i.1}
  let e : (∀ k : Fin l, β k) ≃
      β i × (∀ j : Fin i.1, β ⟨j.1, by omega⟩) × (∀ r : R, β r.1) :=
    { toFun := fun f ↦ (f i, fun j ↦ f ⟨j.1, by omega⟩, fun r ↦ f r.1)
      invFun := fun t k ↦
        if h1 : k = i then h1 ▸ t.1
        else if h2 : k.1 < i.1 then t.2.1 ⟨k.1, h2⟩
        else t.2.2 ⟨k, h1, h2⟩
      left_inv := fun f ↦ funext fun k ↦ by
        by_cases h1 : k = i
        · subst h1; simp
        · by_cases h2 : k.1 < i.1 <;> simp [h1, h2]
      right_inv := fun ⟨x, y, z⟩ ↦ Prod.ext (by simp) (Prod.ext
        (funext fun j ↦ by
          have hj1 : (⟨j.1, by omega⟩ : Fin l) ≠ i := fun h ↦ by
            have hfv := congrArg Fin.val h
            change j.1 = i.1 at hfv
            have hlt := j.isLt
            omega
          simp [hj1, j.isLt])
        (funext fun ⟨r, hr1, hr2⟩ ↦ by simp [hr1, hr2])) }
  have hpi : q.map (fun z ↦ (z.2 i, fun (j : Fin i.1) ↦ z.2 ⟨j.1, by omega⟩)) =
      PMF.uniformFintype (β i × (∀ j : Fin i.1, β ⟨j.1, by omega⟩)) := by
    let π : (β i × (∀ j : Fin i.1, β ⟨j.1, by omega⟩) × (∀ r : R, β r.1)) →
        (β i × (∀ j : Fin i.1, β ⟨j.1, by omega⟩)) := fun t ↦ (t.1, t.2.1)
    have hcomp : (fun z : Ω × (∀ k : Fin l, β k) ↦
          (z.2 i, fun (j : Fin i.1) ↦ z.2 ⟨j.1, by omega⟩)) = π ∘ e ∘ Prod.snd := rfl
    rw [hcomp, ← PMF.map_comp, ← PMF.map_comp, prodPMF_map_snd, uniformFintype_map_equiv e,
      ← prodPMF_uniformFintype, ← prodPMF_uniformFintype]
    rw [show π = (fun t ↦ (id t.1, Prod.fst t.2)) from rfl, prodPMF_map_prod,
      PMF.map_id, prodPMF_map_fst, prodPMF_uniformFintype]
  exact mutualInfoBits_uniform_prod_equiv hpi

private lemma castLE_uniform_and_card {Ω Aux₁ : Type*} [Fintype Ω] [Fintype Aux₁] [Nonempty Aux₁]
    {p : PMF Ω} {m : ℕ} [Nonempty (Fin m)] {π : Aux₁ → Fin m}
    (hm : (PMF.uniformFintype Aux₁).map π = PMF.uniformFintype (Fin m))
    (hle : m ≤ Fintype.card (Ω × Aux₁)) :
    let p₁ := prodPMF p (PMF.uniformFintype Aux₁)
    IsUniformOnSupport p₁ (fun z ↦ Fin.castLE hle (π z.2)) ∧
    supportCardRV p₁ (fun z ↦ Fin.castLE hle (π z.2)) = m := by
  intro p₁
  have hlaw : p₁.map (π ∘ Prod.snd) = PMF.uniformFintype (Fin m) := by
    rw [← PMF.map_comp, prodPMF_map_snd, hm]
  refine ⟨(isUniformOnSupport_comp_inj_iff (Fin.castLE_injective hle)).2 ?_, ?_⟩
  · change IsUniformOnSupport p₁ (π ∘ Prod.snd)
    rw [isUniformOnSupport_def, hlaw]
    exact ⟨(Fintype.card (Fin m) : ℝ≥0∞)⁻¹, fun _ _ ↦ by simp [PMF.uniformFintype_apply]⟩
  · change supportCardRV p₁ (Fin.castLE hle ∘ (π ∘ Prod.snd)) = m
    rw [supportCardRV_comp_inj_map p₁ _ (Fin.castLE_injective hle)]
    change supportCardRV p₁ ((id : Fin m → Fin m) ∘ (π ∘ Prod.snd)) = m
    rw [supportCardRV_comp_map hlaw id, supportCardRV_uniformFintype, Fintype.card_fin]

private lemma mkProdProj {Ω : Type*} {Aux₁ Aux₂ C : Type} [Fintype Ω] [Fintype Aux₁]
    [Nonempty Aux₁] [Fintype Aux₂] [Nonempty Aux₂] [Fintype C] [Nonempty C] (p : PMF Ω)
    (proj : Aux₂ → C)
    (hproj : (PMF.uniformFintype Aux₂).map proj = PMF.uniformFintype C) :
    let p₁ := prodPMF p (PMF.uniformFintype Aux₁)
    let p' := prodPMF p (PMF.uniformFintype (Aux₁ × Aux₂))
    let π : Ω × (Aux₁ × Aux₂) → (Ω × Aux₁) × C := fun z ↦ ((z.1, z.2.1), proj z.2.2)
    p'.map π = prodPMF p₁ (PMF.uniformFintype C) ∧
    Fintype.card ((Ω × Aux₁) × C) ≤ Fintype.card (Ω × (Aux₁ × Aux₂)) := by
  intro p₁ p' π
  refine ⟨?_, card_prod_factor_le (card_le_of_uniform_map hproj)⟩
  rw [show π = (fun z ↦ (z.1, proj z.2)) ∘ (fun z : Ω × (Aux₁ × Aux₂) ↦ ((z.1, z.2.1), z.2.2))
    from rfl, ← PMF.map_comp, prodPMF_assoc_map, prodPMF_map_snd_proj p₁ hproj]

end Helpers

/-! ### Section 2: Cardinality Arithmetic and Cycle Witness Lifts -/

section WitnessLifts

/-- Witness lift for `predProd`: any family of uniform variables `Y i` and uniform product `G`
of cardinality `∏ i, card(Y i)` lifts to satisfy `predProd` on a finite product space. -/
theorem predProd_lift {Ω : Type*} [Fintype Ω] {l : ℕ} {α : Fin l → Type*} [∀ i, Fintype (α i)]
    {β : Type*} [Fintype β] {p : PMF Ω} {Y : ∀ i : Fin l, Ω → α i} {G : Ω → β}
    (hY : ∀ i, IsUniformOnSupport p (Y i)) (hG : IsUniformOnSupport p G)
    (heq : supportCardRV p G = ∏ i : Fin l, supportCardRV p (Y i)) :
    ∃ (Aux : Type) (_ : Fintype Aux) (_ : Nonempty Aux),
      predProd (prodPMF p (PMF.uniformFintype Aux)) (fun i ↦ Y i ∘ Prod.fst) (G ∘ Prod.fst) := by
  classical
  let k : Fin l → ℕ := fun i ↦ supportCardRV p (Y i)
  have hk_pos : ∀ i, 0 < k i := fun i ↦ supportCardRV_pos p (Y i)
  let _ : ∀ i, Nonempty (Fin (k i)) := fun i ↦ Fin.pos_iff_nonempty.1 (hk_pos i)
  let _ : Nonempty (Fin (supportCardRV p G)) := Fin.pos_iff_nonempty.1 (supportCardRV_pos p G)
  let Aux₁ := ∀ i : Fin l, Fin (k i)
  let Ω₁ := Ω × Aux₁
  let p₁ := prodPMF p (PMF.uniformFintype Aux₁)
  have hcardAux₁ : Fintype.card Aux₁ = supportCardRV p G := by
    rw [heq, Fintype.card_pi]; exact Finset.prod_congr rfl fun i _ ↦ Fintype.card_fin (k i)
  let eAux₁ : Aux₁ ≃ Fin (supportCardRV p G) := Fintype.equivFinOfCardEq hcardAux₁
  have hleG : supportCardRV p G ≤ Fintype.card Ω₁ := by
    rw [← hcardAux₁]; exact card_prod_snd_le p
  have hle_i : ∀ i : Fin l, k i ≤ Fintype.card Ω₁ := fun i ↦ by
    have hki : k i ≤ ∏ j : Fin l, k j :=
      Finset.single_le_prod (fun j _ ↦ hk_pos j) (Finset.mem_univ i)
    exact hki.trans (heq.symm.trans_le hleG)
  let Z₀ : ∀ i : Fin l, Ω₁ → Fin (Fintype.card Ω₁) :=
    fun i z ↦ Fin.castLE (hle_i i) (z.2 i)
  let U₀ : Ω₁ → Fin (Fintype.card Ω₁) :=
    fun z ↦ Fin.castLE hleG (eAux₁ z.2)
  have hZ₀_spec : ∀ i, IsUniformOnSupport p₁ (Z₀ i) ∧ supportCardRV p₁ (Z₀ i) = k i := fun i ↦
    castLE_uniform_and_card (uniformFintype_pi_map_eval i) (hle_i i)
  have hZ₀_unif : ∀ i, IsUniformOnSupport p₁ (Z₀ i) := fun i ↦ (hZ₀_spec i).1
  have hZ₀_card : ∀ i, supportCardRV p₁ (Z₀ i) = supportCardRV p₁ (Y i ∘ Prod.fst) := fun i ↦ by
    rw [(hZ₀_spec i).2, supportCardRV_comp_map (prodPMF_map_fst p _) (Y i)]
  have hU₀_spec := castLE_uniform_and_card (p := p) (uniformFintype_map_equiv eAux₁) hleG
  have hU₀_unif : IsUniformOnSupport p₁ U₀ := hU₀_spec.1
  have hU₀_card : supportCardRV p₁ U₀ = supportCardRV p₁ (G ∘ Prod.fst) := by
    rw [hU₀_spec.2, supportCardRV_comp_map (prodPMF_map_fst p _) G]
  have hGU₀ := predUnifEq_lift
    ((isUniformOnSupport_comp_map (prodPMF_map_fst p (PMF.uniformFintype Aux₁)) G).2 hG)
    hU₀_unif hU₀_card.symm
  have hYZ₀ := fun i ↦ predUnifEq_lift
    ((isUniformOnSupport_comp_map (prodPMF_map_fst p (PMF.uniformFintype Aux₁)) (Y i)).2 (hY i))
    (hZ₀_unif i) (hZ₀_card i).symm
  let AuxG := Classical.choose hGU₀
  let _ : Fintype AuxG := Classical.choose (Classical.choose_spec hGU₀)
  let _ : Nonempty AuxG := Classical.choose (Classical.choose_spec (Classical.choose_spec hGU₀))
  have hGU_sat := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hGU₀))
  let AuxY : Fin l → Type := fun i ↦ Classical.choose (hYZ₀ i)
  let _ : ∀ i, Fintype (AuxY i) := fun i ↦ Classical.choose (Classical.choose_spec (hYZ₀ i))
  let _ : ∀ i, Nonempty (AuxY i) :=
    fun i ↦ Classical.choose (Classical.choose_spec (Classical.choose_spec (hYZ₀ i)))
  have hYZ_sat :=
    fun i ↦ Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hYZ₀ i)))
  let Aux₂ := AuxG × (∀ i : Fin l, AuxY i)
  let Aux := Aux₁ × Aux₂
  let p' := prodPMF p (PMF.uniformFintype Aux)
  let π₁ : Ω × Aux → Ω₁ := fun z ↦ (z.1, z.2.1)
  have hπ₁ : p'.map π₁ = p₁ := prodPMF_map_snd_proj p uniformFintype_prod_fst
  let πG : Ω × Aux → Ω₁ × AuxG := fun z ↦ ((z.1, z.2.1), z.2.2.1)
  have ⟨hπG, hcG⟩ := mkProdProj (Ω := Ω) (Aux₁ := Aux₁) (Aux₂ := Aux₂) p Prod.fst
    uniformFintype_prod_fst
  let πY : ∀ i : Fin l, Ω × Aux → Ω₁ × AuxY i := fun i z ↦ ((z.1, z.2.1), z.2.2.2 i)
  have hπY_all : ∀ i, p'.map (πY i) = prodPMF p₁ (PMF.uniformFintype (AuxY i)) ∧
      Fintype.card (Ω₁ × AuxY i) ≤ Fintype.card (Ω × Aux) := fun i ↦
    mkProdProj (Ω := Ω) (Aux₁ := Aux₁) (Aux₂ := Aux₂) p (fun x : Aux₂ ↦ x.2 i) (by
      rw [show (fun x : Aux₂ ↦ x.2 i) = (fun f ↦ f i) ∘ Prod.snd from rfl,
        ← PMF.map_comp, uniformFintype_prod_snd, uniformFintype_pi_map_eval])
  have hcard_p₁ : Fintype.card Ω₁ ≤ Fintype.card (Ω × Aux) := card_prod_le_prod
  let e' : Fin (Fintype.card Ω₁) → Fin (Fintype.card (Ω × Aux)) := Fin.castLE hcard_p₁
  have he' : Function.Injective e' := Fin.castLE_injective hcard_p₁
  have hUZ : condEntropyBits p₁ U₀ (fun ω₁ i ↦ Z₀ i ω₁) = 0 := by
    refine (condEntropyBits_eq_zero_iff_exists_fun p₁ U₀ (fun ω₁ i ↦ Z₀ i ω₁)).2 ?_
    refine ⟨fun f ↦ Fin.castLE hleG (eAux₁ fun i ↦
      if h : (f i).1 < k i then ⟨(f i).1, h⟩ else ⟨0, hk_pos i⟩), fun ω₁ _ ↦ ?_⟩
    dsimp only [U₀, Z₀]
    congr 1; congr 1; funext i
    simp
  have hZU : condEntropyBits p₁ (fun ω₁ i ↦ Z₀ i ω₁) U₀ = 0 := by
    refine (condEntropyBits_eq_zero_iff_exists_fun p₁ (fun ω₁ i ↦ Z₀ i ω₁) U₀).2 ?_
    refine ⟨fun u i ↦ Fin.castLE (hle_i i)
      (eAux₁.symm (if h : u.1 < supportCardRV p G then ⟨u.1, h⟩
        else ⟨0, supportCardRV_pos p G⟩) i), fun ω₁ _ ↦ ?_⟩
    funext i
    dsimp only [U₀, Z₀]
    simp [eAux₁.symm_apply_apply]
  have hZind : ∀ i : Fin l,
      mutualInfoBits p₁ (Z₀ i) (fun ω₁ (j : Fin i.1) ↦ Z₀ ⟨j.1, by omega⟩ ω₁) = 0 := fun i ↦ by
    have hi : i.1 < l := i.isLt
    have hinjL : Function.Injective (Fin.castLE (hle_i i)) := Fin.castLE_injective (hle_i i)
    have hinjR : Function.Injective (fun (f : ∀ j : Fin i.1, Fin (k ⟨j.1, by omega⟩))
        (j : Fin i.1) ↦ Fin.castLE (hle_i ⟨j.1, by omega⟩) (f j)) :=
      fun f₁ f₂ hf ↦ funext fun j ↦ Fin.castLE_injective _ (congrFun hf j)
    rw [mutualInfoBits_def]
    change condMutualInfoBits p₁ (Fin.castLE (hle_i i) ∘ fun z ↦ z.2 i)
      ((fun (f : ∀ j : Fin i.1, Fin (k ⟨j.1, by omega⟩)) (j : Fin i.1) ↦
        Fin.castLE (hle_i ⟨j.1, by omega⟩) (f j)) ∘
        fun ω₁ (j : Fin i.1) ↦ ω₁.2 ⟨j.1, by omega⟩) (fun _ ↦ ()) = 0
    rw [condMutualInfoBits_comp_inj_left p₁ (fun z ↦ z.2 i) _ _ hinjL,
      condMutualInfoBits_comp_inj_right p₁ (fun z ↦ z.2 i) _ _ hinjR, ← mutualInfoBits_def]
    exact mutualInfoBits_pi_coord_prefix p i
  refine ⟨Aux, inferInstance, inferInstance, ?_⟩
  rw [predProd_def]
  refine ⟨fun i ↦ e' ∘ Z₀ i ∘ π₁, e' ∘ U₀ ∘ π₁, fun i ↦ ?_, ?_, ?_, ?_, ?_, fun i ↦ ⟨?_, ?_⟩⟩
  · rw [supportCardRV_comp_inj_map p' (Z₀ i ∘ π₁) he', supportCardRV_comp_map hπ₁,
      hZ₀_card i, supportCardRV_comp_map (prodPMF_map_fst p (PMF.uniformFintype Aux₁)),
      supportCardRV_comp_map (prodPMF_map_fst p (PMF.uniformFintype Aux))]
  · rw [supportCardRV_comp_inj_map p' (U₀ ∘ π₁) he', supportCardRV_comp_map hπ₁, hU₀_card,
      supportCardRV_comp_map (prodPMF_map_fst p (PMF.uniformFintype Aux₁))]
    have hprod : (∏ i : Fin l, supportCardRV p' (Y i ∘ Prod.fst)) =
        ∏ i : Fin l, supportCardRV p (Y i) :=
      Finset.prod_congr rfl fun i _ ↦ supportCardRV_comp_map (prodPMF_map_fst p _) (Y i)
    rw [hprod, ← heq]
  · exact predUnifEq_comp_inj (predUnifEq_comp_map hπG hcG hGU_sat) Function.injective_id he'
  · have hpiZ : Function.Injective (fun (f : Fin l → Fin (Fintype.card Ω₁)) i ↦ e' (f i)) :=
      fun f₁ f₂ hf ↦ funext fun i ↦ he' (congrFun hf i)
    exact (condEntropyBits_comp_inj_left p' (U₀ ∘ π₁) _ he').2 <|
      (condEntropyBits_comp_inj_right p' (U₀ ∘ π₁) (fun ω' i ↦ Z₀ i (π₁ ω')) hpiZ).2 <|
      (condEntropyBits_comp_map_eq_zero hπ₁ U₀ (fun ω₁ i ↦ Z₀ i ω₁)).2 hUZ
  · have hpiZ : Function.Injective (fun (f : Fin l → Fin (Fintype.card Ω₁)) i ↦ e' (f i)) :=
      fun f₁ f₂ hf ↦ funext fun i ↦ he' (congrFun hf i)
    exact (condEntropyBits_comp_inj_left p' (fun ω' i ↦ Z₀ i (π₁ ω')) _ hpiZ).2 <|
      (condEntropyBits_comp_inj_right p' (fun ω' i ↦ Z₀ i (π₁ ω')) (U₀ ∘ π₁) he').2 <|
      (condEntropyBits_comp_map_eq_zero hπ₁ (fun ω₁ i ↦ Z₀ i ω₁) U₀).2 hZU
  · exact predUnifEq_comp_inj
      (predUnifEq_comp_map (hπY_all i).1 (hπY_all i).2 (hYZ_sat i)) Function.injective_id he'
  · have hpiZi : Function.Injective (fun (f : Fin i.1 → Fin (Fintype.card Ω₁)) j ↦ e' (f j)) :=
      fun f₁ f₂ hf ↦ funext fun j ↦ he' (congrFun hf j)
    rw [mutualInfoBits_def]
    refine (condMutualInfoBits_comp_inj_left p' (Z₀ i ∘ π₁) _ _ he').2 ?_
    refine (condMutualInfoBits_comp_inj_right p' (Z₀ i ∘ π₁)
      (fun ω' (j : Fin i.1) ↦ Z₀ ⟨j.1, by omega⟩ (π₁ ω')) _ hpiZi).2 ?_
    rw [← mutualInfoBits_def]
    exact (mutualInfoBits_comp_map_eq_zero hπ₁ (Z₀ i)
      (fun ω₁ (j : Fin i.1) ↦ Z₀ ⟨j.1, by omega⟩ ω₁)).2 (hZind i)

/-- Witness lift for `predPow`: any uniform `Y` and `G` with `card(G) = card(Y)^l` lift to
satisfy `predPow l`. -/
theorem predPow_lift {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β] {l : ℕ} {p : PMF Ω}
    {Y : Ω → α} {G : Ω → β} (hY : IsUniformOnSupport p Y) (hG : IsUniformOnSupport p G)
    (heq : supportCardRV p G = supportCardRV p Y ^ l) :
    ∃ (Aux : Type) (_ : Fintype Aux) (_ : Nonempty Aux),
      predPow l (prodPMF p (PMF.uniformFintype Aux)) (Y ∘ Prod.fst) (G ∘ Prod.fst) := by
  have heq' : supportCardRV p G = ∏ _ : Fin l, supportCardRV p Y := by
    rw [Finset.prod_const, Finset.card_fin]; exact heq
  obtain ⟨Aux, hF, hN, hP⟩ := predProd_lift (fun _ ↦ hY) hG heq'
  exact ⟨Aux, hF, hN, by simpa only [predPow_def] using hP⟩

/-- Witness lift for `predGesqrt`: any uniform `Y, G` with `card(Y) ∣ card(G)` and
`card(G) ≤ card(Y)^2` lifts to satisfy `predGesqrt`. -/
theorem predGesqrt_lift {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β] {p : PMF Ω}
    {Y : Ω → α} {G : Ω → β} (hY : IsUniformOnSupport p Y) (hG : IsUniformOnSupport p G)
    (hdvd : supportCardRV p Y ∣ supportCardRV p G)
    (hsq : supportCardRV p G ≤ supportCardRV p Y ^ 2) :
    ∃ (Aux : Type) (_ : Fintype Aux) (_ : Nonempty Aux),
      predGesqrt (prodPMF p (PMF.uniformFintype Aux)) (Y ∘ Prod.fst) (G ∘ Prod.fst) := by
  classical
  let k := supportCardRV p Y
  let g := supportCardRV p G
  let q := g / k
  have hk_pos : 0 < k := supportCardRV_pos p Y
  have hg_pos : 0 < g := supportCardRV_pos p G
  have hkq : k * q = g := Nat.mul_div_cancel' hdvd
  have hq_pos : 0 < q := by
    by_contra hq0
    have hqeq : q = 0 := Nat.eq_zero_of_not_pos hq0
    rw [hqeq, mul_zero] at hkq
    exact hg_pos.ne' hkq.symm
  have hqk : q ≤ k := by
    have hmul : k * q ≤ k * k := by rw [hkq, ← sq]; exact hsq
    exact Nat.le_of_mul_le_mul_left hmul hk_pos
  let _ : Nonempty (Fin k) := Fin.pos_iff_nonempty.1 hk_pos
  let _ : Nonempty (Fin q) := Fin.pos_iff_nonempty.1 hq_pos
  let _ : Nonempty (Fin g) := Fin.pos_iff_nonempty.1 hg_pos
  let _ : NeZero k := ⟨hk_pos.ne'⟩
  let Aux₁ := Fin k × Fin q
  let Ω₁ := Ω × Aux₁
  let p₁ := prodPMF p (PMF.uniformFintype Aux₁)
  have hle_k : k ≤ Fintype.card Ω₁ := by
    have := card_prod_snd_le p (A := Aux₁)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at this
    exact (Nat.le_mul_of_pos_right k hq_pos).trans this
  have hle_q : q ≤ Fintype.card Ω₁ := hqk.trans hle_k
  have hle_g : g ≤ Fintype.card Ω₁ := by
    have := card_prod_snd_le p (A := Aux₁)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hkq] at this
    exact this
  let ek : Fin k → Fin (Fintype.card Ω₁) := Fin.castLE hle_k
  let eq_ : Fin q → Fin (Fintype.card Ω₁) := Fin.castLE hle_q
  let eg : Fin g → Fin (Fintype.card Ω₁) := Fin.castLE hle_g
  let Z₀ : Ω₁ → Fin (Fintype.card Ω₁) := fun z ↦ ek z.2.1
  let W₀ : Ω₁ → Fin (Fintype.card Ω₁) := fun z ↦ eq_ z.2.2
  let eU : Aux₁ ≃ Fin g := finProdFinEquiv.trans (Fin.castOrderIso hkq).toEquiv
  let U₀ : Ω₁ → Fin (Fintype.card Ω₁) := fun z ↦ eg (eU z.2)
  let eV : Aux₁ ≃ Aux₁ :=
    { toFun := fun (a, b) ↦ (a + Fin.castLE hqk b, b)
      invFun := fun (v, b) ↦ (v - Fin.castLE hqk b, b)
      left_inv := fun (a, b) ↦ Prod.ext (add_sub_cancel_right a _) rfl
      right_inv := fun (v, b) ↦ Prod.ext (sub_add_cancel v _) rfl }
  let V₀ : Ω₁ → Fin (Fintype.card Ω₁) := fun z ↦ ek (Prod.fst (eV z.2))
  have ⟨hZ₀_u, hZ₀_c⟩ := castLE_uniform_and_card (p := p) (m := k) (π := Prod.fst)
    uniformFintype_prod_fst hle_k
  have ⟨hW₀_u, hW₀_c⟩ := castLE_uniform_and_card (p := p) (m := q) (π := Prod.snd)
    uniformFintype_prod_snd hle_q
  have ⟨hU₀_u, hU₀_c⟩ := castLE_uniform_and_card (p := p) (m := g) (π := eU)
    (uniformFintype_map_equiv eU) hle_g
  have hV_map : (PMF.uniformFintype Aux₁).map (Prod.fst ∘ eV) = PMF.uniformFintype (Fin k) := by
    rw [← PMF.map_comp, uniformFintype_map_equiv eV, uniformFintype_prod_fst]
  have ⟨hV₀_u, hV₀_c⟩ := castLE_uniform_and_card (p := p) (m := k) (π := Prod.fst ∘ eV)
    hV_map hle_k
  have hY_c : supportCardRV p₁ (Y ∘ Prod.fst) = k :=
    supportCardRV_comp_map (prodPMF_map_fst p (PMF.uniformFintype Aux₁)) Y
  have hG_c : supportCardRV p₁ (G ∘ Prod.fst) = g :=
    supportCardRV_comp_map (prodPMF_map_fst p (PMF.uniformFintype Aux₁)) G
  have hYZ := predUnifEq_lift ((isUniformOnSupport_comp_map (prodPMF_map_fst p _) Y).2 hY)
    hZ₀_u (hY_c.trans hZ₀_c.symm)
  have hWu := predUnif_lift hW₀_u
  have hGU := predUnifEq_lift ((isUniformOnSupport_comp_map (prodPMF_map_fst p _) G).2 hG)
    hU₀_u (hG_c.trans hU₀_c.symm)
  have hZV := predUnifEq_lift hZ₀_u hV₀_u (hZ₀_c.trans hV₀_c.symm)
  let AuxYZ := Classical.choose hYZ
  let _ : Fintype AuxYZ := Classical.choose (Classical.choose_spec hYZ)
  let _ : Nonempty AuxYZ := Classical.choose (Classical.choose_spec (Classical.choose_spec hYZ))
  have sYZ := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hYZ))
  let AuxW := Classical.choose hWu
  let _ : Fintype AuxW := Classical.choose (Classical.choose_spec hWu)
  let _ : Nonempty AuxW := Classical.choose (Classical.choose_spec (Classical.choose_spec hWu))
  have sW := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hWu))
  let AuxGU := Classical.choose hGU
  let _ : Fintype AuxGU := Classical.choose (Classical.choose_spec hGU)
  let _ : Nonempty AuxGU := Classical.choose (Classical.choose_spec (Classical.choose_spec hGU))
  have sGU := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hGU))
  let AuxZV := Classical.choose hZV
  let _ : Fintype AuxZV := Classical.choose (Classical.choose_spec hZV)
  let _ : Nonempty AuxZV := Classical.choose (Classical.choose_spec (Classical.choose_spec hZV))
  have sZV := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hZV))
  let Aux₂ := AuxYZ × AuxW × AuxGU × AuxZV
  let Aux := Aux₁ × Aux₂
  let p' := prodPMF p (PMF.uniformFintype Aux)
  let π₁ : Ω × Aux → Ω₁ := fun z ↦ (z.1, z.2.1)
  have hπ₁ : p'.map π₁ = p₁ := prodPMF_map_snd_proj p uniformFintype_prod_fst
  let πYZ : Ω × Aux → Ω₁ × AuxYZ := fun z ↦ ((z.1, z.2.1), z.2.2.1)
  have ⟨hπYZ, hcYZ⟩ := mkProdProj (Ω := Ω) (Aux₁ := Aux₁) (Aux₂ := Aux₂) p Prod.fst
    uniformFintype_prod_fst
  let πW : Ω × Aux → Ω₁ × AuxW := fun z ↦ ((z.1, z.2.1), z.2.2.2.1)
  have ⟨hπW, hcW⟩ := mkProdProj (Ω := Ω) (Aux₁ := Aux₁) (Aux₂ := Aux₂) p
    (fun x : Aux₂ ↦ x.2.1) (by
      rw [show (fun x : Aux₂ ↦ x.2.1) = Prod.fst ∘ Prod.snd from rfl, ← PMF.map_comp,
        uniformFintype_prod_snd, uniformFintype_prod_fst])
  let πGU : Ω × Aux → Ω₁ × AuxGU := fun z ↦ ((z.1, z.2.1), z.2.2.2.2.1)
  have ⟨hπGU, hcGU⟩ := mkProdProj (Ω := Ω) (Aux₁ := Aux₁) (Aux₂ := Aux₂) p
    (fun x : Aux₂ ↦ x.2.2.1) (by
      rw [show (fun x : Aux₂ ↦ x.2.2.1) = Prod.fst ∘ Prod.snd ∘ Prod.snd from rfl,
        ← PMF.map_comp, ← PMF.map_comp, uniformFintype_prod_snd, uniformFintype_prod_snd,
        uniformFintype_prod_fst])
  let πZV : Ω × Aux → Ω₁ × AuxZV := fun z ↦ ((z.1, z.2.1), z.2.2.2.2.2)
  have ⟨hπZV, hcZV⟩ := mkProdProj (Ω := Ω) (Aux₁ := Aux₁) (Aux₂ := Aux₂) p
    (fun x : Aux₂ ↦ x.2.2.2) (by
      rw [show (fun x : Aux₂ ↦ x.2.2.2) = Prod.snd ∘ Prod.snd ∘ Prod.snd from rfl,
        ← PMF.map_comp, ← PMF.map_comp, uniformFintype_prod_snd, uniformFintype_prod_snd,
        uniformFintype_prod_snd])
  have hWZ_ind : mutualInfoBits p₁ W₀ Z₀ = 0 := by
    rw [mutualInfoBits_def]
    change condMutualInfoBits p₁ (eq_ ∘ fun z ↦ z.2.2) (ek ∘ fun z ↦ z.2.1) (fun _ ↦ ()) = 0
    rw [condMutualInfoBits_comp_inj_left p₁ (fun z ↦ z.2.2) _ _ (Fin.castLE_injective hle_q),
      condMutualInfoBits_comp_inj_right p₁ (fun z ↦ z.2.2) (fun z ↦ z.2.1) _
        (Fin.castLE_injective hle_k), ← mutualInfoBits_def]
    refine mutualInfoBits_uniform_prod_equiv ?_
    change PMF.map (fun z : Ω₁ ↦ Equiv.prodComm (Fin k) (Fin q) z.2) p₁ =
      PMF.uniformFintype (Fin q × Fin k)
    rw [show (fun z : Ω₁ ↦ Equiv.prodComm (Fin k) (Fin q) z.2) =
        (Equiv.prodComm (Fin k) (Fin q)) ∘ Prod.snd from rfl,
      ← PMF.map_comp, prodPMF_map_snd, uniformFintype_map_equiv]
  have hUZW : condEntropyBits p₁ U₀ (fun ω₁ ↦ (Z₀ ω₁, W₀ ω₁)) = 0 :=
    (condEntropyBits_eq_zero_iff_exists_fun p₁ U₀ _).2
      ⟨fun (a, b) ↦ eg (eU
        (if ha : a.1 < k then ⟨a.1, ha⟩ else ⟨0, hk_pos⟩,
         if hb : b.1 < q then ⟨b.1, hb⟩ else ⟨0, hq_pos⟩)),
      fun ω₁ _ ↦ by dsimp only [U₀, Z₀, W₀, ek, eq_]; simp⟩
  have hZWU : condEntropyBits p₁ (fun ω₁ ↦ (Z₀ ω₁, W₀ ω₁)) U₀ = 0 :=
    (condEntropyBits_eq_zero_iff_exists_fun p₁ _ U₀).2
      ⟨fun u ↦ let x := eU.symm (if hu : u.1 < g then ⟨u.1, hu⟩ else ⟨0, hg_pos⟩);
        (ek x.1, eq_ x.2),
      fun ω₁ _ ↦ by
        dsimp only [U₀, Z₀, W₀, eg]
        simp [eU.symm_apply_apply]⟩
  have hUZV : condEntropyBits p₁ U₀ (fun ω₁ ↦ (Z₀ ω₁, V₀ ω₁)) = 0 := by
    let fk : Fin (Fintype.card Ω₁) → Fin k :=
      fun x ↦ if hx : x.1 < k then ⟨x.1, hx⟩ else ⟨0, hk_pos⟩
    let fq : Fin k → Fin q :=
      fun x ↦ if hx : x.1 < q then ⟨x.1, hx⟩ else ⟨0, hq_pos⟩
    have hfk : ∀ x : Fin k, fk (ek x) = x := fun x ↦ by
      have hlt : (ek x).1 < k := x.isLt
      change (if hx : (ek x).1 < k then ⟨(ek x).1, hx⟩ else ⟨0, hk_pos⟩) = x
      rw [dite_eq_left hlt]; exact Fin.ext rfl
    have hfq : ∀ x : Fin q, fq (Fin.castLE hqk x) = x := fun x ↦ by
      have hlt : (Fin.castLE hqk x).1 < q := x.isLt
      change (if hx : (Fin.castLE hqk x).1 < q then ⟨(Fin.castLE hqk x).1, hx⟩
        else ⟨0, hq_pos⟩) = x
      rw [dite_eq_left hlt]; exact Fin.ext rfl
    refine (condEntropyBits_eq_zero_iff_exists_fun p₁ U₀ _).2
      ⟨fun (za, va) ↦ eg (eU (fk za, fq (fk va - fk za))), fun ω₁ _ ↦ ?_⟩
    dsimp only [U₀, Z₀, V₀]
    have hfst : (eV ω₁.2).1 = ω₁.2.1 + Fin.castLE hqk ω₁.2.2 := rfl
    rw [hfk, hfk, hfst, add_sub_cancel_left, hfq]
  have hcard₁ : Fintype.card Ω₁ ≤ Fintype.card (Ω × Aux) := card_prod_le_prod
  let e' : Fin (Fintype.card Ω₁) → Fin (Fintype.card (Ω × Aux)) := Fin.castLE hcard₁
  have he' : Function.Injective e' := Fin.castLE_injective hcard₁
  have he2 : Function.Injective (Prod.map e' e') := he'.prodMap he'
  refine ⟨Aux, inferInstance, inferInstance, ?_⟩
  rw [predGesqrt_def]
  refine ⟨e' ∘ W₀ ∘ π₁, e' ∘ U₀ ∘ π₁, e' ∘ V₀ ∘ π₁, e' ∘ Z₀ ∘ π₁,
    ?_, ?_, ?_, ?_,
    predUnifEq_comp_inj (predUnifEq_comp_map hπYZ hcYZ sYZ) Function.injective_id he',
    predUnif_comp_inj (predUnif_comp_map hπW hcW sW) he',
    ?_,
    predUnifEq_comp_inj (predUnifEq_comp_map hπGU hcGU sGU) Function.injective_id he',
    ?_, ?_,
    predUnifEq_comp_inj (predUnifEq_comp_map hπZV hcZV sZV) he' he',
    ?_⟩
  · rw [supportCardRV_comp_inj_map p' _ he', supportCardRV_comp_map hπ₁]
    dsimp only [W₀, eq_]; rw [hW₀_c, supportCardRV_comp_map (prodPMF_map_fst p _)]
    exact (Nat.le_mul_of_pos_left q hk_pos).trans (le_of_eq hkq)
  · rw [supportCardRV_comp_inj_map p' _ he', supportCardRV_comp_map hπ₁]
    dsimp only [U₀, eg]; rw [hU₀_c, supportCardRV_comp_map (prodPMF_map_fst p _)]
  · rw [supportCardRV_comp_inj_map p' _ he', supportCardRV_comp_map hπ₁]
    change (supportCardRV p₁ fun z ↦ Fin.castLE hle_k ((Prod.fst ∘ ⇑eV) z.2)) ≤ _
    rw [hV₀_c, supportCardRV_comp_map (prodPMF_map_fst p _)]
  · rw [supportCardRV_comp_inj_map p' _ he', supportCardRV_comp_map hπ₁]
    dsimp only [Z₀, ek]; rw [hZ₀_c, supportCardRV_comp_map (prodPMF_map_fst p _)]
  · rw [mutualInfoBits_def,
      condMutualInfoBits_comp_inj_left p' (W₀ ∘ π₁) _ _ he',
      condMutualInfoBits_comp_inj_right p' (W₀ ∘ π₁) (Z₀ ∘ π₁) _ he', ← mutualInfoBits_def]
    exact (mutualInfoBits_comp_map_eq_zero hπ₁ W₀ Z₀).2 hWZ_ind
  · exact (condEntropyBits_comp_inj_left p' (U₀ ∘ π₁) _ he').2 <|
      (condEntropyBits_comp_inj_right p' (U₀ ∘ π₁) (fun z ↦ (Z₀ (π₁ z), W₀ (π₁ z))) he2).2 <|
      (condEntropyBits_comp_map_eq_zero hπ₁ U₀ (fun ω₁ ↦ (Z₀ ω₁, W₀ ω₁))).2 hUZW
  · exact (condEntropyBits_comp_inj_left p' (fun z ↦ (Z₀ (π₁ z), W₀ (π₁ z))) _ he2).2 <|
      (condEntropyBits_comp_inj_right p' (fun z ↦ (Z₀ (π₁ z), W₀ (π₁ z))) (U₀ ∘ π₁) he').2 <|
      (condEntropyBits_comp_map_eq_zero hπ₁ (fun ω₁ ↦ (Z₀ ω₁, W₀ ω₁)) U₀).2 hZWU
  · exact (condEntropyBits_comp_inj_left p' (U₀ ∘ π₁) _ he').2 <|
      (condEntropyBits_comp_inj_right p' (U₀ ∘ π₁) (fun z ↦ (Z₀ (π₁ z), V₀ (π₁ z))) he2).2 <|
      (condEntropyBits_comp_map_eq_zero hπ₁ U₀ (fun ω₁ ↦ (Z₀ ω₁, V₀ ω₁))).2 hUZV

/-- Witness lift for `predLe`: any uniform `Y, Z` with `card(Y) ≤ card(Z)` lift to satisfy
`predLe`. -/
theorem predLe_lift {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β] {p : PMF Ω}
    {Y : Ω → α} {Z : Ω → β} (hY : IsUniformOnSupport p Y) (hZ : IsUniformOnSupport p Z)
    (hle : supportCardRV p Y ≤ supportCardRV p Z) :
    ∃ (Aux : Type) (_ : Fintype Aux) (_ : Nonempty Aux),
      predLe (prodPMF p (PMF.uniformFintype Aux)) (Y ∘ Prod.fst) (Z ∘ Prod.fst) := by
  classical
  let kY := supportCardRV p Y
  let kZ := supportCardRV p Z
  have hkY : 0 < kY := supportCardRV_pos p Y
  have hkZ : 0 < kZ := supportCardRV_pos p Z
  let _ : Nonempty (Fin kY) := Fin.pos_iff_nonempty.1 hkY
  let _ : Nonempty (Fin kZ) := Fin.pos_iff_nonempty.1 hkZ
  let _ : Nonempty (Fin (kY * kZ)) := Fin.pos_iff_nonempty.1 (mul_pos hkY hkZ)
  let Aux₁ := Fin kY × Fin kZ
  let Ω₁ := Ω × Aux₁
  let p₁ := prodPMF p (PMF.uniformFintype Aux₁)
  have hle_prod : kY * kZ ≤ Fintype.card Ω₁ := by
    have := card_prod_snd_le p (A := Aux₁)
    rwa [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at this
  let U₀ : Ω₁ → Fin (Fintype.card Ω₁) := fun z ↦ Fin.castLE hle_prod (finProdFinEquiv z.2)
  have ⟨hU₀_u, hU₀_c⟩ := castLE_uniform_and_card (p := p) (m := kY * kZ)
    (π := finProdFinEquiv) (uniformFintype_map_equiv finProdFinEquiv) hle_prod
  let f : Fin 2 → Ω₁ → α ⊕ β :=
    fun i ↦ if i.1 = 0 then Sum.inl ∘ (Y ∘ Prod.fst) else Sum.inr ∘ (Z ∘ Prod.fst)
  have hf_u : ∀ i, IsUniformOnSupport p₁ (f i) := fun i ↦ by
    fin_cases i
    · change IsUniformOnSupport p₁ (Sum.inl ∘ (Y ∘ Prod.fst))
      exact (isUniformOnSupport_comp_inj_iff Sum.inl_injective).2
        ((isUniformOnSupport_comp_map (prodPMF_map_fst p _) Y).2 hY)
    · change IsUniformOnSupport p₁ (Sum.inr ∘ (Z ∘ Prod.fst))
      exact (isUniformOnSupport_comp_inj_iff Sum.inr_injective).2
        ((isUniformOnSupport_comp_map (prodPMF_map_fst p _) Z).2 hZ)
  have hf_c : supportCardRV p₁ U₀ = ∏ i : Fin 2, supportCardRV p₁ (f i) := by
    dsimp only [U₀]
    rw [hU₀_c, Fin.prod_univ_two]
    have h0 : supportCardRV p₁ (f 0) = kY := by
      change supportCardRV p₁ (Sum.inl ∘ (Y ∘ Prod.fst)) = kY
      rw [supportCardRV_comp_inj_map p₁ _ Sum.inl_injective,
        supportCardRV_comp_map (prodPMF_map_fst p _) Y]
    have h1 : supportCardRV p₁ (f 1) = kZ := by
      change supportCardRV p₁ (Sum.inr ∘ (Z ∘ Prod.fst)) = kZ
      rw [supportCardRV_comp_inj_map p₁ _ Sum.inr_injective,
        supportCardRV_comp_map (prodPMF_map_fst p _) Z]
    rw [h0, h1]
  have hP := predProd_lift hf_u hU₀_u hf_c
  have hZ_u : IsUniformOnSupport p₁ (Z ∘ Prod.fst) :=
    (isUniformOnSupport_comp_map (prodPMF_map_fst p _) Z).2 hZ
  have hZ_c : supportCardRV p₁ (Z ∘ Prod.fst) = kZ :=
    supportCardRV_comp_map (prodPMF_map_fst p _) Z
  have hG := predGesqrt_lift hZ_u hU₀_u
    (by rw [hZ_c, hU₀_c]; exact dvd_mul_left kZ kY)
    (by rw [hZ_c, hU₀_c, sq]; exact Nat.mul_le_mul_right kZ hle)
  let AuxP := Classical.choose hP
  let _ : Fintype AuxP := Classical.choose (Classical.choose_spec hP)
  let _ : Nonempty AuxP := Classical.choose (Classical.choose_spec (Classical.choose_spec hP))
  have sP := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hP))
  let AuxG := Classical.choose hG
  let _ : Fintype AuxG := Classical.choose (Classical.choose_spec hG)
  let _ : Nonempty AuxG := Classical.choose (Classical.choose_spec (Classical.choose_spec hG))
  have sG := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hG))
  let Aux₂ := AuxP × AuxG
  let Aux := Aux₁ × Aux₂
  let p' := prodPMF p (PMF.uniformFintype Aux)
  let π₁ : Ω × Aux → Ω₁ := fun z ↦ (z.1, z.2.1)
  have hπ₁ : p'.map π₁ = p₁ := prodPMF_map_snd_proj p uniformFintype_prod_fst
  let πP : Ω × Aux → Ω₁ × AuxP := fun z ↦ ((z.1, z.2.1), z.2.2.1)
  have ⟨hπP, hcP⟩ := mkProdProj (Ω := Ω) (Aux₁ := Aux₁) (Aux₂ := Aux₂) p Prod.fst
    uniformFintype_prod_fst
  let πG : Ω × Aux → Ω₁ × AuxG := fun z ↦ ((z.1, z.2.1), z.2.2.2)
  have ⟨hπG, hcG⟩ := mkProdProj (Ω := Ω) (Aux₁ := Aux₁) (Aux₂ := Aux₂) p Prod.snd
    uniformFintype_prod_snd
  have hcard₁ : Fintype.card Ω₁ ≤ Fintype.card (Ω × Aux) := card_prod_le_prod
  let e' : Fin (Fintype.card Ω₁) → Fin (Fintype.card (Ω × Aux)) := Fin.castLE hcard₁
  have he' : Function.Injective e' := Fin.castLE_injective hcard₁
  refine ⟨Aux, inferInstance, inferInstance, ?_⟩
  rw [predLe_def]
  refine ⟨e' ∘ U₀ ∘ π₁, ?_, ?_, ?_⟩
  · rw [supportCardRV_comp_inj_map p' _ he', supportCardRV_comp_map hπ₁]
    dsimp only [U₀]; rw [hU₀_c, supportCardRV_comp_map (prodPMF_map_fst p _) Y,
      supportCardRV_comp_map (prodPMF_map_fst p _) Z]
  · have hp' := predProd_comp_inj (predProd_comp_map hπP hcP sP) (fun _ ↦ Function.injective_id) he'
    have hfun : (fun i : Fin 2 ↦ id ∘ (f i ∘ Prod.fst) ∘ πP) =
        fun i : Fin 2 ↦ if i.1 = 0 then Sum.inl ∘ (Y ∘ Prod.fst) else Sum.inr ∘ (Z ∘ Prod.fst) := by
      ext i z; fin_cases i <;> rfl
    rwa [hfun] at hp'
  · exact predGesqrt_comp_inj (predGesqrt_comp_map hπG hcG sG) Function.injective_id he'

/-- Witness lift for `predUnifK`: given `B ~ Unif(2)` and `Y ~ Unif(k)` matching `rk, rk1`,
`predUnifK p' (B ∘ fst) k rk rk1 (Y ∘ fst)` holds on a product extension. -/
theorem predUnifK_lift {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β] {p : PMF Ω}
    {B : Ω → β} (hB : IsUniformOnSupport p B) (hBc : supportCardRV p B = 2)
    (k : ℕ) (rk : UnifRatParams k) (rk1 : UnifRatParams (k + 1)) {Y : Ω → α}
    (hY : IsUniformOnSupport p Y) (hYc : supportCardRV p Y = k) :
    ∃ (Aux : Type) (_ : Fintype Aux) (_ : Nonempty Aux),
      predUnifK (prodPMF p (PMF.uniformFintype Aux)) (B ∘ Prod.fst) k rk rk1 (Y ∘ Prod.fst) := by
  classical
  have hk_pos : 0 < k := hYc ▸ supportCardRV_pos p Y
  let _ : Nonempty (Fin 2) := ⟨⟨0, by decide⟩⟩
  let _ : Nonempty (Fin (2 ^ rk.p)) := Fin.pos_iff_nonempty.1 (by positivity)
  let _ : Nonempty (Fin (2 ^ rk1.p)) := Fin.pos_iff_nonempty.1 (by positivity)
  let _ : Nonempty (Fin (k ^ rk.q)) := Fin.pos_iff_nonempty.1 (pow_pos hk_pos _)
  let _ : Nonempty (Fin (k ^ rk1.q)) := Fin.pos_iff_nonempty.1 (pow_pos hk_pos _)
  let Aux₁ := Fin 2 × Fin (2 ^ rk.p) × Fin (2 ^ rk1.p) × Fin (k ^ rk.q) × Fin (k ^ rk1.q)
  let Ω₁ := Ω × Aux₁
  let p₁ := prodPMF p (PMF.uniformFintype Aux₁)
  have hcA1 := card_prod_snd_le p (A := Aux₁)
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin] at hcA1
  have h2_le : 2 ≤ Fintype.card Ω₁ :=
    (Nat.le_mul_of_pos_right 2 (by positivity)).trans hcA1
  have hV1_le : 2 ^ rk.p ≤ Fintype.card Ω₁ :=
    ((Nat.le_mul_of_pos_right _ (by positivity)).trans (Nat.le_mul_of_pos_left _ (by decide))).trans
      hcA1
  have hV2_le : 2 ^ rk1.p ≤ Fintype.card Ω₁ :=
    (((Nat.le_mul_of_pos_right _ (by positivity)).trans
      (Nat.le_mul_of_pos_left _ (by positivity))).trans
      (Nat.le_mul_of_pos_left _ (by decide))).trans hcA1
  have hW1_le : k ^ rk.q ≤ Fintype.card Ω₁ :=
    ((((Nat.le_mul_of_pos_right _ (pow_pos hk_pos _)).trans
      (Nat.le_mul_of_pos_left _ (by positivity))).trans
      (Nat.le_mul_of_pos_left _ (by positivity))).trans
      (Nat.le_mul_of_pos_left _ (by decide))).trans hcA1
  have hW2_le : k ^ rk1.q ≤ Fintype.card Ω₁ :=
    ((((Nat.le_mul_of_pos_left _ (pow_pos hk_pos _)).trans
      (Nat.le_mul_of_pos_left _ (by positivity))).trans
      (Nat.le_mul_of_pos_left _ (by positivity))).trans
      (Nat.le_mul_of_pos_left _ (by decide))).trans hcA1
  let U₀ : Ω₁ → Fin (Fintype.card Ω₁) := fun z ↦ Fin.castLE h2_le z.2.1
  let V₁₀ : Ω₁ → Fin (Fintype.card Ω₁) := fun z ↦ Fin.castLE hV1_le z.2.2.1
  let V₂₀ : Ω₁ → Fin (Fintype.card Ω₁) := fun z ↦ Fin.castLE hV2_le z.2.2.2.1
  let W₁₀ : Ω₁ → Fin (Fintype.card Ω₁) := fun z ↦ Fin.castLE hW1_le z.2.2.2.2.1
  let W₂₀ : Ω₁ → Fin (Fintype.card Ω₁) := fun z ↦ Fin.castLE hW2_le z.2.2.2.2.2
  have ⟨hUu, hUc⟩ := castLE_uniform_and_card (p := p) (m := 2) (π := Prod.fst)
    uniformFintype_prod_fst h2_le
  have ⟨hV1u, hV1c⟩ := castLE_uniform_and_card (p := p) (m := 2 ^ rk.p)
    (π := fun x : Aux₁ ↦ x.2.1) (by
      rw [show (fun x : Aux₁ ↦ x.2.1) = Prod.fst ∘ Prod.snd from rfl, ← PMF.map_comp,
        uniformFintype_prod_snd, uniformFintype_prod_fst]) hV1_le
  have ⟨hV2u, hV2c⟩ := castLE_uniform_and_card (p := p) (m := 2 ^ rk1.p)
    (π := fun x : Aux₁ ↦ x.2.2.1) (by
      rw [show (fun x : Aux₁ ↦ x.2.2.1) = Prod.fst ∘ Prod.snd ∘ Prod.snd from rfl,
        ← PMF.map_comp, ← PMF.map_comp, uniformFintype_prod_snd, uniformFintype_prod_snd,
        uniformFintype_prod_fst]) hV2_le
  have ⟨hW1u, hW1c⟩ := castLE_uniform_and_card (p := p) (m := k ^ rk.q)
    (π := fun x : Aux₁ ↦ x.2.2.2.1) (by
      rw [show (fun x : Aux₁ ↦ x.2.2.2.1) = Prod.fst ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd from rfl,
        ← PMF.map_comp, ← PMF.map_comp, ← PMF.map_comp, uniformFintype_prod_snd,
        uniformFintype_prod_snd, uniformFintype_prod_snd, uniformFintype_prod_fst]) hW1_le
  have ⟨hW2u, hW2c⟩ := castLE_uniform_and_card (p := p) (m := k ^ rk1.q)
    (π := fun x : Aux₁ ↦ x.2.2.2.2) (by
      rw [show (fun x : Aux₁ ↦ x.2.2.2.2) = Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd from rfl,
        ← PMF.map_comp, ← PMF.map_comp, ← PMF.map_comp, uniformFintype_prod_snd,
        uniformFintype_prod_snd, uniformFintype_prod_snd, uniformFintype_prod_snd]) hW2_le
  have hB₁_u : IsUniformOnSupport p₁ (B ∘ Prod.fst) :=
    (isUniformOnSupport_comp_map (prodPMF_map_fst p _) B).2 hB
  have hB₁_c : supportCardRV p₁ (B ∘ Prod.fst) = 2 := by
    rw [supportCardRV_comp_map (prodPMF_map_fst p _) B, hBc]
  have hY₁_u : IsUniformOnSupport p₁ (Y ∘ Prod.fst) :=
    (isUniformOnSupport_comp_map (prodPMF_map_fst p _) Y).2 hY
  have hY₁_c : supportCardRV p₁ (Y ∘ Prod.fst) = k := by
    rw [supportCardRV_comp_map (prodPMF_map_fst p _) Y, hYc]
  have gUB := predUnifEq_lift hUu hB₁_u (hUc.trans hB₁_c.symm)
  have gY := predUnif_lift hY₁_u
  have gPV1 := predPow_lift (l := rk.p) hUu hV1u (by rw [hV1c, hUc])
  have gPW1 := predPow_lift (l := rk.q) hY₁_u hW1u (by rw [hW1c, hY₁_c])
  have gLe1 := predLe_lift hV1u hW1u (by rw [hV1c, hW1c]; exact rk.upper_lt.le)
  have gPV2 := predPow_lift (l := rk1.p) hUu hV2u (by rw [hV2c, hUc])
  have gPW2 := predPow_lift (l := rk1.q) hY₁_u hW2u (by rw [hW2c, hY₁_c])
  have gLe2 := predLe_lift hW2u hV2u (by
    rw [hW2c, hV2c]; have := rk1.lower_lt; simp only [Nat.add_sub_cancel] at this; exact this.le)
  let A_UB := Classical.choose gUB
  let _ : Fintype A_UB := Classical.choose (Classical.choose_spec gUB)
  let _ : Nonempty A_UB := Classical.choose (Classical.choose_spec (Classical.choose_spec gUB))
  have sUB := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec gUB))
  let A_Y := Classical.choose gY
  let _ : Fintype A_Y := Classical.choose (Classical.choose_spec gY)
  let _ : Nonempty A_Y := Classical.choose (Classical.choose_spec (Classical.choose_spec gY))
  have sY := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec gY))
  let A_PV1 := Classical.choose gPV1
  let _ : Fintype A_PV1 := Classical.choose (Classical.choose_spec gPV1)
  let _ : Nonempty A_PV1 := Classical.choose (Classical.choose_spec (Classical.choose_spec gPV1))
  have sPV1 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec gPV1))
  let A_PW1 := Classical.choose gPW1
  let _ : Fintype A_PW1 := Classical.choose (Classical.choose_spec gPW1)
  let _ : Nonempty A_PW1 := Classical.choose (Classical.choose_spec (Classical.choose_spec gPW1))
  have sPW1 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec gPW1))
  let A_Le1 := Classical.choose gLe1
  let _ : Fintype A_Le1 := Classical.choose (Classical.choose_spec gLe1)
  let _ : Nonempty A_Le1 := Classical.choose (Classical.choose_spec (Classical.choose_spec gLe1))
  have sLe1 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec gLe1))
  let A_PV2 := Classical.choose gPV2
  let _ : Fintype A_PV2 := Classical.choose (Classical.choose_spec gPV2)
  let _ : Nonempty A_PV2 := Classical.choose (Classical.choose_spec (Classical.choose_spec gPV2))
  have sPV2 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec gPV2))
  let A_PW2 := Classical.choose gPW2
  let _ : Fintype A_PW2 := Classical.choose (Classical.choose_spec gPW2)
  let _ : Nonempty A_PW2 := Classical.choose (Classical.choose_spec (Classical.choose_spec gPW2))
  have sPW2 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec gPW2))
  let A_Le2 := Classical.choose gLe2
  let _ : Fintype A_Le2 := Classical.choose (Classical.choose_spec gLe2)
  let _ : Nonempty A_Le2 := Classical.choose (Classical.choose_spec (Classical.choose_spec gLe2))
  have sLe2 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec gLe2))
  let Aux₂ := A_UB × A_Y × A_PV1 × A_PW1 × A_Le1 × A_PV2 × A_PW2 × A_Le2
  let Aux := Aux₁ × Aux₂
  let p' := prodPMF p (PMF.uniformFintype Aux)
  let π₁ : Ω × Aux → Ω₁ := fun z ↦ (z.1, z.2.1)
  have hπ₁ : p'.map π₁ = p₁ := prodPMF_map_snd_proj p uniformFintype_prod_fst
  let πUB : Ω × Aux → Ω₁ × A_UB := fun z ↦ ((z.1, z.2.1), z.2.2.1)
  have ⟨hπUB, hcUB⟩ := mkProdProj (Ω := Ω) (Aux₁ := Aux₁) (Aux₂ := Aux₂) p Prod.fst
    uniformFintype_prod_fst
  let πY : Ω × Aux → Ω₁ × A_Y := fun z ↦ ((z.1, z.2.1), z.2.2.2.1)
  have ⟨hπY, hcY⟩ := mkProdProj (Ω := Ω) (Aux₁ := Aux₁) (Aux₂ := Aux₂) p
    (fun a : Aux₂ ↦ a.2.1) (by
      rw [show (fun a : Aux₂ ↦ a.2.1) = Prod.fst ∘ Prod.snd from rfl, ← PMF.map_comp,
        uniformFintype_prod_snd, uniformFintype_prod_fst])
  let πPV1 : Ω × Aux → Ω₁ × A_PV1 := fun z ↦ ((z.1, z.2.1), z.2.2.2.2.1)
  have ⟨hπPV1, hcPV1⟩ := mkProdProj (Ω := Ω) (Aux₁ := Aux₁) (Aux₂ := Aux₂) p
    (fun a : Aux₂ ↦ a.2.2.1) (by
      rw [show (fun a : Aux₂ ↦ a.2.2.1) = Prod.fst ∘ Prod.snd ∘ Prod.snd from rfl,
        ← PMF.map_comp, ← PMF.map_comp, uniformFintype_prod_snd, uniformFintype_prod_snd,
        uniformFintype_prod_fst])
  let πPW1 : Ω × Aux → Ω₁ × A_PW1 := fun z ↦ ((z.1, z.2.1), z.2.2.2.2.2.1)
  have ⟨hπPW1, hcPW1⟩ := mkProdProj (Ω := Ω) (Aux₁ := Aux₁) (Aux₂ := Aux₂) p
    (fun a : Aux₂ ↦ a.2.2.2.1) (by
      rw [show (fun a : Aux₂ ↦ a.2.2.2.1) = Prod.fst ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd from rfl,
        ← PMF.map_comp, ← PMF.map_comp, ← PMF.map_comp, uniformFintype_prod_snd,
        uniformFintype_prod_snd, uniformFintype_prod_snd, uniformFintype_prod_fst])
  let πLe1 : Ω × Aux → Ω₁ × A_Le1 := fun z ↦ ((z.1, z.2.1), z.2.2.2.2.2.2.1)
  have ⟨hπLe1, hcLe1⟩ := mkProdProj (Ω := Ω) (Aux₁ := Aux₁) (Aux₂ := Aux₂) p
    (fun a : Aux₂ ↦ a.2.2.2.2.1) (by
      rw [show (fun a : Aux₂ ↦ a.2.2.2.2.1) =
          Prod.fst ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd from rfl,
        ← PMF.map_comp, ← PMF.map_comp, ← PMF.map_comp, ← PMF.map_comp,
        uniformFintype_prod_snd, uniformFintype_prod_snd, uniformFintype_prod_snd,
        uniformFintype_prod_snd, uniformFintype_prod_fst])
  let πPV2 : Ω × Aux → Ω₁ × A_PV2 := fun z ↦ ((z.1, z.2.1), z.2.2.2.2.2.2.2.1)
  have ⟨hπPV2, hcPV2⟩ := mkProdProj (Ω := Ω) (Aux₁ := Aux₁) (Aux₂ := Aux₂) p
    (fun a : Aux₂ ↦ a.2.2.2.2.2.1) (by
      rw [show (fun a : Aux₂ ↦ a.2.2.2.2.2.1) =
          Prod.fst ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd from rfl,
        ← PMF.map_comp, ← PMF.map_comp, ← PMF.map_comp, ← PMF.map_comp, ← PMF.map_comp,
        uniformFintype_prod_snd, uniformFintype_prod_snd, uniformFintype_prod_snd,
        uniformFintype_prod_snd, uniformFintype_prod_snd, uniformFintype_prod_fst])
  let πPW2 : Ω × Aux → Ω₁ × A_PW2 := fun z ↦ ((z.1, z.2.1), z.2.2.2.2.2.2.2.2.1)
  have ⟨hπPW2, hcPW2⟩ := mkProdProj (Ω := Ω) (Aux₁ := Aux₁) (Aux₂ := Aux₂) p
    (fun a : Aux₂ ↦ a.2.2.2.2.2.2.1) (by
      rw [show (fun a : Aux₂ ↦ a.2.2.2.2.2.2.1) =
          Prod.fst ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd from rfl,
        ← PMF.map_comp, ← PMF.map_comp, ← PMF.map_comp, ← PMF.map_comp, ← PMF.map_comp,
        ← PMF.map_comp, uniformFintype_prod_snd, uniformFintype_prod_snd, uniformFintype_prod_snd,
        uniformFintype_prod_snd, uniformFintype_prod_snd, uniformFintype_prod_snd,
        uniformFintype_prod_fst])
  let πLe2 : Ω × Aux → Ω₁ × A_Le2 := fun z ↦ ((z.1, z.2.1), z.2.2.2.2.2.2.2.2.2)
  have ⟨hπLe2, hcLe2⟩ := mkProdProj (Ω := Ω) (Aux₁ := Aux₁) (Aux₂ := Aux₂) p
    (fun a : Aux₂ ↦ a.2.2.2.2.2.2.2) (by
      rw [show (fun a : Aux₂ ↦ a.2.2.2.2.2.2.2) =
          Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd from rfl,
        ← PMF.map_comp, ← PMF.map_comp, ← PMF.map_comp, ← PMF.map_comp, ← PMF.map_comp,
        ← PMF.map_comp, uniformFintype_prod_snd, uniformFintype_prod_snd, uniformFintype_prod_snd,
        uniformFintype_prod_snd, uniformFintype_prod_snd, uniformFintype_prod_snd,
        uniformFintype_prod_snd])
  have hcard₁ : Fintype.card Ω₁ ≤ Fintype.card (Ω × Aux) := card_prod_le_prod
  let e' : Fin (Fintype.card Ω₁) → Fin (Fintype.card (Ω × Aux)) := Fin.castLE hcard₁
  have he' : Function.Injective e' := Fin.castLE_injective hcard₁
  refine ⟨Aux, inferInstance, inferInstance, ?_⟩
  rw [predUnifK_def]
  refine ⟨e' ∘ U₀ ∘ π₁, e' ∘ V₁₀ ∘ π₁, e' ∘ V₂₀ ∘ π₁, e' ∘ W₁₀ ∘ π₁, e' ∘ W₂₀ ∘ π₁,
    ?_, ?_, ?_, ?_, ?_,
    predUnifEq_comp_inj (predUnifEq_comp_map hπUB hcUB sUB) he' Function.injective_id,
    predUnif_comp_map hπY hcY sY,
    predPow_comp_inj (predPow_comp_map hπPV1 hcPV1 sPV1) he' he',
    predPow_comp_inj (predPow_comp_map hπPW1 hcPW1 sPW1) Function.injective_id he',
    predLe_comp_inj (predLe_comp_map hπLe1 hcLe1 sLe1) he' he',
    predPow_comp_inj (predPow_comp_map hπPV2 hcPV2 sPV2) he' he',
    predPow_comp_inj (predPow_comp_map hπPW2 hcPW2 sPW2) Function.injective_id he',
    predLe_comp_inj (predLe_comp_map hπLe2 hcLe2 sLe2) he' he'⟩
  · rw [supportCardRV_comp_inj_map p' _ he', supportCardRV_comp_map hπ₁]
    dsimp only [U₀]; rw [hUc]
  · rw [supportCardRV_comp_inj_map p' _ he', supportCardRV_comp_map hπ₁]
    dsimp only [V₁₀]; rw [hV1c]
  · rw [supportCardRV_comp_inj_map p' _ he', supportCardRV_comp_map hπ₁]
    dsimp only [V₂₀]; rw [hV2c]
  · rw [supportCardRV_comp_inj_map p' _ he', supportCardRV_comp_map hπ₁]
    dsimp only [W₁₀]; rw [hW1c, supportCardRV_comp_map (prodPMF_map_fst p _) Y, hYc]
  · rw [supportCardRV_comp_inj_map p' _ he', supportCardRV_comp_map hπ₁]
    dsimp only [W₂₀]; rw [hW2c, supportCardRV_comp_map (prodPMF_map_fst p _) Y, hYc]

/-- Witness lift for `predUnifLeK`: given `B ~ Unif(2)` and `Y ~ Unif(k')` with `k' ≤ k`,
`predUnifLeK p' (B ∘ fst) k rk1 (Y ∘ fst)` holds on a product extension. -/
theorem predUnifLeK_lift {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β] {p : PMF Ω}
    {B : Ω → β} (hB : IsUniformOnSupport p B) (hBc : supportCardRV p B = 2)
    (k : ℕ) (rk1 : UnifRatParams (k + 1)) {Y : Ω → α}
    (hY : IsUniformOnSupport p Y) (hYle : supportCardRV p Y ≤ k) :
    ∃ (Aux : Type) (_ : Fintype Aux) (_ : Nonempty Aux),
      predUnifLeK (prodPMF p (PMF.uniformFintype Aux)) (B ∘ Prod.fst) k rk1 (Y ∘ Prod.fst) := by
  classical
  let m := supportCardRV p Y
  have hm_pos : 0 < m := supportCardRV_pos p Y
  let _ : Nonempty (Fin 2) := ⟨⟨0, by decide⟩⟩
  let _ : Nonempty (Fin (2 ^ rk1.p)) := Fin.pos_iff_nonempty.1 (by positivity)
  let _ : Nonempty (Fin (m ^ rk1.q)) := Fin.pos_iff_nonempty.1 (pow_pos hm_pos _)
  let Aux₁ := Fin 2 × Fin (2 ^ rk1.p) × Fin (m ^ rk1.q)
  let Ω₁ := Ω × Aux₁
  let p₁ := prodPMF p (PMF.uniformFintype Aux₁)
  have hcA1 := card_prod_snd_le p (A := Aux₁)
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin] at hcA1
  have h2_le : 2 ≤ Fintype.card Ω₁ :=
    (Nat.le_mul_of_pos_right 2 (by positivity)).trans hcA1
  have hV2_le : 2 ^ rk1.p ≤ Fintype.card Ω₁ :=
    ((Nat.le_mul_of_pos_right _ (pow_pos hm_pos _)).trans
      (Nat.le_mul_of_pos_left _ (by decide))).trans hcA1
  have hW2_le : m ^ rk1.q ≤ Fintype.card Ω₁ :=
    ((Nat.le_mul_of_pos_left _ (by positivity)).trans
      (Nat.le_mul_of_pos_left _ (by decide))).trans hcA1
  let U₀ : Ω₁ → Fin (Fintype.card Ω₁) := fun z ↦ Fin.castLE h2_le z.2.1
  let V₂₀ : Ω₁ → Fin (Fintype.card Ω₁) := fun z ↦ Fin.castLE hV2_le z.2.2.1
  let W₂₀ : Ω₁ → Fin (Fintype.card Ω₁) := fun z ↦ Fin.castLE hW2_le z.2.2.2
  have ⟨hUu, hUc⟩ := castLE_uniform_and_card (p := p) (m := 2) (π := Prod.fst)
    uniformFintype_prod_fst h2_le
  have ⟨hV2u, hV2c⟩ := castLE_uniform_and_card (p := p) (m := 2 ^ rk1.p)
    (π := fun x : Aux₁ ↦ x.2.1) (by
      rw [show (fun x : Aux₁ ↦ x.2.1) = Prod.fst ∘ Prod.snd from rfl, ← PMF.map_comp,
        uniformFintype_prod_snd, uniformFintype_prod_fst]) hV2_le
  have ⟨hW2u, hW2c⟩ := castLE_uniform_and_card (p := p) (m := m ^ rk1.q)
    (π := fun x : Aux₁ ↦ x.2.2) (by
      rw [show (fun x : Aux₁ ↦ x.2.2) = Prod.snd ∘ Prod.snd from rfl, ← PMF.map_comp,
        uniformFintype_prod_snd, uniformFintype_prod_snd]) hW2_le
  have hB₁_u : IsUniformOnSupport p₁ (B ∘ Prod.fst) :=
    (isUniformOnSupport_comp_map (prodPMF_map_fst p _) B).2 hB
  have hB₁_c : supportCardRV p₁ (B ∘ Prod.fst) = 2 := by
    rw [supportCardRV_comp_map (prodPMF_map_fst p _) B, hBc]
  have hY₁_u : IsUniformOnSupport p₁ (Y ∘ Prod.fst) :=
    (isUniformOnSupport_comp_map (prodPMF_map_fst p _) Y).2 hY
  have hY₁_c : supportCardRV p₁ (Y ∘ Prod.fst) = m :=
    supportCardRV_comp_map (prodPMF_map_fst p _) Y
  have gUB := predUnifEq_lift hUu hB₁_u (hUc.trans hB₁_c.symm)
  have gY := predUnif_lift hY₁_u
  have gPV2 := predPow_lift (l := rk1.p) hUu hV2u (by rw [hV2c, hUc])
  have gPW2 := predPow_lift (l := rk1.q) hY₁_u hW2u (by rw [hW2c, hY₁_c])
  have hm_le : m ^ rk1.q ≤ 2 ^ rk1.p := by
    have h1 := Nat.pow_le_pow_left hYle rk1.q
    have h2 := rk1.lower_lt
    simp only [Nat.add_sub_cancel] at h2
    exact h1.trans h2.le
  have gLe2 := predLe_lift hW2u hV2u (by rw [hW2c, hV2c]; exact hm_le)
  let A_UB := Classical.choose gUB
  let _ : Fintype A_UB := Classical.choose (Classical.choose_spec gUB)
  let _ : Nonempty A_UB := Classical.choose (Classical.choose_spec (Classical.choose_spec gUB))
  have sUB := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec gUB))
  let A_Y := Classical.choose gY
  let _ : Fintype A_Y := Classical.choose (Classical.choose_spec gY)
  let _ : Nonempty A_Y := Classical.choose (Classical.choose_spec (Classical.choose_spec gY))
  have sY := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec gY))
  let A_PV2 := Classical.choose gPV2
  let _ : Fintype A_PV2 := Classical.choose (Classical.choose_spec gPV2)
  let _ : Nonempty A_PV2 := Classical.choose (Classical.choose_spec (Classical.choose_spec gPV2))
  have sPV2 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec gPV2))
  let A_PW2 := Classical.choose gPW2
  let _ : Fintype A_PW2 := Classical.choose (Classical.choose_spec gPW2)
  let _ : Nonempty A_PW2 := Classical.choose (Classical.choose_spec (Classical.choose_spec gPW2))
  have sPW2 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec gPW2))
  let A_Le2 := Classical.choose gLe2
  let _ : Fintype A_Le2 := Classical.choose (Classical.choose_spec gLe2)
  let _ : Nonempty A_Le2 := Classical.choose (Classical.choose_spec (Classical.choose_spec gLe2))
  have sLe2 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec gLe2))
  let Aux₂ := A_UB × A_Y × A_PV2 × A_PW2 × A_Le2
  let Aux := Aux₁ × Aux₂
  let p' := prodPMF p (PMF.uniformFintype Aux)
  let π₁ : Ω × Aux → Ω₁ := fun z ↦ (z.1, z.2.1)
  have hπ₁ : p'.map π₁ = p₁ := prodPMF_map_snd_proj p uniformFintype_prod_fst
  let πUB : Ω × Aux → Ω₁ × A_UB := fun z ↦ ((z.1, z.2.1), z.2.2.1)
  have ⟨hπUB, hcUB⟩ := mkProdProj (Ω := Ω) (Aux₁ := Aux₁) (Aux₂ := Aux₂) p Prod.fst
    uniformFintype_prod_fst
  let πY : Ω × Aux → Ω₁ × A_Y := fun z ↦ ((z.1, z.2.1), z.2.2.2.1)
  have ⟨hπY, hcY⟩ := mkProdProj (Ω := Ω) (Aux₁ := Aux₁) (Aux₂ := Aux₂) p
    (fun a : Aux₂ ↦ a.2.1) (by
      rw [show (fun a : Aux₂ ↦ a.2.1) = Prod.fst ∘ Prod.snd from rfl, ← PMF.map_comp,
        uniformFintype_prod_snd, uniformFintype_prod_fst])
  let πPV2 : Ω × Aux → Ω₁ × A_PV2 := fun z ↦ ((z.1, z.2.1), z.2.2.2.2.1)
  have ⟨hπPV2, hcPV2⟩ := mkProdProj (Ω := Ω) (Aux₁ := Aux₁) (Aux₂ := Aux₂) p
    (fun a : Aux₂ ↦ a.2.2.1) (by
      rw [show (fun a : Aux₂ ↦ a.2.2.1) = Prod.fst ∘ Prod.snd ∘ Prod.snd from rfl,
        ← PMF.map_comp, ← PMF.map_comp, uniformFintype_prod_snd, uniformFintype_prod_snd,
        uniformFintype_prod_fst])
  let πPW2 : Ω × Aux → Ω₁ × A_PW2 := fun z ↦ ((z.1, z.2.1), z.2.2.2.2.2.1)
  have ⟨hπPW2, hcPW2⟩ := mkProdProj (Ω := Ω) (Aux₁ := Aux₁) (Aux₂ := Aux₂) p
    (fun a : Aux₂ ↦ a.2.2.2.1) (by
      rw [show (fun a : Aux₂ ↦ a.2.2.2.1) = Prod.fst ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd from rfl,
        ← PMF.map_comp, ← PMF.map_comp, ← PMF.map_comp, uniformFintype_prod_snd,
        uniformFintype_prod_snd, uniformFintype_prod_snd, uniformFintype_prod_fst])
  let πLe2 : Ω × Aux → Ω₁ × A_Le2 := fun z ↦ ((z.1, z.2.1), z.2.2.2.2.2.2)
  have ⟨hπLe2, hcLe2⟩ := mkProdProj (Ω := Ω) (Aux₁ := Aux₁) (Aux₂ := Aux₂) p
    (fun a : Aux₂ ↦ a.2.2.2.2) (by
      rw [show (fun a : Aux₂ ↦ a.2.2.2.2) = Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd from rfl,
        ← PMF.map_comp, ← PMF.map_comp, ← PMF.map_comp, uniformFintype_prod_snd,
        uniformFintype_prod_snd, uniformFintype_prod_snd, uniformFintype_prod_snd])
  have hcard₁ : Fintype.card Ω₁ ≤ Fintype.card (Ω × Aux) := card_prod_le_prod
  let e' : Fin (Fintype.card Ω₁) → Fin (Fintype.card (Ω × Aux)) := Fin.castLE hcard₁
  have he' : Function.Injective e' := Fin.castLE_injective hcard₁
  refine ⟨Aux, inferInstance, inferInstance, ?_⟩
  rw [predUnifLeK_def]
  refine ⟨e' ∘ U₀ ∘ π₁, e' ∘ V₂₀ ∘ π₁, e' ∘ W₂₀ ∘ π₁, ?_, ?_, ?_,
    predUnifEq_comp_inj (predUnifEq_comp_map hπUB hcUB sUB) he' Function.injective_id,
    predUnif_comp_map hπY hcY sY,
    predPow_comp_inj (predPow_comp_map hπPV2 hcPV2 sPV2) he' he',
    predPow_comp_inj (predPow_comp_map hπPW2 hcPW2 sPW2) Function.injective_id he',
    predLe_comp_inj (predLe_comp_map hπLe2 hcLe2 sLe2) he' he'⟩
  · rw [supportCardRV_comp_inj_map p' _ he', supportCardRV_comp_map hπ₁]
    dsimp only [U₀]; rw [hUc]
  · rw [supportCardRV_comp_inj_map p' _ he', supportCardRV_comp_map hπ₁]
    dsimp only [V₂₀]; rw [hV2c]
  · rw [supportCardRV_comp_inj_map p' _ he', supportCardRV_comp_map hπ₁]
    dsimp only [W₂₀]; rw [hW2c, supportCardRV_comp_map (prodPMF_map_fst p _) Y]

/-- Witness lift for `predCycs`: any pair `(X₁, X₂)` paired with a 2-valued edge-coloring
variable `U₀` lifts to satisfy `predCycs` on a product extension. -/
theorem predCycs_lift {Ω α₁ α₂ β γ : Type*} [Fintype Ω] [Fintype α₁] [Fintype α₂] [Fintype β]
    [Fintype γ] {p : PMF Ω} {B : Ω → β} (hB : IsUniformOnSupport p B)
    (hBc : supportCardRV p B = 2) {X₁ : Ω → α₁} {X₂ : Ω → α₂}
    (hX₁ : IsUniformOnSupport p X₁) (hX₂ : IsUniformOnSupport p X₂)
    {U₀ : Ω → γ} (hU₀ : IsUniformOnSupport p U₀) (hU₀c : supportCardRV p U₀ = 2)
    (hi1 : mutualInfoBits p X₁ U₀ = 0) (hi2 : mutualInfoBits p X₂ U₀ = 0)
    (h12U : condEntropyBits p X₁ (fun ω ↦ (X₂ ω, U₀ ω)) = 0)
    (h21U : condEntropyBits p X₂ (fun ω ↦ (X₁ ω, U₀ ω)) = 0)
    (hU12 : condEntropyBits p U₀ (fun ω ↦ (X₁ ω, X₂ ω)) = 0) :
    ∃ (Aux : Type) (_ : Fintype Aux) (_ : Nonempty Aux),
      predCycs (prodPMF p (PMF.uniformFintype Aux)) (B ∘ Prod.fst) (X₁ ∘ Prod.fst)
        (X₂ ∘ Prod.fst) := by
  classical
  have g1 := predUnif_lift hX₁
  have g2 := predUnif_lift hX₂
  have gK := predUnifK_lift hB hBc 2 unifRat2 unifRat3 hU₀ hU₀c
  let A₁ := Classical.choose g1
  let _ : Fintype A₁ := Classical.choose (Classical.choose_spec g1)
  let _ : Nonempty A₁ := Classical.choose (Classical.choose_spec (Classical.choose_spec g1))
  have s1 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec g1))
  let A₂ := Classical.choose g2
  let _ : Fintype A₂ := Classical.choose (Classical.choose_spec g2)
  let _ : Nonempty A₂ := Classical.choose (Classical.choose_spec (Classical.choose_spec g2))
  have s2 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec g2))
  let AK := Classical.choose gK
  let _ : Fintype AK := Classical.choose (Classical.choose_spec gK)
  let _ : Nonempty AK := Classical.choose (Classical.choose_spec (Classical.choose_spec gK))
  have sK := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec gK))
  let Aux := A₁ × A₂ × AK
  let p' := prodPMF p (PMF.uniformFintype Aux)
  let π₁ : Ω × Aux → Ω × A₁ := fun z ↦ (z.1, z.2.1)
  have hπ₁ : p'.map π₁ = prodPMF p (PMF.uniformFintype A₁) :=
    prodPMF_map_snd_proj p uniformFintype_prod_fst
  let π₂ : Ω × Aux → Ω × A₂ := fun z ↦ (z.1, z.2.2.1)
  have hπ₂ : p'.map π₂ = prodPMF p (PMF.uniformFintype A₂) :=
    prodPMF_map_snd_proj p (π := fun x : Aux ↦ x.2.1) (by
      rw [show (fun x : Aux ↦ x.2.1) = Prod.fst ∘ Prod.snd from rfl, ← PMF.map_comp,
        uniformFintype_prod_snd, uniformFintype_prod_fst])
  let πK : Ω × Aux → Ω × AK := fun z ↦ (z.1, z.2.2.2)
  have hπK : p'.map πK = prodPMF p (PMF.uniformFintype AK) :=
    prodPMF_map_snd_proj p (π := fun x : Aux ↦ x.2.2) (by
      rw [show (fun x : Aux ↦ x.2.2) = Prod.snd ∘ Prod.snd from rfl, ← PMF.map_comp,
        uniformFintype_prod_snd, uniformFintype_prod_snd])
  have hc₁ : Fintype.card (Ω × A₁) ≤ Fintype.card (Ω × Aux) := by
    rw [Fintype.card_prod, Fintype.card_prod]
    exact Nat.mul_le_mul_left _ (card_le_of_uniform_map (proj := Prod.fst) uniformFintype_prod_fst)
  have hc₂ : Fintype.card (Ω × A₂) ≤ Fintype.card (Ω × Aux) := by
    rw [Fintype.card_prod, Fintype.card_prod]
    exact Nat.mul_le_mul_left _ (card_le_of_uniform_map (proj := fun x : Aux ↦ x.2.1) (by
      rw [show (fun x : Aux ↦ x.2.1) = Prod.fst ∘ Prod.snd from rfl, ← PMF.map_comp,
        uniformFintype_prod_snd, uniformFintype_prod_fst]))
  have hcK : Fintype.card (Ω × AK) ≤ Fintype.card (Ω × Aux) := by
    rw [Fintype.card_prod, Fintype.card_prod]
    exact Nat.mul_le_mul_left _ (card_le_of_uniform_map (proj := fun x : Aux ↦ x.2.2) (by
      rw [show (fun x : Aux ↦ x.2.2) = Prod.snd ∘ Prod.snd from rfl, ← PMF.map_comp,
        uniformFintype_prod_snd, uniformFintype_prod_snd]))
  obtain ⟨φ, ψ, hψ, _⟩ := exists_uniform_fin_equiv hU₀
  have h2_le : 2 ≤ Fintype.card Ω := by
    rw [← hU₀c]; exact supportCardRV_le_card_dom p U₀
  let e₀ : Fin (supportCardRV p U₀) → Fin (Fintype.card Ω) :=
    fun j ↦ Fin.castLE h2_le (Fin.cast hU₀c j)
  let U₁ : Ω → Fin (Fintype.card Ω) := e₀ ∘ φ ∘ U₀
  have hU₁_1 : condEntropyBits p U₁ U₀ = 0 := condEntropyBits_comp_self p (e₀ ∘ φ) U₀
  have hU₁_2 : condEntropyBits p U₀ U₁ = 0 :=
    (condEntropyBits_eq_zero_iff_exists_fun p U₀ U₁).2
      ⟨fun u ↦ ψ (Fin.cast hU₀c.symm (if hu : u.1 < 2 then ⟨u.1, hu⟩ else ⟨0, by decide⟩)),
      fun ω hω ↦ by
        dsimp only [U₁, e₀, Function.comp_apply]
        have hlt : (Fin.castLE h2_le (Fin.cast hU₀c (φ (U₀ ω)))).1 < 2 :=
          calc (Fin.castLE h2_le (Fin.cast hU₀c (φ (U₀ ω)))).1
              = (φ (U₀ ω)).1 := rfl
            _ < supportCardRV p U₀ := Fin.isLt _
            _ = 2 := hU₀c
        have hc' : Fin.cast hU₀c.symm
            (if hu : (Fin.castLE h2_le (Fin.cast hU₀c (φ (U₀ ω)))).1 < 2 then
              ⟨(Fin.castLE h2_le (Fin.cast hU₀c (φ (U₀ ω)))).1, hu⟩
            else ⟨0, by decide⟩) = φ (U₀ ω) := by
          rw [dite_eq_left hlt]; exact Fin.ext rfl
        rw [hc']; exact (hψ ω hω).symm⟩
  have hcard_le : Fintype.card Ω ≤ Fintype.card (Ω × Aux) := card_prod_ge_card
  let e' : Fin (Fintype.card Ω) → Fin (Fintype.card (Ω × Aux)) := Fin.castLE hcard_le
  have he' : Function.Injective e' := Fin.castLE_injective hcard_le
  have hfst : p'.map Prod.fst = p := prodPMF_map_fst p _
  refine ⟨Aux, inferInstance, inferInstance, ?_⟩
  rw [predCycs_def]
  refine ⟨e' ∘ U₁ ∘ Prod.fst, ?_,
    predUnif_comp_map hπ₁ hc₁ s1,
    predUnif_comp_map hπ₂ hc₂ s2,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [supportCardRV_comp_inj_map p' _ he', supportCardRV_comp_map hfst]
    refine (supportCardRV_le_of_condEntropyBits_eq_zero hU₁_1).trans (le_of_eq hU₀c)
  · have hK' : predUnifK p' (B ∘ Prod.fst) 2 unifRat2 unifRat3 (U₀ ∘ Prod.fst) :=
      predUnifK_comp_map hπK hcK sK
    rw [predUnifK_def] at hK' ⊢
    rcases hK' with ⟨U', V₁, V₂, W₁, W₂, cU, cV1, cV2, cW1, cW2, hUB, hUu, h1, h2, h3, h4, h5, h6⟩
    have hUU1 : condEntropyBits p' (e' ∘ U₁ ∘ Prod.fst) (U₀ ∘ Prod.fst) = 0 :=
      (condEntropyBits_comp_inj_left p' (U₁ ∘ Prod.fst) _ he').2 <|
        (condEntropyBits_comp_map_eq_zero hfst U₁ U₀).2 hU₁_1
    have hU1U : condEntropyBits p' (U₀ ∘ Prod.fst) (e' ∘ U₁ ∘ Prod.fst) = 0 :=
      (condEntropyBits_comp_inj_right p' (U₀ ∘ Prod.fst) (U₁ ∘ Prod.fst) he').2 <|
        (condEntropyBits_comp_map_eq_zero hfst U₀ U₁).2 hU₁_2
    have heq_s : supportCardRV p' (e' ∘ U₁ ∘ Prod.fst) = supportCardRV p' (U₀ ∘ Prod.fst) :=
      le_antisymm (supportCardRV_le_of_condEntropyBits_eq_zero hUU1)
        (supportCardRV_le_of_condEntropyBits_eq_zero hU1U)
    have hUu' : predUnif p' (e' ∘ U₁ ∘ Prod.fst) := by
      rw [predUnif_def] at hUu ⊢
      rcases hUu with ⟨Ua, Ub, hca, hcb, htu⟩
      refine ⟨Ua, Ub, ?_, ?_, predTriple_of_func_equiv hU1U hUU1 htu⟩
      · rwa [heq_s]
      · rwa [heq_s]
    have hW1' : predPow unifRat2.q p' (e' ∘ U₁ ∘ Prod.fst) W₁ := by
      rw [predPow_def, predProd_def] at h2 ⊢
      rcases h2 with ⟨Za, Ua, hcz, hcua, hgu, huz, hzu, hyz⟩
      refine ⟨Za, Ua, fun i ↦ by simpa [heq_s] using hcz i,
        by simpa [heq_s] using hcua, hgu, huz, hzu, fun i ↦ ⟨?_, (hyz i).2⟩⟩
      have hyzi := (hyz i).1
      rw [predUnifEq_def] at hyzi ⊢
      rcases hyzi with ⟨Qa, Qb, Qc, hq1, hq2, hq3, hqt1, hqt2⟩
      exact ⟨Qa, Qb, Qc, by simpa [heq_s] using hq1, by simpa [heq_s] using hq2,
        by simpa [heq_s] using hq3, predTriple_of_func_equiv hU1U hUU1 hqt1, hqt2⟩
    have hW2' : predPow unifRat3.q p' (e' ∘ U₁ ∘ Prod.fst) W₂ := by
      rw [predPow_def, predProd_def] at h5 ⊢
      rcases h5 with ⟨Za, Ua, hcz, hcua, hgu, huz, hzu, hyz⟩
      refine ⟨Za, Ua, fun i ↦ by simpa [heq_s] using hcz i,
        by simpa [heq_s] using hcua, hgu, huz, hzu, fun i ↦ ⟨?_, (hyz i).2⟩⟩
      have hyzi := (hyz i).1
      rw [predUnifEq_def] at hyzi ⊢
      rcases hyzi with ⟨Qa, Qb, Qc, hq1, hq2, hq3, hqt1, hqt2⟩
      exact ⟨Qa, Qb, Qc, by simpa [heq_s] using hq1, by simpa [heq_s] using hq2,
        by simpa [heq_s] using hq3, predTriple_of_func_equiv hU1U hUU1 hqt1, hqt2⟩
    refine ⟨U', V₁, V₂, W₁, W₂, cU, cV1, cV2,
      by rwa [heq_s], by rwa [heq_s], hUB, hUu', h1, hW1', h3, h4, hW2', h6⟩
  · rw [mutualInfoBits_def,
      condMutualInfoBits_comp_inj_right p' (X₁ ∘ Prod.fst) (U₁ ∘ Prod.fst) _ he',
      ← mutualInfoBits_def, mutualInfoBits_comp_map_eq_zero hfst X₁ U₁,
      mutualInfoBits_def, condMutualInfoBits_comm,
      condMutualInfoBits_congr_func_left hU₁_1 hU₁_2 X₁ (fun _ ↦ ()),
      condMutualInfoBits_comm, ← mutualInfoBits_def]
    exact hi1
  · rw [mutualInfoBits_def,
      condMutualInfoBits_comp_inj_right p' (X₂ ∘ Prod.fst) (U₁ ∘ Prod.fst) _ he',
      ← mutualInfoBits_def, mutualInfoBits_comp_map_eq_zero hfst X₂ U₁,
      mutualInfoBits_def, condMutualInfoBits_comm,
      condMutualInfoBits_congr_func_left hU₁_1 hU₁_2 X₂ (fun _ ↦ ()),
      condMutualInfoBits_comm, ← mutualInfoBits_def]
    exact hi2
  · change condEntropyBits p' (X₁ ∘ Prod.fst) (Prod.map id e' ∘ fun z ↦ (X₂ z.1, U₁ z.1)) = 0
    rw [condEntropyBits_comp_inj_right p' (X₁ ∘ Prod.fst) (fun z ↦ (X₂ z.1, U₁ z.1))
        (Function.injective_id.prodMap he'),
      show (fun z : Ω × Aux ↦ (X₂ z.1, U₁ z.1)) = (fun ω ↦ (X₂ ω, U₁ ω)) ∘ Prod.fst from rfl,
      condEntropyBits_comp_map_eq_zero hfst X₁ (fun ω ↦ (X₂ ω, U₁ ω))]
    obtain ⟨gU, hgU⟩ := (condEntropyBits_eq_zero_iff_exists_fun p U₀ U₁).1 hU₁_2
    obtain ⟨gX, hgX⟩ := (condEntropyBits_eq_zero_iff_exists_fun p X₁ (fun ω ↦ (X₂ ω, U₀ ω))).1 h12U
    exact (condEntropyBits_eq_zero_iff_exists_fun p _ _).2
      ⟨fun p₁₂ ↦ gX (p₁₂.1, gU p₁₂.2), fun ω hω ↦ by dsimp only; rw [← hgU ω hω]; exact hgX ω hω⟩
  · change condEntropyBits p' (X₂ ∘ Prod.fst) (Prod.map id e' ∘ fun z ↦ (X₁ z.1, U₁ z.1)) = 0
    rw [condEntropyBits_comp_inj_right p' (X₂ ∘ Prod.fst) (fun z ↦ (X₁ z.1, U₁ z.1))
        (Function.injective_id.prodMap he'),
      show (fun z : Ω × Aux ↦ (X₁ z.1, U₁ z.1)) = (fun ω ↦ (X₁ ω, U₁ ω)) ∘ Prod.fst from rfl,
      condEntropyBits_comp_map_eq_zero hfst X₂ (fun ω ↦ (X₁ ω, U₁ ω))]
    obtain ⟨gU, hgU⟩ := (condEntropyBits_eq_zero_iff_exists_fun p U₀ U₁).1 hU₁_2
    obtain ⟨gX, hgX⟩ := (condEntropyBits_eq_zero_iff_exists_fun p X₂ (fun ω ↦ (X₁ ω, U₀ ω))).1 h21U
    exact (condEntropyBits_eq_zero_iff_exists_fun p _ _).2
      ⟨fun p₁₂ ↦ gX (p₁₂.1, gU p₁₂.2), fun ω hω ↦ by dsimp only; rw [← hgU ω hω]; exact hgX ω hω⟩
  · change condEntropyBits p' (e' ∘ (U₁ ∘ Prod.fst)) ((fun ω ↦ (X₁ ω, X₂ ω)) ∘ Prod.fst) = 0
    rw [condEntropyBits_comp_inj_left p' (U₁ ∘ Prod.fst) _ he',
      condEntropyBits_comp_map_eq_zero hfst U₁ (fun ω ↦ (X₁ ω, X₂ ω))]
    obtain ⟨gU, hgU⟩ := (condEntropyBits_eq_zero_iff_exists_fun p U₀ (fun ω ↦ (X₁ ω, X₂ ω))).1 hU12
    exact (condEntropyBits_eq_zero_iff_exists_fun p _ _).2
      ⟨fun z ↦ e₀ (φ (gU z)), fun ω hω ↦ congrArg (e₀ ∘ φ) (hgU ω hω)⟩

end WitnessLifts

end Papers.arxiv_2408_02550
