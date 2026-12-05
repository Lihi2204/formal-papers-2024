module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Abbe, Colin Sandon, Vladyslav
   Shashkov, Maryna Viazovska, "Polynomial Freiman-Ruzsa, Reed-Muller codes and Shannon
   capacity", arXiv:2411.13493 (v1), https://arxiv.org/abs/2411.13493. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.EntropicPFR
public import PaperLib.Combinatorics.Additive.EntropicRuzsa
public import Papers.arxiv_2411_13493.Defs
public import Papers.arxiv_2411_13493.OrbitLocalization

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Conditional Entropic Freiman–Ruzsa, GL-Invariance, Plotkin Recurrence, and Layer Polarization

Formalization of Section 5.3 (Corollary `\label{CEFR}`), Section 6.1.1 (Lemma `\label{perm}`),
Section 6.1.3 (Theorem `\label{ineq:recineq}`), and Section 6.1.4 (Plotkin decomposition, Eq.
`\label{eq_almost_rec}` from Section 5.2, weak recurrence, and Theorem `\label{thm: recineq}`) of
`arXiv:2411.13493v1` by Emmanuel Abbe, Colin Sandon, Vladyslav Shashkov, and Maryna Viazovska,
*Polynomial Freiman-Ruzsa, Reed-Muller codes and Shannon capacity*.

## Main declarations

- **Conditional Entropic PFR (Corollary `\label{CEFR}`)**: `cond_entropic_pfr_zmod_two_module`,
  `cond_entropic_pfr_zmod_two_left`, `cond_entropic_pfr_zmod_two`.
- **GL-invariance of layer Ruzsa distance (Lemma `\label{perm}`)**: `rmLayerGTJointPMF`,
  `condRuzsaDistLeft_rmLayer_gCoefR`.
- **Recurrent layer entropy inequality (Theorem `\label{ineq:recineq}`)**:
  `condRuzsaDist_rmLayerGTJointPMF`, `recurrent_layer_entropy_ineq_ruzsa`,
  `recurrent_layer_entropy_ineq`.
- **Plotkin decomposition & layer polarization (Eq. `\label{eq_almost_rec}`, Theorem
  `\label{thm: recineq}`)**: `dropLastSet`, `plotkinEvalEquiv`, `plotkinCoefEquiv`,
  `rmNoisePMF_succ_eq_plotkin`, `plotkinGTEquiv`, `pmfEntropyBase_rmNoisePMF_gt_succ`,
  `rmLayerCumEntropy_succ_eq`, `rmLayerCumEntropy_succ_eq_sub_ruzsa`,
  `rmLayerCumEntropy_weak_rec`, `layer_polarization_ineq`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset Matrix Submodule
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2411_13493

/-! ### 0. Internal PMF and definitional bridges -/

section Helpers

private lemma pmf_map_apply_equiv {α β : Type*} (p : PMF α) (e : α ≃ β) (y : β) :
    p.map e y = p (e.symm y) := by
  classical
  rw [PMF.map_apply, tsum_eq_single (e.symm y)
    (fun x hx ↦ by have hne : y ≠ e x := fun h ↦ hx (by simp [h]); simp [hne])]
  simp

private lemma pmf_prod_map_prodMap {α β γ δ : Type*} (p : PMF α) (q : PMF β)
    (f : α → γ) (g : β → δ) :
    (p.prod q).map (Prod.map f g) = (p.map f).prod (q.map g) := by
  classical
  ext ⟨c, d⟩
  rw [PMF.prod_apply, PMF.map_apply, PMF.map_apply, PMF.map_apply, _root_.tsum_prod',
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun a ↦ ?_
  by_cases hfa : c = f a
  · subst hfa
    rw [ite_eq_left_iff.2 (fun h ↦ False.elim (h rfl)), ← ENNReal.tsum_mul_left]
    exact tsum_congr fun b ↦ by by_cases hgb : d = g b <;> simp [hgb, PMF.prod_apply]
  · rw [ite_eq_right_iff.2 (fun h ↦ False.elim (hfa h)), zero_mul]
    exact tsum_eq_zero_iff.mpr fun b ↦ by
      have hne : (c, d) ≠ (f a, g b) := fun h ↦ hfa (Prod.mk.inj h).1; simp [hne]

private lemma zmod2_sub_eq_add {ι : Type*} (x y : ι → ZMod 2) : x - y = x + y := by
  ext i
  have hneg : ∀ b : ZMod 2, -b = b := by decide
  rw [Pi.sub_apply, Pi.add_apply, sub_eq_add_neg, hneg]

private lemma zmod2_add_cancel_left {ι : Type*} (x y : ι → ZMod 2) : x + (x + y) = y := by
  ext i; simp only [Pi.add_apply, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

private lemma uniformSubgroupPMF_map_linearEquiv {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] (G : Submodule (ZMod 2) V) (e : V ≃ₗ[ZMod 2] V) :
    (Additive.uniformSubgroupPMF G.toAddSubgroup).map e =
      Additive.uniformSubgroupPMF (G.map e.toLinearMap).toAddSubgroup := by
  ext y
  change (Additive.uniformSubgroupPMF G.toAddSubgroup).map e.toEquiv y = _
  rw [pmf_map_apply_equiv]
  change Additive.uniformSubgroupPMF G.toAddSubgroup (e.symm y) = _
  have hmem : e.symm y ∈ G.toAddSubgroup ↔ y ∈ (G.map e.toLinearMap).toAddSubgroup := by
    simp only [Submodule.mem_toAddSubgroup, Submodule.mem_map, LinearEquiv.coe_coe]
    exact ⟨fun h ↦ ⟨e.symm y, h, e.apply_symm_apply y⟩,
      fun ⟨x, hx, hxy⟩ ↦ by rwa [← hxy, e.symm_apply_apply]⟩
  by_cases hy : y ∈ (G.map e.toLinearMap).toAddSubgroup
  · rw [Additive.uniformSubgroupPMF_apply_of_mem _ (hmem.mpr hy),
      Additive.uniformSubgroupPMF_apply_of_mem _ hy]
    congr 2
    exact Nat.card_congr
      (Submodule.equivMapOfInjective e.toLinearMap e.injective G).toEquiv
  · rw [Additive.uniformSubgroupPMF_apply_of_notMem _ (mt hmem.mp hy),
      Additive.uniformSubgroupPMF_apply_of_notMem _ hy]

end Helpers

/-! ### 1. Conditional Entropic Freiman–Ruzsa -/

section ConditionalEntropicPFR

/-- Conditional entropic Freiman–Ruzsa inequality over finite `ZMod 2`-modules:
for any finite `ZMod 2`-vector space `V`, finite types `A, B`, and joint PMFs `ρ₁ : PMF (V × A)`
and `ρ₂ : PMF (V × B)`, there exists a `ZMod 2`-subspace `G ≤ V` such that
$d(Y \mid B ; U_G) \le 7\, d(X \mid A ; Y \mid B)$. -/
theorem cond_entropic_pfr_zmod_two_module {V A B : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] [Fintype A] [Fintype B] (ρ₁ : PMF (V × A)) (ρ₂ : PMF (V × B)) :
    ∃ G : Submodule (ZMod 2) V,
      Additive.condRuzsaDistRight ρ₂ (Additive.uniformSubgroupPMF G.toAddSubgroup) ≤
        7 * Additive.condRuzsaDist ρ₁ ρ₂ := by
  classical
  have hcond_eq : Additive.condRuzsaDist ρ₁ ρ₂ =
      ∑ a : A, if ha : ρ₁.map Prod.snd a ≠ 0 then
        (ρ₁.map Prod.snd a).toReal *
          Additive.condRuzsaDistLeft ((ρ₁.fiberCond Prod.snd a ha).map Prod.fst) ρ₂
      else 0 := by
    rw [Additive.condRuzsaDist_def]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : ρ₁.map Prod.snd a = 0
    · rw [dite_eq_right (not_not.mpr ha)]
      refine Finset.sum_eq_zero fun b _ ↦ by
        rw [dite_eq_right (not_not.mpr ha), mul_zero]
    · rw [dite_eq_left ha, Additive.condRuzsaDistLeft_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hb : ρ₂.map Prod.snd b = 0
      · rw [dite_eq_left ha, dite_eq_right (not_not.mpr hb), dite_eq_right (not_not.mpr hb),
          mul_zero, mul_zero]
      · rw [dite_eq_left hb, dite_eq_left ha, dite_eq_left hb]; ring
  let S : Finset A := Finset.univ.filter fun a ↦ ρ₁.map Prod.snd a ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨a, ha⟩ := (ρ₁.map Prod.snd).support_nonempty
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, (PMF.mem_support_iff _ a).mp ha⟩⟩
  let f : A → ℝ := fun a ↦ if ha : ρ₁.map Prod.snd a ≠ 0 then
    Additive.condRuzsaDistLeft ((ρ₁.fiberCond Prod.snd a ha).map Prod.fst) ρ₂ else 0
  obtain ⟨a₀, ha₀_mem, ha₀_min⟩ := Finset.exists_min_image S f hS
  have ha₀ : ρ₁.map Prod.snd a₀ ≠ 0 := (Finset.mem_filter.mp ha₀_mem).2
  let μ₀ : PMF V := (ρ₁.fiberCond Prod.snd a₀ ha₀).map Prod.fst
  have hμ₀_le : Additive.condRuzsaDistLeft μ₀ ρ₂ ≤ Additive.condRuzsaDist ρ₁ ρ₂ := by
    calc Additive.condRuzsaDistLeft μ₀ ρ₂
        = (∑ a : A, (ρ₁.map Prod.snd a).toReal) * f a₀ := by
            rw [(ρ₁.map Prod.snd).sum_toReal_eq_one, one_mul]
            dsimp only [f]; rw [dite_eq_left ha₀]
      _ = ∑ a : A, (ρ₁.map Prod.snd a).toReal * f a₀ := Finset.sum_mul ..
      _ ≤ ∑ a : A, (ρ₁.map Prod.snd a).toReal * f a := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            by_cases ha : ρ₁.map Prod.snd a = 0
            · rw [ha, ENNReal.toReal_zero, zero_mul, zero_mul]
            · exact mul_le_mul_of_nonneg_left
                (ha₀_min a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩))
                ENNReal.toReal_nonneg
      _ = Additive.condRuzsaDist ρ₁ ρ₂ := by
            rw [hcond_eq]; refine Finset.sum_congr rfl fun a _ ↦ ?_
            by_cases ha : ρ₁.map Prod.snd a = 0
            · rw [dite_eq_right (not_not.mpr ha), ha, ENNReal.toReal_zero, zero_mul]
            · dsimp only [f]; rw [dite_eq_left ha, dite_eq_left ha]
  have _ : Finite (Submodule (ZMod 2) V) :=
    Finite.of_injective (fun G : Submodule (ZMod 2) V ↦ (G : Set V)) SetLike.coe_injective
  let _ : Fintype (Submodule (ZMod 2) V) := Fintype.ofFinite _
  obtain ⟨Gstar, _, hGstar_min⟩ := Finset.exists_min_image
    (Finset.univ : Finset (Submodule (ZMod 2) V))
    (fun G ↦ Additive.ruzsaDist μ₀ (Additive.uniformSubgroupPMF G.toAddSubgroup))
    ⟨⊥, Finset.mem_univ ⊥⟩
  refine ⟨Gstar, ?_⟩
  have hfib : ∀ (b : B) (hb : ρ₂.map Prod.snd b ≠ 0),
      Additive.ruzsaDist ((ρ₂.fiberCond Prod.snd b hb).map Prod.fst)
          (Additive.uniformSubgroupPMF Gstar.toAddSubgroup) ≤
        7 * Additive.ruzsaDist μ₀ ((ρ₂.fiberCond Prod.snd b hb).map Prod.fst) := fun b hb ↦ by
    obtain ⟨Gb, hGb⟩ := Additive.entropic_pfr_zmod_two_module μ₀
      ((ρ₂.fiberCond Prod.snd b hb).map Prod.fst)
    have hmin := hGstar_min Gb (Finset.mem_univ Gb)
    have htri := Additive.ruzsaDist_triangle
      ((ρ₂.fiberCond Prod.snd b hb).map Prod.fst) μ₀
      (Additive.uniformSubgroupPMF Gstar.toAddSubgroup)
    rw [Additive.ruzsaDist_comm _ μ₀] at htri
    linarith
  have hbound : Additive.condRuzsaDistRight ρ₂
        (Additive.uniformSubgroupPMF Gstar.toAddSubgroup) ≤
      7 * Additive.condRuzsaDistLeft μ₀ ρ₂ := by
    rw [Additive.condRuzsaDistRight_def, Additive.condRuzsaDistLeft_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    by_cases hb : ρ₂.map Prod.snd b = 0
    · rw [dite_eq_right (not_not.mpr hb), dite_eq_right (not_not.mpr hb), mul_zero]
    · rw [dite_eq_left hb, dite_eq_left hb]
      have hmul := mul_le_mul_of_nonneg_left (hfib b hb)
        (ENNReal.toReal_nonneg : 0 ≤ (ρ₂.map Prod.snd b).toReal)
      linarith
  linarith

/-- Left one-sided conditional entropic Freiman–Ruzsa inequality:
$d(U_G ; Y \mid B) \le 7\, d(X \mid A ; Y \mid B)$. -/
theorem cond_entropic_pfr_zmod_two_left {V A B : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] [Fintype A] [Fintype B] (ρ₁ : PMF (V × A)) (ρ₂ : PMF (V × B)) :
    ∃ G : Submodule (ZMod 2) V,
      Additive.condRuzsaDistLeft (Additive.uniformSubgroupPMF G.toAddSubgroup) ρ₂ ≤
        7 * Additive.condRuzsaDist ρ₁ ρ₂ := by
  obtain ⟨G, hG⟩ := cond_entropic_pfr_zmod_two_module ρ₁ ρ₂
  exact ⟨G, by rwa [← Additive.condRuzsaDistRight_eq_left]⟩

/-- Conditional entropic Freiman–Ruzsa inequality specialized to `ι → ZMod 2`. -/
theorem cond_entropic_pfr_zmod_two {ι A B : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
    [Fintype B] (ρ₁ : PMF ((ι → ZMod 2) × A)) (ρ₂ : PMF ((ι → ZMod 2) × B)) :
    ∃ G : Submodule (ZMod 2) (ι → ZMod 2),
      Additive.condRuzsaDistRight ρ₂ (Additive.uniformSubgroupPMF G.toAddSubgroup) ≤
        7 * Additive.condRuzsaDist ρ₁ ρ₂ :=
  cond_entropic_pfr_zmod_two_module ρ₁ ρ₂

end ConditionalEntropicPFR

/-! ### 2. GL-Invariance of RM Layer Ruzsa Distance -/

section LayerGLInvariance

/-- Joint law of `(W_r, W_{> r})` for transformed BSC($\delta$) noise $W = f_{RM}^{-1}(Z)$. -/
def rmLayerGTJointPMF (m r : ℕ) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    PMF ((layerSet m r → ZMod 2) × (layerSetGT m (r : ℤ) → ZMod 2)) :=
  (rmNoisePMF m δ h0 h1).map fun w ↦
    (projFull (layerSet m r) w, projFull (layerSetGT m (r : ℤ)) w)

/-- Definitional unfolding of `rmLayerGTJointPMF`. -/
lemma rmLayerGTJointPMF_def (m r : ℕ) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    rmLayerGTJointPMF m r δ h0 h1 = (rmNoisePMF m δ h0 h1).map fun w ↦
      (projFull (layerSet m r) w, projFull (layerSetGT m (r : ℤ)) w) := rfl

/-- Single-layer entropy `rmLayerEntropy` equals `Additive.pmfCondEnt` of `rmLayerGTJointPMF`. -/
theorem rmLayerEntropy_eq_pmfCondEnt (m r : ℕ) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    rmLayerEntropy m r δ h0 h1 = Additive.pmfCondEnt (rmLayerGTJointPMF m r δ h0 h1) := by
  rw [rmLayerEntropy_def, rmLayerGTJointPMF_def]

/-- GL-invariance of layer Ruzsa distance: for every subspace `G ≤ (layerSet m r → ZMod 2)` and
every `A : GL (Fin m) (ZMod 2)`,
$d(U_G ; W_r \mid W_{> r}) = d(U_{g_{A, r}^{\mathrm{coef}}(G)} ; W_r \mid W_{> r})$. -/
theorem condRuzsaDistLeft_rmLayer_gCoefR (m r : ℕ)
    (G : Submodule (ZMod 2) (layerSet m r → ZMod 2)) (A : GL (Fin m) (ZMod 2))
    (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    Additive.condRuzsaDistLeft (Additive.uniformSubgroupPMF G.toAddSubgroup)
        (rmLayerGTJointPMF m r δ h0 h1) =
      Additive.condRuzsaDistLeft
        (Additive.uniformSubgroupPMF (G.map (gCoefR m r A).toLinearMap).toAddSubgroup)
        (rmLayerGTJointPMF m r δ h0 h1) := by
  set ρ := rmLayerGTJointPMF m r δ h0 h1
  have hsnd_eq : ρ.map Prod.snd = (rmNoisePMF m δ h0 h1).map (projFull (layerSetGT m (r : ℤ))) := by
    simp [ρ, rmLayerGTJointPMF_def, PMF.map_comp, Function.comp_def]
  rw [Additive.condRuzsaDistLeft_def, Additive.condRuzsaDistLeft_def]
  conv_rhs => rw [← (gCoefGT m (r : ℤ) A).toEquiv.sum_comp]
  refine Finset.sum_congr rfl fun wgt _ ↦ ?_
  dsimp only [LinearEquiv.coe_toEquiv]
  have hwgt_mass : ρ.map Prod.snd (gCoefGT m (r : ℤ) A wgt) = ρ.map Prod.snd wgt := by
    rw [hsnd_eq, rmNoisePMF_gt_apply_gCoefGT]
  by_cases hgt : ρ.map Prod.snd wgt = 0
  · have hgt' : ρ.map Prod.snd (gCoefGT m (r : ℤ) A wgt) = 0 := hwgt_mass.trans hgt
    rw [dite_eq_right (not_not.mpr hgt), dite_eq_right (not_not.mpr hgt')]
  · have hgt' : ρ.map Prod.snd (gCoefGT m (r : ℤ) A wgt) ≠ 0 := by rw [hwgt_mass]; exact hgt
    rw [dite_eq_left hgt, dite_eq_left hgt', hwgt_mass]
    congr 1
    let φ : (layerSet m r → ZMod 2) ≃ (layerSet m r → ZMod 2) :=
      (gCoefR m r A).toEquiv.trans (Equiv.addLeft (piGT m r A wgt))
    have hfib_eq : (ρ.fiberCond Prod.snd (gCoefGT m (r : ℤ) A wgt) hgt').map Prod.fst =
        (((ρ.fiberCond Prod.snd wgt hgt).map Prod.fst).map (gCoefR m r A).toAddEquiv).map
          (piGT m r A wgt + ·) := by
      have hcond := rmNoisePMF_cond_layer_apply_gCoef m r A δ h0 h1
      ext x
      have hmap_φ : (((ρ.fiberCond Prod.snd wgt hgt).map Prod.fst).map
          (gCoefR m r A).toAddEquiv).map (piGT m r A wgt + ·) =
          ((ρ.fiberCond Prod.snd wgt hgt).map Prod.fst).map φ := by
        rw [PMF.map_comp]; rfl
      rw [hmap_φ, pmf_map_apply_equiv]
      set wr : layerSet m r → ZMod 2 := φ.symm x
      have hx : gCoefR m r A wr + piGT m r A wgt = x := by
        have h1' : φ wr = x := φ.apply_symm_apply x
        change piGT m r A wgt + gCoefR m r A wr = x at h1'
        rwa [add_comm]
      rw [← hx]
      exact hcond wr wgt (hsnd_eq ▸ hgt)
    rw [hfib_eq, Additive.ruzsaDist_map_add_const_right,
      ← uniformSubgroupPMF_map_linearEquiv G (gCoefR m r A)]
    exact (Additive.ruzsaDist_map_addEquiv (gCoefR m r A).toAddEquiv
      (Additive.uniformSubgroupPMF G.toAddSubgroup)
      ((ρ.fiberCond Prod.snd wgt hgt).map Prod.fst)).symm

end LayerGLInvariance

/-! ### 3. Recurrent Layer Entropy Inequality -/

section RecurrentLayerEntropy

/-- Explicit sum-entropy identity for the self conditional Ruzsa distance of
`rmLayerGTJointPMF m r δ h0 h1`. -/
theorem condRuzsaDist_rmLayerGTJointPMF (m r : ℕ) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    Additive.condRuzsaDist (rmLayerGTJointPMF m r δ h0 h1) (rmLayerGTJointPMF m r δ h0 h1) =
      Additive.pmfCondEnt
        (((rmLayerGTJointPMF m r δ h0 h1).prod (rmLayerGTJointPMF m r δ h0 h1)).map
          fun p ↦ (p.1.1 + p.2.1, (p.1.2, p.2.2))) -
      rmLayerEntropy m r δ h0 h1 := by
  rw [Additive.condRuzsaDist_eq, ← rmLayerEntropy_eq_pmfCondEnt]
  have hsub : (fun p : ((layerSet m r → ZMod 2) × (layerSetGT m (r : ℤ) → ZMod 2)) ×
        ((layerSet m r → ZMod 2) × (layerSetGT m (r : ℤ) → ZMod 2)) ↦
        (p.1.1 - p.2.1, (p.1.2, p.2.2))) =
      (fun p ↦ (p.1.1 + p.2.1, (p.1.2, p.2.2))) :=
    funext fun p ↦ Prod.ext (zmod2_sub_eq_add p.1.1 p.2.1) rfl
  rw [hsub]; ring

private lemma min_sub_le_min_add_abs (a b c : ℝ) :
    min b (c - b) ≤ min a (c - a) + |a - b| := by
  have h1 : b ≤ a + |a - b| := by linarith [neg_le_abs (a - b), neg_sub a b]
  have h2 : c - b ≤ c - a + |a - b| := by linarith [le_abs_self (a - b)]
  rw [min_add]
  exact le_min (le_trans (min_le_left _ _) h1) (le_trans (min_le_right _ _) h2)

/-- Recurrent layer entropy inequality in Ruzsa-distance form:
$\frac{1}{140}\min\bigl(f_{m,r}, \binom{m}{r} - f_{m,r}\bigr)
  \le d(W_r \mid W_{>r}; W_r \mid W_{>r})$. -/
theorem recurrent_layer_entropy_ineq_ruzsa (m r : ℕ) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    (1 / 140 : ℝ) *
        min (rmLayerEntropy m r δ h0 h1) ((Nat.choose m r : ℝ) - rmLayerEntropy m r δ h0 h1) ≤
      Additive.condRuzsaDist (rmLayerGTJointPMF m r δ h0 h1) (rmLayerGTJointPMF m r δ h0 h1) := by
  set ρ := rmLayerGTJointPMF m r δ h0 h1
  set υ := Additive.condRuzsaDist ρ ρ
  obtain ⟨G, hG⟩ := cond_entropic_pfr_zmod_two_left ρ ρ
  obtain ⟨A, hA⟩ := cor_dist_bound m r G
  let G' : Submodule (ZMod 2) (layerSet m r → ZMod 2) := G.map (gCoefR m r A).toLinearMap
  let UG := Additive.uniformSubgroupPMF G.toAddSubgroup
  let UG' := Additive.uniformSubgroupPMF G'.toAddSubgroup
  have hG' : Additive.condRuzsaDistLeft UG' ρ ≤ 7 * υ := by
    rw [← condRuzsaDistLeft_rmLayer_gCoefR m r G A δ h0 h1]; exact hG
  have htri : Additive.ruzsaDist UG' UG ≤
      Additive.condRuzsaDistLeft UG' ρ + Additive.condRuzsaDistLeft UG ρ := by
    calc Additive.ruzsaDist UG' UG
        = ∑ b, (ρ.map Prod.snd b).toReal * Additive.ruzsaDist UG' UG := by
            rw [← Finset.sum_mul, (ρ.map Prod.snd).sum_toReal_eq_one, one_mul]
      _ ≤ ∑ b, if hb : ρ.map Prod.snd b ≠ 0 then
            (ρ.map Prod.snd b).toReal *
              (Additive.ruzsaDist UG' ((ρ.fiberCond Prod.snd b hb).map Prod.fst) +
               Additive.ruzsaDist UG ((ρ.fiberCond Prod.snd b hb).map Prod.fst)) else 0 := by
            refine Finset.sum_le_sum fun b _ ↦ ?_
            by_cases hb : ρ.map Prod.snd b = 0
            · rw [dite_eq_right (not_not.mpr hb), hb, ENNReal.toReal_zero, zero_mul]
            · rw [dite_eq_left hb]
              refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
              have h := Additive.ruzsaDist_triangle UG'
                ((ρ.fiberCond Prod.snd b hb).map Prod.fst) UG
              rwa [Additive.ruzsaDist_comm ((ρ.fiberCond Prod.snd b hb).map Prod.fst) UG] at h
      _ = Additive.condRuzsaDistLeft UG' ρ + Additive.condRuzsaDistLeft UG ρ := by
            rw [Additive.condRuzsaDistLeft_def, Additive.condRuzsaDistLeft_def,
              ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            by_cases hb : ρ.map Prod.snd b = 0
            · rw [dite_eq_right (not_not.mpr hb), dite_eq_right (not_not.mpr hb),
                dite_eq_right (not_not.mpr hb), add_zero]
            · rw [dite_eq_left hb, dite_eq_left hb, dite_eq_left hb, mul_add]
  have hruzsa_half : Additive.ruzsaDist UG' UG = (SubspaceCode.subspaceDist G G' : ℝ) / 2 := by
    rw [Additive.ruzsaDist_uniformSubmodule_zmod_two_eq_half_subspaceDist G' G,
      SubspaceCode.subspaceDist_comm]
  have hminG : min (Module.finrank (ZMod 2) G : ℝ)
      ((Nat.choose m r : ℝ) - Module.finrank (ZMod 2) G) ≤ 126 * υ := by linarith
  have hHUG : InformationTheory.pmfEntropyBase 2 UG = (Module.finrank (ZMod 2) G : ℝ) := by
    rw [Additive.pmfEntropyBase_two_uniformSubgroupPMF]
    have hcard : Nat.card G.toAddSubgroup = 2 ^ Module.finrank (ZMod 2) G := by
      simpa [ZMod.card] using (Module.natCard_eq_pow_finrank (K := ZMod 2) (V := G))
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two, mul_one]
  have habs_diff : |(Module.finrank (ZMod 2) G : ℝ) - rmLayerEntropy m r δ h0 h1| ≤ 14 * υ := by
    have hdiff_eq : (Module.finrank (ZMod 2) G : ℝ) - rmLayerEntropy m r δ h0 h1 =
        ∑ b, if hb : ρ.map Prod.snd b ≠ 0 then
          (ρ.map Prod.snd b).toReal *
            (InformationTheory.pmfEntropyBase 2 UG -
              InformationTheory.pmfEntropyBase 2 ((ρ.fiberCond Prod.snd b hb).map Prod.fst))
        else 0 := by
      rw [← hHUG, rmLayerEntropy_eq_pmfCondEnt]
      change InformationTheory.pmfEntropyBase 2 UG - Additive.pmfCondEnt ρ = _
      conv_lhs =>
        rw [Additive.pmfCondEnt_eq_sum_fiberCond,
          show InformationTheory.pmfEntropyBase 2 UG =
            ∑ b, (ρ.map Prod.snd b).toReal * InformationTheory.pmfEntropyBase 2 UG by
            rw [← Finset.sum_mul, (ρ.map Prod.snd).sum_toReal_eq_one, one_mul],
          ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hb : ρ.map Prod.snd b = 0
      · rw [dite_eq_right (not_not.mpr hb), dite_eq_right (not_not.mpr hb), hb,
          ENNReal.toReal_zero, zero_mul, sub_zero]
      · rw [dite_eq_left hb, dite_eq_left hb]; ring
    have hhalf : |(Module.finrank (ZMod 2) G : ℝ) - rmLayerEntropy m r δ h0 h1| / 2 ≤
        Additive.condRuzsaDistLeft UG ρ := by
      rw [hdiff_eq, Additive.condRuzsaDistLeft_def]
      calc |∑ b, if hb : ρ.map Prod.snd b ≠ 0 then
                (ρ.map Prod.snd b).toReal *
                  (InformationTheory.pmfEntropyBase 2 UG -
                    InformationTheory.pmfEntropyBase 2 ((ρ.fiberCond Prod.snd b hb).map Prod.fst))
              else 0| / 2
          ≤ (∑ b, |if hb : ρ.map Prod.snd b ≠ 0 then
                (ρ.map Prod.snd b).toReal *
                  (InformationTheory.pmfEntropyBase 2 UG -
                    InformationTheory.pmfEntropyBase 2 ((ρ.fiberCond Prod.snd b hb).map Prod.fst))
              else 0|) / 2 :=
              div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs ..) zero_le_two
        _ = ∑ b, |if hb : ρ.map Prod.snd b ≠ 0 then
                (ρ.map Prod.snd b).toReal *
                  (InformationTheory.pmfEntropyBase 2 UG -
                    InformationTheory.pmfEntropyBase 2 ((ρ.fiberCond Prod.snd b hb).map Prod.fst))
              else 0| / 2 := Finset.sum_div ..
        _ ≤ ∑ b, if hb : ρ.map Prod.snd b ≠ 0 then
              (ρ.map Prod.snd b).toReal *
                Additive.ruzsaDist UG ((ρ.fiberCond Prod.snd b hb).map Prod.fst) else 0 := by
              refine Finset.sum_le_sum fun b _ ↦ ?_
              by_cases hb : ρ.map Prod.snd b = 0
              · rw [dite_eq_right (not_not.mpr hb), dite_eq_right (not_not.mpr hb), abs_zero,
                  zero_div]
              · rw [dite_eq_left hb, dite_eq_left hb, abs_mul,
                  abs_of_nonneg ENNReal.toReal_nonneg, mul_div_assoc]
                exact mul_le_mul_of_nonneg_left
                  (Additive.abs_sub_entropy_div_two_le_ruzsaDist UG _) ENNReal.toReal_nonneg
    linarith
  have hmin_step := min_sub_le_min_add_abs (Module.finrank (ZMod 2) G : ℝ)
    (rmLayerEntropy m r δ h0 h1) (Nat.choose m r : ℝ)
  linarith

/-- Recurrent layer entropy inequality:
$$\frac{1}{140}\min\Bigl(H(W_r \mid W_{>r}), \binom{m}{r} - H(W_r \mid W_{>r})\Bigr)
  + H(W_r \mid W_{>r}) \le H(W_r + W'_r \mid W_{>r}, W'_{>r}).$$ -/
theorem recurrent_layer_entropy_ineq (m r : ℕ) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    (1 / 140 : ℝ) *
        min (rmLayerEntropy m r δ h0 h1) ((Nat.choose m r : ℝ) - rmLayerEntropy m r δ h0 h1) +
      rmLayerEntropy m r δ h0 h1 ≤
      Additive.pmfCondEnt
        (((rmLayerGTJointPMF m r δ h0 h1).prod (rmLayerGTJointPMF m r δ h0 h1)).map
          fun p ↦ (p.1.1 + p.2.1, (p.1.2, p.2.2))) := by
  have h1' := recurrent_layer_entropy_ineq_ruzsa m r δ h0 h1
  rw [condRuzsaDist_rmLayerGTJointPMF] at h1'
  linarith

end RecurrentLayerEntropy

/-! ### 4. Plotkin Decomposition and Layer Polarization -/

section PlotkinAndPolarization

/-- Preimage of `S : Finset (Fin (m + 1))` along `Fin.castSucc : Fin m → Fin (m + 1)`. -/
def dropLastSet {m : ℕ} (S : Finset (Fin (m + 1))) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m ↦ i.castSucc ∈ S

@[simp] lemma mem_dropLastSet {m : ℕ} {S : Finset (Fin (m + 1))} {i : Fin m} :
    i ∈ dropLastSet S ↔ i.castSucc ∈ S := by simp [dropLastSet]

@[simp] lemma dropLastSet_map_castSucc {m : ℕ} (T : Finset (Fin m)) :
    dropLastSet (T.map Fin.castSuccEmb) = T := by ext i; simp

@[simp] lemma dropLastSet_insert_last {m : ℕ} (T : Finset (Fin m)) :
    dropLastSet (insert (Fin.last m) (T.map Fin.castSuccEmb)) = T := by
  ext i; simp [Fin.castSucc_ne_last]

lemma eq_map_castSucc_of_notMem_last {m : ℕ} {S : Finset (Fin (m + 1))}
    (hS : Fin.last m ∉ S) : S = (dropLastSet S).map Fin.castSuccEmb := by
  ext j; simp only [Finset.mem_map, mem_dropLastSet, Fin.castSuccEmb_apply]
  constructor
  · intro hj
    have hne : j ≠ Fin.last m := fun h ↦ hS (h ▸ hj)
    have hlt : j.val < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) (fun h ↦ hne (Fin.ext h))
    exact ⟨⟨j.val, hlt⟩, by simpa using hj, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact hi

lemma eq_insert_last_of_mem_last {m : ℕ} {S : Finset (Fin (m + 1))}
    (hS : Fin.last m ∈ S) : S = insert (Fin.last m) ((dropLastSet S).map Fin.castSuccEmb) := by
  ext j; simp only [Finset.mem_insert, Finset.mem_map, mem_dropLastSet, Fin.castSuccEmb_apply]
  constructor
  · intro hj
    by_cases hlast : j = Fin.last m
    · exact Or.inl hlast
    · right
      have hlt : j.val < m :=
        lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) (fun h ↦ hlast (Fin.ext h))
      exact ⟨⟨j.val, hlt⟩, by simpa using hj, rfl⟩
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact hS
    · exact hi

lemma card_of_notMem_last {m : ℕ} {S : Finset (Fin (m + 1))} (hS : Fin.last m ∉ S) :
    S.card = (dropLastSet S).card := by
  conv_lhs => rw [eq_map_castSucc_of_notMem_last hS]
  rw [Finset.card_map]

lemma card_of_mem_last {m : ℕ} {S : Finset (Fin (m + 1))} (hS : Fin.last m ∈ S) :
    S.card = (dropLastSet S).card + 1 := by
  conv_lhs => rw [eq_insert_last_of_mem_last hS]
  rw [Finset.card_insert_of_notMem (by simp [Fin.castSucc_ne_last]), Finset.card_map]

/-- Evaluation-side Plotkin splitting equivalence on `((Fin (m + 1) → ZMod 2) → ZMod 2)`:
splits `z` into `(x ↦ z (Fin.snoc x 0), x ↦ z (Fin.snoc x 1))`. -/
def plotkinEvalEquiv (m : ℕ) :
    ((Fin (m + 1) → ZMod 2) → ZMod 2) ≃ₗ[ZMod 2]
      ((Fin m → ZMod 2) → ZMod 2) × ((Fin m → ZMod 2) → ZMod 2) where
  toFun z := (fun x ↦ z (Fin.snoc x 0), fun x ↦ z (Fin.snoc x 1))
  invFun p y := if y (Fin.last m) = 0 then p.1 (Fin.init y) else p.2 (Fin.init y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv z := funext fun y ↦ by
    have hsnoc : Fin.snoc (Fin.init y) (y (Fin.last m)) = y := Fin.snoc_init_self y
    have h01 : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
    rcases h01 (y (Fin.last m)) with h0 | h1
    · simp only [h0, ↓reduceIte]; rw [← h0, hsnoc]
    · simp only [h1, one_ne_zero, ↓reduceIte]; rw [← h1, hsnoc]
  right_inv p := Prod.ext
    (funext fun x ↦ by simp [Fin.snoc_last, Fin.init_snoc])
    (funext fun x ↦ by simp [Fin.snoc_last, Fin.init_snoc])

/-- Pushforward of `bscNoisePMF (Fin (m + 1) → ZMod 2) δ` along `plotkinEvalEquiv m` is the
independent product of two copies of `bscNoisePMF (Fin m → ZMod 2) δ`. -/
theorem bscNoisePMF_succ_map_plotkinEvalEquiv (m : ℕ) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    (bscNoisePMF (Fin (m + 1) → ZMod 2) δ h0 h1).map (plotkinEvalEquiv m) =
      (bscNoisePMF (Fin m → ZMod 2) δ h0 h1).prod (bscNoisePMF (Fin m → ZMod 2) δ h0 h1) := by
  ext ⟨z₀, z₁⟩
  change (bscNoisePMF (Fin (m + 1) → ZMod 2) δ h0 h1).map (plotkinEvalEquiv m).toEquiv (z₀, z₁) = _
  rw [pmf_map_apply_equiv, PMF.prod_apply, bscNoisePMF_apply, bscNoisePMF_apply, bscNoisePMF_apply]
  let eIdx : (Fin m → ZMod 2) × ZMod 2 ≃ (Fin (m + 1) → ZMod 2) :=
    { toFun := fun p ↦ Fin.snoc p.1 p.2
      invFun := fun y ↦ (Fin.init y, y (Fin.last m))
      left_inv := fun ⟨x, b⟩ ↦ Prod.ext (by simp) (by simp)
      right_inv := fun y ↦ Fin.snoc_init_self y }
  rw [← eIdx.prod_comp, Fintype.prod_prod_type_right]
  have hprod2 : ∀ f : ZMod 2 → ℝ≥0∞, (∏ b : ZMod 2, f b) = f 0 * f 1 := Fin.prod_univ_two
  rw [hprod2]
  congr 1
  · exact Finset.prod_congr rfl fun x _ ↦ by simp [eIdx, plotkinEvalEquiv]
  · exact Finset.prod_congr rfl fun x _ ↦ by simp [eIdx, plotkinEvalEquiv]

/-- Coefficient-side Plotkin linear equivalence mapping `(u, v)` to `w` with
`w (T.map Fin.castSuccEmb) = u T` and `w (insert (Fin.last m) (T.map Fin.castSuccEmb)) = u T + v T`.
-/
def plotkinCoefEquiv (m : ℕ) :
    ((Finset (Fin m) → ZMod 2) × (Finset (Fin m) → ZMod 2)) ≃ₗ[ZMod 2]
      (Finset (Fin (m + 1)) → ZMod 2) where
  toFun p S := if Fin.last m ∈ S then p.1 (dropLastSet S) + p.2 (dropLastSet S)
    else p.1 (dropLastSet S)
  invFun w :=
    (fun T ↦ w (T.map Fin.castSuccEmb),
     fun T ↦ w (T.map Fin.castSuccEmb) + w (insert (Fin.last m) (T.map Fin.castSuccEmb)))
  map_add' p q := funext fun S ↦ by by_cases h : Fin.last m ∈ S <;> simp [h]; abel
  map_smul' c p := funext fun S ↦ by by_cases h : Fin.last m ∈ S <;> simp [h, mul_add]
  left_inv p := Prod.ext
    (funext fun T ↦ by simp [Fin.castSucc_ne_last])
    (funext fun T ↦ by
      have hnot : Fin.last m ∉ T.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
      dsimp only
      rw [ite_eq_right hnot, ite_eq_left (Finset.mem_insert_self _ _), dropLastSet_map_castSucc,
        dropLastSet_insert_last, ← add_assoc, CharTwo.add_self_eq_zero, zero_add])
  right_inv w := funext fun S ↦ by
    by_cases h : Fin.last m ∈ S
    · simp only [h, ↓reduceIte, ← add_assoc, CharTwo.add_self_eq_zero, zero_add,
        ← eq_insert_last_of_mem_last h]
    · simp only [h, ↓reduceIte, ← eq_map_castSucc_of_notMem_last h]

@[simp] lemma plotkinCoefEquiv_apply_castSucc (m : ℕ) (u v : Finset (Fin m) → ZMod 2)
    (T : Finset (Fin m)) :
    plotkinCoefEquiv m (u, v) (T.map Fin.castSuccEmb) = u T := by
  simp [plotkinCoefEquiv, Fin.castSucc_ne_last]

@[simp] lemma plotkinCoefEquiv_apply_insert_last (m : ℕ) (u v : Finset (Fin m) → ZMod 2)
    (T : Finset (Fin m)) :
    plotkinCoefEquiv m (u, v) (insert (Fin.last m) (T.map Fin.castSuccEmb)) = u T + v T := by
  simp [plotkinCoefEquiv]

private lemma monomialEval_map_castSucc {m : ℕ} (T : Finset (Fin m))
    (x : Fin m → ZMod 2) (b : ZMod 2) :
    monomialEval (T.map Fin.castSuccEmb) (Fin.snoc x b) = monomialEval T x := by
  rw [monomialEval_def, monomialEval_def, Finset.prod_map]
  exact Finset.prod_congr rfl fun i _ ↦ by simp

private lemma monomialEval_insert_last {m : ℕ} (T : Finset (Fin m))
    (x : Fin m → ZMod 2) (b : ZMod 2) :
    monomialEval (insert (Fin.last m) (T.map Fin.castSuccEmb)) (Fin.snoc x b) =
      b * monomialEval T x := by
  rw [monomialEval_def, Finset.prod_insert (by simp [Fin.castSucc_ne_last]), Fin.snoc_last,
    ← monomialEval_def, monomialEval_map_castSucc]

/-- Intertwining identity: `rmEncoder (m + 1) (plotkinCoefEquiv m (u, v))` splits via
`plotkinEvalEquiv m` into `(rmEncoder m u, rmEncoder m v)`. -/
theorem plotkinEvalEquiv_rmEncoder_plotkinCoefEquiv (m : ℕ) (u v : Finset (Fin m) → ZMod 2) :
    plotkinEvalEquiv m (rmEncoder (m + 1) (plotkinCoefEquiv m (u, v))) =
      (rmEncoder m u, rmEncoder m v) := by
  let eSet : Finset (Fin m) ⊕ Finset (Fin m) ≃ Finset (Fin (m + 1)) :=
    { toFun := Sum.elim (fun T ↦ T.map Fin.castSuccEmb)
        (fun T ↦ insert (Fin.last m) (T.map Fin.castSuccEmb))
      invFun := fun S ↦ if Fin.last m ∈ S then Sum.inr (dropLastSet S) else Sum.inl (dropLastSet S)
      left_inv := fun s ↦ by cases s <;> simp [Fin.castSucc_ne_last]
      right_inv := fun S ↦ by
        by_cases h : Fin.last m ∈ S
        · simp only [h, ↓reduceIte, Sum.elim_inr, ← eq_insert_last_of_mem_last h]
        · simp only [h, ↓reduceIte, Sum.elim_inl, ← eq_map_castSucc_of_notMem_last h] }
  have hsum : ∀ (x : Fin m → ZMod 2) (b : ZMod 2),
      rmEncoder (m + 1) (plotkinCoefEquiv m (u, v)) (Fin.snoc x b) =
        ∑ T : Finset (Fin m),
          (u T * monomialEval T x + (u T + v T) * (b * monomialEval T x)) := fun x b ↦ by
    rw [rmEncoder_apply, ← eSet.sum_comp, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun T _ ↦ by
      simp [eSet, monomialEval_map_castSucc, monomialEval_insert_last]
  refine Prod.ext (funext fun x ↦ ?_) (funext fun x ↦ ?_)
  · change rmEncoder (m + 1) (plotkinCoefEquiv m (u, v)) (Fin.snoc x 0) = rmEncoder m u x
    rw [hsum x 0, rmEncoder_apply]; simp
  · change rmEncoder (m + 1) (plotkinCoefEquiv m (u, v)) (Fin.snoc x 1) = rmEncoder m v x
    rw [hsum x 1, rmEncoder_apply]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [one_mul, add_mul, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- **Plotkin distribution theorem**: `rmNoisePMF (m + 1) δ` is the pushforward of the independent
product `(rmNoisePMF m δ).prod (rmNoisePMF m δ)` along `plotkinCoefEquiv m`. -/
theorem rmNoisePMF_succ_eq_plotkin (m : ℕ) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    rmNoisePMF (m + 1) δ h0 h1 =
      ((rmNoisePMF m δ h0 h1).prod (rmNoisePMF m δ h0 h1)).map (plotkinCoefEquiv m) := by
  have hcomp : ((rmEncoder (m + 1)).symm : _ → _) =
      (plotkinCoefEquiv m : _ → _) ∘
        (Prod.map (rmEncoder m).symm (rmEncoder m).symm ∘ (plotkinEvalEquiv m : _ → _)) := by
    funext z
    apply (rmEncoder (m + 1)).injective
    apply (plotkinEvalEquiv m).injective
    rw [Function.comp_apply, Function.comp_apply, LinearEquiv.apply_symm_apply,
      plotkinEvalEquiv_rmEncoder_plotkinCoefEquiv]
    exact Prod.ext ((rmEncoder m).apply_symm_apply _).symm ((rmEncoder m).apply_symm_apply _).symm
  rw [rmNoisePMF_def (m + 1), hcomp, ← PMF.map_comp, ← PMF.map_comp,
    bscNoisePMF_succ_map_plotkinEvalEquiv, pmf_prod_map_prodMap, ← rmNoisePMF_def m]

/-- Bijection between `layerSetGT (m + 1) r → ZMod 2` and
`(layerSet m r → ZMod 2) × ((layerSetGT m r → ZMod 2) × (layerSetGT m r → ZMod 2))`
matching `plotkinCoefEquiv m` on coordinates of degree `> r`. -/
def plotkinGTEquiv (m r : ℕ) :
    (layerSetGT (m + 1) (r : ℤ) → ZMod 2) ≃
      (layerSet m r → ZMod 2) ×
        ((layerSetGT m (r : ℤ) → ZMod 2) × (layerSetGT m (r : ℤ) → ZMod 2)) where
  toFun g :=
    (fun T ↦ g ⟨insert (Fin.last m) (T.1.map Fin.castSuccEmb), by
       rw [mem_layerSetGT_iff, Finset.card_insert_of_notMem (by simp [Fin.castSucc_ne_last]),
         Finset.card_map, mem_layerSet_iff.mp T.2]; omega⟩,
     (fun T ↦ g ⟨T.1.map Fin.castSuccEmb, by
        rw [mem_layerSetGT_iff, Finset.card_map]; exact mem_layerSetGT_iff.mp T.2⟩,
      fun T ↦ g ⟨T.1.map Fin.castSuccEmb, by
        rw [mem_layerSetGT_iff, Finset.card_map]; exact mem_layerSetGT_iff.mp T.2⟩ +
        g ⟨insert (Fin.last m) (T.1.map Fin.castSuccEmb), by
          rw [mem_layerSetGT_iff, Finset.card_insert_of_notMem (by simp [Fin.castSucc_ne_last]),
            Finset.card_map]
          have := mem_layerSetGT_iff.mp T.2; omega⟩))
  invFun p S :=
    if hlast : Fin.last m ∈ S.1 then
      if hcard : (dropLastSet S.1).card = r then
        p.1 ⟨dropLastSet S.1, mem_layerSet_iff.mpr hcard⟩
      else
        have hgt : dropLastSet S.1 ∈ layerSetGT m (r : ℤ) := by
          rw [mem_layerSetGT_iff]
          have h1 := mem_layerSetGT_iff.mp S.2
          have h2 := card_of_mem_last hlast
          omega
        p.2.1 ⟨dropLastSet S.1, hgt⟩ + p.2.2 ⟨dropLastSet S.1, hgt⟩
    else
      have hgt : dropLastSet S.1 ∈ layerSetGT m (r : ℤ) := by
        rw [mem_layerSetGT_iff, ← card_of_notMem_last hlast]
        exact mem_layerSetGT_iff.mp S.2
      p.2.1 ⟨dropLastSet S.1, hgt⟩
  left_inv g := funext fun S ↦ by
    dsimp only
    by_cases hlast : Fin.last m ∈ S.1
    · rw [dite_eq_left hlast]
      by_cases hcard : (dropLastSet S.1).card = r
      · rw [dite_eq_left hcard]
        congr 1; exact Subtype.ext (eq_insert_last_of_mem_last hlast).symm
      · rw [dite_eq_right hcard, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
        congr 1; exact Subtype.ext (eq_insert_last_of_mem_last hlast).symm
    · rw [dite_eq_right hlast]
      congr 1; exact Subtype.ext (eq_map_castSucc_of_notMem_last hlast).symm
  right_inv p := Prod.ext
    (funext fun T ↦ by
      have hmem : Fin.last m ∈ insert (Fin.last m) (T.1.map Fin.castSuccEmb) :=
        Finset.mem_insert_self _ _
      have hcard : (dropLastSet (insert (Fin.last m) (T.1.map Fin.castSuccEmb))).card = r := by
        rw [dropLastSet_insert_last]; exact mem_layerSet_iff.mp T.2
      dsimp only
      rw [dite_eq_left hmem, dite_eq_left hcard]
      simp only [dropLastSet_insert_last, Subtype.coe_eta])
    (Prod.ext
      (funext fun T ↦ by
        have hnot : Fin.last m ∉ T.1.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
        dsimp only
        rw [dite_eq_right hnot]
        simp only [dropLastSet_map_castSucc, Subtype.coe_eta])
      (funext fun T ↦ by
        have hnot : Fin.last m ∉ T.1.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
        have hmem : Fin.last m ∈ insert (Fin.last m) (T.1.map Fin.castSuccEmb) :=
          Finset.mem_insert_self _ _
        have hne : (dropLastSet (insert (Fin.last m) (T.1.map Fin.castSuccEmb))).card ≠ r := by
          rw [dropLastSet_insert_last]; have := mem_layerSetGT_iff.mp T.2; omega
        dsimp only
        rw [dite_eq_right hnot, dite_eq_left hmem, dite_eq_right hne]
        simp only [dropLastSet_map_castSucc, dropLastSet_insert_last, Subtype.coe_eta]
        rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]))

/-- Action of `plotkinGTEquiv m r` on `projFull (layerSetGT (m + 1) r) (plotkinCoefEquiv m p)`. -/
theorem plotkinGTEquiv_projFull_plotkinCoefEquiv (m r : ℕ)
    (p : (Finset (Fin m) → ZMod 2) × (Finset (Fin m) → ZMod 2)) :
    plotkinGTEquiv m r (projFull (layerSetGT (m + 1) (r : ℤ)) (plotkinCoefEquiv m p)) =
      (projFull (layerSet m r) p.1 + projFull (layerSet m r) p.2,
        (projFull (layerSetGT m (r : ℤ)) p.1, projFull (layerSetGT m (r : ℤ)) p.2)) := by
  rcases p with ⟨u, v⟩
  refine Prod.ext (funext fun T ↦ ?_) (Prod.ext (funext fun T ↦ ?_) (funext fun T ↦ ?_))
  · simp [plotkinGTEquiv]
  · simp [plotkinGTEquiv]
  · simp only [plotkinGTEquiv, Equiv.coe_fn_mk, projFull_apply,
      plotkinCoefEquiv_apply_castSucc, plotkinCoefEquiv_apply_insert_last]
    rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- Plotkin entropy identity for the degree-`> r` tail:
$H(W^{(m+1)}_{> r}) = 2\, H(W^{(m)}_{> r}) + H(W^{(m)}_r + W'^{(m)}_r \mid W^{(m)}_{> r},
W'^{(m)}_{> r})$. -/
theorem pmfEntropyBase_rmNoisePMF_gt_succ (m r : ℕ) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    InformationTheory.pmfEntropyBase 2
        ((rmNoisePMF (m + 1) δ h0 h1).map (projFull (layerSetGT (m + 1) (r : ℤ)))) =
      2 * InformationTheory.pmfEntropyBase 2
          ((rmNoisePMF m δ h0 h1).map (projFull (layerSetGT m (r : ℤ)))) +
        Additive.pmfCondEnt
          (((rmLayerGTJointPMF m r δ h0 h1).prod (rmLayerGTJointPMF m r δ h0 h1)).map
            fun p ↦ (p.1.1 + p.2.1, (p.1.2, p.2.2))) := by
  let τ := ((rmLayerGTJointPMF m r δ h0 h1).prod (rmLayerGTJointPMF m r δ h0 h1)).map
    fun p ↦ (p.1.1 + p.2.1, (p.1.2, p.2.2))
  have hlaw : ((rmNoisePMF (m + 1) δ h0 h1).map (projFull (layerSetGT (m + 1) (r : ℤ)))).map
      (plotkinGTEquiv m r) = τ := by
    rw [rmNoisePMF_succ_eq_plotkin, PMF.map_comp, PMF.map_comp]
    simp only [τ, rmLayerGTJointPMF_def, ← pmf_prod_map_prodMap, PMF.map_comp]
    congr 1; funext p
    exact plotkinGTEquiv_projFull_plotkinCoefEquiv m r p
  have hsnd : τ.map Prod.snd =
      ((rmNoisePMF m δ h0 h1).map (projFull (layerSetGT m (r : ℤ)))).prod
        ((rmNoisePMF m δ h0 h1).map (projFull (layerSetGT m (r : ℤ)))) := by
    simp only [τ, rmLayerGTJointPMF_def, ← pmf_prod_map_prodMap, PMF.map_comp]; rfl
  have hH_gt : InformationTheory.pmfEntropyBase 2
        ((rmNoisePMF (m + 1) δ h0 h1).map (projFull (layerSetGT (m + 1) (r : ℤ)))) =
      InformationTheory.pmfEntropyBase 2 τ := by
    rw [← hlaw, Additive.pmfEntropyBase_two_map_of_injective _ (plotkinGTEquiv m r).injective]
  rw [hH_gt, Additive.pmfCondEnt_def, hsnd, Additive.pmfEntropyBase_two_prod]; ring

/-- Plotkin recurrence for cumulative layer entropy:
$a_{m+1, r} = 2\, a_{m, r} - H(W^{(m)}_r + W'^{(m)}_r \mid W^{(m)}_{> r}, W'^{(m)}_{> r})$. -/
theorem rmLayerCumEntropy_succ_eq (m r : ℕ) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    rmLayerCumEntropy (m + 1) (r : ℤ) δ h0 h1 =
      2 * rmLayerCumEntropy m (r : ℤ) δ h0 h1 -
        Additive.pmfCondEnt
          (((rmLayerGTJointPMF m r δ h0 h1).prod (rmLayerGTJointPMF m r δ h0 h1)).map
            fun p ↦ (p.1.1 + p.2.1, (p.1.2, p.2.2))) := by
  rw [rmLayerCumEntropy_eq_sub, rmLayerCumEntropy_eq_sub, pmfEntropyBase_rmNoisePMF_gt_succ,
    pow_succ']; ring

/-- Ruzsa-distance form of the Plotkin recurrence for cumulative layer entropy:
$a_{m+1, r} = a_{m, r} + a_{m, r-1}
  - d(W^{(m)}_r \mid W^{(m)}_{> r} ; W^{(m)}_r \mid W^{(m)}_{> r})$. -/
theorem rmLayerCumEntropy_succ_eq_sub_ruzsa (m r : ℕ) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    rmLayerCumEntropy (m + 1) (r : ℤ) δ h0 h1 =
      rmLayerCumEntropy m (r : ℤ) δ h0 h1 + rmLayerCumEntropy m ((r : ℤ) - 1) δ h0 h1 -
        Additive.condRuzsaDist (rmLayerGTJointPMF m r δ h0 h1) (rmLayerGTJointPMF m r δ h0 h1) := by
  rw [rmLayerCumEntropy_succ_eq, condRuzsaDist_rmLayerGTJointPMF, rmLayerCumEntropy_sub]; ring

/-- Weak recurrence $a_{m+1, r} \le a_{m, r} + a_{m, r - 1}$ for all `m : ℕ` and `r : ℤ`. -/
theorem rmLayerCumEntropy_weak_rec (m : ℕ) (r : ℤ) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    rmLayerCumEntropy (m + 1) r δ h0 h1 ≤
      rmLayerCumEntropy m r δ h0 h1 + rmLayerCumEntropy m (r - 1) δ h0 h1 := by
  by_cases hr : r < 0
  · rw [rmLayerCumEntropy_neg hr, rmLayerCumEntropy_neg hr,
      rmLayerCumEntropy_neg (by omega), add_zero]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, r = (n : ℤ) := ⟨r.toNat, by omega⟩
    rw [rmLayerCumEntropy_succ_eq_sub_ruzsa]
    linarith [Additive.condRuzsaDist_nonneg
      (rmLayerGTJointPMF m n δ h0 h1) (rmLayerGTJointPMF m n δ h0 h1)]

/-- Layer polarization inequality: for all `m r : ℕ` and `δ ∈ [0, 1]`,
$$a_{m+1, r} \le a_{m, r} + a_{m, r - 1}
  - \frac{1}{140}\min\Bigl(f_{m, r}, \binom{m}{r} - f_{m, r}\Bigr).$$ -/
theorem layer_polarization_ineq (m r : ℕ) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    rmLayerCumEntropy (m + 1) (r : ℤ) δ h0 h1 ≤
      rmLayerCumEntropy m (r : ℤ) δ h0 h1 + rmLayerCumEntropy m ((r : ℤ) - 1) δ h0 h1 -
        (1 / 140 : ℝ) *
          min (rmLayerEntropy m r δ h0 h1)
            ((Nat.choose m r : ℝ) - rmLayerEntropy m r δ h0 h1) := by
  rw [rmLayerCumEntropy_succ_eq_sub_ruzsa]
  linarith [recurrent_layer_entropy_ineq_ruzsa m r δ h0 h1]

end PlotkinAndPolarization

end Papers.arxiv_2411_13493
