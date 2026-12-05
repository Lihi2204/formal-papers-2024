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

public import Papers.arxiv_2411_13493.LayerPolarization

import PaperLib.InformationTheory.Entropy.Polymatroid
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Layer Monotonicity via Shearer's Inequality and the Plotkin Decomposition

Complete proof of Theorem `\label{corr2}` (Layer monotonicity, originally due to Ye–Abbe `[Ye19]`,
Section 6.2) of `arXiv:2411.13493v1` by Emmanuel Abbe, Colin Sandon, Vladyslav Shashkov, and
Maryna Viazovska, *Polynomial Freiman-Ruzsa, Reed-Muller codes and Shannon capacity*.

## Main declarations

- **Base-2 PMF Shearer inequalities**: `pmf_shearer_base2`, `pmfCondEnt_shearer`.
- **Coordinate permutation symmetry**: `gCoef_permGL_apply`.
- **Normalized layer-entropy inequalities**: `rmLayerAvgEntropy_succ_le`,
  `rmLayerAvgEntropy_le_succ_succ`.
- **Layer monotonicity**: `layer_monotonicity`,
  `rmLayerAvgEntropy_mono_right`, `rmLayerAvgEntropy_anti_left`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2411_13493

/-! ### 1. Base-2 PMF and Conditional Shearer Inequalities -/

section PMFShearer

private lemma pmf_prod_map_fst' {α β : Type*} (p : PMF α) (q : PMF β) :
    (p.prod q).map Prod.fst = p := by
  classical
  ext a; rw [PMF.map_apply, _root_.tsum_prod', tsum_eq_single a
    (fun _ ha' ↦ tsum_eq_zero_iff.mpr fun _ ↦ by simp [Ne.symm ha'])]
  simp [PMF.prod_apply, ENNReal.tsum_mul_left, q.tsum_coe]

private lemma pmf_prod_map_prodMap' {α β γ δ : Type*} (p : PMF α) (q : PMF β)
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

private lemma pmf_fiberCond_map_fst_apply' {α β : Type*} (ρ : PMF (α × β)) (b : β)
    (hb : ρ.map Prod.snd b ≠ 0) (a : α) :
    (ρ.fiberCond Prod.snd b hb).map Prod.fst a = ρ (a, b) * (ρ.map Prod.snd b)⁻¹ := by
  classical
  rw [PMF.map_apply, _root_.tsum_prod', tsum_eq_single a
    (fun _ ha' ↦ tsum_eq_zero_iff.mpr fun _ ↦ by simp [Ne.symm ha']),
    tsum_eq_single b (fun _ hb' ↦ by simp [PMF.fiberCond_apply, hb'])]
  simp [PMF.fiberCond_apply]

private lemma fiberCond_map_fst_left {α β γ : Type*} (ρ : PMF (α × γ)) (f : α → β) (c : γ)
    (hc : ρ.map Prod.snd c ≠ 0)
    (hc' : (ρ.map fun p ↦ (f p.1, p.2)).map Prod.snd c ≠ 0) :
    ((ρ.map fun p ↦ (f p.1, p.2)).fiberCond Prod.snd c hc').map Prod.fst =
      ((ρ.fiberCond Prod.snd c hc).map Prod.fst).map f := by
  classical
  have hsnd : (ρ.map fun p ↦ (f p.1, p.2)).map Prod.snd = ρ.map Prod.snd := PMF.map_comp ..
  ext b
  rw [pmf_fiberCond_map_fst_apply', hsnd, PMF.map_apply, PMF.map_apply, _root_.tsum_prod',
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun a ↦ ?_
  rw [tsum_eq_single c (fun c' hc'ne ↦ by simp [Ne.symm hc'ne]), pmf_fiberCond_map_fst_apply']
  by_cases hbf : b = f a <;> simp [hbf]

/-- Base-2 PMF form of Shearer's fractional covering inequality (uniform $k$-cover). -/
theorem pmf_shearer_base2 {I α β : Type*} [DecidableEq I] [Fintype I] [Fintype β]
    (p : PMF (I → β)) (s : Finset α) (S : α → Finset I) {k : ℕ}
    (hcov : ∀ i : I, k ≤ (s.filter fun a ↦ i ∈ S a).card) :
    (k : ℝ) * InformationTheory.pmfEntropyBase 2 p ≤
      ∑ a ∈ s, InformationTheory.pmfEntropyBase 2 (p.map (S a).restrict) := by
  let _ : MeasurableSpace β := ⊤
  have _ : MeasurableSingletonClass β := ⟨fun _ ↦ trivial⟩
  have hsh := InformationTheory.natCast_mul_shannonEntropyReal_le_sum_subsetEntropyReal
    p.toMeasure s S hcov
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hdiv := div_le_div_of_nonneg_right hsh hlog2.le
  rw [mul_div_assoc, InformationTheory.shannonEntropyReal_toMeasure,
    ← Additive.pmfEntropyBase_two_eq_div_log, Finset.sum_div] at hdiv
  refine hdiv.trans_eq (Finset.sum_congr rfl fun a _ ↦ ?_)
  have hmeas : Measurable ((S a).restrict : (I → β) → (↥(S a) → β)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  rw [InformationTheory.subsetEntropyReal_eq_shannonEntropyReal,
    PMF.toMeasure_map _ p hmeas, InformationTheory.shannonEntropyReal_toMeasure,
    ← Additive.pmfEntropyBase_two_eq_div_log]

/-- Conditional base-2 PMF Shearer inequality (uniform $k$-cover). -/
theorem pmfCondEnt_shearer {I α β γ : Type*} [DecidableEq I] [Fintype I]
    [Fintype β] [Fintype γ] (ρ : PMF ((I → β) × γ)) (s : Finset α) (S : α → Finset I) {k : ℕ}
    (hcov : ∀ i : I, k ≤ (s.filter fun a ↦ i ∈ S a).card) :
    (k : ℝ) * Additive.pmfCondEnt ρ ≤
      ∑ a ∈ s, Additive.pmfCondEnt (ρ.map fun p ↦ ((S a).restrict p.1, p.2)) := by
  rw [Additive.pmfCondEnt_eq_sum_fiberCond, Finset.mul_sum]
  simp_rw [Additive.pmfCondEnt_eq_sum_fiberCond]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  by_cases hc : ρ.map Prod.snd c = 0
  · have hzero : ∀ a ∈ s,
        (if hc' : (ρ.map fun p ↦ ((S a).restrict p.1, p.2)).map Prod.snd c ≠ 0 then
          ((ρ.map fun p ↦ ((S a).restrict p.1, p.2)).map Prod.snd c).toReal *
            InformationTheory.pmfEntropyBase 2
              (((ρ.map fun p ↦ ((S a).restrict p.1, p.2)).fiberCond Prod.snd c hc').map Prod.fst)
        else 0) = 0 := fun a _ ↦ by
      have hsnd : (ρ.map fun p ↦ ((S a).restrict p.1, p.2)).map Prod.snd = ρ.map Prod.snd :=
        PMF.map_comp ..
      simp [hsnd, hc]
    rw [dite_eq_right (not_not.mpr hc), mul_zero, Finset.sum_eq_zero hzero]
  · rw [dite_eq_left hc]
    have hrhs : (∑ a ∈ s,
        if hc' : (ρ.map fun p ↦ ((S a).restrict p.1, p.2)).map Prod.snd c ≠ 0 then
          ((ρ.map fun p ↦ ((S a).restrict p.1, p.2)).map Prod.snd c).toReal *
            InformationTheory.pmfEntropyBase 2
              (((ρ.map fun p ↦ ((S a).restrict p.1, p.2)).fiberCond Prod.snd c hc').map Prod.fst)
        else 0) =
        (ρ.map Prod.snd c).toReal * ∑ a ∈ s,
          InformationTheory.pmfEntropyBase 2
            (((ρ.fiberCond Prod.snd c hc).map Prod.fst).map (S a).restrict) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hsnd : (ρ.map fun p ↦ ((S a).restrict p.1, p.2)).map Prod.snd = ρ.map Prod.snd :=
        PMF.map_comp ..
      have hc' : (ρ.map fun p ↦ ((S a).restrict p.1, p.2)).map Prod.snd c ≠ 0 := by
        rw [hsnd]; exact hc
      rw [dite_eq_left hc', hsnd, fiberCond_map_fst_left ρ (S a).restrict c hc hc']
    rw [hrhs, mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (pmf_shearer_base2 ((ρ.fiberCond Prod.snd c hc).map Prod.fst) s S hcov) ENNReal.toReal_nonneg

private lemma pmfCondEnt_projFull_shearer {α β γ : Type*} [DecidableEq α] [Fintype γ]
    (P : PMF (α → ZMod 2)) (g : (α → ZMod 2) → γ) (U : Finset α) (s : Finset β)
    (A : β → Finset α) (hsub : ∀ j ∈ s, A j ⊆ U) {k : ℕ}
    (hcov : ∀ x ∈ U, k ≤ (s.filter fun j ↦ x ∈ A j).card) :
    (k : ℝ) * Additive.pmfCondEnt (P.map fun w ↦ (projFull U w, g w)) ≤
      ∑ j ∈ s, Additive.pmfCondEnt (P.map fun w ↦ (projFull (A j) w, g w)) := by
  let S : β → Finset ↥U := fun j ↦ Finset.univ.filter fun u : ↥U ↦ u.1 ∈ A j
  have hcov' : ∀ u : ↥U, k ≤ (s.filter fun j ↦ u ∈ S j).card := fun u ↦ by
    have heq : s.filter (fun j ↦ u ∈ S j) = s.filter (fun j ↦ u.1 ∈ A j) := by
      ext j; simp [S]
    rw [heq]; exact hcov u.1 u.2
  have hsh := pmfCondEnt_shearer (P.map fun w ↦ (projFull U w, g w)) s S hcov'
  refine hsh.trans_eq (Finset.sum_congr rfl fun j hj ↦ ?_)
  let e : ↥(S j) ≃ ↥(A j) :=
    { toFun := fun u ↦ ⟨u.1.1, (Finset.mem_filter.mp u.2).2⟩
      invFun := fun a ↦ ⟨⟨a.1, hsub j hj a.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let ePi : (↥(S j) → ZMod 2) ≃ (↥(A j) → ZMod 2) := Equiv.piCongrLeft' (fun _ ↦ ZMod 2) e
  rw [← Additive.pmfCondEnt_map_equiv_left _ ePi, PMF.map_comp, PMF.map_comp]
  congr 2; funext w
  refine Prod.ext (funext fun a ↦ ?_) rfl
  simp [ePi, e]

end PMFShearer

/-! ### 2. Coordinate Permutation Symmetry of `rmNoisePMF` -/

section PermSymmetry

/-- Action of a coordinate permutation `permGL σ` on RM coefficient vectors:
`gCoef m (permGL σ) w T = w (T.image σ.symm)`. -/
theorem gCoef_permGL_apply (m : ℕ) (σ : Equiv.Perm (Fin m)) (w : Finset (Fin m) → ZMod 2)
    (T : Finset (Fin m)) : gCoef m (permGL σ) w T = w (T.image σ.symm) := by
  have hgeval : ∀ S : Finset (Fin m),
      gEval m (permGL σ) (monomialEval S) = monomialEval (S.image σ) := fun S ↦ funext fun x ↦ by
    rw [gEval_apply, monomialEval_def, monomialEval_def,
      Finset.prod_image (fun _ _ _ _ h ↦ σ.injective h)]
    exact Finset.prod_congr rfl fun k _ ↦ permGL_mulVec σ x k
  let eImg : Finset (Fin m) ≃ Finset (Fin m) :=
    { toFun := Finset.image σ
      invFun := Finset.image σ.symm
      left_inv := fun S ↦ by
        ext k; simp only [Finset.mem_image]
        exact ⟨fun ⟨a, ⟨b, hb, hab⟩, hak⟩ ↦ by simpa [← hak, ← hab] using hb,
          fun hk ↦ ⟨σ k, ⟨k, hk, rfl⟩, σ.symm_apply_apply k⟩⟩
      right_inv := fun S ↦ by
        ext k; simp only [Finset.mem_image]
        exact ⟨fun ⟨a, ⟨b, hb, hab⟩, hak⟩ ↦ by simpa [← hak, ← hab] using hb,
          fun hk ↦ ⟨σ.symm k, ⟨k, hk, rfl⟩, σ.apply_symm_apply k⟩⟩ }
  have heq : gCoef m (permGL σ) w = fun S ↦ w (S.image σ.symm) := by
    apply (rmEncoder m).injective
    ext x
    rw [gCoef_apply, LinearEquiv.apply_symm_apply, gEval_apply, rmEncoder_apply, rmEncoder_apply]
    conv_rhs => rw [← eImg.sum_comp]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hinv : (eImg S).image σ.symm = S := eImg.symm_apply_apply S
    rw [hinv]; congr 1
    have h' := congrFun (hgeval S) x
    rwa [gEval_apply] at h'
  exact congrFun heq T

private lemma pmfCondEnt_rmNoise_image_perm (m : ℕ) (σ : Equiv.Perm (Fin m))
    (A B : Finset (Finset (Fin m))) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    Additive.pmfCondEnt ((rmNoisePMF m δ h0 h1).map fun w ↦
        (projFull (A.image (Finset.image σ)) w, projFull (B.image (Finset.image σ)) w)) =
      Additive.pmfCondEnt ((rmNoisePMF m δ h0 h1).map fun w ↦ (projFull A w, projFull B w)) := by
  have himg_symm : ∀ (C : Finset (Finset (Fin m))) (S : Finset (Fin m)),
      S ∈ C.image (Finset.image σ) ↔ S.image σ.symm ∈ C := fun C S ↦ by
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨T, hT, rfl⟩
      have heq : (T.image σ).image σ.symm = T := by
        ext k; simp only [Finset.mem_image]
        exact ⟨fun ⟨_, ⟨b, hb, rfl⟩, hk⟩ ↦ by simpa [← hk] using hb,
          fun hk ↦ ⟨σ k, ⟨k, hk, rfl⟩, σ.symm_apply_apply k⟩⟩
      rwa [heq]
    · intro h
      refine ⟨S.image σ.symm, h, ?_⟩
      ext k; simp only [Finset.mem_image]
      exact ⟨fun ⟨_, ⟨b, hb, rfl⟩, hk⟩ ↦ by simpa [← hk] using hb,
        fun hk ↦ ⟨σ.symm k, ⟨k, hk, rfl⟩, σ.apply_symm_apply k⟩⟩
  let mkEquiv : ∀ C : Finset (Finset (Fin m)), ↥C ≃ ↥(C.image (Finset.image σ)) := fun C ↦
    { toFun := fun s ↦ ⟨s.1.image σ, Finset.mem_image_of_mem _ s.2⟩
      invFun := fun t ↦ ⟨t.1.image σ.symm, (himg_symm C t.1).mp t.2⟩
      left_inv := fun s ↦ Subtype.ext <| by
        ext k; simp only [Finset.mem_image]
        exact ⟨fun ⟨_, ⟨b, hb, rfl⟩, hk⟩ ↦ by simpa [← hk] using hb,
          fun hk ↦ ⟨σ k, ⟨k, hk, rfl⟩, σ.symm_apply_apply k⟩⟩
      right_inv := fun t ↦ Subtype.ext <| by
        ext k; simp only [Finset.mem_image]
        exact ⟨fun ⟨_, ⟨b, hb, rfl⟩, hk⟩ ↦ by simpa [← hk] using hb,
          fun hk ↦ ⟨σ.symm k, ⟨k, hk, rfl⟩, σ.apply_symm_apply k⟩⟩ }
  let eA : (↥A → ZMod 2) ≃ (↥(A.image (Finset.image σ)) → ZMod 2) :=
    Equiv.piCongrLeft' (fun _ ↦ ZMod 2) (mkEquiv A)
  let eB : (↥B → ZMod 2) ≃ (↥(B.image (Finset.image σ)) → ZMod 2) :=
    Equiv.piCongrLeft' (fun _ ↦ ZMod 2) (mkEquiv B)
  conv_lhs => rw [← rmNoisePMF_map_gCoef m (permGL σ) δ h0 h1, PMF.map_comp]
  rw [← Additive.pmfCondEnt_map_equiv_left _ eA, ← Additive.pmfCondEnt_map_equiv_right _ eB,
    PMF.map_comp, PMF.map_comp]
  congr 2; funext w
  refine Prod.ext (funext fun t ↦ ?_) (funext fun t ↦ ?_)
  · simp only [Function.comp_apply, projFull_apply, eA, mkEquiv, Equiv.piCongrLeft'_apply,
      Equiv.coe_fn_symm_mk]
    exact gCoef_permGL_apply m σ w t.1
  · simp only [Function.comp_apply, projFull_apply, eB, mkEquiv, Equiv.piCongrLeft'_apply,
      Equiv.coe_fn_symm_mk]
    exact gCoef_permGL_apply m σ w t.1

private lemma layerSetGT_image_perm (m : ℕ) (r : ℤ) (σ : Equiv.Perm (Fin m)) :
    (layerSetGT m r).image (Finset.image σ) = layerSetGT m r := by
  ext S; simp only [Finset.mem_image, mem_layerSetGT_iff]
  constructor
  · rintro ⟨T, hT, rfl⟩; rwa [Finset.card_image_of_injective _ σ.injective]
  · intro hS
    refine ⟨S.image σ.symm, by rwa [Finset.card_image_of_injective _ σ.symm.injective], ?_⟩
    ext k; simp only [Finset.mem_image]
    exact ⟨fun ⟨_, ⟨b, hb, rfl⟩, hk⟩ ↦ by simpa [← hk] using hb,
      fun hk ↦ ⟨σ.symm k, ⟨k, hk, rfl⟩, σ.apply_symm_apply k⟩⟩

private lemma filter_notMem_layerSet_image_swap (m r : ℕ) (i j : Fin m) :
    ((layerSet m r).filter fun S ↦ i ∉ S).image (Finset.image (Equiv.swap i j)) =
      (layerSet m r).filter fun S ↦ j ∉ S := by
  ext S; simp only [Finset.mem_image, Finset.mem_filter, mem_layerSet_iff]
  constructor
  · rintro ⟨T, ⟨hT, hi⟩, rfl⟩
    refine ⟨by rwa [Finset.card_image_of_injective _ (Equiv.swap i j).injective], ?_⟩
    intro hj; obtain ⟨a, ha, hsw⟩ := Finset.mem_image.mp hj
    have hai : a = i := (Equiv.swap i j).injective (by simpa using hsw)
    exact hi (hai ▸ ha)
  · rintro ⟨hS, hj⟩
    refine ⟨S.image (Equiv.swap i j),
      ⟨by rwa [Finset.card_image_of_injective _ (Equiv.swap i j).injective], ?_⟩, ?_⟩
    · intro hi; obtain ⟨a, ha, hsw⟩ := Finset.mem_image.mp hi
      have haj : a = j := (Equiv.swap i j).injective (by simpa using hsw)
      exact hj (haj ▸ ha)
    · ext k; simp only [Finset.mem_image]
      exact ⟨fun ⟨_, ⟨b, hb, rfl⟩, hk⟩ ↦ by simpa [← hk] using hb,
        fun hk ↦ ⟨Equiv.swap i j k, ⟨k, hk, rfl⟩, Equiv.swap_apply_self i j k⟩⟩

end PermSymmetry

/-! ### 3. Inequalities A & B and Layer Monotonicity -/

section LayerMonotonicityProof

/-- **Inequality A**: for `r ≤ m` and `δ ∈ [0, 1]`,
$f^{\mathrm{avg}}_{m+1, r} \le f^{\mathrm{avg}}_{m, r}$. -/
theorem rmLayerAvgEntropy_succ_le (m r : ℕ) (hr : r ≤ m) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    rmLayerAvgEntropy (m + 1) r δ h0 h1 ≤ rmLayerAvgEntropy m r δ h0 h1 := by
  let A : Fin (m + 1) → Finset (Finset (Fin (m + 1))) :=
    fun j ↦ (layerSet (m + 1) r).filter fun S ↦ j ∉ S
  have hcov : ∀ S ∈ layerSet (m + 1) r,
      m + 1 - r ≤ (Finset.univ.filter fun j : Fin (m + 1) ↦ S ∈ A j).card := fun S hS ↦ by
    have hfilt : (Finset.univ.filter fun j : Fin (m + 1) ↦ S ∈ A j) = Sᶜ := by
      ext j; simp [A, hS]
    rw [hfilt, Finset.card_compl, Fintype.card_fin, mem_layerSet_iff.mp hS]
  have hsh := pmfCondEnt_projFull_shearer (rmNoisePMF (m + 1) δ h0 h1)
    (projFull (layerSetGT (m + 1) (r : ℤ))) (layerSet (m + 1) r) Finset.univ A
    (fun j _ ↦ Finset.filter_subset _ _) hcov
  rw [← rmLayerEntropy_def] at hsh
  have hsymm : ∀ j : Fin (m + 1),
      Additive.pmfCondEnt ((rmNoisePMF (m + 1) δ h0 h1).map fun w ↦
        (projFull (A j) w, projFull (layerSetGT (m + 1) (r : ℤ)) w)) =
      Additive.pmfCondEnt ((rmNoisePMF (m + 1) δ h0 h1).map fun w ↦
        (projFull (A (Fin.last m)) w, projFull (layerSetGT (m + 1) (r : ℤ)) w)) := fun j ↦ by
    have h := pmfCondEnt_rmNoise_image_perm (m + 1) (Equiv.swap j (Fin.last m))
      (A j) (layerSetGT (m + 1) (r : ℤ)) δ h0 h1
    rw [filter_notMem_layerSet_image_swap, layerSetGT_image_perm] at h
    exact h.symm
  rw [Finset.sum_congr rfl fun j _ ↦ hsymm j, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsh
  let Clast : Finset (Finset (Fin (m + 1))) :=
    (layerSetGT (m + 1) (r : ℤ)).filter fun S ↦ Fin.last m ∉ S
  have hcoarse : Additive.pmfCondEnt ((rmNoisePMF (m + 1) δ h0 h1).map fun w ↦
        (projFull (A (Fin.last m)) w, projFull (layerSetGT (m + 1) (r : ℤ)) w)) ≤
      Additive.pmfCondEnt ((rmNoisePMF (m + 1) δ h0 h1).map fun w ↦
        (projFull (A (Fin.last m)) w, projFull Clast w)) := by
    have hle := Additive.pmfCondEnt_map_comp_right_ge
      ((rmNoisePMF (m + 1) δ h0 h1).map fun w ↦
        (projFull (A (Fin.last m)) w, projFull (layerSetGT (m + 1) (r : ℤ)) w))
      (projVec (Finset.filter_subset (fun S : Finset (Fin (m + 1)) ↦ Fin.last m ∉ S)
        (layerSetGT (m + 1) (r : ℤ))))
    rw [PMF.map_comp] at hle
    refine hle.trans_eq ?_
    congr 2; funext w
    exact Prod.ext rfl (funext fun S ↦ by simp [Clast])
  have hplot : Additive.pmfCondEnt ((rmNoisePMF (m + 1) δ h0 h1).map fun w ↦
        (projFull (A (Fin.last m)) w, projFull Clast w)) =
      rmLayerEntropy m r δ h0 h1 := by
    let eA : ↥(layerSet m r) ≃ ↥(A (Fin.last m)) :=
      { toFun := fun T ↦ ⟨T.1.map Fin.castSuccEmb, Finset.mem_filter.mpr
          ⟨by rw [mem_layerSet_iff, Finset.card_map]; exact mem_layerSet_iff.mp T.2,
           by simp [Fin.castSucc_ne_last]⟩⟩
        invFun := fun S ↦ ⟨dropLastSet S.1, by
          rw [mem_layerSet_iff, ← card_of_notMem_last (Finset.mem_filter.mp S.2).2]
          exact mem_layerSet_iff.mp (Finset.mem_filter.mp S.2).1⟩
        left_inv := fun T ↦ Subtype.ext (dropLastSet_map_castSucc T.1)
        right_inv := fun S ↦ Subtype.ext
          (eq_map_castSucc_of_notMem_last (Finset.mem_filter.mp S.2).2).symm }
    let eC : ↥(layerSetGT m (r : ℤ)) ≃ ↥Clast :=
      { toFun := fun T ↦ ⟨T.1.map Fin.castSuccEmb, Finset.mem_filter.mpr
          ⟨by rw [mem_layerSetGT_iff, Finset.card_map]; exact mem_layerSetGT_iff.mp T.2,
           by simp [Fin.castSucc_ne_last]⟩⟩
        invFun := fun S ↦ ⟨dropLastSet S.1, by
          rw [mem_layerSetGT_iff, ← card_of_notMem_last (Finset.mem_filter.mp S.2).2]
          exact mem_layerSetGT_iff.mp (Finset.mem_filter.mp S.2).1⟩
        left_inv := fun T ↦ Subtype.ext (dropLastSet_map_castSucc T.1)
        right_inv := fun S ↦ Subtype.ext
          (eq_map_castSucc_of_notMem_last (Finset.mem_filter.mp S.2).2).symm }
    let eAPi := Equiv.piCongrLeft' (fun _ ↦ ZMod 2) eA
    let eCPi := Equiv.piCongrLeft' (fun _ ↦ ZMod 2) eC
    rw [rmLayerEntropy_def, rmNoisePMF_succ_eq_plotkin, PMF.map_comp,
      ← Additive.pmfCondEnt_map_equiv_left _ eAPi, ← Additive.pmfCondEnt_map_equiv_right _ eCPi,
      PMF.map_comp, PMF.map_comp]
    congr 1
    conv_rhs => rw [← pmf_prod_map_fst' (rmNoisePMF m δ h0 h1) (rmNoisePMF m δ h0 h1),
      PMF.map_comp]
    congr 1; funext ⟨u, v⟩
    refine Prod.ext (funext fun S ↦ ?_) (funext fun S ↦ ?_)
    · simp only [projFull_apply, Function.comp_apply, eAPi, eA, Equiv.piCongrLeft'_apply,
        Equiv.coe_fn_symm_mk]
      conv_lhs => rw [eq_map_castSucc_of_notMem_last (Finset.mem_filter.mp S.2).2]
      exact plotkinCoefEquiv_apply_castSucc m u v (dropLastSet S.1)
    · simp only [projFull_apply, Function.comp_apply, eCPi, eC, Equiv.piCongrLeft'_apply,
        Equiv.coe_fn_symm_mk]
      conv_lhs => rw [eq_map_castSucc_of_notMem_last (Finset.mem_filter.mp S.2).2]
      exact plotkinCoefEquiv_apply_castSucc m u v (dropLastSet S.1)
  have hmul_le : ((m + 1 - r : ℕ) : ℝ) * rmLayerEntropy (m + 1) r δ h0 h1 ≤
      ((m + 1 : ℕ) : ℝ) * rmLayerEntropy m r δ h0 h1 := by
    have h1' := mul_le_mul_of_nonneg_left (hcoarse.trans_eq hplot) (Nat.cast_nonneg (m + 1))
    linarith
  have hbinom : (m + 1 - r) * Nat.choose (m + 1) r = (m + 1) * Nat.choose m r := by
    have h1' := Nat.add_one_mul_choose_eq m (m - r)
    rw [Nat.choose_symm hr, show m - r + 1 = m + 1 - r by omega,
      Nat.choose_symm (hr.trans (Nat.le_succ m))] at h1'
    linarith
  have hpos1 : (0 : ℝ) < (Nat.choose (m + 1) r : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (hr.trans (Nat.le_succ m)))
  have hpos2 : (0 : ℝ) < (Nat.choose m r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hr)
  have hpos3 : (0 : ℝ) < ((m + 1 - r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [rmLayerAvgEntropy_def, rmLayerAvgEntropy_def, div_le_div_iff₀ hpos1 hpos2]
  have hbinomR : ((m + 1 - r : ℕ) : ℝ) * (Nat.choose (m + 1) r : ℝ) =
      ((m + 1 : ℕ) : ℝ) * (Nat.choose m r : ℝ) := by exact_mod_cast hbinom
  have hstep : ((m + 1 - r : ℕ) : ℝ) *
        (rmLayerEntropy (m + 1) r δ h0 h1 * (Nat.choose m r : ℝ)) ≤
      ((m + 1 - r : ℕ) : ℝ) *
        (rmLayerEntropy m r δ h0 h1 * (Nat.choose (m + 1) r : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_right hmul_le hpos2.le
    calc ((m + 1 - r : ℕ) : ℝ) *
            (rmLayerEntropy (m + 1) r δ h0 h1 * (Nat.choose m r : ℝ))
        = ((m + 1 - r : ℕ) : ℝ) * rmLayerEntropy (m + 1) r δ h0 h1 * (Nat.choose m r : ℝ) := by
          ring
      _ ≤ ((m + 1 : ℕ) : ℝ) * rmLayerEntropy m r δ h0 h1 * (Nat.choose m r : ℝ) := hmul
      _ = rmLayerEntropy m r δ h0 h1 * (((m + 1 : ℕ) : ℝ) * (Nat.choose m r : ℝ)) := by ring
      _ = rmLayerEntropy m r δ h0 h1 *
            (((m + 1 - r : ℕ) : ℝ) * (Nat.choose (m + 1) r : ℝ)) := by rw [← hbinomR]
      _ = ((m + 1 - r : ℕ) : ℝ) *
            (rmLayerEntropy m r δ h0 h1 * (Nat.choose (m + 1) r : ℝ)) := by ring
  exact le_of_mul_le_mul_left hstep hpos3

/-- Bijection between `(Bc_last → ZMod 2) × (layerSetGT (m + 1) (r + 1) → ZMod 2)` and
`(layerSetGT m r → ZMod 2) × (layerSetGT m r → ZMod 2)` matching `plotkinCoefEquiv m`. -/
private def plotkinBcGTEquiv (m r : ℕ) :
    (((layerSet (m + 1) (r + 1)).filter fun S ↦ Fin.last m ∉ S) → ZMod 2) ×
        (layerSetGT (m + 1) ((r + 1 : ℕ) : ℤ) → ZMod 2) ≃
      (layerSetGT m (r : ℤ) → ZMod 2) × (layerSetGT m (r : ℤ) → ZMod 2) where
  toFun g :=
    let u : layerSetGT m (r : ℤ) → ZMod 2 := fun T ↦
      if hcard : T.1.card = r + 1 then
        g.1 ⟨T.1.map Fin.castSuccEmb, Finset.mem_filter.mpr
          ⟨by rw [mem_layerSet_iff, Finset.card_map]; exact hcard,
           by simp [Fin.castSucc_ne_last]⟩⟩
      else
        g.2 ⟨T.1.map Fin.castSuccEmb, by
          rw [mem_layerSetGT_iff, Finset.card_map]
          have := mem_layerSetGT_iff.mp T.2; omega⟩
    (u, fun T ↦ u T + g.2 ⟨insert (Fin.last m) (T.1.map Fin.castSuccEmb), by
      rw [mem_layerSetGT_iff, Finset.card_insert_of_notMem (by simp [Fin.castSucc_ne_last]),
        Finset.card_map]
      have := mem_layerSetGT_iff.mp T.2; omega⟩)
  invFun p :=
    (fun S ↦ p.1 ⟨dropLastSet S.1, by
       rw [mem_layerSetGT_iff, ← card_of_notMem_last (Finset.mem_filter.mp S.2).2,
         mem_layerSet_iff.mp (Finset.mem_filter.mp S.2).1]; omega⟩,
     fun S ↦
       if hlast : Fin.last m ∈ S.1 then
         have hgt : dropLastSet S.1 ∈ layerSetGT m (r : ℤ) := by
           rw [mem_layerSetGT_iff]
           have h1 := mem_layerSetGT_iff.mp S.2; have h2 := card_of_mem_last hlast; omega
         p.1 ⟨dropLastSet S.1, hgt⟩ + p.2 ⟨dropLastSet S.1, hgt⟩
       else
         have hgt : dropLastSet S.1 ∈ layerSetGT m (r : ℤ) := by
           rw [mem_layerSetGT_iff, ← card_of_notMem_last hlast]
           have := mem_layerSetGT_iff.mp S.2; omega
         p.1 ⟨dropLastSet S.1, hgt⟩)
  left_inv g := Prod.ext
    (funext fun S ↦ by
      have hcard : (dropLastSet S.1).card = r + 1 := by
        rw [← card_of_notMem_last (Finset.mem_filter.mp S.2).2]
        exact mem_layerSet_iff.mp (Finset.mem_filter.mp S.2).1
      simp only [hcard, ↓reduceDIte]
      exact congrArg g.1
        (Subtype.ext (eq_map_castSucc_of_notMem_last (Finset.mem_filter.mp S.2).2).symm))
    (funext fun S ↦ by
      by_cases hlast : Fin.last m ∈ S.1
      · simp only [hlast, ↓reduceDIte]
        rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
        exact congrArg g.2 (Subtype.ext (eq_insert_last_of_mem_last hlast).symm)
      · have hne : (dropLastSet S.1).card ≠ r + 1 := by
          rw [← card_of_notMem_last hlast]; have := mem_layerSetGT_iff.mp S.2; omega
        simp only [hlast, hne, ↓reduceDIte]
        exact congrArg g.2 (Subtype.ext (eq_map_castSucc_of_notMem_last hlast).symm))
  right_inv p := Prod.ext
    (funext fun T ↦ by
      by_cases hcard : T.1.card = r + 1
      · simp only [hcard, ↓reduceDIte, dropLastSet_map_castSucc, Subtype.coe_eta]
      · have hnot : Fin.last m ∉ T.1.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
        simp only [hcard, hnot, ↓reduceDIte, dropLastSet_map_castSucc, Subtype.coe_eta])
    (funext fun T ↦ by
      have hmem : Fin.last m ∈ insert (Fin.last m) (T.1.map Fin.castSuccEmb) :=
        Finset.mem_insert_self _ _
      by_cases hcard : T.1.card = r + 1
      · simp only [hcard, hmem, ↓reduceDIte, dropLastSet_map_castSucc, dropLastSet_insert_last,
          Subtype.coe_eta, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      · have hnot : Fin.last m ∉ T.1.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
        simp only [hcard, hnot, hmem, ↓reduceDIte, dropLastSet_map_castSucc,
          dropLastSet_insert_last, Subtype.coe_eta, ← add_assoc, CharTwo.add_self_eq_zero,
          zero_add])

/-- **Inequality B**: for `r ≤ m` and `δ ∈ [0, 1]`,
$f^{\mathrm{avg}}_{m, r} \le f^{\mathrm{avg}}_{m+1, r+1}$. -/
theorem rmLayerAvgEntropy_le_succ_succ (m r : ℕ) (hr : r ≤ m) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    rmLayerAvgEntropy m r δ h0 h1 ≤ rmLayerAvgEntropy (m + 1) (r + 1) δ h0 h1 := by
  let Bc : Fin (m + 1) → Finset (Finset (Fin (m + 1))) :=
    fun j ↦ (layerSet (m + 1) (r + 1)).filter fun S ↦ j ∉ S
  have hcov : ∀ S ∈ layerSet (m + 1) (r + 1),
      m - r ≤ (Finset.univ.filter fun j : Fin (m + 1) ↦ S ∈ Bc j).card := fun S hS ↦ by
    have hfilt : (Finset.univ.filter fun j : Fin (m + 1) ↦ S ∈ Bc j) = Sᶜ := by
      ext j; simp [Bc, hS]
    rw [hfilt, Finset.card_compl, Fintype.card_fin, mem_layerSet_iff.mp hS]; omega
  have hsh := pmfCondEnt_projFull_shearer (rmNoisePMF (m + 1) δ h0 h1)
    (projFull (layerSetGT (m + 1) ((r + 1 : ℕ) : ℤ))) (layerSet (m + 1) (r + 1)) Finset.univ Bc
    (fun j _ ↦ Finset.filter_subset _ _) hcov
  rw [← rmLayerEntropy_def] at hsh
  have hsymm : ∀ j : Fin (m + 1),
      Additive.pmfCondEnt ((rmNoisePMF (m + 1) δ h0 h1).map fun w ↦
        (projFull (Bc j) w, projFull (layerSetGT (m + 1) ((r + 1 : ℕ) : ℤ)) w)) =
      Additive.pmfCondEnt ((rmNoisePMF (m + 1) δ h0 h1).map fun w ↦
        (projFull (Bc (Fin.last m)) w, projFull (layerSetGT (m + 1) ((r + 1 : ℕ) : ℤ)) w)) :=
    fun j ↦ by
      have h := pmfCondEnt_rmNoise_image_perm (m + 1) (Equiv.swap j (Fin.last m))
        (Bc j) (layerSetGT (m + 1) ((r + 1 : ℕ) : ℤ)) δ h0 h1
      rw [filter_notMem_layerSet_image_swap, layerSetGT_image_perm] at h
      exact h.symm
  rw [Finset.sum_congr rfl fun j _ ↦ hsymm j, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsh
  have hH_top : InformationTheory.pmfEntropyBase 2
        ((rmNoisePMF (m + 1) δ h0 h1).map fun w ↦
          (projFull (layerSet (m + 1) (r + 1)) w,
            projFull (layerSetGT (m + 1) ((r + 1 : ℕ) : ℤ)) w)) =
      InformationTheory.pmfEntropyBase 2
        ((rmNoisePMF (m + 1) δ h0 h1).map (projFull (layerSetGT (m + 1) (r : ℤ)))) := by
    have hunion : layerSetGT (m + 1) (r : ℤ) =
        layerSet (m + 1) (r + 1) ∪ layerSetGT (m + 1) ((r + 1 : ℕ) : ℤ) := by
      have h := layerSetGT_pred_eq_union (m + 1) (r + 1)
      rwa [show ((r + 1 : ℕ) : ℤ) - 1 = (r : ℤ) by omega] at h
    let eU : (layerSet (m + 1) (r + 1) → ZMod 2) ×
          (layerSetGT (m + 1) ((r + 1 : ℕ) : ℤ) → ZMod 2) ≃
        (layerSetGT (m + 1) (r : ℤ) → ZMod 2) :=
      { toFun := fun p S ↦
          if hS : S.1 ∈ layerSet (m + 1) (r + 1) then p.1 ⟨S.1, hS⟩
          else p.2 ⟨S.1, (Finset.mem_union.mp (hunion ▸ S.2)).resolve_left hS⟩
        invFun := fun g ↦
          (fun S ↦ g ⟨S.1, hunion ▸ Finset.mem_union_left _ S.2⟩,
           fun S ↦ g ⟨S.1, hunion ▸ Finset.mem_union_right _ S.2⟩)
        left_inv := fun p ↦ Prod.ext (funext fun S ↦ by simp [S.2])
          (funext fun S ↦ by
            simp [Finset.disjoint_right.mp (disjoint_layerSet_layerSetGT (m + 1) (r + 1)) S.2])
        right_inv := fun g ↦ funext fun S ↦ by
          by_cases hS : S.1 ∈ layerSet (m + 1) (r + 1) <;> simp [hS] }
    rw [← Additive.pmfEntropyBase_two_map_of_injective _ eU.injective, PMF.map_comp]
    congr 2; funext w; funext S
    simp [eU]
  have hH_bc : InformationTheory.pmfEntropyBase 2
        ((rmNoisePMF (m + 1) δ h0 h1).map fun w ↦
          (projFull (Bc (Fin.last m)) w,
            projFull (layerSetGT (m + 1) ((r + 1 : ℕ) : ℤ)) w)) =
      2 * InformationTheory.pmfEntropyBase 2
        ((rmNoisePMF m δ h0 h1).map (projFull (layerSetGT m (r : ℤ)))) := by
    have hlaw : ((rmNoisePMF (m + 1) δ h0 h1).map fun w ↦
          (projFull (Bc (Fin.last m)) w,
            projFull (layerSetGT (m + 1) ((r + 1 : ℕ) : ℤ)) w)).map (plotkinBcGTEquiv m r) =
        ((rmNoisePMF m δ h0 h1).map (projFull (layerSetGT m (r : ℤ)))).prod
          ((rmNoisePMF m δ h0 h1).map (projFull (layerSetGT m (r : ℤ)))) := by
      rw [rmNoisePMF_succ_eq_plotkin, PMF.map_comp, PMF.map_comp, ← pmf_prod_map_prodMap']
      congr 1; funext ⟨u, v⟩
      have hu : ∀ T : layerSetGT m (r : ℤ),
          (if hcard : T.1.card = r + 1 then
              plotkinCoefEquiv m (u, v) (T.1.map Fin.castSuccEmb)
            else plotkinCoefEquiv m (u, v) (T.1.map Fin.castSuccEmb)) = u T.1 := fun T ↦ by
        split_ifs <;> exact plotkinCoefEquiv_apply_castSucc m u v T.1
      refine Prod.ext (funext fun T ↦ ?_) (funext fun T ↦ ?_)
      · simpa only [Function.comp_apply, Prod.map_apply, plotkinBcGTEquiv, Equiv.coe_fn_mk,
          projFull_apply] using hu T
      · simp only [Function.comp_apply, Prod.map_apply, plotkinBcGTEquiv, Equiv.coe_fn_mk,
          projFull_apply]
        rw [hu T, plotkinCoefEquiv_apply_insert_last, ← add_assoc, CharTwo.add_self_eq_zero,
          zero_add]
    rw [← Additive.pmfEntropyBase_two_map_of_injective _ (plotkinBcGTEquiv m r).injective, hlaw,
      Additive.pmfEntropyBase_two_prod]; ring
  have hdiff : rmLayerEntropy (m + 1) (r + 1) δ h0 h1 -
        Additive.pmfCondEnt ((rmNoisePMF (m + 1) δ h0 h1).map fun w ↦
          (projFull (Bc (Fin.last m)) w, projFull (layerSetGT (m + 1) ((r + 1 : ℕ) : ℤ)) w)) ≥
      rmLayerEntropy m r δ h0 h1 := by
    have hsnd1 : ((rmNoisePMF (m + 1) δ h0 h1).map fun w ↦
        (projFull (layerSet (m + 1) (r + 1)) w,
          projFull (layerSetGT (m + 1) ((r + 1 : ℕ) : ℤ)) w)).map Prod.snd =
        (rmNoisePMF (m + 1) δ h0 h1).map (projFull (layerSetGT (m + 1) ((r + 1 : ℕ) : ℤ))) :=
      PMF.map_comp ..
    have hsnd2 : ((rmNoisePMF (m + 1) δ h0 h1).map fun w ↦
        (projFull (Bc (Fin.last m)) w,
          projFull (layerSetGT (m + 1) ((r + 1 : ℕ) : ℤ)) w)).map Prod.snd =
        (rmNoisePMF (m + 1) δ h0 h1).map (projFull (layerSetGT (m + 1) ((r + 1 : ℕ) : ℤ))) :=
      PMF.map_comp ..
    rw [rmLayerEntropy_def, Additive.pmfCondEnt_def, Additive.pmfCondEnt_def, hsnd1, hsnd2,
      hH_top, hH_bc, pmfEntropyBase_rmNoisePMF_gt_succ, sub_sub_sub_cancel_right,
      add_sub_cancel_left]
    have hruz := condRuzsaDist_rmLayerGTJointPMF m r δ h0 h1
    have hnn := Additive.condRuzsaDist_nonneg
      (rmLayerGTJointPMF m r δ h0 h1) (rmLayerGTJointPMF m r δ h0 h1)
    exact sub_nonneg.mp (hruz ▸ hnn)
  have hsubR : ((m + 1 : ℕ) : ℝ) - ((m - r : ℕ) : ℝ) = ((r + 1 : ℕ) : ℝ) := by
    have hnat : (m - r) + (r + 1) = m + 1 := by omega
    have hR : ((m - r : ℕ) : ℝ) + ((r + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hmul_ge : ((m + 1 : ℕ) : ℝ) * rmLayerEntropy m r δ h0 h1 ≤
      ((r + 1 : ℕ) : ℝ) * rmLayerEntropy (m + 1) (r + 1) δ h0 h1 := by
    have h1' := mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg (m + 1))
    rw [mul_sub] at h1'
    have h2' : ((r + 1 : ℕ) : ℝ) * rmLayerEntropy (m + 1) (r + 1) δ h0 h1 =
        ((m + 1 : ℕ) : ℝ) * rmLayerEntropy (m + 1) (r + 1) δ h0 h1 -
          ((m - r : ℕ) : ℝ) * rmLayerEntropy (m + 1) (r + 1) δ h0 h1 := by
      rw [← sub_mul, hsubR]
    linarith
  have hbinomR : ((m + 1 : ℕ) : ℝ) * (Nat.choose m r : ℝ) =
      (Nat.choose (m + 1) (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq m r
  have hpos1 : (0 : ℝ) < (Nat.choose m r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hr)
  have hpos2 : (0 : ℝ) < (Nat.choose (m + 1) (r + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.succ_le_succ hr))
  have hpos3 : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos r)
  rw [rmLayerAvgEntropy_def, rmLayerAvgEntropy_def, div_le_div_iff₀ hpos1 hpos2]
  have hstep : ((r + 1 : ℕ) : ℝ) *
        (rmLayerEntropy m r δ h0 h1 * (Nat.choose (m + 1) (r + 1) : ℝ)) ≤
      ((r + 1 : ℕ) : ℝ) *
        (rmLayerEntropy (m + 1) (r + 1) δ h0 h1 * (Nat.choose m r : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_right hmul_ge hpos1.le
    calc ((r + 1 : ℕ) : ℝ) *
            (rmLayerEntropy m r δ h0 h1 * (Nat.choose (m + 1) (r + 1) : ℝ))
        = rmLayerEntropy m r δ h0 h1 *
            ((Nat.choose (m + 1) (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ)) := by ring
      _ = rmLayerEntropy m r δ h0 h1 * (((m + 1 : ℕ) : ℝ) * (Nat.choose m r : ℝ)) := by
          rw [← hbinomR]
      _ = ((m + 1 : ℕ) : ℝ) * rmLayerEntropy m r δ h0 h1 * (Nat.choose m r : ℝ) := by ring
      _ ≤ ((r + 1 : ℕ) : ℝ) * rmLayerEntropy (m + 1) (r + 1) δ h0 h1 * (Nat.choose m r : ℝ) := hmul
      _ = ((r + 1 : ℕ) : ℝ) *
            (rmLayerEntropy (m + 1) (r + 1) δ h0 h1 * (Nat.choose m r : ℝ)) := by ring
  exact le_of_mul_le_mul_left hstep hpos3

/-- **Layer monotonicity**: for `0 ≤ r < m` and `δ ∈ [0, 1]`,
$$f^{\mathrm{avg}}_{m+1, r} \le f^{\mathrm{avg}}_{m, r} \le f^{\mathrm{avg}}_{m, r+1}.$$ -/
theorem layer_monotonicity (m r : ℕ) (hr : r < m) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    rmLayerAvgEntropy (m + 1) r δ h0 h1 ≤ rmLayerAvgEntropy m r δ h0 h1 ∧
      rmLayerAvgEntropy m r δ h0 h1 ≤ rmLayerAvgEntropy m (r + 1) δ h0 h1 :=
  ⟨rmLayerAvgEntropy_succ_le m r hr.le δ h0 h1,
    (rmLayerAvgEntropy_le_succ_succ m r hr.le δ h0 h1).trans
      (rmLayerAvgEntropy_succ_le m (r + 1) hr δ h0 h1)⟩

/-- Monotonicity of `rmLayerAvgEntropy m r` in `r` for `r₁ ≤ r₂ ≤ m`. -/
theorem rmLayerAvgEntropy_mono_right {m r₁ r₂ : ℕ} (h12 : r₁ ≤ r₂) (h2m : r₂ ≤ m)
    (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    rmLayerAvgEntropy m r₁ δ h0 h1 ≤ rmLayerAvgEntropy m r₂ δ h0 h1 := by
  induction r₂ with
  | zero => rw [Nat.le_zero.mp h12]
  | succ k ih =>
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · exact le_rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le h2m)).trans
        (layer_monotonicity m k h2m δ h0 h1).2

/-- Antitonicity of `rmLayerAvgEntropy m r` in `m` for `r ≤ m₁ ≤ m₂`. -/
theorem rmLayerAvgEntropy_anti_left {m₁ m₂ r : ℕ} (hr : r ≤ m₁) (h12 : m₁ ≤ m₂)
    (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    rmLayerAvgEntropy m₂ r δ h0 h1 ≤ rmLayerAvgEntropy m₁ r δ h0 h1 := by
  induction m₂ with
  | zero => rw [Nat.le_zero.mp h12]
  | succ k ih =>
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · exact le_rfl
    · exact (rmLayerAvgEntropy_succ_le k r (hr.trans (Nat.lt_succ_iff.mp hlt)) δ h0 h1).trans
        (ih (Nat.lt_succ_iff.mp hlt))

end LayerMonotonicityProof

end Papers.arxiv_2411_13493
