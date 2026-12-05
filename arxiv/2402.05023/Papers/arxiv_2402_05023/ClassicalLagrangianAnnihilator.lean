module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Hartl, Conrad Gstöttner, Bernd Kolar,
   Markus Schöberl, "On the Exact Linearization of Minimally Underactuated Configuration Flat
   Lagrangian Systems in Generalized State Representation", arXiv:2402.05023,
   https://arxiv.org/abs/2402.05023, DOI: https://doi.org/10.1016/j.ifacol.2024.10.176. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05023.ClassicalLagrangianTimeReversal

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Smooth Input-Matrix Annihilators and Adapted Lagrangian Identity

This module supplies the smooth local annihilator `ann(q)` of `G(q)ᵀ` and the adapted-coordinate
Lagrangian identity (`ḡ(q) · ā + v̄ᵀ B̄(q) v̄ + H₀(q) = 0`) used to derive `R ≤ 4`
in `ClassicalLagrangianBounds.lean` for any minimally underactuated configuration flat classical
Lagrangian control system `C : ConfigFlatClassicalLC p` in `arXiv:2402.05023`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2402_05023.exists_smooth_inputAnnihilator`
* `Papers.arxiv_2402_05023.AdaptedAnnihilatorSetup`
* `Papers.arxiv_2402_05023.AdaptedAnnihilatorSetup.identity`

## Source correspondence

Supports Section 3 (`\label{R_1}`, `main.tex:149–153`) of `main.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_05023

open Filter Set Topology
open scoped ContDiff Matrix

section SmoothAnnihilator

lemma contDiffOn_coordGrad_bounds {p : ℕ} {f : (Fin p → ℝ) → ℝ} {U : Set (Fin p → ℝ)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (l : Fin p) :
    ContDiffOn ℝ ∞ (fun q ↦ AdjointSensitivity.coordGrad f q l) U := by
  have hun : ContDiffOn ℝ (∞ + 1) (Function.uncurry fun (_ : Unit) q ↦ f q) (Set.univ ×ˢ U) :=
    hf.comp contDiffOn_snd fun _ h ↦ h.2
  have hc : ContDiffOn ℝ ∞ (fun _ : Unit × (Fin p → ℝ) ↦ (Pi.single l (1 : ℝ) : Fin p → ℝ))
      (Set.univ ×ˢ U) := contDiffOn_const
  exact (((hun.fderiv_right hU).clm_apply hc).comp
    (contDiffOn_const.prodMk contDiffOn_id) fun _ hq ↦ ⟨Set.mem_univ (), hq⟩).congr
    fun q _ ↦ by rw [AdjointSensitivity.coordGrad_apply]; rfl

private lemma contDiffOn_finprod_bounds {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → E → ℝ) (D : Set E) (hf : ∀ i ∈ s, ContDiffOn ℝ ∞ (f i) D) :
    ContDiffOn ℝ ∞ (fun x ↦ ∏ i ∈ s, f i x) D := by
  have heq : (fun x ↦ ∏ i ∈ s, f i x) = ∏ i ∈ s, f i := by ext x; simp
  rw [heq]
  exact Finset.prod_induction _ (fun g ↦ ContDiffOn ℝ ∞ g D)
    (fun _ _ h₁ h₂ ↦ h₁.mul h₂) (contDiffOn_const (c := 1)) hf

lemma contDiffOn_matrix_det {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E → Matrix (Fin n) (Fin n) ℝ) (D : Set E)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ A x i j) D) :
    ContDiffOn ℝ ∞ (fun x ↦ (A x).det) D := by
  simp only [Matrix.det_apply']
  refine ContDiffOn.sum fun σ _ ↦ contDiffOn_const.mul <|
    contDiffOn_finprod_bounds _ (fun i x ↦ A x (σ i) i) D fun i _ ↦ hA (σ i) i

private lemma contDiffOn_matrix_adjugate {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (A : E → Matrix (Fin n) (Fin n) ℝ) (D : Set E)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ A x i j) D) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun x ↦ (A x).adjugate i j) D := by
  have heq : (fun x ↦ (A x).adjugate i j) = fun x ↦ ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ k : Fin n,
        if σ k = j then (if k = i then (1 : ℝ) else 0) else A x (σ k) k := by
    ext x; rw [Matrix.adjugate_apply, Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ ↦ congrArg _ <| Finset.prod_congr rfl fun k _ ↦ ?_
    change Matrix.updateRow (A x) j (Pi.single i 1) (σ k) k = _
    by_cases hkj : σ k = j <;> simp [hkj, Pi.single_apply]
  rw [heq]
  refine ContDiffOn.sum fun σ _ ↦ contDiffOn_const.mul <| contDiffOn_finprod_bounds _
    (fun k x ↦ if σ k = j then (if k = i then (1 : ℝ) else 0) else A x (σ k) k) D fun k _ ↦ ?_
  by_cases hkj : σ k = j
  · simp only [hkj, ↓reduceIte]; exact contDiffOn_const
  · simp only [hkj, ↓reduceIte]; exact hA (σ k) k

lemma contDiffOn_matrix_inv {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E → Matrix (Fin n) (Fin n) ℝ) (D : Set E)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ A x i j) D) (hdet : ∀ x ∈ D, (A x).det ≠ 0)
    (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun x ↦ (A x)⁻¹ i j) D :=
  (((contDiffOn_matrix_det A D hA).inv hdet).mul (contDiffOn_matrix_adjugate A D hA i j)).congr
    fun x hx ↦ by
      have hmul : (((A x).det⁻¹ • (A x).adjugate) * A x) = 1 := by
        rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ (hdet x hx),
          one_smul]
      rw [Matrix.inv_eq_left_inv hmul]; rfl

/-- Given `qs ∈ C.mech.domain` where the `p × (p - 1)` input matrix `G(q)` has rank `p - 1`,
constructs a `C^∞` annihilator `ann : (Fin p → ℝ) → Fin p → ℝ` satisfying `G(q)ᵀ *ᵥ ann q = 0`
everywhere and `ann qs i₀ ≠ 0` for some coordinate `i₀ : Fin p`. -/
theorem exists_smooth_inputAnnihilator {p : ℕ} (C : ConfigFlatClassicalLC p)
    {qs : Fin p → ℝ} (hqs : qs ∈ C.mech.domain) :
    ∃ (ann : (Fin p → ℝ) → Fin p → ℝ) (i₀ : Fin p),
      (∀ i, ContDiffOn ℝ ∞ (fun q ↦ ann q i) C.mech.domain) ∧
      (∀ q, (C.mech.inputMatrix q)ᵀ *ᵥ ann q = 0) ∧
      ann qs i₀ ≠ 0 := by
  let p₁ := p - 1
  have hp_eq : p₁ + 1 = p := by have := C.two_le_p; omega
  let eP : Fin (p₁ + 1) ≃ Fin p := finCongr hp_eq
  let G0 : Matrix (Fin p) (Fin p₁) ℝ := C.mech.inputMatrix qs
  have hG0T_rank : G0ᵀ.rank = p₁ := by
    rw [Matrix.rank_transpose]; exact C.rank_inputMatrix qs hqs
  have hspan : Submodule.span ℝ (Set.range G0ᵀ.col) = ⊤ := by
    have hrange : LinearMap.range G0ᵀ.mulVecLin = Submodule.span ℝ (Set.range G0ᵀ.col) := by
      ext y
      constructor
      · rintro ⟨v, rfl⟩
        have hv : G0ᵀ.mulVecLin v = ∑ k : Fin p, v k • G0ᵀ.col k := by
          ext j; simp [Matrix.vecMul, dotProduct]
        rw [hv]
        exact Submodule.sum_mem _ fun k _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
      · intro hy
        refine Submodule.span_induction (fun _ ⟨k, hk⟩ ↦ ?_) ⟨0, by simp⟩
          (fun _ _ _ _ ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ ↦ ⟨v₁ + v₂, by rw [map_add, hv₁, hv₂]⟩)
          (fun c _ _ ⟨v, hv⟩ ↦ ⟨c • v, by rw [map_smul, hv]⟩) hy
        rw [← hk]
        refine ⟨Pi.single k 1, by
          ext j; simp [Matrix.vecMul, dotProduct, Pi.single_apply]⟩
    have hfr : Module.finrank ℝ (LinearMap.range G0ᵀ.mulVecLin) =
        Module.finrank ℝ (Fin p₁ → ℝ) := by
      rw [Module.finrank_pi, Fintype.card_fin]; exact hG0T_rank
    exact hrange ▸ Submodule.eq_top_of_finrank_eq hfr
  obtain ⟨κ, a, ha_inj, hspan_a, hli_a⟩ := exists_linearIndependent' ℝ G0ᵀ.col
  have : Fintype κ := Fintype.ofInjective a ha_inj
  have hcard_le : Fintype.card κ ≤ p₁ := by
    have h := hli_a.fintype_card_le_finrank
    simpa [Module.finrank_pi] using h
  have hcard_ge : p₁ ≤ Fintype.card κ := by
    have h1 := finrank_span_le_card (R := ℝ) (Set.range (G0ᵀ.col ∘ a))
    rw [hspan_a.trans hspan, finrank_top, Module.finrank_pi, Fintype.card_fin] at h1
    have h2 : (Set.range (G0ᵀ.col ∘ a)).toFinset.card ≤ Fintype.card κ := by
      rw [Set.toFinset_range]
      exact Finset.card_image_le.trans (by simp)
    exact h1.trans h2
  have hcard : Fintype.card κ = p₁ := le_antisymm hcard_le hcard_ge
  let S : Finset (Fin (p₁ + 1)) := Finset.univ.image (eP.symm ∘ a)
  have hScard : S.card = p₁ := by
    rw [Finset.card_image_of_injective _ (eP.symm.injective.comp ha_inj)]
    change Fintype.card κ = p₁
    exact hcard
  have hdiff_card : (Finset.univ \ S).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin,
      hScard]
    omega
  obtain ⟨i₀', hi₀'⟩ := Finset.card_eq_one.mp hdiff_card
  have hmem_S : ∀ x : Fin (p₁ + 1), x ≠ i₀' → x ∈ S := fun x hx ↦ by
    by_contra hnot
    have hx_diff : x ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnot⟩
    rw [hi₀', Finset.mem_singleton] at hx_diff
    exact hx hx_diff
  have hex_pre : ∀ k : Fin p₁, ∃ c : κ, a c = eP (i₀'.succAbove k) := fun k ↦ by
    have hmk : i₀'.succAbove k ∈ S := hmem_S _ (Fin.succAbove_ne i₀' k)
    obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hmk
    exact ⟨c, eP.symm.injective hc⟩
  let g : Fin p₁ → κ := fun k ↦ Classical.choose (hex_pre k)
  have hg_eq : a ∘ g = fun k ↦ eP (i₀'.succAbove k) :=
    funext fun k ↦ Classical.choose_spec (hex_pre k)
  have hg_inj : Function.Injective g := fun k₁ k₂ h ↦
    Fin.succAbove_right_injective <| eP.injective <| by
      have h1 := congrFun hg_eq k₁
      have h2 := congrFun hg_eq k₂
      dsimp only [Function.comp_apply] at h1 h2
      rw [← h1, ← h2, h]
  let subM : (Fin p → ℝ) → Matrix (Fin p₁) (Fin p₁) ℝ := fun q ↦
    Matrix.of fun j k ↦ (C.mech.inputMatrix q)ᵀ j (eP (i₀'.succAbove k))
  have hsub_li : LinearIndependent ℝ (subM qs).col := by
    have hcol : (subM qs).col = G0ᵀ.col ∘ a ∘ g := by
      ext k j
      change (C.mech.inputMatrix qs)ᵀ j (eP (i₀'.succAbove k)) =
        (C.mech.inputMatrix qs)ᵀ j (a (g k))
      have hk := congrFun hg_eq k
      dsimp only [Function.comp_apply] at hk
      rw [hk]
    rw [hcol]
    exact hli_a.comp g hg_inj
  have hinj_sub : Function.Injective (subM qs).mulVec := by
    intro v₁ v₂ hveq
    have hsub0 : ∑ k : Fin p₁, (v₁ - v₂) k • (subM qs).col k = 0 := by
      have h0 : (subM qs) *ᵥ (v₁ - v₂) = 0 := by rw [Matrix.mulVec_sub, hveq, sub_self]
      ext j
      have hj := congr_fun h0 j
      simpa [Matrix.mulVec, dotProduct, mul_comm] using hj
    have h0 := (Fintype.linearIndependent_iff.mp hsub_li) (v₁ - v₂) hsub0
    ext k; exact sub_eq_zero.mp (h0 k)
  have hsub_det : (subM qs).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj_sub)).ne_zero
  let row₀ : (Fin p → ℝ) → Fin p₁ → ℝ := fun q j ↦ (C.mech.inputMatrix q)ᵀ j (eP i₀')
  let ann : (Fin p → ℝ) → Fin p → ℝ := fun q i ↦
    (if i = eP i₀' then (subM q).det else 0) -
      ∑ k : Fin p₁, if i = eP (i₀'.succAbove k) then
        ((subM q).adjugate *ᵥ row₀ q) k else 0
  refine ⟨ann, eP i₀', ?_, ?_, ?_⟩
  · intro i
    have hsub_cd : ∀ j k, ContDiffOn ℝ ∞ (fun q ↦ subM q j k) C.mech.domain := fun j k ↦
      C.mech.smooth_inputMatrix (eP (i₀'.succAbove k)) j
    have hrow_cd : ∀ j, ContDiffOn ℝ ∞ (fun q ↦ row₀ q j) C.mech.domain := fun j ↦
      C.mech.smooth_inputMatrix (eP i₀') j
    have hdet_cd : ContDiffOn ℝ ∞ (fun q ↦ (subM q).det) C.mech.domain :=
      contDiffOn_matrix_det subM C.mech.domain hsub_cd
    have hadj_mul_cd : ∀ k, ContDiffOn ℝ ∞ (fun q ↦ ((subM q).adjugate *ᵥ row₀ q) k)
        C.mech.domain := fun k ↦ by
      simp only [Matrix.mulVec, dotProduct]
      exact ContDiffOn.sum fun j _ ↦
        (contDiffOn_matrix_adjugate subM C.mech.domain hsub_cd k j).mul (hrow_cd j)
    refine ContDiffOn.sub ?_ (ContDiffOn.sum fun k _ ↦ ?_)
    · by_cases hi : i = eP i₀'
      · simpa only [hi, ↓reduceIte] using hdet_cd
      · simpa only [hi, ↓reduceIte] using contDiffOn_const
    · by_cases hi : i = eP (i₀'.succAbove k)
      · simpa only [hi, ↓reduceIte] using hadj_mul_cd k
      · simpa only [hi, ↓reduceIte] using contDiffOn_const
  · intro q
    ext j
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
    change ∑ i : Fin p, (C.mech.inputMatrix q)ᵀ j i * ann q i = 0
    rw [← eP.sum_comp (fun x : Fin p ↦ (C.mech.inputMatrix q)ᵀ j x * ann q x),
      Fin.sum_univ_succAbove _ i₀']
    have hann0 : ann q (eP i₀') = (subM q).det := by
      have hne : ∀ k : Fin p₁, eP i₀' ≠ eP (i₀'.succAbove k) := fun k h ↦
        Fin.succAbove_ne i₀' k (eP.injective h).symm
      simp only [ann, ↓reduceIte]
      have hsum0 : ∑ k : Fin p₁, (if eP i₀' = eP (i₀'.succAbove k) then
          ((subM q).adjugate *ᵥ row₀ q) k else 0) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ ite_eq_right (hne k)
      rw [hsum0, sub_zero]
    have hannk : ∀ k : Fin p₁, ann q (eP (i₀'.succAbove k)) = -((subM q).adjugate *ᵥ row₀ q) k := by
      intro k
      have hne0 : eP (i₀'.succAbove k) ≠ eP i₀' := fun h ↦
        Fin.succAbove_ne i₀' k (eP.injective h)
      simp only [ann, ite_eq_right hne0, zero_sub]
      congr 1
      rw [Finset.sum_eq_single k]
      · simp
      · intro k' _ hk'
        have hne' : eP (i₀'.succAbove k) ≠ eP (i₀'.succAbove k') := fun h ↦
          hk' (Fin.succAbove_right_injective (eP.injective h)).symm
        exact ite_eq_right hne'
      · intro hnot; exact (hnot (Finset.mem_univ k)).elim
    rw [hann0]
    have hsum_k : ∑ k : Fin p₁, (C.mech.inputMatrix q)ᵀ j (eP (i₀'.succAbove k)) *
        ann q (eP (i₀'.succAbove k)) = -(subM q).det * row₀ q j := by
      calc ∑ k : Fin p₁, (C.mech.inputMatrix q)ᵀ j (eP (i₀'.succAbove k)) *
            ann q (eP (i₀'.succAbove k))
          = - ∑ k : Fin p₁, subM q j k * ((subM q).adjugate *ᵥ row₀ q) k := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [hannk k]; change subM q j k * (-_) = _ ; ring
        _ = -((subM q *ᵥ ((subM q).adjugate *ᵥ row₀ q)) j) := rfl
        _ = -(((subM q * (subM q).adjugate) *ᵥ row₀ q) j) := by rw [Matrix.mulVec_mulVec]
        _ = -((subM q).det * row₀ q j) := by
            rw [Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
              smul_eq_mul]
        _ = -(subM q).det * row₀ q j := by ring
    rw [hsum_k]
    change row₀ q j * (subM q).det + -(subM q).det * row₀ q j = 0
    ring
  · have hann0 : ann qs (eP i₀') = (subM qs).det := by
      have hne : ∀ k : Fin p₁, eP i₀' ≠ eP (i₀'.succAbove k) := fun k h ↦
        Fin.succAbove_ne i₀' k (eP.injective h).symm
      simp only [ann, ↓reduceIte]
      have hsum0 : ∑ k : Fin p₁, (if eP i₀' = eP (i₀'.succAbove k) then
          ((subM qs).adjugate *ᵥ row₀ qs) k else 0) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ ite_eq_right (hne k)
      rw [hsum0, sub_zero]
    rw [hann0]
    exact hsub_det

/-- Step-vector shift extracting orders `1..B+1` from a jet in `JetSpace 0 (B + 1)`. -/
def jetStepVecB {m : ℕ} (B : MultiIndex m)
    (Y : JetSpace 0 (B + MultiIndex.const m 1)) : JetSpace 0 B :=
  fun idx ↦ Y ⟨idx.1, ⟨idx.2.1 + 1, by have := idx.2.2.1; omega,
    by have := idx.2.2.2; simp only [Pi.add_apply, MultiIndex.const_apply]; omega⟩⟩

lemma jetTotalDeriv_eq_fderiv_step {m : ℕ} {ι : Type*} [Finite ι] {B : MultiIndex m}
    {F : JetSpace 0 B → (ι → ℝ)} {Y : JetSpace 0 (B + MultiIndex.const m 1)}
    (hdiff : DifferentiableAt ℝ F
      (jetRestrict le_rfl (MultiIndex.le_add_const B one_pos.le) Y)) :
    jetTotalDeriv F Y =
      fderiv ℝ F
        (jetRestrict le_rfl (MultiIndex.le_add_const B one_pos.le) Y) (jetStepVecB B Y) := by
  rw [jetTotalDeriv_def, AdjointSensitivity.coordJacobian_mulVec hdiff]; rfl

lemma dotProduct_mulVec_transpose {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ)
    (x : Fin n → ℝ) (y : Fin k → ℝ) :
    (Aᵀ *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (A *ᵥ y) := by
  calc (Aᵀ *ᵥ x) ⬝ᵥ y = y ⬝ᵥ (Aᵀ *ᵥ x) := dotProduct_comm _ _
    _ = (Matrix.vecMul y Aᵀ) ⬝ᵥ x := Matrix.dotProduct_mulVec y Aᵀ x
    _ = (A *ᵥ y) ⬝ᵥ x := by rw [Matrix.vecMul_transpose]
    _ = x ⬝ᵥ (A *ᵥ y) := dotProduct_comm _ _

end SmoothAnnihilator

section AdaptedAnnihilator

/-- Data packaging a regular state transformation `T` and a smooth input-matrix annihilator `ann`
with `ann q_s i₀ ≠ 0` at the equilibrium `q_s = C.Fq y_s`, together with the induced
adapted-coordinate coefficients `(ḡ, B̄, H₀)` on the regular open locus `U_q ⊆ C.mech.domain`. -/
structure AdaptedAnnihilatorSetup {p : ℕ} (C : ConfigFlatClassicalLC p)
    (T : ConfigStateTransform C) where
  /-- Smooth annihilator vector `ann(q)` with `G(q)ᵀ ann(q) = 0`. -/
  ann : (Fin p → ℝ) → Fin p → ℝ
  /-- Coordinate index where `ann` is nonvanishing at equilibrium. -/
  i₀ : Fin p
  /-- Smoothness of `ann` on `C.mech.domain`. -/
  smooth_ann : ∀ i, ContDiffOn ℝ ∞ (fun q ↦ ann q i) C.mech.domain
  /-- Annihilation condition `G(q)ᵀ ann(q) = 0`. -/
  annihilates : ∀ q, (C.mech.inputMatrix q)ᵀ *ᵥ ann q = 0
  /-- Nonvanishing at equilibrium `q_s`. -/
  nonzero_eq : ann (C.Fq (eqJet 0 (C.R - MultiIndex.const (p - 1) 2) C.ys)) i₀ ≠ 0

/-- Construct an `AdaptedAnnihilatorSetup` for any `C : ConfigFlatClassicalLC p` and `T`. -/
noncomputable def mkAdaptedAnnihilatorSetup {p : ℕ} (C : ConfigFlatClassicalLC p)
    (T : ConfigStateTransform C) : AdaptedAnnihilatorSetup C T :=
  let hqs : C.Fq (eqJet 0 (C.R - MultiIndex.const (p - 1) 2) C.ys) ∈ C.mech.domain :=
    C.mem_domain_Fq _ C.eqJet_mem_domFq
  let hex := exists_smooth_inputAnnihilator C hqs
  ⟨Classical.choose hex, Classical.choose (Classical.choose_spec hex),
    (Classical.choose_spec (Classical.choose_spec hex)).1,
    (Classical.choose_spec (Classical.choose_spec hex)).2.1,
    (Classical.choose_spec (Classical.choose_spec hex)).2.2⟩

/-- Coordinate transformation Jacobian `J(q) = ∂_q g(q)`. -/
@[expose] noncomputable def AdaptedAnnihilatorSetup.J {p : ℕ} {C : ConfigFlatClassicalLC p}
    {T : ConfigStateTransform C} (_S : AdaptedAnnihilatorSetup C T) (q : Fin p → ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  AdjointSensitivity.coordJacobian T.toFun q

/-- Open neighborhood `U_q = {q ∈ domain | ann q i₀ ≠ 0 ∧ det J(q) ≠ 0}`. -/
@[expose] def AdaptedAnnihilatorSetup.Uq {p : ℕ} {C : ConfigFlatClassicalLC p}
    {T : ConfigStateTransform C} (S : AdaptedAnnihilatorSetup C T) : Set (Fin p → ℝ) :=
  {q ∈ C.mech.domain | S.ann q S.i₀ ≠ 0 ∧ (S.J q).det ≠ 0}

/-- Covariant transformed metric-annihilator vector `ḡ(q) = (J(q)⁻¹)ᵀ g(q) ann(q)`. -/
@[expose] noncomputable def AdaptedAnnihilatorSetup.gBar {p : ℕ} {C : ConfigFlatClassicalLC p}
    {T : ConfigStateTransform C} (S : AdaptedAnnihilatorSetup C T) (q : Fin p → ℝ) : Fin p → ℝ :=
  ((S.J q)⁻¹)ᵀ *ᵥ (C.mech.metric q *ᵥ S.ann q)

/-- Auxiliary quadratic matrix `Q₀(q)` encoding Coriolis and Jacobian connection terms. -/
noncomputable def AdaptedAnnihilatorSetup.Q0 {p : ℕ} {C : ConfigFlatClassicalLC p}
    {T : ConfigStateTransform C} (S : AdaptedAnnihilatorSetup C T) (q : Fin p → ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun r s ↦
    (∑ i : Fin p, S.ann q i *
      (AdjointSensitivity.coordGrad (fun q' ↦ C.mech.metric q' i r) q s -
        (1 / 2 : ℝ) * AdjointSensitivity.coordGrad (fun q' ↦ C.mech.metric q' r s) q i)) -
    ∑ i : Fin p, S.gBar q i * AdjointSensitivity.coordGrad (fun q' ↦ S.J q' i s) q r

/-- Symmetrized adapted quadratic form `B̄(q)` (`(B̄(q))ᵀ = B̄(q)`). -/
@[expose] noncomputable def AdaptedAnnihilatorSetup.BBar {p : ℕ} {C : ConfigFlatClassicalLC p}
    {T : ConfigStateTransform C} (S : AdaptedAnnihilatorSetup C T) (q : Fin p → ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  let Qraw := ((S.J q)⁻¹)ᵀ * S.Q0 q * (S.J q)⁻¹
  (1 / 2 : ℝ) • (Qraw + Qrawᵀ)

/-- Projected potential gradient `H₀(q) = ann(q) · ∇V(q)`. -/
@[expose] noncomputable def AdaptedAnnihilatorSetup.H0 {p : ℕ} {C : ConfigFlatClassicalLC p}
    {T : ConfigStateTransform C} (S : AdaptedAnnihilatorSetup C T) (q : Fin p → ℝ) : ℝ :=
  S.ann q ⬝ᵥ AdjointSensitivity.coordGrad C.mech.potential q

lemma AdaptedAnnihilatorSetup.BBar_symm {p : ℕ} {C : ConfigFlatClassicalLC p}
    {T : ConfigStateTransform C} (S : AdaptedAnnihilatorSetup C T) (q : Fin p → ℝ) :
    (S.BBar q)ᵀ = S.BBar q := by
  dsimp only [AdaptedAnnihilatorSetup.BBar]
  rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]

lemma AdaptedAnnihilatorSetup.smooth_J {p : ℕ} {C : ConfigFlatClassicalLC p}
    {T : ConfigStateTransform C} (S : AdaptedAnnihilatorSetup C T) (i j : Fin p) :
    ContDiffOn ℝ ∞ (fun q ↦ S.J q i j) C.mech.domain := by
  have heq : (fun q ↦ S.J q i j) =
      fun q ↦ AdjointSensitivity.coordGrad (fun q' ↦ T.toFun q' i) q j := funext fun q ↦ by
    rw [AdaptedAnnihilatorSetup.J, AdjointSensitivity.coordJacobian_apply,
      AdjointSensitivity.coordGrad_apply]
  rw [heq]
  exact contDiffOn_coordGrad_bounds C.mech.isOpen_domain (contDiffOn_pi.mp T.smooth_toFun i) j

lemma AdaptedAnnihilatorSetup.isOpen_Uq {p : ℕ} {C : ConfigFlatClassicalLC p}
    {T : ConfigStateTransform C} (S : AdaptedAnnihilatorSetup C T) : IsOpen S.Uq := by
  have hdetJ_cd : ContDiffOn ℝ ∞ (fun q ↦ (S.J q).det) C.mech.domain :=
    contDiffOn_matrix_det S.J C.mech.domain S.smooth_J
  have h1 : IsOpen {q ∈ C.mech.domain | S.ann q S.i₀ ≠ 0} :=
    (S.smooth_ann S.i₀).continuousOn.isOpen_inter_preimage C.mech.isOpen_domain isOpen_ne
  have h2 : IsOpen {q ∈ C.mech.domain | (S.J q).det ≠ 0} :=
    hdetJ_cd.continuousOn.isOpen_inter_preimage C.mech.isOpen_domain isOpen_ne
  have heq : S.Uq = {q ∈ C.mech.domain | S.ann q S.i₀ ≠ 0} ∩
      {q ∈ C.mech.domain | (S.J q).det ≠ 0} := by
    ext q; simp [AdaptedAnnihilatorSetup.Uq, and_left_comm, and_assoc]
  rw [heq]
  exact h1.inter h2

lemma AdaptedAnnihilatorSetup.eq_mem_Uq {p : ℕ} {C : ConfigFlatClassicalLC p}
    {T : ConfigStateTransform C} (S : AdaptedAnnihilatorSetup C T) :
    C.Fq (eqJet 0 (C.R - MultiIndex.const (p - 1) 2) C.ys) ∈ S.Uq :=
  ⟨C.mem_domain_Fq _ C.eqJet_mem_domFq, S.nonzero_eq,
    ((Matrix.isUnit_iff_isUnit_det _).mp T.isUnit_jacobian_eq).ne_zero⟩

lemma AdaptedAnnihilatorSetup.Uq_subset {p : ℕ} {C : ConfigFlatClassicalLC p}
    {T : ConfigStateTransform C} (S : AdaptedAnnihilatorSetup C T) :
    S.Uq ⊆ C.mech.domain := fun _ h ↦ h.1

lemma AdaptedAnnihilatorSetup.isUnit_J {p : ℕ} {C : ConfigFlatClassicalLC p}
    {T : ConfigStateTransform C} (S : AdaptedAnnihilatorSetup C T) {q : Fin p → ℝ}
    (hq : q ∈ S.Uq) : IsUnit (S.J q) :=
  (Matrix.isUnit_iff_isUnit_det (S.J q)).mpr (isUnit_iff_ne_zero.mpr hq.2.2)

lemma AdaptedAnnihilatorSetup.smooth_Jinv {p : ℕ} {C : ConfigFlatClassicalLC p}
    {T : ConfigStateTransform C} (S : AdaptedAnnihilatorSetup C T) (i j : Fin p) :
    ContDiffOn ℝ ∞ (fun q ↦ (S.J q)⁻¹ i j) S.Uq :=
  contDiffOn_matrix_inv S.J S.Uq (fun a b ↦ (S.smooth_J a b).mono S.Uq_subset)
    (fun _ hq ↦ hq.2.2) i j

lemma AdaptedAnnihilatorSetup.smooth_gBar {p : ℕ} {C : ConfigFlatClassicalLC p}
    {T : ConfigStateTransform C} (S : AdaptedAnnihilatorSetup C T) (i : Fin p) :
    ContDiffOn ℝ ∞ (fun q ↦ S.gBar q i) S.Uq := by
  simp only [AdaptedAnnihilatorSetup.gBar, Matrix.mulVec, Matrix.transpose_apply, dotProduct]
  refine ContDiffOn.sum fun j _ ↦ (S.smooth_Jinv j i).mul (ContDiffOn.sum fun k _ ↦ ?_)
  exact ((C.mech.smooth_metric j k).mono S.Uq_subset).mul ((S.smooth_ann k).mono S.Uq_subset)

lemma AdaptedAnnihilatorSetup.smooth_BBar {p : ℕ} {C : ConfigFlatClassicalLC p}
    {T : ConfigStateTransform C} (S : AdaptedAnnihilatorSetup C T) (i j : Fin p) :
    ContDiffOn ℝ ∞ (fun q ↦ S.BBar q i j) S.Uq := by
  have hQ0 : ∀ r s, ContDiffOn ℝ ∞ (fun q ↦ S.Q0 q r s) S.Uq := fun r s ↦ by
    refine ContDiffOn.sub (ContDiffOn.sum fun k _ ↦ ?_) (ContDiffOn.sum fun k _ ↦ ?_)
    · refine ((S.smooth_ann k).mono S.Uq_subset).mul (ContDiffOn.sub ?_ (contDiffOn_const.mul ?_))
      · exact (contDiffOn_coordGrad_bounds C.mech.isOpen_domain (C.mech.smooth_metric k r) s).mono
          S.Uq_subset
      · exact (contDiffOn_coordGrad_bounds C.mech.isOpen_domain (C.mech.smooth_metric r s) k).mono
          S.Uq_subset
    · exact (S.smooth_gBar k).mul
        ((contDiffOn_coordGrad_bounds C.mech.isOpen_domain (S.smooth_J k s) r).mono S.Uq_subset)
  have hQraw : ∀ a b, ContDiffOn ℝ ∞
      (fun q ↦ (((S.J q)⁻¹)ᵀ * S.Q0 q * (S.J q)⁻¹) a b) S.Uq := fun a b ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    refine ContDiffOn.sum fun c _ ↦ (ContDiffOn.sum fun d _ ↦ ?_).mul (S.smooth_Jinv c b)
    exact (S.smooth_Jinv d a).mul (hQ0 d c)
  exact contDiffOn_const.mul ((hQraw i j).add (hQraw j i))

lemma AdaptedAnnihilatorSetup.smooth_H0 {p : ℕ} {C : ConfigFlatClassicalLC p}
    {T : ConfigStateTransform C} (S : AdaptedAnnihilatorSetup C T) :
    ContDiffOn ℝ ∞ S.H0 S.Uq := by
  have heq : S.H0 = fun q ↦ ∑ i : Fin p, S.ann q i *
      AdjointSensitivity.coordGrad C.mech.potential q i := rfl
  rw [heq]
  exact ContDiffOn.sum fun i _ ↦ ((S.smooth_ann i).mono S.Uq_subset).mul
    ((contDiffOn_coordGrad_bounds C.mech.isOpen_domain C.mech.smooth_potential i).mono S.Uq_subset)

/-- Differentiability of `T.FvBar` at `π₁ Y` whenever `Y ∈ C.domFu`. -/
lemma differentiableAt_FvBar_of_domFu {p : ℕ} {C : ConfigFlatClassicalLC p}
    (T : ConfigStateTransform C) {Y : JetSpace 0 C.R} (hY : Y ∈ C.domFu) :
    let hR1R : C.R - MultiIndex.const (p - 1) 1 ≤ C.R := fun j ↦ by
      simp only [Pi.sub_apply, MultiIndex.const_apply]; omega
    DifferentiableAt ℝ T.FvBar (jetRestrict le_rfl hR1R Y) := by
  intro hR1R
  let hR21 := C.R_sub_two_le_R_sub_one
  let Z := jetRestrict le_rfl hR1R Y
  have hZ : Z ∈ C.domFv := C.restrict_domFu_subset_domFv Y hY
  have hZq : jetRestrict le_rfl hR21 Z ∈ C.domFq := C.restrict_domFv_subset_domFq Z hZ
  let q := C.Fq (jetRestrict le_rfl hR21 Z)
  have hq : q ∈ C.mech.domain := C.mem_domain_Fq _ hZq
  have hFq_d : DifferentiableAt ℝ C.Fq (jetRestrict le_rfl hR21 Z) :=
    (C.smooth_Fq.differentiableOn (by simp) _ hZq).differentiableAt (C.isOpen_domFq.mem_nhds hZq)
  have hFv_d : DifferentiableAt ℝ C.Fv Z :=
    (C.smooth_Fv.differentiableOn (by simp) Z hZ).differentiableAt (C.isOpen_domFv.mem_nhds hZ)
  have hπ21 : Differentiable ℝ (jetRestrict (A' := 0) (A := 0) le_rfl hR21) :=
    (contDiff_jetRestrict (A' := 0) (A := 0) le_rfl hR21).differentiable (by simp)
  rw [differentiableAt_pi]; intro i
  have hJ_d : ∀ k, DifferentiableAt ℝ
      (fun q' ↦ AdjointSensitivity.coordJacobian T.toFun q' i k) q := fun k ↦ by
    have heq : (fun q' ↦ AdjointSensitivity.coordJacobian T.toFun q' i k) =
        fun q' ↦ AdjointSensitivity.coordGrad (fun w ↦ T.toFun w i) q' k := funext fun q' ↦ by
      rw [AdjointSensitivity.coordJacobian_apply, AdjointSensitivity.coordGrad_apply]
    rw [heq]
    exact ((contDiffOn_coordGrad_bounds C.mech.isOpen_domain (contDiffOn_pi.mp T.smooth_toFun i)
      k).differentiableOn (by simp) q hq).differentiableAt (C.mech.isOpen_domain.mem_nhds hq)
  change DifferentiableAt ℝ (fun W ↦ ∑ k : Fin p,
    AdjointSensitivity.coordJacobian T.toFun (C.Fq (jetRestrict le_rfl hR21 W)) i k * C.Fv W k) Z
  exact DifferentiableAt.fun_sum fun k _ ↦
    (((hJ_d k).comp _ hFq_d).comp Z (hπ21 Z)).mul (differentiableAt_pi.mp hFv_d k)

/-- **Adapted annihilator Lagrangian identity**: on `C.domFu ∩ qFn⁻¹(S.Uq)`, eliminating the
generalized forces `G(q) u` along `S.ann(q)` expresses the transformed dynamics in adapted
coordinates `(q̄, v̄, ā)` as `ḡ(q) · ā + v̄ᵀ B̄(q) v̄ + H₀(q) = 0`. -/
theorem AdaptedAnnihilatorSetup.identity {p : ℕ} {C : ConfigFlatClassicalLC p}
    {T : ConfigStateTransform C} (S : AdaptedAnnihilatorSetup C T)
    {Y : JetSpace 0 C.R} (hY : Y ∈ C.domFu)
    (hqUq : C.Fq (jetRestrict le_rfl (fun j ↦ by
      simp only [Pi.sub_apply, MultiIndex.const_apply]; omega) Y) ∈ S.Uq) :
    let hR21 := C.R_sub_two_le_R_sub_one
    let hR1R : C.R - MultiIndex.const (p - 1) 1 ≤ C.R := fun j ↦ by
      simp only [Pi.sub_apply, MultiIndex.const_apply]; omega
    let hR1_add1 : (C.R - MultiIndex.const (p - 1) 1) + MultiIndex.const (p - 1) 1 ≤ C.R :=
      fun j ↦ by simp only [Pi.add_apply, Pi.sub_apply, MultiIndex.const_apply]; omega
    let q := C.Fq (jetRestrict le_rfl (hR21.trans hR1R) Y)
    let vBar := T.FvBar (jetRestrict le_rfl hR1R Y)
    let aBar := jetTotalDeriv T.FvBar (jetRestrict le_rfl hR1_add1 Y)
    S.gBar q ⬝ᵥ aBar + vBar ⬝ᵥ (S.BBar q *ᵥ vBar) + S.H0 q = 0 := by
  intro hR21 hR1R hR1_add1 q vBar aBar
  let hR2_add1 : (C.R - MultiIndex.const (p - 1) 2) + MultiIndex.const (p - 1) 1 ≤
      C.R - MultiIndex.const (p - 1) 1 := fun j ↦ by
    simp only [Pi.add_apply, Pi.sub_apply, MultiIndex.const_apply]; omega
  let π₂₁ : JetSpace 0 (C.R - MultiIndex.const (p - 1) 1) →L[ℝ]
      JetSpace 0 (C.R - MultiIndex.const (p - 1) 2) :=
    { toFun := jetRestrict le_rfl hR21
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (contDiff_jetRestrict le_rfl hR21).continuous }
  let π₁ : JetSpace 0 C.R →L[ℝ] JetSpace 0 (C.R - MultiIndex.const (p - 1) 1) :=
    { toFun := jetRestrict le_rfl hR1R
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (contDiff_jetRestrict le_rfl hR1R).continuous }
  let π₂ := π₂₁.comp π₁
  let v := C.Fv (π₁ Y)
  let a := jetTotalDeriv C.Fv (jetRestrict le_rfl hR1_add1 Y)
  have hπ1_mem : π₁ Y ∈ C.domFv := C.restrict_domFu_subset_domFv Y hY
  have hπ2_mem : π₂ Y ∈ C.domFq := C.restrict_domFv_subset_domFq (π₁ Y) hπ1_mem
  have hq_eq : q = C.Fq (π₂ Y) := rfl
  have hq_dom : q ∈ C.mech.domain := hqUq.1
  have hdetJ : IsUnit (S.J q).det := isUnit_iff_ne_zero.mpr hqUq.2.2
  have hFq_diff : DifferentiableAt ℝ C.Fq (π₂ Y) :=
    (C.smooth_Fq.differentiableOn (by simp) (π₂ Y) hπ2_mem).differentiableAt
      (C.isOpen_domFq.mem_nhds hπ2_mem)
  have hFv_diff : DifferentiableAt ℝ C.Fv (π₁ Y) :=
    (C.smooth_Fv.differentiableOn (by simp) (π₁ Y) hπ1_mem).differentiableAt
      (C.isOpen_domFv.mem_nhds hπ1_mem)
  have hJ_diff : ∀ i k, DifferentiableAt ℝ (fun q' ↦ S.J q' i k) q := fun i k ↦
    ((S.smooth_J i k).differentiableOn (by simp) q hq_dom).differentiableAt
      (C.mech.isOpen_domain.mem_nhds hq_dom)
  have hFvBar_diff : DifferentiableAt ℝ T.FvBar (π₁ Y) := differentiableAt_FvBar_of_domFu T hY
  let Z₀ := π₁ Y
  let v_step := jetStepVecB (C.R - MultiIndex.const (p - 1) 1) (jetRestrict le_rfl hR1_add1 Y)
  have haBar_exp : ∀ i : Fin p, aBar i =
      (∑ k : Fin p, (AdjointSensitivity.coordGrad (fun q' ↦ S.J q' i k) q ⬝ᵥ v) * v k) +
        (S.J q *ᵥ a) i := by
    intro i
    have hJ_der : ∀ k : Fin p,
        HasFDerivAt (fun Z ↦ S.J (C.Fq (π₂₁ Z)) i k)
          ((fderiv ℝ (fun q' ↦ S.J q' i k) q).comp ((fderiv ℝ C.Fq (π₂ Y)).comp π₂₁)) Z₀ :=
      fun k ↦ by
        have hcomp1 : HasFDerivAt (fun W ↦ S.J (C.Fq W) i k)
            ((fderiv ℝ (fun q' ↦ S.J q' i k) q).comp (fderiv ℝ C.Fq (π₂ Y))) (π₂ Y) :=
          (hJ_diff i k).hasFDerivAt.comp (π₂ Y) hFq_diff.hasFDerivAt
        exact hcomp1.comp Z₀ π₂₁.hasFDerivAt
    have hsum_fd : HasFDerivAt (fun Z ↦ T.FvBar Z i)
        (∑ k : Fin p, (S.J q i k • fderiv ℝ (fun Z ↦ C.Fv Z k) Z₀ +
          C.Fv Z₀ k • ((fderiv ℝ (fun q' ↦ S.J q' i k) q).comp
            ((fderiv ℝ C.Fq (π₂ Y)).comp π₂₁)))) Z₀ := by
      have hterm : ∀ k : Fin p,
          HasFDerivAt (fun Z ↦ S.J (C.Fq (π₂₁ Z)) i k * C.Fv Z k)
            (S.J q i k • fderiv ℝ (fun Z ↦ C.Fv Z k) Z₀ +
              C.Fv Z₀ k • ((fderiv ℝ (fun q' ↦ S.J q' i k) q).comp
                ((fderiv ℝ C.Fq (π₂ Y)).comp π₂₁))) Z₀ := fun k ↦
        (hJ_der k).mul (differentiableAt_pi.mp hFv_diff k).hasFDerivAt
      change HasFDerivAt (fun Z ↦ ∑ k : Fin p, S.J (C.Fq (π₂₁ Z)) i k * C.Fv Z k) _ Z₀
      exact HasFDerivAt.fun_sum fun k _ ↦ hterm k
    have harg_eq : jetRestrict le_rfl
        (MultiIndex.le_add_const (C.R - MultiIndex.const (p - 1) 1) one_pos.le)
        (jetRestrict le_rfl hR1_add1 Y) = Z₀ := rfl
    have haBar_i : aBar i = fderiv ℝ (fun Z ↦ T.FvBar Z i) Z₀ v_step := by
      have htd := congrFun (jetTotalDeriv_eq_fderiv_step (F := T.FvBar)
        (Y := jetRestrict le_rfl hR1_add1 Y) hFvBar_diff) i
      have hproj : fderiv ℝ (fun Z ↦ T.FvBar Z i) Z₀ =
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) i).comp
            (fderiv ℝ T.FvBar Z₀) :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) i).hasFDerivAt.comp
          Z₀ hFvBar_diff.hasFDerivAt).fderiv
      rw [harg_eq] at htd
      dsimp only [aBar]
      rw [htd, hproj, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
    have hv_step_eq : fderiv ℝ C.Fq (π₂ Y) (π₂₁ v_step) = v := by
      have hstep_π : π₂₁ v_step =
          jetStepVecB (C.R - MultiIndex.const (p - 1) 2) (jetRestrict le_rfl hR2_add1 Z₀) := rfl
      have htd := jetTotalDeriv_eq_fderiv_step (F := C.Fq)
        (Y := jetRestrict le_rfl hR2_add1 Z₀) hFq_diff
      have harg2 : jetRestrict le_rfl
          (MultiIndex.le_add_const (C.R - MultiIndex.const (p - 1) 2) one_pos.le)
          (jetRestrict le_rfl hR2_add1 Z₀) = π₂ Y := rfl
      rw [harg2, ← hstep_π] at htd
      dsimp only [v]
      rw [← htd, ← C.Fv_eq_deriv Z₀ hπ1_mem]
    have ha_step_eq : ∀ k : Fin p, fderiv ℝ (fun Z ↦ C.Fv Z k) Z₀ v_step = a k := fun k ↦ by
      have htd := congrFun (jetTotalDeriv_eq_fderiv_step (F := C.Fv)
        (Y := jetRestrict le_rfl hR1_add1 Y) hFv_diff) k
      have hproj : fderiv ℝ (fun Z ↦ C.Fv Z k) Z₀ =
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) k).comp
            (fderiv ℝ C.Fv Z₀) :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) k).hasFDerivAt.comp
          Z₀ hFv_diff.hasFDerivAt).fderiv
      rw [harg_eq] at htd
      dsimp only [a]
      rw [htd, hproj, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
    rw [haBar_i, hsum_fd.fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_add, Pi.add_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      hv_step_eq, ha_step_eq, AdjointSensitivity.fderiv_eq_dotProduct_coordGrad,
      Matrix.mulVec, dotProduct]
    rw [Finset.sum_add_distrib, add_comm]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
  have hg_dot_Ja : S.gBar q ⬝ᵥ (S.J q *ᵥ a) = S.ann q ⬝ᵥ (C.mech.metric q *ᵥ a) := by
    have hM_symm : (C.mech.metric q)ᵀ = C.mech.metric q := by
      have h := (C.mech.posDef_metric q hq_dom).isHermitian.eq
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
    calc S.gBar q ⬝ᵥ (S.J q *ᵥ a)
        = (C.mech.metric q *ᵥ S.ann q) ⬝ᵥ ((S.J q)⁻¹ *ᵥ (S.J q *ᵥ a)) :=
          dotProduct_mulVec_transpose (S.J q)⁻¹ (C.mech.metric q *ᵥ S.ann q) (S.J q *ᵥ a)
      _ = (C.mech.metric q *ᵥ S.ann q) ⬝ᵥ a := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetJ, Matrix.one_mulVec]
      _ = ((C.mech.metric q)ᵀ *ᵥ S.ann q) ⬝ᵥ a := by rw [hM_symm]
      _ = S.ann q ⬝ᵥ (C.mech.metric q *ᵥ a) :=
          dotProduct_mulVec_transpose (C.mech.metric q) (S.ann q) a
  have hann_Ma : S.ann q ⬝ᵥ (C.mech.metric q *ᵥ a) =
      -(S.ann q ⬝ᵥ C.mech.coriolisVec q v) - S.H0 q := by
    have hacc := C.accel_eq_Fu Y hY
    have hmul := C.mech.metric_mulVec_accelField hq_dom v (C.Fu Y)
    have ha_eq : a = C.mech.accelField q v (C.Fu Y) := hacc
    rw [ha_eq, hmul, dotProduct_sub, dotProduct_sub]
    have hG0 : S.ann q ⬝ᵥ (C.mech.inputMatrix q *ᵥ C.Fu Y) = 0 := by
      rw [← dotProduct_mulVec_transpose (C.mech.inputMatrix q) (S.ann q) (C.Fu Y),
        S.annihilates q, zero_dotProduct]
    rw [hG0, zero_sub]; rfl
  have hv_eq_Jinv : (S.J q)⁻¹ *ᵥ vBar = v := by
    change (S.J q)⁻¹ *ᵥ (S.J q *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetJ, Matrix.one_mulVec]
  have hBBar_val : vBar ⬝ᵥ (S.BBar q *ᵥ vBar) = v ⬝ᵥ (S.Q0 q *ᵥ v) := by
    let Qraw := ((S.J q)⁻¹)ᵀ * S.Q0 q * (S.J q)⁻¹
    have hquad_raw : vBar ⬝ᵥ (Qraw *ᵥ vBar) = v ⬝ᵥ (S.Q0 q *ᵥ v) := by
      calc vBar ⬝ᵥ (((S.J q)⁻¹ᵀ * S.Q0 q * (S.J q)⁻¹) *ᵥ vBar)
          = vBar ⬝ᵥ ((S.J q)⁻¹ᵀ *ᵥ (S.Q0 q *ᵥ ((S.J q)⁻¹ *ᵥ vBar))) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        _ = vBar ⬝ᵥ ((S.J q)⁻¹ᵀ *ᵥ (S.Q0 q *ᵥ v)) := by rw [hv_eq_Jinv]
        _ = ((S.J q)⁻¹ᵀ *ᵥ (S.Q0 q *ᵥ v)) ⬝ᵥ vBar := dotProduct_comm _ _
        _ = (S.Q0 q *ᵥ v) ⬝ᵥ ((S.J q)⁻¹ *ᵥ vBar) :=
            dotProduct_mulVec_transpose (S.J q)⁻¹ (S.Q0 q *ᵥ v) vBar
        _ = v ⬝ᵥ (S.Q0 q *ᵥ v) := by rw [hv_eq_Jinv, dotProduct_comm]
    have hquad_T : vBar ⬝ᵥ (Qrawᵀ *ᵥ vBar) = vBar ⬝ᵥ (Qraw *ᵥ vBar) := by
      rw [dotProduct_comm, dotProduct_mulVec_transpose]
    simp only [AdaptedAnnihilatorSetup.BBar, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul,
      dotProduct_add]
    change (1 / 2 : ℝ) * (vBar ⬝ᵥ (Qraw *ᵥ vBar) + vBar ⬝ᵥ (Qrawᵀ *ᵥ vBar)) = _
    rw [hquad_T, hquad_raw]; ring
  have hQ0_val : v ⬝ᵥ (S.Q0 q *ᵥ v) = S.ann q ⬝ᵥ C.mech.coriolisVec q v -
      ∑ i : Fin p, S.gBar q i *
        ∑ k : Fin p, (AdjointSensitivity.coordGrad (fun q' ↦ S.J q' i k) q ⬝ᵥ v) * v k := by
    simp only [AdaptedAnnihilatorSetup.Q0, Matrix.mulVec, dotProduct, Matrix.of_apply,
      C.mech.coriolisVec_apply]
    have h1 : (∑ r : Fin p, v r * ∑ s : Fin p,
          ((∑ i : Fin p, S.ann q i *
              (AdjointSensitivity.coordGrad (fun q' ↦ C.mech.metric q' i r) q s -
                (1 / 2 : ℝ) *
                  AdjointSensitivity.coordGrad (fun q' ↦ C.mech.metric q' r s) q i)) -
            ∑ i : Fin p, S.gBar q i *
              AdjointSensitivity.coordGrad (fun q' ↦ S.J q' i s) q r) * v s) =
        (∑ r : Fin p, ∑ s : Fin p, ∑ i : Fin p, S.ann q i *
            (AdjointSensitivity.coordGrad (fun q' ↦ C.mech.metric q' i r) q s -
              (1 / 2 : ℝ) *
                AdjointSensitivity.coordGrad (fun q' ↦ C.mech.metric q' r s) q i) *
            v r * v s) -
        (∑ r : Fin p, ∑ s : Fin p, ∑ i : Fin p, S.gBar q i *
            AdjointSensitivity.coordGrad (fun q' ↦ S.J q' i s) q r * v r * v s) := by
      have hsub_inner : ∀ r : Fin p,
          (∑ s : Fin p,
            ((∑ i : Fin p, S.ann q i *
                (AdjointSensitivity.coordGrad (fun q' ↦ C.mech.metric q' i r) q s -
                  (1 / 2 : ℝ) *
                    AdjointSensitivity.coordGrad (fun q' ↦ C.mech.metric q' r s) q i)) -
              ∑ i : Fin p, S.gBar q i *
                AdjointSensitivity.coordGrad (fun q' ↦ S.J q' i s) q r) * v s) =
          (∑ s : Fin p, (∑ i : Fin p, S.ann q i *
                (AdjointSensitivity.coordGrad (fun q' ↦ C.mech.metric q' i r) q s -
                  (1 / 2 : ℝ) *
                    AdjointSensitivity.coordGrad (fun q' ↦ C.mech.metric q' r s) q i)) * v s) -
          (∑ s : Fin p, (∑ i : Fin p, S.gBar q i *
                AdjointSensitivity.coordGrad (fun q' ↦ S.J q' i s) q r) * v s) := fun r ↦ by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ sub_mul _ _ _
      calc (∑ r : Fin p, v r * ∑ s : Fin p, _)
          = ∑ r : Fin p, (v r * (∑ s : Fin p, (∑ i : Fin p, S.ann q i *
                (AdjointSensitivity.coordGrad (fun q' ↦ C.mech.metric q' i r) q s -
                  (1 / 2 : ℝ) *
                    AdjointSensitivity.coordGrad (fun q' ↦ C.mech.metric q' r s) q i)) * v s) -
              v r * (∑ s : Fin p, (∑ i : Fin p, S.gBar q i *
                AdjointSensitivity.coordGrad (fun q' ↦ S.J q' i s) q r) * v s)) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [hsub_inner r, mul_sub]
        _ = (∑ r : Fin p, v r * (∑ s : Fin p, (∑ i : Fin p, S.ann q i *
                (AdjointSensitivity.coordGrad (fun q' ↦ C.mech.metric q' i r) q s -
                  (1 / 2 : ℝ) *
                    AdjointSensitivity.coordGrad (fun q' ↦ C.mech.metric q' r s) q i)) * v s)) -
            (∑ r : Fin p, v r * (∑ s : Fin p, (∑ i : Fin p, S.gBar q i *
                AdjointSensitivity.coordGrad (fun q' ↦ S.J q' i s) q r) * v s)) := by
            rw [Finset.sum_sub_distrib]
        _ = _ := by
            congr 1
            · refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
            · refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
    have h2 : (∑ r : Fin p, ∑ s : Fin p, ∑ i : Fin p, S.ann q i *
          (AdjointSensitivity.coordGrad (fun q' ↦ C.mech.metric q' i r) q s -
            (1 / 2 : ℝ) *
              AdjointSensitivity.coordGrad (fun q' ↦ C.mech.metric q' r s) q i) * v r * v s) =
        ∑ i : Fin p, S.ann q i * ∑ r : Fin p, ∑ s : Fin p,
          (AdjointSensitivity.coordGrad (fun q' ↦ C.mech.metric q' i r) q s -
            (1 / 2 : ℝ) *
              AdjointSensitivity.coordGrad (fun q' ↦ C.mech.metric q' r s) q i) * v r * v s := by
      have hswap : (∑ r : Fin p, ∑ s : Fin p, ∑ i : Fin p, S.ann q i *
            (AdjointSensitivity.coordGrad (fun q' ↦ C.mech.metric q' i r) q s -
              (1 / 2 : ℝ) *
                AdjointSensitivity.coordGrad (fun q' ↦ C.mech.metric q' r s) q i) * v r * v s) =
          ∑ r : Fin p, ∑ i : Fin p, ∑ s : Fin p, S.ann q i *
            (AdjointSensitivity.coordGrad (fun q' ↦ C.mech.metric q' i r) q s -
              (1 / 2 : ℝ) *
                AdjointSensitivity.coordGrad (fun q' ↦ C.mech.metric q' r s) q i) * v r * v s :=
        Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
      rw [hswap, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ by ring
    have h3 : (∑ r : Fin p, ∑ s : Fin p, ∑ i : Fin p, S.gBar q i *
          AdjointSensitivity.coordGrad (fun q' ↦ S.J q' i s) q r * v r * v s) =
        ∑ i : Fin p, S.gBar q i * ∑ s : Fin p,
          (∑ r : Fin p, AdjointSensitivity.coordGrad (fun q' ↦ S.J q' i s) q r * v r) * v s := by
      have hswap : (∑ r : Fin p, ∑ s : Fin p, ∑ i : Fin p, S.gBar q i *
            AdjointSensitivity.coordGrad (fun q' ↦ S.J q' i s) q r * v r * v s) =
          ∑ r : Fin p, ∑ i : Fin p, ∑ s : Fin p, S.gBar q i *
            AdjointSensitivity.coordGrad (fun q' ↦ S.J q' i s) q r * v r * v s :=
        Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
      rw [hswap, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [h1, h2, h3]
  have hg_dot_aBar : S.gBar q ⬝ᵥ aBar =
      (∑ i : Fin p, S.gBar q i *
        ∑ k : Fin p, (AdjointSensitivity.coordGrad (fun q' ↦ S.J q' i k) q ⬝ᵥ v) * v k) +
      S.gBar q ⬝ᵥ (S.J q *ᵥ a) := by
    simp only [dotProduct, haBar_exp, mul_add, Finset.sum_add_distrib]
  rw [hg_dot_aBar, hg_dot_Ja, hann_Ma, hBBar_val, hQ0_val]
  ring

end AdaptedAnnihilator

end Papers.arxiv_2402_05023
