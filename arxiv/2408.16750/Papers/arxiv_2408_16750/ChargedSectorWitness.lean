module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Foligno, Bruno Bertini,
   "Entanglement of Disjoint Intervals in Dual-Unitary Circuits: Exact Results",
   arXiv:2408.16750 (v3), https://arxiv.org/abs/2408.16750, DOI:
   https://doi.org/10.22331/q-2025-03-26-1678. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.FreeGroup.UnitaryGeneric
public import PaperLib.GroupTheory.FreeGroup.UnitaryWitness
public import PaperLib.InformationTheory.QuantumChannel.UnitalEntropy
public import PaperLib.LinearAlgebra.Matrix.PositiveStochastic
public import Papers.arxiv_2408_16750.ChargedSectorNorm
public import Papers.arxiv_2408_16750.ChargedSectorProjection
public import Papers.arxiv_2408_16750.ChargedTransfer
public import Papers.arxiv_2408_16750.Defs
public import Papers.arxiv_2408_16750.QubitTransferGap
public import Papers.arxiv_2408_16750.TransferSpectrum

import PaperLib.Analysis.Matrix.HadamardProduct
import Mathlib.GroupTheory.FreeGroup.Reduce
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# String-Sector Reduction and Peripheral Eigenvalue Rigidity

This module proves the string-sector reduction and shared free-group rigidity theorem required for
Appendix C of `arXiv:2408.16750v3` under standard Lean axioms, building on
`Papers.arxiv_2408_16750.ChargedSectorNorm`:

1. `leftSectorTransferMatrix_blockedGate_sector_eq` and `hadamard2_sector_eig_const`: restriction
   of charged blocked transfer matrices onto fixed charge string sectors `(β, γ)`.
2. `periph_sector_false_of_hadamard2_word_rigidity`: shared sector-rigidity criterion eliminating
   peripheral eigenvectors in `ker P₁`.

## Source correspondence

* Appendix C, Eqs. (53)–(64) of `arXiv:2408.16750v3`.
-/

public section

namespace Papers.arxiv_2408_16750

open scoped ComplexOrder ENNReal Kronecker Matrix Matrix.Norms.L2Operator NNReal

private lemma fin_two_cases (j : Fin 2) : j = 0 ∨ j = 1 := by
  fin_cases j
  · exact Or.inl rfl
  · exact Or.inr rfl

/-! ### String-Sector Reduction and Peripheral Eigenvalue Rigidity -/

private lemma leftSectorStringProj_rankTwoProj_one_apply {m z : ℕ}
    (β γ : Fin z → Fin m) (σ τ : Fin z → FoldedSite (2 * m)) :
    leftSectorStringProj (rankTwoProj (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ)) β γ σ τ =
      if σ = τ ∧ (∀ a : Fin z, ((chargeBasisEquiv m).symm (σ a).1).1 = β a ∧
          ((chargeBasisEquiv m).symm (σ a).2).1 = γ a) then 1 else 0 := by
  simp only [leftSectorStringProj_apply, rankTwoProj_one_apply]
  by_cases hστ : σ = τ
  · subst hστ
    by_cases hsec : ∀ a : Fin z, ((chargeBasisEquiv m).symm (σ a).1).1 = β a ∧
        ((chargeBasisEquiv m).symm (σ a).2).1 = γ a
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, hsec⟩ h]
      exact Finset.prod_eq_one fun a _ ↦ by
        simp only [true_and, (hsec a).1, (hsec a).2, ↓reduceIte, star_one, mul_one]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hsec]
      have hnot := hsec; push Not at hnot; obtain ⟨a₀, ha₀⟩ := hnot
      refine Finset.prod_eq_zero (Finset.mem_univ a₀) ?_
      by_cases h1 : ((chargeBasisEquiv m).symm (σ a₀).1).1 = β a₀
      · simp [h1, ha₀ h1]
      · simp [h1]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 hστ]
    obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hστ
    refine Finset.prod_eq_zero (Finset.mem_univ a₀) ?_
    have hne : (σ a₀).1 ≠ (τ a₀).1 ∨ (σ a₀).2 ≠ (τ a₀).2 := by
      by_contra! hh; exact ha₀ (Prod.ext hh.1 hh.2)
    rcases hne with h | h <;> simp [h]

private lemma sum_leftSectorStringProj_mulVec {m z : ℕ} (v : (Fin z → FoldedSite (2 * m)) → ℂ) :
    (∑ β : Fin z → Fin m, ∑ γ : Fin z → Fin m,
      leftSectorStringProj (rankTwoProj (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ)) β γ *ᵥ v) =
      v := by
  ext σ; simp only [Finset.sum_apply, Matrix.mulVec, dotProduct,
    leftSectorStringProj_rankTwoProj_one_apply]
  have hterm : ∀ (β γ : Fin z → Fin m),
      (∑ τ : Fin z → FoldedSite (2 * m),
        (if σ = τ ∧ ∀ a : Fin z, ((chargeBasisEquiv m).symm (σ a).1).1 = β a ∧
            ((chargeBasisEquiv m).symm (σ a).2).1 = γ a then (1 : ℂ) else 0) * v τ) =
      if β = (fun a ↦ ((chargeBasisEquiv m).symm (σ a).1).1) ∧
          γ = (fun a ↦ ((chargeBasisEquiv m).symm (σ a).2).1) then v σ else 0 := fun β γ ↦ by
    rw [Finset.sum_eq_single σ (fun τ _ hτ ↦ by
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1.symm hτ), zero_mul]) (by simp)]
    by_cases hbg : β = (fun a ↦ ((chargeBasisEquiv m).symm (σ a).1).1) ∧
        γ = (fun a ↦ ((chargeBasisEquiv m).symm (σ a).2).1)
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hbg h)]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, fun a ↦ ⟨congr_fun hbg.1.symm a,
        congr_fun hbg.2.symm a⟩⟩ h, one_mul]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hbg)]
      have hite0 : (if σ = σ ∧ ∀ a : Fin z, ((chargeBasisEquiv m).symm (σ a).1).1 = β a ∧
          ((chargeBasisEquiv m).symm (σ a).2).1 = γ a then (1 : ℂ) else 0) = 0 :=
        ite_eq_right_iff.mpr fun ⟨_, hall⟩ ↦ absurd
          ⟨funext fun a ↦ (hall a).1.symm, funext fun a ↦ (hall a).2.symm⟩ hbg
      rw [hite0, zero_mul]
  simp_rw [hterm]
  rw [Finset.sum_eq_single (fun a ↦ ((chargeBasisEquiv m).symm (σ a).1).1)
    (fun β _ hβ ↦ Finset.sum_eq_zero fun γ _ ↦ by
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hβ)]) (by simp)]
  rw [Finset.sum_eq_single (fun a ↦ ((chargeBasisEquiv m).symm (σ a).2).1)
    (fun γ _ hγ ↦ by rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hγ)]) (by simp)]
  simp

private noncomputable def sectorEmbed {m : ℕ} (z : ℕ) (β γ : Fin z → Fin m) :
    (Fin z → FoldedSite 2) → (Fin z → FoldedSite (2 * m)) :=
  fun τ a ↦ (chargeBasisEquiv m (β a, (τ a).1), chargeBasisEquiv m (γ a, (τ a).2))

private lemma sectorEmbed_injective {m z : ℕ} (β γ : Fin z → Fin m) :
    Function.Injective (sectorEmbed z β γ) := fun τ₁ τ₂ h ↦ by
  funext a
  have h1 := (Prod.mk.inj ((chargeBasisEquiv m).injective (congr_arg Prod.fst (congr_fun h a)))).2
  have h2 := (Prod.mk.inj ((chargeBasisEquiv m).injective (congr_arg Prod.snd (congr_fun h a)))).2
  exact Prod.ext h1 h2

private lemma fin_chain_prod_eq_sum {n : ℕ} (f : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (a₀ a_last : Fin 2) :
    (∑ fx : Fin (n + 1) → Fin 2,
      (if fx 0 = a₀ then (1 : ℂ) else 0) *
        (∏ a : Fin n, f a (fx a.castSucc) (fx a.succ)) *
        (if fx (Fin.last n) = a_last then 1 else 0)) =
      (List.ofFn f).prod a₀ a_last := by
  induction n generalizing a₀ with
  | zero =>
    let e0 : (Fin 1 → Fin 2) ≃ Fin 2 :=
      ⟨fun x ↦ x 0, fun x _ ↦ x, fun x ↦ funext fun i ↦ by fin_cases i; rfl, fun _ ↦ rfl⟩
    rw [← e0.symm.sum_comp]
    simp only [e0, Equiv.coe_fn_symm_mk, Fin.prod_univ_zero, mul_one, List.ofFn_zero,
      List.prod_nil, Matrix.one_apply]
    fin_cases a₀ <;> fin_cases a_last <;> simp
  | succ n ihn =>
    rw [← (Fin.consEquiv fun _ : Fin (n + 2) ↦ Fin 2).sum_comp,
      Fintype.sum_prod_type (α₁ := Fin 2)]
    rw [Finset.sum_eq_single a₀ (fun x₀ _ hx₀ ↦ Finset.sum_eq_zero fun x' _ ↦ by
      simp [Fin.consEquiv_apply, hx₀]) (by simp)]
    have hstep : ∀ x' : Fin (n + 1) → Fin 2,
        ((∏ a : Fin (n + 1),
            f a ((Fin.consEquiv (fun _ : Fin (n + 2) ↦ Fin 2) (a₀, x')) a.castSucc)
              ((Fin.consEquiv (fun _ : Fin (n + 2) ↦ Fin 2) (a₀, x')) a.succ)) *
          if (Fin.consEquiv (fun _ : Fin (n + 2) ↦ Fin 2) (a₀, x')) (Fin.last (n + 1)) = a_last
            then (1 : ℂ) else 0) =
        f 0 a₀ (x' 0) * ((∏ i : Fin n, f i.succ (x' i.castSucc) (x' i.succ)) *
          if x' (Fin.last n) = a_last then (1 : ℂ) else 0) := fun x' ↦ by
      rw [Fin.prod_univ_succ, ← Fin.succ_last n]
      change (f 0 ((Fin.consEquiv (fun _ : Fin (n + 2) ↦ Fin 2) (a₀, x')) 0)
            ((Fin.consEquiv (fun _ : Fin (n + 2) ↦ Fin 2) (a₀, x')) 1) *
          ∏ i : Fin n,
            f i.succ ((Fin.consEquiv (fun _ : Fin (n + 2) ↦ Fin 2) (a₀, x')) i.castSucc.succ)
              ((Fin.consEquiv (fun _ : Fin (n + 2) ↦ Fin 2) (a₀, x')) i.succ.succ)) *
          (if (Fin.consEquiv (fun _ : Fin (n + 2) ↦ Fin 2) (a₀, x')) (Fin.last n).succ = a_last
            then (1 : ℂ) else 0) = _
      simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_one, Fin.cons_succ]
      ring
    have hsum_step : (∑ x' : Fin (n + 1) → Fin 2,
        ((if (Fin.consEquiv (fun _ : Fin (n + 2) ↦ Fin 2) (a₀, x')) 0 = a₀ then (1 : ℂ) else 0) *
          ∏ a : Fin (n + 1),
            f a ((Fin.consEquiv (fun _ : Fin (n + 2) ↦ Fin 2) (a₀, x')) a.castSucc)
              ((Fin.consEquiv (fun _ : Fin (n + 2) ↦ Fin 2) (a₀, x')) a.succ)) *
          if (Fin.consEquiv (fun _ : Fin (n + 2) ↦ Fin 2) (a₀, x')) (Fin.last (n + 1)) = a_last
            then (1 : ℂ) else 0) =
        ∑ x' : Fin (n + 1) → Fin 2,
          f 0 a₀ (x' 0) * ((∏ i : Fin n, f i.succ (x' i.castSucc) (x' i.succ)) *
            if x' (Fin.last n) = a_last then (1 : ℂ) else 0) :=
      Finset.sum_congr rfl fun x' _ ↦ by
        simp only [Fin.consEquiv_apply, Fin.cons_zero, ↓reduceIte, one_mul]
        exact hstep x'
    rw [hsum_step, ← (Fin.consEquiv fun _ : Fin (n + 1) ↦ Fin 2).sum_comp,
      Fintype.sum_prod_type (α₁ := Fin 2), List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    have hinner : (∑ x'' : Fin n → Fin 2,
        f 0 a₀ ((Fin.consEquiv fun _ : Fin (n + 1) ↦ Fin 2) (x₁, x'') 0) *
          ((∏ i : Fin n, f i.succ
              ((Fin.consEquiv fun _ : Fin (n + 1) ↦ Fin 2) (x₁, x'') i.castSucc)
              ((Fin.consEquiv fun _ : Fin (n + 1) ↦ Fin 2) (x₁, x'') i.succ)) *
            if (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Fin 2) (x₁, x'') (Fin.last n) = a_last)
              then (1 : ℂ) else 0)) =
        f 0 a₀ x₁ * ∑ x : Fin (n + 1) → Fin 2,
          (if x 0 = x₁ then (1 : ℂ) else 0) *
            (∏ i : Fin n, f i.succ (x i.castSucc) (x i.succ)) *
            (if x (Fin.last n) = a_last then 1 else 0) := by
      conv_rhs =>
        rw [← (Fin.consEquiv fun _ : Fin (n + 1) ↦ Fin 2).sum_comp,
          Fintype.sum_prod_type (α₁ := Fin 2),
          Finset.sum_eq_single x₁ (fun y _ hy ↦ Finset.sum_eq_zero fun _ _ ↦ by
            simp [Fin.consEquiv_apply, hy]) (by simp)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x'' _ ↦ ?_
      simp only [Fin.consEquiv_apply, Fin.cons_zero, ↓reduceIte, one_mul]
    rw [hinner, ihn (fun i ↦ f i.succ) x₁]

private lemma leftSectorTransferMatrix_blockedGate_sector_eq {m : ℕ}
    (bp : ChargedBlockParams m) (z : ℕ) (α : Fin m) (β γ : Fin z → Fin m)
    (v : (Fin z → FoldedSite (2 * m)) → ℂ)
    (hv_sec : ∀ σ : Fin z → FoldedSite (2 * m),
      (¬∀ a : Fin z, ((chargeBasisEquiv m).symm (σ a).1).1 = β a ∧
          ((chargeBasisEquiv m).symm (σ a).2).1 = γ a) → v σ = 0)
    (τ : Fin z → FoldedSite 2) :
    (leftSectorTransferMatrix (blockedGate 1 1 (fun α' β' ↦ leftDUGate (bp (α', β'))))
        (rankTwoProj 1) α z *ᵥ v) (sectorEmbed z β γ τ) =
      ((List.ofFn fun a : Fin z ↦
          ((bp (α, β a)).2 (τ a).1 : Matrix (Fin 2) (Fin 2) ℂ)).prod *
        ((List.ofFn fun a : Fin z ↦
          ((bp (α, γ a)).2 (τ a).2 : Matrix (Fin 2) (Fin 2) ℂ)).prod)ᴴ).trace *
        (Matrix.piKronecker (fun a : Fin z ↦
          ((bp (α, β a)).1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
            ((bp (α, γ a)).1 : Matrix (Fin 2) (Fin 2) ℂ).map star) *ᵥ
          (v ∘ sectorEmbed z β γ)) τ := by
  let U := blockedGate 1 1 (fun α' β' ↦ leftDUGate (bp (α', β')))
  let Pα := rankTwoProj (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ) α
  have hPα_herm : Pα.IsHermitian := (isCompleteProjSet_rankTwoProj 1).isHermitian α
  have hPα_idem : Pα * Pα = Pα := (isCompleteProjSet_rankTwoProj 1).mul_self α
  simp only [Matrix.mulVec, dotProduct, leftSectorTransferMatrix_apply]
  have hsum_v : ∀ (σ : Fin z → FoldedSite (2 * m)),
      (∑ ρ : Fin z → FoldedSite (2 * m),
        (∑ w : Fin (z + 1) → FoldedSite (2 * m),
          (foldedSingle Pα *ᵥ bulletVec (2 * m)) (w 0) *
            (∏ a : Fin z, foldedGate U (σ a, w a.castSucc) (w a.succ, ρ a)) *
            bulletVec (2 * m) (w (Fin.last z))) * v ρ) =
      ∑ ρ' : Fin z → FoldedSite 2,
        (∑ w : Fin (z + 1) → FoldedSite (2 * m),
          (foldedSingle Pα *ᵥ bulletVec (2 * m)) (w 0) *
            (∏ a : Fin z, foldedGate U (σ a, w a.castSucc) (w a.succ, sectorEmbed z β γ ρ' a)) *
            bulletVec (2 * m) (w (Fin.last z))) * (v ∘ sectorEmbed z β γ) ρ' := fun σ ↦ by
    have hsub0 : ∀ ρ ∈ Finset.univ, ρ ∉ Finset.univ.image (sectorEmbed z β γ) →
        (∑ w : Fin (z + 1) → FoldedSite (2 * m),
          (foldedSingle Pα *ᵥ bulletVec (2 * m)) (w 0) *
            (∏ a : Fin z, foldedGate U (σ a, w a.castSucc) (w a.succ, ρ a)) *
            bulletVec (2 * m) (w (Fin.last z))) * v ρ = 0 := fun ρ _ hnot ↦ by
      have hnot_sec : ¬∀ a : Fin z, ((chargeBasisEquiv m).symm (ρ a).1).1 = β a ∧
          ((chargeBasisEquiv m).symm (ρ a).2).1 = γ a := by
        intro hall; apply hnot; rw [Finset.mem_image]
        refine ⟨fun a ↦ (((chargeBasisEquiv m).symm (ρ a).1).2,
          ((chargeBasisEquiv m).symm (ρ a).2).2), Finset.mem_univ _, funext fun a ↦ ?_⟩
        apply Prod.ext
        · change chargeBasisEquiv m (β a, ((chargeBasisEquiv m).symm (ρ a).1).2) = (ρ a).1
          rw [← (hall a).1, Prod.mk.eta, Equiv.apply_symm_apply]
        · change chargeBasisEquiv m (γ a, ((chargeBasisEquiv m).symm (ρ a).2).2) = (ρ a).2
          rw [← (hall a).2, Prod.mk.eta, Equiv.apply_symm_apply]
      rw [hv_sec ρ hnot_sec, mul_zero]
    rw [← Finset.sum_subset (Finset.subset_univ _) hsub0,
      Finset.sum_image (fun _ _ _ _ h ↦ sectorEmbed_injective β γ h)]
    rfl
  change (∑ ρ : Fin z → FoldedSite (2 * m),
      (∑ w : Fin (z + 1) → FoldedSite (2 * m),
        (foldedSingle Pα *ᵥ bulletVec (2 * m)) (w 0) *
          (∏ a : Fin z, foldedGate U (sectorEmbed z β γ τ a, w a.castSucc) (w a.succ, ρ a)) *
          bulletVec (2 * m) (w (Fin.last z))) * v ρ) = _
  rw [hsum_v (sectorEmbed z β γ τ)]
  let he : (Fin (z + 1) → FoldedSite (2 * m)) ≃
      ((Fin (z + 1) → (Fin m × Fin 2)) × (Fin (z + 1) → (Fin m × Fin 2))) :=
    (Equiv.piCongrRight fun _ ↦ (chargeBasisEquiv m).symm.prodCongr
      (chargeBasisEquiv m).symm).trans
      (Equiv.arrowProdEquivProdArrow (Fin (z + 1)) (fun _ ↦ Fin m × Fin 2)
        (fun _ ↦ Fin m × Fin 2))
  have hinner : ∀ ρ' : Fin z → FoldedSite 2,
      (∑ w : Fin (z + 1) → FoldedSite (2 * m),
        (foldedSingle Pα *ᵥ bulletVec (2 * m)) (w 0) *
          (∏ a : Fin z, foldedGate U (sectorEmbed z β γ τ a, w a.castSucc)
            (w a.succ, sectorEmbed z β γ ρ' a)) *
          bulletVec (2 * m) (w (Fin.last z))) =
      (((List.ofFn fun a : Fin z ↦
          ((bp (α, β a)).2 (τ a).1 : Matrix (Fin 2) (Fin 2) ℂ)).prod *
        ((List.ofFn fun a : Fin z ↦
          ((bp (α, γ a)).2 (τ a).2 : Matrix (Fin 2) (Fin 2) ℂ)).prod)ᴴ).trace) *
        ∏ a : Fin z, (((bp (α, β a)).1 : Matrix (Fin 2) (Fin 2) ℂ) (τ a).1 (ρ' a).1 *
          star (((bp (α, γ a)).1 : Matrix (Fin 2) (Fin 2) ℂ) (τ a).2 (ρ' a).2)) := by
    intro ρ'
    rw [← he.symm.sum_comp, Fintype.sum_prod_type]
    have he_symm : ∀ (x y : Fin (z + 1) → (Fin m × Fin 2)) (i : Fin (z + 1)),
        he.symm (x, y) i = (chargeBasisEquiv m (x i), chargeBasisEquiv m (y i)) :=
      fun _ _ _ ↦ rfl
    have hbulP : ∀ (x₀ y₀ : Fin m × Fin 2),
        (foldedSingle Pα *ᵥ bulletVec (2 * m))
          (chargeBasisEquiv m x₀, chargeBasisEquiv m y₀) =
        (if x₀.1 = α then 1 else 0) * (if y₀.1 = α then 1 else 0) *
          (if x₀.2 = y₀.2 then 1 else 0) := fun x₀ y₀ ↦ by
      rw [foldedSingle_proj_mulVec_bulletVec hPα_herm hPα_idem]
      change rankTwoProj (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ) α
        (chargeBasisEquiv m x₀) (chargeBasisEquiv m y₀) = _
      rw [rankTwoProj_one_apply, Equiv.symm_apply_apply]
      by_cases h1 : x₀ = y₀
      · subst h1; by_cases h2 : x₀.1 = α <;> simp [h2]
      · have hne : chargeBasisEquiv m x₀ ≠ chargeBasisEquiv m y₀ := fun h ↦
          h1 ((chargeBasisEquiv m).injective h)
        by_cases h2 : x₀.1 = α <;> by_cases hy : y₀.1 = α <;> by_cases h22 : x₀.2 = y₀.2
        · exact absurd (Prod.ext (h2.trans hy.symm) h22) h1
        all_goals simp [h2, hy, h22, hne]
    let e' : (Fin (z + 1) → (Fin m × Fin 2)) ≃
        ((Fin (z + 1) → Fin m) × (Fin (z + 1) → Fin 2)) :=
      Equiv.arrowProdEquivProdArrow (Fin (z + 1)) (fun _ ↦ Fin m) (fun _ ↦ Fin 2)
    have hsplit_xy : ∀ (x y : Fin (z + 1) → (Fin m × Fin 2)),
        (foldedSingle Pα *ᵥ bulletVec (2 * m)) (he.symm (x, y) 0) *
          (∏ a : Fin z, foldedGate U (sectorEmbed z β γ τ a, he.symm (x, y) a.castSucc)
            (he.symm (x, y) a.succ, sectorEmbed z β γ ρ' a)) *
          bulletVec (2 * m) (he.symm (x, y) (Fin.last z)) =
        if (∀ i : Fin (z + 1), (x i).1 = α) ∧ (∀ i : Fin (z + 1), (y i).1 = α) then
          (if (x 0).2 = (y 0).2 then 1 else 0) *
            (∏ a : Fin z,
              ((bp (α, β a)).2 (τ a).1 (x a.castSucc).2 (x a.succ).2 *
                ((bp (α, β a)).1 (τ a).1 (ρ' a).1)) *
              star ((bp (α, γ a)).2 (τ a).2 (y a.castSucc).2 (y a.succ).2 *
                ((bp (α, γ a)).1 (τ a).2 (ρ' a).2))) *
            (if (x (Fin.last z)).2 = (y (Fin.last z)).2 then 1 else 0)
        else 0 := fun x y ↦ by
      simp only [he_symm, hbulP]
      by_cases hall : (∀ i : Fin (z + 1), (x i).1 = α) ∧ (∀ i : Fin (z + 1), (y i).1 = α)
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hall h)]
        have hbx : ∀ i : Fin (z + 1), (x i).1 = α := hall.1
        have hby : ∀ i : Fin (z + 1), (y i).1 = α := hall.2
        have hlast : bulletVec (2 * m) (chargeBasisEquiv m (x (Fin.last z)),
            chargeBasisEquiv m (y (Fin.last z))) =
            if (x (Fin.last z)).2 = (y (Fin.last z)).2 then 1 else 0 := by
          simp only [bulletVec_apply, (chargeBasisEquiv m).injective.eq_iff]
          by_cases h22 : (x (Fin.last z)).2 = (y (Fin.last z)).2
          · simp [Prod.ext ((hbx _).trans (hby _).symm) h22]
          · simp [Prod.ext_iff, h22]
        have hgates : (∏ a : Fin z, foldedGate U
              (sectorEmbed z β γ τ a,
                (chargeBasisEquiv m (x a.castSucc), chargeBasisEquiv m (y a.castSucc)))
              ((chargeBasisEquiv m (x a.succ), chargeBasisEquiv m (y a.succ)),
                sectorEmbed z β γ ρ' a)) =
            ∏ a : Fin z,
              ((bp (α, β a)).2 (τ a).1 (x a.castSucc).2 (x a.succ).2 *
                ((bp (α, β a)).1 (τ a).1 (ρ' a).1)) *
              star ((bp (α, γ a)).2 (τ a).2 (y a.castSucc).2 (y a.succ).2 *
                ((bp (α, γ a)).1 (τ a).2 (ρ' a).2)) := by
          refine Finset.prod_congr rfl fun a _ ↦ ?_
          simp only [foldedGate_apply, U, blockedGate_one_one_apply, sectorEmbed,
            Equiv.symm_apply_apply, hbx, hby, and_self, ↓reduceIte, leftDUGate_apply]
        rw [hlast, hgates, hbx 0, hby 0]; simp
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hall)]
        by_cases hx0 : (x 0).1 = α
        · by_cases hy0 : (y 0).1 = α
          · have hneq : ∃ i : Fin z, (x i.castSucc).1 ≠ (x i.succ).1 ∨
                (y i.castSucc).1 ≠ (y i.succ).1 := by
              by_contra! hh
              have hx_all : ∀ i : Fin (z + 1), (x i).1 = α := fun i ↦ by
                induction i using Fin.induction with
                | zero => exact hx0
                | succ k ih => exact (hh k).1.symm.trans ih
              have hy_all : ∀ i : Fin (z + 1), (y i).1 = α := fun i ↦ by
                induction i using Fin.induction with
                | zero => exact hy0
                | succ k ih => exact (hh k).2.symm.trans ih
              exact hall ⟨hx_all, hy_all⟩
            obtain ⟨i, hi⟩ := hneq
            have hgi : foldedGate U (sectorEmbed z β γ τ i,
                  (chargeBasisEquiv m (x i.castSucc), chargeBasisEquiv m (y i.castSucc)))
                ((chargeBasisEquiv m (x i.succ), chargeBasisEquiv m (y i.succ)),
                  sectorEmbed z β γ ρ' i) = 0 := by
              simp only [foldedGate_apply, U, blockedGate_one_one_apply, sectorEmbed,
                Equiv.symm_apply_apply]
              rcases hi with h1 | h2
              · simp [h1]
              · simp [h2]
            rw [Finset.prod_eq_zero (Finset.mem_univ i) hgi]; ring
          · simp [hy0]
        · simp [hx0]
    simp_rw [hsplit_xy]
    rw [← e'.symm.sum_comp]
    conv_lhs => arg 2; ext x; rw [← e'.symm.sum_comp, Fintype.sum_prod_type]
    rw [Fintype.sum_prod_type]
    have hcollapse_c1 : ∀ cx : Fin (z + 1) → Fin m,
        (∑ fx : Fin (z + 1) → Fin 2, ∑ cy : Fin (z + 1) → Fin m, ∑ fy : Fin (z + 1) → Fin 2,
          if (∀ i : Fin (z + 1), (e'.symm (cx, fx) i).1 = α) ∧
              (∀ i : Fin (z + 1), (e'.symm (cy, fy) i).1 = α) then
            (if (e'.symm (cx, fx) 0).2 = (e'.symm (cy, fy) 0).2 then (1 : ℂ) else 0) *
              (∏ a : Fin z,
                ((bp (α, β a)).2 (τ a).1 (e'.symm (cx, fx) a.castSucc).2
                    (e'.symm (cx, fx) a.succ).2 *
                  ((bp (α, β a)).1 (τ a).1 (ρ' a).1)) *
                star ((bp (α, γ a)).2 (τ a).2 (e'.symm (cy, fy) a.castSucc).2
                    (e'.symm (cy, fy) a.succ).2 *
                  ((bp (α, γ a)).1 (τ a).2 (ρ' a).2))) *
              (if (e'.symm (cx, fx) (Fin.last z)).2 = (e'.symm (cy, fy) (Fin.last z)).2
                then 1 else 0)
          else 0) =
        if cx = (fun _ ↦ α) then
          ∑ fx : Fin (z + 1) → Fin 2, ∑ fy : Fin (z + 1) → Fin 2,
            (if fx 0 = fy 0 then (1 : ℂ) else 0) *
              (∏ a : Fin z,
                ((bp (α, β a)).2 (τ a).1 (fx a.castSucc) (fx a.succ) *
                  ((bp (α, β a)).1 (τ a).1 (ρ' a).1)) *
                star ((bp (α, γ a)).2 (τ a).2 (fy a.castSucc) (fy a.succ) *
                  ((bp (α, γ a)).1 (τ a).2 (ρ' a).2))) *
              (if fx (Fin.last z) = fy (Fin.last z) then 1 else 0)
        else 0 := fun cx ↦ by
      have he' : ∀ (c : Fin (z + 1) → Fin m) (f : Fin (z + 1) → Fin 2) (i : Fin (z + 1)),
          e'.symm (c, f) i = (c i, f i) := fun _ _ _ ↦ rfl
      simp_rw [he']
      by_cases hcx : cx = fun _ ↦ α
      · subst hcx; simp only [↓reduceIte]
        refine Finset.sum_congr rfl fun fx _ ↦ ?_
        rw [Finset.sum_eq_single (fun _ ↦ α) (fun cy _ hcy ↦ Finset.sum_eq_zero fun fy _ ↦ by
          rw [ite_eq_right_iff.mpr (fun hall ↦ absurd (funext hall.2) hcy)]) (by simp)]
        simp
      · simp only [hcx, ↓reduceIte]
        refine Finset.sum_eq_zero fun fx _ ↦ Finset.sum_eq_zero fun cy _ ↦
          Finset.sum_eq_zero fun fy _ ↦ ?_
        rw [ite_eq_right_iff.mpr (fun hall ↦ absurd (funext hall.1) hcx)]
    simp_rw [hcollapse_c1]
    rw [Finset.sum_eq_single (fun _ ↦ α) (fun cx _ hcx ↦ by simp [hcx]) (by simp)]
    simp only [↓reduceIte]
    let f₁ : Fin z → Matrix (Fin 2) (Fin 2) ℂ :=
      fun a ↦ ((bp (α, β a)).2 (τ a).1 : Matrix (Fin 2) (Fin 2) ℂ)
    let f₂ : Fin z → Matrix (Fin 2) (Fin 2) ℂ :=
      fun a ↦ ((bp (α, γ a)).2 (τ a).2 : Matrix (Fin 2) (Fin 2) ℂ)
    have hfactor_wt : ∀ fx fy : Fin (z + 1) → Fin 2,
        (if fx 0 = fy 0 then (1 : ℂ) else 0) *
          (∏ a : Fin z,
            ((bp (α, β a)).2 (τ a).1 (fx a.castSucc) (fx a.succ) *
              ((bp (α, β a)).1 (τ a).1 (ρ' a).1)) *
            star ((bp (α, γ a)).2 (τ a).2 (fy a.castSucc) (fy a.succ) *
              ((bp (α, γ a)).1 (τ a).2 (ρ' a).2))) *
          (if fx (Fin.last z) = fy (Fin.last z) then 1 else 0) =
        (∏ a : Fin z, ((bp (α, β a)).1 : Matrix (Fin 2) (Fin 2) ℂ) (τ a).1 (ρ' a).1 *
            star (((bp (α, γ a)).1 : Matrix (Fin 2) (Fin 2) ℂ) (τ a).2 (ρ' a).2)) *
          ((if fx 0 = fy 0 then (1 : ℂ) else 0) *
            (∏ a : Fin z, f₁ a (fx a.castSucc) (fx a.succ)) *
            star (∏ a : Fin z, f₂ a (fy a.castSucc) (fy a.succ)) *
            (if fx (Fin.last z) = fy (Fin.last z) then 1 else 0)) := fun fx fy ↦ by
      rw [star_prod]
      have hp : (∏ a : Fin z,
          ((bp (α, β a)).2 (τ a).1 (fx a.castSucc) (fx a.succ) *
            ((bp (α, β a)).1 (τ a).1 (ρ' a).1)) *
          star ((bp (α, γ a)).2 (τ a).2 (fy a.castSucc) (fy a.succ) *
            ((bp (α, γ a)).1 (τ a).2 (ρ' a).2))) =
          (∏ a : Fin z, ((bp (α, β a)).1 : Matrix (Fin 2) (Fin 2) ℂ) (τ a).1 (ρ' a).1 *
            star (((bp (α, γ a)).1 : Matrix (Fin 2) (Fin 2) ℂ) (τ a).2 (ρ' a).2)) *
          ((∏ a : Fin z, f₁ a (fx a.castSucc) (fx a.succ)) *
            (∏ a : Fin z, star (f₂ a (fy a.castSucc) (fy a.succ)))) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun a _ ↦ by
          simp only [f₁, f₂, star_mul']; ring
      rw [hp]; ring
    simp_rw [hfactor_wt, ← Finset.mul_sum]
    rw [mul_comm]
    congr 1
    have htrace_eq : (∑ fx : Fin (z + 1) → Fin 2, ∑ fy : Fin (z + 1) → Fin 2,
        (if fx 0 = fy 0 then (1 : ℂ) else 0) *
          (∏ a : Fin z, f₁ a (fx a.castSucc) (fx a.succ)) *
          star (∏ a : Fin z, f₂ a (fy a.castSucc) (fy a.succ)) *
          (if fx (Fin.last z) = fy (Fin.last z) then 1 else 0)) =
        ((List.ofFn f₁).prod * ((List.ofFn f₂).prod)ᴴ).trace := by
      have hterm_st : ∀ fx fy : Fin (z + 1) → Fin 2,
          (if fx 0 = fy 0 then (1 : ℂ) else 0) *
            (∏ a : Fin z, f₁ a (fx a.castSucc) (fx a.succ)) *
            star (∏ a : Fin z, f₂ a (fy a.castSucc) (fy a.succ)) *
            (if fx (Fin.last z) = fy (Fin.last z) then 1 else 0) =
          ∑ s : Fin 2, ∑ t : Fin 2,
            ((if fx 0 = s then (1 : ℂ) else 0) * (∏ a : Fin z, f₁ a (fx a.castSucc) (fx a.succ)) *
              (if fx (Fin.last z) = t then 1 else 0)) *
            star ((if fy 0 = s then (1 : ℂ) else 0) *
              (∏ a : Fin z, f₂ a (fy a.castSucc) (fy a.succ)) *
              (if fy (Fin.last z) = t then 1 else 0)) := fun fx fy ↦ by
        have h0 : (if fx 0 = fy 0 then (1 : ℂ) else 0) =
            ∑ s : Fin 2, (if fx 0 = s then (1 : ℂ) else 0) * (if fy 0 = s then 1 else 0) := by
          rw [Fin.sum_univ_two]
          rcases fin_two_cases (fx 0) with h | h <;>
            rcases fin_two_cases (fy 0) with h' | h' <;> simp [h, h']
        have hlast : (if fx (Fin.last z) = fy (Fin.last z) then (1 : ℂ) else 0) =
            ∑ t : Fin 2, (if fx (Fin.last z) = t then (1 : ℂ) else 0) *
              (if fy (Fin.last z) = t then 1 else 0) := by
          rw [Fin.sum_univ_two]
          rcases fin_two_cases (fx (Fin.last z)) with h | h <;>
            rcases fin_two_cases (fy (Fin.last z)) with h' | h' <;> simp [h, h']
        rw [h0, hlast]
        simp only [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hs : star (if fy 0 = s then (1 : ℂ) else 0) = (if fy 0 = s then 1 else 0) := by
          split_ifs <;> simp
        have ht : star (if fy (Fin.last z) = t then (1 : ℂ) else 0) =
            (if fy (Fin.last z) = t then 1 else 0) := by split_ifs <;> simp
        rw [star_mul, star_mul, hs, ht]; ring
      simp_rw [hterm_st]
      conv_lhs => arg 2; ext fx; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext s; arg 2; ext fx; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
      have hfac : ∀ s t : Fin 2,
          (∑ fx : Fin (z + 1) → Fin 2, ∑ fy : Fin (z + 1) → Fin 2,
            ((if fx 0 = s then (1 : ℂ) else 0) * (∏ a : Fin z, f₁ a (fx a.castSucc) (fx a.succ)) *
              (if fx (Fin.last z) = t then 1 else 0)) *
            star ((if fy 0 = s then (1 : ℂ) else 0) *
              (∏ a : Fin z, f₂ a (fy a.castSucc) (fy a.succ)) *
              (if fy (Fin.last z) = t then 1 else 0))) =
          (List.ofFn f₁).prod s t * star ((List.ofFn f₂).prod s t) := fun s t ↦ by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← star_sum,
          fin_chain_prod_eq_sum f₁ s t, fin_chain_prod_eq_sum f₂ s t]
      simp_rw [hfac]
      simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact htrace_eq
  simp_rw [hinner, mul_assoc, ← Finset.mul_sum]
  congr 1
  simp only [Matrix.piKronecker_apply, Matrix.kroneckerMap_apply,
    Matrix.map_apply, Function.comp_apply]

private lemma sectorEmbed_dephase_eq_one_iff {m z : ℕ} (β : Fin z → Fin m)
    (v : (Fin z → FoldedSite (2 * m)) → ℂ)
    (hv_sec : ∀ σ : Fin z → FoldedSite (2 * m),
      (¬∀ a : Fin z, ((chargeBasisEquiv m).symm (σ a).1).1 = β a ∧
          ((chargeBasisEquiv m).symm (σ a).2).1 = β a) → v σ = 0)
    (hconst : ∃ c : ℂ, v ∘ sectorEmbed z β β = c • bulletTensorVec 2 z) :
    Matrix.piKronecker (fun _ : Fin z ↦
      foldedDephase (rankTwoProj (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ))) *ᵥ v = v := by
  obtain ⟨c, hc⟩ := hconst
  let P₁ := Matrix.piKronecker fun _ : Fin z ↦
    foldedDephase (rankTwoProj (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ))
  have hdiag : ∀ σ : Fin z → FoldedSite (2 * m),
      (P₁ *ᵥ v) σ = if (∀ a : Fin z, (σ a).1 = (σ a).2) ∧
          (∀ a : Fin z, ((chargeBasisEquiv m).symm (σ a).1).1 = β a) then c else 0 := by
    intro σ
    simp only [P₁, Matrix.mulVec, dotProduct, Matrix.piKronecker_apply,
      foldedDephase_rankTwoProj_one_apply]
    by_cases hσ_eq : ∀ a : Fin z, (σ a).1 = (σ a).2
    · by_cases hσ_β : ∀ a : Fin z, ((chargeBasisEquiv m).symm (σ a).1).1 = β a
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hσ_eq, hσ_β⟩ h)]
        have hsub0 : ∀ τ ∈ Finset.univ, τ ∉ Finset.univ.image (sectorEmbed z β β) →
            (∏ a : Fin z, if (σ a).1 = (σ a).2 ∧ (τ a).1 = (τ a).2 ∧
              ((chargeBasisEquiv m).symm (σ a).1).1 = ((chargeBasisEquiv m).symm (τ a).1).1
              then (2 : ℂ)⁻¹ else 0) * v τ = 0 := fun τ _ hnot ↦ by
          have hnot_sec : ¬∀ a : Fin z, ((chargeBasisEquiv m).symm (τ a).1).1 = β a ∧
              ((chargeBasisEquiv m).symm (τ a).2).1 = β a := by
            intro hall; apply hnot; rw [Finset.mem_image]
            refine ⟨fun a ↦ (((chargeBasisEquiv m).symm (τ a).1).2,
              ((chargeBasisEquiv m).symm (τ a).2).2), Finset.mem_univ _, funext fun a ↦ ?_⟩
            apply Prod.ext
            · change chargeBasisEquiv m (β a, ((chargeBasisEquiv m).symm (τ a).1).2) = (τ a).1
              rw [← (hall a).1, Prod.mk.eta, Equiv.apply_symm_apply]
            · change chargeBasisEquiv m (β a, ((chargeBasisEquiv m).symm (τ a).2).2) = (τ a).2
              rw [← (hall a).2, Prod.mk.eta, Equiv.apply_symm_apply]
          rw [hv_sec τ hnot_sec, mul_zero]
        rw [← Finset.sum_subset (Finset.subset_univ _) hsub0,
          Finset.sum_image (fun _ _ _ _ h ↦ sectorEmbed_injective β β h)]
        have hterm : ∀ ρ' : Fin z → FoldedSite 2,
            (∏ a : Fin z, if (σ a).1 = (σ a).2 ∧
              (sectorEmbed z β β ρ' a).1 = (sectorEmbed z β β ρ' a).2 ∧
              ((chargeBasisEquiv m).symm (σ a).1).1 =
                ((chargeBasisEquiv m).symm (sectorEmbed z β β ρ' a).1).1
              then (2 : ℂ)⁻¹ else 0) * v (sectorEmbed z β β ρ') =
            if ∀ a : Fin z, (ρ' a).1 = (ρ' a).2 then ((2 : ℂ)⁻¹) ^ z * c else 0 := fun ρ' ↦ by
          have hvρ : v (sectorEmbed z β β ρ') = (c • bulletTensorVec 2 z) ρ' :=
            congr_fun hc ρ'
          rw [hvρ, Pi.smul_apply, smul_eq_mul, bulletTensorVec_apply]
          by_cases hρ' : ∀ a : Fin z, (ρ' a).1 = (ρ' a).2
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hρ' h)]
            have hbul : (∏ a : Fin z, bulletVec 2 (ρ' a)) = 1 :=
              Finset.prod_eq_one fun a _ ↦ by simp [bulletVec_apply, hρ' a]
            have hprod : (∏ a : Fin z, if (σ a).1 = (σ a).2 ∧
                (sectorEmbed z β β ρ' a).1 = (sectorEmbed z β β ρ' a).2 ∧
                ((chargeBasisEquiv m).symm (σ a).1).1 =
                  ((chargeBasisEquiv m).symm (sectorEmbed z β β ρ' a).1).1
                then (2 : ℂ)⁻¹ else 0) = ((2 : ℂ)⁻¹) ^ z := by
              calc _ = ∏ _a : Fin z, (2 : ℂ)⁻¹ := Finset.prod_congr rfl fun a _ ↦ by
                    have h12 : (sectorEmbed z β β ρ' a).1 = (sectorEmbed z β β ρ' a).2 := by
                      simp [sectorEmbed, hρ' a]
                    have h3 : ((chargeBasisEquiv m).symm (σ a).1).1 =
                        ((chargeBasisEquiv m).symm (sectorEmbed z β β ρ' a).1).1 := by
                      simp [sectorEmbed, hσ_β a]
                    rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd ⟨hσ_eq a, h12, h3⟩ hnot)]
                _ = ((2 : ℂ)⁻¹) ^ z := by simp
            rw [hprod, hbul, mul_one]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hρ')]
            have hnot := hρ'; push Not at hnot; obtain ⟨a₀, ha₀⟩ := hnot
            have hbul0 : (∏ a : Fin z, bulletVec 2 (ρ' a)) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ a₀) (by simp [bulletVec_apply, ha₀])
            rw [hbul0, mul_zero, mul_zero]
        simp_rw [hterm]
        have hcard : (∑ ρ' : Fin z → FoldedSite 2,
            if ∀ a : Fin z, (ρ' a).1 = (ρ' a).2 then ((2 : ℂ)⁻¹) ^ z * c else 0) = c := by
          let dEmb : (Fin z → Fin 2) → (Fin z → FoldedSite 2) := fun j a ↦ (j a, j a)
          have hd_inj : Function.Injective dEmb := fun j₁ j₂ h ↦
            funext fun a ↦ congr_arg Prod.fst (congr_fun h a)
          have hsub1 : ∀ ρ' ∈ (Finset.univ : Finset (Fin z → FoldedSite 2)),
              ρ' ∉ Finset.univ.image dEmb →
              (if ∀ a : Fin z, (ρ' a).1 = (ρ' a).2 then ((2 : ℂ)⁻¹) ^ z * c else 0) = 0 := by
            intro ρ' _ hnot
            refine ite_eq_right_iff.mpr fun hall ↦ False.elim <| hnot <|
              Finset.mem_image.mpr ⟨fun a ↦ (ρ' a).1, Finset.mem_univ _, funext fun a ↦
                Prod.ext rfl (hall a)⟩
          rw [← Finset.sum_subset (Finset.subset_univ _) hsub1,
            Finset.sum_image (fun _ _ _ _ h ↦ hd_inj h)]
          have hd_eq : ∀ j : Fin z → Fin 2,
              (if ∀ a : Fin z, (dEmb j a).1 = (dEmb j a).2 then ((2 : ℂ)⁻¹) ^ z * c else 0) =
                ((2 : ℂ)⁻¹) ^ z * c := fun j ↦ by
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd (fun _ ↦ rfl) h)]
          simp_rw [hd_eq]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
            Fintype.card_fin, nsmul_eq_mul]
          have hpow : ((2 ^ z : ℕ) : ℂ) * ((2 : ℂ)⁻¹ ^ z) = 1 := by
            push_cast; rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
          rw [← mul_assoc, hpow, one_mul]
        exact hcard
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hσ_β)]
        refine Finset.sum_eq_zero fun τ _ ↦ ?_
        by_cases hτ_sec : ∀ a : Fin z, ((chargeBasisEquiv m).symm (τ a).1).1 = β a ∧
            ((chargeBasisEquiv m).symm (τ a).2).1 = β a
        · have hnot := hσ_β; push Not at hnot; obtain ⟨a₀, ha₀⟩ := hnot
          have hprod0 : (∏ a : Fin z, if (σ a).1 = (σ a).2 ∧ (τ a).1 = (τ a).2 ∧
              ((chargeBasisEquiv m).symm (σ a).1).1 = ((chargeBasisEquiv m).symm (τ a).1).1
              then (2 : ℂ)⁻¹ else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ a₀)
              (ite_eq_right_iff.mpr fun ⟨_, _, h⟩ ↦ absurd (h.trans (hτ_sec a₀).1) ha₀)
          rw [hprod0, zero_mul]
        · rw [hv_sec τ hτ_sec, mul_zero]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hσ_eq)]
      have hnot := hσ_eq; push Not at hnot; obtain ⟨a₀, ha₀⟩ := hnot
      refine Finset.sum_eq_zero fun τ _ ↦ ?_
      rw [Finset.prod_eq_zero (Finset.mem_univ a₀) (by simp [ha₀]), zero_mul]
  ext σ; rw [hdiag σ]
  by_cases hσ_sec : ∀ a : Fin z, ((chargeBasisEquiv m).symm (σ a).1).1 = β a ∧
      ((chargeBasisEquiv m).symm (σ a).2).1 = β a
  · have hσ_emb : σ = sectorEmbed z β β (fun a ↦
        (((chargeBasisEquiv m).symm (σ a).1).2, ((chargeBasisEquiv m).symm (σ a).2).2)) := by
      funext a
      apply Prod.ext
      · change (σ a).1 = chargeBasisEquiv m (β a, ((chargeBasisEquiv m).symm (σ a).1).2)
        rw [← (hσ_sec a).1, Prod.mk.eta, Equiv.apply_symm_apply]
      · change (σ a).2 = chargeBasisEquiv m (β a, ((chargeBasisEquiv m).symm (σ a).2).2)
        rw [← (hσ_sec a).2, Prod.mk.eta, Equiv.apply_symm_apply]
    have hvσ : v σ = c * ∏ a : Fin z,
        bulletVec 2 (((chargeBasisEquiv m).symm (σ a).1).2,
          ((chargeBasisEquiv m).symm (σ a).2).2) := by
      have h1 := congr_fun hc (fun a ↦
        (((chargeBasisEquiv m).symm (σ a).1).2, ((chargeBasisEquiv m).symm (σ a).2).2))
      rw [Function.comp_apply, ← hσ_emb, Pi.smul_apply, smul_eq_mul, bulletTensorVec_apply] at h1
      exact h1
    by_cases hσ_eq : ∀ a : Fin z, (σ a).1 = (σ a).2
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hσ_eq, fun a ↦ (hσ_sec a).1⟩ h), hvσ]
      have hbul1 : (∏ a : Fin z, bulletVec 2 (((chargeBasisEquiv m).symm (σ a).1).2,
          ((chargeBasisEquiv m).symm (σ a).2).2)) = 1 :=
        Finset.prod_eq_one fun a _ ↦ by simp [bulletVec_apply, hσ_eq a]
      rw [hbul1, mul_one]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hσ_eq), hvσ]
      have hnot := hσ_eq; push Not at hnot; obtain ⟨a₀, ha₀⟩ := hnot
      have hne2 : ((chargeBasisEquiv m).symm (σ a₀).1).2 ≠
          ((chargeBasisEquiv m).symm (σ a₀).2).2 := fun heq ↦ ha₀ <| by
        have h1 : (σ a₀).1 = chargeBasisEquiv m (β a₀, ((chargeBasisEquiv m).symm (σ a₀).1).2) :=
          by rw [← (hσ_sec a₀).1, Prod.mk.eta, Equiv.apply_symm_apply]
        have h2 : (σ a₀).2 = chargeBasisEquiv m (β a₀, ((chargeBasisEquiv m).symm (σ a₀).2).2) :=
          by rw [← (hσ_sec a₀).2, Prod.mk.eta, Equiv.apply_symm_apply]
        rw [h1, h2, heq]
      rw [Finset.prod_eq_zero (Finset.mem_univ a₀) (by simp [bulletVec_apply, hne2]), mul_zero]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (fun a ↦ ⟨h.2 a, by rw [← h.1 a]; exact h.2 a⟩)
      hσ_sec)]
    exact (hv_sec σ hσ_sec).symm

private lemma comm_foldedDephase_leftSectorStringProj {m z : ℕ} (β γ : Fin z → Fin m) :
    (Matrix.piKronecker fun _ : Fin z ↦
        foldedDephase (rankTwoProj (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ))) *
      leftSectorStringProj (rankTwoProj (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ)) β γ =
    leftSectorStringProj (rankTwoProj (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ)) β γ *
      (Matrix.piKronecker fun _ : Fin z ↦
        foldedDephase (rankTwoProj (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ))) := by
  rw [leftSectorStringProj_def, Matrix.piKronecker_mul, Matrix.piKronecker_mul]
  congr 1; funext a
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, foldedDephase_rankTwoProj_one_apply,
    Matrix.kroneckerMap_apply, Matrix.map_apply, rankTwoProj_one_apply]
  have h1 : (∑ r₁ : Fin (2 * m), ∑ r₂ : Fin (2 * m),
      (if p₁ = p₂ ∧ r₁ = r₂ ∧ ((chargeBasisEquiv m).symm p₁).1 = ((chargeBasisEquiv m).symm r₁).1
        then (2 : ℂ)⁻¹ else 0) *
      ((if r₁ = q₁ ∧ ((chargeBasisEquiv m).symm r₁).1 = β a then 1 else 0) *
        star (if r₂ = q₂ ∧ ((chargeBasisEquiv m).symm r₂).1 = γ a then 1 else 0))) =
      if p₁ = p₂ ∧ q₁ = q₂ ∧ ((chargeBasisEquiv m).symm p₁).1 = ((chargeBasisEquiv m).symm q₁).1 ∧
          ((chargeBasisEquiv m).symm q₁).1 = β a ∧ ((chargeBasisEquiv m).symm q₂).1 = γ a
      then (2 : ℂ)⁻¹ else 0 := by
    rw [Finset.sum_eq_single q₁ (fun r₁ _ hr ↦ Finset.sum_eq_zero fun r₂ _ ↦ by
      simp [hr]) (by simp)]
    rw [Finset.sum_eq_single q₂ (fun r₂ _ hr ↦ by simp [hr]) (by simp)]
    by_cases hp : p₁ = p₂ <;> by_cases hq : q₁ = q₂ <;>
      by_cases hpq : ((chargeBasisEquiv m).symm p₁).1 = ((chargeBasisEquiv m).symm q₁).1 <;>
      by_cases hβ : ((chargeBasisEquiv m).symm q₁).1 = β a <;>
      by_cases hγ : ((chargeBasisEquiv m).symm q₂).1 = γ a
    all_goals simp [hp, hq, hpq, hβ, hγ]
    all_goals simp_all
  have h2 : (∑ r₁ : Fin (2 * m), ∑ r₂ : Fin (2 * m),
      ((if p₁ = r₁ ∧ ((chargeBasisEquiv m).symm p₁).1 = β a then (1 : ℂ) else 0) *
        star (if p₂ = r₂ ∧ ((chargeBasisEquiv m).symm p₂).1 = γ a then 1 else 0)) *
      (if r₁ = r₂ ∧ q₁ = q₂ ∧ ((chargeBasisEquiv m).symm r₁).1 = ((chargeBasisEquiv m).symm q₁).1
        then (2 : ℂ)⁻¹ else 0)) =
      if p₁ = p₂ ∧ q₁ = q₂ ∧ ((chargeBasisEquiv m).symm p₁).1 = ((chargeBasisEquiv m).symm q₁).1 ∧
          ((chargeBasisEquiv m).symm q₁).1 = β a ∧ ((chargeBasisEquiv m).symm q₂).1 = γ a
      then (2 : ℂ)⁻¹ else 0 := by
    rw [Finset.sum_eq_single p₁ (fun r₁ _ hr ↦ Finset.sum_eq_zero fun r₂ _ ↦ by
      simp [hr.symm]) (by simp)]
    rw [Finset.sum_eq_single p₂ (fun r₂ _ hr ↦ by simp [hr.symm]) (by simp)]
    by_cases hp : p₁ = p₂ <;> by_cases hq : q₁ = q₂ <;>
      by_cases hpq : ((chargeBasisEquiv m).symm p₁).1 = ((chargeBasisEquiv m).symm q₁).1 <;>
      by_cases hβ : ((chargeBasisEquiv m).symm q₁).1 = β a <;>
      by_cases hγ : ((chargeBasisEquiv m).symm q₂).1 = γ a
    all_goals simp [hp, hq, hpq, hβ, hγ]
    all_goals simp_all
  rw [h1, h2]

/-- A `2 × 2` unitary matrix whose trace has norm `2` is a unimodular scalar multiple of `1`. -/
theorem unitary_trace_two_eq_smul_one {W : Matrix (Fin 2) (Fin 2) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin 2) ℂ) (htr : ‖W.trace‖ = 2) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ W = c • 1 := by
  let c : ℂ := W.trace / 2
  have hc_norm : ‖c‖ = 1 := by
    simp only [c, norm_div, Complex.norm_ofNat, htr]; norm_num
  have hc_mul : star c * c = 1 := by
    rw [Complex.star_def, RCLike.conj_mul, hc_norm]; norm_num
  have hre_le : ∀ i : Fin 2, (star c * W i i).re ≤ 1 := fun i ↦
    (Complex.re_le_norm _).trans <| by
      rw [norm_mul, norm_star, hc_norm, one_mul]; exact entry_norm_bound_of_unitary hW i i
  have hsum_re : ∑ i : Fin 2, (1 - (star c * W i i).re) = 0 := by
    have hsum_eq : ∑ i : Fin 2, (star c * W i i) = 2 := by
      rw [← Finset.mul_sum]; change star c * W.trace = 2
      have h2ne : (2 : ℂ) ≠ 0 := by norm_num
      calc star c * W.trace = star c * (c * 2) := by rw [div_mul_cancel₀ _ h2ne]
        _ = (star c * c) * 2 := (mul_assoc _ _ _).symm
        _ = 2 := by rw [hc_mul, one_mul]
    have hre := congr_arg Complex.re hsum_eq
    simp only [Complex.re_sum, Complex.re_ofNat] at hre
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, hre]
    norm_num
  have hdiag : ∀ i : Fin 2, W i i = c := fun i ↦ by
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      sub_nonneg.mpr (hre_le j)).mp hsum_re i (Finset.mem_univ i)
    have hre1 : (star c * W i i).re = 1 := by linarith
    have hnorm_le : ‖star c * W i i‖ ≤ 1 := by
      rw [norm_mul, norm_star, hc_norm, one_mul]; exact entry_norm_bound_of_unitary hW i i
    have hnsq_le : Complex.normSq (star c * W i i) ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg (star c * W i i)]
    rw [Complex.normSq_apply, hre1] at hnsq_le
    have hprod1 : star c * W i i = 1 :=
      Complex.ext hre1
        (mul_self_eq_zero.mp (le_antisymm (by linarith) (mul_self_nonneg _)))
    calc W i i = (c * star c) * W i i := by rw [mul_comm c (star c), hc_mul, one_mul]
      _ = c * (star c * W i i) := mul_assoc _ _ _
      _ = c := by rw [hprod1, mul_one]
  refine ⟨c, hc_norm, ?_⟩
  ext i j; by_cases hij : i = j
  · subst hij; simp [hdiag]
  · simp only [Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero]
    have hu := Matrix.mem_unitaryGroup_iff.mp hW; rw [Matrix.star_eq_conjTranspose] at hu
    have hre := congr_arg Complex.re (congr_fun (congr_fun hu i) i)
    have hterm : ∀ k : Fin 2, (W i k * star (W i k)).re = ‖W i k‖ ^ 2 := fun k ↦ by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, hterm,
      Matrix.one_apply_eq, Complex.one_re] at hre
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag i, hc_norm, one_pow] at hre
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg ‖W i k‖).mp
      (by linarith : ∑ k ∈ Finset.univ.erase i, ‖W i k‖ ^ 2 = 0) j
      (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj0)

private lemma hadamard2_entries_ne_zero : ∀ i j : Fin 2, hadamard2 i j ≠ 0 := fun i j ↦ by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ≠ 0 := by
    simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
  fin_cases i <;> fin_cases j <;> simp [hadamard2_def, hs]

private lemma hadamard2_sector_eig_const {m z : ℕ} (hm : 1 ≤ m) {μ : ℂ}
    (hμ : ((2 * m : ℕ) : ℝ) ≤ ‖μ‖) (w₂ : (Fin z → FoldedSite 2) → ℂ)
    (hw₂_ne : w₂ ≠ 0) (hw₂_off : ∀ τ : Fin z → FoldedSite 2,
      (¬∀ a : Fin z, (τ a).1 = (τ a).2) → w₂ τ = 0)
    (heig : ∀ τ : Fin z → FoldedSite 2, (∀ a : Fin z, (τ a).1 = (τ a).2) →
      (μ / (m : ℂ)) * w₂ τ = (2 : ℂ) * (Matrix.piKronecker (fun _ : Fin z ↦
        foldedSingle hadamard2) *ᵥ w₂) τ) :
    ∃ c : ℂ, w₂ = c • bulletTensorVec 2 z := by
  let diagEmb : (Fin z → Fin 2) → (Fin z → FoldedSite 2) := fun j a ↦ (j a, j a)
  have hdiag_inj : Function.Injective diagEmb := fun j₁ j₂ h ↦
    funext fun a ↦ congr_arg Prod.fst (congr_fun h a)
  let φ : (Fin z → Fin 2) → ℂ := fun j ↦ w₂ (diagEmb j)
  have hφ_ne : φ ≠ 0 := by
    intro h0; apply hw₂_ne; ext τ
    by_cases hτ : ∀ a : Fin z, (τ a).1 = (τ a).2
    · rw [show τ = diagEmb (fun a ↦ (τ a).1) from funext fun a ↦ Prod.ext rfl (hτ a).symm]
      exact congr_fun h0 _
    · exact hw₂_off τ hτ
  let W₂ : Matrix (Fin z → Fin 2) (Fin z → Fin 2) ℝ :=
    Matrix.piKronecker fun _ : Fin z ↦ Matrix.unistochastic hadamard2
  have hW₂_ds : W₂.IsDoublyStochastic :=
    Matrix.IsDoublyStochastic.piKronecker fun _ ↦
      Matrix.isDoublyStochastic_unistochastic hadamard2_mem_unitaryGroup
  have hW₂_pos : ∀ j k : Fin z → Fin 2, 0 < W₂ j k :=
    Matrix.piKronecker_pos fun _ i l ↦ (Matrix.unistochastic_pos_iff _ i l).mpr
      (hadamard2_entries_ne_zero i l)
  have hφ_eig : W₂.map Complex.ofReal *ᵥ φ = (μ / (2 * m : ℂ)) • φ := by
    ext j
    have hj := heig (diagEmb j) fun _ ↦ rfl
    simp only [Matrix.mulVec, dotProduct, W₂, Matrix.map_apply, Matrix.piKronecker_apply,
      Complex.ofReal_prod, Pi.smul_apply, smul_eq_mul, φ]
    have hV_sum : (Matrix.piKronecker (fun _ : Fin z ↦ foldedSingle hadamard2) *ᵥ w₂)
        (diagEmb j) = ∑ k : Fin z → Fin 2,
          (∏ a : Fin z, (Matrix.unistochastic hadamard2 (j a) (k a) : ℂ)) * w₂ (diagEmb k) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.piKronecker_apply]
      have hsub0 : ∀ σ ∈ Finset.univ, σ ∉ Finset.univ.image diagEmb →
          (∏ a : Fin z, foldedSingle hadamard2 (diagEmb j a) (σ a)) * w₂ σ = 0 :=
        fun σ _ hnot ↦ by
          have hns : ¬∀ a : Fin z, (σ a).1 = (σ a).2 := fun hall ↦ hnot <| by
            rw [Finset.mem_image]
            exact ⟨fun a ↦ (σ a).1, Finset.mem_univ _, funext fun a ↦ Prod.ext rfl (hall a)⟩
          rw [hw₂_off σ hns, mul_zero]
      rw [← Finset.sum_subset (Finset.subset_univ _) hsub0,
        Finset.sum_image (fun _ _ _ _ h ↦ hdiag_inj h)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1; refine Finset.prod_congr rfl fun a _ ↦ ?_
      simp [diagEmb, foldedSingle_apply, Matrix.unistochastic_apply, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
    rw [← hV_sum]
    have h2ne : (2 : ℂ) ≠ 0 := by norm_num
    calc (Matrix.piKronecker (fun _ : Fin z ↦ foldedSingle hadamard2) *ᵥ w₂) (diagEmb j)
        = (2 : ℂ)⁻¹ * ((2 : ℂ) * (Matrix.piKronecker (fun _ : Fin z ↦
            foldedSingle hadamard2) *ᵥ w₂) (diagEmb j)) := by
            rw [← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]
      _ = (2 : ℂ)⁻¹ * ((μ / (m : ℂ)) * w₂ (diagEmb j)) := by rw [← hj]
      _ = (μ / (2 * m : ℂ)) * w₂ (diagEmb j) := by ring
  have hμ_ge : 1 ≤ ‖μ / (2 * m : ℂ)‖ := by
    rw [norm_div]
    have h2m : ‖(2 * m : ℂ)‖ = (2 : ℝ) * (m : ℝ) := by
      rw [show (2 * m : ℂ) = (((2 * m : ℕ) : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      push_cast; rfl
    rw [h2m, one_le_div (by positivity)]
    have h1 : ((2 * m : ℕ) : ℝ) = (2 : ℝ) * (m : ℝ) := by push_cast; rfl
    linarith
  obtain ⟨_, c, _, hφ_const⟩ :=
    hW₂_ds.eq_one_and_const_of_pos_mulVec hW₂_pos hφ_ne hφ_eig hμ_ge
  refine ⟨c, ?_⟩
  ext τ
  by_cases hτ : ∀ a : Fin z, (τ a).1 = (τ a).2
  · have hdiag_eq : τ = diagEmb (fun a ↦ (τ a).1) :=
      funext fun a ↦ Prod.ext rfl (hτ a).symm
    have h1 : w₂ τ = c := by rw [hdiag_eq]; simpa [φ] using congr_fun hφ_const _
    have hbul : bulletTensorVec 2 z τ = 1 := by
      rw [bulletTensorVec_apply]
      exact Finset.prod_eq_one fun a _ ↦ by simp [bulletVec_apply, hτ a]
    simp only [Pi.smul_apply, smul_eq_mul, h1, hbul, mul_one]
  · rw [hw₂_off τ hτ]
    have hnot := hτ; push Not at hnot; obtain ⟨a₀, ha₀⟩ := hnot
    have hbul : bulletTensorVec 2 z τ = 0 := by
      rw [bulletTensorVec_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ a₀) (by simp [bulletVec_apply, ha₀])
    simp only [Pi.smul_apply, smul_eq_mul, hbul, mul_zero]

/-- Shared sector-rigidity criterion: if `bp : ChargedBlockParams m` has `hadamard2` inner gates
and any trace-2 product of `(bp (α₀, β a)).2 (τ a).1` against `(bp (α₀, γ a)).2 (τ a).2` forces
`β = γ` and `(τ a).1 = (τ a).2` (at `α₀ = ⟨0, hm⟩`), then `leftTransferMatrix (genericBlockedGate
1 1 bp) z` admits no nonzero peripheral eigenvector in `ker P₁`. -/
theorem periph_sector_false_of_hadamard2_word_rigidity {m z : ℕ} (hm : 1 ≤ m)
    {bp : ChargedBlockParams m}
    (hbp1 : ∀ p : Fin m × Fin m, ((bp p).1 : Matrix (Fin 2) (Fin 2) ℂ) = hadamard2)
    (hrigid : z ≠ 0 → ∀ (β γ : Fin z → Fin m) (τ : Fin z → FoldedSite 2),
      ‖(((List.ofFn fun a : Fin z ↦
            ((bp (⟨0, hm⟩, β a)).2 (τ a).1 : Matrix (Fin 2) (Fin 2) ℂ)).prod *
          ((List.ofFn fun a : Fin z ↦
            ((bp (⟨0, hm⟩, γ a)).2 (τ a).2 : Matrix (Fin 2) (Fin 2) ℂ)).prod)ᴴ).trace)‖ = 2 →
      (∀ a : Fin z, β a = γ a ∧ (τ a).1 = (τ a).2))
    {μ : ℂ} {v : (Fin z → FoldedSite (2 * m)) → ℂ} (hv_ne : v ≠ 0)
    (hP₁v : Matrix.piKronecker (fun _ : Fin z ↦
        foldedDephase (rankTwoProj (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ))) *ᵥ v = 0)
    (hMv : leftTransferMatrix (genericBlockedGate 1 1 bp) z *ᵥ v = μ • v)
    (hμ : ((2 * m : ℕ) : ℝ) ≤ ‖μ‖) : False := by
  let P₁ := Matrix.piKronecker fun _ : Fin z ↦
    foldedDephase (rankTwoProj (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ))
  let M : Matrix (Fin z → FoldedSite (2 * m)) (Fin z → FoldedSite (2 * m)) ℂ :=
    leftTransferMatrix (genericBlockedGate 1 1 bp) z
  have hblocks : ∀ α β : Fin m, IsDualUnitary (leftDUGate (bp (α, β))) :=
    fun α β ↦ isDualUnitary_leftDUGate (bp (α, β))
  have hsum_sec := sum_leftSectorStringProj_mulVec v
  have hnot0 : ∃ β γ : Fin z → Fin m,
      leftSectorStringProj (rankTwoProj (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ)) β γ *ᵥ v ≠
        0 := by
    by_contra! hh; apply hv_ne; rw [← hsum_sec]
    exact Finset.sum_eq_zero fun β _ ↦ Finset.sum_eq_zero fun γ _ ↦ hh β γ
  obtain ⟨β, γ, hsec_ne⟩ := hnot0
  let Psec : Matrix (Fin z → FoldedSite (2 * m)) (Fin z → FoldedSite (2 * m)) ℂ :=
    leftSectorStringProj (rankTwoProj (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ)) β γ
  let w : (Fin z → FoldedSite (2 * m)) → ℂ := Psec *ᵥ v
  have hC := isChargedDualUnitary_blockedGate
    (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ) 1 hblocks
  have hw_sec : ∀ σ : Fin z → FoldedSite (2 * m),
      (¬∀ a : Fin z, ((chargeBasisEquiv m).symm (σ a).1).1 = β a ∧
          ((chargeBasisEquiv m).symm (σ a).2).1 = γ a) → w σ = 0 := fun σ hnot ↦ by
    simp only [w, Psec, Matrix.mulVec, dotProduct, leftSectorStringProj_rankTwoProj_one_apply]
    refine Finset.sum_eq_zero fun τ _ ↦ ?_
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hnot), zero_mul]
  have hw_P₁ : P₁ *ᵥ w = 0 := by
    dsimp only [w, P₁]
    rw [Matrix.mulVec_mulVec, comm_foldedDephase_leftSectorStringProj β γ,
      ← Matrix.mulVec_mulVec]
    change Psec *ᵥ (P₁ *ᵥ v) = 0
    rw [hP₁v, Matrix.mulVec_zero]
  have hT_comm : ∀ α₀ : Fin m, leftSectorTransferMatrix (genericBlockedGate 1 1 bp)
        (rankTwoProj 1) α₀ z * Psec =
      Psec * leftSectorTransferMatrix (genericBlockedGate 1 1 bp) (rankTwoProj 1) α₀ z := by
    intro α₀
    simpa only [genericBlockedGate_def] using
      leftSectorTransferMatrix_mul_leftSectorStringProj hC α₀ z β γ
  have hM_comm : M * Psec = Psec * M := by
    rw [show M = ∑ α₀ : Fin m, leftSectorTransferMatrix (genericBlockedGate 1 1 bp)
        (rankTwoProj 1) α₀ z from
      leftTransferMatrix_eq_sum_leftSectorTransferMatrix _ (isCompleteProjSet_rankTwoProj 1) z]
    rw [Matrix.sum_mul, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun α₀ _ ↦ hT_comm α₀
  have hw_eig : M *ᵥ w = μ • w := by
    calc M *ᵥ (Psec *ᵥ v) = (M * Psec) *ᵥ v := Matrix.mulVec_mulVec v M Psec
      _ = (Psec * M) *ᵥ v := by rw [hM_comm]
      _ = Psec *ᵥ (M *ᵥ v) := (Matrix.mulVec_mulVec v Psec M).symm
      _ = μ • (Psec *ᵥ v) := by rw [hMv, Matrix.mulVec_smul]
  have hsec_eig : ∀ α₀ : Fin m,
      leftSectorTransferMatrix (genericBlockedGate 1 1 bp) (rankTwoProj 1) α₀ z *ᵥ w =
        (μ / (m : ℂ)) • w := fun α₀ ↦ by
    have hw_eig' : leftTransferMatrix (blockedGate 1 1 fun α' β' ↦ leftDUGate (bp (α', β'))) z *ᵥ
        w = μ • w := by
      simpa only [M, genericBlockedGate_def] using hw_eig
    simpa only [genericBlockedGate_def] using
      leftSectorTransferMatrix_mulVec_of_eig hm hblocks hw_eig' hμ α₀
  have h_lifted : (w ∘ sectorEmbed z β γ) ≠ 0 := by
    intro h0; apply hsec_ne; ext σ
    by_cases hσ : ∀ a : Fin z, ((chargeBasisEquiv m).symm (σ a).1).1 = β a ∧
        ((chargeBasisEquiv m).symm (σ a).2).1 = γ a
    · have hσ_emb : σ = sectorEmbed z β γ (fun a ↦
          (((chargeBasisEquiv m).symm (σ a).1).2, ((chargeBasisEquiv m).symm (σ a).2).2)) := by
        ext a
        · dsimp only [sectorEmbed]
          rw [← (hσ a).1, Prod.mk.eta, Equiv.apply_symm_apply]
        · dsimp only [sectorEmbed]
          rw [← (hσ a).2, Prod.mk.eta, Equiv.apply_symm_apply]
      rw [hσ_emb]; exact congr_fun h0 _
    · exact hw_sec σ hσ
  have hm_pos' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hc_norm : ‖μ / (m : ℂ)‖ ≥ 2 := by
    rw [norm_div, Complex.norm_natCast]
    have h1 : (2 : ℝ) * (m : ℝ) ≤ ‖μ‖ := by
      have h' : ((2 * m : ℕ) : ℝ) = (2 : ℝ) * (m : ℝ) := by push_cast; rfl
      linarith
    exact (le_div_iff₀ hm_pos').mpr h1
  rcases eq_or_ne z 0 with rfl | hz_pos
  · have hw_eq : P₁ *ᵥ w = w := by
      ext σ; simp [P₁, Matrix.mulVec, dotProduct, Subsingleton.elim _ σ]
    rw [hw_P₁] at hw_eq; exact hsec_ne hw_eq.symm
  · set α₀ : Fin m := ⟨0, hm⟩
    let w₂ : (Fin z → FoldedSite 2) → ℂ := w ∘ sectorEmbed z β γ
    let V : Matrix (Fin z → FoldedSite 2) (Fin z → FoldedSite 2) ℂ :=
      Matrix.piKronecker fun _ : Fin z ↦ foldedSingle hadamard2
    have hV_unit : V ∈ Matrix.unitaryGroup (Fin z → FoldedSite 2) ℂ :=
      Matrix.piKronecker_mem_unitaryGroup fun _ ↦ foldedSingle_mem_unitaryGroup
        hadamard2_mem_unitaryGroup
    have hsec_eq : ∀ τ : Fin z → FoldedSite 2,
        (μ / (m : ℂ)) * w₂ τ =
          ((List.ofFn fun a : Fin z ↦
              ((bp (α₀, β a)).2 (τ a).1 : Matrix (Fin 2) (Fin 2) ℂ)).prod *
            ((List.ofFn fun a : Fin z ↦
              ((bp (α₀, γ a)).2 (τ a).2 : Matrix (Fin 2) (Fin 2) ℂ)).prod)ᴴ).trace *
            (V *ᵥ w₂) τ := fun τ ↦ by
      have h1 := congr_fun (hsec_eig α₀) (sectorEmbed z β γ τ)
      rw [Pi.smul_apply, smul_eq_mul] at h1
      change (μ / (m : ℂ)) * w (sectorEmbed z β γ τ) = _
      rw [← h1]
      have hsec_bp := leftSectorTransferMatrix_blockedGate_sector_eq bp z α₀ β γ w hw_sec τ
      have hV_eq : (Matrix.piKronecker fun a : Fin z ↦
          ((bp (α₀, β a)).1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
            ((bp (α₀, γ a)).1 : Matrix (Fin 2) (Fin 2) ℂ).map star) = V := by
        dsimp only [V]; congr 1; funext a; rw [foldedSingle_def, hbp1, hbp1]
      rw [hV_eq] at hsec_bp
      simpa only [genericBlockedGate_def] using hsec_bp
    have hnorm_sum : (∑ τ : Fin z → FoldedSite 2, ‖(V *ᵥ w₂) τ‖ ^ 2) =
        ∑ τ : Fin z → FoldedSite 2, ‖w₂ τ‖ ^ 2 := unitary_mulVec_sum_norm_sq hV_unit w₂
    have hW_mem : ∀ τ : Fin z → FoldedSite 2,
        (List.ofFn fun a : Fin z ↦
          ((bp (α₀, β a)).2 (τ a).1 : Matrix (Fin 2) (Fin 2) ℂ)).prod *
        ((List.ofFn fun a : Fin z ↦
          ((bp (α₀, γ a)).2 (τ a).2 : Matrix (Fin 2) (Fin 2) ℂ)).prod)ᴴ ∈
        Matrix.unitaryGroup (Fin 2) ℂ := fun τ ↦ by
      refine mul_mem (Submonoid.list_prod_mem _ fun M hM ↦ ?_) ?_
      · obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hM; exact ((bp _).2 _).2
      · rw [← Matrix.star_eq_conjTranspose]; refine Unitary.star_mem ?_
        refine Submonoid.list_prod_mem _ fun M hM ↦ ?_
        obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hM; exact ((bp _).2 _).2
    have htr_le : ∀ τ : Fin z → FoldedSite 2,
        ‖(((List.ofFn fun a : Fin z ↦
            ((bp (α₀, β a)).2 (τ a).1 : Matrix (Fin 2) (Fin 2) ℂ)).prod *
          ((List.ofFn fun a : Fin z ↦
            ((bp (α₀, γ a)).2 (τ a).2 :
              Matrix (Fin 2) (Fin 2) ℂ)).prod)ᴴ).trace)‖ ≤ 2 := fun τ ↦ by
      set W := (List.ofFn fun a : Fin z ↦
          ((bp (α₀, β a)).2 (τ a).1 : Matrix (Fin 2) (Fin 2) ℂ)).prod *
        ((List.ofFn fun a : Fin z ↦
          ((bp (α₀, γ a)).2 (τ a).2 : Matrix (Fin 2) (Fin 2) ℂ)).prod)ᴴ
      calc ‖W.trace‖ = ‖∑ i : Fin 2, W i i‖ := rfl
        _ ≤ ∑ i : Fin 2, ‖W i i‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin 2, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦
            entry_norm_bound_of_unitary (hW_mem τ) i i
        _ = 2 := by norm_num
    have hpt_le : ∀ τ : Fin z → FoldedSite 2,
        4 * ‖w₂ τ‖ ^ 2 ≤ 4 * ‖(V *ᵥ w₂) τ‖ ^ 2 := fun τ ↦ by
      have h1 : 4 * ‖w₂ τ‖ ^ 2 ≤ ‖μ / (m : ℂ)‖ ^ 2 * ‖w₂ τ‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith [hc_norm]) (sq_nonneg _)
      have htr_sq : ‖(((List.ofFn fun a : Fin z ↦
            ((bp (α₀, β a)).2 (τ a).1 : Matrix (Fin 2) (Fin 2) ℂ)).prod *
          ((List.ofFn fun a : Fin z ↦
            ((bp (α₀, γ a)).2 (τ a).2 :
              Matrix (Fin 2) (Fin 2) ℂ)).prod)ᴴ).trace)‖ ^ 2 ≤ 4 := by
        nlinarith [htr_le τ, norm_nonneg (((List.ofFn fun a : Fin z ↦
          ((bp (α₀, β a)).2 (τ a).1 : Matrix (Fin 2) (Fin 2) ℂ)).prod *
          ((List.ofFn fun a : Fin z ↦
            ((bp (α₀, γ a)).2 (τ a).2 :
              Matrix (Fin 2) (Fin 2) ℂ)).prod)ᴴ).trace)]
      have h3 : ‖(μ / (m : ℂ)) * w₂ τ‖ ^ 2 ≤ 4 * ‖(V *ᵥ w₂) τ‖ ^ 2 := by
        rw [hsec_eq τ, norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right htr_sq (sq_nonneg _)
      rw [norm_mul, mul_pow] at h3; linarith
    have hsum_eq : ∑ τ : Fin z → FoldedSite 2,
        (4 * ‖(V *ᵥ w₂) τ‖ ^ 2 - 4 * ‖w₂ τ‖ ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hnorm_sum, sub_self]
    have hτ_eq : ∀ τ : Fin z → FoldedSite 2,
        w₂ τ ≠ 0 → ‖(((List.ofFn fun a : Fin z ↦
            ((bp (α₀, β a)).2 (τ a).1 : Matrix (Fin 2) (Fin 2) ℂ)).prod *
          ((List.ofFn fun a : Fin z ↦
            ((bp (α₀, γ a)).2 (τ a).2 : Matrix (Fin 2) (Fin 2) ℂ)).prod)ᴴ).trace)‖ = 2 :=
      fun τ hwτ ↦ by
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun σ _ ↦ sub_nonneg.mpr (hpt_le σ)).mp
          hsum_eq τ (Finset.mem_univ τ)
        have hVw : ‖(V *ᵥ w₂) τ‖ ^ 2 = ‖w₂ τ‖ ^ 2 := by linarith
        have hw_pos : 0 < ‖w₂ τ‖ ^ 2 := sq_pos_iff.mpr (norm_ne_zero_iff.mpr hwτ)
        have hsq4 : 4 * ‖w₂ τ‖ ^ 2 ≤ ‖μ / (m : ℂ)‖ ^ 2 * ‖w₂ τ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (by nlinarith [hc_norm]) hw_pos.le
        have hle2 := htr_le τ
        have h' := congr_arg (fun t : ℂ ↦ ‖t‖ ^ 2) (hsec_eq τ)
        rw [norm_mul, mul_pow, norm_mul, mul_pow, hVw] at h'
        set trv := (((List.ofFn fun a : Fin z ↦
            ((bp (α₀, β a)).2 (τ a).1 : Matrix (Fin 2) (Fin 2) ℂ)).prod *
          ((List.ofFn fun a : Fin z ↦
            ((bp (α₀, γ a)).2 (τ a).2 : Matrix (Fin 2) (Fin 2) ℂ)).prod)ᴴ).trace)
        have hmul_eq : 4 * ‖w₂ τ‖ ^ 2 ≤ ‖trv‖ ^ 2 * ‖w₂ τ‖ ^ 2 := by
          calc 4 * ‖w₂ τ‖ ^ 2 ≤ ‖μ / (m : ℂ)‖ ^ 2 * ‖w₂ τ‖ ^ 2 := hsq4
            _ = ‖trv‖ ^ 2 * ‖w₂ τ‖ ^ 2 := by simpa [norm_mul, mul_pow] using h'
        have hsq_tr : 4 ≤ ‖trv‖ ^ 2 := le_of_mul_le_mul_right hmul_eq hw_pos
        nlinarith [norm_nonneg trv]
    have hdiag_w₂ : ∀ τ : Fin z → FoldedSite 2,
        w₂ τ ≠ 0 → (∀ a : Fin z, β a = γ a ∧ (τ a).1 = (τ a).2) := fun τ hwτ ↦
      hrigid hz_pos β γ τ (hτ_eq τ hwτ)
    obtain ⟨τ₀, hτ₀⟩ := Function.ne_iff.mp h_lifted
    have hβγ : β = γ := funext fun a ↦ (hdiag_w₂ τ₀ hτ₀ a).1
    subst hβγ
    have hw₂_off : ∀ τ : Fin z → FoldedSite 2, (¬∀ a : Fin z, (τ a).1 = (τ a).2) →
        w₂ τ = 0 := fun τ hnot ↦ by
      by_contra hwτ; exact hnot (fun a ↦ (hdiag_w₂ τ hwτ a).2)
    have htrace2 : ∀ τ : Fin z → FoldedSite 2, (∀ a : Fin z, (τ a).1 = (τ a).2) →
        (((List.ofFn fun a : Fin z ↦
            ((bp (α₀, β a)).2 (τ a).1 : Matrix (Fin 2) (Fin 2) ℂ)).prod *
          ((List.ofFn fun a : Fin z ↦
            ((bp (α₀, β a)).2 (τ a).2 : Matrix (Fin 2) (Fin 2) ℂ)).prod)ᴴ).trace) = 2 := by
      intro τ hτ
      have heq : (fun a : Fin z ↦ ((bp (α₀, β a)).2 (τ a).2 : Matrix (Fin 2) (Fin 2) ℂ)) =
          fun a : Fin z ↦ ((bp (α₀, β a)).2 (τ a).1 : Matrix (Fin 2) (Fin 2) ℂ) :=
        funext fun a ↦ by rw [hτ a]
      rw [heq]
      have hunit : (List.ofFn fun a : Fin z ↦
          ((bp (α₀, β a)).2 (τ a).1 : Matrix (Fin 2) (Fin 2) ℂ)).prod ∈
          Matrix.unitaryGroup (Fin 2) ℂ :=
        Submonoid.list_prod_mem _ fun M hM ↦ by
          obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hM; exact ((bp _).2 _).2
      have hUU : (List.ofFn fun a : Fin z ↦
          ((bp (α₀, β a)).2 (τ a).1 : Matrix (Fin 2) (Fin 2) ℂ)).prod *
          ((List.ofFn fun a : Fin z ↦
            ((bp (α₀, β a)).2 (τ a).1 : Matrix (Fin 2) (Fin 2) ℂ)).prod)ᴴ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hunit
      rw [hUU]; simp
    have hw₂_const := hadamard2_sector_eig_const hm hμ w₂ h_lifted hw₂_off fun τ hτ ↦ by
      rw [hsec_eq τ, htrace2 τ hτ]
    have hw_P₁_one := sectorEmbed_dephase_eq_one_iff β w hw_sec hw₂_const
    rw [hw_P₁] at hw_P₁_one; exact hsec_ne hw_P₁_one.symm

end Papers.arxiv_2408_16750
