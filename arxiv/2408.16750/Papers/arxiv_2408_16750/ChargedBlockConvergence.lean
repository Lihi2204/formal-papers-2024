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
public import Papers.arxiv_2408_16750.ChargedSectorWitness
public import Papers.arxiv_2408_16750.ChargedTransfer
public import Papers.arxiv_2408_16750.Defs
public import Papers.arxiv_2408_16750.QubitTransferGap
public import Papers.arxiv_2408_16750.TransferSpectrum

import PaperLib.Analysis.Matrix.HadamardProduct
import Mathlib.Analysis.Analytic.Basic
import Mathlib.GroupTheory.FreeGroup.Reduce
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.Topology.Instances.Matrix

/-!
# Almost-Sure Spectral Gap and Asymptotic Convergence for Charged Blocked Transfer Matrices

This module completes Appendix C (`\label{sec:app2}`, Eqs. (62)–(64)) of `arXiv:2408.16750v3`
under standard Lean axioms:

1. Deterministic left and right spectral-radius gap witnesses on `ChargedBlockParams m`, built
   from `periph_sector_false_of_hadamard2_word_rigidity` in `ChargedSectorWitness`.
2. Coordinatewise real-analytic nullity propagation over `genericChargedBlockMeasure m`.
3. `ae_spectralGap_leftTransferMatrix_genericBlockedGate`,
   `ae_spectralGap_rightTransferMatrix_genericBlockedGate`, and
   `ae_asymptotic_chargedBlockedTransferMatrix` simultaneously for all $z \in \mathbb{N}$
   (Eqs. (62)–(64)).

## Source correspondence

* Appendix C, Eqs. (53)–(64) of `arXiv:2408.16750v3`.
-/

public section

namespace Papers.arxiv_2408_16750

open Filter
open scoped ComplexOrder ENNReal Kronecker Matrix Matrix.Norms.L2Operator NNReal Topology

/-! ### 1. Deterministic Left and Right Spectral-Radius Witnesses -/

private lemma fin_two_cases' (j : Fin 2) : j = 0 ∨ j = 1 := by
  fin_cases j
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma list_ofFn_freeGroup_of_inj' {ι : Type*} {z : ℕ} {f g : Fin z → ι}
    (h : (List.ofFn fun a : Fin z ↦ FreeGroup.of (f a)).prod =
      (List.ofFn fun a : Fin z ↦ FreeGroup.of (g a)).prod) : f = g := by
  classical
  have hmk : ∀ (n : ℕ) (k : Fin n → ι),
      (List.ofFn fun a : Fin n ↦ FreeGroup.of (k a)).prod =
        FreeGroup.mk (List.ofFn fun a : Fin n ↦ (k a, true)) := fun n ↦ by
    induction n with
    | zero => intro _; simp [FreeGroup.one_eq_mk]
    | succ n ih => intro k; rw [List.ofFn_succ, List.prod_cons, ih (fun i ↦ k i.succ),
        FreeGroup.of, List.ofFn_succ, ← List.singleton_append, FreeGroup.mul_mk]; rfl
  have hred : ∀ (n : ℕ) (k : Fin n → ι),
      FreeGroup.reduce (List.ofFn fun a : Fin n ↦ (k a, true)) =
        List.ofFn fun a : Fin n ↦ (k a, true) := fun n ↦ by
    induction n with
    | zero => intro _; rfl
    | succ n ih => intro k; rw [List.ofFn_succ, FreeGroup.reduce.cons, ih (fun i ↦ k i.succ)]
                   cases n with | zero => simp | succ n => simp [List.ofFn_succ]
  have hw := congr_arg FreeGroup.toWord h
  rw [hmk z f, hmk z g, FreeGroup.toWord_mk, FreeGroup.toWord_mk, hred z f, hred z g] at hw
  have hmap : List.map (fun x ↦ (x, true)) (List.ofFn f) =
      List.map (fun x ↦ (x, true)) (List.ofFn g) := by
    rw [List.map_ofFn, List.map_ofFn]; exact hw
  exact List.ofFn_inj.mp (List.map_injective_iff.mpr (fun a b hab ↦ (Prod.mk.inj hab).1) hmap)

private noncomputable def chargedLeftWitness {m : ℕ} : ChargedBlockParams m :=
  let h := Matrix.UnitaryGroup.exists_lift_ne_smul_one (by decide : 2 ≤ 2) (Fin m × Fin m × Fin 2)
  let g := h.choose
  fun (α, β) ↦ (⟨hadamard2, hadamard2_mem_unitaryGroup⟩, ![g (α, β, 0), g (α, β, 1)])

private lemma chargedLeftWitness_periph_sector_false {m z : ℕ} (hm : 1 ≤ m)
    {μ : ℂ} {v : (Fin z → FoldedSite (2 * m)) → ℂ} (hv_ne : v ≠ 0)
    (hP₁v : Matrix.piKronecker (fun _ : Fin z ↦
        foldedDephase (rankTwoProj (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ))) *ᵥ v = 0)
    (hMv : leftTransferMatrix (genericBlockedGate 1 1 (chargedLeftWitness (m := m))) z *ᵥ v =
      μ • v)
    (hμ : ((2 * m : ℕ) : ℝ) ≤ ‖μ‖) : False := by
  refine periph_sector_false_of_hadamard2_word_rigidity hm (bp := chargedLeftWitness (m := m))
    (fun _ ↦ rfl) (fun _ β γ τ htr ↦ ?_) hv_ne hP₁v hMv hμ
  set α₀ : Fin m := ⟨0, hm⟩
  let bp : ChargedBlockParams m := chargedLeftWitness
  have hW_mem :
      (List.ofFn fun a : Fin z ↦
        ((bp (α₀, β a)).2 (τ a).1 : Matrix (Fin 2) (Fin 2) ℂ)).prod *
      ((List.ofFn fun a : Fin z ↦
        ((bp (α₀, γ a)).2 (τ a).2 : Matrix (Fin 2) (Fin 2) ℂ)).prod)ᴴ ∈
      Matrix.unitaryGroup (Fin 2) ℂ := by
    refine mul_mem (Submonoid.list_prod_mem _ fun M hM ↦ ?_) ?_
    · obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hM; exact ((bp _).2 _).2
    · rw [← Matrix.star_eq_conjTranspose]; refine Unitary.star_mem ?_
      refine Submonoid.list_prod_mem _ fun M hM ↦ ?_
      obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hM; exact ((bp _).2 _).2
  have hfree_g := (Matrix.UnitaryGroup.exists_lift_ne_smul_one (by decide : 2 ≤ 2)
    (Fin m × Fin m × Fin 2)).choose_spec
  let g := (Matrix.UnitaryGroup.exists_lift_ne_smul_one (by decide : 2 ≤ 2)
    (Fin m × Fin m × Fin 2)).choose
  obtain ⟨c, _, hcW⟩ := unitary_trace_two_eq_smul_one hW_mem htr
  let f₁ : Fin z → Fin m × Fin m × Fin 2 := fun a ↦ (α₀, β a, (τ a).1)
  let f₂ : Fin z → Fin m × Fin m × Fin 2 := fun a ↦ (α₀, γ a, (τ a).2)
  let w₁ : FreeGroup (Fin m × Fin m × Fin 2) :=
    (List.ofFn fun a : Fin z ↦ FreeGroup.of (f₁ a)).prod
  let w₂' : FreeGroup (Fin m × Fin m × Fin 2) :=
    (List.ofFn fun a : Fin z ↦ FreeGroup.of (f₂ a)).prod
  have hcoe1 : ∀ (n : ℕ) (f : Fin n → Fin m × Fin m × Fin 2),
      ((FreeGroup.lift g (List.ofFn fun a : Fin n ↦ FreeGroup.of (f a)).prod :
          Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
        (List.ofFn fun a : Fin n ↦ (g (f a) : Matrix (Fin 2) (Fin 2) ℂ)).prod := by
    intro n; induction n with
    | zero => intro _; simp
    | succ n ihn =>
      intro f; rw [List.ofFn_succ, List.prod_cons, map_mul, Submonoid.coe_mul,
        List.ofFn_succ, List.prod_cons, ihn (fun i ↦ f i.succ)]; simp
  have hbp_g : ∀ (β' : Fin m) (j : Fin 2), (bp (α₀, β')).2 j = g (α₀, β', j) :=
    fun β' j ↦ by fin_cases j <;> rfl
  have hcoe1' : ∀ f : Fin z → Fin m × Fin m × Fin 2,
      ((FreeGroup.lift g (List.ofFn fun a : Fin z ↦ FreeGroup.of (f a)).prod :
          Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
        (List.ofFn fun a : Fin z ↦ (g (f a) : Matrix (Fin 2) (Fin 2) ℂ)).prod := hcoe1 z
  have hinv2 : ((FreeGroup.lift g w₂'⁻¹ : Matrix.unitaryGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) =
      ((List.ofFn fun a : Fin z ↦ (g (f₂ a) : Matrix (Fin 2) (Fin 2) ℂ)).prod)ᴴ := by
    rw [map_inv, Matrix.UnitaryGroup.inv_val, Matrix.star_eq_conjTranspose]
    exact congrArg Matrix.conjTranspose (hcoe1' f₂)
  have hlift_eq : ((FreeGroup.lift g (w₁ * w₂'⁻¹) : Matrix.unitaryGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) = c • 1 := by
    rw [map_mul, Submonoid.coe_mul, hcoe1' f₁, hinv2]
    simpa only [f₁, f₂, hbp_g] using hcW
  have hw12 : w₁ = w₂' := by
    by_contra hne
    exact hfree_g (w₁ * w₂'⁻¹) (fun h ↦ hne (mul_inv_eq_one.mp h)) ⟨c, hlift_eq⟩
  have hinj : f₁ = f₂ := list_ofFn_freeGroup_of_inj' hw12
  intro a; have ha := congr_fun hinj a
  exact ⟨congr_arg Prod.fst (congr_arg Prod.snd ha),
    congr_arg Prod.snd (congr_arg Prod.snd ha)⟩

private lemma spectralRadius_leftTransferMatrix_chargedWitness_lt {m : ℕ} (hm : 1 ≤ m) (z : ℕ) :
    let P₁ := Matrix.piKronecker fun _ : Fin z ↦
      foldedDephase (rankTwoProj (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ))
    spectralRadius ℂ (leftTransferMatrix
        (genericBlockedGate 1 1 (chargedLeftWitness (m := m))) z -
      ((2 * m : ℕ) : ℂ) • P₁) < ENNReal.ofReal ((2 * m : ℕ) : ℝ) := by
  intro P₁
  let bp : ChargedBlockParams m := chargedLeftWitness
  let M : Matrix (Fin z → FoldedSite (2 * m)) (Fin z → FoldedSite (2 * m)) ℂ :=
    leftTransferMatrix (genericBlockedGate 1 1 bp) z
  have hP₁_proj := piKronecker_foldedDephase_proj (isCompleteProjSet_rankTwoProj
    (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ)) z
  have hMP : M * P₁ = ((2 * m : ℕ) : ℂ) • P₁ ∧ P₁ * M = ((2 * m : ℕ) : ℂ) • P₁ := by
    simpa only [M, P₁, genericBlockedGate_def] using leftTransferMatrix_blockedGate_mul_dephase
      (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ) 1
      (fun α β ↦ isDualUnitary_leftDUGate (bp (α, β))) z
  have hm_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
  change spectralRadius ℂ (M - ((2 * m : ℕ) : ℂ) • P₁) < ENNReal.ofReal ((2 * m : ℕ) : ℝ)
  have hno_periph : ∀ (μ : ℂ) (v : (Fin z → FoldedSite (2 * m)) → ℂ),
      v ≠ 0 → (M - ((2 * m : ℕ) : ℂ) • P₁) *ᵥ v = μ • v →
      ((2 * m : ℕ) : ℝ) ≤ ‖μ‖ → False := by
    intro μ v hv_ne hRv hμ
    have hP₁v : P₁ *ᵥ v = 0 := by
      have hμ_ne0 : μ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hμ; linarith
      have hmul : P₁ *ᵥ ((M - ((2 * m : ℕ) : ℂ) • P₁) *ᵥ v) = 0 := by
        have hPR : P₁ * (M - ((2 * m : ℕ) : ℂ) • P₁) = 0 := by
          rw [Matrix.mul_sub, hMP.2, Matrix.mul_smul, hP₁_proj.1, sub_self]
        rw [Matrix.mulVec_mulVec, hPR, Matrix.zero_mulVec]
      rw [hRv, Matrix.mulVec_smul, smul_eq_zero] at hmul
      exact hmul.resolve_left hμ_ne0
    have hMv : M *ᵥ v = μ • v := by
      have h1 : M *ᵥ v = (M - ((2 * m : ℕ) : ℂ) • P₁) *ᵥ v + (((2 * m : ℕ) : ℂ) • P₁) *ᵥ v := by
        rw [Matrix.sub_mulVec, sub_add_cancel]
      rw [h1, hRv, Matrix.smul_mulVec, hP₁v, smul_zero, add_zero]
    exact chargedLeftWitness_periph_sector_false hm hv_ne hP₁v hMv hμ
  rcases isEmpty_or_nonempty (Fin z → FoldedSite (2 * m)) with hE | hNE
  · rw [Subsingleton.elim (M - ((2 * m : ℕ) : ℂ) • P₁) 0, spectrum.spectralRadius_zero]
    exact ENNReal.ofReal_pos.mpr hm_pos
  · rw [ENNReal.ofReal_eq_coe_nnreal hm_pos.le]
    refine spectrum.spectralRadius_lt_of_forall_lt _ fun μ hμ ↦ ?_
    rw [← NNReal.coe_lt_coe, coe_nnNorm]
    by_contra! hle
    obtain ⟨v, hv_ne, hRv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
    exact hno_periph μ v hv_ne hRv hle

private lemma conj_unitary_spectralRadius_eq {N : Type*} [Fintype N] [DecidableEq N]
    {K A B : Matrix N N ℂ} (hK : K ∈ Matrix.unitaryGroup N ℂ) (hconj : Kᴴ * A * K = B) :
    spectralRadius ℂ A = spectralRadius ℂ B := by
  have hKH : Kᴴ * K = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hK
  have hspec : spectrum ℂ A = spectrum ℂ B := by
    ext μ; simp only [spectrum.mem_iff]; rw [← hconj]
    have hcs : algebraMap ℂ _ μ - Kᴴ * A * K = Kᴴ * (algebraMap ℂ _ μ - A) * K := by
      calc algebraMap ℂ _ μ - Kᴴ * A * K
          = Kᴴ * (μ • (1 : Matrix N N ℂ)) * K - Kᴴ * A * K := by
            rw [Matrix.mul_smul, Matrix.mul_one, smul_mul_assoc, hKH]
            simp [Algebra.algebraMap_eq_smul_one]
        _ = Kᴴ * (algebraMap ℂ _ μ - A) * K := by
            rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_sub, Matrix.sub_mul]
    rw [hcs]
    have hKd : IsUnit K.det := Matrix.UnitaryGroup.det_isUnit ⟨K, hK⟩
    have hKHd : IsUnit (Kᴴ).det := by rw [Matrix.det_conjTranspose]; exact hKd.map (starRingEnd ℂ)
    constructor
    · intro hnot hu; apply hnot
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, Matrix.det_mul] at hu
      exact (Matrix.isUnit_iff_isUnit_det _).mpr ((IsUnit.mul_iff.mp (IsUnit.mul_iff.mp hu).1).2)
    · intro hnot hu; apply hnot
      rw [Matrix.isUnit_iff_isUnit_det] at hu ⊢; rw [Matrix.det_mul, Matrix.det_mul]
      exact (hKHd.mul hu).mul hKd
  simp [spectralRadius_eq_of_unital, hspec]

private lemma diag_one_exp_mem_unitaryGroup (z : ℂ) (hz : ‖z‖ = 1) :
    Matrix.diagonal ![1, z] ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  have hzz : z * (starRingEnd ℂ) z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
  ext i j; fin_cases i <;> fin_cases j <;> simp [hzz]

private noncomputable def chargedRightWitness {m : ℕ} : ChargedBlockParams m :=
  let h := Matrix.UnitaryGroup.exists_diagonal_exp_lift_ne_smul_one
  let φ := h.choose
  let d_w := h.choose_spec.choose
  let v_w := h.choose_spec.choose_spec.choose
  let s : Fin m × Fin m ≃ Fin (m * m) := finProdFinEquiv
  have hD_norm : ‖Complex.exp (-(φ * Complex.I))‖ = 1 := by
    rw [show -(φ * Complex.I) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (-φ)
  fun p ↦
    (v_w ^ ((s p : ℕ) + 1) * d_w * (v_w ^ ((s p : ℕ) + 1))⁻¹,
      ![⟨hadamard2, hadamard2_mem_unitaryGroup⟩,
        ⟨hadamard2 * Matrix.diagonal ![1, Complex.exp (-(φ * Complex.I))],
          mul_mem hadamard2_mem_unitaryGroup (diag_one_exp_mem_unitaryGroup _ hD_norm)⟩])

private lemma rightDUGate_diag_refl (v W : Matrix.unitaryGroup (Fin 2) ℂ) (z₀ z₁ : ℂ)
    (hz₀ : ‖z₀‖ = 1) (hz₁ : ‖z₁‖ = 1)
    (u : Fin 2 → Matrix.unitaryGroup (Fin 2) ℂ)
    (hu0 : (u 0 : Matrix (Fin 2) (Fin 2) ℂ) = (W : Matrix (Fin 2) (Fin 2) ℂ))
    (hu1 : (u 1 : Matrix (Fin 2) (Fin 2) ℂ) =
      (W : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal ![z₀, z₁]) :
    let p' : DUParams 2 :=
      (1, ![⟨Matrix.diagonal ![1, z₀] * (v : Matrix (Fin 2) (Fin 2) ℂ),
          mul_mem (diag_one_exp_mem_unitaryGroup z₀ hz₀) v.2⟩,
        ⟨Matrix.diagonal ![1, z₁] * (v : Matrix (Fin 2) (Fin 2) ℂ),
          mul_mem (diag_one_exp_mem_unitaryGroup z₁ hz₁) v.2⟩])
    swapGate 2 * leftDUGate (v, u) * swapGate 2 =
      ((W : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ 1) * leftDUGate p' := by
  intro p'; rw [← rightDUGate_def]; ext ⟨a, b⟩ ⟨c, e⟩
  rw [rightDUGate_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  have hrhs : (∑ k : Fin 2, ∑ r : Fin 2,
      ((W : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) (a, b) (k, r) *
        leftDUGate p' (k, r) (c, e)) =
      ∑ k : Fin 2, (W : Matrix (Fin 2) (Fin 2) ℂ) a k * leftDUGate p' (k, b) (c, e) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single b (fun r _ hr ↦ by simp [Matrix.kroneckerMap_apply, Ne.symm hr])
      (by simp)]
    simp [Matrix.kroneckerMap_apply]
  rw [hrhs]; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e <;>
    simp [hu0, hu1, Matrix.mul_apply, Fin.sum_univ_two, leftDUGate_apply, Matrix.one_apply, p']
      <;> ring

private noncomputable def chargedRightEffParams {m : ℕ} : ChargedBlockParams m :=
  let h := Matrix.UnitaryGroup.exists_diagonal_exp_lift_ne_smul_one
  let φ := h.choose
  let d_w := h.choose_spec.choose
  let v_w := h.choose_spec.choose_spec.choose
  let ζ : ℂ := Complex.exp (-(φ * Complex.I))
  have hD_norm : ‖ζ‖ = 1 := by
    rw [show ζ = Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) by simp [ζ]]
    exact Complex.norm_exp_ofReal_mul_I (-φ)
  fun (β, α) ↦
    (⟨hadamard2, hadamard2_mem_unitaryGroup⟩,
      ![v_w ^ ((finProdFinEquiv (α, β) : ℕ) + 1) * d_w *
          (v_w ^ ((finProdFinEquiv (α, β) : ℕ) + 1))⁻¹,
        ⟨Matrix.diagonal ![1, ζ] *
            ((v_w ^ ((finProdFinEquiv (α, β) : ℕ) + 1) * d_w *
              (v_w ^ ((finProdFinEquiv (α, β) : ℕ) + 1))⁻¹ :
              Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ),
          mul_mem (diag_one_exp_mem_unitaryGroup ζ hD_norm)
            (v_w ^ ((finProdFinEquiv (α, β) : ℕ) + 1) * d_w *
              (v_w ^ ((finProdFinEquiv (α, β) : ℕ) + 1))⁻¹).2⟩])

private lemma chargedRightEff_periph_sector_false {m z : ℕ} (hm : 1 ≤ m)
    {μ : ℂ} {v : (Fin z → FoldedSite (2 * m)) → ℂ} (hv_ne : v ≠ 0)
    (hP₁v : Matrix.piKronecker (fun _ : Fin z ↦
        foldedDephase (rankTwoProj (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ))) *ᵥ v = 0)
    (hMv : leftTransferMatrix (genericBlockedGate 1 1 (chargedRightEffParams (m := m))) z *ᵥ v =
      μ • v)
    (hμ : ((2 * m : ℕ) : ℝ) ≤ ‖μ‖) : False := by
  refine periph_sector_false_of_hadamard2_word_rigidity hm (bp := chargedRightEffParams (m := m))
    (fun _ ↦ rfl) (fun _ β γ τ htr ↦ ?_) hv_ne hP₁v hMv hμ
  set α₀ : Fin m := ⟨0, hm⟩
  let bp : ChargedBlockParams m := chargedRightEffParams
  have hW_mem :
      (List.ofFn fun a : Fin z ↦
        ((bp (α₀, β a)).2 (τ a).1 : Matrix (Fin 2) (Fin 2) ℂ)).prod *
      ((List.ofFn fun a : Fin z ↦
        ((bp (α₀, γ a)).2 (τ a).2 : Matrix (Fin 2) (Fin 2) ℂ)).prod)ᴴ ∈
      Matrix.unitaryGroup (Fin 2) ℂ := by
    refine mul_mem (Submonoid.list_prod_mem _ fun M hM ↦ ?_) ?_
    · obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hM; exact ((bp _).2 _).2
    · rw [← Matrix.star_eq_conjTranspose]; refine Unitary.star_mem ?_
      refine Submonoid.list_prod_mem _ fun M hM ↦ ?_
      obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hM; exact ((bp _).2 _).2
  have hspec := Matrix.UnitaryGroup.exists_diagonal_exp_lift_ne_smul_one.choose_spec
  set φ := Matrix.UnitaryGroup.exists_diagonal_exp_lift_ne_smul_one.choose
  set d_w := hspec.choose; set v_w := hspec.choose_spec.choose
  have hdw_coe : (d_w : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![Complex.exp (φ * Complex.I), 1] := hspec.choose_spec.choose_spec.1
  have hfree_base : ∀ w : FreeGroup (Fin 2), w ≠ 1 → ¬∃ c : ℂ,
      ((FreeGroup.lift ![d_w, v_w] w : Matrix.unitaryGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) = c • 1 := hspec.choose_spec.choose_spec.2.1
  let ζ : ℂ := Complex.exp (-(φ * Complex.I))
  have hD_eq : Matrix.diagonal ![1, ζ] = ζ • (d_w : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hdw_coe]; ext i j; fin_cases i <;> fin_cases j <;> simp [ζ, ← Complex.exp_add]
  have hprod_rep : ∀ (β' : Fin z → Fin m) (j : Fin z → Fin 2), ∃ αc : ℂ, αc ≠ 0 ∧
      (List.ofFn fun a : Fin z ↦
        ((bp (α₀, β' a)).2 (j a) : Matrix (Fin 2) (Fin 2) ℂ)).prod =
        αc • ((FreeGroup.lift ![d_w, v_w]
          (List.ofFn fun a : Fin z ↦
            (if j a == 1 then FreeGroup.of (0 : Fin 2) else 1) *
              (FreeGroup.of (1 : Fin 2)) ^ ((finProdFinEquiv (β' a, α₀) : ℕ) + 1) *
              FreeGroup.of (0 : Fin 2) *
              ((FreeGroup.of (1 : Fin 2)) ^ ((finProdFinEquiv (β' a, α₀) : ℕ) + 1))⁻¹).prod :
            Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro β' j
    have hind : ∀ (n : ℕ) (b' : Fin n → Fin m) (k' : Fin n → Fin 2), ∃ αc : ℂ, αc ≠ 0 ∧
        (List.ofFn fun a : Fin n ↦
          ((bp (α₀, b' a)).2 (k' a) : Matrix (Fin 2) (Fin 2) ℂ)).prod =
          αc • ((FreeGroup.lift ![d_w, v_w]
            (List.ofFn fun a : Fin n ↦
              (if k' a == 1 then FreeGroup.of (0 : Fin 2) else 1) *
                (FreeGroup.of (1 : Fin 2)) ^ ((finProdFinEquiv (b' a, α₀) : ℕ) + 1) *
                FreeGroup.of (0 : Fin 2) *
                ((FreeGroup.of (1 : Fin 2)) ^ ((finProdFinEquiv (b' a, α₀) : ℕ) + 1))⁻¹).prod :
              Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
      intro n; induction n with
      | zero => intro _ _; exact ⟨1, one_ne_zero, by simp⟩
      | succ n ihn =>
        intro b' k'; obtain ⟨α', hα', ih'⟩ := ihn (fun i ↦ b' i.succ) (fun i ↦ k' i.succ)
        rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, map_mul,
          Submonoid.coe_mul, ih', Matrix.mul_smul]
        set s₀ : ℕ := (finProdFinEquiv (b' 0, α₀) : ℕ)
        have hlift0 : ((FreeGroup.lift ![d_w, v_w]
            ((if k' 0 == 1 then FreeGroup.of (0 : Fin 2) else 1) *
              (FreeGroup.of (1 : Fin 2)) ^ (s₀ + 1) * FreeGroup.of (0 : Fin 2) *
              ((FreeGroup.of (1 : Fin 2)) ^ (s₀ + 1))⁻¹) :
              Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
            (if k' 0 == 1 then (d_w : Matrix (Fin 2) (Fin 2) ℂ) else 1) *
              ((v_w ^ (s₀ + 1) * d_w * (v_w ^ (s₀ + 1))⁻¹ :
                Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
          simp only [map_mul, map_pow, map_inv, FreeGroup.lift_apply_of,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          cases hk0 : (k' 0 == 1) <;>
            simp [Submonoid.coe_mul, Matrix.mul_assoc]
        have h0 : ∃ c₀ : ℂ, c₀ ≠ 0 ∧
            ((bp (α₀, b' 0)).2 (k' 0) : Matrix (Fin 2) (Fin 2) ℂ) =
              c₀ • ((FreeGroup.lift ![d_w, v_w]
                ((if k' 0 == 1 then FreeGroup.of (0 : Fin 2) else 1) *
                  (FreeGroup.of (1 : Fin 2)) ^ (s₀ + 1) * FreeGroup.of (0 : Fin 2) *
                  ((FreeGroup.of (1 : Fin 2)) ^ (s₀ + 1))⁻¹) :
                  Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
          rw [hlift0]
          have hconj_eq :
              ((v_w ^ (s₀ + 1) * d_w * (v_w ^ (s₀ + 1))⁻¹ : Matrix.unitaryGroup (Fin 2) ℂ) :
                Matrix (Fin 2) (Fin 2) ℂ) =
              ((bp (α₀, b' 0)).2 0 : Matrix (Fin 2) (Fin 2) ℂ) := by
            rfl
          rcases (by omega : (k' 0).1 = 0 ∨ (k' 0).1 = 1) with hk | hk
          · have hkeq : k' 0 = 0 := Fin.ext hk
            refine ⟨1, one_ne_zero, ?_⟩
            rw [hkeq, hconj_eq]; simp
          · have hkeq : k' 0 = 1 := Fin.ext hk
            refine ⟨ζ, Complex.exp_ne_zero _, ?_⟩
            have h1 : ((bp (α₀, b' 0)).2 1 : Matrix (Fin 2) (Fin 2) ℂ) =
                Matrix.diagonal ![1, ζ] * ((bp (α₀, b' 0)).2 0 : Matrix (Fin 2) (Fin 2) ℂ) := by
              rfl
            rw [hkeq, h1, hD_eq, smul_mul_assoc, hconj_eq]; simp
        obtain ⟨c₀, hc₀, h0_eq⟩ := h0
        exact ⟨α' * c₀, mul_ne_zero hα' hc₀, by rw [h0_eq, smul_mul_assoc, smul_smul]⟩
    exact hind z β' j
  obtain ⟨c, _, hcW⟩ := unitary_trace_two_eq_smul_one hW_mem htr
  obtain ⟨α₁, hα₁, hP₁_eq⟩ := hprod_rep β (fun a ↦ (τ a).1)
  obtain ⟨α₂, hα₂, hP₂_eq⟩ := hprod_rep γ (fun a ↦ (τ a).2)
  let e₁ : Fin z → Bool := fun a ↦ (τ a).1 == 1
  let e₂ : Fin z → Bool := fun a ↦ (τ a).2 == 1
  let s₁ : Fin z → ℕ := fun a ↦ finProdFinEquiv (β a, α₀)
  let s₂ : Fin z → ℕ := fun a ↦ finProdFinEquiv (γ a, α₀)
  let w₁ : FreeGroup (Fin 2) := (List.ofFn fun a : Fin z ↦
    (if e₁ a then FreeGroup.of (0 : Fin 2) else 1) *
      (FreeGroup.of (1 : Fin 2)) ^ (s₁ a + 1) * FreeGroup.of (0 : Fin 2) *
      ((FreeGroup.of (1 : Fin 2)) ^ (s₁ a + 1))⁻¹).prod
  let w₂' : FreeGroup (Fin 2) := (List.ofFn fun a : Fin z ↦
    (if e₂ a then FreeGroup.of (0 : Fin 2) else 1) *
      (FreeGroup.of (1 : Fin 2)) ^ (s₂ a + 1) * FreeGroup.of (0 : Fin 2) *
      ((FreeGroup.of (1 : Fin 2)) ^ (s₂ a + 1))⁻¹).prod
  have hP₂H : ((List.ofFn fun a : Fin z ↦
      ((bp (α₀, γ a)).2 (τ a).2 : Matrix (Fin 2) (Fin 2) ℂ)).prod)ᴴ =
      star α₂ • ((FreeGroup.lift ![d_w, v_w] w₂'⁻¹ : Matrix.unitaryGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hP₂_eq, Matrix.conjTranspose_smul, map_inv, Matrix.UnitaryGroup.inv_val,
      ← Matrix.star_eq_conjTranspose]
  change (List.ofFn fun a : Fin z ↦
      ((bp (α₀, β a)).2 (τ a).1 : Matrix (Fin 2) (Fin 2) ℂ)).prod *
    ((List.ofFn fun a : Fin z ↦
      ((bp (α₀, γ a)).2 (τ a).2 : Matrix (Fin 2) (Fin 2) ℂ)).prod)ᴴ = c • 1 at hcW
  rw [hP₁_eq, hP₂H, smul_mul_assoc, Matrix.mul_smul, smul_smul, ← Submonoid.coe_mul,
    ← map_mul] at hcW
  have hprod_ne : α₁ * star α₂ ≠ 0 := mul_ne_zero hα₁ (star_ne_zero.mpr hα₂)
  have hw_eq : w₁ = w₂' := by
    by_contra hne
    have hsc : ((FreeGroup.lift ![d_w, v_w] (w₁ * w₂'⁻¹) : Matrix.unitaryGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) = ((α₁ * star α₂)⁻¹ * c) • 1 := by
      calc _ = (α₁ * star α₂)⁻¹ • ((α₁ * star α₂) • ((FreeGroup.lift ![d_w, v_w]
            (w₁ * w₂'⁻¹) : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)) := by
              rw [smul_smul, inv_mul_cancel₀ hprod_ne, one_smul]
        _ = ((α₁ * star α₂)⁻¹ * c) • 1 := by rw [hcW, smul_smul]
    exact hfree_base (w₁ * w₂'⁻¹) (fun h ↦ hne (mul_inv_eq_one.mp h)) ⟨_, hsc⟩
  obtain ⟨he_eq, hs_eq⟩ := freeSemigroup_exp_word_inj z e₁ e₂ s₁ s₂ hw_eq
  intro a
  have hsa := finProdFinEquiv.injective (Fin.ext (congr_fun hs_eq a))
  have hea := congr_fun he_eq a
  have hτa : (τ a).1 = (τ a).2 := by
    rcases fin_two_cases' (τ a).1 with h1 | h1 <;> rcases fin_two_cases' (τ a).2 with h2 | h2
    · rw [h1, h2]
    · simp [e₁, e₂, h1, h2] at hea
    · simp [e₁, e₂, h1, h2] at hea
    · rw [h1, h2]
  exact ⟨(Prod.mk.inj hsa).1, hτa⟩

private noncomputable def chargedWBlock (m : ℕ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
  Matrix.of fun p q ↦
    let p' := (chargeBasisEquiv m).symm p
    let q' := (chargeBasisEquiv m).symm q
    if p'.1 = q'.1 then hadamard2 p'.2 q'.2 else 0

private lemma chargedWBlock_mem_unitaryGroup (m : ℕ) :
    chargedWBlock m ∈ Matrix.unitaryGroup (Fin (2 * m)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext p q
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, chargedWBlock]
  rw [← (chargeBasisEquiv m).sum_comp, Fintype.sum_prod_type]
  simp_rw [Equiv.symm_apply_apply]
  rcases hp : (chargeBasisEquiv m).symm p with ⟨α₁, j₁⟩
  rcases hq : (chargeBasisEquiv m).symm q with ⟨α₂, j₂⟩
  by_cases hα : α₁ = α₂
  · subst hα
    rw [Finset.sum_eq_single α₁ (fun γ _ hγ ↦ Finset.sum_eq_zero fun _ _ ↦ by
      simp [hγ.symm]) (by simp)]
    have hhad := Matrix.mem_unitaryGroup_iff.mp hadamard2_mem_unitaryGroup
    rw [Matrix.star_eq_conjTranspose] at hhad
    have hij := congr_fun (congr_fun hhad j₁) j₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hij
    have hpq_eq : (p = q) ↔ (j₁ = j₂) := by
      constructor
      · intro h; subst h; rw [hp] at hq; exact (Prod.mk.inj hq).2
      · intro h; apply (chargeBasisEquiv m).symm.injective; rw [hp, hq, h]
    simpa [Matrix.one_apply, hpq_eq] using hij
  · rw [Matrix.one_apply_ne (fun h ↦ hα (by rw [← h, hp] at hq; exact (Prod.mk.inj hq).1))]
    refine Finset.sum_eq_zero fun γ _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
    by_cases h1 : α₁ = γ
    · subst h1; simp [Ne.symm hα]
    · simp [h1]

private lemma foldedDephase_rankTwoProj_one_comm_chargedWBlock (m : ℕ) :
    (foldedSingle (chargedWBlock m))ᴴ *
        foldedDephase (rankTwoProj (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ)) *
        foldedSingle (chargedWBlock m) =
      foldedDephase (rankTwoProj (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ)) := by
  have hcomm : foldedDephase (rankTwoProj (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ)) *
      foldedSingle (chargedWBlock m) =
      foldedSingle (chargedWBlock m) *
        foldedDephase (rankTwoProj (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ)) := by
    ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, foldedDephase_rankTwoProj_one_apply,
      foldedSingle_apply, chargedWBlock, Matrix.of_apply]
    rcases hp1 : (chargeBasisEquiv m).symm p₁ with ⟨α₁, j₁⟩
    rcases hp2 : (chargeBasisEquiv m).symm p₂ with ⟨α₂, j₂⟩
    rcases hq1 : (chargeBasisEquiv m).symm q₁ with ⟨β₁, k₁⟩
    rcases hq2 : (chargeBasisEquiv m).symm q₂ with ⟨β₂, k₂⟩
    rw [← (chargeBasisEquiv m).sum_comp, Fintype.sum_prod_type]
    simp_rw [← (chargeBasisEquiv m).sum_comp, Fintype.sum_prod_type, Equiv.symm_apply_apply]
    have hhad_col : ∀ k₁ k₂ : Fin 2,
        (∑ l : Fin 2, hadamard2 l k₁ * star (hadamard2 l k₂)) = if k₁ = k₂ then 1 else 0 := by
      have hhad := Matrix.mem_unitaryGroup_iff'.mp hadamard2_mem_unitaryGroup
      rw [Matrix.star_eq_conjTranspose] at hhad
      intro k₁ k₂
      have h := congr_fun (congr_fun hhad k₂) k₁
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm,
        mul_comm] using h
    have hhad_row : ∀ j₁ j₂ : Fin 2,
        (∑ l : Fin 2, hadamard2 j₁ l * star (hadamard2 j₂ l)) = if j₁ = j₂ then 1 else 0 := by
      have hhad := Matrix.mem_unitaryGroup_iff.mp hadamard2_mem_unitaryGroup
      rw [Matrix.star_eq_conjTranspose] at hhad
      intro j₁ j₂
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
        congr_fun (congr_fun hhad j₁) j₂
    have hl : (∑ γ₁ : Fin m, ∑ l₁ : Fin 2, ∑ γ₂ : Fin m, ∑ l₂ : Fin 2,
        (if p₁ = p₂ ∧ chargeBasisEquiv m (γ₁, l₁) = chargeBasisEquiv m (γ₂, l₂) ∧
            α₁ = γ₁ then (2 : ℂ)⁻¹ else 0) *
          ((if γ₁ = β₁ then hadamard2 l₁ k₁ else 0) *
            star (if γ₂ = β₂ then hadamard2 l₂ k₂ else 0))) =
        if p₁ = p₂ ∧ β₁ = β₂ ∧ α₁ = β₁ then
          (2 : ℂ)⁻¹ * (if k₁ = k₂ then 1 else 0) else 0 := by
      simp_rw [(chargeBasisEquiv m).injective.eq_iff]
      by_cases hp : p₁ = p₂
      · subst hp
        rw [Finset.sum_eq_single α₁ (fun γ₁ _ hγ ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
            simp [Ne.symm hγ]) (by simp)]
        have hsum_l : ∀ l₁ : Fin 2, (∑ γ₂ : Fin m, ∑ l₂ : Fin 2,
            (if p₁ = p₁ ∧ (α₁, l₁) = (γ₂, l₂) ∧ α₁ = α₁ then (2 : ℂ)⁻¹ else 0) *
              ((if α₁ = β₁ then hadamard2 l₁ k₁ else 0) *
                star (if γ₂ = β₂ then hadamard2 l₂ k₂ else 0))) =
            if β₁ = β₂ ∧ α₁ = β₁ then
              (2 : ℂ)⁻¹ * (hadamard2 l₁ k₁ * star (hadamard2 l₁ k₂)) else 0 := fun l₁ ↦ by
          rw [Finset.sum_eq_single α₁ (fun γ₂ _ hγ ↦ Finset.sum_eq_zero fun _ _ ↦ by
            simp [Ne.symm hγ]) (by simp)]
          rw [Finset.sum_eq_single l₁ (fun l₂ _ hl ↦ by simp [Ne.symm hl]) (by simp)]
          by_cases h1 : β₁ = β₂ <;> by_cases h2 : α₁ = β₁
          · subst h1; subst h2; simp
          · subst h1; simp [h2]
          · subst h2; simp [h1]
          · simp [h1, h2]
        rw [Finset.sum_congr rfl fun l₁ _ ↦ hsum_l l₁]
        by_cases h12 : β₁ = β₂ ∧ α₁ = β₁
        · simp only [h12, and_self, ↓reduceIte, ← Finset.mul_sum, hhad_col]
        · simp [h12]
      · simp only [hp, false_and, ↓reduceIte]
        refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp
    have hr : (∑ γ₁ : Fin m, ∑ l₁ : Fin 2, ∑ γ₂ : Fin m, ∑ l₂ : Fin 2,
        ((if α₁ = γ₁ then hadamard2 j₁ l₁ else 0) *
          star (if α₂ = γ₂ then hadamard2 j₂ l₂ else 0)) *
        if chargeBasisEquiv m (γ₁, l₁) = chargeBasisEquiv m (γ₂, l₂) ∧ q₁ = q₂ ∧
            γ₁ = β₁ then (2 : ℂ)⁻¹ else 0) =
        if q₁ = q₂ ∧ α₁ = α₂ ∧ α₁ = β₁ then
          (2 : ℂ)⁻¹ * (if j₁ = j₂ then 1 else 0) else 0 := by
      simp_rw [(chargeBasisEquiv m).injective.eq_iff]
      by_cases hq : q₁ = q₂
      · subst hq
        rw [Finset.sum_eq_single β₁ (fun γ₁ _ hγ ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hγ]) (by simp)]
        have hsum_l : ∀ l₁ : Fin 2, (∑ γ₂ : Fin m, ∑ l₂ : Fin 2,
            ((if α₁ = β₁ then hadamard2 j₁ l₁ else 0) *
              star (if α₂ = γ₂ then hadamard2 j₂ l₂ else 0)) *
            if (β₁, l₁) = (γ₂, l₂) ∧ q₁ = q₁ ∧ β₁ = β₁ then (2 : ℂ)⁻¹ else 0) =
            if α₁ = α₂ ∧ α₁ = β₁ then
              (2 : ℂ)⁻¹ * (hadamard2 j₁ l₁ * star (hadamard2 j₂ l₁)) else 0 := fun l₁ ↦ by
          rw [Finset.sum_eq_single β₁ (fun γ₂ _ hγ ↦ Finset.sum_eq_zero fun _ _ ↦ by
            simp [hγ.symm]) (by simp)]
          rw [Finset.sum_eq_single l₁ (fun l₂ _ hl ↦ by simp [hl.symm]) (by simp)]
          by_cases h1 : α₁ = α₂ <;> by_cases h2 : α₁ = β₁
          · subst h1; subst h2; simp [mul_comm]
          · subst h1; simp [h2]
          · subst h2; simp only [and_self, ↓reduceIte, h1, false_and]
            rw [ite_eq_right_iff.mpr (fun ha ↦ absurd ha.symm h1)]; simp
          · simp [h1, h2]
        rw [Finset.sum_congr rfl fun l₁ _ ↦ hsum_l l₁]
        by_cases h12 : α₁ = α₂ ∧ α₁ = β₁
        · rcases h12 with ⟨rfl, rfl⟩
          simp only [and_self, ↓reduceIte, ← Finset.mul_sum, hhad_row]
        · simp [h12]
      · simp only [hq, false_and, and_false, ↓reduceIte]
        refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp
    have hp_eq : (p₁ = p₂) ↔ (α₁ = α₂ ∧ j₁ = j₂) := by
      constructor
      · intro h; subst h; rw [hp1] at hp2; exact Prod.mk.inj hp2
      · intro ⟨ha, hj⟩; apply (chargeBasisEquiv m).symm.injective; rw [hp1, hp2, ha, hj]
    have hq_eq : (q₁ = q₂) ↔ (β₁ = β₂ ∧ k₁ = k₂) := by
      constructor
      · intro h; subst h; rw [hq1] at hq2; exact Prod.mk.inj hq2
      · intro ⟨ha, hk⟩; apply (chargeBasisEquiv m).symm.injective; rw [hq1, hq2, ha, hk]
    rw [hl, hr]
    by_cases ha : α₁ = α₂ <;> by_cases hj : j₁ = j₂ <;> by_cases hb : β₁ = β₂ <;>
      by_cases hk : k₁ = k₂ <;> by_cases hab : α₁ = β₁ <;>
      simp [hp_eq, hq_eq, ha, hj, hb, hk, hab]
  have hW_H : (foldedSingle (chargedWBlock m))ᴴ * foldedSingle (chargedWBlock m) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp
        (foldedSingle_mem_unitaryGroup (chargedWBlock_mem_unitaryGroup m))
  rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, hW_H, Matrix.one_mul]

private lemma chargedRightWitness_swapGate_conj (m : ℕ) :
    swapGate (2 * m) * genericBlockedGate 1 1 (chargedRightWitness (m := m)) * swapGate (2 * m) =
      (chargedWBlock m ⊗ₖ (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)) *
        blockedGate 1 1 (fun α β ↦
          leftDUGate (1, (chargedRightEffParams (m := m) (α, β)).2)) := by
  have hspec := Matrix.UnitaryGroup.exists_diagonal_exp_lift_ne_smul_one.choose_spec
  set φ := Matrix.UnitaryGroup.exists_diagonal_exp_lift_ne_smul_one.choose
  let ζ : ℂ := Complex.exp (-(φ * Complex.I))
  have hD_norm : ‖ζ‖ = 1 := by
    rw [show ζ = Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) by simp [ζ]]
    exact Complex.norm_exp_ofReal_mul_I (-φ)
  rw [genericBlockedGate_def, swapGate_mul_blockedGate_mul_swapGate]
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [blockedGate_one_one_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.of_apply, chargedWBlock]
  have hl : (if ((chargeBasisEquiv m).symm p₁).1 = ((chargeBasisEquiv m).symm q₂).1 ∧
        ((chargeBasisEquiv m).symm p₂).1 = ((chargeBasisEquiv m).symm q₁).1 then
      (swapGate 2 * leftDUGate (chargedRightWitness (m := m)
          (((chargeBasisEquiv m).symm q₂).1, ((chargeBasisEquiv m).symm q₁).1)) *
        swapGate 2)
        (((chargeBasisEquiv m).symm p₁).2, ((chargeBasisEquiv m).symm p₂).2)
        (((chargeBasisEquiv m).symm q₁).2, ((chargeBasisEquiv m).symm q₂).2) else 0) =
      if ((chargeBasisEquiv m).symm p₁).1 = ((chargeBasisEquiv m).symm q₂).1 ∧
          ((chargeBasisEquiv m).symm p₂).1 = ((chargeBasisEquiv m).symm q₁).1 then
        (((hadamard2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
          leftDUGate (1, (chargedRightEffParams (m := m) (((chargeBasisEquiv m).symm q₁).1,
            ((chargeBasisEquiv m).symm q₂).1)).2))
          (((chargeBasisEquiv m).symm p₁).2, ((chargeBasisEquiv m).symm p₂).2)
          (((chargeBasisEquiv m).symm q₁).2, ((chargeBasisEquiv m).symm q₂).2)) else 0 := by
    split_ifs
    · set αq := ((chargeBasisEquiv m).symm q₂).1
      set βq := ((chargeBasisEquiv m).symm q₁).1
      have hsw := rightDUGate_diag_refl (chargedRightWitness (m := m) (αq, βq)).1
        ⟨hadamard2, hadamard2_mem_unitaryGroup⟩ 1 ζ (by simp) hD_norm
        (chargedRightWitness (m := m) (αq, βq)).2 rfl rfl
      have hsw' := congr_fun (congr_fun hsw
        (((chargeBasisEquiv m).symm p₁).2, ((chargeBasisEquiv m).symm p₂).2))
        (((chargeBasisEquiv m).symm q₁).2, ((chargeBasisEquiv m).symm q₂).2)
      let vq := (chargedRightWitness (m := m) (αq, βq)).1
      let u' : Fin 2 → Matrix.unitaryGroup (Fin 2) ℂ :=
        ![⟨Matrix.diagonal ![1, 1] * (vq : Matrix (Fin 2) (Fin 2) ℂ),
            mul_mem (diag_one_exp_mem_unitaryGroup 1 (by simp)) vq.2⟩,
          ⟨Matrix.diagonal ![1, ζ] * (vq : Matrix (Fin 2) (Fin 2) ℂ),
            mul_mem (diag_one_exp_mem_unitaryGroup ζ hD_norm) vq.2⟩]
      have hmat : ∀ j : Fin 2, (u' j : Matrix (Fin 2) (Fin 2) ℂ) =
          ((chargedRightEffParams (m := m) (βq, αq)).2 j : Matrix (Fin 2) (Fin 2) ℂ) := by
        intro j; fin_cases j
        · change Matrix.diagonal ![1, 1] * (vq : Matrix (Fin 2) (Fin 2) ℂ) =
            (vq : Matrix (Fin 2) (Fin 2) ℂ)
          have h11 : (Matrix.diagonal ![1, 1] : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
            ext i k; fin_cases i <;> fin_cases k <;> simp
          rw [h11, Matrix.one_mul]
        · rfl
      have hL_eq : leftDUGate ((1 : Matrix.unitaryGroup (Fin 2) ℂ), u') =
          leftDUGate (1, (chargedRightEffParams (m := m) (βq, αq)).2) := by
        ext ⟨a, b⟩ ⟨c, e⟩; simp only [leftDUGate_apply, hmat]
      change (swapGate 2 * leftDUGate (chargedRightWitness (αq, βq)) * swapGate 2)
          (((chargeBasisEquiv m).symm p₁).2, ((chargeBasisEquiv m).symm p₂).2)
          (((chargeBasisEquiv m).symm q₁).2, ((chargeBasisEquiv m).symm q₂).2) =
        ((hadamard2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
          leftDUGate (1, u'))
          (((chargeBasisEquiv m).symm p₁).2, ((chargeBasisEquiv m).symm p₂).2)
          (((chargeBasisEquiv m).symm q₁).2, ((chargeBasisEquiv m).symm q₂).2) at hsw'
      rw [hL_eq] at hsw'; exact hsw'
    · rfl
  rw [hl]
  have hrhs_col : ∀ r₁ : Fin (2 * m), (∑ r₂ : Fin (2 * m),
      ((if ((chargeBasisEquiv m).symm p₁).1 = ((chargeBasisEquiv m).symm r₁).1 then
          hadamard2 ((chargeBasisEquiv m).symm p₁).2 ((chargeBasisEquiv m).symm r₁).2 else 0) *
        if p₂ = r₂ then (1 : ℂ) else 0) *
        if ((chargeBasisEquiv m).symm r₁).1 = ((chargeBasisEquiv m).symm q₂).1 ∧
            ((chargeBasisEquiv m).symm r₂).1 = ((chargeBasisEquiv m).symm q₁).1 then
          leftDUGate (1, (chargedRightEffParams (m := m) (((chargeBasisEquiv m).symm q₁).1,
            ((chargeBasisEquiv m).symm q₂).1)).2)
            (((chargeBasisEquiv m).symm r₁).2, ((chargeBasisEquiv m).symm r₂).2)
            (((chargeBasisEquiv m).symm q₁).2, ((chargeBasisEquiv m).symm q₂).2) else 0) =
      (if ((chargeBasisEquiv m).symm p₁).1 = ((chargeBasisEquiv m).symm r₁).1 then
          hadamard2 ((chargeBasisEquiv m).symm p₁).2 ((chargeBasisEquiv m).symm r₁).2 else 0) *
        if ((chargeBasisEquiv m).symm r₁).1 = ((chargeBasisEquiv m).symm q₂).1 ∧
            ((chargeBasisEquiv m).symm p₂).1 = ((chargeBasisEquiv m).symm q₁).1 then
          leftDUGate (1, (chargedRightEffParams (m := m) (((chargeBasisEquiv m).symm q₁).1,
            ((chargeBasisEquiv m).symm q₂).1)).2)
            (((chargeBasisEquiv m).symm r₁).2, ((chargeBasisEquiv m).symm p₂).2)
            (((chargeBasisEquiv m).symm q₁).2, ((chargeBasisEquiv m).symm q₂).2) else 0 :=
    fun r₁ ↦ by
      rw [Finset.sum_eq_single p₂ (fun r₂ _ hr ↦ by simp [hr.symm]) (by simp)]
      simp
  rw [Finset.sum_congr rfl fun r₁ _ ↦ hrhs_col r₁,
    ← (chargeBasisEquiv m).sum_comp, Fintype.sum_prod_type]
  simp_rw [Equiv.symm_apply_apply]
  rcases hp1 : (chargeBasisEquiv m).symm p₁ with ⟨β₁, i₁⟩
  rcases hp2 : (chargeBasisEquiv m).symm p₂ with ⟨α₂, i₂⟩
  rcases hq1 : (chargeBasisEquiv m).symm q₁ with ⟨α₁, j₁⟩
  rcases hq2 : (chargeBasisEquiv m).symm q₂ with ⟨β₂, j₂⟩
  by_cases h1 : β₁ = β₂ ∧ α₂ = α₁
  · rcases h1 with ⟨rfl, rfl⟩
    rw [Finset.sum_eq_single β₁ (fun γ _ hγ ↦ Finset.sum_eq_zero fun _ _ ↦ by
      simp [Ne.symm hγ]) (by simp)]
    simp only [and_self, ↓reduceIte]
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hcol_sum : ∀ l₁ : Fin 2,
        (∑ l₂ : Fin 2, (hadamard2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) (i₁, i₂) (l₁, l₂) *
          leftDUGate (1, (chargedRightEffParams (m := m) (α₂, β₁)).2) (l₁, l₂) (j₁, j₂)) =
        hadamard2 i₁ l₁ *
          leftDUGate (1, (chargedRightEffParams (m := m) (α₂, β₁)).2) (l₁, i₂) (j₁, j₂) :=
      fun l₁ ↦ by
        rw [Finset.sum_eq_single i₂ (fun l₂ _ hl ↦ by
          simp [Matrix.kroneckerMap_apply, hl.symm]) (by simp)]
        simp [Matrix.kroneckerMap_apply]
    exact Finset.sum_congr rfl fun l₁ _ ↦ hcol_sum l₁
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
    symm; refine Finset.sum_eq_zero fun γ _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
    by_cases hγ : β₁ = γ
    · subst hγ; simp [h1]
    · simp [hγ]

private lemma chargedRightEffParams_eq_mul_one_kronecker (m : ℕ) :
    genericBlockedGate 1 1 (chargedRightEffParams (m := m)) =
      blockedGate 1 1 (fun α β ↦ leftDUGate (1, (chargedRightEffParams (m := m) (α, β)).2)) *
        ((1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) ⊗ₖ chargedWBlock m) := by
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  rw [genericBlockedGate_def, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [blockedGate_one_one_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.of_apply, chargedWBlock]
  rw [Finset.sum_eq_single q₁ (fun r₁ _ hr ↦ Finset.sum_eq_zero fun _ _ ↦ by
    simp [hr]) (by simp)]
  rw [← (chargeBasisEquiv m).sum_comp, Fintype.sum_prod_type]
  simp_rw [Equiv.symm_apply_apply]
  rcases hp1 : (chargeBasisEquiv m).symm p₁ with ⟨β₁, i₁⟩
  rcases hp2 : (chargeBasisEquiv m).symm p₂ with ⟨α₂, i₂⟩
  rcases hq1 : (chargeBasisEquiv m).symm q₁ with ⟨α₁, j₁⟩
  rcases hq2 : (chargeBasisEquiv m).symm q₂ with ⟨β₂, j₂⟩
  by_cases h1 : β₁ = β₂ ∧ α₂ = α₁
  · rcases h1 with ⟨rfl, rfl⟩
    rw [Finset.sum_eq_single β₁ (fun γ _ hγ ↦ Finset.sum_eq_zero fun _ _ ↦ by
      simp [hγ.symm]) (by simp)]
    simp only [↓reduceIte, one_mul]
    have hsum_k : (∑ k : Fin 2,
        leftDUGate (1, (chargedRightEffParams (m := m) (α₂, β₁)).2) (i₁, i₂) (j₁, k) *
          hadamard2 k j₂) =
        leftDUGate (chargedRightEffParams (m := m) (α₂, β₁)) (i₁, i₂) (j₁, j₂) := by
      simp only [leftDUGate_apply, chargedRightEffParams]
      rw [Finset.sum_eq_single i₁ (fun k _ hk ↦ by simp [hk.symm]) (by simp)]
      simp [mul_comm]
    exact hsum_k.symm
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
    symm; refine Finset.sum_eq_zero fun γ _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hγ : β₁ = γ
    · subst hγ
      by_cases hb : β₁ = β₂
      · have ha : α₂ ≠ α₁ := fun ha ↦ h1 ⟨hb, ha⟩
        simp [hb, ha]
      · simp [hb]
    · simp [hγ]

private lemma spectralRadius_rightTransferMatrix_chargedWitness_lt {m : ℕ} (hm : 1 ≤ m) (z : ℕ) :
    let P₁ := Matrix.piKronecker fun _ : Fin z ↦
      foldedDephase (rankTwoProj (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ))
    spectralRadius ℂ (rightTransferMatrix
        (genericBlockedGate 1 1 (chargedRightWitness (m := m))) z -
      ((2 * m : ℕ) : ℂ) • P₁) < ENNReal.ofReal ((2 * m : ℕ) : ℝ) := by
  intro P₁
  let KW : Matrix (Fin z → FoldedSite (2 * m)) (Fin z → FoldedSite (2 * m)) ℂ :=
    Matrix.piKronecker fun _ : Fin z ↦ foldedSingle (chargedWBlock m)
  have hKW_unit : KW ∈ Matrix.unitaryGroup (Fin z → FoldedSite (2 * m)) ℂ :=
    Matrix.piKronecker_mem_unitaryGroup fun _ ↦
      foldedSingle_mem_unitaryGroup (chargedWBlock_mem_unitaryGroup m)
  have hKW_H : KWᴴ * KW = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hKW_unit
  have hKW_P₁ : KWᴴ * P₁ * KW = P₁ := by
    rw [Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul, Matrix.piKronecker_mul]
    congr 1; funext _; exact foldedDephase_rankTwoProj_one_comm_chargedWBlock m
  have hT_conj : KWᴴ * rightTransferMatrix
        (genericBlockedGate 1 1 (chargedRightWitness (m := m))) z * KW =
      leftTransferMatrix (genericBlockedGate 1 1 (chargedRightEffParams (m := m))) z := by
    rw [rightTransferMatrix_def, chargedRightWitness_swapGate_conj m,
      leftTransferMatrix_kronecker_one_mul, ← Matrix.mul_assoc KWᴴ KW, hKW_H, Matrix.one_mul,
      chargedRightEffParams_eq_mul_one_kronecker m, leftTransferMatrix_mul_one_kronecker]
  have hconj : KWᴴ * (rightTransferMatrix
      (genericBlockedGate 1 1 (chargedRightWitness (m := m))) z - ((2 * m : ℕ) : ℂ) • P₁) * KW =
      leftTransferMatrix (genericBlockedGate 1 1 (chargedRightEffParams (m := m))) z -
        ((2 * m : ℕ) : ℂ) • P₁ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hKW_P₁, hT_conj]
  rw [conj_unitary_spectralRadius_eq hKW_unit hconj]
  let bp : ChargedBlockParams m := chargedRightEffParams
  let M : Matrix (Fin z → FoldedSite (2 * m)) (Fin z → FoldedSite (2 * m)) ℂ :=
    leftTransferMatrix (genericBlockedGate 1 1 bp) z
  have hP₁_proj := piKronecker_foldedDephase_proj (isCompleteProjSet_rankTwoProj
    (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ)) z
  have hMP : M * P₁ = ((2 * m : ℕ) : ℂ) • P₁ ∧ P₁ * M = ((2 * m : ℕ) : ℂ) • P₁ := by
    simpa only [M, P₁, genericBlockedGate_def] using leftTransferMatrix_blockedGate_mul_dephase
      (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ) 1
      (fun α β ↦ isDualUnitary_leftDUGate (bp (α, β))) z
  have hm_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
  change spectralRadius ℂ (M - ((2 * m : ℕ) : ℂ) • P₁) < ENNReal.ofReal ((2 * m : ℕ) : ℝ)
  have hno_periph : ∀ (μ : ℂ) (v : (Fin z → FoldedSite (2 * m)) → ℂ),
      v ≠ 0 → (M - ((2 * m : ℕ) : ℂ) • P₁) *ᵥ v = μ • v →
      ((2 * m : ℕ) : ℝ) ≤ ‖μ‖ → False := by
    intro μ v hv_ne hRv hμ
    have hP₁v : P₁ *ᵥ v = 0 := by
      have hμ_ne0 : μ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hμ; linarith
      have hmul : P₁ *ᵥ ((M - ((2 * m : ℕ) : ℂ) • P₁) *ᵥ v) = 0 := by
        have hPR : P₁ * (M - ((2 * m : ℕ) : ℂ) • P₁) = 0 := by
          rw [Matrix.mul_sub, hMP.2, Matrix.mul_smul, hP₁_proj.1, sub_self]
        rw [Matrix.mulVec_mulVec, hPR, Matrix.zero_mulVec]
      rw [hRv, Matrix.mulVec_smul, smul_eq_zero] at hmul
      exact hmul.resolve_left hμ_ne0
    have hMv : M *ᵥ v = μ • v := by
      have h1 : M *ᵥ v = (M - ((2 * m : ℕ) : ℂ) • P₁) *ᵥ v + (((2 * m : ℕ) : ℂ) • P₁) *ᵥ v := by
        rw [Matrix.sub_mulVec, sub_add_cancel]
      rw [h1, hRv, Matrix.smul_mulVec, hP₁v, smul_zero, add_zero]
    exact chargedRightEff_periph_sector_false hm hv_ne hP₁v hMv hμ
  rcases isEmpty_or_nonempty (Fin z → FoldedSite (2 * m)) with hE | hNE
  · rw [Subsingleton.elim (M - ((2 * m : ℕ) : ℂ) • P₁) 0, spectrum.spectralRadius_zero]
    exact ENNReal.ofReal_pos.mpr hm_pos
  · rw [ENNReal.ofReal_eq_coe_nnreal hm_pos.le]
    refine spectrum.spectralRadius_lt_of_forall_lt _ fun μ hμ ↦ ?_
    rw [← NNReal.coe_lt_coe, coe_nnNorm]
    by_contra! hle
    obtain ⟨v, hv_ne, hRv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
    exact hno_periph μ v hv_ne hRv hle

/-! ### 2. Analytic Nullity Propagation and Almost-Sure Spectral Gap -/

private lemma measurePreserving_mul_right_genericChargedBlockMeasure {m : ℕ}
    (h : ChargedBlockParams m) :
    MeasureTheory.MeasurePreserving (· * h)
      (genericChargedBlockMeasure m) (genericChargedBlockMeasure m) := by
  have : SecondCountableTopology (Matrix.unitaryGroup (Fin 2) ℂ) :=
    TopologicalSpace.secondCountableTopology_induced _ (Matrix (Fin 2) (Fin 2) ℂ) Subtype.val
  rw [genericChargedBlockMeasure_def]
  exact MeasureTheory.measurePreserving_pi _ _ fun p ↦
    measurePreserving_mul_right_genericDUMeasure (h p)

private lemma exists_surjective_coordAnalytic_chargedBlockParams (m : ℕ) :
    ∃ (L : ℕ) (Ψ : (Fin L → ℝ) → ChargedBlockParams m),
      Function.Surjective Ψ ∧ Continuous Ψ ∧
      ∀ g : ChargedBlockParams m,
        isCoordAnalyticMat (fun x ↦ genericBlockedGate 1 1 (g * Ψ x)) := by
  obtain ⟨N, φ, hφ_surj, hφ_cont, hφ_ana⟩ := exists_surjective_coordAnalytic_duParams
  let e : (Fin m × Fin m) × Fin N ≃ Fin (m * m * N) :=
    ((Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin N))).trans finProdFinEquiv).trans
      (finCongr (by ring))
  let Ψ : (Fin (m * m * N) → ℝ) → ChargedBlockParams m := fun x p ↦
    φ (fun r ↦ x (e (p, r)))
  refine ⟨m * m * N, Ψ, ?_, ?_, ?_⟩
  · intro bp
    choose y hy using fun p ↦ hφ_surj (bp p)
    refine ⟨fun k ↦ y (e.symm k).1 (e.symm k).2, funext fun p ↦ ?_⟩
    simp [Ψ, hy p]
  · refine continuous_pi fun p ↦
      hφ_cont.comp (continuous_pi fun r ↦ continuous_apply (e (p, r)))
  · intro g
    have hcomp : ∀ p : Fin m × Fin m,
        isCoordAnalyticMat (fun x ↦ leftDUGate ((g * Ψ x) p)) := fun p ↦ by
      have he_inj : Function.Injective (fun r : Fin N ↦ e (p, r)) := fun r₁ r₂ h ↦
        (Prod.mk.inj (e.injective h)).2
      exact isCoordAnalyticMat_comp_injective (hφ_ana (g p)) he_inj
    rw [isCoordAnalyticMat_def]
    intro x k r s
    simp only [genericBlockedGate_def, blockedGate_one_one_apply]
    split_ifs
    · have hp := hcomp (((chargeBasisEquiv m).symm s.1).1, ((chargeBasisEquiv m).symm s.2).1)
      rw [isCoordAnalyticMat_def] at hp
      exact hp x k
        (((chargeBasisEquiv m).symm r.1).2, ((chargeBasisEquiv m).symm r.2).2)
        (((chargeBasisEquiv m).symm s.1).2, ((chargeBasisEquiv m).symm s.2).2)
    · exact ⟨analyticOnNhd_const, analyticOnNhd_const⟩

private lemma continuous_genericBlockedGate_one_one {m : ℕ} (p q : Fin (2 * m) × Fin (2 * m)) :
    Continuous (fun bp : ChargedBlockParams m ↦ genericBlockedGate 1 1 bp p q) := by
  simp only [genericBlockedGate_def, blockedGate_one_one_apply]
  split_ifs
  · exact (continuous_leftDUGate_entry _ _).comp (continuous_apply _)
  · exact continuous_const

private lemma ae_spectralGap_leftTransferMatrix_genericBlockedGate_one_one {m : ℕ} (hm : 1 ≤ m) :
    ∀ᵐ bp : ChargedBlockParams m ∂genericChargedBlockMeasure m, ∀ z : ℕ,
      let P₁ : Matrix (Fin z → FoldedSite (2 * m)) (Fin z → FoldedSite (2 * m)) ℂ :=
        Matrix.piKronecker fun _ : Fin z ↦
          foldedDephase (rankTwoProj (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ))
      (∀ (μ : ℂ) (v : (Fin z → FoldedSite (2 * m)) → ℂ), v ≠ 0 →
        leftTransferMatrix (genericBlockedGate 1 1 bp) z *ᵥ v = μ • v →
        ((2 * m : ℕ) : ℝ) ≤ ‖μ‖ → μ = ((2 * m : ℕ) : ℂ) ∧ P₁ *ᵥ v = v) ∧
      (∀ (μ : ℂ) (Ψ : (Fin z → FoldedSite (2 * m)) → ℂ), Ψ ≠ 0 →
        Ψ ᵥ* leftTransferMatrix (genericBlockedGate 1 1 bp) z = μ • Ψ →
        ((2 * m : ℕ) : ℝ) ≤ ‖μ‖ → μ = ((2 * m : ℕ) : ℂ) ∧ Ψ ᵥ* P₁ = Ψ) ∧
      (∃ lam₂ ∈ Set.Ico (0 : ℝ) ((2 * m : ℕ) : ℝ), ∃ C > 0, ∀ x : ℕ,
        ‖(leftTransferMatrix (genericBlockedGate 1 1 bp) z) ^ x -
            ((2 * m : ℕ) : ℂ) ^ x • P₁‖ ≤ C * lam₂ ^ x) ∧
      Tendsto (fun x : ℕ ↦
          ((((2 * m : ℕ) : ℂ)⁻¹ • leftTransferMatrix (genericBlockedGate 1 1 bp) z) ^ x))
        atTop (𝓝 P₁) := by
  have : SecondCountableTopology (Matrix.unitaryGroup (Fin 2) ℂ) :=
    TopologicalSpace.secondCountableTopology_induced _ (Matrix (Fin 2) (Fin 2) ℂ) Subtype.val
  have : BorelSpace (ChargedBlockParams m) := inferInstance
  rw [MeasureTheory.ae_all_iff]; intro z
  obtain ⟨L, Ψ, hΨ_surj, hΨ_cont, hΨ_ana⟩ := exists_surjective_coordAnalytic_chargedBlockParams m
  let P₁ : Matrix (Fin z → FoldedSite (2 * m)) (Fin z → FoldedSite (2 * m)) ℂ :=
    Matrix.piKronecker fun _ : Fin z ↦
      foldedDephase (rankTwoProj (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ))
  let R : ChargedBlockParams m →
      Matrix (Fin z → FoldedSite (2 * m)) (Fin z → FoldedSite (2 * m)) ℂ := fun bp ↦
    leftTransferMatrix (genericBlockedGate 1 1 bp) z - ((2 * m : ℕ) : ℂ) • P₁
  let F : ChargedBlockParams m → ℝ := fun bp ↦
    Complex.normSq ((R bp ⊗ₖ (R bp).map star - ((((2 * m : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) • 1).det)
  have hF_cont : Continuous F := continuous_normSq_det_kronecker_sub
    (fun σ τ ↦
      (continuous_leftTransferMatrix_of_continuous
        continuous_genericBlockedGate_one_one z σ τ).sub continuous_const)
    ((((2 * m : ℕ) : ℝ) ^ 2 : ℝ) : ℂ)
  have hF_ana : ∀ (g : ChargedBlockParams m) (x : Fin L → ℝ) (k : Fin L),
      AnalyticOnNhd ℝ (fun t : ℝ ↦ F (g * Ψ (Function.update x k t))) Set.univ := fun g x k ↦ by
    have hR_ana : isCoordAnalyticMat (fun y ↦ R (g * Ψ y)) :=
      isCoordAnalyticMat_sub (isCoordAnalyticMat_leftTransferMatrix (hΨ_ana g) z)
        (isCoordAnalyticMat_const _)
    exact analyticOnNhd_normSq_det (isCoordAnalyticMat_sub
      (isCoordAnalyticMat_kronecker hR_ana (isCoordAnalyticMat_map_star hR_ana))
      (isCoordAnalyticMat_const _)) x k
  have hm_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
  have hP₁_proj := piKronecker_foldedDephase_proj (isCompleteProjSet_rankTwoProj
    (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ)) z
  have hdet_w : (R (chargedLeftWitness (m := m)) ⊗ₖ (R (chargedLeftWitness (m := m))).map star -
      ((((2 * m : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) • 1).det ≠ 0 := by
    have hU := (isChargedDualUnitary_genericBlockedGate 1 1
      (chargedLeftWitness (m := m))).isDualUnitary.mem_unitaryGroup
    have hMP : leftTransferMatrix (genericBlockedGate 1 1 (chargedLeftWitness (m := m))) z * P₁ =
        ((2 * m : ℕ) : ℂ) • P₁ := by
      simpa only [P₁, genericBlockedGate_def] using (leftTransferMatrix_blockedGate_mul_dephase
        (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ) 1
        (fun α β ↦ isDualUnitary_leftDUGate (chargedLeftWitness (α, β))) z).1
    exact (det_kronecker_sub_sq_ne_zero_iff_spectralRadius_lt hm_pos hP₁_proj.1 hP₁_proj.2 hMP
      (norm_leftTransferMatrix_le hU z)).mpr
        (spectralRadius_leftTransferMatrix_chargedWitness_lt hm z)
  have hnull : genericChargedBlockMeasure m {bp : ChargedBlockParams m | F bp = 0} = 0 :=
    MeasureTheory.measure_eq_zero_of_surjective_coordAnalytic
      measurePreserving_mul_right_genericChargedBlockMeasure hΨ_cont hΨ_surj hF_cont hF_ana
      ⟨chargedLeftWitness, (Complex.normSq_pos.mpr hdet_w).ne'⟩
  filter_upwards [(MeasureTheory.ae_iff.mpr (by simpa using hnull) :
    ∀ᵐ bp : ChargedBlockParams m ∂genericChargedBlockMeasure m, F bp ≠ 0)] with bp hbp
  have hdet_p : (R bp ⊗ₖ (R bp).map star - ((((2 * m : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) • 1).det ≠ 0 :=
    fun h0 ↦ hbp (by dsimp only [F]; rw [h0, map_zero])
  have hU := (isChargedDualUnitary_genericBlockedGate 1 1 bp).isDualUnitary.mem_unitaryGroup
  have hMP : leftTransferMatrix (genericBlockedGate 1 1 bp) z * P₁ = ((2 * m : ℕ) : ℂ) • P₁ ∧
      P₁ * leftTransferMatrix (genericBlockedGate 1 1 bp) z = ((2 * m : ℕ) : ℂ) • P₁ := by
    simpa only [P₁, genericBlockedGate_def] using leftTransferMatrix_blockedGate_mul_dephase
      (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ) 1
      (fun α β ↦ isDualUnitary_leftDUGate (bp (α, β))) z
  obtain ⟨_, _, hright, hleft, hdecay, htend⟩ :=
    peripheral_eigenvectors_of_det_kronecker_ne_zero hm_pos hP₁_proj.1 hP₁_proj.2 hMP.1 hMP.2
      (norm_leftTransferMatrix_le hU z) hdet_p
  exact ⟨hright, hleft, hdecay, htend⟩

private lemma ae_spectralGap_rightTransferMatrix_genericBlockedGate_one_one {m : ℕ} (hm : 1 ≤ m) :
    ∀ᵐ bp : ChargedBlockParams m ∂genericChargedBlockMeasure m, ∀ z : ℕ,
      let P₁ : Matrix (Fin z → FoldedSite (2 * m)) (Fin z → FoldedSite (2 * m)) ℂ :=
        Matrix.piKronecker fun _ : Fin z ↦
          foldedDephase (rankTwoProj (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ))
      (∀ (μ : ℂ) (v : (Fin z → FoldedSite (2 * m)) → ℂ), v ≠ 0 →
        rightTransferMatrix (genericBlockedGate 1 1 bp) z *ᵥ v = μ • v →
        ((2 * m : ℕ) : ℝ) ≤ ‖μ‖ → μ = ((2 * m : ℕ) : ℂ) ∧ P₁ *ᵥ v = v) ∧
      (∀ (μ : ℂ) (Ψ : (Fin z → FoldedSite (2 * m)) → ℂ), Ψ ≠ 0 →
        Ψ ᵥ* rightTransferMatrix (genericBlockedGate 1 1 bp) z = μ • Ψ →
        ((2 * m : ℕ) : ℝ) ≤ ‖μ‖ → μ = ((2 * m : ℕ) : ℂ) ∧ Ψ ᵥ* P₁ = Ψ) ∧
      (∃ lam₂ ∈ Set.Ico (0 : ℝ) ((2 * m : ℕ) : ℝ), ∃ C > 0, ∀ x : ℕ,
        ‖(rightTransferMatrix (genericBlockedGate 1 1 bp) z) ^ x -
            ((2 * m : ℕ) : ℂ) ^ x • P₁‖ ≤ C * lam₂ ^ x) ∧
      Tendsto (fun x : ℕ ↦
          ((((2 * m : ℕ) : ℂ)⁻¹ • rightTransferMatrix (genericBlockedGate 1 1 bp) z) ^ x))
        atTop (𝓝 P₁) := by
  have : SecondCountableTopology (Matrix.unitaryGroup (Fin 2) ℂ) :=
    TopologicalSpace.secondCountableTopology_induced _ (Matrix (Fin 2) (Fin 2) ℂ) Subtype.val
  have : BorelSpace (ChargedBlockParams m) := inferInstance
  rw [MeasureTheory.ae_all_iff]; intro z
  obtain ⟨L, Ψ, hΨ_surj, hΨ_cont, hΨ_ana⟩ := exists_surjective_coordAnalytic_chargedBlockParams m
  let P₁ : Matrix (Fin z → FoldedSite (2 * m)) (Fin z → FoldedSite (2 * m)) ℂ :=
    Matrix.piKronecker fun _ : Fin z ↦
      foldedDephase (rankTwoProj (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ))
  let R : ChargedBlockParams m →
      Matrix (Fin z → FoldedSite (2 * m)) (Fin z → FoldedSite (2 * m)) ℂ := fun bp ↦
    rightTransferMatrix (genericBlockedGate 1 1 bp) z - ((2 * m : ℕ) : ℂ) • P₁
  let F : ChargedBlockParams m → ℝ := fun bp ↦
    Complex.normSq ((R bp ⊗ₖ (R bp).map star - ((((2 * m : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) • 1).det)
  have hF_cont : Continuous F := continuous_normSq_det_kronecker_sub
    (fun σ τ ↦
      (continuous_rightTransferMatrix_of_continuous
        continuous_genericBlockedGate_one_one z σ τ).sub continuous_const)
    ((((2 * m : ℕ) : ℝ) ^ 2 : ℝ) : ℂ)
  have hF_ana : ∀ (g : ChargedBlockParams m) (x : Fin L → ℝ) (k : Fin L),
      AnalyticOnNhd ℝ (fun t : ℝ ↦ F (g * Ψ (Function.update x k t))) Set.univ := fun g x k ↦ by
    have hR_ana : isCoordAnalyticMat (fun y ↦ R (g * Ψ y)) :=
      isCoordAnalyticMat_sub (isCoordAnalyticMat_rightTransferMatrix (hΨ_ana g) z)
        (isCoordAnalyticMat_const _)
    exact analyticOnNhd_normSq_det (isCoordAnalyticMat_sub
      (isCoordAnalyticMat_kronecker hR_ana (isCoordAnalyticMat_map_star hR_ana))
      (isCoordAnalyticMat_const _)) x k
  have hm_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
  have hP₁_proj := piKronecker_foldedDephase_proj (isCompleteProjSet_rankTwoProj
    (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ)) z
  have hdet_w : (R (chargedRightWitness (m := m)) ⊗ₖ (R (chargedRightWitness (m := m))).map star -
      ((((2 * m : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) • 1).det ≠ 0 := by
    have hU := (isChargedDualUnitary_genericBlockedGate 1 1
      (chargedRightWitness (m := m))).isDualUnitary.mem_unitaryGroup
    have hMP : rightTransferMatrix (genericBlockedGate 1 1 (chargedRightWitness (m := m))) z *
        P₁ = ((2 * m : ℕ) : ℂ) • P₁ := by
      simpa only [P₁, genericBlockedGate_def] using (rightTransferMatrix_blockedGate_mul_dephase
        (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ) 1
        (fun α β ↦ isDualUnitary_leftDUGate (chargedRightWitness (α, β))) z).1
    exact (det_kronecker_sub_sq_ne_zero_iff_spectralRadius_lt hm_pos hP₁_proj.1 hP₁_proj.2 hMP
      (norm_rightTransferMatrix_le hU z)).mpr
        (spectralRadius_rightTransferMatrix_chargedWitness_lt hm z)
  have hnull : genericChargedBlockMeasure m {bp : ChargedBlockParams m | F bp = 0} = 0 :=
    MeasureTheory.measure_eq_zero_of_surjective_coordAnalytic
      measurePreserving_mul_right_genericChargedBlockMeasure hΨ_cont hΨ_surj hF_cont hF_ana
      ⟨chargedRightWitness, (Complex.normSq_pos.mpr hdet_w).ne'⟩
  filter_upwards [(MeasureTheory.ae_iff.mpr (by simpa using hnull) :
    ∀ᵐ bp : ChargedBlockParams m ∂genericChargedBlockMeasure m, F bp ≠ 0)] with bp hbp
  have hdet_p : (R bp ⊗ₖ (R bp).map star - ((((2 * m : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) • 1).det ≠ 0 :=
    fun h0 ↦ hbp (by dsimp only [F]; rw [h0, map_zero])
  have hU := (isChargedDualUnitary_genericBlockedGate 1 1 bp).isDualUnitary.mem_unitaryGroup
  have hMP : rightTransferMatrix (genericBlockedGate 1 1 bp) z * P₁ = ((2 * m : ℕ) : ℂ) • P₁ ∧
      P₁ * rightTransferMatrix (genericBlockedGate 1 1 bp) z = ((2 * m : ℕ) : ℂ) • P₁ := by
    simpa only [P₁, genericBlockedGate_def] using rightTransferMatrix_blockedGate_mul_dephase
      (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ) 1
      (fun α β ↦ isDualUnitary_leftDUGate (bp (α, β))) z
  obtain ⟨_, _, hright, hleft, hdecay, htend⟩ :=
    peripheral_eigenvectors_of_det_kronecker_ne_zero hm_pos hP₁_proj.1 hP₁_proj.2 hMP.1 hMP.2
      (norm_rightTransferMatrix_le hU z) hdet_p
  exact ⟨hright, hleft, hdecay, htend⟩

private lemma conj_unitary_spectralGap_transfer {N : Type*} [Fintype N] [DecidableEq N]
    {K A B P₁ P : Matrix N N ℂ} (hK : K ∈ Matrix.unitaryGroup N ℂ)
    (hconjA : B = K * A * Kᴴ) (hconjP : P = K * P₁ * Kᴴ) (r : ℝ)
    (hgap : (∀ (μ : ℂ) (v : N → ℂ), v ≠ 0 → A *ᵥ v = μ • v → r ≤ ‖μ‖ →
        μ = (r : ℂ) ∧ P₁ *ᵥ v = v) ∧
      (∀ (μ : ℂ) (Ψ : N → ℂ), Ψ ≠ 0 → Ψ ᵥ* A = μ • Ψ → r ≤ ‖μ‖ →
        μ = (r : ℂ) ∧ Ψ ᵥ* P₁ = Ψ) ∧
      (∃ lam₂ ∈ Set.Ico (0 : ℝ) r, ∃ C > 0, ∀ x : ℕ,
        ‖A ^ x - (r : ℂ) ^ x • P₁‖ ≤ C * lam₂ ^ x) ∧
      Tendsto (fun x : ℕ ↦ (((r : ℂ)⁻¹ • A) ^ x)) atTop (𝓝 P₁)) :
    (∀ (μ : ℂ) (v : N → ℂ), v ≠ 0 → B *ᵥ v = μ • v → r ≤ ‖μ‖ →
        μ = (r : ℂ) ∧ P *ᵥ v = v) ∧
      (∀ (μ : ℂ) (Ψ : N → ℂ), Ψ ≠ 0 → Ψ ᵥ* B = μ • Ψ → r ≤ ‖μ‖ →
        μ = (r : ℂ) ∧ Ψ ᵥ* P = Ψ) ∧
      (∃ lam₂ ∈ Set.Ico (0 : ℝ) r, ∃ C > 0, ∀ x : ℕ,
        ‖B ^ x - (r : ℂ) ^ x • P‖ ≤ C * lam₂ ^ x) ∧
      Tendsto (fun x : ℕ ↦ (((r : ℂ)⁻¹ • B) ^ x)) atTop (𝓝 P) := by
  have hKKH : K * Kᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hK
  have hKHK : Kᴴ * K = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hK
  have hpow : ∀ x : ℕ, B ^ x = K * A ^ x * Kᴴ := fun x ↦ by
    induction x with
    | zero => simp [hKKH]
    | succ x ih =>
      rw [pow_succ, pow_succ, ih, hconjA]
      calc (K * A ^ x * Kᴴ) * (K * A * Kᴴ)
          = K * A ^ x * (Kᴴ * K) * A * Kᴴ := by simp only [Matrix.mul_assoc]
        _ = K * (A ^ x * A) * Kᴴ := by rw [hKHK, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro μ v hv hBv hμ
    have hv' : Kᴴ *ᵥ v ≠ 0 := fun h0 ↦ hv <| by
      calc v = (K * Kᴴ) *ᵥ v := by rw [hKKH, Matrix.one_mulVec]
        _ = K *ᵥ (Kᴴ *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    have hAv' : A *ᵥ (Kᴴ *ᵥ v) = μ • (Kᴴ *ᵥ v) := by
      calc A *ᵥ (Kᴴ *ᵥ v) = (Kᴴ * K) *ᵥ (A *ᵥ (Kᴴ *ᵥ v)) := by rw [hKHK, Matrix.one_mulVec]
        _ = Kᴴ *ᵥ ((K * A * Kᴴ) *ᵥ v) := by
            simp only [← Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = Kᴴ *ᵥ (B *ᵥ v) := by rw [← hconjA]
        _ = μ • (Kᴴ *ᵥ v) := by rw [hBv, Matrix.mulVec_smul]
    obtain ⟨hμr, hP₁v⟩ := hgap.1 μ (Kᴴ *ᵥ v) hv' hAv' hμ
    refine ⟨hμr, ?_⟩
    calc P *ᵥ v = (K * P₁ * Kᴴ) *ᵥ v := by rw [hconjP]
      _ = K *ᵥ (P₁ *ᵥ (Kᴴ *ᵥ v)) := by simp only [← Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (K * Kᴴ) *ᵥ v := by rw [hP₁v, Matrix.mulVec_mulVec]
      _ = v := by rw [hKKH, Matrix.one_mulVec]
  · intro μ Ψ hΨ hΨB hμ
    have hΨ' : Ψ ᵥ* K ≠ 0 := fun h0 ↦ hΨ <| by
      calc Ψ = Ψ ᵥ* (K * Kᴴ) := by rw [hKKH, Matrix.vecMul_one]
        _ = (Ψ ᵥ* K) ᵥ* Kᴴ := (Matrix.vecMul_vecMul _ _ _).symm
        _ = 0 := by rw [h0, Matrix.zero_vecMul]
    have hΨ'A : (Ψ ᵥ* K) ᵥ* A = μ • (Ψ ᵥ* K) := by
      calc (Ψ ᵥ* K) ᵥ* A = ((Ψ ᵥ* K) ᵥ* A) ᵥ* (Kᴴ * K) := by rw [hKHK, Matrix.vecMul_one]
        _ = (Ψ ᵥ* (K * A * Kᴴ)) ᵥ* K := by
            simp only [← Matrix.vecMul_vecMul, Matrix.mul_assoc]
        _ = (Ψ ᵥ* B) ᵥ* K := by rw [← hconjA]
        _ = μ • (Ψ ᵥ* K) := by rw [hΨB, Matrix.smul_vecMul]
    obtain ⟨hμr, hΨ'P₁⟩ := hgap.2.1 μ (Ψ ᵥ* K) hΨ' hΨ'A hμ
    refine ⟨hμr, ?_⟩
    calc Ψ ᵥ* P = Ψ ᵥ* (K * P₁ * Kᴴ) := by rw [hconjP]
      _ = ((Ψ ᵥ* K) ᵥ* P₁) ᵥ* Kᴴ := by simp only [← Matrix.vecMul_vecMul, Matrix.mul_assoc]
      _ = Ψ ᵥ* (K * Kᴴ) := by rw [hΨ'P₁, Matrix.vecMul_vecMul]
      _ = Ψ := by rw [hKKH, Matrix.vecMul_one]
  · obtain ⟨lam₂, hlam₂, C, hC, hbd⟩ := hgap.2.2.1
    refine ⟨lam₂, hlam₂, C, hC, fun x ↦ ?_⟩
    have hsub : B ^ x - (r : ℂ) ^ x • P = K * (A ^ x - (r : ℂ) ^ x • P₁) * Kᴴ := by
      rw [hpow x, hconjP, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    have hKn : ‖K‖ ≤ 1 := by
      have hsq : ‖K‖ * ‖K‖ ≤ 1 := by
        rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hKHK]
        exact Matrix.l2_opNorm_one_le
      nlinarith [norm_nonneg K]
    have hKHn : ‖Kᴴ‖ ≤ 1 := by
      simpa [Matrix.l2_opNorm_conjTranspose] using hKn
    rw [hsub]
    calc ‖K * (A ^ x - (r : ℂ) ^ x • P₁) * Kᴴ‖
        ≤ ‖K * (A ^ x - (r : ℂ) ^ x • P₁)‖ * ‖Kᴴ‖ := norm_mul_le _ _
      _ ≤ (‖K‖ * ‖A ^ x - (r : ℂ) ^ x • P₁‖) * ‖Kᴴ‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * (C * lam₂ ^ x)) * 1 :=
          mul_le_mul (mul_le_mul hKn (hbd x) (norm_nonneg _) zero_le_one) hKHn
            (norm_nonneg _) (mul_nonneg zero_le_one (mul_nonneg hC.le (pow_nonneg hlam₂.1 x)))
      _ = C * lam₂ ^ x := by ring
  · have hfn : (fun x : ℕ ↦ (((r : ℂ)⁻¹ • B) ^ x)) =
        fun x : ℕ ↦ K * (((r : ℂ)⁻¹ • A) ^ x) * Kᴴ := by
      ext x i j
      have h1 : ((r : ℂ)⁻¹ • B) ^ x = K * ((r : ℂ)⁻¹ • A) ^ x * Kᴴ := by
        rw [smul_pow, smul_pow, hpow x, Matrix.mul_smul, Matrix.smul_mul]
      rw [h1]
    rw [hfn, hconjP]
    exact (tendsto_const_nhds.mul hgap.2.2.2).mul tendsto_const_nhds

/-- **Almost-sure left-transfer-matrix spectral gap for charged blocked dual-unitary circuits**:
for `1 ≤ m` and any left/right rank-2 soliton bases `UL, UR : U(2m)`, for
`genericChargedBlockMeasure m`-a.e. `bp : ChargedBlockParams m` and simultaneously for all
`z : ℕ`, `leftTransferMatrix (genericBlockedGate UL UR bp) z` has leading eigenspace projector
$P_{\mathrm{L}}^{\otimes z} = (\mathrm{foldedDephase}(\Pi^{\mathrm{L}}))^{\otimes z}$ with
eigenvalue $2m$, strict spectral-radius gap `< 2m`, exponential power decay, and convergence of
`((2m)⁻¹ • T^{\mathrm{L}}_z)^x` to `P_{\mathrm{L}}^{\otimes z}` (Eqs. (62)–(63)). -/
theorem ae_spectralGap_leftTransferMatrix_genericBlockedGate {m : ℕ} (hm : 1 ≤ m)
    (UL UR : Matrix.unitaryGroup (Fin (2 * m)) ℂ) :
    ∀ᵐ bp : ChargedBlockParams m ∂genericChargedBlockMeasure m, ∀ z : ℕ,
      let PL : Matrix (Fin z → FoldedSite (2 * m)) (Fin z → FoldedSite (2 * m)) ℂ :=
        Matrix.piKronecker fun _ : Fin z ↦ foldedDephase (rankTwoProj UL)
      (∀ (μ : ℂ) (v : (Fin z → FoldedSite (2 * m)) → ℂ), v ≠ 0 →
        leftTransferMatrix (genericBlockedGate UL UR bp) z *ᵥ v = μ • v →
        ((2 * m : ℕ) : ℝ) ≤ ‖μ‖ → μ = ((2 * m : ℕ) : ℂ) ∧ PL *ᵥ v = v) ∧
      (∀ (μ : ℂ) (Ψ : (Fin z → FoldedSite (2 * m)) → ℂ), Ψ ≠ 0 →
        Ψ ᵥ* leftTransferMatrix (genericBlockedGate UL UR bp) z = μ • Ψ →
        ((2 * m : ℕ) : ℝ) ≤ ‖μ‖ → μ = ((2 * m : ℕ) : ℂ) ∧ Ψ ᵥ* PL = Ψ) ∧
      (∃ lam₂ ∈ Set.Ico (0 : ℝ) ((2 * m : ℕ) : ℝ), ∃ C > 0, ∀ x : ℕ,
        ‖(leftTransferMatrix (genericBlockedGate UL UR bp) z) ^ x -
            ((2 * m : ℕ) : ℂ) ^ x • PL‖ ≤ C * lam₂ ^ x) ∧
      Tendsto (fun x : ℕ ↦
          ((((2 * m : ℕ) : ℂ)⁻¹ • leftTransferMatrix (genericBlockedGate UL UR bp) z) ^ x))
        atTop (𝓝 PL) := by
  filter_upwards [ae_spectralGap_leftTransferMatrix_genericBlockedGate_one_one hm] with bp hbp z
  let KL : Matrix (Fin z → FoldedSite (2 * m)) (Fin z → FoldedSite (2 * m)) ℂ :=
    Matrix.piKronecker fun _ : Fin z ↦ foldedSingle (UL : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)
  have hKL_unit : KL ∈ Matrix.unitaryGroup (Fin z → FoldedSite (2 * m)) ℂ :=
    Matrix.piKronecker_mem_unitaryGroup fun _ ↦ foldedSingle_mem_unitaryGroup UL.2
  have hconjT : leftTransferMatrix (genericBlockedGate UL UR bp) z =
      KL * leftTransferMatrix (genericBlockedGate 1 1 bp) z * KLᴴ := by
    simpa only [KL, genericBlockedGate_def] using
      conj_basis_leftTransferMatrix_blockedGate UL UR (fun α β ↦ leftDUGate (bp (α, β))) z
  have hconjP : (Matrix.piKronecker fun _ : Fin z ↦ foldedDephase (rankTwoProj UL)) =
      KL * (Matrix.piKronecker fun _ : Fin z ↦
        foldedDephase (rankTwoProj (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ))) * KLᴴ := by
    simp only [KL, Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul]
    congr 1; funext _; rw [foldedSingle_conjTranspose, foldedDephase_rankTwoProj]
    simp only [Matrix.mul_assoc, foldedSingle_conjTranspose]
  exact conj_unitary_spectralGap_transfer hKL_unit hconjT hconjP ((2 * m : ℕ) : ℝ) (hbp z)

/-- **Almost-sure right-transfer-matrix spectral gap for charged blocked dual-unitary circuits**:
for `1 ≤ m` and any left/right rank-2 soliton bases `UL, UR : U(2m)`, for
`genericChargedBlockMeasure m`-a.e. `bp : ChargedBlockParams m` and simultaneously for all
`z : ℕ`, `rightTransferMatrix (genericBlockedGate UL UR bp) z` has leading eigenspace projector
$P_{\mathrm{R}}^{\otimes z} = (\mathrm{foldedDephase}(\Pi^{\mathrm{R}}))^{\otimes z}$ with
eigenvalue $2m$, strict spectral-radius gap `< 2m`, exponential power decay, and convergence of
`((2m)⁻¹ • T^{\mathrm{R}}_z)^x` to `P_{\mathrm{R}}^{\otimes z}` (Eqs. (62), (64)). -/
theorem ae_spectralGap_rightTransferMatrix_genericBlockedGate {m : ℕ} (hm : 1 ≤ m)
    (UL UR : Matrix.unitaryGroup (Fin (2 * m)) ℂ) :
    ∀ᵐ bp : ChargedBlockParams m ∂genericChargedBlockMeasure m, ∀ z : ℕ,
      let PR : Matrix (Fin z → FoldedSite (2 * m)) (Fin z → FoldedSite (2 * m)) ℂ :=
        Matrix.piKronecker fun _ : Fin z ↦ foldedDephase (rankTwoProj UR)
      (∀ (μ : ℂ) (v : (Fin z → FoldedSite (2 * m)) → ℂ), v ≠ 0 →
        rightTransferMatrix (genericBlockedGate UL UR bp) z *ᵥ v = μ • v →
        ((2 * m : ℕ) : ℝ) ≤ ‖μ‖ → μ = ((2 * m : ℕ) : ℂ) ∧ PR *ᵥ v = v) ∧
      (∀ (μ : ℂ) (Ψ : (Fin z → FoldedSite (2 * m)) → ℂ), Ψ ≠ 0 →
        Ψ ᵥ* rightTransferMatrix (genericBlockedGate UL UR bp) z = μ • Ψ →
        ((2 * m : ℕ) : ℝ) ≤ ‖μ‖ → μ = ((2 * m : ℕ) : ℂ) ∧ Ψ ᵥ* PR = Ψ) ∧
      (∃ lam₂ ∈ Set.Ico (0 : ℝ) ((2 * m : ℕ) : ℝ), ∃ C > 0, ∀ x : ℕ,
        ‖(rightTransferMatrix (genericBlockedGate UL UR bp) z) ^ x -
            ((2 * m : ℕ) : ℂ) ^ x • PR‖ ≤ C * lam₂ ^ x) ∧
      Tendsto (fun x : ℕ ↦
          ((((2 * m : ℕ) : ℂ)⁻¹ • rightTransferMatrix (genericBlockedGate UL UR bp) z) ^ x))
        atTop (𝓝 PR) := by
  filter_upwards [ae_spectralGap_rightTransferMatrix_genericBlockedGate_one_one hm] with bp hbp z
  let KR : Matrix (Fin z → FoldedSite (2 * m)) (Fin z → FoldedSite (2 * m)) ℂ :=
    Matrix.piKronecker fun _ : Fin z ↦ foldedSingle (UR : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)
  have hKR_unit : KR ∈ Matrix.unitaryGroup (Fin z → FoldedSite (2 * m)) ℂ :=
    Matrix.piKronecker_mem_unitaryGroup fun _ ↦ foldedSingle_mem_unitaryGroup UR.2
  have hconjT : rightTransferMatrix (genericBlockedGate UL UR bp) z =
      KR * rightTransferMatrix (genericBlockedGate 1 1 bp) z * KRᴴ := by
    simpa only [KR, genericBlockedGate_def] using
      conj_basis_rightTransferMatrix_blockedGate UL UR (fun α β ↦ leftDUGate (bp (α, β))) z
  have hconjP : (Matrix.piKronecker fun _ : Fin z ↦ foldedDephase (rankTwoProj UR)) =
      KR * (Matrix.piKronecker fun _ : Fin z ↦
        foldedDephase (rankTwoProj (1 : Matrix.unitaryGroup (Fin (2 * m)) ℂ))) * KRᴴ := by
    simp only [KR, Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul]
    congr 1; funext _; rw [foldedSingle_conjTranspose, foldedDephase_rankTwoProj]
    simp only [Matrix.mul_assoc, foldedSingle_conjTranspose]
  exact conj_unitary_spectralGap_transfer hKR_unit hconjT hconjP ((2 * m : ℕ) : ℝ) (hbp z)

/-- **Main Appendix C Asymptotic Channel Convergence (Eqs. (62)–(64))**: for `1 ≤ m` and any
left/right rank-2 soliton bases `UL, UR : U(2m)`, for `genericChargedBlockMeasure m`-a.e.
`bp : ChargedBlockParams m` and simultaneously for all `z : ℕ`, normalized powers of both
`leftTransferMatrix` and `rightTransferMatrix` converge exponentially in `L²` operator norm to
tensor powers of the folded soliton dephasing channels `foldedDephase (rankTwoProj UL)` and
`foldedDephase (rankTwoProj UR)`. -/
theorem ae_asymptotic_chargedBlockedTransferMatrix {m : ℕ} (hm : 1 ≤ m)
    (UL UR : Matrix.unitaryGroup (Fin (2 * m)) ℂ) :
    ∀ᵐ bp : ChargedBlockParams m ∂genericChargedBlockMeasure m, ∀ z : ℕ,
      Tendsto (fun x : ℕ ↦
          ((((2 * m : ℕ) : ℂ)⁻¹ • leftTransferMatrix (genericBlockedGate UL UR bp) z) ^ x))
        atTop (𝓝 (Matrix.piKronecker fun _ : Fin z ↦ foldedDephase (rankTwoProj UL))) ∧
      Tendsto (fun x : ℕ ↦
          ((((2 * m : ℕ) : ℂ)⁻¹ • rightTransferMatrix (genericBlockedGate UL UR bp) z) ^ x))
        atTop (𝓝 (Matrix.piKronecker fun _ : Fin z ↦ foldedDephase (rankTwoProj UR))) := by
  filter_upwards [ae_spectralGap_leftTransferMatrix_genericBlockedGate hm UL UR,
    ae_spectralGap_rightTransferMatrix_genericBlockedGate hm UL UR] with bp hL hR z
  exact ⟨(hL z).2.2.2, (hR z).2.2.2⟩

end Papers.arxiv_2408_16750
