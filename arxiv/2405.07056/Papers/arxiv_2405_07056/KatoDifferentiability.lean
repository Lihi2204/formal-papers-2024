module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piero Deidda, Nicola Segala, Mario Putti,
   "Graph \({p}\)-Laplacian Eigenpairs as Saddle Points of a Family of Spectral Energy
   Functions", arXiv:2405.07056, https://arxiv.org/abs/2405.07056, DOI:
   https://doi.org/10.1137/24m1664769. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07056.SpectralContinuity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Kato Differentiability-Iff-Simplicity Equivalence and Eigenvalue Derivatives

Formalizes the Kato perturbation characterization (`Main.tex:625-626, 655`) and Lemma
`\label{lemma_eigenvalues_derivative}` (`Main.tex:693-718`) of Deidda–Segala–Putti
(`arXiv:2405.07056`), proving that at any nondegenerate finite positive eigenvalue `(μ₀, ν₀)`:
- Differentiability of `weightedEigenvalue` (or `energyFunctional`) on `ℳ⁺(E) × ℳ⁺(V \ B)` holds
  if and only if `weightedMultiplicity = 1`, and
- When `weightedMultiplicity = 1`, `(weightedEigenvalue)⁻¹` is strictly Fréchet differentiable with
  sensitivity form `eigFormCLM` matching `\label{lemma_eigenvalues_derivative}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_07056

open SimpleGraph Filter Topology
open scoped Matrix

/-! ### 1. Kato Converse: Differentiability Forces Simplicity (`Main.tex:625-626, 655`) -/

section KatoSimplicityAndDerivatives
variable {V : Type*} (G : SimpleGraph V) (B : Set V)

private lemma eig_const_of_mult [Fintype V] [DecidableRel G.Adj] [Fintype (InternalNode B)]
    [DecidableEq G.edgeSet] {ω : V → V → ℝ} (hω : ∀ x y, ω x y = ω y x) {μ₀ : G.edgeSet → ℝ}
    (hμ₀ : IsNonnegEdgeMeasure G μ₀) {ν₀ : InternalNode B → ℝ} (hν₀ : IsNonnegNodeWeight B ν₀)
    (hker₀ : degenerateKer G B ω μ₀ ν₀ = ⊥) {k : ℕ} (hk : k < Fintype.card (InternalNode B))
    (hres : resolventEigenvalue G B ω μ₀ ν₀ k < 1)
    (hmult : 2 ≤ weightedMultiplicity G B ω μ₀ ν₀ (weightedEigenvalue G B ω μ₀ ν₀ k))
    {e₀ : G.edgeSet} (he₀ : 0 < μ₀ e₀) :
    (∀ t ∈ Set.Icc (-(μ₀ e₀ / 2)) 0,
      weightedEigenvalue G B ω (μ₀ + t • Pi.single e₀ 1) ν₀ k =
        weightedEigenvalue G B ω μ₀ ν₀ k) ∨
    (∀ t ∈ Set.Ici (0 : ℝ),
      weightedEigenvalue G B ω (μ₀ + t • Pi.single e₀ 1) ν₀ k =
        weightedEigenvalue G B ω μ₀ ν₀ k) := by
  classical
  obtain ⟨r, _, f, _, hf_spec, hf_mono, hf_node, hf_grad, he_spec, _, _, _, hmult_eq⟩ :=
    exists_simultaneous_spectral_basis G B hω hμ₀ hν₀
  have hkr : k < r := lt_r_of_res_lt G B hker₀ hk (fun j ↦ (he_spec j).2.1) hres
  set lam₀ := weightedEigenvalue G B ω μ₀ ν₀ k; have hW₀ := wellDefinedSubspace_eq_top G B hker₀
  have hk₀ : k < Module.finrank ℝ (wellDefinedSubspace G B ω μ₀ ν₀) := by
    rwa [hW₀, finrank_top, finrank_nodes]
  let I := Finset.univ.filter fun i : Fin r ↦ weightedEigenvalue G B ω μ₀ ν₀ i.1 = lam₀
  have hI_card : 2 ≤ I.card := by
    have h0 := hmult_eq lam₀; rw [hker₀, finrank_bot, add_zero] at h0; linarith
  obtain ⟨m, hm_mem, hm_ne⟩ := Finset.exists_mem_ne hI_card ⟨k, hkr⟩
  have hm_eq : weightedEigenvalue G B ω μ₀ ν₀ m.1 = lam₀ := (Finset.mem_filter.mp hm_mem).2
  obtain ⟨⟨x, y⟩, hxy⟩ := Quot.exists_rep e₀.1
  let ℓ : (InternalNode B → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun g ↦ ((ω x y + ω y x) / 2) * (extendZero B g y - extendZero B g x)
      map_add' := fun g₁ g₂ ↦ by simp only [extendZero_add, Pi.add_apply]; ring
      map_smul' := fun c g ↦ by
        simp only [extendZero_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let Z : Submodule ℝ (InternalNode B → ℝ) := LinearMap.ker ℓ
  have hray_Z : ∀ (t : ℝ) g, g ∈ Z →
      weightedRayleighEReal G B ω (μ₀ + t • Pi.single e₀ 1) ν₀ g =
        weightedRayleighEReal G B ω μ₀ ν₀ g := fun t g hg ↦ by
    have hz : edgeGradAbs G B ω g e₀ = 0 := by
      rw [edgeGradAbs_def, ← hxy, Sym2.lift_mk]; exact abs_eq_zero.mpr (LinearMap.mem_ker.mp hg)
    have hg_eq :
        weightedGradNormSq G B ω (μ₀ + t • Pi.single e₀ 1) g = weightedGradNormSq G B ω μ₀ g := by
      simp only [weightedGradNormSq_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      refine Finset.sum_congr rfl fun e _ ↦ ?_; by_cases he : e = e₀ <;> simp [he, hz]
    simp only [weightedRayleighEReal_def, weightedRayleigh_def, hg_eq]
  have hfin_Z : ∀ W : Submodule ℝ (InternalNode B → ℝ), Module.Finite ℝ W →
      Module.finrank ℝ W ≤ Module.finrank ℝ (W ⊓ Z : Submodule ℝ (InternalNode B → ℝ)) + 1 := by
    intro W hFinW; let _ : Module.Finite ℝ W := hFinW
    let _ : Module.Finite ℝ (W ⊓ Z : Submodule ℝ (InternalNode B → ℝ)) := inferInstance
    let φ : LinearMap.ker (ℓ.domRestrict W) →ₗ[ℝ]
        (W ⊓ Z : Submodule ℝ (InternalNode B → ℝ)) :=
      { toFun := fun w ↦ ⟨w.1.1, w.1.2, LinearMap.mem_ker.mp w.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hker_le : Module.finrank ℝ (LinearMap.ker (ℓ.domRestrict W)) ≤
        Module.finrank ℝ (W ⊓ Z : Submodule ℝ (InternalNode B → ℝ)) :=
      LinearMap.finrank_le_finrank_of_injective (f := φ) fun a b h ↦ by
        rcases a with ⟨⟨x, hx⟩, hkx⟩; rcases b with ⟨⟨y, hy⟩, hky⟩
        simp only [φ, LinearMap.coe_mk, AddHom.coe_mk] at h; cases Subtype.mk.inj h; rfl
    have hrk := LinearMap.finrank_range_add_finrank_ker (ℓ.domRestrict W)
    have hrg : Module.finrank ℝ (LinearMap.range (ℓ.domRestrict W)) ≤ 1 :=
      (Submodule.finrank_le _).trans (by simp)
    omega
  have hμ₀' := (isNonnegEdgeMeasure_iff G μ₀).mp hμ₀
  let dir : G.edgeSet → ℝ := Pi.single e₀ 1
  have hmeas_t : ∀ {t : ℝ}, -(μ₀ e₀ / 2) ≤ t → IsNonnegEdgeMeasure G (μ₀ + t • dir) ∧
      ∀ e, (1 / 2 : ℝ) * μ₀ e ≤ (μ₀ + t • dir) e := fun {t} ht ↦ by
    have hge : ∀ e, (1 / 2 : ℝ) * μ₀ e ≤ (μ₀ + t • dir) e := fun e ↦ by
      by_cases he : e = e₀
      · subst he; simp only [dir, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same]
        linarith
      · simp only [dir, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne he, mul_zero,
          add_zero]; linarith [hμ₀' e]
    exact ⟨(isNonnegEdgeMeasure_iff G _).mpr fun e ↦ by linarith [hge e, hμ₀' e], hge⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hm_ne) with hmk | hkm
  · refine Or.inl fun t ht ↦ ?_; let μ_t : G.edgeSet → ℝ := μ₀ + t • dir
    obtain ⟨hμ_t, hhalf⟩ := hmeas_t ht.1
    have hle_t : ∀ e, μ_t e ≤ μ₀ e := fun e ↦ by
      by_cases he : e = e₀
      · subst he; simp only [μ_t, dir, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_eq_same]; linarith [ht.2]
      · simp [μ_t, dir, he]
    have hker_t := ker_bot_of_edge_ge G B hω hμ₀ (by norm_num) hhalf hν₀ hker₀
    have hkt : k < Module.finrank ℝ (wellDefinedSubspace G B ω μ_t ν₀) := by
      rw [wellDefinedSubspace_eq_top G B hker_t, finrank_top, finrank_nodes]; exact hk
    have hkm1_lt : k - 1 < r := lt_of_le_of_lt (Nat.sub_le k 1) hkr
    have hkm1_eq : weightedEigenvalue G B ω μ₀ ν₀ (k - 1) = lam₀ := le_antisymm
      (hf_mono (show (⟨k - 1, hkm1_lt⟩ : Fin r) ≤ ⟨k, hkr⟩ from Fin.le_def.mpr (Nat.sub_le k 1)))
      (hm_eq ▸ hf_mono (show m ≤ ⟨k - 1, hkm1_lt⟩ from Fin.le_def.mpr (Nat.le_pred_of_lt hmk)))
    have hE_ub : weightedEigenvalueEReal G B ω μ_t ν₀ k ≤ (lam₀ : EReal) := by
      simpa [weightedEigenvalueEReal_def, hk₀, hres] using
        ereal_mono_edge G B hω hμ_t hμ₀ hle_t hν₀ hker_t hker₀ hk
    have hE_lb : (lam₀ : EReal) ≤ weightedEigenvalueEReal G B ω μ_t ν₀ k := by
      rw [weightedEigenvalueEReal_eq_courantFischer G B hω hμ_t hν₀ hkt]; refine le_sInf ?_
      rintro _ ⟨W, ⟨_, hFinW, hDimW⟩, rfl⟩
      obtain ⟨W', hW'le, hFinW', hDimW'⟩ := LinearMap.BilinForm.exists_submodule_le_finrank_eq
        (W' := W ⊓ Z) (m := k) (by have h1 := hfin_Z W hFinW; rw [hDimW] at h1; omega)
      have hlt' : k - 1 < Module.finrank ℝ (wellDefinedSubspace G B ω μ₀ ν₀) := by
        rw [hW₀, finrank_top, finrank_nodes]; exact lt_of_le_of_lt (Nat.sub_le k 1) hk
      have hE_km1 : weightedEigenvalueEReal G B ω μ₀ ν₀ (k - 1) = (lam₀ : EReal) := by
        simp [weightedEigenvalueEReal_def, hlt', (hf_spec ⟨k - 1, hkm1_lt⟩).2.1, hkm1_eq]
      have hsub : W' ≤ wellDefinedSubspace G B ω μ₀ ν₀ := hW₀ ▸ le_top
      have hdim' : Module.finrank ℝ W' = (k - 1) + 1 := by
        have hk_pos : 0 < k := lt_of_le_of_lt (Nat.zero_le m.1) hmk
        omega
      have hmem_cf : sSup (weightedRayleighEReal G B ω μ₀ ν₀ '' {g | g ∈ W' ∧ g ≠ 0}) ∈
          (fun W : Submodule ℝ (InternalNode B → ℝ) ↦ sSup
            (weightedRayleighEReal G B ω μ₀ ν₀ '' {g | g ∈ W ∧ g ≠ 0})) ''
          {W | W ≤ wellDefinedSubspace G B ω μ₀ ν₀ ∧ Module.Finite ℝ W ∧
            Module.finrank ℝ W = (k - 1) + 1} := ⟨W', ⟨hsub, hFinW', hdim'⟩, rfl⟩
      refine ((hE_km1 ▸ weightedEigenvalueEReal_eq_courantFischer G B hω hμ₀ hν₀ hlt') ▸
        sInf_le hmem_cf).trans (sSup_le ?_)
      rintro _ ⟨g, ⟨hgW', hgne⟩, rfl⟩
      rw [← hray_Z t g (hW'le hgW').2]; exact le_sSup ⟨g, ⟨(hW'le hgW').1, hgne⟩, rfl⟩
    exact eig_eq_of_ereal G B hker_t hk (le_antisymm hE_ub hE_lb)
  · refine Or.inr fun t ht ↦ ?_; let μ_t : G.edgeSet → ℝ := μ₀ + t • dir
    obtain ⟨hμ_t, hhalf⟩ := hmeas_t (t := t) (by have ht0 : 0 ≤ t := ht; linarith [hμ₀' e₀])
    have hge_t : ∀ e, μ₀ e ≤ μ_t e := fun e ↦ by
      by_cases he : e = e₀
      · subst he; simp only [μ_t, dir, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_eq_same]; linarith [Set.mem_Ici.mp ht]
      · simp [μ_t, dir, he]
    have hker_t := ker_bot_of_edge_ge G B hω hμ₀ (by norm_num) hhalf hν₀ hker₀
    have hWt := wellDefinedSubspace_eq_top G B hker_t
    have hkt : k < Module.finrank ℝ (wellDefinedSubspace G B ω μ_t ν₀) := by
      rwa [hWt, finrank_top, finrank_nodes]
    have hmk' : k + 1 < r := lt_of_le_of_lt (Nat.succ_le_of_lt hkm) m.2
    have hkp1_eq : weightedEigenvalue G B ω μ₀ ν₀ (k + 1) = lam₀ := le_antisymm
      (hm_eq ▸ hf_mono
        (show (⟨k + 1, hmk'⟩ : Fin r) ≤ m from Fin.le_def.mpr (Nat.succ_le_of_lt hkm)))
      (hf_mono (show (⟨k, hkr⟩ : Fin r) ≤ ⟨k + 1, hmk'⟩ from Fin.le_def.mpr (Nat.le_succ k)))
    let W₀ := Submodule.span ℝ (Set.range fun i : Fin (k + 2) ↦ f ⟨i.1, by omega⟩)
    have hli : LinearIndependent ℝ (fun i : Fin (k + 2) ↦ f ⟨i.1, by omega⟩) :=
      LinearMap.BilinForm.linearIndependent_of_b_orthonormal (weightedNodeBilin B ν₀) fun a b ↦ by
        simpa [Fin.ext_iff] using hf_node ⟨a.1, by omega⟩ ⟨b.1, by omega⟩
    obtain ⟨W', hW'le, hFinW', hDimW'⟩ := LinearMap.BilinForm.exists_submodule_le_finrank_eq
      (W' := W₀ ⊓ Z) (m := k + 1) (by
        have h1 := hfin_Z W₀ inferInstance
        rw [finrank_span_eq_card hli, Fintype.card_fin] at h1; omega)
    have hE_lb : (lam₀ : EReal) ≤ weightedEigenvalueEReal G B ω μ_t ν₀ k := by
      simpa [weightedEigenvalueEReal_def, hk₀, hres] using
        ereal_mono_edge G B hω hμ₀ hμ_t hge_t hν₀ hker₀ hker_t hk
    have hE_ub : weightedEigenvalueEReal G B ω μ_t ν₀ k ≤ (lam₀ : EReal) := by
      rw [weightedEigenvalueEReal_eq_courantFischer G B hω hμ_t hν₀ hkt]
      refine sInf_le_of_le ⟨W', ⟨hWt ▸ le_top, hFinW', hDimW'⟩, rfl⟩ (sSup_le ?_)
      rintro _ ⟨v, ⟨hvW', hvne⟩, rfl⟩; rw [hray_Z t v (hW'le hvW').2, ← hkp1_eq]
      exact rayleigh_span_le_of_mono G B hf_mono hf_node hf_grad hmk' (hW'le hvW').1 hvne
    exact eig_eq_of_ereal G B hker_t hk (le_antisymm hE_ub hE_lb)

/-- **Kato Converse (edge slice)**: differentiability of `μ ↦ weightedEigenvalue G B ω μ ν₀ k`
within `ℳ⁺(E)` at a nondegenerate finite positive eigenvalue forces multiplicity `1`
(`Main.tex:625-626, 655`). -/
theorem weightedMultiplicity_eq_one_of_differentiableWithinAt_edge [Fintype V] [DecidableRel G.Adj]
    [Fintype (InternalNode B)] {ω : V → V → ℝ} (hω : ∀ x y, ω x y = ω y x)
    {μ₀ : G.edgeSet → ℝ} (hμ₀ : IsNonnegEdgeMeasure G μ₀) {ν₀ : InternalNode B → ℝ}
    (hν₀ : IsNonnegNodeWeight B ν₀) (hker₀ : degenerateKer G B ω μ₀ ν₀ = ⊥) {k : ℕ}
    (hk : k < Fintype.card (InternalNode B)) (hres : resolventEigenvalue G B ω μ₀ ν₀ k < 1)
    (hpos : 0 < weightedEigenvalue G B ω μ₀ ν₀ k)
    (hdiff : DifferentiableWithinAt ℝ (fun μ ↦ weightedEigenvalue G B ω μ ν₀ k)
      {μ | IsNonnegEdgeMeasure G μ} μ₀) :
    weightedMultiplicity G B ω μ₀ ν₀ (weightedEigenvalue G B ω μ₀ ν₀ k) = 1 := by
  classical
  set lam₀ := weightedEigenvalue G B ω μ₀ ν₀ k
  obtain ⟨r, _, _, _, _, _, _, _, he_spec, _, _, _, hmult_eq⟩ :=
    exists_simultaneous_spectral_basis G B hω hμ₀ hν₀
  have hkr : k < r := lt_r_of_res_lt G B hker₀ hk (fun j ↦ (he_spec j).2.1) hres
  have hge1 : 1 ≤ weightedMultiplicity G B ω μ₀ ν₀ lam₀ := by
    rw [hmult_eq lam₀, hker₀, finrank_bot, add_zero]
    exact Finset.card_pos.mpr ⟨⟨k, hkr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  by_contra hne; have hge2 : 2 ≤ weightedMultiplicity G B ω μ₀ ν₀ lam₀ := by omega
  let L := fderivWithin ℝ (fun μ ↦ weightedEigenvalue G B ω μ ν₀ k) {μ | IsNonnegEdgeMeasure G μ} μ₀
  have hL : HasFDerivWithinAt (fun μ ↦ weightedEigenvalue G B ω μ ν₀ k) L
      {μ | IsNonnegEdgeMeasure G μ} μ₀ := hdiff.hasFDerivWithinAt
  have hμ₀' := (isNonnegEdgeMeasure_iff G μ₀).mp hμ₀
  have hL_edge : ∀ e₀ : G.edgeSet, 0 < μ₀ e₀ → L (Pi.single e₀ 1) = 0 := fun e₀ he₀ ↦ by
    let g : ℝ → G.edgeSet → ℝ := fun t ↦ μ₀ + t • Pi.single e₀ 1
    have hg0 : g 0 = μ₀ := by simp [g]
    have hg : HasDerivAt g (Pi.single e₀ 1) 0 := by
      simpa [g] using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single e₀ (1 : ℝ))).const_add μ₀
    have hconst : ∀ {s : Set ℝ}, UniqueDiffWithinAt ℝ s 0 → 0 ∈ s →
        Set.MapsTo g s {μ | IsNonnegEdgeMeasure G μ} →
        (∀ t ∈ s, weightedEigenvalue G B ω (g t) ν₀ k = lam₀) → L (Pi.single e₀ 1) = 0 :=
      fun {s} hud h0 hmaps hc ↦ (hud.eq_deriv _ (hasDerivWithinAt_const (0 : ℝ) s lam₀)
        (((hg0 ▸ hL).comp_hasDerivWithinAt 0 hg.hasDerivWithinAt hmaps).congr
          (fun t ht ↦ (hc t ht).symm) (hc 0 h0).symm)).symm
    have hmem : ∀ {lo : ℝ}, -(μ₀ e₀) ≤ lo → ∀ t ∈ Set.Ici lo, IsNonnegEdgeMeasure G (g t) :=
      fun hlo t ht ↦ (isNonnegEdgeMeasure_iff G _).mpr fun e ↦ by
        by_cases he : e = e₀
        · subst he; simp only [g, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same]
          linarith [Set.mem_Ici.mp ht]
        · simp [g, he, hμ₀' e]
    rcases eig_const_of_mult G B hω hμ₀ hν₀ hker₀ hk hres hge2 he₀ with hcL | hcR
    · exact hconst ((uniqueDiffOn_Icc (by linarith : -(μ₀ e₀ / 2) < 0)) 0
          ⟨by linarith, le_rfl⟩) ⟨by linarith, le_rfl⟩
        (fun t ht ↦ hmem (by linarith) t ht.1) hcL
    · exact hconst (uniqueDiffWithinAt_Ici 0) le_rfl (fun t ht ↦ hmem (by linarith) t ht) hcR
  have hL_sum : L μ₀ = 0 := by
    rw [show μ₀ = ∑ e : G.edgeSet, μ₀ e • Pi.single e 1 by
      ext e'; simp [Finset.sum_apply, Pi.single_apply], map_sum]
    refine Finset.sum_eq_zero fun e _ ↦ ?_; rw [map_smul, smul_eq_mul]
    rcases eq_or_lt_of_le (hμ₀' e) with he0 | hepos
    · rw [← he0, zero_mul]
    · rw [hL_edge e hepos, mul_zero]
  have hL_pos : L μ₀ = lam₀ := by
    let g : ℝ → G.edgeSet → ℝ := fun s ↦ (1 + s) • μ₀
    have hg : HasDerivAt g μ₀ 0 := by
      simpa [g] using ((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).smul_const μ₀
    have hd : HasDerivWithinAt ((fun μ ↦ weightedEigenvalue G B ω μ ν₀ k) ∘ g)
        (L μ₀) (Set.Ici (0 : ℝ)) 0 :=
      ((show g 0 = μ₀ by simp [g]) ▸ hL).comp_hasDerivWithinAt 0 hg.hasDerivWithinAt fun s hs ↦
        (isNonnegEdgeMeasure_iff G _).mpr fun e ↦ mul_nonneg (by linarith [Set.mem_Ici.mp hs])
          (hμ₀' e)
    exact (uniqueDiffWithinAt_Ici 0).eq_deriv _
      (hd.congr (fun s hs ↦ (eig_smul_edge G B hω hμ₀ hν₀ hker₀ hk hres
        (by linarith [Set.mem_Ici.mp hs])).symm) (by simp [g]))
      (by simpa using ((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).mul_const lam₀
        |>.hasDerivWithinAt)
  linarith

/-- **Kato Converse (joint `(μ, ν)`)**: differentiability of `weightedEigenvalue` within
`ℳ⁺(E) × ℳ⁺(V \ B)` forces multiplicity `1`. -/
theorem weightedMultiplicity_eq_one_of_differentiableWithinAt [Fintype V] [DecidableRel G.Adj]
    [Fintype (InternalNode B)] {ω : V → V → ℝ} (hω : ∀ x y, ω x y = ω y x)
    {μ₀ : G.edgeSet → ℝ} (hμ₀ : IsNonnegEdgeMeasure G μ₀) {ν₀ : InternalNode B → ℝ}
    (hν₀ : IsNonnegNodeWeight B ν₀) (hker₀ : degenerateKer G B ω μ₀ ν₀ = ⊥) {k : ℕ}
    (hk : k < Fintype.card (InternalNode B)) (hres : resolventEigenvalue G B ω μ₀ ν₀ k < 1)
    (hpos : 0 < weightedEigenvalue G B ω μ₀ ν₀ k)
    (hdiff : DifferentiableWithinAt ℝ
      (fun q : (G.edgeSet → ℝ) × (InternalNode B → ℝ) ↦ weightedEigenvalue G B ω q.1 q.2 k)
      {q | IsNonnegEdgeMeasure G q.1 ∧ IsNonnegNodeWeight B q.2} (μ₀, ν₀)) :
    weightedMultiplicity G B ω μ₀ ν₀ (weightedEigenvalue G B ω μ₀ ν₀ k) = 1 :=
  weightedMultiplicity_eq_one_of_differentiableWithinAt_edge G B hω hμ₀ hν₀ hker₀ hk hres hpos
    (hdiff.comp (f := fun _μ ↦ (_μ, ν₀)) μ₀
      (differentiableAt_id.prodMk (differentiableAt_const ν₀)).differentiableWithinAt
      fun _μ hμ ↦ ⟨hμ, hν₀⟩)

/-! ### 2. Kato Forward Direction and Lemma `\label{lemma_eigenvalues_derivative}` -/

private noncomputable def lapBilinCLM [Fintype V] [DecidableRel G.Adj] (ω : V → V → ℝ) :
    (G.edgeSet → ℝ) →L[ℝ] (InternalNode B → ℝ) →L[ℝ] (InternalNode B → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun μ ↦ (weightedLaplacianLinearMap G B ω μ).toContinuousLinearMap
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ funext fun _ ↦ by
        simp only [LinearMap.coe_toContinuousLinearMap', weightedLaplacianLinearMap_apply,
          weightedLaplacian_def, Pi.add_apply, add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
      map_smul' := fun c _ ↦ ContinuousLinearMap.ext fun _ ↦ funext fun _ ↦ by
        simp only [LinearMap.coe_toContinuousLinearMap', weightedLaplacianLinearMap_apply,
          weightedLaplacian_def, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_apply,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring }

private noncomputable def nodeMulCLM [Fintype V] :
    (InternalNode B → ℝ) →L[ℝ] (InternalNode B → ℝ) →L[ℝ] (InternalNode B → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ν ↦ LinearMap.toContinuousLinearMap
        { toFun := fun f u ↦ ν u * f u
          map_add' := fun _ _ ↦ funext fun _ ↦ mul_add _ _ _
          map_smul' := fun _ _ ↦ funext fun _ ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ funext fun _ ↦ add_mul _ _ _
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ funext fun _ ↦ by
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_apply]; ring }

private noncomputable def nodePairCLM [Fintype V] [Fintype (InternalNode B)] :
    (InternalNode B → ℝ) →L[ℝ] (InternalNode B → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ν ↦ LinearMap.toContinuousLinearMap
        { toFun := fun f ↦ ∑ u : InternalNode B, ν u * f u
          map_add' := fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun c f ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring }
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c ν ↦ ContinuousLinearMap.ext fun f ↦ by
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }

/-- Linear sensitivity form
`dq ↦ a * weightedGradBilin dq.1 f₀ f₀ + b * weightedNodeBilin dq.2 f₀ f₀`. -/
noncomputable def eigFormCLM [Fintype V] [DecidableRel G.Adj] [Fintype (InternalNode B)]
    (ω : V → V → ℝ) (f₀ : InternalNode B → ℝ) (a b : ℝ) :
    ((G.edgeSet → ℝ) × (InternalNode B → ℝ)) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun dq ↦ a * weightedGradBilin G B ω dq.1 f₀ f₀ +
        b * weightedNodeBilin B dq.2 f₀ f₀
      map_add' := fun _ _ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, weightedGradBilin_def, weightedNodeBilin_eq_sum,
          Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring
      map_smul' := fun c dq ↦ by
        change a * weightedGradBilin G B ω (c • dq.1) f₀ f₀ +
            b * weightedNodeBilin B (c • dq.2) f₀ f₀ =
          c * (a * weightedGradBilin G B ω dq.1 f₀ f₀ + b * weightedNodeBilin B dq.2 f₀ f₀)
        simp only [weightedGradBilin_def, weightedNodeBilin_eq_sum, Pi.smul_apply, smul_eq_mul]
        have h1 : ∀ g : G.edgeSet → ℝ, (∑ e : G.edgeSet, c * dq.1 e * g e) =
            c * ∑ e : G.edgeSet, dq.1 e * g e := fun g ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        have h2 : (∑ u : InternalNode B, c * dq.2 u * f₀ u * f₀ u) =
            c * ∑ u : InternalNode B, dq.2 u * f₀ u * f₀ u := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [h1, h2]; ring }

lemma eigFormCLM_apply [Fintype V] [DecidableRel G.Adj] [Fintype (InternalNode B)]
    (ω : V → V → ℝ) (f₀ : InternalNode B → ℝ) (a b : ℝ)
    (dq : (G.edgeSet → ℝ) × (InternalNode B → ℝ)) :
    eigFormCLM G B ω f₀ a b dq =
      a * weightedGradBilin G B ω dq.1 f₀ f₀ + b * weightedNodeBilin B dq.2 f₀ f₀ := by rfl

/-- **Kato Forward Direction**: simplicity of `weightedEigenvalue G B ω μ₀ ν₀ k` implies strict
Fréchet differentiability of `(μ, ν) ↦ weightedEigenvalue G B ω μ ν k` with the exact sensitivity
linear functional `(dμ, dν) ↦ weightedGradBilin dμ f₀ f₀ - lam₀ * weightedNodeBilin dν f₀ f₀`. -/
theorem hasStrictFDerivAt_weightedEigenvalue_of_simple [Fintype V] [DecidableRel G.Adj]
    [Fintype (InternalNode B)] {ω : V → V → ℝ} (hω : ∀ x y, ω x y = ω y x) {μ₀ : G.edgeSet → ℝ}
    (hμ₀ : IsNonnegEdgeMeasure G μ₀) {ν₀ : InternalNode B → ℝ} (hν₀ : IsNonnegNodeWeight B ν₀)
    (hker₀ : degenerateKer G B ω μ₀ ν₀ = ⊥) {k : ℕ} (hk : k < Fintype.card (InternalNode B))
    (hres : resolventEigenvalue G B ω μ₀ ν₀ k < 1)
    (hmult : weightedMultiplicity G B ω μ₀ ν₀ (weightedEigenvalue G B ω μ₀ ν₀ k) = 1)
    {f₀ : InternalNode B → ℝ} (hf₀_eig : IsWeightedLaplacianEigenpair G B ω μ₀ ν₀
      (weightedEigenvalue G B ω μ₀ ν₀ k) f₀) (hf₀_norm : weightedNodeNormSq B ν₀ f₀ = 1) :
    let lam₀ := weightedEigenvalue G B ω μ₀ ν₀ k
    HasStrictFDerivAt (fun q : (G.edgeSet → ℝ) × (InternalNode B → ℝ) ↦
      weightedEigenvalue G B ω q.1 q.2 k)
      (eigFormCLM G B ω f₀ 1 (-lam₀)) (μ₀, ν₀) := by
  classical
  set lam₀ := weightedEigenvalue G B ω μ₀ ν₀ k
  let E₁ := (G.edgeSet → ℝ) × (InternalNode B → ℝ); let E₂ := (InternalNode B → ℝ) × ℝ
  let x₀ : E₁ × E₂ := ((μ₀, ν₀), (f₀, lam₀))
  let F : E₁ × E₂ → E₂ := fun ⟨⟨μ, ν⟩, ⟨f, lam⟩⟩ ↦
    (lapBilinCLM G B ω μ f - lam • nodeMulCLM B ν f, nodePairCLM B ν (nodeMulCLM B f f) - 1)
  let p₁ := ContinuousLinearMap.fst ℝ E₁ E₂; let p₂ := ContinuousLinearMap.snd ℝ E₁ E₂
  let pμ := (ContinuousLinearMap.fst ℝ (G.edgeSet → ℝ) (InternalNode B → ℝ)).comp p₁
  let pν := (ContinuousLinearMap.snd ℝ (G.edgeSet → ℝ) (InternalNode B → ℝ)).comp p₁
  let pf := (ContinuousLinearMap.fst ℝ (InternalNode B → ℝ) ℝ).comp p₂
  let pl := (ContinuousLinearMap.snd ℝ (InternalNode B → ℝ) ℝ).comp p₂
  let D : (E₁ × E₂) →L[ℝ] E₂ := LinearMap.toContinuousLinearMap
    { toFun := fun ⟨⟨dμ, dν⟩, ⟨df, dlam⟩⟩ ↦
        (lapBilinCLM G B ω dμ f₀ + lapBilinCLM G B ω μ₀ df -
          lam₀ • nodeMulCLM B dν f₀ - lam₀ • nodeMulCLM B ν₀ df - dlam • nodeMulCLM B ν₀ f₀,
        nodePairCLM B dν (nodeMulCLM B f₀ f₀) + 2 * weightedNodeBilin B ν₀ f₀ df)
      map_add' := fun ⟨⟨μ₁, ν₁⟩, ⟨f₁, l₁⟩⟩ ⟨⟨μ₂, ν₂⟩, ⟨f₂, l₂⟩⟩ ↦ Prod.ext (by
        dsimp only [E₁, E₂]
        simp only [Prod.fst_add, map_add, add_apply, add_smul, smul_add]
        abel)
        (by
          dsimp only [E₁, E₂]
          simp only [Prod.snd_add, map_add, add_apply]
          ring)
      map_smul' := fun c ⟨⟨dμ, dν⟩, ⟨df, dlam⟩⟩ ↦ Prod.ext (by
        dsimp only [E₁, E₂]
        simp only [RingHom.id_apply, Prod.smul_mk, map_smul, smul_apply,
          smul_eq_mul, smul_add, smul_sub, mul_smul, smul_comm lam₀ c])
        (by
          dsimp only [E₁, E₂]
          simp only [RingHom.id_apply, Prod.smul_mk, map_smul, smul_apply, smul_eq_mul]
          ring) }
  have dF : HasStrictFDerivAt F D x₀ := by
    have d1 := (lapBilinCLM G B ω).hasStrictFDerivAt_of_bilinear
      (pμ.hasStrictFDerivAt (x := x₀)) (pf.hasStrictFDerivAt (x := x₀))
    have d2 := (pl.hasStrictFDerivAt (x := x₀)).smul ((nodeMulCLM B).hasStrictFDerivAt_of_bilinear
      (pν.hasStrictFDerivAt (x := x₀)) (pf.hasStrictFDerivAt (x := x₀)))
    have d3 := ((nodePairCLM B).hasStrictFDerivAt_of_bilinear (pν.hasStrictFDerivAt (x := x₀))
      ((nodeMulCLM B).hasStrictFDerivAt_of_bilinear (pf.hasStrictFDerivAt (x := x₀))
        (pf.hasStrictFDerivAt (x := x₀)))).sub (hasStrictFDerivAt_const 1 x₀)
    refine ((d1.sub d2).prodMk d3).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨⟨dμ, dν⟩, ⟨df, dlam⟩⟩ ↦ Prod.ext ?_ ?_)
    · simp only [ContinuousLinearMap.prod_apply, sub_apply, add_apply, smul_apply, smul_add,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.precompR_apply,
        ContinuousLinearMap.precompL_apply,
        ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        LinearMap.coe_mk, AddHom.coe_mk, x₀, p₁, p₂, pμ, pν, pf, pl,
        D, LinearMap.coe_toContinuousLinearMap']
      abel
    · simp only [ContinuousLinearMap.prod_apply, sub_apply, add_apply, smul_apply,
        Pi.add_apply, sub_zero,
        ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply,
        ContinuousLinearMap.compL_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        LinearMap.coe_mk, AddHom.coe_mk,
        x₀, p₁, p₂, pν, pf, nodePairCLM, nodeMulCLM, D, LinearMap.coe_toContinuousLinearMap',
        weightedNodeBilin_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ by ring
  have hdot_id : ∀ {ν g h : InternalNode B → ℝ},
      g ⬝ᵥ nodeMulCLM B ν h = weightedNodeBilin B ν g h := fun {ν g h} ↦ by
    simp only [nodeMulCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      dotProduct, weightedNodeBilin_eq_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hlap_f₀ : ∀ g, f₀ ⬝ᵥ weightedLaplacian G B ω μ₀ g = lam₀ * weightedNodeBilin B ν₀ f₀ g :=
    fun g ↦ by
      rw [← weightedGradBilin_eq_dotProduct_weightedLaplacian G B hω,
        (weightedGradBilin_isSymm G B ω μ₀).eq,
        weightedGradBilin_eq_dotProduct_weightedLaplacian G B hω,
        show weightedLaplacian G B ω μ₀ f₀ = fun u ↦ lam₀ * ν₀ u * f₀ u from funext hf₀_eig.eq,
        dotProduct_mul_weight_eq, (weightedNodeBilin_isSymm B ν₀).eq]
  have hnorm1 : weightedNodeBilin B ν₀ f₀ f₀ = 1 := by rwa [weightedNodeBilin_self]
  let L₂ : E₂ →L[ℝ] E₂ := D ∘L ContinuousLinearMap.inr ℝ E₁ E₂
  have hL₂_inj : Function.Injective L₂ := LinearMap.ker_eq_bot.mp <|
    (Submodule.eq_bot_iff _).mpr fun ⟨df, dlam⟩ hmem ↦ by
      have h0 : D ((0, 0), (df, dlam)) = 0 := LinearMap.mem_ker.mp hmem
      change (lapBilinCLM G B ω 0 f₀ + lapBilinCLM G B ω μ₀ df -
          lam₀ • nodeMulCLM B 0 f₀ - lam₀ • nodeMulCLM B ν₀ df - dlam • nodeMulCLM B ν₀ f₀,
        nodePairCLM B 0 (nodeMulCLM B f₀ f₀) + 2 * weightedNodeBilin B ν₀ f₀ df) = 0 at h0
      simp only [map_zero, zero_apply, zero_add, sub_zero, smul_zero] at h0
      have h01 : lapBilinCLM G B ω μ₀ df - lam₀ • nodeMulCLM B ν₀ df -
          dlam • nodeMulCLM B ν₀ f₀ = 0 := (Prod.ext_iff.mp h0).1
      have h02 : 2 * weightedNodeBilin B ν₀ f₀ df = 0 := (Prod.ext_iff.mp h0).2
      have hdot := congrArg (fun g ↦ f₀ ⬝ᵥ g) h01
      rw [dotProduct_zero] at hdot
      have hlap_df : f₀ ⬝ᵥ lapBilinCLM G B ω μ₀ df = lam₀ * weightedNodeBilin B ν₀ f₀ df := by
        rw [show lapBilinCLM G B ω μ₀ df = weightedLaplacian G B ω μ₀ df by
          simp [lapBilinCLM, weightedLaplacianLinearMap_apply]]
        exact hlap_f₀ df
      simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, hdot_id, hnorm1, hlap_df] at hdot
      have hdm : dlam = 0 := by linarith
      have hdf_eig : df ∈ weightedEigenspace G B ω μ₀ ν₀ lam₀ := (mem_weightedEigenspace_iff ..).mpr
        fun u ↦ by
          have hu := congrFun h01 u
          simp only [Pi.zero_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            lapBilinCLM, nodeMulCLM, LinearMap.coe_toContinuousLinearMap',
            weightedLaplacianLinearMap_apply, LinearMap.coe_mk, AddHom.coe_mk, hdm,
            zero_mul, sub_zero] at hu; linarith
      have hsp : weightedEigenspace G B ω μ₀ ν₀ lam₀ = Submodule.span ℝ {f₀} :=
        (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
          ((mem_weightedEigenspace_iff ..).mpr fun u ↦ by rw [hf₀_eig.eq u])))
          (by rw [finrank_span_singleton hf₀_eig.ne_zero, ← weightedMultiplicity_def, hmult])).symm
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hsp ▸ hdf_eig)
      have hc0 : c = 0 := by
        have h2 : weightedNodeBilin B ν₀ f₀ (c • f₀) = c := by
          rw [map_smul, smul_eq_mul, weightedNodeBilin_self, hf₀_norm, mul_one]
        rw [← hc, h2] at h02; linarith
      exact Prod.ext (show df = 0 by rw [← hc, hc0, zero_smul]) hdm
  have hL₂_inv : L₂.IsInvertible := by
    let e : E₂ ≃ₗ[ℝ] E₂ := LinearEquiv.ofBijective L₂.toLinearMap
      ⟨hL₂_inj, LinearMap.injective_iff_surjective.mp hL₂_inj⟩
    rw [show L₂ = (e.toContinuousLinearEquiv : E₂ →L[ℝ] E₂) by ext x <;> rfl]
    exact ContinuousLinearMap.isInvertible_equiv
  let ψ := dF.implicitFunctionOfProdDomain hL₂_inv
  have hF0 : F x₀ = (0, 0) := Prod.ext (funext fun u ↦ by
      simp [F, x₀, lapBilinCLM, nodeMulCLM, hf₀_eig.eq u, mul_assoc])
    (by simp [F, x₀, nodePairCLM, nodeMulCLM,
      show ∑ u, ν₀ u * (f₀ u * f₀ u) = weightedNodeNormSq B ν₀ f₀ by
        simp [weightedNodeNormSq_eq_sum, sq], hf₀_norm])
  obtain ⟨r₀, _, _, _, hf_b_spec, hf_b_mono, _, _, he_b_spec, _, _, _, hmult_b⟩ :=
    exists_simultaneous_spectral_basis G B hω hμ₀ hν₀
  have hkr : k < r₀ := lt_r_of_res_lt G B hker₀ hk (fun j ↦ (he_b_spec j).2.1) hres
  let σ₀ := resolventEigenvalue G B ω μ₀ ν₀ k
  have hlam₀_nn : 0 ≤ lam₀ := (hf_b_spec ⟨k, hkr⟩).2.2.2
  have hσ₀_eq : σ₀ = lam₀ / (1 + lam₀) := by
    have hwd : lam₀ = σ₀ / (1 - σ₀) := weightedEigenvalue_def G B ω μ₀ ν₀ k
    have h1s : 1 - σ₀ ≠ 0 := sub_ne_zero.mpr hres.ne'
    rw [hwd, show 1 + σ₀ / (1 - σ₀) = 1 / (1 - σ₀) by field_simp [h1s]; ring,
      div_div_div_cancel_right₀ h1s, div_one]
  have hres_lt_of_lam : ∀ {j : ℕ} (hj : j < r₀), j ≠ k →
      (j < k → resolventEigenvalue G B ω μ₀ ν₀ j < σ₀) ∧
      (k < j → σ₀ < resolventEigenvalue G B ω μ₀ ν₀ j) := fun {j} hj hne ↦ by
    have hlam_ne : weightedEigenvalue G B ω μ₀ ν₀ j ≠ lam₀ := fun heq ↦ by
      have hsub : ({⟨j, hj⟩, ⟨k, hkr⟩} : Finset (Fin r₀)) ⊆ Finset.univ.filter fun i : Fin r₀ ↦
          weightedEigenvalue G B ω μ₀ ν₀ i.1 = lam₀ :=
        Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩,
          Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)⟩
      have h0 := hmult_b lam₀; rw [hker₀, finrank_bot, add_zero, hmult] at h0
      linarith [Finset.card_le_card hsub,
        Finset.card_pair (Fin.ne_of_val_ne hne : (⟨j, hj⟩ : Fin r₀) ≠ ⟨k, hkr⟩)]
    have hj_res := (hf_b_spec ⟨j, hj⟩).2.1
    refine ⟨fun hjk ↦ ?_, fun hkj ↦ ?_⟩ <;> by_contra hle <;> push Not at hle
    · have hlt : weightedEigenvalue G B ω μ₀ ν₀ j < lam₀ := lt_of_le_of_ne
        (hf_b_mono (Fin.le_def.mpr hjk.le : (⟨j, hj⟩ : Fin r₀) ≤ ⟨k, hkr⟩)) hlam_ne
      dsimp only [lam₀] at hlt
      rw [weightedEigenvalue_def, weightedEigenvalue_def,
        div_lt_div_iff₀ (sub_pos.mpr hj_res) (sub_pos.mpr hres)] at hlt; nlinarith
    · have hlt : lam₀ < weightedEigenvalue G B ω μ₀ ν₀ j := lt_of_le_of_ne
        (hf_b_mono (Fin.le_def.mpr hkj.le : (⟨k, hkr⟩ : Fin r₀) ≤ ⟨j, hj⟩)) hlam_ne.symm
      dsimp only [lam₀] at hlt
      rw [weightedEigenvalue_def, weightedEigenvalue_def,
        div_lt_div_iff₀ (sub_pos.mpr hres) (sub_pos.mpr hj_res)] at hlt; nlinarith
  let σ_lo : ℝ := if 0 < k then resolventEigenvalue G B ω μ₀ ν₀ (k - 1) else -1
  let σ_hi : ℝ := if k + 1 < Fintype.card (InternalNode B) then
    resolventEigenvalue G B ω μ₀ ν₀ (k + 1) else 1
  have hσ_lo_lt : σ_lo < σ₀ := by
    dsimp [σ_lo]; split_ifs with hk0
    · exact (hres_lt_of_lam (lt_of_le_of_lt (Nat.sub_le k 1) hkr) (by omega)).1 (by omega)
    · have : 0 ≤ σ₀ := by rw [hσ₀_eq]; positivity
      linarith
  have hσ_lt_hi : σ₀ < σ_hi ∧ σ_hi ≤ 1 := by
    dsimp [σ_hi]; split_ifs with hkp1
    · by_cases hk1r : k + 1 < r₀
      · exact ⟨(hres_lt_of_lam hk1r (by omega)).2 (by omega), (hf_b_spec ⟨k + 1, hk1r⟩).2.1.le⟩
      · have hj := (he_b_spec ⟨k + 1 - r₀, by
          rw [wellDefinedSubspace_eq_top G B hker₀, finrank_top, finrank_nodes]; omega⟩).2.1
        rw [show r₀ + (k + 1 - r₀) = k + 1 by omega] at hj; rw [hj]; exact ⟨hres, le_rfl⟩
    · exact ⟨hres, le_rfl⟩
  let η : ℝ := min (σ₀ - σ_lo) (σ_hi - σ₀) / 2
  have hη : 0 < η := half_pos (lt_min (sub_pos.mpr hσ_lo_lt) (sub_pos.mpr hσ_lt_hi.1))
  have : Nonempty (InternalNode B) := Fintype.card_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le k) hk)
  obtain ⟨δ, hδ, hball⟩ := resolvent_ball_unif G B hω hμ₀ hν₀ hker₀ (ε := 1) one_pos
  have hcont_lo : ∀ᶠ q in 𝓝 (μ₀, ν₀), 0 < k →
      resolventEigenvalue G B ω q.1 q.2 (k - 1) < σ₀ - η := by
    by_cases hk0 : 0 < k
    · exact ((continuousAt_resolventEigenvalue G B hω hμ₀ hν₀ hker₀ (k := k - 1)
        (by omega)).tendsto.eventually (Iio_mem_nhds (by
          have h1 : η ≤ (σ₀ - σ_lo) / 2 :=
            div_le_div_of_nonneg_right (min_le_left (σ₀ - σ_lo) (σ_hi - σ₀)) (by norm_num)
          dsimp [σ_lo] at hσ_lo_lt h1; simp only [hk0, ↓reduceIte] at hσ_lo_lt h1
          linarith))).mono fun _ hq _ ↦ hq
    · exact Eventually.of_forall fun _ h ↦ absurd h hk0
  have hcont_hi : ∀ᶠ q in 𝓝 (μ₀, ν₀), k + 1 < Fintype.card (InternalNode B) →
      σ₀ + η < resolventEigenvalue G B ω q.1 q.2 (k + 1) := by
    by_cases hkp1 : k + 1 < Fintype.card (InternalNode B)
    · exact ((continuousAt_resolventEigenvalue G B hω hμ₀ hν₀ hker₀ (k := k + 1)
        hkp1).tendsto.eventually (Ioi_mem_nhds (by
          have h1 := hσ_lt_hi.1
          have h2 : η ≤ (σ_hi - σ₀) / 2 :=
            div_le_div_of_nonneg_right (min_le_right (σ₀ - σ_lo) (σ_hi - σ₀)) (by norm_num)
          dsimp [σ_hi] at h1 h2; simp only [hkp1, ↓reduceIte] at h1 h2
          linarith))).mono fun _ hq _ ↦ hq
    · exact Eventually.of_forall fun _ h ↦ absurd h hkp1
  have hσψ : Tendsto (fun q ↦ (ψ q).2 / (1 + (ψ q).2)) (𝓝 (μ₀, ν₀)) (𝓝 σ₀) :=
    hσ₀_eq ▸ ((continuousAt_id.div (continuousAt_const.add continuousAt_id)
      (by linarith : (1 : ℝ) + lam₀ ≠ 0)).tendsto.comp ((continuous_snd.tendsto (f₀, lam₀)).comp
      (dF.tendsto_implicitFunctionOfProdDomain hL₂_inv)))
  have hψ_ev_eq : ∀ᶠ q in 𝓝 (μ₀, ν₀), (ψ q).2 = weightedEigenvalue G B ω q.1 q.2 k := by
    filter_upwards [dF.eventually_apply_implicitFunctionOfProdDomain hL₂_inv,
      ((continuous_snd.tendsto (f₀, lam₀)).comp
        (dF.tendsto_implicitFunctionOfProdDomain hL₂_inv)).eventually
          (Ioi_mem_nhds (by linarith : (-1 / 2 : ℝ) < lam₀)),
      ((continuous_fst.tendsto (f₀, lam₀)).comp
        (dF.tendsto_implicitFunctionOfProdDomain hL₂_inv)).eventually
          (isOpen_ne.mem_nhds hf₀_eig.ne_zero),
      hσψ.eventually (Ioo_mem_nhds (by linarith : σ₀ - η < σ₀) (by linarith : σ₀ < σ₀ + η)),
      Metric.ball_mem_nhds (μ₀, ν₀) hδ, hcont_lo, hcont_hi]
      with q hFq hlam_gt hf_ne hσq_mem hq_ball hlo hhi
    change (-1 / 2 : ℝ) < (ψ q).2 at hlam_gt
    rw [hF0] at hFq
    have hq_lap : weightedLaplacian G B ω q.1 (ψ q).1 = fun u ↦ (ψ q).2 * q.2 u * (ψ q).1 u := by
      have h1 := sub_eq_zero.mp (Prod.ext_iff.mp hFq).1; funext u
      simpa [lapBilinCLM, nodeMulCLM, mul_assoc] using congrFun h1 u
    obtain ⟨hpos_q, _, hW_q, _⟩ := hball q hq_ball
    obtain ⟨v_q, σ_q, hσ_q_mono, _, hv_A, hspan_q, hcf_q⟩ := spectral_decomp_top B
      (weightedGradBilin G B ω q.1) (pencilTotalBilin G B ω q.1 q.2)
      (weightedGradBilin_isSymm G B ω q.1) (pencilTotalBilin_isSymm G B ω q.1 q.2) hpos_q
    have hpair : ∀ i, ((1 + (ψ q).2) * σ_q i - (ψ q).2) *
        pencilTotalBilin G B ω q.1 q.2 (v_q i) (ψ q).1 = 0 := fun i ↦ by
      have hA_v : weightedGradBilin G B ω q.1 (v_q i) (ψ q).1 =
          (ψ q).2 * weightedNodeBilin B q.2 (v_q i) (ψ q).1 := by
        rw [(weightedGradBilin_isSymm G B ω q.1).eq,
          weightedGradBilin_eq_dotProduct_weightedLaplacian G B hω, hq_lap,
          dotProduct_mul_weight_eq]
      have hA_sp : weightedGradBilin G B ω q.1 (v_q i) (ψ q).1 =
          σ_q i * pencilTotalBilin G B ω q.1 q.2 (v_q i) (ψ q).1 := by
        nth_rw 1 [hspan_q (ψ q).1]; rw [map_sum]; simp only [map_smul, smul_eq_mul, hv_A, mul_ite,
          mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
      rw [pencilTotalBilin_def] at hA_sp ⊢; rw [hA_v] at hA_sp ⊢
      have h1 := congrArg ((1 + (ψ q).2) * ·) hA_sp
      linarith
    obtain ⟨i₀, hi₀⟩ : ∃ i, pencilTotalBilin G B ω q.1 q.2 (v_q i) (ψ q).1 ≠ 0 := by
      change (ψ q).1 ≠ 0 at hf_ne
      by_contra! hall; apply hf_ne; rw [hspan_q (ψ q).1]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hall i, zero_smul]
    have hσ_eq : σ_q i₀ = (ψ q).2 / (1 + (ψ q).2) := eq_div_of_mul_eq (by linarith)
      (by linear_combination (mul_eq_zero.mp (hpair i₀)).resolve_right hi₀)
    have hres_i₀ : resolventEigenvalue G B ω q.1 q.2 i₀.1 = σ_q i₀ := by
      rw [resolventEigenvalue_def, hW_q]; exact hcf_q i₀.1 i₀.2
    have hres_mono : ∀ {a b : ℕ}, a ≤ b → b < Fintype.card (InternalNode B) →
        resolventEigenvalue G B ω q.1 q.2 a ≤ resolventEigenvalue G B ω q.1 q.2 b :=
      fun {a b} hab hb ↦ by
        rw [resolventEigenvalue_def, resolventEigenvalue_def, hW_q,
          hcf_q a (lt_of_le_of_lt hab hb), hcf_q b hb]
        exact hσ_q_mono (Fin.le_def.mpr hab)
    have hi₀_k : i₀.1 = k := by
      rcases lt_trichotomy i₀.1 k with hlt | heq | hgt
      · linarith [hlo (by omega), hres_mono (by omega : i₀.1 ≤ k - 1) (by omega),
          hres_i₀, hσ_eq, hσq_mem.1]
      · exact heq
      · linarith [hhi (by omega), hres_mono (by omega : k + 1 ≤ i₀.1) i₀.2,
          hres_i₀, hσ_eq, hσq_mem.2]
    have h1p : (1 : ℝ) + (ψ q).2 ≠ 0 := by linarith
    rw [weightedEigenvalue_def, ← hi₀_k, hres_i₀, hσ_eq,
      show 1 - (ψ q).2 / (1 + (ψ q).2) = 1 / (1 + (ψ q).2) by field_simp [h1p]; ring,
      div_div_div_cancel_right₀ h1p, div_one]
  have hdl : HasStrictFDerivAt (fun q ↦ (ψ q).2) _ (μ₀, ν₀) :=
    (ContinuousLinearMap.snd ℝ (InternalNode B → ℝ) ℝ).hasStrictFDerivAt.comp (μ₀, ν₀)
      (dF.hasStrictFDerivAt_implicitFunctionOfProdDomain hL₂_inv)
  refine (hdl.congr_of_eventuallyEq hψ_ev_eq).congr_fderiv
    (ContinuousLinearMap.ext fun dq ↦ ?_)
  change (-(L₂.inverse (D (dq, 0)))).2 = eigFormCLM G B ω f₀ 1 (-lam₀) dq
  simp only [eigFormCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    one_mul, neg_mul]
  set v := -(L₂.inverse (D (dq, 0)))
  have hD_prod : D (dq, 0) + L₂ v = 0 := by simp [v, hL₂_inv.self_apply_inverse]
  have hsum : (D ((dq.1, dq.2), (v.1, v.2))).1 = 0 := by
    have h0 := congrArg Prod.fst hD_prod
    have heq : D (dq, (0 : E₂)) + L₂ v = D ((dq.1, dq.2), (v.1, v.2)) := by
      change D (dq, (0 : E₂)) + D (0, v) = D ((dq.1, dq.2), (v.1, v.2))
      rw [← map_add]; simp only [Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta]
    rwa [heq] at h0
  have hfst := congrArg (fun g ↦ f₀ ⬝ᵥ g) hsum
  rw [dotProduct_zero] at hfst
  change f₀ ⬝ᵥ (lapBilinCLM G B ω dq.1 f₀ + lapBilinCLM G B ω μ₀ v.1 -
    lam₀ • nodeMulCLM B dq.2 f₀ - lam₀ • nodeMulCLM B ν₀ v.1 - v.2 • nodeMulCLM B ν₀ f₀) = 0
    at hfst
  have h1 : f₀ ⬝ᵥ lapBilinCLM G B ω dq.1 f₀ = weightedGradBilin G B ω dq.1 f₀ f₀ := by
    simp only [lapBilinCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      weightedLaplacianLinearMap_apply]
    exact (weightedGradBilin_eq_dotProduct_weightedLaplacian G B hω dq.1 f₀ f₀).symm
  have h2 : f₀ ⬝ᵥ lapBilinCLM G B ω μ₀ v.1 = lam₀ * weightedNodeBilin B ν₀ f₀ v.1 := by
    simp only [lapBilinCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      weightedLaplacianLinearMap_apply]
    exact hlap_f₀ v.1
  simp only [dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, h1, h2, hdot_id,
    hnorm1] at hfst; linarith

/-- **Lemma `\label{lemma_eigenvalues_derivative}`** (`Main.tex:693-714`): for any simple
nondegenerate positive eigenvalue `lam₀ = weightedEigenvalue G B ω μ₀ ν₀ k` with eigenfunction `f₀`,
`q ↦ (weightedEigenvalue G B ω q.1 q.2 k)⁻¹` is strictly Fréchet differentiable at `(μ₀, ν₀)`. -/
theorem hasStrictFDerivAt_inv_weightedEigenvalue_of_simple [Fintype V] [DecidableRel G.Adj]
    [Fintype (InternalNode B)] {ω : V → V → ℝ} (hω : ∀ x y, ω x y = ω y x)
    {μ₀ : G.edgeSet → ℝ} (hμ₀ : IsNonnegEdgeMeasure G μ₀) {ν₀ : InternalNode B → ℝ}
    (hν₀ : IsNonnegNodeWeight B ν₀) (hker₀ : degenerateKer G B ω μ₀ ν₀ = ⊥) {k : ℕ}
    (hk : k < Fintype.card (InternalNode B)) (hres : resolventEigenvalue G B ω μ₀ ν₀ k < 1)
    (hpos : 0 < weightedEigenvalue G B ω μ₀ ν₀ k)
    (hmult : weightedMultiplicity G B ω μ₀ ν₀ (weightedEigenvalue G B ω μ₀ ν₀ k) = 1)
    {f₀ : InternalNode B → ℝ} (hf₀_eig : IsWeightedLaplacianEigenpair G B ω μ₀ ν₀
      (weightedEigenvalue G B ω μ₀ ν₀ k) f₀) :
    let lam₀ := weightedEigenvalue G B ω μ₀ ν₀ k
    HasStrictFDerivAt (fun q : (G.edgeSet → ℝ) × (InternalNode B → ℝ) ↦
      (weightedEigenvalue G B ω q.1 q.2 k)⁻¹)
      (eigFormCLM G B ω f₀ (-(lam₀ ^ 2 * weightedNodeNormSq B ν₀ f₀)⁻¹)
        (weightedGradNormSq G B ω μ₀ f₀)⁻¹) (μ₀, ν₀) := by
  set lam₀ := weightedEigenvalue G B ω μ₀ ν₀ k
  have hN : 0 < weightedNodeNormSq B ν₀ f₀ := nodeNormSq_pos_of_eigenpair G B hν₀ hker₀ hf₀_eig
  have hG : weightedGradNormSq G B ω μ₀ f₀ = lam₀ * weightedNodeNormSq B ν₀ f₀ := by
    have := hf₀_eig.weightedRayleigh_eq hω hN.ne'
    rw [weightedRayleigh_def, div_eq_iff hN.ne'] at this; exact this
  let c := (weightedNodeNormSq B ν₀ f₀) ^ (-(1 / 2 : ℝ))
  have hc : 0 < c := Real.rpow_pos_of_pos hN _
  have hc2 : c ^ 2 = (weightedNodeNormSq B ν₀ f₀)⁻¹ := by
    rw [← Real.rpow_two]; dsimp [c]
    rw [← Real.rpow_mul hN.le]; norm_num; exact Real.rpow_neg_one _
  have hcn : weightedNodeNormSq B ν₀ (c • f₀) = 1 := by
    rw [weightedNodeNormSq_smul, hc2]; exact inv_mul_cancel₀ hN.ne'
  have hd := (hasStrictDerivAt_inv hpos.ne').comp_hasStrictFDerivAt (μ₀, ν₀)
    (hasStrictFDerivAt_weightedEigenvalue_of_simple G B hω hμ₀ hν₀ hker₀ hk hres hmult
      (hf₀_eig.smul hc.ne') hcn)
  refine hd.congr_fderiv (ContinuousLinearMap.ext fun dq ↦ ?_)
  change (-(lam₀ ^ 2)⁻¹ • eigFormCLM G B ω (c • f₀) 1 (-lam₀)) dq =
    eigFormCLM G B ω f₀ (-(lam₀ ^ 2 * weightedNodeNormSq B ν₀ f₀)⁻¹)
      (weightedGradNormSq G B ω μ₀ f₀)⁻¹ dq
  simp only [smul_apply, eigFormCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, smul_eq_mul, weightedGradBilin_def, weightedNodeBilin_eq_sum]
  have hsg : (∑ e : G.edgeSet, dq.1 e * Sym2.lift ⟨fun x y ↦ ((ω x y + ω y x) / 2) ^ 2 *
      (extendZero B (c • f₀) x - extendZero B (c • f₀) y) *
        (extendZero B (c • f₀) x - extendZero B (c • f₀) y), fun x y ↦ by
          dsimp only; rw [add_comm (ω x y)]; ring⟩ e.1) =
      c ^ 2 * ∑ e : G.edgeSet, dq.1 e * Sym2.lift ⟨fun x y ↦ ((ω x y + ω y x) / 2) ^ 2 *
        (extendZero B f₀ x - extendZero B f₀ y) *
          (extendZero B f₀ x - extendZero B f₀ y), fun x y ↦ by
            dsimp only; rw [add_comm (ω x y)]; ring⟩ e.1 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ⟨s, _⟩ _ ↦ ?_
    induction s using Sym2.ind with | _ x y =>
      simp only [Sym2.lift_mk, extendZero_smul, Pi.smul_apply, smul_eq_mul]; ring
  have hsn : (∑ u : InternalNode B, dq.2 u * (c • f₀) u * (c • f₀) u) =
      c ^ 2 * ∑ u : InternalNode B, dq.2 u * f₀ u * f₀ u := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by simp [smul_eq_mul]; ring
  rw [hsg, hsn, hc2, hG]; field_simp [hpos.ne', hN.ne']; ring

/-- **Kato Equivalence**: on `ℳ⁺(E) × ℳ⁺(V \ B)`, differentiability of `weightedEigenvalue`
at a nondegenerate finite positive eigenvalue holds iff `mult = 1` (`Main.tex:625-626, 655`). -/
theorem differentiableWithinAt_weightedEigenvalue_iff_simple [Fintype V] [DecidableRel G.Adj]
    [Fintype (InternalNode B)] {ω : V → V → ℝ} (hω : ∀ x y, ω x y = ω y x)
    {μ₀ : G.edgeSet → ℝ} (hμ₀ : IsNonnegEdgeMeasure G μ₀) {ν₀ : InternalNode B → ℝ}
    (hν₀ : IsNonnegNodeWeight B ν₀) (hker₀ : degenerateKer G B ω μ₀ ν₀ = ⊥) {k : ℕ}
    (hk : k < Fintype.card (InternalNode B)) (hres : resolventEigenvalue G B ω μ₀ ν₀ k < 1)
    (hpos : 0 < weightedEigenvalue G B ω μ₀ ν₀ k) :
    DifferentiableWithinAt ℝ
      (fun q : (G.edgeSet → ℝ) × (InternalNode B → ℝ) ↦ weightedEigenvalue G B ω q.1 q.2 k)
      {q | IsNonnegEdgeMeasure G q.1 ∧ IsNonnegNodeWeight B q.2} (μ₀, ν₀) ↔
    weightedMultiplicity G B ω μ₀ ν₀ (weightedEigenvalue G B ω μ₀ ν₀ k) = 1 := by
  refine ⟨weightedMultiplicity_eq_one_of_differentiableWithinAt G B hω hμ₀ hν₀ hker₀ hk hres hpos,
    fun hmult ↦ ?_⟩
  obtain ⟨r, _, f, _, hf_spec, _, hf_node, _, he_spec, _, _, _, _⟩ :=
    exists_simultaneous_spectral_basis G B hω hμ₀ hν₀
  have hkr : k < r := lt_r_of_res_lt G B hker₀ hk (fun j ↦ (he_spec j).2.1) hres
  have hfn : weightedNodeNormSq B ν₀ (f ⟨k, hkr⟩) = 1 := by
    rw [← weightedNodeBilin_self]; simp [hf_node ⟨k, hkr⟩ ⟨k, hkr⟩]
  exact (hasStrictFDerivAt_weightedEigenvalue_of_simple G B hω hμ₀ hν₀ hker₀ hk hres hmult
    (hf_spec ⟨k, hkr⟩).2.2.1 hfn).differentiableAt.differentiableWithinAt

/-- **Kato Equivalence for `energyFunctional`** (`Main.tex:625-626, 655`): for `2 < p`,
differentiability of `energyFunctional` within `ℳ⁺(E) × ℳ⁺(V \ B)` holds iff `mult = 1`. -/
theorem differentiableWithinAt_energyFunctional_iff_simple [Fintype V] [DecidableRel G.Adj]
    [Fintype (InternalNode B)] {ω : V → V → ℝ} (hω : ∀ x y, ω x y = ω y x) {p : ℝ}
    (hp : 2 < p) {μ₀ : G.edgeSet → ℝ} (hμ₀ : IsNonnegEdgeMeasure G μ₀) {ν₀ : InternalNode B → ℝ}
    (hν₀ : IsNonnegNodeWeight B ν₀) (hker₀ : degenerateKer G B ω μ₀ ν₀ = ⊥) {k : ℕ}
    (hk : k < Fintype.card (InternalNode B)) (hres : resolventEigenvalue G B ω μ₀ ν₀ k < 1)
    (hpos : 0 < weightedEigenvalue G B ω μ₀ ν₀ k) :
    DifferentiableWithinAt ℝ
      (fun q : (G.edgeSet → ℝ) × (InternalNode B → ℝ) ↦ energyFunctional G B ω p k q.1 q.2)
      {q | IsNonnegEdgeMeasure G q.1 ∧ IsNonnegNodeWeight B q.2} (μ₀, ν₀) ↔
    weightedMultiplicity G B ω μ₀ ν₀ (weightedEigenvalue G B ω μ₀ ν₀ k) = 1 := by
  let S : Set ((G.edgeSet → ℝ) × (InternalNode B → ℝ)) :=
    {q | IsNonnegEdgeMeasure G q.1 ∧ IsNonnegNodeWeight B q.2}
  have he : DifferentiableWithinAt ℝ
      (fun q : (G.edgeSet → ℝ) × (InternalNode B → ℝ) ↦ edgeMass G p q.1) S (μ₀, ν₀) :=
    ((hasFDerivAt_edgeMass G hp μ₀).comp (μ₀, ν₀)
      (ContinuousLinearMap.fst ℝ (G.edgeSet → ℝ) (InternalNode B → ℝ)).hasFDerivAt
      ).differentiableAt.differentiableWithinAt
  have hn : DifferentiableWithinAt ℝ
      (fun q : (G.edgeSet → ℝ) × (InternalNode B → ℝ) ↦ nodeMass B p q.2) S (μ₀, ν₀) :=
    ((hasFDerivAt_nodeMass B hp ν₀).comp (μ₀, ν₀)
      (ContinuousLinearMap.snd ℝ (G.edgeSet → ℝ) (InternalNode B → ℝ)).hasFDerivAt
      ).differentiableAt.differentiableWithinAt
  rw [← differentiableWithinAt_weightedEigenvalue_iff_simple G B hω hμ₀ hν₀ hker₀ hk hres hpos]
  refine ⟨fun hE ↦ ?_, fun hw ↦ ?_⟩
  · have hinv : DifferentiableWithinAt ℝ
        (fun q : (G.edgeSet → ℝ) × (InternalNode B → ℝ) ↦ (weightedEigenvalue G B ω q.1 q.2 k)⁻¹)
        S (μ₀, ν₀) := by
      have hsub := (hE.add hn).sub he
      exact hsub.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by
        simp [energyFunctional_def]) (by simp [energyFunctional_def])
    have hev := (continuousAt_weightedEigenvalue G B hω hμ₀ hν₀ hker₀ hk hres).tendsto.eventually
      (Ioi_mem_nhds hpos)
    exact ((hasDerivAt_inv (inv_ne_zero hpos.ne')).differentiableAt.differentiableWithinAt.comp
      (μ₀, ν₀) hinv (Set.mapsTo_univ _ _)).congr_of_eventuallyEq
      ((hev.filter_mono nhdsWithin_le_nhds).mono fun q hq ↦ by simp) (by simp)
  · exact ((hw.inv hpos.ne').add he).sub hn |>.congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ by simp [energyFunctional_def]) (by simp [energyFunctional_def])

end KatoSimplicityAndDerivatives

end Papers.arxiv_2405_07056
