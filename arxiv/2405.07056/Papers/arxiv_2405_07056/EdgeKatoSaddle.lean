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

public import Papers.arxiv_2405_07056.EdgeSpectralEnergy

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Edge Kato Differentiability, Saddle Points of $\mathcal{E}^E_k$, and Non-Vacuity

Formalizes the Kato differentiability-iff-simplicity equivalence and smooth saddle-point
correspondence (`Main.tex:1794-1815`, `\eqref{edge_energy_functions}`) for the edge spectral
energy `edgeSpectralEnergy` (`\mathcal{E}^E_k`) of Deidda–Segala–Putti (`arXiv:2405.07056`):
- `edgeWeightedMultiplicity_eq_one_of_differentiableWithinAt` (Kato converse on
  `ℳ⁺(V \ B) × ℳ⁺(E)`);
- `hasStrictFDerivAt_edgeWeightedEigenvalue_of_simple`,
  `hasStrictFDerivAt_inv_edgeWeightedEigenvalue_of_simple`, and
  `differentiableWithinAt_edgeSpectralEnergy_iff_simple` (Kato forward direction);
- `edgeQEigenpair_of_saddle_edgeSpectralEnergy` and
  `pLaplacianEigenpair_of_saddle_edgeSpectralEnergy` (differentiable saddle points yield simple
  eigenvalues, edge $q$-eigenpairs, and dual $p$-Laplacian eigenpairs);
- `exists_fin_two_edgeSpectralEnergy_saddle_witness` (joint non-vacuity on `K_2` with `B = {0}`,
  `q = 3`, `p = 3 / 2`, `k = 0`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_07056

open SimpleGraph Filter Topology
open scoped Matrix InnerProductSpace

/-! ### 1. Edge Kato Converse: Differentiability Forces Simplicity -/

section EdgeKatoConverse
variable {V : Type*} (G : SimpleGraph V) (B : Set V)

private lemma edge_rayleigh_span_le_of_mono [Fintype V] [DecidableRel G.Adj]
    {ω : V → V → ℝ} {D : Digraph V} [DecidableRel D.Adj]
    {ν₀ : InternalNode B → ℝ} {μ₀ : G.edgeSet → ℝ} {r m : ℕ}
    {F : Fin r → (OrientedEdge D → ℝ)}
    (hF_mono : Monotone fun i : Fin r ↦ edgeWeightedEigenvalue G B ω D ν₀ μ₀ i.1)
    (hF_arc : ∀ i j : Fin r, weightedArcBilin G D μ₀ (F i) (F j) = if i = j then 1 else 0)
    (hF_grad : ∀ i j : Fin r, edgeGradBilin G B ω D ν₀ (F i) (F j) =
      if i = j then edgeWeightedEigenvalue G B ω D ν₀ μ₀ i.1 else 0)
    (hmr : m < r) {X : OrientedEdge D → ℝ}
    (hX : X ∈ Submodule.span ℝ (Set.range fun i : Fin (m + 1) ↦ F ⟨i.1, by omega⟩))
    (hXne : X ≠ 0) :
    edgeWeightedRayleighEReal G B ω D ν₀ μ₀ X ≤
      (edgeWeightedEigenvalue G B ω D ν₀ μ₀ m : EReal) := by
  have _ : Fintype (InternalNode B) := Fintype.ofFinite (InternalNode B)
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hX
  have hvn : weightedArcNormSq G D μ₀ (∑ i : Fin (m + 1), c i • F ⟨i.1, by omega⟩) =
      ∑ i : Fin (m + 1), c i ^ 2 := by
    rw [← weightedArcBilin_self]; simp only [map_sum, LinearMap.sum_apply, map_smul,
      LinearMap.smul_apply, smul_eq_mul, hF_arc]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Fin.ext_iff, Fin.val_ne_of_ne hj])
        (fun h ↦ absurd (Finset.mem_univ i) h)]; simp; ring
  have hvg : weightedNodeNormSq B ν₀
      (edgeDiv G B ω D (∑ i : Fin (m + 1), c i • F ⟨i.1, by omega⟩)) =
      ∑ i : Fin (m + 1), c i ^ 2 * edgeWeightedEigenvalue G B ω D ν₀ μ₀ i.1 := by
    rw [← edgeGradBilin_self]; simp only [map_sum, LinearMap.sum_apply, map_smul,
      LinearMap.smul_apply, smul_eq_mul, hF_grad]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Fin.ext_iff, Fin.val_ne_of_ne hj])
        (fun h ↦ absurd (Finset.mem_univ i) h)]; simp; ring
  have hn_pos : 0 < weightedArcNormSq G D μ₀ (∑ i : Fin (m + 1), c i • F ⟨i.1, by omega⟩) := by
    obtain ⟨i₀, hi₀⟩ : ∃ i, c i ≠ 0 := by by_contra! hall; apply hXne; simp [hall]
    rw [hvn]; exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨i₀, Finset.mem_univ _, sq_pos_of_ne_zero hi₀⟩
  rw [edgeWeightedRayleighEReal_def, ite_eq_right_iff.mpr fun h ↦ absurd h hn_pos.ne',
    EReal.coe_le_coe_iff, edgeWeightedRayleigh_def, div_le_iff₀ hn_pos, hvn, hvg, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ by
    nlinarith [hF_mono (show (⟨i.1, by omega⟩ : Fin r) ≤ ⟨m, hmr⟩ from
      Fin.le_def.mpr (Nat.le_of_lt_succ i.2)), sq_nonneg (c i)]

private lemma edge_eig_const_of_mult [Fintype V] [DecidableRel G.Adj]
    [DecidableEq (InternalNode B)] {ω : V → V → ℝ} {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsOrientationOf G) {ν₀ : InternalNode B → ℝ} (hν₀ : IsNonnegNodeWeight B ν₀)
    {μ₀ : G.edgeSet → ℝ} (hμ₀ : IsNonnegEdgeMeasure G μ₀)
    (hker₀ : edgeDegenerateKer G B ω D ν₀ μ₀ = ⊥) {k : ℕ}
    (hk : k < Fintype.card (OrientedEdge D)) (hres : edgeResolventEigenvalue G B ω D ν₀ μ₀ k < 1)
    (hmult : 2 ≤ edgeWeightedMultiplicity G B ω D ν₀ μ₀
      (edgeWeightedEigenvalue G B ω D ν₀ μ₀ k))
    {u₀ : InternalNode B} (hu₀ : 0 < ν₀ u₀) :
    (∀ t ∈ Set.Icc (-(ν₀ u₀ / 2)) 0,
      edgeWeightedEigenvalue G B ω D (ν₀ + t • Pi.single u₀ 1) μ₀ k =
        edgeWeightedEigenvalue G B ω D ν₀ μ₀ k) ∨
    (∀ t ∈ Set.Ici (0 : ℝ),
      edgeWeightedEigenvalue G B ω D (ν₀ + t • Pi.single u₀ 1) μ₀ k =
        edgeWeightedEigenvalue G B ω D ν₀ μ₀ k) := by
  classical
  have _ : Fintype (InternalNode B) := Fintype.ofFinite (InternalNode B)
  obtain ⟨r, _, F, _, hF_spec, hF_mono, hF_arc, hF_grad, hE_spec, _, _, _, hmult_eq⟩ :=
    exists_edge_simultaneous_spectral_basis G B ω hD hν₀ hμ₀
  have hkr : k < r := edge_lt_r_of_res_lt hker₀ hk (fun j ↦ (hE_spec j).2.1) hres
  set eta₀ := edgeWeightedEigenvalue G B ω D ν₀ μ₀ k
  have hW₀ := edgeWellDefinedSubspace_eq_top B ω hker₀
  have hk₀ : k < Module.finrank ℝ (edgeWellDefinedSubspace G B ω D ν₀ μ₀) := by
    rwa [hW₀, finrank_top, finrank_arcs]
  let I := Finset.univ.filter fun i : Fin r ↦ edgeWeightedEigenvalue G B ω D ν₀ μ₀ i.1 = eta₀
  have hI_card : 2 ≤ I.card := by
    have h0 := hmult_eq eta₀; rw [hker₀, finrank_bot, add_zero] at h0; linarith
  obtain ⟨m, hm_mem, hm_ne⟩ := Finset.exists_mem_ne hI_card ⟨k, hkr⟩
  have hm_eq : edgeWeightedEigenvalue G B ω D ν₀ μ₀ m.1 = eta₀ := (Finset.mem_filter.mp hm_mem).2
  let ℓ : (OrientedEdge D → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun X ↦ edgeDiv G B ω D X u₀
      map_add' := fun X₁ X₂ ↦ by rw [edgeDiv_add, Pi.add_apply]
      map_smul' := fun c X ↦ by
        rw [edgeDiv_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_eq_mul] }
  let Z : Submodule ℝ (OrientedEdge D → ℝ) := LinearMap.ker ℓ
  have hray_Z : ∀ (t : ℝ) X, X ∈ Z →
      edgeWeightedRayleighEReal G B ω D (ν₀ + t • Pi.single u₀ 1) μ₀ X =
        edgeWeightedRayleighEReal G B ω D ν₀ μ₀ X := fun t X hX ↦ by
    have hz : edgeDiv G B ω D X u₀ = 0 := LinearMap.mem_ker.mp hX
    have hg_eq : weightedNodeNormSq B (ν₀ + t • Pi.single u₀ 1) (edgeDiv G B ω D X) =
        weightedNodeNormSq B ν₀ (edgeDiv G B ω D X) := by
      simp only [weightedNodeNormSq_eq_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply]
      refine Finset.sum_congr rfl fun u _ ↦ ?_; by_cases hu : u = u₀ <;> simp [hu, hz]
    simp only [edgeWeightedRayleighEReal_def, edgeWeightedRayleigh_def, hg_eq]
  have hfin_Z : ∀ W : Submodule ℝ (OrientedEdge D → ℝ), Module.Finite ℝ W →
      Module.finrank ℝ W ≤ Module.finrank ℝ (W ⊓ Z : Submodule ℝ (OrientedEdge D → ℝ)) + 1 := by
    intro W hFinW; let _ : Module.Finite ℝ W := hFinW
    let _ : Module.Finite ℝ (W ⊓ Z : Submodule ℝ (OrientedEdge D → ℝ)) := inferInstance
    let φ : LinearMap.ker (ℓ.domRestrict W) →ₗ[ℝ]
        (W ⊓ Z : Submodule ℝ (OrientedEdge D → ℝ)) :=
      { toFun := fun w ↦ ⟨w.1.1, w.1.2, LinearMap.mem_ker.mp w.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hker_le : Module.finrank ℝ (LinearMap.ker (ℓ.domRestrict W)) ≤
        Module.finrank ℝ (W ⊓ Z : Submodule ℝ (OrientedEdge D → ℝ)) :=
      LinearMap.finrank_le_finrank_of_injective (f := φ) fun a b h ↦ by
        rcases a with ⟨⟨x, hx⟩, hkx⟩; rcases b with ⟨⟨y, hy⟩, hky⟩
        simp only [φ, LinearMap.coe_mk, AddHom.coe_mk] at h; cases Subtype.mk.inj h; rfl
    have hrk := LinearMap.finrank_range_add_finrank_ker (ℓ.domRestrict W)
    have hrg : Module.finrank ℝ (LinearMap.range (ℓ.domRestrict W)) ≤ 1 :=
      (Submodule.finrank_le _).trans (by simp)
    omega
  have hν₀' := (isNonnegNodeWeight_iff B ν₀).mp hν₀
  let dir : InternalNode B → ℝ := Pi.single u₀ 1
  have hmeas_t : ∀ {t : ℝ}, -(ν₀ u₀ / 2) ≤ t → IsNonnegNodeWeight B (ν₀ + t • dir) ∧
      ∀ u, (1 / 2 : ℝ) * ν₀ u ≤ (ν₀ + t • dir) u := fun {t} ht ↦ by
    have hge : ∀ u, (1 / 2 : ℝ) * ν₀ u ≤ (ν₀ + t • dir) u := fun u ↦ by
      by_cases hu : u = u₀
      · subst hu; simp only [dir, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same]
        linarith
      · simp only [dir, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hu, mul_zero,
          add_zero]; linarith [hν₀' u]
    exact ⟨(isNonnegNodeWeight_iff B _).mpr fun u ↦ by linarith [hge u, hν₀' u], hge⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hm_ne) with hmk | hkm
  · refine Or.inl fun t ht ↦ ?_; let ν_t : InternalNode B → ℝ := ν₀ + t • dir
    obtain ⟨hν_t, hhalf⟩ := hmeas_t ht.1
    have hle_t : ∀ u, ν_t u ≤ ν₀ u := fun u ↦ by
      by_cases hu : u = u₀
      · subst hu; simp only [ν_t, dir, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_eq_same]; linarith [ht.2]
      · simp [ν_t, dir, hu]
    have hker_t := edge_ker_bot_of_node_ge G B ω hD hν₀ (by norm_num) hhalf hμ₀ hker₀
    have hkt : k < Module.finrank ℝ (edgeWellDefinedSubspace G B ω D ν_t μ₀) := by
      rw [edgeWellDefinedSubspace_eq_top B ω hker_t, finrank_top, finrank_arcs]; exact hk
    have hkm1_lt : k - 1 < r := lt_of_le_of_lt (Nat.sub_le k 1) hkr
    have hkm1_eq : edgeWeightedEigenvalue G B ω D ν₀ μ₀ (k - 1) = eta₀ := le_antisymm
      (hF_mono (show (⟨k - 1, hkm1_lt⟩ : Fin r) ≤ ⟨k, hkr⟩ from Fin.le_def.mpr (Nat.sub_le k 1)))
      (hm_eq ▸ hF_mono (show m ≤ ⟨k - 1, hkm1_lt⟩ from Fin.le_def.mpr (Nat.le_pred_of_lt hmk)))
    have hE_ub : edgeWeightedEigenvalueEReal G B ω D ν_t μ₀ k ≤ (eta₀ : EReal) := by
      simpa [edgeWeightedEigenvalueEReal_def, hk₀, hres] using
        edge_ereal_mono_node G B ω hD hν_t hν₀ hle_t hμ₀ hker_t hker₀ hk
    have hE_lb : (eta₀ : EReal) ≤ edgeWeightedEigenvalueEReal G B ω D ν_t μ₀ k := by
      rw [edgeWeightedEigenvalueEReal_eq_courantFischer G B ω hD hν_t hμ₀ hkt]; refine le_sInf ?_
      rintro _ ⟨W, ⟨_, hFinW, hDimW⟩, rfl⟩
      obtain ⟨W', hW'le, hFinW', hDimW'⟩ := LinearMap.BilinForm.exists_submodule_le_finrank_eq
        (W' := W ⊓ Z) (m := k) (by have h1 := hfin_Z W hFinW; rw [hDimW] at h1; omega)
      have hlt' : k - 1 < Module.finrank ℝ (edgeWellDefinedSubspace G B ω D ν₀ μ₀) := by
        rw [hW₀, finrank_top, finrank_arcs]; exact lt_of_le_of_lt (Nat.sub_le k 1) hk
      have hE_km1 : edgeWeightedEigenvalueEReal G B ω D ν₀ μ₀ (k - 1) = (eta₀ : EReal) := by
        simp [edgeWeightedEigenvalueEReal_def, hlt', (hF_spec ⟨k - 1, hkm1_lt⟩).2.1, hkm1_eq]
      have hsub : W' ≤ edgeWellDefinedSubspace G B ω D ν₀ μ₀ := hW₀ ▸ le_top
      have hdim' : Module.finrank ℝ W' = (k - 1) + 1 := by
        have hk_pos : 0 < k := lt_of_le_of_lt (Nat.zero_le m.1) hmk
        omega
      have hmem_cf : sSup (edgeWeightedRayleighEReal G B ω D ν₀ μ₀ '' {X | X ∈ W' ∧ X ≠ 0}) ∈
          (fun W : Submodule ℝ (OrientedEdge D → ℝ) ↦ sSup
            (edgeWeightedRayleighEReal G B ω D ν₀ μ₀ '' {X | X ∈ W ∧ X ≠ 0})) ''
          {W | W ≤ edgeWellDefinedSubspace G B ω D ν₀ μ₀ ∧ Module.Finite ℝ W ∧
            Module.finrank ℝ W = (k - 1) + 1} := ⟨W', ⟨hsub, hFinW', hdim'⟩, rfl⟩
      refine ((hE_km1 ▸ edgeWeightedEigenvalueEReal_eq_courantFischer G B ω hD hν₀ hμ₀ hlt') ▸
        sInf_le hmem_cf).trans (sSup_le ?_)
      rintro _ ⟨X, ⟨hXW', hXne⟩, rfl⟩
      rw [← hray_Z t X (hW'le hXW').2]; exact le_sSup ⟨X, ⟨(hW'le hXW').1, hXne⟩, rfl⟩
    exact edge_eig_eq_of_ereal hker_t hk (le_antisymm hE_ub hE_lb)
  · refine Or.inr fun t ht ↦ ?_; let ν_t : InternalNode B → ℝ := ν₀ + t • dir
    obtain ⟨hν_t, hhalf⟩ := hmeas_t (t := t) (by have ht0 : 0 ≤ t := ht; linarith [hν₀' u₀])
    have hge_t : ∀ u, ν₀ u ≤ ν_t u := fun u ↦ by
      by_cases hu : u = u₀
      · subst hu; simp only [ν_t, dir, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_eq_same]; linarith [Set.mem_Ici.mp ht]
      · simp [ν_t, dir, hu]
    have hker_t := edge_ker_bot_of_node_ge G B ω hD hν₀ (by norm_num) hhalf hμ₀ hker₀
    have hWt := edgeWellDefinedSubspace_eq_top B ω hker_t
    have hkt : k < Module.finrank ℝ (edgeWellDefinedSubspace G B ω D ν_t μ₀) := by
      rwa [hWt, finrank_top, finrank_arcs]
    have hmk' : k + 1 < r := lt_of_le_of_lt (Nat.succ_le_of_lt hkm) m.2
    have hkp1_eq : edgeWeightedEigenvalue G B ω D ν₀ μ₀ (k + 1) = eta₀ := le_antisymm
      (hm_eq ▸ hF_mono
        (show (⟨k + 1, hmk'⟩ : Fin r) ≤ m from Fin.le_def.mpr (Nat.succ_le_of_lt hkm)))
      (hF_mono (show (⟨k, hkr⟩ : Fin r) ≤ ⟨k + 1, hmk'⟩ from Fin.le_def.mpr (Nat.le_succ k)))
    let W₀ := Submodule.span ℝ (Set.range fun i : Fin (k + 2) ↦ F ⟨i.1, by omega⟩)
    have hli : LinearIndependent ℝ (fun i : Fin (k + 2) ↦ F ⟨i.1, by omega⟩) :=
      LinearMap.BilinForm.linearIndependent_of_b_orthonormal (weightedArcBilin G D μ₀) fun a b ↦ by
        simpa [Fin.ext_iff] using hF_arc ⟨a.1, by omega⟩ ⟨b.1, by omega⟩
    obtain ⟨W', hW'le, hFinW', hDimW'⟩ := LinearMap.BilinForm.exists_submodule_le_finrank_eq
      (W' := W₀ ⊓ Z) (m := k + 1) (by
        have h1 := hfin_Z W₀ inferInstance
        rw [finrank_span_eq_card hli, Fintype.card_fin] at h1; omega)
    have hE_lb : (eta₀ : EReal) ≤ edgeWeightedEigenvalueEReal G B ω D ν_t μ₀ k := by
      simpa [edgeWeightedEigenvalueEReal_def, hk₀, hres] using
        edge_ereal_mono_node G B ω hD hν₀ hν_t hge_t hμ₀ hker₀ hker_t hk
    have hE_ub : edgeWeightedEigenvalueEReal G B ω D ν_t μ₀ k ≤ (eta₀ : EReal) := by
      rw [edgeWeightedEigenvalueEReal_eq_courantFischer G B ω hD hν_t hμ₀ hkt]
      refine sInf_le_of_le ⟨W', ⟨hWt ▸ le_top, hFinW', hDimW'⟩, rfl⟩ (sSup_le ?_)
      rintro _ ⟨X, ⟨hXW', hXne⟩, rfl⟩; rw [hray_Z t X (hW'le hXW').2, ← hkp1_eq]
      exact edge_rayleigh_span_le_of_mono G B hF_mono hF_arc hF_grad hmk' (hW'le hXW').1 hXne
    exact edge_eig_eq_of_ereal hker_t hk (le_antisymm hE_ub hE_lb)

/-- **Edge Kato Converse (node slice)**: differentiability of
`ν ↦ edgeWeightedEigenvalue G B ω D ν μ₀ k` within `ℳ⁺(V \ B)` at a nondegenerate finite
positive edge eigenvalue forces `edgeWeightedMultiplicity = 1`. -/
theorem edgeWeightedMultiplicity_eq_one_of_differentiableWithinAt_node [Fintype V]
    [DecidableRel G.Adj] {ω : V → V → ℝ} {D : Digraph V}
    [DecidableRel D.Adj] (hD : D.IsOrientationOf G) {ν₀ : InternalNode B → ℝ}
    (hν₀ : IsNonnegNodeWeight B ν₀) {μ₀ : G.edgeSet → ℝ} (hμ₀ : IsNonnegEdgeMeasure G μ₀)
    (hker₀ : edgeDegenerateKer G B ω D ν₀ μ₀ = ⊥) {k : ℕ}
    (hk : k < Fintype.card (OrientedEdge D)) (hres : edgeResolventEigenvalue G B ω D ν₀ μ₀ k < 1)
    (hpos : 0 < edgeWeightedEigenvalue G B ω D ν₀ μ₀ k)
    (hdiff : DifferentiableWithinAt ℝ (fun ν ↦ edgeWeightedEigenvalue G B ω D ν μ₀ k)
      {ν | IsNonnegNodeWeight B ν} ν₀) :
    edgeWeightedMultiplicity G B ω D ν₀ μ₀ (edgeWeightedEigenvalue G B ω D ν₀ μ₀ k) = 1 := by
  classical
  have _ : Fintype (InternalNode B) := Fintype.ofFinite (InternalNode B)
  set eta₀ := edgeWeightedEigenvalue G B ω D ν₀ μ₀ k
  obtain ⟨r, _, _, _, _, _, _, _, hE_spec, _, _, _, hmult_eq⟩ :=
    exists_edge_simultaneous_spectral_basis G B ω hD hν₀ hμ₀
  have hkr : k < r := edge_lt_r_of_res_lt hker₀ hk (fun j ↦ (hE_spec j).2.1) hres
  have hge1 : 1 ≤ edgeWeightedMultiplicity G B ω D ν₀ μ₀ eta₀ := by
    rw [hmult_eq eta₀, hker₀, finrank_bot, add_zero]
    exact Finset.card_pos.mpr ⟨⟨k, hkr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  by_contra hne; have hge2 : 2 ≤ edgeWeightedMultiplicity G B ω D ν₀ μ₀ eta₀ := by omega
  let L := fderivWithin ℝ (fun ν ↦ edgeWeightedEigenvalue G B ω D ν μ₀ k)
    {ν | IsNonnegNodeWeight B ν} ν₀
  have hL : HasFDerivWithinAt (fun ν ↦ edgeWeightedEigenvalue G B ω D ν μ₀ k) L
      {ν | IsNonnegNodeWeight B ν} ν₀ := hdiff.hasFDerivWithinAt
  have hν₀' := (isNonnegNodeWeight_iff B ν₀).mp hν₀
  have hL_node : ∀ u₀ : InternalNode B, 0 < ν₀ u₀ → L (Pi.single u₀ 1) = 0 := fun u₀ hu₀ ↦ by
    let g : ℝ → InternalNode B → ℝ := fun t ↦ ν₀ + t • Pi.single u₀ 1
    have hg0 : g 0 = ν₀ := by simp [g]
    have hg : HasDerivAt g (Pi.single u₀ 1) 0 := by
      simpa [g] using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single u₀ (1 : ℝ))).const_add ν₀
    have hconst : ∀ {s : Set ℝ}, UniqueDiffWithinAt ℝ s 0 → 0 ∈ s →
        Set.MapsTo g s {ν | IsNonnegNodeWeight B ν} →
        (∀ t ∈ s, edgeWeightedEigenvalue G B ω D (g t) μ₀ k = eta₀) →
        L (Pi.single u₀ 1) = 0 :=
      fun {s} hud h0 hmaps hc ↦ (hud.eq_deriv _ (hasDerivWithinAt_const (0 : ℝ) s eta₀)
        (((hg0 ▸ hL).comp_hasDerivWithinAt 0 hg.hasDerivWithinAt hmaps).congr
          (fun t ht ↦ (hc t ht).symm) (hc 0 h0).symm)).symm
    have hmem : ∀ {lo : ℝ}, -(ν₀ u₀) ≤ lo → ∀ t ∈ Set.Ici lo, IsNonnegNodeWeight B (g t) :=
      fun hlo t ht ↦ (isNonnegNodeWeight_iff B _).mpr fun u ↦ by
        by_cases hu : u = u₀
        · subst hu; simp only [g, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same]
          linarith [Set.mem_Ici.mp ht]
        · simp [g, hu, hν₀' u]
    rcases edge_eig_const_of_mult G B hD hν₀ hμ₀ hker₀ hk hres hge2 hu₀ with hcL | hcR
    · exact hconst ((uniqueDiffOn_Icc (by linarith : -(ν₀ u₀ / 2) < 0)) 0
          ⟨by linarith, le_rfl⟩) ⟨by linarith, le_rfl⟩
        (fun t ht ↦ hmem (by linarith) t ht.1) hcL
    · exact hconst (uniqueDiffWithinAt_Ici 0) le_rfl (fun t ht ↦ hmem (by linarith) t ht) hcR
  have hL_sum : L ν₀ = 0 := by
    rw [show ν₀ = ∑ u : InternalNode B, ν₀ u • Pi.single u 1 by
      ext u'; simp [Finset.sum_apply, Pi.single_apply], map_sum]
    refine Finset.sum_eq_zero fun u _ ↦ ?_; rw [map_smul, smul_eq_mul]
    rcases eq_or_lt_of_le (hν₀' u) with hu0 | hupos
    · rw [← hu0, zero_mul]
    · rw [hL_node u hupos, mul_zero]
  have hL_pos : L ν₀ = eta₀ := by
    let g : ℝ → InternalNode B → ℝ := fun s ↦ (1 + s) • ν₀
    have hg : HasDerivAt g ν₀ 0 := by
      simpa [g] using ((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).smul_const ν₀
    have hd : HasDerivWithinAt ((fun ν ↦ edgeWeightedEigenvalue G B ω D ν μ₀ k) ∘ g)
        (L ν₀) (Set.Ici (0 : ℝ)) 0 :=
      ((show g 0 = ν₀ by simp [g]) ▸ hL).comp_hasDerivWithinAt 0 hg.hasDerivWithinAt fun s hs ↦
        (isNonnegNodeWeight_iff B _).mpr fun u ↦ mul_nonneg (by linarith [Set.mem_Ici.mp hs])
          (hν₀' u)
    exact (uniqueDiffWithinAt_Ici 0).eq_deriv _
      (hd.congr (fun s hs ↦ (edge_eig_smul_node G B ω hD hν₀ hμ₀ hker₀ hk hres
        (by linarith [Set.mem_Ici.mp hs])).symm) (by simp [g]))
      (by simpa using ((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).mul_const eta₀
        |>.hasDerivWithinAt)
  linarith

/-- **Edge Kato Converse (joint `(ν, μ)`)**: differentiability of `edgeWeightedEigenvalue` within
`ℳ⁺(V \ B) × ℳ⁺(E)` forces `edgeWeightedMultiplicity = 1`. -/
theorem edgeWeightedMultiplicity_eq_one_of_differentiableWithinAt [Fintype V] [DecidableRel G.Adj]
    {ω : V → V → ℝ} {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsOrientationOf G) {ν₀ : InternalNode B → ℝ} (hν₀ : IsNonnegNodeWeight B ν₀)
    {μ₀ : G.edgeSet → ℝ} (hμ₀ : IsNonnegEdgeMeasure G μ₀)
    (hker₀ : edgeDegenerateKer G B ω D ν₀ μ₀ = ⊥) {k : ℕ}
    (hk : k < Fintype.card (OrientedEdge D)) (hres : edgeResolventEigenvalue G B ω D ν₀ μ₀ k < 1)
    (hpos : 0 < edgeWeightedEigenvalue G B ω D ν₀ μ₀ k)
    (hdiff : DifferentiableWithinAt ℝ
      (fun q : (InternalNode B → ℝ) × (G.edgeSet → ℝ) ↦
        edgeWeightedEigenvalue G B ω D q.1 q.2 k)
      {q | IsNonnegNodeWeight B q.1 ∧ IsNonnegEdgeMeasure G q.2} (ν₀, μ₀)) :
    edgeWeightedMultiplicity G B ω D ν₀ μ₀ (edgeWeightedEigenvalue G B ω D ν₀ μ₀ k) = 1 := by
  have _ : Fintype (InternalNode B) := Fintype.ofFinite (InternalNode B)
  exact edgeWeightedMultiplicity_eq_one_of_differentiableWithinAt_node G B hD hν₀ hμ₀ hker₀ hk
    hres hpos (hdiff.comp (f := fun _ν ↦ (_ν, μ₀)) ν₀
      (differentiableAt_id.prodMk (differentiableAt_const μ₀)).differentiableWithinAt
      fun _ν hν ↦ ⟨hν, hμ₀⟩)

end EdgeKatoConverse

/-! ### 2. Edge Kato Forward Direction and Eigenvalue Derivatives -/

section EdgeKatoForward
variable {V : Type*} (G : SimpleGraph V) (B : Set V)

private lemma arcNormSq_pos_of_eigenpair [Fintype V] [DecidableRel G.Adj] {ω : V → V → ℝ}
    {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsOrientationOf G)
    {ν : InternalNode B → ℝ} {μ : G.edgeSet → ℝ} (hμ : IsNonnegEdgeMeasure G μ)
    (hker : edgeDegenerateKer G B ω D ν μ = ⊥) {eta : ℝ} {F : OrientedEdge D → ℝ}
    (hF : IsEdgeWeightedEigenpair G B ω D ν μ eta F) :
    0 < weightedArcNormSq G D μ F := by
  refine lt_of_le_of_ne (weightedArcNormSq_nonneg D hμ F) fun h0 ↦ hF.ne_zero ?_
  have hmu := mul_eq_zero_of_weightedArcNormSq_eq_zero hD hμ h0.symm
  exact (Submodule.mem_bot ℝ).mp (hker ▸ (mem_edgeDegenerateKer_iff G B ω D ν μ F).mpr
    ⟨fun e ↦ by
      rw [((isEdgeWeightedEigenpair_iff_of_isOrientationOf hD ν μ eta F).mp hF).2 e, mul_assoc,
        hmu e, mul_zero],
      fun e h ↦ by simpa [arcEquivEdgeSet_apply] using hmu e⟩)

private noncomputable def edgeOpBilinCLM [Fintype V] (ω : V → V → ℝ) (D : Digraph V)
    [DecidableRel D.Adj] :
    (InternalNode B → ℝ) →L[ℝ] (OrientedEdge D → ℝ) →L[ℝ] (OrientedEdge D → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ν ↦ LinearMap.toContinuousLinearMap
        { toFun := fun F ↦ edgeWeightedOperator G B ω D ν F
          map_add' := fun F₁ F₂ ↦ edgeWeightedOperator_add G B ω D ν F₁ F₂
          map_smul' := fun c F ↦ by
            simpa [RingHom.id_apply] using edgeWeightedOperator_smul G B ω D ν c F }
      map_add' := fun ν₁ ν₂ ↦ ContinuousLinearMap.ext fun F ↦ funext fun e ↦ by
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          add_apply, Pi.add_apply, edgeWeightedOperator_def, orientedIncidence_def,
          fullIncidence_def]
        split_ifs
        · rw [show (fun u ↦ (ν₁ u + ν₂ u) * edgeDiv G B ω D F u) =
            (fun u ↦ ν₁ u * edgeDiv G B ω D F u) + (fun u ↦ ν₂ u * edgeDiv G B ω D F u) from
            funext fun u ↦ add_mul _ _ _, extendZero_add]
          simp only [Pi.add_apply]; ring
        · simp
      map_smul' := fun c ν ↦ ContinuousLinearMap.ext fun F ↦ funext fun e ↦ by
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          RingHom.id_apply, smul_apply, Pi.smul_apply, smul_eq_mul, edgeWeightedOperator_def,
          orientedIncidence_def, fullIncidence_def]
        split_ifs
        · rw [show (fun u ↦ c * ν u * edgeDiv G B ω D F u) =
            c • (fun u ↦ ν u * edgeDiv G B ω D F u) from
            funext fun u ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring, extendZero_smul]
          simp only [Pi.smul_apply, smul_eq_mul]; ring
        · simp }

private noncomputable def arcMulCLM [Fintype V] {D : Digraph V}
    (hD : D.IsOrientationOf G) :
    (G.edgeSet → ℝ) →L[ℝ] (OrientedEdge D → ℝ) →L[ℝ] (OrientedEdge D → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun μ ↦ LinearMap.toContinuousLinearMap
        { toFun := fun F e ↦ μ (arcEquivEdgeSet hD e) * F e
          map_add' := fun _ _ ↦ funext fun _ ↦ mul_add _ _ _
          map_smul' := fun _ _ ↦ funext fun _ ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ funext fun _ ↦ add_mul _ _ _
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ funext fun _ ↦ by
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_apply]; ring }

private noncomputable def arcPairCLM [Fintype V] {D : Digraph V}
    [DecidableRel D.Adj] (hD : D.IsOrientationOf G) :
    (G.edgeSet → ℝ) →L[ℝ] (OrientedEdge D → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun μ ↦ LinearMap.toContinuousLinearMap
        { toFun := fun F ↦ ∑ e : OrientedEdge D, μ (arcEquivEdgeSet hD e) * F e
          map_add' := fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun c F ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring }
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c μ ↦ ContinuousLinearMap.ext fun F ↦ by
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }

private noncomputable def arcSelfCLM [Fintype V] (D : Digraph V) :
    (OrientedEdge D → ℝ) →L[ℝ] (OrientedEdge D → ℝ) →L[ℝ] (OrientedEdge D → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H ↦ LinearMap.toContinuousLinearMap
        { toFun := fun F e ↦ H e * F e
          map_add' := fun _ _ ↦ funext fun _ ↦ mul_add _ _ _
          map_smul' := fun _ _ ↦ funext fun _ ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ funext fun _ ↦ add_mul _ _ _
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ funext fun _ ↦ by
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_apply]; ring }

/-- Linear edge sensitivity form
`dq ↦ a * edgeGradBilin G B ω D dq.1 F₀ F₀ + b * weightedArcBilin G D dq.2 F₀ F₀`. -/
noncomputable def edgeEigFormCLM [Fintype V] [DecidableRel G.Adj] [Fintype (InternalNode B)]
    (ω : V → V → ℝ) (D : Digraph V) [DecidableRel D.Adj] (F₀ : OrientedEdge D → ℝ) (a b : ℝ) :
    ((InternalNode B → ℝ) × (G.edgeSet → ℝ)) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun dq ↦ a * edgeGradBilin G B ω D dq.1 F₀ F₀ +
        b * weightedArcBilin G D dq.2 F₀ F₀
      map_add' := fun q₁ q₂ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, edgeGradBilin_def, weightedNodeBilin_eq_sum,
          Pi.add_apply, add_mul, Finset.sum_add_distrib]
        have hwa : weightedArcBilin G D (q₁.2 + q₂.2) F₀ F₀ =
            weightedArcBilin G D q₁.2 F₀ F₀ + weightedArcBilin G D q₂.2 F₀ F₀ := by
          simp only [weightedArcBilin_def, Pi.add_apply, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
        rw [hwa]; ring
      map_smul' := fun c dq ↦ by
        simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd]
        have hwg : edgeGradBilin G B ω D (c • dq.1) F₀ F₀ =
            c * edgeGradBilin G B ω D dq.1 F₀ F₀ := by
          simp only [edgeGradBilin_def, weightedNodeBilin_eq_sum, Pi.smul_apply, smul_eq_mul,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        have hwa : weightedArcBilin G D (c • dq.2) F₀ F₀ =
            c * weightedArcBilin G D dq.2 F₀ F₀ := by
          simp only [weightedArcBilin_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
        rw [hwg, hwa]; ring }

lemma edgeEigFormCLM_apply [Fintype V] [DecidableRel G.Adj] [Fintype (InternalNode B)]
    (ω : V → V → ℝ) (D : Digraph V) [DecidableRel D.Adj] (F₀ : OrientedEdge D → ℝ) (a b : ℝ)
    (dq : (InternalNode B → ℝ) × (G.edgeSet → ℝ)) :
    edgeEigFormCLM G B ω D F₀ a b dq =
      a * edgeGradBilin G B ω D dq.1 F₀ F₀ + b * weightedArcBilin G D dq.2 F₀ F₀ := by rfl

/-- **Edge Kato Forward Direction**: simplicity of `edgeWeightedEigenvalue G B ω D ν₀ μ₀ k` implies
strict Fréchet differentiability of `(ν, μ) ↦ edgeWeightedEigenvalue G B ω D ν μ k` with
sensitivity form `(dν, dμ) ↦ edgeGradBilin dν F₀ F₀ - eta₀ * weightedArcBilin dμ F₀ F₀`. -/
theorem hasStrictFDerivAt_edgeWeightedEigenvalue_of_simple [Fintype V] [DecidableRel G.Adj]
    [Fintype (InternalNode B)] (ω : V → V → ℝ) {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsOrientationOf G) {ν₀ : InternalNode B → ℝ} (hν₀ : IsNonnegNodeWeight B ν₀)
    {μ₀ : G.edgeSet → ℝ} (hμ₀ : IsNonnegEdgeMeasure G μ₀)
    (hker₀ : edgeDegenerateKer G B ω D ν₀ μ₀ = ⊥) {k : ℕ}
    (hk : k < Fintype.card (OrientedEdge D)) (hres : edgeResolventEigenvalue G B ω D ν₀ μ₀ k < 1)
    (hmult : edgeWeightedMultiplicity G B ω D ν₀ μ₀
      (edgeWeightedEigenvalue G B ω D ν₀ μ₀ k) = 1)
    {F₀ : OrientedEdge D → ℝ} (hF₀_eig : IsEdgeWeightedEigenpair G B ω D ν₀ μ₀
      (edgeWeightedEigenvalue G B ω D ν₀ μ₀ k) F₀)
    (hF₀_norm : weightedArcNormSq G D μ₀ F₀ = 1) :
    let eta₀ := edgeWeightedEigenvalue G B ω D ν₀ μ₀ k
    HasStrictFDerivAt (fun q : (InternalNode B → ℝ) × (G.edgeSet → ℝ) ↦
      edgeWeightedEigenvalue G B ω D q.1 q.2 k)
      (edgeEigFormCLM G B ω D F₀ 1 (-eta₀)) (ν₀, μ₀) := by
  classical
  set eta₀ := edgeWeightedEigenvalue G B ω D ν₀ μ₀ k
  let E₁ := (InternalNode B → ℝ) × (G.edgeSet → ℝ); let E₂ := (OrientedEdge D → ℝ) × ℝ
  let x₀ : E₁ × E₂ := ((ν₀, μ₀), (F₀, eta₀))
  let Φ : E₁ × E₂ → E₂ := fun ⟨⟨ν, μ⟩, ⟨F, eta⟩⟩ ↦
    (edgeOpBilinCLM G B ω D ν F - eta • arcMulCLM G hD μ F,
      arcPairCLM G hD μ (arcSelfCLM D F F) - 1)
  let p₁ := ContinuousLinearMap.fst ℝ E₁ E₂; let p₂ := ContinuousLinearMap.snd ℝ E₁ E₂
  let pν := (ContinuousLinearMap.fst ℝ (InternalNode B → ℝ) (G.edgeSet → ℝ)).comp p₁
  let pμ := (ContinuousLinearMap.snd ℝ (InternalNode B → ℝ) (G.edgeSet → ℝ)).comp p₁
  let pF := (ContinuousLinearMap.fst ℝ (OrientedEdge D → ℝ) ℝ).comp p₂
  let pe := (ContinuousLinearMap.snd ℝ (OrientedEdge D → ℝ) ℝ).comp p₂
  let DΦ : (E₁ × E₂) →L[ℝ] E₂ := LinearMap.toContinuousLinearMap
    { toFun := fun ⟨⟨dν, dμ⟩, ⟨dF, deta⟩⟩ ↦
        (edgeOpBilinCLM G B ω D dν F₀ + edgeOpBilinCLM G B ω D ν₀ dF -
          eta₀ • arcMulCLM G hD dμ F₀ - eta₀ • arcMulCLM G hD μ₀ dF -
          deta • arcMulCLM G hD μ₀ F₀,
        arcPairCLM G hD dμ (arcSelfCLM D F₀ F₀) + 2 * weightedArcBilin G D μ₀ F₀ dF)
      map_add' := fun ⟨⟨ν₁, μ₁⟩, ⟨F₁, e₁⟩⟩ ⟨⟨ν₂, μ₂⟩, ⟨F₂, e₂⟩⟩ ↦ Prod.ext (by
        dsimp only [E₁, E₂]; simp only [Prod.fst_add, map_add, add_apply, add_smul, smul_add]; abel)
        (by dsimp only [E₁, E₂]; simp only [Prod.snd_add, map_add, add_apply]; ring)
      map_smul' := fun c ⟨⟨dν, dμ⟩, ⟨dF, deta⟩⟩ ↦ Prod.ext (by
        dsimp only [E₁, E₂]
        simp only [RingHom.id_apply, Prod.smul_mk, map_smul, smul_apply, smul_eq_mul, smul_add,
          smul_sub, mul_smul, smul_comm eta₀ c])
        (by
          dsimp only [E₁, E₂]
          simp only [RingHom.id_apply, Prod.smul_mk, map_smul, smul_apply, smul_eq_mul]; ring) }
  have dΦ : HasStrictFDerivAt Φ DΦ x₀ := by
    have d1 := (edgeOpBilinCLM G B ω D).hasStrictFDerivAt_of_bilinear
      (pν.hasStrictFDerivAt (x := x₀)) (pF.hasStrictFDerivAt (x := x₀))
    have d2 := (pe.hasStrictFDerivAt (x := x₀)).smul ((arcMulCLM G hD).hasStrictFDerivAt_of_bilinear
      (pμ.hasStrictFDerivAt (x := x₀)) (pF.hasStrictFDerivAt (x := x₀)))
    have d3 := ((arcPairCLM G hD).hasStrictFDerivAt_of_bilinear (pμ.hasStrictFDerivAt (x := x₀))
      ((arcSelfCLM D).hasStrictFDerivAt_of_bilinear (pF.hasStrictFDerivAt (x := x₀))
        (pF.hasStrictFDerivAt (x := x₀)))).sub (hasStrictFDerivAt_const 1 x₀)
    refine ((d1.sub d2).prodMk d3).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨⟨dν, dμ⟩, ⟨dF, deta⟩⟩ ↦ Prod.ext ?_ ?_)
    · simp only [ContinuousLinearMap.prod_apply, sub_apply, add_apply, smul_apply, smul_add,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.precompR_apply,
        ContinuousLinearMap.precompL_apply, ContinuousLinearMap.compL_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        LinearMap.coe_mk, AddHom.coe_mk, x₀, p₁, p₂, pν, pμ, pF, pe,
        DΦ, LinearMap.coe_toContinuousLinearMap']
      abel
    · simp only [ContinuousLinearMap.prod_apply, sub_apply, add_apply, smul_apply, Pi.add_apply,
        sub_zero, ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply,
        ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', LinearMap.coe_mk,
        AddHom.coe_mk, x₀, p₁, p₂, pμ, pF, arcPairCLM, arcSelfCLM, DΦ,
        LinearMap.coe_toContinuousLinearMap', weightedArcBilin_eq_sum hD, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ ↦ by ring
  have hdot_id : ∀ {μ : G.edgeSet → ℝ} {H F : OrientedEdge D → ℝ},
      H ⬝ᵥ arcMulCLM G hD μ F = weightedArcBilin G D μ H F := fun {μ H F} ↦ by
    simp only [arcMulCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      dotProduct, weightedArcBilin_eq_sum hD]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hop_F₀ : ∀ H, F₀ ⬝ᵥ edgeWeightedOperator G B ω D ν₀ H =
      eta₀ * weightedArcBilin G D μ₀ F₀ H := fun H ↦ by
    rw [← edgeGradBilin_eq_dotProduct_edgeWeightedOperator,
      (edgeGradBilin_isSymm G B ω D ν₀).eq, edgeGradBilin_eq_dotProduct_edgeWeightedOperator]
    have hF₀' := (isEdgeWeightedEigenpair_iff_of_isOrientationOf hD ν₀ μ₀ eta₀ F₀).mp hF₀_eig
    rw [show edgeWeightedOperator G B ω D ν₀ F₀ =
        fun e ↦ eta₀ * μ₀ (arcEquivEdgeSet hD e) * F₀ e from funext hF₀'.2,
      dotProduct_mul_arcWeight_eq hD, (weightedArcBilin_isSymm G D μ₀).eq]
  have hnorm1 : weightedArcBilin G D μ₀ F₀ F₀ = 1 := by rwa [weightedArcBilin_self]
  let L₂ : E₂ →L[ℝ] E₂ := DΦ ∘L ContinuousLinearMap.inr ℝ E₁ E₂
  have hL₂_inj : Function.Injective L₂ := LinearMap.ker_eq_bot.mp <|
    (Submodule.eq_bot_iff _).mpr fun ⟨dF, deta⟩ hmem ↦ by
      have h0 : DΦ ((0, 0), (dF, deta)) = 0 := LinearMap.mem_ker.mp hmem
      change (edgeOpBilinCLM G B ω D 0 F₀ + edgeOpBilinCLM G B ω D ν₀ dF -
          eta₀ • arcMulCLM G hD 0 F₀ - eta₀ • arcMulCLM G hD μ₀ dF -
          deta • arcMulCLM G hD μ₀ F₀,
        arcPairCLM G hD 0 (arcSelfCLM D F₀ F₀) + 2 * weightedArcBilin G D μ₀ F₀ dF) = 0 at h0
      simp only [map_zero, zero_apply, zero_add, sub_zero, smul_zero] at h0
      have h01 : edgeOpBilinCLM G B ω D ν₀ dF - eta₀ • arcMulCLM G hD μ₀ dF -
          deta • arcMulCLM G hD μ₀ F₀ = 0 := (Prod.ext_iff.mp h0).1
      have h02 : 2 * weightedArcBilin G D μ₀ F₀ dF = 0 := (Prod.ext_iff.mp h0).2
      have hdot := congrArg (fun H ↦ F₀ ⬝ᵥ H) h01; rw [dotProduct_zero] at hdot
      have hop_dF : F₀ ⬝ᵥ edgeOpBilinCLM G B ω D ν₀ dF =
          eta₀ * weightedArcBilin G D μ₀ F₀ dF := by
        rw [show edgeOpBilinCLM G B ω D ν₀ dF = edgeWeightedOperator G B ω D ν₀ dF from rfl]
        exact hop_F₀ dF
      simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, hdot_id, hnorm1, hop_dF] at hdot
      have hde : deta = 0 := by linarith
      have hdF_eig : dF ∈ edgeWeightedEigenspace G B ω D ν₀ μ₀ eta₀ :=
        (mem_edgeWeightedEigenspace_iff ..).mpr fun e ↦ by
          have he := congrFun h01 e
          simp only [Pi.zero_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, edgeOpBilinCLM,
            arcMulCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
            hde, zero_mul, sub_zero, arcEquivEdgeSet_apply] at he
          split_ifs with h
          · linarith
          · exact absurd (hD.adj_of_adj e.2) h
      have hsp : edgeWeightedEigenspace G B ω D ν₀ μ₀ eta₀ = Submodule.span ℝ {F₀} :=
        (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
          ((mem_edgeWeightedEigenspace_iff ..).mpr fun e ↦ by rw [hF₀_eig.eq e])))
          (by rw [finrank_span_singleton hF₀_eig.ne_zero, ← edgeWeightedMultiplicity_def,
            hmult])).symm
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hsp ▸ hdF_eig)
      have hc0 : c = 0 := by
        have h2 : weightedArcBilin G D μ₀ F₀ (c • F₀) = c := by
          rw [map_smul, smul_eq_mul, weightedArcBilin_self, hF₀_norm, mul_one]
        rw [← hc, h2] at h02; linarith
      exact Prod.ext (show dF = 0 by rw [← hc, hc0, zero_smul]) hde
  have hL₂_inv : L₂.IsInvertible := by
    let e : E₂ ≃ₗ[ℝ] E₂ := LinearEquiv.ofBijective L₂.toLinearMap
      ⟨hL₂_inj, LinearMap.injective_iff_surjective.mp hL₂_inj⟩
    rw [show L₂ = (e.toContinuousLinearEquiv : E₂ →L[ℝ] E₂) by ext x <;> rfl]
    exact ContinuousLinearMap.isInvertible_equiv
  let ψ := dΦ.implicitFunctionOfProdDomain hL₂_inv
  have hΦ0 : Φ x₀ = (0, 0) := Prod.ext (funext fun e ↦ by
      have he := ((isEdgeWeightedEigenpair_iff_of_isOrientationOf hD ν₀ μ₀ eta₀ F₀).mp
        hF₀_eig).2 e
      simp only [Φ, x₀, edgeOpBilinCLM, arcMulCLM, LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linarith)
    (by simp [Φ, x₀, arcPairCLM, arcSelfCLM, show ∑ e : OrientedEdge D,
        μ₀ (arcEquivEdgeSet hD e) * (F₀ e * F₀ e) = weightedArcNormSq G D μ₀ F₀ by
          simp [weightedArcNormSq_eq_sum hD, sq], hF₀_norm])
  obtain ⟨r₀, _, _, _, hF_b_spec, hF_b_mono, _, _, hE_b_spec, _, _, _, hmult_b⟩ :=
    exists_edge_simultaneous_spectral_basis G B ω hD hν₀ hμ₀
  have hkr : k < r₀ := edge_lt_r_of_res_lt hker₀ hk (fun j ↦ (hE_b_spec j).2.1) hres
  let σ₀ := edgeResolventEigenvalue G B ω D ν₀ μ₀ k
  have heta₀_nn : 0 ≤ eta₀ := (hF_b_spec ⟨k, hkr⟩).2.2.2
  have hσ₀_eq : σ₀ = eta₀ / (1 + eta₀) := by
    have hwd : eta₀ = σ₀ / (1 - σ₀) := edgeWeightedEigenvalue_def G B ω D ν₀ μ₀ k
    have h1s : 1 - σ₀ ≠ 0 := sub_ne_zero.mpr hres.ne'
    rw [hwd, show 1 + σ₀ / (1 - σ₀) = 1 / (1 - σ₀) by field_simp [h1s]; ring,
      div_div_div_cancel_right₀ h1s, div_one]
  have hres_lt_of_eta : ∀ {j : ℕ} (hj : j < r₀), j ≠ k →
      (j < k → edgeResolventEigenvalue G B ω D ν₀ μ₀ j < σ₀) ∧
      (k < j → σ₀ < edgeResolventEigenvalue G B ω D ν₀ μ₀ j) := fun {j} hj hne ↦ by
    have heta_ne : edgeWeightedEigenvalue G B ω D ν₀ μ₀ j ≠ eta₀ := fun heq ↦ by
      have hsub : ({⟨j, hj⟩, ⟨k, hkr⟩} : Finset (Fin r₀)) ⊆ Finset.univ.filter fun i : Fin r₀ ↦
          edgeWeightedEigenvalue G B ω D ν₀ μ₀ i.1 = eta₀ :=
        Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩,
          Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)⟩
      have h0 := hmult_b eta₀; rw [hker₀, finrank_bot, add_zero, hmult] at h0
      linarith [Finset.card_le_card hsub,
        Finset.card_pair (Fin.ne_of_val_ne hne : (⟨j, hj⟩ : Fin r₀) ≠ ⟨k, hkr⟩)]
    have hj_res := (hF_b_spec ⟨j, hj⟩).2.1
    refine ⟨fun hjk ↦ ?_, fun hkj ↦ ?_⟩ <;> by_contra hle <;> push Not at hle
    · have hlt : edgeWeightedEigenvalue G B ω D ν₀ μ₀ j < eta₀ := lt_of_le_of_ne
        (hF_b_mono (Fin.le_def.mpr hjk.le : (⟨j, hj⟩ : Fin r₀) ≤ ⟨k, hkr⟩)) heta_ne
      dsimp only [eta₀] at hlt
      rw [edgeWeightedEigenvalue_def, edgeWeightedEigenvalue_def,
        div_lt_div_iff₀ (sub_pos.mpr hj_res) (sub_pos.mpr hres)] at hlt; nlinarith
    · have hlt : eta₀ < edgeWeightedEigenvalue G B ω D ν₀ μ₀ j := lt_of_le_of_ne
        (hF_b_mono (Fin.le_def.mpr hkj.le : (⟨k, hkr⟩ : Fin r₀) ≤ ⟨j, hj⟩)) heta_ne.symm
      dsimp only [eta₀] at hlt
      rw [edgeWeightedEigenvalue_def, edgeWeightedEigenvalue_def,
        div_lt_div_iff₀ (sub_pos.mpr hres) (sub_pos.mpr hj_res)] at hlt; nlinarith
  let σ_lo : ℝ := if 0 < k then edgeResolventEigenvalue G B ω D ν₀ μ₀ (k - 1) else -1
  let σ_hi : ℝ := if k + 1 < Fintype.card (OrientedEdge D) then
    edgeResolventEigenvalue G B ω D ν₀ μ₀ (k + 1) else 1
  have hσ_lo_lt : σ_lo < σ₀ := by
    dsimp [σ_lo]; split_ifs with hk0
    · exact (hres_lt_of_eta (lt_of_le_of_lt (Nat.sub_le k 1) hkr) (by omega)).1 (by omega)
    · have : 0 ≤ σ₀ := by rw [hσ₀_eq]; positivity
      linarith
  have hσ_lt_hi : σ₀ < σ_hi ∧ σ_hi ≤ 1 := by
    dsimp [σ_hi]; split_ifs with hkp1
    · by_cases hk1r : k + 1 < r₀
      · exact ⟨(hres_lt_of_eta hk1r (by omega)).2 (by omega), (hF_b_spec ⟨k + 1, hk1r⟩).2.1.le⟩
      · have hj := (hE_b_spec ⟨k + 1 - r₀, by
          rw [edgeWellDefinedSubspace_eq_top B ω hker₀, finrank_top, finrank_arcs]; omega⟩).2.1
        rw [show r₀ + (k + 1 - r₀) = k + 1 by omega] at hj; rw [hj]; exact ⟨hres, le_rfl⟩
    · exact ⟨hres, le_rfl⟩
  let τ : ℝ := min (σ₀ - σ_lo) (σ_hi - σ₀) / 2
  have hτ : 0 < τ := half_pos (lt_min (sub_pos.mpr hσ_lo_lt) (sub_pos.mpr hσ_lt_hi.1))
  have : Nonempty (OrientedEdge D) := Fintype.card_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le k) hk)
  obtain ⟨δ, hδ, hball⟩ := edge_resolvent_ball_unif G B ω hD hν₀ hμ₀ hker₀ (ε := 1) one_pos
  have hcont_lo : ∀ᶠ q in 𝓝 (ν₀, μ₀), 0 < k →
      edgeResolventEigenvalue G B ω D q.1 q.2 (k - 1) < σ₀ - τ := by
    by_cases hk0 : 0 < k
    · exact ((continuousAt_edgeResolventEigenvalue G B ω hD hν₀ hμ₀ hker₀ (k := k - 1)
        (by omega)).tendsto.eventually (Iio_mem_nhds (by
          have h1 : τ ≤ (σ₀ - σ_lo) / 2 :=
            div_le_div_of_nonneg_right (min_le_left (σ₀ - σ_lo) (σ_hi - σ₀)) (by norm_num)
          dsimp [σ_lo] at hσ_lo_lt h1; simp only [hk0, ↓reduceIte] at hσ_lo_lt h1
          linarith))).mono fun _ hq _ ↦ hq
    · exact Eventually.of_forall fun _ h ↦ absurd h hk0
  have hcont_hi : ∀ᶠ q in 𝓝 (ν₀, μ₀), k + 1 < Fintype.card (OrientedEdge D) →
      σ₀ + τ < edgeResolventEigenvalue G B ω D q.1 q.2 (k + 1) := by
    by_cases hkp1 : k + 1 < Fintype.card (OrientedEdge D)
    · exact ((continuousAt_edgeResolventEigenvalue G B ω hD hν₀ hμ₀ hker₀ (k := k + 1)
        hkp1).tendsto.eventually (Ioi_mem_nhds (by
          have h1 := hσ_lt_hi.1
          have h2 : τ ≤ (σ_hi - σ₀) / 2 :=
            div_le_div_of_nonneg_right (min_le_right (σ₀ - σ_lo) (σ_hi - σ₀)) (by norm_num)
          dsimp [σ_hi] at h1 h2; simp only [hkp1, ↓reduceIte] at h1 h2
          linarith))).mono fun _ hq _ ↦ hq
    · exact Eventually.of_forall fun _ h ↦ absurd h hkp1
  have hσψ : Tendsto (fun q ↦ (ψ q).2 / (1 + (ψ q).2)) (𝓝 (ν₀, μ₀)) (𝓝 σ₀) :=
    hσ₀_eq ▸ ((continuousAt_id.div (continuousAt_const.add continuousAt_id)
      (by linarith : (1 : ℝ) + eta₀ ≠ 0)).tendsto.comp ((continuous_snd.tendsto (F₀, eta₀)).comp
      (dΦ.tendsto_implicitFunctionOfProdDomain hL₂_inv)))
  have hψ_ev_eq : ∀ᶠ q in 𝓝 (ν₀, μ₀), (ψ q).2 = edgeWeightedEigenvalue G B ω D q.1 q.2 k := by
    filter_upwards [dΦ.eventually_apply_implicitFunctionOfProdDomain hL₂_inv,
      ((continuous_snd.tendsto (F₀, eta₀)).comp
        (dΦ.tendsto_implicitFunctionOfProdDomain hL₂_inv)).eventually
          (Ioi_mem_nhds (by linarith : (-1 / 2 : ℝ) < eta₀)),
      ((continuous_fst.tendsto (F₀, eta₀)).comp
        (dΦ.tendsto_implicitFunctionOfProdDomain hL₂_inv)).eventually
          (isOpen_ne.mem_nhds hF₀_eig.ne_zero),
      hσψ.eventually (Ioo_mem_nhds (by linarith : σ₀ - τ < σ₀) (by linarith : σ₀ < σ₀ + τ)),
      Metric.ball_mem_nhds (ν₀, μ₀) hδ, hcont_lo, hcont_hi]
      with q hΦq heta_gt hF_ne hσq_mem hq_ball hlo hhi
    change (-1 / 2 : ℝ) < (ψ q).2 at heta_gt
    rw [hΦ0] at hΦq
    have hq_op : edgeWeightedOperator G B ω D q.1 (ψ q).1 =
        fun e ↦ (ψ q).2 * q.2 (arcEquivEdgeSet hD e) * (ψ q).1 e := by
      have h1 := sub_eq_zero.mp (Prod.ext_iff.mp hΦq).1; funext e
      simpa [edgeOpBilinCLM, arcMulCLM, mul_assoc] using congrFun h1 e
    obtain ⟨hpos_q, _, hW_q, _⟩ := hball q hq_ball
    obtain ⟨v_q, σ_q, hσ_q_mono, _, hv_A, hspan_q, hcf_q⟩ := edge_spectral_decomp_top D
      (edgeGradBilin G B ω D q.1) (edgePencilTotalBilin G B ω D q.1 q.2)
      (edgeGradBilin_isSymm G B ω D q.1) (edgePencilTotalBilin_isSymm G B ω D q.1 q.2) hpos_q
    have hpair : ∀ i, ((1 + (ψ q).2) * σ_q i - (ψ q).2) *
        edgePencilTotalBilin G B ω D q.1 q.2 (v_q i) (ψ q).1 = 0 := fun i ↦ by
      have hA_v : edgeGradBilin G B ω D q.1 (v_q i) (ψ q).1 =
          (ψ q).2 * weightedArcBilin G D q.2 (v_q i) (ψ q).1 := by
        rw [(edgeGradBilin_isSymm G B ω D q.1).eq,
          edgeGradBilin_eq_dotProduct_edgeWeightedOperator,
          ← edgeGradBilin_eq_dotProduct_edgeWeightedOperator,
          (edgeGradBilin_isSymm G B ω D q.1).eq,
          edgeGradBilin_eq_dotProduct_edgeWeightedOperator, hq_op,
          dotProduct_mul_arcWeight_eq hD, (weightedArcBilin_isSymm G D q.2).eq]
      have hA_sp : edgeGradBilin G B ω D q.1 (v_q i) (ψ q).1 =
          σ_q i * edgePencilTotalBilin G B ω D q.1 q.2 (v_q i) (ψ q).1 := by
        nth_rw 1 [hspan_q (ψ q).1]; rw [map_sum]; simp only [map_smul, smul_eq_mul, hv_A, mul_ite,
          mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
      rw [edgePencilTotalBilin_def] at hA_sp ⊢; rw [hA_v] at hA_sp ⊢
      have h1 := congrArg ((1 + (ψ q).2) * ·) hA_sp
      linarith
    obtain ⟨i₀, hi₀⟩ : ∃ i, edgePencilTotalBilin G B ω D q.1 q.2 (v_q i) (ψ q).1 ≠ 0 := by
      change (ψ q).1 ≠ 0 at hF_ne
      by_contra! hall; apply hF_ne; rw [hspan_q (ψ q).1]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hall i, zero_smul]
    have hσ_eq : σ_q i₀ = (ψ q).2 / (1 + (ψ q).2) := eq_div_of_mul_eq (by linarith)
      (by linear_combination (mul_eq_zero.mp (hpair i₀)).resolve_right hi₀)
    have hres_i₀ : edgeResolventEigenvalue G B ω D q.1 q.2 i₀.1 = σ_q i₀ := by
      rw [edgeResolventEigenvalue_def, hW_q]; exact hcf_q i₀.1 i₀.2
    have hres_mono : ∀ {a b : ℕ}, a ≤ b → b < Fintype.card (OrientedEdge D) →
        edgeResolventEigenvalue G B ω D q.1 q.2 a ≤ edgeResolventEigenvalue G B ω D q.1 q.2 b :=
      fun {a b} hab hb ↦ by
        rw [edgeResolventEigenvalue_def, edgeResolventEigenvalue_def, hW_q,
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
    rw [edgeWeightedEigenvalue_def, ← hi₀_k, hres_i₀, hσ_eq,
      show 1 - (ψ q).2 / (1 + (ψ q).2) = 1 / (1 + (ψ q).2) by field_simp [h1p]; ring,
      div_div_div_cancel_right₀ h1p, div_one]
  have hdl : HasStrictFDerivAt (fun q ↦ (ψ q).2) _ (ν₀, μ₀) :=
    (ContinuousLinearMap.snd ℝ (OrientedEdge D → ℝ) ℝ).hasStrictFDerivAt.comp (ν₀, μ₀)
      (dΦ.hasStrictFDerivAt_implicitFunctionOfProdDomain hL₂_inv)
  refine (hdl.congr_of_eventuallyEq hψ_ev_eq).congr_fderiv
    (ContinuousLinearMap.ext fun dq ↦ ?_)
  change (-(L₂.inverse (DΦ (dq, 0)))).2 = edgeEigFormCLM G B ω D F₀ 1 (-eta₀) dq
  simp only [edgeEigFormCLM_apply, one_mul, neg_mul]
  set v := -(L₂.inverse (DΦ (dq, 0)))
  have hD_prod : DΦ (dq, 0) + L₂ v = 0 := by simp [v, hL₂_inv.self_apply_inverse]
  have hsum : (DΦ ((dq.1, dq.2), (v.1, v.2))).1 = 0 := by
    have h0 := congrArg Prod.fst hD_prod
    have heq : DΦ (dq, (0 : E₂)) + L₂ v = DΦ ((dq.1, dq.2), (v.1, v.2)) := by
      change DΦ (dq, (0 : E₂)) + DΦ (0, v) = DΦ ((dq.1, dq.2), (v.1, v.2))
      rw [← map_add]; simp only [Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta]
    rwa [heq] at h0
  have hfst := congrArg (fun H ↦ F₀ ⬝ᵥ H) hsum
  rw [dotProduct_zero] at hfst
  change F₀ ⬝ᵥ (edgeOpBilinCLM G B ω D dq.1 F₀ + edgeOpBilinCLM G B ω D ν₀ v.1 -
    eta₀ • arcMulCLM G hD dq.2 F₀ - eta₀ • arcMulCLM G hD μ₀ v.1 -
    v.2 • arcMulCLM G hD μ₀ F₀) = 0 at hfst
  have h1 : F₀ ⬝ᵥ edgeOpBilinCLM G B ω D dq.1 F₀ = edgeGradBilin G B ω D dq.1 F₀ F₀ := by
    change F₀ ⬝ᵥ edgeWeightedOperator G B ω D dq.1 F₀ = _
    exact (edgeGradBilin_eq_dotProduct_edgeWeightedOperator G B ω D dq.1 F₀ F₀).symm
  have h2 : F₀ ⬝ᵥ edgeOpBilinCLM G B ω D ν₀ v.1 = eta₀ * weightedArcBilin G D μ₀ F₀ v.1 := by
    change F₀ ⬝ᵥ edgeWeightedOperator G B ω D ν₀ v.1 = _
    exact hop_F₀ v.1
  simp only [dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, h1, h2, hdot_id,
    hnorm1] at hfst; linarith

/-- **Edge Hellmann–Feynman derivative**: strict Fréchet derivative of
`q ↦ (edgeWeightedEigenvalue G B ω D q.1 q.2 k)⁻¹` at any simple positive edge eigenvalue. -/
theorem hasStrictFDerivAt_inv_edgeWeightedEigenvalue_of_simple [Fintype V] [DecidableRel G.Adj]
    [Fintype (InternalNode B)] (ω : V → V → ℝ) {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsOrientationOf G) {ν₀ : InternalNode B → ℝ} (hν₀ : IsNonnegNodeWeight B ν₀)
    {μ₀ : G.edgeSet → ℝ} (hμ₀ : IsNonnegEdgeMeasure G μ₀)
    (hker₀ : edgeDegenerateKer G B ω D ν₀ μ₀ = ⊥) {k : ℕ}
    (hk : k < Fintype.card (OrientedEdge D)) (hres : edgeResolventEigenvalue G B ω D ν₀ μ₀ k < 1)
    (hpos : 0 < edgeWeightedEigenvalue G B ω D ν₀ μ₀ k)
    (hmult : edgeWeightedMultiplicity G B ω D ν₀ μ₀
      (edgeWeightedEigenvalue G B ω D ν₀ μ₀ k) = 1)
    {F₀ : OrientedEdge D → ℝ} (hF₀_eig : IsEdgeWeightedEigenpair G B ω D ν₀ μ₀
      (edgeWeightedEigenvalue G B ω D ν₀ μ₀ k) F₀) :
    let eta₀ := edgeWeightedEigenvalue G B ω D ν₀ μ₀ k
    HasStrictFDerivAt (fun q : (InternalNode B → ℝ) × (G.edgeSet → ℝ) ↦
      (edgeWeightedEigenvalue G B ω D q.1 q.2 k)⁻¹)
      (edgeEigFormCLM G B ω D F₀ (-(eta₀ ^ 2 * weightedArcNormSq G D μ₀ F₀)⁻¹)
        (weightedNodeNormSq B ν₀ (edgeDiv G B ω D F₀))⁻¹) (ν₀, μ₀) := by
  set eta₀ := edgeWeightedEigenvalue G B ω D ν₀ μ₀ k
  have hA : 0 < weightedArcNormSq G D μ₀ F₀ := arcNormSq_pos_of_eigenpair G B hD hμ₀ hker₀ hF₀_eig
  have hN : weightedNodeNormSq B ν₀ (edgeDiv G B ω D F₀) = eta₀ * weightedArcNormSq G D μ₀ F₀ :=
    hF₀_eig.weightedNodeNormSq_eq
  let c := (weightedArcNormSq G D μ₀ F₀) ^ (-(1 / 2 : ℝ))
  have hc : 0 < c := Real.rpow_pos_of_pos hA _
  have hc2 : c ^ 2 = (weightedArcNormSq G D μ₀ F₀)⁻¹ := by
    rw [← Real.rpow_two]; dsimp [c]
    rw [← Real.rpow_mul hA.le]; norm_num; exact Real.rpow_neg_one _
  have hcn : weightedArcNormSq G D μ₀ (c • F₀) = 1 := by
    rw [weightedArcNormSq_smul, hc2]; exact inv_mul_cancel₀ hA.ne'
  have hd := (hasStrictDerivAt_inv hpos.ne').comp_hasStrictFDerivAt (ν₀, μ₀)
    (hasStrictFDerivAt_edgeWeightedEigenvalue_of_simple G B ω hD hν₀ hμ₀ hker₀ hk hres hmult
      (hF₀_eig.smul hc.ne') hcn)
  refine hd.congr_fderiv (ContinuousLinearMap.ext fun dq ↦ ?_)
  change (-(eta₀ ^ 2)⁻¹ • edgeEigFormCLM G B ω D (c • F₀) 1 (-eta₀)) dq =
    edgeEigFormCLM G B ω D F₀ (-(eta₀ ^ 2 * weightedArcNormSq G D μ₀ F₀)⁻¹)
      (weightedNodeNormSq B ν₀ (edgeDiv G B ω D F₀))⁻¹ dq
  simp only [smul_apply, edgeEigFormCLM_apply, smul_eq_mul, edgeGradBilin_def,
    weightedNodeBilin_eq_sum, weightedArcBilin_eq_sum hD]
  have hsn : (∑ u : InternalNode B, dq.1 u * edgeDiv G B ω D (c • F₀) u *
        edgeDiv G B ω D (c • F₀) u) =
      c ^ 2 * ∑ u : InternalNode B, dq.1 u * edgeDiv G B ω D F₀ u *
        edgeDiv G B ω D F₀ u := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp [edgeDiv_smul, Pi.smul_apply, smul_eq_mul]; ring
  have hsa : (∑ e : OrientedEdge D, dq.2 (arcEquivEdgeSet hD e) * (c • F₀) e * (c • F₀) e) =
      c ^ 2 * ∑ e : OrientedEdge D, dq.2 (arcEquivEdgeSet hD e) * F₀ e * F₀ e := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp [Pi.smul_apply, smul_eq_mul]; ring
  rw [hsn, hsa, hc2, hN]; field_simp [hpos.ne', hA.ne']; ring

/-- **Edge Kato Equivalence**: on `ℳ⁺(V \ B) × ℳ⁺(E)`, differentiability of `edgeWeightedEigenvalue`
at a nondegenerate finite positive eigenvalue holds iff `edgeWeightedMultiplicity = 1`. -/
theorem differentiableWithinAt_edgeWeightedEigenvalue_iff_simple [Fintype V] [DecidableRel G.Adj]
    (ω : V → V → ℝ) {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsOrientationOf G) {ν₀ : InternalNode B → ℝ} (hν₀ : IsNonnegNodeWeight B ν₀)
    {μ₀ : G.edgeSet → ℝ} (hμ₀ : IsNonnegEdgeMeasure G μ₀)
    (hker₀ : edgeDegenerateKer G B ω D ν₀ μ₀ = ⊥) {k : ℕ}
    (hk : k < Fintype.card (OrientedEdge D)) (hres : edgeResolventEigenvalue G B ω D ν₀ μ₀ k < 1)
    (hpos : 0 < edgeWeightedEigenvalue G B ω D ν₀ μ₀ k) :
    DifferentiableWithinAt ℝ
      (fun q : (InternalNode B → ℝ) × (G.edgeSet → ℝ) ↦
        edgeWeightedEigenvalue G B ω D q.1 q.2 k)
      {q | IsNonnegNodeWeight B q.1 ∧ IsNonnegEdgeMeasure G q.2} (ν₀, μ₀) ↔
    edgeWeightedMultiplicity G B ω D ν₀ μ₀ (edgeWeightedEigenvalue G B ω D ν₀ μ₀ k) = 1 := by
  have _ : Fintype (InternalNode B) := Fintype.ofFinite (InternalNode B)
  refine ⟨edgeWeightedMultiplicity_eq_one_of_differentiableWithinAt G B hD hν₀ hμ₀ hker₀ hk hres
      hpos, fun hmult ↦ ?_⟩
  obtain ⟨r, _, F, _, hF_spec, _, hF_arc, _, hE_spec, _, _, _, _⟩ :=
    exists_edge_simultaneous_spectral_basis G B ω hD hν₀ hμ₀
  have hkr : k < r := edge_lt_r_of_res_lt hker₀ hk (fun j ↦ (hE_spec j).2.1) hres
  have hFn : weightedArcNormSq G D μ₀ (F ⟨k, hkr⟩) = 1 := by
    rw [← weightedArcBilin_self]; simp [hF_arc ⟨k, hkr⟩ ⟨k, hkr⟩]
  exact (hasStrictFDerivAt_edgeWeightedEigenvalue_of_simple G B ω hD hν₀ hμ₀ hker₀ hk hres hmult
    (hF_spec ⟨k, hkr⟩).2.2.1 hFn).differentiableAt.differentiableWithinAt

/-- **Edge Kato Equivalence for `edgeSpectralEnergy`** (`Main.tex:1798-1812`): for `2 < q`,
differentiability of `edgeSpectralEnergy` within `ℳ⁺(V \ B) × ℳ⁺(E)` holds iff
`edgeWeightedMultiplicity = 1`. -/
theorem differentiableWithinAt_edgeSpectralEnergy_iff_simple [Fintype V] [DecidableRel G.Adj]
    (ω : V → V → ℝ) {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsOrientationOf G) {q : ℝ} (hq : 2 < q)
    {ν₀ : InternalNode B → ℝ} (hν₀ : IsNonnegNodeWeight B ν₀) {μ₀ : G.edgeSet → ℝ}
    (hμ₀ : IsNonnegEdgeMeasure G μ₀) (hker₀ : edgeDegenerateKer G B ω D ν₀ μ₀ = ⊥) {k : ℕ}
    (hk : k < Fintype.card (OrientedEdge D)) (hres : edgeResolventEigenvalue G B ω D ν₀ μ₀ k < 1)
    (hpos : 0 < edgeWeightedEigenvalue G B ω D ν₀ μ₀ k) :
    DifferentiableWithinAt ℝ
      (fun r : (InternalNode B → ℝ) × (G.edgeSet → ℝ) ↦
        edgeSpectralEnergy G B ω D q k r.1 r.2)
      {r | IsNonnegNodeWeight B r.1 ∧ IsNonnegEdgeMeasure G r.2} (ν₀, μ₀) ↔
    edgeWeightedMultiplicity G B ω D ν₀ μ₀ (edgeWeightedEigenvalue G B ω D ν₀ μ₀ k) = 1 := by
  have _ : Fintype (InternalNode B) := Fintype.ofFinite (InternalNode B)
  let S : Set ((InternalNode B → ℝ) × (G.edgeSet → ℝ)) :=
    {r | IsNonnegNodeWeight B r.1 ∧ IsNonnegEdgeMeasure G r.2}
  have hn : DifferentiableWithinAt ℝ
      (fun r : (InternalNode B → ℝ) × (G.edgeSet → ℝ) ↦ nodeMass B q r.1) S (ν₀, μ₀) :=
    ((hasFDerivAt_nodeMass B hq ν₀).comp (ν₀, μ₀)
      (ContinuousLinearMap.fst ℝ (InternalNode B → ℝ) (G.edgeSet → ℝ)).hasFDerivAt
      ).differentiableAt.differentiableWithinAt
  have he : DifferentiableWithinAt ℝ
      (fun r : (InternalNode B → ℝ) × (G.edgeSet → ℝ) ↦ edgeMass G q r.2) S (ν₀, μ₀) :=
    ((hasFDerivAt_edgeMass G hq μ₀).comp (ν₀, μ₀)
      (ContinuousLinearMap.snd ℝ (InternalNode B → ℝ) (G.edgeSet → ℝ)).hasFDerivAt
      ).differentiableAt.differentiableWithinAt
  rw [← differentiableWithinAt_edgeWeightedEigenvalue_iff_simple G B ω hD hν₀ hμ₀ hker₀ hk
    hres hpos]
  refine ⟨fun hE ↦ ?_, fun hw ↦ ?_⟩
  · have hinv : DifferentiableWithinAt ℝ
        (fun r : (InternalNode B → ℝ) × (G.edgeSet → ℝ) ↦
          (edgeWeightedEigenvalue G B ω D r.1 r.2 k)⁻¹) S (ν₀, μ₀) :=
      ((hE.add he).sub hn).congr_of_eventuallyEq
        (Eventually.of_forall fun r ↦ by simp [edgeSpectralEnergy_def])
        (by simp [edgeSpectralEnergy_def])
    have hev := (continuousAt_edgeWeightedEigenvalue G B ω hD hν₀ hμ₀ hker₀ hk hres
      ).tendsto.eventually (Ioi_mem_nhds hpos)
    exact ((hasDerivAt_inv (inv_ne_zero hpos.ne')).differentiableAt.differentiableWithinAt.comp
      (ν₀, μ₀) hinv (Set.mapsTo_univ _ _)).congr_of_eventuallyEq
      ((hev.filter_mono nhdsWithin_le_nhds).mono fun r hr ↦ by simp) (by simp)
  · exact ((hw.inv hpos.ne').add hn).sub he |>.congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ by simp [edgeSpectralEnergy_def])
      (by simp [edgeSpectralEnergy_def])

end EdgeKatoForward

/-! ### 3. Edge Spectral Energy Smooth Saddle-Point Theorems (`Main.tex:1798-1815`) -/

section EdgeSmoothSaddle
variable {V : Type*}

private lemma edge_kkt_from_smooth_saddle [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Set V) (ω : V → V → ℝ)
    {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsOrientationOf G) {q : ℝ} (hq : 2 < q) {k : ℕ}
    {ν₀ : InternalNode B → ℝ} (hν₀ : IsNonnegNodeWeight B ν₀) {μ₀ : G.edgeSet → ℝ}
    (hμ₀ : IsNonnegEdgeMeasure G μ₀) (hker₀ : edgeDegenerateKer G B ω D ν₀ μ₀ = ⊥)
    (hk : k < Fintype.card (OrientedEdge D)) (hres : edgeResolventEigenvalue G B ω D ν₀ μ₀ k < 1)
    (hpos : 0 < edgeWeightedEigenvalue G B ω D ν₀ μ₀ k)
    (hmult : edgeWeightedMultiplicity G B ω D ν₀ μ₀
      (edgeWeightedEigenvalue G B ω D ν₀ μ₀ k) = 1)
    {F₀ : OrientedEdge D → ℝ} (hF₀_eig : IsEdgeWeightedEigenpair G B ω D ν₀ μ₀
      (edgeWeightedEigenvalue G B ω D ν₀ μ₀ k) F₀)
    (hmin : IsLocalMinOn (fun ν ↦ edgeSpectralEnergy G B ω D q k ν μ₀)
      {ν | IsNonnegNodeWeight B ν} ν₀)
    (hmax : IsLocalMaxOn (fun μ ↦ edgeSpectralEnergy G B ω D q k ν₀ μ)
      {μ | IsNonnegEdgeMeasure G μ} μ₀) :
    let eta₀ := edgeWeightedEigenvalue G B ω D ν₀ μ₀ k
    (∃ c : InternalNode B → ℝ, (∀ u, 0 ≤ c u) ∧ (∀ u, c u * ν₀ u = 0) ∧
      ∀ u, -((edgeDiv G B ω D F₀ u) ^ 2 / (eta₀ ^ 2 * weightedArcNormSq G D μ₀ F₀)) +
        (ν₀ u) ^ (2 / (q - 2)) - c u = 0) ∧
    (∃ s : G.edgeSet → ℝ, (∀ e, 0 ≤ s e) ∧ (∀ e, s e * μ₀ e = 0) ∧
      ∀ e : OrientedEdge D,
        (F₀ e) ^ 2 / weightedNodeNormSq B ν₀ (edgeDiv G B ω D F₀) -
          (μ₀ (arcEquivEdgeSet hD e)) ^ (2 / (q - 2)) + s (arcEquivEdgeSet hD e) = 0) := by
  classical
  have _ : Fintype (InternalNode B) := Fintype.ofFinite (InternalNode B)
  set eta₀ := edgeWeightedEigenvalue G B ω D ν₀ μ₀ k
  set A := weightedArcNormSq G D μ₀ F₀
  set N := weightedNodeNormSq B ν₀ (edgeDiv G B ω D F₀)
  let L_inv := edgeEigFormCLM G B ω D F₀ (-(eta₀ ^ 2 * A)⁻¹) N⁻¹
  have hL_inv := hasStrictFDerivAt_inv_edgeWeightedEigenvalue_of_simple G B ω hD hν₀ hμ₀ hker₀ hk
    hres hpos hmult hF₀_eig
  have hD_ν_prod : HasFDerivAt (fun ν : InternalNode B → ℝ ↦ (ν, μ₀))
      (ContinuousLinearMap.inl ℝ (InternalNode B → ℝ) (G.edgeSet → ℝ)) ν₀ :=
    HasFDerivAt.congr_fderiv ((hasFDerivAt_id ν₀).prodMk (hasFDerivAt_const μ₀ ν₀))
      (ContinuousLinearMap.ext fun _ ↦ rfl)
  have hD_inv_ν : HasFDerivAt (fun ν ↦ (edgeWeightedEigenvalue G B ω D ν μ₀ k)⁻¹)
      (L_inv.comp (ContinuousLinearMap.inl ℝ (InternalNode B → ℝ) (G.edgeSet → ℝ))) ν₀ :=
    HasFDerivAt.congr_fderiv (hL_inv.hasFDerivAt.comp (f := fun ν ↦ (ν, μ₀)) ν₀ hD_ν_prod)
      (ContinuousLinearMap.ext fun h ↦ by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, L_inv,
          edgeEigFormCLM_apply]
        ring)
  let L_mν := ∑ u : InternalNode B, (|ν₀ u| ^ (q / (q - 2) - 2) * ν₀ u) •
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : InternalNode B ↦ ℝ) u
  have hD_ν : HasFDerivWithinAt (fun ν ↦ edgeSpectralEnergy G B ω D q k ν μ₀)
      (L_inv.comp (ContinuousLinearMap.inl ℝ (InternalNode B → ℝ) (G.edgeSet → ℝ)) + L_mν)
      {ν | ∀ u, 0 ≤ ν u} ν₀ :=
    (((hD_inv_ν.add (hasFDerivAt_nodeMass B hq ν₀)).sub
      (hasFDerivAt_const (edgeMass G q μ₀) ν₀)).congr_of_eventuallyEq
      (Eventually.of_forall fun ν ↦ by simp [edgeSpectralEnergy_def])
      |>.congr_fderiv (ContinuousLinearMap.ext fun h ↦ by simp [L_mν])).hasFDerivWithinAt
  have hS_ν : {ν : InternalNode B → ℝ | IsNonnegNodeWeight B ν} = {ν | ∀ u, 0 ≤ ν u} :=
    Set.ext fun _ ↦ isNonnegNodeWeight_iff B _
  have hkkt_ν := isMinOn_nonneg_kkt ((isNonnegNodeWeight_iff B ν₀).mp hν₀)
    (hS_ν ▸ hmin) hD_ν
  have harc_0 : weightedArcBilin G D (0 : G.edgeSet → ℝ) F₀ F₀ = 0 := by
    simp [weightedArcBilin_eq_sum hD]
  have hc_ex : ∃ c : InternalNode B → ℝ, (∀ u, 0 ≤ c u) ∧ (∀ u, c u * ν₀ u = 0) ∧
      ∀ u, -((edgeDiv G B ω D F₀ u) ^ 2 / (eta₀ ^ 2 * A)) + (ν₀ u) ^ (2 / (q - 2)) - c u = 0 := by
    refine ⟨fun u ↦ (L_inv.comp (ContinuousLinearMap.inl ℝ (InternalNode B → ℝ) (G.edgeSet → ℝ)) +
        L_mν) (Pi.single u (1 : ℝ)), fun u ↦ (hkkt_ν u).1, fun u ↦ (hkkt_ν u).2, fun u ↦ ?_⟩
    have hgrad_s : edgeGradBilin G B ω D (Pi.single u (1 : ℝ)) F₀ F₀ =
        (edgeDiv G B ω D F₀ u) ^ 2 := by
      simp [edgeGradBilin_def, weightedNodeBilin_eq_sum, Pi.single_apply, sq]
    have hL : (L_inv.comp (ContinuousLinearMap.inl ℝ (InternalNode B → ℝ) (G.edgeSet → ℝ)) +
        L_mν) (Pi.single u (1 : ℝ)) =
        -(edgeDiv G B ω D F₀ u) ^ 2 / (eta₀ ^ 2 * A) + ν₀ u ^ (2 / (q - 2)) := by
      simp only [add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inl_apply, L_inv, L_mν, edgeEigFormCLM_apply, hgrad_s, harc_0,
        mul_zero, add_zero, FunLike.coe_sum, Finset.sum_apply, smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        rpow_mass_deriv_nonneg hq ((isNonnegNodeWeight_iff B ν₀).mp hν₀ u)]
      ring
    change -((edgeDiv G B ω D F₀ u) ^ 2 / (eta₀ ^ 2 * A)) + ν₀ u ^ (2 / (q - 2)) -
      (L_inv.comp (ContinuousLinearMap.inl ℝ (InternalNode B → ℝ) (G.edgeSet → ℝ)) +
        L_mν) (Pi.single u (1 : ℝ)) = 0
    rw [hL]; ring
  have hD_μ_prod : HasFDerivAt (fun μ : G.edgeSet → ℝ ↦ (ν₀, μ))
      (ContinuousLinearMap.inr ℝ (InternalNode B → ℝ) (G.edgeSet → ℝ)) μ₀ :=
    HasFDerivAt.congr_fderiv ((hasFDerivAt_const ν₀ μ₀).prodMk (hasFDerivAt_id μ₀))
      (ContinuousLinearMap.ext fun _ ↦ rfl)
  have hD_inv_μ : HasFDerivAt (fun μ ↦ (edgeWeightedEigenvalue G B ω D ν₀ μ k)⁻¹)
      (L_inv.comp (ContinuousLinearMap.inr ℝ (InternalNode B → ℝ) (G.edgeSet → ℝ))) μ₀ :=
    HasFDerivAt.congr_fderiv (hL_inv.hasFDerivAt.comp (f := fun μ ↦ (ν₀, μ)) μ₀ hD_μ_prod)
      (ContinuousLinearMap.ext fun h ↦ by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, L_inv,
          edgeEigFormCLM_apply]
        ring)
  let L_mμ := ∑ s : G.edgeSet, (|μ₀ s| ^ (q / (q - 2) - 2) * μ₀ s) •
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : G.edgeSet ↦ ℝ) s
  have hD_μ : HasFDerivWithinAt (fun μ ↦ edgeSpectralEnergy G B ω D q k ν₀ μ)
      (L_inv.comp (ContinuousLinearMap.inr ℝ (InternalNode B → ℝ) (G.edgeSet → ℝ)) - L_mμ)
      {μ | ∀ e, 0 ≤ μ e} μ₀ :=
    (((hD_inv_μ.add (hasFDerivAt_const (nodeMass B q ν₀) μ₀)).sub
      (hasFDerivAt_edgeMass G hq μ₀)).congr_of_eventuallyEq
      (Eventually.of_forall fun μ ↦ by simp [edgeSpectralEnergy_def, add_sub_assoc])
      |>.congr_fderiv (ContinuousLinearMap.ext fun h ↦ by simp [L_mμ])).hasFDerivWithinAt
  have hS_μ : {μ : G.edgeSet → ℝ | IsNonnegEdgeMeasure G μ} = {μ | ∀ e, 0 ≤ μ e} :=
    Set.ext fun _ ↦ isNonnegEdgeMeasure_iff G _
  have hkkt_μ := isMaxOn_nonneg_kkt ((isNonnegEdgeMeasure_iff G μ₀).mp hμ₀)
    (hS_μ ▸ hmax) hD_μ
  have hgrad_0 : edgeGradBilin G B ω D (0 : InternalNode B → ℝ) F₀ F₀ = 0 := by
    simp [edgeGradBilin_def, weightedNodeBilin_eq_sum]
  refine ⟨hc_ex, fun s_e ↦ -(L_inv.comp
      (ContinuousLinearMap.inr ℝ (InternalNode B → ℝ) (G.edgeSet → ℝ)) - L_mμ)
      (Pi.single s_e (1 : ℝ)), fun e ↦ by linarith [(hkkt_μ e).1], fun e ↦ by
    linear_combination -(hkkt_μ e).2, fun e ↦ ?_⟩
  let se := arcEquivEdgeSet hD e
  have harc_s : weightedArcBilin G D (Pi.single se (1 : ℝ)) F₀ F₀ = (F₀ e) ^ 2 := by
    rw [weightedArcBilin_eq_sum hD]
    refine (Finset.sum_eq_single e (fun e' _ he' ↦ by
      have hne : arcEquivEdgeSet hD e' ≠ se := (arcEquivEdgeSet hD).injective.ne he'
      simp [hne])
      fun h ↦ absurd (Finset.mem_univ e) h).trans ?_
    simp [se, sq]
  have hL : (L_inv.comp (ContinuousLinearMap.inr ℝ (InternalNode B → ℝ) (G.edgeSet → ℝ)) - L_mμ)
      (Pi.single se (1 : ℝ)) = (F₀ e) ^ 2 / N - μ₀ se ^ (2 / (q - 2)) := by
    simp only [sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply, L_inv, L_mμ, edgeEigFormCLM_apply, hgrad_0, mul_zero,
      zero_add, harc_s, FunLike.coe_sum, Finset.sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      rpow_mass_deriv_nonneg hq ((isNonnegEdgeMeasure_iff G μ₀).mp hμ₀ se)]
    ring
  dsimp only; change (F₀ e) ^ 2 / N - μ₀ se ^ (2 / (q - 2)) +
    -((L_inv.comp (ContinuousLinearMap.inr ℝ (InternalNode B → ℝ) (G.edgeSet → ℝ)) - L_mμ)
      (Pi.single se (1 : ℝ))) = 0
  rw [hL]; ring

/-- **Smooth Saddle Correspondence for `edgeSpectralEnergy`** (`Main.tex:1798-1812`):
if `(ν₀, μ₀) ∈ ℳ⁺(V \ B) × ℳ⁺(E)` is a differentiable local saddle point of
`edgeSpectralEnergy G B ω D q k` (`2 < q`) at a nondegenerate finite positive generalized edge
eigenvalue `eta₀ = edgeWeightedEigenvalue G B ω D ν₀ μ₀ k` with eigenfunction `F₀`, then `eta₀`
is simple and `(eta₀ ^ (q / 2), F₀)` is an edge $q$-eigenpair. -/
theorem edgeQEigenpair_of_saddle_edgeSpectralEnergy [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Set V) (ω : V → V → ℝ)
    {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsOrientationOf G)
    {q : ℝ} (hq : 2 < q) {k : ℕ} {ν₀ : InternalNode B → ℝ} (hν₀ : IsNonnegNodeWeight B ν₀)
    {μ₀ : G.edgeSet → ℝ} (hμ₀ : IsNonnegEdgeMeasure G μ₀)
    (hker₀ : edgeDegenerateKer G B ω D ν₀ μ₀ = ⊥)
    (hk : k < Fintype.card (OrientedEdge D)) (hres : edgeResolventEigenvalue G B ω D ν₀ μ₀ k < 1)
    (hpos : 0 < edgeWeightedEigenvalue G B ω D ν₀ μ₀ k)
    (hdiff : DifferentiableWithinAt ℝ
      (fun r : (InternalNode B → ℝ) × (G.edgeSet → ℝ) ↦ edgeSpectralEnergy G B ω D q k r.1 r.2)
      {r | IsNonnegNodeWeight B r.1 ∧ IsNonnegEdgeMeasure G r.2} (ν₀, μ₀))
    (hmin : IsLocalMinOn (fun ν ↦ edgeSpectralEnergy G B ω D q k ν μ₀)
      {ν | IsNonnegNodeWeight B ν} ν₀)
    (hmax : IsLocalMaxOn (fun μ ↦ edgeSpectralEnergy G B ω D q k ν₀ μ)
      {μ | IsNonnegEdgeMeasure G μ} μ₀)
    {F₀ : OrientedEdge D → ℝ} (hF₀_eig : IsEdgeWeightedEigenpair G B ω D ν₀ μ₀
      (edgeWeightedEigenvalue G B ω D ν₀ μ₀ k) F₀) :
    edgeWeightedMultiplicity G B ω D ν₀ μ₀ (edgeWeightedEigenvalue G B ω D ν₀ μ₀ k) = 1 ∧
      IsEdgeQEigenpair G B ω D q ((edgeWeightedEigenvalue G B ω D ν₀ μ₀ k) ^ (q / 2)) F₀ := by
  have _ : Fintype (InternalNode B) := Fintype.ofFinite (InternalNode B)
  have hmult : edgeWeightedMultiplicity G B ω D ν₀ μ₀
      (edgeWeightedEigenvalue G B ω D ν₀ μ₀ k) = 1 :=
    (differentiableWithinAt_edgeSpectralEnergy_iff_simple G B ω hD hq hν₀ hμ₀ hker₀ hk hres
      hpos).mp hdiff
  have harc : 0 < weightedArcNormSq G D μ₀ F₀ :=
    arcNormSq_pos_of_eigenpair G B hD hμ₀ hker₀ hF₀_eig
  obtain ⟨⟨c, hc_nn, hc_comp, hc_eq⟩, ⟨s, hs_nn, hs_comp, hs_eq⟩⟩ :=
    edge_kkt_from_smooth_saddle G B ω hD hq hν₀ hμ₀ hker₀ hk hres hpos hmult hF₀_eig hmin hmax
  exact ⟨hmult, edgeQEigenpair_of_edgeKKT hD hq hν₀ hμ₀ hpos harc hF₀_eig hc_nn hc_comp hc_eq
    hs_nn hs_comp hs_eq⟩

/-- **Smooth Saddle + Conjugate Duality (`1 < p < 2`, `2 < q`)** (`Main.tex:1810-1814`):
a differentiable local saddle point `(ν₀, μ₀)` of `edgeSpectralEnergy G B ω D q k` (`2 < q`)
directly yields a $p$-Laplacian eigenpair `(eta₀ ^ (p / 2), dualNodeFunction G B ω D q F₀)`
for the conjugate exponent `1 < p < 2` satisfying `1 / p + 1 / q = 1`. -/
theorem pLaplacianEigenpair_of_saddle_edgeSpectralEnergy [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Set V) {ω : V → V → ℝ}
    (hω : ∀ x y, ω x y = ω y x) {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsOrientationOf G)
    {p q : ℝ} (hp : 1 < p) (hq : 2 < q) (hpq : 1 / p + 1 / q = 1) {k : ℕ}
    {ν₀ : InternalNode B → ℝ} (hν₀ : IsNonnegNodeWeight B ν₀) {μ₀ : G.edgeSet → ℝ}
    (hμ₀ : IsNonnegEdgeMeasure G μ₀) (hker₀ : edgeDegenerateKer G B ω D ν₀ μ₀ = ⊥)
    (hk : k < Fintype.card (OrientedEdge D)) (hres : edgeResolventEigenvalue G B ω D ν₀ μ₀ k < 1)
    (hpos : 0 < edgeWeightedEigenvalue G B ω D ν₀ μ₀ k)
    (hdiff : DifferentiableWithinAt ℝ
      (fun r : (InternalNode B → ℝ) × (G.edgeSet → ℝ) ↦ edgeSpectralEnergy G B ω D q k r.1 r.2)
      {r | IsNonnegNodeWeight B r.1 ∧ IsNonnegEdgeMeasure G r.2} (ν₀, μ₀))
    (hmin : IsLocalMinOn (fun ν ↦ edgeSpectralEnergy G B ω D q k ν μ₀)
      {ν | IsNonnegNodeWeight B ν} ν₀)
    (hmax : IsLocalMaxOn (fun μ ↦ edgeSpectralEnergy G B ω D q k ν₀ μ)
      {μ | IsNonnegEdgeMeasure G μ} μ₀)
    {F₀ : OrientedEdge D → ℝ} (hF₀_eig : IsEdgeWeightedEigenpair G B ω D ν₀ μ₀
      (edgeWeightedEigenvalue G B ω D ν₀ μ₀ k) F₀) :
    p < 2 ∧
      edgeWeightedMultiplicity G B ω D ν₀ μ₀ (edgeWeightedEigenvalue G B ω D ν₀ μ₀ k) = 1 ∧
      IsPLaplacianEigenpair G B ω p ((edgeWeightedEigenvalue G B ω D ν₀ μ₀ k) ^ (p / 2))
        (dualNodeFunction G B ω D q F₀) := by
  have _ : Fintype (InternalNode B) := Fintype.ofFinite (InternalNode B)
  have hq0 : 0 < q := by linarith
  have hp2 : p < 2 := by
    have h1q : 1 / q < 1 / 2 := one_div_lt_one_div_of_lt zero_lt_two hq
    have h1p : (1 / 2 : ℝ) < 1 / p := by linarith
    exact one_div_lt_one_div zero_lt_two (by linarith) |>.mp h1p
  obtain ⟨hmult, hedge⟩ := edgeQEigenpair_of_saddle_edgeSpectralEnergy G B ω hD hq hν₀ hμ₀ hker₀
    hk hres hpos hdiff hmin hmax hF₀_eig
  set eta₀ := edgeWeightedEigenvalue G B ω D ν₀ μ₀ k
  have hpow_ne : (eta₀ ^ (q / 2)) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
  have hd := (pLaplacianEigenpair_of_edgeQEigenpair hω hD hp (by linarith) hpq hedge hpow_ne).1
  have hexp : (eta₀ ^ (q / 2)) ^ (p / q) = eta₀ ^ (p / 2) := by
    rw [← Real.rpow_mul hpos.le]; congr 1; field_simp [hq0.ne']
  exact ⟨hp2, hmult, hexp ▸ hd⟩

/-- Global `IsSaddlePointOn` specialization of `edgeQEigenpair_of_saddle_edgeSpectralEnergy`. -/
theorem edgeQEigenpair_of_isSaddlePointOn_edgeSpectralEnergy [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Set V) (ω : V → V → ℝ)
    {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsOrientationOf G)
    {q : ℝ} (hq : 2 < q) {k : ℕ} {ν₀ : InternalNode B → ℝ} (hν₀ : IsNonnegNodeWeight B ν₀)
    {μ₀ : G.edgeSet → ℝ} (hμ₀ : IsNonnegEdgeMeasure G μ₀)
    (hker₀ : edgeDegenerateKer G B ω D ν₀ μ₀ = ⊥)
    (hk : k < Fintype.card (OrientedEdge D)) (hres : edgeResolventEigenvalue G B ω D ν₀ μ₀ k < 1)
    (hpos : 0 < edgeWeightedEigenvalue G B ω D ν₀ μ₀ k)
    (hdiff : DifferentiableWithinAt ℝ
      (fun r : (InternalNode B → ℝ) × (G.edgeSet → ℝ) ↦ edgeSpectralEnergy G B ω D q k r.1 r.2)
      {r | IsNonnegNodeWeight B r.1 ∧ IsNonnegEdgeMeasure G r.2} (ν₀, μ₀))
    (hsaddle : IsSaddlePointOn {ν | IsNonnegNodeWeight B ν} {μ | IsNonnegEdgeMeasure G μ}
      (edgeSpectralEnergy G B ω D q k) ν₀ μ₀)
    {F₀ : OrientedEdge D → ℝ} (hF₀_eig : IsEdgeWeightedEigenpair G B ω D ν₀ μ₀
      (edgeWeightedEigenvalue G B ω D ν₀ μ₀ k) F₀) :
    edgeWeightedMultiplicity G B ω D ν₀ μ₀ (edgeWeightedEigenvalue G B ω D ν₀ μ₀ k) = 1 ∧
      IsEdgeQEigenpair G B ω D q ((edgeWeightedEigenvalue G B ω D ν₀ μ₀ k) ^ (q / 2)) F₀ :=
  edgeQEigenpair_of_saddle_edgeSpectralEnergy G B ω hD hq hν₀ hμ₀ hker₀ hk hres hpos hdiff
    (isMinOn_iff.mpr fun ν hν ↦ hsaddle ν hν μ₀ hμ₀).isLocalMinOn
    (isMaxOn_iff.mpr fun μ hμ ↦ hsaddle ν₀ hν₀ μ hμ).isLocalMaxOn hF₀_eig

/-- Concrete joint non-vacuity witness on `K_2` (`Fin 2`, `B = {0}`, `q = 3`, `p = 3 / 2`, `k = 0`)
verifying that all hypotheses and conclusions of `edgeQEigenpair_of_saddle_edgeSpectralEnergy` and
`pLaplacianEigenpair_of_saddle_edgeSpectralEnergy` hold simultaneously without any `η` oracle. -/
theorem exists_fin_two_edgeSpectralEnergy_saddle_witness :
    ∃ (G : SimpleGraph (Fin 2)) (_ : DecidableRel G.Adj) (B : Set (Fin 2))
      (_ : Fintype (InternalNode B)) (ω : Fin 2 → Fin 2 → ℝ) (D : Digraph (Fin 2))
      (_ : DecidableRel D.Adj) (ν₀ : InternalNode B → ℝ) (μ₀ : G.edgeSet → ℝ)
      (F₀ : OrientedEdge D → ℝ),
      D.IsOrientationOf G ∧ IsNonnegNodeWeight B ν₀ ∧ IsNonnegEdgeMeasure G μ₀ ∧
        edgeDegenerateKer G B ω D ν₀ μ₀ = ⊥ ∧ 0 < Fintype.card (OrientedEdge D) ∧
        edgeResolventEigenvalue G B ω D ν₀ μ₀ 0 < 1 ∧
        0 < edgeWeightedEigenvalue G B ω D ν₀ μ₀ 0 ∧
        DifferentiableWithinAt ℝ
          (fun r : (InternalNode B → ℝ) × (G.edgeSet → ℝ) ↦
            edgeSpectralEnergy G B ω D 3 0 r.1 r.2)
          {r | IsNonnegNodeWeight B r.1 ∧ IsNonnegEdgeMeasure G r.2} (ν₀, μ₀) ∧
        IsLocalMinOn (fun ν ↦ edgeSpectralEnergy G B ω D 3 0 ν μ₀)
          {ν | IsNonnegNodeWeight B ν} ν₀ ∧
        IsLocalMaxOn (fun μ ↦ edgeSpectralEnergy G B ω D 3 0 ν₀ μ)
          {μ | IsNonnegEdgeMeasure G μ} μ₀ ∧
        IsEdgeWeightedEigenpair G B ω D ν₀ μ₀ (edgeWeightedEigenvalue G B ω D ν₀ μ₀ 0) F₀ ∧
        edgeWeightedMultiplicity G B ω D ν₀ μ₀
          (edgeWeightedEigenvalue G B ω D ν₀ μ₀ 0) = 1 ∧
        IsEdgeQEigenpair G B ω D 3 ((edgeWeightedEigenvalue G B ω D ν₀ μ₀ 0) ^ (3 / 2 : ℝ)) F₀ ∧
        IsPLaplacianEigenpair G B ω (3 / 2 : ℝ)
          ((edgeWeightedEigenvalue G B ω D ν₀ μ₀ 0) ^ ((3 / 2 : ℝ) / 2))
          (dualNodeFunction G B ω D 3 F₀) := by
  classical
  let G : SimpleGraph (Fin 2) := ⊤; let D : Digraph (Fin 2) := { Adj := (· < ·) }
  have hD : D.IsOrientationOf G := Digraph.isOrientationOf_iff.mpr ⟨fun _ _ ↦ lt_asymm, by
    ext u v; simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, G, D]
    fin_cases u <;> fin_cases v <;> decide⟩
  let B : Set (Fin 2) := {0}; let ω : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
  let u₁ : InternalNode B := ⟨1, by simp [B]⟩
  let e₀ : OrientedEdge D := ⟨(0, 1), by decide⟩
  let s₀ : G.edgeSet := arcEquivEdgeSet hD e₀
  let ν₀ : InternalNode B → ℝ := fun _ ↦ 1; let μ₀ : G.edgeSet → ℝ := fun _ ↦ 1
  let F₀ : OrientedEdge D → ℝ := fun _ ↦ 1
  have hu_eq : ∀ u : InternalNode B, u = u₁ := fun ⟨u, hu⟩ ↦ by
    fin_cases u
    · exact absurd (by simp [B]) hu
    · rfl
  have he_eq : ∀ e : OrientedEdge D, e = e₀ := fun ⟨⟨a, b⟩, h⟩ ↦ by
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)
  have hs_eq : ∀ s : G.edgeSet, s = s₀ := fun s ↦ by
    obtain ⟨e, rfl⟩ := (arcEquivEdgeSet hD).surjective s; rw [he_eq e]
  have hsum_u : ∀ g : InternalNode B → ℝ, ∑ u : InternalNode B, g u = g u₁ := fun g ↦
    Finset.sum_eq_single u₁ (fun u _ hu ↦ absurd (hu_eq u) hu)
      (fun h ↦ absurd (Finset.mem_univ u₁) h)
  have hsum_e : ∀ g : OrientedEdge D → ℝ, ∑ e : OrientedEdge D, g e = g e₀ := fun g ↦
    Finset.sum_eq_single e₀ (fun e _ he ↦ absurd (he_eq e) he)
      (fun h ↦ absurd (Finset.mem_univ e₀) h)
  have hsum_s : ∀ g : G.edgeSet → ℝ, ∑ s : G.edgeSet, g s = g s₀ := fun g ↦
    Finset.sum_eq_single s₀ (fun s _ hs ↦ absurd (hs_eq s) hs)
      (fun h ↦ absurd (Finset.mem_univ s₀) h)
  have hcard : Fintype.card (OrientedEdge D) = 1 := Fintype.card_eq_one_iff.mpr ⟨e₀, he_eq⟩
  have hk0 : (0 : ℕ) < Fintype.card (OrientedEdge D) := by rw [hcard]; exact zero_lt_one
  have hdiv : ∀ (X : OrientedEdge D → ℝ) (u : InternalNode B),
      edgeDiv G B ω D X u = X e₀ := fun X u ↦ by
    rw [hu_eq u, edgeDiv_def, Matrix.mulVec, dotProduct, hsum_e]
    simp [u₁, e₀, Matrix.transpose_apply, orientedIncidenceMatrix_apply, G, ω]
  have hν₀ : IsNonnegNodeWeight B ν₀ := (isNonnegNodeWeight_iff B ν₀).mpr fun _ ↦ zero_le_one
  have hμ₀ : IsNonnegEdgeMeasure G μ₀ := (isNonnegEdgeMeasure_iff G μ₀).mpr fun _ ↦ zero_le_one
  have hker₀ : edgeDegenerateKer G B ω D ν₀ μ₀ = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun Z hZ ↦ funext fun e ↦ by
      rw [he_eq e]
      have hz := ((mem_edgeDegenerateKer_iff G B ω D ν₀ μ₀ Z).mp hZ).2 e₀ (hD.adj_of_adj e₀.2)
      simpa [μ₀] using hz
  have hres_eq : ∀ {ν : InternalNode B → ℝ} {μ : G.edgeSet → ℝ},
      0 < ν u₁ + μ s₀ → edgeDegenerateKer G B ω D ν μ = ⊥ →
      edgeResolventEigenvalue G B ω D ν μ 0 = ν u₁ / (ν u₁ + μ s₀) := fun {ν μ} hsum hker ↦ by
    have hW : edgeWellDefinedSubspace G B ω D ν μ = ⊤ := edgeWellDefinedSubspace_eq_top B ω hker
    obtain ⟨W₀, hW₀⟩ := LinearMap.BilinForm.exists_submodule_le_finrank_eq
      (show 0 + 1 ≤ Module.finrank ℝ (⊤ : Submodule ℝ (OrientedEdge D → ℝ)) by
        rw [finrank_top, finrank_arcs, hcard])
    have hray : ∀ X : OrientedEdge D → ℝ, X ≠ 0 →
        (edgeGradBilin G B ω D ν).rayleighQuotient (edgePencilTotalBilin G B ω D ν μ) X =
          ν u₁ / (ν u₁ + μ s₀) := fun X hXne ↦ by
      have hX0 : X e₀ ≠ 0 := fun h0 ↦ hXne (funext fun e ↦ by rw [he_eq e]; exact h0)
      rw [LinearMap.BilinForm.rayleighQuotient_def, edgePencilTotalBilin_def,
        edgeGradBilin_self, weightedArcBilin_self, weightedNodeNormSq_eq_sum,
        weightedArcNormSq_eq_sum hD, hsum_u, hsum_e, hdiv X u₁,
        show arcEquivEdgeSet hD e₀ = s₀ from rfl]
      have hx2 : 0 < (X e₀) ^ 2 := sq_pos_of_ne_zero hX0
      field_simp [hsum.ne', hx2.ne']
    have hsup_eq : ∀ W ∈ {W : Submodule ℝ (OrientedEdge D → ℝ) |
        W ≤ ⊤ ∧ Module.Finite ℝ W ∧ Module.finrank ℝ W = 0 + 1},
        (edgeGradBilin G B ω D ν).subspaceRayleighSup (edgePencilTotalBilin G B ω D ν μ) W =
          ν u₁ / (ν u₁ + μ s₀) := fun W ⟨_, _, hDimW⟩ ↦ by
      obtain ⟨X, hXW, hXne⟩ :=
        LinearMap.BilinForm.exists_ne_zero_of_finrank_pos (by omega : 0 < Module.finrank ℝ W)
      have hset : (edgeGradBilin G B ω D ν).subspaceRayleighSet
          (edgePencilTotalBilin G B ω D ν μ) W = {ν u₁ / (ν u₁ + μ s₀)} := by
        ext r; simp only [LinearMap.BilinForm.mem_subspaceRayleighSet_iff, Set.mem_singleton_iff]
        exact ⟨fun ⟨Y, _, hYne, hYr⟩ ↦ (hYr ▸ hray Y hYne),
          fun hr ↦ ⟨X, hXW, hXne, hr ▸ hray X hXne⟩⟩
      rw [LinearMap.BilinForm.subspaceRayleighSup_def, hset, csSup_singleton]
    have hcf : (edgeGradBilin G B ω D ν).courantFischerSet
        (edgePencilTotalBilin G B ω D ν μ) ⊤ 0 = {ν u₁ / (ν u₁ + μ s₀)} := by
      ext r; simp only [LinearMap.BilinForm.courantFischerSet_def, Set.mem_image,
        Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨W, hW, hr⟩ ↦ hr ▸ hsup_eq W hW,
        fun hr ↦ ⟨W₀, hW₀, hr ▸ hsup_eq W₀ hW₀⟩⟩
    rw [edgeResolventEigenvalue_def, hW, LinearMap.BilinForm.courantFischer_def, hcf,
      csInf_singleton]
  have heig_val : ∀ {ν : InternalNode B → ℝ} {μ : G.edgeSet → ℝ},
      0 < ν u₁ → 0 < μ s₀ → edgeWeightedEigenvalue G B ω D ν μ 0 = ν u₁ / μ s₀ :=
    fun {ν μ} hνp hμp ↦ by
      have hker : edgeDegenerateKer G B ω D ν μ = ⊥ :=
        (Submodule.eq_bot_iff _).mpr fun Z hZ ↦ funext fun e ↦ by
          rw [he_eq e]
          have hz := ((mem_edgeDegenerateKer_iff G B ω D ν μ Z).mp hZ).2 e₀ (hD.adj_of_adj e₀.2)
          have hz' : μ s₀ * Z e₀ = 0 := by simpa [s₀, arcEquivEdgeSet_apply] using hz
          exact (mul_eq_zero.mp hz').resolve_left hμp.ne'
      rw [edgeWeightedEigenvalue_def, hres_eq (by linarith) hker]
      have h1 : 1 - ν u₁ / (ν u₁ + μ s₀) = μ s₀ / (ν u₁ + μ s₀) := by
        field_simp [(by linarith : ν u₁ + μ s₀ ≠ 0)]; ring
      rw [h1, div_div_div_cancel_right₀ (by linarith : ν u₁ + μ s₀ ≠ 0)]
  have hres0 : edgeResolventEigenvalue G B ω D ν₀ μ₀ 0 < 1 := by
    rw [hres_eq (by norm_num [ν₀, μ₀]) hker₀]; norm_num [ν₀, μ₀]
  have heta₀_val : edgeWeightedEigenvalue G B ω D ν₀ μ₀ 0 = 1 := by
    rw [heig_val (by norm_num [ν₀]) (by norm_num [μ₀])]; norm_num [ν₀, μ₀]
  have hpos0 : 0 < edgeWeightedEigenvalue G B ω D ν₀ μ₀ 0 := heta₀_val ▸ zero_lt_one
  have hF₀_eig : IsEdgeWeightedEigenpair G B ω D ν₀ μ₀
      (edgeWeightedEigenvalue G B ω D ν₀ μ₀ 0) F₀ :=
    (isEdgeWeightedEigenpair_iff_of_isOrientationOf hD ν₀ μ₀ _ F₀).mpr
      ⟨fun h0 ↦ one_ne_zero (congrFun h0 e₀), fun e ↦ by
        rw [he_eq e, heta₀_val, edgeWeightedOperator_def,
          orientedIncidence_apply_of_isOrientationOf hD]
        dsimp only [e₀]
        rw [fullIncidence_apply, extendZero_apply_notMem _ (by simp [B] : (1 : Fin 2) ∉ B),
          extendZero_apply_mem _ (rfl : (0 : Fin 2) ∈ B), hdiv F₀ ⟨1, by simp [B]⟩]
        simp [ω, ν₀, μ₀, F₀]⟩
  have hmult1 : edgeWeightedMultiplicity G B ω D ν₀ μ₀
      (edgeWeightedEigenvalue G B ω D ν₀ μ₀ 0) = 1 := by
    have hle : edgeWeightedMultiplicity G B ω D ν₀ μ₀
        (edgeWeightedEigenvalue G B ω D ν₀ μ₀ 0) ≤ 1 := by
      rw [edgeWeightedMultiplicity_def]
      calc Module.finrank ℝ (edgeWeightedEigenspace G B ω D ν₀ μ₀
              (edgeWeightedEigenvalue G B ω D ν₀ μ₀ 0))
          ≤ Module.finrank ℝ (OrientedEdge D → ℝ) := Submodule.finrank_le _
        _ = Fintype.card (OrientedEdge D) := finrank_arcs D
        _ = 1 := hcard
    have hpos_m : 0 < edgeWeightedMultiplicity G B ω D ν₀ μ₀
        (edgeWeightedEigenvalue G B ω D ν₀ μ₀ 0) := by
      rw [edgeWeightedMultiplicity_def]
      have : Nontrivial (edgeWeightedEigenspace G B ω D ν₀ μ₀
          (edgeWeightedEigenvalue G B ω D ν₀ μ₀ 0)) :=
        ⟨⟨⟨F₀, (mem_edgeWeightedEigenspace_iff ..).mpr fun e ↦ by rw [hF₀_eig.eq e]⟩, 0,
          by simp [Subtype.ext_iff, hF₀_eig.ne_zero]⟩⟩
      exact Module.finrank_pos
    omega
  have hdiff := (differentiableWithinAt_edgeSpectralEnergy_iff_simple G B ω hD
    (by norm_num : (2 : ℝ) < 3) hν₀ hμ₀ hker₀ hk0 hres0 hpos0).mpr hmult1
  have hmin : IsLocalMinOn (fun ν ↦ edgeSpectralEnergy G B ω D 3 0 ν μ₀)
      {ν | IsNonnegNodeWeight B ν} ν₀ := by
    have hopen : IsOpen {ν : InternalNode B → ℝ | 0 < ν u₁} :=
      isOpen_lt continuous_const (continuous_apply u₁)
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (by norm_num [ν₀])), self_mem_nhdsWithin]
      with ν hνp _
    change edgeSpectralEnergy G B ω D 3 0 ν₀ μ₀ ≤ edgeSpectralEnergy G B ω D 3 0 ν μ₀
    have hvalν : edgeSpectralEnergy G B ω D 3 0 ν μ₀ =
        (ν u₁)⁻¹ + (1 / 3 : ℝ) * (ν u₁) ^ (3 : ℝ) - 1 / 3 := by
      rw [edgeSpectralEnergy_def, heig_val hνp (by norm_num [μ₀]),
        nodeMass_eq_sum B 3 ν, edgeMass_def G 3 μ₀, hsum_u, hsum_s, abs_of_pos hνp]
      norm_num [μ₀]
    have hval₀ : edgeSpectralEnergy G B ω D 3 0 ν₀ μ₀ = 1 := by
      rw [edgeSpectralEnergy_def, heta₀_val, nodeMass_eq_sum B 3 ν₀, edgeMass_def G 3 μ₀,
        hsum_u, hsum_s]
      norm_num [ν₀, μ₀]
    rw [hvalν, hval₀]
    set t := ν u₁
    have ht : 0 < t := hνp
    have hpos_num : 0 ≤ (t - 1) ^ 2 * (t ^ 2 + 2 * t + 3) / (3 * t) :=
      div_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) (by linarith)
    have hid : t⁻¹ + (1 / 3 : ℝ) * t ^ (3 : ℕ) - 1 / 3 - 1 =
        (t - 1) ^ 2 * (t ^ 2 + 2 * t + 3) / (3 * t) := by field_simp [ht.ne']; ring
    norm_cast at hid ⊢; linarith
  have hmax : IsLocalMaxOn (fun μ ↦ edgeSpectralEnergy G B ω D 3 0 ν₀ μ)
      {μ | IsNonnegEdgeMeasure G μ} μ₀ := by
    have hopen : IsOpen {μ : G.edgeSet → ℝ | 0 < μ s₀} :=
      isOpen_lt continuous_const (continuous_apply s₀)
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (by norm_num [μ₀])), self_mem_nhdsWithin]
      with μ hμp _
    have hvalμ : edgeSpectralEnergy G B ω D 3 0 ν₀ μ =
        μ s₀ + 1 / 3 - (1 / 3 : ℝ) * (μ s₀) ^ (3 : ℝ) := by
      rw [edgeSpectralEnergy_def, heig_val (by norm_num [ν₀]) hμp,
        nodeMass_eq_sum B 3 ν₀, edgeMass_def G 3 μ, hsum_u, hsum_s, abs_of_pos hμp]
      norm_num [ν₀]
    have hval₀ : edgeSpectralEnergy G B ω D 3 0 ν₀ μ₀ = 1 := by
      rw [edgeSpectralEnergy_def, heta₀_val, nodeMass_eq_sum B 3 ν₀, edgeMass_def G 3 μ₀,
        hsum_u, hsum_s]
      norm_num [ν₀, μ₀]
    rw [hvalμ, hval₀]
    set s := μ s₀
    have hs : 0 < s := hμp
    have h3 : s ^ (3 : ℝ) = s ^ 3 := by norm_cast
    rw [h3]
    nlinarith [sq_nonneg (s - 1), hs]
  obtain ⟨_, hedge⟩ := edgeQEigenpair_of_saddle_edgeSpectralEnergy G B ω hD
    (by norm_num : (2 : ℝ) < 3) hν₀ hμ₀ hker₀ hk0 hres0 hpos0 hdiff hmin hmax hF₀_eig
  obtain ⟨_, _, hplap⟩ := pLaplacianEigenpair_of_saddle_edgeSpectralEnergy G B (fun _ _ ↦ rfl) hD
    (p := 3 / 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) hν₀ hμ₀ hker₀ hk0 hres0 hpos0
    hdiff hmin hmax hF₀_eig
  exact ⟨G, inferInstance, B, inferInstance, ω, D, inferInstance, ν₀, μ₀, F₀, hD, hν₀, hμ₀,
    hker₀, hk0, hres0, hpos0, hdiff, hmin, hmax, hF₀_eig, hmult1, hedge, hplap⟩

end EdgeSmoothSaddle

end Papers.arxiv_2405_07056
