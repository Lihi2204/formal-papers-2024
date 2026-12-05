module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Borodulin-Nadzieja, Barnabás Farkas,
   Sebastian Jachimek, Anna Pelczar-Barwacz, "The zoo of combinatorial Banach spaces",
   arXiv:2404.01733, https://arxiv.org/abs/2404.01733, DOI:
   https://doi.org/10.4064/sm240407-14-1. Original paper copyright (c) 2024–2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnconditionalBasisRigidity.ClassicalTriad
public import Papers.arxiv_2404_01733.Spaces
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basis

/-!
# Restriction Subspaces, Classical Identifications ($c_0$, $\ell_1$), and $c_0$-Characterization

This module establishes three foundational structural bridges for combinatorial Banach spaces
(`arXiv:2404.01733`, Sections 1, 2, and 4.A):

1. **Subset restrictions** (`CombSpace.restrictLI` and
   `CombSpace.range_restrictLI_eq_topologicalClosure_span`): for any hereditary cover
   $\mathcal{C}$ and subset $H \subseteq \Omega$, extending sequences by zero gives a linear
   isometry $X_{\mathcal{C} \upharpoonright H} \hookrightarrow X_{\mathcal{C}}$ whose range is the
   closed linear span $[(e_k)_{k \in H}] = \overline{\mathrm{span}}\{e_k : k \in H\}$.
2. **Classical sequence space identifications** (`CombSpace.atMostOneEquivZeroAtInfty` and
   `CombSpace.finiteSubsetsEquivLpOne`):
   $X_{[\Omega]^{\le 1}} \simeq_{\mathrm{isom}} C_0(\Omega, \mathbb{R})$ and
   $X_{[\Omega]^{<\infty}} \simeq_{\mathrm{isom}} \ell^1(\Omega, \mathbb{R})$.
3. **Characterization of $X_{\mathcal{F}} \simeq c_0$**
   (`CombSpace.isEquivalent_zeroAtInfty_iff_bdd_ncard` and
   `CombSpace.nonempty_continuousLinearEquiv_zeroAtInfty_iff`): for
   $\mathcal{F} \in \mathrm{FHC}(\Omega)$, $X_{\mathcal{F}}$ is isomorphic to
   $C_0(\Omega, \mathbb{R})$ iff its canonical basis is equivalent to the canonical basis of
   $C_0(\Omega, \mathbb{R})$ iff $\sup_{F \in \mathcal{F}} |F| < \infty$.

## Main declarations

- `Papers.arxiv_2404_01733.CombSpace.restrictLI`
- `Papers.arxiv_2404_01733.CombSpace.range_restrictLI_eq_topologicalClosure_span`
- `Papers.arxiv_2404_01733.CombSpace.atMostOneEquivZeroAtInfty`
- `Papers.arxiv_2404_01733.CombSpace.finiteSubsetsEquivLpOne`
- `Papers.arxiv_2404_01733.CombSpace.isEquivalent_zeroAtInfty_iff_bdd_ncard`
- `Papers.arxiv_2404_01733.CombSpace.nonempty_continuousLinearEquiv_zeroAtInfty_iff`

## Source correspondence

- `ZOO-fin.tex`, lines 165, 204, 217, 456–458 (`arXiv:2404.01733`).
-/

public section

noncomputable section

namespace Papers.arxiv_2404_01733

open Filter Function Set Topology
open scoped BigOperators ENNReal NNReal lp ZeroAtInfty

variable {Ω : Type*}

/-! ### 1. Subset restriction $X_{\mathcal{C} \upharpoonright H} \simeq [(e_k)_{k \in H}]$ -/

private def extendZero (H : Set Ω) (y : H → ℝ) (k : Ω) : ℝ := by
  classical exact if hk : k ∈ H then y ⟨k, hk⟩ else 0

@[simp]
private theorem extendZero_of_mem {H : Set Ω} {y : H → ℝ} {k : Ω} (hk : k ∈ H) :
    extendZero H y k = y ⟨k, hk⟩ := by
  classical simp [extendZero, hk]

@[simp]
private theorem extendZero_of_notMem {H : Set Ω} {y : H → ℝ} {k : Ω} (hk : k ∉ H) :
    extendZero H y k = 0 := by
  classical simp [extendZero, hk]

private theorem sum_subtype_eq_sum_filter_aux (F : Finset Ω) (H : Set Ω)
    [DecidablePred (· ∈ H)] (g : H → ℝ) :
    ∑ z ∈ F.subtype (· ∈ H), g z = ∑ k ∈ F.filter (· ∈ H), extendZero H g k :=
  Finset.sum_nbij (fun z : H ↦ z.1)
    (fun z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hz, z.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun k hk ↦ ⟨⟨k, (Finset.mem_filter.mp hk).2⟩,
      Finset.mem_subtype.mpr (Finset.mem_filter.mp hk).1, rfl⟩)
    (fun z _ ↦ by simp [z.2])

/-- Isometric linear embedding $X_{\mathcal{C} \upharpoonright H} \hookrightarrow X_{\mathcal{C}}$
extending a sequence on $H \subseteq \Omega$ by zero outside $H$. -/
def CombSpace.restrictLI (𝒞 : Set (Set Ω)) [hher : IsHereditary 𝒞] [IsCover 𝒞] (H : Set Ω) :
    CombSpace (restrictFamily 𝒞 H) →ₗᵢ[ℝ] CombSpace 𝒞 where
  toFun y :=
    ⟨extendZero H y, by
      classical
      refine isExhMem_iff_forall_pos.mpr fun ε hε ↦ ?_
      obtain ⟨E, hE⟩ := isExhMem_iff_forall_pos.mp y.isExhMem ε hε
      refine ⟨E.image Subtype.val, ?_⟩
      rw [combENorm_eq_iSup_finset]
      refine (iSup₂_le fun C hC ↦ iSup₂_le fun F hFC ↦ ?_).trans_lt hE
      let F_H : Finset H := F.subtype (· ∈ H)
      have hF_H_mem : (F_H : Set H) ∈ restrictFamily 𝒞 H := by
        rw [mem_restrictFamily_iff]
        refine hher.subset_mem ?_ hC
        rintro _ ⟨⟨k, _⟩, hkF, rfl⟩
        exact hFC (Finset.mem_subtype.mp hkF)
      have hsum : ∑ k ∈ F,
          |coordProj ((E.image Subtype.val : Finset Ω) : Set Ω)ᶜ (extendZero H y) k| =
          ∑ z ∈ F_H, |coordProj (E : Set H)ᶜ y z| := by
        rw [sum_subtype_eq_sum_filter_aux F H (fun z ↦ |coordProj (E : Set H)ᶜ y z|)]
        refine (Finset.sum_filter_of_ne (p := (· ∈ H)) fun k _ hne ↦ ?_).symm.trans ?_
        · by_contra hkH
          apply hne
          by_cases hkE : k ∈ ((E.image Subtype.val : Finset Ω) : Set Ω)ᶜ
          · rw [coordProj_apply_of_mem hkE, extendZero_of_notMem hkH, abs_zero]
          · rw [coordProj_apply_of_notMem hkE, abs_zero]
        · refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkH : k ∈ H := (Finset.mem_filter.mp hk).2
          let z : H := ⟨k, hkH⟩
          by_cases hkE : z ∈ E
          · have hkE' : k ∉ ((E.image Subtype.val : Finset Ω) : Set Ω)ᶜ :=
              not_not.mpr (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨z, hkE, rfl⟩))
            have hzE : z ∉ (E : Set H)ᶜ := not_not.mpr (Finset.mem_coe.mpr hkE)
            rw [coordProj_apply_of_notMem hkE', extendZero_of_mem hkH,
              coordProj_apply_of_notMem hzE]
          · have hkE' : k ∈ ((E.image Subtype.val : Finset Ω) : Set Ω)ᶜ := by
              intro hmem
              rcases Finset.mem_image.mp (Finset.mem_coe.mp hmem) with ⟨w, hwE, hwk⟩
              have hwz : w = z := Subtype.ext hwk
              exact hkE (hwz ▸ hwE)
            have hzE : z ∈ (E : Set H)ᶜ := Finset.notMem_mono Subset.rfl hkE
            rw [coordProj_apply_of_mem hkE', extendZero_of_mem hkH,
              extendZero_of_mem hkH, coordProj_apply_of_mem hzE]
      rw [hsum, combENorm_eq_iSup_finset]
      exact le_iSup₂_of_le (F_H : Set H) hF_H_mem (le_iSup₂_of_le F_H Subset.rfl le_rfl)⟩
  map_add' x y := by
    ext k; by_cases hk : k ∈ H <;> simp [hk]
  map_smul' c x := by
    ext k; by_cases hk : k ∈ H <;> simp [hk]
  norm_map' y := by
    classical
    change (combENorm 𝒞 (extendZero H y)).toReal = (combENorm (restrictFamily 𝒞 H) y).toReal
    congr 1
    rw [combENorm_eq_iSup_finset, combENorm_eq_iSup_finset]
    refine le_antisymm (iSup₂_le fun C hC ↦ iSup₂_le fun F hFC ↦ ?_)
      (iSup₂_le fun D hD ↦ iSup₂_le fun G hGD ↦ ?_)
    · let F_H : Finset H := F.subtype (· ∈ H)
      have hF_H_mem : (F_H : Set H) ∈ restrictFamily 𝒞 H := by
        rw [mem_restrictFamily_iff]
        refine hher.subset_mem ?_ hC
        rintro _ ⟨⟨k, _⟩, hkF, rfl⟩
        exact hFC (Finset.mem_subtype.mp hkF)
      have hsum : ∑ k ∈ F, |extendZero H y k| = ∑ z ∈ F_H, |y z| := by
        rw [sum_subtype_eq_sum_filter_aux F H (fun z ↦ |y z|)]
        refine (Finset.sum_filter_of_ne (p := (· ∈ H)) fun k _ hne ↦ ?_).symm.trans ?_
        · by_contra hkH; exact hne (by simp [hkH])
        · exact Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_filter.mp hk).2]
      rw [hsum]
      exact le_iSup₂_of_le (F_H : Set H) hF_H_mem (le_iSup₂_of_le F_H Subset.rfl le_rfl)
    · let F : Finset Ω := G.image Subtype.val
      have hFD : (F : Set Ω) ⊆ Subtype.val '' D := by
        intro k hkF
        rcases Finset.mem_image.mp hkF with ⟨z, hzG, rfl⟩
        exact ⟨z, hGD hzG, rfl⟩
      have hsum : ∑ z ∈ G, |y z| = ∑ k ∈ F, |extendZero H y k| := by
        rw [Finset.sum_image (fun a _ b _ hab ↦ Subtype.ext hab)]
        exact Finset.sum_congr rfl fun z _ ↦ by simp [z.2]
      rw [hsum]
      exact le_iSup₂_of_le (Subtype.val '' D) (mem_restrictFamily_iff.mp hD)
        (le_iSup₂_of_le F hFD le_rfl)

/-- The isometric image of $X_{\mathcal{C} \upharpoonright H}$ inside $X_{\mathcal{C}}$ equals the
closed linear span $[(e_k)_{k \in H}] = \overline{\mathrm{span}}\{e_k : k \in H\}$. -/
theorem CombSpace.range_restrictLI_eq_topologicalClosure_span (𝒞 : Set (Set Ω))
    [IsHereditary 𝒞] [IsCover 𝒞] (H : Set Ω) :
    Set.range (CombSpace.restrictLI 𝒞 H) =
      ((Submodule.span ℝ (CombSpace.basisVec 𝒞 '' H)).topologicalClosure :
        Set (CombSpace 𝒞)) := by
  have hmap_basis (z : H) :
      CombSpace.restrictLI 𝒞 H (CombSpace.basisVec (restrictFamily 𝒞 H) z) =
        CombSpace.basisVec 𝒞 z.1 := by
    ext k
    change extendZero H (CombSpace.basisVec (restrictFamily 𝒞 H) z) k = CombSpace.basisVec 𝒞 z.1 k
    by_cases hk : k ∈ H
    · rw [extendZero_of_mem hk]
      by_cases hkz : k = z.1
      · have hzeq : (⟨k, hk⟩ : H) = z := Subtype.ext hkz
        rw [hzeq, hkz, CombSpace.basisVec_apply_same, CombSpace.basisVec_apply_same]
      · have hzne : (⟨k, hk⟩ : H) ≠ z := fun h ↦ hkz (congrArg Subtype.val h)
        rw [CombSpace.basisVec_apply_of_ne _ hzne, CombSpace.basisVec_apply_of_ne _ hkz]
    · rw [extendZero_of_notMem hk]
      have hkz : k ≠ z.1 := fun h ↦ hk (h ▸ z.2)
      rw [CombSpace.basisVec_apply_of_ne _ hkz]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨y, rfl⟩
    have hy_cl := CombSpace.dense_span_basisVec (restrictFamily 𝒞 H) y
    rw [mem_closure_iff_nhds] at hy_cl
    change CombSpace.restrictLI 𝒞 H y ∈
      ((Submodule.span ℝ (CombSpace.basisVec 𝒞 '' H)).topologicalClosure : Set (CombSpace 𝒞))
    rw [Submodule.topologicalClosure_coe, mem_closure_iff_nhds]
    intro U hU
    obtain ⟨w, hwU, hw_span⟩ := hy_cl _
      ((CombSpace.restrictLI 𝒞 H).continuous.continuousAt.preimage_mem_nhds hU)
    have hw_mem : CombSpace.restrictLI 𝒞 H w ∈
        Submodule.span ℝ (CombSpace.basisVec 𝒞 '' H) := by
      clear hwU
      induction hw_span using Submodule.span_induction with
      | mem _ hx =>
        rcases hx with ⟨z, rfl⟩
        rw [hmap_basis]
        exact Submodule.subset_span ⟨z.1, z.2, rfl⟩
      | zero => simp
      | add _ _ _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
      | smul c _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ c ih
    exact ⟨CombSpace.restrictLI 𝒞 H w, hwU, hw_mem⟩
  · have hclosed : IsClosed (Set.range (CombSpace.restrictLI 𝒞 H)) := by
      rw [← Set.image_univ]
      exact ((CombSpace.restrictLI 𝒞 H).isometry.isUniformInducing.isComplete_iff.mpr
        isComplete_univ).isClosed
    change ((Submodule.span ℝ (CombSpace.basisVec 𝒞 '' H)).topologicalClosure :
      Set (CombSpace 𝒞)) ⊆ _
    rw [Submodule.topologicalClosure_coe]
    refine closure_minimal ?_ hclosed
    change ((Submodule.span ℝ (CombSpace.basisVec 𝒞 '' H) : Submodule ℝ (CombSpace 𝒞)) :
      Set (CombSpace 𝒞)) ⊆ ((CombSpace.restrictLI 𝒞 H).toLinearMap.range : Set (CombSpace 𝒞))
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro _ ⟨k, hkH, rfl⟩
    exact LinearMap.mem_range.mpr
      ⟨CombSpace.basisVec (restrictFamily 𝒞 H) ⟨k, hkH⟩, hmap_basis ⟨k, hkH⟩⟩

/-! ### 2. Classical spaces $c_0(\Omega)$ and $\ell_1(\Omega)$ -/

/-- Isometric identification
$X_{[\Omega]^{\le 1}} \simeq_{\mathrm{isom}} C_0(\Omega, \mathbb{R})$ (`ZOO-fin.tex:165`). -/
def CombSpace.atMostOneEquivZeroAtInfty (Ω : Type*) [TopologicalSpace Ω] [DiscreteTopology Ω] :
    CombSpace (atMostSubsets Ω 1) ≃ₗᵢ[ℝ] C₀(Ω, ℝ) := by
  have hnorm (x : Ω → ℝ) :
      combENorm (atMostSubsets Ω 1) x = ⨆ k : Ω, ENNReal.ofReal |x k| := by
    refine le_antisymm ?_ (iSup_le fun k ↦ ofReal_abs_le_combENorm (atMostSubsets Ω 1) x k)
    rw [combENorm_eq_iSup_of_forall_finite (fun _ hF ↦ (mem_atMostSubsets_iff.mp hF).1)]
    refine iSup₂_le fun F hF ↦ ?_
    by_cases hFne : F.Nonempty
    · obtain ⟨k, hk⟩ := hFne
      have hcard : F.card ≤ 1 := by
        simpa [Set.ncard_coe_finset] using (mem_atMostSubsets_iff.mp hF).2
      have hFeq : F = {k} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hk, fun j hj ↦ Finset.card_le_one.mp hcard j hj k hk⟩
      rw [hFeq, Finset.sum_singleton]
      exact le_iSup (fun j : Ω ↦ ENNReal.ofReal |x j|) k
    · rw [Finset.not_nonempty_iff_eq_empty.mp hFne]
      simp
  have hc0 (x : CombSpace (atMostSubsets Ω 1)) : Tendsto (x : Ω → ℝ) cofinite (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨E, hE⟩ := isExhMem_iff_forall_pos.mp x.isExhMem (ε / 2) (half_pos hε)
    rw [hnorm] at hE
    refine Filter.mem_cofinite.mpr (E.finite_toSet.subset fun k hk ↦ ?_)
    have hk_ge : ε ≤ dist (x k) 0 := not_lt.mp hk
    by_contra hkE
    have hk' : k ∈ (E : Set Ω)ᶜ := hkE
    have hle : ENNReal.ofReal |x k| ≤ ⨆ j : Ω, ENNReal.ofReal |coordProj (E : Set Ω)ᶜ x j| := by
      simpa [hk'] using le_iSup (fun j : Ω ↦ ENNReal.ofReal |coordProj (E : Set Ω)ᶜ x j|) k
    have hreal : |x k| < ε / 2 := (ENNReal.ofReal_lt_ofReal_iff (half_pos hε)).mp (hle.trans_lt hE)
    rw [Real.dist_eq, sub_zero] at hk_ge
    linarith
  refine
    { toFun := fun x ↦ ZeroAtInftyContinuousMap.mkOfDiscrete x (hc0 x)
      invFun := fun f ↦ ⟨f, isExhMem_iff_forall_pos.mpr fun ε hε ↦ by
        have hfin : {k : Ω | ε / 2 ≤ |f k|}.Finite := by
          have hcof := (Metric.tendsto_nhds.mp f.tendsto_cofinite) (ε / 2) (half_pos hε)
          refine (Filter.mem_cofinite.mp hcof).subset fun k hk ↦ ?_
          have hge : ε / 2 ≤ |f k| := hk
          intro hlt
          have hlt' : |f k| < ε / 2 := by simpa [Real.dist_eq] using hlt
          linarith
        let E : Finset Ω := hfin.toFinset
        refine ⟨E, ?_⟩
        rw [hnorm]
        refine (iSup_le fun k ↦ ?_).trans_lt
          (ENNReal.ofReal_lt_ofReal_iff hε |>.mpr (half_lt_self hε))
        by_cases hk : k ∈ E
        · rw [coordProj_apply_of_notMem (by simpa [E] using hk)]
          simp
        · have hk' : k ∈ (E : Set Ω)ᶜ := by simpa [E] using hk
          have hlt : |f k| < ε / 2 := not_le.mp fun hge ↦ hk (hfin.mem_toFinset.mpr hge)
          rw [coordProj_apply_of_mem hk']
          exact ENNReal.ofReal_le_ofReal hlt.le⟩
      left_inv := fun x ↦ by ext k; simp
      right_inv := fun f ↦ by ext k; simp
      map_add' := fun x y ↦ by ext k; simp
      map_smul' := fun c x ↦ by ext k; simp
      norm_map' := fun x ↦ by
        let f : C₀(Ω, ℝ) := ZeroAtInftyContinuousMap.mkOfDiscrete x (hc0 x)
        change ‖f‖ = ‖x‖
        refine le_antisymm ?_ ?_
        · refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg x)).mpr fun k ↦ ?_
          simpa [f, Real.norm_eq_abs] using CombSpace.abs_apply_le_norm x k
        · rw [CombSpace.norm_le_iff (norm_nonneg f), hnorm]
          refine iSup_le fun k ↦ ENNReal.ofReal_le_ofReal ?_
          have hf := ZeroAtInftyContinuousMap.norm_coe_le_norm f k
          simpa [f, Real.norm_eq_abs] using hf }

/-- Isometric identification
$X_{[\Omega]^{<\infty}} \simeq_{\mathrm{isom}} \ell^1(\Omega, \mathbb{R})$ (`ZOO-fin.tex:165`). -/
def CombSpace.finiteSubsetsEquivLpOne (Ω : Type*) :
    CombSpace (finiteSubsets Ω) ≃ₗᵢ[ℝ] ℓ^1(Ω, ℝ) := by
  have hnorm (x : Ω → ℝ) :
      combENorm (finiteSubsets Ω) x = ∑' k : Ω, ENNReal.ofReal |x k| := by
    rw [combENorm_eq_iSup_of_forall_finite (fun _ hF ↦ mem_finiteSubsets_iff.mp hF),
      tsum_eq_iSup_sum]
    refine le_antisymm (iSup₂_le fun F _ ↦ ?_) (iSup_le fun F ↦ ?_)
    · rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)]
      exact le_iSup (fun s : Finset Ω ↦ ∑ k ∈ s, ENNReal.ofReal |x k|) F
    · rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)]
      exact le_iSup₂_of_le F (mem_finiteSubsets_iff.mpr F.finite_toSet) le_rfl
  have hmem (x : CombSpace (finiteSubsets Ω)) : Memℓp (x : Ω → ℝ) 1 := by
    rw [memℓp_gen_iff zero_lt_one]
    have hlt : ∑' k : Ω, ENNReal.ofReal |x k| < ⊤ := hnorm x ▸ x.combENorm_lt_top
    simpa [Real.rpow_one, Real.norm_eq_abs] using ENNReal.summable_toReal hlt.ne
  refine
    { toFun := fun x ↦ ⟨(x : Ω → ℝ), hmem x⟩
      invFun := fun y ↦ ⟨y, isExhMem_iff_forall_pos.mpr fun ε hε ↦ by
        classical
        have hsum : Summable (fun k : Ω ↦ |y k|) := by
          simpa [Real.rpow_one, Real.norm_eq_abs] using (memℓp_gen_iff zero_lt_one).mp y.2
        have htend := hsum.hasSum
        rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop] at htend
        obtain ⟨E, hE⟩ := htend (ε / 2) (half_pos hε)
        refine ⟨E, ?_⟩
        rw [hnorm, tsum_eq_iSup_sum]
        refine (iSup_le fun F ↦ ?_).trans_lt
          (ENNReal.ofReal_lt_ofReal_iff hε |>.mpr (half_lt_self hε))
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        let G : Finset Ω := F.filter (· ∉ E)
        have hdisj : Disjoint E G := Finset.disjoint_left.mpr fun k hkE hkG ↦
          (Finset.mem_filter.mp hkG).2 hkE
        have hFG : ∑ k ∈ F, |coordProj (E : Set Ω)ᶜ y k| = ∑ k ∈ G, |y k| := by
          refine (Finset.sum_filter_of_ne fun k _ hne ↦ ?_).symm.trans
            (Finset.sum_congr rfl fun k hk ↦ ?_)
          · by_contra hkE; exact hne (by simp [hkE])
          · have hkE : k ∉ (E : Set Ω) := (Finset.mem_filter.mp hk).2
            simp [hkE]
        rw [hFG]
        have hle_tsum : ∑ k ∈ E, |y k| + ∑ k ∈ G, |y k| ≤ ∑' k : Ω, |y k| := by
          rw [← Finset.sum_union hdisj]
          exact hsum.sum_le_tsum (E ∪ G) fun _ _ ↦ abs_nonneg _
        have hE0 := hE E le_rfl
        rw [Real.dist_eq] at hE0
        have h2 := (abs_lt.mp hE0).1
        linarith⟩
      left_inv := fun x ↦ by ext k; rfl
      right_inv := fun y ↦ by ext k; rfl
      map_add' := fun x y ↦ by ext k; rfl
      map_smul' := fun c x ↦ by ext k; rfl
      norm_map' := fun x ↦ by
        change ‖(⟨(x : Ω → ℝ), hmem x⟩ : ℓ^1(Ω, ℝ))‖ = ‖x‖
        rw [lp.norm_eq_tsum_rpow zero_lt_one, CombSpace.norm_def, hnorm]
        simp only [Real.norm_eq_abs, one_div]
        rw [ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top)]
        simp [ENNReal.toReal_ofReal (abs_nonneg _)] }

/-! ### 3. Combinatorial characterization of $X_{\mathcal{F}} \simeq c_0(\Omega)$ -/

/-- Basis-equivalence part of Section 1(a) / Section 4.A (`ZOO-fin.tex:204, 456–458`):
for $\mathcal{F} \in \mathrm{FHC}(\Omega)$, the canonical basis $(e_k)_{k \in \Omega}$ of
$X_{\mathcal{F}}$ is equivalent to the canonical basis of $C_0(\Omega, \mathbb{R})$ iff
$\sup_{F \in \mathcal{F}} |F| < \infty$. -/
theorem CombSpace.isEquivalent_zeroAtInfty_iff_bdd_ncard (ℱ : Set (Set Ω)) [hℱ : IsFHC ℱ]
    [DecidableEq Ω] [TopologicalSpace Ω] [DiscreteTopology Ω] :
    (CombSpace.basis ℱ).IsEquivalent ZeroAtInftyContinuousMap.unconditionalBasis ↔
      ∃ M : ℕ, ∀ F ∈ ℱ, F.ncard ≤ M := by
  rw [UnconditionalSchauderBasis.isEquivalent_iff_exists_norm_sum_bounds]
  refine ⟨fun ⟨c, hc, _, _, hbounds⟩ ↦ ?_, fun ⟨M, hM⟩ ↦ ?_⟩
  · refine ⟨⌈(1 / c : ℝ)⌉₊, fun F hF ↦ ?_⟩
    let E : Finset Ω := (hℱ.finite hF).toFinset
    rcases E.eq_empty_or_nonempty with hE0 | ⟨_, _⟩
    · have hF0 : F = ∅ := by
        ext k; simpa [E, hE0] using ((hℱ.finite hF).mem_toFinset (a := k)).symm
      simp [hF0]
    · have hnorm_c0 :
          ‖∑ k ∈ E, (1 : ℝ) • ZeroAtInftyContinuousMap.unconditionalBasis (𝕜 := ℝ) k‖ ≤ 1 := by
        refine (ZeroAtInftyContinuousMap.norm_le zero_le_one).mpr fun j ↦ ?_
        have hj : (∑ k ∈ E, (1 : ℝ) • ZeroAtInftyContinuousMap.unconditionalBasis (𝕜 := ℝ) k) j =
            if j ∈ E then (1 : ℝ) else 0 := by
          simp
        rw [hj]; split_ifs <;> simp
      let v : CombSpace ℱ := ∑ k ∈ E, (1 : ℝ) • CombSpace.basis ℱ k
      have hcard_le : (E.card : ℝ) ≤ ‖v‖ := by
        have hF_mem : (E : Set Ω) ∈ ℱ := by simpa [E] using hF
        have hsum_eq : ∑ j ∈ E, |v j| = (E.card : ℝ) := by
          have h1 : ∀ j ∈ E, v j = 1 := fun j hj ↦ by
            simp only [v, CombSpace.sum_apply]
            rw [Finset.sum_eq_single j]
            · simp
            · intro k _ hkj; simp [CombSpace.basisVec_apply_of_ne ℱ hkj.symm]
            · intro hj'; exact absurd hj hj'
          calc ∑ j ∈ E, |v j|
              = ∑ _j ∈ E, (1 : ℝ) := Finset.sum_congr rfl fun j hj ↦ by rw [h1 j hj]; simp
            _ = (E.card : ℝ) := by simp
        have hle_enorm : ENNReal.ofReal (E.card : ℝ) ≤ combENorm ℱ v := by
          rw [← hsum_eq, combENorm_eq_iSup_of_forall_finite (fun _ hG ↦ hℱ.finite hG)]
          exact le_iSup₂_of_le E hF_mem le_rfl
        rwa [← CombSpace.ofReal_norm ℱ v,
          ENNReal.ofReal_le_ofReal_iff (norm_nonneg v)] at hle_enorm
      have hb := (hbounds E (fun _ ↦ 1)).1
      have hcard_mul : c * (E.card : ℝ) ≤ 1 :=
        (mul_le_mul_of_nonneg_left hcard_le hc.le).trans (hb.trans hnorm_c0)
      have hcard_div : (E.card : ℝ) ≤ 1 / c := by
        rwa [le_div_iff₀' hc]
      have hncard : F.ncard = E.card := by
        have heq : (E : Set Ω) = F := (hℱ.finite hF).coe_toFinset
        rw [← heq, Set.ncard_coe_finset]
      rw [hncard, ← Nat.ceil_natCast (R := ℝ) E.card]
      exact Nat.ceil_mono hcard_div
  · refine ⟨((M : ℝ) + 1)⁻¹, by positivity, 1, zero_lt_one, fun E a ↦ ⟨?_, ?_⟩⟩
    · let u : C₀(Ω, ℝ) := ∑ i ∈ E, a i • ZeroAtInftyContinuousMap.unconditionalBasis (𝕜 := ℝ) i
      let w : CombSpace ℱ := ∑ i ∈ E, a i • CombSpace.basis ℱ i
      change ((M : ℝ) + 1)⁻¹ * ‖w‖ ≤ ‖u‖
      have hMpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
      rw [inv_mul_le_iff₀ hMpos, CombSpace.norm_le_iff (by positivity),
        combENorm_eq_iSup_of_forall_finite (fun _ hG ↦ hℱ.finite hG)]
      refine iSup₂_le fun F hF ↦ ENNReal.ofReal_le_ofReal ?_
      have hval (j : Ω) : w j = u j := by
        simp only [w, u, CombSpace.sum_apply]
        have hrhs : (∑ i ∈ E, a i • ZeroAtInftyContinuousMap.unconditionalBasis (𝕜 := ℝ) i) j =
            if j ∈ E then a j else 0 := by
          simp [ZeroAtInftyContinuousMap.smul_single_one]
        rw [hrhs]
        by_cases hj : j ∈ E
        · simp only [hj, ↓reduceIte]
          rw [Finset.sum_eq_single j]
          · simp
          · intro i _ hij; simp [CombSpace.basisVec_apply_of_ne ℱ hij.symm]
          · intro hj'; exact absurd hj hj'
        · simp only [hj, ↓reduceIte]
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hji : j ≠ i := fun h ↦ hj (h ▸ hi)
          simp [CombSpace.basisVec_apply_of_ne ℱ hji]
      have hFcard : F.card ≤ M := by simpa [Set.ncard_coe_finset] using hM F hF
      calc ∑ j ∈ F, |w j|
          ≤ ∑ _j ∈ F, ‖u‖ := Finset.sum_le_sum fun j _ ↦ by
            rw [hval j]
            simpa [Real.norm_eq_abs] using ZeroAtInftyContinuousMap.norm_coe_le_norm u j
        _ = (F.card : ℝ) * ‖u‖ := by simp
        _ ≤ ((M : ℝ) + 1) * ‖u‖ := by
            gcongr; exact_mod_cast hFcard.trans (Nat.le_succ M)
    · let u : C₀(Ω, ℝ) := ∑ i ∈ E, a i • ZeroAtInftyContinuousMap.unconditionalBasis (𝕜 := ℝ) i
      let w : CombSpace ℱ := ∑ i ∈ E, a i • CombSpace.basis ℱ i
      change ‖u‖ ≤ 1 * ‖w‖
      rw [one_mul]
      refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg w)).mpr fun j ↦ ?_
      have hrhs : u j = w j := by
        simp only [u, w, CombSpace.sum_apply]
        have h1 : (∑ i ∈ E, a i • ZeroAtInftyContinuousMap.unconditionalBasis (𝕜 := ℝ) i) j =
            if j ∈ E then a j else 0 := by
          simp [ZeroAtInftyContinuousMap.smul_single_one]
        rw [h1]
        by_cases hj : j ∈ E
        · simp only [hj, ↓reduceIte]
          rw [Finset.sum_eq_single j]
          · simp
          · intro i _ hij; simp [CombSpace.basisVec_apply_of_ne ℱ hij.symm]
          · intro hj'; exact absurd hj hj'
        · simp only [hj, ↓reduceIte]
          refine (Finset.sum_eq_zero fun i hi ↦ ?_).symm
          have hji : j ≠ i := fun h ↦ hj (h ▸ hi)
          simp [CombSpace.basisVec_apply_of_ne ℱ hji]
      rw [Real.norm_eq_abs, hrhs]
      exact CombSpace.abs_apply_le_norm w j

/-- Full Banach-space characterization of $X_{\mathcal{F}} \simeq c_0(\Omega)$
(`ZOO-fin.tex:204, 456–458`): via uniqueness of normalized unconditional bases in $c_0$,
$X_{\mathcal{F}}$ is isomorphic to $C_0(\Omega, \mathbb{R})$ iff
$\sup_{F \in \mathcal{F}} |F| < \infty$. -/
theorem CombSpace.nonempty_continuousLinearEquiv_zeroAtInfty_iff (ℱ : Set (Set Ω)) [IsFHC ℱ]
    [TopologicalSpace Ω] [DiscreteTopology Ω] :
    Nonempty (CombSpace ℱ ≃L[ℝ] C₀(Ω, ℝ)) ↔ ∃ M : ℕ, ∀ F ∈ ℱ, F.ncard ≤ M := by
  classical
  rw [← CombSpace.isEquivalent_zeroAtInfty_iff_bdd_ncard ℱ]
  refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ ⟨h.equiv⟩⟩
  have heq₁ : (CombSpace.basis ℱ).IsEquivalent
      ((ZeroAtInftyContinuousMap.unconditionalBasis (ι := Ω) (𝕜 := ℝ)).map e.symm) :=
    ZeroAtInftyContinuousMap.isEquivalent_of_continuousLinearEquiv e.symm
      (CombSpace.isNormalized_basis ℱ).isSeminormalized
      (ZeroAtInftyContinuousMap.isNormalized_unconditionalBasis.isSeminormalized.map e.symm)
  exact heq₁.trans (GeneralSchauderBasis.isEquivalent_map_left _ e.symm)

end Papers.arxiv_2404_01733
