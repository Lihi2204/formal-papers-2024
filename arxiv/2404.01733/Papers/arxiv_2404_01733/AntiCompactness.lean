module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Borodulin-Nadzieja, Barnabás Farkas,
   Sebastian Jachimek, Anna Pelczar-Barwacz, "The zoo of combinatorial Banach spaces",
   arXiv:2404.01733, https://arxiv.org/abs/2404.01733, DOI:
   https://doi.org/10.4064/sm240407-14-1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.Perfect
public import Papers.arxiv_2404_01733.Structural
import Mathlib.Data.Nat.Nth

/-!
# Nowhere Compactness, Everywhere Perfectness, and the Ellentuck Topology

This module formalizes Section 3.C (`\subsection{Nowhere compactness and everywhere perfectness}`,
`ZOO-fin.tex:397–450`) of *The zoo of combinatorial Banach spaces* (`arXiv:2404.01733`), together
with canonical restriction and reindexing linear isometries on $X_{\mathcal{F}}$, under standard
Lean axioms:

1. **Restriction and reindexing linear isometries (`CombSpace.restrictIsometry`,
   `CombSpace.restrictSurjCLM`, `CombSpace.reindexLinearIsometryEquiv`)**:
   - Norm-$1$ complemented linear isometric embedding
     $X_{\mathcal{F} \upharpoonright H} \hookrightarrow X_{\mathcal{F}}$ for $H \subseteq \Omega$,
     and linear isometric equivalence along any bijection $e : \Omega_1 \simeq \Omega_2$.
2. **Nowhere compactness (`ZOO-fin.tex:402–406`)**:
   - `IsNowhereCompact`, combinatorial characterization `isNowhereCompact_iff` (`nw cpt`),
     diagram implications `HasUniformSchur.isNowhereCompact` and `HasNoC0Property.isNowhereCompact`,
     and the column family $\mathcal{F}_{\mathrm{col}}$ (`columnFamily`).
3. **Fact 3.4, everywhere perfectness, and $\mathcal{F}_{\mathrm{oe}}$ (`ZOO-fin.tex:409–429`)**:
   - Fact 3.4 (`\label{perfect}`, `tfae_perfect`), `IsEverywherePerfect`, `isEverywherePerfect_iff`
     (`ew pft`), `IsEverywherePerfect.isNowhereCompact`, and the odd/even examples
     $\mathcal{F}_{\mathrm{oe}}$ (`oddEvenFamily`) and $\mathcal{F}_{\mathrm{oe}} \cup \{\{1, 2\}\}$
     (`oddEvenPairFamily`), including the counterexample and sharp repairs for `ZOO-fin.tex:428`.
4. **Remark 3.5 — Ellentuck topology (`ZOO-fin.tex:430–440`)**:
   - Product basic opens `cantorBasicOpen`, Ellentuck basic sets `ellentuckBasic`,
     dichotomy `cantorClosure_inter_infiniteSubsets_empty_or_ellentuckPerfect`,
     basic-open characterization `isCantorPerfect_iff_forall_cantorBasicOpen`, and Ellentuck
     characterization `isEverywherePerfect_iff_ellentuck`.

## Main declarations

- `Papers.arxiv_2404_01733.CombSpace.restrictIsometry`,
  `Papers.arxiv_2404_01733.CombSpace.restrictSurjCLM`,
  `Papers.arxiv_2404_01733.reindexFamily`,
  `Papers.arxiv_2404_01733.CombSpace.reindexLinearIsometryEquiv`
- `Papers.arxiv_2404_01733.IsNowhereCompact`, `Papers.arxiv_2404_01733.isNowhereCompact_iff`,
  `Papers.arxiv_2404_01733.HasUniformSchur.isNowhereCompact`,
  `Papers.arxiv_2404_01733.HasNoC0Property.isNowhereCompact`,
  `Papers.arxiv_2404_01733.columnFamily`
- `Papers.arxiv_2404_01733.IsPerfectInFiniteSubsets`,
  `Papers.arxiv_2404_01733.IsCantorPerfect`, `Papers.arxiv_2404_01733.tfae_perfect`,
  `Papers.arxiv_2404_01733.IsEverywherePerfect`,
  `Papers.arxiv_2404_01733.isEverywherePerfect_iff`,
  `Papers.arxiv_2404_01733.oddEvenFamily`, `Papers.arxiv_2404_01733.oddEvenPairFamily`,
  `Papers.arxiv_2404_01733.not_isEverywherePerfect_oddEvenFamily`
- `Papers.arxiv_2404_01733.cantorBasicOpen`, `Papers.arxiv_2404_01733.ellentuckBasic`,
  `Papers.arxiv_2404_01733.isEverywherePerfect_iff_ellentuck`

## Source correspondence

- `ZOO-fin.tex`, lines 397–450 (`arXiv:2404.01733`).

## Source notes

- **Section 3.C (`ZOO-fin.tex:428`)**: The prose states that $\mathcal{F}_{\mathrm{oe}} \cup
  \{\{1, 2\}\}$ is "equivalent to the everywhere perfect family $\mathcal{F}_{\mathrm{oe}}$". While
  $\mathcal{F}_{\mathrm{oe}}$ is perfect in $[\mathbb{N}]^{<\infty}$
  (`isPerfectInFiniteSubsets_oddEvenFamily`), nowhere compact (`isNowhereCompact_oddEvenFamily`),
  and $2$-equivalent to $\mathcal{F}_{\mathrm{oe}} \cup \{\{1, 2\}\}$
  (`combENorm_oddEvenPairFamily_le_two_mul`), $\mathcal{F}_{\mathrm{oe}}$ itself is **not**
  everywhere perfect (`not_isEverywherePerfect_oddEvenFamily`): on the infinite set
  $H = \{1\} \cup \{2k : k \in \mathbb{N}\}$, $\{1\}$ in $\mathcal{F}_{\mathrm{oe}} \upharpoonright
  H$ has no infinite extension in $\overline{\mathcal{F}_{\mathrm{oe}}} \cap \mathcal{P}(H)$. Both
  sharp repairs are formalized: dropping "everywhere" (`isPerfectInFiniteSubsets_oddEvenFamily`) and
  equivalence to the everywhere perfect family $[\mathbb{N}]^{<\infty}$
  (`isEverywherePerfect_finiteSubsets`, `combENorm_finiteSubsets_le_two_mul_oddEvenFamily`). See
  `Papers/arxiv_2404_01733/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2404_01733

open Filter Function Set Topology
open scoped BigOperators ENNReal NNReal lp ZeroAtInfty

/-! ### 1. Restriction and reindexing linear isometries on $X_{\mathcal{F}}$ -/

section RestrictionAndReindex

/-- Zero-extension of a function $y : H \to \mathbb{R}$ to $\Omega \to \mathbb{R}$. -/
def extendSubtypeZero {Ω : Type*} (H : Set Ω) (y : H → ℝ) : Ω → ℝ :=
  Function.extend (Subtype.val : H → Ω) y (fun _ ↦ 0)

@[simp]
theorem extendSubtypeZero_coe {Ω : Type*} (H : Set Ω) (y : H → ℝ) (z : H) :
    extendSubtypeZero H y z.1 = y z :=
  Subtype.val_injective.extend_apply y (fun _ ↦ 0) z

theorem extendSubtypeZero_of_notMem {Ω : Type*} {H : Set Ω} (y : H → ℝ) {k : Ω} (hk : k ∉ H) :
    extendSubtypeZero H y k = 0 :=
  Function.extend_apply' y (fun _ ↦ 0) k fun ⟨z, hz⟩ ↦ hk (hz ▸ z.2)

theorem combENorm_extendSubtypeZero {Ω : Type*} (ℱ : Set (Set Ω)) [IsFHC ℱ] (H : Set Ω)
    (y : H → ℝ) :
    combENorm ℱ (extendSubtypeZero H y) = combENorm (restrictFamily ℱ H) y := by
  classical
  rw [combENorm_eq_iSup_of_forall_finite (fun _ hF ↦ IsFHC.finite hF),
    combENorm_eq_iSup_of_forall_finite (fun _ hE ↦ IsFHC.finite hE)]
  refine le_antisymm (iSup₂_le fun F hF ↦ ?_) (iSup₂_le fun E hE ↦ ?_)
  · let E : Finset H := F.subtype (· ∈ H)
    have hE_mem : (E : Set H) ∈ restrictFamily ℱ H := by
      rw [mem_restrictFamily_iff]
      refine IsHereditary.subset_mem ?_ hF
      rintro k ⟨z, hzE, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_subtype.mp hzE)
    refine le_iSup₂_of_le E hE_mem (ENNReal.ofReal_le_ofReal ?_)
    have heq : ∑ k ∈ F, |extendSubtypeZero H y k| = ∑ z ∈ E, |y z| := by
      rw [← Finset.sum_filter_add_sum_filter_not F (· ∈ H)]
      have h0 : ∑ k ∈ F.filter (fun k ↦ k ∉ H), |extendSubtypeZero H y k| = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          rw [extendSubtypeZero_of_notMem y (Finset.mem_filter.mp hk).2, abs_zero]
      rw [h0, add_zero]
      exact Finset.sum_bij (fun k hk ↦ (⟨k, (Finset.mem_filter.mp hk).2⟩ : H))
        (fun _ hk ↦ Finset.mem_subtype.mpr (Finset.mem_filter.mp hk).1)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun z hz ↦ ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hz, z.2⟩, Subtype.ext rfl⟩)
        (fun k hk ↦ by rw [extendSubtypeZero_coe H y ⟨k, (Finset.mem_filter.mp hk).2⟩])
    exact heq.le
  · let F : Finset Ω := E.map ⟨Subtype.val, Subtype.val_injective⟩
    have hF_mem : (F : Set Ω) ∈ ℱ := by
      have hcoe : (F : Set Ω) = Subtype.val '' (E : Set H) := by ext k; simp [F]
      rw [hcoe]; exact mem_restrictFamily_iff.mp hE
    refine le_iSup₂_of_le F hF_mem (ENNReal.ofReal_le_ofReal ?_)
    have heq : ∑ z ∈ E, |y z| = ∑ k ∈ F, |extendSubtypeZero H y k| := by simp [F]
    exact heq.le

theorem isExhMem_extendSubtypeZero {Ω : Type*} {ℱ : Set (Set Ω)} [IsFHC ℱ] {H : Set Ω}
    {y : H → ℝ} (hy : IsExhMem (restrictFamily ℱ H) y) :
    IsExhMem ℱ (extendSubtypeZero H y) := by
  rw [isExhMem_iff_forall_pos] at hy ⊢
  intro ε hε
  obtain ⟨E₀, hE₀⟩ := hy ε hε
  let E : Finset Ω := E₀.map ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨E, ?_⟩
  have hpt : coordProj (E : Set Ω)ᶜ (extendSubtypeZero H y) =
      extendSubtypeZero H (coordProj (E₀ : Set H)ᶜ y) := by
    ext k
    by_cases hkH : k ∈ H
    · let z : H := ⟨k, hkH⟩
      change coordProj (E : Set Ω)ᶜ (extendSubtypeZero H y) z.1 =
        extendSubtypeZero H (coordProj (E₀ : Set H)ᶜ y) z.1
      rw [extendSubtypeZero_coe]
      have hzE : z.1 ∈ (E : Set Ω) ↔ z ∈ (E₀ : Set H) := by simp [E]
      by_cases hz : z ∈ (E₀ : Set H)
      · have hz1 : z.1 ∈ (E : Set Ω) := hzE.mpr hz
        simp [coordProj_apply_of_notMem, hz, hz1]
      · have hz1 : z.1 ∉ (E : Set Ω) := hzE.not.mpr hz
        rw [coordProj_apply_of_mem hz1, coordProj_apply_of_mem hz, extendSubtypeZero_coe]
    · rw [extendSubtypeZero_of_notMem _ hkH]
      by_cases hkE : k ∈ (E : Set Ω)
      · simp [hkE]
      · rw [coordProj_apply_of_mem hkE, extendSubtypeZero_of_notMem _ hkH]
  rw [hpt, combENorm_extendSubtypeZero]
  exact hE₀

/-- Canonical linear isometric embedding $X_{\mathcal{F} \upharpoonright H} \hookrightarrow
X_{\mathcal{F}}$ via zero-extension outside $H$. -/
def CombSpace.restrictIsometry {Ω : Type*} (ℱ : Set (Set Ω)) [IsFHC ℱ] (H : Set Ω) :
    CombSpace (restrictFamily ℱ H) →ₗᵢ[ℝ] CombSpace ℱ where
  toFun y := ⟨extendSubtypeZero H y, isExhMem_extendSubtypeZero y.exh_mem'⟩
  map_add' y₁ y₂ := by
    ext k
    change extendSubtypeZero H (y₁ + y₂) k = extendSubtypeZero H y₁ k + extendSubtypeZero H y₂ k
    by_cases hk : k ∈ H
    · exact extendSubtypeZero_coe H (y₁ + y₂) ⟨k, hk⟩ |>.trans
        (by simp [extendSubtypeZero_coe H _ ⟨k, hk⟩])
    · simp [extendSubtypeZero_of_notMem _ hk]
  map_smul' c y := by
    ext k
    change extendSubtypeZero H (c • y) k = c * extendSubtypeZero H y k
    by_cases hk : k ∈ H
    · exact extendSubtypeZero_coe H (c • y) ⟨k, hk⟩ |>.trans
        (by simp [extendSubtypeZero_coe H y ⟨k, hk⟩])
    · simp [extendSubtypeZero_of_notMem _ hk]
  norm_map' y := by
    rw [CombSpace.norm_def, CombSpace.norm_def]
    change (combENorm ℱ (extendSubtypeZero H y)).toReal = (combENorm (restrictFamily ℱ H) y).toReal
    rw [combENorm_extendSubtypeZero]

@[simp]
theorem CombSpace.restrictIsometry_apply_coe {Ω : Type*} (ℱ : Set (Set Ω)) [IsFHC ℱ] (H : Set Ω)
    (y : CombSpace (restrictFamily ℱ H)) (z : H) :
    CombSpace.restrictIsometry ℱ H y z.1 = y z :=
  extendSubtypeZero_coe H y z

theorem CombSpace.restrictIsometry_apply_of_notMem {Ω : Type*} (ℱ : Set (Set Ω)) [IsFHC ℱ]
    (H : Set Ω) (y : CombSpace (restrictFamily ℱ H)) {k : Ω} (hk : k ∉ H) :
    CombSpace.restrictIsometry ℱ H y k = 0 :=
  extendSubtypeZero_of_notMem y hk

/-- Canonical norm-$1$ restriction operator $X_{\mathcal{F}} \toL[\mathbb{R}]
X_{\mathcal{F} \upharpoonright H}$ sending $x \mapsto (x(k))_{k \in H}$. -/
def CombSpace.restrictSurjCLM {Ω : Type*} (ℱ : Set (Set Ω)) [IsFHC ℱ] (H : Set Ω) :
    CombSpace ℱ →L[ℝ] CombSpace (restrictFamily ℱ H) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun z : H ↦ x z.1, by
        classical
        rw [isExhMem_iff_forall_pos]
        intro ε hε
        obtain ⟨E, hE⟩ := isExhMem_iff_forall_pos.mp x.exh_mem' ε hε
        let E_H : Finset H := E.subtype (· ∈ H)
        refine ⟨E_H, ?_⟩
        rw [← combENorm_extendSubtypeZero ℱ H]
        refine (combENorm_mono_pointwise ℱ fun k ↦ ?_).trans_lt hE
        by_cases hkH : k ∈ H
        · let z : H := ⟨k, hkH⟩
          change |extendSubtypeZero H (coordProj (E_H : Set H)ᶜ fun w : H ↦ x w.1) z.1| ≤
            |coordProj (E : Set Ω)ᶜ x z.1|
          rw [extendSubtypeZero_coe]
          by_cases hkE : k ∈ (E : Set Ω)
          · have hzE : z ∈ (E_H : Set H) :=
              Finset.mem_coe.mpr (Finset.mem_subtype.mpr (Finset.mem_coe.mp hkE))
            have hzE' : z ∉ (E_H : Set H)ᶜ := not_not_intro hzE
            have hkE' : z.1 ∉ (E : Set Ω)ᶜ := not_not_intro hkE
            rw [coordProj_apply_of_notMem hzE', coordProj_apply_of_notMem hkE']
          · have hzE : z ∉ (E_H : Set H) := fun h ↦
              hkE (Finset.mem_coe.mpr (Finset.mem_subtype.mp (Finset.mem_coe.mp h)))
            rw [coordProj_apply_of_mem hzE, coordProj_apply_of_mem hkE]
        · rw [extendSubtypeZero_of_notMem _ hkH, abs_zero]
          exact abs_nonneg _⟩
      map_add' := fun _ _ ↦ by ext z; rfl
      map_smul' := fun _ _ ↦ by ext z; rfl }
    1
    fun x ↦ by
      rw [one_mul, CombSpace.norm_def, CombSpace.norm_def]
      change (combENorm (restrictFamily ℱ H) (fun z : H ↦ x z.1)).toReal ≤ (combENorm ℱ x).toReal
      refine ENNReal.toReal_mono x.combENorm_ne_top ?_
      rw [← combENorm_extendSubtypeZero ℱ H]
      refine combENorm_mono_pointwise ℱ fun k ↦ ?_
      by_cases hkH : k ∈ H
      · rw [extendSubtypeZero_coe H (fun z : H ↦ x z.1) ⟨k, hkH⟩]
      · rw [extendSubtypeZero_of_notMem _ hkH, abs_zero]; exact abs_nonneg _

@[simp]
theorem CombSpace.restrictSurjCLM_apply {Ω : Type*} (ℱ : Set (Set Ω)) [IsFHC ℱ] (H : Set Ω)
    (x : CombSpace ℱ) (z : H) :
    CombSpace.restrictSurjCLM ℱ H x z = x z.1 := by rfl

@[simp]
theorem CombSpace.restrictSurjCLM_restrictIsometry {Ω : Type*} (ℱ : Set (Set Ω)) [IsFHC ℱ]
    (H : Set Ω) (y : CombSpace (restrictFamily ℱ H)) :
    CombSpace.restrictSurjCLM ℱ H (CombSpace.restrictIsometry ℱ H y) = y := by
  ext z; simp

theorem CombSpace.restrictIsometry_restrictSurjCLM {Ω : Type*} (ℱ : Set (Set Ω)) [IsFHC ℱ]
    (H : Set Ω) (x : CombSpace ℱ) :
    CombSpace.restrictIsometry ℱ H (CombSpace.restrictSurjCLM ℱ H x) =
      CombSpace.projCLM ℱ H x := by
  ext k
  rw [CombSpace.coe_projCLM]
  by_cases hk : k ∈ H
  · rw [coordProj_apply_of_mem hk]
    exact CombSpace.restrictIsometry_apply_coe ℱ H (CombSpace.restrictSurjCLM ℱ H x) ⟨k, hk⟩
  · rw [coordProj_apply_of_notMem hk, CombSpace.restrictIsometry_apply_of_notMem ℱ H _ hk]

theorem CombSpace.norm_restrictSurjCLM_le_one {Ω : Type*} (ℱ : Set (Set Ω)) [IsFHC ℱ]
    (H : Set Ω) : ‖CombSpace.restrictSurjCLM ℱ H‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Pullback of a family $\mathcal{F} \subseteq \mathcal{P}(\Omega_2)$ along a bijection
$e : \Omega_1 \simeq \Omega_2$. -/
def reindexFamily {Ω₁ Ω₂ : Type*} (e : Ω₁ ≃ Ω₂) (ℱ : Set (Set Ω₂)) : Set (Set Ω₁) :=
  {E : Set Ω₁ | (e '' E) ∈ ℱ}

theorem reindexFamily_def {Ω₁ Ω₂ : Type*} (e : Ω₁ ≃ Ω₂) (ℱ : Set (Set Ω₂)) :
    reindexFamily e ℱ = {E : Set Ω₁ | (e '' E) ∈ ℱ} := by rfl

@[simp]
theorem mem_reindexFamily_iff {Ω₁ Ω₂ : Type*} {e : Ω₁ ≃ Ω₂} {ℱ : Set (Set Ω₂)} {E : Set Ω₁} :
    E ∈ reindexFamily e ℱ ↔ (e '' E) ∈ ℱ := by rfl

instance instIsHereditaryReindexFamily {Ω₁ Ω₂ : Type*} (e : Ω₁ ≃ Ω₂) (ℱ : Set (Set Ω₂))
    [IsHereditary ℱ] : IsHereditary (reindexFamily e ℱ) where
  subset_mem _ _ hsub hE := mem_reindexFamily_iff.mpr
    (IsHereditary.subset_mem (image_mono hsub) (mem_reindexFamily_iff.mp hE))

instance instIsCoverReindexFamily {Ω₁ Ω₂ : Type*} (e : Ω₁ ≃ Ω₂) (ℱ : Set (Set Ω₂))
    [IsCover ℱ] : IsCover (reindexFamily e ℱ) where
  covers k := by
    obtain ⟨C, hC, hkC⟩ := IsCover.covers (𝒞 := ℱ) (e k)
    refine ⟨e.symm '' C, mem_reindexFamily_iff.mpr ?_, ⟨e k, hkC, e.symm_apply_apply k⟩⟩
    have himg : e '' (e.symm '' C) = C := by ext y; simp
    rwa [himg]

instance instIsFHCReindexFamily {Ω₁ Ω₂ : Type*} (e : Ω₁ ≃ Ω₂) (ℱ : Set (Set Ω₂)) [IsFHC ℱ] :
    IsFHC (reindexFamily e ℱ) where
  empty_mem := mem_reindexFamily_iff.mpr (by simpa using IsFHC.empty_mem (ℱ := ℱ))
  finite _ hE := (IsFHC.finite (mem_reindexFamily_iff.mp hE)).of_finite_image e.injective.injOn

theorem isCantorCompact_reindexFamily_iff {Ω₁ Ω₂ : Type*} (e : Ω₁ ≃ Ω₂) (ℱ : Set (Set Ω₂))
    [IsFHC ℱ] : IsCantorCompact (reindexFamily e ℱ) ↔ IsCantorCompact ℱ := by
  rw [isCantorCompact_iff_not_exists_strictMono, isCantorCompact_iff_not_exists_strictMono]
  refine not_congr ⟨fun ⟨C, hmono, hmem⟩ ↦ ?_, fun ⟨D, hmono, hmem⟩ ↦ ?_⟩
  · refine ⟨fun n ↦ e '' C n, fun a b hab ↦ ?_, fun n ↦ mem_reindexFamily_iff.mp (hmem n)⟩
    have hlt := hmono hab
    refine ssubset_iff_subset_ne.mpr ⟨image_mono hlt.subset, fun heq ↦ hlt.ne ?_⟩
    exact (e.image_eq_iff_eq _ _).mp heq
  · refine ⟨fun n ↦ e.symm '' D n, fun a b hab ↦ ?_, fun n ↦ ?_⟩
    · have hlt := hmono hab
      refine ssubset_iff_subset_ne.mpr ⟨image_mono hlt.subset, fun heq ↦ hlt.ne ?_⟩
      exact (e.symm.image_eq_iff_eq _ _).mp heq
    · rw [mem_reindexFamily_iff]
      have himg : e '' (e.symm '' D n) = D n := by ext y; simp
      rw [himg]; exact hmem n

theorem combENorm_comp_equiv {Ω₁ Ω₂ : Type*} (e : Ω₁ ≃ Ω₂) (ℱ : Set (Set Ω₂)) [IsFHC ℱ]
    (x : Ω₂ → ℝ) : combENorm (reindexFamily e ℱ) (x ∘ e) = combENorm ℱ x := by
  classical
  rw [combENorm_eq_iSup_of_forall_finite (fun _ hE ↦ IsFHC.finite hE),
    combENorm_eq_iSup_of_forall_finite (fun _ hF ↦ IsFHC.finite hF)]
  refine le_antisymm (iSup₂_le fun E hE ↦ ?_) (iSup₂_le fun F hF ↦ ?_)
  · let F : Finset Ω₂ := E.map e.toEmbedding
    have hF_mem : (F : Set Ω₂) ∈ ℱ := by
      have hcoe : (F : Set Ω₂) = e '' (E : Set Ω₁) := by ext y; simp [F]
      rw [hcoe]; exact mem_reindexFamily_iff.mp hE
    refine le_iSup₂_of_le F hF_mem (ENNReal.ofReal_le_ofReal ?_)
    simp [F]
  · let E : Finset Ω₁ := F.map e.symm.toEmbedding
    have hE_mem : (E : Set Ω₁) ∈ reindexFamily e ℱ := by
      rw [mem_reindexFamily_iff]
      have hcoe : e '' (E : Set Ω₁) = (F : Set Ω₂) := by ext y; simp [E]
      rw [hcoe]; exact hF
    refine le_iSup₂_of_le E hE_mem (ENNReal.ofReal_le_ofReal ?_)
    simp [E]

/-- Canonical linear isometric equivalence $X_{e^{-1}(\mathcal{F})} \simeq_{\mathrm{isom}}
X_{\mathcal{F}}$ induced by a bijection $e : \Omega_1 \simeq \Omega_2$. -/
def CombSpace.reindexLinearIsometryEquiv {Ω₁ Ω₂ : Type*} (e : Ω₁ ≃ Ω₂) (ℱ : Set (Set Ω₂))
    [IsFHC ℱ] : CombSpace (reindexFamily e ℱ) ≃ₗᵢ[ℝ] CombSpace ℱ where
  toFun y := ⟨y ∘ e.symm, by
    rw [isExhMem_iff_forall_pos]
    intro ε hε
    obtain ⟨E, hE⟩ := isExhMem_iff_forall_pos.mp y.exh_mem' ε hε
    refine ⟨E.map e.toEmbedding, ?_⟩
    rw [← combENorm_comp_equiv e ℱ]
    refine (combENorm_mono_pointwise _ fun k ↦ ?_).trans_lt hE
    by_cases hk : k ∈ (E : Set Ω₁) <;> simp [hk]⟩
  invFun x := ⟨x ∘ e, by
    rw [isExhMem_iff_forall_pos]
    intro ε hε
    obtain ⟨F, hF⟩ := isExhMem_iff_forall_pos.mp x.exh_mem' ε hε
    refine ⟨F.map e.symm.toEmbedding, ?_⟩
    have hpt : coordProj ((F.map e.symm.toEmbedding : Finset Ω₁) : Set Ω₁)ᶜ (x ∘ e) =
        (coordProj (F : Set Ω₂)ᶜ x) ∘ e := by
      ext k; by_cases hk : e k ∈ (F : Set Ω₂) <;> simp [hk]
    rw [hpt, combENorm_comp_equiv]
    exact hF⟩
  left_inv y := by ext k; simp
  right_inv x := by ext k; simp
  map_add' _ _ := by ext k; rfl
  map_smul' _ _ := by ext k; rfl
  norm_map' y := by
    rw [CombSpace.norm_def, CombSpace.norm_def]
    change (combENorm ℱ (y ∘ e.symm)).toReal = (combENorm (reindexFamily e ℱ) y).toReal
    have heq : (y ∘ e.symm) ∘ e = y := by ext k; simp
    rw [← combENorm_comp_equiv e ℱ (y ∘ e.symm), heq]

end RestrictionAndReindex

/-! ### 2. Section 3.C: Nowhere compactness and $\mathcal{F}_{\mathrm{col}}$ -/

section NowhereCompact

/-- Topological closure commutes with subtype restriction for $\mathcal{F} \in
\mathrm{FHC}(\Omega)$: $\overline{\mathcal{F} \upharpoonright H} = \overline{\mathcal{F}}
\upharpoonright H$ (`ZOO-fin.tex:422`). -/
theorem cantorClosure_restrictFamily_eq {Ω : Type*} (ℱ : Set (Set Ω)) [IsFHC ℱ] (H : Set Ω) :
    cantorClosure (restrictFamily ℱ H) = restrictFamily (cantorClosure ℱ) H := by
  ext E
  rw [mem_cantorClosure_iff_forall_finite_subset, mem_restrictFamily_iff,
    mem_cantorClosure_iff_forall_finite_subset]
  refine ⟨fun h F hFsub hFfin ↦ ?_, fun h G hGE hGfin ↦ ?_⟩
  · let G : Set H := Subtype.val ⁻¹' F
    have hGE : G ⊆ E := fun z hz ↦ by
      rcases hFsub hz with ⟨w, hwE, hwz⟩
      rwa [← Subtype.val_injective hwz]
    have hGfin : G.Finite := hFfin.preimage Subtype.val_injective.injOn
    have himg : Subtype.val '' G = F := by
      ext k
      refine ⟨fun ⟨z, hz, hzk⟩ ↦ hzk ▸ hz, fun hkF ↦ ?_⟩
      rcases hFsub hkF with ⟨z, _, hzk⟩
      exact ⟨z, show z.1 ∈ F from hzk.symm ▸ hkF, hzk⟩
    have hmem := mem_restrictFamily_iff.mp (h G hGE hGfin)
    rwa [himg] at hmem
  · rw [mem_restrictFamily_iff]
    exact h (Subtype.val '' G) (image_mono hGE) (hGfin.image Subtype.val)

/-- A family $\mathcal{F} \subseteq \mathcal{P}(\Omega)$ is **nowhere compact** if
$\mathcal{F} \upharpoonright H$ is not compact in $\mathcal{P}(H)$ for any infinite
$H \subseteq \Omega$ (`ZOO-fin.tex:402`). -/
def IsNowhereCompact {Ω : Type*} (ℱ : Set (Set Ω)) : Prop :=
  ∀ H : Set Ω, H.Infinite → ¬ IsCantorCompact (restrictFamily ℱ H)

theorem isNowhereCompact_def {Ω : Type*} (ℱ : Set (Set Ω)) :
    IsNowhereCompact ℱ = (∀ H : Set Ω, H.Infinite → ¬ IsCantorCompact (restrictFamily ℱ H)) := by
  rfl

/-- **Combinatorial characterization $(\mathrm{nw\ cpt})$ (`ZOO-fin.tex:403`)**: $\mathcal{F} \in
\mathrm{FHC}(\Omega)$ is nowhere compact iff every infinite $H \subseteq \Omega$ contains an
infinite subset $A \subseteq H$ with $[A]^{<\infty} \subseteq \mathcal{F}$. -/
theorem isNowhereCompact_iff {Ω : Type*} (ℱ : Set (Set Ω)) [IsFHC ℱ] :
    IsNowhereCompact ℱ ↔
      ∀ H ∈ infiniteSubsets Ω, ∃ A : Set Ω, A ⊆ H ∧ A.Infinite ∧
        ∀ F : Set Ω, F ⊆ A → F.Finite → F ∈ ℱ := by
  rw [isNowhereCompact_def]
  refine forall_congr' fun H ↦ ?_
  rw [← mem_infiniteSubsets_iff]
  refine imp_congr_right fun _ ↦ ?_
  rw [isCantorCompact_iff_cantorClosure_subset_finiteSubsets, cantorClosure_restrictFamily_eq]
  refine ⟨fun hnot ↦ ?_, fun ⟨A, hAH, hAinf, hAsub⟩ hsub ↦ ?_⟩
  · rw [Set.not_subset] at hnot
    obtain ⟨E, hEcl, hEnot_fin⟩ := hnot
    have hE_inf : E.Infinite := fun hfin ↦ hEnot_fin (mem_finiteSubsets_iff.mpr hfin)
    refine ⟨Subtype.val '' E, Subtype.coe_image_subset H E,
      hE_inf.image Subtype.val_injective.injOn, fun F hFA hFfin ↦ ?_⟩
    exact (mem_cantorClosure_iff_forall_finite_subset.mp (mem_restrictFamily_iff.mp hEcl)) F hFA
      hFfin
  · let E : Set H := Subtype.val ⁻¹' A
    have himg : Subtype.val '' E = A := Subset.antisymm
      (fun _ ⟨z, hz, hzk⟩ ↦ hzk ▸ hz) (fun k hk ↦ ⟨⟨k, hAH hk⟩, hk, rfl⟩)
    have hE_cl : E ∈ restrictFamily (cantorClosure ℱ) H := by
      rw [mem_restrictFamily_iff, himg, mem_cantorClosure_iff_forall_finite_subset]
      exact hAsub
    have hE_fin : E.Finite := mem_finiteSubsets_iff.mp (hsub hE_cl)
    exact hAinf (himg ▸ hE_fin.image Subtype.val)

/-- **Diagram implication $(U_S) \Rightarrow \mathrm{nw\ cpt}$ (`ZOO-fin.tex:406, 447`)**. -/
theorem HasUniformSchur.isNowhereCompact {ℱ : Set (Set ℕ)} [IsFHC ℱ] (hU : HasUniformSchur ℱ) :
    IsNowhereCompact ℱ := by
  rw [isNowhereCompact_iff]
  intro H hH
  have hH_inf : H.Infinite := mem_infiniteSubsets_iff.mp hH
  let g : ℕ ↪ H := hH_inf.natEmbedding
  let F : ℕ → Set ℕ := fun n ↦ {(g n).1}
  have hF_disj : Pairwise (Disjoint on F) := fun i j hij ↦ by
    simp only [Function.onFun, F, disjoint_singleton]
    exact fun h ↦ hij (g.injective (Subtype.ext h))
  have hF_mem : ∀ n, F n ∈ ℱ ∧ F n ≠ ∅ := fun n ↦
    ⟨IsFHC.singleton_mem ℱ (g n).1, singleton_ne_empty _⟩
  obtain ⟨A, hA_cl, δ, hδ, hfreq⟩ := (hasUniformSchur_iff_frequently ℱ).mp hU F hF_disj hF_mem
  refine ⟨A ∩ H, inter_subset_right, ?_, fun E hEA hEfin ↦
    (mem_cantorClosure_iff_forall_finite_subset.mp
      (IsHereditary.subset_mem inter_subset_left hA_cl)) E hEA hEfin⟩
  have hfreq_mem : ∃ᶠ n in atTop, (g n).1 ∈ A ∩ H := by
    refine hfreq.mono fun n hn ↦ ⟨?_, (g n).2⟩
    by_contra hnotA
    have hempty : A ∩ {(g n).1} = ∅ := by
      ext k; simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false]
      rintro ⟨hkA, rfl⟩; exact hnotA hkA
    simp only [F, hempty, ncard_empty, CharP.cast_eq_zero, zero_div] at hn
    linarith
  have hex_ge : ∀ N : ℕ, ∃ n ≥ N, (g n).1 ∈ A ∩ H := Filter.frequently_atTop.mp hfreq_mem
  let ψ : ℕ → ℕ := fun k ↦
    Nat.rec (hex_ge 0).choose (fun _ prev ↦ (hex_ge (prev + 1)).choose) k
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦
    (hex_ge (ψ k + 1)).choose_spec.1
  have hψ_mem : ∀ k, (g (ψ k)).1 ∈ A ∩ H := fun k ↦ by
    cases k with
    | zero => exact (hex_ge 0).choose_spec.2
    | succ k => exact (hex_ge (ψ k + 1)).choose_spec.2
  exact infinite_of_injective_forall_mem
    (fun i j hij ↦ hψ_mono.injective (g.injective (Subtype.ext hij))) hψ_mem

/-- **Diagram implication $(\neg c_0) \Rightarrow \mathrm{nowhere\ compact}$
(`ZOO-fin.tex:406, 446`)**. -/
theorem HasNoC0Property.isNowhereCompact {ℱ : Set (Set ℕ)} [IsFHC ℱ] (hnc0 : HasNoC0Property ℱ) :
    IsNowhereCompact ℱ := by
  have hno_c0 : ¬ NormedSpace.ContainsCopy ℝ C₀(ℕ, ℝ) (CombSpace ℱ) :=
    (not_containsCopy_zeroAtInfty_iff_hasNoC0Property ℱ).mpr hnc0
  intro H hH hcomp
  let a : ℕ → ℕ := Nat.nth (· ∈ H)
  have ha_mono : StrictMono a := Nat.nth_strictMono hH
  have ha_mem : ∀ m, a m ∈ H := Nat.nth_mem_of_infinite hH
  have ha_range : Set.range a = H := Nat.range_nth_of_infinite hH
  let e : ℕ ≃ H := Equiv.ofBijective (fun m : ℕ ↦ (⟨a m, ha_mem m⟩ : H))
    ⟨fun i j hij ↦ ha_mono.injective (congrArg Subtype.val hij),
     fun ⟨k, hk⟩ ↦ let ⟨m, hm⟩ := ha_range.symm ▸ hk; ⟨m, Subtype.ext hm⟩⟩
  let 𝒢 := reindexFamily e (restrictFamily ℱ H)
  have h𝒢_comp : IsCantorCompact 𝒢 := (isCantorCompact_reindexFamily_iff e _).mpr hcomp
  have hsat : NormedSpace.IsSaturatedBy ℝ C₀(ℕ, ℝ) (CombSpace 𝒢) :=
    isSaturatedBy_zeroAtInfty_of_isCantorCompact h𝒢_comp
  have htop_inf : ¬ Module.Finite ℝ (⊤ : Submodule ℝ (CombSpace 𝒢)) := fun _ ↦ by
    have _ : Module.Finite ℝ (CombSpace 𝒢) :=
      Module.Finite.equiv (Submodule.topEquiv (R := ℝ) (M := CombSpace 𝒢))
    have hli : LinearIndependent ℝ (CombSpace.basis 𝒢 : ℕ → CombSpace 𝒢) := by
      rw [linearIndependent_iff']
      intro s c hc i hi
      have h1 := congrArg ((CombSpace.basis 𝒢).coord i) hc
      simp only [map_sum, map_smul, smul_eq_mul, map_zero] at h1
      rw [Finset.sum_eq_single i
        (fun j _ hji ↦ by
          rw [CombSpace.basis_coord, CombSpace.basis_apply, CombSpace.coordCLM_apply,
            CombSpace.basisVec_apply_of_ne 𝒢 hji.symm, mul_zero])
        (fun hni ↦ (hni hi).elim)] at h1
      simpa using h1
    exact Module.Finite.not_linearIndependent_of_infinite
      (R := ℝ) (v := (CombSpace.basis 𝒢 : ℕ → CombSpace 𝒢)) hli
  have hcopy_𝒢 : NormedSpace.ContainsCopy ℝ C₀(ℕ, ℝ) (CombSpace 𝒢) :=
    (hsat ⊤ isClosed_univ htop_inf).trans
      ⟨(⊤ : Submodule ℝ (CombSpace 𝒢)).subtypeL, 1, zero_lt_one, fun _ ↦ by simp⟩
  let iso : CombSpace 𝒢 →ₗᵢ[ℝ] CombSpace ℱ :=
    (CombSpace.restrictIsometry ℱ H).comp
      (CombSpace.reindexLinearIsometryEquiv e (restrictFamily ℱ H)).toLinearIsometry
  exact hno_c0 (hcopy_𝒢.trans ⟨iso.toContinuousLinearMap, 1, zero_lt_one,
    fun y ↦ by simp [iso.norm_map y]⟩)

/-- The column family $\mathcal{F}_{\mathrm{col}} = \{F \in [\mathbb{N} \times \mathbb{N}]^{<\infty}
: \exists n,\; F \subseteq \{n\} \times \mathbb{N}\}$ (`ZOO-fin.tex:405`). -/
def columnFamily : Set (Set (ℕ × ℕ)) :=
  {F ∈ finiteSubsets (ℕ × ℕ) | ∃ n : ℕ, F ⊆ {n} ×ˢ univ}

theorem columnFamily_def :
    columnFamily = {F ∈ finiteSubsets (ℕ × ℕ) | ∃ n : ℕ, F ⊆ {n} ×ˢ univ} := by rfl

instance instIsFHCColumnFamily : IsFHC columnFamily where
  subset_mem _ _ hsub hC := by
    rw [columnFamily_def] at hC ⊢
    rcases hC with ⟨hfin, n, hn⟩
    exact ⟨mem_finiteSubsets_iff.mpr ((mem_finiteSubsets_iff.mp hfin).subset hsub),
      n, hsub.trans hn⟩
  covers p := ⟨{p}, ⟨mem_finiteSubsets_iff.mpr (finite_singleton p), p.1,
    singleton_subset_iff.mpr ⟨rfl, trivial⟩⟩, mem_singleton p⟩
  empty_mem := ⟨mem_finiteSubsets_iff.mpr finite_empty, 0, empty_subset _⟩
  finite _ hF := mem_finiteSubsets_iff.mp hF.1

/-- $\mathcal{F}_{\mathrm{col}}$ is not compact (`ZOO-fin.tex:406`). -/
theorem not_isCantorCompact_columnFamily : ¬ IsCantorCompact columnFamily := by
  rw [isCantorCompact_iff_cantorClosure_subset_finiteSubsets]
  intro hsub
  have hcl : ({0} : Set ℕ) ×ˢ (univ : Set ℕ) ∈ cantorClosure columnFamily :=
    mem_cantorClosure_iff_forall_finite_subset.mpr fun F hF hFfin ↦
      ⟨mem_finiteSubsets_iff.mpr hFfin, 0, hF⟩
  have hfin : (({0} : Set ℕ) ×ˢ (univ : Set ℕ)).Finite := mem_finiteSubsets_iff.mp (hsub hcl)
  have hinf : (({0} : Set ℕ) ×ˢ (univ : Set ℕ)).Infinite :=
    infinite_of_injective_forall_mem (f := fun m : ℕ ↦ ((0 : ℕ), m))
      (fun _ _ h ↦ (Prod.mk.inj h).2) (fun m ↦ ⟨rfl, trivial⟩)
  exact hinf hfin

/-- For every sequence $a : \mathbb{N} \to \mathbb{N}$, the restriction of
$\mathcal{F}_{\mathrm{col}}$ to the graph $\{(n, a_n) : n \in \mathbb{N}\}$ is compact
(`ZOO-fin.tex:406`). -/
theorem isCantorCompact_restrictFamily_columnFamily_graph (a : ℕ → ℕ) :
    IsCantorCompact (restrictFamily columnFamily (Set.range fun n : ℕ ↦ (n, a n))) := by
  rw [isCantorCompact_iff_not_exists_strictMono]
  rintro ⟨C, hmono, hmem⟩
  have hcard_le (k : ℕ) : (C k).Subsingleton := by
    intro x hx y hy
    rcases (mem_restrictFamily_iff.mp (hmem k)).2 with ⟨n, hn⟩
    have hxn : x.1.1 = n := (hn ⟨x, hx, rfl⟩).1
    have hyn : y.1.1 = n := (hn ⟨y, hy, rfl⟩).1
    rcases x.2 with ⟨ix, hix⟩
    rcases y.2 with ⟨iy, hiy⟩
    have hix_n : ix = n := (congrArg Prod.fst hix).trans hxn
    have hiy_n : iy = n := (congrArg Prod.fst hiy).trans hyn
    exact Subtype.ext (hix.symm.trans ((hix_n.trans hiy_n.symm) ▸ hiy))
  obtain ⟨x, hx1, hx0⟩ := exists_of_ssubset (hmono (show 0 < 1 by omega))
  obtain ⟨y, hy2, hy1⟩ := exists_of_ssubset (hmono (show 1 < 2 by omega))
  have hx2 : x ∈ C 2 := (hmono (show 1 < 2 by omega)).subset hx1
  exact hy1 (hcard_le 2 hy2 hx2 ▸ hx1)

/-- $\mathcal{F}_{\mathrm{col}}$ is non-compact yet not nowhere compact (`ZOO-fin.tex:405–406`). -/
theorem not_isNowhereCompact_columnFamily : ¬ IsNowhereCompact columnFamily := by
  intro hnw
  have hinf : (Set.range fun n : ℕ ↦ (n, (0 : ℕ))).Infinite :=
    infinite_range_of_injective fun _ _ h ↦ (Prod.mk.inj h).1
  exact hnw _ hinf (isCantorCompact_restrictFamily_columnFamily_graph (fun _ ↦ 0))

end NowhereCompact

/-! ### 3. Fact 3.4, everywhere perfectness, and $\mathcal{F}_{\mathrm{oe}}$ -/

section Perfectness

/-- A family $\mathcal{F} \subseteq \mathcal{P}(\Omega)$ is **perfect in $[\Omega]^{<\infty}$** if
its image in the subspace $\mathrm{setToCantor}([\Omega]^{<\infty}) \subseteq 2^\Omega$ is perfect
(closed and without isolated points, `ZOO-fin.tex:413`). -/
def IsPerfectInFiniteSubsets {Ω : Type*} (ℱ : Set (Set Ω)) : Prop :=
  Perfect {x : setToCantor '' finiteSubsets Ω | x.1 ∈ setToCantor '' ℱ}

theorem isPerfectInFiniteSubsets_def {Ω : Type*} (ℱ : Set (Set Ω)) :
    IsPerfectInFiniteSubsets ℱ =
      Perfect {x : setToCantor '' finiteSubsets Ω | x.1 ∈ setToCantor '' ℱ} := by rfl

/-- A family $\mathcal{C} \subseteq \mathcal{P}(\Omega)$ is **perfect in $\mathcal{P}(\Omega)$** if
$\mathrm{setToCantor}(\mathcal{C})$ is a perfect subset of $2^\Omega$ (`ZOO-fin.tex:414`). -/
def IsCantorPerfect {Ω : Type*} (𝒞 : Set (Set Ω)) : Prop :=
  Perfect (setToCantor '' 𝒞)

theorem isCantorPerfect_def {Ω : Type*} (𝒞 : Set (Set Ω)) :
    IsCantorPerfect 𝒞 = Perfect (setToCantor '' 𝒞) := by rfl

private theorem isClosed_in_finiteSubsets_of_isFHC {Ω : Type*} (ℱ : Set (Set Ω)) [IsFHC ℱ] :
    IsClosed {x : setToCantor '' finiteSubsets Ω | x.1 ∈ setToCantor '' ℱ} := by
  have heq : {x : setToCantor '' finiteSubsets Ω | x.1 ∈ setToCantor '' ℱ} =
      Subtype.val ⁻¹' (setToCantor '' cantorClosure ℱ) := by
    ext ⟨y, B, hBfin, rfl⟩
    change setToCantor B ∈ setToCantor '' ℱ ↔ setToCantor B ∈ setToCantor '' cantorClosure ℱ
    rw [setToCantor.injective.mem_set_image, setToCantor.injective.mem_set_image]
    refine ⟨fun h ↦ subset_cantorClosure ℱ h, fun hcl ↦ ?_⟩
    have hmem : B ∈ cantorClosure ℱ ∩ finiteSubsets Ω := ⟨hcl, hBfin⟩
    rwa [cantorClosure_inter_finiteSubsets] at hmem
  rw [heq]
  exact (isCantorCompact_iff.mp (isCantorCompact_cantorClosure ℱ)).isClosed.preimage
    continuous_subtype_val

private theorem preperfect_in_finiteSubsets_iff {Ω : Type*} (ℱ : Set (Set Ω)) [IsFHC ℱ] :
    Preperfect {x : setToCantor '' finiteSubsets Ω | x.1 ∈ setToCantor '' ℱ} ↔
      Preperfect (setToCantor '' ℱ) := by
  rw [preperfect_iff_nhds, preperfect_iff_nhds]
  refine ⟨fun h y hy U hU ↦ ?_, fun h x hx V hV ↦ ?_⟩
  · rcases hy with ⟨F, hF, rfl⟩
    have hFfin : setToCantor F ∈ setToCantor '' finiteSubsets Ω :=
      mem_image_of_mem _ (mem_finiteSubsets_iff.mpr (IsFHC.finite hF))
    let x₀ : setToCantor '' finiteSubsets Ω := ⟨setToCantor F, hFfin⟩
    have hV : Subtype.val ⁻¹' U ∈ 𝓝 x₀ := continuous_subtype_val.continuousAt.preimage_mem_nhds hU
    obtain ⟨z, ⟨hzU, hzℱ⟩, hzne⟩ := h x₀ (mem_image_of_mem _ hF) (Subtype.val ⁻¹' U) hV
    exact ⟨z.1, ⟨hzU, hzℱ⟩, fun heq ↦ hzne (Subtype.ext heq)⟩
  · rw [nhds_induced, Filter.mem_comap] at hV
    obtain ⟨U, hU, hsub⟩ := hV
    obtain ⟨y, ⟨hyU, G, hG, rfl⟩, hyne⟩ := h x.1 hx U hU
    let z : setToCantor '' finiteSubsets Ω :=
      ⟨setToCantor G, mem_image_of_mem _ (mem_finiteSubsets_iff.mpr (IsFHC.finite hG))⟩
    exact ⟨z, ⟨hsub hyU, mem_image_of_mem _ hG⟩, fun heq ↦ hyne (congrArg Subtype.val heq)⟩

/-- **Fact 3.4 (`\label{perfect}`, `ZOO-fin.tex:411–420`)**: for $\mathcal{F} \in
\mathrm{FHC}(\Omega)$, the following are equivalent:
1. $\mathcal{F}$ is perfect in $[\Omega]^{<\infty}$;
2. $\overline{\mathcal{F}}$ is perfect in $\mathcal{P}(\Omega)$;
3. every $F \in \mathcal{F}$ can be extended to an infinite $A \in \overline{\mathcal{F}}$. -/
theorem tfae_perfect {Ω : Type*} (ℱ : Set (Set Ω)) [IsFHC ℱ] :
    List.TFAE
      [IsPerfectInFiniteSubsets ℱ,
       IsCantorPerfect (cantorClosure ℱ),
       ∀ F ∈ ℱ, ∃ A ∈ cantorClosure ℱ ∩ infiniteSubsets Ω, F ⊆ A] := by
  tfae_have 1 ↔ 2 := by
    rw [isPerfectInFiniteSubsets_def, isCantorPerfect_def, image_setToCantor_cantorClosure,
      ← preperfect_iff_perfect_closure, ← preperfect_in_finiteSubsets_iff]
    exact ⟨fun hp ↦ hp.2, fun hpre ↦ ⟨isClosed_in_finiteSubsets_of_isFHC ℱ, hpre⟩⟩
  tfae_have 2 → 3 := by
    intro hperf F hF
    by_contra hno
    push Not at hno
    have hall_fin : ∀ B ∈ cantorClosure ℱ, F ⊆ B → B.Finite := fun B hBcl hFB ↦ by
      by_contra hBinf
      exact hno B ⟨hBcl, mem_infiniteSubsets_iff.mpr hBinf⟩ hFB
    have hex_max : ∃ M ∈ cantorClosure ℱ, F ⊆ M ∧
        ∀ B ∈ cantorClosure ℱ, M ⊆ B → B = M := by
      by_contra hnomax
      push Not at hnomax
      have hstep : ∀ S : {B // B ∈ cantorClosure ℱ ∧ F ⊆ B},
          ∃ T : {B // B ∈ cantorClosure ℱ ∧ F ⊆ B}, S.1 ⊂ T.1 := by
        intro ⟨B, hBcl, hFB⟩
        obtain ⟨C, hCcl, hBC, hne⟩ := hnomax B hBcl hFB
        exact ⟨⟨C, hCcl, hFB.trans hBC⟩, ssubset_iff_subset_ne.mpr ⟨hBC, hne.symm⟩⟩
      choose next hnext using hstep
      let ch : ℕ → {B // B ∈ cantorClosure ℱ ∧ F ⊆ B} :=
        fun n ↦ Nat.rec ⟨F, subset_cantorClosure ℱ hF, Subset.rfl⟩ (fun _ prev ↦ next prev) n
      have hmono : StrictMono (fun n ↦ (ch n).1) :=
        strictMono_nat_of_lt_succ fun n ↦ hnext (ch n)
      let U : Set Ω := ⋃ n : ℕ, (ch n).1
      have hU_cl : U ∈ cantorClosure ℱ := by
        refine mem_cantorClosure_iff_forall_finite_subset.mpr fun E hEU hEfin ↦ ?_
        choose idx hidx using fun z : E ↦ mem_iUnion.mp (hEU z.2)
        let N : ℕ := hEfin.toFinset.attach.sup fun w ↦
          idx ⟨w.1, hEfin.mem_toFinset.mp w.2⟩
        have hEN : E ⊆ (ch N).1 := fun y hy ↦ by
          let w : {u // u ∈ hEfin.toFinset} := ⟨y, hEfin.mem_toFinset.mpr hy⟩
          have hle : idx ⟨y, hy⟩ ≤ N :=
            Finset.le_sup (f := fun u : {u // u ∈ hEfin.toFinset} ↦
              idx ⟨u.1, hEfin.mem_toFinset.mp u.2⟩) (Finset.mem_attach _ w)
          exact hmono.monotone hle (hidx ⟨y, hy⟩)
        exact (mem_cantorClosure_iff_forall_finite_subset.mp (ch N).2.1) E hEN hEfin
      have hFU : F ⊆ U := subset_iUnion_of_subset 0 Subset.rfl
      have hU_fin : U.Finite := hall_fin U hU_cl hFU
      choose el hel_in hel_out using fun n ↦ exists_of_ssubset (hmono (Nat.lt_succ_self n))
      have hinj : Function.Injective el := fun i j hij ↦ by
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · exfalso
          exact hel_out j (hij ▸ hmono.monotone (Nat.succ_le_of_lt hlt) (hel_in i))
        · rfl
        · exfalso
          exact hel_out i (hij.symm ▸ hmono.monotone (Nat.succ_le_of_lt hgt) (hel_in j))
      exact (infinite_of_injective_forall_mem hinj
        fun n ↦ mem_iUnion.mpr ⟨n + 1, hel_in n⟩) hU_fin
    obtain ⟨M, hMcl, hFM, hMmax⟩ := hex_max
    have hMfin : M.Finite := hall_fin M hMcl hFM
    let V : Set (Ω → Bool) := ⋂ k ∈ M, (fun y : Ω → Bool ↦ y k) ⁻¹' {true}
    have hVo : IsOpen V := hMfin.isOpen_biInter fun k _ ↦
      (isOpen_discrete ({true} : Set Bool)).preimage (continuous_apply k)
    have hMV : setToCantor M ∈ V :=
      mem_iInter₂.mpr fun k hkM ↦ (setToCantor_apply_eq_true_iff M k).mpr hkM
    obtain ⟨_, ⟨hyV, B, hBcl, rfl⟩, hne⟩ :=
      preperfect_iff_nhds.mp hperf.2 (setToCantor M) (mem_image_of_mem _ hMcl) V (hVo.mem_nhds hMV)
    have hMB : M ⊆ B := fun k hkM ↦
      (setToCantor_apply_eq_true_iff B k).mp (mem_iInter₂.mp hyV k hkM)
    exact hne (congrArg setToCantor (hMmax B hBcl hMB))
  tfae_have 3 → 1 := by
    intro hext
    refine ⟨isClosed_in_finiteSubsets_of_isFHC ℱ, (preperfect_in_finiteSubsets_iff ℱ).mpr ?_⟩
    rw [preperfect_iff_nhds]
    rintro _ ⟨F, hF, rfl⟩ U hU
    rw [nhds_pi, Filter.mem_pi'] at hU
    obtain ⟨I, t, ht, hsub⟩ := hU
    obtain ⟨A, ⟨hAcl, hAinf⟩, hFA⟩ := hext F hF
    have hFfin : F.Finite := IsFHC.finite hF
    obtain ⟨a, haA, ha_not⟩ :=
      ((mem_infiniteSubsets_iff.mp hAinf).sdiff (hFfin.union I.finite_toSet)).nonempty
    have haF : a ∉ F := fun h ↦ ha_not (Or.inl h)
    have haI : a ∉ (I : Set Ω) := fun h ↦ ha_not (Or.inr h)
    let F' : Set Ω := insert a F
    have hF'_mem : F' ∈ ℱ := (mem_cantorClosure_iff_forall_finite_subset.mp hAcl) F'
      (insert_subset haA hFA) (hFfin.insert a)
    have hF'_U : setToCantor F' ∈ U := hsub fun k hkI ↦ by
      have hka : k ≠ a := fun h ↦ haI (h ▸ hkI)
      have heq : setToCantor F' k = setToCantor F k :=
        Bool.eq_iff_iff.mpr ((setToCantor_apply_eq_true_iff F' k).trans
          ((mem_insert_iff.trans (or_iff_right hka)).trans
            (setToCantor_apply_eq_true_iff F k).symm))
      rw [heq]; exact mem_of_mem_nhds (ht k)
    exact ⟨setToCantor F', ⟨hF'_U, mem_image_of_mem _ hF'_mem⟩,
      fun heq ↦ haF (setToCantor.injective heq ▸ mem_insert a F)⟩
  tfae_finish

/-- $\mathcal{F}_{\mathrm{col}}$ is perfect in $[\mathbb{N} \times \mathbb{N}]^{<\infty}$ even
though it has compact infinite restrictions (`ZOO-fin.tex:426`). -/
theorem isPerfectInFiniteSubsets_columnFamily : IsPerfectInFiniteSubsets columnFamily := by
  have hiff := (tfae_perfect columnFamily).out 1 3
  rw [hiff]
  rintro F ⟨-, n, hn⟩
  refine ⟨{n} ×ˢ univ, ⟨?_, mem_infiniteSubsets_iff.mpr ?_⟩, hn⟩
  · exact mem_cantorClosure_iff_forall_finite_subset.mpr fun _ hE hEfin ↦
      ⟨mem_finiteSubsets_iff.mpr hEfin, n, hE⟩
  · exact infinite_of_injective_forall_mem (f := fun m : ℕ ↦ (n, m))
      (fun _ _ h ↦ (Prod.mk.inj h).2) (fun m ↦ ⟨rfl, trivial⟩)

/-- A family $\mathcal{F} \subseteq \mathcal{P}(\Omega)$ is **everywhere perfect** if
$\mathcal{F} \upharpoonright H$ is perfect in $[H]^{<\infty}$ for every infinite
$H \subseteq \Omega$ (`ZOO-fin.tex:422`). -/
def IsEverywherePerfect {Ω : Type*} (ℱ : Set (Set Ω)) : Prop :=
  ∀ H : Set Ω, H.Infinite → IsPerfectInFiniteSubsets (restrictFamily ℱ H)

theorem isEverywherePerfect_def {Ω : Type*} (ℱ : Set (Set Ω)) :
    IsEverywherePerfect ℱ =
      (∀ H : Set Ω, H.Infinite → IsPerfectInFiniteSubsets (restrictFamily ℱ H)) := by rfl

/-- **Combinatorial characterization $(\mathrm{ew\ pft})$ (`ZOO-fin.tex:423`)**: $\mathcal{F} \in
\mathrm{FHC}(\Omega)$ is everywhere perfect iff for every infinite $H \subseteq \Omega$ and every
$F \in \mathcal{F}$ with $F \subseteq H$, there exists an infinite $A \in \overline{\mathcal{F}}$
with $F \subseteq A \subseteq H$. -/
theorem isEverywherePerfect_iff {Ω : Type*} (ℱ : Set (Set Ω)) [IsFHC ℱ] :
    IsEverywherePerfect ℱ ↔
      ∀ H ∈ infiniteSubsets Ω, ∀ F ∈ ℱ, F ⊆ H →
        ∃ A ∈ cantorClosure ℱ ∩ infiniteSubsets Ω, F ⊆ A ∧ A ⊆ H := by
  rw [isEverywherePerfect_def]
  refine forall_congr' fun H ↦ ?_
  rw [← mem_infiniteSubsets_iff]
  refine imp_congr_right fun _ ↦ ?_
  have hiff := (tfae_perfect (restrictFamily ℱ H)).out 1 3
  rw [hiff]
  refine ⟨fun h F hF hFH ↦ ?_, fun h E hE ↦ ?_⟩
  · let E : Set H := Subtype.val ⁻¹' F
    have himg : Subtype.val '' E = F := Subset.antisymm
      (fun _ ⟨z, hz, hzk⟩ ↦ hzk ▸ hz) (fun k hk ↦ ⟨⟨k, hFH hk⟩, hk, rfl⟩)
    have hE_mem : E ∈ restrictFamily ℱ H := mem_restrictFamily_iff.mpr (himg ▸ hF)
    obtain ⟨B, ⟨hBcl, hBinf⟩, hEB⟩ := h E hE_mem
    rw [cantorClosure_restrictFamily_eq, mem_restrictFamily_iff] at hBcl
    refine ⟨Subtype.val '' B, ⟨hBcl, mem_infiniteSubsets_iff.mpr
      ((mem_infiniteSubsets_iff.mp hBinf).image Subtype.val_injective.injOn)⟩,
      himg ▸ image_mono hEB, Subtype.coe_image_subset H B⟩
  · obtain ⟨A, ⟨hAcl, hAinf⟩, hsubA, hAH⟩ := h (Subtype.val '' E) (mem_restrictFamily_iff.mp hE)
      (Subtype.coe_image_subset H E)
    let B : Set H := Subtype.val ⁻¹' A
    have himg : Subtype.val '' B = A := Subset.antisymm
      (fun _ ⟨z, hz, hzk⟩ ↦ hzk ▸ hz) (fun k hk ↦ ⟨⟨k, hAH hk⟩, hk, rfl⟩)
    refine ⟨B, ⟨?_, ?_⟩, fun z hz ↦ hsubA ⟨z, hz, rfl⟩⟩
    · rw [cantorClosure_restrictFamily_eq, mem_restrictFamily_iff, himg]; exact hAcl
    · rw [mem_infiniteSubsets_iff]
      intro hBfin
      exact (mem_infiniteSubsets_iff.mp hAinf) (himg ▸ hBfin.image Subtype.val)

/-- **Diagram implication $\mathrm{ew\ pft} \Rightarrow \mathrm{nw\ cpt}$
(`ZOO-fin.tex:424, 444–446`)**. -/
theorem IsEverywherePerfect.isNowhereCompact {Ω : Type*} {ℱ : Set (Set Ω)} [IsFHC ℱ]
    (h : IsEverywherePerfect ℱ) : IsNowhereCompact ℱ := by
  rw [isNowhereCompact_iff]
  intro H hH
  obtain ⟨A, ⟨hAcl, hAinf⟩, -, hAH⟩ :=
    (isEverywherePerfect_iff ℱ).mp h H hH ∅ IsFHC.empty_mem (empty_subset H)
  exact ⟨A, hAH, mem_infiniteSubsets_iff.mp hAinf,
    fun F hFA hFfin ↦ (mem_cantorClosure_iff_forall_finite_subset.mp hAcl) F hFA hFfin⟩

/-- $[\Omega]^{<\infty}$ is everywhere perfect (`ZOO-fin.tex:424, 428`). -/
theorem isEverywherePerfect_finiteSubsets (Ω : Type*) :
    IsEverywherePerfect (finiteSubsets Ω) := by
  rw [isEverywherePerfect_iff]
  intro H hH F _ hFH
  exact ⟨H, ⟨mem_cantorClosure_iff_forall_finite_subset.mpr
    fun _ _ hfin ↦ mem_finiteSubsets_iff.mpr hfin, hH⟩, hFH, Subset.rfl⟩

/-- The odd/even family $\mathcal{F}_{\mathrm{oe}} = [\{\text{odd}\}]^{<\infty} \cup
[\{\text{even}\}]^{<\infty}$ (`ZOO-fin.tex:427`). -/
def oddEvenFamily : Set (Set ℕ) :=
  {F ∈ finiteSubsets ℕ | (∀ k ∈ F, Odd k) ∨ (∀ k ∈ F, Even k)}

theorem oddEvenFamily_def :
    oddEvenFamily = {F ∈ finiteSubsets ℕ | (∀ k ∈ F, Odd k) ∨ (∀ k ∈ F, Even k)} := by rfl

/-- The perturbed family $\mathcal{F}_{\mathrm{oe}} \cup \{\{1, 2\}\}$ (`ZOO-fin.tex:428`). -/
def oddEvenPairFamily : Set (Set ℕ) :=
  insert ({1, 2} : Set ℕ) oddEvenFamily

theorem oddEvenPairFamily_def :
    oddEvenPairFamily = insert ({1, 2} : Set ℕ) oddEvenFamily := by rfl

instance instIsFHCOddEvenFamily : IsFHC oddEvenFamily where
  subset_mem _ _ hsub hC := by
    rw [oddEvenFamily_def] at hC ⊢
    rcases hC with ⟨hfin, hor⟩
    exact ⟨mem_finiteSubsets_iff.mpr ((mem_finiteSubsets_iff.mp hfin).subset hsub),
      hor.imp (fun h k hk ↦ h k (hsub hk)) (fun h k hk ↦ h k (hsub hk))⟩
  covers k := ⟨{k}, ⟨mem_finiteSubsets_iff.mpr (finite_singleton k),
    (Nat.even_or_odd k).symm.imp
      (fun ho j hj ↦ (mem_singleton_iff.mp hj) ▸ ho)
      (fun he j hj ↦ (mem_singleton_iff.mp hj) ▸ he)⟩, mem_singleton k⟩
  empty_mem := ⟨mem_finiteSubsets_iff.mpr finite_empty, Or.inl fun _ h ↦ False.elim h⟩
  finite _ hF := mem_finiteSubsets_iff.mp hF.1

instance instIsFHCOddEvenPairFamily : IsFHC oddEvenPairFamily where
  subset_mem E C hEC hC := by
    rw [oddEvenPairFamily_def] at hC ⊢
    rcases mem_insert_iff.mp hC with rfl | hC_oe
    · by_cases h1 : 1 ∈ E
      · by_cases h2 : 2 ∈ E
        · refine mem_insert_iff.mpr (Or.inl (Subset.antisymm hEC fun k hk ↦ ?_))
          rcases hk with rfl | hk2
          · exact h1
          · exact (mem_singleton_iff.mp hk2) ▸ h2
        · refine mem_insert_iff.mpr (Or.inr
            ⟨mem_finiteSubsets_iff.mpr (((finite_singleton 2).insert 1).subset hEC),
              Or.inl fun k hk ↦ ?_⟩)
          rcases hEC hk with rfl | hk2
          · exact odd_one
          · exact absurd ((mem_singleton_iff.mp hk2) ▸ hk) h2
      · refine mem_insert_iff.mpr (Or.inr
          ⟨mem_finiteSubsets_iff.mpr (((finite_singleton 2).insert 1).subset hEC),
            Or.inr fun k hk ↦ ?_⟩)
        rcases hEC hk with rfl | hk2
        · exact absurd hk h1
        · rw [mem_singleton_iff.mp hk2]; exact even_two
    · exact mem_insert_of_mem _ (IsHereditary.subset_mem hEC hC_oe)
  covers k := ⟨{k}, mem_insert_of_mem _ (IsFHC.singleton_mem oddEvenFamily k), mem_singleton k⟩
  empty_mem := mem_insert_of_mem _ (IsFHC.empty_mem (ℱ := oddEvenFamily))
  finite F hF := by
    rcases mem_insert_iff.mp hF with rfl | hF_oe
    · exact (finite_singleton 2).insert 1
    · exact IsFHC.finite hF_oe

private theorem odd_set_mem_cantorClosure_oddEven :
    {k : ℕ | Odd k} ∈ cantorClosure oddEvenFamily :=
  mem_cantorClosure_iff_forall_finite_subset.mpr fun _ hE hEfin ↦
    ⟨mem_finiteSubsets_iff.mpr hEfin, Or.inl hE⟩

private theorem even_set_mem_cantorClosure_oddEven :
    {k : ℕ | Even k} ∈ cantorClosure oddEvenFamily :=
  mem_cantorClosure_iff_forall_finite_subset.mpr fun _ hE hEfin ↦
    ⟨mem_finiteSubsets_iff.mpr hEfin, Or.inr hE⟩

/-- $\mathcal{F}_{\mathrm{oe}}$ satisfies $(S^*)$ (`ZOO-fin.tex:428`). -/
theorem hasPropertySStar_oddEvenFamily : HasPropertySStar oddEvenFamily := by
  classical
  rw [hasPropertySStar_def]
  intro F _ _
  refine ⟨{{k : ℕ | Odd k}, {k : ℕ | Even k}}, ?_, Filter.Eventually.frequently ?_⟩
  · intro A hA
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hA
    rcases hA with rfl | rfl
    · exact odd_set_mem_cantorClosure_oddEven
    · exact even_set_mem_cantorClosure_oddEven
  · refine Filter.Eventually.of_forall fun n k _ ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, mem_iUnion, exists_prop]
    rcases Nat.even_or_odd k with he | ho
    · exact ⟨{j : ℕ | Even j}, Or.inr rfl, he⟩
    · exact ⟨{j : ℕ | Odd j}, Or.inl rfl, ho⟩

/-- $\mathcal{F}_{\mathrm{oe}} \cup \{\{1, 2\}\}$ satisfies $(S^*)$ (`ZOO-fin.tex:428`). -/
theorem hasPropertySStar_oddEvenPairFamily : HasPropertySStar oddEvenPairFamily := by
  classical
  rw [hasPropertySStar_def]
  intro F _ _
  have hsub : cantorClosure oddEvenFamily ⊆ cantorClosure oddEvenPairFamily :=
    cantorClosure_mono (subset_insert _ _)
  refine ⟨{{k : ℕ | Odd k}, {k : ℕ | Even k}}, ?_, Filter.Eventually.frequently ?_⟩
  · intro A hA
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hA
    rcases hA with rfl | rfl
    · exact hsub odd_set_mem_cantorClosure_oddEven
    · exact hsub even_set_mem_cantorClosure_oddEven
  · refine Filter.Eventually.of_forall fun n k _ ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, mem_iUnion, exists_prop]
    rcases Nat.even_or_odd k with he | ho
    · exact ⟨{j : ℕ | Even j}, Or.inr rfl, he⟩
    · exact ⟨{j : ℕ | Odd j}, Or.inl rfl, ho⟩

/-- $\mathcal{F}_{\mathrm{oe}}$ is nowhere compact (`ZOO-fin.tex:428`). -/
theorem isNowhereCompact_oddEvenFamily : IsNowhereCompact oddEvenFamily :=
  hasPropertySStar_oddEvenFamily.hasPropertyS.hasUniformSchur.isNowhereCompact

/-- $\mathcal{F}_{\mathrm{oe}} \cup \{\{1, 2\}\}$ is nowhere compact (`ZOO-fin.tex:428`). -/
theorem isNowhereCompact_oddEvenPairFamily : IsNowhereCompact oddEvenPairFamily :=
  hasPropertySStar_oddEvenPairFamily.hasPropertyS.hasUniformSchur.isNowhereCompact

/-- $\{1, 2\}$ is an isolated point of $\mathcal{F}_{\mathrm{oe}} \cup \{\{1, 2\}\}$, so
$\mathcal{F}_{\mathrm{oe}} \cup \{\{1, 2\}\}$ is not perfect in $[\mathbb{N}]^{<\infty}$
(`ZOO-fin.tex:428`). -/
theorem not_isPerfectInFiniteSubsets_oddEvenPairFamily :
    ¬ IsPerfectInFiniteSubsets oddEvenPairFamily := by
  have hiff := (tfae_perfect oddEvenPairFamily).out 1 3
  rw [hiff]
  push Not
  refine ⟨{1, 2}, mem_insert ({1, 2} : Set ℕ) oddEvenFamily, fun A ⟨hAcl, hAinf⟩ hsub ↦ ?_⟩
  obtain ⟨k, hkA, hk_not⟩ :=
    ((mem_infiniteSubsets_iff.mp hAinf).sdiff ((finite_singleton 2).insert 1)).nonempty
  let E : Set ℕ := insert k {1, 2}
  have hE_mem : E ∈ oddEvenPairFamily :=
    (mem_cantorClosure_iff_forall_finite_subset.mp hAcl) E (insert_subset hkA hsub)
      (((finite_singleton 2).insert 1).insert k)
  rcases mem_insert_iff.mp hE_mem with heq | ⟨-, hor⟩
  · exact hk_not (heq ▸ mem_insert k {1, 2})
  · rcases hor with hodd | heven
    · have h2 : Odd 2 := hodd 2 (mem_insert_of_mem k (Or.inr (mem_singleton 2)))
      exact (Nat.not_odd_iff_even.mpr even_two) h2
    · have h1 : Even 1 := heven 1 (mem_insert_of_mem k (Or.inl rfl))
      exact Nat.not_even_one h1

/-- **Sharp repair 1 (`ZOO-fin.tex:428`)**: $\mathcal{F}_{\mathrm{oe}}$ is perfect in
$[\mathbb{N}]^{<\infty}$. -/
theorem isPerfectInFiniteSubsets_oddEvenFamily : IsPerfectInFiniteSubsets oddEvenFamily := by
  have hiff := (tfae_perfect oddEvenFamily).out 1 3
  rw [hiff]
  rintro F ⟨-, hodd | heven⟩
  · refine ⟨{k : ℕ | Odd k}, ⟨odd_set_mem_cantorClosure_oddEven, mem_infiniteSubsets_iff.mpr ?_⟩,
      hodd⟩
    exact infinite_of_injective_forall_mem (f := fun m : ℕ ↦ 2 * m + 1)
      (fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega) (fun m ↦ ⟨m, rfl⟩)
  · refine ⟨{k : ℕ | Even k},
      ⟨even_set_mem_cantorClosure_oddEven, mem_infiniteSubsets_iff.mpr ?_⟩, heven⟩
    exact infinite_of_injective_forall_mem (f := fun m : ℕ ↦ 2 * m)
      (fun a b (h : 2 * a = 2 * b) ↦ by omega) (fun m ↦ ⟨m, by omega⟩)

/-- **Source note counterexample (`ZOO-fin.tex:428`)**: contrary to the adjective "everywhere" in
"equivalent to the everywhere perfect family $\mathcal{F}_{\mathrm{oe}}$",
$\mathcal{F}_{\mathrm{oe}}$ is **not** everywhere perfect: on the infinite set
$H = \{1\} \cup \{2k : k \in \mathbb{N}\}$, the singleton $\{1\} \in \mathcal{F}_{\mathrm{oe}}
\upharpoonright H$ is isolated and cannot be extended to any infinite
$A \in \overline{\mathcal{F}_{\mathrm{oe}}}$ with $A \subseteq H$. -/
theorem not_isEverywherePerfect_oddEvenFamily : ¬ IsEverywherePerfect oddEvenFamily := by
  rw [isEverywherePerfect_iff]
  push Not
  let H : Set ℕ := insert 1 {n : ℕ | Even n}
  have hH_inf : H ∈ infiniteSubsets ℕ := mem_infiniteSubsets_iff.mpr
    (infinite_of_injective_forall_mem (f := fun m : ℕ ↦ 2 * m)
      (fun a b (h : 2 * a = 2 * b) ↦ by omega) (fun m ↦ mem_insert_of_mem 1 ⟨m, by omega⟩))
  refine ⟨H, hH_inf, {1}, IsFHC.singleton_mem oddEvenFamily 1,
    singleton_subset_iff.mpr (mem_insert 1 _), fun A ⟨hAcl, hAinf⟩ h1A hAH ↦ ?_⟩
  obtain ⟨k, hkA, hk1⟩ :=
    ((mem_infiniteSubsets_iff.mp hAinf).sdiff (finite_singleton 1)).nonempty
  have hk_ne1 : k ≠ 1 := mem_singleton_iff.not.mp hk1
  have hk_even : Even k := by
    rcases mem_insert_iff.mp (hAH hkA) with rfl | he
    · exact absurd rfl hk_ne1
    · exact he
  have hpair : ({1, k} : Set ℕ) ∈ oddEvenFamily :=
    (mem_cantorClosure_iff_forall_finite_subset.mp hAcl) {1, k}
      (insert_subset (h1A (mem_singleton 1)) (singleton_subset_iff.mpr hkA))
      ((finite_singleton k).insert 1)
  rcases hpair.2 with hodd | heven
  · exact (Nat.not_odd_iff_even.mpr hk_even) (hodd k (Or.inr (mem_singleton k)))
  · exact Nat.not_even_one (heven 1 (Or.inl rfl))

/-- Norm comparison $\|x\|_{\mathcal{F}_{\mathrm{oe}}} \le
\|x\|_{\mathcal{F}_{\mathrm{oe}} \cup \{\{1, 2\}\}}$ (`ZOO-fin.tex:428`). -/
theorem combENorm_oddEvenFamily_le_oddEvenPairFamily (x : ℕ → ℝ) :
    combENorm oddEvenFamily x ≤ combENorm oddEvenPairFamily x :=
  combENorm_mono_family (subset_insert _ _) x

/-- **Sharp repair 2 (`ZOO-fin.tex:428`)**: every finite subset $F \subseteq \mathbb{N}$ splits
into its odd and even parts in $\mathcal{F}_{\mathrm{oe}}$, so
$\|x\|_{[\mathbb{N}]^{<\infty}} \le 2 \|x\|_{\mathcal{F}_{\mathrm{oe}}}$, witnessing $2$-equivalence
of both $\mathcal{F}_{\mathrm{oe}}$ and $\mathcal{F}_{\mathrm{oe}} \cup \{\{1, 2\}\}$ with the
everywhere perfect family $[\mathbb{N}]^{<\infty}$. -/
theorem combENorm_finiteSubsets_le_two_mul_oddEvenFamily (x : ℕ → ℝ) :
    combENorm (finiteSubsets ℕ) x ≤ 2 * combENorm oddEvenFamily x := by
  classical
  rw [combENorm_eq_iSup_of_forall_finite (fun _ hF ↦ mem_finiteSubsets_iff.mp hF)]
  refine iSup₂_le fun F _ ↦ ?_
  let F_odd := F.filter Odd
  let F_even := F.filter Even
  have hodd_mem : (F_odd : Set ℕ) ∈ oddEvenFamily :=
    ⟨mem_finiteSubsets_iff.mpr F_odd.finite_toSet,
      Or.inl fun k hk ↦ (Finset.mem_filter.mp hk).2⟩
  have heven_mem : (F_even : Set ℕ) ∈ oddEvenFamily :=
    ⟨mem_finiteSubsets_iff.mpr F_even.finite_toSet,
      Or.inr fun k hk ↦ (Finset.mem_filter.mp hk).2⟩
  have hsplit : ∑ k ∈ F, |x k| ≤ (∑ k ∈ F_odd, |x k|) + ∑ k ∈ F_even, |x k| := by
    have hdisj : Disjoint F_odd F_even := Finset.disjoint_left.mpr fun k hk1 hk2 ↦
      (Nat.not_odd_iff_even.mpr (Finset.mem_filter.mp hk2).2) (Finset.mem_filter.mp hk1).2
    have hunion : F_odd ∪ F_even = F := by
      ext k
      simp only [F_odd, F_even, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h ↦ h.elim And.left And.left, fun hk ↦
        (Nat.even_or_odd k).symm.imp (fun ho ↦ ⟨hk, ho⟩) (fun he ↦ ⟨hk, he⟩)⟩
    rw [← Finset.sum_union hdisj, hunion]
  have hle_odd : ENNReal.ofReal (∑ k ∈ F_odd, |x k|) ≤ combENorm oddEvenFamily x := by
    rw [combENorm_eq_iSup_of_forall_finite (fun _ hG ↦ IsFHC.finite hG)]
    exact le_iSup₂_of_le F_odd hodd_mem le_rfl
  have hle_even : ENNReal.ofReal (∑ k ∈ F_even, |x k|) ≤ combENorm oddEvenFamily x := by
    rw [combENorm_eq_iSup_of_forall_finite (fun _ hG ↦ IsFHC.finite hG)]
    exact le_iSup₂_of_le F_even heven_mem le_rfl
  calc ENNReal.ofReal (∑ k ∈ F, |x k|)
      ≤ ENNReal.ofReal ((∑ k ∈ F_odd, |x k|) + ∑ k ∈ F_even, |x k|) :=
        ENNReal.ofReal_le_ofReal hsplit
    _ = ENNReal.ofReal (∑ k ∈ F_odd, |x k|) + ENNReal.ofReal (∑ k ∈ F_even, |x k|) :=
        ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    _ ≤ combENorm oddEvenFamily x + combENorm oddEvenFamily x := add_le_add hle_odd hle_even
    _ = 2 * combENorm oddEvenFamily x := (two_mul _).symm

theorem combENorm_oddEvenPairFamily_le_two_mul (x : ℕ → ℝ) :
    combENorm oddEvenPairFamily x ≤ 2 * combENorm oddEvenFamily x :=
  (combENorm_mono_family (fun _ hF ↦ mem_finiteSubsets_iff.mpr (IsFHC.finite hF)) x).trans
    (combENorm_finiteSubsets_le_two_mul_oddEvenFamily x)

end Perfectness

/-! ### 4. Remark 3.5: Ellentuck topology and everywhere perfectness (`ZOO-fin.tex:430–440`) -/

section EllentuckRemark

/-- Product basic open set $[E, n] = \{B \subseteq \mathbb{N} : B \cap \{0, \dots, n - 1\} = E\}$
(`ZOO-fin.tex:433`, $0$-indexed on $\mathbb{N}$). -/
def cantorBasicOpen (E : Set ℕ) (n : ℕ) : Set (Set ℕ) :=
  {B : Set ℕ | B ∩ {k : ℕ | k < n} = E}

theorem cantorBasicOpen_def (E : Set ℕ) (n : ℕ) :
    cantorBasicOpen E n = {B : Set ℕ | B ∩ {k : ℕ | k < n} = E} := by rfl

/-- Basic open set $\langle E, n, H \rangle = \{B \in [\mathbb{N}]^\infty :
E \subseteq B \subseteq E \cup H\}$ of the Ellentuck topology on $[\mathbb{N}]^\infty$
(`ZOO-fin.tex:432`). -/
def ellentuckBasic (E : Set ℕ) (_n : ℕ) (H : Set ℕ) : Set (Set ℕ) :=
  {B ∈ infiniteSubsets ℕ | E ⊆ B ∧ B ⊆ E ∪ H}

theorem ellentuckBasic_def (E : Set ℕ) (n : ℕ) (H : Set ℕ) :
    ellentuckBasic E n H = {B ∈ infiniteSubsets ℕ | E ⊆ B ∧ B ⊆ E ∪ H} := by rfl

/-- Relation $[E, n] \cap [\mathbb{N}]^\infty = \langle E, n, [n, \infty) \rangle$ showing that
the Ellentuck topology refines the subspace topology on $[\mathbb{N}]^\infty$
(`ZOO-fin.tex:433`). -/
theorem cantorBasicOpen_inter_infiniteSubsets_eq_ellentuckBasic {E : Set ℕ} {n : ℕ}
    (hE : E ⊆ {k : ℕ | k < n}) :
    cantorBasicOpen E n ∩ infiniteSubsets ℕ = ellentuckBasic E n {k : ℕ | n ≤ k} := by
  ext B
  rw [cantorBasicOpen_def, ellentuckBasic_def]
  change (B ∩ {k : ℕ | k < n} = E ∧ B ∈ infiniteSubsets ℕ) ↔
    B ∈ infiniteSubsets ℕ ∧ E ⊆ B ∧ B ⊆ E ∪ {k : ℕ | n ≤ k}
  refine ⟨fun ⟨hEq, hBinf⟩ ↦ ⟨hBinf, hEq ▸ inter_subset_left, fun k hkB ↦ ?_⟩,
    fun ⟨hBinf, hEB, hBsub⟩ ↦ ⟨Subset.antisymm (fun k ⟨hkB, hkn⟩ ↦ ?_)
      (subset_inter hEB hE), hBinf⟩⟩
  · by_cases hkn : k < n
    · exact Or.inl (hEq ▸ ⟨hkB, hkn⟩)
    · exact Or.inr (show n ≤ k from not_lt.mp hkn)
  · rcases hBsub hkB with hkE | hnk
    · exact hkE
    · have h1 : n ≤ k := hnk; have h2 : k < n := hkn; omega

/-- **Ellentuck-perfectness dichotomy (`ZOO-fin.tex:435`)**: for every $\mathcal{F} \in
\mathrm{FHC}(\mathbb{N})$, $\overline{\mathcal{F}} \cap [\mathbb{N}]^\infty$ is either empty or
has no isolated points with respect to basic Ellentuck neighborhoods. -/
theorem cantorClosure_inter_infiniteSubsets_empty_or_ellentuckPerfect
    (ℱ : Set (Set ℕ)) [IsFHC ℱ] :
    cantorClosure ℱ ∩ infiniteSubsets ℕ = ∅ ∨
      ((cantorClosure ℱ ∩ infiniteSubsets ℕ).Nonempty ∧
        ∀ (E : Set ℕ) (n : ℕ) (H : Set ℕ), E ⊆ {k : ℕ | k < n} → H ⊆ {k : ℕ | n ≤ k} →
          H.Infinite → ∀ A ∈ ellentuckBasic E n H ∩ cantorClosure ℱ,
            ∃ A' ∈ ellentuckBasic E n H ∩ cantorClosure ℱ, A' ≠ A) := by
  rcases (cantorClosure ℱ ∩ infiniteSubsets ℕ).eq_empty_or_nonempty with hempty | hne
  · exact Or.inl hempty
  · refine Or.inr ⟨hne, fun E n H hE _ _ A ⟨hA_ell, hAcl⟩ ↦ ?_⟩
    rw [ellentuckBasic_def] at hA_ell
    rcases hA_ell with ⟨hAinf, hEA, hAEH⟩
    have hEfin : E.Finite := (finite_lt_nat n).subset hE
    obtain ⟨k, hkA, hkE⟩ := ((mem_infiniteSubsets_iff.mp hAinf).sdiff hEfin).nonempty
    refine ⟨A \ {k}, ⟨?_, IsHereditary.subset_mem sdiff_subset hAcl⟩,
      fun heq ↦ (heq ▸ hkA).2 (mem_singleton k)⟩
    rw [ellentuckBasic_def]
    exact ⟨mem_infiniteSubsets_iff.mpr ((mem_infiniteSubsets_iff.mp hAinf).sdiff
      (finite_singleton k)),
      fun j hjE ↦ ⟨hEA hjE, fun hjk ↦ hkE ((mem_singleton_iff.mp hjk) ▸ hjE)⟩,
      sdiff_subset.trans hAEH⟩

/-- **Product basic-open characterization of perfectness (`ZOO-fin.tex:435–436`)**: a closed
hereditary family $\mathcal{C} \subseteq \mathcal{P}(\mathbb{N})$ is perfect in
$\mathcal{P}(\mathbb{N})$ iff every basic open $[E, n]$ with $E \in \mathcal{C}$ meets
$[\mathbb{N}]^\infty \cap \mathcal{C}$. -/
theorem isCantorPerfect_iff_forall_cantorBasicOpen {𝒞 : Set (Set ℕ)} (hcl : IsCantorClosed 𝒞)
    [IsHereditary 𝒞] :
    IsCantorPerfect 𝒞 ↔
      ∀ (E : Set ℕ) (n : ℕ), E ⊆ {k : ℕ | k < n} → E ∈ 𝒞 →
        (cantorBasicOpen E n ∩ infiniteSubsets ℕ ∩ 𝒞).Nonempty := by
  classical
  have hcl_eq : cantorClosure 𝒞 = 𝒞 := isCantorClosed_iff_cantorClosure_eq.mp hcl
  rw [isCantorPerfect_def]
  refine ⟨fun hperf E n hEn hE ↦ ?_, fun hbasic ↦ ⟨isCantorClosed_iff.mp hcl, ?_⟩⟩
  · by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    let 𝒮 : Set (Set ℕ) := cantorBasicOpen E n ∩ 𝒞
    have hall_fin : ∀ B ∈ 𝒮, B.Finite := fun B ⟨hBE, hB𝒞⟩ ↦ by
      by_contra hBinf
      have hmem : B ∈ cantorBasicOpen E n ∩ infiniteSubsets ℕ ∩ 𝒞 :=
        ⟨⟨hBE, mem_infiniteSubsets_iff.mpr hBinf⟩, hB𝒞⟩
      rw [hempty] at hmem; exact hmem
    have hex_max : ∃ M ∈ 𝒮, ∀ B ∈ 𝒮, M ⊆ B → B = M := by
      by_contra hnomax
      push Not at hnomax
      have hstep : ∀ S : 𝒮, ∃ T : 𝒮, S.1 ⊂ T.1 := fun ⟨B, hB⟩ ↦ by
        obtain ⟨C, hC, hBC, hne⟩ := hnomax B hB
        exact ⟨⟨C, hC⟩, ssubset_iff_subset_ne.mpr ⟨hBC, hne.symm⟩⟩
      choose next hnext using hstep
      have hE𝒮 : E ∈ 𝒮 := ⟨by rw [cantorBasicOpen_def]; exact inter_eq_left.mpr hEn, hE⟩
      let ch : ℕ → 𝒮 := fun m ↦ Nat.rec ⟨E, hE𝒮⟩ (fun _ prev ↦ next prev) m
      have hmono : StrictMono (fun m ↦ (ch m).1) :=
        strictMono_nat_of_lt_succ fun m ↦ hnext (ch m)
      let U : Set ℕ := ⋃ m : ℕ, (ch m).1
      have hU_𝒞 : U ∈ 𝒞 := by
        rw [← hcl_eq]
        refine mem_cantorClosure_iff_finset.mpr fun I ↦ ?_
        let I_in : Finset ℕ := I.filter (· ∈ U)
        have hmem_U : ∀ z : I_in, ∃ m : ℕ, z.1 ∈ (ch m).1 := fun z ↦
          mem_iUnion.mp (Finset.mem_filter.mp z.2).2
        choose idx hidx using hmem_U
        let N : ℕ := I_in.attach.sup idx
        refine ⟨(ch N).1, (ch N).2.2, fun k hkI ↦ ⟨fun hk ↦ mem_iUnion.mpr ⟨N, hk⟩, fun hkU ↦ ?_⟩⟩
        let z : I_in := ⟨k, Finset.mem_filter.mpr ⟨hkI, hkU⟩⟩
        exact hmono.monotone (Finset.le_sup (f := idx) (Finset.mem_attach _ z)) (hidx z)
      have hU_basic : U ∈ cantorBasicOpen E n := by
        rw [cantorBasicOpen_def]
        change U ∩ {k : ℕ | k < n} = E
        ext k
        refine ⟨fun ⟨hkU, hkn⟩ ↦ ?_, fun hkE ↦ ⟨mem_iUnion.mpr ⟨0, hkE⟩, hEn hkE⟩⟩
        rcases mem_iUnion.mp hkU with ⟨m, hkm⟩
        have hkm' : k ∈ (ch m).1 ∩ {j : ℕ | j < n} := ⟨hkm, hkn⟩
        have heq_m : (ch m).1 ∩ {j : ℕ | j < n} = E := (ch m).2.1
        rwa [heq_m] at hkm'
      have hU_fin : U.Finite := hall_fin U ⟨hU_basic, hU_𝒞⟩
      choose el hel_in hel_out using fun m ↦ exists_of_ssubset (hmono (Nat.lt_succ_self m))
      have hinj : Function.Injective el := fun i j hij ↦ by
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · exfalso
          exact hel_out j (hij ▸ hmono.monotone (Nat.succ_le_of_lt hlt) (hel_in i))
        · rfl
        · exfalso
          exact hel_out i (hij.symm ▸ hmono.monotone (Nat.succ_le_of_lt hgt) (hel_in j))
      exact (infinite_of_injective_forall_mem hinj
        fun m ↦ mem_iUnion.mpr ⟨m + 1, hel_in m⟩) hU_fin
    obtain ⟨M, ⟨hME, hM𝒞⟩, hMmax⟩ := hex_max
    have hME_eq : M ∩ {k : ℕ | k < n} = E := hME
    have hMfin : M.Finite := hall_fin M ⟨hME, hM𝒞⟩
    let V : Set (ℕ → Bool) :=
      (⋂ k ∈ {j : ℕ | j < n}, (fun y : ℕ → Bool ↦ y k) ⁻¹' {setToCantor E k}) ∩
      (⋂ k ∈ M, (fun y : ℕ → Bool ↦ y k) ⁻¹' {true})
    have hVo : IsOpen V :=
      ((finite_lt_nat n).isOpen_biInter fun k _ ↦
        (isOpen_discrete _).preimage (continuous_apply k)).inter
      (hMfin.isOpen_biInter fun k _ ↦
        (isOpen_discrete _).preimage (continuous_apply k))
    have hMV : setToCantor M ∈ V := ⟨mem_iInter₂.mpr fun k hkn ↦ by
      change setToCantor M k = setToCantor E k
      refine Bool.eq_iff_iff.mpr ((setToCantor_apply_eq_true_iff M k).trans ?_)
      rw [← hME_eq]
      exact ⟨fun hkM ↦ (setToCantor_apply_eq_true_iff _ k).mpr ⟨hkM, hkn⟩,
        fun h ↦ ((setToCantor_apply_eq_true_iff _ k).mp h).1⟩,
      mem_iInter₂.mpr fun k hkM ↦ (setToCantor_apply_eq_true_iff M k).mpr hkM⟩
    obtain ⟨_, ⟨⟨hy1, hy2⟩, B, hB𝒞, rfl⟩, hne⟩ :=
      preperfect_iff_nhds.mp hperf.2 (setToCantor M) (mem_image_of_mem _ hM𝒞) V (hVo.mem_nhds hMV)
    have hBE : B ∈ cantorBasicOpen E n := by
      rw [cantorBasicOpen_def]
      change B ∩ {k : ℕ | k < n} = E
      ext k
      refine ⟨fun ⟨hkB, hkn⟩ ↦ ?_, fun hkE ↦ ⟨?_, hEn hkE⟩⟩
      · have heq : setToCantor B k = setToCantor E k := mem_iInter₂.mp hy1 k hkn
        exact (setToCantor_apply_eq_true_iff E k).mp
          (heq ▸ (setToCantor_apply_eq_true_iff B k).mpr hkB)
      · have heq : setToCantor B k = setToCantor E k := mem_iInter₂.mp hy1 k (hEn hkE)
        exact (setToCantor_apply_eq_true_iff B k).mp
          (heq.symm ▸ (setToCantor_apply_eq_true_iff E k).mpr hkE)
    have hMB : M ⊆ B := fun k hkM ↦
      (setToCantor_apply_eq_true_iff B k).mp (mem_iInter₂.mp hy2 k hkM)
    exact hne (congrArg setToCantor (hMmax B ⟨hBE, hB𝒞⟩ hMB))
  · rw [preperfect_iff_nhds]
    rintro _ ⟨B, hB, rfl⟩ U hU
    rw [nhds_pi, Filter.mem_pi'] at hU
    obtain ⟨I, t, ht, hsub⟩ := hU
    let n : ℕ := I.sup (fun m : ℕ ↦ m) + 1
    have hI_lt : ∀ k ∈ I, k < n := fun k hk ↦
      Nat.lt_succ_of_le (Finset.le_sup (f := fun m : ℕ ↦ m) hk)
    let E : Set ℕ := B ∩ {k : ℕ | k < n}
    have hE_mem : E ∈ 𝒞 := IsHereditary.subset_mem inter_subset_left hB
    obtain ⟨A, ⟨hAE, hAinf⟩, hA𝒞⟩ := hbasic E n inter_subset_right hE_mem
    have hAE_eq : A ∩ {k : ℕ | k < n} = E := hAE
    by_cases hAB : A = B
    · subst hAB
      obtain ⟨k, hkA, hkn⟩ :=
        ((mem_infiniteSubsets_iff.mp hAinf).sdiff (finite_lt_nat n)).nonempty
      let A' : Set ℕ := A \ {k}
      have hA'_U : setToCantor A' ∈ U := hsub fun j hjI ↦ by
        have hjk : j ≠ k := fun h ↦ hkn (h ▸ hI_lt j hjI)
        have heq : setToCantor A' j = setToCantor A j :=
          Bool.eq_iff_iff.mpr ((setToCantor_apply_eq_true_iff A' j).trans
            ⟨fun h ↦ (setToCantor_apply_eq_true_iff A j).mpr h.1,
             fun h ↦ ⟨(setToCantor_apply_eq_true_iff A j).mp h, mem_singleton_iff.not.mpr hjk⟩⟩)
        rw [heq]; exact mem_of_mem_nhds (ht j)
      exact ⟨setToCantor A', ⟨hA'_U, mem_image_of_mem _ (IsHereditary.subset_mem sdiff_subset hA𝒞)⟩,
        fun heq ↦ (setToCantor.injective heq ▸ hkA).2 (mem_singleton k)⟩
    · have hA_U : setToCantor A ∈ U := hsub fun j hjI ↦ by
        have hjlt : j < n := hI_lt j hjI
        have heq : setToCantor A j = setToCantor B j := by
          refine Bool.eq_iff_iff.mpr ((setToCantor_apply_eq_true_iff A j).trans ?_)
          have hiff : j ∈ A ↔ j ∈ B := by
            refine ⟨fun hjA ↦ ?_, fun hjB ↦ ?_⟩
            · have hjE : j ∈ E := by rw [← hAE_eq]; exact ⟨hjA, hjlt⟩
              exact hjE.1
            · have hjE : j ∈ A ∩ {k : ℕ | k < n} := by rw [hAE_eq]; exact ⟨hjB, hjlt⟩
              exact hjE.1
          exact hiff.trans (setToCantor_apply_eq_true_iff B j).symm
        rw [heq]; exact mem_of_mem_nhds (ht j)
      exact ⟨setToCantor A, ⟨hA_U, mem_image_of_mem _ hA𝒞⟩,
        fun heq ↦ hAB (setToCantor.injective heq)⟩

/-- **Ellentuck characterization of everywhere perfectness (`ZOO-fin.tex:438–439`)**: for
$\mathcal{F} \in \mathrm{FHC}(\mathbb{N})$ and $\mathcal{C} = \overline{\mathcal{F}}$, $\mathcal{F}$
is everywhere perfect iff every basic Ellentuck set $\langle E, n, H \rangle$ with
$E \in \overline{\mathcal{F}}$ satisfies
$\langle E, n, H \rangle \cap [\mathbb{N}]^\infty \cap \overline{\mathcal{F}} \ne \emptyset$. -/
theorem isEverywherePerfect_iff_ellentuck (ℱ : Set (Set ℕ)) [IsFHC ℱ] :
    IsEverywherePerfect ℱ ↔
      ∀ (E : Set ℕ) (n : ℕ) (H : Set ℕ),
        E ⊆ {k : ℕ | k < n} → H ⊆ {k : ℕ | n ≤ k} → H.Infinite →
        E ∈ cantorClosure ℱ →
        (ellentuckBasic E n H ∩ infiniteSubsets ℕ ∩ cantorClosure ℱ).Nonempty := by
  rw [isEverywherePerfect_iff]
  refine ⟨fun hew E n H hEn _ hHinf hEcl ↦ ?_, fun hell H hH F hF hFH ↦ ?_⟩
  · have hE_ℱ : E ∈ ℱ :=
      (mem_cantorClosure_iff_forall_finite_subset.mp hEcl) E Subset.rfl
        ((finite_lt_nat n).subset hEn)
    obtain ⟨A, ⟨hAcl, hAinf⟩, hEA, hAEH⟩ :=
      hew (E ∪ H) (mem_infiniteSubsets_iff.mpr (hHinf.mono subset_union_right)) E hE_ℱ
        subset_union_left
    exact ⟨A, ⟨⟨hAinf, hEA, hAEH⟩, hAinf⟩, hAcl⟩
  · have hFfin : F.Finite := IsFHC.finite hF
    let n : ℕ := hFfin.toFinset.sup (fun m : ℕ ↦ m) + 1
    have hFn : F ⊆ {k : ℕ | k < n} := fun k hk ↦
      Nat.lt_succ_of_le (Finset.le_sup (f := fun m : ℕ ↦ m) (hFfin.mem_toFinset.mpr hk))
    let H' : Set ℕ := H \ {k : ℕ | k < n}
    have hH'n : H' ⊆ {k : ℕ | n ≤ k} := fun k hk ↦ show n ≤ k from not_lt.mp hk.2
    have hH'inf : H'.Infinite := (mem_infiniteSubsets_iff.mp hH).sdiff (finite_lt_nat n)
    obtain ⟨A, ⟨hA_ell, -⟩, hAcl⟩ :=
      hell F n H' hFn hH'n hH'inf (subset_cantorClosure ℱ hF)
    rw [ellentuckBasic_def] at hA_ell
    rcases hA_ell with ⟨hAinf, hFA, hAFH'⟩
    exact ⟨A, ⟨hAcl, hAinf⟩, hFA, hAFH'.trans (union_subset hFH sdiff_subset)⟩

end EllentuckRemark

end Papers.arxiv_2404_01733
