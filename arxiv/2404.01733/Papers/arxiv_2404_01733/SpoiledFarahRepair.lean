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

public import Papers.arxiv_2404_01733.RapidFarahSaturation
public import Papers.arxiv_2404_01733.SchreierIntervalFarah

/-!
# Zoo-Cell Sharp Repair for Example 4.8 (`spoiledFarahZooWitness`)

In Example 4.8 (`ZOO-fin.tex:542`, diagram on `ZOO-fin.tex:446`), $\mathrm{iFh}$ was placed in the
zoo region of everywhere-perfect families satisfying $(U_{\neg c_0})$, failing $(U_S)$, and having
$c_0 \hookrightarrow X_{\mathcal{F}}$; however, $\mathrm{iFh}$ actually fails $(U_{\neg c_0})$ along
thinned dyadic blocks (`not_hasUniformNoC0_intervalFarahFamilyNat` in `IntervalFarah.lean`).

This module constructs a genuine inhabitant `spoiledFarahZooWitness` of that exact zoo region under
standard Lean axioms by gluing $\mathrm{rFh}$ on the even integers with Example 4.10
(`s1InS2IntervalFarah`) on the odd integers (`spoiledFarahZooWitness_properties`).

## Main declarations

- `Papers.arxiv_2404_01733.evenOddGlueFamily`
- `Papers.arxiv_2404_01733.rapidFarahFamilyNat`,
  `Papers.arxiv_2404_01733.isEverywherePerfect_rapidFarahFamilyNat`,
  `Papers.arxiv_2404_01733.hasUniformNoC0_rapidFarahFamilyNat`,
  `Papers.arxiv_2404_01733.not_hasUniformSchur_rapidFarahFamilyNat`
- `Papers.arxiv_2404_01733.spoiledFarahZooWitness`,
  `Papers.arxiv_2404_01733.spoiledFarahZooWitness_properties`
-/

public section

noncomputable section

namespace Papers.arxiv_2404_01733

open Filter Function Set Topology
open scoped BigOperators ENNReal NNReal lp ZeroAtInfty

section SpoiledFarahZooRepair

/-- Doubling embedding $k \mapsto 2k$. -/
def dblNat (k : ℕ) : ℕ := 2 * k

/-- Odd-index embedding $k \mapsto 2k + 1$. -/
def oddNat (k : ℕ) : ℕ := 2 * k + 1

private theorem dblNat_injective : Injective dblNat := fun _ _ h ↦ by
  dsimp [dblNat] at h; omega

private theorem oddNat_injective : Injective oddNat := fun _ _ h ↦ by
  dsimp [oddNat] at h; omega

private theorem dblNat_ne_oddNat (j k : ℕ) : dblNat j ≠ oddNat k := by
  dsimp [dblNat, oddNat]; omega

/-- Even/odd product family gluing $\mathcal{F}_0$ on $\{2k\}$ and $\mathcal{F}_1$ on
$\{2k + 1\}$. -/
def evenOddGlueFamily (ℱ₀ ℱ₁ : Set (Set ℕ)) : Set (Set ℕ) :=
  {F ∈ finiteSubsets ℕ | dblNat ⁻¹' F ∈ ℱ₀ ∧ oddNat ⁻¹' F ∈ ℱ₁}

theorem evenOddGlueFamily_def (ℱ₀ ℱ₁ : Set (Set ℕ)) :
    evenOddGlueFamily ℱ₀ ℱ₁ =
      {F ∈ finiteSubsets ℕ | dblNat ⁻¹' F ∈ ℱ₀ ∧ oddNat ⁻¹' F ∈ ℱ₁} := by rfl

@[simp]
theorem mem_evenOddGlueFamily_iff {ℱ₀ ℱ₁ : Set (Set ℕ)} {F : Set ℕ} :
    F ∈ evenOddGlueFamily ℱ₀ ℱ₁ ↔
      F.Finite ∧ dblNat ⁻¹' F ∈ ℱ₀ ∧ oddNat ⁻¹' F ∈ ℱ₁ := by
  rw [evenOddGlueFamily_def]
  change (F ∈ finiteSubsets ℕ ∧ _) ↔ _
  rw [mem_finiteSubsets_iff]

instance instIsFHCEvenOddGlueFamily (ℱ₀ ℱ₁ : Set (Set ℕ)) [IsFHC ℱ₀] [IsFHC ℱ₁] :
    IsFHC (evenOddGlueFamily ℱ₀ ℱ₁) where
  subset_mem _ _ hAB hB := by
    rcases mem_evenOddGlueFamily_iff.mp hB with ⟨hfin, h₀, h₁⟩
    exact mem_evenOddGlueFamily_iff.mpr ⟨hfin.subset hAB,
      IsHereditary.subset_mem (preimage_mono hAB) h₀,
      IsHereditary.subset_mem (preimage_mono hAB) h₁⟩
  empty_mem := mem_evenOddGlueFamily_iff.mpr ⟨finite_empty, IsFHC.empty_mem, IsFHC.empty_mem⟩
  covers n := ⟨{n}, mem_evenOddGlueFamily_iff.mpr ⟨finite_singleton n, by
    by_cases h : ∃ k, dblNat k = n
    · rcases h with ⟨k, rfl⟩
      have heq : dblNat ⁻¹' ({dblNat k} : Set ℕ) = {k} := by
        ext j; simp [dblNat_injective.eq_iff]
      rw [heq]; exact singleton_mem_fhc ℱ₀ k
    · have heq : dblNat ⁻¹' ({n} : Set ℕ) = ∅ := by
        ext j; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
        exact fun hj ↦ h ⟨j, hj⟩
      rw [heq]; exact IsFHC.empty_mem,
    by
    by_cases h : ∃ k, oddNat k = n
    · rcases h with ⟨k, rfl⟩
      have heq : oddNat ⁻¹' ({oddNat k} : Set ℕ) = {k} := by
        ext j; simp [oddNat_injective.eq_iff]
      rw [heq]; exact singleton_mem_fhc ℱ₁ k
    · have heq : oddNat ⁻¹' ({n} : Set ℕ) = ∅ := by
        ext j; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
        exact fun hj ↦ h ⟨j, hj⟩
      rw [heq]; exact IsFHC.empty_mem⟩, mem_singleton n⟩
  finite _ hF := (mem_evenOddGlueFamily_iff.mp hF).1

theorem cantorClosure_evenOddGlueFamily (ℱ₀ ℱ₁ : Set (Set ℕ)) [IsFHC ℱ₀] [IsFHC ℱ₁] :
    cantorClosure (evenOddGlueFamily ℱ₀ ℱ₁) =
      {A : Set ℕ | dblNat ⁻¹' A ∈ cantorClosure ℱ₀ ∧ oddNat ⁻¹' A ∈ cantorClosure ℱ₁} := by
  ext A
  simp only [mem_cantorClosure_iff_forall_finite_subset]
  change (∀ F ⊆ A, F.Finite → F ∈ evenOddGlueFamily ℱ₀ ℱ₁) ↔
    (∀ E ⊆ dblNat ⁻¹' A, E.Finite → E ∈ ℱ₀) ∧ (∀ E ⊆ oddNat ⁻¹' A, E.Finite → E ∈ ℱ₁)
  refine ⟨fun hA ↦ ⟨fun E hEA hEfin ↦ ?_, fun E hEA hEfin ↦ ?_⟩,
    fun ⟨h₀, h₁⟩ F hFA hFfin ↦ mem_evenOddGlueFamily_iff.mpr
      ⟨hFfin, h₀ _ (preimage_mono hFA) (hFfin.preimage dblNat_injective.injOn),
        h₁ _ (preimage_mono hFA) (hFfin.preimage oddNat_injective.injOn)⟩⟩
  · have hmem := hA (dblNat '' E) (image_subset_iff.mpr hEA) (hEfin.image _)
    have hpre : dblNat ⁻¹' (dblNat '' E) = E := dblNat_injective.preimage_image E
    rw [← hpre]; exact (mem_evenOddGlueFamily_iff.mp hmem).2.1
  · have hmem := hA (oddNat '' E) (image_subset_iff.mpr hEA) (hEfin.image _)
    have hpre : oddNat ⁻¹' (oddNat '' E) = E := oddNat_injective.preimage_image E
    rw [← hpre]; exact (mem_evenOddGlueFamily_iff.mp hmem).2.2

private theorem set_eq_dbl_union_odd (S : Set ℕ) :
    S = dblNat '' (dblNat ⁻¹' S) ∪ oddNat '' (oddNat ⁻¹' S) := by
  ext n
  simp only [mem_union, mem_image, mem_preimage]
  refine ⟨fun hn ↦ ?_, fun h ↦ h.elim (fun ⟨_, hk, hkn⟩ ↦ hkn ▸ hk)
    (fun ⟨_, hk, hkn⟩ ↦ hkn ▸ hk)⟩
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2 : k + k = dblNat k := by dsimp [dblNat]; omega
    exact Or.inl ⟨k, h2 ▸ hn, h2.symm⟩
  · exact Or.inr ⟨k, hn, rfl⟩

theorem isEverywherePerfect_evenOddGlueFamily {ℱ₀ ℱ₁ : Set (Set ℕ)} [IsFHC ℱ₀] [IsFHC ℱ₁]
    (h₀ : IsEverywherePerfect ℱ₀) (h₁ : IsEverywherePerfect ℱ₁) :
    IsEverywherePerfect (evenOddGlueFamily ℱ₀ ℱ₁) := by
  rw [isEverywherePerfect_iff]
  intro H hH F hF hFH
  rcases mem_evenOddGlueFamily_iff.mp hF with ⟨_, hF₀, hF₁⟩
  have hF_sub_union (B₀ B₁ : Set ℕ) (hsub₀ : dblNat ⁻¹' F ⊆ B₀) (hsub₁ : oddNat ⁻¹' F ⊆ B₁) :
      F ⊆ dblNat '' B₀ ∪ oddNat '' B₁ := by
    rw [set_eq_dbl_union_odd F]
    exact union_subset_union (image_mono hsub₀) (image_mono hsub₁)
  by_cases hinf₀ : (dblNat ⁻¹' H).Infinite
  · obtain ⟨B₀, ⟨hB₀_cl, hB₀_inf⟩, hFB₀, hB₀H⟩ :=
      (isEverywherePerfect_iff ℱ₀).mp h₀ _ (mem_infiniteSubsets_iff.mpr hinf₀)
        _ hF₀ (preimage_mono hFH)
    let A := dblNat '' B₀ ∪ oddNat '' (oddNat ⁻¹' F)
    refine ⟨A, ⟨?_, ?_⟩, hF_sub_union B₀ _ hFB₀ Subset.rfl,
      union_subset (image_subset_iff.mpr hB₀H) (image_subset_iff.mpr (preimage_mono hFH))⟩
    · rw [cantorClosure_evenOddGlueFamily]
      have hp0 : dblNat ⁻¹' A = B₀ := by
        ext k; simp only [A, mem_preimage, mem_union, mem_image, dblNat_injective.eq_iff]
        exact ⟨fun h ↦ h.elim (fun ⟨j, hj, hjk⟩ ↦ hjk ▸ hj)
          (fun ⟨j, _, hjk⟩ ↦ (dblNat_ne_oddNat k j hjk.symm).elim), fun hk ↦ Or.inl ⟨k, hk, rfl⟩⟩
      have hp1 : oddNat ⁻¹' A = oddNat ⁻¹' F := by
        ext k; simp only [A, mem_preimage, mem_union, mem_image, oddNat_injective.eq_iff]
        exact ⟨fun h ↦ h.elim (fun ⟨j, _, hjk⟩ ↦ (dblNat_ne_oddNat j k hjk).elim)
          (fun ⟨j, hj, hjk⟩ ↦ hjk ▸ hj), fun hk ↦ Or.inr ⟨k, hk, rfl⟩⟩
      change dblNat ⁻¹' A ∈ cantorClosure ℱ₀ ∧ oddNat ⁻¹' A ∈ cantorClosure ℱ₁
      rw [hp0, hp1]
      exact ⟨hB₀_cl, subset_cantorClosure ℱ₁ hF₁⟩
    · exact mem_infiniteSubsets_iff.mpr
        (((mem_infiniteSubsets_iff.mp hB₀_inf).image dblNat_injective.injOn).mono
          subset_union_left)
  · have hinf₁ : (oddNat ⁻¹' H).Infinite := fun hfin₁ ↦
      (mem_infiniteSubsets_iff.mp hH) ((set_eq_dbl_union_odd H) ▸
        ((not_infinite.mp hinf₀).image _).union (hfin₁.image _))
    obtain ⟨B₁, ⟨hB₁_cl, hB₁_inf⟩, hFB₁, hB₁H⟩ :=
      (isEverywherePerfect_iff ℱ₁).mp h₁ _ (mem_infiniteSubsets_iff.mpr hinf₁)
        _ hF₁ (preimage_mono hFH)
    let A := dblNat '' (dblNat ⁻¹' F) ∪ oddNat '' B₁
    refine ⟨A, ⟨?_, ?_⟩, hF_sub_union _ B₁ Subset.rfl hFB₁,
      union_subset (image_subset_iff.mpr (preimage_mono hFH)) (image_subset_iff.mpr hB₁H)⟩
    · rw [cantorClosure_evenOddGlueFamily]
      have hp0 : dblNat ⁻¹' A = dblNat ⁻¹' F := by
        ext k; simp only [A, mem_preimage, mem_union, mem_image, dblNat_injective.eq_iff]
        exact ⟨fun h ↦ h.elim (fun ⟨j, hj, hjk⟩ ↦ hjk ▸ hj)
          (fun ⟨j, _, hjk⟩ ↦ (dblNat_ne_oddNat k j hjk.symm).elim), fun hk ↦ Or.inl ⟨k, hk, rfl⟩⟩
      have hp1 : oddNat ⁻¹' A = B₁ := by
        ext k; simp only [A, mem_preimage, mem_union, mem_image, oddNat_injective.eq_iff]
        exact ⟨fun h ↦ h.elim (fun ⟨j, _, hjk⟩ ↦ (dblNat_ne_oddNat j k hjk).elim)
          (fun ⟨j, hj, hjk⟩ ↦ hjk ▸ hj), fun hk ↦ Or.inr ⟨k, hk, rfl⟩⟩
      change dblNat ⁻¹' A ∈ cantorClosure ℱ₀ ∧ oddNat ⁻¹' A ∈ cantorClosure ℱ₁
      rw [hp0, hp1]
      exact ⟨subset_cantorClosure ℱ₀ hF₀, hB₁_cl⟩
    · exact mem_infiniteSubsets_iff.mpr
        (((mem_infiniteSubsets_iff.mp hB₁_inf).image oddNat_injective.injOn).mono
          subset_union_right)

theorem hasUniformNoC0_evenOddGlueFamily {ℱ₀ ℱ₁ : Set (Set ℕ)} [IsFHC ℱ₀] [IsFHC ℱ₁]
    (h₀ : HasUniformNoC0 ℱ₀) (h₁ : HasUniformNoC0 ℱ₁) :
    HasUniformNoC0 (evenOddGlueFamily ℱ₀ ℱ₁) := by
  rw [hasUniformNoC0_def] at h₀ h₁ ⊢
  intro F hFdisj hFmem
  let E₀ (n : ℕ) : Set ℕ := dblNat ⁻¹' F n
  let E₁ (n : ℕ) : Set ℕ := oddNat ⁻¹' F n
  have hsum_card (n : ℕ) : (F n).ncard = (E₀ n).ncard + (E₁ n).ncard := by
    have hd : Disjoint (dblNat '' E₀ n) (oddNat '' E₁ n) :=
      disjoint_left.mpr fun _ ⟨_, _, h1⟩ ⟨_, _, h2⟩ ↦ dblNat_ne_oddNat _ _ (h1.trans h2.symm)
    conv_lhs => rw [set_eq_dbl_union_odd (F n)]
    rw [ncard_union_eq hd ((IsFHC.finite (mem_evenOddGlueFamily_iff.mp (hFmem n).1).2.1).image _)
      ((IsFHC.finite (mem_evenOddGlueFamily_iff.mp (hFmem n).1).2.2).image _),
      ncard_image_of_injective _ dblNat_injective,
      ncard_image_of_injective _ oddNat_injective]
  have hor_all (n : ℕ) : (F n).ncard ≤ 2 * (E₀ n).ncard ∨ (F n).ncard ≤ 2 * (E₁ n).ncard := by
    have := hsum_card n; omega
  have hfreq_or : (∃ᶠ n in atTop, (F n).ncard ≤ 2 * (E₀ n).ncard) ∨
      (∃ᶠ n in atTop, (F n).ncard ≤ 2 * (E₁ n).ncard) :=
    Filter.frequently_or_distrib.mp (Filter.Eventually.frequently (.of_forall hor_all))
  have hhalf {𝒟 : Set (Set ℕ)} [IsFHC 𝒟] (hU : ∀ G : ℕ → Set ℕ, Pairwise (Disjoint on G) →
      (∀ k, G k ∈ 𝒟 ∧ G k ≠ ∅) →
      ⨆ B ∈ cantorClosure 𝒟, ∑' k : ℕ, ENNReal.ofReal (((B ∩ G k).ncard : ℝ) / ((G k).ncard : ℝ))
        = ⊤)
      (emb : ℕ → ℕ) (hemb_inj : Injective emb)
      (hB_lift : ∀ B ∈ cantorClosure 𝒟, emb '' B ∈ cantorClosure (evenOddGlueFamily ℱ₀ ℱ₁))
      (hfreq : ∃ᶠ n in atTop, (F n).ncard ≤ 2 * (emb ⁻¹' F n).ncard)
      (hpre_mem : ∀ n, emb ⁻¹' F n ∈ 𝒟) :
      ⨆ A ∈ cantorClosure (evenOddGlueFamily ℱ₀ ℱ₁),
        ∑' n : ℕ, ENNReal.ofReal (((A ∩ F n).ncard : ℝ) / ((F n).ncard : ℝ)) = ⊤ := by
    have hex_ge := Filter.frequently_atTop.mp hfreq
    let φ : ℕ → ℕ := fun k ↦
      Nat.rec (hex_ge 0).choose (fun _ prev ↦ (hex_ge (prev + 1)).choose) k
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
      (hex_ge (φ k + 1)).choose_spec.1
    have hφ_ge (k : ℕ) : (F (φ k)).ncard ≤ 2 * (emb ⁻¹' F (φ k)).ncard := by
      cases k with
      | zero => exact (hex_ge 0).choose_spec.2
      | succ k => exact (hex_ge (φ k + 1)).choose_spec.2
    let G (k : ℕ) : Set ℕ := emb ⁻¹' F (φ k)
    have hG_disj : Pairwise (Disjoint on G) := fun a b hab ↦
      disjoint_left.mpr fun _ hxa hxb ↦ disjoint_left.mp (hFdisj (hφ_mono.injective.ne hab)) hxa hxb
    have hG_mem (k : ℕ) : G k ∈ 𝒟 ∧ G k ≠ ∅ := by
      refine ⟨hpre_mem (φ k), ?_⟩
      have hFpos : 0 < (F (φ k)).ncard :=
        (ncard_pos (IsFHC.finite (hFmem (φ k)).1)).mpr
          (nonempty_iff_ne_empty.mpr (hFmem (φ k)).2)
      have hGpos : 0 < (G k).ncard := by dsimp [G]; have := hφ_ge k; omega
      exact nonempty_iff_ne_empty.mp ((ncard_pos (IsFHC.finite (hpre_mem (φ k)))).mp hGpos)
    have htop := hU G hG_disj hG_mem
    let rhs := ⨆ A ∈ cantorClosure (evenOddGlueFamily ℱ₀ ℱ₁),
      ∑' n : ℕ, ENNReal.ofReal (((A ∩ F n).ncard : ℝ) / ((F n).ncard : ℝ))
    have hle_mul : (⊤ : ℝ≥0∞) ≤ ENNReal.ofReal 2 * rhs := by
      rw [← htop]
      refine iSup₂_le fun B hBcl ↦ ?_
      let A := emb '' B
      have hAcl : A ∈ cantorClosure (evenOddGlueFamily ℱ₀ ℱ₁) := hB_lift B hBcl
      have hA_le_rhs :
          (∑' n : ℕ, ENNReal.ofReal (((A ∩ F n).ncard : ℝ) / ((F n).ncard : ℝ))) ≤ rhs :=
        le_iSup₂ (f := fun (C : Set ℕ) _ ↦
          ∑' n : ℕ, ENNReal.ofReal (((C ∩ F n).ncard : ℝ) / ((F n).ncard : ℝ))) A hAcl
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hA_le_rhs bot_le)
      rw [← ENNReal.tsum_mul_left]
      refine (tsum_le_tsum fun k ↦ ?_).trans
        (tsum_comp_le_tsum_of_injective hφ_mono.injective
          (fun n ↦ ENNReal.ofReal 2 *
            ENNReal.ofReal (((A ∩ F n).ncard : ℝ) / ((F n).ncard : ℝ))))
      rw [← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      have himg_inter : emb '' (B ∩ G k) = A ∩ F (φ k) := by
        ext y
        simp only [A, G, mem_image, mem_inter_iff, mem_preimage]
        exact ⟨fun ⟨x, ⟨hxB, hxF⟩, hxy⟩ ↦ ⟨⟨x, hxB, hxy⟩, hxy ▸ hxF⟩,
          fun ⟨⟨x, hxB, hxy⟩, hyF⟩ ↦ ⟨x, ⟨hxB, hxy.symm ▸ hyF⟩, hxy⟩⟩
      have hcard_eq : (B ∩ G k).ncard = (A ∩ F (φ k)).ncard := by
        rw [← himg_inter, ncard_image_of_injective _ hemb_inj]
      rw [hcard_eq]
      have hFpos : 0 < (F (φ k)).ncard :=
        (ncard_pos (IsFHC.finite (hFmem (φ k)).1)).mpr
          (nonempty_iff_ne_empty.mpr (hFmem (φ k)).2)
      have hGpos : 0 < (G k).ncard := by dsimp [G]; have := hφ_ge k; omega
      have hFG : ((F (φ k)).ncard : ℝ) ≤ 2 * ((G k).ncard : ℝ) := by exact_mod_cast hφ_ge k
      rw [mul_div_assoc', div_le_div_iff₀ (Nat.cast_pos.mpr hGpos) (Nat.cast_pos.mpr hFpos)]
      nlinarith
    by_contra hne_top
    have hlt : ENNReal.ofReal 2 * rhs < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hne_top)
    exact lt_irrefl ⊤ (hle_mul.trans_lt hlt)
  rcases hfreq_or with hf₀ | hf₁
  · refine hhalf h₀ dblNat dblNat_injective (fun B hB ↦ ?_) hf₀
      (fun n ↦ (mem_evenOddGlueFamily_iff.mp (hFmem n).1).2.1)
    rw [cantorClosure_evenOddGlueFamily]
    have hp0 : dblNat ⁻¹' (dblNat '' B) = B := dblNat_injective.preimage_image B
    have hp1 : oddNat ⁻¹' (dblNat '' B) = ∅ := by
      ext k; simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false]
      rintro ⟨j, _, hjk⟩; exact dblNat_ne_oddNat j k hjk
    change dblNat ⁻¹' (dblNat '' B) ∈ cantorClosure ℱ₀ ∧
      oddNat ⁻¹' (dblNat '' B) ∈ cantorClosure ℱ₁
    rw [hp0, hp1]
    exact ⟨hB, subset_cantorClosure ℱ₁ IsFHC.empty_mem⟩
  · refine hhalf h₁ oddNat oddNat_injective (fun B hB ↦ ?_) hf₁
      (fun n ↦ (mem_evenOddGlueFamily_iff.mp (hFmem n).1).2.2)
    rw [cantorClosure_evenOddGlueFamily]
    have hp0 : dblNat ⁻¹' (oddNat '' B) = ∅ := by
      ext k; simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false]
      rintro ⟨j, _, hjk⟩; exact dblNat_ne_oddNat k j hjk.symm
    have hp1 : oddNat ⁻¹' (oddNat '' B) = B := oddNat_injective.preimage_image B
    change dblNat ⁻¹' (oddNat '' B) ∈ cantorClosure ℱ₀ ∧
      oddNat ⁻¹' (oddNat '' B) ∈ cantorClosure ℱ₁
    rw [hp0, hp1]
    exact ⟨subset_cantorClosure ℱ₀ IsFHC.empty_mem, hB⟩

theorem not_hasUniformSchur_evenOddGlueFamily {ℱ₀ ℱ₁ : Set (Set ℕ)} [IsFHC ℱ₀] [IsFHC ℱ₁]
    (hnot₀ : ¬ HasUniformSchur ℱ₀) :
    ¬ HasUniformSchur (evenOddGlueFamily ℱ₀ ℱ₁) := by
  intro hUS
  apply hnot₀
  rw [hasUniformSchur_iff_frequently] at hUS ⊢
  intro G hGdisj hGmem
  let F (n : ℕ) : Set ℕ := dblNat '' G n
  have hFdisj : Pairwise (Disjoint on F) := fun _ _ hne ↦
    disjoint_image_of_injective dblNat_injective (hGdisj hne)
  have hFmem (n : ℕ) : F n ∈ evenOddGlueFamily ℱ₀ ℱ₁ ∧ F n ≠ ∅ := by
    refine ⟨mem_evenOddGlueFamily_iff.mpr ⟨(IsFHC.finite (hGmem n).1).image _, ?_, ?_⟩, ?_⟩
    · have hp : dblNat ⁻¹' F n = G n := dblNat_injective.preimage_image (G n)
      rw [hp]; exact (hGmem n).1
    · have hp : oddNat ⁻¹' F n = ∅ := by
        ext k; simp only [F, mem_preimage, mem_image, mem_empty_iff_false, iff_false]
        rintro ⟨j, _, hjk⟩; exact dblNat_ne_oddNat j k hjk
      rw [hp]; exact IsFHC.empty_mem
    · exact nonempty_iff_ne_empty.mp ((nonempty_iff_ne_empty.mpr (hGmem n).2).image _)
  obtain ⟨A, hAcl, δ, hδ, hfreq⟩ := hUS F hFdisj hFmem
  rw [cantorClosure_evenOddGlueFamily] at hAcl
  refine ⟨dblNat ⁻¹' A, hAcl.1, δ, hδ, hfreq.mono fun n hn ↦ ?_⟩
  have himg_inter : dblNat '' ((dblNat ⁻¹' A) ∩ G n) = A ∩ F n := by
    ext y
    simp only [F, mem_image, mem_inter_iff, mem_preimage]
    exact ⟨fun ⟨x, ⟨hxA, hxG⟩, hxy⟩ ↦ ⟨hxy ▸ hxA, ⟨x, hxG, hxy⟩⟩,
      fun ⟨hyA, ⟨x, hxG, hxy⟩⟩ ↦ ⟨x, ⟨hxy.symm ▸ hyA, hxG⟩, hxy⟩⟩
  have hc1 : ((dblNat ⁻¹' A) ∩ G n).ncard = (A ∩ F n).ncard := by
    rw [← himg_inter, ncard_image_of_injective _ dblNat_injective]
  have hc2 : (G n).ncard = (F n).ncard :=
    (ncard_image_of_injective (G n) dblNat_injective).symm
  rwa [hc1, hc2]

theorem containsCopy_zeroAtInfty_evenOddGlueFamily_right {ℱ₀ ℱ₁ : Set (Set ℕ)}
    [IsFHC ℱ₀] [IsFHC ℱ₁]
    (hc0 : NormedSpace.ContainsCopy ℝ C₀(ℕ, ℝ) (CombSpace ℱ₁)) :
    NormedSpace.ContainsCopy ℝ C₀(ℕ, ℝ) (CombSpace (evenOddGlueFamily ℱ₀ ℱ₁)) := by
  let H : Set ℕ := range oddNat
  let eqv : ℕ ≃ H := Equiv.ofInjective oddNat oddNat_injective
  have hrel : reindexFamily eqv.symm ℱ₁ = restrictFamily (evenOddGlueFamily ℱ₀ ℱ₁) H := by
    ext S
    rw [mem_reindexFamily_iff, mem_restrictFamily_iff, mem_evenOddGlueFamily_iff]
    have hpre_eq : oddNat ⁻¹' (Subtype.val '' S) = eqv.symm '' S := by
      ext k
      simp only [mem_preimage, mem_image]
      refine ⟨fun ⟨z, hzS, hzk⟩ ↦ ⟨z, hzS, ?_⟩, fun ⟨z, hzS, hzk⟩ ↦ ⟨z, hzS, ?_⟩⟩
      · have heqv_k : (eqv k : ℕ) = oddNat k :=
          congrArg Subtype.val (Equiv.ofInjective_apply oddNat oddNat_injective k)
        have hz_eq : z = eqv k := Subtype.ext (hzk.trans heqv_k.symm)
        simp [hz_eq]
      · subst hzk
        have heqv_z : (eqv (eqv.symm z) : ℕ) = oddNat (eqv.symm z) :=
          congrArg Subtype.val (Equiv.ofInjective_apply oddNat oddNat_injective (eqv.symm z))
        exact (heqv_z.symm.trans (congrArg Subtype.val (eqv.apply_symm_apply z))).symm
    have hpre0 : dblNat ⁻¹' (Subtype.val '' S) = ∅ := by
      ext k
      simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false]
      rintro ⟨⟨_, ⟨j, rfl⟩⟩, _, hjk⟩
      exact dblNat_ne_oddNat k j hjk.symm
    rw [hpre_eq, hpre0]
    refine ⟨fun h ↦ ⟨?_, IsFHC.empty_mem, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
    have hf : (Subtype.val '' (eqv '' (eqv.symm '' S))).Finite :=
      ((IsFHC.finite h).image eqv).image Subtype.val
    have himg : Subtype.val '' (eqv '' (eqv.symm '' S)) = Subtype.val '' S := by simp
    rwa [himg] at hf
  have hcongr {𝒞 𝒟 : Set (Set H)} [IsCover 𝒞] [IsCover 𝒟] (h : 𝒞 = 𝒟) :
      CombSpace 𝒞 ≃ₗᵢ[ℝ] CombSpace 𝒟 := by subst h; exact LinearIsometryEquiv.refl ℝ _
  let isoSub : CombSpace ℱ₁ →ₗᵢ[ℝ] CombSpace (evenOddGlueFamily ℱ₀ ℱ₁) :=
    (CombSpace.restrictIsometry (evenOddGlueFamily ℱ₀ ℱ₁) H).comp
      ((CombSpace.reindexLinearIsometryEquiv eqv.symm ℱ₁).symm.trans
        (hcongr hrel)).toLinearIsometry
  exact hc0.trans ⟨isoSub.toContinuousLinearMap, 1, zero_lt_one,
    fun v ↦ by simp [isoSub.norm_map]⟩

/-- $0$-indexed presentation of $\mathrm{rFh}$ on $\mathbb{N}$. -/
def rapidFarahFamilyNat : Set (Set ℕ) :=
  reindexFamily Equiv.pnatEquivNat.symm rapidFarahFamily

theorem rapidFarahFamilyNat_def :
    rapidFarahFamilyNat = reindexFamily Equiv.pnatEquivNat.symm rapidFarahFamily := by rfl

instance instIsFHCRapidFarahFamilyNat : IsFHC rapidFarahFamilyNat := by
  rw [rapidFarahFamilyNat_def]; infer_instance

private theorem orderEmbOfFin_val_eq_filter_lt_card (D : Finset ℕ+) (i : Fin D.card) :
    i.1 = (D.filter (· < D.orderEmbOfFin rfl i)).card := by
  let emb := D.orderEmbOfFin rfl
  have heq : D.filter (· < emb i) =
      (Finset.univ.filter fun j : Fin D.card ↦ j < i).image emb := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨fun ⟨hxD, hlt⟩ ↦ ?_, fun ⟨j, hji, hjx⟩ ↦ hjx ▸ ⟨Finset.orderEmbOfFin_mem D rfl j,
      emb.strictMono hji⟩⟩
    have hmem : x ∈ range emb := by rw [Finset.range_orderEmbOfFin]; exact hxD
    rcases hmem with ⟨j, rfl⟩
    exact ⟨j, emb.lt_iff_lt.mp hlt, rfl⟩
  rw [heq, Finset.card_image_of_injective _ emb.injective,
    ← Finset.card_image_of_injective _ Fin.val_injective]
  have hval : (Finset.univ.filter fun j : Fin D.card ↦ j < i).image Fin.val =
      Finset.range i.1 := by
    ext a
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨fun ⟨j, hj, hja⟩ ↦ hja ▸ hj, fun ha ↦ ⟨⟨a, ha.trans i.2⟩, ha, rfl⟩⟩
  rw [hval, Finset.card_range]

private theorem add_one_le_orderEmbOfFin_pnat (D : Finset ℕ+) :
    ∀ (k : ℕ) (hk : k < D.card), k + 1 ≤ ((D.orderEmbOfFin rfl ⟨k, hk⟩ : ℕ+) : ℕ)
  | 0, hk => (D.orderEmbOfFin rfl ⟨0, hk⟩).pos
  | k + 1, hk => by
    have hk' : k < D.card := Nat.lt_of_succ_lt hk
    have ih := add_one_le_orderEmbOfFin_pnat D k hk'
    have hlt : ((D.orderEmbOfFin rfl ⟨k, hk'⟩ : ℕ+) : ℕ) <
        ((D.orderEmbOfFin rfl ⟨k + 1, hk⟩ : ℕ+) : ℕ) :=
      (D.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
    omega

theorem isEverywherePerfect_rapidFarahFamilyNat :
    IsEverywherePerfect rapidFarahFamilyNat := by
  classical
  let e := Equiv.pnatEquivNat
  rw [isEverywherePerfect_iff]
  intro H hH F hF hFH
  let G : Set ℕ+ := e.symm '' F
  have hG_mem : G ∈ rapidFarahFamily := by
    rwa [rapidFarahFamilyNat_def, mem_reindexFamily_iff] at hF
  rcases mem_rapidFarahFamily_iff.mp hG_mem with ⟨hGfin, hG_bd⟩
  let H' : Set ℕ+ := e.symm '' H
  have hH'_inf : H'.Infinite :=
    (mem_infiniteSubsets_iff.mp hH).image e.symm.injective.injOn
  let N₀ : ℕ := (hitBlocks G).sup (fun n : ℕ+ ↦ (n : ℕ)) + 1
  let lowSet : Set ℕ+ := {p : ℕ+ | (p : ℕ) < 2 ^ N₀}
  have hlow_fin : lowSet.Finite :=
    ((Finset.range (2 ^ N₀)).finite_toSet.preimage
      (Subtype.val_injective.injOn : Set.InjOn (fun p : ℕ+ ↦ (p : ℕ)) _)).subset
      fun p hp ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr hp)
  have htail_inf : (H' \ lowSet).Infinite := hH'_inf.sdiff hlow_fin
  let M : Set ℕ+ := dyadicBlockOf '' (H' \ lowSet)
  have hM_inf : M.Infinite := by
    intro hMfin
    have hsub : H' \ lowSet ⊆ ⋃ n ∈ hMfin.toFinset, dyadicBlock n := fun p hp ↦
      mem_biUnion (hMfin.mem_toFinset.mpr ⟨p, hp, rfl⟩) (mem_dyadicBlock_dyadicBlockOf p)
    have hu_fin : (⋃ n ∈ hMfin.toFinset, dyadicBlock n).Finite :=
      hMfin.toFinset.finite_toSet.biUnion fun n _ ↦
        coe_dyadicBlockFinset n ▸ (dyadicBlockFinset n).finite_toSet
    exact htail_inf (hu_fin.subset hsub)
  have hex_rep (n : M) : ∃ p ∈ H' \ lowSet, dyadicBlockOf p = n.1 := n.2
  choose rep hrep_mem hrep_blk using hex_rep
  have hrep_inj : Injective rep := fun a b hab ↦
    Subtype.ext ((hrep_blk a).symm.trans (hab ▸ hrep_blk b))
  let B : Set ℕ+ := G ∪ range rep
  have hB_inf : B.Infinite :=
    (infinite_range_iff hrep_inj).mpr hM_inf.to_subtype |>.mono subset_union_right
  have hB_sub : B ⊆ H' := union_subset (image_mono hFH) fun _ ⟨n, hn⟩ ↦ hn ▸ (hrep_mem n).1
  have hM_gt_N₀ (n : M) : N₀ < (n.1 : ℕ) := by
    have hp_ge : 2 ^ N₀ ≤ ((rep n : ℕ+) : ℕ) := not_lt.mp (hrep_mem n).2
    have hp_lt : ((rep n : ℕ+) : ℕ) < 2 ^ (n.1 : ℕ) :=
      (mem_dyadicBlock_iff.mp (mem_dyadicBlock_iff_dyadicBlockOf_eq.mpr (hrep_blk n))).2
    by_contra hle
    have hpow_le : 2 ^ (n.1 : ℕ) ≤ 2 ^ N₀ := Nat.pow_le_pow_right (by omega) (not_lt.mp hle)
    omega
  have hB_cl : e '' B ∈ cantorClosure rapidFarahFamilyNat := by
    rw [mem_cantorClosure_iff_forall_finite_subset]
    intro K hKB hKfin
    rw [rapidFarahFamilyNat_def, mem_reindexFamily_iff]
    let K' : Set ℕ+ := e.symm '' K
    have hK'B : K' ⊆ B := fun p ⟨x, hxK, hxp⟩ ↦ by
      rcases hKB hxK with ⟨q, hqB, hqx⟩
      have hpq : p = q := by rw [← hxp, ← hqx, e.symm_apply_apply]
      exact hpq ▸ hqB
    have hK'fin : K'.Finite := hKfin.image _
    refine IsHereditary.subset_mem subset_union_right (mem_rapidFarahFamily_iff.mpr
      ⟨hGfin.union hK'fin, fun i ↦ ?_⟩)
    let U := G ∪ K'
    have hUfin : U.Finite := hGfin.union hK'fin
    have hUB : U ⊆ B := union_subset subset_union_left hK'B
    let sU := (hitBlocks U).orderEmbOfFin rfl
    have hsU_mem : sU i ∈ hitBlocks U := Finset.orderEmbOfFin_mem _ _ _
    by_cases hleN : (sU i : ℕ) ≤ N₀
    · have hhit_low (n : ℕ+) (hn : (n : ℕ) ≤ N₀) :
          n ∈ hitBlocks U ↔ n ∈ hitBlocks G := by
        rw [mem_hitBlocks_iff hUfin, mem_hitBlocks_iff hGfin]
        refine ⟨fun ⟨p, hpU, hpn⟩ ↦ ⟨p, ?_, hpn⟩, fun ⟨p, hpG, hpn⟩ ↦ ⟨p, Or.inl hpG, hpn⟩⟩
        rcases hUB hpU with hpG | ⟨m, rfl⟩
        · exact hpG
        · have hmn : m.1 = n :=
            (hrep_blk m).symm.trans (mem_dyadicBlock_iff_dyadicBlockOf_eq.mp hpn)
          have hm_coe : (m.1 : ℕ) = (n : ℕ) := congrArg (fun p : ℕ+ ↦ (p : ℕ)) hmn
          have hgt := hM_gt_N₀ m
          omega
      have hinter_eq : U ∩ dyadicBlock (sU i) = G ∩ dyadicBlock (sU i) := by
        ext p
        simp only [mem_inter_iff]
        refine ⟨fun ⟨hpU, hpn⟩ ↦ ⟨?_, hpn⟩, fun ⟨hpG, hpn⟩ ↦ ⟨Or.inl hpG, hpn⟩⟩
        rcases hUB hpU with hpG | ⟨m, rfl⟩
        · exact hpG
        · have hmn : m.1 = sU i :=
            (hrep_blk m).symm.trans (mem_dyadicBlock_iff_dyadicBlockOf_eq.mp hpn)
          have hm_coe : (m.1 : ℕ) = (sU i : ℕ) := congrArg (fun q : ℕ+ ↦ (q : ℕ)) hmn
          have hgt := hM_gt_N₀ m
          omega
      have hsU_in_G : sU i ∈ hitBlocks G := (hhit_low (sU i) hleN).mp hsU_mem
      have hfilter_eq : (hitBlocks U).filter (· < sU i) = (hitBlocks G).filter (· < sU i) := by
        ext n
        simp only [Finset.mem_filter]
        exact and_congr_left fun hlt ↦ hhit_low n (by change (n : ℕ) < (sU i : ℕ) at hlt; omega)
      obtain ⟨j, hj⟩ : sU i ∈ range ((hitBlocks G).orderEmbOfFin rfl) := by
        rwa [Finset.range_orderEmbOfFin, Finset.mem_coe]
      have hij : i.1 = j.1 := by
        rw [orderEmbOfFin_val_eq_filter_lt_card (hitBlocks U) i,
          orderEmbOfFin_val_eq_filter_lt_card (hitBlocks G) j, hj]
        exact congrArg Finset.card hfilter_eq
      change (U ∩ dyadicBlock (sU i)).ncard ≤ 2 ^ ((sU i : ℕ) - 1) / (i.1 + 1)
      rw [hinter_eq, ← hj, hij]
      exact hG_bd j
    · have hcard_le1 : (U ∩ dyadicBlock (sU i)).ncard ≤ 1 := by
        rw [ncard_le_one_iff (hUfin.subset inter_subset_left)]
        rintro p₁ p₂ ⟨hp₁U, hp₁blk⟩ ⟨hp₂U, hp₂blk⟩
        have hnotG {p : ℕ+} (hpG : p ∈ G) (hpblk : p ∈ dyadicBlock (sU i)) : False := by
          have hmem_hit : sU i ∈ hitBlocks G := (mem_hitBlocks_iff hGfin).mpr ⟨p, hpG, hpblk⟩
          have hle_sup : (sU i : ℕ) ≤ (hitBlocks G).sup (fun n : ℕ+ ↦ (n : ℕ)) :=
            Finset.le_sup (f := fun n : ℕ+ ↦ (n : ℕ)) hmem_hit
          omega
        rcases hUB hp₁U with hp₁G | ⟨m₁, rfl⟩
        · exact (hnotG hp₁G hp₁blk).elim
        · rcases hUB hp₂U with hp₂G | ⟨m₂, rfl⟩
          · exact (hnotG hp₂G hp₂blk).elim
          · have hm₁ : m₁.1 = sU i :=
              (hrep_blk m₁).symm.trans (mem_dyadicBlock_iff_dyadicBlockOf_eq.mp hp₁blk)
            have hm₂ : m₂.1 = sU i :=
              (hrep_blk m₂).symm.trans (mem_dyadicBlock_iff_dyadicBlockOf_eq.mp hp₂blk)
            exact congrArg rep (Subtype.ext (hm₁.trans hm₂.symm))
      have hge_idx : i.1 + 1 ≤ (sU i : ℕ) :=
        add_one_le_orderEmbOfFin_pnat (hitBlocks U) i.1 i.2
      have hq1 : 1 ≤ 2 ^ ((sU i : ℕ) - 1) / (i.1 + 1) := by
        refine (Nat.le_div_iff_mul_le (by positivity)).mpr ?_
        have h1 : (sU i : ℕ) ≤ 2 ^ ((sU i : ℕ) - 1) := by
          simpa using (Nat.le_div_iff_mul_le (sU i).pos).mp (one_le_dyadic_farah_quota (sU i))
        simpa using hge_idx.trans h1
      exact hcard_le1.trans hq1
  refine ⟨e '' B, ⟨hB_cl, mem_infiniteSubsets_iff.mpr (hB_inf.image e.injective.injOn)⟩,
    ?_, ?_⟩
  · intro k hkF
    exact ⟨e.symm k, Or.inl ⟨k, hkF, rfl⟩, e.apply_symm_apply k⟩
  · intro k ⟨p, hpB, hpk⟩
    rcases hB_sub hpB with ⟨m, hmH, hmp⟩
    have hmk : m = k := by rw [← hpk, ← hmp, e.apply_symm_apply]
    exact hmk ▸ hmH

theorem hasUniformNoC0_rapidFarahFamilyNat : HasUniformNoC0 rapidFarahFamilyNat := by
  have hcongr {𝒞 𝒟 : Set (Set ℕ)} [IsCover 𝒞] [IsCover 𝒟] (h : 𝒞 = 𝒟) :
      CombSpace 𝒞 ≃ₗᵢ[ℝ] CombSpace 𝒟 := by subst h; exact LinearIsometryEquiv.refl ℝ _
  let eqvC : CombSpace rapidFarahFamilyNat ≃L[ℝ] CombSpace rapidFarahFamily :=
    ((hcongr rapidFarahFamilyNat_def).trans
      (CombSpace.reindexLinearIsometryEquiv Equiv.pnatEquivNat.symm
        rapidFarahFamily)).toContinuousLinearEquiv
  have hno_c0 : ¬ NormedSpace.ContainsCopy ℝ C₀(ℕ, ℝ) (CombSpace rapidFarahFamilyNat) :=
    fun hc0 ↦ not_containsCopy_zeroAtInfty_rapidFarah
      (hc0.trans (NormedSpace.ContainsCopy.of_continuousLinearEquiv eqvC))
  exact ((not_containsCopy_zeroAtInfty_iff_hasNoC0Property rapidFarahFamilyNat).mp
    hno_c0).hasUniformNoC0

theorem not_hasUniformSchur_rapidFarahFamilyNat : ¬ HasUniformSchur rapidFarahFamilyNat := by
  intro hUS
  let e := Equiv.pnatEquivNat
  let F (m : ℕ) : Set ℕ := e '' dyadicBlock m.succPNat
  have hF_disj : Pairwise (Disjoint on F) := fun a b hab ↦
    disjoint_image_of_injective e.injective
      (dyadicBlock_pairwiseDisjoint (fun h ↦ hab (Nat.succPNat_injective h)))
  have hF_mem (m : ℕ) : F m ∈ rapidFarahFamilyNat ∧ F m ≠ ∅ := by
    refine ⟨?_, ?_⟩
    · rw [rapidFarahFamilyNat_def, mem_reindexFamily_iff]
      have himg : e.symm '' (e '' dyadicBlock m.succPNat) = dyadicBlock m.succPNat := by
        ext p; simp
      rw [himg, mem_rapidFarahFamily_iff]
      refine ⟨coe_dyadicBlockFinset _ ▸ (dyadicBlockFinset _).finite_toSet, fun i ↦ ?_⟩
      let sI := (hitBlocks (dyadicBlock m.succPNat)).orderEmbOfFin rfl
      have hsI_mem : sI i ∈ hitBlocks (dyadicBlock m.succPNat) :=
        Finset.orderEmbOfFin_mem _ _ _
      have hsI_eq : sI i = m.succPNat := by
        rcases (mem_hitBlocks_iff
          (coe_dyadicBlockFinset _ ▸ (dyadicBlockFinset _).finite_toSet)).mp hsI_mem with
          ⟨p, hp1, hp2⟩
        exact (mem_dyadicBlock_iff_dyadicBlockOf_eq.mp hp2).symm.trans
          (mem_dyadicBlock_iff_dyadicBlockOf_eq.mp hp1)
      have hi0 : (i : ℕ) = 0 := by
        by_contra hne0
        have hpos : 0 < (i : ℕ) := Nat.pos_of_ne_zero hne0
        let i₀ : Fin _ := ⟨0, lt_of_lt_of_le hpos i.2.le⟩
        have hlt : sI i₀ < sI i := sI.strictMono (show i₀ < i from hpos)
        have hs0_mem : sI i₀ ∈ hitBlocks (dyadicBlock m.succPNat) :=
          Finset.orderEmbOfFin_mem _ _ _
        rcases (mem_hitBlocks_iff
          (coe_dyadicBlockFinset _ ▸ (dyadicBlockFinset _).finite_toSet)).mp hs0_mem with
          ⟨p, hp1, hp2⟩
        have hs0_eq : sI i₀ = m.succPNat :=
          (mem_dyadicBlock_iff_dyadicBlockOf_eq.mp hp2).symm.trans
            (mem_dyadicBlock_iff_dyadicBlockOf_eq.mp hp1)
        exact hlt.ne (hs0_eq.trans hsI_eq.symm)
      change (dyadicBlock m.succPNat ∩ dyadicBlock (sI i)).ncard ≤
        2 ^ ((sI i : ℕ) - 1) / (i.1 + 1)
      rw [hsI_eq, hi0]
      simp [ncard_dyadicBlock]
    · let p₀ : ℕ+ := ⟨2 ^ m, by positivity⟩
      have hp : e p₀ ∈ F m := ⟨p₀, mem_dyadicBlock_iff.mpr ⟨le_rfl,
        Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self m)⟩, rfl⟩
      exact nonempty_iff_ne_empty.mp ⟨_, hp⟩
  obtain ⟨A, hAcl, δ, hδ, hfreq⟩ :=
    (hasUniformSchur_iff_frequently rapidFarahFamilyNat).mp hUS F hF_disj hF_mem
  have hA'_cl : e.symm '' A ∈ cantorClosure rapidFarahFamily := by
    rw [mem_cantorClosure_iff_forall_finite_subset]
    intro K hKA hKfin
    have hmem := (mem_cantorClosure_iff_forall_finite_subset.mp hAcl)
      (e '' K) (by
        intro k ⟨p, hpK, hpk⟩
        rcases hKA hpK with ⟨q, hqA, hqp⟩
        have hqk : q = k := by rw [← hpk, ← hqp, e.apply_symm_apply]
        exact hqk ▸ hqA) (hKfin.image e)
    rw [rapidFarahFamilyNat_def, mem_reindexFamily_iff] at hmem
    have himg : e.symm '' (e '' K) = K := by ext p; simp
    rwa [himg] at hmem
  have htend := tendsto_ncard_inter_dyadicBlock_div_of_mem_cantorClosure hA'_cl
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp htend (δ / 2) (half_pos hδ)
  obtain ⟨m, hmM, hge⟩ := (Filter.frequently_atTop.mp hfreq) M
  have hlt := hM m hmM
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
  have hcard_inter : ((e.symm '' A) ∩ dyadicBlock m.succPNat).ncard = (A ∩ F m).ncard := by
    have himg : e '' (((e.symm '' A) ∩ dyadicBlock m.succPNat)) = A ∩ F m := by
      ext k; simp only [F, mem_image, mem_inter_iff]
      refine ⟨fun ⟨p, ⟨⟨j, hjA, hjp⟩, hp⟩, hpk⟩ ↦ ?_,
        fun ⟨hkA, p, hp, hpk⟩ ↦ ⟨p, ⟨⟨k, hkA, by simp [← hpk]⟩, hp⟩, hpk⟩⟩
      have hjk : j = k := by rw [← hpk, ← hjp, e.apply_symm_apply]
      exact ⟨hjk ▸ hjA, p, hp, hpk⟩
    rw [← himg, ncard_image_of_injective _ e.injective]
  have hcard_Fm : ((F m).ncard : ℝ) = (2 ^ m : ℝ) := by
    have hc : (F m).ncard = 2 ^ m := by
      rw [ncard_image_of_injective _ e.injective, ncard_dyadicBlock]
      rfl
    rw [hc, Nat.cast_pow, Nat.cast_ofNat]
  rw [hcard_inter, ← hcard_Fm] at hlt
  linarith

/-- **Sharp Repair 2 for Example 4.8 (`spoiledFarahZooWitness`, `ZOO-fin.tex:446, 542`)**:
gluing $\mathrm{rFh}$ on $\{2k\}$ with Example 4.10 on $\{2k + 1\}$ produces an explicit family in
$\mathrm{FHC}$ inhabiting the exact zoo-diagram region intended for Example 4.8. -/
def spoiledFarahZooWitness : Set (Set ℕ) :=
  evenOddGlueFamily rapidFarahFamilyNat s1InS2IntervalFarah

instance instIsFHCSpoiledFarahZooWitness : IsFHC spoiledFarahZooWitness := by
  dsimp [spoiledFarahZooWitness]; infer_instance

/-- `spoiledFarahZooWitness` is simultaneously everywhere perfect, satisfies $(U_{\neg c_0})$,
fails $(U_S)$, and has $c_0 \hookrightarrow X_{\mathcal{F}}$. -/
theorem spoiledFarahZooWitness_properties :
    IsEverywherePerfect spoiledFarahZooWitness ∧
    HasUniformNoC0 spoiledFarahZooWitness ∧
    ¬ HasUniformSchur spoiledFarahZooWitness ∧
    NormedSpace.ContainsCopy ℝ C₀(ℕ, ℝ) (CombSpace spoiledFarahZooWitness) :=
  ⟨isEverywherePerfect_evenOddGlueFamily
      isEverywherePerfect_rapidFarahFamilyNat isEverywherePerfect_s1InS2IntervalFarah,
   hasUniformNoC0_evenOddGlueFamily
      hasUniformNoC0_rapidFarahFamilyNat hasUniformSchur_s1InS2IntervalFarah.hasUniformNoC0,
   not_hasUniformSchur_evenOddGlueFamily not_hasUniformSchur_rapidFarahFamilyNat,
   containsCopy_zeroAtInfty_evenOddGlueFamily_right
      containsCopy_zeroAtInfty_s1InS2IntervalFarah⟩

end SpoiledFarahZooRepair

end Papers.arxiv_2404_01733
