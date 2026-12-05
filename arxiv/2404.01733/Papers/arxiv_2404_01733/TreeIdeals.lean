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

public import Papers.arxiv_2404_01733.Ideals
public import Papers.arxiv_2404_01733.TreeSpaces

/-!
# Section 5 (Part 2): Tree Ideals on $2^{<\mathbb{N}}$

This module completes Section 5 (`ZOO-fin.tex:873–919`) of *The zoo of combinatorial Banach spaces*
(`arXiv:2404.01733`) under standard Lean axioms:
1. **Countable $\ell_1$-sum claim (`ZOO-fin.tex:883–889`)**: `combENorm_genFarahFamily_tsum` and
   `not_containsCopy_zeroAtInfty_genFarahFamily`.
2. **Proposition 5.3 (`\label{A-no-c0}`, `ZOO-fin.tex:876–895`)**: `noC0Ideal_treeAntichains_eq` and
   $\boldsymbol{\Pi}^1_1$-completeness `isProjectivePiComplete_noC0Ideal_treeAntichains`.
3. **Proposition 5.4 (`\label{A-no-l1}`, `ZOO-fin.tex:899–914`)**:
   `noL1Ideal_treeAntichains_eq_noInfiniteAntichain`,
   `noL1Ideal_treeAntichains_eq_coveredByChains`, `noL1Ideal_treeAntichains_eq_bddAntichainCard`,
   and `isCantorFSigma_noL1Ideal_treeAntichains`.
4. **Dual chain-family ideals (`ZOO-fin.tex:916–918`)**:
   `noC0Ideal_treeChains_eq_noL1Ideal_treeAntichains`, `noC0Ideal_treeChains_eq_equiv_lp_one`, and
   `noL1Ideal_treeChains_eq_noC0Ideal_treeAntichains`.
-/

public section
noncomputable section
namespace Papers.arxiv_2404_01733
open Filter Function Set Topology
open scoped BigOperators ENNReal NNReal lp ZeroAtInfty

/-! ### 1. Countable $\ell_1$-Sum Claim (`ZOO-fin.tex:883–889`) -/
section L1SumClaim

/-- General $\ell_1$-sum extended norm identity for `genFarahFamily V ℰ` over arbitrary (not
necessarily finite) pairwise disjoint blocks $(V_i)_{i \in \iota}$ covering $\Omega$. -/
theorem combENorm_genFarahFamily_tsum {ι Ω : Type*} {V : ι → Set Ω}
    (hdisj : Pairwise (Disjoint on V)) (hcov : ⋃ i, V i = univ)
    (ℰ : ∀ i, Set (Set (V i))) [∀ i, IsFHC (ℰ i)] (x : Ω → ℝ) :
    combENorm (genFarahFamily V ℰ) x =
      ∑' i : ι, combENorm (ℰ i) (fun z : V i ↦ x z.1) := by
  classical
  let _ : IsFHC (genFarahFamily V ℰ) := isFHC_genFarahFamily hdisj hcov ℰ
  have hex_blk (k : Ω) : ∃ i : ι, k ∈ V i := mem_iUnion.mp (hcov ▸ mem_univ k)
  choose blkOf hblkOf using hex_blk
  rw [combENorm_eq_iSup_of_forall_finite (fun _ hF ↦ IsFHC.finite hF), tsum_eq_iSup_sum]
  refine le_antisymm (iSup₂_le fun F hF ↦ ?_) (iSup_le fun J ↦ ?_)
  · let J : Finset ι := F.image blkOf
    refine le_iSup_of_le J ?_
    have hpart : F = J.biUnion (fun i ↦ F.filter (· ∈ V i)) := by
      ext k
      simp only [J, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun hkF ↦ ⟨blkOf k, ⟨k, hkF, rfl⟩, hkF, hblkOf k⟩, fun ⟨_, _, hkF, _⟩ ↦ hkF⟩
    have hsum : ∑ k ∈ F, |x k| = ∑ i ∈ J, ∑ k ∈ F.filter (· ∈ V i), |x k| := by
      nth_rw 1 [hpart]
      rw [Finset.sum_biUnion]
      intro i₁ _ i₂ _ hne
      exact Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦
        disjoint_left.mp (hdisj hne) (Finset.mem_filter.mp hk₁).2 (Finset.mem_filter.mp hk₂).2
    rw [hsum, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    let Ei : Finset (V i) := F.subtype (· ∈ V i)
    have hEi_mem : (Ei : Set (V i)) ∈ ℰ i := by
      have hcoe : (Ei : Set (V i)) = Subtype.val ⁻¹' (F : Set Ω) := by ext z; simp [Ei]
      rw [hcoe]
      exact (mem_genFarahFamily_iff.mp hF).2 i
    have hsum_i : ∑ k ∈ F.filter (· ∈ V i), |x k| = ∑ z ∈ Ei, |x z.1| := by
      dsimp only [Ei]
      symm
      rw [Finset.sum_subtype_eq_sum_filter (f := fun k ↦ |x k|)]
    rw [hsum_i, combENorm_eq_iSup_of_forall_finite (fun _ hG ↦ IsFHC.finite hG)]
    exact le_iSup₂_of_le Ei hEi_mem le_rfl
  · rw [← combENorm_eq_iSup_of_forall_finite (fun _ hF ↦ IsFHC.finite hF)]
    by_cases htop_ex : ∃ i ∈ J, combENorm (ℰ i) (fun z : V i ↦ x z.1) = ⊤
    · obtain ⟨i₀, _, hi₀_top⟩ := htop_ex
      have hB_top : combENorm (genFarahFamily V ℰ) x = ⊤ := by
        by_contra hne_top
        let M : ℝ := (combENorm (genFarahFamily V ℰ) x).toReal + 1
        have hlt_sup : ENNReal.ofReal M < combENorm (ℰ i₀) (fun z : V i₀ ↦ x z.1) := by
          rw [hi₀_top]; exact ENNReal.ofReal_lt_top
        rw [combENorm_eq_iSup_of_forall_finite (fun _ hG ↦ IsFHC.finite hG), lt_iSup_iff] at hlt_sup
        obtain ⟨E₀, hltE₀⟩ := hlt_sup
        rw [lt_iSup_iff] at hltE₀
        obtain ⟨hE₀_mem, hlt_sum⟩ := hltE₀
        let F₀ : Finset Ω := E₀.map ⟨Subtype.val, Subtype.val_injective⟩
        have hF₀_mem : (F₀ : Set Ω) ∈ genFarahFamily V ℰ := by
          refine mem_genFarahFamily_iff.mpr ⟨F₀.finite_toSet, fun j ↦ ?_⟩
          by_cases hji : j = i₀
          · subst hji
            have hcoe : (Subtype.val ⁻¹' (F₀ : Set Ω) : Set (V j)) = (E₀ : Set (V j)) := by
              ext z; simp [F₀]
            rw [hcoe]; exact hE₀_mem
          · have hcoe : (Subtype.val ⁻¹' (F₀ : Set Ω) : Set (V j)) = ∅ := by
              ext z
              simp only [F₀, Finset.coe_map, Function.Embedding.coeFn_mk, mem_preimage, mem_image,
                Finset.mem_coe, mem_empty_iff_false, iff_false, not_exists, not_and]
              intro w _ hwz
              exact disjoint_left.mp (hdisj hji) z.2 (hwz ▸ w.2)
            rw [hcoe]; exact IsFHC.empty_mem
        have hsum_eq : ∑ z ∈ E₀, |x z.1| = ∑ k ∈ F₀, |x k| := by simp [F₀]
        have hle_B : ENNReal.ofReal (∑ k ∈ F₀, |x k|) ≤ combENorm (genFarahFamily V ℰ) x := by
          rw [combENorm_eq_iSup_of_forall_finite (fun _ hF ↦ IsFHC.finite hF)]
          exact le_iSup₂_of_le F₀ hF₀_mem le_rfl
        have hlt_B : ENNReal.ofReal M < combENorm (genFarahFamily V ℰ) x :=
          (hsum_eq ▸ hlt_sum).trans_le hle_B
        have hM_le := ENNReal.toReal_mono hne_top hlt_B.le
        have hM_pos : 0 ≤ M := add_nonneg ENNReal.toReal_nonneg zero_le_one
        rw [ENNReal.toReal_ofReal hM_pos] at hM_le
        dsimp only [M] at hM_le
        linarith
      rw [hB_top]; exact le_top
    · push Not at htop_ex
      refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
      let ε : ℝ := (δ : ℝ) / ((J.card : ℝ) + 1)
      have hε_pos : 0 < ε := by
        have : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
        positivity
      have hex_E (i : J) : ∃ Ei : Finset (V i.1), (Ei : Set (V i.1)) ∈ ℰ i.1 ∧
          combENorm (ℰ i.1) (fun z : V i.1 ↦ x z.1) ≤
            ENNReal.ofReal (∑ z ∈ Ei, |x z.1|) + ENNReal.ofReal ε := by
        set ai := combENorm (ℰ i.1) (fun z : V i.1 ↦ x z.1)
        rcases eq_or_ne ai 0 with h0 | hne0
        · exact ⟨∅, by simpa using IsFHC.empty_mem (ℱ := ℰ i.1), by simp [h0]⟩
        · have hai_top : ai ≠ ⊤ := htop_ex i.1 i.2
          have hsub_lt : ENNReal.ofReal (ai.toReal - ε) < ai := by
            rcases le_or_gt (ai.toReal - ε) 0 with hle0 | hgt0
            · rw [ENNReal.ofReal_eq_zero.mpr hle0]
              exact pos_iff_ne_zero.mpr hne0
            · have hlt_real : ai.toReal - ε < ai.toReal := by linarith
              exact ((ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hne0 hai_top)).mpr
                hlt_real).trans_eq (ENNReal.ofReal_toReal hai_top)
          have hsub_lt' : ENNReal.ofReal (ai.toReal - ε) <
              combENorm (ℰ i.1) (fun z : V i.1 ↦ x z.1) := hsub_lt
          rw [combENorm_eq_iSup_of_forall_finite (fun _ hG ↦ IsFHC.finite hG),
            lt_iSup_iff] at hsub_lt'
          obtain ⟨Ei, hltEi⟩ := hsub_lt'
          rw [lt_iSup_iff] at hltEi
          obtain ⟨hEi_mem, hlt_sum⟩ := hltEi
          refine ⟨Ei, hEi_mem, ?_⟩
          rw [← ENNReal.ofReal_toReal hai_top,
            ← ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hε_pos.le]
          refine ENNReal.ofReal_le_ofReal ?_
          rcases le_or_gt (ai.toReal - ε) 0 with hle0 | hgt0
          · have : 0 ≤ ∑ z ∈ Ei, |x z.1| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
            linarith
          · have hsum_pos : 0 < ∑ z ∈ Ei, |x z.1| := by
              by_contra hle; push Not at hle
              rw [ENNReal.ofReal_eq_zero.mpr hle] at hlt_sum
              exact not_lt_bot hlt_sum
            have hreal := (ENNReal.ofReal_lt_ofReal_iff hsum_pos).mp hlt_sum
            linarith
      choose Ei hEi_mem hEi_bound using hex_E
      let F : Finset Ω :=
        J.attach.biUnion (fun i ↦ (Ei i).map ⟨Subtype.val, Subtype.val_injective⟩)
      have hF_mem : (F : Set Ω) ∈ genFarahFamily V ℰ := by
        refine mem_genFarahFamily_iff.mpr ⟨F.finite_toSet, fun j ↦ ?_⟩
        by_cases hjJ : j ∈ J
        · have hcoe : (Subtype.val ⁻¹' (F : Set Ω) : Set (V j)) = (Ei ⟨j, hjJ⟩ : Set (V j)) := by
            ext z
            simp only [F, Finset.coe_biUnion, Finset.mem_coe, Finset.mem_attach, iUnion_true,
              Finset.coe_map, Function.Embedding.coeFn_mk, mem_preimage, mem_iUnion, mem_image]
            refine ⟨fun ⟨⟨j', hj'J⟩, w, hwE, hwz⟩ ↦ ?_, fun hzE ↦ ⟨⟨j, hjJ⟩, z, hzE, rfl⟩⟩
            have hj'j : j' = j := by
              by_contra hne
              exact disjoint_left.mp (hdisj hne) w.2 (hwz ▸ z.2)
            subst hj'j
            exact Subtype.val_injective hwz ▸ hwE
          rw [hcoe]; exact hEi_mem ⟨j, hjJ⟩
        · have hcoe : (Subtype.val ⁻¹' (F : Set Ω) : Set (V j)) = ∅ := by
            ext z
            simp only [F, Finset.coe_biUnion, Finset.mem_coe, Finset.mem_attach, iUnion_true,
              Finset.coe_map, Function.Embedding.coeFn_mk, mem_preimage, mem_iUnion, mem_image,
              mem_empty_iff_false, iff_false, not_exists, not_and]
            intro ⟨j', hj'J⟩ w _ hwz
            have hj'j : j' = j := by
              by_contra hne
              exact disjoint_left.mp (hdisj hne) w.2 (hwz ▸ z.2)
            exact hjJ (hj'j ▸ hj'J)
          rw [hcoe]; exact IsFHC.empty_mem
      have hF_sum : ∑ k ∈ F, |x k| = ∑ i ∈ J.attach, ∑ z ∈ Ei i, |x z.1| := by
        dsimp only [F]
        rw [Finset.sum_biUnion]
        · exact Finset.sum_congr rfl fun i _ ↦ by simp
        · intro i₁ _ i₂ _ hne
          refine Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦ ?_
          rcases Finset.mem_map.mp hk₁ with ⟨w₁, _, rfl⟩
          rcases Finset.mem_map.mp hk₂ with ⟨w₂, _, h2⟩
          have hi_ne : i₁.1 ≠ i₂.1 := fun h ↦ hne (Subtype.ext h)
          have hw_eq : w₁.1 = w₂.1 := h2.symm
          exact disjoint_left.mp (hdisj hi_ne) w₁.2 (hw_eq ▸ w₂.2)
      have hle_B : ENNReal.ofReal (∑ k ∈ F, |x k|) ≤ combENorm (genFarahFamily V ℰ) x := by
        rw [combENorm_eq_iSup_of_forall_finite (fun _ hG ↦ IsFHC.finite hG)]
        exact le_iSup₂_of_le F hF_mem le_rfl
      calc ∑ i ∈ J, combENorm (ℰ i) (fun z : V i ↦ x z.1)
          = ∑ i ∈ J.attach, combENorm (ℰ i.1) (fun z : V i.1 ↦ x z.1) :=
            (Finset.sum_attach J fun i ↦ combENorm (ℰ i) (fun z : V i ↦ x z.1)).symm
        _ ≤ ∑ i ∈ J.attach,
              (ENNReal.ofReal (∑ z ∈ Ei i, |x z.1|) + ENNReal.ofReal ε) :=
            Finset.sum_le_sum fun i _ ↦ hEi_bound i
        _ = ENNReal.ofReal (∑ k ∈ F, |x k|) + ∑ _i ∈ J.attach, ENNReal.ofReal ε := by
            rw [Finset.sum_add_distrib, hF_sum,
              ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
        _ ≤ combENorm (genFarahFamily V ℰ) x + ↑δ := by
            refine add_le_add hle_B ?_
            rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            have hle_δ : (J.card : ℝ) * ε ≤ (δ : ℝ) := by
              dsimp only [ε]
              have hpos : (0 : ℝ) < (J.card : ℝ) + 1 := by positivity
              rw [← mul_div_assoc, div_le_iff₀ hpos]
              have hδ_nn : (0 : ℝ) ≤ (δ : ℝ) := NNReal.coe_nonneg δ
              nlinarith
            exact (ENNReal.ofReal_le_ofReal hle_δ).trans_eq ENNReal.ofReal_coe_nnreal

/-- **Unnumbered Claim (`ZOO-fin.tex:883–889`)**: if $(\Omega_i)_{i \in \iota}$ are pairwise
disjoint subsets covering a countable set $\Omega$, $\mathcal{E}_i \in \mathrm{FHC}(\Omega_i)$, and
no $X_{\mathcal{E}_i}$ contains $c_0$, then $X_{\mathcal{E}}$ ($\mathcal{E} =
\mathrm{Fh}((\mathcal{E}_i)_i)$) contains no copy of $c_0$. -/
theorem not_containsCopy_zeroAtInfty_genFarahFamily {ι Ω : Type*} [Countable Ω]
    {V : ι → Set Ω} (hdisj : Pairwise (Disjoint on V)) (hcov : ⋃ i, V i = univ)
    (ℰ : ∀ i, Set (Set (V i))) [∀ i, IsFHC (ℰ i)]
    {𝒢 : Set (Set Ω)} [IsFHC 𝒢] (h𝒢 : 𝒢 = genFarahFamily V ℰ)
    (hno : ∀ i : ι, ¬ NormedSpace.ContainsCopy ℝ C₀(ℕ, ℝ) (CombSpace (ℰ i))) :
    ¬ NormedSpace.ContainsCopy ℝ C₀(ℕ, ℝ) (CombSpace 𝒢) := by
  classical
  have _ (i : ι) : Countable (V i) := Subtype.val_injective.countable
  rw [not_containsCopy_zeroAtInfty_iff_exh_eq_fin]
  refine Subset.antisymm (fun _ hx ↦ hx.isFinMem) fun x hx_fin ↦ ?_
  have hlt : ∑' i : ι, combENorm (ℰ i) (fun z : V i ↦ x z.1) < ⊤ :=
    combENorm_genFarahFamily_tsum hdisj hcov ℰ x ▸ h𝒢 ▸ isFinMem_iff.mp hx_fin
  have hi_lt (i : ι) : combENorm (ℰ i) (fun z : V i ↦ x z.1) < ⊤ :=
    lt_of_le_of_lt (le_tsum (fun j : ι ↦ combENorm (ℰ j) (fun z : V j ↦ x z.1)) i) hlt
  have hi_exh (i : ι) : IsExhMem (ℰ i) (fun z : V i ↦ x z.1) := by
    have heq := (not_containsCopy_zeroAtInfty_iff_exh_eq_fin (ℰ i)).mp (hno i)
    have hmem : (fun z : V i ↦ x z.1) ∈ {y : V i → ℝ | IsFinMem (ℰ i) y} :=
      isFinMem_iff.mpr (hi_lt i)
    rwa [← heq] at hmem
  have hsum_real : Summable (fun i : ι ↦ (combENorm (ℰ i) (fun z : V i ↦ x z.1)).toReal) :=
    ENNReal.summable_toReal hlt.ne
  change IsExhMem 𝒢 x
  rw [isExhMem_iff_forall_pos]
  intro ε hε
  have htend := hsum_real.hasSum
  rw [HasSum, SummationFilter.unconditional_filter] at htend
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp htend (ε / 4) (by positivity)
  let δ : ℝ := ε / (2 * ((J.card : ℝ) + 1))
  have hδ_pos : 0 < δ := by positivity
  choose Bi hBi using fun i : ι ↦ isExhMem_iff_forall_pos.mp (hi_exh i) δ hδ_pos
  let B : Finset Ω :=
    J.biUnion (fun i ↦ (Bi i).map ⟨Subtype.val, Subtype.val_injective⟩)
  refine ⟨B, ?_⟩
  rw [h𝒢, combENorm_genFarahFamily_tsum hdisj hcov ℰ (coordProj (B : Set Ω)ᶜ x),
    tsum_eq_iSup_sum]
  refine (iSup_le fun S ↦ ?_).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (by linarith : 3 * ε / 4 < ε))
  let SJ : Finset ι := S.filter (· ∈ J)
  let Sc : Finset ι := S.filter (· ∉ J)
  have hS_union : S = SJ ∪ Sc := (Finset.filter_union_filter_not_eq (· ∈ J) S).symm
  have hSJ_disj : Disjoint SJ Sc := Finset.disjoint_left.mpr fun i h1 h2 ↦
    (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hSJ_le : ∑ i ∈ SJ, combENorm (ℰ i) (fun z : V i ↦ coordProj (B : Set Ω)ᶜ x z.1) ≤
      ENNReal.ofReal (ε / 2) := by
    calc ∑ i ∈ SJ, combENorm (ℰ i) (fun z : V i ↦ coordProj (B : Set Ω)ᶜ x z.1)
        ≤ ∑ i ∈ J, combENorm (ℰ i) (fun z : V i ↦ coordProj (B : Set Ω)ᶜ x z.1) :=
          Finset.sum_le_sum_of_subset (fun i hi ↦ (Finset.mem_filter.mp hi).2)
      _ ≤ ∑ _i ∈ J, ENNReal.ofReal δ := Finset.sum_le_sum fun i hiJ ↦ by
          refine (combENorm_mono_pointwise (ℰ i) fun z ↦ ?_).trans (hBi i).le
          by_cases hzB : z ∈ Bi i
          · have hzB_big : z.1 ∈ (B : Set Ω) := by
              rw [Finset.mem_coe]
              exact Finset.mem_biUnion.mpr ⟨i, hiJ, Finset.mem_map.mpr ⟨z, hzB, rfl⟩⟩
            have hnot1 : z.1 ∉ (B : Set Ω)ᶜ := not_not.mpr hzB_big
            have hnot2 : z ∉ (Bi i : Set (V i))ᶜ := not_not.mpr (Finset.mem_coe.mpr hzB)
            rw [coordProj_apply_of_notMem hnot1, coordProj_apply_of_notMem hnot2]
          · by_cases hz_big : z.1 ∈ (B : Set Ω)ᶜ
            · have hz_small : z ∈ (Bi i : Set (V i))ᶜ := Finset.mem_coe.not.mpr hzB
              rw [coordProj_apply_of_mem hz_big, coordProj_apply_of_mem hz_small]
            · rw [coordProj_apply_of_notMem hz_big, abs_zero]
              exact abs_nonneg _
      _ ≤ ENNReal.ofReal (ε / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp only [δ]
          have hpos : (0 : ℝ) < 2 * ((J.card : ℝ) + 1) :=
            mul_pos zero_lt_two (Nat.cast_add_one_pos J.card)
          rw [← mul_div_assoc, div_le_iff₀ hpos]
          nlinarith
  have hSc_le : ∑ i ∈ Sc, combENorm (ℰ i) (fun z : V i ↦ coordProj (B : Set Ω)ᶜ x z.1) ≤
      ENNReal.ofReal (ε / 4) := by
    calc ∑ i ∈ Sc, combENorm (ℰ i) (fun z : V i ↦ coordProj (B : Set Ω)ᶜ x z.1)
        ≤ ∑ i ∈ Sc, combENorm (ℰ i) (fun z : V i ↦ x z.1) :=
          Finset.sum_le_sum fun i _ ↦
            combENorm_mono_pointwise (ℰ i) fun z ↦ abs_coordProj_le _ x z.1
      _ = ∑ i ∈ Sc, ENNReal.ofReal (combENorm (ℰ i) (fun z : V i ↦ x z.1)).toReal :=
          Finset.sum_congr rfl fun i _ ↦ (ENNReal.ofReal_toReal (hi_lt i).ne).symm
      _ = ENNReal.ofReal (∑ i ∈ Sc, (combENorm (ℰ i) (fun z : V i ↦ x z.1)).toReal) :=
          (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg).symm
      _ ≤ ENNReal.ofReal (ε / 4) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hdisj_JSc : Disjoint J Sc := Finset.disjoint_left.mpr fun i hiJ hiSc ↦
            (Finset.mem_filter.mp hiSc).2 hiJ
          have hle_tsum : ∑ i ∈ J, (combENorm (ℰ i) (fun z : V i ↦ x z.1)).toReal +
              ∑ i ∈ Sc, (combENorm (ℰ i) (fun z : V i ↦ x z.1)).toReal ≤
              ∑' i : ι, (combENorm (ℰ i) (fun z : V i ↦ x z.1)).toReal := by
            rw [← Finset.sum_union hdisj_JSc]
            exact hsum_real.sum_le_tsum (J ∪ Sc) fun _ _ ↦ ENNReal.toReal_nonneg
          have hJ0 := hJ J le_rfl
          rw [Real.dist_eq] at hJ0
          have h2 := (abs_lt.mp hJ0).1
          linarith
  rw [hS_union, Finset.sum_union hSJ_disj]
  calc ∑ i ∈ SJ, combENorm (ℰ i) (fun z : V i ↦ coordProj (B : Set Ω)ᶜ x z.1) +
        ∑ i ∈ Sc, combENorm (ℰ i) (fun z : V i ↦ coordProj (B : Set Ω)ᶜ x z.1)
      ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 4) := add_le_add hSJ_le hSc_le
    _ = ENNReal.ofReal (3 * ε / 4) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

end L1SumClaim

/-! ### 2. Proposition 5.3 (`\label{A-no-c0}`, `ZOO-fin.tex:876–895`) -/

section Proposition53

/-- Two prefixes of a common word are comparable (`x <+: y` or `y <+: x`). -/
theorem prefix_comparable_of_prefix {α : Type*} {x y z : List α} (hx : x <+: z) (hy : y <+: z) :
    x <+: y ∨ y <+: x := by
  induction x generalizing y z with
  | nil => exact Or.inl List.nil_prefix
  | cons a xs ih =>
    cases y with
    | nil => exact Or.inr List.nil_prefix
    | cons b ys =>
      cases z with
      | nil => cases hx with | intro _ h => simp at h
      | cons c zs =>
        rw [List.cons_prefix_cons] at hx hy
        rcases hx with ⟨rfl, hxs⟩
        rcases hy with ⟨rfl, hys⟩
        rcases ih hxs hys with h1 | h2
        · exact Or.inl (List.cons_prefix_cons.mpr ⟨rfl, h1⟩)
        · exact Or.inr (List.cons_prefix_cons.mpr ⟨rfl, h2⟩)

private theorem mem_treeAntichains_iff {F : Set (List Bool)} :
    F ∈ treeAntichains ↔ F.Finite ∧ F.Pairwise NodesIncomparable := by
  rw [treeAntichains_def]
  exact ⟨fun ⟨hf, hp⟩ ↦ ⟨mem_finiteSubsets_iff.mp hf, hp⟩,
    fun ⟨hf, hp⟩ ↦ ⟨mem_finiteSubsets_iff.mpr hf, hp⟩⟩

theorem mem_treeChains_iff {E : Set (List Bool)} :
    E ∈ treeChains ↔ E.Finite ∧ ∀ s ∈ E, ∀ t ∈ E, NodesComparable s t := by
  rw [treeChains_def]
  exact ⟨fun ⟨hf, hc⟩ ↦ ⟨mem_finiteSubsets_iff.mp hf, hc⟩,
    fun ⟨hf, hc⟩ ↦ ⟨mem_finiteSubsets_iff.mpr hf, hc⟩⟩

private def minLayer (K : Set (List Bool)) : Set (List Bool) :=
  {s ∈ K | ∀ t ∈ K, t <+: s → t = s}

private theorem pairwise_incomparable_minLayer (K : Set (List Bool)) :
    (minLayer K).Pairwise NodesIncomparable := by
  intro s₁ hs₁ s₂ hs₂ hne
  exact (nodesIncomparable_def s₁ s₂).mpr
    ⟨fun h12 ↦ hne (hs₂.2 s₁ hs₁.1 h12), fun h21 ↦ hne (hs₁.2 s₂ hs₂.1 h21).symm⟩

private theorem exists_minLayer_prefix {K : Set (List Bool)} {u : List Bool} (hu : u ∈ K) :
    ∃ s ∈ minLayer K, s <+: u := by
  classical
  let L : Finset ℕ := (Finset.range (u.length + 1)).filter fun m ↦ u.take m ∈ K
  have hL_ne : L.Nonempty := ⟨u.length, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), by simpa using hu⟩⟩
  let m₀ : ℕ := L.min' hL_ne
  have hm₀ : m₀ ∈ L := Finset.min'_mem L hL_ne
  have hm₀_mem : u.take m₀ ∈ K := (Finset.mem_filter.mp hm₀).2
  refine ⟨u.take m₀, ⟨hm₀_mem, fun t htK htu ↦ ?_⟩, List.take_prefix m₀ u⟩
  have htu_all : t <+: u := htu.trans (List.take_prefix m₀ u)
  have ht_eq_take : u.take t.length = t := by
    rcases htu_all with ⟨w, rfl⟩
    simp
  have ht_len_le : t.length ≤ u.length := htu_all.length_le
  have ht_take_in_K : u.take t.length ∈ K := ht_eq_take.symm ▸ htK
  have ht_in_L : t.length ∈ L := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ht_len_le), ht_take_in_K⟩
  have hm₀_le : m₀ ≤ t.length := Finset.min'_le L t.length ht_in_L
  have htake_len : (u.take m₀).length = m₀ :=
    List.length_take_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hm₀).1))
  have hlen_ge : (u.take m₀).length ≤ t.length := by omega
  exact eq_of_prefix_of_length_eq htu (le_antisymm htu.length_le hlen_ge)

private theorem treeAntichains_cone_partition {K : Set (List Bool)}
    (hcone : ∀ s : minLayer K, {u ∈ K | s.1 <+: u} ∈ noC0Ideal treeAntichains) :
    K ∈ noC0Ideal treeAntichains := by
  let V : minLayer K → Set K := fun s ↦ {z : K | s.1 <+: z.1}
  have hdisj : Pairwise (Disjoint on V) := by
    intro s₁ s₂ hne
    refine disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    have hs_ne : s₁.1 ≠ s₂.1 := fun h ↦ hne (Subtype.ext h)
    have hinc := (nodesIncomparable_def s₁.1 s₂.1).mp
      (pairwise_incomparable_minLayer K s₁.2 s₂.2 hs_ne)
    rcases prefix_comparable_of_prefix hz₁ hz₂ with h12 | h21
    · exact hinc.1 h12
    · exact hinc.2 h21
  have hcov : ⋃ s : minLayer K, V s = univ := by
    ext z
    simp only [V, mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]
    obtain ⟨s, hs, hsz⟩ := exists_minLayer_prefix z.2
    exact ⟨⟨s, hs⟩, hsz⟩
  let ℰ : ∀ s : minLayer K, Set (Set (V s)) :=
    fun s ↦ restrictFamily (restrictFamily treeAntichains K) (V s)
  have hfam_eq : restrictFamily treeAntichains K = genFarahFamily V ℰ := by
    ext F
    rw [mem_restrictFamily_iff, mem_genFarahFamily_iff, mem_treeAntichains_iff]
    refine ⟨fun ⟨hfin, hanti⟩ ↦ ⟨hfin.of_finite_image Subtype.val_injective.injOn, fun s ↦ ?_⟩,
      fun ⟨hFfin, hall⟩ ↦ ⟨hFfin.image Subtype.val, ?_⟩⟩
    · dsimp only [ℰ]
      rw [mem_restrictFamily_iff, mem_restrictFamily_iff, mem_treeAntichains_iff]
      refine ⟨(((hfin.of_finite_image Subtype.val_injective.injOn).preimage
          Subtype.val_injective.injOn).image Subtype.val |>.image Subtype.val), ?_⟩
      refine hanti.mono ?_
      rintro _ ⟨_, ⟨w, hwF, rfl⟩, rfl⟩
      exact ⟨w.1, hwF, rfl⟩
    · rintro _ ⟨z₁, hz₁F, rfl⟩ _ ⟨z₂, hz₂F, rfl⟩ hne
      obtain ⟨s₁, hs₁⟩ := mem_iUnion.mp (hcov ▸ mem_univ z₁)
      obtain ⟨s₂, hs₂⟩ := mem_iUnion.mp (hcov ▸ mem_univ z₂)
      by_cases hs : s₁ = s₂
      · subst hs
        have hmem_s := hall s₁
        dsimp only [ℰ] at hmem_s
        rw [mem_restrictFamily_iff, mem_restrictFamily_iff, mem_treeAntichains_iff] at hmem_s
        refine hmem_s.2 ?_ ?_ hne
        · exact ⟨z₁, ⟨⟨z₁, hs₁⟩, hz₁F, rfl⟩, rfl⟩
        · exact ⟨z₂, ⟨⟨z₂, hs₂⟩, hz₂F, rfl⟩, rfl⟩
      · have hs_ne : s₁.1 ≠ s₂.1 := fun h ↦ hs (Subtype.ext h)
        have hinc := (nodesIncomparable_def s₁.1 s₂.1).mp
          (pairwise_incomparable_minLayer K s₁.2 s₂.2 hs_ne)
        refine (nodesIncomparable_def z₁.1 z₂.1).mpr ⟨fun h12 ↦ ?_, fun h21 ↦ ?_⟩
        · rcases prefix_comparable_of_prefix (hs₁.trans h12) hs₂ with hc1 | hc2
          · exact hinc.1 hc1
          · exact hinc.2 hc2
        · rcases prefix_comparable_of_prefix hs₁ (hs₂.trans h21) with hc1 | hc2
          · exact hinc.1 hc1
          · exact hinc.2 hc2
  have hno_s (s : minLayer K) :
      ¬ NormedSpace.ContainsCopy ℝ C₀(ℕ, ℝ) (CombSpace (ℰ s)) := by
    let Cs : Set (List Bool) := {u ∈ K | s.1 <+: u}
    let eqv : V s ≃ Cs :=
      { toFun := fun w ↦ ⟨w.1.1, w.1.2, w.2⟩
        invFun := fun c ↦ ⟨⟨c.1, c.2.1⟩, c.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hrel : reindexFamily eqv (restrictFamily treeAntichains Cs) = ℰ s := by
      ext G
      dsimp only [ℰ]
      rw [mem_reindexFamily_iff, mem_restrictFamily_iff, mem_restrictFamily_iff,
        mem_restrictFamily_iff]
      have himg : Subtype.val '' (eqv '' G) = Subtype.val '' (Subtype.val '' G) := by
        ext u
        constructor
        · rintro ⟨_, ⟨w, hwG, rfl⟩, rfl⟩
          exact ⟨w.1, ⟨w, hwG, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨w, hwG, rfl⟩, rfl⟩
          exact ⟨eqv w, ⟨w, hwG, rfl⟩, rfl⟩
      rw [himg]
    let iso : CombSpace (ℰ s) ≃L[ℝ] CombSpace (restrictFamily treeAntichains Cs) :=
      (CombSpace.congrEq hrel.symm).toContinuousLinearEquiv.trans
        (CombSpace.reindexLinearIsometryEquiv eqv
          (restrictFamily treeAntichains Cs)).toContinuousLinearEquiv
    exact fun hcopy ↦ (mem_noC0Ideal_iff.mp (hcone s))
      ((NormedSpace.ContainsCopy.congr (ContinuousLinearEquiv.refl ℝ C₀(ℕ, ℝ)) iso).mp hcopy)
  have _ : Countable (minLayer K) := Subtype.val_injective.countable
  have _ : Countable K := Subtype.val_injective.countable
  exact mem_noC0Ideal_iff.mpr
    (not_containsCopy_zeroAtInfty_genFarahFamily hdisj hcov ℰ hfam_eq hno_s)

/-- **Proposition 5.3 (`\label{A-no-c0}`, `ZOO-fin.tex:876–895`)**:
$\mathcal{H}(\mathcal{A}, \neg c_0) = \{H \subseteq 2^{<\mathbb{N}} : H \text{ does not contain
infinite chains}\}$. -/
theorem noC0Ideal_treeAntichains_eq :
    noC0Ideal treeAntichains =
      {H : Set (List Bool) |
        ¬ ∃ C : Set (List Bool), C ⊆ H ∧ C.Infinite ∧
          ∀ s ∈ C, ∀ t ∈ C, NodesComparable s t} := by
  ext H
  rw [mem_ofPred_eq]
  refine ⟨fun hH ⟨C, hCH, hCinf, hCchain⟩ ↦ ?_, fun hno ↦ ?_⟩
  · have hC_mem : C ∈ noC0Ideal treeAntichains := subset_mem_noC0Ideal hCH hH
    have hrest : restrictFamily treeAntichains C = atMostSubsets C 1 := by
      ext G
      rw [mem_restrictFamily_iff, mem_atMostSubsets_iff, treeAntichains_def]
      change (Subtype.val '' G ∈ finiteSubsets (List Bool) ∧
          (Subtype.val '' G).Pairwise NodesIncomparable) ↔ G.Finite ∧ G.ncard ≤ 1
      rw [mem_finiteSubsets_iff]
      refine ⟨fun ⟨hfin, hanti⟩ ↦ ⟨hfin.of_finite_image Subtype.val_injective.injOn, ?_⟩,
        fun ⟨hGfin, hcard⟩ ↦ ⟨hGfin.image Subtype.val, ?_⟩⟩
      · have hsub1 : G.Subsingleton := fun z₁ hz₁ z₂ hz₂ ↦ by
          apply Subtype.ext
          by_contra hne
          exact (hanti (mem_image_of_mem _ hz₁) (mem_image_of_mem _ hz₂) hne).not_comparable
            (hCchain z₁.1 z₁.2 z₂.1 z₂.2)
        rcases hsub1.eq_empty_or_singleton with rfl | ⟨x, rfl⟩ <;> simp
      · have hsub1 : G.Subsingleton := fun z₁ hz₁ z₂ hz₂ ↦ by
          by_contra hne
          have hpair : ({z₁, z₂} : Set C) ⊆ G := fun w hw ↦ by
            rcases mem_insert_iff.mp hw with rfl | hw2
            · exact hz₁
            · exact mem_singleton_iff.mp hw2 ▸ hz₂
          have h2 := ncard_le_ncard hpair hGfin
          rw [ncard_pair hne] at h2
          omega
        rcases hsub1.eq_empty_or_singleton with rfl | ⟨x, rfl⟩ <;> simp
    have : Infinite C := hCinf.to_subtype
    have : Countable C := Subtype.val_injective.countable
    obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := C)
    have hreind : reindexFamily e (atMostSubsets C 1) = atMostSubsets ℕ 1 := by
      ext E
      rw [mem_reindexFamily_iff, mem_atMostSubsets_iff, mem_atMostSubsets_iff,
        finite_image_iff e.injective.injOn, ncard_image_of_injective E e.injective]
    let iso : C₀(ℕ, ℝ) ≃L[ℝ] CombSpace (restrictFamily treeAntichains C) :=
      (CombSpace.atMostOneEquivZeroAtInfty ℕ).symm.toContinuousLinearEquiv.trans <|
        (CombSpace.congrEq hreind.symm).toContinuousLinearEquiv.trans <|
          (CombSpace.reindexLinearIsometryEquiv e (atMostSubsets C 1)).toContinuousLinearEquiv.trans
            (CombSpace.congrEq hrest.symm).toContinuousLinearEquiv
    exact (mem_noC0Ideal_iff.mp hC_mem) (NormedSpace.ContainsCopy.of_continuousLinearEquiv iso)
  · let r (u v : H) : Prop := v.1 <+: u.1 ∧ v.1 ≠ u.1
    have hwf : WellFounded r := by
      rw [WellFounded.wellFounded_iff_has_min]
      intro S hSne
      by_contra hall
      push Not at hall
      obtain ⟨v₀, hv₀⟩ := hSne
      have hex_step (x : S) : ∃ y : S, r y.1 x.1 := by
        obtain ⟨u, huS, hur⟩ := hall x.1 x.2
        exact ⟨⟨u, huS⟩, hur⟩
      choose nxt hnxt using hex_step
      let seq : ℕ → S := fun n ↦ nxt^[n] ⟨v₀, hv₀⟩
      have hstep (n : ℕ) : r (seq (n + 1)).1 (seq n).1 := by
        dsimp only [seq]
        rw [Function.iterate_succ_apply']
        exact hnxt _
      have hpref_le {a b : ℕ} (hab : a ≤ b) : (seq a).1.1 <+: (seq b).1.1 := by
        induction hab with
        | refl => exact List.prefix_refl _
        | step _ ih => exact ih.trans (hstep _).1
      have hlen_mono : StrictMono (fun n ↦ (seq n).1.1.length) :=
        strictMono_nat_of_lt_succ fun n ↦ by
          have hr := hstep n
          exact lt_of_le_of_ne hr.1.length_le fun hlen ↦
            hr.2 (eq_of_prefix_of_length_eq hr.1 hlen)
      refine hno ⟨Set.range (fun n ↦ (seq n).1.1), ?_, ?_, ?_⟩
      · rintro _ ⟨n, rfl⟩; exact (seq n).1.2
      · exact infinite_range_of_injective fun i j hij ↦
          hlen_mono.injective (congrArg List.length hij)
      · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
        rw [nodesComparable_def]
        rcases le_total i j with hij | hji
        · exact Or.inl (hpref_le hij)
        · exact Or.inr (hpref_le hji)
    have hcone_all : ∀ v : H, {t ∈ H | v.1 <+: t} ∈ noC0Ideal treeAntichains := fun v ↦ by
      induction v using hwf.induction with
      | h v ih =>
        let strictCone : Set (List Bool) := {t ∈ H | v.1 <+: t ∧ v.1 ≠ t}
        have hstrict_mem : strictCone ∈ noC0Ideal treeAntichains := by
          refine treeAntichains_cone_partition fun w ↦ ?_
          have hw_H : w.1 ∈ H := w.2.1.1
          have hrv : r ⟨w.1, hw_H⟩ v := w.2.1.2
          have hsub_cone : {u ∈ strictCone | w.1 <+: u} ⊆ {t ∈ H | w.1 <+: t} :=
            fun u ⟨hu_sc, huw⟩ ↦ ⟨hu_sc.1, huw⟩
          exact subset_mem_noC0Ideal hsub_cone (ih ⟨w.1, hw_H⟩ hrv)
        have hcone_eq : {t ∈ H | v.1 <+: t} = {v.1} ∪ strictCone := by
          ext t
          simp only [strictCone, mem_ofPred_eq, mem_union, mem_singleton_iff]
          exact ⟨fun ⟨htH, hvt⟩ ↦ by
              by_cases htv : t = v.1
              · exact Or.inl htv
              · exact Or.inr ⟨htH, hvt, Ne.symm htv⟩,
            fun h ↦ h.elim (fun htv ↦ ⟨htv ▸ v.2, htv ▸ List.prefix_refl _⟩)
              (fun ⟨htH, hvt, _⟩ ↦ ⟨htH, hvt⟩)⟩
        rw [hcone_eq]
        exact union_mem_noC0Ideal (finite_mem_noC0Ideal treeAntichains (finite_singleton v.1))
          hstrict_mem
    exact treeAntichains_cone_partition fun s ↦ hcone_all ⟨s.1, s.2.1⟩

/-- Exact Cantor-space identification `setToCantor '' noC0Ideal treeAntichains =
Descriptive.noInfiniteChainBool`. -/
theorem image_setToCantor_noC0Ideal_treeAntichains :
    setToCantor '' noC0Ideal treeAntichains = Descriptive.noInfiniteChainBool := by
  ext b
  have himg : b ∈ setToCantor '' noC0Ideal treeAntichains ↔
      setToCantor.symm b ∈ noC0Ideal treeAntichains := by
    refine ⟨?_, fun h ↦ ⟨setToCantor.symm b, h, setToCantor.apply_symm_apply b⟩⟩
    rintro ⟨H, hH, rfl⟩
    rwa [setToCantor.symm_apply_apply]
  rw [himg, noC0Ideal_treeAntichains_eq, mem_ofPred_eq, Descriptive.mem_noInfiniteChainBool_iff]
  refine not_congr ⟨fun ⟨C, hCH, hCinf, hCchain⟩ ↦ ?_, fun ⟨c, hsm, hpref, hcb⟩ ↦ ?_⟩
  · classical
    have hinj_len : InjOn List.length C := fun s₁ hs₁ s₂ hs₂ hlen ↦ by
      rcases (nodesComparable_def s₁ s₂).mp (hCchain s₁ hs₁ s₂ hs₂) with h12 | h21
      · exact eq_of_prefix_of_length_eq h12 hlen
      · exact (eq_of_prefix_of_length_eq h21 hlen.symm).symm
    let L : Set ℕ := List.length '' C
    have hL_inf : L.Infinite := hCinf.image hinj_len
    let nxtL (m : ℕ) : ℕ := (hL_inf.exists_gt m).choose
    let lseq : ℕ → ℕ := fun n ↦ nxtL^[n] hL_inf.nonempty.choose
    have hlseq_mono : StrictMono lseq := strictMono_nat_of_lt_succ fun n ↦ by
      dsimp only [lseq]
      rw [Function.iterate_succ_apply']
      exact (hL_inf.exists_gt _).choose_spec.2
    have hlseq_mem (n : ℕ) : lseq n ∈ L := by
      cases n with
      | zero => exact hL_inf.nonempty.choose_spec
      | succ k =>
        dsimp only [lseq]
        rw [Function.iterate_succ_apply']
        exact (hL_inf.exists_gt _).choose_spec.1
    choose c hcC hc_len using fun n ↦ hlseq_mem n
    refine ⟨c, ?_, fun n ↦ ?_, fun n ↦ (mem_setToCantor_symm_iff b (c n)).mp (hCH (hcC n))⟩
    · intro i j hij
      dsimp only
      rw [hc_len i, hc_len j]
      exact hlseq_mono hij
    · rcases (nodesComparable_def (c n) (c (n + 1))).mp
        (hCchain (c n) (hcC n) (c (n + 1)) (hcC (n + 1))) with h12 | h21
      · exact h12
      · exfalso
        have hle := h21.length_le
        rw [hc_len n, hc_len (n + 1)] at hle
        exact not_lt_of_ge hle (hlseq_mono (Nat.lt_succ_self n))
  · have hpref_le {i j : ℕ} (hij : i ≤ j) : c i <+: c j := by
      induction hij with
      | refl => exact List.prefix_refl _
      | step _ ih => exact ih.trans (hpref _)
    refine ⟨Set.range c, ?_, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact (mem_setToCantor_symm_iff b (c n)).mpr (hcb n)
    · exact infinite_range_of_injective fun i j hij ↦
        hsm.injective (congrArg List.length hij)
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      rw [nodesComparable_def]
      rcases le_total i j with hij | hji
      · exact Or.inl (hpref_le hij)
      · exact Or.inr (hpref_le hji)

/-- **Proposition 5.3 ($\boldsymbol{\Pi}^1_1$-completeness, `ZOO-fin.tex:876, 894–895`)**:
$\mathcal{H}(\mathcal{A}, \neg c_0)$ is $\boldsymbol{\Pi}^1_1$-complete in
$2^{2^{<\mathbb{N}}}$. -/
theorem isProjectivePiComplete_noC0Ideal_treeAntichains :
    Descriptive.IsProjectivePiComplete 1 (setToCantor '' noC0Ideal treeAntichains) := by
  rw [image_setToCantor_noC0Ideal_treeAntichains]
  exact Descriptive.isProjectivePiComplete_noInfiniteChainBool

end Proposition53

/-! ### 3. Proposition 5.4 (`\label{A-no-l1}`, `ZOO-fin.tex:899–914`) -/

section Proposition54

/-- Predicate stating that $H \subseteq 2^{<\mathbb{N}}$ can be covered by finitely many chains
($\mathcal{H}_2$ in `ZOO-fin.tex:902`). -/
def IsCoveredByChains (H : Set (List Bool)) : Prop :=
  ∃ (k : ℕ) (C : Fin k → Set (List Bool)),
    (∀ i : Fin k, ∀ s ∈ C i, ∀ t ∈ C i, NodesComparable s t) ∧ H ⊆ ⋃ i : Fin k, C i

theorem isCoveredByChains_def (H : Set (List Bool)) :
    IsCoveredByChains H =
      (∃ (k : ℕ) (C : Fin k → Set (List Bool)),
        (∀ i : Fin k, ∀ s ∈ C i, ∀ t ∈ C i, NodesComparable s t) ∧ H ⊆ ⋃ i : Fin k, C i) := by
  rfl

private theorem isCoveredByChains_union {H₁ H₂ : Set (List Bool)}
    (h₁ : IsCoveredByChains H₁) (h₂ : IsCoveredByChains H₂) :
    IsCoveredByChains (H₁ ∪ H₂) := by
  rcases h₁ with ⟨k₁, C₁, hC₁, hsub₁⟩
  rcases h₂ with ⟨k₂, C₂, hC₂, hsub₂⟩
  refine ⟨k₁ + k₂, Fin.append C₁ C₂, fun i ↦ ?_, fun x hx ↦ ?_⟩
  · refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simpa [Fin.append_left] using hC₁ j
    · simpa [Fin.append_right] using hC₂ j
  · rcases hx with hx₁ | hx₂
    · obtain ⟨j, hj⟩ := mem_iUnion.mp (hsub₁ hx₁)
      exact mem_iUnion.mpr ⟨Fin.castAdd k₂ j, by simpa [Fin.append_left] using hj⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.mp (hsub₂ hx₂)
      exact mem_iUnion.mpr ⟨Fin.natAdd k₁ j, by simpa [Fin.append_right] using hj⟩

private theorem isCoveredByChains_subset {A B : Set (List Bool)} (hAB : A ⊆ B)
    (hB : IsCoveredByChains B) : IsCoveredByChains A := by
  rcases hB with ⟨k, C, hC, hsub⟩
  exact ⟨k, C, hC, hAB.trans hsub⟩

private theorem isCoveredByChains_subsingleton {S : Set (List Bool)} (hS : S.Subsingleton) :
    IsCoveredByChains S := by
  rcases hS.eq_empty_or_singleton with rfl | ⟨s₀, rfl⟩
  · exact ⟨0, fun i ↦ i.elim0, fun i ↦ i.elim0, empty_subset _⟩
  · refine ⟨1, fun _ ↦ {s₀}, fun _ s hs t ht ↦ ?_, fun s hs ↦ mem_iUnion.mpr ⟨0, hs⟩⟩
    rw [mem_singleton_iff.mp hs, mem_singleton_iff.mp ht, nodesComparable_def]
    exact Or.inl (List.prefix_refl _)

/-- Kunen's chain-covering lemma (`\mathcal{H}_1 \subseteq \mathcal{H}_2`, `ZOO-fin.tex:912–914`):
if $H \subseteq 2^{<\mathbb{N}}$ cannot be covered by finitely many chains, then $H$ contains an
infinite antichain. -/
private theorem exists_infinite_antichain_of_not_isCoveredByChains {H : Set (List Bool)}
    (hnot : ¬ IsCoveredByChains H) :
    ∃ A : Set (List Bool), A ⊆ H ∧ A.Infinite ∧ A.Pairwise NodesIncomparable := by
  let cone (s : List Bool) : Set (List Bool) := {t ∈ H | s <+: t}
  have hstep_cone {s : List Bool} (hs : ¬ IsCoveredByChains (cone s)) :
      ∃ b : Bool, ¬ IsCoveredByChains (cone (s ++ [b])) := by
    by_contra hboth
    push Not at hboth
    have hcov_s : cone s ⊆ (H ∩ {s}) ∪ (cone (s ++ [false]) ∪ cone (s ++ [true])) := by
      intro t ⟨htH, hst⟩
      rcases hst with ⟨w, rfl⟩
      cases w with
      | nil => exact Or.inl ⟨by simpa using htH, by simp⟩
      | cons b ws =>
        refine Or.inr ?_
        cases b
        · exact Or.inl ⟨htH, ws, by simp⟩
        · exact Or.inr ⟨htH, ws, by simp⟩
    have hsingle : IsCoveredByChains (H ∩ {s}) :=
      isCoveredByChains_subsingleton (subsingleton_singleton.anti inter_subset_right)
    exact hs (isCoveredByChains_subset hcov_s
      (isCoveredByChains_union hsingle
        (isCoveredByChains_union (hboth false) (hboth true))))
  let BadNode := {s : List Bool // ¬ IsCoveredByChains (cone s)}
  have hroot_bad : ¬ IsCoveredByChains (cone []) := by
    have hcone_nil : cone [] = H := by ext t; simp [cone]
    rwa [hcone_nil]
  choose nextBit hnextBit using fun u : BadNode ↦ hstep_cone u.2
  let branchSeq : ℕ → BadNode :=
    Nat.rec (motive := fun _ ↦ BadNode) ⟨[], hroot_bad⟩
      (fun _ prev ↦ ⟨prev.1 ++ [nextBit prev], hnextBit prev⟩)
  have hbranch_len (n : ℕ) : (branchSeq n).1.length = n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change ((branchSeq n).1 ++ [nextBit (branchSeq n)]).length = n + 1
      simp [ih]
  have hbranch_pref {m n : ℕ} (hmn : m ≤ n) : (branchSeq m).1 <+: (branchSeq n).1 := by
    induction hmn with
    | refl => exact List.prefix_refl _
    | step _ ih =>
      exact ih.trans (List.prefix_append (branchSeq _).1 [nextBit (branchSeq _)])
  let B : Set (List Bool) := {p : List Bool | ∃ n : ℕ, p <+: (branchSeq n).1}
  have hB_chain : ∀ p ∈ B, ∀ q ∈ B, NodesComparable p q := by
    rintro p ⟨m, hpm⟩ q ⟨n, hqn⟩
    rw [nodesComparable_def]
    rcases le_total m n with hmn | hnm
    · exact prefix_comparable_of_prefix (hpm.trans (hbranch_pref hmn)) hqn
    · exact prefix_comparable_of_prefix hpm (hqn.trans (hbranch_pref hnm))
  have hex_off (n : ℕ) : ∃ t ∈ cone (branchSeq n).1, t ∉ B := by
    by_contra hall
    push Not at hall
    exact (branchSeq n).2 ⟨1, fun _ ↦ B, fun _ ↦ hB_chain,
      fun t ht ↦ mem_iUnion.mpr ⟨0, hall t ht⟩⟩
  choose tOff htOff_cone htOff_notB using hex_off
  let kSeq : ℕ → ℕ :=
    Nat.rec (motive := fun _ ↦ ℕ) 0 (fun _ prev ↦ (tOff prev).length + 1)
  have hkSeq_lt (r : ℕ) : kSeq r < kSeq (r + 1) := by
    have hpref : (branchSeq (kSeq r)).1 <+: tOff (kSeq r) := (htOff_cone (kSeq r)).2
    have hlen : kSeq r ≤ (tOff (kSeq r)).length := by
      have := hpref.length_le
      rwa [hbranch_len] at this
    change kSeq r < (tOff (kSeq r)).length + 1
    omega
  have hkSeq_mono : StrictMono kSeq := strictMono_nat_of_lt_succ hkSeq_lt
  have hinc_pair {r₁ r₂ : ℕ} (hlt : r₁ < r₂) :
      NodesIncomparable (tOff (kSeq r₁)) (tOff (kSeq r₂)) := by
    have hle_step : (tOff (kSeq r₁)).length + 1 ≤ kSeq r₂ :=
      hkSeq_mono.monotone (Nat.succ_le_of_lt hlt)
    have hm_pref : (branchSeq (kSeq r₂)).1 <+: tOff (kSeq r₂) := (htOff_cone (kSeq r₂)).2
    have hlen_gt : (tOff (kSeq r₁)).length < (tOff (kSeq r₂)).length := by
      have := hm_pref.length_le
      rw [hbranch_len] at this
      omega
    refine (nodesIncomparable_def _ _).mpr
      ⟨fun h12 ↦ ?_, fun h21 ↦ not_lt_of_ge h21.length_le hlen_gt⟩
    rcases prefix_comparable_of_prefix h12 hm_pref with h_in_B | h_rev
    · exact htOff_notB (kSeq r₁) ⟨kSeq r₂, h_in_B⟩
    · have hlen_rev := h_rev.length_le
      rw [hbranch_len] at hlen_rev
      omega
  let a : ℕ → List Bool := fun r ↦ tOff (kSeq r)
  have ha_inj : Injective a := fun r₁ r₂ heq ↦ by
    dsimp only [a] at heq
    by_contra hne
    rcases lt_trichotomy r₁ r₂ with hlt | h | hgt
    · exact ((nodesIncomparable_def _ _).mp (hinc_pair hlt)).1 (heq ▸ List.prefix_refl _)
    · exact hne h
    · exact ((nodesIncomparable_def _ _).mp (hinc_pair hgt)).1 (heq.symm ▸ List.prefix_refl _)
  refine ⟨Set.range a, ?_, infinite_range_of_injective ha_inj, ?_⟩
  · rintro _ ⟨r, rfl⟩
    exact (htOff_cone (kSeq r)).1
  · rintro _ ⟨r₁, rfl⟩ _ ⟨r₂, rfl⟩ hne
    rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
    · exact hinc_pair hlt
    · exact (hne rfl).elim
    · exact (hinc_pair hgt).symm

private theorem bddAntichainCard_of_isCoveredByChains {H : Set (List Bool)}
    (hcov : IsCoveredByChains H) :
    ∃ M : ℕ, ∀ A ∈ treeAntichains, A ⊆ H → A.ncard ≤ M := by
  classical
  rcases hcov with ⟨k, C, hC, hsub⟩
  refine ⟨k, fun A hA hAH ↦ ?_⟩
  rcases mem_treeAntichains_iff.mp hA with ⟨hAfin, hAanti⟩
  let pickChain (s : A) : Fin k := (mem_iUnion.mp (hsub (hAH s.2))).choose
  have hpick_inj : Injective pickChain := fun s₁ s₂ heq ↦ by
    apply Subtype.ext
    by_contra hne
    have hmem₁ : s₁.1 ∈ C (pickChain s₁) := (mem_iUnion.mp (hsub (hAH s₁.2))).choose_spec
    have hmem₂ : s₂.1 ∈ C (pickChain s₁) := heq ▸ (mem_iUnion.mp (hsub (hAH s₂.2))).choose_spec
    exact (hAanti s₁.2 s₂.2 hne).not_comparable (hC (pickChain s₁) s₁.1 hmem₁ s₂.1 hmem₂)
  have _ : Fintype A := hAfin.fintype
  have hcard_le : Fintype.card A ≤ Fintype.card (Fin k) :=
    Fintype.card_le_of_injective pickChain hpick_inj
  have hcoe : (hAfin.toFinset : Set (List Bool)) = A := hAfin.coe_toFinset
  rw [← hcoe, Set.ncard_coe_finset, Set.Finite.card_toFinset, Fintype.card_fin] at *
  exact hcard_le

private theorem mem_noL1Ideal_treeAntichains_of_bddAntichainCard {H : Set (List Bool)}
    (hbdd : ∃ M : ℕ, ∀ A ∈ treeAntichains, A ⊆ H → A.ncard ≤ M) :
    H ∈ noL1Ideal treeAntichains := by
  rcases hbdd with ⟨M, hM⟩
  rw [noL1Ideal_eq_compl_superset_infinite_cantorClosure, Set.mem_sdiff, mem_ofPred_eq]
  refine ⟨mem_univ H, fun ⟨B, ⟨hBcl, hBinf'⟩, hBH⟩ ↦ ?_⟩
  have hBinf : B.Infinite := mem_infiniteSubsets_iff.mp hBinf'
  obtain ⟨F, hFB, hFcard⟩ := hBinf.exists_subset_card_eq (M + 1)
  have hF_mem : (F : Set (List Bool)) ∈ treeAntichains :=
    (mem_cantorClosure_iff_forall_finite_subset.mp hBcl) (F : Set (List Bool)) hFB F.finite_toSet
  have hle := hM (F : Set (List Bool)) hF_mem (hFB.trans hBH)
  rw [Set.ncard_coe_finset, hFcard] at hle
  omega

/-- **Proposition 5.4 ($\mathcal{H}(\mathcal{A}, \neg \ell_1) = \mathcal{H}_1$,
`ZOO-fin.tex:901`)**. -/
theorem noL1Ideal_treeAntichains_eq_noInfiniteAntichain :
    noL1Ideal treeAntichains =
      {H : Set (List Bool) |
        ¬ ∃ A : Set (List Bool), A ⊆ H ∧ A.Infinite ∧ A.Pairwise NodesIncomparable} := by
  ext H
  rw [mem_ofPred_eq]
  refine ⟨fun hH ⟨A, hAH, hAinf, hAanti⟩ ↦ ?_, fun hno ↦ ?_⟩
  · have hAcl : A ∈ cantorClosure treeAntichains := by
      rw [mem_cantorClosure_iff_forall_finite_subset]
      intro F hFA hFfin
      exact mem_treeAntichains_iff.mpr ⟨hFfin, hAanti.mono hFA⟩
    have hnot := (Set.ext_iff.mp
      (noL1Ideal_eq_compl_superset_infinite_cantorClosure treeAntichains) H).mp hH
    rw [Set.mem_sdiff, mem_ofPred_eq] at hnot
    exact hnot.2 ⟨A, ⟨hAcl, mem_infiniteSubsets_iff.mpr hAinf⟩, hAH⟩
  · have hcov : IsCoveredByChains H := by
      by_contra hncov
      exact hno (exists_infinite_antichain_of_not_isCoveredByChains hncov)
    exact mem_noL1Ideal_treeAntichains_of_bddAntichainCard
      (bddAntichainCard_of_isCoveredByChains hcov)

/-- **Proposition 5.4 ($\mathcal{H}(\mathcal{A}, \neg \ell_1) = \mathcal{H}_2$,
`ZOO-fin.tex:902`)**. -/
theorem noL1Ideal_treeAntichains_eq_coveredByChains :
    noL1Ideal treeAntichains = {H : Set (List Bool) | IsCoveredByChains H} := by
  ext H
  rw [mem_ofPred_eq]
  refine ⟨fun hH ↦ ?_, fun hcov ↦
    mem_noL1Ideal_treeAntichains_of_bddAntichainCard
      (bddAntichainCard_of_isCoveredByChains hcov)⟩
  by_contra hncov
  have hno := (Set.ext_iff.mp noL1Ideal_treeAntichains_eq_noInfiniteAntichain H).mp hH
  exact hno (exists_infinite_antichain_of_not_isCoveredByChains hncov)

/-- **Proposition 5.4 ($\mathcal{H}(\mathcal{A}, \neg \ell_1) = \mathcal{H}_3$,
`ZOO-fin.tex:903`)**. -/
theorem noL1Ideal_treeAntichains_eq_bddAntichainCard :
    noL1Ideal treeAntichains =
      {H : Set (List Bool) | ∃ M : ℕ, ∀ A ∈ treeAntichains, A ⊆ H → A.ncard ≤ M} := by
  ext H
  rw [mem_ofPred_eq]
  exact ⟨fun hH ↦ bddAntichainCard_of_isCoveredByChains
      ((Set.ext_iff.mp noL1Ideal_treeAntichains_eq_coveredByChains H).mp hH),
    mem_noL1Ideal_treeAntichains_of_bddAntichainCard⟩

/-- General helper: for any $\mathcal{G} \in \mathrm{FHC}(\Omega)$, the bounded-$M$-slice family
$\bigcup_{M \in \mathbb{N}} \{H \subseteq \Omega : \forall F \in \mathcal{G},\; F \subseteq H \to
|F| \le M\}$ is $F_\sigma$ in $2^\Omega$. -/
theorem isCantorFSigma_bddSliceFamily {Ω : Type*} (𝒢 : Set (Set Ω)) [IsFHC 𝒢] :
    IsCantorFSigma {H : Set Ω | ∃ M : ℕ, ∀ F ∈ 𝒢, F ⊆ H → F.ncard ≤ M} := by
  classical
  rw [isCantorFSigma_iff_exists_cantorClosed]
  let C : ℕ → Set (Set Ω) := fun M ↦ {H : Set Ω | ∀ F ∈ 𝒢, F ⊆ H → F.ncard ≤ M}
  refine ⟨C, fun M ↦ ?_, ?_⟩
  · rw [isCantorClosed_iff]
    let BadFin := {F : Finset Ω // (F : Set Ω) ∈ 𝒢 ∧ M < F.card}
    have heq : setToCantor '' C M = ⋂ F : BadFin,
        ⋃ s ∈ F.1, {x : Ω → Bool | x s = false} := by
      ext x
      have hx_iff (H : Set Ω) : H ∈ C M ↔ ∀ F : BadFin, ¬ ((F.1 : Set Ω) ⊆ H) := by
        dsimp only [C, BadFin]
        refine ⟨fun hH ⟨F, hF𝒢, hMlt⟩ hFH ↦ ?_, fun hall F hF𝒢 hFH ↦ ?_⟩
        · have hle := hH (F : Set Ω) hF𝒢 hFH
          rw [Set.ncard_coe_finset] at hle
          omega
        · by_contra hgt
          push Not at hgt
          let Ffin : Finset Ω := (IsFHC.finite hF𝒢).toFinset
          have hcard : Ffin.card = F.ncard := by
            have hcoe : (Ffin : Set Ω) = F := (IsFHC.finite hF𝒢).coe_toFinset
            rw [← hcoe, Set.ncard_coe_finset]
          exact hall ⟨Ffin, by simpa [Ffin] using hF𝒢, hcard ▸ hgt⟩
            (by simpa [Ffin] using hFH)
      simp only [mem_image, mem_iInter, mem_iUnion, mem_ofPred_eq]
      refine ⟨fun ⟨H, hH, hHx⟩ F ↦ ?_,
        fun hx ↦ ⟨setToCantor.symm x, (hx_iff _).mpr fun F hFH ↦ ?_,
          setToCantor.apply_symm_apply x⟩⟩
      · subst hHx
        have hnot := (hx_iff H).mp hH F
        rw [Set.not_subset] at hnot
        obtain ⟨s, hsF, hsH⟩ := hnot
        exact ⟨s, Finset.mem_coe.mp hsF, (setToCantor_apply_eq_false_iff H s).mpr hsH⟩
      · obtain ⟨s, hsF, hs_false⟩ := hx F
        have hs_mem : s ∈ setToCantor.symm x := hFH (Finset.mem_coe.mpr hsF)
        have hs_true : x s = true := (mem_setToCantor_symm_iff x s).mp hs_mem
        simp [hs_true] at hs_false
    rw [heq]
    refine isClosed_iInter fun F ↦ F.1.finite_toSet.isClosed_biUnion fun s _ ↦ ?_
    change IsClosed ((fun x : Ω → Bool ↦ x s) ⁻¹' ({false} : Set Bool))
    exact (isClosed_discrete ({false} : Set Bool)).preimage (continuous_apply s)
  · ext H
    simp [C]

/-- **Proposition 5.4 ($F_\sigma$ complexity of $\mathcal{H}(\mathcal{A}, \neg \ell_1)$,
`ZOO-fin.tex:905, 909`)**. -/
theorem isCantorFSigma_noL1Ideal_treeAntichains :
    IsCantorFSigma (noL1Ideal treeAntichains) := by
  rw [noL1Ideal_treeAntichains_eq_bddAntichainCard]
  exact isCantorFSigma_bddSliceFamily treeAntichains

end Proposition54

/-! ### 4. Dual Characterizations for $\mathcal{C}$ (`ZOO-fin.tex:916–918`) -/

section DualTreeChains

/-- **`ZOO-fin.tex:917` (Part 1)**: $\mathcal{H}(\mathcal{C}, \neg c_0) =
\mathcal{H}(\mathcal{A}, \neg \ell_1)$. -/
theorem noC0Ideal_treeChains_eq_noL1Ideal_treeAntichains :
    noC0Ideal treeChains = noL1Ideal treeAntichains := by
  refine Subset.antisymm (fun H hH ↦ ?_) (fun H hH ↦ ?_)
  · rw [noL1Ideal_treeAntichains_eq_noInfiniteAntichain, mem_ofPred_eq]
    rintro ⟨A, hAH, hAinf, hAanti⟩
    have hA_mem : A ∈ noC0Ideal treeChains := subset_mem_noC0Ideal hAH hH
    have hrest : restrictFamily treeChains A = atMostSubsets A 1 := by
      ext G
      rw [mem_restrictFamily_iff, mem_atMostSubsets_iff, treeChains_def]
      change (Subtype.val '' G ∈ finiteSubsets (List Bool) ∧
          ∀ s ∈ Subtype.val '' G, ∀ t ∈ Subtype.val '' G, NodesComparable s t) ↔
        G.Finite ∧ G.ncard ≤ 1
      rw [mem_finiteSubsets_iff]
      refine ⟨fun ⟨hfin, hch⟩ ↦ ⟨hfin.of_finite_image Subtype.val_injective.injOn, ?_⟩,
        fun ⟨hGfin, hcard⟩ ↦ ⟨hGfin.image Subtype.val, ?_⟩⟩
      · have hsub1 : G.Subsingleton := fun z₁ hz₁ z₂ hz₂ ↦ by
          apply Subtype.ext
          by_contra hne
          exact (hAanti z₁.2 z₂.2 hne).not_comparable
            (hch z₁.1 (mem_image_of_mem _ hz₁) z₂.1 (mem_image_of_mem _ hz₂))
        rcases hsub1.eq_empty_or_singleton with rfl | ⟨x, rfl⟩ <;> simp
      · have hsub1 : G.Subsingleton := fun z₁ hz₁ z₂ hz₂ ↦ by
          by_contra hne
          have hpair : ({z₁, z₂} : Set A) ⊆ G := fun w hw ↦ by
            rcases mem_insert_iff.mp hw with rfl | hw2
            · exact hz₁
            · exact mem_singleton_iff.mp hw2 ▸ hz₂
          have h2 := ncard_le_ncard hpair hGfin
          rw [ncard_pair hne] at h2
          omega
        rcases hsub1.eq_empty_or_singleton with rfl | ⟨x, rfl⟩
        · simp
        · rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩
          rw [mem_singleton_iff.mp hw₁, mem_singleton_iff.mp hw₂, nodesComparable_def]
          exact Or.inl (List.prefix_refl _)
    have : Infinite A := hAinf.to_subtype
    have : Countable A := Subtype.val_injective.countable
    obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := A)
    have hreind : reindexFamily e (atMostSubsets A 1) = atMostSubsets ℕ 1 := by
      ext E
      rw [mem_reindexFamily_iff, mem_atMostSubsets_iff, mem_atMostSubsets_iff,
        finite_image_iff e.injective.injOn, ncard_image_of_injective E e.injective]
    let iso : C₀(ℕ, ℝ) ≃L[ℝ] CombSpace (restrictFamily treeChains A) :=
      (CombSpace.atMostOneEquivZeroAtInfty ℕ).symm.toContinuousLinearEquiv.trans <|
        (CombSpace.congrEq hreind.symm).toContinuousLinearEquiv.trans <|
          (CombSpace.reindexLinearIsometryEquiv e (atMostSubsets A 1)).toContinuousLinearEquiv.trans
            (CombSpace.congrEq hrest.symm).toContinuousLinearEquiv
    exact (mem_noC0Ideal_iff.mp hA_mem) (NormedSpace.ContainsCopy.of_continuousLinearEquiv iso)
  · have hcov : IsCoveredByChains H :=
      (Set.ext_iff.mp noL1Ideal_treeAntichains_eq_coveredByChains H).mp hH
    rcases hcov with ⟨k, C, hC, hsub⟩
    have hsingle (i : Fin k) : H ∩ C i ∈ noC0Ideal treeChains := by
      let D : Set (List Bool) := H ∩ C i
      have hrest : restrictFamily treeChains D = finiteSubsets D := by
        ext G
        rw [mem_restrictFamily_iff, mem_treeChains_iff, mem_finiteSubsets_iff]
        refine ⟨fun ⟨hfin, _⟩ ↦ hfin.of_finite_image Subtype.val_injective.injOn,
          fun hGfin ↦ ⟨hGfin.image Subtype.val, ?_⟩⟩
        rintro _ ⟨z₁, _, rfl⟩ _ ⟨z₂, _, rfl⟩
        exact hC i z₁.1 z₁.2.2 z₂.1 z₂.2.2
      rw [mem_noC0Ideal_iff_exh_eq_fin, hrest]
      exact exh_eq_fin_finiteSubsets D
    have hfin_union : ∀ S : Finset (Fin k),
        (⋃ i ∈ S, H ∩ C i) ∈ noC0Ideal treeChains := fun S ↦ by
      induction S using Finset.cons_induction with
      | empty => simpa using empty_mem_noC0Ideal treeChains
      | cons i₀ T hi₀T ih =>
        have hcons_eq : (⋃ i ∈ Finset.cons i₀ T hi₀T, H ∩ C i) =
            (H ∩ C i₀) ∪ ⋃ i ∈ T, H ∩ C i := by
          ext s; simp
        rw [hcons_eq]
        exact union_mem_noC0Ideal (hsingle i₀) ih
    have hH_sub : H ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin k)), H ∩ C i := fun s hs ↦ by
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hsub hs)
      exact mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, hs, hi⟩
    exact subset_mem_noC0Ideal hH_sub (hfin_union Finset.univ)

/-- **`ZOO-fin.tex:917` (Part 2)**: $\mathcal{H}(\mathcal{C}, \neg c_0) = \{H \subseteq
2^{<\mathbb{N}} : X_{\mathcal{C} \upharpoonright H} \simeq \ell_1(H)\}$. -/
theorem noC0Ideal_treeChains_eq_equiv_lp_one :
    noC0Ideal treeChains =
      {H : Set (List Bool) |
        Nonempty (CombSpace (restrictFamily treeChains H) ≃L[ℝ] lp (fun _ : H ↦ ℝ) 1)} := by
  classical
  ext H
  rw [mem_ofPred_eq]
  refine ⟨fun hH ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · have hcov : IsCoveredByChains H :=
      (Set.ext_iff.mp noL1Ideal_treeAntichains_eq_coveredByChains H).mp
        ((Set.ext_iff.mp noC0Ideal_treeChains_eq_noL1Ideal_treeAntichains H).mp hH)
    rcases hcov with ⟨k, C, hC, hsub⟩
    have hl1_norm (y : H → ℝ) :
        combENorm (finiteSubsets H) y ≤
          ((k : ℝ≥0∞) + 1) * combENorm (restrictFamily treeChains H) y := by
      rw [combENorm_eq_iSup_of_forall_finite (fun _ hF ↦ mem_finiteSubsets_iff.mp hF)]
      refine iSup₂_le fun F _ ↦ ?_
      let Fi (i : Fin k) : Finset H := F.filter (fun z ↦ z.1 ∈ C i)
      have hFi_mem (i : Fin k) : (Fi i : Set H) ∈ restrictFamily treeChains H := by
        rw [mem_restrictFamily_iff, mem_treeChains_iff]
        refine ⟨(Fi i).finite_toSet.image Subtype.val, ?_⟩
        rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩
        exact hC i z₁.1 (Finset.mem_filter.mp (Finset.mem_coe.mp hz₁)).2
          z₂.1 (Finset.mem_filter.mp (Finset.mem_coe.mp hz₂)).2
      have hbiU : ∀ S : Finset (Fin k),
          ∑ z ∈ S.biUnion Fi, |y z| ≤ ∑ i ∈ S, ∑ z ∈ Fi i, |y z| := fun S ↦ by
        induction S using Finset.cons_induction with
        | empty => simp
        | cons a T haT ih =>
          have hbi_cons : (Finset.cons a T haT).biUnion Fi = Fi a ∪ T.biUnion Fi := by
            ext z; simp
          rw [hbi_cons, Finset.sum_cons]
          have hunion_le : ∑ z ∈ Fi a ∪ T.biUnion Fi, |y z| ≤
              ∑ z ∈ Fi a, |y z| + ∑ z ∈ T.biUnion Fi, |y z| := by
            have heq_u : Fi a ∪ T.biUnion Fi = Fi a ∪ (T.biUnion Fi \ Fi a) :=
              (Finset.union_sdiff_self_eq_union).symm
            have hsub_sum : ∑ z ∈ T.biUnion Fi \ Fi a, |y z| ≤
                ∑ z ∈ T.biUnion Fi, |y z| :=
              Finset.sum_le_sum_of_subset_of_nonneg (f := fun z ↦ |y z|) Finset.sdiff_subset
                fun z _ _ ↦ abs_nonneg (y z)
            rw [heq_u, Finset.sum_union disjoint_sdiff_self_right]
            linarith
          linarith
      have hF_le : ∑ z ∈ F, |y z| ≤ ∑ i : Fin k, ∑ z ∈ Fi i, |y z| := by
        have hcovF : F ⊆ Finset.univ.biUnion Fi := fun z hz ↦ by
          obtain ⟨i, hi⟩ := mem_iUnion.mp (hsub z.2)
          exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hz, hi⟩⟩
        exact (Finset.sum_le_sum_of_subset_of_nonneg hcovF fun _ _ _ ↦ abs_nonneg _).trans
          (hbiU Finset.univ)
      calc ENNReal.ofReal (∑ z ∈ F, |y z|)
          ≤ ENNReal.ofReal (∑ i : Fin k, ∑ z ∈ Fi i, |y z|) := ENNReal.ofReal_le_ofReal hF_le
        _ = ∑ i : Fin k, ENNReal.ofReal (∑ z ∈ Fi i, |y z|) :=
            ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        _ ≤ ∑ _i : Fin k, combENorm (restrictFamily treeChains H) y :=
            Finset.sum_le_sum fun i _ ↦ by
              rw [combENorm_eq_iSup_of_forall_finite (fun _ hG ↦ IsFHC.finite hG)]
              exact le_iSup₂_of_le (Fi i) (hFi_mem i) le_rfl
        _ = (k : ℝ≥0∞) * combENorm (restrictFamily treeChains H) y := by simp
        _ ≤ ((k : ℝ≥0∞) + 1) * combENorm (restrictFamily treeChains H) y := by
            gcongr
            exact le_self_add
    have hsub_fam : restrictFamily treeChains H ⊆ finiteSubsets H := fun G hG ↦
      mem_finiteSubsets_iff.mpr (IsFHC.finite hG)
    have hinc : ∀ x : CombSpace (finiteSubsets H), IsExhMem (restrictFamily treeChains H) x :=
      fun x ↦ isExhMem_iff_forall_pos.mpr fun ε hε ↦ by
        obtain ⟨E, hE⟩ := isExhMem_iff_forall_pos.mp x.isExhMem ε hε
        exact ⟨E, (combENorm_mono_family hsub_fam _).trans_lt hE⟩
    have hk_eq : ((k : ℝ≥0∞) + 1) = ENNReal.ofReal ((k : ℝ) + 1) := by
      rw [ENNReal.ofReal_add (Nat.cast_nonneg k) zero_le_one, ENNReal.ofReal_natCast,
        ENNReal.ofReal_one]
    have hrev : ∀ y : CombSpace (restrictFamily treeChains H), IsExhMem (finiteSubsets H) y :=
      fun y ↦ isExhMem_iff_forall_pos.mpr fun ε hε ↦ by
        let δ : ℝ := ε / ((k : ℝ) + 2)
        obtain ⟨E, hE⟩ := isExhMem_iff_forall_pos.mp y.isExhMem δ (by positivity)
        refine ⟨E, (hl1_norm (coordProj (E : Set H)ᶜ y)).trans_lt ?_⟩
        have hlt1 : ((k : ℝ≥0∞) + 1) * combENorm (restrictFamily treeChains H)
            (coordProj (E : Set H)ᶜ y) ≤ ((k : ℝ≥0∞) + 1) * ENNReal.ofReal δ := by
          gcongr
        refine hlt1.trans_lt ?_
        rw [hk_eq, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_lt_ofReal_iff hε]
        dsimp only [δ]
        have hpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        rw [← mul_div_assoc, div_lt_iff₀ hpos]
        linarith
    let J : CombSpace (finiteSubsets H) →L[ℝ] CombSpace (restrictFamily treeChains H) :=
      LinearMap.mkContinuous
        { toFun := fun x ↦ ⟨x, hinc x⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
        1 fun x ↦ by
          rw [one_mul, CombSpace.norm_le_iff (norm_nonneg x), CombSpace.ofReal_norm]
          exact combENorm_mono_family hsub_fam x
    let Jinv : CombSpace (restrictFamily treeChains H) →L[ℝ] CombSpace (finiteSubsets H) :=
      LinearMap.mkContinuous
        { toFun := fun y ↦ ⟨y, hrev y⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
        ((k : ℝ) + 1) fun y ↦ by
          have hc_nn : 0 ≤ ((k : ℝ) + 1) * ‖y‖ := mul_nonneg (by positivity) (norm_nonneg y)
          rw [CombSpace.norm_le_iff hc_nn, ENNReal.ofReal_mul (by positivity), ← hk_eq,
            CombSpace.ofReal_norm]
          exact hl1_norm y
    let eqv1 : CombSpace (finiteSubsets H) ≃L[ℝ] CombSpace (restrictFamily treeChains H) :=
      ContinuousLinearEquiv.equivOfInverse J Jinv (fun _ ↦ rfl) (fun _ ↦ rfl)
    exact ⟨eqv1.symm.trans (CombSpace.finiteSubsetsEquivLpOne H).toContinuousLinearEquiv⟩
  · change H ∈ noC0Ideal treeChains
    rw [mem_noC0Ideal_iff]
    have _ : Countable H := Subtype.val_injective.countable
    have hno_fin : ¬ NormedSpace.ContainsCopy ℝ C₀(ℕ, ℝ) (CombSpace (finiteSubsets H)) :=
      (not_containsCopy_zeroAtInfty_iff_exh_eq_fin (finiteSubsets H)).mpr
        (exh_eq_fin_finiteSubsets H)
    let iso : CombSpace (restrictFamily treeChains H) ≃L[ℝ] CombSpace (finiteSubsets H) :=
      e.trans (CombSpace.finiteSubsetsEquivLpOne H).symm.toContinuousLinearEquiv
    exact fun hcopy ↦ hno_fin
      ((NormedSpace.ContainsCopy.congr (ContinuousLinearEquiv.refl ℝ C₀(ℕ, ℝ)) iso).mp hcopy)

/-- **`ZOO-fin.tex:918`**: $\mathcal{H}(\mathcal{C}, \neg \ell_1) =
\mathcal{H}(\mathcal{A}, \neg c_0)$. -/
theorem noL1Ideal_treeChains_eq_noC0Ideal_treeAntichains :
    noL1Ideal treeChains = noC0Ideal treeAntichains := by
  ext H
  rw [noL1Ideal_eq_compl_superset_infinite_cantorClosure, Set.mem_sdiff, mem_ofPred_eq,
    noC0Ideal_treeAntichains_eq, mem_ofPred_eq]
  have hcl_eq : cantorClosure treeChains =
      {B : Set (List Bool) | ∀ s ∈ B, ∀ t ∈ B, NodesComparable s t} := by
    ext B
    rw [mem_cantorClosure_iff_forall_finite_subset, mem_ofPred_eq]
    refine ⟨fun h s hs t ht ↦ ?_, fun hch F hFB hFfin ↦ ?_⟩
    · have hpair : ({s, t} : Set (List Bool)) ∈ treeChains :=
        h ({s, t} : Set (List Bool))
          (fun w hw ↦ by
            rcases mem_insert_iff.mp hw with rfl | hwt
            · exact hs
            · exact mem_singleton_iff.mp hwt ▸ ht)
          ((finite_singleton t).insert s)
      exact (mem_treeChains_iff.mp hpair).2 s (mem_insert s {t}) t
        (mem_insert_of_mem s (mem_singleton t))
    · exact mem_treeChains_iff.mpr ⟨hFfin, fun s hs t ht ↦ hch s (hFB hs) t (hFB ht)⟩
  rw [hcl_eq]
  refine ⟨fun ⟨_, hno⟩ ⟨C, hCH, hCinf, hCch⟩ ↦
      hno ⟨C, ⟨hCch, mem_infiniteSubsets_iff.mpr hCinf⟩, hCH⟩,
    fun hno ↦ ⟨mem_univ H, fun ⟨C, ⟨hCch, hCinf⟩, hCH⟩ ↦
      hno ⟨C, hCH, mem_infiniteSubsets_iff.mp hCinf, hCch⟩⟩⟩

end DualTreeChains

end Papers.arxiv_2404_01733
