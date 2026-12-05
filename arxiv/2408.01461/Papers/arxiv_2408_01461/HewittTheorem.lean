module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: AliReza Olfati and Eliza Wajch,
   "Characterizations of $\mathbb{N}$-compactness and realcompactness via ultrafilters in the
   absence of the axiom of choice", arXiv:2408.01461 (v1), https://arxiv.org/abs/2408.01461.
   Original paper copyright (c) 2024 AliReza Olfati and Eliza Wajch, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2408_01461.CDeltaUltrafilters

/-!
# Modification of Hewitt's Theorem in $\mathbf{ZF}$ and $\mathbf{ZF + CMC}$

This module formalizes Section 5 of Olfati and Wajch (`arXiv:2408.01461v1`), proving:

1. **Lemma 5.1** (`CountableMultipleChoice.isFunctionallyAccessible_of_countable_subset_zeroSets`,
   `CountableMultipleChoice.hasWeakCountableIntersectionProperty_iff_cip`,
   `CountableMultipleChoice.deltaFamily_zeroSets_eq`,
   `CountableMultipleChoice.deltaFamily_cDeltaSets_eq`): under $\mathbf{CMC}$, every countable
   family of zero-sets is functionally accessible, weak c.i.p. coincides with c.i.p. on subfamilies
   of $\mathcal{Z}(X)$, and $\mathcal{Z}(X)$ and $\mathcal{CO}_\delta(X)$ are closed under
   countable intersections.
2. **Lemma 5.2** (`closure_emb_image_inter_zeroSets`): in $v_{\mathbb{R}(\infty)}\mathbf{X}$,
   closures of zero-sets of a Tychonoff space $\mathbf{X}$ commute with binary intersections.
3. **Theorem 5.3 / Theorem 1.7(ii)**
   (`isRealcompactSpace_iff_hasNoFreeWeakCIPZUltrafilter`): in $\mathbf{ZF}$, a Tychonoff space is
   realcompact if and only if every $z$-ultrafilter with the weak countable intersection property
   is fixed.
4. **Corollary 5.4 / Theorem 1.7(iii)**
   (`isRealcompactSpace_iff_hasNoFreeCIPSetUltrafilter_zeroSets_of_pseudoMetricSpace` and
   `CountableMultipleChoice.isRealcompactSpace_iff_hasNoFreeCIPSetUltrafilter_zeroSets`):
   Hewitt's ultrafilter characterization holds unconditionally in $\mathbf{ZF}$ for metrizable
   spaces and in $\mathbf{ZF + CMC}$ for arbitrary Tychonoff spaces.

## Main declarations

- `CountableMultipleChoice.isFunctionallyAccessible_of_countable_subset_zeroSets`
- `CountableMultipleChoice.hasWeakCountableIntersectionProperty_iff_cip`
- `CountableMultipleChoice.deltaFamily_zeroSets_eq`
- `CountableMultipleChoice.deltaFamily_cDeltaSets_eq`
- `closure_emb_image_inter_zeroSets`
- `isRealcompactSpace_iff_hasNoFreeWeakCIPZUltrafilter`
- `isRealcompactSpace_iff_hasNoFreeCIPSetUltrafilter_zeroSets_of_pseudoMetricSpace`
- `CountableMultipleChoice.isRealcompactSpace_iff_hasNoFreeCIPSetUltrafilter_zeroSets`

## Source correspondence

- `main.tex` (`\label{s5:l1}`):
  `CountableMultipleChoice.isFunctionallyAccessible_of_countable_subset_zeroSets`,
  `CountableMultipleChoice.hasWeakCountableIntersectionProperty_iff_cip`,
  `CountableMultipleChoice.deltaFamily_zeroSets_eq`,
  `CountableMultipleChoice.deltaFamily_cDeltaSets_eq`.
- `\label{s5:l2}`: `closure_emb_image_inter_zeroSets`.
- `\label{s5:t3}` & `\label{s1:t7}` item (ii):
  `isRealcompactSpace_iff_hasNoFreeWeakCIPZUltrafilter`.
- `\label{s5:c4}` & `\label{s1:t7}` item (iii):
  `isRealcompactSpace_iff_hasNoFreeCIPSetUltrafilter_zeroSets_of_pseudoMetricSpace`,
  `CountableMultipleChoice.isRealcompactSpace_iff_hasNoFreeCIPSetUltrafilter_zeroSets`.
-/

@[expose] public section

namespace Papers.arxiv_2408_01461

open Filter Function Set Topology TopologicalSpace unitInterval
open scoped OnePoint Papers.arxiv_2408_01461

universe u

/-! ### 1. Functional accessibility and $\sigma$-closure of $\mathcal{Z}(X)$ under
$\mathbf{CMC}$ (Lemma 5.1) -/

/-- **Lemma 5.1(i)**: Under `CountableMultipleChoice.{u}`, every countable family of zero-sets in
a topological space $X : \mathrm{Type}\ u$ is functionally accessible. -/
theorem CountableMultipleChoice.isFunctionallyAccessible_of_countable_subset_zeroSets
    (hCMC : CountableMultipleChoice.{u}) {X : Type u} [TopologicalSpace X]
    {ℱ : Set (Set X)} (hℱ : ℱ ⊆ zeroSets X) (hcnt : ℱ.Countable) :
    IsFunctionallyAccessible ℱ := by
  rcases ℱ.eq_empty_or_nonempty with rfl | hne
  · exact isFunctionallyAccessible_iff_exists.mpr ⟨fun Z ↦ Z.2.elim, fun Z ↦ Z.2.elim⟩
  · obtain ⟨e, he⟩ := hcnt.exists_surjective hne
    let 𝒜 : ℕ → Set C(X, ℝ) := fun n ↦ {f : C(X, ℝ) | f.zeroSet = (e n).1}
    have h𝒜_ne : ∀ n : ℕ, (𝒜 n).Nonempty := fun n ↦ mem_zeroSets_iff.mp (hℱ (e n).2)
    obtain ⟨F, hF⟩ := countableMultipleChoice_iff_finset.mp hCMC 𝒜 h𝒜_ne
    let g : ℕ → C(X, ℝ) := fun n ↦ ∑ f ∈ F n, f * f
    have hg_zero : ∀ n : ℕ, (g n).zeroSet = (e n).1 := fun n ↦ by
      rw [ContinuousMap.zeroSet_def]; ext x
      simp only [mem_preimage, mem_singleton_iff, g, ContinuousMap.coe_sum,
        ContinuousMap.coe_mul, Finset.sum_apply, Pi.mul_apply]
      rw [Finset.sum_eq_zero_iff_of_nonneg fun f _ ↦ mul_self_nonneg (f x)]
      refine ⟨fun h ↦ ?_, fun hx f hfF ↦ ?_⟩
      · obtain ⟨f₀, hf₀⟩ := (hF n).1
        have hfx : f₀ x = 0 := mul_self_eq_zero.mp (h f₀ hf₀)
        rw [← ((hF n).2 hf₀)]
        exact hfx
      · have hfx : f x = 0 := by rw [← ((hF n).2 hfF)] at hx; exact hx
        simp [hfx]
    classical
    refine isFunctionallyAccessible_iff_exists.mpr
      ⟨fun Z ↦ g (Nat.find (he Z)), fun Z ↦ ?_⟩
    rw [hg_zero, Nat.find_spec (he Z)]

/-- **Lemma 5.1(ii)**: Under `CountableMultipleChoice.{u}`, a family $\mathcal{U} \subseteq
\mathcal{Z}(X)$ has the weak countable intersection property if and only if it has the countable
intersection property. -/
theorem CountableMultipleChoice.hasWeakCountableIntersectionProperty_iff_cip
    (hCMC : CountableMultipleChoice.{u}) {X : Type u} [TopologicalSpace X]
    {𝒰 : Set (Set X)} (h𝒰 : 𝒰 ⊆ zeroSets X) :
    HasWeakCountableIntersectionProperty 𝒰 ↔ HasCountableIntersectionProperty 𝒰 := by
  refine ⟨fun hwcip ↦ hasCountableIntersectionProperty_iff_forall_countable_nonempty.mpr
    fun ℱs hsub hcnt hne ↦ hwcip ℱs hsub hne hcnt
      (hCMC.isFunctionallyAccessible_of_countable_subset_zeroSets (hsub.trans h𝒰) hcnt),
    hasWeakCountableIntersectionProperty_of_cip⟩

/-- **Lemma 5.1(iii), part 1**: Under `CountableMultipleChoice.{u}`, $\mathcal{Z}(X)$ is closed
under countable intersections ($\mathcal{Z}(X)_\delta = \mathcal{Z}(X)$). -/
theorem CountableMultipleChoice.deltaFamily_zeroSets_eq
    (hCMC : CountableMultipleChoice.{u}) (X : Type u) [TopologicalSpace X] :
    deltaFamily (zeroSets X) = zeroSets X := by
  refine Subset.antisymm (fun Z hZ ↦ ?_) (subset_deltaFamily (zeroSets X))
  obtain ⟨Zn, hZn, rfl⟩ := mem_deltaFamily_iff_exists_nat_iInter.mp hZ
  have hacc := hCMC.isFunctionallyAccessible_of_countable_subset_zeroSets
    (range_subset_iff.mpr hZn) (countable_range Zn)
  obtain ⟨f, hf⟩ := hacc.2
  have heq : (⋂ n : ℕ, Zn n) = ⋂ n : ℕ, (f ⟨Zn n, mem_range_self n⟩).zeroSet :=
    iInter_congr fun n ↦ (hf ⟨Zn n, mem_range_self n⟩).symm
  rw [heq]
  exact iInter_mem_zeroSets fun n ↦ mem_zeroSets_iff.mpr ⟨_, rfl⟩

/-- **Lemma 5.1(iii), part 2**: Under `CountableMultipleChoice.{u}`, $\mathcal{CO}_\delta(X)$ is
closed under countable intersections ($\mathcal{CO}_\delta(X)_\delta = \mathcal{CO}_\delta(X)$). -/
theorem CountableMultipleChoice.deltaFamily_cDeltaSets_eq
    (hCMC : CountableMultipleChoice.{u}) (X : Type u) [TopologicalSpace X] :
    deltaFamily (cDeltaSets X) = cDeltaSets X :=
  hCMC.deltaFamily_deltaFamily_eq
    (fun _ hA _ hB ↦ union_mem_clopenSets hA hB)
    (fun _ hA _ hB ↦ inter_mem_clopenSets hA hB)

/-! ### 2. Binary intersections of zero-set closures in $v_{\mathbb{R}(\infty)}\mathbf{X}$
(Lemma 5.2) -/

/-- **Lemma 5.2**: For a Tychonoff space $X$ and $Z_1, Z_2 \in \mathcal{Z}(X)$, closures in
$v_{\mathbb{R}(\infty)}X$ satisfy
$\mathrm{cl}(e[Z_1]) \cap \mathrm{cl}(e[Z_2]) = \mathrm{cl}(e[Z_1 \cap Z_2])$. -/
theorem closure_emb_image_inter_zeroSets {X : Type u} [TopologicalSpace X] [T35Space X]
    {Z₁ Z₂ : Set X} (hZ₁ : Z₁ ∈ zeroSets X) (hZ₂ : Z₂ ∈ zeroSets X) :
    let ext := hewittECompactExtension (OnePoint ℝ) X
      (isECompletelyRegular_onePoint_real_of_t35Space X)
    closure (ext.emb '' Z₁) ∩ closure (ext.emb '' Z₂) = closure (ext.emb '' (Z₁ ∩ Z₂)) := by
  dsimp only
  let ext := hewittECompactExtension (OnePoint ℝ) X
    (isECompletelyRegular_onePoint_real_of_t35Space X)
  have hext := hewittECompactExtension_isHewittECompactExtension
    (isECompletelyRegular_onePoint_real_of_t35Space X)
  have _ : T2Space ext.carrier := hext.1.t2Space
  have _ : T35Space ext.carrier :=
    have : CompactSpace (↥(univ : Set C(X, OnePoint ℝ)) → OnePoint ℝ) := Pi.compactSpace
    have : NormalSpace (↥(univ : Set C(X, OnePoint ℝ)) → OnePoint ℝ) :=
      NormalSpace.of_compactSpace_r1Space
    IsEmbedding.subtypeVal.t35Space
  refine Subset.antisymm (fun p ⟨hp₁, hp₂⟩ ↦ ?_)
    (subset_inter (closure_mono (image_mono inter_subset_left))
      (closure_mono (image_mono inter_subset_right)))
  by_contra hp_not
  obtain ⟨φ, hφc, hφp, hφ_cl⟩ := CompletelyRegularSpace.completely_regular p
    (closure (ext.emb '' (Z₁ ∩ Z₂))) isClosed_closure hp_not
  let Φ : C(ext.carrier, ℝ) := ⟨fun q ↦ (φ q : ℝ), continuous_subtype_val.comp hφc⟩
  let TX : Set X := ext.emb ⁻¹' (Φ ⁻¹' Set.Iic (1 / 2))
  have hTX : TX ∈ zeroSets X :=
    preimage_mem_zeroSets_of_continuous ext.continuous_emb (preimage_Iic_mem_zeroSets Φ (1 / 2))
  have hdisj : Disjoint (Z₁ ∩ TX) (Z₂ ∩ TX) := by
    rw [Set.disjoint_iff]; intro x ⟨⟨hx₁, hxT⟩, ⟨hx₂, _⟩⟩
    have hφ1 : Φ (ext.emb x) = 1 :=
      congrArg Subtype.val (hφ_cl (subset_closure ⟨x, ⟨hx₁, hx₂⟩, rfl⟩))
    have hx_le : Φ (ext.emb x) ≤ 1 / 2 := hxT
    have hle : (1 : ℝ) ≤ 1 / 2 := hφ1 ▸ hx_le; norm_num at hle
  obtain ⟨fA, hfA⟩ := mem_zeroSets_iff_exists_unitInterval.mp (inter_mem_zeroSets hZ₁ hTX)
  obtain ⟨fB, hfB⟩ := mem_zeroSets_iff_exists_unitInterval.mp (inter_mem_zeroSets hZ₂ hTX)
  have hpos : ∀ x : X, 0 < (fA x : ℝ) + (fB x : ℝ) := fun x ↦ by
    refine lt_of_le_of_ne (add_nonneg (fA x).2.1 (fB x).2.1) fun hsum ↦ ?_
    obtain ⟨hAx, hBx⟩ := (add_eq_zero_iff_of_nonneg (fA x).2.1 (fB x).2.1).mp hsum.symm
    have hx1 : x ∈ Z₁ ∩ TX := by rw [hfA]; exact Subtype.ext hAx
    have hx2 : x ∈ Z₂ ∩ TX := by rw [hfB]; exact Subtype.ext hBx
    exact Set.disjoint_left.mp hdisj hx1 hx2
  let h : C(X, OnePoint ℝ) :=
    ⟨fun x ↦ (((fA x : ℝ) / ((fA x : ℝ) + (fB x : ℝ)) : ℝ) : OnePoint ℝ),
      OnePoint.continuous_coe.comp
        ((continuous_subtype_val.comp fA.continuous).div
          ((continuous_subtype_val.comp fA.continuous).add
            (continuous_subtype_val.comp fB.continuous))
          fun x ↦ (hpos x).ne')⟩
  obtain ⟨H, hH⟩ := hext.2 h
  have hp_sub : ∀ {A : Set X}, p ∈ closure (ext.emb '' A) →
      p ∈ closure (ext.emb '' (A ∩ TX)) := fun {A} hpA ↦ by
    rw [mem_closure_iff]; intro O hOo hpO
    have hp_lt : p ∈ Φ ⁻¹' Set.Iio (1 / 2) := by change (φ p : ℝ) < 1 / 2; rw [hφp]; norm_num
    obtain ⟨_, ⟨⟨hqO, hq_lt⟩, ⟨a, haA, rfl⟩⟩⟩ := mem_closure_iff.mp hpA
      (O ∩ Φ ⁻¹' Set.Iio (1 / 2)) (hOo.inter (isOpen_Iio.preimage Φ.continuous)) ⟨hpO, hp_lt⟩
    exact ⟨ext.emb a, hqO, ⟨a, ⟨haA, hq_lt.le⟩, rfl⟩⟩
  have hA_sub : closure (ext.emb '' (Z₁ ∩ TX)) ⊆ H ⁻¹' {((0 : ℝ) : OnePoint ℝ)} := by
    refine closure_minimal ?_ (isClosed_singleton.preimage H.continuous)
    rintro _ ⟨x, hxA, rfl⟩
    rw [hfA] at hxA
    have hAx0 : (fA x : ℝ) = 0 := congrArg Subtype.val hxA
    change H (ext.emb x) = ((0 : ℝ) : OnePoint ℝ)
    rw [hH x]
    change (((fA x : ℝ) / ((fA x : ℝ) + (fB x : ℝ)) : ℝ) : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ)
    rw [hAx0, zero_div]
  have hB_sub : closure (ext.emb '' (Z₂ ∩ TX)) ⊆ H ⁻¹' {((1 : ℝ) : OnePoint ℝ)} := by
    refine closure_minimal ?_ (isClosed_singleton.preimage H.continuous)
    rintro _ ⟨x, hxB, rfl⟩
    rw [hfB] at hxB
    have hBx0 : (fB x : ℝ) = 0 := congrArg Subtype.val hxB
    have hAx_ne : (fA x : ℝ) ≠ 0 := by have hp := hpos x; rw [hBx0, add_zero] at hp; exact hp.ne'
    change H (ext.emb x) = ((1 : ℝ) : OnePoint ℝ)
    rw [hH x]
    change (((fA x : ℝ) / ((fA x : ℝ) + (fB x : ℝ)) : ℝ) : OnePoint ℝ) = ((1 : ℝ) : OnePoint ℝ)
    rw [hBx0, add_zero, div_self hAx_ne]
  have h01 : ((0 : ℝ) : OnePoint ℝ) = ((1 : ℝ) : OnePoint ℝ) :=
    (hA_sub (hp_sub hp₁)).symm.trans (hB_sub (hp_sub hp₂))
  exact zero_ne_one (Option.some.inj h01)

/-! ### 3. Hewitt's Theorem in $\mathbf{ZF}$ via Weak C.I.P. (Theorem 5.3 / Theorem 1.7(ii)) -/

private noncomputable def tailCutoffFun (n : ℕ) : OnePoint ℝ → ℝ
  | none => 0
  | some r => max 0 ((n + 1 : ℝ) - |r|)

/-- Auxiliary continuous cutoff function on `OnePoint ℝ` vanishing on `{∞} ∪ {r | n + 1 ≤ |r|}`. -/
private noncomputable def tailCutoffOnePointReal (n : ℕ) : C(OnePoint ℝ, ℝ) where
  toFun := tailCutoffFun n
  continuous_toFun := by
    rw [continuous_def]; intro U hUo
    by_cases h0 : (0 : ℝ) ∈ U
    · have hcompl_sub : tailCutoffFun n ⁻¹' U ⊇
          ((OnePoint.some : ℝ → OnePoint ℝ) '' Set.Icc (-(n + 1 : ℝ)) (n + 1 : ℝ))ᶜ := by
        intro z hz
        cases z using OnePoint.rec with
        | infty => exact h0
        | coe r =>
          have hr_not : r ∉ Set.Icc (-(n + 1 : ℝ)) (n + 1 : ℝ) := fun hr ↦
            hz ⟨r, hr, rfl⟩
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hr_not
          have habs : (n + 1 : ℝ) ≤ |r| := by
            rcases hr_not with hlt | hgt
            · linarith [neg_abs_le r]
            · linarith [le_abs_self r]
          have hval : tailCutoffFun n (r : OnePoint ℝ) = 0 := max_eq_left (by linarith)
          change tailCutoffFun n (r : OnePoint ℝ) ∈ U
          rw [hval]; exact h0
      have hopen_coe : IsOpen ((OnePoint.some : ℝ → OnePoint ℝ) ⁻¹' (tailCutoffFun n ⁻¹' U)) :=
        hUo.preimage (continuous_const.max (continuous_const.sub continuous_abs))
      have hopen_inf : IsOpen (((OnePoint.some : ℝ → OnePoint ℝ) ''
          Set.Icc (-(n + 1 : ℝ)) (n + 1 : ℝ))ᶜ) :=
        OnePoint.isOpen_compl_image_coe.mpr ⟨isClosed_Icc, isCompact_Icc⟩
      have hunion : tailCutoffFun n ⁻¹' U =
          ((OnePoint.some : ℝ → OnePoint ℝ) ''
            ((OnePoint.some : ℝ → OnePoint ℝ) ⁻¹' (tailCutoffFun n ⁻¹' U))) ∪
          ((OnePoint.some : ℝ → OnePoint ℝ) '' Set.Icc (-(n + 1 : ℝ)) (n + 1 : ℝ))ᶜ := by
        ext z; cases z using OnePoint.rec with
        | infty =>
          change tailCutoffFun n ∞ ∈ U ↔ _
          simp [tailCutoffFun, h0]
        | coe r =>
          simp only [mem_union, mem_image, OnePoint.coe_eq_coe, exists_eq_right, mem_preimage]
          exact ⟨fun h ↦ Or.inl h, fun h ↦ h.elim id fun hc ↦ hcompl_sub hc⟩
      rw [hunion]
      exact (OnePoint.isOpen_image_coe.mpr hopen_coe).union hopen_inf
    · have hsub : tailCutoffFun n ⁻¹' U =
          (OnePoint.some : ℝ → OnePoint ℝ) ''
            {r : ℝ | max 0 ((n + 1 : ℝ) - |r|) ∈ U} := by
        ext z; cases z using OnePoint.rec with
        | infty =>
          change tailCutoffFun n ∞ ∈ U ↔ _
          simp [tailCutoffFun, h0]
        | coe r => simp [tailCutoffFun]
      rw [hsub]
      exact OnePoint.isOpen_image_coe.mpr
        (hUo.preimage (continuous_const.max (continuous_const.sub continuous_abs)))

/-- **Theorem 5.3 / Theorem 1.7(ii)** (in $\mathbf{ZF}$): for every Tychonoff space $\mathbf{X}$,
$\mathbf{X}$ is realcompact if and only if every $z$-ultrafilter in $\mathbf{X}$ with the weak
countable intersection property is fixed. -/
theorem isRealcompactSpace_iff_hasNoFreeWeakCIPZUltrafilter (X : Type u)
    [TopologicalSpace X] [T35Space X] :
    IsRealcompactSpace X ↔
      ∀ 𝒰 : Set (Set X), IsSetUltrafilter (zeroSets X) 𝒰 →
        HasWeakCountableIntersectionProperty 𝒰 → ¬ IsFreeSetFilter 𝒰 := by
  let ext := hewittECompactExtension (OnePoint ℝ) X
    (isECompletelyRegular_onePoint_real_of_t35Space X)
  have hext := hewittECompactExtension_isHewittECompactExtension
    (isECompletelyRegular_onePoint_real_of_t35Space X)
  have _ : T2Space ext.carrier := hext.1.t2Space
  have _ : T35Space ext.carrier :=
    have : CompactSpace (↥(univ : Set C(X, OnePoint ℝ)) → OnePoint ℝ) := Pi.compactSpace
    have : NormalSpace (↥(univ : Set C(X, OnePoint ℝ)) → OnePoint ℝ) :=
      NormalSpace.of_compactSpace_r1Space
    IsEmbedding.subtypeVal.t35Space
  refine ⟨fun hX 𝒰 h𝒰 hwcip hfree ↦ ?_, fun hnofree ↦ ?_⟩
  · -- Direction (→): construct `p ∈ ⋂_{U ∈ 𝒰} cl(e[U])` in `v_{ℝ(∞)} X` without choice
    let J := ↥(univ : Set C(X, OnePoint ℝ))
    let 𝒜 : J → Set (Set (OnePoint ℝ)) := fun j ↦
      {K : Set (OnePoint ℝ) |
        ∃ U ∈ 𝒰, K = closure ((fun q : ext.carrier ↦ q.1 j) '' (ext.emb '' U))}
    have h𝒜_ne : ∀ j : J, (⋂₀ 𝒜 j).Nonempty := fun j ↦ by
      have h𝒜_eq : ⋂₀ 𝒜 j =
          ⋂ U : ↥𝒰, closure ((fun q : ext.carrier ↦ q.1 j) '' (ext.emb '' U.1)) := by
        ext z
        simp only [mem_sInter, mem_ofPred_eq, 𝒜, forall_exists_index, and_imp,
          mem_iInter, Subtype.forall]
        exact ⟨fun h a ha ↦ h _ a ha rfl, fun h _ a ha hK ↦ hK ▸ h a ha⟩
      rw [h𝒜_eq, ← univ_inter (⋂ U : ↥𝒰, _)]
      refine IsCompact.inter_iInter_nonempty isCompact_univ
        (fun U : ↥𝒰 ↦ closure ((fun q : ext.carrier ↦ q.1 j) '' (ext.emb '' U.1)))
        (fun _ ↦ isClosed_closure) fun S ↦ ?_
      have hS_ne : (⋂ U ∈ S, U.1).Nonempty := by
        classical
        induction S using Finset.induction_on with
        | empty =>
          obtain ⟨U₀, hU₀⟩ := h𝒰.1.1.1
          obtain ⟨x, _⟩ := h𝒰.1.1.nonempty_of_mem hU₀
          exact ⟨x, by simp⟩
        | insert U T _ ih =>
          obtain ⟨x, hx⟩ := ih
          have hUT : ⋂ W ∈ insert U T, W.1 ∈ 𝒰 :=
            h𝒰.1.biInter_mem (fun _ hA _ hB ↦ inter_mem_zeroSets hA hB)
              univ_mem_zeroSets (fun W _ ↦ W.2)
          exact h𝒰.1.1.nonempty_of_mem hUT
      obtain ⟨x, hx⟩ := hS_ne
      refine ⟨(ext.emb x).1 j, mem_univ _, mem_iInter₂.mpr fun U hUS ↦ subset_closure ?_⟩
      exact ⟨ext.emb x, mem_image_of_mem _ (mem_iInter₂.mp hx U hUS), rfl⟩
    classical
    let pVal : J → OnePoint ℝ := fun j ↦
      if hinf : (∞ : OnePoint ℝ) ∈ ⋂₀ 𝒜 j then ∞
      else ((sSup ((OnePoint.some : ℝ → OnePoint ℝ) ⁻¹' (⋂₀ 𝒜 j)) : ℝ) : OnePoint ℝ)
    have hpVal_mem : ∀ j : J, pVal j ∈ ⋂₀ 𝒜 j := fun j ↦ by
      dsimp only [pVal]
      split_ifs with hinf
      · exact hinf
      · have hclosed_A : IsClosed (⋂₀ 𝒜 j) := by
          refine isClosed_sInter fun K hK ↦ ?_
          obtain ⟨U, _, rfl⟩ := hK
          exact isClosed_closure
        have hcomp_A : IsCompact (⋂₀ 𝒜 j) := hclosed_A.isCompact
        let B : Set ℝ := (OnePoint.some : ℝ → OnePoint ℝ) ⁻¹' (⋂₀ 𝒜 j)
        have hB_ne : B.Nonempty := by
          obtain ⟨z, hz⟩ := h𝒜_ne j
          cases z using OnePoint.rec with
          | infty => exact absurd hz hinf
          | coe r => exact ⟨r, hz⟩
        have hB_comp : IsCompact B := by
          have himg : (OnePoint.some : ℝ → OnePoint ℝ) '' B = ⋂₀ 𝒜 j := by
            ext z; cases z using OnePoint.rec with
            | infty => simp [B, hinf]
            | coe r => simp [B]
          rw [OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.isCompact_iff, himg]
          exact hcomp_A
        exact hB_comp.sSup_mem hB_ne
    have hNormal_onePt : NormalSpace (OnePoint ℝ) := NormalSpace.of_compactSpace_r1Space
    have hp_sub_box : ∀ (K : Finset J) (O : J → Set (OnePoint ℝ)),
        (∀ j ∈ K, IsOpen (O j) ∧ pVal j ∈ O j) →
        ∃ Z : Set X, Z ∈ 𝒰 ∧ ∀ x ∈ Z, ∀ j ∈ K, (ext.emb x).1 j ∈ O j := by
      intro K O hO
      have hV_ex : ∀ j : K, ∃ ψ : C(OnePoint ℝ, ℝ),
          ψ (pVal j.1) = 0 ∧ ∀ z ∉ O j.1, ψ z = 1 := fun j ↦ by
        obtain ⟨f, hfp, hfO, _⟩ := exists_continuous_zero_one_of_isClosed isClosed_singleton
          (hO j.1 j.2).1.isClosed_compl
          (Set.disjoint_singleton_left.mpr fun hnot ↦ hnot (hO j.1 j.2).2)
        exact ⟨f, hfp (mem_singleton _), fun z hz ↦ hfO hz⟩
      choose ψ hψp hψO using hV_ex
      let Z : K → Set X := fun j ↦
        ext.emb ⁻¹' ((fun q : ext.carrier ↦ q.1 j.1) ⁻¹' ((ψ j) ⁻¹' Set.Iic (1 / 2)))
      have hZ_zero : ∀ j : K, Z j ∈ zeroSets X := fun j ↦
        preimage_mem_zeroSets_of_continuous
          (((continuous_apply j.1).comp continuous_subtype_val).comp ext.continuous_emb)
          (preimage_Iic_mem_zeroSets (ψ j) (1 / 2))
      have hZ_mem : ∀ j : K, Z j ∈ 𝒰 := fun j ↦ by
        refine ((isSetUltrafilter_iff_forall_inter_nonempty
          (fun _ hA _ hB ↦ inter_mem_zeroSets hA hB) h𝒰.1.1).mp h𝒰)
          (Z j) (hZ_zero j) fun U hU ↦ ?_
        have hpj : pVal j.1 ∈ closure ((fun q : ext.carrier ↦ q.1 j.1) '' (ext.emb '' U)) :=
          mem_sInter.mp (hpVal_mem j.1) _ ⟨U, hU, rfl⟩
        have hopen_nhds : IsOpen ((ψ j) ⁻¹' Set.Iio (1 / 2)) :=
          isOpen_Iio.preimage (ψ j).continuous
        have hp_nhds : pVal j.1 ∈ (ψ j) ⁻¹' Set.Iio (1 / 2) := by
          change ψ j (pVal j.1) < 1 / 2; rw [hψp j]; norm_num
        obtain ⟨_, ⟨hq_lt, ⟨_, ⟨x, hxU, rfl⟩, rfl⟩⟩⟩ :=
          mem_closure_iff.mp hpj _ hopen_nhds hp_nhds
        exact ⟨x, le_of_lt hq_lt, hxU⟩
      refine ⟨⋂ j : K, Z j, by
        have hbi : (⋂ j ∈ (Finset.univ : Finset K), Z j) = ⋂ j : K, Z j := by simp
        rw [← hbi]
        exact h𝒰.1.biInter_mem (fun _ hA _ hB ↦ inter_mem_zeroSets hA hB) univ_mem_zeroSets
          (fun j _ ↦ hZ_mem j), fun x hx j hj ↦ ?_⟩
      by_contra hxO
      have hle : ψ ⟨j, hj⟩ ((ext.emb x).1 j) ≤ 1 / 2 := mem_iInter.mp hx ⟨j, hj⟩
      rw [hψO ⟨j, hj⟩ _ hxO] at hle
      norm_num at hle
    have hpVal_P : pVal ∈ genExtensionCarrier (univ : Set C(X, OnePoint ℝ)) := by
      rw [genExtensionCarrier_def, mem_closure_iff]; intro O hOo hpO
      rw [isOpen_pi_iff] at hOo
      obtain ⟨K, U, hUo, hpU⟩ := hOo pVal hpO
      obtain ⟨Z, hZ𝒰, hZO⟩ := hp_sub_box K U hUo
      obtain ⟨x, hxZ⟩ := h𝒰.1.1.nonempty_of_mem hZ𝒰
      exact ⟨evalMap (univ : Set C(X, OnePoint ℝ)) x, hpU (fun j hj ↦ hZO x hxZ j hj),
        mem_range_self x⟩
    let p : ext.carrier := ⟨pVal, hpVal_P⟩
    have hp_inter : ∀ U ∈ 𝒰, p ∈ closure (ext.emb '' U) := fun U hU ↦ by
      rw [mem_closure_iff]; intro O hOo hpO
      obtain ⟨W, hWo, hWeq⟩ := IsInducing.subtypeVal.isOpen_iff.mp hOo
      have hpW : pVal ∈ W := by change p ∈ Subtype.val ⁻¹' W; rw [hWeq]; exact hpO
      rw [isOpen_pi_iff] at hWo
      obtain ⟨K, B, hBo, hpB⟩ := hWo pVal hpW
      obtain ⟨Z, hZ𝒰, hZB⟩ := hp_sub_box K B hBo
      have hZU : (Z ∩ U).Nonempty := h𝒰.1.1.inter_nonempty hZ𝒰 hU
      obtain ⟨x, hxZ, hxU⟩ := hZU
      refine ⟨ext.emb x, ?_, mem_image_of_mem _ hxU⟩
      rw [← hWeq]
      exact hpB (fun j hj ↦ hZB x hxZ j hj)
    have hp_not_emb : p ∉ range ext.emb := by
      rintro ⟨x, hxp⟩
      have hx_inter : x ∈ ⋂₀ 𝒰 := by
        rw [mem_sInter]; intro U hU
        have hpU : ext.emb x ∈ closure (ext.emb '' U) := hxp ▸ hp_inter U hU
        rw [← (isClosed_of_mem_zeroSets (h𝒰.1.1.2.1 hU)).closure_eq]
        exact ext.isEmbedding.isInducing.closure_eq_preimage_closure_image U ▸ hpU
      rw [hfree] at hx_inter; exact hx_inter
    obtain ⟨f, hfp, hfx⟩ :=
      (isRealcompactSpace_iff_forall_notMem_range_exists_eq_infty X).mp hX p hp_not_emb
    let φ : ℕ → C(X, ℝ) := fun n ↦
      (tailCutoffOnePointReal n).comp (f.comp ⟨ext.emb, ext.continuous_emb⟩)
    let W : ℕ → Set X := fun n ↦ (φ n).zeroSet
    have hW_mem : ∀ n : ℕ, W n ∈ 𝒰 := fun n ↦ by
      refine ((isSetUltrafilter_iff_forall_inter_nonempty
        (fun _ hA _ hB ↦ inter_mem_zeroSets hA hB) h𝒰.1.1).mp h𝒰)
        (W n) (mem_zeroSets_iff.mpr ⟨φ n, rfl⟩) fun U hU ↦ ?_
      let Vopen : Set (OnePoint ℝ) :=
        ((OnePoint.some : ℝ → OnePoint ℝ) '' Set.Icc (-(n + 1 : ℝ)) (n + 1 : ℝ))ᶜ
      have hVo : IsOpen Vopen := OnePoint.isOpen_compl_image_coe.mpr ⟨isClosed_Icc, isCompact_Icc⟩
      have hpV : p ∈ f ⁻¹' Vopen := by
        change f p ∈ Vopen; rw [hfp]; rintro ⟨r, _, hne⟩; exact OnePoint.coe_ne_infty r hne
      obtain ⟨_, ⟨hqV, ⟨x, hxU, rfl⟩⟩⟩ :=
        mem_closure_iff.mp (hp_inter U hU) (f ⁻¹' Vopen) (hVo.preimage f.continuous) hpV
      refine ⟨x, ?_, hxU⟩
      change tailCutoffFun n (f (ext.emb x)) = 0
      cases hval : f (ext.emb x) using OnePoint.rec with
      | infty => rfl
      | coe r =>
        have hr_not : r ∉ Set.Icc (-(n + 1 : ℝ)) (n + 1 : ℝ) := fun hr ↦
          hqV ⟨r, hr, hval.symm⟩
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hr_not
        have habs : (n + 1 : ℝ) ≤ |r| := by
          rcases hr_not with hlt | hgt
          · linarith [neg_abs_le r]
          · linarith [le_abs_self r]
        exact max_eq_left (by linarith)
    obtain ⟨x₀, hx₀⟩ :=
      (hasWeakCountableIntersectionProperty_iff_forall_seq.mp hwcip) φ hW_mem
    cases hval : f (ext.emb x₀) using OnePoint.rec with
    | infty => exact hfx x₀ hval
    | coe r =>
      let m : ℕ := Nat.floor |r|
      have hxm : tailCutoffFun m (f (ext.emb x₀)) = 0 := mem_iInter.mp hx₀ m
      rw [hval] at hxm
      change max 0 ((m + 1 : ℝ) - |r|) = 0 at hxm
      have hle : (m + 1 : ℝ) - |r| ≤ 0 := (max_eq_left_iff.mp hxm)
      have hlt : |r| < (m + 1 : ℝ) := Nat.lt_floor_add_one |r|
      linarith
  · -- Direction (←): separate every `p ∈ v_{ℝ(∞)} X \ X` from `X` via `g : C(vX, ℝ(∞))`
    rw [isRealcompactSpace_iff_forall_notMem_range_exists_eq_infty]
    dsimp only
    intro p hp_not
    let ℱ : Set (Set X) := {Z ∈ zeroSets X | p ∈ closure (ext.emb '' Z)}
    have hℱ_base : IsSetFilterBase (zeroSets X) ℱ := by
      refine ⟨⟨univ, univ_mem_zeroSets, by
          rw [image_univ]; exact ext.denseRange_emb p⟩, fun _ h ↦ h.1, ?_⟩
      intro A hA B hB
      have hpAB : p ∈ closure (ext.emb '' (A ∩ B)) := by
        rw [← closure_emb_image_inter_zeroSets hA.1 hB.1]; exact ⟨hA.2, hB.2⟩
      refine ⟨A ∩ B, ⟨inter_mem_zeroSets hA.1 hB.1, hpAB⟩, ?_, Subset.rfl⟩
      by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
      simp [hemp] at hpAB
    have hℱ_ultra : IsSetUltrafilter (zeroSets X) ℱ := by
      refine (isSetUltrafilter_iff_forall_inter_nonempty
        (fun _ hA _ hB ↦ inter_mem_zeroSets hA hB) hℱ_base).mpr fun Z hZz hmeet ↦ ?_
      refine ⟨hZz, ?_⟩
      by_contra hpZ
      obtain ⟨ψ, hψc, hψp, hψ_cl⟩ := CompletelyRegularSpace.completely_regular p
        (closure (ext.emb '' Z)) isClosed_closure hpZ
      let Φ : C(ext.carrier, ℝ) := ⟨fun q ↦ (ψ q : ℝ), continuous_subtype_val.comp hψc⟩
      let F₀ : Set X := ext.emb ⁻¹' (Φ ⁻¹' Set.Iic (1 / 2))
      have hF₀_zero : F₀ ∈ zeroSets X :=
        preimage_mem_zeroSets_of_continuous ext.continuous_emb (preimage_Iic_mem_zeroSets Φ (1 / 2))
      have hF₀_mem : F₀ ∈ ℱ := by
        refine ⟨hF₀_zero, ?_⟩
        rw [mem_closure_iff]; intro O hOo hpO
        have hp_lt : p ∈ Φ ⁻¹' Set.Iio (1 / 2) := by change (ψ p : ℝ) < 1 / 2; rw [hψp]; norm_num
        obtain ⟨_, ⟨⟨hqO, hq_lt⟩, ⟨x, rfl⟩⟩⟩ := mem_closure_iff.mp (ext.denseRange_emb p)
          (O ∩ Φ ⁻¹' Set.Iio (1 / 2)) (hOo.inter (isOpen_Iio.preimage Φ.continuous)) ⟨hpO, hp_lt⟩
        exact ⟨ext.emb x, hqO, mem_image_of_mem _ (le_of_lt hq_lt)⟩
      obtain ⟨x, hxZ, hxF₀⟩ := hmeet F₀ hF₀_mem
      have hψ1 : Φ (ext.emb x) = 1 :=
        congrArg Subtype.val (hψ_cl (subset_closure (mem_image_of_mem _ hxZ)))
      have hx_le : Φ (ext.emb x) ≤ 1 / 2 := hxF₀
      have hle : (1 : ℝ) ≤ 1 / 2 := hψ1 ▸ hx_le; norm_num at hle
    have hℱ_free : IsFreeSetFilter ℱ := by
      rw [isFreeSetFilter_iff, eq_empty_iff_forall_notMem]; intro x hx
      obtain ⟨ψ, hψc, hψp, hψx⟩ := CompletelyRegularSpace.completely_regular p
        {ext.emb x} isClosed_singleton
        (Set.mem_singleton_iff.not.mpr fun h ↦ hp_not ⟨x, h.symm⟩)
      let Φ : C(ext.carrier, ℝ) := ⟨fun q ↦ (ψ q : ℝ), continuous_subtype_val.comp hψc⟩
      let Z : Set X := ext.emb ⁻¹' (Φ ⁻¹' Set.Iic (1 / 2))
      have hZ_mem : Z ∈ ℱ := by
        refine ⟨preimage_mem_zeroSets_of_continuous ext.continuous_emb
          (preimage_Iic_mem_zeroSets Φ (1 / 2)), ?_⟩
        rw [mem_closure_iff]; intro O hOo hpO
        have hp_lt : p ∈ Φ ⁻¹' Set.Iio (1 / 2) := by change (ψ p : ℝ) < 1 / 2; rw [hψp]; norm_num
        obtain ⟨_, ⟨⟨hqO, hq_lt⟩, ⟨y, rfl⟩⟩⟩ := mem_closure_iff.mp (ext.denseRange_emb p)
          (O ∩ Φ ⁻¹' Set.Iio (1 / 2)) (hOo.inter (isOpen_Iio.preimage Φ.continuous)) ⟨hpO, hp_lt⟩
        exact ⟨ext.emb y, hqO, mem_image_of_mem _ (le_of_lt hq_lt)⟩
      have hxZ : x ∈ Z := mem_sInter.mp hx Z hZ_mem
      have h1 : Φ (ext.emb x) = 1 := congrArg Subtype.val (hψx (mem_singleton _))
      have hx_le : Φ (ext.emb x) ≤ 1 / 2 := hxZ
      rw [h1] at hx_le
      norm_num at hx_le
    have hnot_wcip : ¬ HasWeakCountableIntersectionProperty ℱ :=
      fun hwcip ↦ hnofree ℱ hℱ_ultra hwcip hℱ_free
    rw [hasWeakCountableIntersectionProperty_iff_forall_seq_unitInterval] at hnot_wcip
    push Not at hnot_wcip
    obtain ⟨f, hf_mem, hf_empty⟩ := hnot_wcip
    have hbound : ∀ (n : ℕ) (x : X), ‖(f n x : ℝ) * (1 / 2 / 2 ^ n : ℝ)‖ ≤ 1 / 2 / 2 ^ n :=
      fun n x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (f n x).2.1 (by positivity))]
        exact mul_le_of_le_one_left (by positivity) (f n x).2.2
    let F : C(X, ℝ) :=
      ⟨fun x ↦ ∑' n : ℕ, (f n x : ℝ) * (1 / 2 / 2 ^ n : ℝ),
        continuous_tsum
          (fun n ↦ (continuous_subtype_val.comp (f n).continuous).mul continuous_const)
          (summable_geometric_two' 1) hbound⟩
    have hF_pos : ∀ x : X, 0 < F x := fun x ↦ by
      have hex_ne : ∃ n : ℕ, f n x ≠ 0 := by
        by_contra hall; push Not at hall
        have hx : x ∈ ⋂ n : ℕ, f n ⁻¹' {0} := mem_iInter.mpr hall
        rw [hf_empty] at hx; exact hx
      obtain ⟨n, hn⟩ := hex_ne
      have hpos_val : 0 < (f n x : ℝ) :=
        lt_of_le_of_ne (f n x).2.1 (Subtype.coe_ne_coe.mpr hn).symm
      have hsummable : Summable (fun k : ℕ ↦ (f k x : ℝ) * (1 / 2 / 2 ^ k : ℝ)) :=
        (summable_geometric_two' 1).of_norm_bounded fun k ↦ hbound k x
      calc (0 : ℝ) < (f n x : ℝ) * (1 / 2 / 2 ^ n : ℝ) := mul_pos hpos_val (by positivity)
        _ ≤ F x := hsummable.le_tsum n fun k _ ↦ mul_nonneg (f k x).2.1 (by positivity)
    let h : C(X, OnePoint ℝ) :=
      ⟨fun x ↦ (((F x)⁻¹ : ℝ) : OnePoint ℝ),
        OnePoint.continuous_coe.comp (F.continuous.inv₀ fun x ↦ (hF_pos x).ne')⟩
    obtain ⟨g, hg, _⟩ := hext.existsUnique_continuousMap_of_isECompact
      (isECompact_self (OnePoint ℝ)) h
    refine ⟨g, ?_, fun x ↦ by rw [hg]; exact OnePoint.coe_ne_infty _⟩
    cases hval : g p using OnePoint.rec with
    | infty => rfl
    | coe r =>
      obtain ⟨N, hN⟩ := exists_nat_gt (|r| + 1)
      let G : Set X := ⋂ n ∈ Finset.range (N + 1), f n ⁻¹' {0}
      have hG_mem : G ∈ ℱ :=
        hℱ_ultra.1.biInter_mem (fun _ hA _ hB ↦ inter_mem_zeroSets hA hB) univ_mem_zeroSets
          (fun n _ ↦ hf_mem n)
      let Vopen : Set (OnePoint ℝ) :=
        (OnePoint.some : ℝ → OnePoint ℝ) '' {s : ℝ | |s| < |r| + 1}
      have hVo : IsOpen Vopen :=
        OnePoint.isOpen_image_coe.mpr (isOpen_lt continuous_abs continuous_const)
      have hpV : p ∈ g ⁻¹' Vopen := by
        change g p ∈ Vopen; rw [hval]
        exact ⟨r, lt_add_of_pos_right |r| zero_lt_one, rfl⟩
      obtain ⟨_, ⟨hqV, ⟨x, hxG, rfl⟩⟩⟩ :=
        mem_closure_iff.mp hG_mem.2 (g ⁻¹' Vopen) (hVo.preimage g.continuous) hpV
      obtain ⟨s, hs_lt, hs_eq⟩ := hqV
      have hgx : g (ext.emb x) = (((F x)⁻¹ : ℝ) : OnePoint ℝ) := hg x
      have hs_val : s = (F x)⁻¹ := Option.some.inj (hs_eq.trans hgx)
      have hF_le : F x ≤ 1 / 2 ^ (N + 1) := by
        have hsum_eq :=
          ((summable_geometric_two' 1).of_norm_bounded (hbound · x)).sum_add_tsum_nat_add (N + 1)
        have hhead : ∑ i ∈ Finset.range (N + 1), (f i x : ℝ) * (1 / 2 / 2 ^ i : ℝ) = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hfi0 : f i x = 0 := mem_iInter₂.mp hxG i hi
          simp [hfi0]
        have htail : (∑' k : ℕ, (f (k + (N + 1)) x : ℝ) * (1 / 2 / 2 ^ (k + (N + 1)) : ℝ)) ≤
            ∑' k : ℕ, (1 / 2 / 2 ^ (k + (N + 1)) : ℝ) := by
          refine Summable.tsum_le_tsum (fun k ↦ hbound (k + (N + 1)) x |>.trans_eq' ?_)
            (((summable_geometric_two' 1).comp_injective
              (add_left_injective (N + 1))).of_norm_bounded fun k ↦ hbound (k + (N + 1)) x)
            ((summable_geometric_two' 1).comp_injective (add_left_injective (N + 1)))
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (f _ x).2.1 (by positivity))]
        have hgeom : (∑' k : ℕ, (1 / 2 / 2 ^ (k + (N + 1)) : ℝ)) = 1 / 2 ^ (N + 1) := by
          have hrewrite : (fun k : ℕ ↦ (1 / 2 / 2 ^ (k + (N + 1)) : ℝ)) =
              fun k : ℕ ↦ (1 / 2 ^ (N + 2) : ℝ) * (1 / 2 : ℝ) ^ k := by
            ext k; rw [one_div_pow]; field_simp; ring
          rw [hrewrite, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
          field_simp; ring
        calc F x = ∑ i ∈ Finset.range (N + 1), (f i x : ℝ) * (1 / 2 / 2 ^ i : ℝ) +
              ∑' k : ℕ, (f (k + (N + 1)) x : ℝ) * (1 / 2 / 2 ^ (k + (N + 1)) : ℝ) := hsum_eq.symm
          _ = 0 + ∑' k : ℕ, (f (k + (N + 1)) x : ℝ) * (1 / 2 / 2 ^ (k + (N + 1)) : ℝ) := by
              rw [hhead]
          _ ≤ 1 / 2 ^ (N + 1) := by linarith
      have htwo_pow : (N + 1 : ℝ) ≤ (2 : ℝ) ^ (N + 1) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := N + 1)).le
      have hinv_ge : (2 : ℝ) ^ (N + 1) ≤ (F x)⁻¹ := by
        rw [le_inv_comm₀ (by positivity) (hF_pos x)]
        exact hF_le.trans (by rw [one_div])
      rw [hs_val] at hs_lt
      change |(F x)⁻¹| < |r| + 1 at hs_lt
      rw [abs_of_pos (inv_pos.mpr (hF_pos x))] at hs_lt
      linarith

/-! ### 4. Hewitt's Theorem for Metrizable Spaces ($\mathbf{ZF}$) and Tychonoff Spaces
($\mathbf{ZF + CMC}$) (Corollary 5.4 / Theorem 1.7(iii)) -/

/-- **Corollary 5.4(1)** (in $\mathbf{ZF}$): a metrizable (or pseudo-metrizable $T_1$) space
$\mathbf{X}$ is realcompact if and only if every $z$-ultrafilter in $\mathbf{X}$ with the
countable intersection property is fixed. -/
theorem isRealcompactSpace_iff_hasNoFreeCIPSetUltrafilter_zeroSets_of_pseudoMetricSpace
    (X : Type u) [PseudoMetricSpace X] [T1Space X] :
    IsRealcompactSpace X ↔ HasNoFreeCIPSetUltrafilter (zeroSets X) := by
  rw [isRealcompactSpace_iff_hasNoFreeWeakCIPZUltrafilter]
  refine forall₂_congr fun 𝒰 h𝒰 ↦ imp_congr_left ?_
  refine ⟨fun hwcip ↦ hasCountableIntersectionProperty_iff_forall_countable_nonempty.mpr
    fun ℱs hsub hcnt hne ↦ hwcip ℱs hsub hne hcnt
      (isFunctionallyAccessible_of_pseudoMetricSpace (hsub.trans h𝒰.1.1.2.1)),
    hasWeakCountableIntersectionProperty_of_cip⟩

/-- **Corollary 5.4(2) / Theorem 1.7(iii)** (in $\mathbf{ZF + CMC}$): under
`CountableMultipleChoice.{u}`, a Tychonoff space $\mathbf{X}$ is realcompact if and only if every
$z$-ultrafilter in $\mathbf{X}$ with the countable intersection property is fixed. -/
theorem CountableMultipleChoice.isRealcompactSpace_iff_hasNoFreeCIPSetUltrafilter_zeroSets
    (hCMC : CountableMultipleChoice.{u}) (X : Type u) [TopologicalSpace X] [T35Space X] :
    IsRealcompactSpace X ↔ HasNoFreeCIPSetUltrafilter (zeroSets X) := by
  rw [isRealcompactSpace_iff_hasNoFreeWeakCIPZUltrafilter]
  exact forall₂_congr fun 𝒰 h𝒰 ↦
    imp_congr_left (hCMC.hasWeakCountableIntersectionProperty_iff_cip h𝒰.1.1.2.1)

end Papers.arxiv_2408_01461
