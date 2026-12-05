module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lingfei Jin, Liming Ma, Chaoping Xing,
   Haiyan Zhou, "New Families of Non-Reed–Solomon MDS Codes", arXiv:2411.14779,
   https://arxiv.org/abs/2411.14779, DOI: https://doi.org/10.1109/tit.2025.3647222. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14779.Framework

/-!
# Existence of Non-Reed–Solomon MDS Evaluation Codes

This module formalizes Section 4 and Main Theorem 1 of
`main.tex`:

1. **Zero-subset family upper bound**: `card_zeroSubsetFamily_le` bounds
   `|zeroSubsetFamily F I k| ≤ ((q ^ k - 1) / (q - 1)) * Nat.choose m_I k` for `1 ≤ k`,
   `I.card ≤ k`, and `∀ i ∈ I, i ≤ m_I` by normalizing nonzero polynomials in `monomialSpan F I`
   to monic representatives and counting `Fˣ`-orbits.
2. **Probabilistic avoidance**: `exists_disjoint_zeroSubsetFamily_of_choose_gt`
   proves the existence of an `n`-element evaluation subset `T ⊆ F` avoiding all `k`-element root
   sets in `zeroSubsetFamily F I k` whenever
   `((q ^ k - 1) / (q - 1)) * Nat.choose m_I k * Nat.choose (q - k) (n - k) < Nat.choose q n`.
3. **General non-AP existence**:
   `exists_isMDS_finsetMonomialEvalCode_of_choose_gt`, `theorem_3_4`, `main_theorem_1`, and
   `exists_finLinearCode_main_theorem_1` combine the avoidance lemma with the MDS criterion and
   the repaired Schur-square non-Reed–Solomon criterion under `2 * m_I < n`.
4. **Asymptotic regime**: `remark_3_5_iff`,
   `remark_3_5_choose_gt_of_mul_pow_lt`, and `remark_3_5_exists_nonRS_of_mul_pow_lt` establish
   the descending-factorial equivalence and deduce existence in the `n = O(q^{1/k} / m_I)` regime
   `(n * m_I) ^ k < q`.
5. **Single-gap punctured interval (`\label{thm:4.2}` and Remark)**:
   `card_zeroSubsetFamily_puncturedInterval_one_le`, `theorem_4_2` (including the `n = 2 * k`
   boundary via single-point perturbation), `exists_finLinearCode_theorem_4_2`,
   `remark_after_theorem_4_2_iff`, `remark_after_theorem_4_2_of_prod_lt`, and
   `remark_after_theorem_4_2_of_pow_lt` establish non-RS MDS code existence for
   `I = {0, 1, ..., k - 2, k}` at `n = O(q^{1/k})`.
-/

public section
noncomputable section

open Polynomial TauCeti CodingTheory
open scoped Matrix Pointwise

namespace Papers.arxiv_2411_14779

/-! ### Counting Zero-Subset Families and General Non-AP Existence -/

section GeneralExistence

private lemma natDegree_le_of_mem_monomialSpan_le {R : Type*} [Semiring R] {I : Finset ℕ}
    {m_I : ℕ} (hm : ∀ i ∈ I, i ≤ m_I) {f : R[X]} (hf : f ∈ monomialSpan R I) :
    f.natDegree ≤ m_I := by
  by_cases hf0 : f = 0
  · simp [hf0]
  · exact hm _ (mem_monomialSpan_iff.mp hf (Polynomial.natDegree_mem_support_of_ne_zero hf0))

private lemma exists_monic_mem_monomialSpan_polyZeroFinset_eq {F : Type*} [Field F] [Fintype F]
    {I : Finset ℕ} {f : F[X]} (hfI : f ∈ monomialSpan F I) (hf0 : f ≠ 0) :
    ∃ g : F[X], g ∈ monomialSpan F I ∧ g.Monic ∧ polyZeroFinset f = polyZeroFinset g := by
  have hlc : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf0
  refine ⟨Polynomial.C f.leadingCoeff⁻¹ * f, ?_, ?_, ?_⟩
  · simpa only [Polynomial.smul_eq_C_mul] using Submodule.smul_mem _ f.leadingCoeff⁻¹ hfI
  · rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hlc]
  · ext a
    simp only [mem_polyZeroFinset, Polynomial.eval_mul, Polynomial.eval_C, mul_eq_zero,
      inv_eq_zero, hlc, false_or]

/-- **Upper bound on the zero-subset obstruction family**: for `I.card ≤ k` and
`∀ i ∈ I, i ≤ m_I`, `(zeroSubsetFamily F I k).card ≤ ((q ^ k - 1) / (q - 1)) * Nat.choose m_I k`
where `q = Fintype.card F`. -/
theorem card_zeroSubsetFamily_le {F : Type*} [Field F] [Fintype F]
    {I : Finset ℕ} {k m_I : ℕ} (hIk : I.card ≤ k) (hm : ∀ i ∈ I, i ≤ m_I) :
    (zeroSubsetFamily F I k).card ≤
      ((Fintype.card F ^ k - 1) / (Fintype.card F - 1)) * Nat.choose m_I k := by
  classical
  let b := monomialSpanBasis F I
  let _ : Fintype (monomialSpan F I) := Fintype.ofEquiv (I → F) b.equivFun.toEquiv.symm
  let monicSpan : Finset (monomialSpan F I) :=
    (Finset.univ : Finset (monomialSpan F I)).filter fun g ↦ (g : F[X]).Monic
  let dom : Finset (monomialSpan F I × Fˣ) := monicSpan ×ˢ (Finset.univ : Finset Fˣ)
  have hsub : zeroSubsetFamily F I k ⊆
      monicSpan.biUnion fun g ↦ (polyZeroFinset (g : F[X])).powersetCard k := by
    intro A hA
    obtain ⟨hAcard, f, hfI, hf0, hAf⟩ := mem_zeroSubsetFamily.mp hA
    obtain ⟨g, hgI, hgM, hZeq⟩ := exists_monic_mem_monomialSpan_polyZeroFinset_eq hfI hf0
    refine Finset.mem_biUnion.mpr ⟨⟨g, hgI⟩, ?_, Finset.mem_powersetCard.mpr ⟨hZeq ▸ hAf, hAcard⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgM⟩
  have hfiber : ∀ g ∈ monicSpan,
      ((polyZeroFinset (g : F[X])).powersetCard k).card ≤ Nat.choose m_I k := by
    intro g hg
    have hgM : (g : F[X]).Monic := (Finset.mem_filter.mp hg).2
    rw [Finset.card_powersetCard]
    exact Nat.choose_le_choose k
      ((card_polyZeroFinset_le_natDegree hgM.ne_zero).trans
        (natDegree_le_of_mem_monomialSpan_le hm g.2))
  have hinj : Set.InjOn (fun p : monomialSpan F I × Fˣ ↦ (p.2 : F) • p.1) (dom : Set _) := by
    rintro ⟨g₁, u₁⟩ hp₁ ⟨g₂, u₂⟩ hp₂ hEq
    have hg₁M : (g₁ : F[X]).Monic :=
      (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_coe.mp hp₁)).1).2
    have hg₂M : (g₂ : F[X]).Monic :=
      (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_coe.mp hp₂)).1).2
    have hpoly : Polynomial.C (u₁ : F) * (g₁ : F[X]) = Polynomial.C (u₂ : F) * (g₂ : F[X]) := by
      simpa only [Submodule.coe_smul, Polynomial.smul_eq_C_mul] using congrArg Subtype.val hEq
    have huEq : u₁ = u₂ := Units.ext <| by
      have hlc := congrArg Polynomial.leadingCoeff hpoly
      simpa only [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        hg₁M.leadingCoeff, hg₂M.leadingCoeff, mul_one] using hlc
    subst huEq
    exact Prod.ext (smul_right_injective (monomialSpan F I) u₁.ne_zero hEq) rfl
  have hmaps : Set.MapsTo (fun p : monomialSpan F I × Fˣ ↦ (p.2 : F) • p.1) (dom : Set _)
      (((Finset.univ : Finset (monomialSpan F I)).erase 0 : Finset _) : Set _) := by
    rintro ⟨g, u⟩ hp
    have hgM : (g : F[X]).Monic :=
      (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_coe.mp hp)).1).2
    refine Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h0 ↦ hgM.ne_zero ?_, Finset.mem_univ _⟩)
    have h0' : (u : F) • g = 0 := h0
    exact congrArg Subtype.val ((smul_eq_zero_iff_right u.ne_zero).mp h0')
  have hcardV : Fintype.card (monomialSpan F I) = Fintype.card F ^ I.card := by
    rw [Fintype.card_congr b.equivFun.toEquiv, Fintype.card_fun, Fintype.card_coe]
  have hprod_le : monicSpan.card * (Fintype.card F - 1) ≤ Fintype.card F ^ k - 1 := by
    have hle := Finset.card_le_card_of_injOn _ hmaps hinj
    dsimp only [dom] at hle
    rw [Finset.card_product, Finset.card_univ, Fintype.card_units,
      Finset.card_erase_of_mem (Finset.mem_univ (0 : monomialSpan F I)),
      Finset.card_univ, hcardV] at hle
    exact hle.trans (Nat.sub_le_sub_right (Nat.pow_le_pow_right Fintype.card_pos hIk) 1)
  have hq1 : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hmonic_le : monicSpan.card ≤ (Fintype.card F ^ k - 1) / (Fintype.card F - 1) :=
    (Nat.le_div_iff_mul_le hq1).mpr hprod_le
  have hbiUnion_le : (zeroSubsetFamily F I k).card ≤ monicSpan.card * Nat.choose m_I k :=
    (Finset.card_le_card hsub).trans
      ((Finset.card_biUnion_le).trans
        ((Finset.sum_le_sum hfiber).trans (by simp [Finset.sum_const, smul_eq_mul])))
  exact hbiUnion_le.trans (Nat.mul_le_mul_right _ hmonic_le)

private lemma exists_disjoint_of_card_le {F : Type*} [Fintype F]
    {ℱ : Finset (Finset F)} {n k B : ℕ}
    (hℱ_mem : ∀ A ∈ ℱ, A.card = k) (hℱ_card : ℱ.card ≤ B)
    (hgt : B * Nat.choose (Fintype.card F - k) (n - k) < Nat.choose (Fintype.card F) n) :
    ∃ T : Finset F, T.card = n ∧ Disjoint (T.powersetCard k) ℱ := by
  classical
  let allN := (Finset.univ : Finset F).powersetCard n
  let badN := allN.filter fun T ↦ ¬ Disjoint (T.powersetCard k) ℱ
  have hbad_sub : badN ⊆ ℱ.biUnion fun A ↦
      ((Finset.univ \ A).powersetCard (n - k)).image fun B₀ ↦ A ∪ B₀ := by
    intro T hT
    obtain ⟨hTall, hnot⟩ := Finset.mem_filter.mp hT
    have hTn : T.card = n := (Finset.mem_powersetCard.mp hTall).2
    obtain ⟨A, hAT, hAℱ⟩ := Finset.not_disjoint_iff.mp hnot
    obtain ⟨hATsub, hAcard⟩ := Finset.mem_powersetCard.mp hAT
    refine Finset.mem_biUnion.mpr ⟨A, hAℱ, Finset.mem_image.mpr ⟨T \ A, ?_, ?_⟩⟩
    · refine Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, ?_⟩
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
      · rw [Finset.card_sdiff_of_subset hATsub, hTn, hAcard]
    · exact Finset.union_sdiff_of_subset hATsub
  have hfiber_le : ∀ A ∈ ℱ,
      (((Finset.univ \ A).powersetCard (n - k)).image fun B₀ ↦ A ∪ B₀).card ≤
        Nat.choose (Fintype.card F - k) (n - k) := by
    intro A hA
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ A),
      Finset.card_univ, hℱ_mem A hA]
  have hbad_lt : badN.card < allN.card := by
    have h1 : badN.card ≤ ℱ.card * Nat.choose (Fintype.card F - k) (n - k) :=
      (Finset.card_le_card hbad_sub).trans
        ((Finset.card_biUnion_le).trans
          ((Finset.sum_le_sum hfiber_le).trans (by simp [Finset.sum_const, smul_eq_mul])))
    have h2 : ℱ.card * Nat.choose (Fintype.card F - k) (n - k) < allN.card := by
      rw [Finset.card_powersetCard, Finset.card_univ]
      exact (Nat.mul_le_mul_right _ hℱ_card).trans_lt hgt
    exact h1.trans_lt h2
  obtain ⟨T, hTall, hTnotbad⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
  refine ⟨T, (Finset.mem_powersetCard.mp hTall).2, ?_⟩
  by_contra hnot
  exact hTnotbad (Finset.mem_filter.mpr ⟨hTall, hnot⟩)

/-- **Combinatorial avoidance of the zero-subset family**: if
`((q ^ k - 1) / (q - 1)) * Nat.choose m_I k * Nat.choose (q - k) (n - k) < Nat.choose q n`
for `I.card ≤ k` and `∀ i ∈ I, i ≤ m_I`, there exists `T : Finset F` of cardinality `n`
disjoint from `zeroSubsetFamily F I k`. -/
theorem exists_disjoint_zeroSubsetFamily_of_choose_gt {F : Type*} [Field F] [Fintype F]
    {I : Finset ℕ} {n k m_I : ℕ} (hIk : I.card ≤ k) (hm : ∀ i ∈ I, i ≤ m_I)
    (hgt : ((Fintype.card F ^ k - 1) / (Fintype.card F - 1)) * Nat.choose m_I k *
      Nat.choose (Fintype.card F - k) (n - k) < Nat.choose (Fintype.card F) n) :
    ∃ T : Finset F, T.card = n ∧ Disjoint (T.powersetCard k) (zeroSubsetFamily F I k) :=
  exists_disjoint_of_card_le (fun _ hA ↦ (mem_zeroSubsetFamily.mp hA).1)
    (card_zeroSubsetFamily_le hIk hm) hgt

/-- **Unconditional MDS code existence from the counting bound**: under `3 ≤ k ≤ n / 2`,
`I.card = k`, `∀ i ∈ I, i ≤ m_I`, and the binomial counting inequality, there exists `T : Finset F`
of cardinality `n` such that `finsetMonomialEvalCode T I` has dimension `k` and is MDS. -/
theorem exists_isMDS_finsetMonomialEvalCode_of_choose_gt {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {I : Finset ℕ} {n k m_I : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n / 2)
    (hI : I.card = k) (hm : ∀ i ∈ I, i ≤ m_I)
    (hgt : ((Fintype.card F ^ k - 1) / (Fintype.card F - 1)) * Nat.choose m_I k *
      Nat.choose (Fintype.card F - k) (n - k) < Nat.choose (Fintype.card F) n) :
    ∃ T : Finset F, T.card = n ∧
      Module.finrank F (finsetMonomialEvalCode T I) = k ∧
      IsMDS (finsetMonomialEvalCode T I) := by
  obtain ⟨T, hT, hdisj⟩ := exists_disjoint_zeroSubsetFamily_of_choose_gt hI.le hm hgt
  obtain ⟨hdim, hMDS⟩ :=
    isMDS_finsetMonomialEvalCode_of_disjoint_zeroSubsetFamily hk3 hkn hI hT hdisj
  exact ⟨T, hT, hdim, hMDS⟩

/-- **Existence of non-Reed–Solomon MDS monomial evaluation codes for non-AP `I`**: under
`3 ≤ k ≤ n / 2`, `I.card = k`, `¬ I.IsArithProgression`, `∀ i ∈ I, i ≤ m_I`, `2 * m_I < n`, and
`((q ^ k - 1) / (q - 1)) * Nat.choose m_I k * Nat.choose (q - k) (n - k) < Nat.choose q n`,
there exists `T : Finset F` of cardinality `n` such that `finsetMonomialEvalCode T I` is an `[n, k]`
non-Reed–Solomon MDS code. -/
theorem theorem_3_4 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {I : Finset ℕ} {n k m_I : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n / 2)
    (hI : I.card = k) (hAP : ¬ I.IsArithProgression)
    (hm : ∀ i ∈ I, i ≤ m_I) (hmax : 2 * m_I < n)
    (hgt : ((Fintype.card F ^ k - 1) / (Fintype.card F - 1)) * Nat.choose m_I k *
      Nat.choose (Fintype.card F - k) (n - k) < Nat.choose (Fintype.card F) n) :
    ∃ T : Finset F, T.card = n ∧
      Module.finrank F (finsetMonomialEvalCode T I) = k ∧
      IsMDS (finsetMonomialEvalCode T I) ∧
      ¬ IsEquivalentReedSolomon (finsetMonomialEvalCode T I) := by
  obtain ⟨T, hT, hdisj⟩ := exists_disjoint_zeroSubsetFamily_of_choose_gt hI.le hm hgt
  obtain ⟨hdim, hMDS⟩ :=
    isMDS_finsetMonomialEvalCode_of_disjoint_zeroSubsetFamily hk3 hkn hI hT hdisj
  refine ⟨T, hT, hdim, hMDS, ?_⟩
  exact not_isEquivalentReedSolomon_finsetMonomialEvalCode_of_disjoint_zeroSubsetFamily hk3 hkn hI
    hAP hT (fun i hi ↦ by have := hm i hi; omega) hdisj

/-- **Main non-Reed–Solomon MDS existence theorem (`m_I = I.max' hIne`)**: for any nonempty
non-arithmetic progression `I : Finset ℕ` of cardinality `k` with `3 ≤ k ≤ n / 2`,
`2 * I.max' hIne < n`, and `((q ^ k - 1) / (q - 1)) * Nat.choose (I.max' hIne) k *
Nat.choose (q - k) (n - k) < Nat.choose q n`,
there exists an `n`-element evaluation subset `T ⊆ F` for which `finsetMonomialEvalCode T I` is
an `[n, k]` non-Reed–Solomon MDS code. -/
theorem main_theorem_1 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {I : Finset ℕ} (hIne : I.Nonempty) {n k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n / 2)
    (hI : I.card = k) (hAP : ¬ I.IsArithProgression) (hmax : 2 * I.max' hIne < n)
    (hgt : ((Fintype.card F ^ k - 1) / (Fintype.card F - 1)) *
      Nat.choose (I.max' hIne) k * Nat.choose (Fintype.card F - k) (n - k) <
      Nat.choose (Fintype.card F) n) :
    ∃ T : Finset F, T.card = n ∧
      Module.finrank F (finsetMonomialEvalCode T I) = k ∧
      IsMDS (finsetMonomialEvalCode T I) ∧
      ¬ IsEquivalentReedSolomon (finsetMonomialEvalCode T I) :=
  theorem_3_4 hk3 hkn hI hAP (fun _ hi ↦ Finset.le_max' I _ hi) hmax hgt

/-- `Fin n`-indexed corollary of `main_theorem_1` producing `C : LinearCode F (Fin n)`. -/
theorem exists_finLinearCode_main_theorem_1 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {I : Finset ℕ} (hIne : I.Nonempty) {n k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n / 2)
    (hI : I.card = k) (hAP : ¬ I.IsArithProgression) (hmax : 2 * I.max' hIne < n)
    (hgt : ((Fintype.card F ^ k - 1) / (Fintype.card F - 1)) *
      Nat.choose (I.max' hIne) k * Nat.choose (Fintype.card F - k) (n - k) <
      Nat.choose (Fintype.card F) n) :
    ∃ C : LinearCode F (Fin n),
      Module.finrank F C = k ∧ IsMDS C ∧ ¬ IsEquivalentReedSolomon C := by
  obtain ⟨T, hT, hdim, hMDS, hnonRS⟩ := main_theorem_1 hIne hk3 hkn hI hAP hmax hgt
  exact exists_finLinearCode_of_finsetMonomialEvalCode hT hdim hMDS hnonRS

end GeneralExistence

/-! ### Descending-Factorial Equivalence and `n = O(q^{1/k} / m_I)` Regime -/

section AsymptoticRegime

private lemma choose_mul_factorial_eq_descProd_mul {k n q : ℕ} (hkn : k ≤ n) (hnq : n ≤ q) :
    Nat.choose q n * n.factorial =
      (∏ j ∈ Finset.range k, (q - j)) * (Nat.choose (q - k) (n - k) * (n - k).factorial) := by
  apply Nat.mul_right_cancel (Nat.factorial_pos (q - n))
  have h1 : Nat.choose q n * n.factorial * (q - n).factorial = q.factorial :=
    Nat.choose_mul_factorial_mul_factorial hnq
  have h2 : Nat.choose q k * k.factorial * (q - k).factorial = q.factorial :=
    Nat.choose_mul_factorial_mul_factorial (hkn.trans hnq)
  have hsub : (q - k) - (n - k) = q - n := by omega
  have h3 : Nat.choose (q - k) (n - k) * (n - k).factorial * (q - n).factorial =
      (q - k).factorial := by
    rw [← hsub]
    exact Nat.choose_mul_factorial_mul_factorial (Nat.sub_le_sub_right hnq k)
  have hdesc : Nat.choose q k * k.factorial = ∏ j ∈ Finset.range k, (q - j) := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
  calc
    Nat.choose q n * n.factorial * (q - n).factorial = q.factorial := h1
    _ = Nat.choose q k * k.factorial * (q - k).factorial := h2.symm
    _ = (∏ j ∈ Finset.range k, (q - j)) *
          (Nat.choose (q - k) (n - k) * (n - k).factorial * (q - n).factorial) := by
        rw [hdesc, h3]
    _ = (∏ j ∈ Finset.range k, (q - j)) *
          (Nat.choose (q - k) (n - k) * (n - k).factorial) * (q - n).factorial := by ring

/-- **Descending-factorial equivalence**: for `k ≤ n ≤ q`, the binomial inequality
`A * Nat.choose (q - k) (n - k) < Nat.choose q n` holds iff
`(∏ j ∈ Finset.range k, (n - j)) * A < ∏ j ∈ Finset.range k, (q - j)`. -/
theorem choose_sub_mul_lt_choose_iff_prod_range_lt {k n q A : ℕ} (hkn : k ≤ n) (hnq : n ≤ q) :
    A * Nat.choose (q - k) (n - k) < Nat.choose q n ↔
      (∏ j ∈ Finset.range k, (n - j)) * A < ∏ j ∈ Finset.range k, (q - j) := by
  have hnpos : 0 < n.factorial := Nat.factorial_pos n
  have hMpos : 0 < Nat.choose (q - k) (n - k) * (n - k).factorial :=
    Nat.mul_pos (Nat.choose_pos (Nat.sub_le_sub_right hnq k)) (Nat.factorial_pos _)
  have hdesc_n : Nat.choose n k * k.factorial = ∏ j ∈ Finset.range k, (n - j) := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
  have hLHS : A * Nat.choose (q - k) (n - k) * n.factorial =
      ((∏ j ∈ Finset.range k, (n - j)) * A) *
        (Nat.choose (q - k) (n - k) * (n - k).factorial) := by
    calc
      A * Nat.choose (q - k) (n - k) * n.factorial
          = A * Nat.choose (q - k) (n - k) *
              (Nat.choose n k * k.factorial * (n - k).factorial) := by
            rw [Nat.choose_mul_factorial_mul_factorial hkn]
      _ = ((Nat.choose n k * k.factorial) * A) *
            (Nat.choose (q - k) (n - k) * (n - k).factorial) := by ring
      _ = ((∏ j ∈ Finset.range k, (n - j)) * A) *
            (Nat.choose (q - k) (n - k) * (n - k).factorial) := by rw [hdesc_n]
  rw [← Nat.mul_lt_mul_right hnpos, hLHS, choose_mul_factorial_eq_descProd_mul hkn hnq,
    Nat.mul_lt_mul_right hMpos]

/-- Specialized descending-factorial equivalence for the binomial inequality in `theorem_3_4`. -/
theorem remark_3_5_iff {k n q m_I : ℕ} (hkn : k ≤ n) (hnq : n ≤ q) :
    ((q ^ k - 1) / (q - 1)) * Nat.choose m_I k * Nat.choose (q - k) (n - k) <
      Nat.choose q n ↔
      (∏ j ∈ Finset.range k, (n - j)) * ((q ^ k - 1) / (q - 1)) * Nat.choose m_I k <
        ∏ j ∈ Finset.range k, (q - j) := by
  rw [choose_sub_mul_lt_choose_iff_prod_range_lt hkn hnq, mul_assoc]

private lemma two_mul_choose_le_pow_of_three_le {k m_I : ℕ} (hk3 : 3 ≤ k) :
    2 * Nat.choose m_I k ≤ m_I ^ k := by
  by_cases hkm : k ≤ m_I
  · have h2le6 : 2 ≤ (3 : ℕ).factorial := by decide
    have hfact : 2 ≤ k.factorial := h2le6.trans (Nat.factorial_le hk3)
    have hdesc : Nat.choose m_I k * k.factorial ≤ m_I ^ k := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow m_I k
    calc
      2 * Nat.choose m_I k = Nat.choose m_I k * 2 := by ring
      _ ≤ Nat.choose m_I k * k.factorial := Nat.mul_le_mul_left _ hfact
      _ ≤ m_I ^ k := hdesc
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hkm), mul_zero]
    exact Nat.zero_le _

private lemma pow_mul_prod_range_sub_lt {k n q : ℕ} (hk3 : 3 ≤ k) (hkn : 2 * k ≤ n) (hnq : n < q) :
    q ^ k * (∏ j ∈ Finset.range k, (n - j)) < n ^ k * (∏ j ∈ Finset.range k, (q - j)) := by
  have h1mem : 1 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
  have herase_le :
      (∏ j ∈ (Finset.range k).erase 1, (q * (n - j))) ≤
        ∏ j ∈ (Finset.range k).erase 1, (n * (q - j)) := by
    refine Finset.prod_le_prod fun j hj ↦ ?_
    have hjk : j < k := Finset.mem_range.mp (Finset.mem_of_mem_erase hj)
    have hj_le : j ≤ n := by omega
    have hq_le : j ≤ q := by omega
    zify [hj_le, hq_le]
    nlinarith
  have herase_pos : 0 < ∏ j ∈ (Finset.range k).erase 1, (q * (n - j)) := by
    refine Finset.prod_pos fun j hj ↦ ?_
    have hjk : j < k := Finset.mem_range.mp (Finset.mem_of_mem_erase hj)
    exact Nat.mul_pos (by omega) (by omega)
  have hstrict1 : q * (n - 1) < n * (q - 1) := by
    have hn1 : 1 ≤ n := by omega
    have hq1 : 1 ≤ q := by omega
    zify [hn1, hq1]
    nlinarith
  have hprod_lt :
      (∏ j ∈ Finset.range k, (q * (n - j))) < ∏ j ∈ Finset.range k, (n * (q - j)) := by
    rw [← Finset.mul_prod_erase (Finset.range k) (fun j ↦ q * (n - j)) h1mem,
      ← Finset.mul_prod_erase (Finset.range k) (fun j ↦ n * (q - j)) h1mem]
    calc
      q * (n - 1) * (∏ j ∈ (Finset.range k).erase 1, (q * (n - j)))
          < n * (q - 1) * (∏ j ∈ (Finset.range k).erase 1, (q * (n - j))) :=
        Nat.mul_lt_mul_of_pos_right hstrict1 herase_pos
      _ ≤ n * (q - 1) * (∏ j ∈ (Finset.range k).erase 1, (n * (q - j))) :=
        Nat.mul_le_mul_left _ herase_le
  simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range] using hprod_lt

/-- **Asymptotic regime `(n * m_I) ^ k < q`**: for `3 ≤ k`, `2 * k ≤ n`, `1 ≤ m_I`, and
`(n * m_I) ^ k < q`, the binomial inequality of `theorem_3_4` holds. -/
theorem remark_3_5_choose_gt_of_mul_pow_lt {k n q m_I : ℕ}
    (hk3 : 3 ≤ k) (hkn : 2 * k ≤ n) (hm1 : 1 ≤ m_I) (hq : (n * m_I) ^ k < q) :
    ((q ^ k - 1) / (q - 1)) * Nat.choose m_I k * Nat.choose (q - k) (n - k) <
      Nat.choose q n := by
  have hnm_le : n ≤ (n * m_I) ^ k :=
    (Nat.le_mul_of_pos_right n hm1).trans
      (Nat.le_self_pow (by omega : k ≠ 0) (n * m_I))
  have hnq : n < q := hnm_le.trans_lt hq
  have hq2 : 2 ≤ q := by omega
  rw [remark_3_5_iff (by omega) hnq.le]
  have hgeom : (q ^ k - 1) / (q - 1) ≤ 2 * q ^ (k - 1) := by
    refine Nat.div_le_of_le_mul ?_
    have hq_le : q ≤ 2 * (q - 1) := by omega
    calc
      q ^ k - 1 ≤ q ^ k := Nat.sub_le _ _
      _ = q ^ (k - 1 + 1) := by congr 1; omega
      _ = q ^ (k - 1) * q := pow_succ q (k - 1)
      _ ≤ q ^ (k - 1) * (2 * (q - 1)) := Nat.mul_le_mul_left _ hq_le
      _ = (q - 1) * (2 * q ^ (k - 1)) := by ring
  have hcoeff : ((q ^ k - 1) / (q - 1)) * Nat.choose m_I k ≤ q ^ (k - 1) * m_I ^ k := by
    calc
      ((q ^ k - 1) / (q - 1)) * Nat.choose m_I k
          ≤ (2 * q ^ (k - 1)) * Nat.choose m_I k := Nat.mul_le_mul_right _ hgeom
      _ = q ^ (k - 1) * (2 * Nat.choose m_I k) := by ring
      _ ≤ q ^ (k - 1) * m_I ^ k :=
        Nat.mul_le_mul_left _ (two_mul_choose_le_pow_of_three_le hk3)
  apply Nat.lt_of_mul_lt_mul_left (a := q ^ k)
  calc
    q ^ k * ((∏ j ∈ Finset.range k, (n - j)) * ((q ^ k - 1) / (q - 1)) * Nat.choose m_I k)
        = (q ^ k * (∏ j ∈ Finset.range k, (n - j))) *
            (((q ^ k - 1) / (q - 1)) * Nat.choose m_I k) := by ring
    _ ≤ (q ^ k * (∏ j ∈ Finset.range k, (n - j))) * (q ^ (k - 1) * m_I ^ k) :=
        Nat.mul_le_mul_left _ hcoeff
    _ < (n ^ k * (∏ j ∈ Finset.range k, (q - j))) * (q ^ (k - 1) * m_I ^ k) :=
        Nat.mul_lt_mul_of_pos_right (pow_mul_prod_range_sub_lt hk3 hkn hnq)
          (Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _))
    _ = ((n * m_I) ^ k * q ^ (k - 1)) * (∏ j ∈ Finset.range k, (q - j)) := by
        rw [mul_pow]; ring
    _ ≤ (q * q ^ (k - 1)) * (∏ j ∈ Finset.range k, (q - j)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hq.le)
    _ = q ^ k * (∏ j ∈ Finset.range k, (q - j)) := by
        rw [← pow_succ', show k - 1 + 1 = k by omega]

/-- **Existence of `[n, k]` non-RS MDS codes in the `n = O(q^{1/k} / m_I)` regime**:
when `3 ≤ k`, `I.card = k`, `¬ I.IsArithProgression`, `1 ≤ m_I`, `∀ i ∈ I, i ≤ m_I`,
`2 * max k m_I < n`, and `(n * m_I) ^ k < Fintype.card F`, there exists `T : Finset F` of
cardinality `n` for which `finsetMonomialEvalCode T I` is an `[n, k]` non-RS MDS code. -/
theorem remark_3_5_exists_nonRS_of_mul_pow_lt {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {I : Finset ℕ} {n k m_I : ℕ} (hk3 : 3 ≤ k) (hI : I.card = k)
    (hAP : ¬ I.IsArithProgression) (hm1 : 1 ≤ m_I) (hm : ∀ i ∈ I, i ≤ m_I)
    (hn : 2 * max k m_I < n) (hq : (n * m_I) ^ k < Fintype.card F) :
    ∃ T : Finset F, T.card = n ∧
      Module.finrank F (finsetMonomialEvalCode T I) = k ∧
      IsMDS (finsetMonomialEvalCode T I) ∧
      ¬ IsEquivalentReedSolomon (finsetMonomialEvalCode T I) := by
  have h2k : 2 * k ≤ n := by have := le_max_left k m_I; omega
  have hmax : 2 * m_I < n := by have := le_max_right k m_I; omega
  exact theorem_3_4 hk3 (by omega) hI hAP hm hmax
    (remark_3_5_choose_gt_of_mul_pow_lt hk3 h2k hm1 hq)

end AsymptoticRegime

/-! ### Single-Gap Punctured Interval `I = {0, 1, ..., k - 2, k}` and `n = O(q^{1/k})` -/

section PuncturedIntervalOneExistence

private lemma card_filter_sum_eq_zero_powersetCard_le {F : Type*} [Field F] [Fintype F]
    {m : ℕ} (hm : 1 ≤ m) :
    (let _ := Classical.decPred fun A : Finset F ↦ ∑ a ∈ A, a = 0
     ((Finset.univ : Finset F).powersetCard m).filter fun A ↦ ∑ a ∈ A, a = 0).card ≤
      Nat.choose (Fintype.card F) (m - 1) := by
  classical
  let e : F ≃ Fin (Fintype.card F) := Fintype.equivFin F
  let minElem : ∀ (A : Finset F), A.Nonempty → F :=
    fun A hA ↦ e.symm ((A.image e).min' (hA.image e))
  have hmin_mem : ∀ (A : Finset F) (hA : A.Nonempty), minElem A hA ∈ A := by
    intro A hA
    obtain ⟨x, hxA, hxe⟩ := Finset.mem_image.mp (Finset.min'_mem (A.image e) (hA.image e))
    dsimp only [minElem]
    rw [← hxe, Equiv.symm_apply_apply]
    exact hxA
  let φ : Finset F → Finset F := fun A ↦ if hA : A.Nonempty then A.erase (minElem A hA) else ∅
  have hφ_apply : ∀ (A : Finset F) (hA : A.Nonempty), φ A = A.erase (minElem A hA) :=
    fun A hA ↦ by simp only [φ, hA, ↓reduceDIte]
  let Z₀ := ((Finset.univ : Finset F).powersetCard m).filter fun A ↦ ∑ a ∈ A, a = 0
  have hmaps : Set.MapsTo φ Z₀ ((Finset.univ : Finset F).powersetCard (m - 1)) := by
    intro A hA
    have hAcard : A.card = m := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    rw [hφ_apply A hAne]
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_erase_of_mem (hmin_mem A hAne), hAcard]
  have hinj : Set.InjOn φ Z₀ := by
    intro A₁ hA₁ A₂ hA₂ hEq
    obtain ⟨hA₁p, hsum₁⟩ := Finset.mem_filter.mp hA₁
    obtain ⟨hA₂p, hsum₂⟩ := Finset.mem_filter.mp hA₂
    have hA₁ne : A₁.Nonempty := Finset.card_pos.mp
      (by rw [(Finset.mem_powersetCard.mp hA₁p).2]; omega)
    have hA₂ne : A₂.Nonempty := Finset.card_pos.mp
      (by rw [(Finset.mem_powersetCard.mp hA₂p).2]; omega)
    have herase : A₁.erase (minElem A₁ hA₁ne) = A₂.erase (minElem A₂ hA₂ne) := by
      rwa [hφ_apply A₁ hA₁ne, hφ_apply A₂ hA₂ne] at hEq
    have hmin₁_eq : minElem A₁ hA₁ne = -∑ b ∈ A₁.erase (minElem A₁ hA₁ne), b := by
      have hs := Finset.add_sum_erase A₁ id (hmin_mem A₁ hA₁ne)
      simp only [id_eq] at hs
      exact eq_neg_of_add_eq_zero_left (hs.trans hsum₁)
    have hmin₂_eq : minElem A₂ hA₂ne = -∑ b ∈ A₂.erase (minElem A₂ hA₂ne), b := by
      have hs := Finset.add_sum_erase A₂ id (hmin_mem A₂ hA₂ne)
      simp only [id_eq] at hs
      exact eq_neg_of_add_eq_zero_left (hs.trans hsum₂)
    have hminEq : minElem A₁ hA₁ne = minElem A₂ hA₂ne := by
      rw [hmin₁_eq, hmin₂_eq, herase]
    calc
      A₁ = insert (minElem A₁ hA₁ne) (A₁.erase (minElem A₁ hA₁ne)) :=
        (Finset.insert_erase (hmin_mem A₁ hA₁ne)).symm
      _ = insert (minElem A₂ hA₂ne) (A₂.erase (minElem A₂ hA₂ne)) := by
        rw [hminEq]; congr 1; exact hminEq ▸ herase
      _ = A₂ := Finset.insert_erase (hmin_mem A₂ hA₂ne)
  calc
    Z₀.card ≤ ((Finset.univ : Finset F).powersetCard (m - 1)).card :=
      Finset.card_le_card_of_injOn _ hmaps hinj
    _ = Nat.choose (Fintype.card F) (m - 1) := by
      rw [Finset.card_powersetCard, Finset.card_univ]

/-- **Zero-subset family upper bound for `puncturedInterval k 1`**: for `1 ≤ k`,
`(zeroSubsetFamily F (puncturedInterval k 1) k).card ≤ Nat.choose (Fintype.card F) (k - 1)`. -/
theorem card_zeroSubsetFamily_puncturedInterval_one_le {F : Type*} [Field F] [Fintype F]
    {k : ℕ} (hk1 : 1 ≤ k) :
    (zeroSubsetFamily F (puncturedInterval k 1) k).card ≤ Nat.choose (Fintype.card F) (k - 1) := by
  classical
  have hEq : zeroSubsetFamily F (puncturedInterval k 1) k =
      ((Finset.univ : Finset F).powersetCard k).filter fun A ↦ ∑ a ∈ A, a = 0 := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powersetCard_univ]
    refine ⟨fun hA ↦ ?_, fun ⟨hAcard, hsum⟩ ↦ ?_⟩
    · have hAcard : A.card = k := (mem_zeroSubsetFamily.mp hA).1
      refine ⟨hAcard, ?_⟩
      have hes := (mem_zeroSubsetFamily_puncturedInterval_iff hk1 hAcard).mp hA
      rwa [finsetEsymm_one] at hes
    · refine (mem_zeroSubsetFamily_puncturedInterval_iff hk1 hAcard).mpr ?_
      rwa [finsetEsymm_one]
  convert card_filter_sum_eq_zero_powersetCard_le (F := F) hk1

private lemma two_mul_le_centralBinom {k : ℕ} (hk2 : 2 ≤ k) : 2 * k ≤ Nat.choose (2 * k) k := by
  induction k, hk2 using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have h2m : 2 * (m + 1) = (2 * m + 1) + 1 := by ring
    have hm_eq : m = (m - 1) + 1 := by omega
    have hsplit1 : (2 * m + 1).choose m = (2 * m).choose (m - 1) + (2 * m).choose m := by
      conv_lhs => rw [hm_eq]
      rw [Nat.choose_succ_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ m)]
    have hstep : Nat.choose (2 * (m + 1)) (m + 1) =
        Nat.choose (2 * m) (m + 1) + 2 * Nat.choose (2 * m) m + Nat.choose (2 * m) (m - 1) := by
      rw [h2m, Nat.choose_succ_succ (2 * m + 1) m, hsplit1, Nat.choose_succ_succ (2 * m) m]
      ring
    omega

private lemma centralBinom_lt_sub_of_choose_lt {k q : ℕ} (hk3 : 3 ≤ k)
    (hgt : Nat.choose q (k - 1) * Nat.choose (q - k) k < Nat.choose q (2 * k)) :
    k * Nat.choose (2 * k) k < q - k + 1 := by
  have h2kq : 2 * k ≤ q := by
    by_contra hlt
    rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hlt)] at hgt
    exact Nat.not_lt_zero _ hgt
  have hpos1 : 0 < (2 * k).factorial * (q - 2 * k).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hmul_lt := Nat.mul_lt_mul_of_pos_right hgt hpos1
  have hR : Nat.choose q (2 * k) * ((2 * k).factorial * (q - 2 * k).factorial) = q.factorial := by
    rw [← mul_assoc]
    exact Nat.choose_mul_factorial_mul_factorial h2kq
  have h2k_fact : (2 * k).factorial = Nat.choose (2 * k) k * k.factorial * k.factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ 2 * k)
    rw [show 2 * k - k = k by omega] at h
    exact h.symm
  have hqk_fact :
      Nat.choose (q - k) k * k.factorial * (q - 2 * k).factorial = (q - k).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ q - k)
    rwa [show q - k - k = q - 2 * k by omega] at h
  have hL : Nat.choose q (k - 1) * Nat.choose (q - k) k *
      ((2 * k).factorial * (q - 2 * k).factorial) =
      (Nat.choose q (k - 1) * (k - 1).factorial) * (q - k).factorial *
        (k * Nat.choose (2 * k) k) := by
    have hkf : k.factorial = k * (k - 1).factorial := by
      rw [← Nat.mul_factorial_pred (by omega : k ≠ 0)]
    calc
      Nat.choose q (k - 1) * Nat.choose (q - k) k *
          ((2 * k).factorial * (q - 2 * k).factorial)
          = Nat.choose q (k - 1) * Nat.choose (q - k) k *
              (Nat.choose (2 * k) k * k.factorial * k.factorial * (q - 2 * k).factorial) := by
            rw [h2k_fact]
      _ = (Nat.choose q (k - 1) * k.factorial) *
            (Nat.choose (q - k) k * k.factorial * (q - 2 * k).factorial) *
            Nat.choose (2 * k) k := by ring
      _ = (Nat.choose q (k - 1) * (k * (k - 1).factorial)) * (q - k).factorial *
            Nat.choose (2 * k) k := by
          rw [hqk_fact]
          conv_lhs => rw [hkf]
      _ = (Nat.choose q (k - 1) * (k - 1).factorial) * (q - k).factorial *
            (k * Nat.choose (2 * k) k) := by ring
  have hq_fact : q.factorial =
      (Nat.choose q (k - 1) * (k - 1).factorial) * (q - k).factorial * (q - k + 1) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : k - 1 ≤ q)
    have hsub : q - (k - 1) = (q - k) + 1 := by omega
    rw [hsub, Nat.factorial_succ] at h1
    calc
      q.factorial = Nat.choose q (k - 1) * (k - 1).factorial * ((q - k + 1) * (q - k).factorial) :=
        h1.symm
      _ = (Nat.choose q (k - 1) * (k - 1).factorial) * (q - k).factorial * (q - k + 1) := by ring
  rw [hL, hR, hq_fact] at hmul_lt
  exact Nat.lt_of_mul_lt_mul_left hmul_lt

private lemma exists_disjoint_and_sum_ne_zero_two_mul {F : Type*} [Field F] [Fintype F]
    {k : ℕ} (hk3 : 3 ≤ k)
    (hgt : Nat.choose (Fintype.card F) (k - 1) * Nat.choose (Fintype.card F - k) k <
      Nat.choose (Fintype.card F) (2 * k)) :
    ∃ T : Finset F, T.card = 2 * k ∧
      Disjoint (T.powersetCard k) (zeroSubsetFamily F (puncturedInterval k 1) k) ∧
      ∑ a ∈ T, a ≠ 0 := by
  classical
  have hgt' : Nat.choose (Fintype.card F) (k - 1) *
      Nat.choose (Fintype.card F - k) (2 * k - k) < Nat.choose (Fintype.card F) (2 * k) := by
    rwa [show 2 * k - k = k by omega]
  obtain ⟨T₀, hT₀card, hT₀disj⟩ := exists_disjoint_of_card_le
    (fun _ hA ↦ (mem_zeroSubsetFamily.mp hA).1)
    (card_zeroSubsetFamily_puncturedInterval_one_le (by omega)) hgt'
  by_cases hsum₀ : ∑ a ∈ T₀, a ≠ 0
  · exact ⟨T₀, hT₀card, hT₀disj, hsum₀⟩
  · push Not at hsum₀
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < T₀.card)
    let T₁ := T₀.erase x₀
    have hT₁card : T₁.card = 2 * k - 1 := by
      rw [Finset.card_erase_of_mem hx₀, hT₀card]
    let badY : Finset F :=
      (T₁.powersetCard (k - 1)).image fun B ↦ -∑ b ∈ B, b
    have hbadY_le : badY.card ≤ Nat.choose (2 * k - 1) (k - 1) := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_powersetCard, hT₁card]
    have hcentral : Nat.choose (2 * k) k = 2 * Nat.choose (2 * k - 1) (k - 1) := by
      have h1 : Nat.choose (2 * k) k * k.factorial * k.factorial = (2 * k).factorial := by
        have h := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ 2 * k)
        rwa [show 2 * k - k = k by omega] at h
      have h2 : Nat.choose (2 * k - 1) (k - 1) * (k - 1).factorial * k.factorial =
          (2 * k - 1).factorial := by
        have h := Nat.choose_mul_factorial_mul_factorial (by omega : k - 1 ≤ 2 * k - 1)
        rwa [show (2 * k - 1) - (k - 1) = k by omega] at h
      have h2kf : (2 * k).factorial = (2 * k) * (2 * k - 1).factorial := by
        rw [← Nat.mul_factorial_pred (by omega : 2 * k ≠ 0)]
      have hkf : k.factorial = k * (k - 1).factorial := by
        rw [← Nat.mul_factorial_pred (by omega : k ≠ 0)]
      apply Nat.eq_of_mul_eq_mul_right
        (Nat.mul_pos (by omega : 0 < k)
          (Nat.mul_pos (Nat.factorial_pos (k - 1)) (Nat.factorial_pos k)))
      calc
        Nat.choose (2 * k) k * (k * ((k - 1).factorial * k.factorial))
            = Nat.choose (2 * k) k * (k * (k - 1).factorial) * k.factorial := by ring
        _ = Nat.choose (2 * k) k * k.factorial * k.factorial := by rw [← hkf]
        _ = (2 * k).factorial := h1
        _ = (2 * k) * (2 * k - 1).factorial := h2kf
        _ = (2 * k) * (Nat.choose (2 * k - 1) (k - 1) * (k - 1).factorial * k.factorial) := by
              rw [h2]
        _ = (2 * Nat.choose (2 * k - 1) (k - 1)) * (k * ((k - 1).factorial * k.factorial)) := by
              ring
    have hq_lb := centralBinom_lt_sub_of_choose_lt hk3 hgt
    have h2m_lb := two_mul_le_centralBinom (by omega : 2 ≤ k)
    rw [hcentral] at hq_lb h2m_lb
    have hg_eq : k * (2 * Nat.choose (2 * k - 1) (k - 1)) =
        2 * (k * Nat.choose (2 * k - 1) (k - 1)) := by ring
    rw [hg_eq] at hq_lb
    have h3le : 3 * Nat.choose (2 * k - 1) (k - 1) ≤ k * Nat.choose (2 * k - 1) (k - 1) :=
      Nat.mul_le_mul_right _ hk3
    have havail_gt : badY.card < ((Finset.univ : Finset F) \ T₀).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ T₀), Finset.card_univ, hT₀card]
      omega
    obtain ⟨y, hy_sdiff, hy_notbad⟩ := Finset.exists_mem_notMem_of_card_lt_card havail_gt
    have hyT₀ : y ∉ T₀ := (Finset.mem_sdiff.mp hy_sdiff).2
    have hyT₁ : y ∉ T₁ := fun hy ↦ hyT₀ (Finset.mem_of_mem_erase hy)
    have hyx₀ : y ≠ x₀ := fun h ↦ hyT₀ (h ▸ hx₀)
    refine ⟨insert y T₁, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hyT₁, hT₁card]; omega
    · rw [disjoint_powersetCard_zeroSubsetFamily_puncturedInterval_iff (by omega)]
      intro A hA
      obtain ⟨hAsub, hAcard⟩ := Finset.mem_powersetCard.mp hA
      rw [finsetEsymm_one]
      by_cases hyA : y ∈ A
      · let B := A.erase y
        have hBsub : B ⊆ T₁ := fun b hb ↦ by
          rcases Finset.mem_insert.mp (hAsub (Finset.mem_of_mem_erase hb)) with rfl | hbT₁
          · exact False.elim ((Finset.ne_of_mem_erase hb) rfl)
          · exact hbT₁
        have hBcard : B.card = k - 1 := by
          rw [Finset.card_erase_of_mem hyA, hAcard]
        intro hsumA
        apply hy_notbad
        refine Finset.mem_image.mpr ⟨B, Finset.mem_powersetCard.mpr ⟨hBsub, hBcard⟩, ?_⟩
        have hs := Finset.add_sum_erase A id hyA
        simp only [id_eq] at hs
        exact (eq_neg_of_add_eq_zero_left (hs.trans hsumA)).symm
      · have hAT₀ : A ⊆ T₀ := fun a ha ↦ by
          rcases Finset.mem_insert.mp (hAsub ha) with rfl | haT₁
          · exact False.elim (hyA ha)
          · exact Finset.mem_of_mem_erase haT₁
        have hA_in := (disjoint_powersetCard_zeroSubsetFamily_puncturedInterval_iff
          (by omega : 1 ≤ k) T₀).mp hT₀disj A (Finset.mem_powersetCard.mpr ⟨hAT₀, hAcard⟩)
        rwa [finsetEsymm_one] at hA_in
    · rw [Finset.sum_insert hyT₁]
      have hs := Finset.add_sum_erase T₀ id hx₀
      simp only [id_eq] at hs
      have hsumT₁ : ∑ a ∈ T₁, a = -x₀ := eq_neg_of_add_eq_zero_right (hs.trans hsum₀)
      rw [hsumT₁, ← sub_eq_add_neg, sub_ne_zero]
      exact hyx₀

/-- **Existence of non-Reed–Solomon MDS codes for `I = {0, 1, ..., k - 2, k}`**:
for `3 ≤ k ≤ n / 2` and `Nat.choose q (k - 1) * Nat.choose (q - k) (n - k) < Nat.choose q n`,
there exists `T : Finset F` of cardinality `n` such that
`finsetMonomialEvalCode T (puncturedInterval k 1)` is an `[n, k]` non-Reed–Solomon MDS code. -/
theorem theorem_4_2 {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n k : ℕ}
    (hk3 : 3 ≤ k) (hkn : k ≤ n / 2)
    (hgt : Nat.choose (Fintype.card F) (k - 1) * Nat.choose (Fintype.card F - k) (n - k) <
      Nat.choose (Fintype.card F) n) :
    ∃ T : Finset F, T.card = n ∧
      Module.finrank F (finsetMonomialEvalCode T (puncturedInterval k 1)) = k ∧
      IsMDS (finsetMonomialEvalCode T (puncturedInterval k 1)) ∧
      ¬ IsEquivalentReedSolomon (finsetMonomialEvalCode T (puncturedInterval k 1)) := by
  by_cases hn2k : 2 * k < n
  · obtain ⟨T, hT, hdisj⟩ := exists_disjoint_of_card_le
      (fun _ hA ↦ (mem_zeroSubsetFamily.mp hA).1)
      (card_zeroSubsetFamily_puncturedInterval_one_le (by omega)) hgt
    have hesymm := (disjoint_powersetCard_zeroSubsetFamily_puncturedInterval_iff
      (by omega : 1 ≤ k) T).mp hdisj
    obtain ⟨hdim, hMDS, hnonRS⟩ :=
      not_isEquivalentReedSolomon_finsetMonomialEvalCode_puncturedInterval
        hk3 hkn (by omega) (by omega) hT hesymm (Or.inl hn2k)
    exact ⟨T, hT, hdim, hMDS, hnonRS⟩
  · have hneq : n = 2 * k := by omega
    subst hneq
    have hgt' : Nat.choose (Fintype.card F) (k - 1) * Nat.choose (Fintype.card F - k) k <
        Nat.choose (Fintype.card F) (2 * k) := by
      simpa only [show 2 * k - k = k by omega] using hgt
    obtain ⟨T, hT, hdisj, hsum⟩ := exists_disjoint_and_sum_ne_zero_two_mul hk3 hgt'
    have hesymm := (disjoint_powersetCard_zeroSubsetFamily_puncturedInterval_iff
      (by omega : 1 ≤ k) T).mp hdisj
    obtain ⟨hdim, hMDS, hnonRS⟩ :=
      not_isEquivalentReedSolomon_finsetMonomialEvalCode_puncturedInterval
        hk3 hkn (by omega) (by omega) hT hesymm (Or.inr (Or.inr (Or.inl ⟨rfl, hsum⟩)))
    exact ⟨T, hT, hdim, hMDS, hnonRS⟩

/-- `Fin n`-indexed corollary of `theorem_4_2` producing `C : LinearCode F (Fin n)`. -/
theorem exists_finLinearCode_theorem_4_2 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n / 2)
    (hgt : Nat.choose (Fintype.card F) (k - 1) * Nat.choose (Fintype.card F - k) (n - k) <
      Nat.choose (Fintype.card F) n) :
    ∃ C : LinearCode F (Fin n),
      Module.finrank F C = k ∧ IsMDS C ∧ ¬ IsEquivalentReedSolomon C := by
  obtain ⟨T, hT, hdim, hMDS, hnonRS⟩ := theorem_4_2 hk3 hkn hgt
  exact exists_finLinearCode_of_finsetMonomialEvalCode hT hdim hMDS hnonRS

/-- **Descending-factorial equivalence for `puncturedInterval k 1`**: for `1 ≤ k ≤ n ≤ q`,
`Nat.choose q (k - 1) * Nat.choose (q - k) (n - k) < Nat.choose q n` holds iff
`∏ j ∈ Finset.range k, (n - j) < Nat.factorial (k - 1) * (q - k + 1)`. -/
theorem remark_after_theorem_4_2_iff {k n q : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (hnq : n ≤ q) :
    Nat.choose q (k - 1) * Nat.choose (q - k) (n - k) < Nat.choose q n ↔
      ∏ j ∈ Finset.range k, (n - j) < Nat.factorial (k - 1) * (q - k + 1) := by
  rw [choose_sub_mul_lt_choose_iff_prod_range_lt hkn hnq]
  have hfact_pos : 0 < Nat.factorial (k - 1) := Nat.factorial_pos _
  have hprod_k1 : Nat.factorial (k - 1) * Nat.choose q (k - 1) =
      ∏ j ∈ Finset.range (k - 1), (q - j) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
  have hprod_k : ∏ j ∈ Finset.range k, (q - j) =
      (∏ j ∈ Finset.range (k - 1), (q - j)) * (q - k + 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, Finset.prod_range_succ]
    congr 1; omega
  have hprefix_pos : 0 < ∏ j ∈ Finset.range (k - 1), (q - j) := by
    refine Finset.prod_pos fun j hj ↦ ?_
    have hjk : j < k - 1 := Finset.mem_range.mp hj
    omega
  rw [← Nat.mul_lt_mul_left hfact_pos]
  have hL : Nat.factorial (k - 1) * ((∏ j ∈ Finset.range k, (n - j)) * Nat.choose q (k - 1)) =
      (∏ j ∈ Finset.range (k - 1), (q - j)) * (∏ j ∈ Finset.range k, (n - j)) := by
    calc
      Nat.factorial (k - 1) * ((∏ j ∈ Finset.range k, (n - j)) * Nat.choose q (k - 1))
          = (Nat.factorial (k - 1) * Nat.choose q (k - 1)) * (∏ j ∈ Finset.range k, (n - j)) := by
            ring
      _ = (∏ j ∈ Finset.range (k - 1), (q - j)) * (∏ j ∈ Finset.range k, (n - j)) := by
            rw [hprod_k1]
  have hR : Nat.factorial (k - 1) * (∏ j ∈ Finset.range k, (q - j)) =
      (∏ j ∈ Finset.range (k - 1), (q - j)) * (Nat.factorial (k - 1) * (q - k + 1)) := by
    rw [hprod_k]; ring
  rw [hL, hR, Nat.mul_lt_mul_left hprefix_pos]

/-- **Sufficient descending-factorial bound `n(n - 1)⋯(n - k + 1) < (k - 1)! * (q - k + 1)`**:
for `3 ≤ k ≤ n / 2` and `∏ j ∈ Finset.range k, (n - j) < Nat.factorial (k - 1) * (q - k + 1)`,
there exists `T : Finset F` of cardinality `n` such that
`finsetMonomialEvalCode T (puncturedInterval k 1)` is an `[n, k]` non-Reed–Solomon MDS code. -/
theorem remark_after_theorem_4_2_of_prod_lt {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n / 2)
    (hlt : ∏ j ∈ Finset.range k, (n - j) <
      Nat.factorial (k - 1) * (Fintype.card F - k + 1)) :
    ∃ T : Finset F, T.card = n ∧
      Module.finrank F (finsetMonomialEvalCode T (puncturedInterval k 1)) = k ∧
      IsMDS (finsetMonomialEvalCode T (puncturedInterval k 1)) ∧
      ¬ IsEquivalentReedSolomon (finsetMonomialEvalCode T (puncturedInterval k 1)) := by
  have hkn' : k ≤ n := by omega
  have hnq : n ≤ Fintype.card F := by
    have hprod_n : ∏ j ∈ Finset.range k, (n - j) =
        (∏ j ∈ Finset.range (k - 1), (n - j)) * (n - k + 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, Finset.prod_range_succ]
      congr 1; omega
    have hfact_le : Nat.factorial (k - 1) ≤ ∏ j ∈ Finset.range (k - 1), (n - j) := by
      rw [Nat.factorial_eq_prod_range_add_one]
      refine Finset.prod_le_prod fun j hj ↦ ?_
      have hjk : j < k - 1 := Finset.mem_range.mp hj
      omega
    have hlb : Nat.factorial (k - 1) * (n - k + 1) ≤ ∏ j ∈ Finset.range k, (n - j) := by
      rw [hprod_n]
      exact Nat.mul_le_mul_right _ hfact_le
    have hstrict := Nat.lt_of_mul_lt_mul_left (hlb.trans_lt hlt)
    omega
  exact theorem_4_2 hk3 hkn ((remark_after_theorem_4_2_iff (by omega) hkn' hnq).mpr hlt)

/-- **Asymptotic `n = O(q^{1/k})` corollary for `puncturedInterval k 1`**: for `3 ≤ k ≤ n / 2`
and `n ^ k < Nat.factorial (k - 1) * (Fintype.card F - k + 1)`, there exists `T : Finset F` of
cardinality `n` such that `finsetMonomialEvalCode T (puncturedInterval k 1)` is an `[n, k]`
non-Reed–Solomon MDS code. -/
theorem remark_after_theorem_4_2_of_pow_lt {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n / 2)
    (hlt : n ^ k < Nat.factorial (k - 1) * (Fintype.card F - k + 1)) :
    ∃ T : Finset F, T.card = n ∧
      Module.finrank F (finsetMonomialEvalCode T (puncturedInterval k 1)) = k ∧
      IsMDS (finsetMonomialEvalCode T (puncturedInterval k 1)) ∧
      ¬ IsEquivalentReedSolomon (finsetMonomialEvalCode T (puncturedInterval k 1)) := by
  have hprod_le : ∏ j ∈ Finset.range k, (n - j) ≤ n ^ k := by
    rw [← Nat.descFactorial_eq_prod_range]
    exact Nat.descFactorial_le_pow n k
  exact remark_after_theorem_4_2_of_prod_lt hk3 hkn (hprod_le.trans_lt hlt)

end PuncturedIntervalOneExistence

end Papers.arxiv_2411_14779
