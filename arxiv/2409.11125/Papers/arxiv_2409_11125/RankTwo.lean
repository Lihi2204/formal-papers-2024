module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyanka Joshi, Helena Šmigoc, "Arbitrarily
   Finely Divisible Matrices", arXiv:2409.11125, https://arxiv.org/abs/2409.11125. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_11125.RankTwoSpectral

/-!
# Arbitrarily Finely Divisible Matrices of Rank Two (`arXiv:2409.11125`, Section 7)

Complete formalization of Section 7 (`\label{sec:rank2}`, `\eqref{eq:matrix_rank2}`, and
Theorem `\label{thm:rank2}`) of Priyanka Joshi and Helena Šmigoc,
*Arbitrarily Finely Divisible Matrices* (`arXiv:2409.11125`), inside
`namespace Papers.arxiv_2409_11125` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

* **Parametric rank-two block family & sufficiency** (re-exported via `RankTwoSpectral`):
  `sumFinEquiv`, `reindexSum`, `rankTwoBlockMatrix`, `rankTwoBlockMatrix_mul`,
  `rankTwoBlockMatrix_pow`, `rankTwoBlockMatrix_mem_rowStochastic_iff`,
  `isIrreducible_rankTwoBlockMatrix_of_lt_one`, `rank_rankTwoBlockMatrix`,
  `charpoly_rankTwoBlockMatrix`, `nonzeroSpectrum_rankTwoBlockMatrix_map_ofReal`,
  `stochasticRootExponents_eq_posNat_of_isPermSimilar_rankTwo`, and
  `stochasticRootExponents_eq_odd_of_isPermSimilar_rankTwo`.
* **Necessity & full characterization (`thm_rank2`)**:
  `exists_isPermSimilar_rankTwoBlockMatrix_of_infinite` and `thm_rank2`.

## Source correspondence

Corresponds to `AFDmatrices.tex` (`arXiv:2409.11125`), Section 7
(`sec:rank2`): `\eqref{eq:matrix_rank2}` (`rankTwoBlockMatrix`, `reindexSum`) and Theorem
`\label{thm:rank2}` (`thm_rank2`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Polynomial
open scoped Matrix Topology

namespace Papers.arxiv_2409_11125

/-! ### Necessity direction and main characterization of Theorem 7.1 -/

section RankTwoNecessity

/-- Dichotomy for any `L ∈ stochasticRootLimits A` when `A` has rank 2 and nonzero eigenvalues
`1, lam`: either `L` is irreducible with `nonzeroSpectrum (L.map Complex.ofReal) = {1, -1}`, or
`0 < lam` and `L` is permutation-similar to a two-block direct sum `L₁₁ ⊕ L₂₂` of irreducible
row-stochastic matrices with `1 ≤ n₁`, `1 ≤ n₂`, `n₁ + n₂ = n`, and nonzero spectrum `{1}`. -/
private lemma limit_dichotomy_of_rankTwo {n : ℕ} {A L : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ rowStochastic ℝ (Fin n)) (hirr : A.IsIrreducible)
    (hrank : A.rank = 2) {lam : ℝ} (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1)
    (hspec : nonzeroSpectrum (A.map Complex.ofReal) = {1, (lam : ℂ)})
    (hL : L ∈ stochasticRootLimits A) :
    (L.IsIrreducible ∧ nonzeroSpectrum (L.map Complex.ofReal) = {1, -1}) ∨
    (0 < lam ∧ ∃ (n₁ n₂ : ℕ) (h : n₁ + n₂ = n)
      (L₁₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (L₂₂ : Matrix (Fin n₂) (Fin n₂) ℝ),
      1 ≤ n₁ ∧ 1 ≤ n₂ ∧
      L₁₁ ∈ rowStochastic ℝ (Fin n₁) ∧ L₁₁.IsIrreducible ∧
      L₂₂ ∈ rowStochastic ℝ (Fin n₂) ∧ L₂₂.IsIrreducible ∧
      IsPermSimilar L (reindexSum h (Matrix.fromBlocks L₁₁ 0 0 L₂₂)) ∧
      nonzeroSpectrum ((Matrix.fromBlocks L₁₁ 0 0 L₂₂).map Complex.ofReal) = {1}) := by
  classical
  obtain ⟨hn2, hmA1, hmAlam, hmA0⟩ := algMult_rankTwo_spectrum hA hirr hrank hlam0 hlam1 hspec
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hL_sto : L ∈ rowStochastic ℝ (Fin n) := mem_rowStochastic_of_mem_stochasticRootLimits hL
  obtain ⟨w₀, hw₀, hw₀_uniq⟩ := existsUnique_isStationaryDist_of_isIrreducible hA hirr
  obtain ⟨c, B, hctend, hc1, hBS, hpow, hlim⟩ := mem_stochasticRootLimits.mp hL
  have hwB : ∀ i : ℕ, w₀ ᵥ* B i = w₀ := fun i ↦ by
    have hirrB := isIrreducible_of_pow_isIrreducible'
      (fun _ _ ↦ nonneg_of_mem_rowStochastic (hBS i)) (hc1 i) (hpow i) hirr
    obtain ⟨v, hv, _⟩ := existsUnique_isStationaryDist_of_isIrreducible (hBS i) hirrB
    rw [← hw₀_uniq v ⟨hv.1, hv.2.1, by rw [← hpow i]; exact isStationaryDist_vecMul_pow hv (c i)⟩]
    exact hv.2.2
  have hwL : w₀ ᵥ* L = w₀ := by
    have hcont : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ w₀ ᵥ* M) := by fun_prop
    have ht : Tendsto (fun i : ℕ ↦ w₀ ᵥ* B i) atTop (𝓝 (w₀ ᵥ* L)) := (hcont.tendsto L).comp hlim
    simp_rw [hwB] at ht; exact tendsto_nhds_unique ht tendsto_const_nhds
  obtain ⟨t, sizes, blocks, e, hsizes, hsum, hblocks, hperm, ht⟩ :=
    exists_permSimilar_sigmaBlockDiagEquiv_of_mem_rowStochastic_of_pos_vecMul hL_sto hw₀.1 hwL
  let LC : Matrix (Fin n) (Fin n) ℂ := L.map Complex.ofReal
  let BC : ℕ → Matrix (Fin n) (Fin n) ℂ := fun i ↦ (B i).map Complex.ofReal
  have hmL1 : algMult 1 LC = t := by
    rw [algMult_def, ht, charpoly_map_ofReal, show (1 : ℂ) = Complex.ofRealHom 1 by simp,
      Polynomial.eq_rootMultiplicity_map Complex.ofRealHom.injective]
  have hroots_pow : ∀ i : ℕ, (A.map Complex.ofReal).charpoly.roots =
      (BC i).charpoly.roots.map (fun z : ℂ ↦ z ^ (c i)) := fun i ↦ by
    rw [← hpow i, map_ofReal_pow, charpoly_pow_roots_matrix]
  have hmB0 : ∀ i : ℕ, algMult 0 (BC i) = n - 2 := fun i ↦ by
    rw [algMult_def, ← Polynomial.count_roots]
    have hcnt : ((BC i).charpoly.roots.map (fun z : ℂ ↦ z ^ (c i))).count 0 =
        (BC i).charpoly.roots.count 0 := by
      rw [Multiset.count_map, ← Multiset.countP_eq_card_filter]
      exact Multiset.countP_congr rfl fun z _ ↦
        propext (by simp [Nat.one_le_iff_ne_zero.mp (hc1 i), eq_comm])
    rw [← hroots_pow i] at hcnt; rw [← hcnt, Polynomial.count_roots, ← algMult_def, hmA0]
  have hlimC : Tendsto BC atTop (𝓝 LC) :=
    ((continuous_id.matrix_map Complex.continuous_ofReal).tendsto L).comp hlim
  let R_L : Finset ℂ := LC.charpoly.roots.toFinset
  have h1_mem_RL : (1 : ℂ) ∈ R_L := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero]
    have h1 : L.charpoly.IsRoot 1 := by
      rw [← Polynomial.rootMultiplicity_pos (Matrix.charpoly_monic _).ne_zero, ← ht]
      by_cases ht0 : t = 0; · subst ht0; simp at hsum; omega
      omega
    rw [Polynomial.IsRoot.def, charpoly_map_ofReal, Polynomial.eval_map]
    simpa [Polynomial.IsRoot.def] using h1
  let pairs := R_L.offDiag
  let r : ℝ := if hp : pairs.Nonempty then
      min ((1 : ℝ) / 3) ((pairs.image (fun p ↦ dist p.1 p.2)).min' (hp.image _) / 3)
    else (1 : ℝ) / 3
  have hr_pos : 0 < r := by
    dsimp only [r]; split_ifs with hp
    · refine lt_min (by norm_num) (div_pos ?_ (by norm_num))
      rw [Finset.lt_min'_iff]; intro y hy
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hy
      exact dist_pos.mpr (Finset.mem_offDiag.mp hab).2.2
    · norm_num
  have hr_le : r ≤ 1 / 3 := by
    dsimp only [r]; split_ifs with hp
    · exact min_le_left _ _
    · exact le_rfl
  have hdisj : ∀ ν₁ ∈ R_L, ∀ ν₂ ∈ R_L, ν₁ ≠ ν₂ →
      Disjoint (Metric.ball ν₁ r) (Metric.ball ν₂ r) := by
    intro ν₁ h₁ ν₂ h₂ hne; rw [Set.disjoint_left]; intro z hz₁ hz₂
    have hmem_p : (ν₁, ν₂) ∈ pairs := Finset.mem_offDiag.mpr ⟨h₁, h₂, hne⟩
    have hp_ne : pairs.Nonempty := ⟨(ν₁, ν₂), hmem_p⟩
    have hr_le2 : r ≤ (pairs.image (fun p ↦ dist p.1 p.2)).min' (hp_ne.image _) / 3 := by
      simp only [r, hp_ne, ↓reduceDIte]; exact min_le_right _ _
    have hmin_le := Finset.min'_le (pairs.image (fun p ↦ dist p.1 p.2)) _
      (Finset.mem_image.mpr ⟨(ν₁, ν₂), hmem_p, rfl⟩)
    have htri := dist_triangle ν₁ z ν₂; rw [dist_comm ν₁ z] at htri
    have hb1 := Metric.mem_ball.mp hz₁; have hb2 := Metric.mem_ball.mp hz₂; linarith
  obtain ⟨hunion, hcounts⟩ := Polynomial.eventually_roots_mem_iUnion_and_countP_eq
    (P := fun i ↦ (BC i).charpoly) (Q := LC.charpoly) (d := n)
    (fun i ↦ Matrix.charpoly_monic _) (Matrix.charpoly_monic _)
    (fun i ↦ by simp) (by simp)
    (fun k ↦ Matrix.tendsto_charpoly_coeff hlimC k) hr_pos hdisj
  have hev_half : ∀ᶠ i in atTop, (1 / 2 : ℝ) < |lam| ^ ((c i : ℝ)⁻¹) := by
    have ht1 : Tendsto (fun i : ℕ ↦ |lam| ^ ((c i : ℝ)⁻¹)) atTop (𝓝 1) := by
      simpa [Function.comp_def, Real.rpow_zero] using
        ((Real.continuousAt_const_rpow (abs_ne_zero.mpr hlam0)).tendsto).comp
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hctend.tendsto_atTop))
    exact ht1.eventually (Ioi_mem_nhds (by norm_num))
  have hev_all : ∀ᶠ i in atTop,
      (∀ z ∈ (BC i).charpoly.roots, ∃ ν ∈ R_L, z ∈ Metric.ball ν r) ∧
      ((1 / 2 : ℝ) < |lam| ^ ((c i : ℝ)⁻¹)) ∧
      ∀ ν ∈ R_L, Multiset.countP (· ∈ Metric.ball ν r) (BC i).charpoly.roots = algMult ν LC := by
    refine hunion.and (hev_half.and ((eventually_all_finset R_L).mpr fun ν hν ↦ ?_))
    filter_upwards [hcounts ν hν] with i hi; rw [hi, Polynomial.count_roots, algMult_def]
  obtain ⟨i₀, hi₀_union, hi₀_half, hi₀⟩ := hev_all.exists
  have hsum_nz_eq : ∑ ν ∈ nonzeroSpectrum LC, algMult ν LC =
      Multiset.countP (fun z : ℂ ↦ ∃ ν ∈ nonzeroSpectrum LC, z ∈ Metric.ball ν r)
        (BC i₀).charpoly.roots := by
    have hsub_RL : nonzeroSpectrum LC ⊆ R_L := Finset.erase_subset 0 _
    have hdisj_balls : ∀ ν₁ ∈ nonzeroSpectrum LC, ∀ ν₂ ∈ nonzeroSpectrum LC, ν₁ ≠ ν₂ →
        Disjoint (Metric.ball ν₁ r) (Metric.ball ν₂ r) :=
      fun ν₁ h₁ ν₂ h₂ hne ↦ hdisj ν₁ (hsub_RL h₁) ν₂ (hsub_RL h₂) hne
    have hcongr : ∑ ν ∈ nonzeroSpectrum LC, algMult ν LC =
        ∑ ν ∈ nonzeroSpectrum LC,
          Multiset.countP (· ∈ Metric.ball ν r) (BC i₀).charpoly.roots :=
      Finset.sum_congr rfl fun ν hν ↦ (hi₀ ν (hsub_RL hν)).symm
    rw [hcongr]
    revert hdisj_balls
    refine Finset.induction_on (nonzeroSpectrum LC) (fun _ ↦ by simp) (fun a s ha ih hdisj_b ↦ ?_)
    rw [Finset.sum_insert ha, ih (fun ν₁ h₁ ν₂ h₂ hne ↦
      hdisj_b ν₁ (Finset.mem_insert_of_mem h₁) ν₂ (Finset.mem_insert_of_mem h₂) hne)]
    have hdisj_a : ∀ z : ℂ, ¬ (z ∈ Metric.ball a r ∧ ∃ ν ∈ s, z ∈ Metric.ball ν r) := by
      rintro z ⟨hza, ν, hν, hzν⟩
      exact Set.disjoint_left.mp (hdisj_b a (Finset.mem_insert_self a s) ν
        (Finset.mem_insert_of_mem hν) (fun h ↦ ha (h ▸ hν))) hza hzν
    have hsplit : ∀ z : ℂ,
        (if ∃ ν ∈ insert a s, z ∈ Metric.ball ν r then 1 else 0) =
          (if z ∈ Metric.ball a r then 1 else 0) +
            (if ∃ ν ∈ s, z ∈ Metric.ball ν r then 1 else 0) := fun z ↦ by
      by_cases hza : z ∈ Metric.ball a r
      · have hnot : ¬ ∃ ν ∈ s, z ∈ Metric.ball ν r := fun h ↦ hdisj_a z ⟨hza, h⟩
        rw [ite_eq_left ⟨a, Finset.mem_insert_self a s, hza⟩, ite_eq_left hza, ite_eq_right hnot]
      · have hiff : (∃ ν ∈ insert a s, z ∈ Metric.ball ν r) ↔
            ∃ ν ∈ s, z ∈ Metric.ball ν r := by
          refine ⟨fun h ↦ ?_, fun ⟨ν, hν, hz⟩ ↦ ⟨ν, Finset.mem_insert_of_mem hν, hz⟩⟩
          rcases h with ⟨ν, hν, hz⟩
          rcases Finset.mem_insert.mp hν with rfl | hν
          · exact absurd hz hza
          · exact ⟨ν, hν, hz⟩
        by_cases hzs : ∃ ν ∈ s, z ∈ Metric.ball ν r
        · rw [ite_eq_left (hiff.mpr hzs), ite_eq_right hza, ite_eq_left hzs]
        · rw [ite_eq_right (fun h ↦ hzs (hiff.mp h)), ite_eq_right hza, ite_eq_right hzs]
    induction (BC i₀).charpoly.roots using Multiset.induction_on with
    | empty => simp
    | @cons z m ihm =>
      simp only [Multiset.countP_cons]; have hz := hsplit z; omega
  have hsum_nz2 : ∑ ν ∈ nonzeroSpectrum LC, algMult ν LC = 2 := by
    rw [hsum_nz_eq]
    have hiff_nz : ∀ z ∈ (BC i₀).charpoly.roots,
        (∃ ν ∈ nonzeroSpectrum LC, z ∈ Metric.ball ν r) ↔ z ≠ 0 := by
      intro z hz; refine ⟨?_, fun hz0 ↦ ?_⟩
      · rintro ⟨ν, hν, hzb⟩ rfl
        have hnorm1 := (isRoot_charpoly_norm_eq_one_or_zero_of_mem_stochasticRootLimits hL
          (mem_nonzeroSpectrum.mp hν).2).resolve_right (mem_nonzeroSpectrum.mp hν).1
        have hb := Metric.mem_ball.mp hzb; rw [dist_zero_left, hnorm1] at hb; linarith
      · have hpow_mem : z ^ (c i₀) ∈ nonzeroSpectrum (A.map Complex.ofReal) := by
          rw [nonzeroSpectrum_def]; refine Finset.mem_erase.mpr ⟨pow_ne_zero (c i₀) hz0, ?_⟩
          rw [Multiset.mem_toFinset, hroots_pow i₀]; exact Multiset.mem_map.mpr ⟨z, hz, rfl⟩
        rw [hspec] at hpow_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hpow_mem
        have hhalf_lt : (1 / 2 : ℝ) < ‖z‖ := by
          have hck_pos : (0 : ℝ) < (c i₀ : ℝ) := Nat.cast_pos.mpr (by have := hc1 i₀; omega)
          rcases hpow_mem with h1 | hlam_eq
          · by_contra hle; push Not at hle
            have hpow1 : ‖z ^ (c i₀)‖ = 1 := by rw [h1, norm_one]
            rw [norm_pow] at hpow1
            have : ‖z‖ ^ (c i₀) ≤ (1 / 2 : ℝ) ^ (c i₀) := pow_le_pow_left₀ (norm_nonneg _) hle _
            have : (1 / 2 : ℝ) ^ (c i₀) ≤ (1 / 2 : ℝ) ^ 1 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (hc1 i₀)
            linarith
          · by_contra hle; push Not at hle
            have hpowl : ‖z ^ (c i₀)‖ = |lam| := by rw [hlam_eq, Complex.norm_real]; rfl
            rw [norm_pow] at hpowl
            have h1 : ‖z‖ ^ (c i₀) ≤ (1 / 2 : ℝ) ^ (c i₀) := pow_le_pow_left₀ (norm_nonneg _) hle _
            have h2 : (1 / 2 : ℝ) ^ (c i₀) < (|lam| ^ ((c i₀ : ℝ)⁻¹)) ^ (c i₀) :=
              pow_lt_pow_left₀ hi₀_half (by norm_num) (Nat.one_le_iff_ne_zero.mp (hc1 i₀))
            rw [← Real.rpow_natCast (|lam| ^ ((c i₀ : ℝ)⁻¹)), ← Real.rpow_mul (abs_nonneg _),
              inv_mul_cancel₀ hck_pos.ne', Real.rpow_one] at h2
            linarith
        obtain ⟨ν, hν_RL, hzb⟩ := hi₀_union z hz
        refine ⟨ν, ?_, hzb⟩
        rw [nonzeroSpectrum_def]; refine Finset.mem_erase.mpr ⟨fun hν0 ↦ ?_, hν_RL⟩
        subst hν0; have hb := Metric.mem_ball.mp hzb; rw [dist_zero_right] at hb; linarith
    rw [Multiset.countP_congr rfl fun z hz ↦ propext (hiff_nz z hz)]
    have htotal : Multiset.countP (fun z : ℂ ↦ z ≠ 0) (BC i₀).charpoly.roots +
        Multiset.countP (fun z : ℂ ↦ z = 0) (BC i₀).charpoly.roots = n := by
      have hcard : (BC i₀).charpoly.roots.card = n := by
        rw [Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits _),
          Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      have hsum_card : Multiset.countP (fun z : ℂ ↦ z ≠ 0) (BC i₀).charpoly.roots +
          Multiset.countP (fun z : ℂ ↦ z = 0) (BC i₀).charpoly.roots =
          (BC i₀).charpoly.roots.card := by
        induction (BC i₀).charpoly.roots using Multiset.induction_on with
        | empty => simp
        | @cons z m ihm =>
          rw [Multiset.countP_cons, Multiset.countP_cons, Multiset.card_cons]
          by_cases hz : z = 0
          · rw [ite_eq_right (not_not.mpr hz), ite_eq_left hz]; omega
          · rw [ite_eq_left hz, ite_eq_right hz]; omega
      exact hsum_card.trans hcard
    have hzero_eq : Multiset.countP (fun z : ℂ ↦ z = 0) (BC i₀).charpoly.roots = n - 2 := by
      have hc0 : Multiset.countP (fun z : ℂ ↦ z = 0) (BC i₀).charpoly.roots =
          (BC i₀).charpoly.roots.count 0 := by
        induction (BC i₀).charpoly.roots using Multiset.induction_on with
        | empty => simp
        | @cons z m ihm =>
          rw [Multiset.countP_cons, Multiset.count_cons, ihm]
          by_cases hz : z = 0 <;> simp [hz, eq_comm]
      rw [hc0, Polynomial.count_roots, ← algMult_def, hmB0 i₀]
    omega
  have ht_pos : 1 ≤ t := by
    by_contra ht0; have hteq : t = 0 := by omega
    subst hteq; simp at hsum; omega
  have h1_mem : (1 : ℂ) ∈ nonzeroSpectrum LC := by
    rw [nonzeroSpectrum_def]; exact Finset.mem_erase.mpr ⟨one_ne_zero, h1_mem_RL⟩
  have ht_le2 : t ≤ 2 := by
    have hle := Finset.single_le_sum (f := fun ν ↦ algMult ν LC) (fun _ _ ↦ Nat.zero_le _) h1_mem
    rw [hmL1, hsum_nz2] at hle; exact hle
  rcases Nat.eq_or_lt_of_le ht_le2 with ht2 | ht1
  · right
    have hn₁ : 1 ≤ sizes ⟨0, by omega⟩ := hsizes ⟨0, by omega⟩
    have hn₂ : 1 ≤ sizes ⟨1, by omega⟩ := hsizes ⟨1, by omega⟩
    have hsum2 : sizes ⟨0, by omega⟩ + sizes ⟨1, by omega⟩ = n := by
      have hs := hsum; subst ht2; rw [Fin.sum_univ_two] at hs; simpa using hs
    let e₂ : Fin (sizes ⟨0, by omega⟩) ⊕ Fin (sizes ⟨1, by omega⟩) ≃
        Σ k : Fin t, Fin (sizes k) :=
      { toFun := fun | Sum.inl i => ⟨⟨0, by omega⟩, i⟩ | Sum.inr j => ⟨⟨1, by omega⟩, j⟩
        invFun := fun ⟨⟨kv, hkv⟩, a⟩ ↦
          if hk : kv = 0 then Sum.inl (Fin.cast (congrArg sizes (Fin.ext hk)) a)
          else Sum.inr (Fin.cast (congrArg sizes (Fin.ext (by dsimp; omega))) a)
        left_inv := fun x ↦ by rcases x with i | j <;> simp
        right_inv := fun ⟨⟨k, hk⟩, a⟩ ↦ by
          cases k with
          | zero => simp
          | succ k => cases k with | zero => simp | succ k => exfalso; omega }
    let σ₂ : Fin (sizes ⟨0, by omega⟩) ⊕ Fin (sizes ⟨1, by omega⟩) ≃ Fin n := e₂.trans e
    have hblock_eq : (sigmaBlockDiagEquiv blocks e).reindex σ₂.symm σ₂.symm =
        Matrix.fromBlocks (blocks ⟨0, by omega⟩) 0 0 (blocks ⟨1, by omega⟩) := by
      ext x y; rcases x with i | i <;> rcases y with j | j
      · simpa [σ₂, e₂] using sigmaBlockDiagEquiv_apply_eq blocks e ⟨0, by omega⟩ i j
      · simp [σ₂, e₂]
      · simp [σ₂, e₂]
      · simpa [σ₂, e₂] using sigmaBlockDiagEquiv_apply_eq blocks e ⟨1, by omega⟩ i j
    have hL_perm2 : IsPermSimilar L
        (reindexSum hsum2 (Matrix.fromBlocks (blocks ⟨0, by omega⟩) 0 0 (blocks ⟨1, by omega⟩))) :=
      hperm.trans (isPermSimilar_reindexSum_of_reindex_symm hsum2 σ₂ hblock_eq)
    have hLC_spec1 : nonzeroSpectrum LC = {1} := by
      refine Finset.Subset.antisymm (fun ν hν ↦ Finset.mem_singleton.mpr ?_)
        (Finset.singleton_subset_iff.mpr h1_mem)
      by_contra hne1
      have hs := Finset.sum_le_sum_of_subset (f := fun z ↦ algMult z LC)
        (Finset.insert_subset h1_mem (Finset.singleton_subset_iff.mpr hν))
      rw [Finset.sum_pair (Ne.symm hne1), hmL1, ht2, hsum_nz2] at hs
      have hposν : 1 ≤ algMult ν LC := algMult_pos_iff.mpr (mem_nonzeroSpectrum.mp hν).2; omega
    have hblocks_spec1 : nonzeroSpectrum
        ((Matrix.fromBlocks (blocks ⟨0, by omega⟩) 0 0 (blocks ⟨1, by omega⟩)).map
          Complex.ofReal) = {1} := by
      have hcp : ((Matrix.fromBlocks (blocks ⟨0, by omega⟩) 0 0 (blocks ⟨1, by omega⟩)).map
          Complex.ofReal).charpoly = LC.charpoly := by
        rw [charpoly_map_ofReal, charpoly_map_ofReal, ← reindexSum_charpoly hsum2,
          hL_perm2.charpoly_eq]
      ext z; have hz := Finset.ext_iff.mp hLC_spec1 z; simpa [mem_nonzeroSpectrum, hcp] using hz
    let M_roots : Multiset ℂ := (BC i₀).charpoly.roots.filter (· ∈ Metric.ball (1 : ℂ) r)
    have hM_card : M_roots.card = 2 := by
      rw [← Multiset.countP_eq_card_filter, hi₀ 1 h1_mem_RL, hmL1, ht2]
    have hM_nz : ∀ z ∈ M_roots, z ≠ 0 := fun z hz h0 ↦ by
      have hb := Metric.mem_ball.mp (Multiset.mem_filter.mp hz).2
      rw [h0, dist_zero_left, norm_one] at hb; linarith
    have hM_pow : M_roots.map (fun z : ℂ ↦ z ^ (c i₀)) = {1, (lam : ℂ)} := by
      have hmap_le : M_roots.map (fun z : ℂ ↦ z ^ (c i₀)) ≤
          (A.map Complex.ofReal).charpoly.roots := by
        rw [hroots_pow i₀]; exact Multiset.map_le_map (Multiset.filter_le _ _)
      have hno0 : (0 : ℂ) ∉ M_roots.map (fun z : ℂ ↦ z ^ (c i₀)) := by
        rw [Multiset.mem_map]; rintro ⟨z, hz, hz0⟩; exact pow_ne_zero (c i₀) (hM_nz z hz) hz0
      have hAC_roots : (A.map Complex.ofReal).charpoly.roots =
          (1 : ℂ) ::ₘ ((lam : ℂ) ::ₘ Multiset.replicate (n - 2) 0) := by
        ext z; rw [Polynomial.count_roots]
        have hlamC0 : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam0
        have hlamC1 : (lam : ℂ) ≠ 1 := fun h ↦ hlam1 (Complex.ofReal_injective h)
        by_cases hz1 : z = 1
        · subst hz1; rw [← algMult_def]; simp [hmA1, hlamC1.symm, Multiset.count_replicate]
        by_cases hzlam : z = (lam : ℂ)
        · subst hzlam; rw [← algMult_def]
          simp [hmAlam, hlamC1, Multiset.count_replicate, hlamC0.symm]
        by_cases hz0 : z = 0
        · subst hz0; rw [← algMult_def]; simp [hmA0, hlamC0.symm]
        have hnot : z ∉ (A.map Complex.ofReal).charpoly.roots := fun hm ↦ by
          have hmem : z ∈ nonzeroSpectrum (A.map Complex.ofReal) := by
            rw [nonzeroSpectrum_def]
            exact Finset.mem_erase.mpr ⟨hz0, Multiset.mem_toFinset.mpr hm⟩
          rw [hspec] at hmem; simp [hz1, hzlam] at hmem
        rw [← Polynomial.count_roots, Multiset.count_eq_zero.mpr hnot]
        simp [hz1, hzlam, Ne.symm hz0, Multiset.count_replicate]
      rw [hAC_roots] at hmap_le
      have hle2 : M_roots.map (fun z : ℂ ↦ z ^ (c i₀)) ≤ ({1, (lam : ℂ)} : Multiset ℂ) := by
        rw [Multiset.le_iff_count] at hmap_le ⊢; intro z; have hc := hmap_le z
        by_cases hz0 : z = 0
        · subst hz0; rw [Multiset.count_eq_zero.mpr hno0]; exact Nat.zero_le _
        · simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton,
            Multiset.count_replicate, ite_eq_right (Ne.symm hz0), zero_add] at hc ⊢
          omega
      exact Multiset.eq_of_le_of_card_le hle2 (by simp [hM_card])
    obtain ⟨z₁, z₂, hM_pair⟩ := Multiset.card_eq_two.mp hM_card
    have hprod_pow : (z₁ * z₂) ^ (c i₀) = (lam : ℂ) := by
      have hmap2 : ({z₁ ^ (c i₀), z₂ ^ (c i₀)} : Multiset ℂ) = {1, (lam : ℂ)} := by
        simpa [hM_pair] using hM_pow
      have hprod_eq := congrArg Multiset.prod hmap2
      simp only [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton] at hprod_eq
      rw [mul_pow, hprod_eq, one_mul]
    have hM_star : M_roots.map star = M_roots := by
      ext w
      rw [show w = star (star w) from (star_star w).symm,
        Multiset.count_map_eq_count' star M_roots star_injective, star_star]
      simp only [M_roots, Multiset.count_filter]
      have hball_star : (star w ∈ Metric.ball (1 : ℂ) r) ↔ (w ∈ Metric.ball (1 : ℂ) r) := by
        simp only [Metric.mem_ball, dist_eq_norm]
        rw [show ‖star w - 1‖ = ‖star (w - 1)‖ by simp, norm_star]
      have hcnt : (BC i₀).charpoly.roots.count (star w) = (BC i₀).charpoly.roots.count w := by
        rw [Polynomial.count_roots, Polynomial.count_roots, charpoly_map_ofReal]
        exact rootMultiplicity_map_ofReal_conj (B i₀).charpoly w
      by_cases hw : w ∈ Metric.ball (1 : ℂ) r
      · rw [ite_eq_left (hball_star.mpr hw), ite_eq_left hw, hcnt]
      · rw [ite_eq_right (fun h ↦ hw (hball_star.mp h)), ite_eq_right hw]
    have hprod_pos : ∃ p : ℝ, 0 < p ∧ z₁ * z₂ = (p : ℂ) := by
      have hpair_star : ({star z₁, star z₂} : Multiset ℂ) = {z₁, z₂} := by
        simpa [hM_pair] using hM_star
      have hmem1 : star z₁ ∈ ({z₁, z₂} : Multiset ℂ) := by rw [← hpair_star]; simp
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem1
      rcases hmem1 with h11 | h12
      · have h22 : star z₂ = z₂ := by
          have hpair2 : ({z₁, star z₂} : Multiset ℂ) = {z₁, z₂} := by simpa [h11] using hpair_star
          simpa using hpair2
        have him1 : z₁.im = 0 := by have him' := congrArg Complex.im h11; simp at him'; linarith
        have him2 : z₂.im = 0 := by have him' := congrArg Complex.im h22; simp at him'; linarith
        have hb1 := Metric.mem_ball.mp
          (Multiset.mem_filter.mp (show z₁ ∈ M_roots by rw [hM_pair]; simp)).2
        have hb2 := Metric.mem_ball.mp
          (Multiset.mem_filter.mp (show z₂ ∈ M_roots by rw [hM_pair]; simp)).2
        rw [dist_eq_norm] at hb1 hb2
        have hr1 : 0 < z₁.re := by
          have hre := abs_le.mp (le_trans (Complex.abs_re_le_norm (z₁ - 1)) hb1.le)
          simp only [Complex.sub_re, Complex.one_re] at hre; linarith
        have hr2 : 0 < z₂.re := by
          have hre := abs_le.mp (le_trans (Complex.abs_re_le_norm (z₂ - 1)) hb2.le)
          simp only [Complex.sub_re, Complex.one_re] at hre; linarith
        exact ⟨z₁.re * z₂.re, mul_pos hr1 hr2,
          Complex.ext (by simp [Complex.mul_re, him1, him2]) (by simp [Complex.mul_im, him1, him2])⟩
      · refine ⟨Complex.normSq z₁,
          Complex.normSq_pos.mpr (hM_nz z₁ (by rw [hM_pair]; simp)), ?_⟩
        rw [← h12, Complex.ext_iff]; simp [Complex.normSq_apply]; ring
    obtain ⟨p, hp_pos, hp_eq⟩ := hprod_pos
    rw [hp_eq, ← Complex.ofReal_pow, Complex.ofReal_inj] at hprod_pow
    exact ⟨by rw [← hprod_pow]; exact pow_pos hp_pos (c i₀),
      sizes ⟨0, by omega⟩, sizes ⟨1, by omega⟩, hsum2,
      blocks ⟨0, by omega⟩, blocks ⟨1, by omega⟩, hn₁, hn₂,
      (hblocks ⟨0, by omega⟩).1, (hblocks ⟨0, by omega⟩).2,
      (hblocks ⟨1, by omega⟩).1, (hblocks ⟨1, by omega⟩).2, hL_perm2, hblocks_spec1⟩
  · left
    have ht_eq1 : t = 1 := by omega
    subst ht_eq1
    let e₁_sig : Fin (sizes 0) ≃ Σ k : Fin 1, Fin (sizes k) :=
      { toFun := fun a ↦ ⟨0, a⟩
        invFun := fun ⟨⟨k, hk⟩, a⟩ ↦ Fin.cast (by congr 1; ext; simp; omega) a
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨k, hk⟩, a⟩ ↦ by cases k with | zero => rfl | succ k => omega }
    let e₀ : Fin (sizes 0) ≃ Fin n := e₁_sig.trans e
    have hsig_eq : sigmaBlockDiagEquiv blocks e = (blocks 0).reindex e₀ e₀ := by
      ext p q
      rw [← Equiv.apply_symm_apply e₀ p, ← Equiv.apply_symm_apply e₀ q,
        reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact sigmaBlockDiagEquiv_apply_eq blocks e 0 (e₀.symm p) (e₀.symm q)
    have hL_irr : L.IsIrreducible := by
      refine hperm.isIrreducible_iff.mpr ?_
      rw [hsig_eq, isIrreducible_reindex_iff e₀ (blocks 0)]; exact (hblocks 0).2
    obtain ⟨ν₂, hν₂_mem, hν₂_ne1⟩ : ∃ ν₂ ∈ nonzeroSpectrum LC, ν₂ ≠ 1 := by
      by_contra hno; push Not at hno
      have hnz_eq1 := Finset.Subset.antisymm (fun ν hν ↦ Finset.mem_singleton.mpr (hno ν hν))
        (Finset.singleton_subset_iff.mpr h1_mem)
      rw [hnz_eq1, Finset.sum_singleton, hmL1] at hsum_nz2; omega
    have hν₂_ne0 : ν₂ ≠ 0 := (mem_nonzeroSpectrum.mp hν₂_mem).1
    have hν₂_norm : ‖ν₂‖ = 1 :=
      (isRoot_charpoly_norm_eq_one_or_zero_of_mem_stochasticRootLimits hL
        (mem_nonzeroSpectrum.mp hν₂_mem).2).resolve_right hν₂_ne0
    have hν₂_mult : algMult ν₂ LC = 1 := by
      have hs := Finset.sum_le_sum_of_subset (f := fun z ↦ algMult z LC)
        (Finset.insert_subset h1_mem (Finset.singleton_subset_iff.mpr hν₂_mem))
      rw [Finset.sum_pair (Ne.symm hν₂_ne1), hmL1, hsum_nz2] at hs
      have hpos : 1 ≤ algMult ν₂ LC := algMult_pos_iff.mpr (mem_nonzeroSpectrum.mp hν₂_mem).2; omega
    have hnz_pair : nonzeroSpectrum LC = {1, ν₂} := by
      refine Finset.Subset.antisymm (fun z hz ↦ ?_)
        (Finset.insert_subset h1_mem (Finset.singleton_subset_iff.mpr hν₂_mem))
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hnot; push Not at hnot
      have hs := Finset.sum_le_sum_of_subset (f := fun w ↦ algMult w LC)
        (Finset.insert_subset h1_mem (Finset.insert_subset hν₂_mem
          (Finset.singleton_subset_iff.mpr hz)))
      rw [Finset.sum_insert (by simp [hν₂_ne1.symm, hnot.1.symm]),
        Finset.sum_insert (by simp [hnot.2.symm]), Finset.sum_singleton,
        hmL1, hν₂_mult, hsum_nz2] at hs
      have hposz : 1 ≤ algMult z LC := algMult_pos_iff.mpr (mem_nonzeroSpectrum.mp hz).2; omega
    have hstar_mem : star ν₂ ∈ nonzeroSpectrum LC := by
      rw [mem_nonzeroSpectrum, ← algMult_pos_iff, algMult_def]
      refine ⟨star_ne_zero.mpr hν₂_ne0, ?_⟩
      rw [charpoly_map_ofReal, rootMultiplicity_map_ofReal_conj, ← charpoly_map_ofReal,
        ← algMult_def, hν₂_mult]; exact Nat.one_pos
    rw [hnz_pair, Finset.mem_insert, Finset.mem_singleton] at hstar_mem
    have hstar_eq : star ν₂ = ν₂ := hstar_mem.resolve_left
      (fun h1 ↦ absurd (by simpa using congrArg star h1) hν₂_ne1)
    have him0 : ν₂.im = 0 := by have him' := congrArg Complex.im hstar_eq; simp at him'; linarith
    have hre_sq : ν₂.re ^ 2 = 1 := by
      have hn1 : ‖ν₂‖ ^ 2 = 1 := by rw [hν₂_norm, one_pow]
      rw [Complex.sq_norm, Complex.normSq_apply, him0] at hn1; linarith
    have hν₂_neg1 : ν₂ = -1 := by
      rcases sq_eq_one_iff.mp hre_sq with hr1 | hrm1
      · exact absurd (Complex.ext hr1 him0) hν₂_ne1
      · exact Complex.ext hrm1 (by simp [him0])
    rw [hν₂_neg1] at hnz_pair; exact ⟨hL_irr, hnz_pair⟩

/-- Any irreducible row-stochastic matrix `L` having `-1` as an eigenvalue admits a bipartite
permutation-similar form `fromBlocks 0 L₁₂ L₂₁ 0`. -/
private lemma bipartite_form_of_isIrreducible_of_neg_one_eig {n : ℕ}
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : L ∈ rowStochastic ℝ (Fin n)) (hL_irr : L.IsIrreducible)
    (hneg1 : (-1 : ℂ) ∈ nonzeroSpectrum (L.map Complex.ofReal)) :
    ∃ (n₁ n₂ : ℕ) (h : n₁ + n₂ = n)
      (L₁₂ : Matrix (Fin n₁) (Fin n₂) ℝ) (L₂₁ : Matrix (Fin n₂) (Fin n₁) ℝ),
      1 ≤ n₁ ∧ 1 ≤ n₂ ∧
      IsPermSimilar L (reindexSum h (Matrix.fromBlocks 0 L₁₂ L₂₁ 0)) := by
  have hrootC : (L.map Complex.ofReal).charpoly.IsRoot (-1) := (mem_nonzeroSpectrum.mp hneg1).2
  have hrootR : L.charpoly.IsRoot (-1) := by
    rw [Polynomial.IsRoot.def, charpoly_map_ofReal, Polynomial.eval_map] at hrootC
    have h2 : Complex.ofRealHom (L.charpoly.eval (-1)) =
        L.charpoly.eval₂ Complex.ofRealHom (-1) := by
      simpa using (Polynomial.eval₂_hom Complex.ofRealHom (-1 : ℝ) (p := L.charpoly)).symm
    rw [← h2] at hrootC
    exact Complex.ofReal_injective (by simpa [Polynomial.IsRoot.def] using hrootC)
  rw [← Matrix.charpoly_mulVecLin, ← Module.End.hasEigenvalue_iff_isRoot_charpoly] at hrootR
  obtain ⟨u, hu⟩ := hrootR.exists_hasEigenvector
  have hLu : L *ᵥ u = (-1 : ℝ) • u := hu.apply_eq_smul
  have _ : Nonempty (Fin n) := by
    by_contra hemp; rw [not_nonempty_iff] at hemp; exact hu.2 (Subsingleton.elim _ _)
  obtain ⟨π, hπ, _⟩ := existsUnique_isStationaryDist_of_isIrreducible hL hL_irr
  obtain ⟨p₀⟩ := ‹Nonempty (Fin n)›
  have hu_const : ∀ i j : Fin n, |u i| = |u j| :=
    irreducible_right_one_eig_const hL hL_irr (abs_mulVec_eq_of_neg_one_eig hL hπ hLu)
  let c : ℝ := |u p₀|
  have hc_pos : 0 < c := by
    by_contra hle; push Not at hle
    have hc0 : c = 0 := le_antisymm hle (abs_nonneg _)
    exact hu.2 (funext fun i ↦ abs_eq_zero.mp ((hu_const i p₀).trans hc0))
  let s : Fin n → ℝ := c⁻¹ • u
  have hLs : L *ᵥ s = (-1 : ℝ) • s := by dsimp only [s]; rw [Matrix.mulVec_smul, hLu, smul_comm]
  have hs_pm : ∀ i : Fin n, s i = 1 ∨ s i = -1 := fun i ↦ by
    have hi : |u i| = c := hu_const i p₀
    have hsi : |s i| = 1 := by
      simp only [s, Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hc_pos, hi]
      exact inv_mul_cancel₀ hc_pos.ne'
    exact (abs_eq zero_le_one).mp hsi
  have hbip_edge : ∀ i j : Fin n, 0 < L i j → s j = -s i := fun i j hij ↦ by
    have hsum0 : ∑ k : Fin n, L i k * (1 + s i * s k) = 0 := by
      have h1 : ∑ k : Fin n, L i k * (1 + s i * s k) =
          (∑ k : Fin n, L i k) + s i * (L *ᵥ s) i := by
        simp only [mul_add, mul_one, Finset.sum_add_distrib, mulVec, dotProduct, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
      have hsi_sq : s i * s i = 1 := by rcases hs_pm i with h | h <;> rw [h] <;> ring
      rw [h1, sum_row_of_mem_rowStochastic hL i, hLs]
      simp only [neg_smul, one_smul, Pi.neg_apply, mul_neg]; linarith
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ by
      refine mul_nonneg (nonneg_of_mem_rowStochastic hL) ?_
      rcases hs_pm i with hi | hi <;> rcases hs_pm k with hk | hk <;> rw [hi, hk] <;> norm_num).mp
      hsum0 j (Finset.mem_univ j)
    have h1s : 1 + s i * s j = 0 := (mul_eq_zero.mp hterm).resolve_left hij.ne'
    rcases hs_pm i with hi | hi <;> rcases hs_pm j with hj | hj <;>
      rw [hi, hj] at h1s ⊢ <;> linarith
  let n₁ : ℕ := Fintype.card {i : Fin n // s i = 1}
  let n₂ : ℕ := Fintype.card {i : Fin n // ¬ s i = 1}
  let e : Fin n₁ ⊕ Fin n₂ ≃ Fin n :=
    (Equiv.sumCongr (Fintype.equivFin {i : Fin n // s i = 1}).symm
      (Fintype.equivFin {i : Fin n // ¬ s i = 1}).symm).trans
      (Equiv.sumCompl (fun i : Fin n ↦ s i = 1))
  have hsum : n₁ + n₂ = n := by
    have hc := (Fintype.card_sum.symm.trans (Fintype.card_congr e)).trans (Fintype.card_fin n)
    simpa only [Fintype.card_fin] using hc
  have hs_inl : ∀ i : Fin n₁, s (e (Sum.inl i)) = 1 := fun i ↦
    ((Fintype.equivFin {i : Fin n // s i = 1}).symm i).2
  have hs_inr : ∀ j : Fin n₂, s (e (Sum.inr j)) = -1 := fun j ↦
    (hs_pm _).resolve_left ((Fintype.equivFin {i : Fin n // ¬ s i = 1}).symm j).2
  have hn₁ : 1 ≤ n₁ := by
    by_contra hn1_0; have hn1_eq : n₁ = 0 := by omega
    have hall_neg : ∀ p : Fin n, s p = -1 := fun p ↦ by
      rcases e.surjective p with ⟨i | j, rfl⟩
      · exact absurd i.isLt (by omega)
      · exact hs_inr j
    have hLs0 := congrFun hLs p₀
    simp only [mulVec, dotProduct, hall_neg, mul_neg, mul_one, Finset.sum_neg_distrib,
      sum_row_of_mem_rowStochastic hL p₀, neg_smul, one_smul, Pi.neg_apply] at hLs0; linarith
  have hn₂ : 1 ≤ n₂ := by
    by_contra hn2_0; have hn2_eq : n₂ = 0 := by omega
    have hall_pos : ∀ p : Fin n, s p = 1 := fun p ↦ by
      rcases e.surjective p with ⟨i | j, rfl⟩
      · exact hs_inl i
      · exact absurd j.isLt (by omega)
    have hLs0 := congrFun hLs p₀
    simp only [mulVec, dotProduct, hall_pos, mul_one, sum_row_of_mem_rowStochastic hL p₀,
      neg_smul, one_smul, Pi.neg_apply] at hLs0; linarith
  let L₁₂ : Matrix (Fin n₁) (Fin n₂) ℝ := Matrix.of fun i j ↦ L (e (Sum.inl i)) (e (Sum.inr j))
  let L₂₁ : Matrix (Fin n₂) (Fin n₁) ℝ := Matrix.of fun i j ↦ L (e (Sum.inr i)) (e (Sum.inl j))
  have hL_blocks : L.reindex e.symm e.symm = Matrix.fromBlocks 0 L₁₂ L₂₁ 0 := by
    ext x y; rcases x with i | i <;> rcases y with j | j
    · simp only [reindex_apply, submatrix_apply, Equiv.symm_symm, Matrix.fromBlocks_apply₁₁,
        Matrix.zero_apply]
      refine le_antisymm ?_ (nonneg_of_mem_rowStochastic hL)
      by_contra! hpos; have hcontra := hbip_edge _ _ hpos
      rw [hs_inl i, hs_inl j] at hcontra; linarith
    · rfl
    · rfl
    · simp only [reindex_apply, submatrix_apply, Equiv.symm_symm, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply]
      refine le_antisymm ?_ (nonneg_of_mem_rowStochastic hL)
      by_contra! hpos; have hcontra := hbip_edge _ _ hpos
      rw [hs_inr i, hs_inr j] at hcontra; linarith
  exact ⟨n₁, n₂, hsum, L₁₂, L₂₁, hn₁, hn₂,
    isPermSimilar_reindexSum_of_reindex_symm hsum e hL_blocks⟩

/-- Reconstruction of `A = rankTwoBlockMatrix 1 lam w v` when `A` commutes with a bipartite
irreducible row-stochastic limit `L' = fromBlocks 0 L₁₂ L₂₁ 0`. -/
private lemma reconstruct_rankTwo_of_commute_bipartite {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    {A' : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ}
    {L₁₂ : Matrix (Fin n₁) (Fin n₂) ℝ} {L₂₁ : Matrix (Fin n₂) (Fin n₁) ℝ}
    (hA' : A' ∈ rowStochastic ℝ (Fin n₁ ⊕ Fin n₂))
    (hA'_rank : A'.rank = 2) {lam : ℝ} (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1)
    (hA'_cp : A'.charpoly = (X - 1) * (X - C lam) * X ^ (n₁ + n₂ - 2))
    (hmlam : algMult (lam : ℂ) (A'.map Complex.ofReal) = 1)
    (hL' : Matrix.fromBlocks 0 L₁₂ L₂₁ 0 ∈ rowStochastic ℝ (Fin n₁ ⊕ Fin n₂))
    (hL'_irr : (Matrix.fromBlocks 0 L₁₂ L₂₁ 0).IsIrreducible)
    (hL'_lim : Matrix.fromBlocks 0 L₁₂ L₂₁ 0 ∈ stochasticRootLimits A')
    (hcomm : Commute A' (Matrix.fromBlocks 0 L₁₂ L₂₁ 0)) :
    ∃ (w : Fin n₁ → ℝ) (v : Fin n₂ → ℝ),
      (∀ i, 0 < w i) ∧ (∀ j, 0 < v j) ∧ (∑ i, w i = 1) ∧ (∑ j, v j = 1) ∧
      A' = rankTwoBlockMatrix 1 lam w v := by
  let L' := Matrix.fromBlocks (0 : Matrix (Fin n₁) (Fin n₁) ℝ) L₁₂ L₂₁ 0
  have _ : Nonempty (Fin n₁ ⊕ Fin n₂) := ⟨Sum.inl ⟨0, hn₁⟩⟩
  obtain ⟨π, hπ, hπ_uniq⟩ := existsUnique_isStationaryDist_of_isIrreducible hL' hL'_irr
  let w' : Fin n₁ → ℝ := fun i ↦ π (Sum.inl i)
  let v' : Fin n₂ → ℝ := fun j ↦ π (Sum.inr j)
  have hw'v' : v' ᵥ* L₂₁ = w' ∧ w' ᵥ* L₁₂ = v' :=
    ⟨funext fun j ↦ by
      simpa [L', w', v', vecMul, dotProduct, Fintype.sum_sum_type]
        using congrFun hπ.2.2 (Sum.inl j),
     funext fun j ↦ by
      simpa [L', w', v', vecMul, dotProduct, Fintype.sum_sum_type]
        using congrFun hπ.2.2 (Sum.inr j)⟩
  have hrow12 : ∀ i : Fin n₁, ∑ j : Fin n₂, L₁₂ i j = 1 := fun i ↦ by
    simpa [L', Fintype.sum_sum_type] using sum_row_of_mem_rowStochastic hL' (Sum.inl i)
  have hsum_eq : ∑ i : Fin n₁, w' i = ∑ j : Fin n₂, v' j := by
    calc ∑ i : Fin n₁, w' i = ∑ i : Fin n₁, w' i * ∑ j : Fin n₂, L₁₂ i j := by
          simp_rw [hrow12, mul_one]
      _ = ∑ j : Fin n₂, ∑ i : Fin n₁, w' i * L₁₂ i j := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ = ∑ j : Fin n₂, v' j := by rw [← hw'v'.2]; rfl
  have hsum_tot : ∑ i : Fin n₁, w' i + ∑ j : Fin n₂, v' j = 1 := by
    simpa [w', v', Fintype.sum_sum_type] using hπ.2.1
  let w : Fin n₁ → ℝ := fun i ↦ 2 * w' i; let v : Fin n₂ → ℝ := fun j ↦ 2 * v' j
  have hw_pos : ∀ i, 0 < w i := fun i ↦ mul_pos (by norm_num) (hπ.1 (Sum.inl i))
  have hv_pos : ∀ j, 0 < v j := fun j ↦ mul_pos (by norm_num) (hπ.1 (Sum.inr j))
  have hw_sum : ∑ i, w i = 1 := by simp only [w, ← Finset.mul_sum]; linarith
  have hv_sum : ∑ j, v j = 1 := by simp only [v, ← Finset.mul_sum]; linarith
  let uPos : Fin n₁ ⊕ Fin n₂ → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 1)
  let uNeg : Fin n₁ ⊕ Fin n₂ → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
  let piPos : Fin n₁ ⊕ Fin n₂ → ℝ := Sum.elim w v
  let piNeg : Fin n₁ ⊕ Fin n₂ → ℝ := Sum.elim w (-v)
  have huPos_one : uPos = 1 := funext fun | Sum.inl _ => rfl | Sum.inr _ => rfl
  have hpiPos_eq : piPos = (2 : ℝ) • π := funext fun
    | Sum.inl i => by simp [piPos, w, w']
    | Sum.inr j => by simp [piPos, v, v']
  have hLuPos : L' *ᵥ uPos = uPos := by rw [huPos_one]; exact one_vecMul_of_mem_rowStochastic hL'
  have hLuNeg : L' *ᵥ uNeg = (-1 : ℝ) • uNeg := by
    ext p; rcases p with i | i
    · have hi := sum_row_of_mem_rowStochastic hL' (Sum.inl i)
      simp only [L', uNeg, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Finset.sum_const_zero, zero_add,
        Sum.elim_inl, Sum.elim_inr, mul_neg, mul_one, Finset.sum_neg_distrib, neg_smul,
        one_smul, Pi.neg_apply] at hi ⊢; linarith
    · have hi := sum_row_of_mem_rowStochastic hL' (Sum.inr i)
      simp only [L', uNeg, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
        Sum.elim_inl, Sum.elim_inr, mul_one, neg_smul, one_smul, Pi.neg_apply, neg_neg] at hi ⊢
      exact hi
  have hpiPosL : piPos ᵥ* L' = piPos := by rw [hpiPos_eq, Matrix.smul_vecMul, hπ.2.2]
  have hpiNegL : piNeg ᵥ* L' = (-1 : ℝ) • piNeg := by
    ext p; rcases p with j | j
    · have hj := congrFun hw'v'.1 j
      simp only [L', piNeg, w, v, vecMul, dotProduct, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero,
        Finset.sum_const_zero, zero_add, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, neg_mul,
        Finset.sum_neg_distrib, neg_smul, one_smul] at hj ⊢
      have h2 : ∑ x, 2 * v' x * L₂₁ x j = 2 * ∑ x, v' x * L₂₁ x j := by
        simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [h2, hj]
    · have hj := congrFun hw'v'.2 j
      simp only [L', piNeg, w, v, vecMul, dotProduct, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero,
        Finset.sum_const_zero, add_zero, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, neg_smul,
        one_smul, neg_neg] at hj ⊢
      have h2 : ∑ x, 2 * w' x * L₁₂ x j = 2 * ∑ x, w' x * L₁₂ x j := by
        simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [h2, hj]
  let p₀ : Fin n₁ ⊕ Fin n₂ := Sum.inl ⟨0, hn₁⟩
  have hright_neg1 : ∀ z : Fin n₁ ⊕ Fin n₂ → ℝ, L' *ᵥ z = (-1 : ℝ) • z → z = z p₀ • uNeg := by
    intro z hz; let z' : Fin n₁ ⊕ Fin n₂ → ℝ := z - z p₀ • uNeg
    have hz' : L' *ᵥ z' = (-1 : ℝ) • z' := by
      dsimp only [z']; rw [Matrix.mulVec_sub, hz, Matrix.mulVec_smul, hLuNeg, smul_sub, smul_comm]
    have hz_eq := abs_mulVec_eq_of_neg_one_eig hL' hπ hz'
    have hz'0 : z' p₀ = 0 := by simp [z', p₀, uNeg]
    have hz'0_all : ∀ x, z' x = 0 := fun x ↦ by
      have hx := irreducible_right_one_eig_const hL' hL'_irr hz_eq x p₀
      rw [hz'0, abs_zero] at hx; exact abs_eq_zero.mp hx
    exact sub_eq_zero.mp (funext hz'0_all)
  have hleft_neg1 : ∀ y : Fin n₁ ⊕ Fin n₂ → ℝ, y ᵥ* L' = (-1 : ℝ) • y →
      y = (y p₀ / piNeg p₀) • piNeg := by
    intro y hy; have hpiNeg0 : piNeg p₀ ≠ 0 := (hw_pos ⟨0, hn₁⟩).ne'
    let y' : Fin n₁ ⊕ Fin n₂ → ℝ := y - (y p₀ / piNeg p₀) • piNeg
    have hy' : y' ᵥ* L' = (-1 : ℝ) • y' := by
      dsimp only [y']; rw [Matrix.sub_vecMul, hy, Matrix.smul_vecMul, hpiNegL, smul_sub, smul_comm]
    have hy_le : ∀ q, |y' q| ≤ ((fun p ↦ |y' p|) ᵥ* L') q := fun q ↦ by
      have hq : (y' ᵥ* L') q = -y' q := by simpa using congrFun hy' q
      calc |y' q| = |(y' ᵥ* L') q| := by rw [hq, abs_neg]
        _ ≤ ∑ p, |y' p * L' p q| := Finset.abs_sum_le_sum_abs (fun p ↦ y' p * L' p q) Finset.univ
        _ = ((fun p ↦ |y' p|) ᵥ* L') q := Finset.sum_congr rfl fun p _ ↦ by
            rw [abs_mul, abs_of_nonneg (nonneg_of_mem_rowStochastic hL')]
    have hy_eq : (fun p ↦ |y' p|) ᵥ* L' = fun p ↦ |y' p| := by
      have hsum0 : ∑ q, (((fun p ↦ |y' p|) ᵥ* L') q - |y' q|) = 0 := by
        have h1 : ∑ q, ((fun p ↦ |y' p|) ᵥ* L') q = ∑ p, |y' p| := by
          calc ∑ q, ((fun p ↦ |y' p|) ᵥ* L') q = ((fun p ↦ |y' p|) ᵥ* L') ⬝ᵥ 1 := by
                simp [dotProduct]
            _ = (fun p ↦ |y' p|) ⬝ᵥ (L' *ᵥ 1) := (Matrix.dotProduct_mulVec _ L' 1).symm
            _ = ∑ p, |y' p| := by rw [one_vecMul_of_mem_rowStochastic hL']; simp [dotProduct]
        rw [Finset.sum_sub_distrib, h1, sub_self]
      ext q; have := (Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ sub_nonneg.mpr (hy_le p)).mp
        hsum0 q (Finset.mem_univ q); linarith
    obtain ⟨b, hb⟩ := irreducible_left_one_eig_smul_stationary hπ hπ_uniq hy_eq
    have hy'0 : y' p₀ = 0 := by simp [y', div_mul_cancel₀ _ hpiNeg0]
    have hb0 : b = 0 := by
      have hp0 : b * π p₀ = 0 := by simpa [hy'0] using (congrFun hb p₀).symm
      exact (mul_eq_zero.mp hp0).resolve_right (hπ.1 p₀).ne'
    have hy'0_all : ∀ x, y' x = 0 := fun x ↦ by
      have hp : |y' x| = 0 := by simpa [hb0] using congrFun hb x
      exact abs_eq_zero.mp hp
    exact sub_eq_zero.mp (funext hy'0_all)
  have hAuPos : A' *ᵥ uPos = uPos := by rw [huPos_one]; exact one_vecMul_of_mem_rowStochastic hA'
  obtain ⟨c, hc_eq⟩ : ∃ c : ℝ, A' *ᵥ uNeg = c • uNeg :=
    ⟨(A' *ᵥ uNeg) p₀, hright_neg1 _
      (by rw [Matrix.mulVec_mulVec, ← hcomm.eq, ← Matrix.mulVec_mulVec, hLuNeg,
        Matrix.mulVec_smul])⟩
  obtain ⟨b_pos, hb_pos⟩ := irreducible_left_one_eig_smul_stationary hπ hπ_uniq (y := piPos ᵥ* A')
    (by rw [Matrix.vecMul_vecMul, hcomm.eq, ← Matrix.vecMul_vecMul, hpiPosL])
  have hpiPosA : piPos ᵥ* A' = piPos := by
    have hsum1 : (piPos ᵥ* A') ⬝ᵥ 1 = 2 := by
      rw [← Matrix.dotProduct_mulVec, one_vecMul_of_mem_rowStochastic hA']
      simp [piPos, dotProduct, Fintype.sum_sum_type, hw_sum, hv_sum]; norm_num
    rw [hb_pos, smul_dotProduct, smul_eq_mul,
      show π ⬝ᵥ 1 = 1 from by simpa [dotProduct] using hπ.2.1] at hsum1
    rw [hb_pos, show b_pos = 2 by linarith, hpiPos_eq]
  obtain ⟨c', hc'_eq⟩ : ∃ c' : ℝ, piNeg ᵥ* A' = c' • piNeg :=
    ⟨(piNeg ᵥ* A') p₀ / piNeg p₀, hleft_neg1 _
      (by rw [Matrix.vecMul_vecMul, hcomm.eq, ← Matrix.vecMul_vecMul, hpiNegL, Matrix.smul_vecMul])⟩
  have hdot_mm : piNeg ⬝ᵥ uNeg = 2 := by
    simp [piNeg, uNeg, dotProduct, Fintype.sum_sum_type, hw_sum, hv_sum]; norm_num
  have hdot_mp : piNeg ⬝ᵥ uPos = 0 := by
    simp [piNeg, uPos, dotProduct, Fintype.sum_sum_type, hw_sum, hv_sum]
  have hdot_pm : piPos ⬝ᵥ uNeg = 0 := by
    simp [piPos, uNeg, dotProduct, Fintype.sum_sum_type, hw_sum, hv_sum]
  have hdot_pp : piPos ⬝ᵥ uPos = 2 := by
    simp [piPos, uPos, dotProduct, Fintype.sum_sum_type, hw_sum, hv_sum]; norm_num
  have hc_eq_c' : c' = c := by
    have h1 := Matrix.dotProduct_mulVec piNeg A' uNeg
    rw [hc'_eq, hc_eq, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hdot_mm] at h1
    linarith
  have hli : LinearIndependent ℝ ![uPos, uNeg] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have h0 := congrFun hg (Sum.inl ⟨0, hn₁⟩); have h1 := congrFun hg (Sum.inr ⟨0, hn₂⟩)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, uPos, uNeg, Sum.elim_inl, Sum.elim_inr, mul_one, mul_neg,
      Pi.zero_apply] at h0 h1
    intro i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith
  have hc_eq_lam : c = lam := by
    have hroot_lam : A'.charpoly.IsRoot lam := by rw [hA'_cp]; simp [Polynomial.IsRoot.def]
    rw [← Matrix.charpoly_mulVecLin, ← Module.End.hasEigenvalue_iff_isRoot_charpoly] at hroot_lam
    obtain ⟨u_lam, hu_lam⟩ := hroot_lam.exists_hasEigenvector
    have hAu_lam : A' *ᵥ u_lam = lam • u_lam := hu_lam.apply_eq_smul
    obtain ⟨c_seq, B, hctend, hc1, _, hpow, hlim⟩ := mem_stochasticRootLimits.mp hL'_lim
    have hB_eig : ∀ k : ℕ, ∃ μ_k : ℝ,
        B k *ᵥ u_lam = μ_k • u_lam ∧ μ_k ^ (c_seq k) = lam := fun k ↦ by
      have hcommB : A' * B k = B k * A' := by
        rw [← hpow k]; exact (Commute.self_pow (B k) (c_seq k)).symm
      obtain ⟨μ_k, hμ_k⟩ := simple_real_eig_unique hmlam hu_lam.2 hAu_lam (B k *ᵥ u_lam)
        (by rw [Matrix.mulVec_mulVec, hcommB, ← Matrix.mulVec_mulVec, hAu_lam, Matrix.mulVec_smul])
      have hpow_u : A' *ᵥ u_lam = (μ_k ^ (c_seq k)) • u_lam := by
        rw [← hpow k]; induction (c_seq k) with
        | zero => simp
        | succ m ihm =>
          rw [pow_succ', ← Matrix.mulVec_mulVec, ihm, Matrix.mulVec_smul, hμ_k, smul_smul,
            ← pow_succ]
      rw [hAu_lam] at hpow_u
      obtain ⟨p, hp⟩ := Function.ne_iff.mp hu_lam.2
      have hp_eq := congrFun hpow_u p; simp only [Pi.smul_apply, smul_eq_mul] at hp_eq
      exact ⟨μ_k, hμ_k, (mul_left_inj' hp).mp hp_eq.symm⟩
    choose μ hμ_vec hμ_pow using hB_eig
    obtain ⟨q₀, hq₀⟩ := Function.ne_iff.mp hu_lam.2
    have hμ_formula : ∀ k : ℕ, μ k = (B k *ᵥ u_lam) q₀ / u_lam q₀ := fun k ↦ by
      have hp := congrFun (hμ_vec k) q₀; simp only [Pi.smul_apply, smul_eq_mul] at hp
      rw [hp, mul_div_cancel_right₀ _ hq₀]
    let μ_L : ℝ := (L' *ᵥ u_lam) q₀ / u_lam q₀
    have hμ_lim : Tendsto μ atTop (𝓝 μ_L) := by
      rw [show μ = fun k ↦ (B k *ᵥ u_lam) q₀ / u_lam q₀ from funext hμ_formula]
      have hcont : Continuous (fun M : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ ↦
          (M *ᵥ u_lam) q₀ / u_lam q₀) := by fun_prop
      exact (hcont.tendsto L').comp hlim
    have hL_eig : L' *ᵥ u_lam = μ_L • u_lam := by
      obtain ⟨s_L, hs_L⟩ := simple_real_eig_unique hmlam hu_lam.2 hAu_lam (L' *ᵥ u_lam)
        (by rw [Matrix.mulVec_mulVec, hcomm.eq, ← Matrix.mulVec_mulVec, hAu_lam,
          Matrix.mulVec_smul])
      have hp := congrFun hs_L q₀; simp only [Pi.smul_apply, smul_eq_mul] at hp
      rwa [show s_L = μ_L by dsimp [μ_L]; rw [hp, mul_div_cancel_right₀ _ hq₀]] at hs_L
    have hμ_L_abs : |μ_L| = 1 := by
      have habs_eq : ∀ k : ℕ, |μ k| = |lam| ^ ((c_seq k : ℝ)⁻¹) := fun k ↦ by
        have hck_pos : (0 : ℝ) < (c_seq k : ℝ) := Nat.cast_pos.mpr (by have := hc1 k; omega)
        calc |μ k| = (|μ k| ^ (c_seq k)) ^ ((c_seq k : ℝ)⁻¹) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _),
                mul_inv_cancel₀ hck_pos.ne', Real.rpow_one]
          _ = |lam| ^ ((c_seq k : ℝ)⁻¹) := by rw [← abs_pow, hμ_pow k]
      have ht2 : Tendsto (fun k : ℕ ↦ |μ k|) atTop (𝓝 1) := by
        rw [show (fun k : ℕ ↦ |μ k|) = fun k : ℕ ↦ |lam| ^ ((c_seq k : ℝ)⁻¹) from funext habs_eq]
        simpa [Function.comp_def, Real.rpow_zero] using
          ((Real.continuousAt_const_rpow (abs_ne_zero.mpr hlam0)).tendsto).comp
            (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hctend.tendsto_atTop))
      exact tendsto_nhds_unique ((continuous_abs.tendsto μ_L).comp hμ_lim) ht2
    have hμ_L_ne1 : μ_L ≠ 1 := fun h1 ↦ by
      have hconst : ∀ p q, u_lam p = u_lam q :=
        irreducible_right_one_eig_const hL' hL'_irr (by rw [hL_eig, h1, one_smul])
      have hu_eq1 : u_lam = u_lam q₀ • (1 : Fin n₁ ⊕ Fin n₂ → ℝ) :=
        funext fun p ↦ by simp [hconst p q₀]
      have hAu1 : A' *ᵥ u_lam = (1 : ℝ) • u_lam := by
        rw [hu_eq1, Matrix.mulVec_smul, one_vecMul_of_mem_rowStochastic hA', one_smul]
      rw [hAu_lam] at hAu1
      have hq_eq := congrFun hAu1 q₀; simp only [Pi.smul_apply, smul_eq_mul] at hq_eq
      exact hlam1 ((mul_left_inj' hq₀).mp hq_eq)
    have hμ_L_neg1 : μ_L = -1 := by
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hμ_L_abs with h1 | hm1
      · exact absurd h1 hμ_L_ne1
      · exact hm1
    have hu_in_neg : u_lam = u_lam p₀ • uNeg :=
      hright_neg1 u_lam (by rw [hL_eig, hμ_L_neg1])
    have hAu_neg : A' *ᵥ u_lam = c • u_lam := by
      calc A' *ᵥ u_lam = A' *ᵥ (u_lam p₀ • uNeg) := congrArg (A' *ᵥ ·) hu_in_neg
        _ = u_lam p₀ • (A' *ᵥ uNeg) := Matrix.mulVec_smul A' _ _
        _ = u_lam p₀ • (c • uNeg) := by rw [hc_eq]
        _ = c • (u_lam p₀ • uNeg) := smul_comm _ _ _
        _ = c • u_lam := by rw [← hu_in_neg]
    rw [hAu_lam] at hAu_neg
    have hq_eq := congrFun hAu_neg q₀; simp only [Pi.smul_apply, smul_eq_mul] at hq_eq
    exact ((mul_left_inj' hq₀).mp hq_eq).symm
  refine ⟨w, v, hw_pos, hv_pos, hw_sum, hv_sum, ext fun p q ↦ ?_⟩
  rw [rankTwo_entry_of_invariant_dual_basis hA'_rank hli
    (u₁ := uPos) (u₂ := uNeg) (φ₁ := (1 / 2 : ℝ) • piPos) (φ₂ := (1 / 2 : ℝ) • piNeg)
    (a₁₁ := 1) (a₁₂ := 0) (a₂₁ := 0) (a₂₂ := lam)
    (by simp [hlam0]) (by simp [hAuPos]) (by simp [hc_eq, hc_eq_lam])
    (by simp [Matrix.smul_vecMul, hpiPosA])
    (by rw [Matrix.smul_vecMul, hc'_eq, hc_eq_c', hc_eq_lam, smul_comm]; simp)
    (by simp [smul_dotProduct, hdot_pp]) (by simp [smul_dotProduct, hdot_pm])
    (by simp [smul_dotProduct, hdot_mp]) (by simp [smul_dotProduct, hdot_mm]) p q]
  rcases p with i | i <;> rcases q with j | j
  · have hd1 : ((1 / 2 : ℝ) • piPos) ⬝ᵥ Pi.single (Sum.inl j) 1 = (1 / 2) * w j := by
      simp [piPos, dotProduct, Pi.single_apply]
    have hd2 : ((1 / 2 : ℝ) • piNeg) ⬝ᵥ Pi.single (Sum.inl j) 1 = (1 / 2) * w j := by
      simp [piNeg, dotProduct, Pi.single_apply]
    rw [hd1, hd2]; simp [uPos, uNeg]; ring
  · have hd1 : ((1 / 2 : ℝ) • piPos) ⬝ᵥ Pi.single (Sum.inr j) 1 = (1 / 2) * v j := by
      simp [piPos, dotProduct, Pi.single_apply]
    have hd2 : ((1 / 2 : ℝ) • piNeg) ⬝ᵥ Pi.single (Sum.inr j) 1 = (1 / 2) * (-v j) := by
      simp [piNeg, dotProduct, Pi.single_apply]
    rw [hd1, hd2]; simp [uPos, uNeg]; ring
  · have hd1 : ((1 / 2 : ℝ) • piPos) ⬝ᵥ Pi.single (Sum.inl j) 1 = (1 / 2) * w j := by
      simp [piPos, dotProduct, Pi.single_apply]
    have hd2 : ((1 / 2 : ℝ) • piNeg) ⬝ᵥ Pi.single (Sum.inl j) 1 = (1 / 2) * w j := by
      simp [piNeg, dotProduct, Pi.single_apply]
    rw [hd1, hd2]; simp [uPos, uNeg]; ring
  · have hd1 : ((1 / 2 : ℝ) • piPos) ⬝ᵥ Pi.single (Sum.inr j) 1 = (1 / 2) * v j := by
      simp [piPos, dotProduct, Pi.single_apply]
    have hd2 : ((1 / 2 : ℝ) • piNeg) ⬝ᵥ Pi.single (Sum.inr j) 1 = (1 / 2) * (-v j) := by
      simp [piNeg, dotProduct, Pi.single_apply]
    rw [hd1, hd2]; simp [uPos, uNeg]; ring

/-- Reconstruction of `A = rankTwoBlockMatrix α lam w v` (`0 < α`) when `A` commutes with a
two-block direct-sum limit `L' = fromBlocks L₁₁ 0 0 L₂₂` of irreducible stochastic matrices. -/
private lemma reconstruct_rankTwo_of_commute_blockDiag {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    {A' : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ}
    {L₁₁ : Matrix (Fin n₁) (Fin n₁) ℝ} {L₂₂ : Matrix (Fin n₂) (Fin n₂) ℝ}
    (hA' : A' ∈ rowStochastic ℝ (Fin n₁ ⊕ Fin n₂)) (hA'_irr : A'.IsIrreducible)
    (hA'_rank : A'.rank = 2) {lam : ℝ} (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1)
    (hA'_cp : A'.charpoly = (X - 1) * (X - C lam) * X ^ (n₁ + n₂ - 2))
    (hmlam : algMult (lam : ℂ) (A'.map Complex.ofReal) = 1)
    (hL₁₁ : L₁₁ ∈ rowStochastic ℝ (Fin n₁)) (hL₁₁_irr : L₁₁.IsIrreducible)
    (hL₂₂ : L₂₂ ∈ rowStochastic ℝ (Fin n₂)) (hL₂₂_irr : L₂₂.IsIrreducible)
    (hL'_lim : Matrix.fromBlocks L₁₁ 0 0 L₂₂ ∈ stochasticRootLimits A')
    (hL'_spec : nonzeroSpectrum ((Matrix.fromBlocks L₁₁ 0 0 L₂₂).map Complex.ofReal) = {1}) :
    ∃ (w : Fin n₁ → ℝ) (v : Fin n₂ → ℝ) (α : ℝ),
      (∀ i, 0 < w i) ∧ (∀ j, 0 < v j) ∧ (∑ i, w i = 1) ∧ (∑ j, v j = 1) ∧ 0 < α ∧
      A' = rankTwoBlockMatrix α lam w v := by
  let L' := Matrix.fromBlocks L₁₁ (0 : Matrix (Fin n₁) (Fin n₂) ℝ) 0 L₂₂
  have hcomm : Commute A' L' := commute_of_mem_stochasticRootLimits' hL'_lim
  have _ : Nonempty (Fin n₁) := ⟨⟨0, hn₁⟩⟩; have _ : Nonempty (Fin n₂) := ⟨⟨0, hn₂⟩⟩
  obtain ⟨w, hw, hw_uniq⟩ := existsUnique_isStationaryDist_of_isIrreducible hL₁₁ hL₁₁_irr
  obtain ⟨v, hv, hv_uniq⟩ := existsUnique_isStationaryDist_of_isIrreducible hL₂₂ hL₂₂_irr
  let e₁ : Fin n₁ ⊕ Fin n₂ → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
  let e₂ : Fin n₁ ⊕ Fin n₂ → ℝ := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  let φ₁ : Fin n₁ ⊕ Fin n₂ → ℝ := Sum.elim w (fun _ ↦ 0)
  let φ₂ : Fin n₁ ⊕ Fin n₂ → ℝ := Sum.elim (fun _ ↦ 0) v
  have hLe₁ : L' *ᵥ e₁ = e₁ := by
    ext p; rcases p with i | i
    · simpa [L', e₁, mulVec, dotProduct, Fintype.sum_sum_type]
        using sum_row_of_mem_rowStochastic hL₁₁ i
    · simp [L', e₁, mulVec, dotProduct, Fintype.sum_sum_type]
  have hLe₂ : L' *ᵥ e₂ = e₂ := by
    ext p; rcases p with i | i
    · simp [L', e₂, mulVec, dotProduct, Fintype.sum_sum_type]
    · simpa [L', e₂, mulVec, dotProduct, Fintype.sum_sum_type]
        using sum_row_of_mem_rowStochastic hL₂₂ i
  have hφ₁L : φ₁ ᵥ* L' = φ₁ := by
    ext p; rcases p with j | j
    · simpa [L', φ₁, vecMul, dotProduct, Fintype.sum_sum_type] using congrFun hw.2.2 j
    · simp [L', φ₁, vecMul, dotProduct, Fintype.sum_sum_type]
  have hφ₂L : φ₂ ᵥ* L' = φ₂ := by
    ext p; rcases p with j | j
    · simp [L', φ₂, vecMul, dotProduct, Fintype.sum_sum_type]
    · simpa [L', φ₂, vecMul, dotProduct, Fintype.sum_sum_type] using congrFun hv.2.2 j
  have hright_one : ∀ x : Fin n₁ ⊕ Fin n₂ → ℝ, L' *ᵥ x = x →
      x = x (Sum.inl ⟨0, hn₁⟩) • e₁ + x (Sum.inr ⟨0, hn₂⟩) • e₂ := by
    intro x hx
    have hx₁ : L₁₁ *ᵥ (fun i ↦ x (Sum.inl i)) = fun i ↦ x (Sum.inl i) := by
      ext i; simpa [L', mulVec, dotProduct, Fintype.sum_sum_type] using congrFun hx (Sum.inl i)
    have hx₂ : L₂₂ *ᵥ (fun j ↦ x (Sum.inr j)) = fun j ↦ x (Sum.inr j) := by
      ext j; simpa [L', mulVec, dotProduct, Fintype.sum_sum_type] using congrFun hx (Sum.inr j)
    funext p; rcases p with i | j
    · simpa [e₁, e₂] using irreducible_right_one_eig_const hL₁₁ hL₁₁_irr hx₁ i ⟨0, hn₁⟩
    · simpa [e₁, e₂] using irreducible_right_one_eig_const hL₂₂ hL₂₂_irr hx₂ j ⟨0, hn₂⟩
  have hleft_one : ∀ y : Fin n₁ ⊕ Fin n₂ → ℝ, y ᵥ* L' = y → ∃ b₁ b₂ : ℝ, y = b₁ • φ₁ + b₂ • φ₂ := by
    intro y hy
    obtain ⟨b₁, hb₁⟩ := irreducible_left_one_eig_smul_stationary hw hw_uniq
      (funext fun j ↦ by
        simpa [L', vecMul, dotProduct, Fintype.sum_sum_type] using congrFun hy (Sum.inl j))
    obtain ⟨b₂, hb₂⟩ := irreducible_left_one_eig_smul_stationary hv hv_uniq
      (funext fun j ↦ by
        simpa [L', vecMul, dotProduct, Fintype.sum_sum_type] using congrFun hy (Sum.inr j))
    refine ⟨b₁, b₂, funext fun p ↦ ?_⟩; rcases p with i | j
    · simpa [φ₁, φ₂] using congrFun hb₁ i
    · simpa [φ₁, φ₂] using congrFun hb₂ j
  let a₁₁ : ℝ := (A' *ᵥ e₁) (Sum.inl ⟨0, hn₁⟩); let a₂₁ : ℝ := (A' *ᵥ e₁) (Sum.inr ⟨0, hn₂⟩)
  let a₁₂ : ℝ := (A' *ᵥ e₂) (Sum.inl ⟨0, hn₁⟩); let a₂₂ : ℝ := (A' *ᵥ e₂) (Sum.inr ⟨0, hn₂⟩)
  have hAe₁ : A' *ᵥ e₁ = a₁₁ • e₁ + a₂₁ • e₂ :=
    hright_one _ (by rw [Matrix.mulVec_mulVec, ← hcomm.eq, ← Matrix.mulVec_mulVec, hLe₁])
  have hAe₂ : A' *ᵥ e₂ = a₁₂ • e₁ + a₂₂ • e₂ :=
    hright_one _ (by rw [Matrix.mulVec_mulVec, ← hcomm.eq, ← Matrix.mulVec_mulVec, hLe₂])
  obtain ⟨c₁₁, c₁₂, hφ₁A⟩ :=
    hleft_one (φ₁ ᵥ* A') (by rw [Matrix.vecMul_vecMul, hcomm.eq, ← Matrix.vecMul_vecMul, hφ₁L])
  obtain ⟨c₂₁, c₂₂, hφ₂A⟩ :=
    hleft_one (φ₂ ᵥ* A') (by rw [Matrix.vecMul_vecMul, hcomm.eq, ← Matrix.vecMul_vecMul, hφ₂L])
  have he₁_add_e₂ : e₁ + e₂ = 1 := funext fun
    | Sum.inl _ => by simp [e₁, e₂]
    | Sum.inr _ => by simp [e₁, e₂]
  have hrow_sum1 : a₁₁ + a₁₂ = 1 := by
    have h1 : A' *ᵥ (e₁ + e₂) = 1 := by rw [he₁_add_e₂]; exact one_vecMul_of_mem_rowStochastic hA'
    rw [Matrix.mulVec_add, hAe₁, hAe₂] at h1; simpa [e₁, e₂] using congrFun h1 (Sum.inl ⟨0, hn₁⟩)
  have hrow_sum2 : a₂₁ + a₂₂ = 1 := by
    have h1 : A' *ᵥ (e₁ + e₂) = 1 := by rw [he₁_add_e₂]; exact one_vecMul_of_mem_rowStochastic hA'
    rw [Matrix.mulVec_add, hAe₁, hAe₂] at h1; simpa [e₁, e₂] using congrFun h1 (Sum.inr ⟨0, hn₂⟩)
  have ha₁₂_pos : 0 < a₁₂ := by
    have ha₁₂_nn : 0 ≤ a₁₂ := by
      dsimp only [a₁₂, mulVec, dotProduct]
      exact Finset.sum_nonneg fun x _ ↦
        mul_nonneg (nonneg_of_mem_rowStochastic hA') (by rcases x with _ | _ <;> simp [e₂])
    refine lt_of_le_of_ne ha₁₂_nn (fun h0 ↦ ?_)
    have hzero_block : ∀ (i : Fin n₁) (j : Fin n₂), A' (Sum.inl i) (Sum.inr j) = 0 := fun i j ↦ by
      have hi : (A' *ᵥ e₂) (Sum.inl i) = 0 := by rw [hAe₂, ← h0]; simp [e₁, e₂]
      simp only [e₂, mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        mul_zero, Finset.sum_const_zero, zero_add, mul_one] at hi
      exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ nonneg_of_mem_rowStochastic hA').mp hi j
        (Finset.mem_univ j)
    obtain ⟨m, _, hm_pos⟩ := hA'_irr.hasAccess (Sum.inl ⟨0, hn₁⟩) (Sum.inr ⟨0, hn₂⟩)
    have hpow_block : ∀ (k : ℕ) (i : Fin n₁) (j : Fin n₂), (A' ^ k) (Sum.inl i) (Sum.inr j) = 0 :=
      fun k ↦ by
        induction k with
        | zero => intro i j; simp
        | succ k ih =>
          intro i j; rw [pow_succ, Matrix.mul_apply, Fintype.sum_sum_type]
          rw [Finset.sum_eq_zero (fun x _ ↦ by rw [hzero_block x j, mul_zero]),
            Finset.sum_eq_zero (fun x _ ↦ by rw [ih i x, zero_mul]), add_zero]
    rw [hpow_block m ⟨0, hn₁⟩ ⟨0, hn₂⟩] at hm_pos; exact lt_irrefl 0 hm_pos
  have ha₂₁_pos : 0 < a₂₁ := by
    have ha₂₁_nn : 0 ≤ a₂₁ := by
      dsimp only [a₂₁, mulVec, dotProduct]
      exact Finset.sum_nonneg fun x _ ↦
        mul_nonneg (nonneg_of_mem_rowStochastic hA') (by rcases x with _ | _ <;> simp [e₁])
    refine lt_of_le_of_ne ha₂₁_nn (fun h0 ↦ ?_)
    have hzero_block : ∀ (i : Fin n₂) (j : Fin n₁), A' (Sum.inr i) (Sum.inl j) = 0 := fun i j ↦ by
      have hi : (A' *ᵥ e₁) (Sum.inr i) = 0 := by rw [hAe₁, ← h0]; simp [e₁, e₂]
      simp only [e₁, mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        mul_zero, Finset.sum_const_zero, add_zero, mul_one] at hi
      exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ nonneg_of_mem_rowStochastic hA').mp hi j
        (Finset.mem_univ j)
    obtain ⟨m, _, hm_pos⟩ := hA'_irr.hasAccess (Sum.inr ⟨0, hn₂⟩) (Sum.inl ⟨0, hn₁⟩)
    have hpow_block : ∀ (k : ℕ) (i : Fin n₂) (j : Fin n₁), (A' ^ k) (Sum.inr i) (Sum.inl j) = 0 :=
      fun k ↦ by
        induction k with
        | zero => intro i j; simp
        | succ k ih =>
          intro i j; rw [pow_succ, Matrix.mul_apply, Fintype.sum_sum_type]
          rw [Finset.sum_eq_zero (fun x _ ↦ by rw [ih i x, zero_mul]),
            Finset.sum_eq_zero (fun x _ ↦ by rw [hzero_block x j, mul_zero]), add_zero]
    rw [hpow_block m ⟨0, hn₂⟩ ⟨0, hn₁⟩] at hm_pos; exact lt_irrefl 0 hm_pos
  have hφ₁e₁ : φ₁ ⬝ᵥ e₁ = 1 := by simp [φ₁, e₁, dotProduct, Fintype.sum_sum_type, hw.2.1]
  have hφ₁e₂ : φ₁ ⬝ᵥ e₂ = 0 := by simp [φ₁, e₂, dotProduct, Fintype.sum_sum_type]
  have hφ₂e₁ : φ₂ ⬝ᵥ e₁ = 0 := by simp [φ₂, e₁, dotProduct, Fintype.sum_sum_type]
  have hφ₂e₂ : φ₂ ⬝ᵥ e₂ = 1 := by simp [φ₂, e₂, dotProduct, Fintype.sum_sum_type, hv.2.1]
  have hc₁₁_eq : c₁₁ = a₁₁ := by
    have h := congrArg (fun u ↦ u ⬝ᵥ e₁) hφ₁A
    rw [← Matrix.dotProduct_mulVec, hAe₁] at h; simpa [hφ₁e₁, hφ₁e₂, hφ₂e₁] using h.symm
  have hc₁₂_eq : c₁₂ = a₁₂ := by
    have h := congrArg (fun u ↦ u ⬝ᵥ e₂) hφ₁A
    rw [← Matrix.dotProduct_mulVec, hAe₂] at h; simpa [hφ₁e₁, hφ₁e₂, hφ₂e₂] using h.symm
  have hc₂₁_eq : c₂₁ = a₂₁ := by
    have h := congrArg (fun u ↦ u ⬝ᵥ e₁) hφ₂A
    rw [← Matrix.dotProduct_mulVec, hAe₁] at h; simpa [hφ₂e₁, hφ₂e₂, hφ₁e₁] using h.symm
  have hc₂₂_eq : c₂₂ = a₂₂ := by
    have h := congrArg (fun u ↦ u ⬝ᵥ e₂) hφ₂A
    rw [← Matrix.dotProduct_mulVec, hAe₂] at h; simpa [hφ₂e₁, hφ₂e₂, hφ₁e₂] using h.symm
  have hsum_a : a₁₂ + a₂₁ = 1 - lam := by
    have hroot_lam : A'.charpoly.IsRoot lam := by rw [hA'_cp]; simp [Polynomial.IsRoot.def]
    rw [← Matrix.charpoly_mulVecLin, ← Module.End.hasEigenvalue_iff_isRoot_charpoly] at hroot_lam
    obtain ⟨u_lam, hu_lam⟩ := hroot_lam.exists_hasEigenvector
    have hAu_lam : A' *ᵥ u_lam = lam • u_lam := hu_lam.apply_eq_smul
    obtain ⟨c, B, hctend, hc1, _, hpow, hlim⟩ := mem_stochasticRootLimits.mp hL'_lim
    have hB_eig : ∀ k : ℕ, ∃ μ_k : ℝ, B k *ᵥ u_lam = μ_k • u_lam ∧ μ_k ^ (c k) = lam := fun k ↦ by
      have hcommB : A' * B k = B k * A' := by
        rw [← hpow k]; exact (Commute.self_pow (B k) (c k)).symm
      obtain ⟨μ_k, hμ_k⟩ := simple_real_eig_unique hmlam hu_lam.2 hAu_lam (B k *ᵥ u_lam)
        (by rw [Matrix.mulVec_mulVec, hcommB, ← Matrix.mulVec_mulVec, hAu_lam, Matrix.mulVec_smul])
      have hpow_u : A' *ᵥ u_lam = (μ_k ^ (c k)) • u_lam := by
        rw [← hpow k]; induction (c k) with
        | zero => simp
        | succ m ihm =>
          rw [pow_succ', ← Matrix.mulVec_mulVec, ihm, Matrix.mulVec_smul, hμ_k, smul_smul,
            ← pow_succ]
      rw [hAu_lam] at hpow_u
      obtain ⟨p, hp⟩ := Function.ne_iff.mp hu_lam.2
      have hp_eq := congrFun hpow_u p; simp only [Pi.smul_apply, smul_eq_mul] at hp_eq
      exact ⟨μ_k, hμ_k, (mul_left_inj' hp).mp hp_eq.symm⟩
    choose μ hμ_vec hμ_pow using hB_eig
    obtain ⟨p₀, hp₀⟩ := Function.ne_iff.mp hu_lam.2
    have hμ_formula : ∀ k : ℕ, μ k = (B k *ᵥ u_lam) p₀ / u_lam p₀ := fun k ↦ by
      have hp := congrFun (hμ_vec k) p₀; simp only [Pi.smul_apply, smul_eq_mul] at hp
      rw [hp, mul_div_cancel_right₀ _ hp₀]
    let μ_L : ℝ := (L' *ᵥ u_lam) p₀ / u_lam p₀
    have hμ_lim : Tendsto μ atTop (𝓝 μ_L) := by
      rw [show μ = fun k ↦ (B k *ᵥ u_lam) p₀ / u_lam p₀ from funext hμ_formula]
      have hcont : Continuous (fun M : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ ↦
          (M *ᵥ u_lam) p₀ / u_lam p₀) := by fun_prop
      exact (hcont.tendsto L').comp hlim
    have hL_eig : L' *ᵥ u_lam = μ_L • u_lam := by
      obtain ⟨s_L, hs_L⟩ := simple_real_eig_unique hmlam hu_lam.2 hAu_lam (L' *ᵥ u_lam)
        (by rw [Matrix.mulVec_mulVec, hcomm.eq, ← Matrix.mulVec_mulVec, hAu_lam,
          Matrix.mulVec_smul])
      have hp := congrFun hs_L p₀; simp only [Pi.smul_apply, smul_eq_mul] at hp
      rwa [show s_L = μ_L by dsimp [μ_L]; rw [hp, mul_div_cancel_right₀ _ hp₀]] at hs_L
    have hμ_L_abs : |μ_L| = 1 := by
      have habs_eq : ∀ k : ℕ, |μ k| = |lam| ^ ((c k : ℝ)⁻¹) := fun k ↦ by
        have hck_pos : (0 : ℝ) < (c k : ℝ) := Nat.cast_pos.mpr (by have := hc1 k; omega)
        calc |μ k| = (|μ k| ^ (c k)) ^ ((c k : ℝ)⁻¹) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _),
                mul_inv_cancel₀ hck_pos.ne', Real.rpow_one]
          _ = |lam| ^ ((c k : ℝ)⁻¹) := by rw [← abs_pow, hμ_pow k]
      have ht2 : Tendsto (fun k : ℕ ↦ |μ k|) atTop (𝓝 1) := by
        rw [show (fun k : ℕ ↦ |μ k|) = fun k : ℕ ↦ |lam| ^ ((c k : ℝ)⁻¹) from funext habs_eq]
        simpa [Function.comp_def, Real.rpow_zero] using
          ((Real.continuousAt_const_rpow (abs_ne_zero.mpr hlam0)).tendsto).comp
            (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hctend.tendsto_atTop))
      exact tendsto_nhds_unique ((continuous_abs.tendsto μ_L).comp hμ_lim) ht2
    have hμ_L_mem : (μ_L : ℂ) ∈ nonzeroSpectrum (L'.map Complex.ofReal) := by
      rw [mem_nonzeroSpectrum_iff_hasEigenvalue]
      refine ⟨Complex.ofReal_ne_zero.mpr (fun h0 ↦ by simp [h0] at hμ_L_abs),
        Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, fun h0 ↦ hu_lam.2 (funext fun p ↦
          Complex.ofReal_injective (congrFun h0 p))⟩⟩
      rw [Module.End.mem_eigenspace_iff]; ext p
      simpa [L', mulVec, dotProduct] using congrArg Complex.ofReal (congrFun hL_eig p)
    rw [hL'_spec, Finset.mem_singleton, ← Complex.ofReal_one, Complex.ofReal_inj] at hμ_L_mem
    have hu_in_E := hright_one u_lam (by rw [hL_eig, hμ_L_mem, one_smul])
    set g₀ : ℝ := u_lam (Sum.inl ⟨0, hn₁⟩); set g₁ : ℝ := u_lam (Sum.inr ⟨0, hn₂⟩)
    have hAu_E : A' *ᵥ (g₀ • e₁ + g₁ • e₂) = lam • (g₀ • e₁ + g₁ • e₂) := by rw [← hu_in_E, hAu_lam]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hAe₁, hAe₂] at hAu_E
    have h1 := congrFun hAu_E (Sum.inl ⟨0, hn₁⟩); have h2 := congrFun hAu_E (Sum.inr ⟨0, hn₂⟩)
    simp only [Pi.add_apply, Pi.smul_apply, e₁, e₂, Sum.elim_inl, Sum.elim_inr, smul_eq_mul,
      mul_one, mul_zero, add_zero, zero_add] at h1 h2
    have h1' : (lam - 1) * g₀ = a₁₂ * (g₁ - g₀) := by linear_combination -h1 + g₀ * hrow_sum1
    have h2' : (lam - 1) * g₁ = a₂₁ * (g₀ - g₁) := by linear_combination -h2 + g₁ * hrow_sum2
    have ha_g : a₂₁ * g₀ + a₁₂ * g₁ = 0 :=
      (mul_eq_zero.mp (by linear_combination a₂₁ * h1' + a₁₂ * h2')).resolve_left
        (sub_ne_zero.mpr hlam1)
    have hlam_g0 : (lam - (1 - a₁₂ - a₂₁)) * g₀ = 0 := by linear_combination h1' + ha_g
    by_cases hg0 : g₀ = 0
    · exfalso; apply hu_lam.2
      have hg1_0 : g₁ = 0 := (mul_eq_zero.mp (by simpa [hg0] using ha_g)).resolve_left ha₁₂_pos.ne'
      rw [hu_in_E, hg0, hg1_0]; simp
    · have := (mul_eq_zero.mp hlam_g0).resolve_right hg0; linarith
  let α : ℝ := a₂₁ / a₁₂
  have hα_pos : 0 < α := div_pos ha₂₁_pos ha₁₂_pos
  have h1α : 1 + α ≠ 0 := by linarith
  have hdet_2 : a₁₁ * a₂₂ - a₁₂ * a₂₁ = lam := by
    have : a₁₁ = 1 - a₁₂ := by linarith
    have : a₂₂ = 1 - a₂₁ := by linarith
    rw [‹a₁₁ = _›, ‹a₂₂ = _›]; linarith
  have hliE : LinearIndependent ℝ ![e₁, e₂] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have h0 := congrFun hg (Sum.inl ⟨0, hn₁⟩); have h1 := congrFun hg (Sum.inr ⟨0, hn₂⟩)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, e₁, e₂, Sum.elim_inl, Sum.elim_inr, mul_one, mul_zero,
      add_zero, zero_add, Pi.zero_apply] at h0 h1
    intro i; fin_cases i <;> assumption
  have ha₁₂_f : a₁₂ = (1 + α)⁻¹ * (1 - lam) := by
    dsimp [α]; field_simp [ha₁₂_pos.ne', h1α]; linarith
  have ha₂₁_f : a₂₁ = (1 + α)⁻¹ * (α * (1 - lam)) := by
    dsimp [α]; field_simp [ha₁₂_pos.ne', h1α]; linarith
  have ha₁₁_f : a₁₁ = (1 + α)⁻¹ * (α + lam) := by
    rw [show a₁₁ = 1 - a₁₂ by linarith, ha₁₂_f]; field_simp [h1α]; ring
  have ha₂₂_f : a₂₂ = (1 + α)⁻¹ * (1 + α * lam) := by
    rw [show a₂₂ = 1 - a₂₁ by linarith, ha₂₁_f]; field_simp [h1α]; ring
  refine ⟨w, v, α, hw.1, hv.1, hw.2.1, hv.2.1, hα_pos, ext fun p q ↦ ?_⟩
  rw [rankTwo_entry_of_invariant_dual_basis hA'_rank hliE
    (u₁ := e₁) (u₂ := e₂) (φ₁ := φ₁) (φ₂ := φ₂)
    (a₁₁ := a₁₁) (a₁₂ := a₁₂) (a₂₁ := a₂₁) (a₂₂ := a₂₂)
    (by rw [hdet_2]; exact hlam0) hAe₁ hAe₂
    (by rw [hφ₁A, hc₁₁_eq, hc₁₂_eq]) (by rw [hφ₂A, hc₂₁_eq, hc₂₂_eq])
    hφ₁e₁ hφ₁e₂ hφ₂e₁ hφ₂e₂ p q]
  rcases p with i | i <;> rcases q with j | j
  · have hd1 : φ₁ ⬝ᵥ Pi.single (Sum.inl j) 1 = w j := by simp [φ₁, dotProduct, Pi.single_apply]
    have hd2 : φ₂ ⬝ᵥ Pi.single (Sum.inl j) 1 = 0 := by simp [φ₂, dotProduct, Fintype.sum_sum_type]
    rw [hd1, hd2, ha₁₁_f]; simp [e₁, e₂]; ring
  · have hd1 : φ₁ ⬝ᵥ Pi.single (Sum.inr j) 1 = 0 := by simp [φ₁, dotProduct, Fintype.sum_sum_type]
    have hd2 : φ₂ ⬝ᵥ Pi.single (Sum.inr j) 1 = v j := by simp [φ₂, dotProduct, Pi.single_apply]
    rw [hd1, hd2, ha₁₂_f]; simp [e₁, e₂]; ring
  · have hd1 : φ₁ ⬝ᵥ Pi.single (Sum.inl j) 1 = w j := by simp [φ₁, dotProduct, Pi.single_apply]
    have hd2 : φ₂ ⬝ᵥ Pi.single (Sum.inl j) 1 = 0 := by simp [φ₂, dotProduct, Fintype.sum_sum_type]
    rw [hd1, hd2, ha₂₁_f]; simp [e₁, e₂]; ring
  · have hd1 : φ₁ ⬝ᵥ Pi.single (Sum.inr j) 1 = 0 := by simp [φ₁, dotProduct, Fintype.sum_sum_type]
    have hd2 : φ₂ ⬝ᵥ Pi.single (Sum.inr j) 1 = v j := by simp [φ₂, dotProduct, Pi.single_apply]
    rw [hd1, hd2, ha₂₂_f]; simp [e₁, e₂]; ring

/-- Necessity direction of Theorem 7.1: every irreducible row-stochastic
matrix `A` of rank `2` with nonzero eigenvalues `1` and `lam` (`lam ≠ 0`, `lam ≠ 1`) and
`(stochasticRootExponents A).Infinite` is permutation-similar to
`reindexSum h (rankTwoBlockMatrix α lam w v)` with either `0 < lam ∧ 0 < α` or
`lam < 0 ∧ α = 1`. -/
theorem exists_isPermSimilar_rankTwoBlockMatrix_of_infinite {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ rowStochastic ℝ (Fin n)) (hirr : A.IsIrreducible)
    (hrank : A.rank = 2) {lam : ℝ} (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1)
    (hspec : nonzeroSpectrum (A.map Complex.ofReal) = {1, (lam : ℂ)})
    (hinf : (stochasticRootExponents A).Infinite) :
    ∃ (n₁ n₂ : ℕ) (h : n₁ + n₂ = n) (w : Fin n₁ → ℝ) (v : Fin n₂ → ℝ) (α : ℝ),
      1 ≤ n₁ ∧ 1 ≤ n₂ ∧
      (∀ i, 0 < w i) ∧ (∀ j, 0 < v j) ∧
      (∑ i, w i = 1) ∧ (∑ j, v j = 1) ∧
      ((0 < lam ∧ 0 < α) ∨ (lam < 0 ∧ α = 1)) ∧
      IsPermSimilar A (reindexSum h (rankTwoBlockMatrix α lam w v)) := by
  obtain ⟨_, _, hmlam, _⟩ := algMult_rankTwo_spectrum hA hirr hrank hlam0 hlam1 hspec
  have hA_cp := charpoly_rankTwo_eq hA hirr hrank hlam0 hlam1 hspec
  obtain ⟨L, hL⟩ := stochasticRootLimits_nonempty_of_infinite hinf
  have hL_sto : L ∈ rowStochastic ℝ (Fin n) := mem_rowStochastic_of_mem_stochasticRootLimits hL
  have hcomm : Commute A L := commute_of_mem_stochasticRootLimits' hL
  rcases limit_dichotomy_of_rankTwo hA hirr hrank hlam0 hlam1 hspec hL with
    ⟨hL_irr, hL_spec⟩ | ⟨hlam_pos, n₁, n₂, hsum, L₁₁, L₂₂, hn₁, hn₂, hL₁₁, hL₁₁_irr,
      hL₂₂, hL₂₂_irr, hL_perm, hL_blocks_spec⟩
  · have hneg1 : (-1 : ℂ) ∈ nonzeroSpectrum (L.map Complex.ofReal) := by simp [hL_spec]
    obtain ⟨n₁, n₂, hsum, L₁₂, L₂₁, hn₁, hn₂, e, he⟩ :=
      bipartite_form_of_isIrreducible_of_neg_one_eig hL_sto hL_irr hneg1
    let σ : Fin n₁ ⊕ Fin n₂ ≃ Fin n := (sumFinEquiv hsum).trans e.symm
    let A' := A.reindex σ.symm σ.symm
    let L' := Matrix.fromBlocks (0 : Matrix (Fin n₁) (Fin n₁) ℝ) L₁₂ L₂₁ 0
    have hL'_eq : L.reindex σ.symm σ.symm = L' := by
      ext x y; simpa [σ, reindexSum_def, reindex_apply, submatrix_apply, Equiv.symm_trans_apply,
        Equiv.symm_symm] using congrFun (congrFun he (sumFinEquiv hsum x)) (sumFinEquiv hsum y)
    have hcomm' : Commute A' L' := by
      change A' * L' = L' * A'; rw [← hL'_eq]; dsimp only [A']
      have hm1 := (map_mul (Matrix.reindexRingEquiv ℝ σ.symm) A L).symm
      have hm2 := (map_mul (Matrix.reindexRingEquiv ℝ σ.symm) L A).symm
      change (A.reindex σ.symm σ.symm) * (L.reindex σ.symm σ.symm) =
        (A * L).reindex σ.symm σ.symm at hm1
      change (L.reindex σ.symm σ.symm) * (A.reindex σ.symm σ.symm) =
        (L * A).reindex σ.symm σ.symm at hm2
      rw [hm1, hm2, hcomm.eq]
    have hL'_lim : L' ∈ stochasticRootLimits A' := by
      obtain ⟨c, B, hctend, hc1, hBS, hpow, hlim⟩ := mem_stochasticRootLimits.mp hL
      rw [mem_stochasticRootLimits]
      refine ⟨c, fun k ↦ (B k).reindex σ.symm σ.symm, hctend, hc1,
        fun k ↦ reindex_mem_rowStochastic (hBS k), fun k ↦ ?_, ?_⟩
      · have hp := (map_pow (Matrix.reindexRingEquiv ℝ σ.symm) (B k) (c k)).symm
        change ((B k).reindex σ.symm σ.symm) ^ (c k) =
          ((B k) ^ (c k)).reindex σ.symm σ.symm at hp
        rw [hp, hpow k]
      · rw [← hL'_eq]
        have hcont : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.reindex σ.symm σ.symm) :=
          continuous_pi fun x ↦ continuous_pi fun y ↦ continuous_apply_apply (σ x) (σ y)
        exact (hcont.tendsto L).comp hlim
    have hmlam' : algMult (lam : ℂ) (A'.map Complex.ofReal) = 1 := by
      rw [algMult_def, charpoly_map_ofReal, charpoly_reindex σ.symm A,
        ← charpoly_map_ofReal, ← algMult_def, hmlam]
    obtain ⟨w, v, hw_pos, hv_pos, hw_sum, hv_sum, hA'_eq⟩ :=
      reconstruct_rankTwo_of_commute_bipartite hn₁ hn₂
        (reindex_mem_rowStochastic hA)
        (by rw [rank_reindex]; exact hrank) hlam0 hlam1
        (by rw [charpoly_reindex, hsum]; exact hA_cp) hmlam'
        (by change L' ∈ _; rw [← hL'_eq]; exact reindex_mem_rowStochastic hL_sto)
        (by change L'.IsIrreducible; rw [← hL'_eq]
            exact (isIrreducible_reindex_iff σ.symm L).mpr hL_irr) hL'_lim hcomm'
    refine ⟨n₁, n₂, hsum, w, v, 1, hn₁, hn₂, hw_pos, hv_pos, hw_sum, hv_sum, ?_,
      isPermSimilar_reindexSum_of_reindex_symm hsum σ hA'_eq⟩
    rcases lt_or_gt_of_ne hlam0 with hlt | hgt
    · exact Or.inr ⟨hlt, rfl⟩
    · exact Or.inl ⟨hgt, zero_lt_one⟩
  · obtain ⟨e, he⟩ := hL_perm
    let σ : Fin n₁ ⊕ Fin n₂ ≃ Fin n := (sumFinEquiv hsum).trans e.symm
    let A' := A.reindex σ.symm σ.symm
    let L' := Matrix.fromBlocks L₁₁ (0 : Matrix (Fin n₁) (Fin n₂) ℝ) 0 L₂₂
    have hL'_eq : L.reindex σ.symm σ.symm = L' := by
      ext x y; simpa [σ, reindexSum_def, reindex_apply, submatrix_apply, Equiv.symm_trans_apply,
        Equiv.symm_symm] using congrFun (congrFun he (sumFinEquiv hsum x)) (sumFinEquiv hsum y)
    have hL'_lim : L' ∈ stochasticRootLimits A' := by
      obtain ⟨c, B, hctend, hc1, hBS, hpow, hlim⟩ := mem_stochasticRootLimits.mp hL
      rw [mem_stochasticRootLimits]
      refine ⟨c, fun k ↦ (B k).reindex σ.symm σ.symm, hctend, hc1,
        fun k ↦ reindex_mem_rowStochastic (hBS k), fun k ↦ ?_, ?_⟩
      · have hp := (map_pow (Matrix.reindexRingEquiv ℝ σ.symm) (B k) (c k)).symm
        change ((B k).reindex σ.symm σ.symm) ^ (c k) =
          ((B k) ^ (c k)).reindex σ.symm σ.symm at hp
        rw [hp, hpow k]
      · rw [← hL'_eq]
        have hcont : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.reindex σ.symm σ.symm) :=
          continuous_pi fun x ↦ continuous_pi fun y ↦ continuous_apply_apply (σ x) (σ y)
        exact (hcont.tendsto L).comp hlim
    have hmlam' : algMult (lam : ℂ) (A'.map Complex.ofReal) = 1 := by
      rw [algMult_def, charpoly_map_ofReal, charpoly_reindex σ.symm A,
        ← charpoly_map_ofReal, ← algMult_def, hmlam]
    obtain ⟨w, v, α, hw_pos, hv_pos, hw_sum, hv_sum, hα_pos, hA'_eq⟩ :=
      reconstruct_rankTwo_of_commute_blockDiag hn₁ hn₂
        (reindex_mem_rowStochastic hA) ((isIrreducible_reindex_iff σ.symm A).mpr hirr)
        (by rw [rank_reindex]; exact hrank) hlam0 hlam1
        (by rw [charpoly_reindex, hsum]; exact hA_cp) hmlam'
        hL₁₁ hL₁₁_irr hL₂₂ hL₂₂_irr hL'_lim hL_blocks_spec
    exact ⟨n₁, n₂, hsum, w, v, α, hn₁, hn₂, hw_pos, hv_pos, hw_sum, hv_sum,
      Or.inl ⟨hlam_pos, hα_pos⟩, isPermSimilar_reindexSum_of_reindex_symm hsum σ hA'_eq⟩

/-- **Theorem 7.1** (`\label{thm:rank2}` of `arXiv:2409.11125`):
Let `A` be an `n × n` irreducible row-stochastic matrix of rank `2` with nonzero complex
eigenvalues `1` and `lam` (`lam : ℝ`, `lam ≠ 0`, `lam ≠ 1`). Then:
1. `(stochasticRootExponents A).Infinite` if and only if there exist `n₁ n₂ : ℕ` with
   `1 ≤ n₁`, `1 ≤ n₂`, `n₁ + n₂ = n`, strictly positive normalized vectors
   `w : Fin n₁ → ℝ`, `v : Fin n₂ → ℝ` (`∑ i, w i = 1`, `∑ j, v j = 1`), and `α : ℝ` such that
   `((0 < lam ∧ 0 < α) ∨ (lam < 0 ∧ α = 1))` and
   `IsPermSimilar A (reindexSum h (rankTwoBlockMatrix α lam w v))`.
2. Furthermore, if `IsPermSimilar A (reindexSum h (rankTwoBlockMatrix α lam w v))` for such
   `n₁, n₂, w, v, α`, then `stochasticRootExponents A = posNat` when `0 < lam` and `0 < α`, and
   `stochasticRootExponents A = arithProgNat 2 1` when `lam < 0` and `α = 1`. -/
theorem thm_rank2 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ rowStochastic ℝ (Fin n)) (hirr : A.IsIrreducible)
    (hrank : A.rank = 2) {lam : ℝ} (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1)
    (hspec : nonzeroSpectrum (A.map Complex.ofReal) = {1, (lam : ℂ)}) :
    ((stochasticRootExponents A).Infinite ↔
      ∃ (n₁ n₂ : ℕ) (h : n₁ + n₂ = n) (w : Fin n₁ → ℝ) (v : Fin n₂ → ℝ) (α : ℝ),
        1 ≤ n₁ ∧ 1 ≤ n₂ ∧
        (∀ i, 0 < w i) ∧ (∀ j, 0 < v j) ∧
        (∑ i, w i = 1) ∧ (∑ j, v j = 1) ∧
        ((0 < lam ∧ 0 < α) ∨ (lam < 0 ∧ α = 1)) ∧
        IsPermSimilar A (reindexSum h (rankTwoBlockMatrix α lam w v))) ∧
    (∀ (n₁ n₂ : ℕ) (h : n₁ + n₂ = n) (w : Fin n₁ → ℝ) (v : Fin n₂ → ℝ) (α : ℝ),
      1 ≤ n₁ → 1 ≤ n₂ → (∀ i, 0 < w i) → (∀ j, 0 < v j) →
      (∑ i, w i = 1) → (∑ j, v j = 1) →
      IsPermSimilar A (reindexSum h (rankTwoBlockMatrix α lam w v)) →
      ((0 < lam → 0 < α → stochasticRootExponents A = posNat) ∧
       (lam < 0 → α = 1 → stochasticRootExponents A = arithProgNat 2 1))) := by
  have habs_le : |lam| ≤ 1 := by
    refine abs_le_one_of_isRoot_charpoly_of_mem_rowStochastic hA ?_
    rw [charpoly_rankTwo_eq hA hirr hrank hlam0 hlam1 hspec]; simp [Polynomial.IsRoot.def]
  have hlam_lo : -1 ≤ lam := (abs_le.mp habs_le).1
  have hlam_le1 : lam ≤ 1 := (abs_le.mp habs_le).2
  have hpart2 : ∀ (n₁ n₂ : ℕ) (h : n₁ + n₂ = n) (w : Fin n₁ → ℝ) (v : Fin n₂ → ℝ) (α : ℝ),
      1 ≤ n₁ → 1 ≤ n₂ → (∀ i, 0 < w i) → (∀ j, 0 < v j) →
      (∑ i, w i = 1) → (∑ j, v j = 1) →
      IsPermSimilar A (reindexSum h (rankTwoBlockMatrix α lam w v)) →
      ((0 < lam → 0 < α → stochasticRootExponents A = posNat) ∧
       (lam < 0 → α = 1 → stochasticRootExponents A = arithProgNat 2 1)) :=
    fun n₁ n₂ h w v α hn₁ hn₂ hw_pos hv_pos hw_sum hv_sum hsim ↦
      ⟨fun hlam_pos hα_pos ↦
          stochasticRootExponents_eq_posNat_of_isPermSimilar_rankTwo hn₁ hn₂ h hα_pos hlam_pos
            hlam_le1 hw_pos hv_pos hw_sum hv_sum hsim,
        fun hlam_neg hα1 ↦
          stochasticRootExponents_eq_odd_of_isPermSimilar_rankTwo hn₁ hn₂ h hlam_lo hlam_neg
            hw_pos hv_pos hw_sum hv_sum (hα1 ▸ hsim)⟩
  refine ⟨⟨exists_isPermSimilar_rankTwoBlockMatrix_of_infinite hA hirr hrank hlam0 hlam1 hspec,
      fun ⟨n₁, n₂, h, w, v, α, hn₁, hn₂, hw_pos, hv_pos, hw_sum, hv_sum, hcase, hsim⟩ ↦ ?_⟩, hpart2⟩
  rcases hcase with ⟨hlam_pos, hα_pos⟩ | ⟨hlam_neg, hα1⟩
  · rw [(hpart2 n₁ n₂ h w v α hn₁ hn₂ hw_pos hv_pos hw_sum hv_sum hsim).1 hlam_pos hα_pos]
    exact infinite_posNat
  · rw [(hpart2 n₁ n₂ h w v α hn₁ hn₂ hw_pos hv_pos hw_sum hv_sum hsim).2 hlam_neg hα1]
    exact Set.infinite_iff_exists_gt.mpr fun m ↦ ⟨2 * m + 1, ⟨m, rfl⟩, by omega⟩

end RankTwoNecessity

end Papers.arxiv_2409_11125
