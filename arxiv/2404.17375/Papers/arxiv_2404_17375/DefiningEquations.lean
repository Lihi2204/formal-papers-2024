module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. I. Kostyukova, "Properties of the
   complementarity set for the cone of copositive matrices", arXiv:2404.17375 (v1),
   https://arxiv.org/abs/2404.17375v1, DOI: https://doi.org/10.1080/02331934.2024.2448312.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17375.StrictComplementarity

/-!
# Zero-Face Separation and Necessity of the Defining Equations (Theorem 4.1)

This module formalizes the first part of Section 4 of O. I. Kostyukova, *Properties
of the complementarity set for the cone of copositive matrices* (`arXiv:2404.17375v1`):

1. **Zero-face separation under Assumption jjj)**: `nu_pos_of_isExactZeroAnnihilator`,
   `disjoint_normZeroFace_of_isExactZeroAnnihilator`, and
   `mem_normZeroFace_iff_vecSupp_subset_activeSupport`.
2. **Theorem 4.1**: `theorem_PP3Z` (sequential curve form) and
   `theorem_PP3Z_nhds` (neighborhood form) proving that near $(X^0, U^0)$ satisfying
   Assumptions j)–jjj), every nearby pair $(X, U) \in \mathbb{C}(\mathcal{COP}(p))$ decomposes
   via block anticommutator equations $\mathcal{A}(X, s) W(s) + W(s) \mathcal{A}(X, s) = 0$ and
   $U = \sum_{s \in S} \mathcal{B}(W(s), s)$.

## Main declarations

- `Papers.arxiv_2404_17375.nu_pos_of_isExactZeroAnnihilator`,
  `Papers.arxiv_2404_17375.disjoint_normZeroFace_of_isExactZeroAnnihilator`,
  `Papers.arxiv_2404_17375.mem_normZeroFace_iff_vecSupp_subset_activeSupport`.
- `Papers.arxiv_2404_17375.theorem_PP3Z`,
  `Papers.arxiv_2404_17375.theorem_PP3Z_nhds`.

## Source correspondence

`Complement.tex`, Section 4 (`\label{S-4}`, lines 465–570):
- Equations `(\ref{nu})` and zero-face disjointness (lines 482–484):
  `nu_pos_of_isExactZeroAnnihilator`, `disjoint_normZeroFace_of_isExactZeroAnnihilator`.
- Theorem 4.1 (`\label{PP3Z}`, lines 469–570): `theorem_PP3Z`, `theorem_PP3Z_nhds`.

## Formalization Notes

None.
-/

public section

open Set Filter
open scoped Topology Matrix

namespace Papers.arxiv_2404_17375

/-! ### 1. Separation of zero faces and exact zero-annihilator geometry -/

section ZeroFaceSeparation

private lemma abs_toMatrix_apply_le_norm {P : Type*} [Fintype P] (X : Matrix.SymmFrobenius P)
    (i j : P) : |X.toMatrix i j| ≤ ‖X‖ := by
  have hsq : X.toMatrix i j ^ 2 ≤ ‖X‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.SymmFrobenius.inner_eq_trace_mul]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    have hrow : X.toMatrix i j ^ 2 ≤ ∑ q : P, X.toMatrix i q * X.toMatrix q i := by
      have hq : X.toMatrix i j * X.toMatrix j i ≤ ∑ q : P, X.toMatrix i q * X.toMatrix q i :=
        Finset.single_le_sum (f := fun q : P ↦ X.toMatrix i q * X.toMatrix q i)
          (fun q _ ↦ by rw [X.toMatrix_apply_comm q i]; exact mul_self_nonneg _) (Finset.mem_univ j)
      simpa only [X.toMatrix_apply_comm j i, ← sq] using hq
    exact hrow.trans (Finset.single_le_sum
      (f := fun k : P ↦ ∑ q : P, X.toMatrix k q * X.toMatrix q k)
      (fun k _ ↦ Finset.sum_nonneg fun q _ ↦ by
        rw [X.toMatrix_apply_comm q k]; exact mul_self_nonneg _) (Finset.mem_univ i))
  exact (sq_le_sq.mp hsq).trans_eq (abs_of_nonneg (norm_nonneg X))

private lemma abs_dotProduct_mulVec_le_norm_mul_l1Norm {P : Type*} [Fintype P]
    (X : Matrix.SymmFrobenius P) (u v : P → ℝ) :
    |u ⬝ᵥ (X.toMatrix *ᵥ v)| ≤ ‖X‖ * l1Norm u * l1Norm v := by
  change |∑ i : P, u i * ∑ j : P, X.toMatrix i j * v j| ≤ ‖X‖ * l1Norm u * l1Norm v
  calc |∑ i : P, u i * ∑ j : P, X.toMatrix i j * v j|
    _ ≤ ∑ i : P, |u i * ∑ j : P, X.toMatrix i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : P, |u i| * ∑ j : P, |X.toMatrix i j * v j| := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
    _ ≤ ∑ i : P, |u i| * ∑ j : P, ‖X‖ * |v j| := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ ↦ ?_) (abs_nonneg _)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_toMatrix_apply_le_norm X i j) (abs_nonneg _)
    _ = ‖X‖ * l1Norm u * l1Norm v := by
        simp only [l1Norm_def, ← Finset.mul_sum, ← Finset.sum_mul]
        ring

private lemma tendsto_quadForm_of_tendsto {P : Type*} [Fintype P] {α : Type*} {l : Filter α}
    {X : α → Matrix.SymmFrobenius P} {X₀ : Matrix.SymmFrobenius P}
    {t : α → P → ℝ} {t₀ : P → ℝ}
    (hX : Tendsto X l (𝓝 X₀)) (ht : Tendsto t l (𝓝 t₀)) :
    Tendsto (fun a ↦ t a ⬝ᵥ ((X a).toMatrix *ᵥ t a)) l (𝓝 (t₀ ⬝ᵥ (X₀.toMatrix *ᵥ t₀))) := by
  have hmat : Tendsto (fun a ↦ (X a).toMatrix) l (𝓝 X₀.toMatrix) :=
    (Matrix.SymmFrobenius.continuous_toMatrix.tendsto X₀).comp hX
  have hcont : Continuous (fun p : Matrix P P ℝ × (P → ℝ) ↦ p.2 ⬝ᵥ (p.1 *ᵥ p.2)) := by
    change Continuous (fun p : Matrix P P ℝ × (P → ℝ) ↦
      ∑ i : P, p.2 i * ∑ j : P, p.1 i j * p.2 j)
    fun_prop
  have hq := hcont.tendsto (X₀.toMatrix, t₀)
  rw [nhds_prod_eq] at hq
  exact hq.comp (hmat.prodMk ht)

private lemma tendsto_mulVec_of_tendsto {P : Type*} [Fintype P] {α : Type*} {l : Filter α}
    {X : α → Matrix.SymmFrobenius P} {X₀ : Matrix.SymmFrobenius P}
    {t : α → P → ℝ} {t₀ : P → ℝ}
    (hX : Tendsto X l (𝓝 X₀)) (ht : Tendsto t l (𝓝 t₀)) :
    Tendsto (fun a ↦ (X a).toMatrix *ᵥ t a) l (𝓝 (X₀.toMatrix *ᵥ t₀)) := by
  have hmat : Tendsto (fun a ↦ (X a).toMatrix) l (𝓝 X₀.toMatrix) :=
    (Matrix.SymmFrobenius.continuous_toMatrix.tendsto X₀).comp hX
  have hcont : Continuous (fun p : Matrix P P ℝ × (P → ℝ) ↦ p.1 *ᵥ p.2) := by
    refine continuous_pi fun k ↦ ?_
    change Continuous (fun p : Matrix P P ℝ × (P → ℝ) ↦ ∑ j : P, p.1 k j * p.2 j)
    fun_prop
  have hq := hcont.tendsto (X₀.toMatrix, t₀)
  rw [nhds_prod_eq] at hq
  exact hq.comp (hmat.prodMk ht)

private lemma filter_mem_nhdsGE_iff_exists_Icc (p : ℝ → Prop) :
    (∀ᶠ ε in 𝓝[≥] (0 : ℝ), p ε) ↔ ∃ ε₀ > 0, ∀ ε ∈ Set.Icc (0 : ℝ) ε₀, p ε := by
  rw [Filter.Eventually, mem_nhdsGE_iff_exists_Icc_subset]
  exact ⟨fun ⟨ε₀, hε₀, hsub⟩ ↦ ⟨ε₀, hε₀, fun ε hε ↦ hsub hε⟩,
    fun ⟨ε₀, hε₀, hsub⟩ ↦ ⟨ε₀, hε₀, fun ε hε ↦ hsub ε hε⟩⟩

/-- Under Assumption jjj) (`IsExactZeroAnnihilator`), every entry $\nu_{kj} = e_k^\top X^0 \tau(j)$
with $s \in S$, $j \in J(s)$, and $k \in P \setminus P_*(s)$ is strictly positive. -/
theorem nu_pos_of_isExactZeroAnnihilator {P ι σ : Type*} [Fintype P]
    {X₀ : Matrix.SymmFrobenius P} (hX₀ : X₀ ∈ copositiveCone P)
    {J : Finset ι} {τ : ι → P → ℝ} (hτ : ∀ j ∈ J, τ j ∈ normZeroSet X₀)
    {S : Finset σ} {J_part : σ → Finset ι} (hcov : IsZeroCover X₀ J τ S J_part)
    (hexact : IsExactZeroAnnihilator X₀ τ S J_part)
    {s : σ} (hs : s ∈ S) {j : ι} (hj : j ∈ J_part s)
    {k : P} (hk : k ∉ activeSupport τ J_part s) :
    0 < (X₀.toMatrix *ᵥ τ j) k := by
  have hjJ : j ∈ J := hcov.part_subset hs hj
  have hnn : 0 ≤ (X₀.toMatrix *ᵥ τ j) k :=
    mulVec_nonneg_of_mem_copositiveCone_of_quadForm_eq_zero hX₀ (hτ j hjJ).1.1 (hτ j hjJ).2 k
  have hk_not_M : k ∉ zeroAnnihilator X₀ (τ j) := by rwa [hexact s hs j hj]
  exact lt_of_le_of_ne hnn (notMem_zeroAnnihilator_iff.mp hk_not_M).symm

/-- Under Assumption jjj), a point $t \in T_a(X^0)$ belongs to the zero face $T_a(s, X^0)$ if and
only if its support is contained in $P_*(s)$. -/
theorem mem_normZeroFace_iff_vecSupp_subset_activeSupport {P ι σ : Type*} [Fintype P]
    {X₀ : Matrix.SymmFrobenius P} (hX₀ : X₀ ∈ copositiveCone P) {J : Finset ι}
    {τ : ι → P → ℝ} (hJ : IsZeroVertexIndexing X₀ J τ) {S : Finset σ}
    {J_part : σ → Finset ι} (hmax : IsMaximalZeroCover X₀ J τ S J_part)
    (hexact : IsExactZeroAnnihilator X₀ τ S J_part)
    {t : P → ℝ} (ht : t ∈ normZeroSet X₀) {s : σ} (hs : s ∈ S) :
    t ∈ normZeroFace τ J_part s ↔ vecSupp t ⊆ activeSupport τ J_part s := by
  classical
  refine ⟨fun htf k hk ↦ ?_, fun hsupp ↦ ?_⟩
  · by_contra hnot
    exact (notMem_vecSupp_iff.mpr
      (apply_eq_zero_of_mem_normZeroFace_of_notMem_activeSupport htf hnot)) hk
  · have ht_union := ht
    rw [normZeroSet_eq_biUnion_normZeroFace hX₀ hJ hmax, Set.mem_iUnion₂] at ht_union
    obtain ⟨s', hs', hts'⟩ := ht_union
    by_cases hss' : s' = s
    · rwa [← hss']
    · obtain ⟨α, hα_nn, hα_sum, hα_eq⟩ := mem_convexHull_image_finset_iff.mp hts'
      have hsub_part : ∀ j' ∈ J_part s', 0 < α j' → j' ∈ J_part s := by
        intro j' hj' hαj'
        by_contra hj'_not
        have hcard2 : 2 ≤ S.card := by
          have hsub2 : ({s', s} : Finset σ) ⊆ S := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hs'
            · exact (Finset.mem_singleton.mp hx') ▸ hs
          simpa [Finset.card_pair hss'] using Finset.card_le_card hsub2
        obtain ⟨-, -, hcond_c⟩ := hmax.1.2.2.2 hcard2 s' hs' s hs hss'
        obtain ⟨j₀, hj₀, -, k₀, hk₀_supp, hk₀_not⟩ := hcond_c j' hj' hj'_not
        have hk₀_not_s : k₀ ∉ activeSupport τ J_part s := by
          rwa [← hexact s hs j₀ hj₀]
        have htk₀_pos : 0 < t k₀ := by
          have hj'_supp : 0 < τ j' k₀ :=
            (mem_vecSupp_iff_pos_of_nonneg (hJ.mem_normZeroSet (hmax.1.part_subset hs' hj')).1.1).mp
              hk₀_supp
          rw [← hα_eq, Finset.sum_apply]
          refine Finset.sum_pos' (fun i hi ↦ ?_) ⟨j', hj', ?_⟩
          · rw [Pi.smul_apply, smul_eq_mul]
            exact mul_nonneg (hα_nn i hi)
              ((hJ.mem_normZeroSet (hmax.1.part_subset hs' hi)).1.1 k₀)
          · rw [Pi.smul_apply, smul_eq_mul]
            exact mul_pos hαj' hj'_supp
        have hk₀_t : k₀ ∈ vecSupp t := (mem_vecSupp_iff_pos_of_nonneg ht.1.1).mpr htk₀_pos
        exact hk₀_not_s (hsupp hk₀_t)
      let β : ι → ℝ := fun j ↦ if j ∈ J_part s' then α j else 0
      have hβ_nn : ∀ j ∈ J_part s, 0 ≤ β j := fun j _ ↦ by
        dsimp only [β]
        split_ifs with hj
        · exact hα_nn j hj
        · exact le_rfl
      have hsum_inter : ∑ j ∈ J_part s' ∩ J_part s, α j = ∑ j ∈ J_part s', α j := by
        refine Finset.sum_subset Finset.inter_subset_left fun j hj hnot ↦ ?_
        have hle : α j ≤ 0 := by
          by_contra! hpos
          exact hnot (Finset.mem_inter.mpr ⟨hj, hsub_part j hj hpos⟩)
        exact le_antisymm hle (hα_nn j hj)
      have hβ_sum : ∑ j ∈ J_part s, β j = 1 := by
        have h1 : ∑ j ∈ J_part s, β j = ∑ j ∈ J_part s' ∩ J_part s, α j := by
          simp only [β, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext j
          simp [and_comm]
        rw [h1, hsum_inter, hα_sum]
      have hβ_eq : ∑ j ∈ J_part s, β j • τ j = t := by
        have h1 : ∑ j ∈ J_part s, β j • τ j = ∑ j ∈ J_part s' ∩ J_part s, α j • τ j := by
          have hrew : ∀ j ∈ J_part s, β j • τ j = if j ∈ J_part s' then α j • τ j else 0 :=
            fun j _ ↦ by dsimp only [β]; split_ifs <;> simp
          rw [Finset.sum_congr rfl hrew, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext j
          simp [and_comm]
        have h2 : ∑ j ∈ J_part s' ∩ J_part s, α j • τ j = ∑ j ∈ J_part s', α j • τ j := by
          refine Finset.sum_subset Finset.inter_subset_left fun j hj hnot ↦ ?_
          have hle : α j ≤ 0 := by
            by_contra! hpos
            exact hnot (Finset.mem_inter.mpr ⟨hj, hsub_part j hj hpos⟩)
          rw [le_antisymm hle (hα_nn j hj), zero_smul]
        rw [h1, h2, hα_eq]
      exact mem_convexHull_image_finset_iff.mpr ⟨β, hβ_nn, hβ_sum, hβ_eq⟩

/-- Under Assumption jjj), distinct zero faces $T_a(s, X^0)$ and $T_a(\bar s, X^0)$ ($s \ne \bar s$)
are disjoint. -/
theorem disjoint_normZeroFace_of_isExactZeroAnnihilator {P ι σ : Type*} [Fintype P]
    {X₀ : Matrix.SymmFrobenius P} (hX₀ : X₀ ∈ copositiveCone P)
    {J : Finset ι} {τ : ι → P → ℝ}
    (hJ : IsZeroVertexIndexing X₀ J τ) {S : Finset σ} {J_part : σ → Finset ι}
    (hmax : IsMaximalZeroCover X₀ J τ S J_part)
    (hexact : IsExactZeroAnnihilator X₀ τ S J_part)
    {s s' : σ} (hs : s ∈ S) (hs' : s' ∈ S) (hss' : s ≠ s') :
    Disjoint (normZeroFace τ J_part s) (normZeroFace τ J_part s') := by
  classical
  rw [Set.disjoint_left]
  intro t hts hts'
  have hτ : ∀ j ∈ J, τ j ∈ normZeroSet X₀ := fun j hj ↦ hJ.mem_normZeroSet hj
  have hcard2 : 2 ≤ S.card := by
    have hsub : ({s, s'} : Finset σ) ⊆ S := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hs
      · exact (Finset.mem_singleton.mp hx') ▸ hs'
    simpa [Finset.card_pair hss'] using Finset.card_le_card hsub
  obtain ⟨hdiff, -, hcond_c⟩ := hmax.1.2.2.2 hcard2 s hs s' hs' hss'
  obtain ⟨i₀, hi₀_mem⟩ := hdiff
  obtain ⟨hi₀_s, hi₀_not_s'⟩ : i₀ ∈ J_part s ∧ i₀ ∉ J_part s' := by
    simpa [Finset.mem_coe] using hi₀_mem
  obtain ⟨j₀, hj₀_s', -, k₀, hk₀_supp, hk₀_not⟩ := hcond_c i₀ hi₀_s hi₀_not_s'
  have hk₀_s : k₀ ∈ activeSupport τ J_part s := vecSupp_subset_activeSupport τ J_part hi₀_s hk₀_supp
  have hk₀_not_s' : k₀ ∉ activeSupport τ J_part s' := by rwa [← hexact s' hs' j₀ hj₀_s']
  obtain ⟨α, -, -, hα_eq⟩ := mem_convexHull_image_finset_iff.mp hts
  obtain ⟨β, hβ_nn, hβ_sum, hβ_eq⟩ := mem_convexHull_image_finset_iff.mp hts'
  have hex_j' : ∃ j₁' ∈ J_part s', 0 < β j₁' := by
    by_contra! hle
    have h0 : ∑ j ∈ J_part s', β j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ le_antisymm (hle j hj) (hβ_nn j hj)
    linarith
  obtain ⟨j₁', hj₁', hβj₁'⟩ := hex_j'
  have hXk₀_zero : (X₀.toMatrix *ᵥ t) k₀ = 0 := by
    rw [← hα_eq, Matrix.mulVec_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    have hk₀_ann : k₀ ∈ zeroAnnihilator X₀ (τ j) :=
      activeSupport_subset_zeroAnnihilator hmax.1 hs hj hk₀_s
    rw [mem_zeroAnnihilator_iff.mp hk₀_ann, mul_zero]
  have hXk₀_pos : 0 < (X₀.toMatrix *ᵥ t) k₀ := by
    rw [← hβ_eq, Matrix.mulVec_sum, Finset.sum_apply]
    refine Finset.sum_pos' (fun j hj ↦ ?_) ⟨j₁', hj₁', ?_⟩
    · rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (hβ_nn j hj)
        (mulVec_nonneg_of_mem_copositiveCone_of_quadForm_eq_zero hX₀
          (hτ j (hmax.1.part_subset hs' hj)).1.1 (hτ j (hmax.1.part_subset hs' hj)).2 k₀)
    · rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      exact mul_pos hβj₁'
        (nu_pos_of_isExactZeroAnnihilator hX₀ hτ hmax.1 hexact hs' hj₁' hk₀_not_s')
  linarith

private lemma exists_pos_separation_normZeroFace {P ι σ : Type*} [Fintype P]
    {X₀ : Matrix.SymmFrobenius P} (hX₀ : X₀ ∈ copositiveCone P)
    (hne : (normZeroSet X₀).Nonempty) {J : Finset ι} {τ : ι → P → ℝ}
    (hJ : IsZeroVertexIndexing X₀ J τ) {S : Finset σ} {J_part : σ → Finset ι}
    (hmax : IsMaximalZeroCover X₀ J τ S J_part)
    (hexact : IsExactZeroAnnihilator X₀ τ S J_part) :
    ∃ γ > 0, ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' →
      ∀ u ∈ normZeroFace τ J_part s, ∀ v ∈ normZeroFace τ J_part s',
        2 * γ < dist u v := by
  classical
  have hJne : J.Nonempty := (hJ.nonempty_iff hX₀).mpr hne
  let pairs : Finset (σ × σ) := (S ×ˢ S).filter fun p ↦ p.1 ≠ p.2
  by_cases hpairs : pairs.Nonempty
  · have hex_min : ∀ p ∈ pairs, ∃ d > 0, ∀ u ∈ normZeroFace τ J_part p.1,
        ∀ v ∈ normZeroFace τ J_part p.2, d ≤ dist u v := by
      intro p hp
      obtain ⟨hp_mem, hne_p⟩ := Finset.mem_filter.mp hp
      obtain ⟨hs1, hs2⟩ := Finset.mem_product.mp hp_mem
      have hcomp : IsCompact (normZeroFace τ J_part p.1 ×ˢ normZeroFace τ J_part p.2) :=
        (isCompact_normZeroFace τ J_part p.1).prod (isCompact_normZeroFace τ J_part p.2)
      have hne1 : (normZeroFace τ J_part p.1).Nonempty := by
        obtain ⟨j, hj⟩ := hmax.1.part_nonempty hJne hs1
        exact ⟨τ j, tau_mem_normZeroFace τ J_part hj⟩
      have hne2 : (normZeroFace τ J_part p.2).Nonempty := by
        obtain ⟨j, hj⟩ := hmax.1.part_nonempty hJne hs2
        exact ⟨τ j, tau_mem_normZeroFace τ J_part hj⟩
      obtain ⟨⟨u₀, v₀⟩, huv₀, hmin⟩ :=
        hcomp.exists_isMinOn (hne1.prod hne2) continuous_dist.continuousOn
      have hdisj := disjoint_normZeroFace_of_isExactZeroAnnihilator hX₀ hJ hmax hexact
        hs1 hs2 hne_p
      have huv_ne : u₀ ≠ v₀ := fun h ↦ Set.disjoint_left.mp hdisj huv₀.1 (h ▸ huv₀.2)
      refine ⟨dist u₀ v₀, dist_pos.mpr huv_ne, fun u hu v hv ↦ ?_⟩
      exact hmin (Set.mk_mem_prod hu hv)
    choose d hd_pos hd_le using fun p : ↥pairs ↦ hex_min p.1 p.2
    let dmin : ℝ := pairs.attach.inf' (Finset.attach_nonempty_iff.mpr hpairs) d
    have hdmin_pos : 0 < dmin := (Finset.lt_inf'_iff _).mpr fun p _ ↦ hd_pos p
    refine ⟨dmin / 3, by linarith, fun s hs s' hs' hss' u hu v hv ↦ ?_⟩
    have hp : (s, s') ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs, hs'⟩, hss'⟩
    have h1 : dmin ≤ d ⟨(s, s'), hp⟩ := Finset.inf'_le d (Finset.mem_attach pairs ⟨(s, s'), hp⟩)
    have h2 : d ⟨(s, s'), hp⟩ ≤ dist u v := hd_le ⟨(s, s'), hp⟩ u hu v hv
    linarith
  · refine ⟨1, zero_lt_one, fun s hs s' hs' hss' _ _ _ _ ↦ ?_⟩
    exfalso
    exact hpairs ⟨(s, s'), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs, hs'⟩, hss'⟩⟩

private lemma eventually_normZeroSet_subset_thickening {P : Type*} [Fintype P]
    {X₀ : Matrix.SymmFrobenius P} {X : ℝ → Matrix.SymmFrobenius P}
    (hX : Tendsto X (𝓝[≥] (0 : ℝ)) (𝓝 X₀)) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ ε in 𝓝[≥] (0 : ℝ), ∀ t ∈ normZeroSet (X ε), ∃ t₀ ∈ normZeroSet X₀, dist t t₀ ≤ r := by
  by_contra hno
  have hnot_all : ∀ n : ℕ, ∃ ε ∈ Set.Icc (0 : ℝ) (1 / ((n : ℝ) + 1)),
      ∃ t ∈ normZeroSet (X ε), ∀ t₀ ∈ normZeroSet X₀, r < dist t t₀ := by
    intro n
    by_contra! hall
    apply hno
    rw [filter_mem_nhdsGE_iff_exists_Icc
      (fun ε ↦ ∀ t ∈ normZeroSet (X ε), ∃ t₀ ∈ normZeroSet X₀, dist t t₀ ≤ r)]
    exact ⟨1 / ((n : ℝ) + 1), by positivity, fun ε hε t ht ↦ hall ε hε t ht⟩
  choose ε hε_mem t ht_zero ht_far using hnot_all
  have hε_lim : Tendsto ε atTop (𝓝[≥] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ (hε_mem n).1⟩
    refine squeeze_zero (fun n ↦ (hε_mem n).1) (fun n ↦ (hε_mem n).2) ?_
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨tStar, htStar_simp, φ, hφ_strict, ht_lim⟩ :=
    (Optimization.isCompact_piStdSimplex).tendsto_subseq (fun n ↦ (ht_zero n).1)
  have hX_lim : Tendsto (fun n ↦ X (ε (φ n))) atTop (𝓝 X₀) :=
    hX.comp (hε_lim.comp hφ_strict.tendsto_atTop)
  have hquad_lim : Tendsto (fun n ↦ t (φ n) ⬝ᵥ ((X (ε (φ n))).toMatrix *ᵥ t (φ n)))
      atTop (𝓝 (tStar ⬝ᵥ (X₀.toMatrix *ᵥ tStar))) :=
    tendsto_quadForm_of_tendsto hX_lim ht_lim
  have htStar_zero : tStar ∈ normZeroSet X₀ := by
    refine ⟨htStar_simp, ?_⟩
    have hconst : (fun n : ℕ ↦ t (φ n) ⬝ᵥ ((X (ε (φ n))).toMatrix *ᵥ t (φ n))) = fun _ ↦ 0 :=
      funext fun n ↦ (ht_zero (φ n)).2
    rw [hconst] at hquad_lim
    exact tendsto_nhds_unique hquad_lim tendsto_const_nhds
  have hdist_lim : Tendsto (fun n ↦ dist (t (φ n)) tStar) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp ht_lim
  obtain ⟨n, hn⟩ := (hdist_lim.eventually (Iic_mem_nhds hr)).exists
  linarith [ht_far (φ n) tStar htStar_zero]

end ZeroFaceSeparation

/-! ### 2. Theorem 4.1: Necessity of the defining equations -/

section TheoremPP3Z

/-- **Theorem 4.1 (`\label{PP3Z}`, sequential curve form)**: suppose $(X^0, U^0) \in
\mathbb{C}(\mathcal{COP}(p))$ has $T_a(X^0) \ne \emptyset$ and satisfies Assumptions j)–jjj).
Then for any family $(X(\varepsilon), U(\varepsilon)) \in \mathbb{C}(\mathcal{COP}(p))$ (for
small $\varepsilon \ge 0$) converging to $(X^0, U^0)$ as $\varepsilon \to 0^+$, there exist
$\varepsilon_0 > 0$ and symmetric block matrices $W(s, \varepsilon) \in \mathbb{S}(p(s))$
($s \in S$, $\varepsilon \in [0, \varepsilon_0]$) solving
$\mathcal{A}(X(\varepsilon), s) W(s, \varepsilon) + W(s, \varepsilon) \mathcal{A}(X(\varepsilon), s)
= 0$ and $U(\varepsilon) = \sum_{s \in S} \mathcal{B}(W(s, \varepsilon), s)$. -/
theorem theorem_PP3Z {P ι σ : Type*} [Fintype P] [LinearOrder ι]
    {X₀ U₀ : Matrix.SymmFrobenius P}
    (hne : (normZeroSet X₀).Nonempty) {J : Finset ι} {τ : ι → P → ℝ}
    (hJ : IsZeroVertexIndexing X₀ J τ) {S : Finset σ} {J_part : σ → Finset ι}
    (hmax : IsMaximalZeroCover X₀ J τ S J_part) (hdual : IsDualStrictlyComplementary X₀ U₀)
    (hind : IsFaceSpanIndependent τ S J_part)
    (hexact : IsExactZeroAnnihilator X₀ τ S J_part)
    {X U : ℝ → Matrix.SymmFrobenius P}
    (hcomp : ∀ᶠ ε in 𝓝[≥] (0 : ℝ), (X ε, U ε) ∈ copositiveComplementaritySet P)
    (hX : Tendsto X (𝓝[≥] (0 : ℝ)) (𝓝 X₀))
    (hU : Tendsto U (𝓝[≥] (0 : ℝ)) (𝓝 U₀)) :
    ∃ ε₀ > 0, ∃ W : ∀ s : σ, ℝ → Matrix.SymmFrobenius ↥(activeSupport τ J_part s),
      ∀ ε ∈ Set.Icc (0 : ℝ) ε₀,
        (∀ s ∈ S,
          (principalSubmatrix (activeSupport τ J_part s) (X ε)).toMatrix * (W s ε).toMatrix +
          (W s ε).toMatrix * (principalSubmatrix (activeSupport τ J_part s) (X ε)).toMatrix = 0) ∧
        U ε = ∑ s ∈ S, zeroExtendSubmatrix (activeSupport τ J_part s) (W s ε) := by
  classical
  have hX₀ : X₀ ∈ copositiveCone P := hdual.mem_copositiveComplementaritySet.1
  have hJne : J.Nonempty := (hJ.nonempty_iff hX₀).mpr hne
  have hτ : ∀ j ∈ J, τ j ∈ normZeroSet X₀ := fun j hj ↦ hJ.mem_normZeroSet hj
  have hNonemptyP : Nonempty P := by
    obtain ⟨t₀, ht₀⟩ := hne
    by_contra hEmp
    have : IsEmpty P := not_nonempty_iff.mp hEmp
    have hsum := ht₀.1.2
    simp at hsum
  obtain ⟨γ, hγ_pos, hγ_sep⟩ := exists_pos_separation_normZeroFace hX₀ hne hJ hmax hexact
  obtain ⟨ε₁, hε₁_pos, hcomp_Icc⟩ := (filter_mem_nhdsGE_iff_exists_Icc _).mp hcomp
  obtain ⟨ε₂, hε₂_pos, hthick_Icc⟩ :=
    (filter_mem_nhdsGE_iff_exists_Icc _).mp (eventually_normZeroSet_subset_thickening hX hγ_pos)
  let TaPart : σ → ℝ → Set (P → ℝ) := fun s ε ↦
    {t ∈ normZeroSet (X ε) | ∃ t₀ ∈ normZeroFace τ J_part s, dist t t₀ ≤ γ}
  have hTa_disj : ∀ (ε : ℝ), ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → Disjoint (TaPart s ε) (TaPart s' ε) := by
    intro ε s hs s' hs' hss'
    rw [Set.disjoint_left]
    intro t ⟨_, u, hu, hdu⟩ ⟨_, v, hv, hdv⟩
    have htri : dist u v ≤ 2 * γ := by
      calc dist u v ≤ dist u t + dist t v := dist_triangle u t v
        _ = dist t u + dist t v := by rw [dist_comm u t]
        _ ≤ γ + γ := add_le_add hdu hdv
        _ = 2 * γ := by ring
    linarith [hγ_sep s hs s' hs' hss' u hu v hv]
  have hTa_union : ∀ ε ∈ Set.Icc (0 : ℝ) ε₂, normZeroSet (X ε) = ⋃ s ∈ S, TaPart s ε := by
    intro ε hε
    ext t
    simp only [TaPart, Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq]
    refine ⟨fun ht ↦ ?_, fun ⟨s, _, ht, _⟩ ↦ ht⟩
    obtain ⟨t₀, ht₀_zero, hdist⟩ := hthick_Icc ε hε t ht
    rw [normZeroSet_eq_biUnion_normZeroFace hX₀ hJ hmax, Set.mem_iUnion₂] at ht₀_zero
    obtain ⟨s, hs, ht₀_face⟩ := ht₀_zero
    exact ⟨s, hs, ht, t₀, ht₀_face, hdist⟩
  have hsupp_small : ∀ s ∈ S, ∀ k ∉ activeSupport τ J_part s,
      ∃ ε_sk > 0, ∀ ε ∈ Set.Icc (0 : ℝ) ε_sk, ∀ t ∈ TaPart s ε, t k = 0 := by
    intro s hs k hk
    by_contra! hno
    choose εn hεn_mem tn htn_mem htn_ne using fun n : ℕ ↦
      hno (min (min ε₁ ε₂) (1 / ((n : ℝ) + 1))) (by positivity)
    have hεn_lim : Tendsto εn atTop (𝓝[≥] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n ↦ (hεn_mem n).1⟩
      refine squeeze_zero (fun n ↦ (hεn_mem n).1)
        (fun n ↦ (hεn_mem n).2.trans (min_le_right _ _)) ?_
      simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    obtain ⟨tStar, htStar_simp, φ, hφ_strict, ht_lim⟩ :=
      (Optimization.isCompact_piStdSimplex).tendsto_subseq (fun n ↦ (htn_mem n).1.1)
    have hX_lim : Tendsto (fun n ↦ X (εn (φ n))) atTop (𝓝 X₀) :=
      hX.comp (hεn_lim.comp hφ_strict.tendsto_atTop)
    have hquad_lim : Tendsto (fun n ↦ tn (φ n) ⬝ᵥ ((X (εn (φ n))).toMatrix *ᵥ tn (φ n)))
        atTop (𝓝 (tStar ⬝ᵥ (X₀.toMatrix *ᵥ tStar))) :=
      tendsto_quadForm_of_tendsto hX_lim ht_lim
    have htStar_zero : tStar ∈ normZeroSet X₀ := by
      refine ⟨htStar_simp, ?_⟩
      have hconst : (fun n : ℕ ↦ tn (φ n) ⬝ᵥ ((X (εn (φ n))).toMatrix *ᵥ tn (φ n))) =
          fun _ ↦ 0 := funext fun n ↦ (htn_mem (φ n)).1.2
      rw [hconst] at hquad_lim
      exact tendsto_nhds_unique hquad_lim tendsto_const_nhds
    have htStar_face : tStar ∈ normZeroFace τ J_part s := by
      have htStar_u := htStar_zero
      rw [normZeroSet_eq_biUnion_normZeroFace hX₀ hJ hmax, Set.mem_iUnion₂] at htStar_u
      obtain ⟨s', hs', htStar_s'⟩ := htStar_u
      by_cases hss' : s' = s
      · rwa [← hss']
      · exfalso
        have hdist_lim : Tendsto (fun n ↦ dist (tn (φ n)) tStar) atTop (𝓝 0) :=
          tendsto_iff_dist_tendsto_zero.mp ht_lim
        obtain ⟨N, hN⟩ := (hdist_lim.eventually (Iic_mem_nhds hγ_pos)).exists
        obtain ⟨uN, huN_face, hduN⟩ := (htn_mem (φ N)).2
        have htri : dist tStar uN ≤ 2 * γ := by
          calc dist tStar uN ≤ dist tStar (tn (φ N)) + dist (tn (φ N)) uN :=
                dist_triangle tStar (tn (φ N)) uN
            _ = dist (tn (φ N)) tStar + dist (tn (φ N)) uN := by rw [dist_comm]
            _ ≤ γ + γ := add_le_add hN hduN
            _ = 2 * γ := by ring
        linarith [hγ_sep s' hs' s hs hss' tStar htStar_s' uN huN_face]
    have hmul_zero : ∀ n : ℕ, ((X (εn (φ n))).toMatrix *ᵥ tn (φ n)) k = 0 := fun n ↦ by
      have hε_in1 : εn (φ n) ∈ Set.Icc (0 : ℝ) ε₁ :=
        ⟨(hεn_mem (φ n)).1, (hεn_mem (φ n)).2.trans
          ((min_le_left _ _).trans (min_le_left _ _))⟩
      have hX_cop : X (εn (φ n)) ∈ copositiveCone P := (hcomp_Icc _ hε_in1).1
      have hpos_k : 0 < tn (φ n) k :=
        lt_of_le_of_ne ((htn_mem (φ n)).1.1.1 k) (Ne.symm (htn_ne (φ n)))
      exact mulVec_eq_zero_of_mem_copositiveCone_of_quadForm_eq_zero_of_pos hX_cop
        (htn_mem (φ n)).1.1.1 (htn_mem (φ n)).1.2 hpos_k
    have hmul_lim : Tendsto (fun n ↦ ((X (εn (φ n))).toMatrix *ᵥ tn (φ n)) k)
        atTop (𝓝 ((X₀.toMatrix *ᵥ tStar) k)) :=
      ((continuous_apply k).tendsto _).comp (tendsto_mulVec_of_tendsto hX_lim ht_lim)
    have hXk_eq : (X₀.toMatrix *ᵥ tStar) k = 0 := by
      have hconst : (fun n : ℕ ↦ ((X (εn (φ n))).toMatrix *ᵥ tn (φ n)) k) = fun _ ↦ 0 :=
        funext hmul_zero
      rw [hconst] at hmul_lim
      exact tendsto_nhds_unique hmul_lim tendsto_const_nhds
    obtain ⟨α, hα_nn, hα_sum, hα_eq⟩ := mem_convexHull_image_finset_iff.mp htStar_face
    have hex_j : ∃ j₀ ∈ J_part s, 0 < α j₀ := by
      by_contra! hle
      have h0 : ∑ j ∈ J_part s, α j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ le_antisymm (hle j hj) (hα_nn j hj)
      linarith
    obtain ⟨j₀, hj₀, hαj₀⟩ := hex_j
    have hXk_pos : 0 < (X₀.toMatrix *ᵥ tStar) k := by
      rw [← hα_eq, Matrix.mulVec_sum, Finset.sum_apply]
      refine Finset.sum_pos' (fun j hj ↦ ?_) ⟨j₀, hj₀, ?_⟩
      · rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        exact mul_nonneg (hα_nn j hj)
          (mulVec_nonneg_of_mem_copositiveCone_of_quadForm_eq_zero hX₀
            (hτ j (hmax.1.part_subset hs hj)).1.1 (hτ j (hmax.1.part_subset hs hj)).2 k)
      · rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        exact mul_pos hαj₀ (nu_pos_of_isExactZeroAnnihilator hX₀ hτ hmax.1 hexact hs hj₀ hk)
    linarith
  let validPairs : Finset (σ × P) :=
    (S ×ˢ Finset.univ).filter fun p ↦ p.2 ∉ activeSupport τ J_part p.1
  have hε₃_ex : ∃ ε₃ > 0, ε₃ ≤ min ε₁ ε₂ ∧ ∀ s ∈ S, ∀ ε ∈ Set.Icc (0 : ℝ) ε₃,
      ∀ t ∈ TaPart s ε, ∀ k ∉ activeSupport τ J_part s, t k = 0 := by
    by_cases hv : validPairs.Nonempty
    · choose ε_sk hε_sk_pos hε_sk_eq using fun p : ↥validPairs ↦
        hsupp_small p.1.1 (Finset.mem_product.mp (Finset.mem_filter.mp p.2).1).1
          p.1.2 (Finset.mem_filter.mp p.2).2
      let m := validPairs.attach.inf' (Finset.attach_nonempty_iff.mpr hv) ε_sk
      have hm_pos : 0 < m := (Finset.lt_inf'_iff _).mpr fun p _ ↦ hε_sk_pos p
      refine ⟨min (min ε₁ ε₂) m, lt_min (lt_min hε₁_pos hε₂_pos) hm_pos, min_le_left _ _,
        fun s hs ε hε t ht k hk ↦ ?_⟩
      have hp : (s, k) ∈ validPairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs, Finset.mem_univ k⟩, hk⟩
      have hle : m ≤ ε_sk ⟨(s, k), hp⟩ :=
        Finset.inf'_le ε_sk (Finset.mem_attach validPairs ⟨(s, k), hp⟩)
      exact hε_sk_eq ⟨(s, k), hp⟩ ε
        ⟨hε.1, hε.2.trans ((min_le_right _ _).trans hle)⟩ t ht
    · refine ⟨min ε₁ ε₂, lt_min hε₁_pos hε₂_pos, le_rfl, fun s hs _ _ _ _ k hk ↦ ?_⟩
      exfalso
      exact hv ⟨(s, k), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs, Finset.mem_univ k⟩, hk⟩⟩
  obtain ⟨ε₃, hε₃_pos, hε₃_le, hTa_supp⟩ := hε₃_ex
  let N := Fintype.card P * (Fintype.card P + 1) / 2
  have hex_decomp : ∀ ε ∈ Set.Icc (0 : ℝ) ε₃, ∃ U_eps : σ → Matrix.SymmFrobenius P,
      (∀ s ∈ S, U_eps s ∈ cpCone P) ∧
      (∀ s ∈ S, ∀ k ∉ activeSupport τ J_part s, ∀ q : P, (U_eps s).toMatrix k q = 0) ∧
      U ε = ∑ s ∈ S, U_eps s := by
    intro ε hε
    have hε_in1 : ε ∈ Set.Icc (0 : ℝ) ε₁ :=
      ⟨hε.1, hε.2.trans (hε₃_le.trans (min_le_left _ _))⟩
    have hε_in2 : ε ∈ Set.Icc (0 : ℝ) ε₂ :=
      ⟨hε.1, hε.2.trans (hε₃_le.trans (min_le_right _ _))⟩
    obtain ⟨α, u, hα_nn, hu_simp, hU_sum, hu_orth⟩ :=
      exists_fin_sum_piStdSimplex_of_mem_copositiveComplementaritySet (hcomp_Icc ε hε_in1)
    let U_eps : σ → Matrix.SymmFrobenius P := fun s ↦
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ 0 < α i ∧ u i ∈ TaPart s ε),
        α i • rankOneSymm (u i)
    refine ⟨U_eps, fun s _ ↦ ?_, fun s hs k hk q ↦ ?_, ?_⟩
    · refine Submodule.sum_mem (cpCone P).toPointedCone fun i _ ↦ ?_
      exact (cpCone P).smul_mem (rankOneSymm_mem_cpCone (hu_simp i).1) (hα_nn i)
    · dsimp only [U_eps]
      rw [map_sum, Matrix.sum_apply]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hui : u i ∈ TaPart s ε := (Finset.mem_filter.mp hi).2.2
      simp [toMatrix_rankOneSymm, Matrix.vecMulVec_apply, hTa_supp s hs ε hε (u i) hui k hk]
    · have hpart : ∀ i ∈ Finset.univ.filter (fun i : Fin N ↦ 0 < α i),
          ∃! s ∈ S, u i ∈ TaPart s ε := by
        intro i hi
        have hαi : 0 < α i := (Finset.mem_filter.mp hi).2
        have hui_zero : u i ∈ normZeroSet (X ε) := ⟨hu_simp i, hu_orth i hαi⟩
        rw [hTa_union ε hε_in2, Set.mem_iUnion₂] at hui_zero
        obtain ⟨s, hs, hui_s⟩ := hui_zero
        exact ⟨s, ⟨hs, hui_s⟩, fun s' ⟨hs', hui_s'⟩ ↦ by
          by_contra hne_s
          exact Set.disjoint_left.mp (hTa_disj ε s hs s' hs' (Ne.symm hne_s)) hui_s hui_s'⟩
      have hsum_pos : U ε =
          ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ 0 < α i), α i • rankOneSymm (u i) := by
        rw [hU_sum]
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hnot ↦ ?_
        have hαi0 : α i = 0 := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
          exact le_antisymm hnot (hα_nn i)
        simp [hαi0]
      rw [hsum_pos]
      have hbi :
          ∑ s ∈ S, ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ 0 < α i ∧ u i ∈ TaPart s ε),
            α i • rankOneSymm (u i) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ 0 < α i), α i • rankOneSymm (u i) := by
        rw [← Finset.sum_biUnion]
        · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext i
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun ⟨_, _, hαi, _⟩ ↦ hαi, fun hαi ↦ ?_⟩
          obtain ⟨s, ⟨hs, hui⟩, _⟩ := hpart i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hαi⟩)
          exact ⟨s, hs, hαi, hui⟩
        · intro s hs s' hs' hss'
          rw [Function.onFun, Finset.disjoint_left]
          intro i hi1 hi2
          exact Set.disjoint_left.mp (hTa_disj ε s hs s' hs' hss')
            (Finset.mem_filter.mp hi1).2.2 (Finset.mem_filter.mp hi2).2.2
      exact hbi.symm
  choose U_eps hU_eps_cp hU_eps_vanish hU_eps_sum using fun ε : ↥(Set.Icc (0 : ℝ) ε₃) ↦
    hex_decomp ε.1 ε.2
  let U_part_eps : σ → ℝ → Matrix.SymmFrobenius P := fun s ε ↦
    if hε : ε ∈ Set.Icc (0 : ℝ) ε₃ then U_eps ⟨ε, hε⟩ s else 0
  obtain ⟨U₀_part, hUp_face, hU₀_eq, hUp_uniq, hPA_ii_iii⟩ :=
    proposition_P_A hX₀ hne hJ hmax hdual hind
  have hU_part_lim : ∀ s ∈ S, Tendsto (U_part_eps s) (𝓝[≥] (0 : ℝ)) (𝓝 (U₀_part s)) := by
    intro s hs
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro δ hδ
    by_contra! hno
    choose εn hεn_pos hεn_lt hεn_far using fun n : ℕ ↦
      hno (min ε₃ (1 / ((n : ℝ) + 1))) (by positivity)
    have hεn_dist : ∀ n : ℕ, εn n < min ε₃ (1 / ((n : ℝ) + 1)) := fun n ↦ by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (hεn_pos n)] using hεn_lt n
    have hεn_in3 : ∀ n : ℕ, εn n ∈ Set.Icc (0 : ℝ) ε₃ := fun n ↦
      ⟨hεn_pos n, (hεn_dist n).le.trans (min_le_left _ _)⟩
    have hεn_lim : Tendsto εn atTop (𝓝[≥] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall hεn_pos⟩
      refine squeeze_zero (fun n ↦ hεn_pos n)
        (fun n ↦ (hεn_dist n).le.trans (min_le_right _ _)) ?_
      simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hU_lim : Tendsto (fun n ↦ U (εn n)) atTop (𝓝 U₀) := hU.comp hεn_lim
    have hbound : ∃ B : ℝ, 0 < B ∧ ∀ (r : ↥S) (n : ℕ), ‖U_part_eps r.1 (εn n)‖ ≤ B := by
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
        (hU_lim.norm.eventually (Iic_mem_nhds (by linarith [norm_nonneg U₀] : ‖U₀‖ < ‖U₀‖ + 1)))
      let initNorms : Finset ℝ := (Finset.range (N₀ + 1)).image fun k ↦ ‖U (εn k)‖
      have hinit_ne : initNorms.Nonempty := ⟨‖U (εn 0)‖, Finset.mem_image.mpr
        ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N₀), rfl⟩⟩
      let M₀ : ℝ := max (‖U₀‖ + 1) (initNorms.max' hinit_ne)
      have hUn_le : ∀ n : ℕ, ‖U (εn n)‖ ≤ M₀ := fun n ↦ by
        rcases le_or_gt N₀ n with hge | hlt
        · exact (hN₀ n hge).trans (le_max_left _ _)
        · have hmem : ‖U (εn n)‖ ∈ initNorms := Finset.mem_image.mpr
            ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_lt hlt), rfl⟩
          exact (Finset.le_max' initNorms _ hmem).trans (le_max_right _ _)
      refine ⟨max 1 (M₀ * (Fintype.card P : ℝ)), by positivity, fun r n ↦ ?_⟩
      have hU_nn : ∀ q ∈ S, ∀ i j : P, 0 ≤ (U_part_eps q (εn n)).toMatrix i j := fun q hq i j ↦ by
        simp only [U_part_eps, hεn_in3 n, ↓reduceDIte]
        exact toMatrix_apply_nonneg_of_mem_cpCone (hU_eps_cp ⟨εn n, hεn_in3 n⟩ q hq) i j
      have hle_U : ∀ i j : P, (U_part_eps r.1 (εn n)).toMatrix i j ≤ (U (εn n)).toMatrix i j := by
        intro i j
        have hsum_ij : (U (εn n)).toMatrix i j = ∑ q ∈ S, (U_part_eps q (εn n)).toMatrix i j := by
          have heq := hU_eps_sum ⟨εn n, hεn_in3 n⟩
          simp only [U_part_eps, hεn_in3 n, ↓reduceDIte]
          rw [heq, map_sum, Matrix.sum_apply]
        rw [hsum_ij]
        exact Finset.single_le_sum (fun q hq ↦ hU_nn q hq i j) r.2
      have hsq : ‖U_part_eps r.1 (εn n)‖ ^ 2 ≤ (‖U (εn n)‖ * (Fintype.card P : ℝ)) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, Matrix.SymmFrobenius.inner_eq_trace_mul]
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
        have hsum_le : ∑ i : P, ∑ j : P,
            (U_part_eps r.1 (εn n)).toMatrix i j * (U_part_eps r.1 (εn n)).toMatrix j i ≤
            ∑ i : P, ∑ j : P, ‖U (εn n)‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          have h1 : (U_part_eps r.1 (εn n)).toMatrix i j ≤ ‖U (εn n)‖ :=
            (hle_U i j).trans ((le_abs_self _).trans (abs_toMatrix_apply_le_norm _ i j))
          have h2 : (U_part_eps r.1 (εn n)).toMatrix j i ≤ ‖U (εn n)‖ :=
            (hle_U j i).trans ((le_abs_self _).trans (abs_toMatrix_apply_le_norm _ j i))
          nlinarith [hU_nn r.1 r.2 i j, hU_nn r.1 r.2 j i, norm_nonneg (U (εn n))]
        calc ∑ i : P, ∑ j : P,
              (U_part_eps r.1 (εn n)).toMatrix i j * (U_part_eps r.1 (εn n)).toMatrix j i
          _ ≤ ∑ i : P, ∑ j : P, ‖U (εn n)‖ ^ 2 := hsum_le
          _ = (Fintype.card P : ℝ) * ((Fintype.card P : ℝ) * ‖U (εn n)‖ ^ 2) := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ = (‖U (εn n)‖ * (Fintype.card P : ℝ)) ^ 2 := by ring
      have hnorm_le : ‖U_part_eps r.1 (εn n)‖ ≤ ‖U (εn n)‖ * (Fintype.card P : ℝ) :=
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (Nat.cast_nonneg _))).mp hsq
      exact hnorm_le.trans ((mul_le_mul_of_nonneg_right (hUn_le n)
        (Nat.cast_nonneg _)).trans (le_max_right _ _))
    obtain ⟨B, _, hB_le⟩ := hbound
    have hcomp_box : IsCompact (Set.univ.pi fun _ : ↥S ↦
        Metric.closedBall (0 : Matrix.SymmFrobenius P) B) :=
      isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _
    obtain ⟨L_sub, -, φ, hφ_strict, hL_lim⟩ := hcomp_box.tendsto_subseq
      (fun n (r : ↥S) _ ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hB_le r n)
    let L : σ → Matrix.SymmFrobenius P := fun r ↦ if hr : r ∈ S then L_sub ⟨r, hr⟩ else 0
    have hLr_lim : ∀ r ∈ S, Tendsto (fun n ↦ U_part_eps r (εn (φ n))) atTop (𝓝 (L r)) := by
      intro r hr
      simpa only [L, hr, ↓reduceDIte, Function.comp_def] using
        ((continuous_apply ⟨r, hr⟩).tendsto L_sub).comp hL_lim
    have hL_face : ∀ r ∈ S, L r ∈ faceCpCone τ J_part r := by
      intro r hr
      have hex_car : ∀ n : ℕ, ∃ (β : Fin N → ℝ) (v : Fin N → P → ℝ),
          (∀ m, 0 ≤ β m) ∧ (∀ m, v m ∈ Optimization.piStdSimplex P) ∧
          U_part_eps r (εn (φ n)) = ∑ m : Fin N, β m • rankOneSymm (v m) := fun n ↦ by
        refine mem_cpCone_iff_exists_fin_sum_piStdSimplex.mp ?_
        simp only [U_part_eps, hεn_in3 (φ n), ↓reduceDIte]
        exact hU_eps_cp ⟨εn (φ n), hεn_in3 (φ n)⟩ r hr
      choose βn vn hβn_nn hvn_simp hU_car using hex_car
      let Bβ : ℝ := (Fintype.card P : ℝ) ^ 2 * B
      have hβn_le : ∀ (n : ℕ) (m : Fin N), βn n m ≤ Bβ := fun n m ↦ by
        have htr_eq : (U_part_eps r (εn (φ n))).toMatrix.trace =
            ∑ m' : Fin N, βn n m' * (vn n m' ⬝ᵥ vn n m') := by
          rw [hU_car n, map_sum, Matrix.trace_sum]
          refine Finset.sum_congr rfl fun m' _ ↦ ?_
          rw [map_smul, Matrix.trace_smul, trace_toMatrix_rankOneSymm, smul_eq_mul]
        have htr_le : (U_part_eps r (εn (φ n))).toMatrix.trace ≤ (Fintype.card P : ℝ) * B := by
          simp only [Matrix.trace, Matrix.diag]
          calc ∑ i : P, (U_part_eps r (εn (φ n))).toMatrix i i
            _ ≤ ∑ _ : P, B := Finset.sum_le_sum fun i _ ↦
                ((le_abs_self _).trans (abs_toMatrix_apply_le_norm _ i i)).trans
                  (hB_le ⟨r, hr⟩ (φ n))
            _ = (Fintype.card P : ℝ) * B := by simp [Finset.sum_const, nsmul_eq_mul]
        have hterm_le : βn n m * (Fintype.card P : ℝ)⁻¹ ≤
            ∑ m' : Fin N, βn n m' * (vn n m' ⬝ᵥ vn n m') := by
          calc βn n m * (Fintype.card P : ℝ)⁻¹
            _ ≤ βn n m * (vn n m ⬝ᵥ vn n m) :=
                mul_le_mul_of_nonneg_left
                  (Optimization.inv_card_le_dotProduct_self_of_mem_piStdSimplex
                    (hvn_simp n m))
                  (hβn_nn n m)
            _ ≤ ∑ m' : Fin N, βn n m' * (vn n m' ⬝ᵥ vn n m') :=
                Finset.single_le_sum (fun m' _ ↦ mul_nonneg (hβn_nn n m')
                  (Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _)) (Finset.mem_univ m)
        have hcard_pos : (0 : ℝ) < (Fintype.card P : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
        calc βn n m = (βn n m * (Fintype.card P : ℝ)⁻¹) * (Fintype.card P : ℝ) := by
              field_simp [hcard_pos.ne']
          _ ≤ ((Fintype.card P : ℝ) * B) * (Fintype.card P : ℝ) :=
              mul_le_mul_of_nonneg_right (hterm_le.trans (htr_eq ▸ htr_le)) hcard_pos.le
          _ = Bβ := by dsimp only [Bβ]; ring
      let K_prod := Set.pi Set.univ (fun _ : Fin N ↦ Set.Icc (0 : ℝ) Bβ) ×ˢ
        Set.pi Set.univ (fun _ : Fin N ↦ Optimization.piStdSimplex P)
      have hK_comp : IsCompact K_prod :=
        (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
          (isCompact_univ_pi fun _ ↦ Optimization.isCompact_piStdSimplex)
      obtain ⟨⟨βStar, vStar⟩, hStar_mem, ψ, hψ_strict, hStar_lim⟩ :=
        hK_comp.tendsto_subseq (x := fun n ↦ (βn n, vn n))
          (fun n ↦ ⟨fun m _ ↦ ⟨hβn_nn n m, hβn_le n m⟩, fun m _ ↦ hvn_simp n m⟩)
      have hβ_lim : ∀ m : Fin N, Tendsto (fun n ↦ βn (ψ n) m) atTop (𝓝 (βStar m)) := fun m ↦
        ((continuous_apply m).tendsto βStar).comp (continuous_fst.tendsto _ |>.comp hStar_lim)
      have hv_lim : ∀ m : Fin N, Tendsto (fun n ↦ vn (ψ n) m) atTop (𝓝 (vStar m)) := fun m ↦
        ((continuous_apply m).tendsto vStar).comp (continuous_snd.tendsto _ |>.comp hStar_lim)
      have hLr_eq : L r = ∑ m : Fin N, βStar m • rankOneSymm (vStar m) := by
        have hsum_lim : Tendsto (fun n ↦ ∑ m : Fin N, βn (ψ n) m • rankOneSymm (vn (ψ n) m))
            atTop (𝓝 (∑ m : Fin N, βStar m • rankOneSymm (vStar m))) := by
          refine Finset.induction_on (Finset.univ : Finset (Fin N)) (by simp) fun a s ha ih ↦ ?_
          have ha_lim : Tendsto (fun n ↦ βn (ψ n) a • rankOneSymm (vn (ψ n) a))
              atTop (𝓝 (βStar a • rankOneSymm (vStar a))) :=
            (hβ_lim a).smul ((continuous_rankOneSymm.tendsto (vStar a)).comp (hv_lim a))
          simpa [Finset.sum_insert ha] using ha_lim.add ih
        have hsub_lim : Tendsto (fun n ↦ U_part_eps r (εn (φ (ψ n)))) atTop (𝓝 (L r)) :=
          (hLr_lim r hr).comp hψ_strict.tendsto_atTop
        simp_rw [hU_car] at hsub_lim
        exact tendsto_nhds_unique hsub_lim hsum_lim
      rw [hLr_eq]
      refine Submodule.sum_mem (faceCpCone τ J_part r) fun m _ ↦ ?_
      have hβm_nn : 0 ≤ βStar m := (hStar_mem.1 m (Set.mem_univ m)).1
      rcases eq_or_lt_of_le hβm_nn with hβ0 | hβpos
      · simp [← hβ0]
      · refine (faceCpCone τ J_part r).smul_mem hβm_nn ?_
        have hvm_simp : vStar m ∈ Optimization.piStdSimplex P := hStar_mem.2 m (Set.mem_univ m)
        have hev_β : ∀ᶠ n in atTop, 0 < βn (ψ n) m :=
          (hβ_lim m).eventually (Ioi_mem_nhds hβpos)
        have hX_sub : Tendsto (fun n ↦ X (εn (φ (ψ n)))) atTop (𝓝 X₀) :=
          hX.comp (hεn_lim.comp (hφ_strict.comp hψ_strict).tendsto_atTop)
        have hquad_zero : ∀ n : ℕ, 0 < βn (ψ n) m →
            vn (ψ n) m ⬝ᵥ ((X (εn (φ (ψ n)))).toMatrix *ᵥ vn (ψ n) m) = 0 := by
          intro n hβn_pos
          let k_idx := φ (ψ n)
          have hk_in1 : εn k_idx ∈ Set.Icc (0 : ℝ) ε₁ :=
            ⟨(hεn_in3 k_idx).1, (hεn_in3 k_idx).2.trans (hε₃_le.trans (min_le_left _ _))⟩
          have hcomp_n := hcomp_Icc (εn k_idx) hk_in1
          have hsum_inner : ∑ q ∈ S, inner ℝ (X (εn k_idx)) (U_part_eps q (εn k_idx)) = 0 := by
            have heq := hU_eps_sum ⟨εn k_idx, hεn_in3 k_idx⟩
            have hrew : ∀ q ∈ S, U_part_eps q (εn k_idx) = U_eps ⟨εn k_idx, hεn_in3 k_idx⟩ q :=
              fun q _ ↦ by simp only [U_part_eps, hεn_in3 k_idx, ↓reduceDIte]
            rw [← inner_sum, Finset.sum_congr rfl hrew, ← heq, hcomp_n.2.2]
          have hnn_inner : ∀ q ∈ S, 0 ≤ inner ℝ (X (εn k_idx)) (U_part_eps q (εn k_idx)) := by
            intro q hq
            rw [real_inner_comm]
            have hq_cp : U_part_eps q (εn k_idx) ∈ cpCone P := by
              simp only [U_part_eps, hεn_in3 k_idx, ↓reduceDIte]
              exact hU_eps_cp ⟨εn k_idx, hεn_in3 k_idx⟩ q hq
            exact (innerDual_cpCone P ▸ hcomp_n.1) hq_cp
          have hr_inner : inner ℝ (X (εn k_idx)) (U_part_eps r (εn k_idx)) = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg hnn_inner).mp hsum_inner r hr
          rw [hU_car (ψ n), inner_sum] at hr_inner
          have hnn_term : ∀ m' ∈ (Finset.univ : Finset (Fin N)),
              0 ≤ inner ℝ (X (εn k_idx)) (βn (ψ n) m' • rankOneSymm (vn (ψ n) m')) := by
            intro m' _
            rw [inner_smul_right, inner_rankOneSymm_right]
            exact mul_nonneg (hβn_nn (ψ n) m') (hcomp_n.1 _ (hvn_simp (ψ n) m').1)
          have hm_inner :=
            (Finset.sum_eq_zero_iff_of_nonneg hnn_term).mp hr_inner m (Finset.mem_univ m)
          rw [inner_smul_right, inner_rankOneSymm_right] at hm_inner
          exact (mul_eq_zero.mp hm_inner).resolve_left hβn_pos.ne'
        have hvm_quad : vStar m ⬝ᵥ (X₀.toMatrix *ᵥ vStar m) = 0 := by
          have hql := tendsto_quadForm_of_tendsto hX_sub (hv_lim m)
          refine tendsto_nhds_unique hql (tendsto_const_nhds.congr' ?_)
          exact hev_β.mono fun n hn ↦ (hquad_zero n hn).symm
        have hvm_zero : vStar m ∈ normZeroSet X₀ := ⟨hvm_simp, hvm_quad⟩
        have hvm_supp : vecSupp (vStar m) ⊆ activeSupport τ J_part r := by
          intro k hk
          by_contra hk_not
          have hdiag_zero : ∀ n : ℕ, 0 < βn (ψ n) m → vn (ψ n) m k = 0 := by
            intro n hβn_pos
            let k_idx := φ (ψ n)
            have hvan : (U_part_eps r (εn k_idx)).toMatrix k k = 0 := by
              simp only [U_part_eps, hεn_in3 k_idx, ↓reduceDIte]
              exact hU_eps_vanish ⟨εn k_idx, hεn_in3 k_idx⟩ r hr k hk_not k
            rw [hU_car (ψ n), map_sum, Matrix.sum_apply] at hvan
            have hnn_d : ∀ m' ∈ (Finset.univ : Finset (Fin N)),
                0 ≤ (βn (ψ n) m' • rankOneSymm (vn (ψ n) m')).toMatrix k k := fun m' _ ↦ by
              simp only [map_smul, Matrix.smul_apply, toMatrix_rankOneSymm_apply, smul_eq_mul]
              exact mul_nonneg (hβn_nn (ψ n) m') (mul_self_nonneg _)
            have hm_d := (Finset.sum_eq_zero_iff_of_nonneg hnn_d).mp hvan m (Finset.mem_univ m)
            simp only [map_smul, Matrix.smul_apply, toMatrix_rankOneSymm_apply,
              smul_eq_mul] at hm_d
            exact mul_self_eq_zero.mp ((mul_eq_zero.mp hm_d).resolve_left hβn_pos.ne')
          have hvk_lim : Tendsto (fun n ↦ vn (ψ n) m k) atTop (𝓝 (vStar m k)) :=
            ((continuous_apply k).tendsto (vStar m)).comp (hv_lim m)
          have hvk0 : vStar m k = 0 :=
            tendsto_nhds_unique hvk_lim (tendsto_const_nhds.congr' (hev_β.mono fun n hn ↦
              (hdiag_zero n hn).symm))
          exact (notMem_vecSupp_iff.mpr hvk0) hk
        have hvm_face : vStar m ∈ normZeroFace τ J_part r :=
          (mem_normZeroFace_iff_vecSupp_subset_activeSupport hX₀ hJ hmax hexact
            hvm_zero hr).mpr hvm_supp
        exact Submodule.subset_span ⟨vStar m, hvm_face, rfl⟩
    have hL_sum : U₀ = ∑ r ∈ S, L r := by
      have hsum_lim :
          Tendsto (fun n ↦ ∑ r ∈ S, U_part_eps r (εn (φ n))) atTop (𝓝 (∑ r ∈ S, L r)) := by
        have hgen : ∀ S' : Finset σ,
            (∀ r ∈ S', Tendsto (fun n ↦ U_part_eps r (εn (φ n))) atTop (𝓝 (L r))) →
            Tendsto (fun n ↦ ∑ r ∈ S', U_part_eps r (εn (φ n))) atTop (𝓝 (∑ r ∈ S', L r)) := by
          intro S'
          refine Finset.induction_on S' (fun _ ↦ by simp) fun a s ha ih hsub ↦ ?_
          simpa [Finset.sum_insert ha] using (hsub a (Finset.mem_insert_self a s)).add
            (ih fun r hr ↦ hsub r (Finset.mem_insert_of_mem hr))
        exact hgen S hLr_lim
      have hU_sub : Tendsto (fun n ↦ U (εn (φ n))) atTop (𝓝 U₀) :=
        hU_lim.comp hφ_strict.tendsto_atTop
      have hrew : (fun n ↦ ∑ r ∈ S, U_part_eps r (εn (φ n))) = fun n ↦ U (εn (φ n)) := by
        ext n
        have h1 : ∀ r ∈ S, U_part_eps r (εn (φ n)) = U_eps ⟨εn (φ n), hεn_in3 (φ n)⟩ r :=
          fun r _ ↦ by simp only [U_part_eps, hεn_in3 (φ n), ↓reduceDIte]
        rw [Finset.sum_congr rfl h1, ← hU_eps_sum ⟨εn (φ n), hεn_in3 (φ n)⟩]
      rw [hrew] at hsum_lim
      exact tendsto_nhds_unique hU_sub hsum_lim
    have hLs_eq : L s = U₀_part s := hUp_uniq L hL_face hL_sum s hs
    have hdist_lim : Tendsto (fun n ↦ dist (U_part_eps s (εn (φ n))) (U₀_part s)) atTop (𝓝 0) := by
      rw [← hLs_eq]
      exact tendsto_iff_dist_tendsto_zero.mp (hLr_lim s hs)
    obtain ⟨n, hn⟩ := (hdist_lim.eventually (Iio_mem_nhds hδ)).exists
    linarith [hεn_far (φ n)]
  let W : ∀ s : σ, ℝ → Matrix.SymmFrobenius ↥(activeSupport τ J_part s) := fun s ε ↦
    principalSubmatrix (activeSupport τ J_part s) (U_part_eps s ε)
  have hW_lim : ∀ s ∈ S, Tendsto (W s) (𝓝[≥] (0 : ℝ))
      (𝓝 (principalSubmatrix (activeSupport τ J_part s) (U₀_part s))) := fun s hs ↦
    ((principalSubmatrix (activeSupport τ J_part s)).toContinuousLinearMap.continuous.tendsto
      _).comp (hU_part_lim s hs)
  have hex_eps_s : ∀ s ∈ S, ∃ ε_s > 0, ε_s ≤ ε₃ ∧
      ∃ (N_s : ℕ) (M_s : ℝ → Matrix ↥(activeSupport τ J_part s) (Fin N_s) ℝ),
        0 < N_s ∧ ∀ ε ∈ Set.Icc (0 : ℝ) ε_s,
          (W s ε).toMatrix = M_s ε * (M_s ε)ᵀ ∧ ∀ k j, 0 < M_s ε k j := by
    intro s hs
    obtain ⟨⟨n₀, M₀, hn₀, hW₀_fac, hM₀_pos⟩, -, -, -⟩ := hPA_ii_iii s hs
    have hW_psd : ∀ ε ∈ Set.Icc (0 : ℝ) ε₃,
        W s ε ∈ ProperCone.psdCone ↥(activeSupport τ J_part s) := by
      intro ε hε
      apply cpCone_le_psdCone
      apply principalSubmatrix_mem_cpCone
      simp only [U_part_eps, hε, ↓reduceDIte]
      exact hU_eps_cp ⟨ε, hε⟩ s hs
    obtain ⟨ε_s, hε_s_pos, hε_s_le, M_s, -, hM_s⟩ :=
      proposition_P_F hn₀ hW₀_fac hM₀_pos (hW_lim s hs) hε₃_pos hW_psd
    exact ⟨ε_s, hε_s_pos, hε_s_le, max n₀ (Fintype.card ↥(activeSupport τ J_part s)), M_s,
      lt_of_lt_of_le hn₀ (le_max_left _ _), hM_s⟩
  choose ε_s hε_s_pos hε_s_le N_s M_s hN_s_pos hM_s using fun s : ↥S ↦ hex_eps_s s.1 s.2
  let ε₀ : ℝ := S.attach.inf' (Finset.attach_nonempty_iff.mpr hmax.1.1) ε_s
  have hε₀_pos : 0 < ε₀ := (Finset.lt_inf'_iff _).mpr fun s _ ↦ hε_s_pos s
  refine ⟨ε₀, hε₀_pos, W, fun ε hε ↦ ⟨fun s hs ↦ ?_, ?_⟩⟩
  · have hε_in_s : ε ∈ Set.Icc (0 : ℝ) (ε_s ⟨s, hs⟩) :=
      ⟨hε.1, hε.2.trans (Finset.inf'_le ε_s (Finset.mem_attach S ⟨s, hs⟩))⟩
    have hε_in3 : ε ∈ Set.Icc (0 : ℝ) ε₃ :=
      ⟨hε.1, hε_in_s.2.trans (hε_s_le ⟨s, hs⟩)⟩
    have hε_in1 : ε ∈ Set.Icc (0 : ℝ) ε₁ :=
      ⟨hε.1, hε_in3.2.trans (hε₃_le.trans (min_le_left _ _))⟩
    have hcomp_ε := hcomp_Icc ε hε_in1
    let Xs := principalSubmatrix (activeSupport τ J_part s) (X ε)
    have hXs_cop : Xs ∈ copositiveCone ↥(activeSupport τ J_part s) :=
      principalSubmatrix_mem_copositiveCone _ hcomp_ε.1
    have hWs_psd : W s ε ∈ ProperCone.psdCone ↥(activeSupport τ J_part s) := by
      apply cpCone_le_psdCone
      apply principalSubmatrix_mem_cpCone
      simp only [U_part_eps, hε_in3, ↓reduceDIte]
      exact hU_eps_cp ⟨ε, hε_in3⟩ s hs
    have hU_ext : zeroExtendSubmatrix (activeSupport τ J_part s) (W s ε) = U_part_eps s ε := by
      apply zeroExtendSubmatrix_principalSubmatrix_of_vanishes
      intro k hk q
      simp only [U_part_eps, hε_in3, ↓reduceDIte]
      exact hU_eps_vanish ⟨ε, hε_in3⟩ s hs k hk q
    have hinner_s : inner ℝ Xs (W s ε) = 0 := by
      rw [← inner_zeroExtendSubmatrix_left, hU_ext]
      have hsum_inner : ∑ r ∈ S, inner ℝ (X ε) (U_part_eps r ε) = 0 := by
        have h1 : ∀ r ∈ S, U_part_eps r ε = U_eps ⟨ε, hε_in3⟩ r := fun r _ ↦ by
          simp only [U_part_eps, hε_in3, ↓reduceDIte]
        rw [← inner_sum, Finset.sum_congr rfl h1, ← hU_eps_sum ⟨ε, hε_in3⟩, hcomp_ε.2.2]
      have hnn_inner : ∀ r ∈ S, 0 ≤ inner ℝ (X ε) (U_part_eps r ε) := fun r hr ↦ by
        rw [real_inner_comm]
        have hr_cp : U_part_eps r ε ∈ cpCone P := by
          simp only [U_part_eps, hε_in3, ↓reduceDIte]
          exact hU_eps_cp ⟨ε, hε_in3⟩ r hr
        exact (innerDual_cpCone P ▸ hcomp_ε.1) hr_cp
      exact (Finset.sum_eq_zero_iff_of_nonneg hnn_inner).mp hsum_inner s hs
    obtain ⟨hWs_fac, hMs_pos⟩ := hM_s ⟨s, hs⟩ ε hε_in_s
    have hcols := (inner_eq_zero_iff_forall_col_quadForm_eq_zero hXs_cop
      (fun k j ↦ (hMs_pos k j).le) hWs_fac).mp hinner_s
    let j₀ : Fin (N_s ⟨s, hs⟩) := ⟨0, hN_s_pos ⟨s, hs⟩⟩
    have hXs_psd : Xs ∈ ProperCone.psdCone ↥(activeSupport τ J_part s) :=
      (mem_psdCone_of_mem_copositiveCone_of_pos_quadForm_eq_zero hXs_cop
        (fun k ↦ hMs_pos k j₀) (hcols j₀)).2
    have htr0 : (Xs.toMatrix * (W s ε).toMatrix).trace = 0 := by
      rw [← Matrix.SymmFrobenius.inner_eq_trace_mul]
      exact hinner_s
    have hmul1 : Xs.toMatrix * (W s ε).toMatrix = 0 :=
      ((ProperCone.mem_psdCone_iff.mp hXs_psd).trace_mul_eq_zero_iff
        (ProperCone.mem_psdCone_iff.mp hWs_psd)).mp htr0
    have hmul2 : (W s ε).toMatrix * Xs.toMatrix = 0 :=
      ((ProperCone.mem_psdCone_iff.mp hXs_psd).mul_eq_zero_comm
        (ProperCone.mem_psdCone_iff.mp hWs_psd)).mp hmul1
    rw [hmul1, hmul2, add_zero]
  · have hε_in3 : ε ∈ Set.Icc (0 : ℝ) ε₃ :=
      ⟨hε.1, hε.2.trans ((Finset.inf'_le ε_s (Finset.mem_attach S
        ⟨hmax.1.1.choose, hmax.1.1.choose_spec⟩)).trans (hε_s_le _))⟩
    have hrew : ∀ s ∈ S, zeroExtendSubmatrix (activeSupport τ J_part s) (W s ε) =
        U_eps ⟨ε, hε_in3⟩ s := fun s hs ↦ by
      have h1 : zeroExtendSubmatrix (activeSupport τ J_part s) (W s ε) = U_part_eps s ε := by
        apply zeroExtendSubmatrix_principalSubmatrix_of_vanishes
        intro k hk q
        simp only [U_part_eps, hε_in3, ↓reduceDIte]
        exact hU_eps_vanish ⟨ε, hε_in3⟩ s hs k hk q
      rw [h1]
      simp only [U_part_eps, hε_in3, ↓reduceDIte]
    rw [Finset.sum_congr rfl hrew, ← hU_eps_sum ⟨ε, hε_in3⟩]

/-- **Theorem 4.1 (`\label{PP3Z}`, neighborhood form)**: under the hypotheses of `theorem_PP3Z`,
there exists $\varepsilon_0 > 0$ such that every pair $(X, U) \in \mathbb{C}(\mathcal{COP}(p))$
with $\mathrm{dist}((X, U), (X^0, U^0)) \le \varepsilon_0$ admits symmetric block matrices
$W(s) \in \mathbb{S}(p(s))$ ($s \in S$) satisfying $\mathcal{A}(X, s) W(s) + W(s)
\mathcal{A}(X, s) = 0$ for all $s \in S$ and $U = \sum_{s \in S} \mathcal{B}(W(s), s)$. -/
theorem theorem_PP3Z_nhds {P ι σ : Type*} [Fintype P] [LinearOrder ι]
    {X₀ U₀ : Matrix.SymmFrobenius P} (hXU₀ : (X₀, U₀) ∈ copositiveComplementaritySet P)
    (hne : (normZeroSet X₀).Nonempty) {J : Finset ι} {τ : ι → P → ℝ}
    (hJ : IsZeroVertexIndexing X₀ J τ) {S : Finset σ} {J_part : σ → Finset ι}
    (hmax : IsMaximalZeroCover X₀ J τ S J_part) (hdual : IsDualStrictlyComplementary X₀ U₀)
    (hind : IsFaceSpanIndependent τ S J_part)
    (hexact : IsExactZeroAnnihilator X₀ τ S J_part) :
    ∃ ε₀ > 0, ∀ X U : Matrix.SymmFrobenius P,
      dist (X, U) (X₀, U₀) ≤ ε₀ → (X, U) ∈ copositiveComplementaritySet P →
      ∃ W : ∀ s : σ, Matrix.SymmFrobenius ↥(activeSupport τ J_part s),
        (∀ s ∈ S,
          (principalSubmatrix (activeSupport τ J_part s) X).toMatrix * (W s).toMatrix +
          (W s).toMatrix * (principalSubmatrix (activeSupport τ J_part s) X).toMatrix = 0) ∧
        U = ∑ s ∈ S, zeroExtendSubmatrix (activeSupport τ J_part s) (W s) := by
  by_contra! hno
  choose Xn Un hdist_n hcomp_n hnot_W using fun n : ℕ ↦
    hno (1 / ((n : ℝ) + 1)) (by positivity)
  let Xcurve : ℝ → Matrix.SymmFrobenius P := fun ε ↦
    if ε ≤ 0 then X₀ else Xn (Nat.floor (1 / ε))
  let Ucurve : ℝ → Matrix.SymmFrobenius P := fun ε ↦
    if ε ≤ 0 then U₀ else Un (Nat.floor (1 / ε))
  have hcomp_curve : ∀ᶠ ε in 𝓝[≥] (0 : ℝ),
      (Xcurve ε, Ucurve ε) ∈ copositiveComplementaritySet P := by
    refine Eventually.of_forall fun ε ↦ ?_
    dsimp only [Xcurve, Ucurve]
    split_ifs with hε
    · exact hXU₀
    · exact hcomp_n _
  have hcurve_lim : Tendsto (fun ε ↦ (Xcurve ε, Ucurve ε)) (𝓝[≥] (0 : ℝ)) (𝓝 (X₀, U₀)) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    refine ⟨1 / ((N : ℝ) + 1), by positivity, fun ε hε_nonneg hε_lt ↦ ?_⟩
    rw [Set.mem_Ici] at hε_nonneg
    rcases eq_or_lt_of_le hε_nonneg with rfl | hε_pos
    · simp [Xcurve, Ucurve, hδ]
    · have hnot_le : ¬ (ε ≤ 0) := not_le.mpr hε_pos
      simp only [Xcurve, Ucurve, hnot_le, ↓reduceIte]
      rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos] at hε_lt
      have hfloor_ge : N ≤ Nat.floor (1 / ε) := by
        rw [Nat.le_floor_iff (by positivity)]
        have hlt1 : ε * ((N : ℝ) + 1) < 1 := (lt_div_iff₀ (by positivity)).mp hε_lt
        have h1 : (N : ℝ) + 1 ≤ 1 / ε := (le_div_iff₀ hε_pos).mpr (by linarith)
        linarith
      have hdist_le : dist (Xn (Nat.floor (1 / ε)), Un (Nat.floor (1 / ε))) (X₀, U₀) ≤
          1 / ((Nat.floor (1 / ε) : ℝ) + 1) := hdist_n _
      have hcast_le : (N : ℝ) ≤ (Nat.floor (1 / ε) : ℝ) := Nat.cast_le.mpr hfloor_ge
      have hsmall : 1 / ((Nat.floor (1 / ε) : ℝ) + 1) < δ := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 : 1 < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
        nlinarith
      exact hdist_le.trans_lt hsmall
  obtain ⟨ε₀, hε₀_pos, W, hW⟩ := theorem_PP3Z hne hJ hmax hdual hind hexact hcomp_curve
    (continuous_fst.tendsto _ |>.comp hcurve_lim)
    (continuous_snd.tendsto _ |>.comp hcurve_lim)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε₀)
  let εN : ℝ := 1 / ((N : ℝ) + 1)
  have hεN_pos : 0 < εN := by positivity
  have hεN_le : εN ≤ ε₀ := by
    dsimp only [εN]
    rw [div_le_iff₀ (by positivity)]
    have h1 : 1 < (N : ℝ) * ε₀ := (div_lt_iff₀ hε₀_pos).mp hN
    nlinarith
  have hfloor_N : Nat.floor (1 / εN) = N + 1 := by
    have hinv : 1 / εN = ((N + 1 : ℕ) : ℝ) := by
      dsimp only [εN]
      rw [one_div_one_div, Nat.cast_add, Nat.cast_one]
    rw [hinv, Nat.floor_natCast]
  obtain ⟨hW1, hW2⟩ := hW εN ⟨hεN_pos.le, hεN_le⟩
  have hnot_leN : ¬ (εN ≤ 0) := not_le.mpr hεN_pos
  simp only [Xcurve, Ucurve, hnot_leN, ↓reduceIte, hfloor_N] at hW1 hW2
  exact hnot_W (N + 1) (fun s ↦ W s εN) hW1 hW2

end TheoremPP3Z

end Papers.arxiv_2404_17375
