module

public import Papers.arxiv_2408_14327.DensityContractionRates
public import Papers.arxiv_2408_14327.InverseBound

import Mathlib.Analysis.Convex.Topology

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunrit Chakraborty, Rayleigh Lei, XuanLong
   Nguyen, "Learning Topic Hierarchies by Tree-Directed Latent Variable Models",
   arXiv:2408.14327v1, https://arxiv.org/abs/2408.14327v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# Union Hausdorff Equivalence and Parameter Posterior Contraction Rates

Formalizes Section 5.2 (`thm :parameter contraction rate`, `body.tex:548-558`) and Appendix C.1
(`lemma: union Hausdorff identifies polytopes`, `lemma: tree-directed and union equivalence`,
`appendix.tex:383-426`) of `arXiv:2408.14327` under standard Lean axioms:
1. **Lemma C.1 (`unionHausdorff_eq_zero_imp_polytopes_eq`)**: under Assumption `(A1')` on at least
   one of `ρ, ρ'`, `unionHausdorff T ρ ρ' = 0` identifies the component polytopes up to a
   permutation `σ : Equiv.Perm T.Leaf`, so `treeHausdorff T ρ ρ' = 0`.
2. **Lemma C.2 (`tendsto_unionHausdorff_of_tendsto_treeHausdorff`,
   `tendsto_treeHausdorff_of_tendsto_unionHausdorff`)**: sequential convergence in `treeHausdorff`
   always implies convergence in `unionHausdorff`, and the converse holds whenever the limit topic
   map `ρ₀` satisfies `(A1')`.
3. **Theorem 5 (`parameter_contraction_rate`)**: combining the density contraction rate
   (Theorem 3(b)) and the total variation inverse bound (Theorem 4), the posterior contracts around
   `ωstar.topicMap` in `unionHausdorff` at rate
   `[log (m ∨ n) * (1/m + 1/n)] ^ (1 / (2 * (max 1 α₀ * J - 1)))` whenever `m, n → ∞` with
   `log n / m → 0` and `2 ≤ J`.

## Source correspondence
- `body.tex`: Section 5.2 (`thm :parameter contraction rate`, `body.tex:548-558`).
- `appendix.tex`: Section C.1 (`lemma: union Hausdorff identifies polytopes`,
  `appendix.tex:384-390`; `lemma: tree-directed and union equivalence`, `appendix.tex:404-412`),
  Section C.2.3 (`appendix.tex:506-523`).

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2408_14327

open Filter InformationTheory MeasureTheory ProbabilityTheory Convexity
open scoped ENNReal NNReal Topology

/-! ### 1. Appendix C.1: Union Hausdorff Identifies Component Polytopes (Lemma C.1) -/

section LemmaC1

private lemma convex_not_subset_biUnion_affine {E ι : Type*}
    [AddCommGroup E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) (hne : S.Nonempty)
    (F : Finset ι) (A : ι → AffineSubspace ℝ E)
    (hnot : ∀ i ∈ F, ¬ affineSpan ℝ S ≤ A i) :
    ∃ x ∈ S, ∀ i ∈ F, x ∉ A i := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, hx, fun _ hi ↦ absurd hi (Finset.notMem_empty _)⟩
  | @insert i₀ F' hi₀ ih =>
    obtain ⟨x, hxS, hxF⟩ := ih fun i hi ↦ hnot i (Finset.mem_insert_of_mem hi)
    by_cases hx0 : x ∈ A i₀
    · have hex : ∃ z ∈ S, z ∉ A i₀ := by
        by_contra hall
        push Not at hall
        exact hnot i₀ (Finset.mem_insert_self i₀ F') (affineSpan_le.mpr hall)
      obtain ⟨z, hzS, hz0⟩ := hex
      let γ : ℝ → E := fun t ↦ (1 - t) • x + t • z
      have hγ_mem : ∀ t ∈ Set.Ioc (0 : ℝ) 1, γ t ∈ S := fun t ht ↦
        hS hxS hzS (by linarith [ht.1, ht.2]) ht.1.le (by ring)
      have hγ_diff (t : ℝ) : γ t -ᵥ x = t • (z -ᵥ x) := by
        simp only [γ, vsub_eq_sub, sub_smul, one_smul, smul_sub]
        abel
      have hγ_not0 : ∀ t ∈ Set.Ioc (0 : ℝ) 1, γ t ∉ A i₀ := fun t ht hmem ↦ by
        have hdir : t • (z -ᵥ x) ∈ (A i₀).direction :=
          hγ_diff t ▸ AffineSubspace.vsub_mem_direction hmem hx0
        have hdir' : z -ᵥ x ∈ (A i₀).direction := by
          have := (A i₀).direction.smul_mem t⁻¹ hdir
          rwa [smul_smul, inv_mul_cancel₀ ht.1.ne', one_smul] at this
        exact hz0 (by simpa using AffineSubspace.vadd_mem_of_mem_direction hdir' hx0)
      have hsub : ∀ i ∈ F', ({t : ℝ | γ t ∈ A i}).Subsingleton := fun i hi t₁ ht₁ t₂ ht₂ ↦ by
        by_contra hne_t
        have hdiff_mem : γ t₂ -ᵥ γ t₁ ∈ (A i).direction :=
          AffineSubspace.vsub_mem_direction ht₂ ht₁
        have hdiff_eq : γ t₂ -ᵥ γ t₁ = (t₂ - t₁) • (z -ᵥ x) := by
          simp only [γ, vsub_eq_sub, sub_smul, one_smul, smul_sub]
          abel
        have hdir : z -ᵥ x ∈ (A i).direction := by
          have := (A i).direction.smul_mem (t₂ - t₁)⁻¹ (hdiff_eq ▸ hdiff_mem)
          rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm hne_t)), one_smul] at this
        have hx_mem : (-t₁) • (z -ᵥ x) +ᵥ γ t₁ ∈ A i :=
          AffineSubspace.vadd_mem_of_mem_direction ((A i).direction.smul_mem (-t₁) hdir) ht₁
        have hx_eq : (-t₁) • (z -ᵥ x) +ᵥ γ t₁ = x := by
          simp only [γ, vadd_eq_add, vsub_eq_sub, sub_smul, one_smul, smul_sub, neg_smul]
          abel
        exact hxF i hi (hx_eq ▸ hx_mem)
      let bad : Set ℝ := ⋃ i ∈ F', {t : ℝ | γ t ∈ A i}
      have hbad_fin : bad.Finite :=
        F'.finite_toSet.biUnion fun i hi ↦ (hsub i hi).finite
      have hgood : (Set.Ioc (0 : ℝ) 1 \ bad).Nonempty :=
        ((Set.Ioc_infinite zero_lt_one).sdiff hbad_fin).nonempty
      obtain ⟨t, htI, htbad⟩ := hgood
      refine ⟨γ t, hγ_mem t htI, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact hγ_not0 t htI
      · exact fun hmem ↦ htbad (Set.mem_biUnion hi' hmem)
    · refine ⟨x, hxS, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact hx0
      · exact hxF i hi'

private noncomputable def rawComponentPolytope {K V : ℕ} (T : DRT (Fin K))
    (f : Fin K → EuclideanSpace ℝ (Fin V)) (l : T.Leaf) : Set (EuclideanSpace ℝ (Fin V)) :=
  convexHull ℝ (f '' (T.pathVertexFinset l.1 : Set (Fin K)))

private lemma rawComponentPolytope_topicMap_eq {K V : ℕ} (T : DRT (Fin K)) (ρ : TopicMap K V)
    (l : T.Leaf) : rawComponentPolytope T (fun u ↦ ρ u) l = componentPolytope T ρ l := by
  rw [rawComponentPolytope, componentPolytope_def]
  congr 1
  ext θ
  simp [mem_componentVertices_iff, T.mem_pathVertexFinset_iff]

private lemma rawComponentPolytope_nonempty {K V : ℕ} (T : DRT (Fin K))
    (f : Fin K → EuclideanSpace ℝ (Fin V)) (l : T.Leaf) :
    (rawComponentPolytope T f l).Nonempty :=
  ⟨f l.1, subset_convexHull ℝ _ ⟨l.1, Finset.mem_coe.mpr
    ((T.mem_pathVertexFinset_iff).mpr (T.self_mem_pathVertexList l.1)), rfl⟩⟩

private lemma isCompact_rawComponentPolytope {K V : ℕ} (T : DRT (Fin K))
    (f : Fin K → EuclideanSpace ℝ (Fin V)) (l : T.Leaf) :
    IsCompact (rawComponentPolytope T f l) :=
  ((T.pathVertexFinset l.1).finite_toSet.image f).isCompact_convexHull (𝕜 := ℝ)

private lemma convex_rawComponentPolytope {K V : ℕ} (T : DRT (Fin K))
    (f : Fin K → EuclideanSpace ℝ (Fin V)) (l : T.Leaf) :
    Convex ℝ (rawComponentPolytope T f l) :=
  convex_convexHull ℝ _

private lemma assumpA1'_not_le {K V : ℕ} {T : DRT (Fin K)} {ρ : TopicMap K V}
    (hA1' : AssumpA1' T ρ) {l₁ l₂ : T.Leaf} (hne : l₁ ≠ l₂) :
    ¬ affineSpan ℝ (componentPolytope T ρ l₁) ≤ affineSpan ℝ (componentPolytope T ρ l₂) := by
  intro hle
  have hlt := (assumpA1'_iff.mp hA1') hne
  have hinf : affineSpan ℝ (componentPolytope T ρ l₁) ⊓ affineSpan ℝ (componentPolytope T ρ l₂) =
      affineSpan ℝ (componentPolytope T ρ l₁) := inf_of_le_left hle
  rw [hinf] at hlt
  exact (lt_of_lt_of_le hlt (min_le_left _ _)).false

private lemma affineSpan_le_of_ball_inter {V : ℕ} {S : Set (EuclideanSpace ℝ (Fin V))}
    {w : EuclideanSpace ℝ (Fin V)} {r : ℝ} (hr : 0 < r) (hw : w ∈ S) (hS : Convex ℝ S) :
    affineSpan ℝ S ≤ affineSpan ℝ (Metric.ball w r ∩ S) := by
  refine affineSpan_le.mpr fun y hy ↦ ?_
  by_cases hyw : y = w
  · rw [hyw]
    exact subset_affineSpan ℝ _ ⟨Metric.mem_ball_self hr, hw⟩
  · have hnorm : 0 < ‖y - w‖ := norm_sub_pos_iff.mpr hyw
    let t : ℝ := min (1 / 2) (r / (2 * ‖y - w‖))
    have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
    have ht_le1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
    let z : EuclideanSpace ℝ (Fin V) := (1 - t) • w + t • y
    have hz_S : z ∈ S := hS hw hy (by linarith) ht_pos.le (by ring)
    have hz_ball : z ∈ Metric.ball w r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : z - w = t • (y - w) := by
        simp only [z, sub_smul, one_smul, smul_sub]; abel
      rw [hdiff, norm_smul, Real.norm_of_nonneg ht_pos.le]
      calc t * ‖y - w‖ ≤ (r / (2 * ‖y - w‖)) * ‖y - w‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hnorm.le
        _ = r / 2 := by field_simp [hnorm.ne']
        _ < r := half_lt_self hr
    have hw_aff : w ∈ affineSpan ℝ (Metric.ball w r ∩ S) :=
      subset_affineSpan ℝ _ ⟨Metric.mem_ball_self hr, hw⟩
    have hz_aff : z ∈ affineSpan ℝ (Metric.ball w r ∩ S) :=
      subset_affineSpan ℝ _ ⟨hz_ball, hz_S⟩
    have hdir : z -ᵥ w ∈ (affineSpan ℝ (Metric.ball w r ∩ S)).direction :=
      AffineSubspace.vsub_mem_direction hz_aff hw_aff
    have hdiff_eq : z -ᵥ w = t • (y -ᵥ w) := by
      simp only [z, vsub_eq_sub, sub_smul, one_smul, smul_sub]; abel
    have hdir' : y -ᵥ w ∈ (affineSpan ℝ (Metric.ball w r ∩ S)).direction := by
      have := (affineSpan ℝ (Metric.ball w r ∩ S)).direction.smul_mem t⁻¹ (hdiff_eq ▸ hdir)
      rwa [smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul] at this
    simpa using AffineSubspace.vadd_mem_of_mem_direction hdir' hw_aff

private lemma rawPolytopes_eq_of_union_eq {K V : ℕ} {T : DRT (Fin K)} {ρ : TopicMap K V}
    (hA1' : AssumpA1' T ρ) (f : Fin K → EuclideanSpace ℝ (Fin V))
    (hunion : (⋃ l : T.Leaf, componentPolytope T ρ l) =
      ⋃ l' : T.Leaf, rawComponentPolytope T f l') :
    ∃ σ : Equiv.Perm T.Leaf, ∀ l : T.Leaf,
      componentPolytope T ρ l = rawComponentPolytope T f (σ l) := by
  classical
  let _ : Fintype T.Leaf := Fintype.ofFinite _
  let A : T.Leaf → AffineSubspace ℝ (EuclideanSpace ℝ (Fin V)) :=
    fun l ↦ affineSpan ℝ (componentPolytope T ρ l)
  have hmem_aff : ∀ l' : T.Leaf, ∃ l : T.Leaf, rawComponentPolytope T f l' ⊆ (A l : Set _) := by
    intro l'
    by_contra hnone
    push Not at hnone
    have hnot : ∀ l ∈ T.leafFinset, ¬ affineSpan ℝ (rawComponentPolytope T f l') ≤ A l :=
      fun l _ hle ↦ hnone l (subset_trans (subset_affineSpan ℝ _) hle)
    obtain ⟨x, hxS', hx_not⟩ := convex_not_subset_biUnion_affine
      (convex_rawComponentPolytope T f l')
        (rawComponentPolytope_nonempty T f l') T.leafFinset A hnot
    have hx_un : x ∈ ⋃ l : T.Leaf, componentPolytope T ρ l :=
      hunion ▸ Set.mem_iUnion.mpr ⟨l', hxS'⟩
    obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hx_un
    exact hx_not l (DRT.mem_leafFinset T l) (subset_affineSpan ℝ _ hl)
  choose g hg using hmem_aff
  have hg_surj : Function.Surjective g := by
    intro l₀
    by_contra hnot_mem
    have hnot_le : ∀ l ∈ T.leafFinset.erase l₀, ¬ affineSpan ℝ (componentPolytope T ρ l₀) ≤ A l :=
      fun l hl ↦ assumpA1'_not_le hA1' (Finset.mem_erase.mp hl).1.symm
    obtain ⟨x, hxS, hx_not⟩ := convex_not_subset_biUnion_affine
      (convex_componentPolytope T ρ l₀) (componentPolytope_nonempty T ρ l₀)
      (T.leafFinset.erase l₀) A hnot_le
    have hx_un : x ∈ ⋃ l' : T.Leaf, rawComponentPolytope T f l' :=
      hunion ▸ Set.mem_iUnion.mpr ⟨l₀, hxS⟩
    obtain ⟨l', hl'⟩ := Set.mem_iUnion.mp hx_un
    have hne_l₀ : g l' ≠ l₀ := fun heq ↦ hnot_mem ⟨l', heq⟩
    exact hx_not (g l') (Finset.mem_erase.mpr ⟨hne_l₀, DRT.mem_leafFinset T _⟩) (hg l' hl')
  let τ : Equiv.Perm T.Leaf := Equiv.ofBijective g (Finite.surjective_iff_bijective.mp hg_surj)
  have hτ_eq : ∀ l', rawComponentPolytope T f l' = componentPolytope T ρ (τ l') := by
    intro l'
    let l := τ l'
    have hsub1 : componentPolytope T ρ l ⊆ rawComponentPolytope T f l' := by
      intro w hw
      by_contra hw_not
      obtain ⟨r, hr_pos, hr_disj⟩ := Metric.isOpen_iff.mp
        (isCompact_rawComponentPolytope T f l').isClosed.isOpen_compl w hw_not
      let B : Set (EuclideanSpace ℝ (Fin V)) := Metric.ball w r ∩ componentPolytope T ρ l
      have hB_conv : Convex ℝ B := (convex_ball w r).inter (convex_componentPolytope T ρ l)
      have hB_ne : B.Nonempty := ⟨w, Metric.mem_ball_self hr_pos, hw⟩
      have hA_le : A l ≤ affineSpan ℝ B :=
        affineSpan_le_of_ball_inter hr_pos hw (convex_componentPolytope T ρ l)
      have hnot_le : ∀ k ∈ T.leafFinset.erase l, ¬ affineSpan ℝ B ≤ A k :=
        fun k hk hle ↦ assumpA1'_not_le hA1' (Finset.mem_erase.mp hk).1.symm (hA_le.trans hle)
      obtain ⟨z, ⟨hz_ball, hz_S⟩, hz_not⟩ :=
        convex_not_subset_biUnion_affine hB_conv hB_ne (T.leafFinset.erase l) A hnot_le
      have hz_un : z ∈ ⋃ j : T.Leaf, rawComponentPolytope T f j :=
        hunion ▸ Set.mem_iUnion.mpr ⟨l, hz_S⟩
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hz_un
      have hj_eq : τ j = l := by
        by_contra hne
        exact hz_not (τ j) (Finset.mem_erase.mpr ⟨hne, DRT.mem_leafFinset T _⟩) (hg j hj)
      have hj' : j = l' := τ.injective hj_eq
      exact hr_disj hz_ball (hj' ▸ hj)
    have hsub2 : rawComponentPolytope T f l' ⊆ componentPolytope T ρ l := by
      intro z hz
      by_contra hz_not
      obtain ⟨r, hr_pos, hr_disj⟩ := Metric.isOpen_iff.mp
        (isCompact_componentPolytope T ρ l).isClosed.isOpen_compl z hz_not
      let B' : Set (EuclideanSpace ℝ (Fin V)) := Metric.ball z r ∩ rawComponentPolytope T f l'
      have hB'_conv : Convex ℝ B' := (convex_ball z r).inter (convex_rawComponentPolytope T f l')
      have hB'_ne : B'.Nonempty := ⟨z, Metric.mem_ball_self hr_pos, hz⟩
      have hA_le : A l ≤ affineSpan ℝ B' := by
        refine affineSpan_le.mpr fun y hy ↦ ?_
        have hy_S' : y ∈ rawComponentPolytope T f l' := hsub1 hy
        by_cases hyz : y = z
        · rw [hyz]; exact subset_affineSpan ℝ _ ⟨Metric.mem_ball_self hr_pos, hz⟩
        · have hnorm : 0 < ‖y - z‖ := norm_sub_pos_iff.mpr hyz
          let t : ℝ := min (1 / 2) (r / (2 * ‖y - z‖))
          have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
          have ht_le1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
          let u : EuclideanSpace ℝ (Fin V) := (1 - t) • z + t • y
          have hu_S' : u ∈ rawComponentPolytope T f l' :=
            (convex_rawComponentPolytope T f l') hz hy_S' (by linarith) ht_pos.le (by ring)
          have hu_ball : u ∈ Metric.ball z r := by
            rw [Metric.mem_ball, dist_eq_norm]
            have hdiff : u - z = t • (y - z) := by
              simp only [u, sub_smul, one_smul, smul_sub]; abel
            rw [hdiff, norm_smul, Real.norm_of_nonneg ht_pos.le]
            calc t * ‖y - z‖ ≤ (r / (2 * ‖y - z‖)) * ‖y - z‖ :=
                  mul_le_mul_of_nonneg_right (min_le_right _ _) hnorm.le
              _ = r / 2 := by field_simp [hnorm.ne']
              _ < r := half_lt_self hr_pos
          have hz_aff : z ∈ affineSpan ℝ B' :=
            subset_affineSpan ℝ _ ⟨Metric.mem_ball_self hr_pos, hz⟩
          have hu_aff : u ∈ affineSpan ℝ B' := subset_affineSpan ℝ _ ⟨hu_ball, hu_S'⟩
          have hdir : u -ᵥ z ∈ (affineSpan ℝ B').direction :=
            AffineSubspace.vsub_mem_direction hu_aff hz_aff
          have hdiff_eq : u -ᵥ z = t • (y -ᵥ z) := by
            simp only [u, vsub_eq_sub, sub_smul, one_smul, smul_sub]; abel
          have hdir' : y -ᵥ z ∈ (affineSpan ℝ B').direction := by
            have := (affineSpan ℝ B').direction.smul_mem t⁻¹ (hdiff_eq ▸ hdir)
            rwa [smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul] at this
          simpa using AffineSubspace.vadd_mem_of_mem_direction hdir' hz_aff
      have hnot_le : ∀ k ∈ T.leafFinset.erase l, ¬ affineSpan ℝ B' ≤ A k :=
        fun k hk hle ↦ assumpA1'_not_le hA1' (Finset.mem_erase.mp hk).1.symm (hA_le.trans hle)
      obtain ⟨u, ⟨hu_ball, hu_S'⟩, hu_not⟩ :=
        convex_not_subset_biUnion_affine hB'_conv hB'_ne (T.leafFinset.erase l) A hnot_le
      have hu_un : u ∈ ⋃ k : T.Leaf, componentPolytope T ρ k :=
        hunion.symm ▸ Set.mem_iUnion.mpr ⟨l', hu_S'⟩
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hu_un
      have hk_eq : k = l := by
        by_contra hne
        exact hu_not k (Finset.mem_erase.mpr ⟨hne, DRT.mem_leafFinset T _⟩)
          (subset_affineSpan ℝ _ hk)
      exact hr_disj hu_ball (hk_eq ▸ hk)
    exact le_antisymm hsub2 hsub1
  exact ⟨τ.symm, fun l ↦ by simpa using (hτ_eq (τ.symm l)).symm⟩

/-- **Lemma C.1 (`lemma: union Hausdorff identifies polytopes`, `appendix.tex:384-390`)**:
if `unionHausdorff T ρ ρ' = 0` and either `ρ` or `ρ'` satisfies Assumption `(A1')`, then the
component polytopes coincide up to a leaf permutation `σ : Equiv.Perm T.Leaf`. -/
theorem unionHausdorff_eq_zero_imp_polytopes_eq {K V : ℕ} {T : DRT (Fin K)}
    {ρ ρ' : TopicMap K V} (hA1' : AssumpA1' T ρ ∨ AssumpA1' T ρ')
    (hd : unionHausdorff T ρ ρ' = 0) :
    ∃ σ : Equiv.Perm T.Leaf, ∀ l : T.Leaf,
      componentPolytope T ρ l = componentPolytope T ρ' (σ l) := by
  have hed : Metric.hausdorffEDist (unionTopicPolytopes T ρ) (unionTopicPolytopes T ρ') ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      (by obtain ⟨l⟩ := T.leaf_nonempty
          obtain ⟨x, hx⟩ := componentPolytope_nonempty T ρ l
          exact ⟨x, (mem_unionTopicPolytopes_iff T ρ).mpr ⟨l, hx⟩⟩)
      (by obtain ⟨l⟩ := T.leaf_nonempty
          obtain ⟨x, hx⟩ := componentPolytope_nonempty T ρ' l
          exact ⟨x, (mem_unionTopicPolytopes_iff T ρ').mpr ⟨l, hx⟩⟩)
      (isCompact_unionTopicPolytopes T ρ).isBounded (isCompact_unionTopicPolytopes T ρ').isBounded
  have hunion : unionTopicPolytopes T ρ = unionTopicPolytopes T ρ' :=
    ((isCompact_unionTopicPolytopes T ρ).isClosed.hausdorffDist_zero_iff_eq
      (isCompact_unionTopicPolytopes T ρ').isClosed hed).mp (unionHausdorff_def T ρ ρ' ▸ hd)
  have hunion_iUnion :
      (⋃ l : T.Leaf, componentPolytope T ρ l) = ⋃ l' : T.Leaf, componentPolytope T ρ' l' := by
    ext x
    have h1 := mem_unionTopicPolytopes_iff T ρ (η := x)
    have h2 := mem_unionTopicPolytopes_iff T ρ' (η := x)
    rw [← Set.mem_iUnion] at h1 h2
    rw [← h1, ← h2, hunion]
  rcases hA1' with hρ | hρ'
  · obtain ⟨σ, hσ⟩ := rawPolytopes_eq_of_union_eq hρ (fun u ↦ ρ' u) (by
      simpa only [rawComponentPolytope_topicMap_eq] using hunion_iUnion)
    exact ⟨σ, fun l ↦ by simpa only [rawComponentPolytope_topicMap_eq] using hσ l⟩
  · obtain ⟨σ, hσ⟩ := rawPolytopes_eq_of_union_eq hρ' (fun u ↦ ρ u) (by
      simpa only [rawComponentPolytope_topicMap_eq] using hunion_iUnion.symm)
    exact ⟨σ.symm, fun l ↦ by
      simpa only [rawComponentPolytope_topicMap_eq,
        Equiv.apply_symm_apply] using (hσ (σ.symm l)).symm⟩

/-- Under `(A1')` on at least one of `ρ, ρ'`, `unionHausdorff T ρ ρ' = 0` implies
`treeHausdorff T ρ ρ' = 0`. -/
theorem treeHausdorff_eq_zero_of_unionHausdorff_eq_zero {K V : ℕ} {T : DRT (Fin K)}
    {ρ ρ' : TopicMap K V} (hA1' : AssumpA1' T ρ ∨ AssumpA1' T ρ')
    (hd : unionHausdorff T ρ ρ' = 0) :
    treeHausdorff T ρ ρ' = 0 :=
  (treeHausdorff_eq_zero_iff T ρ ρ').mpr (unionHausdorff_eq_zero_imp_polytopes_eq hA1' hd)

end LemmaC1

/-! ### 2. Appendix C.1: Equivalence of `d_{ℍ}` and `d_{𝒰ℋ}` Convergence (Lemma C.2) -/

section LemmaC2

/-- **Lemma C.2 (`lemma: tree-directed and union equivalence`), Part 1**:
`d_{ℍ}(ρ_n, ρ_0) → 0` always implies `d_{𝒰ℋ}(ρ_n, ρ_0) → 0`. -/
theorem tendsto_unionHausdorff_of_tendsto_treeHausdorff {K V : ℕ} {T : DRT (Fin K)}
    {ρ : ℕ → TopicMap K V} {ρ₀ : TopicMap K V}
    (h : Tendsto (fun n ↦ treeHausdorff T (ρ n) ρ₀) atTop (nhds 0)) :
    Tendsto (fun n ↦ unionHausdorff T (ρ n) ρ₀) atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n ↦ by rw [unionHausdorff_def]; exact Metric.hausdorffDist_nonneg)
    (fun n ↦ unionHausdorff_le_treeHausdorff T (ρ n) ρ₀)

private lemma hausdorffDist_rawComponentPolytope_le {K V : ℕ} (T : DRT (Fin K))
    (f g : Fin K → EuclideanSpace ℝ (Fin V)) (l : T.Leaf) :
    have _ : Nonempty (Fin K) := T.nonempty
    Metric.hausdorffDist (rawComponentPolytope T f l) (rawComponentPolytope T g l) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun u : Fin K ↦ ‖f u - g u‖) := by
  have _ : Nonempty (Fin K) := T.nonempty
  have hne_l : (T.pathVertexFinset l.1).Nonempty :=
    ⟨l.1, (T.mem_pathVertexFinset_iff).mpr (T.self_mem_pathVertexList l.1)⟩
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun u : Fin K ↦ ‖f u - g u‖)
  have hM : 0 ≤ M := (norm_nonneg _).trans (Finset.le_sup' (fun u ↦ ‖f u - g u‖)
    (Finset.mem_univ l.1))
  rw [rawComponentPolytope, rawComponentPolytope]
  refine (Metric.hausdorffDist_convexHull_le_hausdorffDist
    (hne_l.to_set.image f) (hne_l.to_set.image g)
    ((T.pathVertexFinset l.1).finite_toSet.image f).isBounded
    ((T.pathVertexFinset l.1).finite_toSet.image g).isBounded).trans
    (Metric.hausdorffDist_le_of_mem_dist hM ?_ ?_)
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨g u, ⟨u, hu, rfl⟩, by
      rw [dist_eq_norm]; exact Finset.le_sup' (fun u ↦ ‖f u - g u‖) (Finset.mem_univ u)⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨f u, ⟨u, hu, rfl⟩, by
      rw [dist_eq_norm, norm_sub_rev]
      exact Finset.le_sup' (fun u ↦ ‖f u - g u‖) (Finset.mem_univ u)⟩

/-- **Lemma C.2 (`lemma: tree-directed and union equivalence`), Part 2**:
whenever the limit topic map `ρ₀` satisfies Assumption `(A1')`, `d_{𝒰ℋ}(ρ_n, ρ_0) → 0`
implies `d_{ℍ}(ρ_n, ρ_0) → 0`. -/
theorem tendsto_treeHausdorff_of_tendsto_unionHausdorff {K V : ℕ} {T : DRT (Fin K)}
    {ρ : ℕ → TopicMap K V} {ρ₀ : TopicMap K V} (hA1' : AssumpA1' T ρ₀)
    (h : Tendsto (fun n ↦ unionHausdorff T (ρ n) ρ₀) atTop (nhds 0)) :
    Tendsto (fun n ↦ treeHausdorff T (ρ n) ρ₀) atTop (nhds 0) := by
  classical
  have _ : Nonempty (Fin K) := T.nonempty
  let _ : Fintype T.Leaf := Fintype.ofFinite _
  by_contra hnot
  have hnot' : ¬ ∀ ε > 0, ∀ᶠ n in atTop, treeHausdorff T (ρ n) ρ₀ < ε := fun hfor ↦
    hnot (tendsto_order.mpr ⟨fun _ ha ↦ Eventually.of_forall fun n ↦
      ha.trans_le (treeHausdorff_nonneg T (ρ n) ρ₀), fun b hb ↦ hfor b hb⟩)
  push Not at hnot'
  obtain ⟨ε, hε_pos, hfreq⟩ := hnot'
  obtain ⟨φ, hφ_mono, hφ_ge⟩ := Filter.extraction_of_frequently_atTop hfreq
  let Δ : Type _ := {x : EuclideanSpace ℝ (Fin V) // x ∈ Metric.euclideanStdSimplex V}
  have _ : CompactSpace Δ := isCompact_iff_compactSpace.mp (Metric.isCompact_euclideanStdSimplex V)
  let seq : ℕ → (Fin K → Δ) := fun k u ↦ ⟨ρ (φ k) u, (ρ (φ k)).mem_simplex u⟩
  obtain ⟨lim, _, ψ, hψ_mono, hlim⟩ := IsCompact.tendsto_subseq (isCompact_univ (X := Fin K → Δ))
    fun k ↦ Set.mem_univ (seq k)
  let f : Fin K → EuclideanSpace ℝ (Fin V) := fun u ↦ (lim u).1
  have hf_lim : ∀ u : Fin K, Tendsto (fun j ↦ ρ (φ (ψ j)) u) atTop (nhds (f u)) := fun u ↦
    continuous_subtype_val.continuousAt.tendsto.comp ((continuous_apply u).continuousAt.tendsto.comp
      hlim)
  have hsup_lim : Tendsto (fun j ↦ Finset.univ.sup' Finset.univ_nonempty
      fun u : Fin K ↦ ‖ρ (φ (ψ j)) u - f u‖) atTop (nhds 0) := by
    rw [tendsto_order]
    refine ⟨fun a ha ↦ Eventually.of_forall fun j ↦ ha.trans_le ((norm_nonneg _).trans
        (Finset.le_sup' (fun u : Fin K ↦ ‖ρ (φ (ψ j)) u - f u‖) (Finset.mem_univ T.root))),
      fun b hb ↦ ?_⟩
    have hev : ∀ u : Fin K, ∀ᶠ j in atTop, ‖ρ (φ (ψ j)) u - f u‖ < b := fun u ↦ by
      have hnorm0 : Tendsto (fun j ↦ ‖ρ (φ (ψ j)) u - f u‖) atTop (nhds 0) := by
        simpa using ((hf_lim u).sub (tendsto_const_nhds (x := f u))).norm
      exact hnorm0.eventually (gt_mem_nhds hb)
    filter_upwards [eventually_all.mpr hev] with j hj
    exact (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun u _ ↦ hj u
  let U_f : Set (EuclideanSpace ℝ (Fin V)) := ⋃ l : T.Leaf, rawComponentPolytope T f l
  have hU_f_compact : IsCompact U_f :=
    isCompact_iUnion fun l ↦ isCompact_rawComponentPolytope T f l
  have hU_f_ne : U_f.Nonempty := by
    obtain ⟨l⟩ := T.leaf_nonempty
    obtain ⟨x, hx⟩ := rawComponentPolytope_nonempty T f l
    exact ⟨x, Set.mem_iUnion.mpr ⟨l, hx⟩⟩
  have hU_rho_eq : ∀ n : ℕ, unionTopicPolytopes T (ρ n) = ⋃ l : T.Leaf,
      rawComponentPolytope T (fun u ↦ ρ n u) l := fun n ↦ by
    ext x
    rw [mem_unionTopicPolytopes_iff, Set.mem_iUnion]
    simp_rw [rawComponentPolytope_topicMap_eq]
  have hU_lim : Tendsto (fun j ↦ Metric.hausdorffDist (unionTopicPolytopes T (ρ (φ (ψ j)))) U_f)
      atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsup_lim
      (fun _ ↦ Metric.hausdorffDist_nonneg) fun j ↦ ?_
    rw [hU_rho_eq (φ (ψ j))]
    refine Metric.hausdorffDist_le_of_infDist
      ((norm_nonneg _).trans
        (Finset.le_sup' (fun u : Fin K ↦ ‖ρ (φ (ψ j)) u - f u‖) (Finset.mem_univ T.root))) ?_ ?_
    · intro x hx
      obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hx
      have hne_l := rawComponentPolytope_nonempty T f l
      have hne_top : Metric.hausdorffEDist (rawComponentPolytope T (fun u ↦ ρ (φ (ψ j)) u) l)
          (rawComponentPolytope T f l) ≠ ⊤ :=
        Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
          (rawComponentPolytope_nonempty _ _ _) hne_l
          (isCompact_rawComponentPolytope _ _ _).isBounded
          (isCompact_rawComponentPolytope _ _ _).isBounded
      refine (Metric.infDist_le_infDist_of_subset (Set.subset_iUnion _ l) hne_l).trans ?_
      exact (Metric.infDist_le_hausdorffDist_of_mem hl hne_top).trans
        (hausdorffDist_rawComponentPolytope_le T _ f l)
    · intro y hy
      obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hy
      have hne_l := rawComponentPolytope_nonempty T (fun u ↦ ρ (φ (ψ j)) u) l
      have hne_top : Metric.hausdorffEDist (rawComponentPolytope T (fun u ↦ ρ (φ (ψ j)) u) l)
          (rawComponentPolytope T f l) ≠ ⊤ :=
        Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hne_l
          (rawComponentPolytope_nonempty _ _ _)
          (isCompact_rawComponentPolytope _ _ _).isBounded
          (isCompact_rawComponentPolytope _ _ _).isBounded
      refine (Metric.infDist_le_infDist_of_subset (Set.subset_iUnion _ l) hne_l).trans ?_
      rw [Metric.hausdorffEDist_comm] at hne_top
      exact (Metric.infDist_le_hausdorffDist_of_mem hl hne_top).trans
        (by rw [Metric.hausdorffDist_comm]; exact hausdorffDist_rawComponentPolytope_le T _ f l)
  have hU_rho0 : Tendsto (fun j ↦ unionHausdorff T (ρ (φ (ψ j))) ρ₀) atTop (nhds 0) :=
    h.comp (hφ_mono.comp hψ_mono).tendsto_atTop
  have hU_f_0 : Metric.hausdorffDist U_f (unionTopicPolytopes T ρ₀) = 0 := by
    have hle : ∀ j : ℕ, Metric.hausdorffDist U_f (unionTopicPolytopes T ρ₀) ≤
        Metric.hausdorffDist (unionTopicPolytopes T (ρ (φ (ψ j)))) U_f +
          unionHausdorff T (ρ (φ (ψ j))) ρ₀ := fun j ↦ by
      have hne_top : Metric.hausdorffEDist U_f (unionTopicPolytopes T (ρ (φ (ψ j)))) ≠ ⊤ :=
        Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hU_f_ne
          (by obtain ⟨l⟩ := T.leaf_nonempty; obtain ⟨x, hx⟩ := componentPolytope_nonempty T _ l
              exact ⟨x, (mem_unionTopicPolytopes_iff T _).mpr ⟨l, hx⟩⟩)
          hU_f_compact.isBounded (isCompact_unionTopicPolytopes T _).isBounded
      rw [unionHausdorff_def]
      refine (Metric.hausdorffDist_triangle hne_top).trans_eq ?_
      rw [Metric.hausdorffDist_comm (s := U_f)]
    have hsum : Tendsto (fun j ↦ Metric.hausdorffDist (unionTopicPolytopes T (ρ (φ (ψ j)))) U_f +
        unionHausdorff T (ρ (φ (ψ j))) ρ₀) atTop (nhds 0) := by
      simpa using hU_lim.add hU_rho0
    exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hsum hle)
      Metric.hausdorffDist_nonneg
  have hU_eq : U_f = unionTopicPolytopes T ρ₀ := by
    have hne_top : Metric.hausdorffEDist U_f (unionTopicPolytopes T ρ₀) ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hU_f_ne
        (by obtain ⟨l⟩ := T.leaf_nonempty; obtain ⟨x, hx⟩ := componentPolytope_nonempty T _ l
            exact ⟨x, (mem_unionTopicPolytopes_iff T _).mpr ⟨l, hx⟩⟩)
        hU_f_compact.isBounded (isCompact_unionTopicPolytopes T ρ₀).isBounded
    exact (hU_f_compact.isClosed.hausdorffDist_zero_iff_eq
      (isCompact_unionTopicPolytopes T ρ₀).isClosed hne_top).mp hU_f_0
  have hunion_eq :
      (⋃ l : T.Leaf, componentPolytope T ρ₀ l) = ⋃ l' : T.Leaf, rawComponentPolytope T f l' := by
    ext x
    rw [Set.mem_iUnion, ← mem_unionTopicPolytopes_iff, ← hU_eq, Set.mem_iUnion]
  obtain ⟨σ, hσ⟩ := rawPolytopes_eq_of_union_eq hA1' f hunion_eq
  have htree_le : ∀ j : ℕ, treeHausdorff T (ρ (φ (ψ j))) ρ₀ ≤
      (T.digraph.leafCount : ℝ) *
        Finset.univ.sup' Finset.univ_nonempty (fun u : Fin K ↦ ‖ρ (φ (ψ j)) u - f u‖) := by
    intro j
    rw [treeHausdorff_def]
    refine le_trans (csInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact Finset.sum_nonneg fun _ _ ↦
      Metric.hausdorffDist_nonneg⟩ (⟨σ.symm, rfl⟩ : _ ∈ Set.range _)) ?_
    calc ∑ l ∈ T.leafFinset,
          Metric.hausdorffDist (componentPolytope T (ρ (φ (ψ j))) l)
            (componentPolytope T ρ₀ (σ.symm l))
        = ∑ l ∈ T.leafFinset,
            Metric.hausdorffDist (rawComponentPolytope T (fun u ↦ ρ (φ (ψ j)) u) l)
              (rawComponentPolytope T f l) := Finset.sum_congr rfl fun l _ ↦ by
            rw [rawComponentPolytope_topicMap_eq, hσ (σ.symm l), Equiv.apply_symm_apply]
      _ ≤ ∑ _l ∈ T.leafFinset,
            Finset.univ.sup' Finset.univ_nonempty (fun u : Fin K ↦ ‖ρ (φ (ψ j)) u - f u‖) :=
          Finset.sum_le_sum fun l _ ↦ hausdorffDist_rawComponentPolytope_le T _ f l
      _ = (T.digraph.leafCount : ℝ) *
            Finset.univ.sup' Finset.univ_nonempty (fun u : Fin K ↦ ‖ρ (φ (ψ j)) u - f u‖) := by
          rw [Finset.sum_const, leafFinset_card_eq, nsmul_eq_mul]
  have htree_lim : Tendsto (fun j ↦ treeHausdorff T (ρ (φ (ψ j))) ρ₀) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hsup_lim.const_mul (T.digraph.leafCount : ℝ))
      (fun _ ↦ treeHausdorff_nonneg T _ _) htree_le
  have hlt := (htree_lim.eventually (gt_mem_nhds hε_pos)).exists
  obtain ⟨j, hj⟩ := hlt
  exact absurd (hφ_ge (ψ j)) (not_le_of_gt hj)

/-- **Lemma C.2 (`lemma: tree-directed and union equivalence`)**: when `ρ₀` satisfies `(A1')`,
convergence `d_{ℍ}(ρ_n, ρ_0) → 0` is equivalent to `d_{𝒰ℋ}(ρ_n, ρ_0) → 0`. -/
theorem tendsto_treeHausdorff_iff_tendsto_unionHausdorff {K V : ℕ} {T : DRT (Fin K)}
    {ρ : ℕ → TopicMap K V} {ρ₀ : TopicMap K V} (hA1' : AssumpA1' T ρ₀) :
    Tendsto (fun n ↦ treeHausdorff T (ρ n) ρ₀) atTop (nhds 0) ↔
      Tendsto (fun n ↦ unionHausdorff T (ρ n) ρ₀) atTop (nhds 0) :=
  ⟨tendsto_unionHausdorff_of_tendsto_treeHausdorff,
    tendsto_treeHausdorff_of_tendsto_unionHausdorff hA1'⟩

end LemmaC2

/-! ### 3. Theorem 5: Posterior Contraction Rate in `d_{𝒰ℋ}` -/

section ParameterContractionRate

private lemma pos_V_of_fixedTreeParam {K V : ℕ} {T : DRT (Fin K)}
    (ω : FixedTreeParam T V) : 0 < V := by
  by_contra hV
  have hV0 : V = 0 := by omega
  subst hV0
  obtain ⟨r⟩ := T.nonempty
  have hm := ω.topicMap.mem_simplex r
  rw [Metric.euclideanStdSimplex_zero] at hm
  exact hm

private lemma posterior_sieve_compl_eq_zero {K V : ℕ} {T : DRT (Fin K)}
    (prior : Measure (FixedTreeParam T V)) [IsProbabilityMeasure prior]
    {S : Set (FixedTreeParam T V)} (hS : prior Sᶜ = 0)
    {c₀ c₁ : ℝ} (hc₀ : 0 < c₀)
    (hC1 : ∀ ω ∈ S, AssumpC1 c₀ ω.topicMap) (hC2 : ∀ ω ∈ S, AssumpC2 c₁ ω.pathProb)
    (ωstar : FixedTreeParam T V)
    {c₂ c₃ ε₀ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (hε₀ : 0 < ε₀)
    (hPrior_topic : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      c₂ * ε ^ (K * (V - 1)) ≤
        prior.real {ω | ∀ u : Fin K, ‖ω.topicMap u - ωstar.topicMap u‖ ≤ ε})
    (hPrior_prob : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      c₃ * ε ^ (T.digraph.leafCount - 1) ≤
        prior.real {ω | ∀ l : T.Leaf, |ω.pathProb.weights l - ωstar.pathProb.weights l| ≤ ε})
    (hPrior_indep : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      IndepSet {ω : FixedTreeParam T V | ∀ u : Fin K, ‖ω.topicMap u - ωstar.topicMap u‖ ≤ ε}
        {ω : FixedTreeParam T V |
          ∀ l : T.Leaf, |ω.pathProb.weights l - ωstar.pathProb.weights l| ≤ ε}
        prior)
    {α₀ : ℝ} (hα₀ : 0 < α₀) (m n : ℕ)
    {η : Kernel (Fin m → Fin n → Fin V) (FixedTreeParam T V)}
    (hη : IsBayesPosterior prior
      (@iidProductKernel _ _ _ _ m (modelDocKernel T (fun _ ↦ α₀) n)
        (isMarkovKernel_modelDocKernel T (fun _ ↦ hα₀) n)) η)
    (x : Fin m → Fin n → Fin V) :
    (η x).real {ω : FixedTreeParam T V | AssumpC1 c₀ ω.topicMap ∧ AssumpC2 c₁ ω.pathProb}ᶜ = 0 := by
  let sieve : Set (FixedTreeParam T V) :=
    {ω | AssumpC1 c₀ ω.topicMap ∧ AssumpC2 c₁ ω.pathProb}
  have hsieve_meas : MeasurableSet sieve := by
    have heq : sieve =
        (⋂ u : Fin K, ⋂ v : Fin V, {ω : FixedTreeParam T V | c₀ ≤ ω.topicMap u v}) ∩
        (⋂ l : T.Leaf, {ω : FixedTreeParam T V | c₁ ≤ ω.pathProb.weights l}) := by
      ext ω; simp [sieve, assumpC1_iff, assumpC2_iff]
    rw [heq]
    refine (MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun v ↦
      ((EuclideanSpace.proj v).continuous.comp (continuous_topicMap_eval T u)).measurable
        measurableSet_Ici).inter (MeasurableSet.iInter fun l ↦
      (continuous_pathProb_weights T l).measurable measurableSet_Ici)
  have hsieve_null : prior sieveᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr fun ω hω ↦ ⟨hC1 ω hω, hC2 ω hω⟩) hS
  let κ : Kernel (FixedTreeParam T V) (Fin n → Fin V) := modelDocKernel T (fun _ ↦ α₀) n
  have _ : IsMarkovKernel κ := isMarkovKernel_modelDocKernel T (fun _ ↦ hα₀) n
  let ε : ℝ := min ε₀ 1
  have hε_pos : 0 < ε := lt_min hε₀ one_pos
  have hε_le : ε ≤ ε₀ := min_le_left _ _
  let A₁ : Set (FixedTreeParam T V) := {ω | ∀ u : Fin K, ‖ω.topicMap u - ωstar.topicMap u‖ ≤ ε}
  let A₂ : Set (FixedTreeParam T V) :=
    {ω | ∀ l : T.Leaf, |ω.pathProb.weights l - ωstar.pathProb.weights l| ≤ ε}
  have hA₁_pos : 0 < prior.real A₁ :=
    lt_of_lt_of_le (by positivity) (hPrior_topic ε hε_pos hε_le)
  have hA₂_pos : 0 < prior.real A₂ :=
    lt_of_lt_of_le (by positivity) (hPrior_prob ε hε_pos hε_le)
  have hA_inter_pos : 0 < prior.real (A₁ ∩ A₂) := by
    rw [measureReal_def, (hPrior_indep ε hε_pos hε_le).measure_inter_eq_mul, ENNReal.toReal_mul,
      ← measureReal_def, ← measureReal_def]
    exact mul_pos hA₁_pos hA₂_pos
  have hB_pos : 0 < prior (A₁ ∩ A₂ ∩ sieve) := by
    have hdiff : prior ((A₁ ∩ A₂) \ sieve) = 0 :=
      measure_mono_null (fun _ h ↦ h.2) hsieve_null
    have hle : prior (A₁ ∩ A₂) ≤ prior (A₁ ∩ A₂ ∩ sieve) := by
      calc prior (A₁ ∩ A₂) ≤ prior (A₁ ∩ A₂ ∩ sieve ∪ (A₁ ∩ A₂) \ sieve) :=
            measure_mono fun ω hω ↦ by
              by_cases hs : ω ∈ sieve
              · exact Or.inl ⟨hω, hs⟩
              · exact Or.inr ⟨hω, hs⟩
        _ ≤ prior (A₁ ∩ A₂ ∩ sieve) + prior ((A₁ ∩ A₂) \ sieve) := measure_union_le _ _
        _ = prior (A₁ ∩ A₂ ∩ sieve) := by rw [hdiff, add_zero]
    exact lt_of_lt_of_le ((ENNReal.ofReal_pos.mpr hA_inter_pos).trans_eq (by
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)])) hle
  let r_pos : ℝ := (c₀ ^ n) ^ m
  have hr_pos : 0 < r_pos := pow_pos (pow_pos hc₀ n) m
  have hbind_pos : 0 < (prior.bind (iidProductKernel m κ)) {x} := by
    rw [Measure.bind_apply (measurableSet_singleton x) (iidProductKernel m κ).aemeasurable]
    have hsub_ge : ∀ ω ∈ A₁ ∩ A₂ ∩ sieve,
        ENNReal.ofReal r_pos ≤ iidProductKernel m κ ω {x} := fun ω ⟨_, hωs⟩ ↦ by
      rw [iidProductKernel_apply, iidProductMeasure_singleton]
      have hcoord : ∀ j : Fin m, ENNReal.ofReal (c₀ ^ n) ≤ κ ω {x j} := fun j ↦ by
        simp only [κ, modelDocKernel_apply, modelDocMeasure_def, _root_.sum_apply, smul_apply,
          smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton (x j))]
        have hpmf := modelDocPMF_ge_pow_of_assumpC1 ω hc₀ hωs.1 (fun _ ↦ hα₀) n (x j)
        calc ENNReal.ofReal (c₀ ^ n) ≤ ENNReal.ofReal (modelDocPMF n ω (fun _ ↦ α₀) (x j)) :=
              ENNReal.ofReal_le_ofReal hpmf
          _ ≤ ∑ x' : Fin n → Fin V,
                ENNReal.ofReal (modelDocPMF n ω (fun _ ↦ α₀) x') *
                  ({x j} : Set (Fin n → Fin V)).indicator 1 x' := by
              refine (Finset.single_le_sum (fun _ _ ↦ by positivity)
                (Finset.mem_univ (x j))).trans_eq' ?_
              simp
      calc ENNReal.ofReal r_pos = (ENNReal.ofReal (c₀ ^ n)) ^ m := by
            rw [← ENNReal.ofReal_pow (pow_nonneg hc₀.le n)]
        _ = ∏ _j : Fin m, ENNReal.ofReal (c₀ ^ n) := by simp
        _ ≤ ∏ j : Fin m, κ ω {x j} :=
            Finset.prod_le_prod fun j _ ↦ hcoord j
    have hm_set : MeasurableSet (A₁ ∩ A₂ ∩ sieve) := by
      have hA₁_m : MeasurableSet A₁ := by
        rw [show A₁ = ⋂ u : Fin K, {ω | ‖ω.topicMap u - ωstar.topicMap u‖ ≤ ε} by ext; simp [A₁]]
        exact MeasurableSet.iInter fun u ↦
          ((continuous_topicMap_eval T u).sub continuous_const).norm.measurable measurableSet_Iic
      have hA₂_m : MeasurableSet A₂ := by
        rw [show A₂ = ⋂ l : T.Leaf,
            {ω | |ω.pathProb.weights l - ωstar.pathProb.weights l| ≤ ε} by ext; simp [A₂]]
        exact MeasurableSet.iInter fun l ↦
          ((continuous_pathProb_weights T l).sub continuous_const).abs.measurable measurableSet_Iic
      exact (hA₁_m.inter hA₂_m).inter hsieve_meas
    have hlow : ENNReal.ofReal r_pos * prior (A₁ ∩ A₂ ∩ sieve) ≤
        ∫⁻ ω, iidProductKernel m κ ω {x} ∂prior :=
      (setLIntegral_mono_ae' hm_set (Eventually.of_forall hsub_ge)).trans'
        (by rw [setLIntegral_const]) |>.trans (setLIntegral_le_lintegral _ _)
    exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hr_pos).ne' hB_pos.ne') hlow
  have hbind_real_pos : 0 < (prior.bind (iidProductKernel m κ)).real {x} :=
    ENNReal.toReal_pos hbind_pos.ne' (measure_ne_top _ _)
  have hdis := hη.measureReal_singleton_mul_posterior x hsieve_meas.compl
  have hrhs : (∫⁻ θ in sieveᶜ, (iidProductKernel m κ θ) {x} ∂prior).toReal = 0 := by
    rw [Measure.restrict_eq_zero.mpr hsieve_null, lintegral_zero_measure, ENNReal.toReal_zero]
  change (prior.bind (iidProductKernel m κ)).real {x} * (η x).real sieveᶜ =
    (∫⁻ θ in sieveᶜ, (iidProductKernel m κ θ) {x} ∂prior).toReal at hdis
  rw [hrhs] at hdis
  exact (mul_eq_zero.mp hdis).resolve_left hbind_real_pos.ne'

private lemma tendsto_log_div_self_param :
    Tendsto (fun m : ℕ ↦ Real.log (m : ℝ) / (m : ℝ)) atTop (nhds 0) := by
  have hsqrt_atTop : Tendsto (fun m : ℕ ↦ √(m : ℝ)) atTop atTop := by
    simpa [Function.comp_def, Real.sqrt_eq_rpow] using
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  have h2div : Tendsto (fun m : ℕ ↦ 2 / √(m : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hsqrt_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2div ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with m hm
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hm)) (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hm0 : 0 < (m : ℝ) := by positivity
    have hs_pos : 0 < √(m : ℝ) := Real.sqrt_pos.mpr hm0
    have hsq : Real.log (m : ℝ) = 2 * Real.log (√(m : ℝ)) := by
      conv_lhs => rw [← Real.sq_sqrt hm0.le]
      rw [Real.log_pow]; push_cast; ring
    have hlog2 : Real.log (m : ℝ) ≤ 2 * √(m : ℝ) := by
      rw [hsq]; linarith [Real.log_le_sub_one_of_pos hs_pos]
    rw [div_le_div_iff₀ hm0 hs_pos]
    nlinarith [Real.mul_self_sqrt hm0.le]

/-- **Theorem 5 (`thm :parameter contraction rate`, `body.tex:548-558`)**:
Under the prior conditions of Theorem 3 and uniform path depth `J ≥ 2`, the posterior
distribution contracts around `ωstar.topicMap` in the union Hausdorff metric `unionHausdorff`
at rate `[log (m ∨ n) * (1/m + 1/n)] ^ (1 / (2 * (max 1 α₀ * J - 1)))` as `m, n → ∞` with
`log n / m → 0`. -/
theorem parameter_contraction_rate {K V J : ℕ} {T : DRT (Fin K)}
    (hJ : T.HasUniformDepth J) (hJ2 : 2 ≤ J)
    (prior : Measure (FixedTreeParam T V)) [IsProbabilityMeasure prior]
    {S : Set (FixedTreeParam T V)} (hS : prior Sᶜ = 0)
    {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hC1 : ∀ ω ∈ S, AssumpC1 c₀ ω.topicMap) (hC2 : ∀ ω ∈ S, AssumpC2 c₁ ω.pathProb)
    (ωstar : FixedTreeParam T V) (hωstar : ωstar ∈ S)
    {c₂ c₃ ε₀ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (hε₀ : 0 < ε₀)
    (hPrior_topic : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      c₂ * ε ^ (K * (V - 1)) ≤
        prior.real {ω | ∀ u : Fin K, ‖ω.topicMap u - ωstar.topicMap u‖ ≤ ε})
    (hPrior_prob : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      c₃ * ε ^ (T.digraph.leafCount - 1) ≤
        prior.real {ω | ∀ l : T.Leaf, |ω.pathProb.weights l - ωstar.pathProb.weights l| ≤ ε})
    (hPrior_indep : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      IndepSet {ω : FixedTreeParam T V | ∀ u : Fin K, ‖ω.topicMap u - ωstar.topicMap u‖ ≤ ε}
        {ω : FixedTreeParam T V |
          ∀ l : T.Leaf, |ω.pathProb.weights l - ωstar.pathProb.weights l| ≤ ε}
        prior)
    {α₀ : ℝ} (hα₀ : 0 < α₀)
    {m n : ℕ → ℕ} (hm : Tendsto m atTop atTop) (hn : Tendsto n atTop atTop)
    (hlog : Tendsto (fun k ↦ Real.log (n k : ℝ) / (m k : ℝ)) atTop (nhds 0)) :
    ∃ C > 0, ∀ (η : ∀ k : ℕ, Kernel (Fin (m k) → Fin (n k) → Fin V) (FixedTreeParam T V)),
      [∀ k, IsMarkovKernel (η k)] →
      (∀ k, IsBayesPosterior prior
        (@iidProductKernel _ _ _ _ (m k) (modelDocKernel T (fun _ ↦ α₀) (n k))
          (isMarkovKernel_modelDocKernel T (fun _ ↦ hα₀) (n k)))
        (η k)) →
      ∀ δ : ℝ, 0 < δ →
        Tendsto (fun k ↦ (corpusMeasure (m k) (n k) ωstar (fun _ ↦ α₀)).real
          {x | δ ≤ (η k x).real {ω |
            C * (Real.log (max (m k : ℝ) (n k : ℝ)) *
              (1 / (m k : ℝ) + 1 / (n k : ℝ))) ^
                (1 / (2 * (max 1 α₀ * (J : ℝ) - 1))) ≤
              unionHausdorff T ω.topicMap ωstar.topicMap}}) atTop (nhds 0) := by
  have hV_pos : 0 < V := pos_V_of_fixedTreeParam ωstar
  have hJ1 : 1 ≤ J := by omega
  have hJ_real : (2 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ2
  let γ : ℝ := max 1 α₀ * (J : ℝ) - 1
  have hγ_ge1 : 1 ≤ γ := by nlinarith [le_max_left (1 : ℝ) α₀]
  have hγ_pos : 0 < γ := by linarith
  obtain ⟨C_dens, hC_dens_pos, hdens⟩ := density_contraction_increasing_n prior hS hc₀ hc₁ hC1 hC2
    ωstar hωstar hc₂ hc₃ hε₀ hPrior_topic hPrior_prob hPrior_indep hα₀ hm hn hlog
  let C₁ : ℝ := inverseBoundConst c₁ J α₀
  have hC₁_pos : 0 < C₁ := inverseBoundConst_pos hc₁ hJ1 hα₀
  let C : ℝ := max 1 (max (4 / (J : ℝ)) (max (√(8 * (V : ℝ)) + 1)
    ((2 * √2 * C_dens) / C₁)))
  have hC_ge1 : 1 ≤ C := le_max_left _ _
  have hC_pos : 0 < C := lt_of_lt_of_le one_pos hC_ge1
  have hC_4J : 4 / (J : ℝ) ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC_8V : 8 * (V : ℝ) ≤ C ^ 2 := by
    have hsqrt : √(8 * (V : ℝ)) ≤ C :=
      (le_add_of_le_of_nonneg le_rfl zero_le_one).trans
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    calc 8 * (V : ℝ) = (√(8 * (V : ℝ))) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ C ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
  have hC_dens_bound : 2 * √2 * C_dens ≤ C₁ * C ^ γ := by
    have hdiv : (2 * √2 * C_dens) / C₁ ≤ C :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have h1 : 2 * √2 * C_dens ≤ C₁ * C := (div_le_iff₀' hC₁_pos).mp hdiv
    have hpow : C ≤ C ^ γ := by
      calc C = C ^ (1 : ℝ) := (Real.rpow_one C).symm
        _ ≤ C ^ γ := Real.rpow_le_rpow_of_exponent_le hC_ge1 hγ_ge1
    exact h1.trans (mul_le_mul_of_nonneg_left hpow hC₁_pos.le)
  refine ⟨C, hC_pos, fun η hη_mk hη_post δ hδ ↦ ?_⟩
  let sieve : Set (FixedTreeParam T V) :=
    {ω | AssumpC1 c₀ ω.topicMap ∧ AssumpC2 c₁ ω.pathProb}
  let a : ℕ → ℝ := fun k ↦
    Real.log (max (m k : ℝ) (n k : ℝ)) * (1 / (m k : ℝ) + 1 / (n k : ℝ))
  let ε : ℕ → ℝ := fun k ↦ (a k) ^ (1 / (2 * γ))
  have hm4 : ∀ᶠ k in atTop, 4 ≤ m k := hm.eventually (eventually_ge_atTop 4)
  have hn4 : ∀ᶠ k in atTop, 4 ≤ n k := hn.eventually (eventually_ge_atTop 4)
  have hexp1_lt4 : Real.exp 1 < 4 := by
    have hhalf : Real.exp (1 / 2 : ℝ) < 2 := by
      have h1 : (1 / 2 : ℝ) < (Real.exp (1 / 2 : ℝ))⁻¹ := by
        rw [← Real.exp_neg]
        linarith [Real.add_one_lt_exp (by norm_num : -(1 / 2 : ℝ) ≠ 0)]
      have h2 := mul_lt_mul_of_pos_right h1 (Real.exp_pos (1 / 2 : ℝ))
      rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at h2
      linarith
    rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by ring, Real.exp_add]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hlog_m : Tendsto (fun k ↦ Real.log (m k : ℝ) / (m k : ℝ)) atTop (nhds 0) :=
    tendsto_log_div_self_param.comp hm
  have hlog_max_zero : Tendsto (fun k ↦ Real.log (max (m k : ℝ) (n k : ℝ)) / (m k : ℝ))
      atTop (nhds 0) := by
    have heq : ∀ᶠ k in atTop,
        Real.log (max (m k : ℝ) (n k : ℝ)) / (m k : ℝ) =
          max (Real.log (m k : ℝ) / (m k : ℝ)) (Real.log (n k : ℝ) / (m k : ℝ)) := by
      filter_upwards [hm4, hn4] with k hmk hnk
      have hm_pos' : (0 : ℝ) < (m k : ℝ) := by exact_mod_cast (by omega : 0 < m k)
      have hn_pos' : (0 : ℝ) < (n k : ℝ) := by exact_mod_cast (by omega : 0 < n k)
      rw [show Real.log (max (m k : ℝ) (n k : ℝ)) =
          max (Real.log (m k : ℝ)) (Real.log (n k : ℝ)) by
        rcases le_total (m k : ℝ) (n k : ℝ) with hle | hle
        · rw [max_eq_right hle, max_eq_right (Real.log_le_log hm_pos' hle)]
        · rw [max_eq_left hle, max_eq_left (Real.log_le_log hn_pos' hle)]]
      exact (max_div_div_right hm_pos'.le (Real.log (m k : ℝ)) (Real.log (n k : ℝ))).symm
    simpa only [max_self] using (hlog_m.max hlog).congr' (heq.mono fun _ h ↦ h.symm)
  have hsqrt_zero : Tendsto (fun k ↦ C_dens * √(Real.log (max (m k : ℝ) (n k : ℝ)) / (m k : ℝ)))
      atTop (nhds 0) := by
    simpa using ((Real.continuous_sqrt.continuousAt.tendsto.comp hlog_max_zero).const_mul C_dens)
  have hlog_small : ∀ᶠ k in atTop,
      C_dens * √(Real.log (max (m k : ℝ) (n k : ℝ)) / (m k : ℝ)) ≤
        (1 / (2 * √2)) * C₁ * (4 / (J : ℝ)) ^ γ :=
    hsqrt_zero.eventually (eventually_le_nhds (by positivity))
  have hn_exp4J : ∀ᶠ k in atTop,
      6 * (V : ℝ) * Real.exp (-((n k : ℝ) * (4 / (J : ℝ)) ^ 2 / (8 * (V : ℝ)))) ≤
        (1 / 2) * C₁ * (4 / (J : ℝ)) ^ γ := by
    have harg : Tendsto (fun k ↦ -((n k : ℝ) * (4 / (J : ℝ)) ^ 2 / (8 * (V : ℝ))))
        atTop atBot := by
      have hc : 0 < (4 / (J : ℝ)) ^ 2 / (8 * (V : ℝ)) := by positivity
      have h1 := (tendsto_natCast_atTop_atTop.comp hn).atTop_mul_const hc
      simpa only [Function.comp_def, neg_mul, mul_div_assoc] using tendsto_neg_atTop_atBot.comp h1
    have hexp : Tendsto (fun k ↦
        6 * (V : ℝ) * Real.exp (-((n k : ℝ) * (4 / (J : ℝ)) ^ 2 / (8 * (V : ℝ)))))
        atTop (nhds 0) := by
      simpa using (Real.tendsto_exp_atBot.comp harg).const_mul (6 * (V : ℝ))
    exact hexp.eventually (eventually_le_nhds (by positivity))
  have hn_large : ∀ᶠ k in atTop, (12 * (V : ℝ) / (C₁ * C ^ γ)) ^ 2 ≤ (n k : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hn).eventually (eventually_ge_atTop _)
  have hsub_ev : ∀ᶠ k in atTop, ∀ x : Fin (m k) → Fin (n k) → Fin V,
      (η k x).real {ω | C * ε k ≤ unionHausdorff T ω.topicMap ωstar.topicMap} ≤
        (η k x).real {ω | C_dens * √(Real.log (max (m k : ℝ) (n k : ℝ)) / (m k : ℝ)) ≤
          hellingerMetric (modelDocMeasure (n k) ωstar (fun _ ↦ α₀))
            (modelDocMeasure (n k) ω (fun _ ↦ α₀))} := by
    filter_upwards [hm4, hn4, hlog_small, hn_exp4J, hn_large] with
        k hmk hnk hls hexp4 hnl x
    have hn_pos' : (0 : ℝ) < (n k : ℝ) := by exact_mod_cast (by omega : 0 < n k)
    have hlogn_ge1 : 1 ≤ Real.log (n k : ℝ) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (hexp1_lt4.le.trans (by exact_mod_cast hnk))
    have hlogmax_ge1 : 1 ≤ Real.log (max (m k : ℝ) (n k : ℝ)) :=
      hlogn_ge1.trans (Real.log_le_log hn_pos' (le_max_right _ _))
    have ha_nn : 0 ≤ a k := mul_nonneg (by linarith) (by positivity)
    have hsieve_zero : (η k x).real sieveᶜ = 0 :=
      posterior_sieve_compl_eq_zero prior hS hc₀ hC1 hC2 ωstar hc₂ hc₃ hε₀
        hPrior_topic hPrior_prob hPrior_indep hα₀ (m k) (n k) (hη_post k) x
    have hU_sub :
        ({ω | C * ε k ≤ unionHausdorff T ω.topicMap ωstar.topicMap} ∩ sieve) ⊆
          {ω | C_dens * √(Real.log (max (m k : ℝ) (n k : ℝ)) / (m k : ℝ)) ≤
            hellingerMetric (modelDocMeasure (n k) ωstar (fun _ ↦ α₀))
              (modelDocMeasure (n k) ω (fun _ ↦ α₀))} := by
      intro ω ⟨hωd, hωs⟩
      let d := unionHausdorff T ω.topicMap ωstar.topicMap
      change C * ε k ≤ d at hωd
      let r := min d (4 / (J : ℝ))
      have hinv := statTV_modelDocMeasure_ge_min_unionHausdorff (n k) hJ hα₀ hc₁ ω ωstar
        hωs.2 (hC2 ωstar hωstar)
      change C₁ * r ^ γ ≤
        statTV (modelDocMeasure (n k) ω (fun _ ↦ α₀))
          (modelDocMeasure (n k) ωstar (fun _ ↦ α₀)) +
          6 * (V : ℝ) * Real.exp (-((n k : ℝ) * r ^ 2 / (8 * (V : ℝ)))) at hinv
      have _ := isProbabilityMeasure_modelDocMeasure (n k) ωstar (fun _ ↦ hα₀)
      have _ := isProbabilityMeasure_modelDocMeasure (n k) ω (fun _ ↦ hα₀)
      have htv_hell :
          statTV (modelDocMeasure (n k) ω (fun _ ↦ α₀))
            (modelDocMeasure (n k) ωstar (fun _ ↦ α₀)) ≤
            √2 * hellingerMetric (modelDocMeasure (n k) ωstar (fun _ ↦ α₀))
              (modelDocMeasure (n k) ω (fun _ ↦ α₀)) := by
        rw [statTV_def, one_div, mul_comm, ← div_eq_mul_inv, tvDist_comm]
        exact statTV_le_sqrt_two_mul_hellingerMetric _ _
      rcases le_or_gt (4 / (J : ℝ)) d with hd4 | hd4
      · have hr_eq : r = 4 / (J : ℝ) := min_eq_right hd4
        rw [hr_eq] at hinv
        have hstat : (1 / 2) * C₁ * (4 / (J : ℝ)) ^ γ ≤
            statTV (modelDocMeasure (n k) ω (fun _ ↦ α₀))
              (modelDocMeasure (n k) ωstar (fun _ ↦ α₀)) := by linarith
        have hhell : (1 / (2 * √2)) * C₁ * (4 / (J : ℝ)) ^ γ ≤
            hellingerMetric (modelDocMeasure (n k) ωstar (fun _ ↦ α₀))
              (modelDocMeasure (n k) ω (fun _ ↦ α₀)) := by
          have hs2 : 0 < √2 := Real.sqrt_pos.mpr zero_lt_two
          rw [div_eq_mul_inv, mul_inv, mul_assoc, mul_assoc]
          have := mul_le_mul_of_nonneg_left (hstat.trans htv_hell) (inv_nonneg.mpr hs2.le)
          simpa [hs2.ne', mul_assoc, mul_comm, mul_left_comm] using this
        exact hls.trans hhell
      · have hr_eq : r = d := min_eq_left hd4.le
        rw [hr_eq] at hinv
        have hε_nn : 0 ≤ ε k := Real.rpow_nonneg ha_nn _
        have hε_lt1 : ε k < 1 := by
          have h1 : C * ε k < C * 1 := by
            calc C * ε k ≤ d := hωd
              _ < 4 / (J : ℝ) := hd4
              _ ≤ C := hC_4J
              _ = C * 1 := (mul_one C).symm
          exact lt_of_mul_lt_mul_left h1 hC_pos.le
        have h2γ_pos : 0 < 2 * γ := by positivity
        have ha_eq : a k = (ε k) ^ (2 * γ) := by
          dsimp only [ε]
          rw [← Real.rpow_mul ha_nn, one_div_mul_cancel h2γ_pos.ne', Real.rpow_one]
        have ha_le_sq : a k ≤ (ε k) ^ 2 := by
          by_cases hε0 : ε k = 0
          · rw [ha_eq, hε0, Real.zero_rpow h2γ_pos.ne', sq, mul_zero]
          · have hε_pos : 0 < ε k := lt_of_le_of_ne hε_nn (Ne.symm hε0)
            rw [ha_eq, ← Real.rpow_natCast (ε k) 2]
            exact Real.rpow_le_rpow_of_exponent_ge hε_pos hε_lt1.le (by norm_cast; linarith)
        have ha_ge_logn : Real.log (n k : ℝ) / (n k : ℝ) ≤ a k := by
          dsimp only [a]
          rw [div_eq_mul_one_div]
          refine mul_le_mul (Real.log_le_log hn_pos' (le_max_right _ _)) ?_
            (by positivity) (by positivity)
          linarith [show (0 : ℝ) ≤ 1 / (m k : ℝ) by positivity]
        have ha_ge_invn : 1 / (n k : ℝ) ≤ a k := by
          calc 1 / (n k : ℝ) ≤ Real.log (n k : ℝ) / (n k : ℝ) := by
                gcongr
            _ ≤ a k := ha_ge_logn
        have ha_ge_logmax : Real.log (max (m k : ℝ) (n k : ℝ)) / (m k : ℝ) ≤ a k := by
          dsimp only [a]
          rw [div_eq_mul_one_div]
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          linarith [show (0 : ℝ) ≤ 1 / (n k : ℝ) by positivity]
        have hε_γ : (ε k) ^ γ = √(a k) := by
          dsimp only [ε]
          rw [← Real.rpow_mul ha_nn, Real.sqrt_eq_rpow]
          congr 1
          field_simp [hγ_pos.ne']
        have hexp_bound : 6 * (V : ℝ) * Real.exp (-((n k : ℝ) * d ^ 2 / (8 * (V : ℝ)))) ≤
            (1 / 2) * C₁ * d ^ γ := by
          have harg_le : Real.log (n k : ℝ) ≤ (n k : ℝ) * d ^ 2 / (8 * (V : ℝ)) := by
            have h1 : Real.log (n k : ℝ) = (n k : ℝ) * (Real.log (n k : ℝ) / (n k : ℝ)) := by
              field_simp [hn_pos'.ne']
            have h2 : (n k : ℝ) * (Real.log (n k : ℝ) / (n k : ℝ)) ≤ (n k : ℝ) * a k :=
              mul_le_mul_of_nonneg_left ha_ge_logn hn_pos'.le
            have h3 : (n k : ℝ) * a k ≤ (n k : ℝ) * (ε k) ^ 2 :=
              mul_le_mul_of_nonneg_left ha_le_sq hn_pos'.le
            have h4 : (n k : ℝ) * (ε k) ^ 2 ≤
                (C ^ 2 / (8 * (V : ℝ))) * ((n k : ℝ) * (ε k) ^ 2) := by
              refine le_mul_of_one_le_left (by positivity) ?_
              exact (one_le_div (by positivity)).mpr hC_8V
            have h5 : (C ^ 2 / (8 * (V : ℝ))) * ((n k : ℝ) * (ε k) ^ 2) =
                (n k : ℝ) * (C * ε k) ^ 2 / (8 * (V : ℝ)) := by ring
            have h6 : (n k : ℝ) * (C * ε k) ^ 2 / (8 * (V : ℝ)) ≤
                (n k : ℝ) * d ^ 2 / (8 * (V : ℝ)) := by gcongr
            linarith
          have hexp_inv : Real.exp (-((n k : ℝ) * d ^ 2 / (8 * (V : ℝ)))) ≤ (n k : ℝ)⁻¹ := by
            calc Real.exp (-((n k : ℝ) * d ^ 2 / (8 * (V : ℝ))))
                ≤ Real.exp (-Real.log (n k : ℝ)) := Real.exp_le_exp.mpr (neg_le_neg harg_le)
              _ = (n k : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log hn_pos']
          have hsqrt_nl : 12 * (V : ℝ) / (C₁ * C ^ γ) ≤ √(n k : ℝ) := by
            calc 12 * (V : ℝ) / (C₁ * C ^ γ)
                ≤ √((12 * (V : ℝ) / (C₁ * C ^ γ)) ^ 2) :=
                  (Real.sqrt_sq (by positivity)).symm.le
              _ ≤ √(n k : ℝ) := Real.sqrt_le_sqrt hnl
          have h6V_sqrt : 6 * (V : ℝ) / √(n k : ℝ) ≤ (1 / 2) * C₁ * C ^ γ := by
            have hs_pos : 0 < √(n k : ℝ) := Real.sqrt_pos.mpr hn_pos'
            rw [div_le_iff₀ hs_pos]
            have hmul := mul_le_mul_of_nonneg_left hsqrt_nl (show 0 ≤ C₁ * C ^ γ by positivity)
            rw [mul_div_cancel₀ _ (by positivity)] at hmul
            linarith
          have hinv_sqrt_le : 1 / √(n k : ℝ) ≤ (ε k) ^ γ := by
            rw [hε_γ, one_div, ← Real.sqrt_inv]
            exact Real.sqrt_le_sqrt (by simpa only [one_div] using ha_ge_invn)
          have hCε_pow : (C * ε k) ^ γ ≤ d ^ γ :=
            Real.rpow_le_rpow (mul_nonneg hC_pos.le hε_nn) hωd hγ_pos.le
          have hnk_eq : (n k : ℝ) = √(n k : ℝ) * √(n k : ℝ) :=
            (Real.mul_self_sqrt hn_pos'.le).symm
          calc 6 * (V : ℝ) * Real.exp (-((n k : ℝ) * d ^ 2 / (8 * (V : ℝ))))
              ≤ 6 * (V : ℝ) * (n k : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hexp_inv (by positivity)
            _ = (6 * (V : ℝ) / √(n k : ℝ)) * (1 / √(n k : ℝ)) := by
                conv_lhs => rw [hnk_eq]
                ring
            _ ≤ ((1 / 2) * C₁ * C ^ γ) * (ε k) ^ γ :=
                mul_le_mul h6V_sqrt hinv_sqrt_le (by positivity) (by positivity)
            _ = (1 / 2) * C₁ * (C ^ γ * (ε k) ^ γ) := by ring
            _ = (1 / 2) * C₁ * (C * ε k) ^ γ := by
                rw [Real.mul_rpow hC_pos.le hε_nn]
            _ ≤ (1 / 2) * C₁ * d ^ γ := mul_le_mul_of_nonneg_left hCε_pow (by positivity)
        have hstat : (1 / 2) * C₁ * (C * ε k) ^ γ ≤
            statTV (modelDocMeasure (n k) ω (fun _ ↦ α₀))
              (modelDocMeasure (n k) ωstar (fun _ ↦ α₀)) := by
          have hCε_pow : (C * ε k) ^ γ ≤ d ^ γ :=
            Real.rpow_le_rpow (mul_nonneg hC_pos.le hε_nn) hωd hγ_pos.le
          have h1 : (1 / 2) * C₁ * (C * ε k) ^ γ ≤ (1 / 2) * C₁ * d ^ γ :=
            mul_le_mul_of_nonneg_left hCε_pow (by positivity)
          linarith
        have hhell : (1 / (2 * √2)) * C₁ * C ^ γ * √(a k) ≤
            hellingerMetric (modelDocMeasure (n k) ωstar (fun _ ↦ α₀))
              (modelDocMeasure (n k) ω (fun _ ↦ α₀)) := by
          have hs2 : 0 < √2 := Real.sqrt_pos.mpr zero_lt_two
          have h1 : (1 / 2) * C₁ * C ^ γ * √(a k) ≤
              √2 * hellingerMetric (modelDocMeasure (n k) ωstar (fun _ ↦ α₀))
                (modelDocMeasure (n k) ω (fun _ ↦ α₀)) := by
            calc (1 / 2) * C₁ * C ^ γ * √(a k)
                = (1 / 2) * C₁ * (C ^ γ * (ε k) ^ γ) := by rw [hε_γ]; ring
              _ = (1 / 2) * C₁ * (C * ε k) ^ γ := by rw [Real.mul_rpow hC_pos.le hε_nn]
              _ ≤ statTV (modelDocMeasure (n k) ω (fun _ ↦ α₀))
                    (modelDocMeasure (n k) ωstar (fun _ ↦ α₀)) := hstat
              _ ≤ √2 * hellingerMetric (modelDocMeasure (n k) ωstar (fun _ ↦ α₀))
                    (modelDocMeasure (n k) ω (fun _ ↦ α₀)) := htv_hell
          have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hs2.le)
          simpa [hs2.ne', div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h2
        have hdens_le : C_dens * √(Real.log (max (m k : ℝ) (n k : ℝ)) / (m k : ℝ)) ≤
            (1 / (2 * √2)) * C₁ * C ^ γ * √(a k) := by
          have hs2 : 0 < √2 := Real.sqrt_pos.mpr zero_lt_two
          have hcd : C_dens ≤ (1 / (2 * √2)) * C₁ * C ^ γ := by
            calc C_dens = (2 * √2 * C_dens) / (2 * √2) := by
                  field_simp [hs2.ne']
              _ ≤ (C₁ * C ^ γ) / (2 * √2) := by gcongr
              _ = (1 / (2 * √2)) * C₁ * C ^ γ := by ring
          exact mul_le_mul hcd (Real.sqrt_le_sqrt ha_ge_logmax) (Real.sqrt_nonneg _)
            (by positivity)
        exact hdens_le.trans hhell
    calc (η k x).real {ω | C * ε k ≤ unionHausdorff T ω.topicMap ωstar.topicMap}
        ≤ (η k x).real ({ω | C * ε k ≤ unionHausdorff T ω.topicMap ωstar.topicMap} ∩ sieve ∪
            sieveᶜ) :=
          measureReal_mono fun ω hω ↦ by
            by_cases hs : ω ∈ sieve
            · exact Or.inl ⟨hω, hs⟩
            · exact Or.inr hs
      _ ≤ (η k x).real ({ω | C * ε k ≤ unionHausdorff T ω.topicMap ωstar.topicMap} ∩ sieve) +
            (η k x).real sieveᶜ := measureReal_union_le _ _
      _ ≤ (η k x).real {ω | C_dens * √(Real.log (max (m k : ℝ) (n k : ℝ)) / (m k : ℝ)) ≤
            hellingerMetric (modelDocMeasure (n k) ωstar (fun _ ↦ α₀))
              (modelDocMeasure (n k) ω (fun _ ↦ α₀))} + 0 :=
          add_le_add (measureReal_mono hU_sub) hsieve_zero.le
      _ = _ := add_zero _
  have hrhs_tend := hdens η hη_post δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_tend
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hsub_ev] with k hkx
  have _ := isProbabilityMeasure_corpusMeasure (m k) (n k) ωstar (fun _ ↦ hα₀)
  exact measureReal_mono fun x hx ↦ hx.trans (hkx x)

end ParameterContractionRate

end Papers.arxiv_2408_14327
