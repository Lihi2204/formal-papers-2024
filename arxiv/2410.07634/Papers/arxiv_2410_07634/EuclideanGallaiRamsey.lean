module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabel McGuigan, Katherine Pan, "Bipartite
   and Euclidean Gallai-Ramsey Theory", arXiv:2410.07634 (v1), https://arxiv.org/abs/2410.07634v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07634.Defs
public import Papers.arxiv_2410_07634.ZarankiewiczBipartite
public import Papers.arxiv_2410_07634.SmallBipartite

/-!
# Euclidean Gallai–Ramsey Numbers and Product Closure Equivalence

Formalizes Sections 3 and 4 of `arXiv:2410.07634v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`): the edge-to-Euclidean translation lemma via
$\phi_{n_1, n_2, a, b}$, linear-in-$r$ Euclidean Gallai–Ramsey bounds for Cartesian products of
regular simplices, dimension-$pq + 2$ Euclidean Gallai–Ramsey bounds for pairs of regular
simplices, linear-in-$r$ bounds for right prismatic polytopes and rectangles, the equivalence
between Gallai–Ramsey Cartesian product closure and every Gallai–Ramsey configuration being
Ramsey, and the non-sphericity and non-Ramseyness of the collinear configuration $l_3$.

## Main declarations

- `Papers.arxiv_2410_07634.edgeColoringOfEuclidean`,
  `Papers.arxiv_2410_07634.edgeConfigMap_bijOn`,
  `Papers.arxiv_2410_07634.exists_rainbow_euclideanProd_of_hasOrientedRainbow`,
  `Papers.arxiv_2410_07634.exists_mono_euclideanProd_of_hasOrientedMono`: edge coloring of
  $K_{n_1, n_2}$ pulled back from $\mathbb{E}^{n_1 + n_2}$ along $\phi$, bijectivity onto
  $Q_{n_1, a} \ast Q_{n_2, b}$, and congruence transfer for rainbow and monochromatic copies.
- `Papers.arxiv_2410_07634.oriented_bipartite_to_euclidean`,
  `Papers.arxiv_2410_07634.bipartite_to_euclidean_of_eq_side`: translation from oriented (or
  equal-side-length unoriented) bipartite Gallai–Ramsey properties to Euclidean Gallai–Ramsey
  arrow relations on products of regular simplices.
- `Papers.arxiv_2410_07634.euclidean_simplex_product_gallaiRamsey_const`,
  `Papers.arxiv_2410_07634.euclidean_simplex_product_linear`,
  `Papers.arxiv_2410_07634.euclidean_simplex_pair_linear`: linear-in-$r$ Euclidean Gallai–Ramsey
  bounds for Cartesian products and factor pairs of regular simplices.
- `Papers.arxiv_2410_07634.euclidean_simplex_gallaiRamsey`,
  `Papers.arxiv_2410_07634.euclidean_simplex_gallaiRamsey_regularSimplexCoord`:
  $\mathbb{E}^{pq + 2} \xrightarrow{r} (\Delta_p, \Delta_q)_{\mathrm{GR}}$ for regular simplices.
- `Papers.arxiv_2410_07634.euclidean_prism_polytope_gallaiRamsey`,
  `Papers.arxiv_2410_07634.euclidean_rectangle_gallaiRamsey`: right prismatic polytope
  ($t \ge 2$) and $8r + 36$ rectangle Euclidean Gallai–Ramsey bounds.
- `Papers.arxiv_2410_07634.GallaiRamseyProductClosure`,
  `Papers.arxiv_2410_07634.arrowsRamsey_of_arrowsGallaiRamsey_euclideanProd_simplex`,
  `Papers.arxiv_2410_07634.gallaiRamseyProductClosure_iff_forall_isEuclideanRamsey`,
  `Papers.arxiv_2410_07634.collinearThreeConfig_not_spherical_and_not_ramsey`: product closure
  equivalence and properties of $l_3$.

## Source correspondence

- `\label{translation}` (`euclidean.tex:11-30`):
  `Papers.arxiv_2410_07634.edgeColoringOfEuclidean`,
  `Papers.arxiv_2410_07634.edgeConfigMap_bijOn`,
  `Papers.arxiv_2410_07634.oriented_bipartite_to_euclidean`,
  `Papers.arxiv_2410_07634.bipartite_to_euclidean_of_eq_side`.
- `\label{thm:simplex_product}` (`introduction.tex:66-68`,
  `euclidean.tex:32`):
  `Papers.arxiv_2410_07634.euclidean_simplex_product_gallaiRamsey_const`,
  `Papers.arxiv_2410_07634.euclidean_simplex_product_linear`,
  `Papers.arxiv_2410_07634.euclidean_simplex_pair_linear`.
- `\label{thm:simplex}` (`introduction.tex:70-72`,
  `euclidean.tex:32`):
  `Papers.arxiv_2410_07634.euclidean_simplex_gallaiRamsey`,
  `Papers.arxiv_2410_07634.euclidean_simplex_gallaiRamsey_regularSimplexCoord`.
- `\label{thm:prism_polytope}` and rectangle specialization `8r + 36`
  (`introduction.tex:74-81`, `euclidean.tex:32`):
  `Papers.arxiv_2410_07634.euclidean_prism_polytope_gallaiRamsey`,
  `Papers.arxiv_2410_07634.euclidean_rectangle_gallaiRamsey`.
- `\label{pt}`, equivalence theorem, and $l_3$ properties
  (`future.tex:11-26`):
  `Papers.arxiv_2410_07634.GallaiRamseyProductClosure`,
  `Papers.arxiv_2410_07634.arrowsRamsey_of_arrowsGallaiRamsey_euclideanProd_simplex`,
  `Papers.arxiv_2410_07634.gallaiRamseyProductClosure_iff_forall_isEuclideanRamsey`,
  `Papers.arxiv_2410_07634.collinearThreeConfig_not_spherical_and_not_ramsey`.

## Formalization Notes

- In `\label{thm:prism_polytope}` (`introduction.tex:74-77`), $Q_t = \Delta_1(a) \ast
  \Delta_{t - 1}(b)$ is derived via `\label{translation}` from `\label{thm:K_2t}`, which requires
  $t \ge 2$; at $t = 1$ the integer formula $(6(t - 1) - 1)r + 3(t - 1)(r + 1) +
  2(t - 1)\binom{6(t - 1)}{2} + 3 = 3 - r$ evaluates to $0$ at $r = 3$ (and negative integers for
  $r \ge 4$), where $\mathbb{E}^0 \not\xrightarrow{3} (Q_{2, 1} \ast Q_{1, 1}, Q_{2, 1} \ast
  Q_{1, 1})_{\mathrm{GR}}$ (`erratum_prism_polytope_at_t_one`).
-/

public section

namespace Papers.arxiv_2410_07634

/-! ### 1. Induced Bipartite Edge Colorings and Product Congruence Bridges -/

section EmbeddingBridges

/-- Edge labeling of `completeBipartiteGraph (Fin n₁) (Fin n₂)` induced by a point coloring
`c : EuclideanSpace ℝ (Fin (n₁ + n₂)) → κ` along `edgeConfigMap n₁ n₂ a b`, assigning to each
edge between `.inl i` and `.inr j` the color `c (edgeConfigMap n₁ n₂ a b (i, j))`. -/
noncomputable def edgeColoringOfEuclidean {n₁ n₂ : ℕ} {κ : Type*} (a b : ℝ)
    (c : EuclideanSpace ℝ (Fin (n₁ + n₂)) → κ) :
    (completeBipartiteGraph (Fin n₁) (Fin n₂)).EdgeLabeling κ :=
  SimpleGraph.EdgeLabeling.mk
    (fun (x y : Fin n₁ ⊕ Fin n₂) ↦
      (x.rec
        (fun i ↦ (y.rec
          (fun _ h ↦ False.elim (h.elim (fun h₁ ↦ Bool.noConfusion h₁.2)
            (fun h₂ ↦ Bool.noConfusion h₂.1)))
          (fun j _ ↦ c (edgeConfigMap n₁ n₂ a b (i, j))) :
            (completeBipartiteGraph (Fin n₁) (Fin n₂)).Adj (.inl i) y → κ))
        (fun j ↦ (y.rec
          (fun i _ ↦ c (edgeConfigMap n₁ n₂ a b (i, j)))
          (fun _ h ↦ False.elim (h.elim (fun h₁ ↦ Bool.noConfusion h₁.1)
            (fun h₂ ↦ Bool.noConfusion h₂.2))) :
            (completeBipartiteGraph (Fin n₁) (Fin n₂)).Adj (.inr j) y → κ)) :
        (completeBipartiteGraph (Fin n₁) (Fin n₂)).Adj x y → κ))
    (by
      rintro (i | j) (i' | j') h
      · exact False.elim (by simp at h)
      · rfl
      · rfl
      · exact False.elim (by simp at h))

/-- Definitional unfolding of `edgeColoringOfEuclidean`. -/
lemma edgeColoringOfEuclidean_def {n₁ n₂ : ℕ} {κ : Type*} (a b : ℝ)
    (c : EuclideanSpace ℝ (Fin (n₁ + n₂)) → κ) :
    edgeColoringOfEuclidean a b c =
      SimpleGraph.EdgeLabeling.mk
        (fun (x y : Fin n₁ ⊕ Fin n₂) ↦
          (x.rec
            (fun i ↦ (y.rec
              (fun _ h ↦ False.elim (h.elim (fun h₁ ↦ Bool.noConfusion h₁.2)
                (fun h₂ ↦ Bool.noConfusion h₂.1)))
              (fun j _ ↦ c (edgeConfigMap n₁ n₂ a b (i, j))) :
                (completeBipartiteGraph (Fin n₁) (Fin n₂)).Adj (.inl i) y → κ))
            (fun j ↦ (y.rec
              (fun i _ ↦ c (edgeConfigMap n₁ n₂ a b (i, j)))
              (fun _ h ↦ False.elim (h.elim (fun h₁ ↦ Bool.noConfusion h₁.1)
                (fun h₂ ↦ Bool.noConfusion h₂.2))) :
                (completeBipartiteGraph (Fin n₁) (Fin n₂)).Adj (.inr j) y → κ)) :
            (completeBipartiteGraph (Fin n₁) (Fin n₂)).Adj x y → κ))
        (by
          rintro (i | j) (i' | j') h
          · exact False.elim (by simp at h)
          · rfl
          · rfl
          · exact False.elim (by simp at h)) := by rfl

/-- Evaluation of `edgeColoringOfEuclidean` on a left-to-right edge `(.inl i, .inr j)`. -/
@[simp, grind =]
theorem edgeColoringOfEuclidean_get_inl_inr {n₁ n₂ : ℕ} {κ : Type*} (a b : ℝ)
    (c : EuclideanSpace ℝ (Fin (n₁ + n₂)) → κ) (i : Fin n₁) (j : Fin n₂) :
    (edgeColoringOfEuclidean a b c).get (.inl i) (.inr j)
      (SimpleGraph.completeBipartiteGraph_adj_inl_inr i j) =
      c (edgeConfigMap n₁ n₂ a b (i, j)) := by
  rw [edgeColoringOfEuclidean_def, SimpleGraph.EdgeLabeling.get_mk]

/-- Evaluation of `edgeColoringOfEuclidean` on a right-to-left edge `(.inr j, .inl i)`. -/
@[simp, grind =]
theorem edgeColoringOfEuclidean_get_inr_inl {n₁ n₂ : ℕ} {κ : Type*} (a b : ℝ)
    (c : EuclideanSpace ℝ (Fin (n₁ + n₂)) → κ) (j : Fin n₂) (i : Fin n₁) :
    (edgeColoringOfEuclidean a b c).get (.inr j) (.inl i)
      (SimpleGraph.completeBipartiteGraph_adj_inr_inl j i) =
      c (edgeConfigMap n₁ n₂ a b (i, j)) := by
  rw [edgeColoringOfEuclidean_def, SimpleGraph.EdgeLabeling.get_mk]

/-- When `a ≠ 0` and `b ≠ 0`, `edgeConfigMap n₁ n₂ a b` restricts to a bijection from
`Set.univ : Set (Fin n₁ × Fin n₂)` onto
`(regularSimplexCoord n₁ a).euclideanProd (regularSimplexCoord n₂ b)`. -/
theorem edgeConfigMap_bijOn (n₁ n₂ : ℕ) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Set.BijOn (edgeConfigMap n₁ n₂ a b) Set.univ
      ((EuclideanSpace.regularSimplexCoord n₁ a).euclideanProd
        (EuclideanSpace.regularSimplexCoord n₂ b)) :=
  ⟨fun p _ ↦ edgeConfigMap_mem_euclideanProd n₁ n₂ a b p, (edgeConfigMap_injective ha hb).injOn,
    by rw [Set.SurjOn, Set.image_univ, range_edgeConfigMap]⟩

/-- An oriented rainbow `K_{s, t}` in `edgeColoringOfEuclidean a b c` produces a rainbow subset of
`Q_{n₁, a} * Q_{n₂, b}` congruent to `K₁.euclideanProd K₂`. -/
theorem exists_rainbow_euclideanProd_of_hasOrientedRainbow {n₁ n₂ d₁ d₂ s t : ℕ} {κ : Type*}
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 1 ≤ s) (ht : 1 ≤ t)
    {K₁ : Set (EuclideanSpace ℝ (Fin d₁))} {K₂ : Set (EuclideanSpace ℝ (Fin d₂))}
    (hK₁ : K₁.IsRegularSimplexConfig (s - 1) a)
    (hK₂ : K₂.IsRegularSimplexConfig (t - 1) b)
    {c : EuclideanSpace ℝ (Fin (n₁ + n₂)) → κ}
    (hrain : HasOrientedRainbowBipartite (edgeColoringOfEuclidean a b c) s t) :
    ∃ S₁ ⊆ (EuclideanSpace.regularSimplexCoord n₁ a).euclideanProd
        (EuclideanSpace.regularSimplexCoord n₂ b),
      (K₁.euclideanProd K₂).AreCongruent S₁ ∧ Set.IsRainbowConfig c S₁ := by
  obtain ⟨S, T, hS, hT, hdist⟩ := hasOrientedRainbowBipartite_iff.mp hrain
  refine ⟨edgeConfigMap n₁ n₂ a b ''
      ((S ×ˢ T : Finset (Fin n₁ × Fin n₂)) : Set (Fin n₁ × Fin n₂)), ?_,
    areCongruent_euclideanProd_image_edgeConfigMap ha hb hs ht hK₁ hK₂ hS hT, ?_⟩
  · rintro _ ⟨p, _, rfl⟩
    exact edgeConfigMap_mem_euclideanProd n₁ n₂ a b p
  · rw [Set.isRainbowConfig_image_iff (edgeConfigMap_injective ha.ne' hb.ne'),
      Set.isRainbowConfig_iff]
    rintro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ hcol
    rw [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
    by_contra hne
    exact hdist hp₁.1 hp₁.2 hp₂.1 hp₂.2 hne
      (by simpa only [Function.comp_apply, edgeColoringOfEuclidean_get_inl_inr] using hcol)

/-- An oriented monochromatic `K_{s, t}` in `edgeColoringOfEuclidean a b c` produces a
monochromatic subset of `Q_{n₁, a} * Q_{n₂, b}` congruent to `K₁.euclideanProd K₂`. -/
theorem exists_mono_euclideanProd_of_hasOrientedMono {n₁ n₂ d₁ d₂ s t : ℕ} {κ : Type*}
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 1 ≤ s) (ht : 1 ≤ t)
    {K₁ : Set (EuclideanSpace ℝ (Fin d₁))} {K₂ : Set (EuclideanSpace ℝ (Fin d₂))}
    (hK₁ : K₁.IsRegularSimplexConfig (s - 1) a)
    (hK₂ : K₂.IsRegularSimplexConfig (t - 1) b)
    {c : EuclideanSpace ℝ (Fin (n₁ + n₂)) → κ}
    (hmono : HasOrientedMonoBipartite (edgeColoringOfEuclidean a b c) s t) :
    ∃ S₂ ⊆ (EuclideanSpace.regularSimplexCoord n₁ a).euclideanProd
        (EuclideanSpace.regularSimplexCoord n₂ b),
      (K₁.euclideanProd K₂).AreCongruent S₂ ∧ Set.IsMonoConfig c S₂ := by
  obtain ⟨k, S, T, hS, hT, hcol⟩ := hasOrientedMonoBipartite_iff.mp hmono
  refine ⟨edgeConfigMap n₁ n₂ a b ''
      ((S ×ˢ T : Finset (Fin n₁ × Fin n₂)) : Set (Fin n₁ × Fin n₂)), ?_,
    areCongruent_euclideanProd_image_edgeConfigMap ha hb hs ht hK₁ hK₂ hS hT, ?_⟩
  · rintro _ ⟨p, _, rfl⟩
    exact edgeConfigMap_mem_euclideanProd n₁ n₂ a b p
  · rw [Set.isMonoConfig_image_iff, Set.isMonoConfig_iff]
    refine ⟨k, ?_⟩
    rintro ⟨u, v⟩ hp
    rw [Finset.mem_coe, Finset.mem_product] at hp
    simpa only [Function.comp_apply, edgeColoringOfEuclidean_get_inl_inr] using hcol u hp.1 v hp.2

/-- Swapping the factors of a Euclidean Cartesian product yields a congruent configuration. -/
theorem areCongruent_euclideanProd_swap {d₁ d₂ : ℕ}
    (K₁ : Set (EuclideanSpace ℝ (Fin d₁))) (K₂ : Set (EuclideanSpace ℝ (Fin d₂))) :
    (K₁.euclideanProd K₂).AreCongruent (K₂.euclideanProd K₁) := by
  rw [Set.areCongruent_def]
  let e : ↥(K₁.euclideanProd K₂) ≃ ↥(K₂.euclideanProd K₁) :=
    (Set.euclideanProdEquiv K₁ K₂).symm.trans
      ((Equiv.prodComm ↥K₁ ↥K₂).trans (Set.euclideanProdEquiv K₂ K₁))
  refine ⟨e, fun z₁ z₂ ↦ ?_⟩
  let p₁ := (Set.euclideanProdEquiv K₁ K₂).symm z₁
  let p₂ := (Set.euclideanProdEquiv K₁ K₂).symm z₂
  rw [((Set.euclideanProdEquiv K₁ K₂).apply_symm_apply z₁).symm,
    ((Set.euclideanProdEquiv K₁ K₂).apply_symm_apply z₂).symm]
  simp only [edist_dist]; refine congrArg ENNReal.ofReal ?_
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg]
  simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodComm_apply, Prod.fst_swap,
    Prod.snd_swap, Set.coe_euclideanProdEquiv_apply, EuclideanSpace.dist_concat_sq]; ring

/-- Taking the Cartesian product with a singleton on the left yields a configuration congruent to
the right factor. -/
theorem areCongruent_singleton_euclideanProd {d₁ d₂ : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d₁)) (K : Set (EuclideanSpace ℝ (Fin d₂))) :
    K.AreCongruent (({x₀} : Set (EuclideanSpace ℝ (Fin d₁))).euclideanProd K) := by
  rw [Set.euclideanProd_def, Set.image2_singleton_left]
  have hiso := EuclideanSpace.isometry_concat_right (d₂ := d₂) x₀
  exact Set.AreCongruent.of_isometry hiso hiso.injective

/-- Factor extraction for `EuclideanSpace.ArrowsGallaiRamsey`: if `K₂` and `K₃` are nonempty and
`ArrowsGallaiRamsey d r (K₁.euclideanProd K₂) (K₃.euclideanProd K₄)` holds, then
`ArrowsGallaiRamsey d r K₁ K₄` holds. -/
theorem arrowsGallaiRamsey_of_euclideanProd {d₁ d₂ d₃ d₄ d r : ℕ}
    {K₁ : Set (EuclideanSpace ℝ (Fin d₁))} {K₂ : Set (EuclideanSpace ℝ (Fin d₂))}
    {K₃ : Set (EuclideanSpace ℝ (Fin d₃))} {K₄ : Set (EuclideanSpace ℝ (Fin d₄))}
    (h₂ : K₂.Nonempty) (h₃ : K₃.Nonempty)
    (h : EuclideanSpace.ArrowsGallaiRamsey d r
      (K₁.euclideanProd K₂) (K₃.euclideanProd K₄)) :
    EuclideanSpace.ArrowsGallaiRamsey d r K₁ K₄ := by
  obtain ⟨L₁, hL₁sub, hK₁L₁⟩ := Set.exists_subset_euclideanProd_areCongruent_left K₁ h₂
  obtain ⟨L₄, hL₄sub, hK₄L₄⟩ := Set.exists_subset_euclideanProd_areCongruent_right K₄ h₃
  exact (h.mono_config hL₁sub hL₄sub).of_areCongruent hK₁L₁ hK₄L₄

end EmbeddingBridges

/-! ### 2. Bipartite-to-Euclidean Translation Lemmas -/

section Translation

private lemma exists_pos_regularSimplexConfig_pair {E₁ E₂ : Type*}
    [MetricSpace E₁] [MetricSpace E₂] {k₁ k₂ : ℕ} {a : ℝ} {K₁ : Set E₁} {K₂ : Set E₂}
    (h₁ : K₁.IsRegularSimplexConfig k₁ a) (h₂ : K₂.IsRegularSimplexConfig k₂ a) :
    ∃ a' > 0, K₁.IsRegularSimplexConfig k₁ a' ∧ K₂.IsRegularSimplexConfig k₂ a' := by
  by_cases hk₁ : 1 ≤ k₁
  · exact ⟨a, h₁.pos hk₁, h₁, h₂⟩
  by_cases hk₂ : 1 ≤ k₂
  · exact ⟨a, h₂.pos hk₂, h₁, h₂⟩
  obtain ⟨rfl, rfl⟩ : k₁ = 0 ∧ k₂ = 0 := ⟨by omega, by omega⟩
  obtain ⟨x₁, rfl⟩ := Set.ncard_eq_one.mp h₁.ncard_eq
  obtain ⟨x₂, rfl⟩ := Set.ncard_eq_one.mp h₂.ncard_eq
  exact ⟨1, zero_lt_one,
    Set.isRegularSimplexConfig_singleton x₁ 1,
    Set.isRegularSimplexConfig_singleton x₂ 1⟩

private lemma exists_pos_regularSimplexConfig_quad {E₁ E₂ E₃ E₄ : Type*}
    [MetricSpace E₁] [MetricSpace E₂] [MetricSpace E₃] [MetricSpace E₄]
    {k₁ k₂ k₃ k₄ : ℕ} {a : ℝ} {K₁ : Set E₁} {K₂ : Set E₂} {K₃ : Set E₃} {K₄ : Set E₄}
    (h₁ : K₁.IsRegularSimplexConfig k₁ a) (h₂ : K₂.IsRegularSimplexConfig k₂ a)
    (h₃ : K₃.IsRegularSimplexConfig k₃ a) (h₄ : K₄.IsRegularSimplexConfig k₄ a) :
    ∃ a' > 0, K₁.IsRegularSimplexConfig k₁ a' ∧ K₂.IsRegularSimplexConfig k₂ a' ∧
      K₃.IsRegularSimplexConfig k₃ a' ∧ K₄.IsRegularSimplexConfig k₄ a' := by
  by_cases hk : 1 ≤ k₁ ∨ 1 ≤ k₂ ∨ 1 ≤ k₃ ∨ 1 ≤ k₄
  · rcases hk with hk₁ | hk₂ | hk₃ | hk₄
    · exact ⟨a, h₁.pos hk₁, h₁, h₂, h₃, h₄⟩
    · exact ⟨a, h₂.pos hk₂, h₁, h₂, h₃, h₄⟩
    · exact ⟨a, h₃.pos hk₃, h₁, h₂, h₃, h₄⟩
    · exact ⟨a, h₄.pos hk₄, h₁, h₂, h₃, h₄⟩
  obtain ⟨rfl, rfl, rfl, rfl⟩ : k₁ = 0 ∧ k₂ = 0 ∧ k₃ = 0 ∧ k₄ = 0 := by omega
  obtain ⟨x₁, rfl⟩ := Set.ncard_eq_one.mp h₁.ncard_eq
  obtain ⟨x₂, rfl⟩ := Set.ncard_eq_one.mp h₂.ncard_eq
  obtain ⟨x₃, rfl⟩ := Set.ncard_eq_one.mp h₃.ncard_eq
  obtain ⟨x₄, rfl⟩ := Set.ncard_eq_one.mp h₄.ncard_eq
  exact ⟨1, zero_lt_one,
    Set.isRegularSimplexConfig_singleton x₁ 1, Set.isRegularSimplexConfig_singleton x₂ 1,
    Set.isRegularSimplexConfig_singleton x₃ 1, Set.isRegularSimplexConfig_singleton x₄ 1⟩

/-- Oriented bipartite-to-Euclidean Gallai–Ramsey translation: if every `Fin r`-coloring of
`completeBipartiteGraph (Fin n₁) (Fin n₂)` contains an oriented rainbow `K_{s₁, t₁}` or an
oriented monochromatic `K_{s₂, t₂}`, then every `r`-coloring of `ℝ^{n₁ + n₂}` contains a rainbow
copy of `K₁₁.euclideanProd K₁₂` or a monochromatic copy of `K₂₁.euclideanProd K₂₂`. -/
theorem oriented_bipartite_to_euclidean {n₁ n₂ r s₁ t₁ s₂ t₂ d₁₁ d₁₂ d₂₁ d₂₂ : ℕ}
    {a b : ℝ} (hs₁ : 1 ≤ s₁) (ht₁ : 1 ≤ t₁) (hs₂ : 1 ≤ s₂) (ht₂ : 1 ≤ t₂)
    {K₁₁ : Set (EuclideanSpace ℝ (Fin d₁₁))} {K₁₂ : Set (EuclideanSpace ℝ (Fin d₁₂))}
    {K₂₁ : Set (EuclideanSpace ℝ (Fin d₂₁))} {K₂₂ : Set (EuclideanSpace ℝ (Fin d₂₂))}
    (hK₁₁ : K₁₁.IsRegularSimplexConfig (s₁ - 1) a) (hK₁₂ : K₁₂.IsRegularSimplexConfig (t₁ - 1) b)
    (hK₂₁ : K₂₁.IsRegularSimplexConfig (s₂ - 1) a) (hK₂₂ : K₂₂.IsRegularSimplexConfig (t₂ - 1) b)
    (hGR : IsOrientedBipartiteGallaiRamsey n₁ n₂ (Fin r) s₁ t₁ s₂ t₂) :
    EuclideanSpace.ArrowsGallaiRamsey (n₁ + n₂) r
      (K₁₁.euclideanProd K₁₂) (K₂₁.euclideanProd K₂₂) := by
  obtain ⟨a', ha', hK₁₁', hK₂₁'⟩ := exists_pos_regularSimplexConfig_pair hK₁₁ hK₂₁
  obtain ⟨b', hb', hK₁₂', hK₂₂'⟩ := exists_pos_regularSimplexConfig_pair hK₁₂ hK₂₂
  rw [EuclideanSpace.arrowsGallaiRamsey_iff]; intro c
  rcases isOrientedBipartiteGallaiRamsey_iff.mp hGR (edgeColoringOfEuclidean a' b' c) with
      hrain | hmono
  · obtain ⟨S₁, _, hcongr, hrb⟩ :=
      exists_rainbow_euclideanProd_of_hasOrientedRainbow ha' hb' hs₁ ht₁ hK₁₁' hK₁₂' hrain
    exact Or.inl ⟨S₁, hcongr, hrb⟩
  · obtain ⟨S₂, _, hcongr, hmn⟩ :=
      exists_mono_euclideanProd_of_hasOrientedMono ha' hb' hs₂ ht₂ hK₂₁' hK₂₂' hmono
    exact Or.inr ⟨S₂, hcongr, hmn⟩

/-- Equal-side-length unoriented bipartite-to-Euclidean Gallai–Ramsey translation: when all
regular simplex factors share the same side length `a`, unoriented `SimpleGraph.IsGallaiRamsey` on
`completeBipartiteGraph (Fin n₁) (Fin n₂)` suffices to yield
`ArrowsGallaiRamsey (n₁ + n₂) r (K₁₁.euclideanProd K₁₂) (K₂₁.euclideanProd K₂₂)`. -/
theorem bipartite_to_euclidean_of_eq_side {n₁ n₂ r s₁ t₁ s₂ t₂ d₁₁ d₁₂ d₂₁ d₂₂ : ℕ}
    {a : ℝ} (hs₁ : 1 ≤ s₁) (ht₁ : 1 ≤ t₁) (hs₂ : 1 ≤ s₂) (ht₂ : 1 ≤ t₂)
    {K₁₁ : Set (EuclideanSpace ℝ (Fin d₁₁))} {K₁₂ : Set (EuclideanSpace ℝ (Fin d₁₂))}
    {K₂₁ : Set (EuclideanSpace ℝ (Fin d₂₁))} {K₂₂ : Set (EuclideanSpace ℝ (Fin d₂₂))}
    (hK₁₁ : K₁₁.IsRegularSimplexConfig (s₁ - 1) a) (hK₁₂ : K₁₂.IsRegularSimplexConfig (t₁ - 1) a)
    (hK₂₁ : K₂₁.IsRegularSimplexConfig (s₂ - 1) a) (hK₂₂ : K₂₂.IsRegularSimplexConfig (t₂ - 1) a)
    (hGR : (completeBipartiteGraph (Fin n₁) (Fin n₂)).IsGallaiRamsey (Fin r)
      (completeBipartiteGraph (Fin s₁) (Fin t₁))
      (completeBipartiteGraph (Fin s₂) (Fin t₂))) :
    EuclideanSpace.ArrowsGallaiRamsey (n₁ + n₂) r
      (K₁₁.euclideanProd K₁₂) (K₂₁.euclideanProd K₂₂) := by
  obtain ⟨a', ha', hK₁₁', hK₁₂', hK₂₁', hK₂₂'⟩ :=
    exists_pos_regularSimplexConfig_quad hK₁₁ hK₁₂ hK₂₁ hK₂₂
  rw [EuclideanSpace.arrowsGallaiRamsey_iff]; intro c
  rcases hGR (edgeColoringOfEuclidean a' a' c) with hrain | hmono
  · rw [SimpleGraph.EdgeLabeling.hasRainbowCopy_completeBipartiteGraph_fin_iff hs₁ ht₁] at hrain
    rcases hrain with ⟨S, T, hS, hT, h⟩ | ⟨S, T, hS, hT, h⟩
    · obtain ⟨S₁, _, hcongr, hrb⟩ := exists_rainbow_euclideanProd_of_hasOrientedRainbow
        ha' ha' hs₁ ht₁ hK₁₁' hK₁₂' (hasOrientedRainbowBipartite_iff.mpr ⟨S, T, hS, hT, h⟩)
      exact Or.inl ⟨S₁, hcongr, hrb⟩
    · obtain ⟨S₁, _, hcongr, hrb⟩ := exists_rainbow_euclideanProd_of_hasOrientedRainbow
        ha' ha' ht₁ hs₁ hK₁₂' hK₁₁' (hasOrientedRainbowBipartite_iff.mpr ⟨S, T, hS, hT, h⟩)
      exact Or.inl ⟨S₁, (areCongruent_euclideanProd_swap K₁₁ K₁₂).trans hcongr, hrb⟩
  · rw [SimpleGraph.EdgeLabeling.hasMonoCopy_completeBipartiteGraph_fin_iff hs₂ ht₂] at hmono
    rcases hmono with ⟨k, ⟨S, T, hS, hT, h⟩ | ⟨S, T, hS, hT, h⟩⟩
    · obtain ⟨S₂, _, hcongr, hmn⟩ := exists_mono_euclideanProd_of_hasOrientedMono
        ha' ha' hs₂ ht₂ hK₂₁' hK₂₂' (hasOrientedMonoBipartite_iff.mpr ⟨k, S, T, hS, hT, h⟩)
      exact Or.inr ⟨S₂, hcongr, hmn⟩
    · obtain ⟨S₂, _, hcongr, hmn⟩ := exists_mono_euclideanProd_of_hasOrientedMono
        ha' ha' ht₂ hs₂ hK₂₂' hK₂₁' (hasOrientedMonoBipartite_iff.mpr ⟨k, S, T, hS, hT, h⟩)
      exact Or.inr ⟨S₂, (areCongruent_euclideanProd_swap K₂₁ K₂₂).trans hcongr, hmn⟩

end Translation

/-! ### 3. Euclidean Gallai–Ramsey Bounds for Simplices, Products, Prisms, and Rectangles -/

section EuclideanBounds

private lemma arrowsGallaiRamsey_zero_colors {E₁ E₂ : Type*}
    [PseudoMetricSpace E₁] [PseudoMetricSpace E₂]
    (d : ℕ) (K₁ : Set E₁) (K₂ : Set E₂) :
    EuclideanSpace.ArrowsGallaiRamsey d 0 K₁ K₂ := by
  rw [EuclideanSpace.arrowsGallaiRamsey_iff]
  exact fun c ↦ Fin.elim0 (c 0)

/-- Explicit linear-in-`r` Euclidean Gallai–Ramsey bound for the Cartesian product
`K₁.euclideanProd K₂` of a regular `(s - 1)`-simplex of side length `a` and a regular
`(t - 1)`-simplex of side length `b`, with ambient dimension
`(2 * orientedBipartiteLinearConst s t) * r`. -/
theorem euclidean_simplex_product_gallaiRamsey_const {s t r d₁ d₂ : ℕ} {a b : ℝ}
    (hs : 1 ≤ s) (ht : 1 ≤ t)
    {K₁ : Set (EuclideanSpace ℝ (Fin d₁))} {K₂ : Set (EuclideanSpace ℝ (Fin d₂))}
    (hK₁ : K₁.IsRegularSimplexConfig (s - 1) a)
    (hK₂ : K₂.IsRegularSimplexConfig (t - 1) b) :
    EuclideanSpace.ArrowsGallaiRamsey ((2 * orientedBipartiteLinearConst s t) * r) r
      (K₁.euclideanProd K₂) (K₁.euclideanProd K₂) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact arrowsGallaiRamsey_zero_colors _ _ _
  · have hstep := oriented_bipartite_to_euclidean hs ht hs ht hK₁ hK₂ hK₁ hK₂
      (oriented_bipartite_gallaiRamsey_linear hs ht hr)
    rwa [show orientedBipartiteLinearConst s t * r + orientedBipartiteLinearConst s t * r =
      (2 * orientedBipartiteLinearConst s t) * r by ring] at hstep

/-- Linear-in-`r` Euclidean Gallai–Ramsey theorem for the Cartesian product `K₁.euclideanProd K₂`
of a regular `(s - 1)`-simplex of side length `a` and a regular `(t - 1)`-simplex of side length
`b`. -/
theorem euclidean_simplex_product_linear {s t d₁ d₂ : ℕ} {a b : ℝ}
    (hs : 1 ≤ s) (ht : 1 ≤ t)
    {K₁ : Set (EuclideanSpace ℝ (Fin d₁))} {K₂ : Set (EuclideanSpace ℝ (Fin d₂))}
    (hK₁ : K₁.IsRegularSimplexConfig (s - 1) a)
    (hK₂ : K₂.IsRegularSimplexConfig (t - 1) b) :
    ∃ C : ℕ, 0 < C ∧ ∀ r : ℕ,
      EuclideanSpace.ArrowsGallaiRamsey (C * r) r
        (K₁.euclideanProd K₂) (K₁.euclideanProd K₂) :=
  ⟨2 * orientedBipartiteLinearConst s t,
    Nat.mul_pos (by decide) (orientedBipartiteLinearConst_pos s t),
    fun _ ↦ euclidean_simplex_product_gallaiRamsey_const hs ht hK₁ hK₂⟩

/-- Factor-pair companion to `euclidean_simplex_product_linear`: for any regular `(s - 1)`-simplex
`K₁` of side length `a` and regular `(t - 1)`-simplex `K₂` of side length `b`, there exists
`C > 0` such that `ArrowsGallaiRamsey (C * r) r K₁ K₂` holds for all `r : ℕ`. -/
theorem euclidean_simplex_pair_linear {s t d₁ d₂ : ℕ} {a b : ℝ}
    (hs : 1 ≤ s) (ht : 1 ≤ t)
    {K₁ : Set (EuclideanSpace ℝ (Fin d₁))} {K₂ : Set (EuclideanSpace ℝ (Fin d₂))}
    (hK₁ : K₁.IsRegularSimplexConfig (s - 1) a)
    (hK₂ : K₂.IsRegularSimplexConfig (t - 1) b) :
    ∃ C : ℕ, 0 < C ∧ ∀ r : ℕ, EuclideanSpace.ArrowsGallaiRamsey (C * r) r K₁ K₂ := by
  obtain ⟨C, hC, hall⟩ := euclidean_simplex_product_linear hs ht hK₁ hK₂
  exact ⟨C, hC, fun r ↦ arrowsGallaiRamsey_of_euclideanProd hK₂.nonempty hK₁.nonempty (hall r)⟩

/-- Dimension-`p * q + 2` Euclidean Gallai–Ramsey theorem for pairs of regular simplices `Δp` and
`Δq` of dimensions `p` and `q` sharing side length `b : ℝ`, uniform across all color counts
`r : ℕ`. -/
theorem euclidean_simplex_gallaiRamsey {p q d₁ d₂ r : ℕ} {b : ℝ}
    {Δp : Set (EuclideanSpace ℝ (Fin d₁))} {Δq : Set (EuclideanSpace ℝ (Fin d₂))}
    (hΔp : Δp.IsRegularSimplexConfig p b) (hΔq : Δq.IsRegularSimplexConfig q b) :
    EuclideanSpace.ArrowsGallaiRamsey (p * q + 2) r Δp Δq := by
  let pt : Set (EuclideanSpace ℝ (Fin 1)) := {0}
  have hpt : pt.IsRegularSimplexConfig (1 - 1) 1 := Set.isRegularSimplexConfig_singleton 0 1
  have hstar : IsOrientedBipartiteGallaiRamsey 1 (p * q + 1) (Fin r) 1 (p + 1) 1 (q + 1) :=
    oriented_star_gallaiRamsey (p + 1) (q + 1) (p * q + 1) (by simp)
  have hprod := oriented_bipartite_to_euclidean
    le_rfl (Nat.succ_pos p) le_rfl (Nat.succ_pos q) hpt hΔp hpt hΔq hstar
  rw [Nat.add_comm 1 (p * q + 1)] at hprod
  exact hprod.of_areCongruent
    (areCongruent_singleton_euclideanProd 0 Δp)
    (areCongruent_singleton_euclideanProd 0 Δq)

/-- Coordinate specialization of `euclidean_simplex_gallaiRamsey`: for any `p, q, r : ℕ` and
`b > 0`, `ArrowsGallaiRamsey (p * q + 2) r (regularSimplexCoord (p + 1) b)
(regularSimplexCoord (q + 1) b)` holds. -/
theorem euclidean_simplex_gallaiRamsey_regularSimplexCoord {p q r : ℕ} {b : ℝ} (hb : 0 < b) :
    EuclideanSpace.ArrowsGallaiRamsey (p * q + 2) r
      (EuclideanSpace.regularSimplexCoord (p + 1) b)
      (EuclideanSpace.regularSimplexCoord (q + 1) b) :=
  euclidean_simplex_gallaiRamsey
    (EuclideanSpace.isRegularSimplexConfig_regularSimplexCoord p hb)
    (EuclideanSpace.isRegularSimplexConfig_regularSimplexCoord q hb)

/-- Linear-in-`r` Euclidean Gallai–Ramsey theorem for a right prismatic polytope
`L.euclideanProd Δ`, formed as the Cartesian product of a line segment `L` of length `a` and a
`(t - 1)`-dimensional regular simplex `Δ` of side length `b` (`2 ≤ t`), in ambient dimension
`prismDim t r`. -/
theorem euclidean_prism_polytope_gallaiRamsey {t r d₁ d₂ : ℕ} {a b : ℝ}
    (ht : 2 ≤ t)
    {L : Set (EuclideanSpace ℝ (Fin d₁))} {Δ : Set (EuclideanSpace ℝ (Fin d₂))}
    (hL : L.IsRegularSimplexConfig 1 a) (hΔ : Δ.IsRegularSimplexConfig (t - 1) b) :
    EuclideanSpace.ArrowsGallaiRamsey (prismDim t r) r
      (L.euclideanProd Δ) (L.euclideanProd Δ) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact arrowsGallaiRamsey_zero_colors _ _ _
  · rw [prismDim_eq_add]
    exact oriented_bipartite_to_euclidean (by decide) (by omega) (by decide) (by omega)
      hL hΔ hL hΔ (oriented_k2t_gallaiRamsey hr ht)

/-- Rectangle specialization (`t = 2`): for any two line segments `L₁` of length `a` and `L₂`
of length `b`, every `r`-coloring of `ℝ^{8 * r + 36}` contains either a rainbow or a
monochromatic rectangle congruent to `L₁.euclideanProd L₂`. -/
theorem euclidean_rectangle_gallaiRamsey {r d₁ d₂ : ℕ} {a b : ℝ}
    {L₁ : Set (EuclideanSpace ℝ (Fin d₁))} {L₂ : Set (EuclideanSpace ℝ (Fin d₂))}
    (hL₁ : L₁.IsRegularSimplexConfig 1 a) (hL₂ : L₂.IsRegularSimplexConfig 1 b) :
    EuclideanSpace.ArrowsGallaiRamsey (8 * r + 36) r
      (L₁.euclideanProd L₂) (L₁.euclideanProd L₂) := by
  simpa only [prismDim_two] using
    euclidean_prism_polytope_gallaiRamsey (le_refl 2) hL₁ hL₂

end EuclideanBounds

/-! ### 4. Product Closure Equivalence and the Collinear Configuration $l_3$ -/

section FutureWork

/-- Statement of Cartesian product closure for finite Euclidean Gallai–Ramsey configurations: if
`K₁` and `K₂` are finite Euclidean Gallai–Ramsey configurations, then `K₁.euclideanProd K₂` is
also Euclidean Gallai–Ramsey. -/
def GallaiRamseyProductClosure : Prop :=
  ∀ {n₁ n₂ : ℕ} {K₁ : Set (EuclideanSpace ℝ (Fin n₁))} {K₂ : Set (EuclideanSpace ℝ (Fin n₂))},
    K₁.Finite → K₂.Finite → EuclideanSpace.IsEuclideanGallaiRamsey K₁ →
      EuclideanSpace.IsEuclideanGallaiRamsey K₂ →
      EuclideanSpace.IsEuclideanGallaiRamsey (K₁.euclideanProd K₂)

/-- Definitional unfolding of `GallaiRamseyProductClosure`. -/
lemma gallaiRamseyProductClosure_def :
    GallaiRamseyProductClosure =
      (∀ {n₁ n₂ : ℕ} {K₁ : Set (EuclideanSpace ℝ (Fin n₁))}
        {K₂ : Set (EuclideanSpace ℝ (Fin n₂))},
        K₁.Finite → K₂.Finite → EuclideanSpace.IsEuclideanGallaiRamsey K₁ →
          EuclideanSpace.IsEuclideanGallaiRamsey K₂ →
          EuclideanSpace.IsEuclideanGallaiRamsey (K₁.euclideanProd K₂)) := by rfl

/-- Equivalence unfolding of `GallaiRamseyProductClosure`. -/
@[simp, grind =]
theorem gallaiRamseyProductClosure_iff :
    GallaiRamseyProductClosure ↔
      ∀ {n₁ n₂ : ℕ} {K₁ : Set (EuclideanSpace ℝ (Fin n₁))}
        {K₂ : Set (EuclideanSpace ℝ (Fin n₂))},
        K₁.Finite → K₂.Finite → EuclideanSpace.IsEuclideanGallaiRamsey K₁ →
          EuclideanSpace.IsEuclideanGallaiRamsey K₂ →
          EuclideanSpace.IsEuclideanGallaiRamsey (K₁.euclideanProd K₂) := by rfl

/-- Pigeonhole rainbow-obstruction step: if `K₁` is finite and nonempty and `K₂` is a regular
`r`-simplex configuration (having `r + 1` vertices, so `(K₁.euclideanProd K₂).ncard > r`), then
`ArrowsGallaiRamsey d r (K₁.euclideanProd K₂) (K₁.euclideanProd K₂)` forces
`ArrowsRamsey d r K₁`. -/
theorem arrowsRamsey_of_arrowsGallaiRamsey_euclideanProd_simplex {n₁ n₂ d r : ℕ} {a : ℝ}
    {K₁ : Set (EuclideanSpace ℝ (Fin n₁))} {K₂ : Set (EuclideanSpace ℝ (Fin n₂))}
    (hK₁_fin : K₁.Finite) (hK₁_ne : K₁.Nonempty) (hK₂ : K₂.IsRegularSimplexConfig r a)
    (hGR : EuclideanSpace.ArrowsGallaiRamsey d r
      (K₁.euclideanProd K₂) (K₁.euclideanProd K₂)) :
    EuclideanSpace.ArrowsRamsey d r K₁ := by
  have hnc₁ : 1 ≤ K₁.ncard := (Set.ncard_pos hK₁_fin).mpr hK₁_ne
  have hlt : r < (K₁.euclideanProd K₂).ncard := by
    rw [Set.ncard_euclideanProd, hK₂.ncard_eq]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self r) (Nat.le_mul_of_pos_left (r + 1) hnc₁)
  exact ((EuclideanSpace.arrowsGallaiRamsey_iff_arrowsRamsey_of_lt_ncard hlt).mp hGR)
    |>.of_euclideanProd_left hK₂.nonempty

/-- `GallaiRamseyProductClosure` holds if and only if every finite Euclidean Gallai–Ramsey
configuration is Euclidean Ramsey. -/
theorem gallaiRamseyProductClosure_iff_forall_isEuclideanRamsey :
    GallaiRamseyProductClosure ↔
      ∀ {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))},
        K.Finite → EuclideanSpace.IsEuclideanGallaiRamsey K →
          EuclideanSpace.IsEuclideanRamsey K := by
  rw [gallaiRamseyProductClosure_iff]
  refine ⟨fun hClosure _ K hK_fin hK_gr ↦
    EuclideanSpace.isEuclideanRamsey_of_forall_euclideanProd_isEuclideanGallaiRamsey
      hK_fin fun r _ ↦ hClosure hK_fin (EuclideanSpace.finite_regularSimplexCoord (r + 1) 1)
        hK_gr (EuclideanSpace.isEuclideanRamsey_regularSimplexCoord (r + 1) 1
          |>.isEuclideanGallaiRamsey),
    fun hall _ _ _ _ hK₁_fin hK₂_fin hK₁_gr hK₂_gr ↦
      ((hall hK₁_fin hK₁_gr).euclideanProd hK₁_fin (hall hK₂_fin hK₂_gr))
        |>.isEuclideanGallaiRamsey⟩

/-- The collinear three-point configuration `collinearThreeConfig` (`l₃ = {-1, 0, 1}`) is neither
spherical nor Euclidean Ramsey. -/
theorem collinearThreeConfig_not_spherical_and_not_ramsey :
    ¬ EuclideanSpace.collinearThreeConfig.IsSpherical ∧
      ¬ EuclideanSpace.IsEuclideanRamsey EuclideanSpace.collinearThreeConfig :=
  ⟨EuclideanSpace.not_isSpherical_collinearThreeConfig,
    EuclideanSpace.not_isEuclideanRamsey_collinearThreeConfig⟩

end FutureWork

end Papers.arxiv_2410_07634
