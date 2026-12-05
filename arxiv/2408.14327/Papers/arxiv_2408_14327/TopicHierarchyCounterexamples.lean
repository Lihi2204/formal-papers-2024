module

public import Papers.arxiv_2408_14327.TopicHierarchies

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
# Counterexamples for `augTreeHausdorff` and Proposition 1

Formalizes counterexamples for `TopicHierarchies.lean`:
- `exists_augTreeHausdorff_printed_typo_false` (`body.tex:280`, printed `ω₂, ω₂` typo),
- `exists_prop1_same_K_not_iso`, `exists_prop1_approx_hierarchy_false`,
  `exists_prop1_assumpA1_same_K_not_iso_and_not_approx` (`body.tex:297`),
- `exists_prop1_proof_eps_displacement_false` (`appendix.tex:136`),
- `exists_prop1_part2_no_hasGeTwoChildren_false` (`body.tex:298`).
-/

public section

namespace Papers.arxiv_2408_14327

open MeasureTheory Convexity
open scoped RealInnerProductSpace

section CommonWitnessHelpers

private def drtOfParent {K : ℕ} (p : Fin (K + 1) → Fin (K + 1))
    (hplt : ∀ u : Fin (K + 1), u ≠ 0 → p u < u) : DRT (Fin (K + 1)) where
  digraph := ⟨fun u v ↦ v ≠ 0 ∧ p v = u⟩
  isDRT := isDRT_iff.mpr ⟨Digraph.isOutForest_iff.mpr ⟨Digraph.isAcyclic_iff_exists_equiv_fin.mpr
    ⟨finCongr (Fintype.card_fin (K + 1)).symm, fun _ v ⟨hv, hp⟩ ↦ hp ▸ hplt v hv⟩,
    fun _ _ _ ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ h₁.symm.trans h₂⟩,
    0, fun _ h ↦ h.1 rfl, fun r hr ↦ by_contra fun hr0 ↦ hr (p r) ⟨hr0, rfl⟩⟩

private lemma drtOfParent_adj {K : ℕ} {p : Fin (K + 1) → Fin (K + 1)}
    {hplt : ∀ u, u ≠ 0 → p u < u} {u v : Fin (K + 1)} :
    (drtOfParent p hplt).digraph.Adj u v ↔ v ≠ 0 ∧ p v = u := Iff.rfl

private lemma drtOfParent_isSink {K : ℕ} {p : Fin (K + 1) → Fin (K + 1)}
    {hplt : ∀ u, u ≠ 0 → p u < u} {v : Fin (K + 1)} :
    (drtOfParent p hplt).digraph.IsSink v ↔ ∀ u, u ≠ 0 → p u ≠ v :=
  ⟨fun h u hu hp ↦ h u ⟨hu, hp⟩, fun h u ⟨hu, hp⟩ ↦ h u hu hp⟩

private lemma drtOfParent_leaf_prop {K : ℕ} (p : Fin (K + 1) → Fin (K + 1))
    {hplt : ∀ u, u ≠ 0 → p u < u} (P : Fin (K + 1) → Prop)
    (h : ∀ v, (∀ u, u ≠ 0 → p u ≠ v) → P v) (l : (drtOfParent p hplt).Leaf) : P l.1 :=
  h l.1 (drtOfParent_isSink.mp l.2)

private lemma drtOfParent_root {K : ℕ} (p : Fin (K + 1) → Fin (K + 1))
    (hplt : ∀ u, u ≠ 0 → p u < u) : (drtOfParent p hplt).root = 0 :=
  ((drtOfParent p hplt).eq_root_of_isSource (fun _ h ↦ h.1 rfl)).symm

private lemma drtOfParent_pvl_pair {K : ℕ} {p : Fin (K + 1) → Fin (K + 1)}
    (hplt : ∀ u, u ≠ 0 → p u < u) (v : Fin (K + 1)) (hv : v ≠ 0) (hp : p v = 0) :
    (drtOfParent p hplt).pathVertexList v = [0, v] := by
  rw [(drtOfParent p hplt).pathVertexList_of_adj (u := 0) (drtOfParent_adj.mpr ⟨hv, hp⟩),
    ← drtOfParent_root p hplt, (drtOfParent p hplt).pathVertexList_root]; rfl

private lemma drtOfParent_pvl_step {K : ℕ} {p : Fin (K + 1) → Fin (K + 1)}
    (hplt : ∀ u, u ≠ 0 → p u < u) (u v : Fin (K + 1)) {l : List (Fin (K + 1))}
    (hv : v ≠ 0) (hp : p v = u) (hl : (drtOfParent p hplt).pathVertexList u = l) :
    (drtOfParent p hplt).pathVertexList v = l ++ [v] := by
  rw [(drtOfParent p hplt).pathVertexList_of_adj (u := u) (drtOfParent_adj.mpr ⟨hv, hp⟩), hl]

private lemma drtOfParent_leafCount {K : ℕ} (p : Fin (K + 1) → Fin (K + 1))
    (hplt : ∀ u, u ≠ 0 → p u < u) : (drtOfParent p hplt).digraph.leafCount =
      (Finset.univ.filter fun u : Fin (K + 1) ↦ ∀ v ≠ 0, p v ≠ u).card := by
  rw [Digraph.leafCount_def, ← Set.ncard_coe_finset]; congr 1; ext u
  simp [Digraph.mem_leafSet_iff, drtOfParent_isSink]

private noncomputable def uniformLeafSimplex {K : ℕ} (T : DRT (Fin K)) :
    Convexity.StdSimplex ℝ T.Leaf := by
  classical
  let _ : Fintype T.Leaf := Fintype.ofFinite _
  have hpos : 0 < (Fintype.card T.Leaf : ℝ) :=
    have := T.leaf_nonempty; Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨Finsupp.equivFunOnFinite.symm (fun _ ↦ (Fintype.card T.Leaf : ℝ)⁻¹),
    fun _ ↦ inv_nonneg.mpr hpos.le, ?_⟩
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; simp [hpos.ne']

private lemma uniformLeafSimplex_apply {K : ℕ} (T : DRT (Fin K)) (l : T.Leaf) :
    (uniformLeafSimplex T).weights l = (T.digraph.leafCount : ℝ)⁻¹ := by
  classical
  dsimp [uniformLeafSimplex]; simp [fintype_card_drt_leaf]

private noncomputable def vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]
private noncomputable def vec3 (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, b, c]

private lemma vec2_mem {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + b = 1) :
    vec2 a b ∈ Metric.euclideanStdSimplex 2 :=
  Metric.mem_euclideanStdSimplex_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> simp [vec2, ha, hb], by simp [vec2, Fin.sum_univ_two, hs]⟩

private lemma vec3_mem {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a + b + c = 1) :
    vec3 a b c ∈ Metric.euclideanStdSimplex 3 :=
  Metric.mem_euclideanStdSimplex_iff.mpr ⟨fun i ↦ by fin_cases i <;> simp [vec3, ha, hb, hc],
    by simp [vec3, Fin.sum_univ_three]; linarith⟩

end CommonWitnessHelpers

/-- Counterexample refuting the printed `ω₂, ω₂` typo in Lemma 4.1 (`body.tex:280`). -/
theorem exists_augTreeHausdorff_printed_typo_false :
    ∃ ω₁ ω₂ ω₃ : ModelParam 1 2, ω₁ = ω₂ ∧
      augTreeHausdorff ω₁ ω₂ + augTreeHausdorff ω₂ ω₂ < augTreeHausdorff ω₁ ω₃ := by
  let T := drtOfParent (![0] : Fin 1 → Fin 1) fun u hu ↦ absurd (Fin.ext (by omega : u.1 = 0)) hu
  have hleaf : T.digraph.leafCount = 1 := by rw [drtOfParent_leafCount]; decide
  let mkT : (x : EuclideanSpace ℝ (Fin 2)) → x ∈ Metric.euclideanStdSimplex 2 → TopicMap 1 2 :=
    fun x hx ↦ ⟨fun _ ↦ x, fun a b _ ↦ Fin.ext (by omega : a.1 = b.1), fun _ ↦ hx⟩
  let ω₁ : ModelParam 1 2 :=
    ⟨1, T, hleaf, mkT (vec2 1 0) (vec2_mem zero_le_one le_rfl (by norm_num)), uniformLeafSimplex T⟩
  let ω₃ : ModelParam 1 2 :=
    ⟨1, T, hleaf, mkT (vec2 0 1) (vec2_mem le_rfl zero_le_one (by norm_num)), uniformLeafSimplex T⟩
  refine ⟨ω₁, ω₁, ω₃, rfl, ?_⟩; rw [augTreeHausdorff_self, add_zero]
  obtain ⟨σ, hσ⟩ := exists_equiv_augTreeHausdorff_eq ω₁ ω₃; obtain ⟨l⟩ := T.leaf_nonempty
  have hsingle : ∀ (ρ : TopicMap 1 2) (k : T.Leaf), componentPolytope T ρ k = {ρ 0} := fun ρ k ↦ by
    have hset : componentVertices T ρ k = {ρ 0} := by
      ext x; simp only [mem_componentVertices_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨u, _, h⟩ ↦ (Fin.ext (by omega) : u = 0) ▸ h.symm,
        fun h ↦ ⟨0, (Fin.ext (by omega) : k.1 = 0) ▸ T.self_mem_pathVertexList 0, h.symm⟩⟩
    rw [componentPolytope_def, hset, convexHull_singleton]
  have hne : vec2 1 0 ≠ vec2 0 1 := fun h ↦ by have := congrArg (· 0) h; norm_num [vec2] at this
  have hl_pos : 0 < Metric.hausdorffDist (componentPolytope ω₁.tree ω₁.topicMap l)
      (componentPolytope ω₃.tree ω₃.topicMap (σ l)) +
      |ω₁.pathProb.weights l - ω₃.pathProb.weights (σ l)| := by
    rw [hsingle _ l, hsingle _ (σ l), Metric.hausdorffDist_singleton]
    linarith [dist_pos.mpr hne, abs_nonneg (ω₁.pathProb.weights l - ω₃.pathProb.weights (σ l))]
  exact hσ ▸ (Finset.single_le_sum (fun k _ ↦ augCost_nonneg ω₁ ω₃ k (σ k))
    (DRT.mem_leafFinset _ l)).trans_lt' hl_pos


/-! ### 4. Proposition 1 Counterexamples -/

section Proposition1Counterexamples

private lemma mem_extremePoints_of_strict_max {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A : Set E} {θ : E} (hθ : θ ∈ A) (f : E →ₗ[ℝ] ℝ)
    (hf : ∀ a ∈ A, a ≠ θ → f a < f θ) : θ ∈ (convexHull ℝ A).extremePoints ℝ := by
  classical
  have hmax : ∀ z ∈ convexHull ℝ A, f z ≤ f θ ∧ (f z = f θ → z = θ) := fun z hz ↦ by
    rw [mem_convexHull_iff_exists_fintype] at hz; obtain ⟨ι, _, c, z', hnn, hsum, hzA, rfl⟩ := hz
    have hle : ∀ i, f (z' i) ≤ f θ := fun i ↦
      if h : z' i = θ then h ▸ le_rfl else (hf _ (hzA i) h).le
    have hfl : f (∑ i, c i • z' i) = ∑ i, c i * f (z' i) := by
      simp only [map_sum, map_smul, smul_eq_mul]
    refine ⟨hfl ▸ (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hle i) (hnn i))
      |>.trans_eq (by rw [← Finset.sum_mul, hsum, one_mul]), fun heq ↦ ?_⟩
    have hs : ∑ i : ι, c i * f θ = ∑ i : ι, c i * f (z' i) := by
      rw [← Finset.sum_mul, hsum, one_mul, ← hfl, heq]
    have h0 : ∑ i : ι, c i * (f θ - f (z' i)) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, hs, sub_self]
    have ht := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (hnn i) (sub_nonneg.mpr (hle i))).mp h0
    calc ∑ i : ι, c i • z' i = ∑ i : ι, c i • θ := Finset.sum_congr rfl fun i hi ↦ ?_
      _ = θ := by rw [← Finset.sum_smul, hsum, one_smul]
    rcases mul_eq_zero.mp (ht i hi) with hc0 | hf0
    · simp [hc0]
    · by_contra hne; linarith [hf (z' i) (hzA i) (fun h ↦ hne (by simp [h]))]
  refine mem_extremePoints.mpr ⟨subset_convexHull ℝ A hθ,
    fun x hx y hy ⟨a, b, ha, hb, hab, hxy⟩ ↦ ?_⟩
  have hfa := (hmax x hx).1; have hfb := (hmax y hy).1
  have hc : a * f x + b * f y = f θ := by
    simpa [map_add, map_smul, smul_eq_mul] using congrArg f hxy
  have hdiff0 : a * (f θ - f x) + b * (f θ - f y) = 0 := by
    calc a * (f θ - f x) + b * (f θ - f y) = (a + b) * f θ - (a * f x + b * f y) := by ring
      _ = 0 := by rw [hab, one_mul, hc, sub_self]
  exact ⟨(hmax x hx).2 (le_antisymm hfa (by_contra fun hlt ↦ by
      have := mul_pos ha (sub_pos.mpr (not_le.mp hlt))
      have := mul_nonneg hb.le (sub_nonneg.mpr hfb); linarith)),
    (hmax y hy).2 (le_antisymm hfb (by_contra fun hlt ↦ by
      have := mul_nonneg ha.le (sub_nonneg.mpr hfa)
      have := mul_pos hb (sub_pos.mpr (not_le.mp hlt)); linarith))⟩

private lemma assumpA1_pair {K V : ℕ} {T : DRT (Fin K)} {ρ : TopicMap K V} {l : T.Leaf}
    (a b : Fin K) (hab : a ≠ b) (hset : ∀ u, u ∈ T.pathVertexList l.1 ↔ u = a ∨ u = b) :
    ∀ u ∈ T.pathVertexList l.1, ρ u ∈ (componentPolytope T ρ l).extremePoints ℝ := by
  have aux : ∀ x y : Fin K, x ≠ y → (∀ v, v ∈ T.pathVertexList l.1 ↔ v = x ∨ v = y) →
      ρ x ∈ (componentPolytope T ρ l).extremePoints ℝ := fun x y hxy hxy_set ↦ by
    rw [componentPolytope_def]
    refine mem_extremePoints_of_strict_max ((mem_componentVertices_iff _ _ _).mpr
      ⟨x, (hxy_set x).mpr (.inl rfl), rfl⟩) (innerSL ℝ (ρ x - ρ y)).toLinearMap
      fun θ hθ hθne ↦ ?_
    obtain ⟨v, hv, rfl⟩ := (mem_componentVertices_iff _ _ _).mp hθ
    rcases (hxy_set v).mp hv with rfl | rfl
    · exact absurd rfl hθne
    · change inner ℝ (ρ x - ρ v) (ρ v) < inner ℝ (ρ x - ρ v) (ρ x)
      have hpos := norm_sub_pos_iff.mpr fun h ↦ hxy (ρ.injective h)
      have hsq : ‖ρ x - ρ v‖ ^ 2 = inner ℝ (ρ x - ρ v) (ρ x - ρ v) :=
        (real_inner_self_eq_norm_sq (F := EuclideanSpace ℝ (Fin V)) (ρ x - ρ v)).symm
      have hsub := inner_sub_right (𝕜 := ℝ) (ρ x - ρ v) (ρ x) (ρ v)
      linarith [sq_pos_iff.mpr hpos.ne']
  intro u hu; rcases (hset u).mp hu with rfl | rfl
  · exact aux _ b hab hset
  · exact aux _ a hab.symm fun v ↦ (hset v).trans or_comm

private lemma assumpA1_triple3 {K : ℕ} {T : DRT (Fin K)} {ρ : TopicMap K 3} {l : T.Leaf}
    (a b c : Fin K) (hset : ∀ u, u ∈ T.pathVertexList l.1 ↔ u = a ∨ u = b ∨ u = c)
    (ia ib ic : Fin 3) (ha : (ρ b) ia < (ρ a) ia ∧ (ρ c) ia < (ρ a) ia)
    (hb : (ρ a) ib < (ρ b) ib ∧ (ρ c) ib < (ρ b) ib)
    (hc : (ρ a) ic < (ρ c) ic ∧ (ρ b) ic < (ρ c) ic) :
    ∀ u ∈ T.pathVertexList l.1, ρ u ∈ (componentPolytope T ρ l).extremePoints ℝ := by
  have aux : ∀ x i, x ∈ T.pathVertexList l.1 →
      (∀ v, v ∈ T.pathVertexList l.1 → ρ v ≠ ρ x → (ρ v) i < (ρ x) i) →
      ρ x ∈ (componentPolytope T ρ l).extremePoints ℝ := fun x i hx hmax ↦ by
    rw [componentPolytope_def]
    refine mem_extremePoints_of_strict_max ((mem_componentVertices_iff _ _ _).mpr ⟨x, hx, rfl⟩)
      (EuclideanSpace.proj i).toLinearMap fun θ hθ hne ↦ ?_
    obtain ⟨v, hv, rfl⟩ := (mem_componentVertices_iff _ _ _).mp hθ; exact hmax v hv hne
  intro u hu; rcases (hset u).mp hu with rfl | rfl | rfl
  · exact aux _ ia hu fun v hv hne ↦ by
      rcases (hset v).mp hv with rfl | rfl | rfl <;> [exact absurd rfl hne; exact ha.1; exact ha.2]
  · exact aux _ ib hu fun v hv hne ↦ by
      rcases (hset v).mp hv with rfl | rfl | rfl <;> [exact hb.1; exact absurd rfl hne; exact hb.2]
  · exact aux _ ic hu fun v hv hne ↦ by
      rcases (hset v).mp hv with rfl | rfl | rfl <;> [exact hc.1; exact hc.2; exact absurd rfl hne]

private lemma assumpA2_two_leaves {K : ℕ} {T : DRT (Fin K)} {ρ : TopicMap K 3} {a b : Fin K}
    (hleaf : ∀ l : T.Leaf, l.1 = a ∨ l.1 = b) (i : Fin 3) (c : ℝ)
    (hsep : ∀ u ∈ T.pathVertexList b, (ρ u) i ≤ c)
    (hgt : ∃ u ∈ T.pathVertexList a, c < (ρ u) i) : AssumpA2 T ρ := by
  rw [assumpA2_iff]; intro l₁ l₂ hne heq
  have aux : ∀ {x y : T.Leaf}, x.1 = a → y.1 = b →
      componentPolytope T ρ x ≠ componentPolytope T ρ y := fun {x y} hx hy hxy ↦ by
    obtain ⟨u, hu, hlt⟩ := hgt
    have hmem : ρ u ∈ componentPolytope T ρ y := hxy ▸ componentPolytope_def _ _ _ ▸
      subset_convexHull ℝ _ ((mem_componentVertices_iff _ _ _).mpr ⟨u, hx ▸ hu, rfl⟩)
    have hsub : componentPolytope T ρ y ⊆ {z | (EuclideanSpace.proj i).toLinearMap z ≤ c} := by
      rw [componentPolytope_def]; refine convexHull_min (fun z hz ↦ ?_)
        (convex_halfSpace_le (EuclideanSpace.proj i).toLinearMap.isLinear c)
      obtain ⟨v, hv, rfl⟩ := (mem_componentVertices_iff _ _ _).mp hz; exact hsep v (hy ▸ hv)
    exact absurd (hsub hmem) (not_le.mpr hlt)
  rcases hleaf l₁ with hl₁ | hl₁ <;> rcases hleaf l₂ with hl₂ | hl₂
  · exact absurd (Subtype.ext (hl₁.trans hl₂.symm)) hne
  · exact aux hl₁ hl₂ heq
  · exact aux hl₂ hl₁ heq.symm
  · exact absurd (Subtype.ext (hl₁.trans hl₂.symm)) hne

private lemma componentPolytope_eq_range3 {K V : ℕ} {T : DRT (Fin K)} {ρ : TopicMap K V}
    {l : T.Leaf} {a b c : Fin K} (h : ∀ u, u ∈ T.pathVertexList l.1 ↔ u = a ∨ u = b ∨ u = c) :
    componentPolytope T ρ l = convexHull ℝ (Set.range ![ρ a, ρ b, ρ c]) := by
  rw [componentPolytope_def]; congr 1; ext θ; simp [mem_componentVertices_iff, h]; tauto

private lemma componentPolytope_eq_pair {K V : ℕ} {T : DRT (Fin K)} {ρ : TopicMap K V} {l : T.Leaf}
    {a b : Fin K} (h : T.pathVertexList l.1 = [a, b]) :
    componentPolytope T ρ l = convexHull ℝ ({ρ a, ρ b} : Set _) := by
  rw [componentPolytope_def]; congr 1; ext θ; rw [mem_componentVertices_iff, h]; constructor
  · rintro ⟨u, hu, rfl⟩; rcases (by simpa using hu : u = a ∨ u = b) with rfl | rfl <;> simp
  · rintro (rfl | rfl) <;> [exact ⟨a, by simp, rfl⟩; exact ⟨b, by simp, rfl⟩]

private lemma componentPolytope_eq_triple {K V : ℕ} {T : DRT (Fin K)} {ρ : TopicMap K V}
    {l : T.Leaf} (a b c : Fin K) (h : T.pathVertexList l.1 = [a, b, c]) :
    componentPolytope T ρ l = convexHull ℝ ({ρ a, ρ b, ρ c} : Set _) := by
  rw [componentPolytope_def]; congr 1; ext θ; rw [mem_componentVertices_iff, h]; constructor
  · rintro ⟨u, hu, rfl⟩
    rcases (by simpa [or_assoc] using hu : u = a ∨ u = b ∨ u = c) with rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl) <;> [exact ⟨a, by simp, rfl⟩; exact ⟨b, by simp, rfl⟩;
      exact ⟨c, by simp, rfl⟩]

private lemma drtOfParent_isEmpty_iso {K : ℕ} (p₁ p₂ : Fin (K + 1) → Fin (K + 1))
    (h₁ : ∀ u, u ≠ 0 → p₁ u < u) (h₂ : ∀ u, u ≠ 0 → p₂ u < u) {u₁ u₂ w : Fin (K + 1)}
    (hne : u₁ ≠ u₂) (hu₁ : u₁ ≠ 0 ∧ p₁ u₁ = 0) (hu₂ : u₂ ≠ 0 ∧ p₁ u₂ = 0)
    (hw : ∀ z : Fin (K + 1), z ≠ 0 ∧ p₂ z = 0 → z = w) :
    IsEmpty ((drtOfParent p₁ h₁).Iso (drtOfParent p₂ h₂)) := ⟨fun φ ↦ by
  have hadj : ∀ {u}, (drtOfParent p₁ h₁).digraph.Adj (drtOfParent p₁ h₁).root u →
      (drtOfParent p₂ h₂).digraph.Adj 0 (φ u) := fun h ↦ by
    have hr₂ : (drtOfParent p₂ h₂).root = 0 := drtOfParent_root _ _
    have h2 := φ.map_rel_iff.mpr h; rwa [φ.map_root, hr₂] at h2
  have h1 := hw _ (drtOfParent_adj.mp
    (hadj (by rw [drtOfParent_root]; exact drtOfParent_adj.mpr hu₁)))
  have h2 := hw _ (drtOfParent_adj.mp
    (hadj (by rw [drtOfParent_root]; exact drtOfParent_adj.mpr hu₂)))
  exact hne (φ.injective (h1.trans h2.symm))⟩

private lemma convexHull_triple_midpoint {E : Type*} [AddCommGroup E] [Module ℝ E] (a b : E) :
    convexHull ℝ ({a, (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b, b} : Set E) =
      convexHull ℝ ({a, b} : Set E) :=
  le_antisymm (convexHull_min (by
    rintro x (rfl | rfl | rfl)
    · exact subset_convexHull ℝ _ (by simp)
    · exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp)) (by norm_num) (by norm_num) (by norm_num)
    · exact subset_convexHull ℝ _ (by simp)) (convex_convexHull ℝ _))
    (convexHull_mono (by rintro x (rfl | rfl) <;> simp))

private lemma hausdorffDist_range3_lt {V : ℕ} {ε : ℝ}
    {a₁ a₂ a₃ b₁ b₂ b₃ : EuclideanSpace ℝ (Fin V)}
    (h₁ : dist a₁ b₁ < ε) (h₂ : dist a₂ b₂ < ε) (h₃ : dist a₃ b₃ < ε) :
    Metric.hausdorffDist (convexHull ℝ (Set.range ![a₁, a₂, a₃]))
      (convexHull ℝ (Set.range ![b₁, b₂, b₃])) < ε := by
  let f := ![a₁, a₂, a₃]; let g := ![b₁, b₂, b₃]
  have hi : ∀ φ : Fin 3 → EuclideanSpace ℝ (Fin V),
      Set.range φ = φ '' (Finset.univ : Finset (Fin 3)) := fun φ ↦ by ext x; simp
  rw [hi f, hi g]
  refine (Metric.hausdorffDist_convexHull_finset_image_le Finset.univ_nonempty f g).trans_lt
    ((Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ ?_)
  fin_cases i <;> [exact h₁; exact h₂; exact h₃]

private lemma hausdorffDist_sandwich_le {E : Type*} [PseudoMetricSpace E]
    {S₀ S' M : Set E} (hS₀ne : S₀.Nonempty) (hS₀ : IsCompact S₀)
    (hMne : M.Nonempty) (hM : IsCompact M) (hMS' : M ⊆ S') (hS'S₀ : S' ⊆ S₀) :
    Metric.hausdorffDist S₀ S' ≤ Metric.hausdorffDist S₀ M :=
  Metric.hausdorffDist_le_of_infDist Metric.hausdorffDist_nonneg
    (fun x hx ↦ (Metric.infDist_le_infDist_of_subset hMS' hMne (x := x)).trans
      (Metric.infDist_le_hausdorffDist_of_mem hx
        (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
          hS₀ne hMne hS₀.isBounded hM.isBounded)))
    (fun y hy ↦ by rw [Metric.infDist_zero_of_mem (hS'S₀ hy)]; exact Metric.hausdorffDist_nonneg)

/-- **Counterexample 1 for Proposition 1 (`body.tex:297`)**:
There exist `ω₀, ω' : ModelParam 2 3` with `ω₀` satisfying `(A1)` and `(A2)`,
`ω'.numNodes = ω₀.numNodes`, `augTreeHausdorff ω₀ ω' = 0 < ε` for every `ε > 0`, yet
`IsEmpty (ω₀.tree.Iso ω'.tree)` (when `ω'` places a midpoint topic on a path). -/
theorem exists_prop1_same_K_not_iso :
    ∃ ω₀ : ModelParam 2 3, AssumpA1 ω₀.tree ω₀.topicMap ∧ AssumpA2 ω₀.tree ω₀.topicMap ∧
      ∃ ω' : ModelParam 2 3, ω'.numNodes = ω₀.numNodes ∧
        (∀ ε > 0, augTreeHausdorff ω₀ ω' < ε) ∧ IsEmpty (ω₀.tree.Iso ω'.tree) := by
  let hplt0 : ∀ u : Fin 4, u ≠ 0 → (![0, 0, 1, 0] : Fin 4 → Fin 4) u < u := by decide
  let hplt' : ∀ u : Fin 4, u ≠ 0 → (![0, 0, 1, 1] : Fin 4 → Fin 4) u < u := by decide
  let T₀ := drtOfParent _ hplt0; let T' := drtOfParent _ hplt'
  have hleaf₀ : T₀.digraph.leafCount = 2 := by rw [drtOfParent_leafCount]; decide
  have hleaf' : T'.digraph.leafCount = 2 := by rw [drtOfParent_leafCount]; decide
  let θs : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
    ![vec3 1 0 0, vec3 (1 / 2) 0 (1 / 2), vec3 0 1 0, vec3 0 0 1]
  let ρ : TopicMap 4 3 := ⟨θs, fun a b hab ↦ by
    have h0 := congrArg (· 0) hab; have h1 := congrArg (· 1) hab
    fin_cases a <;> fin_cases b <;> first | rfl | simp [θs, vec3] at h0 h1,
    fun k ↦ by
      fin_cases k <;> exact vec3_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  let ω₀ : ModelParam 2 3 := ⟨4, T₀, hleaf₀, ρ, uniformLeafSimplex T₀⟩
  let ω' : ModelParam 2 3 := ⟨4, T', hleaf', ρ, uniformLeafSimplex T'⟩
  have hp0_1 : T₀.pathVertexList 1 = [0, 1] := drtOfParent_pvl_pair hplt0 1 (by decide) rfl
  have hp0_2 : T₀.pathVertexList 2 = [0, 1, 2] :=
    drtOfParent_pvl_step hplt0 1 2 (by decide) rfl hp0_1
  have hp0_3 : T₀.pathVertexList 3 = [0, 3] := drtOfParent_pvl_pair hplt0 3 (by decide) rfl
  have hp'_1 : T'.pathVertexList 1 = [0, 1] := drtOfParent_pvl_pair hplt' 1 (by decide) rfl
  have hp'_2 : T'.pathVertexList 2 = [0, 1, 2] :=
    drtOfParent_pvl_step hplt' 1 2 (by decide) rfl hp'_1
  have hp'_3 : T'.pathVertexList 3 = [0, 1, 3] :=
    drtOfParent_pvl_step hplt' 1 3 (by decide) rfl hp'_1
  have hsink₀ : ∀ l : T₀.Leaf, l.1 = 2 ∨ l.1 = 3 :=
    drtOfParent_leaf_prop ![0, 0, 1, 0] (fun v ↦ v = 2 ∨ v = 3) (by decide)
  have hA1 : AssumpA1 T₀ ρ := assumpA1_iff.mpr fun l u hu ↦ by
    rcases hsink₀ l with hl | hl
    · exact assumpA1_triple3 0 1 2 (fun v ↦ by simp [hl, hp0_2]) 0 2 1
        ⟨by simp [ρ, θs, vec3]; norm_num, by simp [ρ, θs, vec3]⟩
        ⟨by simp [ρ, θs, vec3], by simp [ρ, θs, vec3]⟩
        ⟨by simp [ρ, θs, vec3], by simp [ρ, θs, vec3]⟩ u hu
    · exact assumpA1_pair 0 3 (by decide) (fun v ↦ by simp [hl, hp0_3]) u hu
  have hA2 : AssumpA2 T₀ ρ := assumpA2_two_leaves hsink₀ 1 0
    (fun u hu ↦ by rw [hp0_3] at hu; rcases (by simpa using hu : u = 0 ∨ u = 3) with rfl | rfl <;>
      simp [ρ, θs, vec3]) ⟨2, by simp [hp0_2], by simp [ρ, θs, vec3]⟩
  let σ : T₀.Leaf ≃ T'.Leaf := Equiv.subtypeEquivRight fun v ↦ by
    simp only [T₀, T', drtOfParent_isSink]; fin_cases v <;> decide
  have hzero : augTreeHausdorff ω₀ ω' = 0 := (augTreeHausdorff_eq_zero_iff ω₀ ω').mpr ⟨σ, fun l ↦ by
    refine ⟨?_, by rw [uniformLeafSimplex_apply, uniformLeafSimplex_apply, hleaf₀, hleaf']⟩
    rcases hsink₀ l with hl | hl
    · rw [componentPolytope_eq_triple 0 1 2 (by rw [hl, hp0_2]),
        componentPolytope_eq_triple 0 1 2 (by rw [show (σ l).1 = 2 from hl, hp'_2])]
    · have hmid : ρ 1 = (1 / 2 : ℝ) • ρ 0 + (1 / 2 : ℝ) • ρ 3 := by
        ext i; fin_cases i <;> simp [ρ, θs, vec3]
      rw [componentPolytope_eq_pair (by rw [hl, hp0_3]),
        componentPolytope_eq_triple 0 1 3 (by rw [show (σ l).1 = 3 from hl, hp'_3]),
        hmid, convexHull_triple_midpoint]⟩
  exact ⟨ω₀, hA1, hA2, ω', rfl, fun ε hε ↦ hzero ▸ hε,
    drtOfParent_isEmpty_iso _ _ hplt0 hplt' (u₁ := 1) (u₂ := 3) (w := 1)
      (by decide) (by decide) (by decide) (by decide)⟩

/-- **Counterexample 2 for Proposition 1 (`body.tex:297`)**:
Even on `I = 1`, `ApproxTopicHierarchy (C₀ * ε)` fails for arbitrary `ε₀, C₀ > 0` if `ω'` is not
required to satisfy `(A1)`. -/
theorem exists_prop1_approx_hierarchy_false :
    ∃ ω₀ : ModelParam 1 2, AssumpA1 ω₀.tree ω₀.topicMap ∧ AssumpA2 ω₀.tree ω₀.topicMap ∧
      ∀ ε₀ > 0, ∀ C₀ > 0, ∃ ε > 0, ε ≤ ε₀ ∧ ∃ ω' : ModelParam 1 2,
        augTreeHausdorff ω₀ ω' < ε ∧
        ¬ ApproxTopicHierarchy (C₀ * ε) ω₀.tree ω₀.topicMap ω'.tree ω'.topicMap := by
  let hplt0 : ∀ u : Fin 2, u ≠ 0 → (![0, 0] : Fin 2 → Fin 2) u < u := by decide
  let hplt' : ∀ u : Fin 3, u ≠ 0 → (![0, 0, 1] : Fin 3 → Fin 3) u < u := by decide
  let T₀ := drtOfParent _ hplt0; let T' := drtOfParent _ hplt'
  have hleaf₀ : T₀.digraph.leafCount = 1 := by rw [drtOfParent_leafCount]; decide
  have hleaf' : T'.digraph.leafCount = 1 := by rw [drtOfParent_leafCount]; decide
  let θ₀ := ![vec2 1 0, vec2 0 1]; let θ' := ![vec2 1 0, vec2 (1 / 2) (1 / 2), vec2 0 1]
  let ρ₀ : TopicMap 2 2 := ⟨θ₀, fun a b hab ↦ by
    have h := congrArg (· 0) hab
    fin_cases a <;> fin_cases b <;> first | rfl | simp [θ₀, vec2] at h,
    fun k ↦ by fin_cases k <;> exact vec2_mem (by norm_num) (by norm_num) (by norm_num)⟩
  let ρ' : TopicMap 3 2 := ⟨θ', fun a b hab ↦ by
    have h := congrArg (· 0) hab
    fin_cases a <;> fin_cases b <;> first | rfl | simp [θ', vec2] at h,
    fun k ↦ by fin_cases k <;> exact vec2_mem (by norm_num) (by norm_num) (by norm_num)⟩
  let ω₀ : ModelParam 1 2 := ⟨2, T₀, hleaf₀, ρ₀, uniformLeafSimplex T₀⟩
  let ω' : ModelParam 1 2 := ⟨3, T', hleaf', ρ', uniformLeafSimplex T'⟩
  have hp0 : T₀.pathVertexList 1 = [0, 1] := drtOfParent_pvl_pair hplt0 1 (by decide) rfl
  have hp'2 : T'.pathVertexList 2 = [0, 1, 2] :=
    drtOfParent_pvl_step hplt' 1 2 (by decide) rfl (drtOfParent_pvl_pair hplt' 1 (by decide) rfl)
  have hsink₀ : ∀ l : T₀.Leaf, l.1 = 1 := drtOfParent_leaf_prop ![0, 0] (fun v ↦ v = 1) (by decide)
  have hsink' : ∀ l' : T'.Leaf, l'.1 = 2 :=
    drtOfParent_leaf_prop ![0, 0, 1] (fun v ↦ v = 2) (by decide)
  have hA1 : AssumpA1 T₀ ρ₀ := assumpA1_iff.mpr fun l ↦
    assumpA1_pair 0 1 (by decide) fun v ↦ by rw [hsink₀ l, hp0]; simp
  have hA2 : AssumpA2 T₀ ρ₀ := assumpA2_iff.mpr fun l₁ l₂ hne ↦
    absurd (Subtype.ext ((hsink₀ l₁).trans (hsink₀ l₂).symm)) hne
  refine ⟨ω₀, hA1, hA2, fun ε₀ hε₀ C₀ hC₀ ↦ ?_⟩
  let ε := min ε₀ (1 / (4 * C₀)); have hε : 0 < ε := lt_min hε₀ (by positivity)
  refine ⟨ε, hε, min_le_left _ _, ω', ?_, ?_⟩
  · obtain ⟨l₀⟩ := T₀.leaf_nonempty; obtain ⟨l'⟩ := T'.leaf_nonempty
    let σ : T₀.Leaf ≃ T'.Leaf := ⟨fun _ ↦ l', fun _ ↦ l₀,
      fun a ↦ Subtype.ext ((hsink₀ l₀).trans (hsink₀ a).symm),
      fun b ↦ Subtype.ext ((hsink' l').trans (hsink' b).symm)⟩
    have hzero : augTreeHausdorff ω₀ ω' = 0 := (augTreeHausdorff_eq_zero_iff ω₀ ω').mpr
      ⟨σ, fun l ↦ ⟨by
        have hmid : ρ' 1 = (1 / 2 : ℝ) • ρ₀ 0 + (1 / 2 : ℝ) • ρ₀ 1 := by
          ext i; fin_cases i <;> simp [ρ₀, ρ', θ₀, θ', vec2]
        rw [componentPolytope_eq_pair (by rw [hsink₀ l, hp0]),
          componentPolytope_eq_triple 0 1 2 (by rw [hsink' (σ l), hp'2])]
        change convexHull ℝ {ρ₀ 0, ρ₀ 1} = convexHull ℝ {ρ₀ 0, ρ' 1, ρ₀ 1}
        rw [hmid, convexHull_triple_midpoint],
        by rw [uniformLeafSimplex_apply, uniformLeafSimplex_apply, hleaf₀, hleaf']⟩⟩
    exact hzero.symm ▸ hε
  · rintro happrox; rw [approxTopicHierarchy_iff] at happrox
    obtain ⟨_, P₁, P₂, ⟨hne₁, _, hunion₁⟩, ⟨_, _, hunion₂⟩, τ, hball, -⟩ := happrox
    obtain ⟨A₂, hA₂, h1A₂⟩ := Set.mem_sUnion.mp (hunion₂ ▸ ⟨1, rfl⟩ : ρ' 1 ∈ ⋃₀ P₂)
    let A₁ := τ.symm ⟨A₂, hA₂⟩
    obtain ⟨θ, hθA₁⟩ := Set.nonempty_iff_ne_empty.mpr fun h ↦ hne₁ (h ▸ A₁.2)
    obtain ⟨u, rfl⟩ := (hunion₁ ▸ Set.mem_sUnion.mpr ⟨A₁.1, A₁.2, hθA₁⟩ : θ ∈ Set.range ρ₀)
    have hdist : ‖ρ₀ u - ρ' 1‖ < C₀ * ε := by
      have := hball A₁ (ρ₀ u) hθA₁ (ρ' 1); simp only [A₁, Equiv.apply_symm_apply] at this
      exact this h1A₂
    have hle : C₀ * ε ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hC₀.le).trans_eq (by field_simp)
    have hcoord := (PiLp.norm_apply_le (ρ₀ u - ρ' 1) 0).trans_lt (hdist.trans_le hle)
    fin_cases u <;> (simp [ρ₀, ρ', θ₀, θ', vec2] at hcoord; norm_num at hcoord)

/-- **Counterexample 3 for Proposition 1 (`body.tex:297`)**:
Even when `ω'` satisfies `(A1)`, `(A2)`, and `ω'.numNodes = ω₀.numNodes`, Proposition 1 Part 1
still fails if `ω₀` violates `NoExternalTopicInPolytope`. -/
theorem exists_prop1_assumpA1_same_K_not_iso_and_not_approx :
    ∃ ω₀ : ModelParam 2 3, AssumpA1 ω₀.tree ω₀.topicMap ∧ AssumpA2 ω₀.tree ω₀.topicMap ∧
      ∀ ε₀ > 0, ∀ C₀ > 0, ∃ ε > 0, ε ≤ ε₀ ∧ ∃ ω' : ModelParam 2 3,
        ω'.numNodes = ω₀.numNodes ∧
        AssumpA1 ω'.tree ω'.topicMap ∧ AssumpA2 ω'.tree ω'.topicMap ∧
        augTreeHausdorff ω₀ ω' < ε ∧ IsEmpty (ω₀.tree.Iso ω'.tree) ∧
        ¬ ApproxTopicHierarchy (C₀ * ε) ω₀.tree ω₀.topicMap ω'.tree ω'.topicMap := by
  let hplt0 : ∀ u : Fin 4, u ≠ 0 → (![0, 0, 0, 2] : Fin 4 → Fin 4) u < u := by decide
  let hplt' : ∀ u : Fin 4, u ≠ 0 → (![0, 0, 1, 1] : Fin 4 → Fin 4) u < u := by decide
  let T₀ := drtOfParent _ hplt0; let T' := drtOfParent _ hplt'
  have hleaf₀ : T₀.digraph.leafCount = 2 := by rw [drtOfParent_leafCount]; decide
  have hleaf' : T'.digraph.leafCount = 2 := by rw [drtOfParent_leafCount]; decide
  let θ₀ : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
    ![vec3 1 0 0, vec3 0 1 0, vec3 0 0 1, vec3 (1 / 2) (1 / 2) 0]
  let ρ₀ : TopicMap 4 3 := ⟨θ₀, fun a b hab ↦ by
    have h0 := congrArg (· 0) hab; have h1 := congrArg (· 1) hab
    fin_cases a <;> fin_cases b <;> first | rfl | simp [θ₀, vec3] at h0 h1,
    fun k ↦ by
      fin_cases k <;> exact vec3_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  let ω₀ : ModelParam 2 3 := ⟨4, T₀, hleaf₀, ρ₀, uniformLeafSimplex T₀⟩
  have hp0_1 : T₀.pathVertexList 1 = [0, 1] := drtOfParent_pvl_pair hplt0 1 (by decide) rfl
  have hp0_2 : T₀.pathVertexList 2 = [0, 2] := drtOfParent_pvl_pair hplt0 2 (by decide) rfl
  have hp0_3 : T₀.pathVertexList 3 = [0, 2, 3] :=
    drtOfParent_pvl_step hplt0 2 3 (by decide) rfl hp0_2
  have hp'_1 : T'.pathVertexList 1 = [0, 1] := drtOfParent_pvl_pair hplt' 1 (by decide) rfl
  have hp'_2 : T'.pathVertexList 2 = [0, 1, 2] :=
    drtOfParent_pvl_step hplt' 1 2 (by decide) rfl hp'_1
  have hp'_3 : T'.pathVertexList 3 = [0, 1, 3] :=
    drtOfParent_pvl_step hplt' 1 3 (by decide) rfl hp'_1
  have hsink₀ : ∀ l : T₀.Leaf, l.1 = 1 ∨ l.1 = 3 :=
    drtOfParent_leaf_prop ![0, 0, 0, 2] (fun v ↦ v = 1 ∨ v = 3) (by decide)
  have hsink' : ∀ l' : T'.Leaf, l'.1 = 2 ∨ l'.1 = 3 :=
    drtOfParent_leaf_prop ![0, 0, 1, 1] (fun v ↦ v = 2 ∨ v = 3) (by decide)
  have hA1 : AssumpA1 T₀ ρ₀ := assumpA1_iff.mpr fun l u hu ↦ by
    rcases hsink₀ l with hl | hl
    · exact assumpA1_pair 0 1 (by decide) (fun v ↦ by simp [hl, hp0_1]) u hu
    · exact assumpA1_triple3 0 2 3 (fun v ↦ by simp [hl, hp0_3]) 0 2 1
        ⟨by simp [ρ₀, θ₀, vec3], by simp [ρ₀, θ₀, vec3]; norm_num⟩
        ⟨by simp [ρ₀, θ₀, vec3], by simp [ρ₀, θ₀, vec3]⟩
        ⟨by simp [ρ₀, θ₀, vec3], by simp [ρ₀, θ₀, vec3]⟩ u hu
  have hA2 : AssumpA2 T₀ ρ₀ := assumpA2_two_leaves (a := 3) (b := 1) (fun l ↦ (hsink₀ l).symm) 2 0
    (fun u hu ↦ by rw [hp0_1] at hu; rcases (by simpa using hu : u = 0 ∨ u = 1) with rfl | rfl <;>
      simp [ρ₀, θ₀, vec3]) ⟨2, by simp [hp0_3], by simp [ρ₀, θ₀, vec3]⟩
  refine ⟨ω₀, hA1, hA2, fun ε₀ hε₀ C₀ hC₀ ↦ ?_⟩
  let t := min (1 / 16) (min (ε₀ / 4) (1 / (16 * C₀)))
  have ht_pos : 0 < t := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have ht_le : t ≤ 1 / 16 := min_le_left _ _
  let ε := 4 * t; have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ ε₀ := by
    have : t ≤ ε₀ / 4 := (min_le_right _ _).trans (min_le_left _ _); linarith
  have hCε_le : C₀ * ε ≤ 1 / 4 := by
    have htC : t ≤ 1 / (16 * C₀) := (min_le_right _ _).trans (min_le_right _ _)
    calc C₀ * ε = 4 * (C₀ * t) := by dsimp [ε]; ring
      _ ≤ 4 * (C₀ * (1 / (16 * C₀))) := by gcongr
      _ = 1 / 4 := by field_simp; norm_num
  let θ' : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
    ![vec3 1 0 0, vec3 (1 / 2) (1 / 2 - t) t, vec3 0 1 0, vec3 0 0 1]
  let ρ' : TopicMap 4 3 := ⟨θ', fun a b hab ↦ by
    have h0 := congrArg (· 0) hab; have h1 := congrArg (· 1) hab
    fin_cases a <;> fin_cases b <;> dsimp at h0 h1 <;> first | rfl | simp [θ', vec3] at h0 h1,
    fun k ↦ by fin_cases k <;> exact vec3_mem (by linarith) (by linarith) (by linarith) (by ring)⟩
  let ω' : ModelParam 2 3 := ⟨4, T', hleaf', ρ', uniformLeafSimplex T'⟩
  have hA1' : AssumpA1 T' ρ' := assumpA1_iff.mpr fun l' u hu ↦ by
    rcases hsink' l' with hl' | hl'
    · exact assumpA1_triple3 0 1 2 (fun v ↦ by simp [hl', hp'_2]) 0 2 1
        ⟨by simp [ρ', θ', vec3]; norm_num, by simp [ρ', θ', vec3]⟩
        ⟨by simp [ρ', θ', vec3]; linarith, by simp [ρ', θ', vec3]; linarith⟩
        ⟨by simp [ρ', θ', vec3], by simp [ρ', θ', vec3]; linarith⟩ u hu
    · exact assumpA1_triple3 0 1 3 (fun v ↦ by simp [hl', hp'_3]) 0 1 2
        ⟨by simp [ρ', θ', vec3]; norm_num, by simp [ρ', θ', vec3]⟩
        ⟨by simp [ρ', θ', vec3]; linarith, by simp [ρ', θ', vec3]; linarith⟩
        ⟨by simp [ρ', θ', vec3], by simp [ρ', θ', vec3]; linarith⟩ u hu
  have hA2' : AssumpA2 T' ρ' := assumpA2_two_leaves hsink' 1 (1 / 2) (fun u hu ↦ by
    rw [hp'_3] at hu; rcases (by simpa [or_assoc] using hu : u = 0 ∨ u = 1 ∨ u = 3) with
      rfl | rfl | rfl <;>
        [simp [ρ', θ', vec3]; (simp [ρ', θ', vec3]; linarith); simp [ρ', θ', vec3]])
    ⟨2, by simp [hp'_2], by simp [ρ', θ', vec3]; norm_num⟩
  have h1_0 : T₀.digraph.IsSink 1 := drtOfParent_isSink.mpr (by decide)
  have h3_0 : T₀.digraph.IsSink 3 := drtOfParent_isSink.mpr (by decide)
  have h2' : T'.digraph.IsSink 2 := drtOfParent_isSink.mpr (by decide)
  have h3' : T'.digraph.IsSink 3 := drtOfParent_isSink.mpr (by decide)
  let σ : T₀.Leaf ≃ T'.Leaf := ⟨fun l ↦ if l.1 = 1 then ⟨2, h2'⟩ else ⟨3, h3'⟩,
    fun l' ↦ if l'.1 = 2 then ⟨1, h1_0⟩ else ⟨3, h3_0⟩,
    fun l ↦ by rcases hsink₀ l with hl | hl <;> simp [Subtype.ext_iff, hl],
    fun l' ↦ by rcases hsink' l' with hl' | hl' <;> simp [Subtype.ext_iff, hl']⟩
  have hdiff_norm : dist (ρ₀ 3) (ρ' 1) < (3 / 2) * t := by
    rw [dist_eq_norm]
    have hsq : ‖ρ₀ 3 - ρ' 1‖ ^ 2 = 2 * t ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [ρ₀, ρ', θ₀, θ', vec3]; ring
    nlinarith [norm_nonneg (ρ₀ 3 - ρ' 1), sq_nonneg t]
  have h0eq : ρ₀ 0 = ρ' 0 := by ext i; fin_cases i <;> rfl
  have h12eq : ρ₀ 1 = ρ' 2 := by ext i; fin_cases i <;> rfl
  have h23eq : ρ₀ 2 = ρ' 3 := by ext i; fin_cases i <;> rfl
  have hhd_lt : ∀ l : T₀.Leaf,
      Metric.hausdorffDist (componentPolytope T₀ ρ₀ l) (componentPolytope T' ρ' (σ l)) <
        (3 / 2) * t := fun l ↦ by
    have hmid : ρ₀ 3 = (1 / 2 : ℝ) • ρ₀ 0 + (1 / 2 : ℝ) • ρ₀ 1 := by
      ext i; fin_cases i <;> simp [ρ₀, θ₀, vec3]
    rcases hsink₀ l with hl | hl
    · have hS0 : componentPolytope T₀ ρ₀ l = convexHull ℝ (Set.range ![ρ₀ 0, ρ₀ 3, ρ₀ 1]) := by
        have hrng : Set.range ![ρ₀ 0, ρ₀ 3, ρ₀ 1] = {ρ₀ 0, ρ₀ 3, ρ₀ 1} := by ext x; simp; tauto
        rw [componentPolytope_eq_pair (by rw [hl, hp0_1]), hrng, hmid, convexHull_triple_midpoint]
      rw [hS0, componentPolytope_eq_range3 (ρ := ρ') (l := σ l) (a := 0) (b := 1) (c := 2)
        fun u ↦ by simp [σ, hl, hp'_2]]
      exact hausdorffDist_range3_lt (by rw [h0eq, dist_self]; positivity) hdiff_norm
        (by rw [h12eq, dist_self]; positivity)
    · rw [componentPolytope_eq_range3 (ρ := ρ₀) (l := l) (a := 0) (b := 3) (c := 2)
          fun u ↦ by simp [hl, hp0_3]; tauto,
        componentPolytope_eq_range3 (ρ := ρ') (l := σ l) (a := 0) (b := 1) (c := 3)
          fun u ↦ by simp [σ, hl, hp'_3]]
      exact hausdorffDist_range3_lt (by rw [h0eq, dist_self]; positivity) hdiff_norm
        (by rw [h23eq, dist_self]; positivity)
  refine ⟨ε, hε_pos, hε_le, ω', rfl, hA1', hA2', ?_,
    drtOfParent_isEmpty_iso _ _ hplt0 hplt' (u₁ := 1) (u₂ := 2) (w := 1)
      (by decide) (by decide) (by decide) (by decide), ?_⟩
  · rw [augTreeHausdorff_def]; refine (csInf_le (Set.finite_range _).bddBelow ⟨σ, rfl⟩).trans_lt ?_
    have hsum_le : (∑ l ∈ T₀.leafFinset,
        (Metric.hausdorffDist (componentPolytope T₀ ρ₀ l) (componentPolytope T' ρ' (σ l)) +
          |(uniformLeafSimplex T₀).weights l - (uniformLeafSimplex T').weights (σ l)|)) ≤
        ∑ _ ∈ T₀.leafFinset, ((3 / 2) * t) := Finset.sum_le_sum fun l _ ↦ by
      rw [uniformLeafSimplex_apply, uniformLeafSimplex_apply, hleaf₀, hleaf', sub_self, abs_zero,
        add_zero]; exact (hhd_lt l).le
    refine hsum_le.trans_lt ?_; rw [Finset.sum_const, leafFinset_card_eq, hleaf₀, nsmul_eq_mul]
    norm_num; linarith
  · rintro happrox; rw [approxTopicHierarchy_iff] at happrox
    obtain ⟨_, _, _, _, _, τ, hball, hfwd, -⟩ := happrox
    obtain ⟨l₂, hl₂⟩ := hfwd ⟨1, h1_0⟩
    have h1_mem : ρ' 1 ∈ componentVertices T' ρ' l₂ := (mem_componentVertices_iff _ _ _).mpr ⟨1, by
      rcases hsink' l₂ with hl' | hl' <;> simp [hl', hp'_2, hp'_3], rfl⟩
    obtain ⟨A, ⟨θ, hθ0, hθA⟩, h1A⟩ := hl₂ (ρ' 1) h1_mem
    have hdist : ‖θ - ρ' 1‖ < C₀ * ε := hball A θ hθA (ρ' 1) h1A
    obtain ⟨u, hu, rfl⟩ := (mem_componentVertices_iff _ _ _).mp hθ0; rw [hp0_1] at hu
    rcases (by simpa using hu : u = 0 ∨ u = 1) with rfl | rfl
    · have hc : |1 - (1 / 2 : ℝ)| < 1 / 4 := by
        simpa [ρ₀, ρ', θ₀, θ', vec3] using
          (PiLp.norm_apply_le (ρ₀ 0 - ρ' 1) 0).trans_lt (hdist.trans_le hCε_le)
      norm_num at hc
    · have hc : |1 - (1 / 2 - t)| < 1 / 4 := by
        simpa [ρ₀, ρ', θ₀, θ', vec3] using
          (PiLp.norm_apply_le (ρ₀ 1 - ρ' 1) 1).trans_lt (hdist.trans_le hCε_le)
      rw [abs_of_nonneg (by linarith)] at hc; linarith

/-- **Counterexample 4 for Proposition 1 (`appendix.tex:136`)**:
Even when `ω'` has the same underlying tree `T₀`, both satisfy `(A1)`, and
`augTreeHausdorff ω₀ ω' < ε`, the vertex displacement bound can be as large as `> ε` (the sharp
bound is `< C₀ * ε`, not `< ε`). -/
theorem exists_prop1_proof_eps_displacement_false :
    ∃ ω₀ : ModelParam 1 3, AssumpA1 ω₀.tree ω₀.topicMap ∧ AssumpA2 ω₀.tree ω₀.topicMap ∧
      ∀ ε₀ > 0, ∃ ε > 0, ε ≤ ε₀ ∧
        ∃ (ρ' : TopicMap ω₀.numNodes 3) (π' : Convexity.StdSimplex ℝ ω₀.tree.Leaf),
          AssumpA1 ω₀.tree ρ' ∧
          augTreeHausdorff ω₀ ⟨ω₀.numNodes, ω₀.tree, ω₀.leafCount_eq, ρ', π'⟩ < ε ∧
          ∀ φ : ω₀.tree.Iso ω₀.tree, ∃ v : Fin ω₀.numNodes, ε ≤ ‖ω₀.topicMap v - ρ' (φ v)‖ := by
  let hplt0 : ∀ u : Fin 3, u ≠ 0 → (![0, 0, 1] : Fin 3 → Fin 3) u < u := by decide
  let T₀ := drtOfParent _ hplt0
  have hleaf₀ : T₀.digraph.leafCount = 1 := by rw [drtOfParent_leafCount]; decide
  let θ₀ : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
    ![vec3 1 0 0, vec3 0 1 0, vec3 (1 / 2) (1 / 4) (1 / 4)]
  let ρ₀ : TopicMap 3 3 := ⟨θ₀, fun a b hab ↦ by
    have h0 := congrArg (· 0) hab; have h1 := congrArg (· 1) hab
    fin_cases a <;> fin_cases b <;> first | rfl | simp [θ₀, vec3] at h0 h1,
    fun k ↦ by
      fin_cases k <;> exact vec3_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  let ω₀ : ModelParam 1 3 := ⟨3, T₀, hleaf₀, ρ₀, uniformLeafSimplex T₀⟩
  have hp2 : T₀.pathVertexList 2 = [0, 1, 2] :=
    drtOfParent_pvl_step hplt0 1 2 (by decide) rfl (drtOfParent_pvl_pair hplt0 1 (by decide) rfl)
  have hsink₀ : ∀ l : T₀.Leaf, l.1 = 2 :=
    drtOfParent_leaf_prop ![0, 0, 1] (fun v ↦ v = 2) (by decide)
  have h2sink : T₀.digraph.IsSink 2 := drtOfParent_isSink.mpr (by decide)
  have hA1 : AssumpA1 T₀ ρ₀ := assumpA1_iff.mpr fun l ↦
    assumpA1_triple3 0 1 2 (fun v ↦ by simp [hsink₀ l, hp2]) 0 1 2
      ⟨by simp [ρ₀, θ₀, vec3], by simp [ρ₀, θ₀, vec3]; norm_num⟩
      ⟨by simp [ρ₀, θ₀, vec3], by simp [ρ₀, θ₀, vec3]; norm_num⟩
      ⟨by simp [ρ₀, θ₀, vec3], by simp [ρ₀, θ₀, vec3]⟩
  have hA2 : AssumpA2 T₀ ρ₀ := assumpA2_iff.mpr fun l₁ l₂ hne ↦
    absurd (Subtype.ext ((hsink₀ l₁).trans (hsink₀ l₂).symm)) hne
  refine ⟨ω₀, hA1, hA2, fun ε₀ hε₀ ↦ ?_⟩
  let t := min (1 / 4) ε₀; have ht_pos : 0 < t := lt_min (by norm_num) hε₀
  have ht_le : t ≤ 1 / 4 := min_le_left _ _
  let ε := (4 / 5) * t; have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ ε₀ := by have : t ≤ ε₀ := min_le_right _ _; dsimp [ε]; linarith
  let θ' : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
    ![vec3 1 0 0, vec3 0 1 0, vec3 ((1 - t) / 2) ((1 + 3 * t) / 4) ((1 - t) / 4)]
  let ρ' : TopicMap 3 3 := ⟨θ', fun a b hab ↦ by
    have h0 := congrArg (· 0) hab
    fin_cases a <;> fin_cases b <;>
      first | rfl | (simp [θ', vec3] at h0; done) | (simp [θ', vec3] at h0; linarith),
    fun k ↦ by fin_cases k <;> exact vec3_mem (by linarith) (by linarith) (by linarith) (by ring)⟩
  have hA1' : AssumpA1 T₀ ρ' := assumpA1_iff.mpr fun l ↦
    assumpA1_triple3 0 1 2 (fun v ↦ by simp [hsink₀ l, hp2]) 0 1 2
      ⟨by simp [ρ', θ', vec3], by simp [ρ', θ', vec3]; linarith⟩
      ⟨by simp [ρ', θ', vec3], by simp [ρ', θ', vec3]; linarith⟩
      ⟨by simp [ρ', θ', vec3]; linarith, by simp [ρ', θ', vec3]; linarith⟩
  have hdist_lt : augTreeHausdorff ω₀ ⟨3, T₀, hleaf₀, ρ', uniformLeafSimplex T₀⟩ < ε := by
    obtain ⟨l₀⟩ := T₀.leaf_nonempty
    have hfin : T₀.leafFinset = {l₀} := by
      ext l; simp [DRT.mem_leafFinset, Subtype.ext_iff, hsink₀ l, hsink₀ l₀]
    rw [augTreeHausdorff_def]
    refine (csInf_le (Set.finite_range _).bddBelow ⟨Equiv.refl _, rfl⟩).trans_lt ?_
    rw [hfin, Finset.sum_singleton, Equiv.refl_apply, sub_self, abs_zero, add_zero]
    let q : EuclideanSpace ℝ (Fin 3) := (1 - t) • ρ' 2 + t • ρ' 0
    let M : Set (EuclideanSpace ℝ (Fin 3)) := convexHull ℝ (Set.range ![ρ' 0, ρ' 1, q])
    have hv_mem : ∀ (ρ : TopicMap 3 3) (i : Fin 3), ρ i ∈ componentPolytope T₀ ρ l₀ := fun ρ i ↦
      componentPolytope_def _ _ _ ▸ subset_convexHull ℝ _ ((mem_componentVertices_iff _ _ _).mpr
        ⟨i, by rw [hsink₀ l₀, hp2]; fin_cases i <;> simp, rfl⟩)
    have hq_mem : q ∈ componentPolytope T₀ ρ' l₀ := (convex_componentPolytope T₀ ρ' l₀)
      (hv_mem ρ' 2) (hv_mem ρ' 0) (by linarith) ht_pos.le (by ring)
    have hMS' : M ⊆ componentPolytope T₀ ρ' l₀ := convexHull_min (by
      rintro _ ⟨i, rfl⟩; fin_cases i <;> [exact hv_mem ρ' 0; exact hv_mem ρ' 1; exact hq_mem])
      (convex_componentPolytope T₀ ρ' l₀)
    have hS'S₀ : componentPolytope T₀ ρ' l₀ ⊆ componentPolytope T₀ ρ₀ l₀ := by
      rw [componentPolytope_def]; refine convexHull_min (fun v hv ↦ ?_)
        (convex_componentPolytope T₀ ρ₀ l₀)
      obtain ⟨u, _, rfl⟩ := (mem_componentVertices_iff _ _ _).mp hv
      fin_cases u
      · exact hv_mem ρ₀ 0
      · exact hv_mem ρ₀ 1
      · have h2eq : ρ' 2 = (1 - t) • ρ₀ 2 + t • ρ₀ 1 := by
          ext i; fin_cases i <;> simp [ρ₀, ρ', θ₀, θ', vec3] <;> ring
        exact h2eq ▸ (convex_componentPolytope T₀ ρ₀ l₀) (hv_mem ρ₀ 2) (hv_mem ρ₀ 1)
          (by linarith) ht_pos.le (by ring)
    have hS₀_eq := componentPolytope_eq_range3 (ρ := ρ₀) (l := l₀) (a := 0) (b := 1) (c := 2)
      fun u ↦ by simp [hsink₀ l₀, hp2]
    have hq_dist : dist (ρ₀ 2) q < ε := by
      rw [dist_eq_norm]
      have hsq : ‖ρ₀ 2 - q‖ ^ 2 = t ^ 2 * (8 - 16 * t + 14 * t ^ 2) / 16 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [q, ρ₀, ρ', θ₀, θ', vec3]; ring
      have hlt_sq : ‖ρ₀ 2 - q‖ ^ 2 < ε ^ 2 := by
        rw [hsq]; dsimp [ε]; nlinarith [sq_nonneg t, show 14 * t ^ 2 ≤ 16 * t by nlinarith]
      nlinarith [norm_nonneg (ρ₀ 2 - q)]
    have h0eq : ρ₀ 0 = ρ' 0 := by ext j; fin_cases j <;> rfl
    have h1eq : ρ₀ 1 = ρ' 1 := by ext j; fin_cases j <;> rfl
    have hS₀M : Metric.hausdorffDist (componentPolytope T₀ ρ₀ l₀) M < ε := by
      rw [hS₀_eq]
      exact hausdorffDist_range3_lt (by rw [h0eq, dist_self]; exact hε_pos)
        (by rw [h1eq, dist_self]; exact hε_pos) hq_dist
    exact (hausdorffDist_sandwich_le (componentPolytope_nonempty _ _ l₀)
      (isCompact_componentPolytope _ _ l₀) (Set.Nonempty.convexHull (Set.range_nonempty _))
      ((Set.finite_range _).isCompact_convexHull ℝ) hMS' hS'S₀).trans_lt hS₀M
  refine ⟨ε, hε_pos, hε_le, ρ', uniformLeafSimplex T₀, hA1', hdist_lt, fun φ ↦ ⟨2, ?_⟩⟩
  have hp_2 : φ 2 = 2 := by
    rw [← DRT.Iso.leafEquiv_apply_coe φ ⟨2, h2sink⟩]; exact hsink₀ _
  change ε ≤ ‖ρ₀ 2 - ρ' (φ 2)‖; rw [hp_2]
  have hsq : ‖ρ₀ 2 - ρ' 2‖ ^ 2 = (7 / 8) * t ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [ρ₀, ρ', θ₀, θ', vec3]; ring
  nlinarith [norm_nonneg (ρ₀ 2 - ρ' 2), sq_nonneg t,
    show ε ^ 2 ≤ (7 / 8) * t ^ 2 by dsimp [ε]; nlinarith [sq_nonneg t]]

/-- **Counterexample 5 for Proposition 1 Part 2 (`body.tex:298`)**:
Without `HasGeTwoChildren`, `ω, ω'` can both satisfy `(A1)` and `augTreeHausdorff ω ω' = 0`
while failing `IdenticalTopicHierarchy`. -/
theorem exists_prop1_part2_no_hasGeTwoChildren_false :
    ∃ ω ω' : ModelParam 1 3, AssumpA1 ω.tree ω.topicMap ∧ AssumpA1 ω'.tree ω'.topicMap ∧
      augTreeHausdorff ω ω' = 0 ∧
      ¬ IdenticalTopicHierarchy ω.tree ω.topicMap ω'.tree ω'.topicMap := by
  let hplt : ∀ u : Fin 3, u ≠ 0 → (![0, 0, 1] : Fin 3 → Fin 3) u < u := by decide
  let T := drtOfParent _ hplt
  let e := Equiv.swap (0 : Fin 3) 1; let T' := T.mapEquiv e; let ψ := T.isoMapEquiv e
  have hleaf : T.digraph.leafCount = 1 := by rw [drtOfParent_leafCount]; decide
  have hleaf' : T'.digraph.leafCount = 1 := ψ.leafCount_eq.trans hleaf
  let θs : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![vec3 1 0 0, vec3 0 1 0, vec3 0 0 1]
  let ρ : TopicMap 3 3 := ⟨θs, fun a b hab ↦ by
    have h0 := congrArg (· 0) hab; have h1 := congrArg (· 1) hab
    fin_cases a <;> fin_cases b <;> first | rfl | simp [θs, vec3] at h0 h1,
    fun k ↦ by
      fin_cases k <;> exact vec3_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  let ω : ModelParam 1 3 := ⟨3, T, hleaf, ρ, uniformLeafSimplex T⟩
  let ω' : ModelParam 1 3 := ⟨3, T', hleaf', ρ, uniformLeafSimplex T'⟩
  have hp2 : T.pathVertexList 2 = [0, 1, 2] :=
    drtOfParent_pvl_step hplt 1 2 (by decide) rfl (drtOfParent_pvl_pair hplt 1 (by decide) rfl)
  have hsink : ∀ l : T.Leaf, l.1 = 2 := drtOfParent_leaf_prop ![0, 0, 1] (fun v ↦ v = 2) (by decide)
  have hfin3 : ∀ u : Fin 3, u = 0 ∨ u = 1 ∨ u = 2 := fun u ↦ by fin_cases u <;> simp
  have hpath0 : ∀ l : T.Leaf, ∀ u, u ∈ T.pathVertexList l.1 := fun l u ↦ by
    rw [hsink l, hp2]; exact (by decide : ∀ u : Fin 3, u ∈ ([0, 1, 2] : List (Fin 3))) u
  have hpath' : ∀ l' : T'.Leaf, ∀ u, u ∈ T'.pathVertexList l'.1 ↔ u = 0 ∨ u = 1 ∨ u = 2 := by
    intro l' u; obtain ⟨l, rfl⟩ := ψ.leafEquiv.surjective l'
    have himg := ψ.pathVertexFinset_coe_image l.1; rw [← DRT.Iso.leafEquiv_apply_coe] at himg
    rw [← DRT.mem_pathVertexFinset_iff, ← Finset.mem_coe, ← himg, Set.mem_image]
    exact ⟨fun _ ↦ hfin3 u, fun _ ↦ ⟨e.symm u, Finset.mem_coe.mpr
      ((T.mem_pathVertexFinset_iff).mpr (hpath0 l (e.symm u))),
      by rw [T.isoMapEquiv_apply e, e.apply_symm_apply]⟩⟩
  have hA1 : AssumpA1 T ρ := assumpA1_iff.mpr fun l ↦
    assumpA1_triple3 0 1 2 (fun u ↦ by simp [hpath0 l u, hfin3 u]) 0 1 2
      ⟨by simp [ρ, θs, vec3], by simp [ρ, θs, vec3]⟩
      ⟨by simp [ρ, θs, vec3], by simp [ρ, θs, vec3]⟩
      ⟨by simp [ρ, θs, vec3], by simp [ρ, θs, vec3]⟩
  have hA1' : AssumpA1 T' ρ := assumpA1_iff.mpr fun l' ↦
    assumpA1_triple3 0 1 2 (hpath' l') 0 1 2
      ⟨by simp [ρ, θs, vec3], by simp [ρ, θs, vec3]⟩
      ⟨by simp [ρ, θs, vec3], by simp [ρ, θs, vec3]⟩
      ⟨by simp [ρ, θs, vec3], by simp [ρ, θs, vec3]⟩
  have hzero : augTreeHausdorff ω ω' = 0 := (augTreeHausdorff_eq_zero_iff ω ω').mpr
    ⟨ψ.leafEquiv, fun l ↦ ⟨by
      rw [componentPolytope_def, componentPolytope_def]; congr 1; ext θ
      simp only [mem_componentVertices_iff]
      exact ⟨fun ⟨u, _, hu⟩ ↦ ⟨u, (hpath' (ψ.leafEquiv l) u).mpr (hfin3 u), hu⟩,
        fun ⟨u, _, hu⟩ ↦ ⟨u, hpath0 l u, hu⟩⟩,
      by rw [uniformLeafSimplex_apply, uniformLeafSimplex_apply, hleaf, hleaf']⟩⟩
  refine ⟨ω, ω', hA1, hA1', hzero, fun hId ↦ ?_⟩
  obtain ⟨φ, hφ, -⟩ := identicalTopicHierarchy_iff_existsUnique_iso.mp hId
  have h0 : φ 0 = 0 := ρ.injective (hφ 0)
  have hrt : T.root = 0 := drtOfParent_root _ _
  have hrt' : T'.root = 1 := by simpa [T', ψ, hrt, e] using ψ.map_root.symm
  have hmap := φ.map_root; change φ T.root = T'.root at hmap; rw [hrt, hrt'] at hmap
  exact absurd (h0.symm.trans hmap) (by change (0 : Fin 3) ≠ 1; decide)

end Proposition1Counterexamples

end Papers.arxiv_2408_14327
