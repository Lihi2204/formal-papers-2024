module

public import Papers.arxiv_2408_14327.Identifiability
public import Papers.arxiv_2408_14327.TopicHierarchyCounterexamples

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Probability.Distributions.Dirichlet.Moments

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
# Identifiability Counterexamples (`arXiv:2408.14327`)

Counterexamples for Section 4.3 (`body.tex:341-353`, `369-381`, and `397`, `DRT4.pdf`):
- `thm1_c_imp_a_false`, `thm1_c_imp_b_false`: `(c) ⇒ (a)` and `(c) ⇒ (b)` fail in Theorems 1
  and 2 when `α ≠ α'` (`1` vs `2` on a 2-node tree).
- `thm1_equal_alpha_missing_A1_false`: even with equal `α = α' = 1`, `(c) ⇒ (b)` and `(c) ⇒ (a)`
  fail when `(A1)` fails on `ω'` (midpoint topic on a 3-node path).
- `remark6_exampleA`: non-identifiability of leaf count `I = 2` vs `I' = 1` when `(B1)` fails.
- `remark6_exampleB`: isomorphic DRTs (`T₁ ≅ T₂`) with identical topic set and `d_{ℍ+} > 0`
  generating identical mixing measures and document laws for all `n` when `(B1)` fails.
-/

public section

namespace Papers.arxiv_2408_14327

open MeasureTheory ProbabilityTheory Convexity TauCeti TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Common Witness and Moment Helpers -/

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

private lemma mem_extremePoints_of_strict_max {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A : Set E} {θ : E} (hθ : θ ∈ A) (f : E →ₗ[ℝ] ℝ)
    (hf : ∀ a ∈ A, a ≠ θ → f a < f θ) : θ ∈ (convexHull ℝ A).extremePoints ℝ := by
  classical
  have hmax : ∀ z ∈ convexHull ℝ A, f z ≤ f θ ∧ (f z = f θ → z = θ) := fun z hz ↦ by
    rw [mem_convexHull_iff_exists_fintype] at hz
    obtain ⟨ι, _, c, z', hnn, hsum, hzA, rfl⟩ := hz
    have hle (i) : f (z' i) ≤ f θ := if h : z' i = θ then h ▸ le_rfl else (hf _ (hzA i) h).le
    have hfl : f (∑ i, c i • z' i) = ∑ i, c i * f (z' i) := by
      simp only [map_sum, map_smul, smul_eq_mul]
    refine ⟨hfl ▸ (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hle i) (hnn i))
      |>.trans_eq (by rw [← Finset.sum_mul, hsum, one_mul]), fun heq ↦ ?_⟩
    have hs : ∑ i : ι, c i * f θ = ∑ i : ι, c i * f (z' i) := by
      rw [← Finset.sum_mul, hsum, one_mul, ← hfl, heq]
    have hsub0 : ∑ i : ι, c i * (f θ - f (z' i)) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, hs, sub_self]
    have ht := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (hnn i) (sub_nonneg.mpr (hle i))).mp hsub0
    refine (Finset.sum_congr rfl fun i hi ↦ ?_).trans
      ((Finset.sum_smul (s := Finset.univ) (f := c) (x := θ)).symm.trans (by rw [hsum, one_smul]))
    rcases mul_eq_zero.mp (ht i hi) with hc0 | hf0
    · simp [hc0]
    · by_contra hne; linarith [hf (z' i) (hzA i) (fun h ↦ hne (by simp [h]))]
  refine mem_extremePoints.mpr ⟨subset_convexHull ℝ A hθ,
    fun x hx y hy ⟨a, b, ha, hb, hab, hxy⟩ ↦ ?_⟩
  have hfa := (hmax x hx).1; have hfb := (hmax y hy).1
  have hc : a * f x + b * f y = f θ := by
    simpa [map_add, map_smul, smul_eq_mul] using congrArg f hxy
  have hdiff0 : a * (f θ - f x) + b * (f θ - f y) = 0 := by
    rw [show a * (f θ - f x) + b * (f θ - f y) = (a + b) * f θ - (a * f x + b * f y) by ring,
      hab, hc]; ring
  exact ⟨(hmax x hx).2 (le_antisymm hfa (by_contra fun hlt ↦ by
      linarith [mul_pos ha (sub_pos.mpr (not_le.mp hlt)),
        mul_nonneg hb.le (sub_nonneg.mpr hfb)])),
    (hmax y hy).2 (le_antisymm hfb (by_contra fun hlt ↦ by
      linarith [mul_nonneg ha.le (sub_nonneg.mpr hfa),
        mul_pos hb (sub_pos.mpr (not_le.mp hlt))]))⟩

private lemma assumpA1_pair {K V : ℕ} {T : DRT (Fin K)} {ρ : TopicMap K V} {l : T.Leaf}
    (a b : Fin K) (hab : a ≠ b) (hset : ∀ u, u ∈ T.pathVertexList l.1 ↔ u = a ∨ u = b) :
    ∀ u ∈ T.pathVertexList l.1, ρ u ∈ (componentPolytope T ρ l).extremePoints ℝ := by
  have aux : ∀ x y : Fin K, x ≠ y → (∀ v, v ∈ T.pathVertexList l.1 ↔ v = x ∨ v = y) →
      ρ x ∈ (componentPolytope T ρ l).extremePoints ℝ := fun x y hxy hxy_set ↦ by
    rw [componentPolytope_def]
    refine mem_extremePoints_of_strict_max ((mem_componentVertices_iff _ _ _).mpr
      ⟨x, (hxy_set x).mpr (.inl rfl), rfl⟩) (innerSL ℝ (ρ x - ρ y)).toLinearMap fun θ hθ hne ↦ ?_
    obtain ⟨v, hv, rfl⟩ := (mem_componentVertices_iff _ _ _).mp hθ
    rcases (hxy_set v).mp hv with rfl | rfl
    · exact absurd rfl hne
    · change inner ℝ (ρ x - ρ v) (ρ v) < inner ℝ (ρ x - ρ v) (ρ x)
      have hpos := norm_sub_pos_iff.mpr fun h ↦ hxy (ρ.injective h)
      have hsq : ‖ρ x - ρ v‖ ^ 2 = inner ℝ (ρ x - ρ v) (ρ x - ρ v) :=
        (real_inner_self_eq_norm_sq (F := EuclideanSpace ℝ (Fin V)) (ρ x - ρ v)).symm
      have hsub := inner_sub_right (𝕜 := ℝ) (ρ x - ρ v) (ρ x) (ρ v)
      linarith [sq_pos_iff.mpr hpos.ne']
  intro u hu; rcases (hset u).mp hu with rfl | rfl
  · exact aux _ b hab hset
  · exact aux _ a hab.symm fun v ↦ (hset v).trans or_comm

private lemma assumpA1_triple3_lin {K : ℕ} {T : DRT (Fin K)} {ρ : TopicMap K 3} {l : T.Leaf}
    (a b c : Fin K) (hset : ∀ u, u ∈ T.pathVertexList l.1 ↔ u = a ∨ u = b ∨ u = c)
    (fa fb fc : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)
    (ha : fa (ρ b) < fa (ρ a) ∧ fa (ρ c) < fa (ρ a))
    (hb : fb (ρ a) < fb (ρ b) ∧ fb (ρ c) < fb (ρ b))
    (hc : fc (ρ a) < fc (ρ c) ∧ fc (ρ b) < fc (ρ c)) :
    ∀ u ∈ T.pathVertexList l.1, ρ u ∈ (componentPolytope T ρ l).extremePoints ℝ := by
  have aux (x : Fin K) (f : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) (hx : x ∈ T.pathVertexList l.1)
      (hmax : ∀ v ∈ T.pathVertexList l.1, ρ v ≠ ρ x → f (ρ v) < f (ρ x)) :
      ρ x ∈ (componentPolytope T ρ l).extremePoints ℝ := by
    rw [componentPolytope_def]
    refine mem_extremePoints_of_strict_max ((mem_componentVertices_iff _ _ _).mpr ⟨x, hx, rfl⟩)
      f fun θ hθ hne ↦ by
        obtain ⟨v, hv, rfl⟩ := (mem_componentVertices_iff _ _ _).mp hθ; exact hmax v hv hne
  intro u hu; rcases (hset u).mp hu with rfl | rfl | rfl
  · exact aux _ fa hu fun v hv hne ↦ by
      rcases (hset v).mp hv with rfl | rfl | rfl <;> [exact absurd rfl hne; exact ha.1; exact ha.2]
  · exact aux _ fb hu fun v hv hne ↦ by
      rcases (hset v).mp hv with rfl | rfl | rfl <;> [exact hb.1; exact absurd rfl hne; exact hb.2]
  · exact aux _ fc hu fun v hv hne ↦ by
      rcases (hset v).mp hv with rfl | rfl | rfl <;> [exact hc.1; exact hc.2; exact absurd rfl hne]

private lemma assumpA2_two_leaves_lin {K : ℕ} {T : DRT (Fin K)} {ρ : TopicMap K 3} {a b : Fin K}
    (hleaf : ∀ l : T.Leaf, l.1 = a ∨ l.1 = b) (f : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) (c : ℝ)
    (hsep : ∀ u ∈ T.pathVertexList b, f (ρ u) ≤ c)
    (hgt : ∃ u ∈ T.pathVertexList a, c < f (ρ u)) : AssumpA2 T ρ := by
  rw [assumpA2_iff]; intro l₁ l₂ hne heq
  have aux {x y : T.Leaf} (hx : x.1 = a) (hy : y.1 = b) :
      componentPolytope T ρ x ≠ componentPolytope T ρ y := fun hxy ↦ by
    obtain ⟨u, hu, hlt⟩ := hgt
    have hmem : ρ u ∈ componentPolytope T ρ y := hxy ▸ componentPolytope_def _ _ _ ▸
      subset_convexHull ℝ _ ((mem_componentVertices_iff _ _ _).mpr ⟨u, hx ▸ hu, rfl⟩)
    have hsub : componentPolytope T ρ y ⊆ {z | f z ≤ c} := componentPolytope_def _ _ _ ▸
      convexHull_min (fun z hz ↦ by
        obtain ⟨v, hv, rfl⟩ := (mem_componentVertices_iff _ _ _).mp hz; exact hsep v (hy ▸ hv))
        (convex_halfSpace_le f.isLinear c)
    exact absurd (hsub hmem) (not_le.mpr hlt)
  rcases hleaf l₁ with hl₁ | hl₁ <;> rcases hleaf l₂ with hl₂ | hl₂
  · exact absurd (Subtype.ext (hl₁.trans hl₂.symm)) hne
  · exact aux hl₁ hl₂ heq
  · exact aux hl₂ hl₁ heq.symm
  · exact absurd (Subtype.ext (hl₁.trans hl₂.symm)) hne

private lemma statTV_pos_of_modelDocPMF_ne {n K₁ K₂ V : ℕ} {T₁ : DRT (Fin K₁)}
    {T₂ : DRT (Fin K₂)} (ω₁ : FixedTreeParam T₁ V) (ω₂ : FixedTreeParam T₂ V)
    {α₁ : T₁.Leaf → ℝ} {α₂ : T₂.Leaf → ℝ} (hα₁ : ∀ l, 0 < α₁ l) (hα₂ : ∀ l, 0 < α₂ l)
    (x : Fin n → Fin V) (hne : modelDocPMF n ω₁ α₁ x ≠ modelDocPMF n ω₂ α₂ x) :
    0 < statTV (modelDocMeasure n ω₁ α₁) (modelDocMeasure n ω₂ α₂) := by
  have _ := isProbabilityMeasure_modelDocMeasure n ω₁ hα₁
  have _ := isProbabilityMeasure_modelDocMeasure n ω₂ hα₂
  let f : (Fin n → Fin V) → ℝ := Set.indicator {x} 1
  have hbd : ∀ y, |f y| ≤ 1 := fun y ↦ by
    dsimp [f]; rw [Set.indicator_apply]; split_ifs <;> norm_num
  have hint (K' : ℕ) (T' : DRT (Fin K')) (ω' : FixedTreeParam T' V) (α' : T'.Leaf → ℝ) :
      ∫ y, f y ∂(modelDocMeasure n ω' α') = modelDocPMF n ω' α' x := by
    rw [integral_indicator_one (measurableSet_singleton x), Measure.real_def,
      modelDocMeasure_singleton, ENNReal.toReal_ofReal (modelDocPMF_nonneg n ω' α' x)]
  have htv := MeasureTheory.abs_integral_sub_le_mul_tvDist (μ := modelDocMeasure n ω₁ α₁)
    (ν := modelDocMeasure n ω₂ α₂) (measurable_of_countable f) hbd
  rw [hint K₁ T₁ ω₁ α₁, hint K₂ T₂ ω₂ α₂, one_mul] at htv
  rw [statTV_def]; linarith [abs_pos.mpr (sub_ne_zero.mpr hne)]

private lemma modelDocPMF_two_I1_eq {K V : ℕ} {T : DRT (Fin K)} (ω : FixedTreeParam T V)
    (l₀ : T.Leaf) (huniq : ∀ l : T.Leaf, l = l₀) (a : ℝ) (v : Fin V) :
    modelDocPMF 2 ω (fun _ ↦ a) ![v, v] =
      ∫ β, ((componentLinearMap T ω.topicMap l₀ β) v) ^ 2
        ∂(TauCeti.Probability.dirichletMeasure fun _ : Fin (T.pathLength l₀.1) ↦ a) := by
  classical
  have hfin : T.leafFinset = {l₀} := by ext l; simp [DRT.mem_leafFinset, huniq l]
  have _ : Fintype T.Leaf := Fintype.ofFinite _
  have hwt : ω.pathProb.weights l₀ = 1 := by
    have htot := ω.pathProb.total_of_fintype
    rwa [show (Finset.univ : Finset T.Leaf) = {l₀} by ext l; simp [huniq l],
      Finset.sum_singleton] at htot
  have hc : Continuous fun η : EuclideanSpace ℝ (Fin V) ↦ docLikelihood 2 η ![v, v] := by
    rw [show (fun η : EuclideanSpace ℝ (Fin V) ↦ docLikelihood 2 η ![v, v]) =
      fun η ↦ η v * η v from funext fun η ↦ by simp [docLikelihood_def, Fin.prod_univ_two]]
    exact (EuclideanSpace.proj v).continuous.mul (EuclideanSpace.proj v).continuous
  rw [modelDocPMF_eq_sum_componentDocPMF, hfin, Finset.sum_singleton, hwt, one_mul,
    componentDocPMF_def, componentMixingMeasure_def,
    integral_map (componentLinearMap T ω.topicMap l₀).continuous.aemeasurable
      hc.aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall fun β ↦ by
    simp [docLikelihood_def, Fin.prod_univ_two, sq])

private lemma mixingMeasure_singleton_leaf {K V : ℕ} {T : DRT (Fin K)}
    (ω : FixedTreeParam T V) (l₀ : T.Leaf) (huniq : ∀ l : T.Leaf, l = l₀)
    (hwt : ω.pathProb.weights l₀ = 1) (α : T.Leaf → ℝ) :
    mixingMeasure ω α = componentMixingMeasure T ω.topicMap l₀ (α l₀) := by
  have hfin : T.leafFinset = {l₀} := by ext l; simp [DRT.mem_leafFinset, huniq l]
  rw [mixingMeasure_def, hfin, Finset.sum_singleton, hwt, ENNReal.ofReal_one, one_smul]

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

end CommonWitnessHelpers

/-! ### 2. Counterexamples to `(c) ⇒ (a)` and `(c) ⇒ (b)` of Theorems 1 and 2 -/

section Theorem1And2Counterexamples

private lemma twoNode_hplt : ∀ u : Fin 2, u ≠ 0 → (![0, 0] : Fin 2 → Fin 2) u < u := by decide
private noncomputable def twoNodeDRT : DRT (Fin 2) := drtOfParent ![0, 0] twoNode_hplt
private noncomputable def twoNodeTopic : TopicMap 2 2 :=
  ⟨![vec2 1 0, vec2 0 1], fun u v huv ↦ by
    have h := congrArg (· 0) huv
    fin_cases u <;> fin_cases v <;> first | rfl | simp [vec2] at h,
    fun k ↦ by fin_cases k <;> exact vec2_mem (by norm_num) (by norm_num) (by norm_num)⟩

private lemma twoNode_leafCount : twoNodeDRT.digraph.leafCount = 1 := by
  rw [twoNodeDRT, drtOfParent_leafCount]; decide

private lemma uniformLeafSimplex_pos {K : ℕ} (T : DRT (Fin K)) :
    AssumpB2 (uniformLeafSimplex T) := assumpB2_iff.mpr fun l ↦ by
  classical
  let _ : Fintype T.Leaf := Fintype.ofFinite _
  rw [uniformLeafSimplex_apply]
  have := T.leaf_nonempty
  have : 0 < T.digraph.leafCount := by rw [← fintype_card_drt_leaf]; exact Fintype.card_pos
  positivity

private lemma twoNode_pvl : twoNodeDRT.pathVertexList 1 = [0, 1] :=
  drtOfParent_pvl_pair twoNode_hplt 1 (by decide) rfl

private lemma twoNode_sink (l : twoNodeDRT.Leaf) : l.1 = 1 :=
  drtOfParent_leaf_prop ![0, 0] (fun v ↦ v = 1) (by decide) l

private lemma twoNode_props :
    AssumpA1 twoNodeDRT twoNodeTopic ∧ AssumpA2 twoNodeDRT twoNodeTopic ∧
      AssumpB1 twoNodeDRT twoNodeTopic ∧ AssumpB2 (uniformLeafSimplex twoNodeDRT) ∧
      ∀ (a : ℝ), 0 < a →
        modelDocPMF 2 (⟨twoNodeTopic, uniformLeafSimplex twoNodeDRT⟩ : FixedTreeParam twoNodeDRT 2)
          (fun _ ↦ a) ![0, 0] = (a + 1) / (2 * (2 * a + 1)) := by
  obtain ⟨l₀⟩ := twoNodeDRT.leaf_nonempty
  have huniq (l : twoNodeDRT.Leaf) : l = l₀ :=
    Subtype.ext ((twoNode_sink l).trans (twoNode_sink l₀).symm)
  refine ⟨assumpA1_iff.mpr fun l ↦ assumpA1_pair 0 1 (by decide) fun u ↦ by
      rw [twoNode_sink l, twoNode_pvl]; simp,
    assumpA2_iff.mpr fun l₁ l₂ hne ↦ absurd ((huniq l₁).trans (huniq l₂).symm) hne,
    assumpB1_iff.mpr fun l₁ l₂ hne _ ↦ absurd ((huniq l₁).trans (huniq l₂).symm) hne,
    uniformLeafSimplex_pos twoNodeDRT, fun a ha ↦ ?_⟩
  have hlen : twoNodeDRT.pathLength l₀.1 = 2 := by
    rw [DRT.pathLength_def, twoNode_sink l₀, twoNode_pvl]; rfl
  rw [modelDocPMF_two_I1_eq (⟨twoNodeTopic, uniformLeafSimplex twoNodeDRT⟩ :
    FixedTreeParam twoNodeDRT 2) l₀ huniq a 0]
  have _ : Nonempty (Fin (twoNodeDRT.pathLength l₀.1)) :=
    Fin.pos_iff_nonempty.mp (twoNodeDRT.pathLength_pos l₀.1)
  let j₀ : Fin (twoNodeDRT.pathLength l₀.1) := ⟨0, by omega⟩
  let j₁ : Fin (twoNodeDRT.pathLength l₀.1) := ⟨1, by omega⟩
  have hpv0 : twoNodeDRT.pathVertex l₀.1 j₀ = 0 := by
    simp [DRT.pathVertex_def, twoNode_sink l₀, twoNode_pvl, j₀]
  have hpv1 : twoNodeDRT.pathVertex l₀.1 j₁ = 1 := by
    simp [DRT.pathVertex_def, twoNode_sink l₀, twoNode_pvl, j₁]
  have hlin (β : EuclideanSpace ℝ (Fin (twoNodeDRT.pathLength l₀.1))) :
      ((componentLinearMap twoNodeDRT twoNodeTopic l₀ β) 0) ^ 2 = β j₀ * β j₀ := by
    have h0 : (componentLinearMap twoNodeDRT twoNodeTopic l₀ β) 0 = β j₀ := by
      rw [componentLinearMap_apply]
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by
        have hj2 : j.1 < 2 := lt_of_lt_of_eq j.2 hlen
        have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
        rw [show j = j₁ from Fin.ext (by dsimp [j₁]; omega), hpv1]; simp [twoNodeTopic, vec2])
        (fun h ↦ absurd (Finset.mem_univ j₀) h)]
      rw [hpv0]; simp [twoNodeTopic, vec2]
    rw [h0, sq]
  change ∫ β, ((componentLinearMap twoNodeDRT twoNodeTopic l₀ β) 0) ^ 2 ∂_ = _
  simp_rw [hlin]
  rw [TauCeti.Probability.integral_mul_eval_dirichletMeasure (fun _ ↦ ha) j₀ j₀,
    covariance_self (X := fun β : EuclideanSpace ℝ (Fin (twoNodeDRT.pathLength l₀.1)) ↦ β j₀)
      (EuclideanSpace.proj j₀).continuous.aemeasurable,
    TauCeti.Probability.variance_eval_dirichletMeasure (fun _ ↦ ha) j₀]
  have hsum : (∑ _ : Fin (twoNodeDRT.pathLength l₀.1), a) = 2 * a := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hlen, nsmul_eq_mul]; ring
  rw [hsum]
  have hne0 : 2 * a ≠ 0 := (by positivity); have hne1 : 2 * a + 1 ≠ 0 := (by positivity)
  field_simp; ring

private noncomputable abbrev twoNodeOmega : ModelParam 1 2 :=
  ⟨2, twoNodeDRT, twoNode_leafCount, twoNodeTopic, uniformLeafSimplex twoNodeDRT⟩

private lemma twoNodeOmega_toFixed : twoNodeOmega.toFixedTreeParam =
    ⟨twoNodeTopic, uniformLeafSimplex twoNodeDRT⟩ :=
  FixedTreeParam.ext (ModelParam.toFixedTreeParam_topicMap twoNodeOmega)
    (ModelParam.toFixedTreeParam_pathProb twoNodeOmega)

/-- **Counterexample for Theorem 1 (`(c) ⇏ (a)`) and Theorem 2 (`(c) ⇏ (a)`)**:
with `I = I' = 1`, `K = K' = 2`, `(A1), (A2), (B1), (B2)` satisfied, and `augTreeHausdorff = 0`,
differing positive Dirichlet parameters (`α = 1` vs `α' = 2`) produce positive total variation at
document length `n = 2`. -/
theorem thm1_c_imp_a_false :
    ∃ (ω : ModelParam 1 2) (α α' : ω.tree.Leaf → ℝ),
      AssumpA1 ω.tree ω.topicMap ∧ AssumpA2 ω.tree ω.topicMap ∧
      AssumpB1 ω.tree ω.topicMap ∧ AssumpB2 ω.pathProb ∧
      (∀ l, 0 < α l) ∧ (∀ l, 0 < α' l) ∧ augTreeHausdorff ω ω = 0 ∧
      0 < statTV (modelDocMeasure 2 ω.toFixedTreeParam α)
        (modelDocMeasure 2 ω.toFixedTreeParam α') ∧
      ¬ (∀ n : ℕ, 1 ≤ n → statTV (modelDocMeasure n ω.toFixedTreeParam α)
        (modelDocMeasure n ω.toFixedTreeParam α') = 0) := by
  obtain ⟨hA1, hA2, hB1, hB2, hpmf⟩ := twoNode_props
  have hne : modelDocPMF 2 twoNodeOmega.toFixedTreeParam (fun _ ↦ 1) ![0, 0] ≠
      modelDocPMF 2 twoNodeOmega.toFixedTreeParam (fun _ ↦ 2) ![0, 0] := by
    rw [twoNodeOmega_toFixed, hpmf 1 zero_lt_one, hpmf 2 zero_lt_two]; norm_num
  have hpos := statTV_pos_of_modelDocPMF_ne twoNodeOmega.toFixedTreeParam
    twoNodeOmega.toFixedTreeParam (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_two) ![0, 0] hne
  exact ⟨twoNodeOmega, fun _ ↦ 1, fun _ ↦ 2, hA1, hA2, hB1, hB2, fun _ ↦ zero_lt_one,
    fun _ ↦ zero_lt_two, augTreeHausdorff_self twoNodeOmega, hpos,
    fun hall ↦ hpos.ne' (hall 2 (by omega))⟩

/-- **Counterexample for Theorem 1 (`(c) ⇏ (b)`) and Theorem 2 (`(c) ⇏ (b)`)**:
under the same hypotheses as `thm1_c_imp_a_false`, `statTV` does not converge to `0` as `n → ∞`. -/
theorem thm1_c_imp_b_false :
    ∃ (ω : ModelParam 1 2) (α α' : ω.tree.Leaf → ℝ),
      AssumpA1 ω.tree ω.topicMap ∧ AssumpA2 ω.tree ω.topicMap ∧
      AssumpB1 ω.tree ω.topicMap ∧ AssumpB2 ω.pathProb ∧
      (∀ l, 0 < α l) ∧ (∀ l, 0 < α' l) ∧ augTreeHausdorff ω ω = 0 ∧
      ¬ Filter.Tendsto (fun n ↦ statTV (modelDocMeasure n ω.toFixedTreeParam α)
        (modelDocMeasure n ω.toFixedTreeParam α')) Filter.atTop (nhds 0) := by
  obtain ⟨hA1, hA2, hB1, hB2, _⟩ := twoNode_props
  obtain ⟨l₀⟩ := twoNodeDRT.leaf_nonempty
  have huniq (l : twoNodeDRT.Leaf) : l = l₀ :=
    Subtype.ext ((twoNode_sink l).trans (twoNode_sink l₀).symm)
  have hlen : twoNodeDRT.pathLength l₀.1 = 2 := by
    rw [DRT.pathLength_def, twoNode_sink l₀, twoNode_pvl]; rfl
  refine ⟨twoNodeOmega, fun _ ↦ 1, fun _ ↦ 2, hA1, hA2, hB1, hB2, fun _ ↦ zero_lt_one,
    fun _ ↦ zero_lt_two, augTreeHausdorff_self twoNodeOmega, fun htend ↦ ?_⟩
  have hmix := mixingMeasure_eq_of_tendsto_statTV twoNodeOmega.toFixedTreeParam
    twoNodeOmega.toFixedTreeParam (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_two) htend
  have hwt : twoNodeOmega.toFixedTreeParam.pathProb.weights l₀ = 1 := by
    rw [twoNodeOmega_toFixed, uniformLeafSimplex_apply, twoNode_leafCount]; norm_num
  rw [mixingMeasure_singleton_leaf twoNodeOmega.toFixedTreeParam l₀ huniq hwt,
    mixingMeasure_singleton_leaf twoNodeOmega.toFixedTreeParam l₀ huniq hwt,
    twoNodeOmega_toFixed] at hmix
  have h12 := alpha_eq_of_componentMixingMeasure_eq_of_assumpA1 twoNodeTopic twoNodeTopic l₀ l₀
    zero_lt_one zero_lt_two (assumpA1_iff.mp hA1 l₀) (assumpA1_iff.mp hA1 l₀)
    (by omega) hmix
  norm_num at h12

/-- **Counterexample for missing `(A1)` under equal `α = α' = 1`**:
With `I = I' = 1` and matched `α = α' = 1`, if `ω'` places a midpoint topic on a 3-node path
(violating `(A1)` while satisfying `(A2), (B1), (B2)`), then `augTreeHausdorff ω ω' = 0` yet
`mixingMeasure ω 1 ≠ mixingMeasure ω' 1`, `statTV (modelDocMeasure 2 ...) > 0`, and `statTV` does
not tend to `0`. -/
theorem thm1_equal_alpha_missing_A1_false :
    ∃ ω ω' : ModelParam 1 2,
      AssumpA1 ω.tree ω.topicMap ∧ AssumpA2 ω.tree ω.topicMap ∧
      AssumpB1 ω.tree ω.topicMap ∧ AssumpB2 ω.pathProb ∧
      AssumpA2 ω'.tree ω'.topicMap ∧ AssumpB1 ω'.tree ω'.topicMap ∧ AssumpB2 ω'.pathProb ∧
      augTreeHausdorff ω ω' = 0 ∧
      mixingMeasure ω.toFixedTreeParam (fun _ ↦ 1) ≠
        mixingMeasure ω'.toFixedTreeParam (fun _ ↦ 1) ∧
      0 < statTV (modelDocMeasure 2 ω.toFixedTreeParam (fun _ ↦ 1))
        (modelDocMeasure 2 ω'.toFixedTreeParam (fun _ ↦ 1)) ∧
      ¬ Filter.Tendsto (fun n ↦ statTV (modelDocMeasure n ω.toFixedTreeParam (fun _ ↦ 1))
        (modelDocMeasure n ω'.toFixedTreeParam (fun _ ↦ 1))) Filter.atTop (nhds 0) := by
  obtain ⟨hA1, hA2, hB1, hB2, hpmf⟩ := twoNode_props
  obtain ⟨l₀⟩ := twoNodeDRT.leaf_nonempty
  have huniq (l : twoNodeDRT.Leaf) : l = l₀ :=
    Subtype.ext ((twoNode_sink l).trans (twoNode_sink l₀).symm)
  let hplt' : ∀ u : Fin 3, u ≠ 0 → (![0, 0, 1] : Fin 3 → Fin 3) u < u := by decide
  let T' := drtOfParent _ hplt'
  have hleaf' : T'.digraph.leafCount = 1 := by rw [drtOfParent_leafCount]; decide
  let θ' : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![vec2 1 0, vec2 (1 / 2) (1 / 2), vec2 0 1]
  let ρ' : TopicMap 3 2 := ⟨θ', fun a b hab ↦ by
    have h := congrArg (· 0) hab
    fin_cases a <;> fin_cases b <;> first | rfl | simp [θ', vec2] at h,
    fun k ↦ by fin_cases k <;> exact vec2_mem (by norm_num) (by norm_num) (by norm_num)⟩
  let ω' : ModelParam 1 2 := ⟨3, T', hleaf', ρ', uniformLeafSimplex T'⟩
  have hp'1 : T'.pathVertexList 1 = [0, 1] := drtOfParent_pvl_pair hplt' 1 (by decide) rfl
  have hp'2 : T'.pathVertexList 2 = [0, 1, 2] := drtOfParent_pvl_step hplt' 1 2 (by decide) rfl hp'1
  have hsink' : ∀ l' : T'.Leaf, l'.1 = 2 :=
    drtOfParent_leaf_prop ![0, 0, 1] (fun v ↦ v = 2) (by decide)
  obtain ⟨l'₀⟩ := T'.leaf_nonempty
  have huniq' (l' : T'.Leaf) : l' = l'₀ := Subtype.ext ((hsink' l').trans (hsink' l'₀).symm)
  have hA2' : AssumpA2 T' ρ' := assumpA2_iff.mpr fun a b hne ↦
    absurd ((huniq' a).trans (huniq' b).symm) hne
  have hB1' : AssumpB1 T' ρ' := assumpB1_iff.mpr fun a b hne _ ↦
    absurd ((huniq' a).trans (huniq' b).symm) hne
  let σ : twoNodeDRT.Leaf ≃ T'.Leaf := ⟨fun _ ↦ l'₀, fun _ ↦ l₀,
    fun a ↦ (huniq a).symm, fun b ↦ (huniq' b).symm⟩
  have hpoly_eq (l : twoNodeDRT.Leaf) :
      componentPolytope twoNodeDRT twoNodeTopic l = componentPolytope T' ρ' (σ l) := by
    have hset1 : componentVertices twoNodeDRT twoNodeTopic l = {vec2 1 0, vec2 0 1} := by
      ext x; simp [mem_componentVertices_iff, twoNode_sink l, twoNode_pvl, twoNodeTopic, eq_comm]
    have hset2 : componentVertices T' ρ' (σ l) =
        {vec2 1 0, (1 / 2 : ℝ) • vec2 1 0 + (1 / 2 : ℝ) • vec2 0 1, vec2 0 1} := by
      have hmid : vec2 (1 / 2) (1 / 2) = (1 / 2 : ℝ) • vec2 1 0 + (1 / 2 : ℝ) • vec2 0 1 := by
        ext i; fin_cases i <;> simp [vec2]
      ext x; rw [← hmid]
      simp [mem_componentVertices_iff, hsink' (σ l), hp'2, ρ', θ', eq_comm]
    rw [componentPolytope_def, componentPolytope_def, hset1, hset2, convexHull_triple_midpoint]
  have hwt1 : twoNodeOmega.pathProb.weights l₀ = 1 := by
    rw [uniformLeafSimplex_apply, twoNode_leafCount]; norm_num
  have hwt2 : ω'.pathProb.weights l'₀ = 1 := by
    rw [show ω'.pathProb = uniformLeafSimplex T' from rfl, uniformLeafSimplex_apply, hleaf']
    norm_num
  have haug : augTreeHausdorff twoNodeOmega ω' = 0 :=
    (augTreeHausdorff_eq_zero_iff twoNodeOmega ω').mpr ⟨σ, fun l ↦
      ⟨hpoly_eq l, by rw [huniq' (σ l), huniq l, hwt1, hwt2]⟩⟩
  have hlen2 : T'.pathLength l'₀.1 = 3 := by
    rw [DRT.pathLength_def, hsink' l'₀, hp'2]; rfl
  have _ : Nonempty (Fin (T'.pathLength l'₀.1)) :=
    Fin.pos_iff_nonempty.mp (T'.pathLength_pos l'₀.1)
  let b₀ : Fin (T'.pathLength l'₀.1) := ⟨0, by omega⟩
  let b₁ : Fin (T'.pathLength l'₀.1) := ⟨1, by omega⟩
  let b₂ : Fin (T'.pathLength l'₀.1) := ⟨2, by omega⟩
  have huniv3 : (Finset.univ : Finset (Fin (T'.pathLength l'₀.1))) = {b₀, b₁, b₂} := by
    ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hj := j.2; simp only [Fin.ext_iff, b₀, b₁, b₂]; omega
  have hb0 : T'.pathVertex l'₀.1 b₀ = 0 := by simp [DRT.pathVertex_def, hsink' l'₀, hp'2, b₀]
  have hb1 : T'.pathVertex l'₀.1 b₁ = 1 := by simp [DRT.pathVertex_def, hsink' l'₀, hp'2, b₁]
  have hb2 : T'.pathVertex l'₀.1 b₂ = 2 := by simp [DRT.pathVertex_def, hsink' l'₀, hp'2, b₂]
  have hpmf2 : modelDocPMF 2 ω'.toFixedTreeParam (fun _ ↦ 1) ![0, 0] = 7 / 24 := by
    rw [modelDocPMF_two_I1_eq ω'.toFixedTreeParam l'₀ huniq' 1 0,
      ModelParam.toFixedTreeParam_topicMap]
    have hlin (β : EuclideanSpace ℝ (Fin (T'.pathLength l'₀.1))) :
        ((componentLinearMap T' ρ' l'₀ β) 0) ^ 2 =
          β b₀ * β b₀ + β b₀ * β b₁ + (1 / 4 : ℝ) * (β b₁ * β b₁) := by
      rw [componentLinearMap_apply]
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [huniv3, Finset.sum_insert (by simp [Fin.ext_iff, b₀, b₁, b₂]),
        Finset.sum_insert (by simp [Fin.ext_iff, b₁, b₂]), Finset.sum_singleton, hb0, hb1, hb2]
      simp [ρ', θ', vec2]; ring
    change ∫ β, ((componentLinearMap T' ρ' l'₀ β) 0) ^ 2 ∂_ = _
    simp_rw [hlin]
    let ν := TauCeti.Probability.dirichletMeasure (fun _ : Fin (T'.pathLength l'₀.1) ↦ (1 : ℝ))
    have hm0 := TauCeti.Probability.memLp_eval_dirichletMeasure
      (a := fun _ : Fin (T'.pathLength l'₀.1) ↦ (1 : ℝ)) b₀ 2
    have hm1 := TauCeti.Probability.memLp_eval_dirichletMeasure
      (a := fun _ : Fin (T'.pathLength l'₀.1) ↦ (1 : ℝ)) b₁ 2
    have hi00 : Integrable (fun β ↦ β b₀ * β b₀) ν := hm0.integrable_mul hm0
    have hi01 : Integrable (fun β ↦ β b₀ * β b₁) ν := hm0.integrable_mul hm1
    have hi001 : Integrable (fun β ↦ β b₀ * β b₀ + β b₀ * β b₁) ν := hi00.add hi01
    have hi11 : Integrable (fun β ↦ (1 / 4 : ℝ) * (β b₁ * β b₁)) ν :=
      (hm1.integrable_mul hm1).const_mul _
    rw [integral_add hi001 hi11, integral_add hi00 hi01, integral_const_mul]
    have hsum : (∑ _ : Fin (T'.pathLength l'₀.1), (1 : ℝ)) = 3 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hlen2]; norm_num
    have hdiag (b : Fin (T'.pathLength l'₀.1)) : ∫ β, β b * β b ∂ν = 1 / 6 := by
      rw [TauCeti.Probability.integral_mul_eval_dirichletMeasure (fun _ ↦ zero_lt_one) b b,
        covariance_self (X := fun β : EuclideanSpace ℝ (Fin (T'.pathLength l'₀.1)) ↦ β b)
          (EuclideanSpace.proj b).continuous.aemeasurable,
        TauCeti.Probability.variance_eval_dirichletMeasure (fun _ ↦ zero_lt_one) b, hsum]; norm_num
    have h01 : ∫ β, β b₀ * β b₁ ∂ν = 1 / 12 := by
      rw [TauCeti.Probability.integral_mul_eval_dirichletMeasure (fun _ ↦ zero_lt_one) b₀ b₁,
        TauCeti.Probability.covariance_eval_dirichletMeasure_of_ne (fun _ ↦ zero_lt_one)
          (by simp [Fin.ext_iff, b₀, b₁]), hsum]; norm_num
    rw [hdiag b₀, h01, hdiag b₁]; norm_num
  have hne_pmf : modelDocPMF 2 twoNodeOmega.toFixedTreeParam (fun _ ↦ 1) ![0, 0] ≠
      modelDocPMF 2 ω'.toFixedTreeParam (fun _ ↦ 1) ![0, 0] := by
    rw [twoNodeOmega_toFixed, hpmf 1 zero_lt_one, hpmf2]; norm_num
  have hpos := statTV_pos_of_modelDocPMF_ne twoNodeOmega.toFixedTreeParam ω'.toFixedTreeParam
    (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) ![0, 0] hne_pmf
  have hmix_ne : mixingMeasure twoNodeOmega.toFixedTreeParam (fun _ ↦ 1) ≠
      mixingMeasure ω'.toFixedTreeParam (fun _ ↦ 1) :=
    fun heq ↦ hpos.ne' (statTV_modelDocMeasure_eq_zero_of_mixingMeasure_eq _ _ heq 2)
  exact ⟨twoNodeOmega, ω', hA1, hA2, hB1, hB2, hA2', hB1', uniformLeafSimplex_pos T', haug,
    hmix_ne, hpos, fun htend ↦ hmix_ne (mixingMeasure_eq_of_tendsto_statTV _ _
      (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) htend)⟩

end Theorem1And2Counterexamples

/-! ### 3. Remark 6 Non-Identifiability Examples (A) and (B) -/

section Remark6Examples

private def stdDelta2 : Set (Fin 2 → ℝ) := {y | 0 < y 0 ∧ 0 < y 1 ∧ y 0 + y 1 < 1}

private lemma measurableSet_stdDelta2 : MeasurableSet stdDelta2 :=
  ((isOpen_lt continuous_const (continuous_apply 0)).inter
    ((isOpen_lt continuous_const (continuous_apply 1)).inter
      (isOpen_lt ((continuous_apply 0).add (continuous_apply 1)) continuous_const))).measurableSet

private lemma componentMixingMeasure_length3_one_eq_map {K : ℕ} (T : DRT (Fin K))
    (ρ : TopicMap K 3) (l : T.Leaf) {u₀ u₁ u₂ : Fin K} (hpl : T.pathVertexList l.1 = [u₀, u₁, u₂]) :
    componentMixingMeasure T ρ l 1 = ((2 : ℝ≥0∞) • volume.restrict stdDelta2).map
      (fun y : Fin 2 → ℝ ↦ ρ u₀ + y 0 • (ρ u₁ - ρ u₀) + y 1 • (ρ u₂ - ρ u₀)) := by
  classical
  have hlen : T.pathLength l.1 = 3 := by rw [DRT.pathLength_def, hpl]; rfl
  let i₀ : Fin (T.pathLength l.1) := ⟨0, T.pathLength_pos l.1⟩
  let j₁ : {i : Fin (T.pathLength l.1) // i ≠ i₀} := ⟨⟨1, by omega⟩, by simp [Fin.ext_iff, i₀]⟩
  let j₂ : {i : Fin (T.pathLength l.1) // i ≠ i₀} := ⟨⟨2, by omega⟩, by simp [Fin.ext_iff, i₀]⟩
  let τ : Fin 2 ≃ {i : Fin (T.pathLength l.1) // i ≠ i₀} :=
    { toFun := fun k ↦ if k = 0 then j₁ else j₂
      invFun := fun j ↦ if j.1.1 = 1 then 0 else 1
      left_inv := fun k ↦ by fin_cases k <;> rfl
      right_inv := fun j ↦ by
        ext1; ext1; dsimp only
        have hj_ne : j.1.1 ≠ 0 := fun h ↦ j.2 (Fin.ext h)
        have hlt : j.1.1 < 3 := lt_of_lt_of_eq j.1.2 hlen
        by_cases h1 : j.1.1 = 1
        · simp [h1, j₁]
        · simp [h1, j₂]; omega }
  let e : (Fin 2 → ℝ) ≃ᵐ ({i : Fin (T.pathLength l.1) // i ≠ i₀} → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) τ
  have hmp : MeasurePreserving e volume volume :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ ↦ volume) τ
  have he0 (y : Fin 2 → ℝ) : e y (τ 0) = y 0 := Equiv.piCongrLeft_apply_apply (fun _ ↦ ℝ) τ y 0
  have he1 (y : Fin 2 → ℝ) : e y (τ 1) = y 1 := Equiv.piCongrLeft_apply_apply (fun _ ↦ ℝ) τ y 1
  have hpre : e ⁻¹' dirichletChartRegion i₀ = stdDelta2 := by
    ext y; simp only [Set.mem_preimage, mem_dirichletChartRegion_iff, stdDelta2, Set.mem_ofPred_eq]
    have hj_all : (∀ j : {i // i ≠ i₀}, 0 < e y j) ↔ 0 < y 0 ∧ 0 < y 1 :=
      ⟨fun h ↦ ⟨he0 y ▸ h (τ 0), he1 y ▸ h (τ 1)⟩, fun ⟨hy0, hy1⟩ j ↦ by
        obtain ⟨k, rfl⟩ := τ.surjective j; fin_cases k <;> [exact he0 y ▸ hy0; exact he1 y ▸ hy1]⟩
    have hsum : ∑ j : {i // i ≠ i₀}, e y j = y 0 + y 1 := by
      rw [← Equiv.sum_comp τ (fun j ↦ e y j), Fin.sum_univ_two, he0 y, he1 y]
    rw [hj_all, hsum, and_assoc]
  have hpdf (x : {i : Fin (T.pathLength l.1) // i ≠ i₀} → ℝ) :
      dirichletChartPDF (fun _ : Fin (T.pathLength l.1) ↦ (1 : ℝ)) i₀ x =
        (dirichletChartRegion i₀).indicator (fun _ ↦ (2 : ℝ≥0∞)) x := by
    by_cases hx : x ∈ dirichletChartRegion i₀
    · rw [dirichletChartPDF_of_mem _ hx, Set.indicator_of_mem hx]; simp [hlen]
    · rw [dirichletChartPDF_of_notMem _ hx, Set.indicator_of_notMem hx]
  have hwd : ((volume : Measure ({i : Fin (T.pathLength l.1) // i ≠ i₀} → ℝ)).withDensity
      (dirichletChartPDF (fun _ : Fin (T.pathLength l.1) ↦ (1 : ℝ)) i₀)) =
      (2 : ℝ≥0∞) • (volume : Measure _).restrict (dirichletChartRegion i₀) := by
    ext s hs
    rw [withDensity_apply _ hs, smul_apply, smul_eq_mul, Measure.restrict_apply hs,
      setLIntegral_congr_fun hs fun x _ ↦ hpdf x,
      setLIntegral_indicator (measurableSet_dirichletChartRegion i₀), setLIntegral_const,
      Set.inter_comm]
  have hres : (volume : Measure ({i : Fin (T.pathLength l.1) // i ≠ i₀} → ℝ)).restrict
      (dirichletChartRegion i₀) = ((volume : Measure (Fin 2 → ℝ)).restrict stdDelta2).map e := by
    ext s hs
    rw [Measure.map_apply e.measurable hs, Measure.restrict_apply hs,
      Measure.restrict_apply (e.measurable hs), ← hpre, ← Set.preimage_inter,
      ← hmp.measure_preimage (hs.inter (measurableSet_dirichletChartRegion i₀)).nullMeasurableSet]
  have hcomp_apply (y : Fin 2 → ℝ) :
      componentLinearMap T ρ l (dirichletChart i₀ (e y)) =
        ρ u₀ + y 0 • (ρ u₁ - ρ u₀) + y 1 • (ρ u₂ - ρ u₀) := by
    rw [componentLinearMap_apply, Fintype.sum_eq_add_sum_subtype_ne _ i₀,
      dirichletChart_apply_self,
      ← Equiv.sum_comp τ (fun j ↦ dirichletChart i₀ (e y) j • ρ (T.pathVertex l.1 j.1)),
      ← Equiv.sum_comp τ (fun j ↦ e y j), Fin.sum_univ_two, Fin.sum_univ_two,
      dirichletChart_apply_coe, dirichletChart_apply_coe, he0 y, he1 y,
      show T.pathVertex l.1 i₀ = u₀ by simp [DRT.pathVertex_def, hpl, i₀],
      show T.pathVertex l.1 (τ 0).1 = u₁ by simp [DRT.pathVertex_def, hpl, τ, j₁],
      show T.pathVertex l.1 (τ 1).1 = u₂ by simp [DRT.pathVertex_def, hpl, τ, j₂]]
    simp only [sub_smul, add_smul, smul_sub, one_smul]; abel
  have hcm := (componentLinearMap T ρ l).continuous.measurable
  have hrhs : Measurable fun y : Fin 2 → ℝ ↦
      ρ u₀ + y 0 • (ρ u₁ - ρ u₀) + y 1 • (ρ u₂ - ρ u₀) := by fun_prop
  rw [componentMixingMeasure_def,
    TauCeti.Probability.dirichletMeasure_eq_map_withDensity_dirichletChartPDF
      (fun _ : Fin (T.pathLength l.1) ↦ zero_lt_one) i₀,
    hwd, hres, Measure.map_smul _ measurable_dirichletChart.aemeasurable,
    Measure.map_smul _ hcm.aemeasurable, Measure.map_map hcm measurable_dirichletChart,
    Measure.map_map (hcm.comp measurable_dirichletChart) e.measurable,
    Measure.map_smul _ hrhs.aemeasurable]
  exact congrArg ((2 : ℝ≥0∞) • ·) (Measure.map_congr (Filter.Eventually.of_forall hcomp_apply))

private def mkLin2 (a b c d : ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun y := ![a * y 0 + b * y 1, c * y 0 + d * y 1]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp <;> ring

private lemma det_mkLin2 (a b c d : ℝ) :
    LinearMap.det (mkLin2 a b c d) = a * d - b * c := by
  rw [← LinearMap.det_toMatrix' (mkLin2 a b c d), Matrix.det_fin_two]
  have h0 : Pi.single (0 : Fin 2) (1 : ℝ) = ![1, 0] := by ext i; fin_cases i <;> simp
  have h1 : Pi.single (1 : Fin 2) (1 : ℝ) = ![0, 1] := by ext i; fin_cases i <;> simp
  simp only [LinearMap.toMatrix'_apply, h0, h1, mkLin2]; simp

private lemma map_affine_volume_restrict {M : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)}
    (hdet : LinearMap.det M ≠ 0) (b : Fin 2 → ℝ) {S : Set (Fin 2 → ℝ)} (hS : MeasurableSet S) :
    Measure.map (fun y ↦ b + M y) (volume.restrict S) =
      ENNReal.ofReal |(LinearMap.det M)⁻¹| • volume.restrict ((fun y ↦ b + M y) '' S) := by
  let Leq := M.equivOfDetNeZero hdet
  let e₁ : (Fin 2 → ℝ) ≃ᵐ (Fin 2 → ℝ) :=
    { toEquiv := Leq.toEquiv, measurable_toFun := M.continuous_of_finiteDimensional.measurable
      measurable_invFun :=
        (Leq.symm : (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ).continuous_of_finiteDimensional.measurable }
  let e₂ : (Fin 2 → ℝ) ≃ᵐ (Fin 2 → ℝ) :=
    { toEquiv := Equiv.addLeft b, measurable_toFun := measurable_const_add b
      measurable_invFun := measurable_const_add (-b) }
  let e := e₁.trans e₂
  have he_eq : (e : (Fin 2 → ℝ) → Fin 2 → ℝ) = fun y ↦ b + M y := by ext y; rfl
  have hmap_vol : Measure.map e volume = ENNReal.ofReal |(LinearMap.det M)⁻¹| • volume := by
    rw [show (e : (Fin 2 → ℝ) → Fin 2 → ℝ) = (e₂ : _ → _) ∘ (e₁ : _ → _) from rfl,
      ← Measure.map_map e₂.measurable e₁.measurable,
      show (e₁ : (Fin 2 → ℝ) → Fin 2 → ℝ) = M from rfl,
      Measure.map_linearMap_addHaar_pi_eq_smul_addHaar hdet volume,
      Measure.map_smul _ e₂.measurable.aemeasurable,
      show (e₂ : (Fin 2 → ℝ) → Fin 2 → ℝ) = fun y ↦ b + y from rfl,
      MeasureTheory.map_add_left_eq_self volume b]
  rw [← he_eq]; ext A hA
  have h := congrArg (fun m : Measure (Fin 2 → ℝ) ↦ m (A ∩ e '' S)) hmap_vol
  rw [Measure.map_apply e.measurable (hA.inter (e.measurableSet_image.mpr hS)), Set.preimage_inter,
    Set.preimage_image_eq S e.injective, smul_apply, smul_eq_mul] at h
  rw [Measure.map_apply e.measurable hA, smul_apply, smul_eq_mul,
    Measure.restrict_apply (e.measurable hA), Measure.restrict_apply hA, h]

private lemma comp_mixing_affine {K : ℕ} (T : DRT (Fin K)) (ρ : TopicMap K 3) (l : T.Leaf)
    {u₀ u₁ u₂ : Fin K} (hpl : T.pathVertexList l.1 = [u₀, u₁, u₂])
    {Ψ : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 3)} (hΨ : Continuous Ψ)
    {M : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)} {d : ℝ} (hdet : LinearMap.det M = d) (hd : d ≠ 0)
    (b : Fin 2 → ℝ) {S : Set (Fin 2 → ℝ)} (himg : (fun y ↦ b + M y) '' stdDelta2 = S)
    (hc : ∀ y : Fin 2 → ℝ, ρ u₀ + y 0 • (ρ u₁ - ρ u₀) + y 1 • (ρ u₂ - ρ u₀) = Ψ (b + M y)) :
    componentMixingMeasure T ρ l 1 =
      ((2 * ENNReal.ofReal |d⁻¹|) • (volume : Measure (Fin 2 → ℝ)).restrict S).map Ψ := by
  have haff : Measurable (fun y : Fin 2 → ℝ ↦ b + M y) :=
    (M.continuous_of_finiteDimensional.const_add b).measurable
  rw [componentMixingMeasure_length3_one_eq_map T ρ l hpl,
    show (fun y : Fin 2 → ℝ ↦ ρ u₀ + y 0 • (ρ u₁ - ρ u₀) + y 1 • (ρ u₂ - ρ u₀)) =
      Ψ ∘ fun y ↦ b + M y from funext hc,
    Measure.map_smul _ (hΨ.measurable.comp haff).aemeasurable, ← Measure.map_map hΨ.measurable haff,
    map_affine_volume_restrict (hdet ▸ hd) b measurableSet_stdDelta2, hdet, himg,
    Measure.map_smul _ hΨ.measurable.aemeasurable, smul_smul,
    ← Measure.map_smul _ hΨ.measurable.aemeasurable]

private lemma half_comp_mixing_unit {K : ℕ} (T : DRT (Fin K)) (ρ : TopicMap K 3) (l : T.Leaf)
    {u₀ u₁ u₂ : Fin K} (hpl : T.pathVertexList l.1 = [u₀, u₁, u₂])
    {Ψ : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 3)} (hΨ : Continuous Ψ)
    {M : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)} {d : ℝ} (hdet : LinearMap.det M = d) (hd : |d| = 1)
    (b : Fin 2 → ℝ) {S : Set (Fin 2 → ℝ)} (himg : (fun y ↦ b + M y) '' stdDelta2 = S)
    (hc : ∀ y : Fin 2 → ℝ, ρ u₀ + y 0 • (ρ u₁ - ρ u₀) + y 1 • (ρ u₂ - ρ u₀) = Ψ (b + M y)) :
    ENNReal.ofReal (1 / 2 : ℝ) • componentMixingMeasure T ρ l 1 =
      ((volume : Measure (Fin 2 → ℝ)).restrict S).map Ψ := by
  have hd0 : d ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hd; norm_num at hd
  have h1 : ENNReal.ofReal (1 / 2 : ℝ) * (2 * ENNReal.ofReal |d⁻¹|) = 1 := by
    rw [abs_inv, hd, inv_one, ENNReal.ofReal_one, mul_one, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  rw [comp_mixing_affine T ρ l hpl hΨ hdet hd0 b himg hc,
    ← Measure.map_smul _ hΨ.measurable.aemeasurable, smul_smul, h1, one_smul]

private lemma mkLin2_image_eq (b₀ b₁ a₁ a₂ a₃ a₄ : ℝ) {S : Set (Fin 2 → ℝ)} (P : ℝ → ℝ → Prop)
    (hS : S = {z | P (z 0) (z 1)}) (inv₀ inv₁ : ℝ → ℝ → ℝ)
    (hfwd : ∀ y₀ y₁, 0 < y₀ → 0 < y₁ → y₀ + y₁ < 1 →
      P (b₀ + (a₁ * y₀ + a₂ * y₁)) (b₁ + (a₃ * y₀ + a₄ * y₁)))
    (hbwd : ∀ z₀ z₁, P z₀ z₁ →
      0 < inv₀ z₀ z₁ ∧ 0 < inv₁ z₀ z₁ ∧ inv₀ z₀ z₁ + inv₁ z₀ z₁ < 1)
    (hinv₀ : ∀ z₀ z₁, P z₀ z₁ → b₀ + (a₁ * inv₀ z₀ z₁ + a₂ * inv₁ z₀ z₁) = z₀)
    (hinv₁ : ∀ z₀ z₁, P z₀ z₁ → b₁ + (a₃ * inv₀ z₀ z₁ + a₄ * inv₁ z₀ z₁) = z₁) :
    (fun y ↦ ![b₀, b₁] + mkLin2 a₁ a₂ a₃ a₄ y) '' stdDelta2 = S := by
  subst hS; ext z; constructor
  · rintro ⟨y, ⟨h0, h1, hs⟩, rfl⟩
    simpa [mkLin2] using hfwd (y 0) (y 1) h0 h1 hs
  · intro hz; refine ⟨![inv₀ (z 0) (z 1), inv₁ (z 0) (z 1)], hbwd _ _ hz, ?_⟩
    ext i; fin_cases i <;> simp [mkLin2, hinv₀ _ _ hz, hinv₁ _ _ hz]

private lemma volume_restrict_split_linear_eq {S S₁ S₂ : Set (Fin 2 → ℝ)}
    (hS₂ : MeasurableSet S₂) (hdisj : Disjoint S₁ S₂) (hsub₁ : S₁ ⊆ S) (hsub₂ : S₂ ⊆ S)
    (f : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) (x₀ w : Fin 2 → ℝ) (hw : f w ≠ f x₀)
    (hcover : ∀ x ∈ S, f x ≠ f x₀ → x ∈ S₁ ∪ S₂) :
    (volume : Measure (Fin 2 → ℝ)).restrict S₁ + volume.restrict S₂ = volume.restrict S := by
  let A : AffineSubspace ℝ (Fin 2 → ℝ) := AffineSubspace.mk' x₀ (LinearMap.ker f)
  have hA : A ≠ ⊤ := fun htop ↦ hw <| by
    have hmem : w ∈ A := htop ▸ AffineSubspace.mem_top ℝ _ w
    rwa [AffineSubspace.mem_mk', LinearMap.mem_ker, vsub_eq_sub, map_sub, sub_eq_zero] at hmem
  have hae : (S₁ ∪ S₂ : Set (Fin 2 → ℝ)) =ᵐ[volume] S := ae_iff.mpr <| by
    refine measure_mono_null (fun x hx ↦ ?_) (Measure.addHaar_affineSubspace volume A hA)
    by_contra hxA; change ¬ (x ∈ S₁ ∪ S₂ ↔ x ∈ S) at hx
    by_cases hx12 : x ∈ S₁ ∪ S₂
    · exact hx ⟨fun _ ↦ Set.union_subset hsub₁ hsub₂ hx12, fun _ ↦ hx12⟩
    · refine hx12 (hcover x
        (by_contra fun hxS ↦ hx ⟨fun h ↦ absurd h hx12, fun h ↦ absurd h hxS⟩)
        fun heq ↦ hxA ?_)
      rwa [SetLike.mem_coe, AffineSubspace.mem_mk', LinearMap.mem_ker,
        vsub_eq_sub, map_sub, sub_eq_zero]
  rw [← Measure.restrict_union hdisj hS₂, Measure.restrict_congr_set hae]

private lemma volume_restrict_split_diag {S : Set (Fin 2 → ℝ)} (hS : MeasurableSet S) :
    (volume : Measure (Fin 2 → ℝ)).restrict {z | z ∈ S ∧ z 1 < z 0} +
      volume.restrict {z | z ∈ S ∧ z 0 < z 1} = volume.restrict S := by
  let f : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
    ⟨⟨fun z ↦ z 0 - z 1, fun x y ↦ by simp; ring⟩, fun c x ↦ by simp; ring⟩
  refine volume_restrict_split_linear_eq
    (hS.inter (measurableSet_lt (continuous_apply 0).measurable (continuous_apply 1).measurable))
    (Set.disjoint_left.mpr fun z hz1 hz2 ↦ by linarith [hz1.2, hz2.2])
    (fun _ h ↦ h.1) (fun _ h ↦ h.1) f ![0, 0] ![1, 0] (by dsimp [f]; norm_num) fun z hz hne ↦ ?_
  rcases lt_or_gt_of_ne (sub_ne_zero.mp (by simpa [f] using hne)) with h | h <;>
    [exact .inr ⟨hz, h⟩; exact .inl ⟨hz, h⟩]

private lemma volume_restrict_split_sum_one {S : Set (Fin 2 → ℝ)} (hS : MeasurableSet S) :
    (volume : Measure (Fin 2 → ℝ)).restrict {z | z ∈ S ∧ z 0 + z 1 < 1} +
      volume.restrict {z | z ∈ S ∧ 1 < z 0 + z 1} = volume.restrict S := by
  let f : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
    ⟨⟨fun z ↦ z 0 + z 1, fun x y ↦ by simp; ring⟩, fun c x ↦ by simp; ring⟩
  refine volume_restrict_split_linear_eq
    (hS.inter (measurableSet_lt measurable_const
      ((continuous_apply 0).add (continuous_apply 1)).measurable))
    (Set.disjoint_left.mpr fun z hz1 hz2 ↦ by linarith [hz1.2, hz2.2])
    (fun _ h ↦ h.1) (fun _ h ↦ h.1) f ![1, 0] ![0, 0] (by dsimp [f]; norm_num) fun z hz hne ↦ ?_
  rcases lt_or_gt_of_ne (by simpa [f] using hne) with h | h <;>
    [exact .inl ⟨hz, h⟩; exact .inr ⟨hz, h⟩]

private noncomputable def proj3 (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
  (EuclideanSpace.proj i).toLinearMap

private lemma fourNode_hplt : ∀ u : Fin 4, u ≠ 0 → (![0, 0, 1, 1] : Fin 4 → Fin 4) u < u := by
  decide
private noncomputable def fourNodeDRT : DRT (Fin 4) := drtOfParent ![0, 0, 1, 1] fourNode_hplt
private lemma fourNode_leafCount : fourNodeDRT.digraph.leafCount = 2 := by
  rw [fourNodeDRT, drtOfParent_leafCount]; decide
private lemma fourNode_pvl_1 : fourNodeDRT.pathVertexList 1 = [0, 1] :=
  drtOfParent_pvl_pair fourNode_hplt 1 (by decide) rfl
private lemma fourNode_pvl_2 : fourNodeDRT.pathVertexList 2 = [0, 1, 2] :=
  drtOfParent_pvl_step fourNode_hplt 1 2 (by decide) rfl fourNode_pvl_1
private lemma fourNode_pvl_3 : fourNodeDRT.pathVertexList 3 = [0, 1, 3] :=
  drtOfParent_pvl_step fourNode_hplt 1 3 (by decide) rfl fourNode_pvl_1
private lemma fourNode_isSink_2 : fourNodeDRT.digraph.IsSink 2 := drtOfParent_isSink.mpr (by decide)
private lemma fourNode_isSink_3 : fourNodeDRT.digraph.IsSink 3 := drtOfParent_isSink.mpr (by decide)

private lemma mapEquiv_pvl_three {K : ℕ} (T₀ : DRT (Fin K)) (e : Equiv.Perm (Fin K))
    {a b c u₀ u₁ u₂ : Fin K} (hp : T₀.pathVertexList c = [a, b, c])
    (h0 : e a = u₀) (h1 : e b = u₁) (h2 : e c = u₂) :
    (T₀.mapEquiv e).pathVertexList u₂ = [u₀, u₁, u₂] := by
  have h := (T₀.isoMapEquiv e).pathVertexList_map c
  simp only [DRT.isoMapEquiv_apply, hp, List.map_cons, List.map_nil, h0, h1, h2] at h; exact h.symm

private lemma mapEquiv_isSink {K : ℕ} (T₀ : DRT (Fin K)) (e : Equiv.Perm (Fin K))
    {v w : Fin K} (hv : T₀.digraph.IsSink v) (hw : e v = w) :
    (T₀.mapEquiv e).digraph.IsSink w := by
  rw [← hw]; simpa [DRT.isoMapEquiv_apply] using ((T₀.isoMapEquiv e).isSink_iff (v := v)).mpr hv

private lemma fourNode_mapEquiv_leaf (e : Equiv.Perm (Fin 4)) {a b : Fin 4}
    (ha : e 2 = a) (hb : e 3 = b) (l : (fourNodeDRT.mapEquiv e).Leaf) :
    l.1 = a ∨ l.1 = b := by
  let ψ := fourNodeDRT.isoMapEquiv e
  have h := drtOfParent_leaf_prop ![0, 0, 1, 1] (fun v ↦ v = 2 ∨ v = 3) (by decide)
    (ψ.leafEquiv.symm l)
  have hl : ψ (ψ.leafEquiv.symm l).1 = l.1 := by
    rw [← DRT.Iso.leafEquiv_apply_coe ψ, ψ.leafEquiv.apply_symm_apply]
  simp only [ψ, DRT.isoMapEquiv_apply] at hl
  rcases h with h2 | h3 <;> [exact .inl (hl.symm.trans (h2 ▸ ha));
    exact .inr (hl.symm.trans (h3 ▸ hb))]

private def fourNodeSwap12 : Equiv.Perm (Fin 4) :=
  ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩
private noncomputable def fourNodeSwapDRT : DRT (Fin 4) := fourNodeDRT.mapEquiv fourNodeSwap12
private lemma fourNodeSwap_leafCount : fourNodeSwapDRT.digraph.leafCount = 2 :=
  (fourNodeDRT.isoMapEquiv fourNodeSwap12).leafCount_eq.trans fourNode_leafCount
private lemma fourNodeSwap_pvl_1 : fourNodeSwapDRT.pathVertexList 1 = [0, 2, 1] :=
  mapEquiv_pvl_three fourNodeDRT fourNodeSwap12 fourNode_pvl_2 (by decide) (by decide) (by decide)
private lemma fourNodeSwap_pvl_3 : fourNodeSwapDRT.pathVertexList 3 = [0, 2, 3] :=
  mapEquiv_pvl_three fourNodeDRT fourNodeSwap12 fourNode_pvl_3 (by decide) (by decide) (by decide)
private lemma fourNodeSwap_isSink_1 : fourNodeSwapDRT.digraph.IsSink 1 :=
  mapEquiv_isSink fourNodeDRT fourNodeSwap12 fourNode_isSink_2 (by decide)
private lemma fourNodeSwap_isSink_3 : fourNodeSwapDRT.digraph.IsSink 3 :=
  mapEquiv_isSink fourNodeDRT fourNodeSwap12 fourNode_isSink_3 (by decide)
private lemma fourNodeSwap_leaf (l : fourNodeSwapDRT.Leaf) : l.1 = 1 ∨ l.1 = 3 :=
  fourNode_mapEquiv_leaf fourNodeSwap12 (by decide) (by decide) l

private lemma not_assumpB1_of_affineSpan_eq {K V : ℕ} {T : DRT (Fin K)} {ρ : TopicMap K V}
    {la lb : T.Leaf} (hne : la ≠ lb)
    (h1 : componentPolytope T ρ la ⊆ (affineSpan ℝ (componentPolytope T ρ lb) : Set _))
    (h2 : componentPolytope T ρ lb ⊆ (affineSpan ℝ (componentPolytope T ρ la) : Set _)) :
    ¬ AssumpB1 T ρ := fun hB1 ↦ by
  have hsp := le_antisymm (affineSpan_le.mpr h1) (affineSpan_le.mpr h2)
  have hdim : Convex.affineDim (componentPolytope T ρ la) =
      Convex.affineDim (componentPolytope T ρ lb) := by
    rw [Convex.affineDim_eq_finrank_direction_affineSpan,
      Convex.affineDim_eq_finrank_direction_affineSpan, hsp]
  exact (assumpB1_iff.mp hB1) hne hdim hsp

private lemma poly_subset_affineSpan_of_eq {K V : ℕ} {T : DRT (Fin K)} {ρ : TopicMap K V}
    {la lb : T.Leaf} {a c b d u₁ u₂ u₃ : Fin K}
    (hla : T.pathVertexList la.1 = [a, c, b]) (hlb : T.pathVertexList lb.1 = [a, c, d])
    (hu₁ : u₁ = a ∨ u₁ = c ∨ u₁ = d) (hu₂ : u₂ = a ∨ u₂ = c ∨ u₂ = d)
    (hu₃ : u₃ = a ∨ u₃ = c ∨ u₃ = d) (k : ℝ) (haff : ρ b = k • (ρ u₁ -ᵥ ρ u₂) +ᵥ ρ u₃) :
    componentPolytope T ρ la ⊆ (affineSpan ℝ (componentPolytope T ρ lb) : Set _) := by
  have hmem {u : Fin K} (hu : u = a ∨ u = c ∨ u = d) :
      ρ u ∈ affineSpan ℝ (componentPolytope T ρ lb) :=
    subset_affineSpan ℝ _ (componentPolytope_def T ρ lb ▸ subset_convexHull ℝ _
      ((mem_componentVertices_iff _ _ _).mpr
        ⟨u, by rcases hu with rfl | rfl | rfl <;> simp [hlb], rfl⟩))
  rw [componentPolytope_def]
  refine convexHull_min (fun θ hθ ↦ ?_) (affineSpan ℝ _).convex
  obtain ⟨u, hu, rfl⟩ := (mem_componentVertices_iff _ _ _).mp hθ; rw [hla] at hu
  rcases (by simpa using hu : u = a ∨ u = c ∨ u = b) with rfl | rfl | rfl
  · exact hmem (.inl rfl)
  · exact hmem (.inr (.inl rfl))
  · exact haff ▸ AffineSubspace.smul_vsub_vadd_mem (affineSpan ℝ _) k
      (hmem hu₁) (hmem hu₂) (hmem hu₃)

/-- **Remark 6 Example (A) (`body.tex:397`, `DRT4.pdf`)**:
When `(B1)` fails on `ω₁`, two DRTs with different numbers of leaves (`I = 2` vs `I' = 1`), both
satisfying `(A1), (A2), (B2)` and with `α = 1`, yield identical mixing measures and identical
document laws `modelDocMeasure n` for every `n`. -/
theorem remark6_exampleA :
    ∃ (ω₁ : ModelParam 2 3) (ω₂ : ModelParam 1 3),
      AssumpA1 ω₁.tree ω₁.topicMap ∧ AssumpA2 ω₁.tree ω₁.topicMap ∧
      AssumpB2 ω₁.pathProb ∧ ¬ AssumpB1 ω₁.tree ω₁.topicMap ∧
      AssumpA1 ω₂.tree ω₂.topicMap ∧ AssumpA2 ω₂.tree ω₂.topicMap ∧
      AssumpB1 ω₂.tree ω₂.topicMap ∧ AssumpB2 ω₂.pathProb ∧
      mixingMeasure ω₁.toFixedTreeParam (fun _ ↦ 1) =
        mixingMeasure ω₂.toFixedTreeParam (fun _ ↦ 1) ∧
      (∀ n : ℕ, modelDocMeasure n ω₁.toFixedTreeParam (fun _ ↦ 1) =
        modelDocMeasure n ω₂.toFixedTreeParam (fun _ ↦ 1)) ∧
      (∀ n : ℕ, statTV (modelDocMeasure n ω₁.toFixedTreeParam (fun _ ↦ 1))
        (modelDocMeasure n ω₂.toFixedTreeParam (fun _ ↦ 1)) = 0) := by
  let T₁ := fourNodeSwapDRT
  let hplt₂ : ∀ u : Fin 3, u ≠ 0 → (![0, 0, 1] : Fin 3 → Fin 3) u < u := by decide
  let T₂ := drtOfParent _ hplt₂
  have hleaf₂ : T₂.digraph.leafCount = 1 := by rw [drtOfParent_leafCount]; decide
  let θ₁s : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
    ![vec3 1 0 0, vec3 0 1 0, vec3 0 (1 / 2) (1 / 2), vec3 0 0 1]
  let ρ₁ : TopicMap 4 3 := ⟨θ₁s, fun a b hab ↦ by
    have h0 := congrArg (· 0) hab; have h1 := congrArg (· 1) hab
    fin_cases a <;> fin_cases b <;> first | rfl | simp [θ₁s, vec3] at h0 h1,
    fun k ↦ by
      fin_cases k <;> exact vec3_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  let θ₂s : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![vec3 1 0 0, vec3 0 1 0, vec3 0 0 1]
  let ρ₂ : TopicMap 3 3 := ⟨θ₂s, fun a b hab ↦ by
    have h0 := congrArg (· 0) hab; have h1 := congrArg (· 1) hab
    fin_cases a <;> fin_cases b <;> first | rfl | simp [θ₂s, vec3] at h0 h1,
    fun k ↦ by
      fin_cases k <;> exact vec3_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  let ω₁ : ModelParam 2 3 := ⟨4, T₁, fourNodeSwap_leafCount, ρ₁, uniformLeafSimplex T₁⟩
  let ω₂ : ModelParam 1 3 := ⟨3, T₂, hleaf₂, ρ₂, uniformLeafSimplex T₂⟩
  have hA1₁ : AssumpA1 T₁ ρ₁ := assumpA1_iff.mpr fun l ↦ by
    rcases fourNodeSwap_leaf l with hl | hl
    · exact assumpA1_triple3_lin 0 2 1 (fun u ↦ by rw [hl, fourNodeSwap_pvl_1]; simp)
        (proj3 0) (proj3 2) (proj3 1)
        ⟨by simp [ρ₁, θ₁s, vec3, proj3], by simp [ρ₁, θ₁s, vec3, proj3]⟩
        ⟨by simp [ρ₁, θ₁s, vec3, proj3], by simp [ρ₁, θ₁s, vec3, proj3]⟩
        ⟨by simp [ρ₁, θ₁s, vec3, proj3], by simp [ρ₁, θ₁s, vec3, proj3]; norm_num⟩
    · exact assumpA1_triple3_lin 0 2 3 (fun u ↦ by rw [hl, fourNodeSwap_pvl_3]; simp)
        (proj3 0) (proj3 1) (proj3 2)
        ⟨by simp [ρ₁, θ₁s, vec3, proj3], by simp [ρ₁, θ₁s, vec3, proj3]⟩
        ⟨by simp [ρ₁, θ₁s, vec3, proj3], by simp [ρ₁, θ₁s, vec3, proj3]⟩
        ⟨by simp [ρ₁, θ₁s, vec3, proj3], by simp [ρ₁, θ₁s, vec3, proj3]; norm_num⟩
  have hA2₁ : AssumpA2 T₁ ρ₁ := assumpA2_two_leaves_lin fourNodeSwap_leaf (proj3 1) (1 / 2)
    (fun u hu ↦ by
      rw [fourNodeSwap_pvl_3] at hu
      rcases (by simpa using hu : u = 0 ∨ u = 2 ∨ u = 3) with rfl | rfl | rfl <;>
        simp [ρ₁, θ₁s, vec3, proj3])
    ⟨1, by rw [fourNodeSwap_pvl_1]; simp, by simp [ρ₁, θ₁s, vec3, proj3]; norm_num⟩
  have hwt1 (l : T₁.Leaf) : ω₁.pathProb.weights l = 1 / 2 := by
    rw [show ω₁.pathProb = uniformLeafSimplex T₁ from rfl, uniformLeafSimplex_apply,
      fourNodeSwap_leafCount]; norm_num
  have hB2₁ : AssumpB2 ω₁.pathProb := assumpB2_iff.mpr fun l ↦ by rw [hwt1 l]; norm_num
  let l₁₁ : T₁.Leaf := ⟨1, fourNodeSwap_isSink_1⟩; let l₁₃ : T₁.Leaf := ⟨3, fourNodeSwap_isSink_3⟩
  have hne₁ : l₁₁ ≠ l₁₃ := by simp [l₁₁, l₁₃, Subtype.ext_iff]
  have hnotB1 : ¬ AssumpB1 T₁ ρ₁ := not_assumpB1_of_affineSpan_eq hne₁
    (poly_subset_affineSpan_of_eq fourNodeSwap_pvl_1 fourNodeSwap_pvl_3 (.inr (.inl rfl))
      (.inr (.inr rfl)) (.inr (.inr rfl)) 2
      (by ext i; fin_cases i <;> simp [ρ₁, θ₁s, vec3]; norm_num))
    (poly_subset_affineSpan_of_eq fourNodeSwap_pvl_3 fourNodeSwap_pvl_1 (.inr (.inl rfl))
      (.inr (.inr rfl)) (.inr (.inr rfl)) 2
      (by ext i; fin_cases i <;> simp [ρ₁, θ₁s, vec3]; norm_num))
  have hp2_1 : T₂.pathVertexList 1 = [0, 1] := drtOfParent_pvl_pair hplt₂ 1 (by decide) rfl
  have hp2_2 : T₂.pathVertexList 2 = [0, 1, 2] :=
    drtOfParent_pvl_step hplt₂ 1 2 (by decide) rfl hp2_1
  have hsink₂ : ∀ l : T₂.Leaf, l.1 = 2 :=
    drtOfParent_leaf_prop ![0, 0, 1] (fun v ↦ v = 2) (by decide)
  obtain ⟨l₂⟩ := T₂.leaf_nonempty
  have huniq₂ (l : T₂.Leaf) : l = l₂ := Subtype.ext ((hsink₂ l).trans (hsink₂ l₂).symm)
  have hp2_l₂ : T₂.pathVertexList l₂.1 = [0, 1, 2] := by rw [hsink₂ l₂, hp2_2]
  have hA1₂ : AssumpA1 T₂ ρ₂ := assumpA1_iff.mpr fun l ↦
    assumpA1_triple3_lin 0 1 2 (fun u ↦ by rw [hsink₂ l, hp2_2]; simp)
      (proj3 0) (proj3 1) (proj3 2) (by simp [ρ₂, θ₂s, vec3, proj3])
      (by simp [ρ₂, θ₂s, vec3, proj3]) (by simp [ρ₂, θ₂s, vec3, proj3])
  have hA2₂ : AssumpA2 T₂ ρ₂ := assumpA2_iff.mpr fun a b hne ↦
    absurd ((huniq₂ a).trans (huniq₂ b).symm) hne
  have hB1₂ : AssumpB1 T₂ ρ₂ := assumpB1_iff.mpr fun a b hne _ ↦
    absurd ((huniq₂ a).trans (huniq₂ b).symm) hne
  have hwt2 : ω₂.pathProb.weights l₂ = 1 := by
    rw [show ω₂.pathProb = uniformLeafSimplex T₂ from rfl, uniformLeafSimplex_apply, hleaf₂]
    norm_num
  have hB2₂ : AssumpB2 ω₂.pathProb := assumpB2_iff.mpr fun l ↦ by rw [huniq₂ l, hwt2]; norm_num
  let L₀ : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 3) :=
    fun z ↦ ρ₂ 0 + z 0 • (ρ₂ 1 - ρ₂ 0) + z 1 • (ρ₂ 2 - ρ₂ 0)
  have hL₀_cont : Continuous L₀ := by fun_prop
  let M₁ := mkLin2 (1 / 2) 1 (1 / 2) 0; let M₂ := mkLin2 (1 / 2) 0 (1 / 2) 1
  let S₁ : Set (Fin 2 → ℝ) := {z | z ∈ stdDelta2 ∧ z 1 < z 0}
  let S₂ : Set (Fin 2 → ℝ) := {z | z ∈ stdDelta2 ∧ z 0 < z 1}
  have himg1 : (fun y ↦ ![0, 0] + M₁ y) '' stdDelta2 = S₁ :=
    mkLin2_image_eq 0 0 (1 / 2) 1 (1 / 2) 0 (fun a b ↦ (0 < a ∧ 0 < b ∧ a + b < 1) ∧ b < a) rfl
      (fun _ b ↦ 2 * b) (fun a b ↦ a - b)
      (fun _ _ h0 h1 hs ↦ ⟨⟨by linarith, by linarith, by linarith⟩, by linarith⟩)
      (fun _ _ ⟨⟨a0, b0, hs⟩, h⟩ ↦ ⟨by linarith, by linarith, by linarith⟩)
      (fun _ _ _ ↦ by ring) (fun _ _ _ ↦ by ring)
  have himg2 : (fun y ↦ ![0, 0] + M₂ y) '' stdDelta2 = S₂ :=
    mkLin2_image_eq 0 0 (1 / 2) 0 (1 / 2) 1 (fun a b ↦ (0 < a ∧ 0 < b ∧ a + b < 1) ∧ a < b) rfl
      (fun a _ ↦ 2 * a) (fun a b ↦ b - a)
      (fun _ _ h0 h1 hs ↦ ⟨⟨by linarith, by linarith, by linarith⟩, by linarith⟩)
      (fun _ _ ⟨⟨a0, b0, hs⟩, h⟩ ↦ ⟨by linarith, by linarith, by linarith⟩)
      (fun _ _ _ ↦ by ring) (fun _ _ _ ↦ by ring)
  have h4eq (x : ℝ) (hx : |x| = 1 / 2) : (2 : ℝ≥0∞) * ENNReal.ofReal |x⁻¹| = 4 := by
    rw [abs_inv, hx, show ((1 / 2 : ℝ)⁻¹) = 2 by norm_num, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  have hG1 : componentMixingMeasure T₁ ρ₁ l₁₁ 1 =
      ((4 : ℝ≥0∞) • (volume : Measure (Fin 2 → ℝ)).restrict S₁).map L₀ := by
    rw [comp_mixing_affine T₁ ρ₁ l₁₁ fourNodeSwap_pvl_1 hL₀_cont
      (by rw [det_mkLin2]; norm_num : LinearMap.det M₁ = -(1 / 2)) (by norm_num) ![0, 0] himg1
      (fun y ↦ by ext i; fin_cases i <;> simp [L₀, M₁, mkLin2, ρ₁, θ₁s, ρ₂, θ₂s, vec3] <;> ring),
      h4eq _ (by norm_num)]
  have hG3 : componentMixingMeasure T₁ ρ₁ l₁₃ 1 =
      ((4 : ℝ≥0∞) • (volume : Measure (Fin 2 → ℝ)).restrict S₂).map L₀ := by
    rw [comp_mixing_affine T₁ ρ₁ l₁₃ fourNodeSwap_pvl_3 hL₀_cont
      (by rw [det_mkLin2]; norm_num : LinearMap.det M₂ = 1 / 2) (by norm_num) ![0, 0] himg2
      (fun y ↦ by ext i; fin_cases i <;> simp [L₀, M₂, mkLin2, ρ₁, θ₁s, ρ₂, θ₂s, vec3] <;> ring),
      h4eq _ (by norm_num)]
  have hmix_eq : mixingMeasure ω₁.toFixedTreeParam (fun _ ↦ 1) =
      mixingMeasure ω₂.toFixedTreeParam (fun _ ↦ 1) := by
    have hfin₁ : T₁.leafFinset = {l₁₁, l₁₃} := by
      ext l; simpa [DRT.mem_leafFinset, l₁₁, l₁₃, Subtype.ext_iff] using fourNodeSwap_leaf l
    have hw2 : ENNReal.ofReal (1 / 2 : ℝ) * 4 = 2 := by
      rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
    simp only [mixingMeasure_def, ModelParam.toFixedTreeParam_topicMap,
      ModelParam.toFixedTreeParam_pathProb]
    rw [hfin₁, Finset.sum_pair hne₁, show T₂.leafFinset = {l₂} by ext l; simp [huniq₂ l],
      Finset.sum_singleton, hwt1 l₁₁, hwt1 l₁₃, hwt2, ENNReal.ofReal_one, one_smul, hG1, hG3,
      componentMixingMeasure_length3_one_eq_map T₂ ρ₂ l₂ hp2_l₂,
      ← Measure.map_smul _ hL₀_cont.measurable.aemeasurable,
      ← Measure.map_smul _ hL₀_cont.measurable.aemeasurable,
      smul_smul, smul_smul, hw2, ← Measure.map_add _ _ hL₀_cont.measurable, ← smul_add,
      volume_restrict_split_diag measurableSet_stdDelta2]
  refine ⟨ω₁, ω₂, hA1₁, hA2₁, hB2₁, hnotB1, hA1₂, hA2₂, hB1₂, hB2₂, hmix_eq,
    fun n ↦ by simp only [modelDocMeasure_def, modelDocPMF_def, hmix_eq],
    fun n ↦ statTV_modelDocMeasure_eq_zero_of_mixingMeasure_eq _ _ hmix_eq n⟩

/-- **Remark 6 Example (B) (`body.tex:397`, `DRT4.pdf`)**:
When `(B1)` fails on both models, even two isomorphic DRTs (`T₁ ≅ T₂`) with identical topic sets
and `0 < augTreeHausdorff ω₁ ω₂` (both satisfying `(A1), (A2), (B2)`) can generate identical
mixing measures and identical document laws `modelDocMeasure n` for every `n`. -/
theorem remark6_exampleB :
    ∃ (ω₁ ω₂ : ModelParam 2 3),
      Nonempty (ω₁.tree.Iso ω₂.tree) ∧
      Set.range ω₁.topicMap = Set.range ω₂.topicMap ∧
      AssumpA1 ω₁.tree ω₁.topicMap ∧ AssumpA2 ω₁.tree ω₁.topicMap ∧
      AssumpB2 ω₁.pathProb ∧ ¬ AssumpB1 ω₁.tree ω₁.topicMap ∧
      AssumpA1 ω₂.tree ω₂.topicMap ∧ AssumpA2 ω₂.tree ω₂.topicMap ∧
      AssumpB2 ω₂.pathProb ∧ ¬ AssumpB1 ω₂.tree ω₂.topicMap ∧
      0 < augTreeHausdorff ω₁ ω₂ ∧
      mixingMeasure ω₁.toFixedTreeParam (fun _ ↦ 1) =
        mixingMeasure ω₂.toFixedTreeParam (fun _ ↦ 1) ∧
      (∀ n : ℕ, modelDocMeasure n ω₁.toFixedTreeParam (fun _ ↦ 1) =
        modelDocMeasure n ω₂.toFixedTreeParam (fun _ ↦ 1)) ∧
      (∀ n : ℕ, statTV (modelDocMeasure n ω₁.toFixedTreeParam (fun _ ↦ 1))
        (modelDocMeasure n ω₂.toFixedTreeParam (fun _ ↦ 1)) = 0) := by
  let e₂ : Equiv.Perm (Fin 4) := ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩
  let T₁ := fourNodeSwapDRT; let ψ₁ := fourNodeDRT.isoMapEquiv fourNodeSwap12
  let T₂ := fourNodeDRT.mapEquiv e₂; let ψ₂ := fourNodeDRT.isoMapEquiv e₂
  have hleaf₂ : T₂.digraph.leafCount = 2 := ψ₂.leafCount_eq.trans fourNode_leafCount
  let θs : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
    ![vec3 (3 / 6) (2 / 6) (1 / 6), vec3 (2 / 6) (3 / 6) (1 / 6),
      vec3 (1 / 6) (2 / 6) (3 / 6), vec3 (2 / 6) (1 / 6) (3 / 6)]
  let ρ : TopicMap 4 3 := ⟨θs, fun a b hab ↦ by
    have h0 := congrArg (· 0) hab; have h1 := congrArg (· 1) hab
    fin_cases a <;> fin_cases b <;> first
      | rfl | (exfalso; simp only [θs, vec3] at h0; norm_num at h0; done)
      | (exfalso; simp only [θs, vec3] at h1; norm_num at h1),
    fun k ↦ by
      fin_cases k <;> exact vec3_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  let ω₁ : ModelParam 2 3 := ⟨4, T₁, fourNodeSwap_leafCount, ρ, uniformLeafSimplex T₁⟩
  let ω₂ : ModelParam 2 3 := ⟨4, T₂, hleaf₂, ρ, uniformLeafSimplex T₂⟩
  have hiso : Nonempty (ω₁.tree.Iso ω₂.tree) := ⟨ψ₁.symm.trans ψ₂⟩
  have hp2_0 : T₂.pathVertexList 0 = [1, 3, 0] :=
    mapEquiv_pvl_three fourNodeDRT e₂ fourNode_pvl_2 (by decide) (by decide) (by decide)
  have hp2_2 : T₂.pathVertexList 2 = [1, 3, 2] :=
    mapEquiv_pvl_three fourNodeDRT e₂ fourNode_pvl_3 (by decide) (by decide) (by decide)
  have h0sink₂ : T₂.digraph.IsSink 0 := mapEquiv_isSink fourNodeDRT e₂ fourNode_isSink_2 (by decide)
  have h2sink₂ : T₂.digraph.IsSink 2 := mapEquiv_isSink fourNodeDRT e₂ fourNode_isSink_3 (by decide)
  have hleaf_T2 (l : T₂.Leaf) : l.1 = 0 ∨ l.1 = 2 :=
    fourNode_mapEquiv_leaf e₂ (by decide) (by decide) l
  have hA1₁ : AssumpA1 T₁ ρ := assumpA1_iff.mpr fun l ↦ by
    rcases fourNodeSwap_leaf l with hl | hl
    · exact assumpA1_triple3_lin 0 2 1 (fun u ↦ by rw [hl, fourNodeSwap_pvl_1]; simp)
        (proj3 0) (proj3 2) (proj3 1) (by simp [ρ, θs, vec3, proj3]; norm_num)
        (by simp [ρ, θs, vec3, proj3]; norm_num) (by simp [ρ, θs, vec3, proj3]; norm_num)
    · exact assumpA1_triple3_lin 0 2 3 (fun u ↦ by rw [hl, fourNodeSwap_pvl_3]; simp)
        (proj3 0) (-(proj3 0)) (-(proj3 1)) (by simp [ρ, θs, vec3, proj3]; norm_num)
        (by simp [ρ, θs, vec3, proj3]; norm_num) (by simp [ρ, θs, vec3, proj3]; norm_num)
  have hA1₂ : AssumpA1 T₂ ρ := assumpA1_iff.mpr fun l ↦ by
    rcases hleaf_T2 l with hl | hl
    · exact assumpA1_triple3_lin 1 3 0 (fun u ↦ by rw [hl, hp2_0]; simp)
        (proj3 1) (proj3 2) (proj3 0) (by simp [ρ, θs, vec3, proj3]; norm_num)
        (by simp [ρ, θs, vec3, proj3]; norm_num) (by simp [ρ, θs, vec3, proj3]; norm_num)
    · exact assumpA1_triple3_lin 1 3 2 (fun u ↦ by rw [hl, hp2_2]; simp)
        (proj3 1) (-(proj3 1)) (-(proj3 0)) (by simp [ρ, θs, vec3, proj3]; norm_num)
        (by simp [ρ, θs, vec3, proj3]; norm_num) (by simp [ρ, θs, vec3, proj3]; norm_num)
  have hA2₁ : AssumpA2 T₁ ρ := assumpA2_two_leaves_lin fourNodeSwap_leaf (proj3 1) (2 / 6)
    (fun u hu ↦ by
      rw [fourNodeSwap_pvl_3] at hu
      rcases (by simpa using hu : u = 0 ∨ u = 2 ∨ u = 3) with rfl | rfl | rfl <;>
        simp [ρ, θs, vec3, proj3]; norm_num)
    ⟨1, by rw [fourNodeSwap_pvl_1]; simp, by simp [ρ, θs, vec3, proj3]; norm_num⟩
  have hA2₂ : AssumpA2 T₂ ρ := assumpA2_two_leaves_lin hleaf_T2 (proj3 0) (2 / 6)
    (fun u hu ↦ by
      rw [hp2_2] at hu
      rcases (by simpa using hu : u = 1 ∨ u = 3 ∨ u = 2) with rfl | rfl | rfl <;>
        simp [ρ, θs, vec3, proj3]; norm_num)
    ⟨0, by rw [hp2_0]; simp, by simp [ρ, θs, vec3, proj3]; norm_num⟩
  have hwt1 (l : T₁.Leaf) : ω₁.pathProb.weights l = 1 / 2 := by
    rw [show ω₁.pathProb = uniformLeafSimplex T₁ from rfl, uniformLeafSimplex_apply,
      fourNodeSwap_leafCount]; norm_num
  have hwt2 (l : T₂.Leaf) : ω₂.pathProb.weights l = 1 / 2 := by
    rw [show ω₂.pathProb = uniformLeafSimplex T₂ from rfl, uniformLeafSimplex_apply, hleaf₂]
    norm_num
  have hB2₁ : AssumpB2 ω₁.pathProb := assumpB2_iff.mpr fun l ↦ by rw [hwt1 l]; norm_num
  have hB2₂ : AssumpB2 ω₂.pathProb := assumpB2_iff.mpr fun l ↦ by rw [hwt2 l]; norm_num
  let l₁₁ : T₁.Leaf := ⟨1, fourNodeSwap_isSink_1⟩; let l₁₃ : T₁.Leaf := ⟨3, fourNodeSwap_isSink_3⟩
  let l₂₀ : T₂.Leaf := ⟨0, h0sink₂⟩; let l₂₂ : T₂.Leaf := ⟨2, h2sink₂⟩
  have hne₁ : l₁₁ ≠ l₁₃ := by simp [l₁₁, l₁₃, Subtype.ext_iff]
  have hne₂ : l₂₀ ≠ l₂₂ := by simp [l₂₀, l₂₂, Subtype.ext_iff]
  have hsub {T : DRT (Fin 4)} {la lb : T.Leaf} {a b c d : Fin 4}
      (hla : T.pathVertexList la.1 = [a, c, b]) (hlb : T.pathVertexList lb.1 = [a, c, d])
      (hp : ρ a + ρ c = ρ b + ρ d) :
      componentPolytope T ρ la ⊆ (affineSpan ℝ (componentPolytope T ρ lb) : Set _) :=
    poly_subset_affineSpan_of_eq hla hlb (.inl rfl) (.inr (.inr rfl)) (.inr (.inl rfl)) 1 (by
      simp only [one_smul, vsub_eq_sub, vadd_eq_add]; ext i
      have hi := congrArg (· i) hp; simp only [PiLp.add_apply, PiLp.sub_apply] at hi ⊢; linarith)
  have hpar1 : ρ 0 + ρ 2 = ρ 1 + ρ 3 := by ext i; fin_cases i <;> simp [ρ, θs, vec3] <;> norm_num
  have hnotB1₁ := not_assumpB1_of_affineSpan_eq hne₁
    (hsub fourNodeSwap_pvl_1 fourNodeSwap_pvl_3 hpar1)
    (hsub fourNodeSwap_pvl_3 fourNodeSwap_pvl_1 (hpar1.trans (add_comm _ _)))
  have hnotB1₂ := not_assumpB1_of_affineSpan_eq hne₂
    (hsub hp2_0 hp2_2 hpar1.symm) (hsub hp2_2 hp2_0 (hpar1.symm.trans (add_comm _ _)))
  have haug_pos : 0 < augTreeHausdorff ω₁ ω₂ := by
    obtain ⟨σ, hσ⟩ := exists_equiv_augTreeHausdorff_eq ω₁ ω₂
    have hle_sum : Metric.hausdorffDist (componentPolytope T₁ ρ l₁₁)
        (componentPolytope T₂ ρ (σ l₁₁)) ≤ augTreeHausdorff ω₁ ω₂ := hσ ▸
      le_trans (le_add_of_nonneg_right (abs_nonneg _)) (Finset.single_le_sum
        (fun l _ ↦ augCost_nonneg ω₁ ω₂ l (σ l)) (DRT.mem_leafFinset _ l₁₁))
    have h3_mem : ρ 3 ∈ componentPolytope T₂ ρ (σ l₁₁) := componentPolytope_def _ _ _ ▸
      subset_convexHull ℝ _ ((mem_componentVertices_iff _ _ _).mpr ⟨3, by
        rcases hleaf_T2 (σ l₁₁) with h0 | h2 <;> [simp [h0, hp2_0]; simp [h2, hp2_2]], rfl⟩)
    have hinf_le : Metric.infDist (ρ 3) (componentPolytope T₁ ρ l₁₁) ≤
        Metric.hausdorffDist (componentPolytope T₁ ρ l₁₁) (componentPolytope T₂ ρ (σ l₁₁)) := by
      rw [Metric.hausdorffDist_comm]
      exact Metric.infDist_le_hausdorffDist_of_mem h3_mem
        (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
          (componentPolytope_nonempty T₂ ρ (σ l₁₁)) (componentPolytope_nonempty T₁ ρ l₁₁)
          (isCompact_componentPolytope _ _ _).isBounded
          (isCompact_componentPolytope _ _ _).isBounded)
    have hlow : (1 / 6 : ℝ) ≤ Metric.infDist (ρ 3) (componentPolytope T₁ ρ l₁₁) := by
      rw [Metric.le_infDist (componentPolytope_nonempty T₁ ρ l₁₁)]; intro x hx
      have hx1 : (2 / 6 : ℝ) ≤ x 1 := by
        refine (componentPolytope_def T₁ ρ l₁₁ ▸ convexHull_min (fun θ hθ ↦ ?_)
          (convex_halfSpace_ge (proj3 1).isLinear (2 / 6))) hx
        obtain ⟨u, hu, rfl⟩ := (mem_componentVertices_iff _ _ _).mp hθ
        rw [show l₁₁.1 = 1 from rfl, fourNodeSwap_pvl_1] at hu
        rcases (by simpa using hu : u = 0 ∨ u = 2 ∨ u = 1) with rfl | rfl | rfl <;>
          simp [ρ, θs, vec3, proj3]; norm_num
      have hcoord : (1 / 6 : ℝ) ≤ |(ρ 3 - x) 1| := by
        rw [show (ρ 3 - x) 1 = 1 / 6 - x 1 by simp [ρ, θs, vec3], abs_of_nonpos (by linarith)]
        linarith
      exact hcoord.trans ((PiLp.norm_apply_le (ρ 3 - x) 1).trans_eq (dist_eq_norm (ρ 3) x).symm)
    linarith
  let Ψ : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 3) :=
    fun y ↦ ρ 0 + y 0 • (ρ 1 - ρ 0) + y 1 • (ρ 3 - ρ 0)
  have hΨ_cont : Continuous Ψ := by fun_prop
  let Q : Set (Fin 2 → ℝ) := {z | 0 < z 0 ∧ z 0 < 1 ∧ 0 < z 1 ∧ z 1 < 1}
  have hQ_meas : MeasurableSet Q := ((isOpen_lt continuous_const (continuous_apply 0)).inter
    ((isOpen_lt (continuous_apply 0) continuous_const).inter
      ((isOpen_lt continuous_const (continuous_apply 1)).inter
        (isOpen_lt (continuous_apply 1) continuous_const)))).measurableSet
  let N₁ := mkLin2 1 1 1 0; let N₂ := mkLin2 1 0 1 1
  let N₃ := mkLin2 (-1) (-1) 1 0; let N₄ := mkLin2 (-1) 0 1 1
  let Q₁ : Set (Fin 2 → ℝ) := {z | z ∈ Q ∧ z 1 < z 0}
  let Q₂ : Set (Fin 2 → ℝ) := {z | z ∈ Q ∧ z 0 < z 1}
  let Q₃ : Set (Fin 2 → ℝ) := {z | z ∈ Q ∧ z 0 + z 1 < 1}
  let Q₄ : Set (Fin 2 → ℝ) := {z | z ∈ Q ∧ 1 < z 0 + z 1}
  have himgN₁ : (fun y ↦ ![0, 0] + N₁ y) '' stdDelta2 = Q₁ :=
    mkLin2_image_eq 0 0 1 1 1 0 (fun a b ↦ (0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1) ∧ b < a) rfl
      (fun _ b ↦ b) (fun a b ↦ a - b)
      (fun _ _ h0 h1 hs ↦ ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, by linarith⟩)
      (fun _ _ ⟨⟨a0, a1, b0, b1⟩, h⟩ ↦ ⟨by linarith, by linarith, by linarith⟩)
      (fun _ _ _ ↦ by ring) (fun _ _ _ ↦ by ring)
  have himgN₂ : (fun y ↦ ![0, 0] + N₂ y) '' stdDelta2 = Q₂ :=
    mkLin2_image_eq 0 0 1 0 1 1 (fun a b ↦ (0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1) ∧ a < b) rfl
      (fun a _ ↦ a) (fun a b ↦ b - a)
      (fun _ _ h0 h1 hs ↦ ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, by linarith⟩)
      (fun _ _ ⟨⟨a0, a1, b0, b1⟩, h⟩ ↦ ⟨by linarith, by linarith, by linarith⟩)
      (fun _ _ _ ↦ by ring) (fun _ _ _ ↦ by ring)
  have himgN₃ : (fun y ↦ ![1, 0] + N₃ y) '' stdDelta2 = Q₃ :=
    mkLin2_image_eq 1 0 (-1) (-1) 1 0 (fun a b ↦ (0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1) ∧ a + b < 1) rfl
      (fun _ b ↦ b) (fun a b ↦ 1 - a - b)
      (fun _ _ h0 h1 hs ↦ ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, by linarith⟩)
      (fun _ _ ⟨⟨a0, a1, b0, b1⟩, h⟩ ↦ ⟨by linarith, by linarith, by linarith⟩)
      (fun _ _ _ ↦ by ring) (fun _ _ _ ↦ by ring)
  have himgN₄ : (fun y ↦ ![1, 0] + N₄ y) '' stdDelta2 = Q₄ :=
    mkLin2_image_eq 1 0 (-1) 0 1 1 (fun a b ↦ (0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1) ∧ 1 < a + b) rfl
      (fun a _ ↦ 1 - a) (fun a b ↦ a + b - 1)
      (fun _ _ h0 h1 hs ↦ ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, by linarith⟩)
      (fun _ _ ⟨⟨a0, a1, b0, b1⟩, h⟩ ↦ ⟨by linarith, by linarith, by linarith⟩)
      (fun _ _ _ ↦ by ring) (fun _ _ _ ↦ by ring)
  have hG1₁ : ENNReal.ofReal (1 / 2 : ℝ) • componentMixingMeasure T₁ ρ l₁₁ 1 =
      ((volume : Measure (Fin 2 → ℝ)).restrict Q₁).map Ψ :=
    half_comp_mixing_unit T₁ ρ l₁₁ fourNodeSwap_pvl_1 hΨ_cont
      (by rw [det_mkLin2]; norm_num : LinearMap.det N₁ = -1) (by norm_num) ![0, 0] himgN₁
      fun y ↦ by ext i; fin_cases i <;> simp [Ψ, N₁, mkLin2, ρ, θs, vec3] <;> ring
  have hG1₃ : ENNReal.ofReal (1 / 2 : ℝ) • componentMixingMeasure T₁ ρ l₁₃ 1 =
      ((volume : Measure (Fin 2 → ℝ)).restrict Q₂).map Ψ :=
    half_comp_mixing_unit T₁ ρ l₁₃ fourNodeSwap_pvl_3 hΨ_cont
      (by rw [det_mkLin2]; norm_num : LinearMap.det N₂ = 1) (by norm_num) ![0, 0] himgN₂
      fun y ↦ by ext i; fin_cases i <;> simp [Ψ, N₂, mkLin2, ρ, θs, vec3] <;> ring
  have hG2₀ : ENNReal.ofReal (1 / 2 : ℝ) • componentMixingMeasure T₂ ρ l₂₀ 1 =
      ((volume : Measure (Fin 2 → ℝ)).restrict Q₃).map Ψ :=
    half_comp_mixing_unit T₂ ρ l₂₀ hp2_0 hΨ_cont
      (by rw [det_mkLin2]; norm_num : LinearMap.det N₃ = 1) (by norm_num) ![1, 0] himgN₃
      fun y ↦ by ext i; fin_cases i <;> simp [Ψ, N₃, mkLin2, ρ, θs, vec3] <;> ring
  have hG2₂ : ENNReal.ofReal (1 / 2 : ℝ) • componentMixingMeasure T₂ ρ l₂₂ 1 =
      ((volume : Measure (Fin 2 → ℝ)).restrict Q₄).map Ψ :=
    half_comp_mixing_unit T₂ ρ l₂₂ hp2_2 hΨ_cont
      (by rw [det_mkLin2]; norm_num : LinearMap.det N₄ = -1) (by norm_num) ![1, 0] himgN₄
      fun y ↦ by ext i; fin_cases i <;> simp [Ψ, N₄, mkLin2, ρ, θs, vec3] <;> ring
  have hmix_eq : mixingMeasure ω₁.toFixedTreeParam (fun _ ↦ 1) =
      mixingMeasure ω₂.toFixedTreeParam (fun _ ↦ 1) := by
    have hfin₁ : T₁.leafFinset = {l₁₁, l₁₃} := by
      ext l; simpa [DRT.mem_leafFinset, l₁₁, l₁₃, Subtype.ext_iff] using fourNodeSwap_leaf l
    have hfin₂ : T₂.leafFinset = {l₂₀, l₂₂} := by
      ext l; simpa [DRT.mem_leafFinset, l₂₀, l₂₂, Subtype.ext_iff] using hleaf_T2 l
    simp only [mixingMeasure_def, ModelParam.toFixedTreeParam_topicMap,
      ModelParam.toFixedTreeParam_pathProb]
    rw [hfin₁, Finset.sum_pair hne₁, hfin₂, Finset.sum_pair hne₂,
      hwt1 l₁₁, hwt1 l₁₃, hwt2 l₂₀, hwt2 l₂₂, hG1₁, hG1₃, hG2₀, hG2₂,
      ← Measure.map_add _ _ hΨ_cont.measurable, volume_restrict_split_diag hQ_meas,
      ← Measure.map_add _ _ hΨ_cont.measurable, volume_restrict_split_sum_one hQ_meas]
  refine ⟨ω₁, ω₂, hiso, rfl, hA1₁, hA2₁, hB2₁, hnotB1₁, hA1₂, hA2₂, hB2₂, hnotB1₂,
    haug_pos, hmix_eq, fun n ↦ by simp only [modelDocMeasure_def, modelDocPMF_def, hmix_eq],
    fun n ↦ statTV_modelDocMeasure_eq_zero_of_mixingMeasure_eq _ _ hmix_eq n⟩

end Remark6Examples

end Papers.arxiv_2408_14327
