module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhifei Yan, "The chromatic number of very
   dense random graphs", arXiv:2405.13914 (v1), https://arxiv.org/abs/2405.13914v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13914.PseudorandomRegularity

/-!
# Bounding External Neighbors Inside the Largest Triangle-Matching

This module formalizes Section 3 of `arXiv:2405.13914v2` under standard Lean axioms: throughout
`n⁻¹ log n ≪ q ≪ n^{-2/3}`, with superpolynomially small failure probability no `T ⊆ Fin n` with
`2 * #T ≤ n` has more than a `δ`-fraction of `extNeighbors G T` inside `maxTriangleMatchingVerts G`.

## Main declarations

- `Papers.«arxiv-2405.13914».IsBadNeighborSet`, `Papers.«arxiv-2405.13914».interTriangleNeighbors`,
  `Papers.«arxiv-2405.13914».disjointTriangleNeighbors`,
  `Papers.«arxiv-2405.13914».extNeighbors_inter_maxTriangleMatchingVerts_subset`
- `Papers.«arxiv-2405.13914».quarter_mul_le_card_extNeighbors_of_isRegularGraph`,
  `Papers.«arxiv-2405.13914».eventually_not_isBadNeighborSet_of_inv_le_card`,
  `Papers.«arxiv-2405.13914».card_interTriangleNeighbors_le_of_isRegularGraph`,
  `Papers.«arxiv-2405.13914».eventually_card_interTriangleNeighbors_lt_of_nonempty`,
  `Papers.«arxiv-2405.13914».eventually_card_interTriangleNeighbors_le`
- `Papers.«arxiv-2405.13914».avoidingSubgraphFamily`, `Papers.«arxiv-2405.13914».avoidingTriangles`,
  `Papers.«arxiv-2405.13914».subgraphFamilyMaxEdgeDeg_avoidingSubgraphFamily_lt`,
  `Papers.«arxiv-2405.13914».eventually_measureReal_avoidingTriangles_ge_le`,
  `Papers.«arxiv-2405.13914».eventually_measureReal_disjointTriangleNeighbors_ge_le`
- `Papers.«arxiv-2405.13914».isSuperpolyDecay_exists_isBadNeighborSet`,
  `Papers.«arxiv-2405.13914».whpBinomialRandom_forall_not_isBadNeighborSet`,
  `Papers.«arxiv-2405.13914».whpBinomialRandom_forall_not_isBadNeighborSet_witnessProb`

## Source correspondence

Section 3 (`\label{section3}`, lines 466–800) of `arXiv:2405.13914v2`:
- `\label{D(T)}`, `\label{lem:DT:unlikely}`: `IsBadNeighborSet`, `interTriangleNeighbors`,
  `disjointTriangleNeighbors`, `extNeighbors_inter_maxTriangleMatchingVerts_subset`,
  `isSuperpolyDecay_exists_isBadNeighborSet`, `whpBinomialRandom_forall_not_isBadNeighborSet`.
- `\label{ob1}`, `\label{eq:obs1}`, `\label{ob2}`, `\label{eq:lambda1:bound}`:
  `quarter_mul_le_card_extNeighbors_of_isRegularGraph`,
  `eventually_not_isBadNeighborSet_of_inv_le_card`,
  `card_interTriangleNeighbors_le_of_isRegularGraph`,
  `eventually_card_interTriangleNeighbors_lt_of_nonempty`,
  `eventually_card_interTriangleNeighbors_le`.
- `\label{ob3}`, `\label{eq:Lambda2}`, `\label{def:ZTA}`, `\label{lem:ZTA:and:R}`,
  `\label{eq:Abounds}`, `\label{claim:Ystar}`: `avoidingTriangles`, `avoidingSubgraphFamily`,
  `integral_card_avoidingTriangles_le`, `subgraphFamilyMaxEdgeDeg_avoidingSubgraphFamily_lt`,
  `eventually_measureReal_avoidingTriangles_ge_le`,
  `eventually_measureReal_disjointTriangleNeighbors_ge_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2405_13914

open Asymptotics Filter MeasureTheory ProbabilityTheory Real SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory Topology

/-! ### 1. Bad neighborhood sets and triangle-witness decompositions -/

/-- Event `\cD(T)` that strictly more than a `δ`-fraction of `extNeighbors G T` lies in `S(G)`. -/
def IsBadNeighborSet {n : ℕ} (δ : ℝ) (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) : Prop :=
  δ * (#(extNeighbors G T) : ℝ) < (#(extNeighbors G T ∩ maxTriangleMatchingVerts G) : ℝ)

/-- Unfolding theorem for `IsBadNeighborSet`. -/
theorem isBadNeighborSet_def {n : ℕ} (δ : ℝ) (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) :
    IsBadNeighborSet δ G T ↔
      δ * (#(extNeighbors G T) : ℝ) < (#(extNeighbors G T ∩ maxTriangleMatchingVerts G) : ℝ) :=
  Iff.rfl

@[simp, grind =] theorem not_isBadNeighborSet_iff {n : ℕ} {δ : ℝ} {G : SimpleGraph (Fin n)}
    {T : Finset (Fin n)} : ¬ IsBadNeighborSet δ G T ↔
      (#(extNeighbors G T ∩ maxTriangleMatchingVerts G) : ℝ) ≤ δ * (#(extNeighbors G T) : ℝ) :=
  not_lt
@[simp] theorem not_isBadNeighborSet_empty {n : ℕ} (δ : ℝ) (G : SimpleGraph (Fin n)) :
    ¬ IsBadNeighborSet δ G ∅ := by simp
@[simp] theorem not_isBadNeighborSet_bot {n : ℕ} (δ : ℝ) (T : Finset (Fin n)) :
    ¬ IsBadNeighborSet δ (⊥ : SimpleGraph (Fin n)) T := by simp

/-- Removing `maxTriangleMatchingVerts G` retains at least `(1 - δ) * #(extNeighbors G T)` vertices
whenever `¬ IsBadNeighborSet δ G T` holds. -/
theorem one_sub_mul_card_extNeighbors_le_card_sdiff {n : ℕ} {δ : ℝ} {G : SimpleGraph (Fin n)}
    {T : Finset (Fin n)} (hgood : ¬ IsBadNeighborSet δ G T) :
    (1 - δ) * (#(extNeighbors G T) : ℝ) ≤
      (#(extNeighbors G T \ maxTriangleMatchingVerts G) : ℝ) := by
  have h : (#(extNeighbors G T \ maxTriangleMatchingVerts G) : ℝ) +
      (#(extNeighbors G T ∩ maxTriangleMatchingVerts G) : ℝ) = (#(extNeighbors G T) : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_inter (extNeighbors G T) (maxTriangleMatchingVerts G)
  linarith [not_isBadNeighborSet_iff.mp hgood]

/-- Set `\Lambda_1(T)` of vertices in `extNeighbors G T` in a triangle of `G` intersecting `T`. -/
noncomputable def interTriangleNeighbors {n : ℕ} (G : SimpleGraph (Fin n))
    (T : Finset (Fin n)) : Finset (Fin n) := by
  classical exact (extNeighbors G T).filter fun x ↦
    ∃ t : Finset (Fin n), G.IsNClique 3 t ∧ x ∈ t ∧ (t ∩ T).Nonempty

@[simp, grind =] theorem mem_interTriangleNeighbors {n : ℕ} {G : SimpleGraph (Fin n)}
    {T : Finset (Fin n)} {x : Fin n} : x ∈ interTriangleNeighbors G T ↔
      x ∈ extNeighbors G T ∧ ∃ t : Finset (Fin n), G.IsNClique 3 t ∧ x ∈ t ∧ (t ∩ T).Nonempty := by
  classical
  unfold interTriangleNeighbors; exact Finset.mem_filter
@[simp] theorem interTriangleNeighbors_empty {n : ℕ} (G : SimpleGraph (Fin n)) :
    interTriangleNeighbors G ∅ = ∅ := by ext x; simp
@[simp] theorem interTriangleNeighbors_bot {n : ℕ} (T : Finset (Fin n)) :
    interTriangleNeighbors (⊥ : SimpleGraph (Fin n)) T = ∅ := by ext x; simp

/-- Set `\Lambda_2(T)` of vertices in `extNeighbors G T` in a triangle of `G` disjoint from `T`. -/
noncomputable def disjointTriangleNeighbors {n : ℕ} (G : SimpleGraph (Fin n))
    (T : Finset (Fin n)) : Finset (Fin n) := by
  classical exact (extNeighbors G T).filter fun x ↦
    ∃ t : Finset (Fin n), G.IsNClique 3 t ∧ x ∈ t ∧ Disjoint t T

@[simp, grind =] theorem mem_disjointTriangleNeighbors {n : ℕ} {G : SimpleGraph (Fin n)}
    {T : Finset (Fin n)} {x : Fin n} : x ∈ disjointTriangleNeighbors G T ↔
      x ∈ extNeighbors G T ∧ ∃ t : Finset (Fin n), G.IsNClique 3 t ∧ x ∈ t ∧ Disjoint t T := by
  classical
  unfold disjointTriangleNeighbors; exact Finset.mem_filter
@[simp] theorem disjointTriangleNeighbors_empty {n : ℕ} (G : SimpleGraph (Fin n)) :
    disjointTriangleNeighbors G ∅ = ∅ := by ext x; simp
@[simp] theorem disjointTriangleNeighbors_bot {n : ℕ} (T : Finset (Fin n)) :
    disjointTriangleNeighbors (⊥ : SimpleGraph (Fin n)) T = ∅ := by ext x; simp

/-- Every vertex in `extNeighbors G T ∩ maxTriangleMatchingVerts G` belongs to either
`interTriangleNeighbors G T` or `disjointTriangleNeighbors G T`. -/
theorem extNeighbors_inter_maxTriangleMatchingVerts_subset {n : ℕ} (G : SimpleGraph (Fin n))
    (T : Finset (Fin n)) : extNeighbors G T ∩ maxTriangleMatchingVerts G ⊆
      interTriangleNeighbors G T ∪ disjointTriangleNeighbors G T := fun x hx ↦ by
  obtain ⟨hxN, hxS⟩ := Finset.mem_inter.mp hx
  obtain ⟨t, ht, hxt⟩ := mem_maxTriangleMatchingVerts_imp_exists_is3Clique hxS
  by_cases hne : (t ∩ T).Nonempty
  · exact Finset.mem_union_left _ (mem_interTriangleNeighbors.mpr ⟨hxN, t, ht, hxt, hne⟩)
  · rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hne
    exact Finset.mem_union_right _ (mem_disjointTriangleNeighbors.mpr ⟨hxN, t, ht, hxt, hne⟩)

/-- Cardinality consequence of `extNeighbors_inter_maxTriangleMatchingVerts_subset`. -/
theorem card_extNeighbors_inter_maxTriangleMatchingVerts_le {n : ℕ} (G : SimpleGraph (Fin n))
    (T : Finset (Fin n)) : #(extNeighbors G T ∩ maxTriangleMatchingVerts G) ≤
      #(interTriangleNeighbors G T) + #(disjointTriangleNeighbors G T) :=
  (Finset.card_le_card (extNeighbors_inter_maxTriangleMatchingVerts_subset G T)).trans
    (Finset.card_union_le _ _)

/-! ### 2. Large vertex sets -/

private lemma exp_neg_le_one_div_one_add {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 / (1 + x) := by
  rw [Real.exp_neg, one_div]; exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp x])
private lemma exp_neg_le_of_inv_le {a x : ℝ} (ha : 0 < a) (hx : 1 / a ≤ x) : Real.exp (-x) ≤ a :=
  (exp_neg_le_one_div_one_add (le_trans (by positivity) hx)).trans (((one_div_le_one_div
    (by linarith [le_trans (by positivity) hx]) (by positivity)).mpr (by linarith)).trans_eq
    (one_div_one_div a))

/-- If `IsRegularGraph n q ω₀ G` holds with `7 ≤ ω₀`, `2 * #T ≤ n`, and `1 ≤ q * #T`, then
`n / 4 ≤ #(extNeighbors G T)`. -/
theorem quarter_mul_le_card_extNeighbors_of_isRegularGraph {n : ℕ} {q : unitInterval} {ω₀ : ℝ}
    {G : SimpleGraph (Fin n)} (hG : IsRegularGraph n q ω₀ G) (hω₀ : 7 ≤ ω₀)
    {T : Finset (Fin n)} (hTn : 2 * #T ≤ n) (hTq : 1 ≤ (q : ℝ) * (#T : ℝ)) :
    (n : ℝ) / 4 ≤ (#(extNeighbors G T) : ℝ) := by
  rw [isRegularGraph_def] at hG; have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  by_cases hle : (q : ℝ) * (#T : ℝ) ≤ ω₀
  · have hexp : Real.exp (-(q : ℝ) * (#T : ℝ) / 2) ≤ 2 / 3 :=
      (Real.exp_le_exp.mpr (by linarith : -(q : ℝ) * (#T : ℝ) / 2 ≤ -(1 / 2 : ℝ))).trans
        ((exp_neg_le_one_div_one_add (by norm_num)).trans_eq (by norm_num))
    linarith [hG.2.2.2.2 T hTq hle, mul_le_mul_of_nonneg_right
      (by linarith : (1 / 3 : ℝ) ≤ 1 - Real.exp (-(q : ℝ) * (#T : ℝ) / 2)) hn_nn]
  · push Not at hle
    have hq_pos := pos_of_mul_pos_left (by linarith : (0 : ℝ) < (q : ℝ) * (#T : ℝ))
      (Nat.cast_nonneg #T)
    obtain ⟨T₀, hT₀_sub, hT₀_card⟩ :=
      Finset.exists_subset_card_eq (Nat.floor_le_of_le ((div_lt_iff₀ hq_pos).mpr (by linarith)).le)
    have hqT₀_hi : (q : ℝ) * (#T₀ : ℝ) ≤ ω₀ := by
      rw [hT₀_card, mul_comm]; exact (le_div_iff₀ hq_pos).mp (Nat.floor_le (by positivity))
    have hqT₀_gt6 : 6 < (q : ℝ) * (#T₀ : ℝ) := by
      rw [hT₀_card]; have hlt := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one (ω₀ / (q : ℝ))) hq_pos
      rw [mul_div_cancel₀ _ hq_pos.ne'] at hlt; linarith [q.2.2]
    have hexp : Real.exp (-(q : ℝ) * (#T₀ : ℝ) / 2) ≤ 1 / 4 :=
      (Real.exp_le_exp.mpr (by linarith : -(q : ℝ) * (#T₀ : ℝ) / 2 ≤ -(3 : ℝ))).trans
        ((exp_neg_le_one_div_one_add (by norm_num)).trans_eq (by norm_num))
    have hm := (mul_le_mul_of_nonneg_right (by linarith : (3 / 4 : ℝ) ≤
      1 - Real.exp (-(q : ℝ) * (#T₀ : ℝ) / 2)) hn_nn).trans (hG.2.2.2.2 T₀ (by linarith) hqT₀_hi)
    have hcard_real : (#(extNeighbors G T₀) : ℝ) ≤ (#T : ℝ) + (#(extNeighbors G T) : ℝ) := by
      exact_mod_cast (Finset.card_le_card Finset.subset_union_right).trans
        ((Finset.card_le_card (extNeighbors_mono_union G hT₀_sub)).trans_eq
          (Finset.card_union_of_disjoint (disjoint_extNeighbors G T)))
    linarith [show 2 * (#T : ℝ) ≤ (n : ℝ) by exact_mod_cast hTn]

/-- Throughout `n⁻¹ log n ≪ q ≪ n^{-2/3}`, for every `δ > 0`, eventually no regular graph admits a
bad neighbor set `T` with `2 * #T ≤ n` and `1 / q(n) ≤ #T`. -/
theorem eventually_not_isBadNeighborSet_of_inv_le_card {q : ℕ → unitInterval}
    (hlo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ (q n : ℝ)))
    (hhi : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ))))
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) (T : Finset (Fin n)),
      IsRegularGraph n (q n) (regularScale q n) G → 2 * #T ≤ n → 1 / (q n : ℝ) ≤ (#T : ℝ) →
      ¬ IsBadNeighborSet δ G T := by
  obtain ⟨hscale_top, hcube, hexp_sq, _⟩ := regularScale_spec hlo hhi
  filter_upwards [tendsto_atTop.mp hscale_top (max 7 (12 / δ)), hcube, hexp_sq,
    eventually_ge_atTop 3] with n hω hω3 hn2q3 hn G T hG hTn hTq
  rw [not_isBadNeighborSet_iff]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hω7 : 7 ≤ regularScale q n := (le_max_left _ _).trans hω
  have hq_pos : 0 < (q n : ℝ) := pos_of_mul_pos_right
    (by nlinarith [show 0 < (regularScale q n) ^ 3 by positivity] : 0 < (n : ℝ) * (q n : ℝ))
    hn_pos.le
  have hN_lo := quarter_mul_le_card_extNeighbors_of_isRegularGraph hG hω7 hTn
    (by rw [mul_comm]; exact (div_le_iff₀ hq_pos).mp hTq)
  have hexp_le : Real.exp (-regularScale q n) ≤ δ / 12 :=
    exp_neg_le_of_inv_le (by positivity) (by rw [one_div_div]; exact (le_max_right _ _).trans hω)
  have hS_le : (#(extNeighbors G T ∩ maxTriangleMatchingVerts G) : ℝ) ≤
      3 * (n : ℝ) ^ 3 * (q n : ℝ) ^ 3 :=
    (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)).trans
      (card_maxTriangleMatchingVerts_le_of_isRegularGraph hG)
  have h1 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hn2q3.trans hexp_le) (by norm_num : (0 : ℝ) ≤ 3)) hn_pos.le
  linarith [mul_le_mul_of_nonneg_left hN_lo hδ.le,
    show 3 * (n : ℝ) ^ 3 * (q n : ℝ) ^ 3 = 3 * ((n : ℝ) ^ 2 * (q n : ℝ) ^ 3) * (n : ℝ) by ring]

/-! ### 3. Small vertex sets: intersecting triangles -/

/-- On `IsRegularGraph n q ω₀ G`, `#(interTriangleNeighbors G T) ≤ 3 * ω₀ * #T * log n`. -/
theorem card_interTriangleNeighbors_le_of_isRegularGraph {n : ℕ} {q : unitInterval} {ω₀ : ℝ}
    {G : SimpleGraph (Fin n)} (hG : IsRegularGraph n q ω₀ G) (T : Finset (Fin n)) :
    (#(interTriangleNeighbors G T) : ℝ) ≤ 3 * ω₀ * (#T : ℝ) * Real.log (n : ℝ) := by
  classical
  by_cases hT : T.Nonempty
  · rw [isRegularGraph_def] at hG
    let Ey (y : Fin n) := (Set.toFinite (G.induce (G.neighborSet y)).edgeSet).toFinset
    let edgeVerts {y : Fin n} (e : Sym2 (G.neighborSet y)) : Finset (Fin n) :=
      Sym2.lift ⟨fun a b ↦ {a.1, b.1}, fun a b ↦ Finset.pair_comm a.1 b.1⟩ e
    have hsub : interTriangleNeighbors G T ⊆ T.biUnion fun y ↦ (Ey y).biUnion edgeVerts := by
      intro x hx; obtain ⟨hxN, t, ht, hxt, y, hy⟩ := mem_interTriangleNeighbors.mp hx
      obtain ⟨hyt, hyT⟩ := Finset.mem_inter.mp hy
      have hxy : x ≠ y := fun h ↦ (mem_extNeighbors.mp hxN).1 (h ▸ hyT)
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by
        have := Finset.le_card_sdiff ({x, y} : Finset (Fin n)) t
        have := ht.card_eq; have := Finset.card_le_two (a := x) (b := y); omega : 0 < #(t \ {x, y}))
      obtain ⟨hzt, hz_not⟩ := Finset.mem_sdiff.mp hz
      refine Finset.mem_biUnion.mpr ⟨y, hyT, Finset.mem_biUnion.mpr
        ⟨s(⟨x, ht.isClique hyt hxt hxy.symm⟩,
          ⟨z, ht.isClique hyt hzt fun h ↦ hz_not (by simp [h])⟩), ?_, by simp [edgeVerts]⟩⟩
      rw [Set.Finite.mem_toFinset, mem_edgeSet, induce_adj]
      exact ht.isClique hxt hzt fun h ↦ hz_not (by simp [h])
    have hnat : #(interTriangleNeighbors G T) ≤
        ∑ y ∈ T, 2 * (G.induce (G.neighborSet y)).edgeSet.ncard :=
      ((Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le))).trans <|
        (Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum (g := fun _ ↦ 2) fun e _ ↦ by
          induction e using Sym2.ind with | _ a b
          simp only [edgeVerts, Sym2.lift_mk]; exact Finset.card_le_two (a := a.1) (b := b.1)
          ).trans_eq <| Finset.sum_congr rfl fun y _ ↦ by
          rw [Finset.sum_const, smul_eq_mul, mul_comm, ← Set.ncard_coe_finset,
            Set.Finite.coe_toFinset]
    obtain ⟨y₀, _⟩ := hT
    have hcast : (#(interTriangleNeighbors G T) : ℝ) ≤
        ∑ y ∈ T, 2 * ((G.induce (G.neighborSet y)).edgeSet.ncard : ℝ) := by exact_mod_cast hnat
    have hsum_le := (Finset.sum_le_sum fun y (_ : y ∈ T) ↦
      mul_le_mul_of_nonneg_left (hG.2.1 y) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul]; ring :
        ∑ _ ∈ T, 2 * (ω₀ * Real.log (n : ℝ)) = 2 * (#T : ℝ) * (ω₀ * Real.log (n : ℝ)))
    linarith [mul_nonneg (Nat.cast_nonneg #T) ((Nat.cast_nonneg _).trans (hG.2.1 y₀))]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT]; simp

/-- Throughout `n⁻¹ log n ≪ q ≪ n^{-2/3}`, for every `δ > 0`, eventually on every regular graph and
every nonempty `T` with `#T ≤ 1 / q(n)`, `#(interTriangleNeighbors G T) < δ * #N(T) / 2`. -/
theorem eventually_card_interTriangleNeighbors_lt_of_nonempty {q : ℕ → unitInterval}
    (hlo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ (q n : ℝ)))
    (hhi : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ))))
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) (T : Finset (Fin n)),
      IsRegularGraph n (q n) (regularScale q n) G → T.Nonempty → (#T : ℝ) ≤ 1 / (q n : ℝ) →
      (#(interTriangleNeighbors G T) : ℝ) < δ * (#(extNeighbors G T) : ℝ) / 2 := by
  obtain ⟨hscale_top, hcube, _, _⟩ := regularScale_spec hlo hhi
  filter_upwards [tendsto_atTop.mp hscale_top (max 1 (12 / δ + 1)), hcube,
    eventually_ge_atTop 3] with n hω hω3 hn G T hG hTne hTq
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hT_pos : (0 : ℝ) < (#T : ℝ) := by exact_mod_cast hTne.card_pos
  have hω1 : 1 ≤ regularScale q n := (le_max_left _ _).trans hω
  have hω_sq : 12 / δ < (regularScale q n) ^ 2 := by nlinarith [(le_max_right _ _).trans hω]
  have hN_lo : (n : ℝ) * (q n : ℝ) * (#T : ℝ) / 2 ≤ (#(extNeighbors G T) : ℝ) := by
    rw [isRegularGraph_def] at hG; exact (hG.2.2.2.1 T hTq).1
  have h3_lt : 3 * regularScale q n < δ * (regularScale q n) ^ 3 / 4 := by
    have hm := mul_lt_mul_of_pos_left hω_sq (by positivity : 0 < δ * regularScale q n / 4)
    have h1 : (δ * regularScale q n / 4) * (12 / δ) = 3 * regularScale q n := by
      field_simp [hδ.ne']; ring
    linarith [show (δ * regularScale q n / 4) * (regularScale q n) ^ 2 =
      δ * (regularScale q n) ^ 3 / 4 by ring]
  have hstep1 := mul_lt_mul_of_pos_right h3_lt (by positivity : 0 < (#T : ℝ) * Real.log (n : ℝ))
  have hstep2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hω3 (by positivity : 0 ≤ δ / 4)) hT_pos.le
  linarith [card_interTriangleNeighbors_le_of_isRegularGraph hG T,
    mul_le_mul_of_nonneg_left hN_lo (by positivity : 0 ≤ δ / 2)]

/-- Weak-inequality companion to `eventually_card_interTriangleNeighbors_lt_of_nonempty` holding
for all `T` (including `T = ∅`) with `#T ≤ 1 / q(n)`. -/
theorem eventually_card_interTriangleNeighbors_le {q : ℕ → unitInterval}
    (hlo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ (q n : ℝ)))
    (hhi : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ))))
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) (T : Finset (Fin n)),
      IsRegularGraph n (q n) (regularScale q n) G → (#T : ℝ) ≤ 1 / (q n : ℝ) →
      (#(interTriangleNeighbors G T) : ℝ) ≤ δ * (#(extNeighbors G T) : ℝ) / 2 := by
  filter_upwards [eventually_card_interTriangleNeighbors_lt_of_nonempty hlo hhi hδ] with
    n hlt G T hG hTq
  by_cases hT : T.Nonempty
  · exact (hlt G T hG hT hTq).le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT]; simp

/-! ### 4. Avoiding triangles and the deletion-method tail bound -/

private def avoidingTripleSets {n : ℕ} (T A : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard 3).filter fun t ↦ (t ∩ A).Nonempty ∧ Disjoint t T
private lemma mem_avoidingTripleSets {n : ℕ} {T A t : Finset (Fin n)} :
    t ∈ avoidingTripleSets T A ↔ #t = 3 ∧ (t ∩ A).Nonempty ∧ Disjoint t T := by
  simp [avoidingTripleSets, Finset.mem_powersetCard]

/-- Spanning `3`-clique subgraph family `\cS` of `3`-sets intersecting `A` and disjoint from `T`. -/
noncomputable def avoidingSubgraphFamily {n : ℕ} (T A : Finset (Fin n)) :
    Finset (SimpleGraph (Fin n)) := cliqueGraphFamily (avoidingTripleSets T A)
/-- Family `Z(T, A)` of `3`-cliques of `G` that intersect `A` and are disjoint from `T`. -/
noncomputable def avoidingTriangles {n : ℕ} (G : SimpleGraph (Fin n))
    (T A : Finset (Fin n)) : Finset (Finset (Fin n)) := by
  classical exact (avoidingTripleSets T A).filter (G.IsNClique 3 ·)

@[simp, grind =] theorem mem_avoidingTriangles {n : ℕ} {G : SimpleGraph (Fin n)}
    {T A t : Finset (Fin n)} : t ∈ avoidingTriangles G T A ↔
      G.IsNClique 3 t ∧ (t ∩ A).Nonempty ∧ Disjoint t T := by
  classical
  unfold avoidingTriangles; rw [Finset.mem_filter, mem_avoidingTripleSets]
  exact ⟨fun ⟨ht, hcl⟩ ↦ ⟨hcl, ht.2⟩, fun ⟨hcl, hA, hT⟩ ↦ ⟨⟨hcl.card_eq, hA, hT⟩, hcl⟩⟩
@[simp] theorem avoidingTriangles_empty_right {n : ℕ} (G : SimpleGraph (Fin n))
    (T : Finset (Fin n)) : avoidingTriangles G T ∅ = ∅ := by ext t; simp
@[simp] theorem avoidingTriangles_bot {n : ℕ} (T A : Finset (Fin n)) :
    avoidingTriangles (⊥ : SimpleGraph (Fin n)) T A = ∅ := by
  ext t; simp only [mem_avoidingTriangles, Finset.notMem_empty, iff_false, not_and]
  exact fun hcl _ _ ↦ cliqueFree_bot (by decide : 2 ≤ 3) t hcl

/-- `subgraphFamilyCount` on `avoidingSubgraphFamily T A` equals `#(avoidingTriangles G T A)`. -/
theorem subgraphFamilyCount_avoidingSubgraphFamily {n : ℕ} (G : SimpleGraph (Fin n))
    (T A : Finset (Fin n)) :
    subgraphFamilyCount (avoidingSubgraphFamily T A) G = #(avoidingTriangles G T A) := by
  classical
  exact subgraphFamilyCount_cliqueGraphFamily_three (fun _ ht ↦ (mem_avoidingTripleSets.mp ht).1) G

/-- `#(disjointTriangleNeighbors G T)` is at most
`3 * #(avoidingTriangles G T (extNeighbors G T))`. -/
theorem card_disjointTriangleNeighbors_le_three_mul {n : ℕ} (G : SimpleGraph (Fin n))
    (T : Finset (Fin n)) :
    #(disjointTriangleNeighbors G T) ≤ 3 * #(avoidingTriangles G T (extNeighbors G T)) := by
  have hsub : disjointTriangleNeighbors G T ⊆
      (avoidingTriangles G T (extNeighbors G T)).biUnion id := fun x hx ↦ by
    obtain ⟨hxN, t, ht, hxt, hdisj⟩ := mem_disjointTriangleNeighbors.mp hx
    exact Finset.mem_biUnion.mpr ⟨t,
      mem_avoidingTriangles.mpr ⟨ht, ⟨x, Finset.mem_inter.mpr ⟨hxt, hxN⟩⟩, hdisj⟩, hxt⟩
  exact ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans_eq <|
    (Finset.sum_congr rfl fun t ht ↦ (mem_avoidingTriangles.mp ht).1.card_eq).trans
      (by rw [Finset.sum_const, smul_eq_mul, mul_comm])

/-- Expected size of `avoidingTriangles G T A` under `G(Fin n, q)` is at most `q³ * #A * n²`. -/
theorem integral_card_avoidingTriangles_le {n : ℕ} (q : unitInterval) (T A : Finset (Fin n)) :
    ∫ G : SimpleGraph (Fin n), (#(avoidingTriangles G T A) : ℝ) ∂G(Fin n, q) ≤
      (q : ℝ) ^ 3 * (#A : ℝ) * (n : ℝ) ^ 2 := by
  have h3 : ∀ t ∈ avoidingTripleSets T A, #t = 3 := fun _ ht ↦ (mem_avoidingTripleSets.mp ht).1
  have hfun : (fun G : SimpleGraph (Fin n) ↦ (#(avoidingTriangles G T A) : ℝ)) =
      fun G ↦ (subgraphFamilyCount (cliqueGraphFamily (avoidingTripleSets T A)) G : ℝ) :=
    funext fun G ↦ by rw [← subgraphFamilyCount_avoidingSubgraphFamily]; rfl
  rw [hfun, integral_subgraphFamilyCount_eq_card_mul_pow
    (forall_ncard_edgeSet_cliqueGraphFamily_three h3) q,
    card_cliqueGraphFamily (fun t ht ↦ by have := h3 t ht; omega)]
  let P2 := (Finset.univ : Finset (Fin n)).powersetCard 2
  have hsub : avoidingTripleSets T A ⊆ (A ×ˢ P2).image fun p ↦ insert p.1 p.2 := fun t ht ↦ by
    obtain ⟨ht3, ⟨a, ha⟩, _⟩ := mem_avoidingTripleSets.mp ht
    obtain ⟨hat, haA⟩ := Finset.mem_inter.mp ha
    exact Finset.mem_image.mpr ⟨(a, t.erase a), Finset.mem_product.mpr ⟨haA,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        by rw [Finset.card_erase_of_mem hat, ht3]⟩⟩, Finset.insert_erase hat⟩
  have hcard_nat : #(avoidingTripleSets T A) ≤ #A * n ^ 2 :=
    ((Finset.card_le_card hsub).trans Finset.card_image_le).trans ((by simp [P2] :
      #(A ×ˢ P2) = #A * n.choose 2).trans_le (Nat.mul_le_mul_left #A
      ((Nat.choose_le_descFactorial n 2).trans (Nat.descFactorial_le_pow n 2))))
  linarith [mul_le_mul_of_nonneg_right
    (show (#(avoidingTripleSets T A) : ℝ) ≤ (#A : ℝ) * (n : ℝ) ^ 2 by exact_mod_cast hcard_nat)
    (pow_nonneg q.2.1 3)]

private def IsComplCodegreeBounded {n : ℕ} (T : Finset (Fin n)) (ω₀ : ℝ)
    (G : SimpleGraph (Fin n)) : Prop :=
  ∀ x y : Fin n, x ≠ y → (((G ⊓ cliqueGraph (Finset.univ \ T)).neighborSet x ∩
    (G ⊓ cliqueGraph (Finset.univ \ T)).neighborSet y).ncard : ℝ) ≤ ω₀
private lemma isComplCodegreeBounded_of_isRegularGraph {n : ℕ} {q : unitInterval} {ω₀ : ℝ}
    {G : SimpleGraph (Fin n)} (hG : IsRegularGraph n q ω₀ G) (T : Finset (Fin n)) :
    IsComplCodegreeBounded T ω₀ G := by
  rw [isRegularGraph_def] at hG; intro x y hxy
  have hsub := Set.inter_subset_inter
    (neighborSet_mono (inf_le_left : G ⊓ cliqueGraph (Finset.univ \ T) ≤ G) x)
    (neighborSet_mono (inf_le_left : G ⊓ cliqueGraph (Finset.univ \ T) ≤ G) y)
  exact (Nat.cast_le.mpr (Set.ncard_le_ncard hsub (Set.toFinite _))).trans (hG.2.2.1 x y hxy)

private lemma subgraphFamilyMaxEdgeDeg_avoidingSubgraphFamily_le_of_compl {n : ℕ}
    {T A : Finset (Fin n)} {ω₀ : ℝ} (hω₀ : 0 ≤ ω₀) {G : SimpleGraph (Fin n)}
    (hcomm : IsComplCodegreeBounded T ω₀ G) :
    (subgraphFamilyMaxEdgeDeg (avoidingSubgraphFamily T A) G : ℝ) ≤ ω₀ := by
  classical
  have heq : subgraphFamilyMaxEdgeDeg (avoidingSubgraphFamily T A) G =
      subgraphFamilyMaxEdgeDeg (avoidingSubgraphFamily T A)
        (G ⊓ cliqueGraph (Finset.univ \ T)) := by
    rw [subgraphFamilyMaxEdgeDeg_def, subgraphFamilyMaxEdgeDeg_def]
    refine Finset.sup_congr rfl fun _ _ ↦ congrArg Finset.card (Finset.filter_congr fun W hW ↦ ?_)
    obtain ⟨t, ht, rfl⟩ := mem_cliqueGraphFamily.mp hW
    have hdisj := (mem_avoidingTripleSets.mp ht).2.2
    have hWH : cliqueGraph t ≤ cliqueGraph (Finset.univ \ T) := fun u v hadj ↦ by
      obtain ⟨hne, hut, hvt⟩ := cliqueGraph_adj.mp hadj
      exact cliqueGraph_adj.mpr ⟨hne,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, Finset.disjoint_left.mp hdisj hut⟩,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, Finset.disjoint_left.mp hdisj hvt⟩⟩
    exact and_congr_right fun _ ↦ ⟨fun hWG ↦ le_inf hWG hWH, fun h ↦ h.trans inf_le_left⟩
  rw [heq]; exact subgraphFamilyMaxEdgeDeg_cliqueGraphFamily_three_le
    (fun _ ht ↦ (mem_avoidingTripleSets.mp ht).1) hω₀ hcomm
private lemma omega_lt_div_two_mul_r {n : ℕ} (hn : 3 ≤ n) {q : unitInterval} {ω₀ ε : ℝ}
    (hε : 0 < ε) (hω_ε : 32 / ε < ω₀) (hω3 : ω₀ ^ 3 * Real.log (n : ℝ) ≤ (n : ℝ) * (q : ℝ))
    {T : Finset (Fin n)} (hT : T.Nonempty) : ω₀ < (ε * (n : ℝ) * (q : ℝ) * (#T : ℝ) / 4) /
      (2 * (4 * ω₀ * (#T : ℝ) * Real.log (n : ℝ))) := by
  have hω_pos : 0 < ω₀ := lt_trans (div_pos (by norm_num) hε) hω_ε
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hT_pos : (0 : ℝ) < (#T : ℝ) := by exact_mod_cast hT.card_pos
  have hm1 := mul_lt_mul_of_pos_left hω_ε (by positivity : 0 < ε * ω₀ / 32)
  have hl : (ε * ω₀ / 32) * (32 / ε) = ω₀ := by field_simp [hε.ne']
  have h1 : ω₀ < ε * ω₀ ^ 2 / 32 := by linarith [show (ε * ω₀ / 32) * ω₀ = ε * ω₀ ^ 2 / 32 by ring]
  refine h1.trans_le ((le_div_iff₀ (by positivity)).mpr ?_)
  linarith [mul_le_mul_of_nonneg_left hω3 (by positivity : 0 ≤ ε * (#T : ℝ) / 4),
    show (ε * ω₀ ^ 2 / 32) * (2 * (4 * ω₀ * (#T : ℝ) * Real.log (n : ℝ))) =
      (ε * (#T : ℝ) / 4) * (ω₀ ^ 3 * Real.log (n : ℝ)) by ring]

/-- On `IsRegularGraph n q ω₀ G` with `32 / ε < ω₀`, `ω₀³ log n ≤ n q`, `3 ≤ n`, and `T.Nonempty`,
the maximum edge co-degree `Y^*` of `avoidingSubgraphFamily T A` satisfies `Y^* ≤ ω₀ < t / (2 * r)`
at `t = ε n q #T / 4` and `r = 4 ω₀ #T log n`. -/
theorem subgraphFamilyMaxEdgeDeg_avoidingSubgraphFamily_lt {n : ℕ} (hn : 3 ≤ n)
    {q : unitInterval} {ω₀ ε : ℝ} (hε : 0 < ε) (hω_ε : 32 / ε < ω₀)
    (hω3 : ω₀ ^ 3 * Real.log (n : ℝ) ≤ (n : ℝ) * (q : ℝ)) {G : SimpleGraph (Fin n)}
    (hG : IsRegularGraph n q ω₀ G) {T A : Finset (Fin n)} (hT : T.Nonempty) :
    let t : ℝ := ε * (n : ℝ) * (q : ℝ) * (#T : ℝ) / 4
    let r : ℝ := 4 * ω₀ * (#T : ℝ) * Real.log (n : ℝ)
    (subgraphFamilyMaxEdgeDeg (avoidingSubgraphFamily T A) G : ℝ) ≤ ω₀ ∧ ω₀ < t / (2 * r) :=
  ⟨subgraphFamilyMaxEdgeDeg_avoidingSubgraphFamily_le_of_compl
      (lt_trans (div_pos (by norm_num) hε) hω_ε).le (isComplCodegreeBounded_of_isRegularGraph hG T),
    omega_lt_div_two_mul_r hn hε hω_ε hω3 hT⟩

private lemma eventually_measureReal_avoidingTriangles_ge_compl_le {q : ℕ → unitInterval}
    (hlo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ (q n : ℝ)))
    (hhi : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ))))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ (T A : Finset (Fin n)),
      (n : ℝ) * (q n : ℝ) * (#T : ℝ) / 2 ≤ (#A : ℝ) →
      (#A : ℝ) ≤ 3 * (n : ℝ) * (q n : ℝ) * (#T : ℝ) / 2 →
      (G(Fin n, q n)).real {G | ε * (#A : ℝ) ≤ (#(avoidingTriangles G T A) : ℝ) ∧
        IsComplCodegreeBounded T (regularScale q n) G} ≤
      (n : ℝ) ^ (-regularScale q n * (#T : ℝ)) := by
  obtain ⟨hscale_top, hcube, hexp_sq, _⟩ := regularScale_spec hlo hhi
  filter_upwards [tendsto_atTop.mp hscale_top (max 1 (36 / ε)), hcube, hexp_sq,
    eventually_ge_atTop 3] with n hω hω3 hn2q3 hn T A hA_lo hA_hi
  by_cases hT : T.Nonempty
  · set ω₀ : ℝ := regularScale q n
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hT_pos : (0 : ℝ) < (#T : ℝ) := by exact_mod_cast hT.card_pos
    have hω_36 : 36 / ε ≤ ω₀ := (le_max_right _ _).trans hω
    have hω_pos : 0 < ω₀ := lt_of_lt_of_le (div_pos (by norm_num) hε) hω_36
    have hω_32 : 32 / ε < ω₀ := lt_of_lt_of_le (div_lt_div_of_pos_right (by norm_num) hε) hω_36
    have hq_pos : 0 < (q n : ℝ) := pos_of_mul_pos_right
      (by linarith [show 0 < ω₀ ^ 3 * Real.log (n : ℝ) by positivity] : 0 < (n : ℝ) * (q n : ℝ))
      hn_pos.le
    have hn2q3_le : (n : ℝ) ^ 2 * (q n : ℝ) ^ 3 ≤ ε / 36 :=
      hn2q3.trans (exp_neg_le_of_inv_le (by positivity) (by rw [one_div_div]; exact hω_36))
    set μ : ℝ := ∫ G', (subgraphFamilyCount (avoidingSubgraphFamily T A) G' : ℝ) ∂G(Fin n, q n)
    set t : ℝ := ε * (n : ℝ) * (q n : ℝ) * (#T : ℝ) / 4
    set r : ℝ := 4 * ω₀ * (#T : ℝ) * Real.log (n : ℝ)
    have ht_pos : 0 < t := by dsimp [t]; positivity
    have hr_pos : 0 < r := by dsimp [r]; positivity
    have hμ_nn : 0 ≤ μ := integral_nonneg fun _ ↦ Nat.cast_nonneg _
    have hμ_le : μ ≤ (q n : ℝ) ^ 3 * (#A : ℝ) * (n : ℝ) ^ 2 := by
      have hfun : (fun G' : SimpleGraph (Fin n) ↦
          (subgraphFamilyCount (avoidingSubgraphFamily T A) G' : ℝ)) =
          fun G' ↦ (#(avoidingTriangles G' T A) : ℝ) :=
        funext fun G' ↦ by rw [subgraphFamilyCount_avoidingSubgraphFamily]
      change ∫ G', (subgraphFamilyCount (avoidingSubgraphFamily T A) G' : ℝ) ∂G(Fin n, q n) ≤ _
      rw [hfun]; exact integral_card_avoidingTriangles_le (q n) T A
    have h6μ_le_t : 6 * μ ≤ t := by
      have hm := mul_le_mul (by linarith : 6 * (#A : ℝ) ≤ 9 * (n : ℝ) * (q n : ℝ) * (#T : ℝ))
        hn2q3_le (by positivity) (by positivity); dsimp [t]; linarith
    have ht_le_half : t ≤ ε * (#A : ℝ) / 2 := by
      dsimp [t]; linarith [mul_le_mul_of_nonneg_left hA_lo (by positivity : 0 ≤ ε / 2)]
    have hY_lt : ω₀ < t / (2 * r) := omega_lt_div_two_mul_r hn hε hω_32 hω3 hT
    have hsub : {G : SimpleGraph (Fin n) |
        ε * (#A : ℝ) ≤ (#(avoidingTriangles G T A) : ℝ) ∧ IsComplCodegreeBounded T ω₀ G} ⊆
        deletionRobustEvent (avoidingSubgraphFamily T A) (q n) r t := fun G ⟨hGA, hcomm⟩ ↦
      (setOf_subgraphFamilyCount_ge_subset (avoidingSubgraphFamily T A) (q n) hr_pos
        (show μ + t ≤ (subgraphFamilyCount (avoidingSubgraphFamily T A) G : ℝ) by
          rw [subgraphFamilyCount_avoidingSubgraphFamily]; linarith)).resolve_right fun hYgt ↦
          not_lt_of_ge (subgraphFamilyMaxEdgeDeg_avoidingSubgraphFamily_le_of_compl hω_pos.le
            hcomm (A := A)) (hY_lt.trans hYgt)
    have hS3 := forall_ncard_edgeSet_cliqueGraphFamily_three (T₀ := avoidingTripleSets T A)
      fun _ ht ↦ (mem_avoidingTripleSets.mp ht).1
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((measureReal_deletionRobustEvent_le_exp (by decide : 1 ≤ 3) hS3 (q n) hr_pos ht_pos
        ).trans ?_)
    have hfrac : r / 4 ≤ (r * t) / ((3 : ℝ) * (2 * μ + t)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
    have hexp_le : Real.exp (-(r * t) / ((3 : ℝ) * (2 * μ + t))) ≤ Real.exp (-r / 4) :=
      Real.exp_le_exp.mpr (by linarith [neg_div ((3 : ℝ) * (2 * μ + t)) (r * t)])
    exact hexp_le.trans_eq (by rw [Real.rpow_def_of_pos hn_pos]; congr 1; dsimp [r]; ring)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT]; simp [measureReal_le_one]

/-- Deletion-method upper bound on `Z(T, A) ∩ \cR`: throughout `n⁻¹ log n ≪ q ≪ n^{-2/3}`, for
every `ε > 0`, eventually for every `T, A ⊆ Fin n` satisfying `n q #T / 2 ≤ #A ≤ 3 n q #T / 2`,
`ℙ({|Z(T, A)| ≥ ε #A} ∩ \cR) ≤ n^{-ω₀ #T}`. -/
theorem eventually_measureReal_avoidingTriangles_ge_le {q : ℕ → unitInterval}
    (hlo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ (q n : ℝ)))
    (hhi : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ))))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ (T A : Finset (Fin n)),
      (n : ℝ) * (q n : ℝ) * (#T : ℝ) / 2 ≤ (#A : ℝ) →
      (#A : ℝ) ≤ 3 * (n : ℝ) * (q n : ℝ) * (#T : ℝ) / 2 →
      (G(Fin n, q n)).real {G | ε * (#A : ℝ) ≤ (#(avoidingTriangles G T A) : ℝ) ∧
        IsRegularGraph n (q n) (regularScale q n) G} ≤
      (n : ℝ) ^ (-regularScale q n * (#T : ℝ)) := by
  filter_upwards [eventually_measureReal_avoidingTriangles_ge_compl_le hlo hhi hε] with
    n hbound T A hA_lo hA_hi
  have hsub : {G : SimpleGraph (Fin n) | ε * (#A : ℝ) ≤ (#(avoidingTriangles G T A) : ℝ) ∧
      IsRegularGraph n (q n) (regularScale q n) G} ⊆ {G | ε * (#A : ℝ) ≤
      (#(avoidingTriangles G T A) : ℝ) ∧ IsComplCodegreeBounded T (regularScale q n) G} :=
    fun _ ⟨hGA, hG⟩ ↦ ⟨hGA, isComplCodegreeBounded_of_isRegularGraph hG T⟩
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (hbound T A hA_lo hA_hi)

/-! ### 5. Disjoint-edge independence and superpolynomial union bound -/

private lemma measureReal_inter_eq_mul_of_inf_sdiff {n : ℕ} (q : unitInterval)
    (H₀ : SimpleGraph (Fin n)) {E₁ E₂ : Set (SimpleGraph (Fin n))}
    (hE₁ : ∀ G : SimpleGraph (Fin n), G ∈ E₁ ↔ G ⊓ H₀ ∈ E₁)
    (hE₂ : ∀ G : SimpleGraph (Fin n), G ∈ E₂ ↔ G \ H₀ ∈ E₂) :
    (G(Fin n, q)).real (E₁ ∩ E₂) = (G(Fin n, q)).real E₁ * (G(Fin n, q)).real E₂ := by
  classical
  let φ (p : SimpleGraph (Fin n) × SimpleGraph (Fin n)) :=
    ((p.1 ⊓ H₀) ⊔ (p.2 \ H₀), (p.1 \ H₀) ⊔ (p.2 ⊓ H₀))
  have hpart (G : SimpleGraph (Fin n)) : G.edgeSet.ncard =
      (G ⊓ H₀).edgeSet.ncard + (G \ H₀).edgeSet.ncard := by
    have hd : Disjoint (G ⊓ H₀).edgeSet (G \ H₀).edgeSet := Set.disjoint_left.mpr fun e h1 h2 ↦ by
      induction e using Sym2.ind with | _ u v; rw [mem_edgeSet] at h1 h2; exact h2.2 h1.2
    have hu : (G ⊓ H₀) ⊔ (G \ H₀) = G := by
      ext u v; simp only [sup_adj, inf_adj, sdiff_adj]
      exact ⟨fun h ↦ h.elim And.left And.left, fun hg ↦ (em (H₀.Adj u v)).imp (⟨hg, ·⟩) (⟨hg, ·⟩)⟩
    rw [← Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _), ← edgeSet_sup, hu]
  have hφ_inf (p : SimpleGraph (Fin n) × SimpleGraph (Fin n)) : (φ p).1 ⊓ H₀ = p.1 ⊓ H₀ := by
    ext u v; simp [φ, inf_adj, sup_adj, sdiff_adj]; tauto
  have hφ_sdiff (p : SimpleGraph (Fin n) × SimpleGraph (Fin n)) : (φ p).1 \ H₀ = p.2 \ H₀ := by
    ext u v; simp [φ, inf_adj, sup_adj, sdiff_adj]; tauto
  have hφ_inv (p : SimpleGraph (Fin n) × SimpleGraph (Fin n)) : φ (φ p) = p :=
    Prod.ext (by ext u v; simp [φ, inf_adj, sup_adj, sdiff_adj]; by_cases H₀.Adj u v <;> tauto)
      (by ext u v; simp [φ, inf_adj, sup_adj, sdiff_adj]; by_cases H₀.Adj u v <;> tauto)
  have hsum (E : Set (SimpleGraph (Fin n))) : (G(Fin n, q)).real E =
      ∑ G : SimpleGraph (Fin n), (G(Fin n, q)).real {G} * E.indicator 1 G := by
    simpa [integral_indicator_one (Set.toFinite E).measurableSet] using
      integral_binomialRandom_eq_sum q (E.indicator (1 : SimpleGraph (Fin n) → ℝ))
  have h1 : ∑ G : SimpleGraph (Fin n), (G(Fin n, q)).real {G} = 1 := by
    simpa using (hsum Set.univ).symm.trans probReal_univ
  rw [← mul_one ((G(Fin n, q)).real (E₁ ∩ E₂)), ← h1, hsum (E₁ ∩ E₂), hsum E₁, hsum E₂,
    Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_product', ← Finset.sum_product']; symm
  refine Finset.sum_bij (fun p _ ↦ φ p) (fun _ _ ↦ Finset.mem_univ _)
    (fun p₁ _ p₂ _ h ↦ by simpa [hφ_inv] using congrArg φ h)
    (fun p _ ↦ ⟨φ p, Finset.mem_univ _, hφ_inv p⟩) fun p _ ↦ ?_
  have hle (G : SimpleGraph (Fin n)) : G.edgeSet.ncard ≤ n.choose 2 := by
    have hsub : G ≤ cliqueGraph Finset.univ := fun u v h ↦
      cliqueGraph_adj.mpr ⟨G.ne_of_adj h, Finset.mem_univ u, Finset.mem_univ v⟩
    simpa [ncard_edgeSet_cliqueGraph] using Set.ncard_le_ncard (edgeSet_mono hsub) (Set.toFinite _)
  have hnc : (φ p).1.edgeSet.ncard + (φ p).2.edgeSet.ncard =
      p.1.edgeSet.ncard + p.2.edgeSet.ncard := by
    have hA := hpart (φ p).1; have hB := hpart (φ p).2; have hC := hpart p.1; have hD := hpart p.2
    have h2i : (φ p).2 ⊓ H₀ = p.2 ⊓ H₀ := by ext u v; simp [φ, inf_adj, sup_adj, sdiff_adj]; tauto
    have h2s : (φ p).2 \ H₀ = p.1 \ H₀ := by ext u v; simp [φ, inf_adj, sup_adj, sdiff_adj]; tauto
    rw [hφ_inf, hφ_sdiff] at hA; rw [h2i, h2s] at hB; omega
  have hprob : (G(Fin n, q)).real {(φ p).1} * (G(Fin n, q)).real {(φ p).2} =
      (G(Fin n, q)).real {p.1} * (G(Fin n, q)).real {p.2} := by
    have := hle (φ p).1; have := hle (φ p).2; have := hle p.1; have := hle p.2
    have hc : (n.choose 2 - (φ p).1.edgeSet.ncard) + (n.choose 2 - (φ p).2.edgeSet.ncard) =
        (n.choose 2 - p.1.edgeSet.ncard) + (n.choose 2 - p.2.edgeSet.ncard) := by omega
    simp only [binomialRandom_real_singleton, Fintype.card_fin]
    calc _ = (q : ℝ) ^ ((φ p).1.edgeSet.ncard + (φ p).2.edgeSet.ncard) * (1 - (q : ℝ)) ^
          ((n.choose 2 - (φ p).1.edgeSet.ncard) + (n.choose 2 - (φ p).2.edgeSet.ncard)) := by
            rw [pow_add, pow_add]; ring
      _ = (q : ℝ) ^ (p.1.edgeSet.ncard + p.2.edgeSet.ncard) * (1 - (q : ℝ)) ^
          ((n.choose 2 - p.1.edgeSet.ncard) + (n.choose 2 - p.2.edgeSet.ncard)) := by rw [hnc, hc]
      _ = _ := by rw [pow_add, pow_add]; ring
  have hmem : (φ p).1 ∈ E₁ ∩ E₂ ↔ p.1 ∈ E₁ ∧ p.2 ∈ E₂ := by
    rw [Set.mem_inter_iff, hE₁ (φ p).1, hE₂ (φ p).1, hφ_inf, hφ_sdiff, ← hE₁ p.1, ← hE₂ p.2]
  have hind : E₁.indicator (1 : SimpleGraph (Fin n) → ℝ) p.1 * E₂.indicator 1 p.2 =
      (E₁ ∩ E₂).indicator 1 ((φ p).1) := by
    by_cases hp1 : p.1 ∈ E₁
    · by_cases hp2 : p.2 ∈ E₂
      · rw [Set.indicator_of_mem hp1, Set.indicator_of_mem hp2,
          Set.indicator_of_mem (hmem.mpr ⟨hp1, hp2⟩)]; simp
      · rw [Set.indicator_of_notMem hp2, Set.indicator_of_notMem (fun h ↦ hp2 (hmem.mp h).2)]; simp
    · rw [Set.indicator_of_notMem hp1, Set.indicator_of_notMem (fun h ↦ hp1 (hmem.mp h).1)]; simp
  linear_combination (E₁ ∩ E₂).indicator (1 : SimpleGraph (Fin n) → ℝ) ((φ p).1) * hprob.symm +
    (G(Fin n, q)).real {p.1} * (G(Fin n, q)).real {p.2} * hind
private lemma avoidingTriangles_inf_cliqueGraph_sdiff {n : ℕ} (G : SimpleGraph (Fin n))
    (T A : Finset (Fin n)) :
    avoidingTriangles (G ⊓ cliqueGraph (Finset.univ \ T)) T A = avoidingTriangles G T A := by
  ext t; simp only [mem_avoidingTriangles, isNClique_iff, isClique_iff, Set.Pairwise,
    Finset.mem_coe, inf_adj, cliqueGraph_adj, Finset.mem_sdiff, Finset.mem_univ, true_and]
  exact ⟨fun ⟨⟨hcl, ht3⟩, hA, hT⟩ ↦ ⟨⟨fun u hu v hv huv ↦ (hcl hu hv huv).1, ht3⟩, hA, hT⟩,
    fun ⟨⟨hcl, ht3⟩, hA, hT⟩ ↦ ⟨⟨fun u hu v hv huv ↦
      ⟨hcl hu hv huv, huv, Finset.disjoint_left.mp hT hu, Finset.disjoint_left.mp hT hv⟩, ht3⟩,
      hA, hT⟩⟩
private lemma extNeighbors_sdiff_cliqueGraph_sdiff {n : ℕ} (G : SimpleGraph (Fin n))
    (T : Finset (Fin n)) :
    extNeighbors (G \ cliqueGraph (Finset.univ \ T)) T = extNeighbors G T := by
  ext v; simp only [mem_extNeighbors, sdiff_adj, cliqueGraph_adj, Finset.mem_sdiff, Finset.mem_univ,
    true_and]
  exact ⟨fun ⟨hvT, u, huT, hadj, _⟩ ↦ ⟨hvT, u, huT, hadj⟩,
    fun ⟨hvT, u, huT, hadj⟩ ↦ ⟨hvT, u, huT, hadj, fun ⟨_, hu_not, _⟩ ↦ hu_not huT⟩⟩

/-- Upper bound on `\Lambda_2(T)` intersected with `\cR`: throughout `n⁻¹ log n ≪ q ≪ n^{-2/3}`,
for every `δ > 0`, eventually for every `T` with `#T ≤ 1 / q(n)`,
`ℙ({|\Lambda_2(T)| ≥ δ |N(T)| / 2} ∩ \cR) ≤ n^{-ω₀ #T}`. -/
theorem eventually_measureReal_disjointTriangleNeighbors_ge_le {q : ℕ → unitInterval}
    (hlo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ (q n : ℝ)))
    (hhi : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ))))
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, ∀ T : Finset (Fin n), (#T : ℝ) ≤ 1 / (q n : ℝ) →
      (G(Fin n, q n)).real {G : SimpleGraph (Fin n) |
        δ * (#(extNeighbors G T) : ℝ) / 2 ≤ (#(disjointTriangleNeighbors G T) : ℝ) ∧
          IsRegularGraph n (q n) (regularScale q n) G} ≤
      (n : ℝ) ^ (-regularScale q n * (#T : ℝ)) := by
  set ε : ℝ := δ / 6
  filter_upwards [eventually_measureReal_avoidingTriangles_ge_compl_le hlo hhi
    (by positivity : 0 < ε)] with n hZ T hTq
  classical
  let H₀ : SimpleGraph (Fin n) := cliqueGraph (Finset.univ \ T)
  let IT := ((Finset.univ \ T).powerset).filter fun A ↦
    (n : ℝ) * (q n : ℝ) * (#T : ℝ) / 2 ≤ (#A : ℝ) ∧
      (#A : ℝ) ≤ 3 * (n : ℝ) * (q n : ℝ) * (#T : ℝ) / 2
  let E₁ (A : Finset (Fin n)) : Set (SimpleGraph (Fin n)) :=
    {G | ε * (#A : ℝ) ≤ (#(avoidingTriangles G T A) : ℝ) ∧
      IsComplCodegreeBounded T (regularScale q n) G}
  let E₂ (A : Finset (Fin n)) : Set (SimpleGraph (Fin n)) := {G | extNeighbors G T = A}
  have hcov : {G : SimpleGraph (Fin n) |
      δ * (#(extNeighbors G T) : ℝ) / 2 ≤ (#(disjointTriangleNeighbors G T) : ℝ) ∧
        IsRegularGraph n (q n) (regularScale q n) G} ⊆ ⋃ A ∈ IT, E₁ A ∩ E₂ A := by
    intro G ⟨hL2, hG⟩; let A := extNeighbors G T
    have hA_sub : A ⊆ Finset.univ \ T := fun x hx ↦
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (mem_extNeighbors.mp hx).1⟩
    have hA_b := by rw [isRegularGraph_def] at hG; exact hG.2.2.2.1 T hTq
    have h3Z : (#(disjointTriangleNeighbors G T) : ℝ) ≤ 3 * (#(avoidingTriangles G T A) : ℝ) := by
      exact_mod_cast card_disjointTriangleNeighbors_le_three_mul G T
    exact Set.mem_iUnion₂.mpr ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA_sub, hA_b⟩,
      ⟨by dsimp [ε, A] at *; linarith, isComplCodegreeBounded_of_isRegularGraph hG T⟩, rfl⟩
  have hterm : ∀ A ∈ IT, (G(Fin n, q n)).real (E₁ A ∩ E₂ A) ≤
      (n : ℝ) ^ (-regularScale q n * (#T : ℝ)) * (G(Fin n, q n)).real (E₂ A) := fun A hA ↦ by
    obtain ⟨_, hA_lo, hA_hi⟩ := Finset.mem_filter.mp hA
    have hE1_idem : ∀ G : SimpleGraph (Fin n), G ∈ E₁ A ↔ G ⊓ H₀ ∈ E₁ A := fun G ↦ by
      change (_ ∧ IsComplCodegreeBounded T _ G) ↔ (_ ∧ IsComplCodegreeBounded T _ (G ⊓ H₀))
      rw [avoidingTriangles_inf_cliqueGraph_sdiff]; exact and_congr_right' (by
        unfold IsComplCodegreeBounded
        rw [show G ⊓ H₀ ⊓ cliqueGraph (Finset.univ \ T) = G ⊓ cliqueGraph (Finset.univ \ T) by
          dsimp [H₀]; rw [inf_assoc, inf_idem]])
    have hE2_idem : ∀ G : SimpleGraph (Fin n), G ∈ E₂ A ↔ G \ H₀ ∈ E₂ A := fun G ↦ by
      dsimp [E₂, H₀]; rw [extNeighbors_sdiff_cliqueGraph_sdiff]
    rw [measureReal_inter_eq_mul_of_inf_sdiff (q n) H₀ hE1_idem hE2_idem]
    exact mul_le_mul_of_nonneg_right (hZ T A hA_lo hA_hi) measureReal_nonneg
  have hsum_E2 : ∑ A ∈ IT, (G(Fin n, q n)).real (E₂ A) ≤ 1 := by
    have hdisj : Set.PairwiseDisjoint (↑IT : Set (Finset (Fin n))) E₂ :=
      fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
    rw [← measureReal_biUnion_finset hdisj (fun _ _ ↦ (Set.toFinite _).measurableSet)]
    exact measureReal_le_one
  calc _ ≤ ∑ A ∈ IT, (G(Fin n, q n)).real (E₁ A ∩ E₂ A) :=
        (measureReal_mono hcov (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
    _ ≤ (n : ℝ) ^ (-regularScale q n * (#T : ℝ)) * ∑ A ∈ IT, (G(Fin n, q n)).real (E₂ A) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
    _ ≤ _ := (mul_le_mul_of_nonneg_left hsum_E2 (by positivity)).trans_eq (mul_one _)

/-- **Superpolynomial failure decay for bad neighborhood sets**: throughout
`n⁻¹ log n ≪ q ≪ n^{-2/3}`, for every `δ > 0`,
`ℙ(∃ T ⊆ Fin n, 2 * #T ≤ n ∧ IsBadNeighborSet δ G T) = n^{-ω(1)}`. -/
theorem isSuperpolyDecay_exists_isBadNeighborSet {q : ℕ → unitInterval}
    (hlo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ (q n : ℝ)))
    (hhi : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ))))
    {δ : ℝ} (hδ : 0 < δ) : IsSuperpolyDecay (fun n : ℕ ↦ (G(Fin n, q n)).real
      {G : SimpleGraph (Fin n) | ∃ T : Finset (Fin n), 2 * #T ≤ n ∧ IsBadNeighborSet δ G T}) := by
  have hsmall : IsSuperpolyDecay (fun n : ℕ ↦ (G(Fin n, q n)).real {G : SimpleGraph (Fin n) |
      ∃ T : Finset (Fin n), (#T : ℝ) ≤ 1 / (q n : ℝ) ∧
        IsBadNeighborSet δ G T ∧ IsRegularGraph n (q n) (regularScale q n) G}) := by
    rw [isSuperpolyDecay_def]; intro c hc; obtain ⟨hscale_top, _, _, _⟩ := regularScale_spec hlo hhi
    filter_upwards [tendsto_atTop.mp hscale_top (c + 2),
      eventually_card_interTriangleNeighbors_le hlo hhi hδ,
      eventually_measureReal_disjointTriangleNeighbors_ge_le hlo hhi hδ,
      eventually_ge_atTop 2] with n hω hcL1 hcL2 hn
    classical
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    rw [abs_of_nonneg measureReal_nonneg]
    let BadT (T : Finset (Fin n)) : Set (SimpleGraph (Fin n)) :=
      {G | (#T : ℝ) ≤ 1 / (q n : ℝ) ∧ IsBadNeighborSet δ G T ∧
        IsRegularGraph n (q n) (regularScale q n) G}
    have hunion : {G : SimpleGraph (Fin n) | ∃ T : Finset (Fin n), G ∈ BadT T} ⊆
        ⋃ ℓ ∈ Finset.Icc 1 n, ⋃ T ∈ (Finset.univ : Finset (Fin n)).powersetCard ℓ, BadT T := by
      intro G ⟨T, hTq, hbad, hreg⟩
      have hT1 : 1 ≤ #T := by
        by_contra h0; have hTe : T = ∅ := Finset.card_eq_zero.mp (by omega)
        exact not_isBadNeighborSet_empty δ G (hTe ▸ hbad)
      exact Set.mem_iUnion₂.mpr ⟨#T, Finset.mem_Icc.mpr ⟨hT1,
        (Finset.card_le_univ T).trans (by simp)⟩, Set.mem_iUnion₂.mpr
        ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, rfl⟩, hTq, hbad, hreg⟩⟩
    have hBad_prob (T : Finset (Fin n)) :
        (G(Fin n, q n)).real (BadT T) ≤ (n : ℝ) ^ (-(c + 2) * (#T : ℝ)) := by
      by_cases hTq : (#T : ℝ) ≤ 1 / (q n : ℝ)
      · have hsub : BadT T ⊆ {G |
            δ * (#(extNeighbors G T) : ℝ) / 2 ≤ (#(disjointTriangleNeighbors G T) : ℝ) ∧
              IsRegularGraph n (q n) (regularScale q n) G} := fun G ⟨_, hbad, hreg⟩ ↦ by
          rw [isBadNeighborSet_def] at hbad
          have hsum : (#(extNeighbors G T ∩ maxTriangleMatchingVerts G) : ℝ) ≤
              (#(interTriangleNeighbors G T) : ℝ) + (#(disjointTriangleNeighbors G T) : ℝ) := by
            exact_mod_cast card_extNeighbors_inter_maxTriangleMatchingVerts_le G T
          exact ⟨by linarith [hcL1 G T hreg hTq], hreg⟩
        exact ((measureReal_mono hsub (measure_ne_top _ _)).trans (hcL2 T hTq)).trans
          (Real.rpow_le_rpow_of_exponent_le hn1
            (by linarith [mul_le_mul_of_nonneg_right hω (Nat.cast_nonneg #T)]))
      · have hemp : BadT T = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ hTq h.1
        rw [hemp, measureReal_empty]; positivity
    have hℓ_sum : ∀ ℓ ∈ Finset.Icc 1 n,
        ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard ℓ, (G(Fin n, q n)).real (BadT T) ≤
          (n : ℝ) ^ (-(c + 1)) := fun ℓ hℓ ↦ by
      have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hℓ).1
      have hnat : #((Finset.univ : Finset (Fin n)).powersetCard ℓ) ≤ n ^ ℓ := by
        simpa using (Nat.choose_le_descFactorial n ℓ).trans (Nat.descFactorial_le_pow n ℓ)
      have hcard_ℓ := (by exact_mod_cast hnat :
        (#((Finset.univ : Finset (Fin n)).powersetCard ℓ) : ℝ) ≤ (n : ℝ) ^ ℓ).trans_eq
        (Real.rpow_natCast (n : ℝ) ℓ).symm
      calc _ ≤ #((Finset.univ : Finset (Fin n)).powersetCard ℓ) *
              (n : ℝ) ^ (-(c + 2) * (ℓ : ℝ)) := by
            refine (Finset.sum_le_sum (g := fun _ ↦ (n : ℝ) ^ (-(c + 2) * (ℓ : ℝ))) fun T hT ↦ ?_
              ).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
            rw [← (Finset.mem_powersetCard.mp hT).2]; exact hBad_prob T
        _ ≤ (n : ℝ) ^ (ℓ : ℝ) * (n : ℝ) ^ (-(c + 2) * (ℓ : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_ℓ (by positivity)
        _ = (n : ℝ) ^ (-(c + 1) * (ℓ : ℝ)) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1
            (by linarith [le_mul_of_one_le_right (by positivity : 0 ≤ c + 1) hℓ1])
    calc _ ≤ ∑ ℓ ∈ Finset.Icc 1 n,
            ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard ℓ, (G(Fin n, q n)).real (BadT T) :=
          (measureReal_mono hunion (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _
            ).trans (Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le _ _))
      _ ≤ ∑ _ ∈ Finset.Icc 1 n, (n : ℝ) ^ (-(c + 1)) := Finset.sum_le_sum hℓ_sum
      _ ≤ (n : ℝ) * (n : ℝ) ^ (-(c + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
          exact mul_le_mul_of_nonneg_right (by simp) (by positivity)
      _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(c + 1)) := by rw [Real.rpow_one]
      _ = (n : ℝ) ^ (-c) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
  refine ((isSuperpolyDecay_not_isRegularGraph hlo hhi).add hsmall).of_eventually_abs_le ?_
  filter_upwards [eventually_not_isBadNeighborSet_of_inv_le_card hlo hhi hδ] with n hlarge
  rw [abs_of_nonneg measureReal_nonneg,
    abs_of_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg)]
  let B₁ : Set (SimpleGraph (Fin n)) := {G | ¬ IsRegularGraph n (q n) (regularScale q n) G}
  let B₂ : Set (SimpleGraph (Fin n)) := {G | ∃ T : Finset (Fin n), (#T : ℝ) ≤ 1 / (q n : ℝ) ∧
    IsBadNeighborSet δ G T ∧ IsRegularGraph n (q n) (regularScale q n) G}
  have hcov : {G : SimpleGraph (Fin n) |
      ∃ T : Finset (Fin n), 2 * #T ≤ n ∧ IsBadNeighborSet δ G T} ⊆ B₁ ∪ B₂ := by
    intro G ⟨T, hTn, hb⟩
    by_cases hreg : IsRegularGraph n (q n) (regularScale q n) G
    · exact Or.inr ⟨T, le_of_not_gt fun hgt ↦ hlarge G T hreg hTn hgt.le hb, hb, hreg⟩
    · exact Or.inl hreg
  exact (measureReal_mono hcov (measure_ne_top _ _)).trans (measureReal_union_le B₁ B₂)

/-- **With-high-probability absence of bad neighborhood sets**: throughout
`n⁻¹ log n ≪ q ≪ n^{-2/3}`, for every `δ > 0`, with high probability in `G(Fin n, q n)` every
`T ⊆ Fin n` with `2 * #T ≤ n` satisfies `¬ IsBadNeighborSet δ G T`. -/
theorem whpBinomialRandom_forall_not_isBadNeighborSet {q : ℕ → unitInterval}
    (hlo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ (q n : ℝ)))
    (hhi : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ))))
    {δ : ℝ} (hδ : 0 < δ) : WhpBinomialRandom q
      (fun n G ↦ ∀ T : Finset (Fin n), 2 * #T ≤ n → ¬ IsBadNeighborSet δ G T) := by
  rw [whpBinomialRandom_iff_tendsto_compl_zero]
  have heq : (fun n : ℕ ↦ (G(Fin n, q n)).real
      {G : SimpleGraph (Fin n) | ¬ ∀ T : Finset (Fin n), 2 * #T ≤ n → ¬ IsBadNeighborSet δ G T}) =
      fun n : ℕ ↦ (G(Fin n, q n)).real
        {G : SimpleGraph (Fin n) | ∃ T : Finset (Fin n), 2 * #T ≤ n ∧ IsBadNeighborSet δ G T} := by
    ext n; congr 1; ext G; push Not; rfl
  rw [heq]; exact (isSuperpolyDecay_exists_isBadNeighborSet hlo hhi hδ).tendsto_zero

/-- Concrete joint-regime witness: for every `δ > 0`, absence of bad neighborhood sets holds with
high probability along `witnessProb` (`q(n) = n^{-4/5}`). -/
theorem whpBinomialRandom_forall_not_isBadNeighborSet_witnessProb {δ : ℝ} (hδ : 0 < δ) :
    WhpBinomialRandom witnessProb
      (fun n G ↦ ∀ T : Finset (Fin n), 2 * #T ≤ n → ¬ IsBadNeighborSet δ G T) :=
  whpBinomialRandom_forall_not_isBadNeighborSet inv_mul_log_isLittleO_witnessProb
    witnessProb_isLittleO_rpow_neg_two_thirds hδ

end Papers.arxiv_2405_13914
