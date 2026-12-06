module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peter Ashwin, Julian Newman and Raphael Römer, "Contrasting chaotic and stochastic forcing: tipping
windows and attractor crises", arXiv:2405.11680 (v1), https://arxiv.org/abs/2405.11680. Original
paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.Convex.Combination
public import Papers.arxiv_2405_11680.UnforcedMap

/-!
# Parameter Space Partition and Topology (`arXiv:2405.11680v1`)

This module formalizes the partition of the $(\beta, \sigma)$-parameter half-plane
$\mathbb{R} \times [0, \infty)$ into the dynamically distinct regions $S^\pm$, $\mathrm{A}$,
$\mathrm{B}^\pm$, $\mathrm{C}^\pm$, and $\mathrm{D}$ together with the non-autonomous saddle-node
bifurcation segments $L^\pm$ from Section 3.1 of Ashwin, Newman, and Römer (`arXiv:2405.11680v1`).

## Main declarations

* `paramSpace`: the half-plane
  $\{(\beta, \sigma) \in \mathbb{R} \times \mathbb{R} \mid \sigma \ge 0\}$.
* `regionSMinus`, `regionSPlus`, `regionA`, `regionBMinus`, `regionBPlus`, `regionCMinus`,
  `regionCPlus`, `regionD`, `segLMinus`, `segLPlus`: the parameter regions and bifurcation edges.
* `paramReflect`: the reflection $(\beta, \sigma) \mapsto (-\beta, \sigma)$ in the $\sigma$-axis
  and its exchange/invariance identities across all regions.
* `regionA_eq_convexHull`: characterization of $\mathrm{A}$ as the convex hull of
  $(-\beta^*, 0)$, $(0, \beta^*)$, and $(\beta^*, 0)$.
* `partition_paramSpace`, `disjoint_regionA_regionBMinus`, `disjoint_regionA_regionBPlus`,
  `disjoint_regionA_regionCMinus`, `disjoint_regionA_regionCPlus`, `disjoint_regionA_regionD`,
  `disjoint_regionBMinus_regionCMinus`, `disjoint_regionBMinus_regionCPlus`,
  `disjoint_regionBMinus_regionD`, `disjoint_regionBMinus_regionBPlus`,
  `disjoint_regionCMinus_regionD`, `disjoint_regionCMinus_regionCPlus`,
  `disjoint_regionCMinus_regionBPlus`, `disjoint_regionD_regionCPlus`,
  `disjoint_regionD_regionBPlus`, `disjoint_regionCPlus_regionBPlus`: pairwise disjointness and
  full partition of $\mathbb{R} \times [0, \infty)$.
* `isClosed_regionSMinus`, `isClosed_regionSPlus`, `isClosed_regionA`,
  `isOpen_subtype_regionBMinus`, `isOpen_subtype_regionBPlus`, `isOpen_subtype_regionD`,
  `frontier_subtype_regionA_eq`: relative openness, closedness, and boundary identities in
  $\mathbb{R} \times [0, \infty)$.
-/

public section

open Set Topology

namespace Papers.arxiv_2405_11680

/-! ### Parameter half-plane and region definitions -/

/-- The parameter space $\mathbb{R} \times [0, \infty)$. -/
@[expose] def paramSpace : Set (ℝ × ℝ) := {p | 0 ≤ p.2}

/-- Definitional unfolding of `paramSpace`. -/
lemma paramSpace_def : paramSpace = {p : ℝ × ℝ | 0 ≤ p.2} := by rfl

@[simp, grind =]
lemma mem_paramSpace_iff {p : ℝ × ℝ} : p ∈ paramSpace ↔ 0 ≤ p.2 := Iff.rfl

/-- Parameter region $S^- = \{(\beta, \sigma) \in \mathbb{R} \times [0, \infty) :
\beta + \sigma \le \beta^*\}$. -/
@[expose] noncomputable def regionSMinus (α : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ paramSpace | p.1 + p.2 ≤ critParam α}

lemma regionSMinus_def (α : ℝ) :
    regionSMinus α = {p ∈ paramSpace | p.1 + p.2 ≤ critParam α} := by rfl

@[simp, grind =]
lemma mem_regionSMinus_iff {α : ℝ} {p : ℝ × ℝ} :
    p ∈ regionSMinus α ↔ 0 ≤ p.2 ∧ p.1 + p.2 ≤ critParam α := Iff.rfl

/-- Parameter region $S^+ = \{(\beta, \sigma) \in \mathbb{R} \times [0, \infty) :
\beta - \sigma \ge -\beta^*\}$. -/
@[expose] noncomputable def regionSPlus (α : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ paramSpace | -critParam α ≤ p.1 - p.2}

lemma regionSPlus_def (α : ℝ) :
    regionSPlus α = {p ∈ paramSpace | -critParam α ≤ p.1 - p.2} := by rfl

@[simp, grind =]
lemma mem_regionSPlus_iff {α : ℝ} {p : ℝ × ℝ} :
    p ∈ regionSPlus α ↔ 0 ≤ p.2 ∧ -critParam α ≤ p.1 - p.2 := Iff.rfl

/-- Bistability triangle $\mathrm{A} = S^+ \cap S^-$. -/
@[expose] noncomputable def regionA (α : ℝ) : Set (ℝ × ℝ) :=
  regionSPlus α ∩ regionSMinus α

lemma regionA_def (α : ℝ) : regionA α = regionSPlus α ∩ regionSMinus α := by rfl

@[simp, grind =]
lemma mem_regionA_iff {α : ℝ} {p : ℝ × ℝ} :
    p ∈ regionA α ↔ 0 ≤ p.2 ∧ -critParam α ≤ p.1 - p.2 ∧ p.1 + p.2 ≤ critParam α :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.1, h1.2, h2.2⟩, fun ⟨h0, h1, h2⟩ ↦ ⟨⟨h0, h1⟩, ⟨h0, h2⟩⟩⟩

/-- Global lower-branch attractor region $\mathrm{B}^- = \{(\beta, \sigma) \in \mathbb{R} \times
[0, \infty) : \beta + \sigma < -\beta^*\}$. -/
@[expose] noncomputable def regionBMinus (α : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ paramSpace | p.1 + p.2 < -critParam α}

lemma regionBMinus_def (α : ℝ) :
    regionBMinus α = {p ∈ paramSpace | p.1 + p.2 < -critParam α} := by rfl

@[simp, grind =]
lemma mem_regionBMinus_iff {α : ℝ} {p : ℝ × ℝ} :
    p ∈ regionBMinus α ↔ 0 ≤ p.2 ∧ p.1 + p.2 < -critParam α := Iff.rfl

/-- Global upper-branch attractor region $\mathrm{B}^+ = \{(\beta, \sigma) \in \mathbb{R} \times
[0, \infty) : \beta - \sigma > \beta^*\}$. -/
@[expose] noncomputable def regionBPlus (α : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ paramSpace | critParam α < p.1 - p.2}

lemma regionBPlus_def (α : ℝ) :
    regionBPlus α = {p ∈ paramSpace | critParam α < p.1 - p.2} := by rfl

@[simp, grind =]
lemma mem_regionBPlus_iff {α : ℝ} {p : ℝ × ℝ} :
    p ∈ regionBPlus α ↔ 0 ≤ p.2 ∧ critParam α < p.1 - p.2 := Iff.rfl

/-- Non-uniform lower-branch attractor region
$\mathrm{C}^- = S^- \setminus (S^+ \cup \mathrm{B}^-)$. -/
@[expose] noncomputable def regionCMinus (α : ℝ) : Set (ℝ × ℝ) :=
  regionSMinus α \ (regionSPlus α ∪ regionBMinus α)

lemma regionCMinus_def (α : ℝ) :
    regionCMinus α = regionSMinus α \ (regionSPlus α ∪ regionBMinus α) := by rfl

@[simp, grind =]
lemma mem_regionCMinus_iff {α : ℝ} {p : ℝ × ℝ} :
    p ∈ regionCMinus α ↔
      0 ≤ p.2 ∧ p.1 - p.2 < -critParam α ∧ -critParam α ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ critParam α := by
  simp only [regionCMinus, mem_sdiff, mem_regionSMinus_iff, mem_union, mem_regionSPlus_iff,
    mem_regionBMinus_iff, not_or]
  constructor
  · rintro ⟨⟨h0, hle⟩, hnotS, hnotB⟩
    refine ⟨h0, lt_of_not_ge fun hge ↦ hnotS ⟨h0, hge⟩,
      le_of_not_gt fun hlt ↦ hnotB ⟨h0, hlt⟩, hle⟩
  · rintro ⟨h0, hlt, hge, hle⟩
    exact ⟨⟨h0, hle⟩, fun h ↦ hlt.not_ge h.2, fun h ↦ hge.not_gt h.2⟩

/-- Non-uniform upper-branch attractor region
$\mathrm{C}^+ = S^+ \setminus (S^- \cup \mathrm{B}^+)$. -/
@[expose] noncomputable def regionCPlus (α : ℝ) : Set (ℝ × ℝ) :=
  regionSPlus α \ (regionSMinus α ∪ regionBPlus α)

lemma regionCPlus_def (α : ℝ) :
    regionCPlus α = regionSPlus α \ (regionSMinus α ∪ regionBPlus α) := by rfl

@[simp, grind =]
lemma mem_regionCPlus_iff {α : ℝ} {p : ℝ × ℝ} :
    p ∈ regionCPlus α ↔
      0 ≤ p.2 ∧ -critParam α ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ critParam α ∧ critParam α < p.1 + p.2 := by
  simp only [regionCPlus, mem_sdiff, mem_regionSPlus_iff, mem_union, mem_regionSMinus_iff,
    mem_regionBPlus_iff, not_or]
  constructor
  · rintro ⟨⟨h0, hge⟩, hnotS, hnotB⟩
    refine ⟨h0, hge, le_of_not_gt fun hlt ↦ hnotB ⟨h0, hlt⟩,
      lt_of_not_ge fun hle ↦ hnotS ⟨h0, hle⟩⟩
  · rintro ⟨h0, hge, hle, hlt⟩
    exact ⟨⟨h0, hge⟩, fun h ↦ hlt.not_ge h.2, fun h ↦ hle.not_gt h.2⟩

/-- Fused-attractor region
$\mathrm{D} = (\mathbb{R} \times [0, \infty)) \setminus (S^+ \cup S^-)$. -/
@[expose] noncomputable def regionD (α : ℝ) : Set (ℝ × ℝ) :=
  paramSpace \ (regionSPlus α ∪ regionSMinus α)

lemma regionD_def (α : ℝ) :
    regionD α = paramSpace \ (regionSPlus α ∪ regionSMinus α) := by rfl

@[simp, grind =]
lemma mem_regionD_iff {α : ℝ} {p : ℝ × ℝ} :
    p ∈ regionD α ↔ 0 ≤ p.2 ∧ p.1 - p.2 < -critParam α ∧ critParam α < p.1 + p.2 := by
  simp only [regionD, mem_sdiff, mem_paramSpace_iff, mem_union, mem_regionSPlus_iff,
    mem_regionSMinus_iff, not_or]
  constructor
  · rintro ⟨h0, hnotP, hnotM⟩
    exact ⟨h0, lt_of_not_ge fun h ↦ hnotP ⟨h0, h⟩, lt_of_not_ge fun h ↦ hnotM ⟨h0, h⟩⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨h0, fun h ↦ h1.not_ge h.2, fun h ↦ h2.not_ge h.2⟩

/-- Closed saddle-node bifurcation line segment $L^- = \{(\beta, \beta^* + \beta) :
\beta \in [-\beta^*, 0]\}$ forming the shared boundary between $\mathrm{A}$ and $\mathrm{C}^-$. -/
@[expose] noncomputable def segLMinus (α : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ β ∈ Set.Icc (-critParam α) 0, p = (β, critParam α + β)}

lemma segLMinus_def (α : ℝ) :
    segLMinus α = {p : ℝ × ℝ | ∃ β ∈ Set.Icc (-critParam α) 0, p = (β, critParam α + β)} := by rfl

@[simp, grind =]
lemma mem_segLMinus_iff {α : ℝ} {p : ℝ × ℝ} :
    p ∈ segLMinus α ↔ 0 ≤ p.2 ∧ p.1 - p.2 = -critParam α ∧ p.1 + p.2 ≤ critParam α := by
  constructor
  · rintro ⟨β, ⟨h1, h2⟩, rfl⟩
    refine ⟨by linarith, by ring, by linarith⟩
  · rintro ⟨h0, heq, hle⟩
    refine ⟨p.1, ⟨by linarith, by linarith⟩, Prod.ext rfl (by linarith)⟩

/-- Closed saddle-node bifurcation line segment $L^+ = \{(\beta, \beta^* - \beta) :
\beta \in [0, \beta^*]\}$ forming the shared boundary between $\mathrm{A}$ and $\mathrm{C}^+$. -/
@[expose] noncomputable def segLPlus (α : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ β ∈ Set.Icc 0 (critParam α), p = (β, critParam α - β)}

lemma segLPlus_def (α : ℝ) :
    segLPlus α = {p : ℝ × ℝ | ∃ β ∈ Set.Icc 0 (critParam α), p = (β, critParam α - β)} := by rfl

@[simp, grind =]
lemma mem_segLPlus_iff {α : ℝ} {p : ℝ × ℝ} :
    p ∈ segLPlus α ↔ 0 ≤ p.2 ∧ p.1 + p.2 = critParam α ∧ -critParam α ≤ p.1 - p.2 := by
  constructor
  · rintro ⟨β, ⟨h1, h2⟩, rfl⟩
    refine ⟨by linarith, by ring, by linarith⟩
  · rintro ⟨h0, heq, hge⟩
    refine ⟨p.1, ⟨by linarith, by linarith⟩, Prod.ext rfl (by linarith)⟩

/-! ### Reflection symmetries in the $\sigma$-axis -/

/-- Reflection $(\beta, \sigma) \mapsto (-\beta, \sigma)$ across the $\sigma$-axis. -/
@[expose]
def paramReflect (p : ℝ × ℝ) : ℝ × ℝ := (-p.1, p.2)

/-- Definitional unfolding of `paramReflect`. -/
lemma paramReflect_def (p : ℝ × ℝ) : paramReflect p = (-p.1, p.2) := by rfl

lemma paramReflect_involutive : Function.Involutive paramReflect := fun p ↦ by
  ext <;> simp [paramReflect]

@[simp]
lemma paramReflect_paramReflect (p : ℝ × ℝ) : paramReflect (paramReflect p) = p :=
  paramReflect_involutive p

lemma paramReflect_mem_regionSPlus_iff {α : ℝ} {p : ℝ × ℝ} :
    paramReflect p ∈ regionSPlus α ↔ p ∈ regionSMinus α := by
  simp only [mem_regionSPlus_iff, mem_regionSMinus_iff, paramReflect]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

lemma paramReflect_mem_regionSMinus_iff {α : ℝ} {p : ℝ × ℝ} :
    paramReflect p ∈ regionSMinus α ↔ p ∈ regionSPlus α := by
  simpa using (paramReflect_mem_regionSPlus_iff (α := α) (p := paramReflect p)).symm

lemma paramReflect_mem_regionBPlus_iff {α : ℝ} {p : ℝ × ℝ} :
    paramReflect p ∈ regionBPlus α ↔ p ∈ regionBMinus α := by
  simp only [mem_regionBPlus_iff, mem_regionBMinus_iff, paramReflect]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

lemma paramReflect_mem_regionBMinus_iff {α : ℝ} {p : ℝ × ℝ} :
    paramReflect p ∈ regionBMinus α ↔ p ∈ regionBPlus α := by
  simpa using (paramReflect_mem_regionBPlus_iff (α := α) (p := paramReflect p)).symm

lemma paramReflect_mem_regionCPlus_iff {α : ℝ} {p : ℝ × ℝ} :
    paramReflect p ∈ regionCPlus α ↔ p ∈ regionCMinus α := by
  simp only [regionCPlus, regionCMinus, mem_sdiff, mem_union, paramReflect_mem_regionSPlus_iff,
    paramReflect_mem_regionSMinus_iff, paramReflect_mem_regionBPlus_iff]

lemma paramReflect_mem_regionCMinus_iff {α : ℝ} {p : ℝ × ℝ} :
    paramReflect p ∈ regionCMinus α ↔ p ∈ regionCPlus α := by
  simpa using (paramReflect_mem_regionCPlus_iff (α := α) (p := paramReflect p)).symm

lemma paramReflect_mem_regionA_iff {α : ℝ} {p : ℝ × ℝ} :
    paramReflect p ∈ regionA α ↔ p ∈ regionA α := by
  simp only [regionA, mem_inter_iff, paramReflect_mem_regionSPlus_iff,
    paramReflect_mem_regionSMinus_iff, and_comm]

lemma paramReflect_mem_regionD_iff {α : ℝ} {p : ℝ × ℝ} :
    paramReflect p ∈ regionD α ↔ p ∈ regionD α := by
  simp only [mem_regionD_iff, paramReflect]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩

lemma paramReflect_mem_segLPlus_iff {α : ℝ} {p : ℝ × ℝ} :
    paramReflect p ∈ segLPlus α ↔ p ∈ segLMinus α := by
  simp only [mem_segLPlus_iff, mem_segLMinus_iff, paramReflect]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩

lemma paramReflect_mem_segLMinus_iff {α : ℝ} {p : ℝ × ℝ} :
    paramReflect p ∈ segLMinus α ↔ p ∈ segLPlus α := by
  simpa using (paramReflect_mem_segLPlus_iff (α := α) (p := paramReflect p)).symm

/-! ### Partition, convex-hull triangle, and relative topology in $\mathbb{R} \times [0, \infty)$
-/

/-- The bistability triangle $\mathrm{A}$ coincides with the convex hull of the three vertices
$(-\beta^*, 0)$, $(0, \beta^*)$, and $(\beta^*, 0)$. -/
theorem regionA_eq_convexHull {α : ℝ} (hα : 1 < α) :
    regionA α =
      convexHull ℝ ({(-critParam α, 0), (0, critParam α), (critParam α, 0)} : Set (ℝ × ℝ)) := by
  set b : ℝ := critParam α
  have hb : 0 < b := critParam_pos hα
  let T : Set (ℝ × ℝ) := {(-b, 0), (0, b), (b, 0)}
  have hconv_sub : convexHull ℝ T ⊆ regionA α := by
    refine convexHull_min ?_ ?_
    · rintro p (rfl | rfl | rfl) <;> simp only [mem_regionA_iff]
      · exact ⟨le_rfl, by ring_nf; rfl, by linarith⟩
      · exact ⟨hb.le, by linarith, by linarith⟩
      · exact ⟨le_rfl, by linarith, by ring_nf; rfl⟩
    · intro x hx y hy u v hu hv huv
      rw [mem_regionA_iff] at hx hy ⊢
      refine ⟨add_nonneg (mul_nonneg hu hx.1) (mul_nonneg hv hy.1), ?_, ?_⟩
      · calc -b = -(u + v) * b := by rw [huv]; ring
          _ = u * (-b) + v * (-b) := by ring
          _ ≤ u * (x.1 - x.2) + v * (y.1 - y.2) :=
              add_le_add (mul_le_mul_of_nonneg_left hx.2.1 hu)
                (mul_le_mul_of_nonneg_left hy.2.1 hv)
          _ = (u • x + v • y).1 - (u • x + v • y).2 := by simp; ring
      · calc (u • x + v • y).1 + (u • x + v • y).2
            = u * (x.1 + x.2) + v * (y.1 + y.2) := by simp; ring
          _ ≤ u * b + v * b :=
              add_le_add (mul_le_mul_of_nonneg_left hx.2.2 hu)
                (mul_le_mul_of_nonneg_left hy.2.2 hv)
          _ = (u + v) * b := by ring
          _ = b := by rw [huv, one_mul]
  refine Subset.antisymm (fun p hp ↦ ?_) hconv_sub
  rw [mem_regionA_iff] at hp
  rcases hp with ⟨hp0, hp1, hp2⟩
  let t1 : ℝ := (b - p.1 - p.2) / (2 * b)
  let t2 : ℝ := p.2 / b
  let t3 : ℝ := (b + p.1 - p.2) / (2 * b)
  have ht1 : 0 ≤ t1 := div_nonneg (by linarith) (by positivity)
  have ht2 : 0 ≤ t2 := div_nonneg hp0 hb.le
  have ht3 : 0 ≤ t3 := div_nonneg (by linarith) (by positivity)
  have hsum : t1 + t2 + t3 = 1 := by
    simp only [t1, t2, t3]
    field_simp [hb.ne']
    ring
  have hp_eq : t1 • (-b, (0 : ℝ)) + t2 • ((0 : ℝ), b) + t3 • (b, (0 : ℝ)) = p := by
    ext <;> simp only [t1, t2, t3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, mul_zero, add_zero, zero_add] <;> field_simp [hb.ne']; ring
  rw [← hp_eq]
  have hconv : Convex ℝ (convexHull ℝ T) := convex_convexHull ℝ T
  have hv1 : (-b, (0 : ℝ)) ∈ convexHull ℝ T := subset_convexHull ℝ T (Or.inl rfl)
  have hv2 : ((0 : ℝ), b) ∈ convexHull ℝ T := subset_convexHull ℝ T (Or.inr (Or.inl rfl))
  have hv3 : (b, (0 : ℝ)) ∈ convexHull ℝ T := subset_convexHull ℝ T (Or.inr (Or.inr rfl))
  by_cases h12 : t1 + t2 = 0
  · have ht10 : t1 = 0 := by linarith
    have ht20 : t2 = 0 := by linarith
    have ht31 : t3 = 1 := by linarith
    simpa [ht10, ht20, ht31] using hv3
  · have hu : 0 < t1 + t2 := lt_of_le_of_ne (by linarith) (Ne.symm h12)
    have hv12 : (t1 / (t1 + t2)) • (-b, (0 : ℝ)) + (t2 / (t1 + t2)) • ((0 : ℝ), b) ∈
        convexHull ℝ T :=
      hconv hv1 hv2 (div_nonneg ht1 hu.le) (div_nonneg ht2 hu.le) (by field_simp [hu.ne'])
    have heq : (t1 + t2) • ((t1 / (t1 + t2)) • (-b, (0 : ℝ)) +
        (t2 / (t1 + t2)) • ((0 : ℝ), b)) + t3 • (b, (0 : ℝ)) =
        t1 • (-b, (0 : ℝ)) + t2 • ((0 : ℝ), b) + t3 • (b, (0 : ℝ)) := by
      simp only [smul_add, smul_smul]
      have ha : (t1 + t2) * (t1 / (t1 + t2)) = t1 := by field_simp [hu.ne']
      have hb' : (t1 + t2) * (t2 / (t1 + t2)) = t2 := by field_simp [hu.ne']
      rw [ha, hb']
    rw [← heq]
    exact hconv hv12 hv3 hu.le ht3 (by linarith)

/-- The six regions $\mathrm{A}$, $\mathrm{B}^-$, $\mathrm{C}^-$, $\mathrm{D}$, $\mathrm{C}^+$,
and $\mathrm{B}^+$ partition the entire parameter space $\mathbb{R} \times [0, \infty)$. -/
theorem partition_paramSpace (α : ℝ) :
    regionA α ∪ regionBMinus α ∪ regionCMinus α ∪ regionD α ∪ regionCPlus α ∪ regionBPlus α =
      paramSpace := by
  ext p
  simp only [mem_union, mem_regionA_iff, mem_regionBMinus_iff, mem_regionCMinus_iff,
    mem_regionD_iff, mem_regionCPlus_iff, mem_regionBPlus_iff, mem_paramSpace_iff]
  constructor
  · rintro (((((h | h) | h) | h) | h) | h) <;> exact h.1
  · intro h0
    rcases le_or_gt (-critParam α) (p.1 - p.2) with hP | hP <;>
      rcases le_or_gt (p.1 + p.2) (critParam α) with hM | hM
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨h0, hP, hM⟩))))
    · rcases le_or_gt (p.1 - p.2) (critParam α) with hB | hB
      · exact Or.inl (Or.inr ⟨h0, hP, hB, hM⟩)
      · exact Or.inr ⟨h0, hB⟩
    · rcases le_or_gt (-critParam α) (p.1 + p.2) with hB | hB
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨h0, hP, hB, hM⟩)))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨h0, hB⟩))))
    · exact Or.inl (Or.inl (Or.inr ⟨h0, hP, hM⟩))

lemma disjoint_regionA_regionBMinus (α : ℝ) :
    Disjoint (regionA α) (regionBMinus α) := by
  rw [Set.disjoint_left]
  intro p hA hB
  rw [mem_regionA_iff] at hA
  rw [mem_regionBMinus_iff] at hB
  linarith

lemma disjoint_regionA_regionBPlus (α : ℝ) :
    Disjoint (regionA α) (regionBPlus α) := by
  rw [Set.disjoint_left]
  intro p hA hB
  rw [mem_regionA_iff] at hA
  rw [mem_regionBPlus_iff] at hB
  linarith

lemma disjoint_regionA_regionCMinus (α : ℝ) :
    Disjoint (regionA α) (regionCMinus α) := by
  rw [Set.disjoint_left]
  intro p hA hC
  exact (mem_regionCMinus_iff.mp hC).2.1.not_ge (mem_regionA_iff.mp hA).2.1

lemma disjoint_regionA_regionCPlus (α : ℝ) :
    Disjoint (regionA α) (regionCPlus α) := by
  rw [Set.disjoint_left]
  intro p hA hC
  exact (mem_regionCPlus_iff.mp hC).2.2.2.not_ge (mem_regionA_iff.mp hA).2.2

lemma disjoint_regionA_regionD (α : ℝ) :
    Disjoint (regionA α) (regionD α) := by
  rw [Set.disjoint_left]
  intro p hA hD
  exact (mem_regionD_iff.mp hD).2.1.not_ge (mem_regionA_iff.mp hA).2.1

lemma disjoint_regionBMinus_regionCMinus (α : ℝ) :
    Disjoint (regionBMinus α) (regionCMinus α) := by
  rw [Set.disjoint_left]
  intro p hB hC
  exact (mem_regionBMinus_iff.mp hB).2.not_ge (mem_regionCMinus_iff.mp hC).2.2.1

lemma disjoint_regionBMinus_regionCPlus (α : ℝ) :
    Disjoint (regionBMinus α) (regionCPlus α) := by
  rw [Set.disjoint_left]
  intro p hB hC
  linarith [(mem_regionBMinus_iff.mp hB).1, (mem_regionBMinus_iff.mp hB).2,
    (mem_regionCPlus_iff.mp hC).2.1]

lemma disjoint_regionBMinus_regionD {α : ℝ} (hα : 1 < α) :
    Disjoint (regionBMinus α) (regionD α) := by
  rw [Set.disjoint_left]
  intro p hB hD
  linarith [(mem_regionBMinus_iff.mp hB).2, (mem_regionD_iff.mp hD).2.2, critParam_pos hα]

lemma disjoint_regionBMinus_regionBPlus {α : ℝ} (hα : 1 < α) :
    Disjoint (regionBMinus α) (regionBPlus α) := by
  rw [Set.disjoint_left]
  intro p hBM hBP
  linarith [(mem_regionBMinus_iff.mp hBM).1, (mem_regionBMinus_iff.mp hBM).2,
    (mem_regionBPlus_iff.mp hBP).2, critParam_pos hα]

lemma disjoint_regionCMinus_regionD (α : ℝ) :
    Disjoint (regionCMinus α) (regionD α) := by
  rw [Set.disjoint_left]
  intro p hC hD
  exact (mem_regionD_iff.mp hD).2.2.not_ge (mem_regionCMinus_iff.mp hC).2.2.2

lemma disjoint_regionCMinus_regionCPlus (α : ℝ) :
    Disjoint (regionCMinus α) (regionCPlus α) := by
  rw [Set.disjoint_left]
  intro p hCM hCP
  exact (mem_regionCMinus_iff.mp hCM).2.1.not_ge (mem_regionCPlus_iff.mp hCP).2.1

lemma disjoint_regionCMinus_regionBPlus {α : ℝ} (hα : 1 < α) :
    Disjoint (regionCMinus α) (regionBPlus α) := by
  rw [Set.disjoint_left]
  intro p hC hB
  linarith [(mem_regionCMinus_iff.mp hC).2.1, (mem_regionBPlus_iff.mp hB).2, critParam_pos hα]

lemma disjoint_regionD_regionCPlus (α : ℝ) :
    Disjoint (regionD α) (regionCPlus α) := by
  rw [Set.disjoint_left]
  intro p hD hC
  exact (mem_regionD_iff.mp hD).2.1.not_ge (mem_regionCPlus_iff.mp hC).2.1

lemma disjoint_regionD_regionBPlus {α : ℝ} (hα : 1 < α) :
    Disjoint (regionD α) (regionBPlus α) := by
  rw [Set.disjoint_left]
  intro p hD hB
  linarith [(mem_regionD_iff.mp hD).2.1, (mem_regionBPlus_iff.mp hB).2, critParam_pos hα]

lemma disjoint_regionCPlus_regionBPlus (α : ℝ) :
    Disjoint (regionCPlus α) (regionBPlus α) := by
  rw [Set.disjoint_left]
  intro p hC hB
  exact (mem_regionBPlus_iff.mp hB).2.not_ge (mem_regionCPlus_iff.mp hC).2.2.1

/-- `regionSMinus α` is closed in $\mathbb{R} \times \mathbb{R}$ (hence in `paramSpace`). -/
theorem isClosed_regionSMinus (α : ℝ) : IsClosed (regionSMinus α) := by
  have heq : regionSMinus α =
      ((fun p : ℝ × ℝ ↦ p.2) ⁻¹' Set.Ici 0) ∩
        ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' Set.Iic (critParam α)) := by
    ext p
    simp [regionSMinus]
  rw [heq]
  exact (isClosed_Ici.preimage continuous_snd).inter
    (isClosed_Iic.preimage (continuous_fst.add continuous_snd))

/-- `regionSPlus α` is closed in $\mathbb{R} \times \mathbb{R}$ (hence in `paramSpace`). -/
theorem isClosed_regionSPlus (α : ℝ) : IsClosed (regionSPlus α) := by
  have heq : regionSPlus α =
      ((fun p : ℝ × ℝ ↦ p.2) ⁻¹' Set.Ici 0) ∩
        ((fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' Set.Ici (-critParam α)) := by
    ext p
    simp [regionSPlus]
  rw [heq]
  exact (isClosed_Ici.preimage continuous_snd).inter
    (isClosed_Ici.preimage (continuous_fst.sub continuous_snd))

/-- `regionA α` is closed in $\mathbb{R} \times \mathbb{R}$ (hence in `paramSpace`). -/
theorem isClosed_regionA (α : ℝ) : IsClosed (regionA α) :=
  (isClosed_regionSPlus α).inter (isClosed_regionSMinus α)

/-- `regionBMinus α` is relatively open in `paramSpace`. -/
theorem isOpen_subtype_regionBMinus (α : ℝ) :
    IsOpen (Subtype.val ⁻¹' regionBMinus α : Set paramSpace) := by
  have heq : (Subtype.val ⁻¹' regionBMinus α : Set paramSpace) =
      (fun p : paramSpace ↦ p.1.1 + p.1.2) ⁻¹' Set.Iio (-critParam α) := by
    ext p
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨p.2, h⟩⟩
  rw [heq]
  exact isOpen_Iio.preimage ((continuous_fst.comp continuous_subtype_val).add
    (continuous_snd.comp continuous_subtype_val))

/-- `regionBPlus α` is relatively open in `paramSpace`. -/
theorem isOpen_subtype_regionBPlus (α : ℝ) :
    IsOpen (Subtype.val ⁻¹' regionBPlus α : Set paramSpace) := by
  have heq : (Subtype.val ⁻¹' regionBPlus α : Set paramSpace) =
      (fun p : paramSpace ↦ p.1.1 - p.1.2) ⁻¹' Set.Ioi (critParam α) := by
    ext p
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨p.2, h⟩⟩
  rw [heq]
  exact isOpen_Ioi.preimage ((continuous_fst.comp continuous_subtype_val).sub
    (continuous_snd.comp continuous_subtype_val))

/-- `regionD α` is relatively open in `paramSpace`. -/
theorem isOpen_subtype_regionD (α : ℝ) :
    IsOpen (Subtype.val ⁻¹' regionD α : Set paramSpace) := by
  have heq : (Subtype.val ⁻¹' regionD α : Set paramSpace) =
      ((Subtype.val ⁻¹' regionSPlus α) ∪ (Subtype.val ⁻¹' regionSMinus α))ᶜ := by
    ext p
    simp [regionD]
  rw [heq]
  exact ((isClosed_regionSPlus α).preimage continuous_subtype_val |>.union
    ((isClosed_regionSMinus α).preimage continuous_subtype_val)).isOpen_compl

/-- The relative interior of `A` in `paramSpace` is
`{p | -β^* < p.1 - p.2 ∧ p.1 + p.2 < β^*}`. -/
theorem interior_subtype_regionA_eq (α : ℝ) :
    interior (Subtype.val ⁻¹' regionA α : Set paramSpace) =
      {p : paramSpace | -critParam α < p.1.1 - p.1.2 ∧ p.1.1 + p.1.2 < critParam α} := by
  let U : Set paramSpace :=
    {p : paramSpace | -critParam α < p.1.1 - p.1.2 ∧ p.1.1 + p.1.2 < critParam α}
  have hU_open : IsOpen U := by
    have hU_eq : U = ((fun p : paramSpace ↦ p.1.1 - p.1.2) ⁻¹' Set.Ioi (-critParam α)) ∩
        ((fun p : paramSpace ↦ p.1.1 + p.1.2) ⁻¹' Set.Iio (critParam α)) := by rfl
    rw [hU_eq]
    exact (isOpen_Ioi.preimage ((continuous_fst.comp continuous_subtype_val).sub
      (continuous_snd.comp continuous_subtype_val))).inter
      (isOpen_Iio.preimage ((continuous_fst.comp continuous_subtype_val).add
        (continuous_snd.comp continuous_subtype_val)))
  refine Subset.antisymm (fun p hp ↦ ?_)
    (interior_maximal (fun p hp ↦ mem_regionA_iff.mpr ⟨p.2, hp.1.le, hp.2.le⟩) hU_open)
  obtain ⟨V, hVA, hV_open, hpV⟩ := mem_interior.mp hp
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV_open p hpV
  have hpA : p.1 ∈ regionA α := hVA hpV
  have h1 : -critParam α < p.1.1 - p.1.2 := by
    rcases lt_or_eq_of_le (mem_regionA_iff.mp hpA).2.1 with h | _
    · exact h
    · let q : paramSpace :=
        ⟨(p.1.1 - ε / 4, p.1.2 + ε / 4),
          mem_paramSpace_iff.mpr (by linarith [(mem_regionA_iff.mp hpA).1])⟩
      have hdist : dist q p < ε := by
        rw [Subtype.dist_eq, Prod.dist_eq]
        simp only [q, Real.dist_eq, sub_sub_cancel_left, abs_neg, add_sub_cancel_left,
          abs_of_pos (by positivity : 0 < ε / 4)]
        exact max_lt (by linarith) (by linarith)
      have hqA := (mem_regionA_iff.mp (hVA (hball hdist))).2.1
      simp only [q] at hqA
      linarith
  have h2 : p.1.1 + p.1.2 < critParam α := by
    rcases lt_or_eq_of_le (mem_regionA_iff.mp hpA).2.2 with h | _
    · exact h
    · let q : paramSpace :=
        ⟨(p.1.1 + ε / 4, p.1.2 + ε / 4),
          mem_paramSpace_iff.mpr (by linarith [(mem_regionA_iff.mp hpA).1])⟩
      have hdist : dist q p < ε := by
        rw [Subtype.dist_eq, Prod.dist_eq]
        simp only [q, Real.dist_eq, add_sub_cancel_left,
          abs_of_pos (by positivity : 0 < ε / 4)]
        exact max_lt (by linarith) (by linarith)
      have hqA := (mem_regionA_iff.mp (hVA (hball hdist))).2.2
      simp only [q] at hqA
      linarith
  exact ⟨h1, h2⟩

/-- The relative topological boundary of $\mathrm{A}$ in $\mathbb{R} \times [0, \infty)$ is
precisely $L^- \cup L^+$. -/
theorem frontier_subtype_regionA_eq (α : ℝ) :
    frontier (Subtype.val ⁻¹' regionA α : Set paramSpace) =
      Subtype.val ⁻¹' (segLMinus α ∪ segLPlus α) := by
  have hA_cl : IsClosed (Subtype.val ⁻¹' regionA α : Set paramSpace) :=
    (isClosed_regionA α).preimage continuous_subtype_val
  rw [hA_cl.frontier_eq, interior_subtype_regionA_eq α]
  ext p
  simp only [mem_sdiff, mem_preimage, mem_regionA_iff, mem_ofPred_eq, not_and, not_lt,
    mem_union, mem_segLMinus_iff, mem_segLPlus_iff]
  constructor
  · rintro ⟨⟨h0, hge, hle⟩, hnot⟩
    rcases eq_or_lt_of_le hge with h1 | h1
    · exact Or.inl ⟨h0, h1.symm, hle⟩
    · exact Or.inr ⟨h0, le_antisymm hle (hnot h1), hge⟩
  · rintro (⟨h0, h1, hle⟩ | ⟨h0, h2, hge⟩)
    · exact ⟨⟨h0, h1.symm.le, hle⟩, fun hlt ↦ absurd h1 hlt.ne'⟩
    · exact ⟨⟨h0, hge, h2.le⟩, fun _ ↦ h2.ge⟩

/-- The relative interior of `S^+` in `paramSpace` is `{p | -β^* < p.1 - p.2}`. -/
theorem interior_subtype_regionSPlus_eq (α : ℝ) :
    interior (Subtype.val ⁻¹' regionSPlus α : Set paramSpace) =
      {p : paramSpace | -critParam α < p.1.1 - p.1.2} := by
  let U : Set paramSpace := {p : paramSpace | -critParam α < p.1.1 - p.1.2}
  have hU_open : IsOpen U := isOpen_Ioi.preimage
    ((continuous_fst.comp continuous_subtype_val).sub
      (continuous_snd.comp continuous_subtype_val))
  refine Subset.antisymm (fun p hp ↦ ?_)
    (interior_maximal (fun p hp ↦ ⟨p.2, hp.le⟩) hU_open)
  obtain ⟨V, hVS, hV_open, hpV⟩ := mem_interior.mp hp
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV_open p hpV
  have hpS := mem_regionSPlus_iff.mp (hVS hpV)
  rcases lt_or_eq_of_le hpS.2 with h | _
  · exact h
  · let q : paramSpace := ⟨(p.1.1 - ε / 2, p.1.2), hpS.1⟩
    have hdist : dist q p < ε := by
      rw [Subtype.dist_eq, Prod.dist_eq]
      simp only [q, Real.dist_eq, sub_sub_cancel_left, abs_neg,
        abs_of_pos (by positivity : 0 < ε / 2), sub_self, abs_zero]
      exact max_lt (half_lt_self hε) hε
    have hqS := (mem_regionSPlus_iff.mp (hVS (hball hdist))).2
    simp only [q] at hqS
    linarith

/-- The relative interior of `S^-` in `paramSpace` is `{p | p.1 + p.2 < β^*}`. -/
theorem interior_subtype_regionSMinus_eq (α : ℝ) :
    interior (Subtype.val ⁻¹' regionSMinus α : Set paramSpace) =
      {p : paramSpace | p.1.1 + p.1.2 < critParam α} := by
  let U : Set paramSpace := {p : paramSpace | p.1.1 + p.1.2 < critParam α}
  have hU_open : IsOpen U := isOpen_Iio.preimage
    ((continuous_fst.comp continuous_subtype_val).add
      (continuous_snd.comp continuous_subtype_val))
  refine Subset.antisymm (fun p hp ↦ ?_)
    (interior_maximal (fun p hp ↦ ⟨p.2, hp.le⟩) hU_open)
  obtain ⟨V, hVS, hV_open, hpV⟩ := mem_interior.mp hp
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV_open p hpV
  have hpS := mem_regionSMinus_iff.mp (hVS hpV)
  rcases lt_or_eq_of_le hpS.2 with h | _
  · exact h
  · let q : paramSpace := ⟨(p.1.1 + ε / 2, p.1.2), hpS.1⟩
    have hdist : dist q p < ε := by
      rw [Subtype.dist_eq, Prod.dist_eq]
      simp only [q, Real.dist_eq, add_sub_cancel_left,
        abs_of_pos (by positivity : 0 < ε / 2), sub_self, abs_zero]
      exact max_lt (half_lt_self hε) hε
    have hqS := (mem_regionSMinus_iff.mp (hVS (hball hdist))).2
    simp only [q] at hqS
    linarith

/-- `regionCMinus α` is not relatively open in `paramSpace`. -/
theorem not_isOpen_subtype_regionCMinus {α : ℝ} (hα : 1 < α) :
    ¬ IsOpen (Subtype.val ⁻¹' regionCMinus α : Set paramSpace) := by
  intro hopen
  have hb := critParam_pos hα
  let p₀ : paramSpace := ⟨(-critParam α - 1, 1), by norm_num⟩
  have hp₀ : p₀ ∈ (Subtype.val ⁻¹' regionCMinus α : Set paramSpace) := by
    rw [mem_preimage, mem_regionCMinus_iff]
    refine ⟨by norm_num, by linarith, by linarith, by linarith⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen p₀ hp₀
  let q : paramSpace := ⟨(-critParam α - 1 - ε / 2, 1), by norm_num⟩
  have hdist : dist q p₀ < ε := by
    rw [Subtype.dist_eq, Prod.dist_eq]
    simp only [q, p₀, Real.dist_eq, sub_self, abs_zero]
    have h1 : |-critParam α - 1 - ε / 2 - (-critParam α - 1)| = ε / 2 := by
      rw [show -critParam α - 1 - ε / 2 - (-critParam α - 1) = -(ε / 2) by ring, abs_neg,
        abs_of_pos (by positivity)]
    rw [h1]
    exact max_lt (half_lt_self hε) hε
  have hq := mem_regionCMinus_iff.mp (hball hdist)
  simp only [q] at hq
  linarith

/-- `regionCMinus α` is not closed in `paramSpace` (hence not closed in $\mathbb{R}^2$). -/
theorem not_isClosed_subtype_regionCMinus {α : ℝ} (hα : 1 < α) :
    ¬ IsClosed (Subtype.val ⁻¹' regionCMinus α : Set paramSpace) := by
  intro hclosed
  have hb := critParam_pos hα
  let p₀ : paramSpace := ⟨(0, critParam α), hb.le⟩
  have hp₀_mem : p₀ ∉ (Subtype.val ⁻¹' regionCMinus α : Set paramSpace) := by
    rw [mem_preimage, mem_regionCMinus_iff]
    intro h
    linarith
  have hnot : p₀ ∈ (Subtype.val ⁻¹' regionCMinus α : Set paramSpace)ᶜ := hp₀_mem
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl p₀ hnot
  let δ := min (ε / 2) (critParam α / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  let q : paramSpace := ⟨(-δ, critParam α), hb.le⟩
  have hdist : dist q p₀ < ε := by
    rw [Subtype.dist_eq, Prod.dist_eq]
    simp only [q, p₀, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hδ, sub_self, abs_zero]
    exact max_lt (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)) hε
  have hq_not : q ∉ (Subtype.val ⁻¹' regionCMinus α : Set paramSpace) := hball hdist
  apply hq_not
  rw [mem_preimage, mem_regionCMinus_iff]
  have hδ1 : δ ≤ critParam α / 2 := min_le_right _ _
  exact ⟨hb.le, by linarith, by linarith, by linarith⟩

/-- `regionCMinus α` is not closed in $\mathbb{R} \times \mathbb{R}$. -/
theorem not_isClosed_regionCMinus {α : ℝ} (hα : 1 < α) : ¬ IsClosed (regionCMinus α) :=
  fun h ↦ not_isClosed_subtype_regionCMinus hα (h.preimage continuous_subtype_val)

/-- `regionCPlus α` is not relatively open in `paramSpace`. -/
theorem not_isOpen_subtype_regionCPlus {α : ℝ} (hα : 1 < α) :
    ¬ IsOpen (Subtype.val ⁻¹' regionCPlus α : Set paramSpace) := by
  intro hopen
  apply not_isOpen_subtype_regionCMinus hα
  let f : paramSpace → paramSpace := fun p ↦ ⟨paramReflect p.1, p.2⟩
  have hf_cont : Continuous f :=
    Continuous.subtype_mk
      ((continuous_fst.comp continuous_subtype_val).neg.prodMk
        (continuous_snd.comp continuous_subtype_val)) _
  have heq : (Subtype.val ⁻¹' regionCMinus α : Set paramSpace) =
      f ⁻¹' (Subtype.val ⁻¹' regionCPlus α : Set paramSpace) := by
    ext p
    simp only [mem_preimage, f]
    exact (paramReflect_mem_regionCPlus_iff (α := α) (p := p.1)).symm
  rw [heq]
  exact hopen.preimage hf_cont

/-- `regionCPlus α` is not closed in `paramSpace`. -/
theorem not_isClosed_subtype_regionCPlus {α : ℝ} (hα : 1 < α) :
    ¬ IsClosed (Subtype.val ⁻¹' regionCPlus α : Set paramSpace) := by
  intro hclosed
  apply not_isClosed_subtype_regionCMinus hα
  let f : paramSpace → paramSpace := fun p ↦ ⟨paramReflect p.1, p.2⟩
  have hf_cont : Continuous f :=
    Continuous.subtype_mk
      ((continuous_fst.comp continuous_subtype_val).neg.prodMk
        (continuous_snd.comp continuous_subtype_val)) _
  have heq : (Subtype.val ⁻¹' regionCMinus α : Set paramSpace) =
      f ⁻¹' (Subtype.val ⁻¹' regionCPlus α : Set paramSpace) := by
    ext p
    simp only [mem_preimage, f]
    exact (paramReflect_mem_regionCPlus_iff (α := α) (p := p.1)).symm
  rw [heq]
  exact hclosed.preimage hf_cont

/-- `regionCPlus α` is not closed in $\mathbb{R} \times \mathbb{R}$. -/
theorem not_isClosed_regionCPlus {α : ℝ} (hα : 1 < α) : ¬ IsClosed (regionCPlus α) :=
  fun h ↦ not_isClosed_subtype_regionCPlus hα (h.preimage continuous_subtype_val)

/-- The intersection of the relative boundaries of $\mathrm{A}$ and $\mathrm{C}^-$ in
`paramSpace` is $L^-$. -/
theorem frontier_subtype_regionA_inter_frontier_regionCMinus (α : ℝ) :
    frontier (Subtype.val ⁻¹' regionA α : Set paramSpace) ∩
        frontier (Subtype.val ⁻¹' regionCMinus α : Set paramSpace) =
      Subtype.val ⁻¹' segLMinus α := by
  ext p
  rw [mem_inter_iff, frontier_subtype_regionA_eq α, mem_preimage, mem_union]
  constructor
  · rintro ⟨hL | hL, hpC⟩
    · exact hL
    · rw [mem_segLPlus_iff] at hL
      by_cases hp0 : p.1.1 = 0
      · rw [mem_preimage, mem_segLMinus_iff]
        exact ⟨p.2, by linarith, by linarith⟩
      · have hp_pos : 0 < p.1.1 := lt_of_le_of_ne (by linarith) (Ne.symm hp0)
        have hgt : -critParam α < p.1.1 - p.1.2 := by linarith
        let U : Set paramSpace := {q : paramSpace | -critParam α < q.1.1 - q.1.2}
        have hU_open : IsOpen U := isOpen_Ioi.preimage
          ((continuous_fst.comp continuous_subtype_val).sub
            (continuous_snd.comp continuous_subtype_val))
        have hpU : p ∈ U := hgt
        have hp_cl : p ∈ closure (Subtype.val ⁻¹' regionCMinus α : Set paramSpace) :=
          frontier_subset_closure hpC
        obtain ⟨q, hqU, hqC⟩ := mem_closure_iff.mp hp_cl U hU_open hpU
        have hqC' := mem_regionCMinus_iff.mp hqC
        exact absurd hqC'.2.1 hqU.not_gt
  · intro hpL
    have hpL' := mem_segLMinus_iff.mp hpL
    refine ⟨Or.inl hpL, ?_, ?_⟩
    · rw [mem_closure_iff]
      intro U hU hpU
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU p hpU
      let δ := ε / 4
      have hδ : 0 < δ := by positivity
      let q : paramSpace :=
        ⟨(p.1.1 - δ, p.1.2 + δ), mem_paramSpace_iff.mpr (by linarith [hpL'.1])⟩
      have hδε : δ < ε := by dsimp [δ]; linarith
      have hdist : dist q p < ε := by
        rw [Subtype.dist_eq, Prod.dist_eq]
        simp only [q, Real.dist_eq, sub_sub_cancel_left, abs_neg, add_sub_cancel_left,
          abs_of_pos hδ]
        exact max_lt hδε hδε
      have hqC : q ∈ (Subtype.val ⁻¹' regionCMinus α : Set paramSpace) := by
        rw [mem_preimage, mem_regionCMinus_iff]
        exact ⟨by linarith [hpL'.1], by linarith, by linarith, by linarith⟩
      exact ⟨q, hball hdist, hqC⟩
    · have hp_notC : p ∉ (Subtype.val ⁻¹' regionCMinus α : Set paramSpace) := by
        rw [mem_preimage, mem_regionCMinus_iff]
        intro h
        linarith
      intro hp_int
      exact hp_notC (interior_subset hp_int)

/-- The intersection of the relative boundaries of $\mathrm{A}$ and $\mathrm{C}^+$ in
`paramSpace` is $L^+$. -/
theorem frontier_subtype_regionA_inter_frontier_regionCPlus (α : ℝ) :
    frontier (Subtype.val ⁻¹' regionA α : Set paramSpace) ∩
        frontier (Subtype.val ⁻¹' regionCPlus α : Set paramSpace) =
      Subtype.val ⁻¹' segLPlus α := by
  let f : paramSpace ≃ₜ paramSpace :=
    { toFun := fun p ↦ ⟨paramReflect p.1, p.2⟩
      invFun := fun p ↦ ⟨paramReflect p.1, p.2⟩
      left_inv := fun p ↦ Subtype.ext (paramReflect_involutive p.1)
      right_inv := fun p ↦ Subtype.ext (paramReflect_involutive p.1)
      continuous_toFun := Continuous.subtype_mk
        ((continuous_fst.comp continuous_subtype_val).neg.prodMk
          (continuous_snd.comp continuous_subtype_val)) _
      continuous_invFun := Continuous.subtype_mk
        ((continuous_fst.comp continuous_subtype_val).neg.prodMk
          (continuous_snd.comp continuous_subtype_val)) _ }
  have hf_val (q : paramSpace) : (f q).1 = paramReflect q.1 := rfl
  have hA_pre : f ⁻¹' (Subtype.val ⁻¹' regionA α : Set paramSpace) =
      Subtype.val ⁻¹' regionA α := by
    ext p
    simp only [mem_preimage, hf_val]
    exact paramReflect_mem_regionA_iff (α := α) (p := p.1)
  have hC_pre : f ⁻¹' (Subtype.val ⁻¹' regionCMinus α : Set paramSpace) =
      Subtype.val ⁻¹' regionCPlus α := by
    ext p
    simp only [mem_preimage, hf_val]
    exact paramReflect_mem_regionCMinus_iff (α := α) (p := p.1)
  have hL_pre : f ⁻¹' (Subtype.val ⁻¹' segLMinus α : Set paramSpace) =
      Subtype.val ⁻¹' segLPlus α := by
    ext p
    simp only [mem_preimage, hf_val]
    exact paramReflect_mem_segLMinus_iff (α := α) (p := p.1)
  have hfrontA : f ⁻¹' frontier (Subtype.val ⁻¹' regionA α : Set paramSpace) =
      frontier (Subtype.val ⁻¹' regionA α : Set paramSpace) := by
    rw [Homeomorph.preimage_frontier, hA_pre]
  have hfrontC : f ⁻¹' frontier (Subtype.val ⁻¹' regionCMinus α : Set paramSpace) =
      frontier (Subtype.val ⁻¹' regionCPlus α : Set paramSpace) := by
    rw [Homeomorph.preimage_frontier, hC_pre]
  rw [← hfrontA, ← hfrontC, ← Set.preimage_inter,
    frontier_subtype_regionA_inter_frontier_regionCMinus α, hL_pre]

end Papers.arxiv_2405_11680
