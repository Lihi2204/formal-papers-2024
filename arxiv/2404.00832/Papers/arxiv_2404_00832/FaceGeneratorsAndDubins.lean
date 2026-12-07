module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephan Weis, "A note on faces of convex
   sets", arXiv:2404.00832 (v3), https://arxiv.org/abs/2404.00832. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00832.Defs
public import Papers.arxiv_2404_00832.FaceGenerated
public import Papers.arxiv_2404_00832.FacePartition
public import Papers.arxiv_2404_00832.NovelFaces
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Tactic.TFAE
import Mathlib.Analysis.Convex.Join
import Mathlib.Tactic.Field
import Mathlib.Tactic.Linarith

/-!
# Generators of Faces and Dubins' d-Faces

This module formalizes Section 7 (`\label{sec:novel-results-II}`, lines 1092–1230) and
Section 8 (`\label{sec:Dubins-Face}`, lines 1237–1342) of Stephan Weis,
*A note on faces of convex sets* (`arXiv:2404.00832v3`), proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- `Papers.«arxiv-2404.00832».sum_mem_rai_convexHull_iUnion` (Lemma `\label{lem:riconv}`):
  strict convex combinations of points in $\mathrm{rai}(K_i)$ lie in
  $\mathrm{rai}(\mathrm{conv}(\bigcup_i K_i))$.
- `Papers.«arxiv-2404.00832».isConvexFace_iUnion_faceGen` (Theorem `\label{thm:conv}`):
  $\bigcup_{x \in C} F_K(x)$ is a convex face of $K$ whenever $C \subseteq K$ is convex.
- `Papers.«arxiv-2404.00832».faceGenSet_eq_iUnion_convexHull` (Corollary `\label{cor:face-gen-S}`):
  $F_K(S) = \bigcup_{x \in \mathrm{conv}(S)} F_K(x)$ for any $S \subseteq K$.
- `Papers.«arxiv-2404.00832».faceGenSet_iUnion_faceGen_eq` (Corollary at lines 1179–1188):
  $F_K(\bigcup_{i=1}^n F_K(x_i)) = F_K(\{x_1, \ldots, x_n\}) = F_K(\sum_{i=1}^n \lambda_i x_i)$.
- `Papers.«arxiv-2404.00832».isExtreme_inter_of_isRelAlgebraicallyOpen` and
  `Papers.«arxiv-2404.00832».isConvexFace_inter_of_isRelAlgebraicallyOpen`
  (Corollary `\label{cor:faces-rel-open}`): extreme sets and faces of $K \cap L$ when $K$ is
  relative algebraically open.
- `Papers.«arxiv-2404.00832».IsDExtreme`, `Papers.«arxiv-2404.00832».IsDFace`,
  `Papers.«arxiv-2404.00832».dFaceGen`, and `Papers.«arxiv-2404.00832».IsElementaryDFace`:
  Dubins' d-extreme sets, d-faces, generated d-faces, and elementary d-faces.
- `Papers.«arxiv-2404.00832».isDExtreme_iff_exists_iUnion_rai_faceGen`,
  `Papers.«arxiv-2404.00832».dFaceGen_eq_rai_faceGen`, and
  `Papers.«arxiv-2404.00832».isDExtreme_singleton_iff_mem_extremePoints`
  (Theorem `\label{thm:d-extreme}`).
- `Papers.«arxiv-2404.00832».dFaceGen_eq_greatest_relOpen_convex`
  (Corollary `\label{cor:Dubins21}`).
- `Papers.«arxiv-2404.00832».isElementaryDFace_iff` (Corollary `\label{cor:elementary-d-faces}`).
- `Papers.«arxiv-2404.00832».isRelAlgebraicallyOpen_tfae` (Corollary `\label{cor:2d-faces}`).
-/

public section

open Set AffineSubspace
open scoped Pointwise Convex

namespace Papers.arxiv_2404_00832

section FaceGeneratorsAndDubins

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-! ### Novel results on generators of faces -/

private lemma convex_mem_add_smul_of_le {K : Set V} (hK : Convex ℝ K) {x v : V} {ε ε₁ : ℝ}
    (hx : x ∈ K) (hw : x + ε₁ • v ∈ K) (hε : 0 ≤ ε) (hle : ε ≤ ε₁) (hε₁ : 0 < ε₁) :
    x + ε • v ∈ K := by
  have hcomb : (1 - ε / ε₁) • x + (ε / ε₁) • (x + ε₁ • v) = x + ε • v := by
    calc
      (1 - ε / ε₁) • x + (ε / ε₁) • (x + ε₁ • v)
        = ((1 - ε / ε₁) + ε / ε₁) • x + ((ε / ε₁) * ε₁) • v := by
            simp only [smul_add, smul_smul]
            module
      _ = x + ε • v := by rw [sub_add_cancel, one_smul, div_mul_cancel₀ _ hε₁.ne']
  rw [← hcomb]
  exact hK hx hw (sub_nonneg.mpr ((div_le_one hε₁).mpr hle)) (div_nonneg hε hε₁.le)
    (sub_add_cancel 1 _)

private lemma ray_combination_identity (x₁ x₂ y₁ y₂ : V) {w₂ b ε ν : ℝ}
    (hν : ν ≠ 0) (hν_eq : ν = 1 - b + ε * (w₂ - b)) :
    ((1 - w₂) • x₁ + w₂ • x₂) + (ε * (1 - w₂) / ν) •
        (((1 - w₂) • x₁ + w₂ • x₂) - ((1 - b) • y₁ + b • y₂)) =
      (ε * (w₂ - b) / ν) • y₂ + ((1 - w₂) * (1 - b) / ν) • (x₁ + ε • (x₁ - y₁)) +
        (w₂ * (1 - b) / ν) • (x₂ + ε • (x₂ - y₂)) := by
  have hx1c : (1 + ε * (1 - w₂) / ν) * (1 - w₂) = ((1 - w₂) * (1 - b) / ν) * (1 + ε) := by
    rw [hν_eq] at hν ⊢
    field [hν]
  have hx2c : (1 + ε * (1 - w₂) / ν) * w₂ = (w₂ * (1 - b) / ν) * (1 + ε) := by
    rw [hν_eq] at hν ⊢
    field [hν]
  have hy1c : -((ε * (1 - w₂) / ν) * (1 - b)) = -(((1 - w₂) * (1 - b) / ν) * ε) := by
    field [hν]
  have hy2c : -((ε * (1 - w₂) / ν) * b) = ε * (w₂ - b) / ν - (w₂ * (1 - b) / ν) * ε := by
    rw [hν_eq] at hν ⊢
    field [hν]
  calc
    ((1 - w₂) • x₁ + w₂ • x₂) + (ε * (1 - w₂) / ν) •
        (((1 - w₂) • x₁ + w₂ • x₂) - ((1 - b) • y₁ + b • y₂))
      = ((1 + ε * (1 - w₂) / ν) * (1 - w₂)) • x₁ +
          ((1 + ε * (1 - w₂) / ν) * w₂) • x₂ +
          (-((ε * (1 - w₂) / ν) * (1 - b))) • y₁ +
          (-((ε * (1 - w₂) / ν) * b)) • y₂ := by
          simp only [smul_add, smul_sub, smul_smul]
          module
    _ = (((1 - w₂) * (1 - b) / ν) * (1 + ε)) • x₁ +
          ((w₂ * (1 - b) / ν) * (1 + ε)) • x₂ +
          (-(((1 - w₂) * (1 - b) / ν) * ε)) • y₁ +
          (ε * (w₂ - b) / ν - (w₂ * (1 - b) / ν) * ε) • y₂ := by
          rw [hx1c, hx2c, hy1c, hy2c]
    _ = (ε * (w₂ - b) / ν) • y₂ + ((1 - w₂) * (1 - b) / ν) • (x₁ + ε • (x₁ - y₁)) +
          (w₂ * (1 - b) / ν) • (x₂ + ε • (x₂ - y₂)) := by
          simp only [smul_add, smul_sub, smul_smul]
          module

private lemma three_comb_mem_convex {C : Set V} (hC : Convex ℝ C) {u₁ u₂ u₃ : V}
    (hu₁ : u₁ ∈ C) (hu₂ : u₂ ∈ C) (hu₃ : u₃ ∈ C) {α₁ α₂ α₃ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hα₃ : 0 ≤ α₃) (hα : α₁ + α₂ + α₃ = 1) :
    α₁ • u₁ + α₂ • u₂ + α₃ • u₃ ∈ C := by
  rcases eq_or_lt_of_le (add_nonneg hα₁ hα₂) with h0 | hpos
  · have hα₁0 : α₁ = 0 := by linarith
    have hα₂0 : α₂ = 0 := by linarith
    have hα₃1 : α₃ = 1 := by linarith
    simpa [hα₁0, hα₂0, hα₃1] using hu₃
  · have h12 : (α₁ + α₂) • ((α₁ / (α₁ + α₂)) • u₁ + (α₂ / (α₁ + α₂)) • u₂) + α₃ • u₃ =
        α₁ • u₁ + α₂ • u₂ + α₃ • u₃ := by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne', mul_div_cancel₀ _ hpos.ne']
    rw [← h12]
    refine hC (hC hu₁ hu₂ (div_nonneg hα₁ hpos.le) (div_nonneg hα₂ hpos.le) ?_)
      hu₃ hpos.le hα₃ hα
    rw [← add_div, div_self hpos.ne']

private lemma add_smul_mem_rai_convexHull_union {K₁ K₂ : Set V}
    (hK₁ : Convex ℝ K₁) (hK₂ : Convex ℝ K₂) {x₁ x₂ : V}
    (hx₁ : x₁ ∈ rai K₁) (hx₂ : x₂ ∈ rai K₂) {w₁ w₂ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw : w₁ + w₂ = 1) :
    w₁ • x₁ + w₂ • x₂ ∈ rai (convexHull ℝ (K₁ ∪ K₂)) := by
  set C := convexHull ℝ (K₁ ∪ K₂)
  have hC : Convex ℝ C := convex_convexHull ℝ (K₁ ∪ K₂)
  have hK₁C : K₁ ⊆ C := subset_union_left.trans (subset_convexHull ℝ (K₁ ∪ K₂))
  have hK₂C : K₂ ⊆ C := subset_union_right.trans (subset_convexHull ℝ (K₁ ∪ K₂))
  have hxC : w₁ • x₁ + w₂ • x₂ ∈ C := hC (hK₁C hx₁.1) (hK₂C hx₂.1) hw₁.le hw₂.le hw
  refine (isInternalPoint_iff_mem_rai hC hxC).mp ⟨hxC, fun y hyC _ ↦ ?_⟩
  rw [show C = convexJoin ℝ K₁ K₂ from
    hK₁.convexHull_union hK₂ ⟨x₁, hx₁.1⟩ ⟨x₂, hx₂.1⟩] at hyC
  obtain ⟨y₁, hy₁K, y₂, hy₂K, a, b, ha, hb, hab, rfl⟩ := mem_convexJoin.mp hyC
  have hw₁_eq : w₁ = 1 - w₂ := by linarith
  have ha_eq : a = 1 - b := by linarith
  obtain ⟨_, hint₁⟩ := (isInternalPoint_iff_mem_rai hK₁ hx₁.1).mpr hx₁
  obtain ⟨_, hint₂⟩ := (isInternalPoint_iff_mem_rai hK₂ hx₂.1).mpr hx₂
  obtain ⟨ε₁, hε₁, hz₁K₁⟩ := (isInternalPoint_iff_forall.mp ⟨hx₁.1, hint₁⟩).2 y₁ hy₁K
  obtain ⟨ε₂, hε₂, hz₂K₂⟩ := (isInternalPoint_iff_forall.mp ⟨hx₂.1, hint₂⟩).2 y₂ hy₂K
  set ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  set z₁ := x₁ + ε • (x₁ - y₁)
  set z₂ := x₂ + ε • (x₂ - y₂)
  have hz₁C : z₁ ∈ C :=
    hK₁C (convex_mem_add_smul_of_le hK₁ hx₁.1 hz₁K₁ hε.le (min_le_left ε₁ ε₂) hε₁)
  have hz₂C : z₂ ∈ C :=
    hK₂C (convex_mem_add_smul_of_le hK₂ hx₂.1 hz₂K₂ hε.le (min_le_right ε₁ ε₂) hε₂)
  rcases le_total b w₂ with hbw | hwb
  · set ν := 1 - b + ε * (w₂ - b)
    have hν : 0 < ν := by
      have h1b : 0 < 1 - b := by linarith
      have hεwb : 0 ≤ ε * (w₂ - b) := mul_nonneg hε.le (sub_nonneg.mpr hbw)
      linarith
    refine ⟨ε * (1 - w₂) / ν, div_pos (mul_pos hε (by linarith)) hν, ?_⟩
    rw [hw₁_eq, ha_eq, ray_combination_identity x₁ x₂ y₁ y₂ hν.ne' rfl]
    refine three_comb_mem_convex hC (hK₂C hy₂K) hz₁C hz₂C
      (div_nonneg (mul_nonneg hε.le (sub_nonneg.mpr hbw)) hν.le)
      (div_nonneg (mul_nonneg (by linarith) (by linarith)) hν.le)
      (div_nonneg (mul_nonneg hw₂.le (by linarith)) hν.le) ?_
    rw [← add_div, ← add_div]
    have hnum : ε * (w₂ - b) + (1 - w₂) * (1 - b) + w₂ * (1 - b) = ν := by
      dsimp [ν]
      ring
    rw [hnum, div_self hν.ne']
  · set ν := b + ε * (b - w₂)
    have hbpos : 0 < b := lt_of_lt_of_le hw₂ hwb
    have hν : 0 < ν := by
      have hεbw : 0 ≤ ε * (b - w₂) := mul_nonneg hε.le (sub_nonneg.mpr hwb)
      linarith
    refine ⟨ε * w₂ / ν, div_pos (mul_pos hε hw₂) hν, ?_⟩
    have hν' : ν = 1 - (1 - b) + ε * ((1 - w₂) - (1 - b)) := by
      dsimp [ν]
      ring
    have hcomm1 : (1 - w₂) • x₁ + w₂ • x₂ = (1 - (1 - w₂)) • x₂ + (1 - w₂) • x₁ := by
      rw [sub_sub_cancel, add_comm]
    have hcomm2 : (1 - b) • y₁ + b • y₂ = (1 - (1 - b)) • y₂ + (1 - b) • y₁ := by
      rw [sub_sub_cancel, add_comm]
    have hw_eq' : ε * w₂ / ν = ε * (1 - (1 - w₂)) / ν := by rw [sub_sub_cancel]
    rw [hw₁_eq, ha_eq, hcomm1, hcomm2, hw_eq',
      ray_combination_identity x₂ x₁ y₂ y₁ hν.ne' hν', sub_sub_cancel]
    have hrew : ε * ((1 - w₂) - (1 - b)) / ν = ε * (b - w₂) / ν := by ring
    rw [hrew, sub_sub_cancel]
    refine three_comb_mem_convex hC (hK₁C hy₁K) hz₂C hz₁C
      (div_nonneg (mul_nonneg hε.le (sub_nonneg.mpr hwb)) hν.le)
      (div_nonneg (mul_nonneg hw₂.le hbpos.le) hν.le)
      (div_nonneg (mul_nonneg (by linarith) hbpos.le) hν.le) ?_
    rw [← add_div, ← add_div]
    have hnum : ε * (b - w₂) + w₂ * b + (1 - w₂) * b = ν := by
      dsimp [ν]
      ring
    rw [hnum, div_self hν.ne']

private lemma finset_sum_mem_rai_convexHull_biUnion {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {K : ι → Set V} (hK : ∀ i ∈ s, Convex ℝ (K i)) {x : ι → V} (hx : ∀ i ∈ s, x i ∈ rai (K i))
    {w : ι → ℝ} (hw_pos : ∀ i ∈ s, 0 < w i) (hw_sum : ∑ i ∈ s, w i = 1) :
    ∑ i ∈ s, w i • x i ∈ rai (convexHull ℝ (⋃ i ∈ s, K i)) := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty => simp at hs
  | @insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · simp only [Finset.sum_insert ha, Finset.sum_empty, add_zero] at hw_sum ⊢
      rw [hw_sum, one_smul]
      have hbi : (⋃ j ∈ insert a (∅ : Finset ι), K j) = K a := by simp
      rw [hbi, (hK a (Finset.mem_insert_self a ∅)).convexHull_eq]
      exact hx a (Finset.mem_insert_self a ∅)
    · set W := ∑ j ∈ s, w j
      have hW : 0 < W := Finset.sum_pos (fun j hj ↦ hw_pos j (Finset.mem_insert_of_mem hj)) hs'
      have haW : w a + W = 1 := by
        simpa [W, Finset.sum_insert ha] using hw_sum
      have hwa : 0 < w a := hw_pos a (Finset.mem_insert_self a s)
      let w' : ι → ℝ := fun j ↦ w j / W
      have hw'_pos : ∀ j ∈ s, 0 < w' j := fun j hj ↦
        div_pos (hw_pos j (Finset.mem_insert_of_mem hj)) hW
      have hw'_sum : ∑ j ∈ s, w' j = 1 := by
        simp only [w', ← Finset.sum_div]
        exact div_self hW.ne'
      have hy := ih hs' (fun j hj ↦ hK j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hx j (Finset.mem_insert_of_mem hj)) hw'_pos hw'_sum
      have hWy : W • ∑ j ∈ s, w' j • x j = ∑ j ∈ s, w j • x j := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [w']
        rw [smul_smul, mul_div_cancel₀ _ hW.ne']
      have hstep := add_smul_mem_rai_convexHull_union (hK a (Finset.mem_insert_self a s))
        (convex_convexHull ℝ (⋃ j ∈ s, K j)) (hx a (Finset.mem_insert_self a s)) hy hwa hW haW
      rw [Finset.sum_insert ha, ← hWy]
      have hbi : (⋃ j ∈ insert a s, K j) = K a ∪ ⋃ j ∈ s, K j := by
        ext z
        simp
      rwa [convexHull_convexHull_union_right, ← hbi] at hstep

/-- **Lemma (`\label{lem:riconv}`)**: a strict convex combination of points
$x_i \in \mathrm{rai}(K_i)$ lies in $\mathrm{rai}(\mathrm{conv}(\bigcup_i K_i))$. -/
theorem sum_mem_rai_convexHull_iUnion {ι : Type*} [Fintype ι] [Nonempty ι]
    {K : ι → Set V} (hK : ∀ i, Convex ℝ (K i)) {x : ι → V} (hx : ∀ i, x i ∈ rai (K i))
    {w : ι → ℝ} (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) :
    ∑ i, w i • x i ∈ rai (convexHull ℝ (⋃ i, K i)) := by
  have h := finset_sum_mem_rai_convexHull_biUnion Finset.univ Finset.univ_nonempty
    (fun i _ ↦ hK i) (fun i _ ↦ hx i) (fun i _ ↦ hw_pos i) hw_sum
  simpa using h

private lemma add_smul_mem_rai_segment (a b : V) {ε : ℝ} (hε : 0 < ε) :
    let c := a + ε • (a - b)
    a ∈ rai (segment ℝ b c) := by
  intro c
  have hε1 : 0 < ε + 1 := by linarith
  have ha_eq : (ε / (ε + 1)) • b + (1 / (ε + 1)) • c = a := by
    dsimp [c]
    calc
      (ε / (ε + 1)) • b + (1 / (ε + 1)) • (a + ε • (a - b))
        = ((1 / (ε + 1)) * (1 + ε)) • a +
            ((ε / (ε + 1)) - (1 / (ε + 1)) * ε) • b := by
            simp only [smul_add, smul_sub, smul_smul]
            module
      _ = (1 : ℝ) • a + (0 : ℝ) • b := by
            congr 1
            · congr 1
              field [hε1.ne']
            · congr 1
              field [hε1.ne']
      _ = a := by simp
  have hsum : ε / (ε + 1) + 1 / (ε + 1) = 1 := by
    rw [← add_div, div_self hε1.ne']
  have h2 := add_smul_mem_rai_convexHull_union (convex_singleton b) (convex_singleton c)
    (by rw [rai_singleton]; exact Set.mem_singleton b)
    (by rw [rai_singleton]; exact Set.mem_singleton c)
    (div_pos hε hε1) (div_pos zero_lt_one hε1) hsum
  have hunion : ({b} : Set V) ∪ {c} = {b, c} := by
    ext
    simp [or_comm]
  rwa [ha_eq, hunion, convexHull_pair] at h2

/-- **Theorem (`\label{thm:conv}`)**: if `C ⊆ K` is convex and `K` is convex, then
`⋃ x ∈ C, faceGen K x` is a convex face of `K`. -/
theorem isConvexFace_iUnion_faceGen {K C : Set V} (hK : Convex ℝ K) (hC : Convex ℝ C)
    (hCK : C ⊆ K) : Set.IsConvexFace K (⋃ x ∈ C, faceGen K x) := by
  set E := ⋃ x ∈ C, faceGen K x
  have hEext : IsExtreme ℝ K E :=
    isExtreme_iUnion fun x ↦ isExtreme_iUnion fun hx ↦ isExtreme_faceGen hK (hCK hx)
  refine Set.isConvexFace_iff.mpr ⟨fun a₁ ha₁ a₂ ha₂ r₁ r₂ hr₁ hr₂ hr12 ↦ ?_, hEext⟩
  obtain ⟨c₁, hc₁C, ha₁F⟩ := mem_iUnion₂.mp ha₁
  obtain ⟨c₂, hc₂C, ha₂F⟩ := mem_iUnion₂.mp ha₂
  have hc₁K : c₁ ∈ K := hCK hc₁C
  have hc₂K : c₂ ∈ K := hCK hc₂C
  rw [faceGen_eq_radialSet hK hc₁K, mem_radialSet] at ha₁F
  rw [faceGen_eq_radialSet hK hc₂K, mem_radialSet] at ha₂F
  obtain ⟨ha₁K, ε₁, hε₁, hb₁K⟩ := ha₁F
  obtain ⟨ha₂K, ε₂, hε₂, hb₂K⟩ := ha₂F
  set b₁ := c₁ + ε₁ • (c₁ - a₁)
  set b₂ := c₂ + ε₂ • (c₂ - a₂)
  set D := convexHull ℝ (segment ℝ a₁ b₁ ∪ segment ℝ a₂ b₂)
  have hD : Convex ℝ D := convex_convexHull ℝ _
  have hDK : D ⊆ K := convexHull_min
    (union_subset (hK.segment_subset ha₁K hb₁K) (hK.segment_subset ha₂K hb₂K)) hK
  set c := (1 / 2 : ℝ) • c₁ + (1 / 2 : ℝ) • c₂
  have hc_rai : c ∈ rai D :=
    add_smul_mem_rai_convexHull_union (convex_segment a₁ b₁) (convex_segment a₂ b₂)
      (add_smul_mem_rai_segment c₁ a₁ hε₁) (add_smul_mem_rai_segment c₂ a₂ hε₂)
      (by norm_num) (by norm_num) (by norm_num)
  have hcC : c ∈ C := hC hc₁C hc₂C (by norm_num) (by norm_num) (by norm_num)
  have hcE : c ∈ E := mem_iUnion₂.mpr ⟨c, hcC, mem_faceGen_self K c⟩
  have hDE : D ⊆ E := subset_isExtreme_of_rai_inter_nonempty hD hDK hEext ⟨c, hc_rai, hcE⟩
  have ha₁D : a₁ ∈ D := subset_convexHull ℝ _ (Or.inl (left_mem_segment ℝ a₁ b₁))
  have ha₂D : a₂ ∈ D := subset_convexHull ℝ _ (Or.inr (left_mem_segment ℝ a₂ b₂))
  exact hDE (hD ha₁D ha₂D hr₁ hr₂ hr12)

/-- **Corollary (`\label{cor:face-gen-S}`)**: for any subset `S ⊆ K` of a convex set `K`,
`faceGenSet K S = ⋃ x ∈ convexHull ℝ S, faceGen K x`. -/
theorem faceGenSet_eq_iUnion_convexHull {K S : Set V} (hK : Convex ℝ K) (hSK : S ⊆ K) :
    faceGenSet K S = ⋃ x ∈ convexHull ℝ S, faceGen K x := by
  set C := convexHull ℝ S
  set F := ⋃ x ∈ C, faceGen K x
  have hF : Set.IsConvexFace K F :=
    isConvexFace_iUnion_faceGen hK (convex_convexHull ℝ S) (convexHull_min hSK hK)
  have hSF : S ⊆ F := fun x hxS ↦
    mem_iUnion₂.mpr ⟨x, subset_convexHull ℝ S hxS, mem_faceGen_self K x⟩
  apply Subset.antisymm (faceGenSet_subset_of_subset hF hSF)
  have hG : Set.IsConvexFace K (faceGenSet K S) := isConvexFace_faceGenSet hK hSK
  have hCG : C ⊆ faceGenSet K S := convexHull_min (subset_faceGenSet K S) hG.convex
  exact iUnion₂_subset fun x hxC ↦ faceGen_subset_of_mem hG (hCG hxC)

/-- **Corollary (lines 1179–1188)**: for `x : Fin (n + 1) → V` with `Set.range x ⊆ K` and
strictly positive weights summing to `1`,
`faceGenSet K (⋃ i, faceGen K (x i)) = faceGenSet K (Set.range x) = faceGen K (∑ i, w i • x i)`. -/
theorem faceGenSet_iUnion_faceGen_eq {K : Set V} (hK : Convex ℝ K) {n : ℕ}
    {x : Fin (n + 1) → V} (hx : Set.range x ⊆ K) {w : Fin (n + 1) → ℝ}
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) :
    faceGenSet K (⋃ i, faceGen K (x i)) = faceGenSet K (Set.range x) ∧
      faceGenSet K (Set.range x) = faceGen K (∑ i, w i • x i) := by
  set S := ⋃ i, faceGen K (x i)
  set R := Set.range x
  set p := ∑ i, w i • x i
  have hRS : R ⊆ S := by
    rintro _ ⟨i, rfl⟩
    exact mem_iUnion.mpr ⟨i, mem_faceGen_self K (x i)⟩
  have hp_conv : p ∈ convexHull ℝ R :=
    mem_convexHull_of_exists_fintype w x (fun i ↦ (hw_pos i).le) hw_sum
      (fun i ↦ mem_range_self (f := x) i) rfl
  have hpK : p ∈ K := convexHull_min hx hK hp_conv
  have hp_rai : p ∈ rai (convexHull ℝ R) := by
    have h := sum_mem_rai_convexHull_iUnion (K := fun i ↦ ({x i} : Set V))
      (fun i ↦ convex_singleton (x i))
      (fun i ↦ by rw [rai_singleton]; exact Set.mem_singleton (x i)) hw_pos hw_sum
    have hrange : (⋃ i, ({x i} : Set V)) = R := by
      ext z
      simp [R]
    rwa [hrange] at h
  have hR_sub_Fp : convexHull ℝ R ⊆ faceGen K p :=
    subset_isExtreme_of_rai_inter_nonempty (convex_convexHull ℝ R) (convexHull_min hx hK)
      (isExtreme_faceGen hK hpK) ⟨p, hp_rai, mem_faceGen_self K p⟩
  have hS_sub_Fp : S ⊆ faceGen K p := iUnion_subset fun i ↦
    faceGen_subset_of_mem (isConvexFace_faceGen hK hpK)
      (hR_sub_Fp (subset_convexHull ℝ R (mem_range_self (f := x) i)))
  have h1 : faceGenSet K S ⊆ faceGen K p :=
    faceGenSet_subset_of_subset (isConvexFace_faceGen hK hpK) hS_sub_Fp
  have h2 : faceGen K p ⊆ faceGenSet K R := by
    rw [faceGenSet_eq_iUnion_convexHull hK hx]
    exact subset_iUnion₂_of_subset p hp_conv Subset.rfl
  have h3 : faceGenSet K R ⊆ faceGenSet K S := faceGenSet_mono hRS
  exact ⟨Subset.antisymm (h1.trans h2) h3, Subset.antisymm (h3.trans h1) h2⟩

private lemma isExtreme_eq_inter_biUnion_faceGen {K L E : Set V}
    (hK : Convex ℝ K) (hL : Convex ℝ L) (hKopen : IsRelAlgebraicallyOpen K)
    (hE : IsExtreme ℝ (K ∩ L) E) : E = K ∩ ⋃ x ∈ E, faceGen L x := by
  conv_lhs => rw [(isExtreme_iff_eq_biUnion_faceGen (hK.inter hL) hE.subset).mp hE]
  ext y
  simp only [mem_iUnion, mem_inter_iff, exists_prop]
  constructor
  · rintro ⟨x, hxE, hyKL⟩
    have hxKL : x ∈ K ∩ L := hE.subset hxE
    rw [faceGen_inter hK hL hxKL] at hyKL
    exact ⟨faceGen_subset hK hxKL.1 hyKL.1, x, hxE, hyKL.2⟩
  · rintro ⟨hyK, x, hxE, hyLx⟩
    have hxKL : x ∈ K ∩ L := hE.subset hxE
    have hxraiK : x ∈ rai K := hKopen ▸ hxKL.1
    have hFK : faceGen K x = K := faceGen_eq_of_mem_rai hK (Set.isConvexFace_self hK) hxraiK
    refine ⟨x, hxE, ?_⟩
    rw [faceGen_inter hK hL hxKL, hFK]
    exact ⟨hyK, hyLx⟩

/-- **Corollary (`\label{cor:faces-rel-open}`, part 1)**: if `K` and `L` are convex and `K` is
relative algebraically open, every extreme set `E` of `K ∩ L` has the form `K ∩ E'` for an
extreme set `E'` of `L`. -/
theorem isExtreme_inter_of_isRelAlgebraicallyOpen {K L E : Set V}
    (hK : Convex ℝ K) (hL : Convex ℝ L) (hKopen : IsRelAlgebraicallyOpen K)
    (hE : IsExtreme ℝ (K ∩ L) E) : ∃ E', IsExtreme ℝ L E' ∧ E = K ∩ E' :=
  ⟨⋃ x ∈ E, faceGen L x,
    isExtreme_iUnion fun _ ↦ isExtreme_iUnion fun hx ↦ isExtreme_faceGen hL (hE.subset hx).2,
    isExtreme_eq_inter_biUnion_faceGen hK hL hKopen hE⟩

/-- **Corollary (`\label{cor:faces-rel-open}`, part 2)**: if `K` and `L` are convex and `K` is
relative algebraically open, every convex face `F` of `K ∩ L` has the form `K ∩ F'` for a
convex face `F'` of `L`. -/
theorem isConvexFace_inter_of_isRelAlgebraicallyOpen {K L F : Set V}
    (hK : Convex ℝ K) (hL : Convex ℝ L) (hKopen : IsRelAlgebraicallyOpen K)
    (hF : Set.IsConvexFace (K ∩ L) F) : ∃ F', Set.IsConvexFace L F' ∧ F = K ∩ F' :=
  ⟨⋃ x ∈ F, faceGen L x,
    isConvexFace_iUnion_faceGen hL hF.convex (hF.isExtreme.subset.trans inter_subset_right),
    isExtreme_eq_inter_biUnion_faceGen hK hL hKopen hF.isExtreme⟩

/-! ### Dubins' terminology -/

/-- A subset `E` of `K` is *d-extreme* in `K` if `E ⊆ K` and for all distinct `x, y ∈ K`, whenever
`openSegment ℝ x y` meets `E`, the entire open segment `openSegment ℝ x y` is contained in `E`. -/
@[expose] def IsDExtreme (K E : Set V) : Prop :=
  E ⊆ K ∧ ∀ x ∈ K, ∀ y ∈ K, x ≠ y → (openSegment ℝ x y ∩ E).Nonempty → openSegment ℝ x y ⊆ E

theorem isDExtreme_def (K E : Set V) :
    IsDExtreme K E ↔
      E ⊆ K ∧ ∀ x ∈ K, ∀ y ∈ K, x ≠ y → (openSegment ℝ x y ∩ E).Nonempty → openSegment ℝ x y ⊆ E :=
  Iff.rfl

/-- A *d-face* of `K` is a convex d-extreme subset of `K`. -/
@[expose] def IsDFace (K F : Set V) : Prop :=
  Convex ℝ F ∧ IsDExtreme K F

theorem isDFace_def (K F : Set V) :
    IsDFace K F ↔ Convex ℝ F ∧ IsDExtreme K F := Iff.rfl

/-- The *d-face of `K` generated by `x`*, defined as the intersection of all d-faces of `K`
containing `x`. -/
@[expose] def dFaceGen (K : Set V) (x : V) : Set V :=
  ⋂₀ {F : Set V | IsDFace K F ∧ x ∈ F}

theorem dFaceGen_def (K : Set V) (x : V) :
    dFaceGen K x = ⋂₀ {F : Set V | IsDFace K F ∧ x ∈ F} := rfl

/-- An *elementary d-face* of `K` is a nonempty relative algebraically open d-face of `K`. -/
@[expose] def IsElementaryDFace (K F : Set V) : Prop :=
  IsDFace K F ∧ F.Nonempty ∧ IsRelAlgebraicallyOpen F

theorem isElementaryDFace_def (K F : Set V) :
    IsElementaryDFace K F ↔ IsDFace K F ∧ F.Nonempty ∧ IsRelAlgebraicallyOpen F := Iff.rfl

private theorem isDExtreme_of_isExtreme {K E : Set V} (hK : Convex ℝ K) (hE : IsExtreme ℝ K E) :
    IsDExtreme K E := by
  obtain ⟨hEK, hseg⟩ := (isExtreme_iff_segment_subset_of_convex hK).mp hE
  exact ⟨hEK, fun x hx y hy hxy hne ↦
    (openSegment_subset_segment ℝ x y).trans (hseg x hx y hy hxy hne)⟩

/-- **Theorem (`\label{thm:d-extreme}`, part 1)**: a subset `E` is d-extreme in a convex set `K`
if and only if `E = ⋃ x ∈ S, rai (faceGen K x)` for some `S ⊆ K`. -/
theorem isDExtreme_iff_exists_iUnion_rai_faceGen {K E : Set V} (hK : Convex ℝ K) :
    IsDExtreme K E ↔ ∃ S ⊆ K, E = ⋃ x ∈ S, rai (faceGen K x) := by
  constructor
  · intro hE
    refine ⟨E, hE.1, Subset.antisymm (fun x hxE ↦ mem_iUnion₂.mpr
      ⟨x, hxE, mem_rai_faceGen hK (hE.1 hxE)⟩) (iUnion₂_subset fun x hxE y hyrai ↦ ?_)⟩
    rcases eq_or_ne y x with rfl | hyx
    · exact hxE
    rw [rai_faceGen_eq_iUnion_openSegment hK (hE.1 hxE)] at hyrai
    obtain ⟨a, haK, b, hbK, hxseg, hyseg⟩ := by
      simpa only [mem_iUnion, exists_prop] using hyrai
    have hab : a ≠ b := by
      rintro rfl
      rw [openSegment_same, Set.mem_singleton_iff] at hxseg hyseg
      exact hyx (hyseg.trans hxseg.symm)
    exact hE.2 a haK b hbK hab ⟨x, hxseg, hxE⟩ hyseg
  · rintro ⟨S, hSK, rfl⟩
    refine ⟨iUnion₂_subset fun x hxS ↦ (rai_subset _).trans (faceGen_subset hK (hSK hxS)),
      fun a haK b hbK _ ⟨y, hyseg, hyU⟩ ↦ ?_⟩
    obtain ⟨x, hxS, hyrai⟩ := mem_iUnion₂.mp hyU
    have hyK : y ∈ K := faceGen_subset hK (hSK hxS) hyrai.1
    have hEq : rai (faceGen K x) = rai (faceGen K y) :=
      (mem_rai_faceGen_iff_rai_faceGen_eq hK hyK (hSK hxS)).mp hyrai
    have hseg_sub : openSegment ℝ a b ⊆ rai (faceGen K y) := by
      rw [rai_faceGen_eq_iUnion_openSegment hK hyK]
      exact subset_iUnion₂_of_subset a haK
        (subset_iUnion₂_of_subset b hbK (subset_iUnion_of_subset hyseg Subset.rfl))
    exact hseg_sub.trans (hEq.symm.trans_subset (subset_iUnion₂_of_subset x hxS Subset.rfl))

/-- **Theorem (`\label{thm:d-extreme}`, part 2)**: for `x ∈ K` with `K` convex, the d-face
generated by `x` equals `rai (faceGen K x)`. -/
theorem dFaceGen_eq_rai_faceGen {K : Set V} (hK : Convex ℝ K) {x : V} (hx : x ∈ K) :
    dFaceGen K x = rai (faceGen K x) := by
  apply Subset.antisymm
  · refine sInter_subset_of_mem ⟨⟨convex_rai (convex_faceGen hK hx), ?_⟩, mem_rai_faceGen hK hx⟩
    exact (isDExtreme_iff_exists_iUnion_rai_faceGen hK).mpr
      ⟨{x}, singleton_subset_iff.mpr hx, by simp⟩
  · refine subset_sInter fun F ⟨hDF, hxF⟩ ↦ ?_
    obtain ⟨S, hSK, rfl⟩ := (isDExtreme_iff_exists_iUnion_rai_faceGen hK).mp hDF.2
    obtain ⟨y, hyS, hxrai⟩ := mem_iUnion₂.mp hxF
    have hEq : rai (faceGen K y) = rai (faceGen K x) :=
      (mem_rai_faceGen_iff_rai_faceGen_eq hK hx (hSK hyS)).mp hxrai
    exact hEq.symm.trans_subset (subset_iUnion₂_of_subset y hyS Subset.rfl)

/-- **Theorem (`\label{thm:d-extreme}`, part 3)**: `{x}` is a d-extreme set of `K` if and only
if `x` is an extreme point of `K`. -/
theorem isDExtreme_singleton_iff_mem_extremePoints (K : Set V) (x : V) :
    IsDExtreme K {x} ↔ x ∈ K.extremePoints ℝ := by
  rw [mem_extremePoints]
  constructor
  · rintro ⟨hxK, hdext⟩
    refine ⟨singleton_subset_iff.mp hxK, fun a haK b hbK hxseg ↦ ?_⟩
    by_cases hab : a = b
    · subst hab
      rw [openSegment_same, Set.mem_singleton_iff] at hxseg
      exact ⟨hxseg.symm, hxseg.symm⟩
    · have hsub : openSegment ℝ a b ⊆ {x} :=
        hdext a haK b hbK hab ⟨x, hxseg, Set.mem_singleton x⟩
      have hm1 : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b = x :=
        Set.mem_singleton_iff.mp
          (hsub ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩)
      have hm2 : (1 / 3 : ℝ) • a + (2 / 3 : ℝ) • b = x :=
        Set.mem_singleton_iff.mp
          (hsub ⟨1 / 3, 2 / 3, by norm_num, by norm_num, by norm_num, rfl⟩)
      have hab' : a = b := by
        have hdiff : (1 / 6 : ℝ) • (a - b) = 0 := by
          calc
            (1 / 6 : ℝ) • (a - b)
              = ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) - ((1 / 3 : ℝ) • a + (2 / 3 : ℝ) • b) := by
                  simp only [smul_sub]
                  module
            _ = x - x := by rw [hm1, hm2]
            _ = 0 := sub_self x
        exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_left (by norm_num))
      exact False.elim (hab hab')
  · rintro ⟨hxK, hext⟩
    refine ⟨singleton_subset_iff.mpr hxK, fun a haK b hbK hab ⟨z, hzseg, hz⟩ ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hz
    subst hz
    exact False.elim (hab ((hext a haK b hbK hzseg).1.trans (hext a haK b hbK hzseg).2.symm))

/-- **Corollary (`\label{cor:Dubins21}`)**: for every `x` in a convex set `K`, `dFaceGen K x`
equals `rai (faceGen K x)` and is the greatest relative algebraically open convex subset of `K`
containing `x`. -/
theorem dFaceGen_eq_greatest_relOpen_convex {K : Set V} (hK : Convex ℝ K) {x : V} (hx : x ∈ K) :
    dFaceGen K x = rai (faceGen K x) ∧
      (Convex ℝ (dFaceGen K x) ∧ IsRelAlgebraicallyOpen (dFaceGen K x) ∧
          dFaceGen K x ⊆ K ∧ x ∈ dFaceGen K x) ∧
        ∀ C ⊆ K, Convex ℝ C → IsRelAlgebraicallyOpen C → x ∈ C → C ⊆ dFaceGen K x := by
  have heq := dFaceGen_eq_rai_faceGen hK hx
  rw [heq]
  exact ⟨rfl, rai_faceGen_greatest_relOpen_convex hK hx⟩

/-- **Corollary (`\label{cor:elementary-d-faces}`)**: for a convex set `K`, a subset `F` is an
elementary d-face of `K` if and only if `F = rai (faceGen K x)` for some `x ∈ K`. -/
theorem isElementaryDFace_iff {K F : Set V} (hK : Convex ℝ K) :
    IsElementaryDFace K F ↔ ∃ x ∈ K, F = rai (faceGen K x) := by
  constructor
  · rintro ⟨hDF, ⟨x, hxF⟩, hFopen⟩
    have hxK : x ∈ K := hDF.2.1 hxF
    obtain ⟨_, hgreatest⟩ := rai_faceGen_greatest_relOpen_convex hK hxK
    obtain ⟨S, hSK, hFeq⟩ := (isDExtreme_iff_exists_iUnion_rai_faceGen hK).mp hDF.2
    have hxU : x ∈ ⋃ y ∈ S, rai (faceGen K y) := hFeq ▸ hxF
    obtain ⟨y, hyS, hxrai⟩ := mem_iUnion₂.mp hxU
    have hEq : rai (faceGen K y) = rai (faceGen K x) :=
      (mem_rai_faceGen_iff_rai_faceGen_eq hK hxK (hSK hyS)).mp hxrai
    refine ⟨x, hxK, Subset.antisymm (hgreatest F hDF.2.1 hDF.1 hFopen hxF) ?_⟩
    rw [hFeq, ← hEq]
    exact subset_iUnion₂_of_subset y hyS Subset.rfl
  · rintro ⟨x, hxK, rfl⟩
    refine ⟨⟨convex_rai (convex_faceGen hK hxK), ?_⟩,
      ⟨x, mem_rai_faceGen hK hxK⟩, isRelAlgebraicallyOpen_rai (convex_faceGen hK hxK)⟩
    exact (isDExtreme_iff_exists_iUnion_rai_faceGen hK).mpr
      ⟨{x}, singleton_subset_iff.mpr hxK, by simp⟩

/-- **Corollary (`\label{cor:2d-faces}`)**: for a nonempty convex set `K`, being relative
algebraically open, having only `∅` and `K` as d-faces, and having only `∅` and `K` as convex
faces are equivalent. -/
theorem isRelAlgebraicallyOpen_tfae {K : Set V} (hK : Convex ℝ K) (hne : K.Nonempty) :
    List.TFAE [IsRelAlgebraicallyOpen K,
      ∀ F, IsDFace K F ↔ F = ∅ ∨ F = K,
      ∀ F, Set.IsConvexFace K F ↔ F = ∅ ∨ F = K] := by
  tfae_have 1 → 2 := by
    intro hKopen F
    constructor
    · intro hDF
      rcases F.eq_empty_or_nonempty with rfl | ⟨x, hxF⟩
      · exact Or.inl rfl
      · have hxK : x ∈ K := hDF.2.1 hxF
        have hxraiK : x ∈ rai K := hKopen ▸ hxK
        have hFK : faceGen K x = K := faceGen_eq_of_mem_rai hK (Set.isConvexFace_self hK) hxraiK
        obtain ⟨S, hSK, hFeq⟩ := (isDExtreme_iff_exists_iUnion_rai_faceGen hK).mp hDF.2
        have hxU : x ∈ ⋃ y ∈ S, rai (faceGen K y) := hFeq ▸ hxF
        obtain ⟨y, hyS, hxrai⟩ := mem_iUnion₂.mp hxU
        have hEq : rai (faceGen K y) = rai (faceGen K x) :=
          (mem_rai_faceGen_iff_rai_faceGen_eq hK hxK (hSK hyS)).mp hxrai
        refine Or.inr (Subset.antisymm hDF.2.1 ?_)
        rw [hKopen, ← hFK, ← hEq, hFeq]
        exact subset_iUnion₂_of_subset y hyS Subset.rfl
    · rintro (rfl | rfl)
      · exact ⟨convex_empty, Set.empty_subset _, fun _ _ _ _ _ ⟨_, _, hz⟩ ↦ False.elim hz⟩
      · exact ⟨hK, isDExtreme_of_isExtreme hK IsExtreme.rfl⟩
  tfae_have 2 → 3 := by
    intro h2 F
    refine ⟨fun hF ↦ (h2 F).mp ⟨hF.convex, isDExtreme_of_isExtreme hK hF.isExtreme⟩, ?_⟩
    rintro (rfl | rfl)
    · exact Set.isConvexFace_iff.mpr
        ⟨convex_empty, ⟨Set.empty_subset _, fun _ _ _ _ _ hz ↦ False.elim hz⟩⟩
    · exact Set.isConvexFace_self hK
  tfae_have 3 → 1 := by
    intro h3
    rw [isRelAlgebraicallyOpen_iff]
    intro x hxK
    rcases (h3 (faceGen K x)).mp (isConvexFace_faceGen hK hxK) with hemp | hFK
    · have hxmem := mem_faceGen_self K x
      rw [hemp] at hxmem
      exact False.elim hxmem
    · have hrai := mem_rai_faceGen hK hxK
      rwa [hFK] at hrai
  tfae_finish

theorem isRelAlgebraicallyOpen_iff_forall_isDFace {K : Set V} (hK : Convex ℝ K)
    (hne : K.Nonempty) : IsRelAlgebraicallyOpen K ↔ ∀ F, IsDFace K F ↔ F = ∅ ∨ F = K :=
  (isRelAlgebraicallyOpen_tfae hK hne).out 1 2

theorem isRelAlgebraicallyOpen_iff_forall_isConvexFace {K : Set V} (hK : Convex ℝ K)
    (hne : K.Nonempty) : IsRelAlgebraicallyOpen K ↔ ∀ F, Set.IsConvexFace K F ↔ F = ∅ ∨ F = K :=
  (isRelAlgebraicallyOpen_tfae hK hne).out 1 3

theorem forall_isDFace_iff_forall_isConvexFace {K : Set V} (hK : Convex ℝ K)
    (hne : K.Nonempty) :
    (∀ F, IsDFace K F ↔ F = ∅ ∨ F = K) ↔ ∀ F, Set.IsConvexFace K F ↔ F = ∅ ∨ F = K :=
  (isRelAlgebraicallyOpen_tfae hK hne).out 2 3

end FaceGeneratorsAndDubins

end Papers.arxiv_2404_00832
