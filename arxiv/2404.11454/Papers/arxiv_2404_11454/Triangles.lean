module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Panna Gehér, Arsenii Sagdeev, Géza Tóth,
   "Canonical theorems in geometric Ramsey theory", arXiv:2404.11454,
   https://arxiv.org/abs/2404.11454, DOI: https://doi.org/10.5070/c65465673. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.GeometricRamsey
public import PaperLib.Geometry.Euclidean.RotationTransitivity
public import PaperLib.Geometry.Euclidean.TriangleRamsey

import Mathlib.Topology.Order.IntermediateValue

/-!
# Canonical Ramsey Theory for Triangles in $\mathbb{R}^3$

Formalization of Section 2.1 (`Triangles -- proof of Theorem 2`) and Part 1 of Cheng--Xu's
triangle theorem of
Panna Gehér, Arsenii Sagdeev, and Géza Tóth, *Canonical theorems in geometric Ramsey theory*
(`arXiv:2404.11454`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_11454.exists_orthonormal_frame`,
  `Papers.arxiv_2404_11454.norm_sq_orthonormal_comb`,
  `Papers.arxiv_2404_11454.exists_diff_color_pair_of_dist`: orthonormal frame extension,
  Pythagorean norm expansion, and bichromatic fixed-distance pair existence in $\mathbb{R}^3$.
* `Papers.arxiv_2404_11454.IsGoodPair`, `Papers.arxiv_2404_11454.IsExtension`: good pairs of
  points at distance $c$ and four-point simplex extensions with faces congruent to $T$.
* `Papers.arxiv_2404_11454.isGoodPair_of_isExtension`: Claim 1, preservation
  of good pairs under simplex extensions when $T$ has no monochromatic or rainbow copy.
* `Papers.arxiv_2404_11454.exists_extension_of_isGoodPair`,
  `Papers.arxiv_2404_11454.exists_extension_and_skew`: Claim 2,
  existence of an extension $(C, D)$ of any good pair (and any distance-$c$ pair $(A, B)$) with
  $AB$ and $CD$ skew.
* `skew_rotation_invariant_eq_empty_or_univ`: Lemma 1, orbit dichotomy for subsets of
  $\mathbb{R}^3$ invariant under rotations
  about two skew lines.
* `Papers.arxiv_2404_11454.ExtensionClosure`, `Papers.arxiv_2404_11454.extensionVertexSet`:
  inductive extension closure and its vertex set invariant under skew-line rotations.
* `Papers.arxiv_2404_11454.egmrss_triangle_twoColorRamsey_finThree`,
  `Papers.arxiv_2404_11454.egmrss_affineTriangle_twoColorRamsey_finThree`: Theorem 8 of
  `[EGMRSS1]` ($\mathbb{R}^3 \xrightarrow{2} T$ for every non-collinear triangle $T$, including
  acute, right, and obtuse triangles).
* `Papers.arxiv_2404_11454.acuteTriangle_canonical_ramsey_finThree`,
  `acuteTriangle_canonical_ramsey_finThree_of_dim`: Theorem 2, $\mathbb{R}^3 \to_{\mathbf{MR}}
  T$ for every acute triangle $T$
  in $\mathbb{R}^3$ and in arbitrary ambient dimension $\mathbb{R}^d$.
* `Papers.arxiv_2404_11454.acuteTriangle_canonical_ramsey_exists_dim`: Cheng--Xu Theorem 1,
  Part 1 for acute triangles in $\mathbb{R}^d$.
* `Papers.arxiv_2404_11454.acuteTriangle_canonical_ramsey_finThree_witness`: concrete
  intended-domain witness instantiating Theorem 2 on $\{(0, 0, 0), (2, 0, 0), (1, 2, 0)\}$.

## Source correspondence

Corresponds to Sections 1 and 2.1 of `arXiv:2404.11454`
(`geher_sagdeev_toth_canonical_theorems_in_geometric_ramsey_theory.tex`):
* `\label{goodpair}`: `Papers.arxiv_2404_11454.isGoodPair_of_isExtension`.
* Claim 2 + `\label{fig_extension}`: `Papers.arxiv_2404_11454.exists_extension_of_isGoodPair`,
  `Papers.arxiv_2404_11454.exists_extension_and_skew`.
* `\label{rotations}`: `Papers.arxiv_2404_11454.skew_rotation_invariant_eq_empty_or_univ`.
* Theorem (Theorem 8 in `[EGMRSS1]`):
  `Papers.arxiv_2404_11454.egmrss_triangle_twoColorRamsey_finThree`,
  `Papers.arxiv_2404_11454.egmrss_affineTriangle_twoColorRamsey_finThree`.
* `\label{theorem_triangle}`: `Papers.arxiv_2404_11454.acuteTriangle_canonical_ramsey_finThree`,
  `Papers.arxiv_2404_11454.acuteTriangle_canonical_ramsey_finThree_of_dim`.
* `\label{th_CX1}` (Part 1): `Papers.arxiv_2404_11454.acuteTriangle_canonical_ramsey_exists_dim`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2404_11454

open Set
open scoped RealInnerProductSpace

/-! ### 1. Euclidean Frame and Distance-Chain Helpers -/

section EuclideanHelpers

private lemma exists_unit_orth (u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1) :
    ∃ v : EuclideanSpace ℝ (Fin 3), ‖v‖ = 1 ∧ ⟪u, v⟫ = 0 := by
  have hu_ne : u ≠ 0 := fun h ↦ by rw [h, norm_zero] at hu; norm_num at hu
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have hrank : Module.finrank ℝ (ℝ ∙ u)ᗮ = 2 :=
    Submodule.finrank_orthogonal_span_singleton hu_ne
  have hne : (ℝ ∙ u)ᗮ ≠ ⊥ := fun hb ↦ by rw [hb, finrank_bot] at hrank; omega
  obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨(‖v₀‖)⁻¹ • v₀, ?_, ?_⟩
  · simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀_ne)]
  · exact (Submodule.smul_mem _ (‖v₀‖)⁻¹ hv₀_mem) u (Submodule.mem_span_singleton_self u)

/-- Every unit vector `u` in $\mathbb{R}^3$ extends to an orthonormal frame `(u, e₁, e₂)`. -/
theorem exists_orthonormal_frame (u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1) :
    ∃ e₁ e₂ : EuclideanSpace ℝ (Fin 3),
      ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪u, e₁⟫ = 0 ∧ ⟪u, e₂⟫ = 0 ∧ ⟪e₁, e₂⟫ = 0 := by
  obtain ⟨e₁, he₁, hue₁⟩ := exists_unit_orth u hu
  refine ⟨e₁, u.cross e₁, he₁, ?_, hue₁, EuclideanSpace.inner_self_cross u e₁,
    EuclideanSpace.inner_cross_self u e₁⟩
  have hsq : ‖u.cross e₁‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_cross, hu, he₁, hue₁]; ring
  nlinarith [norm_nonneg (u.cross e₁)]

/-- Squared norm of a linear combination of three pairwise orthogonal unit vectors in
$\mathbb{R}^3$. -/
theorem norm_sq_orthonormal_comb {u e₁ e₂ : EuclideanSpace ℝ (Fin 3)}
    (hu : ‖u‖ = 1) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (hue₁ : ⟪u, e₁⟫ = 0) (hue₂ : ⟪u, e₂⟫ = 0) (he₁₂ : ⟪e₁, e₂⟫ = 0)
    (α β γ : ℝ) :
    ‖α • u + β • e₁ + γ • e₂‖ ^ 2 = α ^ 2 + β ^ 2 + γ ^ 2 := by
  have he₁u : ⟪e₁, u⟫ = 0 := by rw [real_inner_comm]; exact hue₁
  have he₂u : ⟪e₂, u⟫ = 0 := by rw [real_inner_comm]; exact hue₂
  have he₂₁ : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact he₁₂
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have h11 : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
  have h22 : ⟪e₂, e₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₂, one_pow]
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    huu, h11, h22, hue₁, hue₂, he₁₂, he₁u, he₂u, he₂₁]
  ring

private lemma inner_orthonormal_comb_mid {u e₁ e₂ : EuclideanSpace ℝ (Fin 3)}
    (he₁ : ‖e₁‖ = 1) (hue₁ : ⟪u, e₁⟫ = 0) (he₁₂ : ⟪e₁, e₂⟫ = 0) (α β γ : ℝ) :
    ⟪α • u + β • e₁ + γ • e₂, e₁⟫ = β := by
  have he₂₁ : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact he₁₂
  have h11 : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
  simp only [inner_add_left, real_inner_smul_left, hue₁, h11, he₂₁]
  ring

private lemma inner_orthonormal_comb_right {u e₁ e₂ : EuclideanSpace ℝ (Fin 3)}
    (he₂ : ‖e₂‖ = 1) (hue₂ : ⟪u, e₂⟫ = 0) (he₁₂ : ⟪e₁, e₂⟫ = 0) (α β γ : ℝ) :
    ⟪α • u + β • e₁ + γ • e₂, e₂⟫ = γ := by
  have h22 : ⟪e₂, e₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₂, one_pow]
  simp only [inner_add_left, real_inner_smul_left, hue₂, he₁₂, h22]
  ring

/-- In any coloring of $\mathbb{R}^3$ assigning distinct colors to `Y₁` and `Y₂`, for every
`d > 0` there exist two points at distance `d` of distinct colors. -/
theorem exists_diff_color_pair_of_dist {d : ℝ} (hd : 0 < d) {κ : Type*}
    (col : EuclideanSpace ℝ (Fin 3) → κ) {Y₁ Y₂ : EuclideanSpace ℝ (Fin 3)}
    (hcol : col Y₁ ≠ col Y₂) :
    ∃ A B : EuclideanSpace ℝ (Fin 3), dist A B = d ∧ col A ≠ col B := by
  have hstep : ∀ U V : EuclideanSpace ℝ (Fin 3), 0 < dist U V → dist U V ≤ d →
      col U ≠ col V → ∃ A B : EuclideanSpace ℝ (Fin 3), dist A B = d ∧ col A ≠ col B := by
    intro U V hpos hle hUV
    set r := dist U V
    let e₀ := r⁻¹ • (V - U)
    have he₀ : ‖e₀‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), ← dist_eq_norm, dist_comm]
      exact inv_mul_cancel₀ hpos.ne'
    obtain ⟨e₁, he₁, he₀₁⟩ := exists_unit_orth e₀ he₀
    set h := Real.sqrt (d ^ 2 - (r / 2) ^ 2)
    have hh2 : h ^ 2 = d ^ 2 - (r / 2) ^ 2 := Real.sq_sqrt (by nlinarith)
    let M : EuclideanSpace ℝ (Fin 3) := U + (r / 2) • e₀ + h • e₁
    have h10 : ⟪e₁, e₀⟫ = 0 := by rw [real_inner_comm]; exact he₀₁
    have h00 : ⟪e₀, e₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₀, one_pow]
    have h11 : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
    have hdUM : dist U M = d := (sq_eq_sq₀ dist_nonneg hd.le).mp (by
      rw [dist_eq_norm, show U - M = (-(r / 2)) • e₀ + (-h) • e₁ by simp [M]; module,
        ← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        h00, h11, he₀₁, h10]
      linarith [hh2])
    have hVU_eq : V - U = r • e₀ := by
      simp only [e₀, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    have hdVM : dist V M = d := (sq_eq_sq₀ dist_nonneg hd.le).mp (by
      rw [dist_eq_norm,
        show V - M = (V - U) - ((r / 2) • e₀ + h • e₁) by simp [M]; abel,
        hVU_eq, show r • e₀ - ((r / 2) • e₀ + h • e₁) = (r / 2) • e₀ + (-h) • e₁ by module,
        ← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        h00, h11, he₀₁, h10]
      linarith [hh2])
    by_cases hUM : col U = col M
    · exact ⟨M, V, (dist_comm M V).trans hdVM, fun hMV ↦ hUV (hUM.trans hMV)⟩
    · exact ⟨U, M, hdUM, hUM⟩
  have hY : Y₁ ≠ Y₂ := fun h ↦ hcol (congrArg col h)
  obtain ⟨k, hk⟩ := exists_nat_gt (dist Y₁ Y₂ / d)
  let m : ℕ := k + 1
  have hm_pos : (0 : ℝ) < m := by positivity
  let pts : ℕ → EuclideanSpace ℝ (Fin 3) := fun i ↦ Y₁ + ((i : ℝ) / (m : ℝ)) • (Y₂ - Y₁)
  have hex_idx : ∃ i < m, col (pts i) ≠ col (pts (i + 1)) := by
    by_contra hall; push Not at hall
    have hchain : ∀ i ≤ m, col (pts i) = col Y₁ := fun i hi ↦ by
      induction i with
      | zero => simp [pts]
      | succ i ih =>
        exact (hall i (Nat.lt_of_succ_le hi)).symm.trans (ih (Nat.le_of_succ_le hi))
    have hlast : pts m = Y₂ := by simp [pts]
    exact hcol ((hchain m le_rfl).symm.trans (congrArg col hlast))
  obtain ⟨i, _, hi_col⟩ := hex_idx
  have hstep_dist : dist (pts i) (pts (i + 1)) = dist Y₁ Y₂ / (m : ℝ) := by
    have hdiff : pts i - pts (i + 1) = (-(1 / (m : ℝ))) • (Y₂ - Y₁) := by
      simp only [pts, Nat.cast_add, Nat.cast_one]; module
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (by positivity), ← dist_eq_norm, dist_comm, one_div]; ring
  have hle_d : dist (pts i) (pts (i + 1)) ≤ d := by
    rw [hstep_dist]
    have hlt : dist Y₁ Y₂ < (k : ℝ) * d := (div_lt_iff₀ hd).mp hk
    exact (div_le_iff₀ hm_pos).mpr (by dsimp [m]; push_cast; nlinarith)
  exact hstep (pts i) (pts (i + 1))
    (by rw [hstep_dist]; exact div_pos (dist_pos.mpr hY) hm_pos) hle_d hi_col

end EuclideanHelpers

/-! ### 2. Good Pairs, Extensions, and Claim 1 -/

section GoodPairsAndExtensions

/-- A pair `(X, Y)` in $\mathbb{R}^3$ is a **good pair** (with respect to distance `c`, coloring
`col`, and distinct colors `r₀ ≠ b₀`) if `dist X Y = c` and one of `X, Y` has color `r₀` while the
other has color `b₀`. -/
def IsGoodPair {κ : Type*} (col : EuclideanSpace ℝ (Fin 3) → κ) (c : ℝ) (r₀ b₀ : κ)
    (X Y : EuclideanSpace ℝ (Fin 3)) : Prop :=
  dist X Y = c ∧ ((col X = r₀ ∧ col Y = b₀) ∨ (col X = b₀ ∧ col Y = r₀))

/-- Definitional unfolding of `IsGoodPair`. -/
theorem isGoodPair_def {κ : Type*} (col : EuclideanSpace ℝ (Fin 3) → κ) (c : ℝ) (r₀ b₀ : κ)
    (X Y : EuclideanSpace ℝ (Fin 3)) :
    IsGoodPair col c r₀ b₀ X Y =
      (dist X Y = c ∧ ((col X = r₀ ∧ col Y = b₀) ∨ (col X = b₀ ∧ col Y = r₀))) := by rfl

/-- Equivalence unfolding of `IsGoodPair`. -/
@[simp, grind =]
theorem isGoodPair_iff {κ : Type*} {col : EuclideanSpace ℝ (Fin 3) → κ} {c : ℝ} {r₀ b₀ : κ}
    {X Y : EuclideanSpace ℝ (Fin 3)} :
    IsGoodPair col c r₀ b₀ X Y ↔
      dist X Y = c ∧ ((col X = r₀ ∧ col Y = b₀) ∨ (col X = b₀ ∧ col Y = r₀)) := Iff.rfl

/-- Symmetry of `IsGoodPair` under swapping the two points. -/
theorem IsGoodPair.symm {κ : Type*} {col : EuclideanSpace ℝ (Fin 3) → κ} {c : ℝ} {r₀ b₀ : κ}
    {X Y : EuclideanSpace ℝ (Fin 3)} (h : IsGoodPair col c r₀ b₀ X Y) :
    IsGoodPair col c r₀ b₀ Y X :=
  ⟨(dist_comm Y X).trans h.1,
    h.2.elim (fun h1 ↦ Or.inr ⟨h1.2, h1.1⟩) (fun h2 ↦ Or.inl ⟨h2.2, h2.1⟩)⟩

/-- Symmetry of `IsGoodPair` under swapping the two reference colors. -/
theorem IsGoodPair.comm_colors {κ : Type*} {col : EuclideanSpace ℝ (Fin 3) → κ} {c : ℝ}
    {r₀ b₀ : κ} {X Y : EuclideanSpace ℝ (Fin 3)} (h : IsGoodPair col c r₀ b₀ X Y) :
    IsGoodPair col c b₀ r₀ X Y :=
  ⟨h.1, h.2.symm⟩

/-- Left endpoint color membership for a good pair. -/
theorem IsGoodPair.col_left_mem {κ : Type*} {col : EuclideanSpace ℝ (Fin 3) → κ} {c : ℝ}
    {r₀ b₀ : κ} {X Y : EuclideanSpace ℝ (Fin 3)} (h : IsGoodPair col c r₀ b₀ X Y) :
    col X = r₀ ∨ col X = b₀ :=
  h.2.elim (fun h1 ↦ Or.inl h1.1) (fun h2 ↦ Or.inr h2.1)

/-- Right endpoint color membership for a good pair. -/
theorem IsGoodPair.col_right_mem {κ : Type*} {col : EuclideanSpace ℝ (Fin 3) → κ} {c : ℝ}
    {r₀ b₀ : κ} {X Y : EuclideanSpace ℝ (Fin 3)} (h : IsGoodPair col c r₀ b₀ X Y) :
    col Y = r₀ ∨ col Y = b₀ :=
  h.symm.col_left_mem

/-- A pair `(U, V)` in $\mathbb{R}^3$ is an **extension** of `(X, Y)` with respect to side lengths
`(a, b, c)` if `|XY| = |UV| = c`, `|XU| = |YV| = b`, and `|XV| = |YU| = a`. -/
def IsExtension (a b c : ℝ) (X Y U V : EuclideanSpace ℝ (Fin 3)) : Prop :=
  dist X Y = c ∧ dist U V = c ∧ dist X U = b ∧ dist Y V = b ∧ dist X V = a ∧ dist Y U = a

/-- Definitional unfolding of `IsExtension`. -/
theorem isExtension_def (a b c : ℝ) (X Y U V : EuclideanSpace ℝ (Fin 3)) :
    IsExtension a b c X Y U V =
      (dist X Y = c ∧ dist U V = c ∧ dist X U = b ∧ dist Y V = b ∧
        dist X V = a ∧ dist Y U = a) := by rfl

/-- Equivalence unfolding of `IsExtension`. -/
@[simp, grind =]
theorem isExtension_iff {a b c : ℝ} {X Y U V : EuclideanSpace ℝ (Fin 3)} :
    IsExtension a b c X Y U V ↔
      dist X Y = c ∧ dist U V = c ∧ dist X U = b ∧ dist Y V = b ∧
        dist X V = a ∧ dist Y U = a := Iff.rfl

/-- Symmetry of `IsExtension`. -/
theorem IsExtension.symm {a b c : ℝ} {X Y U V : EuclideanSpace ℝ (Fin 3)}
    (h : IsExtension a b c X Y U V) : IsExtension a b c U V X Y :=
  ⟨h.2.1, h.1, (dist_comm U X).trans h.2.2.1, (dist_comm V Y).trans h.2.2.2.1,
    (dist_comm U Y).trans h.2.2.2.2.2, (dist_comm V X).trans h.2.2.2.2.1⟩

/-- Every isometry of $\mathbb{R}^3$ preserves `IsExtension`. -/
theorem IsExtension.isometry {a b c : ℝ} {X Y U V : EuclideanSpace ℝ (Fin 3)}
    (h : IsExtension a b c X Y U V) {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hg : Isometry g) : IsExtension a b c (g X) (g Y) (g U) (g V) :=
  ⟨(hg.dist_eq X Y).trans h.1, (hg.dist_eq U V).trans h.2.1,
    (hg.dist_eq X U).trans h.2.2.1, (hg.dist_eq Y V).trans h.2.2.2.1,
    (hg.dist_eq X V).trans h.2.2.2.2.1, (hg.dist_eq Y U).trans h.2.2.2.2.2⟩

private lemma isGoodPair_of_isExtension_aux {κ : Type*} {p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 3)}
    (hp₀₁ : p₀ ≠ p₁) (hp₀₂ : p₀ ≠ p₂) (hp₁₂ : p₁ ≠ p₂)
    {col : EuclideanSpace ℝ (Fin 3) → κ} {r₀ b₀ : κ} (hrb : r₀ ≠ b₀)
    (hno_mono : ∀ T' : Set (EuclideanSpace ℝ (Fin 3)),
      Metric.IsIsometricCopy {p₀, p₁, p₂} T' → ¬ Metric.IsMonoSet col T')
    (hno_rain : ∀ T' : Set (EuclideanSpace ℝ (Fin 3)),
      Metric.IsIsometricCopy {p₀, p₁, p₂} T' → ¬ Metric.IsRainbowSet col T')
    {X Y U V : EuclideanSpace ℝ (Fin 3)} (hXr : col X = r₀) (hYb : col Y = b₀)
    (hext : IsExtension (dist p₁ p₂) (dist p₀ p₂) (dist p₀ p₁) X Y U V) :
    IsGoodPair col (dist p₀ p₁) r₀ b₀ U V := by
  obtain ⟨hXY, hUV, hXU, hYV, hXV, hYU⟩ := hext
  have hnot_rain_triple : ∀ {c₁ c₂ : κ}, c₁ ≠ c₂ → ∀ q₀ q₁ q₂ : EuclideanSpace ℝ (Fin 3),
      dist q₀ q₁ = dist p₀ p₁ → dist q₀ q₂ = dist p₀ p₂ → dist q₁ q₂ = dist p₁ p₂ →
      col q₀ = c₁ → col q₁ = c₂ → col q₂ = c₁ ∨ col q₂ = c₂ := by
    intro c₁ c₂ hc q₀ q₁ q₂ h01 h02 h12 hq₀ hq₁
    by_contra hneither; push Not at hneither
    apply hno_rain {q₀, q₁, q₂}
      (Metric.isIsometricCopy_triple_of_dist_eq hp₀₁ hp₀₂ hp₁₂ h01.symm h02.symm h12.symm)
    intro x hx y hy hxy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · rfl
    · exact absurd (hq₀.symm.trans (hxy.trans hq₁)) hc
    · exact absurd (hxy.symm.trans hq₀) hneither.1
    · exact absurd (hq₀.symm.trans (hxy.symm.trans hq₁)) hc
    · rfl
    · exact absurd (hxy.symm.trans hq₁) hneither.2
    · exact absurd (hxy.trans hq₀) hneither.1
    · exact absurd (hxy.trans hq₁) hneither.2
    · rfl
  have hnot_mono_triple : ∀ q₀ q₁ q₂ : EuclideanSpace ℝ (Fin 3),
      dist q₀ q₁ = dist p₀ p₁ → dist q₀ q₂ = dist p₀ p₂ → dist q₁ q₂ = dist p₁ p₂ →
      col q₀ = col q₁ → col q₀ ≠ col q₂ := by
    intro q₀ q₁ q₂ h01 h02 h12 h01_col h02_col
    exact hno_mono {q₀, q₁, q₂}
      (Metric.isIsometricCopy_triple_of_dist_eq hp₀₁ hp₀₂ hp₁₂ h01.symm h02.symm h12.symm)
      ⟨col q₀, fun z hz ↦ by
        rcases hz with rfl | rfl | rfl
        · rfl
        · exact h01_col.symm
        · exact h02_col.symm⟩
  have hU_mem : col U = r₀ ∨ col U = b₀ :=
    hnot_rain_triple hrb X Y U hXY hXU hYU hXr hYb
  have hV_mem : col V = r₀ ∨ col V = b₀ :=
    (hnot_rain_triple hrb.symm Y X V ((dist_comm Y X).trans hXY) hYV hXV hYb hXr).symm
  refine ⟨hUV, ?_⟩
  rcases hU_mem with hUr | hUb <;> rcases hV_mem with hVr | hVb
  · exact absurd (hUr.trans hXr.symm) (hnot_mono_triple U V X hUV ((dist_comm U X).trans hXU)
      ((dist_comm V X).trans hXV) (hUr.trans hVr.symm))
  · exact Or.inl ⟨hUr, hVb⟩
  · exact Or.inr ⟨hUb, hVr⟩
  · exact absurd (hVb.trans hYb.symm) (hnot_mono_triple V U Y ((dist_comm V U).trans hUV)
      ((dist_comm V Y).trans hYV) ((dist_comm U Y).trans hYU) (hVb.trans hUb.symm))

/-- Good-pair preservation under simplex extension: if a coloring of
$\mathbb{R}^3$ admits neither a monochromatic nor a rainbow isometric copy of
$T = \{p_0, p_1, p_2\}$, $(X, Y)$ is a good pair, and $(U, V)$ is an extension of $(X, Y)$,
then $(U, V)$ is also a good pair. -/
theorem isGoodPair_of_isExtension {κ : Type*} {p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 3)}
    (hp₀₁ : p₀ ≠ p₁) (hp₀₂ : p₀ ≠ p₂) (hp₁₂ : p₁ ≠ p₂)
    {col : EuclideanSpace ℝ (Fin 3) → κ} {r₀ b₀ : κ} (hrb : r₀ ≠ b₀)
    (hno_mono : ∀ T' : Set (EuclideanSpace ℝ (Fin 3)),
      Metric.IsIsometricCopy {p₀, p₁, p₂} T' → ¬ Metric.IsMonoSet col T')
    (hno_rain : ∀ T' : Set (EuclideanSpace ℝ (Fin 3)),
      Metric.IsIsometricCopy {p₀, p₁, p₂} T' → ¬ Metric.IsRainbowSet col T')
    {X Y U V : EuclideanSpace ℝ (Fin 3)}
    (hXY : IsGoodPair col (dist p₀ p₁) r₀ b₀ X Y)
    (hext : IsExtension (dist p₁ p₂) (dist p₀ p₂) (dist p₀ p₁) X Y U V) :
    IsGoodPair col (dist p₀ p₁) r₀ b₀ U V := by
  rcases hXY.2 with ⟨hXr, hYb⟩ | ⟨hXb, hYr⟩
  · exact isGoodPair_of_isExtension_aux hp₀₁ hp₀₂ hp₁₂ hrb hno_mono hno_rain hXr hYb hext
  · exact (isGoodPair_of_isExtension_aux hp₀₁ hp₀₂ hp₁₂ hrb.symm hno_mono hno_rain hXb hYr
      hext).comm_colors

end GoodPairsAndExtensions

/-! ### 3. Geometric Circle Construction and Claim 2 -/

section CircleExtension

/-- Skew simplex extension existence: for every acute triangle
$\{p_0, p_1, p_2\} \subset \mathbb{R}^3$ with side lengths $c = |p_0 p_1|$, $b = |p_0 p_2|$,
$a = |p_1 p_2|$ and every pair $(A, B)$ at distance $c$, there exists an extension $(C, D)$ of
$(A, B)$ such that the lines $AB$ and $CD$ are skew. -/
theorem exists_extension_and_skew {p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 3)}
    (hT : EuclideanSpace.IsAcuteTriangle p₀ p₁ p₂)
    {A B : EuclideanSpace ℝ (Fin 3)} (hAB : dist A B = dist p₀ p₁) :
    ∃ C D : EuclideanSpace ℝ (Fin 3),
      IsExtension (dist p₁ p₂) (dist p₀ p₂) (dist p₀ p₁) A B C D ∧
      EuclideanGeometry.AreSkewLines
        (AffineSubspace.mk' A (ℝ ∙ (B - A)))
        (AffineSubspace.mk' C (ℝ ∙ (D - C))) := by
  obtain ⟨hp₀₁, hp₀₂, hp₁₂⟩ := hT.pairwise_ne
  set a : ℝ := dist p₁ p₂
  set b : ℝ := dist p₀ p₂
  set c : ℝ := dist p₀ p₁
  have ha_pos : 0 < a := dist_pos.mpr hp₁₂
  have hb_pos : 0 < b := dist_pos.mpr hp₀₂
  have hc_pos : 0 < c := dist_pos.mpr hp₀₁
  have hA0 : 0 < b ^ 2 + c ^ 2 - a ^ 2 := by
    simpa only [a, b, c, dist_eq_norm, add_comm] using
      (EuclideanSpace.hasAcuteAngleAt_iff_norm_sq_pos p₀ p₁ p₂).mp hT.1
  have hB0 : 0 < a ^ 2 + c ^ 2 - b ^ 2 := by
    simpa only [a, b, c, dist_eq_norm, norm_sub_rev p₁ p₀, add_comm] using
      (EuclideanSpace.hasAcuteAngleAt_iff_norm_sq_pos p₁ p₀ p₂).mp hT.2.1
  have hC0 : 0 < a ^ 2 + b ^ 2 - c ^ 2 := by
    simpa only [a, b, c, dist_eq_norm, norm_sub_rev p₂ p₀, norm_sub_rev p₂ p₁, add_comm] using
      (EuclideanSpace.hasAcuteAngleAt_iff_norm_sq_pos p₂ p₀ p₁).mp hT.2.2
  let u : EuclideanSpace ℝ (Fin 3) := c⁻¹ • (B - A)
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le), ← dist_eq_norm, dist_comm,
      hAB, inv_mul_cancel₀ hc_pos.ne']
  have hBA_eq : B - A = c • u := by
    simp only [u, smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]
  obtain ⟨e₁, e₂, he₁, he₂, hue₁, hue₂, he₁₂⟩ := exists_orthonormal_frame u hu
  have hnorm := norm_sq_orthonormal_comb hu he₁ he₂ hue₁ hue₂ he₁₂
  have hinner_e₁ := inner_orthonormal_comb_mid he₁ hue₁ he₁₂
  have hinner_e₂ := inner_orthonormal_comb_right he₂ hue₂ he₁₂
  set t₁ : ℝ := (b ^ 2 + c ^ 2 - a ^ 2) / (2 * c)
  set t₂ : ℝ := (a ^ 2 + c ^ 2 - b ^ 2) / (2 * c)
  have ht₁_pos : 0 < t₁ := div_pos hA0 (by positivity)
  have ht₂_pos : 0 < t₂ := div_pos hB0 (by positivity)
  have ht_sum : t₁ + t₂ = c := by dsimp [t₁, t₂]; field_simp; ring
  have ht_diff_sq : (t₁ - t₂) ^ 2 < c ^ 2 := by
    have hcalc : c ^ 2 - (t₁ - t₂) ^ 2 = 4 * t₁ * t₂ := by rw [← ht_sum]; ring
    have h4 : 0 < 4 * t₁ * t₂ := by positivity
    linarith
  have hr_sq_pos : 0 < b ^ 2 - t₁ ^ 2 := by
    have hid : 4 * c ^ 2 * (b ^ 2 - t₁ ^ 2) =
        (b ^ 2 + c ^ 2 - a ^ 2) * (a ^ 2 + c ^ 2 - b ^ 2) +
        (b ^ 2 + c ^ 2 - a ^ 2) * (a ^ 2 + b ^ 2 - c ^ 2) +
        (a ^ 2 + c ^ 2 - b ^ 2) * (a ^ 2 + b ^ 2 - c ^ 2) := by
      dsimp [t₁]; field_simp; ring
    have hpos : 0 < 4 * c ^ 2 * (b ^ 2 - t₁ ^ 2) := by rw [hid]; positivity
    have h4c2 : 0 < 4 * c ^ 2 := by positivity
    exact (mul_pos_iff_of_pos_left h4c2).mp hpos
  set r : ℝ := Real.sqrt (b ^ 2 - t₁ ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr_sq_pos
  have hr2_b : t₁ ^ 2 + r ^ 2 = b ^ 2 := by
    have hr2 : r ^ 2 = b ^ 2 - t₁ ^ 2 := Real.sq_sqrt hr_sq_pos.le
    linarith
  have hr2_a : t₂ ^ 2 + r ^ 2 = a ^ 2 := by
    have hdiff : t₂ ^ 2 - t₁ ^ 2 = a ^ 2 - b ^ 2 := by
      calc t₂ ^ 2 - t₁ ^ 2 = (t₂ + t₁) * (t₂ - t₁) := by ring
        _ = c * ((a ^ 2 - b ^ 2) / c) := by
            rw [add_comm t₂ t₁, ht_sum]; congr 1; dsimp [t₁, t₂]; field_simp; ring
        _ = a ^ 2 - b ^ 2 := mul_div_cancel₀ _ hc_pos.ne'
    linarith
  let C : EuclideanSpace ℝ (Fin 3) := A + t₁ • u + r • e₁
  let Dθ : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun θ ↦ A + t₂ • u + (r * Real.cos θ) • e₁ + (r * Real.sin θ) • e₂
  have hdAC : dist A C = b := (sq_eq_sq₀ dist_nonneg hb_pos.le).mp (by
    rw [dist_eq_norm,
      show A - C = (-t₁ : ℝ) • u + (-r : ℝ) • e₁ + (0 : ℝ) • e₂ by simp [C]; module,
      hnorm]; linarith [hr2_b])
  have hdBC : dist B C = a := (sq_eq_sq₀ dist_nonneg ha_pos.le).mp (by
    rw [dist_eq_norm, show B - C = (B - A) - (t₁ • u + r • e₁) by simp [C]; abel, hBA_eq,
      show c • u - (t₁ • u + r • e₁) = t₂ • u + (-r : ℝ) • e₁ + (0 : ℝ) • e₂ by
        rw [← ht_sum]; module,
      hnorm]; linarith [hr2_a])
  have hdAD : ∀ θ : ℝ, dist A (Dθ θ) = a := fun θ ↦ (sq_eq_sq₀ dist_nonneg ha_pos.le).mp (by
    rw [dist_eq_norm,
      show A - Dθ θ = (-t₂ : ℝ) • u + (-(r * Real.cos θ)) • e₁ + (-(r * Real.sin θ)) • e₂ by
        simp [Dθ]; module,
      hnorm]
    have hcs : (-(r * Real.cos θ)) ^ 2 + (-(r * Real.sin θ)) ^ 2 = r ^ 2 := by
      calc (-(r * Real.cos θ)) ^ 2 + (-(r * Real.sin θ)) ^ 2
          = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    linarith [hr2_a])
  have hdBD : ∀ θ : ℝ, dist B (Dθ θ) = b := fun θ ↦ (sq_eq_sq₀ dist_nonneg hb_pos.le).mp (by
    rw [dist_eq_norm,
      show B - Dθ θ = (B - A) - (t₂ • u + (r * Real.cos θ) • e₁ + (r * Real.sin θ) • e₂) by
        simp [Dθ]; abel,
      hBA_eq,
      show c • u - (t₂ • u + (r * Real.cos θ) • e₁ + (r * Real.sin θ) • e₂) =
        t₁ • u + (-(r * Real.cos θ)) • e₁ + (-(r * Real.sin θ)) • e₂ by
        rw [← ht_sum]; module,
      hnorm]
    have hcs : (-(r * Real.cos θ)) ^ 2 + (-(r * Real.sin θ)) ^ 2 = r ^ 2 := by
      calc (-(r * Real.cos θ)) ^ 2 + (-(r * Real.sin θ)) ^ 2
          = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    linarith [hr2_b])
  have hdCD_sq : ∀ θ : ℝ, dist C (Dθ θ) ^ 2 = (t₁ - t₂) ^ 2 + 2 * r ^ 2 * (1 - Real.cos θ) :=
    fun θ ↦ by
      rw [dist_eq_norm,
        show C - Dθ θ = (t₁ - t₂) • u + (r * (1 - Real.cos θ)) • e₁ + (-(r * Real.sin θ)) • e₂ by
          simp [C, Dθ]; module,
        hnorm]
      calc (t₁ - t₂) ^ 2 + (r * (1 - Real.cos θ)) ^ 2 + (-(r * Real.sin θ)) ^ 2
          = (t₁ - t₂) ^ 2 + r ^ 2 * (1 - 2 * Real.cos θ + (Real.cos θ ^ 2 + Real.sin θ ^ 2)) := by
            ring
        _ = (t₁ - t₂) ^ 2 + 2 * r ^ 2 * (1 - Real.cos θ) := by
            rw [Real.cos_sq_add_sin_sq]; ring
  have hdCD_zero : dist C (Dθ 0) ≤ c := by
    have hsq : dist C (Dθ 0) ^ 2 ≤ c ^ 2 := by
      rw [hdCD_sq 0, Real.cos_zero]; linarith [ht_diff_sq]
    nlinarith [dist_nonneg (x := C) (y := Dθ 0)]
  have hdCD_pi_gt : c ^ 2 < dist C (Dθ Real.pi) ^ 2 := by
    rw [hdCD_sq Real.pi, Real.cos_pi]
    have h2ct1 : 2 * c * t₁ = b ^ 2 + c ^ 2 - a ^ 2 := by
      dsimp [t₁]; field_simp
    have hcalc : (t₁ - t₂) ^ 2 + 2 * r ^ 2 * (1 - -1) = c ^ 2 + 2 * (a ^ 2 + b ^ 2 - c ^ 2) := by
      calc (t₁ - t₂) ^ 2 + 2 * r ^ 2 * (1 - -1)
          = (t₁ + t₂) ^ 2 - 4 * t₁ * t₂ + 4 * r ^ 2 := by ring
        _ = c ^ 2 - 4 * t₁ * (c - t₁) + 4 * (b ^ 2 - t₁ ^ 2) := by
            rw [ht_sum, show t₂ = c - t₁ by linarith, show r ^ 2 = b ^ 2 - t₁ ^ 2 by linarith]
        _ = c ^ 2 + 4 * b ^ 2 - 2 * (2 * c * t₁) := by ring
        _ = c ^ 2 + 2 * (a ^ 2 + b ^ 2 - c ^ 2) := by rw [h2ct1]; ring
    linarith
  have hdCD_pi : c ≤ dist C (Dθ Real.pi) := by
    nlinarith [dist_nonneg (x := C) (y := Dθ Real.pi)]
  have hcont : Continuous (fun θ : ℝ ↦ dist C (Dθ θ)) := by
    refine Continuous.dist continuous_const ?_
    dsimp [Dθ]
    exact ((continuous_const.add ((continuous_const.mul Real.continuous_cos).smul
      continuous_const)).add ((continuous_const.mul Real.continuous_sin).smul continuous_const))
  obtain ⟨θ₀, _, hθ₀⟩ := intermediate_value_Icc Real.pi_nonneg hcont.continuousOn
    ⟨hdCD_zero, hdCD_pi⟩
  let D := Dθ θ₀
  have hdCD : dist C D = c := hθ₀
  have hcos_ne_neg_one : Real.cos θ₀ ≠ -1 := fun hcos ↦ by
    have h1 := hdCD_sq θ₀
    rw [hdCD, hcos] at h1
    have h2 := hdCD_pi_gt
    rw [hdCD_sq Real.pi, Real.cos_pi] at h2
    linarith
  have hBA_ne : B - A ≠ 0 := sub_ne_zero.mpr (dist_pos.mp (hAB ▸ hc_pos)).symm
  have hDC_ne : D - C ≠ 0 := sub_ne_zero.mpr (dist_pos.mp (hdCD ▸ hc_pos)).symm
  have hDC_eq : D - C = (t₂ - t₁) • u + (r * (Real.cos θ₀ - 1)) • e₁ + (r * Real.sin θ₀) • e₂ := by
    simp only [D, Dθ, C]; module
  refine ⟨C, D, ⟨hAB, hdCD, hdAC, hdBD θ₀, hdAD θ₀, hdBC⟩,
    EuclideanGeometry.isLine3D_mk'_span_singleton A hBA_ne,
    EuclideanGeometry.isLine3D_mk'_span_singleton C hDC_ne, ?_, ?_⟩
  · rw [Set.disjoint_left]; intro P hP1 hP2
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
      Submodule.mem_span_singleton] at hP1 hP2
    obtain ⟨s, hs⟩ := hP1
    obtain ⟨lam, hlam⟩ := hP2
    have hPA : P - A = (s * c) • u := by rw [← hs, hBA_eq, smul_smul]
    have hPC : P - C = lam • (D - C) := hlam.symm
    have hPA' : P - A = (C - A) + lam • (D - C) := by rw [← hPC]; abel
    have hCA : C - A = t₁ • u + r • e₁ := by simp [C]; abel
    have hcomb : (C - A) + lam • (D - C) =
        (t₁ + lam * (t₂ - t₁)) • u + (r * (1 + lam * (Real.cos θ₀ - 1))) • e₁ +
          (r * (lam * Real.sin θ₀)) • e₂ := by
      rw [hCA, hDC_eq]; module
    have h1_coord : ⟪P - A, e₁⟫ = 0 := by
      rw [hPA, real_inner_smul_left, hue₁, mul_zero]
    have h2_coord : ⟪P - A, e₂⟫ = 0 := by
      rw [hPA, real_inner_smul_left, hue₂, mul_zero]
    rw [hPA', hcomb, hinner_e₁] at h1_coord
    rw [hPA', hcomb, hinner_e₂] at h2_coord
    have hlam1 : 1 + lam * (Real.cos θ₀ - 1) = 0 :=
      (mul_eq_zero.mp h1_coord).resolve_left hr_pos.ne'
    have hlam2 : lam * Real.sin θ₀ = 0 :=
      (mul_eq_zero.mp h2_coord).resolve_left hr_pos.ne'
    have hlam_ne : lam ≠ 0 := fun h ↦ by simp [h] at hlam1
    have hsin0 : Real.sin θ₀ = 0 := (mul_eq_zero.mp hlam2).resolve_left hlam_ne
    have hcos_sq : Real.cos θ₀ ^ 2 = 1 := by
      have := Real.cos_sq_add_sin_sq θ₀; rw [hsin0] at this; linarith
    rcases sq_eq_one_iff.mp hcos_sq with hcos1 | hcos_neg1
    · rw [hcos1] at hlam1; norm_num at hlam1
    · exact hcos_ne_neg_one hcos_neg1
  · intro hdir
    have hDC_mem : D - C ∈ (AffineSubspace.mk' A (ℝ ∙ (B - A))).direction := by
      rw [hdir, AffineSubspace.direction_mk']; exact Submodule.mem_span_singleton_self _
    rw [AffineSubspace.direction_mk', Submodule.mem_span_singleton] at hDC_mem
    obtain ⟨s, hs⟩ := hDC_mem
    have h1_coord : ⟪D - C, e₁⟫ = 0 := by
      rw [← hs, hBA_eq, real_inner_smul_left, real_inner_smul_left, hue₁, mul_zero, mul_zero]
    rw [hDC_eq, hinner_e₁] at h1_coord
    have hcos1 : Real.cos θ₀ = 1 := by
      linarith [(mul_eq_zero.mp h1_coord).resolve_left hr_pos.ne']
    have h1 := hdCD_sq θ₀
    rw [hdCD, hcos1] at h1
    linarith [ht_diff_sq]

/-- **Claim 2** (Section 2.1): every good pair `(A, B)` for an acute
triangle $\{p_0, p_1, p_2\} \subset \mathbb{R}^3$ has an extension `(C, D)`. -/
theorem exists_extension_of_isGoodPair {κ : Type*} {p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 3)}
    (hT : EuclideanSpace.IsAcuteTriangle p₀ p₁ p₂)
    {col : EuclideanSpace ℝ (Fin 3) → κ} {r₀ b₀ : κ}
    {A B : EuclideanSpace ℝ (Fin 3)}
    (hAB : IsGoodPair col (dist p₀ p₁) r₀ b₀ A B) :
    ∃ C D : EuclideanSpace ℝ (Fin 3),
      IsExtension (dist p₁ p₂) (dist p₀ p₂) (dist p₀ p₁) A B C D :=
  let ⟨C, D, hext, _⟩ := exists_extension_and_skew hT hAB.1
  ⟨C, D, hext⟩

end CircleExtension

/-! ### 4. Skew-Line Rotation Invariance and Extension Closure -/

section ExtensionClosureSection

/-- Skew-line rotation orbit dichotomy: if $l_1, l_2 \subset \mathbb{R}^3$
are skew lines and $S \subseteq \mathbb{R}^3$ is invariant under rotations about $l_1$ and $l_2$,
then $S = \varnothing$ or $S = \mathbb{R}^3$. -/
theorem skew_rotation_invariant_eq_empty_or_univ
    {l₁ l₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))}
    (hskew : EuclideanGeometry.AreSkewLines l₁ l₂)
    {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS₁ : ∀ g ∈ EuclideanGeometry.lineRotationSubgroup l₁, ∀ x ∈ S, g x ∈ S)
    (hS₂ : ∀ g ∈ EuclideanGeometry.lineRotationSubgroup l₂, ∀ x ∈ S, g x ∈ S) :
    S = ∅ ∨ S = Set.univ :=
  EuclideanGeometry.eq_empty_or_univ_of_rotation_invariant_skew hskew hS₁ hS₂

/-- Inductive extension closure $S' \subseteq \mathbb{R}^3 \times \mathbb{R}^3$ generated from
`(A, B)` under the simplex extension relation `IsExtension a b c`. -/
inductive ExtensionClosure (a b c : ℝ) (A B : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → Prop
  | base : ExtensionClosure a b c A B (A, B)
  | step {X Y U V : EuclideanSpace ℝ (Fin 3)} :
      ExtensionClosure a b c A B (X, Y) → IsExtension a b c X Y U V →
        ExtensionClosure a b c A B (U, V)

/-- The set $S \subseteq \mathbb{R}^3$ of vertices appearing in at least one pair of
`ExtensionClosure a b c A B`. -/
def extensionVertexSet (a b c : ℝ) (A B : EuclideanSpace ℝ (Fin 3)) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {P | ∃ Q : EuclideanSpace ℝ (Fin 3),
    ExtensionClosure a b c A B (P, Q) ∨ ExtensionClosure a b c A B (Q, P)}

/-- Definitional unfolding of `extensionVertexSet`. -/
theorem extensionVertexSet_def (a b c : ℝ) (A B : EuclideanSpace ℝ (Fin 3)) :
    extensionVertexSet a b c A B =
      {P | ∃ Q : EuclideanSpace ℝ (Fin 3),
        ExtensionClosure a b c A B (P, Q) ∨ ExtensionClosure a b c A B (Q, P)} := by rfl

/-- Membership characterization for `extensionVertexSet`. -/
@[simp, grind =]
theorem mem_extensionVertexSet_iff {a b c : ℝ} {A B P : EuclideanSpace ℝ (Fin 3)} :
    P ∈ extensionVertexSet a b c A B ↔
      ∃ Q : EuclideanSpace ℝ (Fin 3),
        ExtensionClosure a b c A B (P, Q) ∨ ExtensionClosure a b c A B (Q, P) := Iff.rfl

private theorem left_mem_extensionVertexSet (a b c : ℝ) (A B : EuclideanSpace ℝ (Fin 3)) :
    A ∈ extensionVertexSet a b c A B :=
  ⟨B, Or.inl .base⟩

private theorem isGoodPair_of_mem_extensionClosure {κ : Type*} {p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 3)}
    (hp₀₁ : p₀ ≠ p₁) (hp₀₂ : p₀ ≠ p₂) (hp₁₂ : p₁ ≠ p₂)
    {col : EuclideanSpace ℝ (Fin 3) → κ} {r₀ b₀ : κ} (hrb : r₀ ≠ b₀)
    (hno_mono : ∀ T' : Set (EuclideanSpace ℝ (Fin 3)),
      Metric.IsIsometricCopy {p₀, p₁, p₂} T' → ¬ Metric.IsMonoSet col T')
    (hno_rain : ∀ T' : Set (EuclideanSpace ℝ (Fin 3)),
      Metric.IsIsometricCopy {p₀, p₁, p₂} T' → ¬ Metric.IsRainbowSet col T')
    {A B : EuclideanSpace ℝ (Fin 3)} (hAB : IsGoodPair col (dist p₀ p₁) r₀ b₀ A B)
    {p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hp : ExtensionClosure (dist p₁ p₂) (dist p₀ p₂) (dist p₀ p₁) A B p) :
    IsGoodPair col (dist p₀ p₁) r₀ b₀ p.1 p.2 := by
  induction hp with
  | base => exact hAB
  | step _ hext ih =>
    exact isGoodPair_of_isExtension hp₀₁ hp₀₂ hp₁₂ hrb hno_mono hno_rain ih hext

private theorem col_mem_of_mem_extensionVertexSet {κ : Type*} {p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 3)}
    (hp₀₁ : p₀ ≠ p₁) (hp₀₂ : p₀ ≠ p₂) (hp₁₂ : p₁ ≠ p₂)
    {col : EuclideanSpace ℝ (Fin 3) → κ} {r₀ b₀ : κ} (hrb : r₀ ≠ b₀)
    (hno_mono : ∀ T' : Set (EuclideanSpace ℝ (Fin 3)),
      Metric.IsIsometricCopy {p₀, p₁, p₂} T' → ¬ Metric.IsMonoSet col T')
    (hno_rain : ∀ T' : Set (EuclideanSpace ℝ (Fin 3)),
      Metric.IsIsometricCopy {p₀, p₁, p₂} T' → ¬ Metric.IsRainbowSet col T')
    {A B P : EuclideanSpace ℝ (Fin 3)} (hAB : IsGoodPair col (dist p₀ p₁) r₀ b₀ A B)
    (hP : P ∈ extensionVertexSet (dist p₁ p₂) (dist p₀ p₂) (dist p₀ p₁) A B) :
    col P = r₀ ∨ col P = b₀ := by
  rcases hP with ⟨Q, hPQ | hQP⟩
  · exact (isGoodPair_of_mem_extensionClosure hp₀₁ hp₀₂ hp₁₂ hrb hno_mono hno_rain hAB
      hPQ).col_left_mem
  · exact (isGoodPair_of_mem_extensionClosure hp₀₁ hp₀₂ hp₁₂ hrb hno_mono hno_rain hAB
      hQP).col_right_mem

private theorem extensionClosure_isometry_of_fix {a b c : ℝ} {A B : EuclideanSpace ℝ (Fin 3)}
    {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hg : Isometry g)
    (hgA : g A = A) (hgB : g B = B)
    {X Y : EuclideanSpace ℝ (Fin 3)} (h : ExtensionClosure a b c A B (X, Y)) :
    ExtensionClosure a b c A B (g X, g Y) := by
  generalize hp : (X, Y) = p at h
  induction h generalizing X Y with
  | base =>
    obtain ⟨rfl, rfl⟩ := hp
    rw [hgA, hgB]
    exact .base
  | step _ hext ih =>
    obtain ⟨rfl, rfl⟩ := hp
    exact .step (ih rfl) (hext.isometry hg)

private theorem extensionVertexSet_invariant_of_fix {a b c : ℝ} {A B : EuclideanSpace ℝ (Fin 3)}
    {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hg : Isometry g)
    (hgA : g A = A) (hgB : g B = B)
    {P : EuclideanSpace ℝ (Fin 3)} (hP : P ∈ extensionVertexSet a b c A B) :
    g P ∈ extensionVertexSet a b c A B := by
  rcases hP with ⟨Q, hPQ | hQP⟩
  · exact ⟨g Q, Or.inl (extensionClosure_isometry_of_fix hg hgA hgB hPQ)⟩
  · exact ⟨g Q, Or.inr (extensionClosure_isometry_of_fix hg hgA hgB hQP)⟩

private theorem extensionClosure_trans {a b c : ℝ} {A B C D : EuclideanSpace ℝ (Fin 3)}
    (hCD : ExtensionClosure a b c A B (C, D))
    {p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hp : ExtensionClosure a b c C D p) :
    ExtensionClosure a b c A B p := by
  induction hp with
  | base => exact hCD
  | step _ hext ih => exact .step ih hext

private theorem extensionVertexSet_eq_of_isExtension {a b c : ℝ}
    {A B C D : EuclideanSpace ℝ (Fin 3)} (hABCD : IsExtension a b c A B C D) :
    extensionVertexSet a b c A B = extensionVertexSet a b c C D := by
  have h1 : ExtensionClosure a b c A B (C, D) := .step .base hABCD
  have h2 : ExtensionClosure a b c C D (A, B) := .step .base hABCD.symm
  ext P; constructor
  · rintro ⟨Q, hPQ | hQP⟩
    · exact ⟨Q, Or.inl (extensionClosure_trans h2 hPQ)⟩
    · exact ⟨Q, Or.inr (extensionClosure_trans h2 hQP)⟩
  · rintro ⟨Q, hPQ | hQP⟩
    · exact ⟨Q, Or.inl (extensionClosure_trans h1 hPQ)⟩
    · exact ⟨Q, Or.inr (extensionClosure_trans h1 hQP)⟩

private theorem extensionVertexSet_invariant_lineRotationSubgroup {a b c : ℝ}
    {A B C D : EuclideanSpace ℝ (Fin 3)} (hABCD : IsExtension a b c A B C D) :
    (∀ g ∈ EuclideanGeometry.lineRotationSubgroup (AffineSubspace.mk' A (ℝ ∙ (B - A))),
      ∀ P ∈ extensionVertexSet a b c A B, g P ∈ extensionVertexSet a b c A B) ∧
    (∀ g ∈ EuclideanGeometry.lineRotationSubgroup (AffineSubspace.mk' C (ℝ ∙ (D - C))),
      ∀ P ∈ extensionVertexSet a b c A B, g P ∈ extensionVertexSet a b c A B) := by
  have hfix : ∀ X Y : EuclideanSpace ℝ (Fin 3),
      ∀ g ∈ EuclideanGeometry.lineRotationSubgroup (AffineSubspace.mk' X (ℝ ∙ (Y - X))),
      g X = X ∧ g Y = Y := by
    intro X Y g hg
    rw [EuclideanGeometry.mem_lineRotationSubgroup_iff, EuclideanGeometry.isRotationAbout_iff]
      at hg
    refine ⟨hg.2 X (AffineSubspace.self_mem_mk' X _), hg.2 Y ?_⟩
    rw [AffineSubspace.mem_mk', vsub_eq_sub]
    exact Submodule.mem_span_singleton_self (Y - X)
  refine ⟨fun g hg P hP ↦ ?_, fun g hg P hP ↦ ?_⟩
  · obtain ⟨hgA, hgB⟩ := hfix A B g hg
    exact extensionVertexSet_invariant_of_fix g.isometry hgA hgB hP
  · obtain ⟨hgC, hgD⟩ := hfix C D g hg
    rw [extensionVertexSet_eq_of_isExtension hABCD] at hP ⊢
    exact extensionVertexSet_invariant_of_fix g.isometry hgC hgD hP

end ExtensionClosureSection

/-! ### 5. Main Theorems: Theorem 2 and Cheng--Xu -/

section MainTheorems

/-- Theorem 8 of `[EGMRSS1]` (Section 2.1): for every non-collinear triangle
$\{p_0, p_1, p_2\}$ in a real inner product space, every $2$-coloring of $\mathbb{R}^3$ contains a
monochromatic isometric copy of $\{p_0, p_1, p_2\}$. -/
theorem egmrss_triangle_twoColorRamsey_finThree {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {p₀ p₁ p₂ : V} (hnc : ¬ Collinear ℝ ({p₀, p₁, p₂} : Set V)) :
    Metric.HasRamseyArrow (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) {p₀, p₁, p₂} 2 :=
  EuclideanSpace.triangle_twoColorRamsey_finThree hnc

/-- Theorem 8 of `[EGMRSS1]` (Section 2.1) stated for a bundled `Affine.Triangle`: for every
triangle $T$ in a real inner product space, $\mathbb{R}^3 \xrightarrow{2} T$. -/
theorem egmrss_affineTriangle_twoColorRamsey_finThree {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (T : Affine.Triangle ℝ V) :
    Metric.HasRamseyArrow (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) (Set.range T.points) 2 :=
  EuclideanSpace.affineTriangle_twoColorRamsey_finThree T

/-- Canonical Ramsey property in $\mathbb{R}^3$ for acute triangles:
for every acute triangle $\{p_0, p_1, p_2\} \subset \mathbb{R}^3$, every coloring of $\mathbb{R}^3$
(with an arbitrary palette) contains either a monochromatic or a rainbow isometric copy of
$\{p_0, p_1, p_2\}$. -/
theorem acuteTriangle_canonical_ramsey_finThree {p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 3)}
    (hT : EuclideanSpace.IsAcuteTriangle p₀ p₁ p₂) :
    Metric.HasCanonicalRamsey (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) {p₀, p₁, p₂} := by
  classical
  rw [Metric.hasCanonicalRamsey_iff, Metric.hasCanonicalRamseyArrow_univ_iff]
  intro κ col
  by_contra hnone; push Not at hnone
  obtain ⟨hno_mono, hno_rain⟩ := hnone
  obtain ⟨hp₀₁, hp₀₂, hp₁₂⟩ := hT.pairwise_ne
  set a : ℝ := dist p₁ p₂
  set b : ℝ := dist p₀ p₂
  set c : ℝ := dist p₀ p₁
  have hc_pos : 0 < c := dist_pos.mpr hp₀₁
  have hex_two : ∃ Y₁ Y₂ : EuclideanSpace ℝ (Fin 3), col Y₁ ≠ col Y₂ := by
    by_contra hconst; push Not at hconst
    exact hno_mono {p₀, p₁, p₂} (Metric.IsIsometricCopy.refl _)
      ⟨col p₀, fun x _ ↦ hconst x p₀⟩
  obtain ⟨Y₁, Y₂, hY₁₂⟩ := hex_two
  obtain ⟨A, B, hAB, hcolAB⟩ := exists_diff_color_pair_of_dist hc_pos col hY₁₂
  set r₀ : κ := col A
  set b₀ : κ := col B
  have hAB_good : IsGoodPair col c r₀ b₀ A B := ⟨hAB, Or.inl ⟨rfl, rfl⟩⟩
  obtain ⟨C, D, hABCD, hskew⟩ := exists_extension_and_skew hT hAB
  obtain ⟨hinv₁, hinv₂⟩ := extensionVertexSet_invariant_lineRotationSubgroup hABCD
  have hS_univ : extensionVertexSet a b c A B = Set.univ := by
    rcases skew_rotation_invariant_eq_empty_or_univ hskew hinv₁ hinv₂ with hemp | huniv
    · exfalso
      have hA_mem := left_mem_extensionVertexSet a b c A B
      rw [hemp] at hA_mem
      exact hA_mem
    · exact huniv
  have htwo_col : ∀ x : EuclideanSpace ℝ (Fin 3), col x = r₀ ∨ col x = b₀ := fun x ↦ by
    have hx : x ∈ extensionVertexSet a b c A B := by rw [hS_univ]; exact Set.mem_univ x
    exact col_mem_of_mem_extensionVertexSet hp₀₁ hp₀₂ hp₁₂ hcolAB hno_mono hno_rain hAB_good hx
  let col₂ : EuclideanSpace ℝ (Fin 3) → Fin 2 := fun x ↦ if col x = r₀ then 0 else 1
  obtain ⟨T', hcopy, j, hj⟩ :=
    (Metric.hasRamseyArrow_univ_iff.mp (EuclideanSpace.acuteTriangle_twoColorRamsey_finThree hT))
      col₂
  apply hno_mono T' hcopy
  fin_cases j
  · refine ⟨r₀, fun x hx ↦ ?_⟩
    have h0 : col₂ x = 0 := hj x hx
    by_cases hxr : col x = r₀
    · exact hxr
    · simp [col₂, hxr] at h0
  · refine ⟨b₀, fun x hx ↦ ?_⟩
    have h1 : col₂ x = 1 := hj x hx
    by_cases hxr : col x = r₀
    · simp [col₂, hxr] at h1
    · exact (htwo_col x).resolve_left hxr

private lemma finThree_dist_sq_pts (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    dist (!₂[a₀, a₁, a₂] : EuclideanSpace ℝ (Fin 3)) (!₂[b₀, b₁, b₂]) ^ 2 =
      (a₀ - b₀) ^ 2 + (a₁ - b₁) ^ 2 + (a₂ - b₂) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]; simp [Real.dist_eq, sq_abs]

private lemma finThree_dist_eq_of_sq {a₀ a₁ a₂ b₀ b₁ b₂ r : ℝ} (hr : 0 ≤ r)
    (h : (a₀ - b₀) ^ 2 + (a₁ - b₁) ^ 2 + (a₂ - b₂) ^ 2 = r ^ 2) :
    dist (!₂[a₀, a₁, a₂] : EuclideanSpace ℝ (Fin 3)) (!₂[b₀, b₁, b₂]) = r :=
  (sq_eq_sq₀ dist_nonneg hr).mp ((finThree_dist_sq_pts a₀ a₁ a₂ b₀ b₁ b₂).trans h)

/-- General-dimension formulation of the canonical Ramsey theorem for acute triangles: for every
acute triangle $\{p_0, p_1, p_2\} \subset \mathbb{R}^d$,
every coloring of $\mathbb{R}^3$ (with an arbitrary palette) contains either a monochromatic or a
rainbow isometric copy of $\{p_0, p_1, p_2\}$. -/
theorem acuteTriangle_canonical_ramsey_finThree_of_dim {d : ℕ}
    {p₀ p₁ p₂ : EuclideanSpace ℝ (Fin d)} (hT : EuclideanSpace.IsAcuteTriangle p₀ p₁ p₂) :
    Metric.HasCanonicalRamsey (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) {p₀, p₁, p₂} := by
  obtain ⟨hp₀₁, hp₀₂, hp₁₂⟩ := hT.pairwise_ne
  set a : ℝ := dist p₁ p₂
  set b : ℝ := dist p₀ p₂
  set c : ℝ := dist p₀ p₁
  have ha_pos : 0 < a := dist_pos.mpr hp₁₂
  have hb_pos : 0 < b := dist_pos.mpr hp₀₂
  have hc_pos : 0 < c := dist_pos.mpr hp₀₁
  have hA0 : 0 < b ^ 2 + c ^ 2 - a ^ 2 := by
    simpa only [a, b, c, dist_eq_norm, add_comm] using
      (EuclideanSpace.hasAcuteAngleAt_iff_norm_sq_pos p₀ p₁ p₂).mp hT.1
  have hB0 : 0 < a ^ 2 + c ^ 2 - b ^ 2 := by
    simpa only [a, b, c, dist_eq_norm, norm_sub_rev p₁ p₀, add_comm] using
      (EuclideanSpace.hasAcuteAngleAt_iff_norm_sq_pos p₁ p₀ p₂).mp hT.2.1
  have hC0 : 0 < a ^ 2 + b ^ 2 - c ^ 2 := by
    simpa only [a, b, c, dist_eq_norm, norm_sub_rev p₂ p₀, norm_sub_rev p₂ p₁, add_comm] using
      (EuclideanSpace.hasAcuteAngleAt_iff_norm_sq_pos p₂ p₀ p₁).mp hT.2.2
  set x₂ : ℝ := (b ^ 2 + c ^ 2 - a ^ 2) / (2 * c)
  have hy₂_sq_pos : 0 < b ^ 2 - x₂ ^ 2 := by
    have hid : 4 * c ^ 2 * (b ^ 2 - x₂ ^ 2) =
        (b ^ 2 + c ^ 2 - a ^ 2) * (a ^ 2 + c ^ 2 - b ^ 2) +
        (b ^ 2 + c ^ 2 - a ^ 2) * (a ^ 2 + b ^ 2 - c ^ 2) +
        (a ^ 2 + c ^ 2 - b ^ 2) * (a ^ 2 + b ^ 2 - c ^ 2) := by
      dsimp [x₂]; field_simp; ring
    have hpos : 0 < 4 * c ^ 2 * (b ^ 2 - x₂ ^ 2) := by rw [hid]; positivity
    have h4c2 : 0 < 4 * c ^ 2 := by positivity
    exact (mul_pos_iff_of_pos_left h4c2).mp hpos
  set y₂ : ℝ := Real.sqrt (b ^ 2 - x₂ ^ 2)
  have hy₂_sq : y₂ ^ 2 = b ^ 2 - x₂ ^ 2 := Real.sq_sqrt hy₂_sq_pos.le
  have h2cx₂ : 2 * c * x₂ = b ^ 2 + c ^ 2 - a ^ 2 := by dsimp [x₂]; field_simp
  let q₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 0]
  let q₁ : EuclideanSpace ℝ (Fin 3) := !₂[c, 0, 0]
  let q₂ : EuclideanSpace ℝ (Fin 3) := !₂[x₂, y₂, 0]
  have hd01 : dist q₀ q₁ = c := finThree_dist_eq_of_sq hc_pos.le (by ring)
  have hd02 : dist q₀ q₂ = b := finThree_dist_eq_of_sq hb_pos.le (by
    calc (0 - x₂) ^ 2 + (0 - y₂) ^ 2 + (0 - 0) ^ 2 = x₂ ^ 2 + y₂ ^ 2 := by ring
      _ = b ^ 2 := by rw [hy₂_sq]; ring)
  have hd12 : dist q₁ q₂ = a := finThree_dist_eq_of_sq ha_pos.le (by
    calc (c - x₂) ^ 2 + (0 - y₂) ^ 2 + (0 - 0) ^ 2 = c ^ 2 - 2 * c * x₂ + (x₂ ^ 2 + y₂ ^ 2) := by
          ring
      _ = a ^ 2 := by rw [h2cx₂, hy₂_sq]; ring)
  have hqT : EuclideanSpace.IsAcuteTriangle q₀ q₁ q₂ := by
    rw [EuclideanSpace.isAcuteTriangle_iff, EuclideanSpace.hasAcuteAngleAt_iff_norm_sq_pos,
      EuclideanSpace.hasAcuteAngleAt_iff_norm_sq_pos,
      EuclideanSpace.hasAcuteAngleAt_iff_norm_sq_pos]
    simp only [← dist_eq_norm, dist_comm q₁ q₀, dist_comm q₂ q₀, dist_comm q₂ q₁, hd01, hd02, hd12]
    exact ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨hq₀₁, hq₀₂, hq₁₂⟩ := hqT.pairwise_ne
  have hcopy : Metric.IsIsometricCopy {q₀, q₁, q₂} {p₀, p₁, p₂} :=
    Metric.isIsometricCopy_triple_of_dist_eq hq₀₁ hq₀₂ hq₁₂ hd01 hd02 hd12
  exact Metric.hasCanonicalRamsey_iff.mpr
    ((Metric.hasCanonicalRamsey_iff.mp (acuteTriangle_canonical_ramsey_finThree hqT))
      |>.of_isIsometricCopy_right hcopy hcopy)

/-- Existence of an ambient canonical Ramsey dimension for acute triangles (`\label{th_CX1}`,
Cheng--Xu): for every acute triangle $\{p_0, p_1, p_2\} \subset \mathbb{R}^d$, there exists
$n \in \mathbb{N}$ such that $\mathbb{R}^n \to_{\mathbf{MR}} \{p_0, p_1, p_2\}$. -/
theorem acuteTriangle_canonical_ramsey_exists_dim {d : ℕ} {p₀ p₁ p₂ : EuclideanSpace ℝ (Fin d)}
    (hT : EuclideanSpace.IsAcuteTriangle p₀ p₁ p₂) :
    ∃ n : ℕ, Metric.HasCanonicalRamsey (Set.univ : Set (EuclideanSpace ℝ (Fin n))) {p₀, p₁, p₂} :=
  ⟨3, acuteTriangle_canonical_ramsey_finThree_of_dim hT⟩

end MainTheorems

/-! ### 6. Concrete Intended-Domain Witness -/

section Witness

/-- Concrete intended-domain witness: the acute triangle `{(0, 0, 0), (2, 0, 0), (1, 2, 0)}` in
$\mathbb{R}^3$ has the canonical Ramsey property $\mathbb{R}^3 \to_{\mathbf{MR}} T$. -/
theorem acuteTriangle_canonical_ramsey_finThree_witness :
    Metric.HasCanonicalRamsey (Set.univ : Set (EuclideanSpace ℝ (Fin 3)))
      {!₂[(0 : ℝ), 0, 0], !₂[2, 0, 0], !₂[1, 2, 0]} := by
  refine acuteTriangle_canonical_ramsey_finThree ?_
  simp only [EuclideanSpace.isAcuteTriangle_iff, EuclideanSpace.hasAcuteAngleAt_iff,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
    PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    star_trivial]
  norm_num


end Witness

end Papers.arxiv_2404_11454
