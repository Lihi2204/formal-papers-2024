module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rishikesh Gajjala, Jayanth Ravi, "Improved
   upper bounds for the Heilbronn's Problem for $k$-gons", arXiv:2405.12945 (v1),
   https://arxiv.org/abs/2405.12945. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.Heilbronn.Defs
public import PaperLib.Geometry.Convex.Heilbronn.Extremal

import PaperLib.AlgebraicGeometry.CalabiYau.ReflexivePolytope
import PaperLib.Geometry.Convex.Heilbronn.LatticeHull
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Grid Lower-Bound Constructions for Heilbronn's $k$-Gon Problem

Axis-aligned rectangular grid constructions providing lower bounds on the minimum $k$-point
convex-hull area in unit-area rectangles $[0, d] \times [0, d^{-1}]$ ($d > 0$) and the unit square
$[0, 1]^2$, formalized under standard Lean axioms:

1. **General $\alpha \times (k - 1)$ grid lower bound and collinearity obstruction**:
   `alphaGrid k α d` places $\alpha(k - 1)$ points at the corners of an $\alpha \times (k - 1)$
   grid in $[0, d] \times [0, d^{-1}]$. Whenever $2 \le \alpha \le k - 1$, every $k$-point subset
   pulls back to a non-collinear lattice subset of $[0, \alpha) \times [0, k - 1) \subset
   \mathbb{Z}^2$, yielding minimum $k$-hull area at least $\frac{1}{2(\alpha - 1)}$. Conversely,
   when $\alpha \ge k$, $k$ points lie on a single horizontal grid line, forcing the minimum
   $k$-hull area to vanish.
2. **Six-point $2 \times 3$ configuration**: `sixPointGrid d` places $6$ points in $[0, d] \times
   [0, d^{-1}]$ with minimum $4$-hull area at least $1 / 2$, establishing
   $\Delta_4'(6) \ge 1 / 2$.
3. **Nine-point $3 \times 3$ configuration**: `ninePointGrid d` places $9$ points in $[0, d] \times
   [0, d^{-1}]$ with minimum $4$-hull area at least $1 / 4$, establishing
   $\Delta_4'(9) \ge 1 / 4$ and $\Delta_4(9) \ge 1 / 4$.
4. **Intended-domain non-vacuity checks**: explicit witnessing on non-degenerate unit-area
   rectangles.

## Main declarations

* `Papers.arxiv_2405_12945.sixPointGrid`, `Papers.arxiv_2405_12945.sixPointGrid_card`,
  `Papers.arxiv_2405_12945.sixPointGrid_subset_unitRectangle`,
  `Papers.arxiv_2405_12945.one_half_le_minHullArea_sixPointGrid`,
  `Papers.arxiv_2405_12945.one_half_le_heilbronnRect_four_six`.
* `Papers.arxiv_2405_12945.ninePointGrid`, `Papers.arxiv_2405_12945.ninePointGrid_card`,
  `Papers.arxiv_2405_12945.ninePointGrid_subset_unitRectangle`,
  `Papers.arxiv_2405_12945.one_fourth_le_minHullArea_ninePointGrid`,
  `Papers.arxiv_2405_12945.one_fourth_le_heilbronnRect_four_nine`,
  `Papers.arxiv_2405_12945.one_fourth_le_heilbronnSquare_four_nine`.
* `Papers.arxiv_2405_12945.alphaGrid`, `Papers.arxiv_2405_12945.alphaGrid_card`,
  `Papers.arxiv_2405_12945.alphaGrid_subset_unitRectangle`,
  `Papers.arxiv_2405_12945.one_div_two_mul_sub_one_le_heilbronnRect`,
  `Papers.arxiv_2405_12945.alphaGrid_minHullArea_eq_zero_of_le`.
* `Papers.arxiv_2405_12945.nonvacuity_sixPointGrid_and_ninePointGrid`.

## Source correspondence

* `text.tex` (Figure 3.1, Figure 3.2, Conjecture 4.5, arXiv:2405.12945v1).
-/

public section

namespace Papers.arxiv_2405_12945

open MeasureTheory Set

private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-! ### Planar Scaling Map and Integer Lattice Grid -/

section LatticeHelpers

private noncomputable def scaleAffineMap (a b : ℝ) : E2 →ᵃ[ℝ] E2 where
  toFun p := EuclideanGeometry.planarPoint (a * p 0) (b * p 1)
  linear :=
    { toFun := fun p ↦ EuclideanGeometry.planarPoint (a * p 0) (b * p 1)
      map_add' := fun p q ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c p ↦ by ext i; fin_cases i <;> simp <;> ring }
  map_vadd' p q := by ext i; fin_cases i <;> simp [vadd_eq_add] <;> ring

private lemma scaleAffineMap_apply (a b : ℝ) (p : E2) :
    scaleAffineMap a b p = EuclideanGeometry.planarPoint (a * p 0) (b * p 1) := by
  rfl

private lemma det_scaleAffineMap (a b : ℝ) :
    LinearMap.det (scaleAffineMap a b).linear = a * b := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, scaleAffineMap, EuclideanSpace.basisFun_toBasis]

private lemma scaleAffineMap_injective {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Function.Injective (scaleAffineMap a b) := by
  intro p q hpq
  rw [scaleAffineMap_apply, scaleAffineMap_apply, EuclideanGeometry.planarPoint_inj] at hpq
  ext i
  fin_cases i
  · exact mul_left_cancel₀ ha hpq.1
  · exact mul_left_cancel₀ hb hpq.2

private def intAlphaGrid (k α : ℕ) : Finset (Fin 2 → ℤ) :=
  (Finset.univ ×ˢ Finset.univ).image fun p : Fin α × Fin (k - 1) ↦
    ![((p.1 : ℕ) : ℤ), ((p.2 : ℕ) : ℤ)]

private lemma mem_intAlphaGrid_bounds {k α : ℕ} {z : Fin 2 → ℤ} (hz : z ∈ intAlphaGrid k α) :
    0 ≤ z 0 ∧ z 0 < α ∧ 0 ≤ z 1 ∧ z 1 < k - 1 := by
  obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp hz
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨Int.natCast_nonneg i, Int.ofNat_lt.mpr i.isLt, Int.natCast_nonneg j, ?_⟩
  have hj : (j : ℕ) < k - 1 := j.isLt
  omega

private lemma intAlphaGrid_noncollinear_of_card_eq {k α : ℕ} (hk : 3 ≤ k) (hαk : α ≤ k - 1)
    {S₀ : Finset (Fin 2 → ℤ)} (hS₀_sub : S₀ ⊆ intAlphaGrid k α) (hS₀_card : S₀.card = k) :
    ¬ Collinear ℝ (AlgebraicGeometry.intToEuclidean 2 '' (S₀ : Set (Fin 2 → ℤ))) := by
  intro hcol
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  obtain ⟨p₀, v, hv⟩ := hcol
  have hcoord : ∀ z ∈ S₀, ∃ t : ℝ, (z 0 : ℝ) = t * v 0 + p₀ 0 ∧ (z 1 : ℝ) = t * v 1 + p₀ 1 := by
    intro z hz
    obtain ⟨t, ht⟩ :=
      hv (AlgebraicGeometry.intToEuclidean 2 z) (Set.mem_image_of_mem _ hz)
    refine ⟨t, ?_, ?_⟩
    · simpa [AlgebraicGeometry.intToEuclidean_apply, vadd_eq_add] using
        congrArg (fun x : E2 ↦ x 0) ht
    · simpa [AlgebraicGeometry.intToEuclidean_apply, vadd_eq_add] using
        congrArg (fun x : E2 ↦ x 1) ht
  by_cases hv0 : v 0 = 0
  · let φ : S₀ → Fin (k - 1) := fun z ↦
      ⟨(z.1 1).toNat, by
        have hb := mem_intAlphaGrid_bounds (hS₀_sub z.2)
        omega⟩
    have hφ_inj : Function.Injective φ := by
      intro z₁ z₂ hφ
      have h1_nat : (z₁.1 1).toNat = (z₂.1 1).toNat := congrArg Fin.val hφ
      have hb₁ := mem_intAlphaGrid_bounds (hS₀_sub z₁.2)
      have hb₂ := mem_intAlphaGrid_bounds (hS₀_sub z₂.2)
      have h1 : z₁.1 1 = z₂.1 1 := by omega
      obtain ⟨t₁, hx₁, _⟩ := hcoord z₁.1 z₁.2
      obtain ⟨t₂, hx₂, _⟩ := hcoord z₂.1 z₂.2
      have h0_real : (z₁.1 0 : ℝ) = (z₂.1 0 : ℝ) := by rw [hx₁, hx₂, hv0]; ring
      have h0 : z₁.1 0 = z₂.1 0 := Int.cast_injective h0_real
      ext i
      fin_cases i <;> assumption
    have hle : S₀.card ≤ k - 1 := by
      simpa [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective φ hφ_inj
    omega
  · let ψ : S₀ → Fin α := fun z ↦
      ⟨(z.1 0).toNat, by
        have hb := mem_intAlphaGrid_bounds (hS₀_sub z.2)
        omega⟩
    have hψ_inj : Function.Injective ψ := by
      intro z₁ z₂ hψ
      have h0_nat : (z₁.1 0).toNat = (z₂.1 0).toNat := congrArg Fin.val hψ
      have hb₁ := mem_intAlphaGrid_bounds (hS₀_sub z₁.2)
      have hb₂ := mem_intAlphaGrid_bounds (hS₀_sub z₂.2)
      have h0 : z₁.1 0 = z₂.1 0 := by omega
      obtain ⟨t₁, hx₁, hy₁⟩ := hcoord z₁.1 z₁.2
      obtain ⟨t₂, hx₂, hy₂⟩ := hcoord z₂.1 z₂.2
      have h0_real : (z₁.1 0 : ℝ) = (z₂.1 0 : ℝ) := congrArg Int.cast h0
      have ht : t₁ = t₂ := mul_right_cancel₀ hv0 (by linarith)
      have h1_real : (z₁.1 1 : ℝ) = (z₂.1 1 : ℝ) := by rw [hy₁, hy₂, ht]
      have h1 : z₁.1 1 = z₂.1 1 := Int.cast_injective h1_real
      ext i
      fin_cases i <;> assumption
    have hle : S₀.card ≤ α := by
      simpa [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective ψ hψ_inj
    omega

end LatticeHelpers

/-! ### General $\alpha \times (k - 1)$ Grid Construction -/

section AlphaGrid

/-- The $\alpha \times (k - 1)$ axis-aligned corner grid in $[0, d] \times [0, d^{-1}]$,
consisting of the points $\left(\frac{i}{\alpha - 1} d, \frac{j}{k - 2} d^{-1}\right)$ for
$0 \le i < \alpha$ and $0 \le j < k - 1$. -/
noncomputable def alphaGrid (k α : ℕ) (d : ℝ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  (Finset.univ ×ˢ Finset.univ).image fun p : Fin α × Fin (k - 1) ↦
    EuclideanGeometry.planarPoint
      (((p.1 : ℕ) : ℝ) / ((α : ℝ) - 1) * d)
      (((p.2 : ℕ) : ℝ) / ((k : ℝ) - 2) * d⁻¹)

/-- Definitional unfolding of `Papers.arxiv_2405_12945.alphaGrid`. -/
theorem alphaGrid_def (k α : ℕ) (d : ℝ) :
    alphaGrid k α d =
      (Finset.univ ×ˢ Finset.univ).image fun p : Fin α × Fin (k - 1) ↦
        EuclideanGeometry.planarPoint
          (((p.1 : ℕ) : ℝ) / ((α : ℝ) - 1) * d)
          (((p.2 : ℕ) : ℝ) / ((k : ℝ) - 2) * d⁻¹) := by
  rfl

/-- Membership characterization for `Papers.arxiv_2405_12945.alphaGrid`. -/
@[simp, grind =]
theorem mem_alphaGrid_iff {k α : ℕ} {d : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ alphaGrid k α d ↔
      ∃ (i : Fin α) (j : Fin (k - 1)),
        p = EuclideanGeometry.planarPoint
          (((i : ℕ) : ℝ) / ((α : ℝ) - 1) * d)
          (((j : ℕ) : ℝ) / ((k : ℝ) - 2) * d⁻¹) := by
  simp [alphaGrid_def, eq_comm]

private lemma alphaGrid_eq_image_intAlphaGrid (k α : ℕ) (d : ℝ) :
    alphaGrid k α d = (intAlphaGrid k α).image
      (fun z ↦ scaleAffineMap (d / ((α : ℝ) - 1)) (d⁻¹ / ((k : ℝ) - 2))
        (AlgebraicGeometry.intToEuclidean 2 z)) := by
  ext p
  simp only [alphaGrid_def, intAlphaGrid, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
    true_and, Prod.exists]
  constructor
  · rintro ⟨i, j, rfl⟩
    refine ⟨![((i : ℕ) : ℤ), ((j : ℕ) : ℤ)], ⟨i, j, rfl⟩, ?_⟩
    simp only [scaleAffineMap_apply, AlgebraicGeometry.intToEuclidean_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Int.cast_natCast]
    ring_nf
  · rintro ⟨z, ⟨i, j, rfl⟩, rfl⟩
    refine ⟨i, j, ?_⟩
    simp only [scaleAffineMap_apply, AlgebraicGeometry.intToEuclidean_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Int.cast_natCast]
    ring_nf

/-- For $k \ge 3$, $\alpha \ge 2$, and $d > 0$, `alphaGrid k α d` has exact cardinality
$\alpha (k - 1)$. -/
theorem alphaGrid_card {k α : ℕ} (hk : 3 ≤ k) (hα : 2 ≤ α) {d : ℝ} (hd : 0 < d) :
    (alphaGrid k α d).card = α * (k - 1) := by
  have hα_ne : (α : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα
    linarith
  have hk_ne : (k : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hd_inv_ne : d⁻¹ ≠ 0 := (inv_pos.mpr hd).ne'
  let f : Fin α × Fin (k - 1) → E2 := fun p ↦
    EuclideanGeometry.planarPoint
      (((p.1 : ℕ) : ℝ) / ((α : ℝ) - 1) * d)
      (((p.2 : ℕ) : ℝ) / ((k : ℝ) - 2) * d⁻¹)
  have hf_inj : Function.Injective f := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
    rw [EuclideanGeometry.planarPoint_inj] at heq
    have hi_div : ((i₁ : ℕ) : ℝ) / ((α : ℝ) - 1) = ((i₂ : ℕ) : ℝ) / ((α : ℝ) - 1) :=
      mul_right_cancel₀ hd.ne' heq.1
    have hj_div : ((j₁ : ℕ) : ℝ) / ((k : ℝ) - 2) = ((j₂ : ℕ) : ℝ) / ((k : ℝ) - 2) :=
      mul_right_cancel₀ hd_inv_ne heq.2
    have hi_real : ((i₁ : ℕ) : ℝ) = ((i₂ : ℕ) : ℝ) := by
      calc
        ((i₁ : ℕ) : ℝ) = ((i₁ : ℕ) : ℝ) / ((α : ℝ) - 1) * ((α : ℝ) - 1) := by
          field_simp [hα_ne]
        _ = ((i₂ : ℕ) : ℝ) / ((α : ℝ) - 1) * ((α : ℝ) - 1) := by rw [hi_div]
        _ = ((i₂ : ℕ) : ℝ) := by field_simp [hα_ne]
    have hj_real : ((j₁ : ℕ) : ℝ) = ((j₂ : ℕ) : ℝ) := by
      calc
        ((j₁ : ℕ) : ℝ) = ((j₁ : ℕ) : ℝ) / ((k : ℝ) - 2) * ((k : ℝ) - 2) := by
          field_simp [hk_ne]
        _ = ((j₂ : ℕ) : ℝ) / ((k : ℝ) - 2) * ((k : ℝ) - 2) := by rw [hj_div]
        _ = ((j₂ : ℕ) : ℝ) := by field_simp [hk_ne]
    exact Prod.ext (Fin.ext (Nat.cast_injective hi_real)) (Fin.ext (Nat.cast_injective hj_real))
  rw [alphaGrid_def, Finset.card_image_of_injective _ hf_inj, Finset.card_product,
    Finset.card_fin, Finset.card_fin]

/-- For $k \ge 3$, $\alpha \ge 2$, and $d > 0$, `alphaGrid k α d` is contained in the unit-area
rectangle $[0, d] \times [0, d^{-1}]$. -/
theorem alphaGrid_subset_unitRectangle {k α : ℕ} (hk : 3 ≤ k) (hα : 2 ≤ α) {d : ℝ} (hd : 0 < d) :
    (alphaGrid k α d : Set (EuclideanSpace ℝ (Fin 2))) ⊆ EuclideanGeometry.unitRectangle d := by
  intro p hp
  obtain ⟨i, j, rfl⟩ := mem_alphaGrid_iff.mp (Finset.mem_coe.mp hp)
  have hα_pos : (0 : ℝ) < (α : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hi_le : ((i : ℕ) : ℝ) ≤ (α : ℝ) - 1 := by
    have hi_nat : (i : ℕ) ≤ α - 1 := Nat.le_pred_of_lt i.isLt
    have hi_real : ((i : ℕ) : ℝ) ≤ ((α - 1 : ℕ) : ℝ) := by exact_mod_cast hi_nat
    rwa [Nat.cast_sub (by omega : 1 ≤ α), Nat.cast_one] at hi_real
  have hj_le : ((j : ℕ) : ℝ) ≤ (k : ℝ) - 2 := by
    have hj_nat : (j : ℕ) ≤ k - 2 := by omega
    have hj_real : ((j : ℕ) : ℝ) ≤ ((k - 2 : ℕ) : ℝ) := by exact_mod_cast hj_nat
    rwa [Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_ofNat] at hj_real
  rw [EuclideanGeometry.mem_unitRectangle_iff, EuclideanGeometry.planarPoint_apply_zero,
    EuclideanGeometry.planarPoint_apply_one]
  refine ⟨⟨mul_nonneg (div_nonneg (Nat.cast_nonneg _) hα_pos.le) hd.le, ?_⟩,
    ⟨mul_nonneg (div_nonneg (Nat.cast_nonneg _) hk_pos.le) (inv_nonneg.mpr hd.le), ?_⟩⟩
  · calc
      ((i : ℕ) : ℝ) / ((α : ℝ) - 1) * d ≤ 1 * d :=
        mul_le_mul_of_nonneg_right ((div_le_one hα_pos).mpr hi_le) hd.le
      _ = d := one_mul d
  · calc
      ((j : ℕ) : ℝ) / ((k : ℝ) - 2) * d⁻¹ ≤ 1 * d⁻¹ :=
        mul_le_mul_of_nonneg_right ((div_le_one hk_pos).mpr hj_le) (inv_nonneg.mpr hd.le)
      _ = d⁻¹ := one_mul d⁻¹

/-- For $2 \le \alpha \le k - 1$ and $d > 0$, every $k$-point subset of `alphaGrid k α d` has
convex-hull area at least $\frac{1}{2(\alpha - 1)}$. -/
theorem one_div_two_mul_sub_one_le_minHullArea_alphaGrid
    {k α : ℕ} (hα : 2 ≤ α) (hαk : α ≤ k - 1) {d : ℝ} (hd : 0 < d) :
    (1 : ℝ) / (2 * ((α : ℝ) - 1)) ≤ EuclideanGeometry.minHullArea k (alphaGrid k α d) := by
  classical
  have hk : 3 ≤ k := by omega
  have hcard : (alphaGrid k α d).card = α * (k - 1) := alphaGrid_card hk hα hd
  have hkP : k ≤ (alphaGrid k α d).card := by
    rw [hcard]
    have h2k : k ≤ 2 * (k - 1) := by omega
    exact h2k.trans (Nat.mul_le_mul_right (k - 1) hα)
  obtain ⟨S, hS, hSeq⟩ := EuclideanGeometry.exists_mem_powersetCard_minHullArea_eq (by omega) hkP
  obtain ⟨hSP, hScard⟩ := Finset.mem_powersetCard.mp hS
  rw [← hSeq]
  let a : ℝ := d / ((α : ℝ) - 1)
  let b : ℝ := d⁻¹ / ((k : ℝ) - 2)
  have hα_pos : (0 : ℝ) < (α : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have ha_pos : 0 < a := div_pos hd hα_pos
  have hb_pos : 0 < b := div_pos (inv_pos.mpr hd) hk_pos
  let f : (Fin 2 → ℤ) → E2 :=
    fun z ↦ scaleAffineMap a b (AlgebraicGeometry.intToEuclidean 2 z)
  have hf_inj : Function.Injective f :=
    (scaleAffineMap_injective ha_pos.ne' hb_pos.ne').comp
      (AlgebraicGeometry.intToEuclidean_injective 2)
  let S₀ : Finset (Fin 2 → ℤ) := (intAlphaGrid k α).filter (fun z ↦ f z ∈ S)
  have hS₀_img : S₀.image f = S := by
    ext y
    simp only [S₀, Finset.mem_image, Finset.mem_filter]
    refine ⟨fun ⟨_, ⟨_, hyS⟩, hy⟩ ↦ hy ▸ hyS, fun hyS ↦ ?_⟩
    have hy_grid : y ∈ (intAlphaGrid k α).image f := by
      simpa [f, a, b, alphaGrid_eq_image_intAlphaGrid] using hSP hyS
    obtain ⟨z, hz_grid, rfl⟩ := Finset.mem_image.mp hy_grid
    exact ⟨z, ⟨hz_grid, hyS⟩, rfl⟩
  have hS₀_card : S₀.card = k := by
    rw [← Finset.card_image_of_injective S₀ hf_inj, hS₀_img, hScard]
  have hS₀_nc : ¬ Collinear ℝ (AlgebraicGeometry.intToEuclidean 2 '' (S₀ : Set (Fin 2 → ℤ))) :=
    intAlphaGrid_noncollinear_of_card_eq hk hαk (Finset.filter_subset _ _) hS₀_card
  have h_int_vol :=
    EuclideanGeometry.sub_two_div_two_le_volumeReal_convexHull_intToEuclidean
      (by omega : 3 ≤ S₀.card) hS₀_nc
  have hS_coe_eq : (S : Set E2) = scaleAffineMap a b ''
      (AlgebraicGeometry.intToEuclidean 2 '' (S₀ : Set (Fin 2 → ℤ))) := by
    rw [← hS₀_img, Finset.coe_image, Set.image_image]
  have h_vol_scale : volume.real (convexHull ℝ (S : Set E2)) =
      (a * b) *
        volume.real
          (convexHull ℝ (AlgebraicGeometry.intToEuclidean 2 '' (S₀ : Set (Fin 2 → ℤ)))) := by
    rw [hS_coe_eq, EuclideanGeometry.volumeReal_convexHull_image_affineMap, det_scaleAffineMap,
      abs_of_pos (mul_pos ha_pos hb_pos)]
  have h_alg : (a * b) * (((S₀.card : ℝ) - 2) / 2) = (1 : ℝ) / (2 * ((α : ℝ) - 1)) := by
    rw [hS₀_card]
    dsimp [a, b]
    field_simp [hd.ne', hα_pos.ne', hk_pos.ne']
  rw [← h_alg, h_vol_scale]
  exact mul_le_mul_of_nonneg_left h_int_vol (mul_pos ha_pos hb_pos).le

/-- For $2 \le \alpha \le k - 1$, placing $\alpha(k - 1)$ points on an $\alpha \times (k - 1)$
grid in $[0, 1]^2$ yields $\Delta_k(\alpha(k - 1)) \ge \frac{1}{2(\alpha - 1)}$. -/
theorem one_div_two_mul_sub_one_le_heilbronnSquare {k α : ℕ} (hα : 2 ≤ α) (hαk : α ≤ k - 1) :
    (1 : ℝ) / (2 * ((α : ℝ) - 1)) ≤ EuclideanGeometry.heilbronnSquare k (α * (k - 1)) := by
  have hk : 3 ≤ k := by omega
  have hsub : (alphaGrid k α 1 : Set E2) ⊆ EuclideanGeometry.unitCoordSquare := by
    rw [← EuclideanGeometry.unitRectangle_one_eq_unitCoordSquare]
    exact alphaGrid_subset_unitRectangle hk hα zero_lt_one
  calc
    (1 : ℝ) / (2 * ((α : ℝ) - 1)) ≤ EuclideanGeometry.minHullArea k (alphaGrid k α 1) :=
      one_div_two_mul_sub_one_le_minHullArea_alphaGrid hα hαk zero_lt_one
    _ ≤ EuclideanGeometry.heilbronnSquare k (alphaGrid k α 1).card :=
      EuclideanGeometry.minHullArea_le_heilbronnSquare hsub
    _ = EuclideanGeometry.heilbronnSquare k (α * (k - 1)) := by
      rw [alphaGrid_card hk hα zero_lt_one]

/-- For $2 \le \alpha \le k - 1$, the $\alpha \times (k - 1)$ grid lower bound yields
$\Delta_k'(\alpha(k - 1)) \ge \frac{1}{2(\alpha - 1)}$ over unit-area rectangles. -/
theorem one_div_two_mul_sub_one_le_heilbronnRect {k α : ℕ} (hα : 2 ≤ α) (hαk : α ≤ k - 1) :
    (1 : ℝ) / (2 * ((α : ℝ) - 1)) ≤ EuclideanGeometry.heilbronnRect k (α * (k - 1)) :=
  (one_div_two_mul_sub_one_le_heilbronnSquare hα hαk).trans
    (EuclideanGeometry.heilbronnSquare_le_heilbronnRect k (α * (k - 1)))

/-- For $2 \le \alpha \le k - 1$, the $\alpha \times (k - 1)$ grid lower bound yields
$\Delta_k''(\alpha(k - 1)) \ge \frac{1}{2(\alpha - 1)}$ over unit-area planar convex sets. -/
theorem one_div_two_mul_sub_one_le_heilbronnConvex {k α : ℕ} (hα : 2 ≤ α) (hαk : α ≤ k - 1) :
    (1 : ℝ) / (2 * ((α : ℝ) - 1)) ≤ EuclideanGeometry.heilbronnConvex k (α * (k - 1)) :=
  (one_div_two_mul_sub_one_le_heilbronnRect hα hαk).trans
    (EuclideanGeometry.heilbronnRect_le_heilbronnConvex k (α * (k - 1)))

/-- For $\alpha \ge k \ge 3$ and $d > 0$, `alphaGrid k α d` contains $k$ collinear points on a
horizontal line, so its minimum $k$-point convex-hull area is $0$. -/
theorem alphaGrid_minHullArea_eq_zero_of_le {k α : ℕ} (hk : 3 ≤ k) (hkα : k ≤ α) {d : ℝ}
    (hd : 0 < d) :
    EuclideanGeometry.minHullArea k (alphaGrid k α d) = 0 := by
  have hα_ne : (α : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hk.trans hkα
    linarith
  have hdx : d / ((α : ℝ) - 1) ≠ 0 := div_ne_zero hd.ne' hα_ne
  obtain ⟨T, hT_card, hT_grid, _, hT_vol⟩ :=
    EuclideanGeometry.exists_collinear_card_eq_in_rectGrid hkα (by omega : 1 ≤ k - 1)
      0 0 hdx (d⁻¹ / ((k : ℝ) - 2))
  have hT_sub : T ⊆ alphaGrid k α d := by
    intro p hp
    obtain ⟨i, j, rfl⟩ := hT_grid p hp
    refine mem_alphaGrid_iff.mpr ⟨i, j, ?_⟩
    rw [EuclideanGeometry.planarPoint_inj]
    constructor <;> ring
  have hT_mem : T ∈ (alphaGrid k α d).powersetCard k :=
    Finset.mem_powersetCard.mpr ⟨hT_sub, hT_card⟩
  have h_le : EuclideanGeometry.minHullArea k (alphaGrid k α d) ≤ 0 := by
    calc
      EuclideanGeometry.minHullArea k (alphaGrid k α d)
          ≤ volume.real (convexHull ℝ (T : Set E2)) :=
        EuclideanGeometry.minHullArea_le_of_mem_powersetCard (by omega : 0 < k) hT_mem
      _ = 0 := hT_vol
  exact le_antisymm h_le (EuclideanGeometry.minHullArea_nonneg k (alphaGrid k α d))

end AlphaGrid

/-! ### Six-Point $2 \times 3$ Configuration -/

section SixPointGrid

/-- The six-point $2 \times 3$ grid configuration in $[0, d] \times [0, d^{-1}]$ consisting of
$(0, 0)$, $(0, \frac{1}{2} d^{-1})$, $(0, d^{-1})$, $(d, 0)$, $(d, \frac{1}{2} d^{-1})$, and
$(d, d^{-1})$. -/
noncomputable def sixPointGrid (d : ℝ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  {EuclideanGeometry.planarPoint 0 0,
   EuclideanGeometry.planarPoint 0 ((1 / 2 : ℝ) * d⁻¹),
   EuclideanGeometry.planarPoint 0 d⁻¹,
   EuclideanGeometry.planarPoint d 0,
   EuclideanGeometry.planarPoint d ((1 / 2 : ℝ) * d⁻¹),
   EuclideanGeometry.planarPoint d d⁻¹}

/-- Definitional unfolding of `Papers.arxiv_2405_12945.sixPointGrid`. -/
theorem sixPointGrid_def (d : ℝ) :
    sixPointGrid d =
      {EuclideanGeometry.planarPoint 0 0,
       EuclideanGeometry.planarPoint 0 ((1 / 2 : ℝ) * d⁻¹),
       EuclideanGeometry.planarPoint 0 d⁻¹,
       EuclideanGeometry.planarPoint d 0,
       EuclideanGeometry.planarPoint d ((1 / 2 : ℝ) * d⁻¹),
       EuclideanGeometry.planarPoint d d⁻¹} := by
  rfl

/-- Membership characterization for `Papers.arxiv_2405_12945.sixPointGrid`. -/
@[simp, grind =]
theorem mem_sixPointGrid_iff {d : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ sixPointGrid d ↔
      p = EuclideanGeometry.planarPoint 0 0 ∨
      p = EuclideanGeometry.planarPoint 0 ((1 / 2 : ℝ) * d⁻¹) ∨
      p = EuclideanGeometry.planarPoint 0 d⁻¹ ∨
      p = EuclideanGeometry.planarPoint d 0 ∨
      p = EuclideanGeometry.planarPoint d ((1 / 2 : ℝ) * d⁻¹) ∨
      p = EuclideanGeometry.planarPoint d d⁻¹ := by
  simp [sixPointGrid_def]

/-- `Papers.arxiv_2405_12945.sixPointGrid` coincides with `alphaGrid 4 2`. -/
theorem sixPointGrid_eq_alphaGrid (d : ℝ) : sixPointGrid d = alphaGrid 4 2 d := by
  ext p
  simp only [mem_sixPointGrid_iff, mem_alphaGrid_iff]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, 0, by norm_num⟩
    · exact ⟨0, 1, by norm_num⟩
    · exact ⟨0, 2, by norm_num⟩
    · exact ⟨1, 0, by norm_num⟩
    · exact ⟨1, 1, by norm_num⟩
    · exact ⟨1, 2, by norm_num⟩
  · rintro ⟨i, j, rfl⟩
    fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- For $d > 0$, `Papers.arxiv_2405_12945.sixPointGrid d` has cardinality $6$. -/
theorem sixPointGrid_card {d : ℝ} (hd : 0 < d) : (sixPointGrid d).card = 6 := by
  rw [sixPointGrid_eq_alphaGrid, alphaGrid_card (by omega) (by omega) hd]

/-- For $d > 0$, `Papers.arxiv_2405_12945.sixPointGrid d` lies in $[0, d] \times [0, d^{-1}]$. -/
theorem sixPointGrid_subset_unitRectangle {d : ℝ} (hd : 0 < d) :
    (sixPointGrid d : Set (EuclideanSpace ℝ (Fin 2))) ⊆ EuclideanGeometry.unitRectangle d := by
  rw [sixPointGrid_eq_alphaGrid]
  exact alphaGrid_subset_unitRectangle (by omega) (by omega) hd

/-- For $d > 0$, every $4$-point subset of `sixPointGrid d` has convex-hull area at least
$1 / 2$. -/
theorem one_half_le_minHullArea_sixPointGrid {d : ℝ} (hd : 0 < d) :
    (1 : ℝ) / 2 ≤ EuclideanGeometry.minHullArea 4 (sixPointGrid d) := by
  rw [sixPointGrid_eq_alphaGrid]
  have h := one_div_two_mul_sub_one_le_minHullArea_alphaGrid (k := 4) (α := 2)
    (by omega) (by omega) hd
  norm_num at h
  exact h

/-- The $2 \times 3$ grid configuration establishes $\Delta_4'(6) \ge 1 / 2$. -/
theorem one_half_le_heilbronnRect_four_six :
    (1 : ℝ) / 2 ≤ EuclideanGeometry.heilbronnRect 4 6 := by
  have h := one_div_two_mul_sub_one_le_heilbronnRect (k := 4) (α := 2) (by omega) (by omega)
  norm_num at h
  exact h

end SixPointGrid

/-! ### Nine-Point $3 \times 3$ Configuration -/

section NinePointGrid

/-- The nine-point $3 \times 3$ grid configuration in $[0, d] \times [0, d^{-1}]$ consisting of
$\left(\frac{i}{2} d, \frac{j}{2} d^{-1}\right)$ for $i, j \in \{0, 1, 2\}$. -/
noncomputable def ninePointGrid (d : ℝ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  (Finset.univ ×ˢ Finset.univ).image fun p : Fin 3 × Fin 3 ↦
    EuclideanGeometry.planarPoint (((p.1 : ℕ) : ℝ) / 2 * d) (((p.2 : ℕ) : ℝ) / 2 * d⁻¹)

/-- Definitional unfolding of `Papers.arxiv_2405_12945.ninePointGrid`. -/
theorem ninePointGrid_def (d : ℝ) :
    ninePointGrid d =
      (Finset.univ ×ˢ Finset.univ).image fun p : Fin 3 × Fin 3 ↦
        EuclideanGeometry.planarPoint (((p.1 : ℕ) : ℝ) / 2 * d) (((p.2 : ℕ) : ℝ) / 2 * d⁻¹) := by
  rfl

/-- Membership characterization for `Papers.arxiv_2405_12945.ninePointGrid`. -/
@[simp, grind =]
theorem mem_ninePointGrid_iff {d : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ ninePointGrid d ↔
      ∃ (i j : Fin 3),
        p = EuclideanGeometry.planarPoint (((i : ℕ) : ℝ) / 2 * d) (((j : ℕ) : ℝ) / 2 * d⁻¹) := by
  simp [ninePointGrid_def, eq_comm]

/-- `Papers.arxiv_2405_12945.ninePointGrid` coincides with `alphaGrid 4 3`. -/
theorem ninePointGrid_eq_alphaGrid (d : ℝ) : ninePointGrid d = alphaGrid 4 3 d := by
  ext p
  simp only [mem_ninePointGrid_iff, mem_alphaGrid_iff]
  norm_num

/-- For $d > 0$, `Papers.arxiv_2405_12945.ninePointGrid d` has cardinality $9$. -/
theorem ninePointGrid_card {d : ℝ} (hd : 0 < d) : (ninePointGrid d).card = 9 := by
  rw [ninePointGrid_eq_alphaGrid, alphaGrid_card (by omega) (by omega) hd]

/-- For $d > 0$, `Papers.arxiv_2405_12945.ninePointGrid d` lies in $[0, d] \times [0, d^{-1}]$. -/
theorem ninePointGrid_subset_unitRectangle {d : ℝ} (hd : 0 < d) :
    (ninePointGrid d : Set (EuclideanSpace ℝ (Fin 2))) ⊆ EuclideanGeometry.unitRectangle d := by
  rw [ninePointGrid_eq_alphaGrid]
  exact alphaGrid_subset_unitRectangle (by omega) (by omega) hd

/-- For $d > 0$, every $4$-point subset of `ninePointGrid d` has convex-hull area at least
$1 / 4$. -/
theorem one_fourth_le_minHullArea_ninePointGrid {d : ℝ} (hd : 0 < d) :
    (1 : ℝ) / 4 ≤ EuclideanGeometry.minHullArea 4 (ninePointGrid d) := by
  rw [ninePointGrid_eq_alphaGrid]
  have h := one_div_two_mul_sub_one_le_minHullArea_alphaGrid (k := 4) (α := 3)
    (by omega) (by omega) hd
  norm_num at h
  exact h

/-- The $3 \times 3$ grid configuration establishes $\Delta_4'(9) \ge 1 / 4$ over unit-area
rectangles. -/
theorem one_fourth_le_heilbronnRect_four_nine :
    (1 : ℝ) / 4 ≤ EuclideanGeometry.heilbronnRect 4 9 := by
  have h := one_div_two_mul_sub_one_le_heilbronnRect (k := 4) (α := 3) (by omega) (by omega)
  norm_num at h
  exact h

/-- The $3 \times 3$ grid configuration in $[0, 1]^2$ establishes $\Delta_4(9) \ge 1 / 4$. -/
theorem one_fourth_le_heilbronnSquare_four_nine :
    (1 : ℝ) / 4 ≤ EuclideanGeometry.heilbronnSquare 4 9 := by
  have h := one_div_two_mul_sub_one_le_heilbronnSquare (k := 4) (α := 3) (by omega) (by omega)
  norm_num at h
  exact h

end NinePointGrid

/-- Bridge identifying `Papers.arxiv_2405_12945.alphaGrid` with the shared rectangular grid
`EuclideanGeometry.heilbronnGrid` whenever $1 \le \alpha$ and $2 \le k$. -/
theorem alphaGrid_eq_heilbronnGrid {k α : ℕ} (hk : 2 ≤ k) (hα : 1 ≤ α) (d : ℝ) :
    alphaGrid k α d = EuclideanGeometry.heilbronnGrid α (k - 1) d := by
  have hα_sub : ((α - 1 : ℕ) : ℝ) = (α : ℝ) - 1 := by
    rw [Nat.cast_sub hα, Nat.cast_one]
  have hk_sub : ((k - 1 - 1 : ℕ) : ℝ) = (k : ℝ) - 2 := by
    have h1 : k - 1 - 1 = k - 2 := by omega
    rw [h1, Nat.cast_sub hk, Nat.cast_ofNat]
  ext p
  rw [mem_alphaGrid_iff, EuclideanGeometry.mem_heilbronnGrid_iff, hα_sub, hk_sub]
  constructor
  · rintro ⟨i, j, rfl⟩
    exact ⟨i.1, i.2, j.1, j.2, rfl⟩
  · rintro ⟨i, hi, j, hj, rfl⟩
    exact ⟨⟨i, hi⟩, ⟨j, hj⟩, rfl⟩

/-- `Papers.arxiv_2405_12945.sixPointGrid` coincides with
`EuclideanGeometry.heilbronnGrid 2 3`. -/
theorem sixPointGrid_eq_heilbronnGrid (d : ℝ) :
    sixPointGrid d = EuclideanGeometry.heilbronnGrid 2 3 d := by
  rw [sixPointGrid_eq_alphaGrid, alphaGrid_eq_heilbronnGrid (by omega) (by omega)]

/-- `Papers.arxiv_2405_12945.ninePointGrid` coincides with
`EuclideanGeometry.heilbronnGrid 3 3`. -/
theorem ninePointGrid_eq_heilbronnGrid (d : ℝ) :
    ninePointGrid d = EuclideanGeometry.heilbronnGrid 3 3 d := by
  rw [ninePointGrid_eq_alphaGrid, alphaGrid_eq_heilbronnGrid (by omega) (by omega)]

/-! ### Intended-Domain Non-Vacuity Checks -/

section NonVacuity

/-- Intended-domain non-vacuity check: `sixPointGrid` and `ninePointGrid` jointly inhabit a
non-square unit-area rectangle $[0, d] \times [0, d^{-1}]$ ($0 < d \le 1$) with the required
cardinalities and minimum $4$-point hull area lower bounds. -/
theorem nonvacuity_sixPointGrid_and_ninePointGrid :
    ∃ (d : ℝ) (P₆ P₉ : Finset (EuclideanSpace ℝ (Fin 2))),
      0 < d ∧ d ≤ 1 ∧
      P₆.card = 6 ∧ (P₆ : Set _) ⊆ EuclideanGeometry.unitRectangle d ∧
      1 / 2 ≤ EuclideanGeometry.minHullArea 4 P₆ ∧
      P₉.card = 9 ∧ (P₉ : Set _) ⊆ EuclideanGeometry.unitRectangle d ∧
      1 / 4 ≤ EuclideanGeometry.minHullArea 4 P₉ := by
  have hd : (0 : ℝ) < 1 / 2 := by norm_num
  exact ⟨1 / 2, sixPointGrid (1 / 2), ninePointGrid (1 / 2), hd, by norm_num,
    sixPointGrid_card hd, sixPointGrid_subset_unitRectangle hd,
    one_half_le_minHullArea_sixPointGrid hd, ninePointGrid_card hd,
    ninePointGrid_subset_unitRectangle hd, one_fourth_le_minHullArea_ninePointGrid hd⟩

end NonVacuity

end Papers.arxiv_2405_12945
