module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nóra Frankl, Attila Jung, István Tomon,
   "The quantitative fractional Helly theorem", arXiv:2402.12268,
   https://arxiv.org/abs/2402.12268, DOI: https://doi.org/10.1007/s11856-025-2862-7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.MinCircumSimplex
public import PaperLib.Geometry.Convex.QuantitativeHelly
public import Papers.arxiv_2402_12268.Section2
public import Papers.arxiv_2402_12268.Section4

import PaperLib.Geometry.HyperplaneArrangement.Regions

/-!
# Section 6 (Part 1): Quantitative Fractional Helly Theorem for Diameter (Theorem 1.4)

This module formalizes Gale's diameter simplex lemma, Claim 6.2, diameter sparsification, Weak
Quantitative Colorful Helly for diameter, and Theorem 1.4 (`thm:QFHdiameter_d+1`) from Section 6
of Nóra Frankl, Attila Jung, and István Tomon, *The quantitative fractional Helly theorem*
(`arXiv:2402.12268`), inside `namespace Papers.arxiv_2402_12268` (see `Section6PQ.lean` for
Theorem 1.5):

1. **Gale's circumscribing diameter simplex lemma** (`exists_simplex_containing_of_ediam_le`):
   every subset `K ⊆ EuclideanSpace ℝ (Fin d)` (`1 ≤ d`) of extended diameter at most
   `ENNReal.ofReal ε` (`0 < ε`) lies inside a nondegenerate `d`-simplex `S` of extended diameter
   at most `ENNReal.ofReal (3 * d * ε)`, cut out by `d + 1` closed halfspaces with nonzero normals.
2. **Diameter removal bound (Claim 6.2)** (`half_le_ediam_sdiff_iUnion_of_le`): if `C` is a convex
   set in `EuclideanSpace ℝ (Fin d)` of extended diameter at least `1` and `S` is a union of at
   most `m.choose s` sets of extended diameter at most `ENNReal.ofReal (c₁ * ε)` with
   `0 ≤ ε ≤ ε₀(s, m, c₁)`, then `ENNReal.ofReal (1 / 2) ≤ Metric.ediam (C \ S)`.
3. **Diameter rainbow sparsification and Weak Quantitative Colorful Helly**
   (`IsDiameterRainbowTuple`, `exists_sparsify_rainbow_diameter`,
   `weak_quantitative_colorful_helly_diameter`): adapting Lemma 4.1 and Lemma 4.2 to extended
   diameter via Claim 6.2 and segment-cutting across hyperplane arrangement sign strata.
4. **Quantitative Fractional Helly theorem for diameter (`(d + 1)`-tuples, Theorem 1.4 /
   `thm:QFHdiameter_d+1`)** (`quantitative_fractional_helly_diameter_succ`,
   `quantitative_fractional_helly_diameter_succ_finset`,
   `exists_quantitative_fractional_helly_diameter_succ`): combining
   `weak_quantitative_colorful_helly_diameter` (`s = 2 * d`), hypergraph supersaturation
   (`exists_supersaturation_fin`), and Soberón's `(2 * d)`-tuple diameter fractional Helly theorem
   (`Convex.fractional_helly_diameter_two_mul`).

## Main declarations

- `Papers.arxiv_2402_12268.exists_simplex_containing_of_ediam_le`
- `Papers.arxiv_2402_12268.half_le_ediam_sdiff_iUnion_of_le`
- `Papers.arxiv_2402_12268.IsDiameterRainbowTuple`,
  `Papers.arxiv_2402_12268.isDiameterRainbowTuple_def`,
  `Papers.arxiv_2402_12268.isDiameterRainbowTuple_iff`
- `Papers.arxiv_2402_12268.exists_sparsify_rainbow_diameter`
- `Papers.arxiv_2402_12268.weak_quantitative_colorful_helly_diameter`
- `Papers.arxiv_2402_12268.quantitative_fractional_helly_diameter_succ`,
  `Papers.arxiv_2402_12268.quantitative_fractional_helly_diameter_succ_finset`,
  `Papers.arxiv_2402_12268.exists_quantitative_fractional_helly_diameter_succ`

## Source correspondence

Source file: `main.tex` (`arXiv:2402.12268`), Section 6:
- Gale's diameter simplex lemma (lines 325–327): `exists_simplex_containing_of_ediam_le`.
- Claim 6.2 (lines 331–333): `half_le_ediam_sdiff_iUnion_of_le`.
- Theorem 1.4 (`thm:QFHdiameter_d+1`, lines 116–118 and 335):
  `quantitative_fractional_helly_diameter_succ`,
  `quantitative_fractional_helly_diameter_succ_finset`,
  `exists_quantitative_fractional_helly_diameter_succ`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_12268

open Convex Filter HyperplaneArrangement MeasureTheory Metric Module Set Topology
open scoped ENNReal Finset Matrix Pointwise

/-! ### 1. Gale's Diameter Simplex Lemma and Halfspace Decomposition -/

private lemma exists_simplex_halfspaces_sec6 {d : ℕ} (hd : 1 ≤ d)
    (Simp : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    ∃ f : Fin (d + 1) → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) × ℝ,
      (∀ k, (f k).1 ≠ 0) ∧
      convexHull ℝ (Set.range Simp.points) = ⋂ k : Fin (d + 1), {x | eval (f k) x ≤ 0} := by
  obtain ⟨g, c, hEq⟩ := Convex.exists_halfspaces_eq_convexHull_simplex Simp
  refine ⟨fun k ↦ (g k, c k), fun k hk0 ↦ ?_, ?_⟩
  · have h0_mem : Simp.points 0 ∈ convexHull ℝ (Set.range Simp.points) :=
      subset_convexHull ℝ _ ⟨0, rfl⟩
    have h0_le : ∀ j : Fin (d + 1), g j (Simp.points 0) ≤ c j := fun j ↦
      mem_iInter.mp (hEq ▸ h0_mem) j
    let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] (Fin d → ℝ) :=
      { toFun := fun v j ↦ g (k.succAbove j) v
        map_add' := fun u v ↦ by ext j; exact map_add _ u v
        map_smul' := fun r v ↦ by ext j; exact map_smul _ r v }
    have hex_ray : ∃ v : EuclideanSpace ℝ (Fin d), v ≠ 0 ∧ ∀ j : Fin (d + 1), g j v ≤ 0 := by
      by_cases hinj : Function.Injective L
      · have hsurj : Function.Surjective L :=
          (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
            (by rw [finrank_euclideanSpace_fin, Module.finrank_pi, Fintype.card_fin])).mp hinj
        obtain ⟨v, hv⟩ := hsurj (fun _ ↦ -1)
        refine ⟨v, fun hv0 ↦ ?_, fun j ↦ ?_⟩
        · have h0 := congrFun (hv0 ▸ map_zero L : L v = 0) ⟨0, hd⟩
          rw [hv] at h0
          norm_num at h0
        · by_cases hjk : j = k
          · subst hjk; dsimp only at hk0; simp [hk0]
          · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hjk
            have hm := congrFun hv m
            change g (k.succAbove m) v = -1 at hm
            linarith
      · rw [injective_iff_map_eq_zero] at hinj
        push Not at hinj
        obtain ⟨v, hvL, hv0⟩ := hinj
        refine ⟨v, hv0, fun j ↦ ?_⟩
        by_cases hjk : j = k
        · subst hjk; dsimp only at hk0; simp [hk0]
        · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hjk
          have hm := congrFun hvL m
          change g (k.succAbove m) v = 0 at hm
          linarith
    obtain ⟨v, hv0, hgv⟩ := hex_ray
    have hray_sub : ∀ t : ℝ, 0 ≤ t →
        Simp.points 0 + t • v ∈ convexHull ℝ (Set.range Simp.points) := by
      intro t ht
      rw [hEq, mem_iInter]
      intro j
      change g j (Simp.points 0 + t • v) ≤ c j
      rw [map_add, map_smul, smul_eq_mul]
      nlinarith [h0_le j, hgv j]
    obtain ⟨R, hR⟩ :=
      ((Set.finite_range Simp.points).isCompact_convexHull (𝕜 := ℝ)).isBounded.subset_closedBall
        (Simp.points 0)
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    set t : ℝ := (|R| + 1) / ‖v‖
    have ht_nonneg : 0 ≤ t := by positivity
    have hmem := hR (hray_sub t ht_nonneg)
    rw [mem_closedBall, dist_self_add_left, norm_smul, Real.norm_of_nonneg ht_nonneg] at hmem
    have hval : t * ‖v‖ = |R| + 1 := div_mul_cancel₀ _ hv_pos.ne'
    linarith [le_abs_self R]
  · ext x
    rw [hEq]
    simp only [mem_iInter, mem_ofPred_eq, eval_def, sub_nonpos]

/-- **Gale's diameter simplex lemma (with halfspace representation, Section 6).** For `1 ≤ d`,
`0 < ε`, and any subset `K ⊆ EuclideanSpace ℝ (Fin d)` with `Metric.ediam K ≤ ENNReal.ofReal ε`,
there exist a nondegenerate `d`-simplex `S` containing `K` with
`Metric.ediam (convexHull ℝ (Set.range S.points)) ≤ ENNReal.ofReal (3 * d * ε)` and `d + 1` closed
affine halfspaces `{x | eval (f k) x ≤ 0}` (`(f k).1 ≠ 0`) whose intersection is
`convexHull ℝ (Set.range S.points)`. -/
theorem exists_simplex_containing_of_ediam_le {d : ℕ} (hd : 1 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} {ε : ℝ} (hε : 0 < ε)
    (hK_diam : Metric.ediam K ≤ ENNReal.ofReal ε) :
    ∃ (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
      (f : Fin (d + 1) → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) × ℝ),
      K ⊆ convexHull ℝ (Set.range S.points) ∧
      Metric.ediam (convexHull ℝ (Set.range S.points)) ≤ ENNReal.ofReal (3 * (d : ℝ) * ε) ∧
      (∀ k, (f k).1 ≠ 0) ∧
      convexHull ℝ (Set.range S.points) = ⋂ k : Fin (d + 1), {x | eval (f k) x ≤ 0} := by
  obtain ⟨S, hsub, hdiam⟩ := Convex.exists_affineSimplex_containing_diam_le_of_le hd hε hK_diam
  obtain ⟨f, hf_ne, hf_eq⟩ := exists_simplex_halfspaces_sec6 hd S
  exact ⟨S, f, hsub, hdiam, hf_ne, hf_eq⟩

/-! ### 2. Claim 6.2: Removing Small-Diameter Sets Preserves Diameter `≥ 1 / 2` -/

/-- **Claim 6.2 (`sect:diameter`).** Let `C ⊆ EuclideanSpace ℝ (Fin d)` be a convex set of extended
diameter at least `1` and let `S = ⋃ i ∈ I, S i` be a union of at most `m.choose s` sets of
extended diameter at most `ENNReal.ofReal (c₁ * ε)` (`0 ≤ c₁`). If `0 ≤ ε ≤ ε₀(s, m, c₁)`, then
`ENNReal.ofReal (1 / 2) ≤ Metric.ediam (C \ ⋃ i ∈ I, S i)`. -/
theorem half_le_ediam_sdiff_iUnion_of_le {d : ℕ} (s m : ℕ) {c₁ : ℝ} (hc₁ : 0 ≤ c₁) :
    ∃ ε₀ > 0, ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ ε₀ →
      ∀ {C : Set (EuclideanSpace ℝ (Fin d))}, Convex ℝ C →
        1 ≤ Metric.ediam C →
        ∀ {ι : Type*} (I : Finset ι) (S : ι → Set (EuclideanSpace ℝ (Fin d))),
          #I ≤ m.choose s →
          (∀ i ∈ I, Metric.ediam (S i) ≤ ENNReal.ofReal (c₁ * ε)) →
          ENNReal.ofReal (1 / 2) ≤ Metric.ediam (C \ ⋃ i ∈ I, S i) := by
  classical
  let N : ℕ := m.choose s
  let M : ℕ := 6 * (N + 1)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  set ε₀ : ℝ := 1 / (8 * (c₁ + 1) * (M : ℝ))
  refine ⟨ε₀, by positivity, fun {ε} hε_nn hε_le {C} hC hC_diam {ι} I S hI_card hS_diam ↦ ?_⟩
  have hlt_ediam : ENNReal.ofReal (3 / 4) < Metric.ediam C := by
    calc ENNReal.ofReal (3 / 4) < ENNReal.ofReal 1 :=
          (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
      _ = 1 := ENNReal.ofReal_one
      _ ≤ Metric.ediam C := hC_diam
  have hex_pair : ∃ x ∈ C, ∃ y ∈ C, ENNReal.ofReal (3 / 4) < edist x y := by
    by_contra hnone; push Not at hnone
    exact not_le_of_gt hlt_ediam (Metric.ediam_le_iff.mpr hnone)
  obtain ⟨x, hxC, y, hyC, hxy_edist⟩ := hex_pair
  have hxy_dist : (3 / 4 : ℝ) < dist x y := by
    by_contra hle
    push Not at hle
    have hed : edist x y ≤ ENNReal.ofReal (3 / 4) := by
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal hle
    exact not_lt_of_ge hed hxy_edist
  let z : ℕ → EuclideanSpace ℝ (Fin d) :=
    fun k ↦ (1 - (k : ℝ) / (M : ℝ)) • x + ((k : ℝ) / (M : ℝ)) • y
  have hz_memC : ∀ k : ℕ, k ≤ M → z k ∈ C := by
    intro k hkM
    have hk_le : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hkM
    have h1 : 0 ≤ 1 - (k : ℝ) / (M : ℝ) := sub_nonneg.mpr ((div_le_one hM_pos).mpr hk_le)
    have h2 : 0 ≤ (k : ℝ) / (M : ℝ) := div_nonneg (Nat.cast_nonneg k) hM_pos.le
    exact hC hxC hyC h1 h2 (sub_add_cancel 1 _)
  have hz_dist : ∀ j k : ℕ, j ≤ k →
      (((k : ℝ) - (j : ℝ)) / (M : ℝ)) * dist x y = dist (z j) (z k) := by
    intro j k hjk
    have hdiff : z k - z j = (((k : ℝ) - (j : ℝ)) / (M : ℝ)) • (y - x) := by
      dsimp only [z]
      module
    have hnn : 0 ≤ ((k : ℝ) - (j : ℝ)) / (M : ℝ) :=
      div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hjk)) hM_pos.le
    calc (((k : ℝ) - (j : ℝ)) / (M : ℝ)) * dist x y
        = ‖(((k : ℝ) - (j : ℝ)) / (M : ℝ)) • (y - x)‖ := by
            rw [norm_smul, Real.norm_of_nonneg hnn, ← dist_eq_norm, dist_comm]
      _ = ‖z k - z j‖ := by rw [← hdiff]
      _ = dist (z j) (z k) := by rw [← dist_eq_norm, dist_comm]
  have hsmall_eps : c₁ * ε < 3 / (4 * (M : ℝ)) := by
    have h1 : c₁ * ε ≤ (c₁ + 1) * ε₀ :=
      mul_le_mul (by linarith) hε_le hε_nn (by positivity)
    have h2 : (c₁ + 1) * ε₀ = 1 / (8 * (M : ℝ)) := by
      dsimp only [ε₀]
      have hc : (0 : ℝ) < c₁ + 1 := by positivity
      field_simp [hc.ne', hM_pos.ne']
    have h3 : 1 / (8 * (M : ℝ)) < 3 / (4 * (M : ℝ)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have hnot_both : ∀ i ∈ I, ∀ j k : ℕ, j < k → z j ∈ S i → z k ∈ S i → False := by
    intro i hi j k hjk hzj hzk
    have hstep_ge : (1 : ℝ) ≤ (k : ℝ) - (j : ℝ) := by
      have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hjk
      linarith
    have hd_ge : 3 / (4 * (M : ℝ)) ≤ dist (z j) (z k) := by
      rw [← hz_dist j k hjk.le]
      calc 3 / (4 * (M : ℝ)) = (1 / (M : ℝ)) * (3 / 4) := by ring
        _ ≤ (((k : ℝ) - (j : ℝ)) / (M : ℝ)) * dist x y :=
          mul_le_mul (div_le_div_of_nonneg_right hstep_ge hM_pos.le) hxy_dist.le
            (by norm_num) (by positivity)
    have hed_le : ENNReal.ofReal (dist (z j) (z k)) ≤ ENNReal.ofReal (c₁ * ε) := by
      rw [← edist_dist]
      exact (Metric.edist_le_ediam_of_mem hzj hzk).trans (hS_diam i hi)
    have hd_le : dist (z j) (z k) ≤ c₁ * ε :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hed_le
    linarith
  have hex_free : ∀ offset : ℕ, ∃ a : Fin (N + 1), z (offset + a.1) ∉ ⋃ i ∈ I, S i := by
    intro offset
    by_contra hall
    push Not at hall
    have hex_i : ∀ a : Fin (N + 1), ∃ i ∈ I, z (offset + a.1) ∈ S i := fun a ↦ by
      simpa [mem_iUnion] using hall a
    choose f hfI hfz using hex_i
    have hfinj : Function.Injective f := fun a b hab ↦ by
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hnot_both (f a) (hfI a) (offset + a.1) (offset + b.1) (by omega)
          (hfz a) (hab ▸ hfz b)
      · exact hnot_both (f a) (hfI a) (offset + b.1) (offset + a.1) (by omega)
          (hab ▸ hfz b) (hfz a)
    have hle : N + 1 ≤ #I := by
      calc N + 1 = #(Finset.univ : Finset (Fin (N + 1))) := by simp
        _ = #((Finset.univ : Finset (Fin (N + 1))).image f) :=
            (Finset.card_image_of_injective _ hfinj).symm
        _ ≤ #I := Finset.card_le_card fun i hi ↦ by
            obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hi
            exact hfI a
    have hN_eq : N = m.choose s := rfl
    omega
  obtain ⟨a, ha_free⟩ := hex_free 0
  obtain ⟨b, hb_free⟩ := hex_free (5 * (N + 1))
  let k₁ : ℕ := a.1
  let k₂ : ℕ := 5 * (N + 1) + b.1
  have hk₁_mem : z k₁ ∈ C \ ⋃ i ∈ I, S i :=
    ⟨hz_memC k₁ (by have := a.2; dsimp only [k₁, M]; omega),
      by simpa [k₁] using ha_free⟩
  have hk₂_mem : z k₂ ∈ C \ ⋃ i ∈ I, S i :=
    ⟨hz_memC k₂ (by have := b.2; dsimp only [k₂, M]; omega), hb_free⟩
  have hk_gap : 4 * (N + 1) ≤ k₂ - k₁ := by
    have := a.2
    dsimp only [k₁, k₂]
    omega
  have hdist_half : (1 / 2 : ℝ) ≤ dist (z k₁) (z k₂) := by
    rw [← hz_dist k₁ k₂ (by omega)]
    have hgap_r : 4 * ((N : ℝ) + 1) ≤ (k₂ : ℝ) - (k₁ : ℝ) := by
      have : k₁ + 4 * (N + 1) ≤ k₂ := by omega
      have hcast : (k₁ : ℝ) + 4 * ((N : ℝ) + 1) ≤ (k₂ : ℝ) := by exact_mod_cast this
      linarith
    have hratio : (2 / 3 : ℝ) ≤ ((k₂ : ℝ) - (k₁ : ℝ)) / (M : ℝ) := by
      rw [le_div_iff₀ hM_pos]
      have hM_r : (M : ℝ) = 6 * ((N : ℝ) + 1) := by dsimp only [M]; push_cast; ring
      linarith
    nlinarith
  calc ENNReal.ofReal (1 / 2)
      ≤ ENNReal.ofReal (dist (z k₁) (z k₂)) := ENNReal.ofReal_le_ofReal hdist_half
    _ = edist (z k₁) (z k₂) := (edist_dist _ _).symm
    _ ≤ Metric.ediam (C \ ⋃ i ∈ I, S i) := Metric.edist_le_ediam_of_mem hk₁_mem hk₂_mem

/-! ### 3. Diameter Rainbow Tuples, Sparsification, and Colorful Helly -/

/-- A `(d + 1)`-tuple of `m`-element families
`ℱ : Fin (d + 1) → Fin m → Set (EuclideanSpace ℝ (Fin d))`
is `(m, α, s, ε)`-diameter-rainbow if every member `ℱ i j` is convex, every rainbow selection
`sel : Fin (d + 1) → Fin m` satisfies `ENNReal.ofReal α ≤ Metric.ediam (⋂ i, ℱ i (sel i))`, and
every `s`-element subfamily `I : Finset (Fin m)` within any color class `i` satisfies
`Metric.ediam (⋂ j ∈ I, ℱ i j) ≤ ENNReal.ofReal ε`. -/
def IsDiameterRainbowTuple {d m : ℕ} (α : ℝ) (s : ℕ) (ε : ℝ)
    (ℱ : Fin (d + 1) → Fin m → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ i j, Convex ℝ (ℱ i j)) ∧
  (∀ sel : Fin (d + 1) → Fin m, ENNReal.ofReal α ≤ Metric.ediam (⋂ i, ℱ i (sel i))) ∧
  (∀ (i : Fin (d + 1)) (I : Finset (Fin m)), I.card = s →
    Metric.ediam (⋂ j ∈ I, ℱ i j) ≤ ENNReal.ofReal ε)

/-- Definitional unfolding of `IsDiameterRainbowTuple`. -/
theorem isDiameterRainbowTuple_def {d m : ℕ} (α : ℝ) (s : ℕ) (ε : ℝ)
    (ℱ : Fin (d + 1) → Fin m → Set (EuclideanSpace ℝ (Fin d))) :
    IsDiameterRainbowTuple α s ε ℱ =
      ((∀ i j, Convex ℝ (ℱ i j)) ∧
       (∀ sel : Fin (d + 1) → Fin m, ENNReal.ofReal α ≤ Metric.ediam (⋂ i, ℱ i (sel i))) ∧
       (∀ (i : Fin (d + 1)) (I : Finset (Fin m)), I.card = s →
         Metric.ediam (⋂ j ∈ I, ℱ i j) ≤ ENNReal.ofReal ε)) :=
  rfl

/-- Characterization of `IsDiameterRainbowTuple`. -/
@[simp, grind =]
theorem isDiameterRainbowTuple_iff {d m : ℕ} {α : ℝ} {s : ℕ} {ε : ℝ}
    {ℱ : Fin (d + 1) → Fin m → Set (EuclideanSpace ℝ (Fin d))} :
    IsDiameterRainbowTuple α s ε ℱ ↔
      (∀ i j, Convex ℝ (ℱ i j)) ∧
      (∀ sel : Fin (d + 1) → Fin m, ENNReal.ofReal α ≤ Metric.ediam (⋂ i, ℱ i (sel i))) ∧
      (∀ (i : Fin (d + 1)) (I : Finset (Fin m)), I.card = s →
        Metric.ediam (⋂ j ∈ I, ℱ i j) ≤ ENNReal.ofReal ε) :=
  Iff.rfl

private lemma exists_sign_interval_segment {d L : ℕ}
    (A : Fin L → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) × ℝ)
    {p q : EuclideanSpace ℝ (Fin d)} :
    ∃ (a₀ b₀ : ℝ) (σ₀ : Fin L → SignType),
      0 ≤ a₀ ∧ a₀ < b₀ ∧ b₀ ≤ 1 ∧
      1 / ((L : ℝ) + 1) ≤ b₀ - a₀ ∧
      ∀ t ∈ Set.Ioo a₀ b₀, (1 - t) • p + t • q ∈ faceOfSign A σ₀ := by
  classical
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ (1 - t) • p + t • q
  have hγ_eval : ∀ (e : Fin L) (t : ℝ),
      eval (A e) (γ t) = eval (A e) p + t * (A e).1 (q - p) := by
    intro e t
    dsimp only [γ, eval_def]
    rw [map_add, map_smul, map_smul, map_sub, smul_eq_mul, smul_eq_mul]
    ring
  let badSet : Finset ℝ :=
    (Finset.univ : Finset (Fin L)).biUnion fun e ↦
      if (A e).1 (q - p) = 0 then ∅ else {-eval (A e) p / (A e).1 (q - p)}
  have hbad_card : #badSet ≤ L := by
    calc #badSet ≤ ∑ e : Fin L,
          #(if (A e).1 (q - p) = 0 then (∅ : Finset ℝ)
            else {-eval (A e) p / (A e).1 (q - p)}) := Finset.card_biUnion_le
      _ ≤ ∑ _e : Fin L, 1 := Finset.sum_le_sum fun e _ ↦ by split_ifs <;> simp
      _ = L := by simp
  let pts : Finset ℝ := (badSet.filter (fun t ↦ 0 < t ∧ t < 1)) ∪ {0, 1}
  have h0_pts : (0 : ℝ) ∈ pts := by simp [pts]
  have h1_pts : (1 : ℝ) ∈ pts := by simp [pts]
  have hpts_bounds : ∀ t ∈ pts, 0 ≤ t ∧ t ≤ 1 := by
    intro t ht
    rcases Finset.mem_union.mp ht with ht1 | ht2
    · obtain ⟨ht0, ht1'⟩ := (Finset.mem_filter.mp ht1).2
      exact ⟨ht0.le, ht1'.le⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ht2
      rcases ht2 with rfl | rfl <;> norm_num
  have hpts_card_le : #pts ≤ L + 2 := by
    calc #pts ≤ #(badSet.filter (fun t ↦ 0 < t ∧ t < 1)) + #({0, 1} : Finset ℝ) :=
          Finset.card_union_le _ _
      _ ≤ #badSet + 2 := Nat.add_le_add (Finset.card_filter_le _ _) Finset.card_le_two
      _ ≤ L + 2 := Nat.add_le_add_right hbad_card 2
  set K : ℕ := #pts
  have hK_ge2 : 2 ≤ K := by
    have hsub : ({0, 1} : Finset ℝ) ⊆ pts := fun x hx ↦ Finset.mem_union_right _ hx
    have hcard01 : #({0, 1} : Finset ℝ) = 2 := Finset.card_pair zero_ne_one
    linarith [Finset.card_le_card hsub]
  let uIso : Fin K ≃o ↥pts := pts.orderIsoOfFin rfl
  let u : Fin K → ℝ := fun k ↦ (uIso k).1
  have hu_mem : ∀ k : Fin K, u k ∈ pts := fun k ↦ (uIso k).2
  have hu_0 : u ⟨0, by omega⟩ = 0 := by
    refine le_antisymm ?_ (hpts_bounds _ (hu_mem _)).1
    obtain ⟨k0, hk0⟩ := uIso.surjective ⟨0, h0_pts⟩
    have hle : u ⟨0, by omega⟩ ≤ u k0 := uIso.monotone (Nat.zero_le k0.1)
    have hk0_val : u k0 = 0 := congrArg Subtype.val hk0
    linarith
  have hu_last : u ⟨K - 1, by omega⟩ = 1 := by
    refine le_antisymm (hpts_bounds _ (hu_mem _)).2 ?_
    obtain ⟨k1, hk1⟩ := uIso.surjective ⟨1, h1_pts⟩
    have hk1_le : k1.1 ≤ K - 1 := Nat.le_sub_one_of_lt k1.2
    have hle : u k1 ≤ u ⟨K - 1, by omega⟩ := uIso.monotone hk1_le
    have hk1_val : u k1 = 1 := congrArg Subtype.val hk1
    linarith
  have hsum_gaps : ∑ j : Fin (K - 1),
      (u ⟨j.1 + 1, by omega⟩ - u ⟨j.1, by omega⟩) = 1 := by
    have hrange : (∑ j : Fin (K - 1), (u ⟨j.1 + 1, by omega⟩ - u ⟨j.1, by omega⟩)) =
        ∑ m ∈ Finset.range (K - 1),
          ((if h : m + 1 < K then u ⟨m + 1, h⟩ else 0) -
           (if h : m < K then u ⟨m, h⟩ else 0)) := by
      refine Finset.sum_bij (fun (j : Fin (K - 1)) _ ↦ j.1)
        (fun j _ ↦ Finset.mem_range.mpr j.2)
        (fun a _ b _ h ↦ Fin.ext h)
        (fun m hm ↦ ⟨⟨m, Finset.mem_range.mp hm⟩, Finset.mem_univ _, rfl⟩)
        (fun j _ ↦ by
          have h1 : j.1 + 1 < K := by omega
          have h2 : j.1 < K := by omega
          simp [h1, h2])
    rw [hrange, Finset.sum_range_sub (fun m ↦ if h : m < K then u ⟨m, h⟩ else 0)]
    have h1 : K - 1 < K := by omega
    have h2 : 0 < K := by omega
    simp [h1, h2, hu_last, hu_0]
  have hex_gap : ∃ j₀ : Fin (K - 1),
      1 / ((L : ℝ) + 1) ≤ u ⟨j₀.1 + 1, by omega⟩ - u ⟨j₀.1, by omega⟩ := by
    by_contra hall; push Not at hall
    have hne : (Finset.univ : Finset (Fin (K - 1))).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hlt : ∑ j : Fin (K - 1), (u ⟨j.1 + 1, by omega⟩ - u ⟨j.1, by omega⟩) <
        ∑ _j : Fin (K - 1), (1 / ((L : ℝ) + 1)) :=
      Finset.sum_lt_sum_of_nonempty hne fun j _ ↦ hall j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    have hle1 : ((K - 1 : ℕ) : ℝ) * (1 / ((L : ℝ) + 1)) ≤ 1 := by
      have hKL : ((K - 1 : ℕ) : ℝ) ≤ (L : ℝ) + 1 := by
        have : K - 1 ≤ L + 1 := by omega
        exact_mod_cast this
      rw [mul_one_div, div_le_one (by positivity)]
      exact hKL
    linarith
  obtain ⟨j₀, hj₀_gap⟩ := hex_gap
  set a₀ : ℝ := u ⟨j₀.1, by omega⟩
  set b₀ : ℝ := u ⟨j₀.1 + 1, by omega⟩
  have ha₀_ge0 : 0 ≤ a₀ := (hpts_bounds a₀ (hu_mem _)).1
  have hb₀_le1 : b₀ ≤ 1 := (hpts_bounds b₀ (hu_mem _)).2
  have ha₀_lt_b₀ : a₀ < b₀ := uIso.strictMono (by simp [Fin.lt_def])
  have hIoo_not_bad : ∀ t ∈ Set.Ioo a₀ b₀, t ∉ badSet := by
    intro t ht ht_bad
    have ht_pts : t ∈ pts := Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨ht_bad, lt_of_le_of_lt ha₀_ge0 ht.1, lt_of_lt_of_le ht.2 hb₀_le1⟩)
    obtain ⟨kt, hkt⟩ := uIso.surjective ⟨t, ht_pts⟩
    have hkt_val : u kt = t := congrArg Subtype.val hkt
    have hlt1 : (⟨j₀.1, by omega⟩ : Fin K) < kt := by
      refine uIso.lt_iff_lt.mp (Subtype.mk_lt_mk.mpr ?_)
      change u ⟨j₀.1, by omega⟩ < u kt
      rw [hkt_val]
      exact ht.1
    have hlt2 : kt < (⟨j₀.1 + 1, by omega⟩ : Fin K) := by
      refine uIso.lt_iff_lt.mp (Subtype.mk_lt_mk.mpr ?_)
      change u kt < u ⟨j₀.1 + 1, by omega⟩
      rw [hkt_val]
      exact ht.2
    have hlt1' : j₀.1 < kt.1 := hlt1
    have hlt2' : kt.1 < j₀.1 + 1 := hlt2
    omega
  set t_mid : ℝ := (a₀ + b₀) / 2
  have ht_mid_mem : t_mid ∈ Set.Ioo a₀ b₀ :=
    ⟨by dsimp [t_mid]; linarith, by dsimp [t_mid]; linarith⟩
  refine ⟨a₀, b₀, signVector A (γ t_mid), ha₀_ge0, ha₀_lt_b₀, hb₀_le1, hj₀_gap, fun t ht ↦ ?_⟩
  rw [mem_faceOfSign_iff]
  ext e
  rw [signVector_apply, signVector_apply]
  by_cases hslope : (A e).1 (q - p) = 0
  · rw [hγ_eval e t, hγ_eval e t_mid, hslope, mul_zero, mul_zero, add_zero]
  · have hne_of_mem : ∀ s ∈ Set.Ioo a₀ b₀, eval (A e) (γ s) ≠ 0 := by
      intro s hs hs0
      apply hIoo_not_bad s hs
      rw [Finset.mem_biUnion]
      refine ⟨e, Finset.mem_univ e, ?_⟩
      simp only [hslope, ↓reduceIte, Finset.mem_singleton]
      rw [hγ_eval] at hs0
      field_simp [hslope]
      linarith
    have hne_t := hne_of_mem t ht
    have hne_m := hne_of_mem t_mid ht_mid_mem
    have hcont : Continuous fun s : ℝ ↦ eval (A e) (γ s) := by
      have hlin : Continuous fun s : ℝ ↦ eval (A e) p + s * (A e).1 (q - p) :=
        continuous_const.add (continuous_id.mul continuous_const)
      convert hlin using 1
      ext s
      exact hγ_eval e s
    rcases lt_or_gt_of_ne hne_m with hm_neg | hm_pos
    · have ht_neg : eval (A e) (γ t) < 0 := by
        by_contra hnot; push Not at hnot
        have ht_pos : 0 < eval (A e) (γ t) := lt_of_le_of_ne hnot hne_t.symm
        rcases le_or_gt t t_mid with hle | hgt
        · obtain ⟨s, hs, hs0⟩ :=
            intermediate_value_Icc' hle hcont.continuousOn ⟨hm_neg.le, ht_pos.le⟩
          exact hne_of_mem s ⟨lt_of_lt_of_le ht.1 hs.1, lt_of_le_of_lt hs.2 ht_mid_mem.2⟩ hs0
        · obtain ⟨s, hs, hs0⟩ :=
            intermediate_value_Icc hgt.le hcont.continuousOn ⟨hm_neg.le, ht_pos.le⟩
          exact hne_of_mem s ⟨lt_of_lt_of_le ht_mid_mem.1 hs.1, lt_of_le_of_lt hs.2 ht.2⟩ hs0
      rw [sign_neg ht_neg, sign_neg hm_neg]
    · have ht_pos : 0 < eval (A e) (γ t) := by
        by_contra hnot; push Not at hnot
        have ht_neg : eval (A e) (γ t) < 0 := lt_of_le_of_ne hnot hne_t
        rcases le_or_gt t t_mid with hle | hgt
        · obtain ⟨s, hs, hs0⟩ :=
            intermediate_value_Icc hle hcont.continuousOn ⟨ht_neg.le, hm_pos.le⟩
          exact hne_of_mem s ⟨lt_of_lt_of_le ht.1 hs.1, lt_of_le_of_lt hs.2 ht_mid_mem.2⟩ hs0
        · obtain ⟨s, hs, hs0⟩ :=
            intermediate_value_Icc' hgt.le hcont.continuousOn ⟨ht_neg.le, hm_pos.le⟩
          exact hne_of_mem s ⟨lt_of_lt_of_le ht_mid_mem.1 hs.1, lt_of_le_of_lt hs.2 ht.2⟩ hs0
      rw [sign_pos ht_pos, sign_pos hm_pos]

/-- **Diameter Sparsification lemma (Section 6 analog of Lemma 4.1).** Given positive integers
`d, s, m`, there exist `ε₀ > 0`, `α > 0`, and `M ≥ m` such that for every `0 < ε ≤ ε₀` and every
`(M, 1, s, ε)`-diameter-rainbow `(d + 1)`-tuple `ℱ`, there exist an `m`-element family `ℱ*` of
convex sets in `EuclideanSpace ℝ (Fin d)` no `s` of whose members share a point, and `m`-element
subfamilies `ℱ₂', …, ℱ_{d+1}'` of `ℱ₂, …, ℱ_{d+1}`, such that `(ℱ*, ℱ₂', …, ℱ_{d+1}')` is
`(m, α, s, ε)`-diameter-rainbow. -/
theorem exists_sparsify_rainbow_diameter {d s m : ℕ} (hd : 1 ≤ d) (hs : 1 ≤ s) (hm : 1 ≤ m) :
    ∃ (ε₀ α : ℝ) (M : ℕ), 0 < ε₀ ∧ 0 < α ∧ m ≤ M ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
        ∀ {ℱ : Fin (d + 1) → Fin M → Set (EuclideanSpace ℝ (Fin d))},
          IsDiameterRainbowTuple 1 s ε ℱ →
          ∃ (ℱ_star : Fin m → Set (EuclideanSpace ℝ (Fin d)))
            (idx : Fin d → (Fin m ↪ Fin M)),
            (∀ I : Finset (Fin m), I.card = s → (⋂ j ∈ I, ℱ_star j) = ∅) ∧
            IsDiameterRainbowTuple α s ε
              (Fin.cases ℱ_star (fun k j ↦ ℱ k.succ (idx k j))) := by
  classical
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let numPairs : ℕ := m.choose s
  let numHyps : ℕ := numPairs * (d + 1)
  let q_bound : ℕ := 3 ^ numHyps + 1
  have hq_pos : 1 ≤ q_bound := Nat.le_add_left 1 _
  obtain ⟨ε_claim, hε_claim_pos, hClaim62⟩ :=
    half_le_ediam_sdiff_iUnion_of_le (d := d) s m (c₁ := 3 * (d : ℝ)) (by positivity)
  set ε_pigeon : ℝ :=
    1 / (24 * ((d : ℝ) + 1) * ((numHyps : ℝ) + 1) * ((numPairs : ℝ) + 2))
  set ε₀ : ℝ := min ε_claim ε_pigeon
  set α : ℝ := (1 / 4 : ℝ) / (2 * ((numHyps : ℝ) + 1))
  have hε₀_pos : 0 < ε₀ := lt_min hε_claim_pos (by positivity)
  have hα_pos : 0 < α := by positivity
  obtain ⟨M₀, hM₀_ge1, hRam⟩ :=
    exists_monochromatic_complete_partite_of_card_le.{0, 0} hd hm (Nat.pow_pos hq_pos)
  let M : ℕ := max M₀ m
  have hmM : m ≤ M := le_max_right M₀ m
  have hM_ge1 : 1 ≤ M := hm.trans hmM
  refine ⟨ε₀, α, M, hε₀_pos, hα_pos, hmM, fun {ε} hε_pos hε_le {ℱ} hRain ↦ ?_⟩
  obtain ⟨hconv, h1_diam, hs_diam⟩ := hRain
  let S_idx : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin m)).powersetCard s
  have hS_idx_card : #S_idx = numPairs := by
    simp [S_idx, numPairs, Finset.card_powersetCard]
  have hex_simp : ∀ I : S_idx,
      ∃ (Simp : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
        (f : Fin (d + 1) → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) × ℝ),
        (⋂ j ∈ I.1, ℱ 0 (Fin.castLE hmM j)) ⊆ convexHull ℝ (Set.range Simp.points) ∧
        Metric.ediam (convexHull ℝ (Set.range Simp.points)) ≤
          ENNReal.ofReal (3 * (d : ℝ) * ε) ∧
        (∀ k, (f k).1 ≠ 0) ∧
        convexHull ℝ (Set.range Simp.points) =
          ⋂ k : Fin (d + 1), {x | eval (f k) x ≤ 0} := by
    intro I
    have hI_card : I.1.card = s := (Finset.mem_powersetCard.mp I.2).2
    have hKI_diam : Metric.ediam (⋂ j ∈ I.1, ℱ 0 (Fin.castLE hmM j)) ≤ ENNReal.ofReal ε := by
      have hbi : (⋂ j ∈ I.1, ℱ 0 (Fin.castLE hmM j)) =
          ⋂ l ∈ I.1.image (Fin.castLE hmM), ℱ 0 l := by
        rw [Finset.set_biInter_finset_image]
      rw [hbi]
      refine hs_diam 0 (I.1.image (Fin.castLE hmM)) ?_
      rw [Finset.card_image_of_injective _ (Fin.castLE_injective hmM), hI_card]
    exact exists_simplex_containing_of_ediam_le hd hε_pos hKI_diam
  choose Simp fSimp hSimp_sub hSimp_diam hfSimp_ne hfSimp_eq using hex_simp
  let eIdx : Fin numPairs ≃ S_idx := (finCongr hS_idx_card.symm).trans S_idx.equivFin.symm
  let eHyp : Fin numHyps ≃ S_idx × Fin (d + 1) :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr eIdx (Equiv.refl _))
  let A : Fin numHyps → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) × ℝ :=
    fun idx ↦ fSimp (eHyp idx).1 (eHyp idx).2
  have hSign_card : Fintype.card (Fin numHyps → SignType) ≤ q_bound := by
    rw [Fintype.card_fun, Fintype.card_fin]
    have hsc : Fintype.card SignType = 3 := by decide
    rw [hsc]
    exact Nat.le_succ _
  let S : Set (EuclideanSpace ℝ (Fin d)) :=
    ⋃ I : S_idx, convexHull ℝ (Set.range (Simp I).points)
  have hSign_dichotomy : ∀ σ : Fin numHyps → SignType,
      faceOfSign A σ ⊆ S ∨ Disjoint (faceOfSign A σ) S := by
    intro σ
    by_cases hexI : ∃ I : S_idx, faceOfSign A σ ⊆ convexHull ℝ (Set.range (Simp I).points)
    · obtain ⟨I, hI⟩ := hexI
      exact Or.inl
        (hI.trans (subset_iUnion (fun J : S_idx ↦ convexHull ℝ (Set.range (Simp J).points)) I))
    · push Not at hexI
      right
      rw [Set.disjoint_iUnion_right]
      intro I
      have hnot_sub : ¬ (faceOfSign A σ ⊆ ⋂ k : Fin (d + 1), {x | eval (fSimp I k) x ≤ 0}) := by
        rw [← hfSimp_eq I]
        exact hexI I
      rw [Set.not_subset] at hnot_sub
      obtain ⟨x₀, hx₀_face, hx₀_not⟩ := hnot_sub
      simp only [mem_iInter, mem_ofPred_eq, not_forall, not_le] at hx₀_not
      obtain ⟨k₀, hx₀_pos⟩ := hx₀_not
      let idx₀ : Fin numHyps := eHyp.symm (I, k₀)
      have hA_idx₀ : A idx₀ = fSimp I k₀ := by simp [A, idx₀]
      have hσ_pos : σ idx₀ = SignType.pos := by
        have h1 := congrFun ((mem_faceOfSign_iff A σ x₀).mp hx₀_face) idx₀
        rw [signVector_apply, hA_idx₀, sign_pos hx₀_pos] at h1
        exact h1.symm
      rw [Set.disjoint_left]
      intro x hx_face hx_simp
      have hx_le : eval (fSimp I k₀) x ≤ 0 := mem_iInter.mp (hfSimp_eq I ▸ hx_simp) k₀
      have hx_sign : SignType.sign (eval (fSimp I k₀) x) = SignType.pos := by
        have h1 := congrFun ((mem_faceOfSign_iff A σ x).mp hx_face) idx₀
        rw [signVector_apply, hA_idx₀, hσ_pos] at h1
        exact h1
      have hx_gt : 0 < eval (fSimp I k₀) x := sign_eq_one_iff.mp hx_sign
      linarith
  let DisjSigns : Finset (Fin numHyps → SignType) :=
    Finset.univ.filter fun σ ↦ Disjoint (faceOfSign A σ) S
  have hex_sign : ∀ (j : Fin m) (sel : Fin d → Fin M),
      ∃ σ ∈ DisjSigns,
        ENNReal.ofReal α ≤
          Metric.ediam
            ((ℱ 0 (Fin.castLE hmM j) ∩ ⋂ k : Fin d, ℱ k.succ (sel k)) ∩ faceOfSign A σ) := by
    intro j sel
    let selFull : Fin (d + 1) → Fin M := Fin.cases (Fin.castLE hmM j) sel
    have hX_eq : ℱ 0 (Fin.castLE hmM j) ∩ ⋂ k : Fin d, ℱ k.succ (sel k) =
        ⋂ i : Fin (d + 1), ℱ i (selFull i) := by
      ext x
      simp only [selFull, Fin.forall_fin_succ, Fin.cases_zero, Fin.cases_succ,
        Set.mem_inter_iff, Set.mem_iInter]
    set X := ℱ 0 (Fin.castLE hmM j) ∩ ⋂ k : Fin d, ℱ k.succ (sel k)
    have hX_conv : Convex ℝ X :=
      (hconv 0 _).inter (convex_iInter fun k ↦ hconv k.succ _)
    have hX_diam : 1 ≤ Metric.ediam X := by
      rw [hX_eq]; simpa using h1_diam selFull
    have hXS_diam : ENNReal.ofReal (1 / 2) ≤ Metric.ediam (X \ S) := by
      have hS_eq : (⋃ I ∈ (Finset.univ : Finset S_idx),
          convexHull ℝ (Set.range (Simp I).points)) = S := by
        simp [S]
      rw [← hS_eq]
      exact hClaim62 hε_pos.le (hε_le.trans (min_le_left _ _)) hX_conv hX_diam
        (Finset.univ : Finset S_idx)
        (fun I : S_idx ↦ convexHull ℝ (Set.range (Simp I).points))
        (by rw [Finset.card_univ, Fintype.card_coe, hS_idx_card]) (fun I _ ↦ hSimp_diam I)
    have hlt_ed : ENNReal.ofReal (1 / 4) < Metric.ediam (X \ S) :=
      lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)) hXS_diam
    have hex_pair : ∃ p ∈ X \ S, ∃ q ∈ X \ S, ENNReal.ofReal (1 / 4) < edist p q := by
      by_contra hnone; push Not at hnone
      exact not_le_of_gt hlt_ed (Metric.ediam_le_iff.mpr hnone)
    obtain ⟨p, hpXS, q, hqXS, hpq_ed⟩ := hex_pair
    have hpq_dist : (1 / 4 : ℝ) < dist p q := by
      by_contra hle
      push Not at hle
      have hed : edist p q ≤ ENNReal.ofReal (1 / 4) := by
        rw [edist_dist]
        exact ENNReal.ofReal_le_ofReal hle
      exact not_lt_of_ge hed hpq_ed
    obtain ⟨a₀, b₀, σ₀, ha₀_ge0, ha₀_lt_b₀, hb₀_le1, hgap_ge, hIoo_sub⟩ :=
      exists_sign_interval_segment A (p := p) (q := q)
    let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ (1 - t) • p + t • q
    have hγ_memX : ∀ t ∈ Set.Ioo a₀ b₀, γ t ∈ X := by
      intro t ht
      have ht0 : 0 ≤ 1 - t := sub_nonneg.mpr (le_trans ht.2.le hb₀_le1)
      have ht1 : 0 ≤ t := le_trans ha₀_ge0 ht.1.le
      exact hX_conv hpXS.1 hqXS.1 ht0 ht1 (sub_add_cancel 1 t)
    have hγ_dist : ∀ s t : ℝ, dist (γ s) (γ t) = |t - s| * dist p q := by
      intro s t
      have hdiff : γ t - γ s = (t - s) • (q - p) := by
        dsimp only [γ]
        module
      calc dist (γ s) (γ t) = ‖γ t - γ s‖ := by rw [dist_comm, dist_eq_norm]
        _ = ‖(t - s) • (q - p)‖ := by rw [hdiff]
        _ = |t - s| * dist p q := by
            rw [norm_smul, Real.norm_eq_abs, ← dist_eq_norm, dist_comm q p]
    -- Pigeonhole on `numPairs + 1` points in `(a₀, b₀)` shows at least one lies outside `S`
    let ts : Fin (numPairs + 1) → ℝ :=
      fun k ↦ a₀ + ((k.1 + 1 : ℝ) / ((numPairs : ℝ) + 2)) * (b₀ - a₀)
    have hts_mem : ∀ k : Fin (numPairs + 1), ts k ∈ Set.Ioo a₀ b₀ := by
      intro k
      have hk_pos : (0 : ℝ) < (k.1 : ℝ) + 1 := by positivity
      have hk_lt : (k.1 : ℝ) + 1 < (numPairs : ℝ) + 2 := by
        have : k.1 < numPairs + 1 := k.2
        have : (k.1 : ℝ) < (numPairs : ℝ) + 1 := by exact_mod_cast this
        linarith
      have hden_pos : (0 : ℝ) < (numPairs : ℝ) + 2 := by positivity
      have hfrac_pos : 0 < ((k.1 : ℝ) + 1) / ((numPairs : ℝ) + 2) := div_pos hk_pos hden_pos
      have hfrac_lt1 : ((k.1 : ℝ) + 1) / ((numPairs : ℝ) + 2) < 1 :=
        (div_lt_one hden_pos).mpr hk_lt
      refine ⟨?_, ?_⟩
      · dsimp only [ts]; nlinarith
      · dsimp only [ts]; nlinarith
    have hnot_same_simp : ∀ (I : S_idx) (k₁ k₂ : Fin (numPairs + 1)),
        k₁ ≠ k₂ → γ (ts k₁) ∈ convexHull ℝ (Set.range (Simp I).points) →
        γ (ts k₂) ∈ convexHull ℝ (Set.range (Simp I).points) → False := by
      intro I k₁ k₂ hne hk₁ hk₂
      have hdiff_ge1 : (1 : ℝ) ≤ |(k₂.1 : ℝ) - (k₁.1 : ℝ)| := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have : (k₁.1 : ℝ) + 1 ≤ (k₂.1 : ℝ) := by exact_mod_cast hlt
          rw [abs_of_pos (by linarith)]; linarith
        · have : (k₂.1 : ℝ) + 1 ≤ (k₁.1 : ℝ) := by exact_mod_cast hgt
          rw [abs_of_neg (by linarith)]; linarith
      have hts_diff : |ts k₂ - ts k₁| =
          (|(k₂.1 : ℝ) - (k₁.1 : ℝ)| / ((numPairs : ℝ) + 2)) * (b₀ - a₀) := by
        have hsub : ts k₂ - ts k₁ =
            (((k₂.1 : ℝ) - (k₁.1 : ℝ)) / ((numPairs : ℝ) + 2)) * (b₀ - a₀) := by
          dsimp only [ts]; ring
        rw [hsub, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (numPairs : ℝ) + 2),
          abs_of_pos (sub_pos.mpr ha₀_lt_b₀)]
      have hdist_lb : 1 / (4 * ((numHyps : ℝ) + 1) * ((numPairs : ℝ) + 2)) <
          dist (γ (ts k₁)) (γ (ts k₂)) := by
        rw [hγ_dist, hts_diff]
        have hden1 : (0 : ℝ) < (numPairs : ℝ) + 2 := by positivity
        have hden2 : (0 : ℝ) < (numHyps : ℝ) + 1 := by positivity
        have hratio_ge : 1 / (((numHyps : ℝ) + 1) * ((numPairs : ℝ) + 2)) ≤
            (|(k₂.1 : ℝ) - (k₁.1 : ℝ)| / ((numPairs : ℝ) + 2)) * (b₀ - a₀) := by
          calc 1 / (((numHyps : ℝ) + 1) * ((numPairs : ℝ) + 2))
              = (1 / ((numPairs : ℝ) + 2)) * (1 / ((numHyps : ℝ) + 1)) := by field_simp
            _ ≤ (|(k₂.1 : ℝ) - (k₁.1 : ℝ)| / ((numPairs : ℝ) + 2)) * (b₀ - a₀) :=
              mul_le_mul (div_le_div_of_nonneg_right hdiff_ge1 hden1.le) hgap_ge
                (by positivity) (by positivity)
        calc 1 / (4 * ((numHyps : ℝ) + 1) * ((numPairs : ℝ) + 2))
            = (1 / (((numHyps : ℝ) + 1) * ((numPairs : ℝ) + 2))) * (1 / 4) := by field_simp
          _ ≤ ((|(k₂.1 : ℝ) - (k₁.1 : ℝ)| / ((numPairs : ℝ) + 2)) * (b₀ - a₀)) * (1 / 4) :=
                mul_le_mul_of_nonneg_right hratio_ge (by norm_num)
          _ < ((|(k₂.1 : ℝ) - (k₁.1 : ℝ)| / ((numPairs : ℝ) + 2)) * (b₀ - a₀)) * dist p q :=
                mul_lt_mul_of_pos_left hpq_dist (lt_of_lt_of_le (by positivity) hratio_ge)
      have hdist_ub : dist (γ (ts k₁)) (γ (ts k₂)) ≤ 3 * (d : ℝ) * ε := by
        have hed := (Metric.edist_le_ediam_of_mem hk₁ hk₂).trans (hSimp_diam I)
        rw [edist_dist] at hed
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hed
      have heps_ub : 3 * (d : ℝ) * ε ≤
          1 / (8 * ((numHyps : ℝ) + 1) * ((numPairs : ℝ) + 2)) := by
        have h1 : ε ≤ ε_pigeon := hε_le.trans (min_le_right _ _)
        have h2 : 3 * (d : ℝ) * ε ≤ 3 * ((d : ℝ) + 1) * ε_pigeon :=
          mul_le_mul (by linarith) h1 hε_pos.le (by positivity)
        have h3 : 3 * ((d : ℝ) + 1) * ε_pigeon =
            1 / (8 * ((numHyps : ℝ) + 1) * ((numPairs : ℝ) + 2)) := by
          dsimp only [ε_pigeon]
          have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
          have hh1 : (0 : ℝ) < (numHyps : ℝ) + 1 := by positivity
          have hp2 : (0 : ℝ) < (numPairs : ℝ) + 2 := by positivity
          field_simp [hd1.ne', hh1.ne', hp2.ne']
          ring
        linarith
      have h8_lt_4 : 1 / (8 * ((numHyps : ℝ) + 1) * ((numPairs : ℝ) + 2)) <
          1 / (4 * ((numHyps : ℝ) + 1) * ((numPairs : ℝ) + 2)) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith [show (0 : ℝ) < ((numHyps : ℝ) + 1) * ((numPairs : ℝ) + 2) by positivity]
      linarith
    have hex_free_k : ∃ k₀ : Fin (numPairs + 1), γ (ts k₀) ∉ S := by
      by_contra hall
      push Not at hall
      have hex_I : ∀ k : Fin (numPairs + 1),
          ∃ I : S_idx, γ (ts k) ∈ convexHull ℝ (Set.range (Simp I).points) := fun k ↦ by
        simpa [S, mem_iUnion] using hall k
      choose g hg using hex_I
      have hginj : Function.Injective g := fun k₁ k₂ hEq ↦ by
        by_contra hne
        exact hnot_same_simp (g k₁) k₁ k₂ hne (hg k₁) (hEq ▸ hg k₂)
      have hcard_le := Fintype.card_le_of_injective g hginj
      rw [Fintype.card_fin, Fintype.card_coe, hS_idx_card] at hcard_le
      omega
    obtain ⟨k₀, hk₀_notS⟩ := hex_free_k
    have hσ₀_disj : Disjoint (faceOfSign A σ₀) S :=
      (hSign_dichotomy σ₀).resolve_left fun hsub ↦
        hk₀_notS (hsub (hIoo_sub (ts k₀) (hts_mem k₀)))
    refine ⟨σ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ σ₀, hσ₀_disj⟩, ?_⟩
    set t₁ : ℝ := (3 * a₀ + b₀) / 4
    set t₂ : ℝ := (a₀ + 3 * b₀) / 4
    have ht₁_mem : t₁ ∈ Set.Ioo a₀ b₀ := ⟨by dsimp [t₁]; linarith, by dsimp [t₁]; linarith⟩
    have ht₂_mem : t₂ ∈ Set.Ioo a₀ b₀ := ⟨by dsimp [t₂]; linarith, by dsimp [t₂]; linarith⟩
    have hp₁ : γ t₁ ∈ X ∩ faceOfSign A σ₀ := ⟨hγ_memX t₁ ht₁_mem, hIoo_sub t₁ ht₁_mem⟩
    have hp₂ : γ t₂ ∈ X ∩ faceOfSign A σ₀ := ⟨hγ_memX t₂ ht₂_mem, hIoo_sub t₂ ht₂_mem⟩
    have hdist12 : α ≤ dist (γ t₁) (γ t₂) := by
      rw [hγ_dist, abs_of_pos (by dsimp [t₁, t₂]; linarith)]
      have hdiff : t₂ - t₁ = (b₀ - a₀) / 2 := by dsimp [t₁, t₂]; ring
      rw [hdiff]
      calc α = (1 / ((numHyps : ℝ) + 1) / 2) * (1 / 4) := by dsimp only [α]; field_simp
        _ ≤ ((b₀ - a₀) / 2) * dist p q :=
          mul_le_mul (by linarith) hpq_dist.le (by norm_num) (by positivity)
    calc ENNReal.ofReal α
        ≤ ENNReal.ofReal (dist (γ t₁) (γ t₂)) := ENNReal.ofReal_le_ofReal hdist12
      _ = edist (γ t₁) (γ t₂) := (edist_dist _ _).symm
      _ ≤ Metric.ediam (X ∩ faceOfSign A σ₀) := Metric.edist_le_ediam_of_mem hp₁ hp₂
  have hSign_ne : Nonempty (Fin numHyps → SignType) := by
    obtain ⟨σ, _, _⟩ := hex_sign ⟨0, hm⟩ (fun _ ↦ ⟨0, hM_ge1⟩)
    exact ⟨σ⟩
  choose signPick hsign_disj hsign_diam using hex_sign
  let col : (Fin d → Fin M) → (Fin m → (Fin numHyps → SignType)) :=
    fun sel j ↦ signPick j sel
  have hC_card : Fintype.card (Fin m → (Fin numHyps → SignType)) ≤ q_bound ^ m := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact Nat.pow_le_pow_left hSign_card m
  obtain ⟨c_star, B_sub, -, hB_card, hB_mono⟩ :=
    hRam (V := Fin M) (C := Fin m → (Fin numHyps → SignType)) hC_card
      (fun _ ↦ Finset.univ) col (fun _ ↦ by simp [M])
  have hB_ne : ∀ k : Fin d, (B_sub k).Nonempty :=
    fun k ↦ Finset.card_pos.mp (by rw [hB_card k]; omega)
  let sel₀ : Fin d → Fin M := fun k ↦ (hB_ne k).choose
  have hsel₀_mem : ∀ k : Fin d, sel₀ k ∈ B_sub k := fun k ↦ (hB_ne k).choose_spec
  have hc_star_eq : c_star = col sel₀ := (hB_mono sel₀ hsel₀_mem).symm
  have hc_disj : ∀ j : Fin m, Disjoint (faceOfSign A (c_star j)) S := by
    intro j
    rw [hc_star_eq]
    exact (Finset.mem_filter.mp (hsign_disj j sel₀)).2
  let idx : Fin d → (Fin m ↪ Fin M) := fun k ↦
    ⟨fun j ↦ ((B_sub k).equivFin.symm ⟨j, by rw [hB_card k]; exact j.2⟩).1,
      fun j₁ j₂ hEq ↦ by
        have hsub : (B_sub k).equivFin.symm ⟨j₁, by rw [hB_card k]; exact j₁.2⟩ =
            (B_sub k).equivFin.symm ⟨j₂, by rw [hB_card k]; exact j₂.2⟩ := Subtype.ext hEq
        have hfin : (⟨j₁, by rw [hB_card k]; exact j₁.2⟩ : Fin #(B_sub k)) =
            ⟨j₂, by rw [hB_card k]; exact j₂.2⟩ := ((B_sub k).equivFin.symm).injective hsub
        exact Fin.ext (congrArg (Fin.val : Fin #(B_sub k) → ℕ) hfin)⟩
  have hidx_mem : ∀ (k : Fin d) (j : Fin m), idx k j ∈ B_sub k :=
    fun k j ↦ ((B_sub k).equivFin.symm ⟨j, by rw [hB_card k]; exact j.2⟩).2
  let ℱ_star : Fin m → Set (EuclideanSpace ℝ (Fin d)) :=
    fun j ↦ ℱ 0 (Fin.castLE hmM j) ∩ faceOfSign A (c_star j)
  refine ⟨ℱ_star, idx, ?_, ?_, ?_, ?_⟩
  · intro I hI
    obtain ⟨j₀, hj₀⟩ : I.Nonempty := Finset.card_pos.mp (by omega)
    let I_sub : S_idx := ⟨I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hI⟩⟩
    ext x
    simp only [mem_iInter, mem_empty_iff_false, iff_false]
    intro hx
    have hx_KI : x ∈ ⋂ j ∈ I_sub.1, ℱ 0 (Fin.castLE hmM j) :=
      mem_iInter₂.mpr fun j hj ↦ (hx j hj).1
    have hx_S : x ∈ S := mem_iUnion.mpr ⟨I_sub, hSimp_sub I_sub hx_KI⟩
    have hx_face : x ∈ faceOfSign A (c_star j₀) := (hx j₀ hj₀).2
    exact Set.disjoint_left.mp (hc_disj j₀) hx_face hx_S
  · intro i j
    refine Fin.cases ?_ ?_ i
    · exact (hconv 0 _).inter (convex_faceOfSign A (c_star j))
    · intro k
      exact hconv k.succ (idx k j)
  · intro sel
    let sel_d : Fin d → Fin M := fun k ↦ idx k (sel k.succ)
    have hsel_d_mem : ∀ k : Fin d, sel_d k ∈ B_sub k := fun k ↦ hidx_mem k (sel k.succ)
    have hcol_eq : col sel_d (sel 0) = c_star (sel 0) :=
      congrFun (hB_mono sel_d hsel_d_mem) (sel 0)
    have hinter_eq : (⋂ i : Fin (d + 1),
        Fin.cases ℱ_star (fun k j ↦ ℱ k.succ (idx k j)) i (sel i)) =
        (ℱ 0 (Fin.castLE hmM (sel 0)) ∩ ⋂ k : Fin d, ℱ k.succ (sel_d k)) ∩
          faceOfSign A (c_star (sel 0)) := by
      ext x
      simp only [ℱ_star, sel_d, Fin.forall_fin_succ, Fin.cases_zero, Fin.cases_succ,
        Set.mem_inter_iff, Set.mem_iInter]
      tauto
    rw [hinter_eq, ← hcol_eq]
    exact hsign_diam (sel 0) sel_d
  · intro i I hI
    refine Fin.cases ?_ ?_ i
    · have hemp : (⋂ j ∈ I, ℱ_star j) = ∅ := by
        obtain ⟨j₀, hj₀⟩ : I.Nonempty := Finset.card_pos.mp (by omega)
        let I_sub : S_idx := ⟨I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hI⟩⟩
        ext x
        simp only [mem_iInter, mem_empty_iff_false, iff_false]
        intro hx
        have hx_KI : x ∈ ⋂ j ∈ I_sub.1, ℱ 0 (Fin.castLE hmM j) :=
          mem_iInter₂.mpr fun j hj ↦ (hx j hj).1
        exact Set.disjoint_left.mp (hc_disj j₀) (hx j₀ hj₀).2
          (mem_iUnion.mpr ⟨I_sub, hSimp_sub I_sub hx_KI⟩)
      simp only [Fin.cases_zero]
      rw [hemp, Metric.ediam_empty]
      exact bot_le
    · intro k
      have hbi : (⋂ j ∈ I, ℱ k.succ (idx k j)) = ⋂ l ∈ I.image (idx k), ℱ k.succ l := by
        rw [Finset.set_biInter_finset_image]
      simp only [Fin.cases_succ]
      rw [hbi]
      refine hs_diam k.succ (I.image (idx k)) ?_
      rw [Finset.card_image_of_injective _ (idx k).injective, hI]

/-! ### 4. Weak Quantitative Colorful Helly Theorem for Diameter -/

private def swapZeroDiam {d : ℕ} (p : Fin (d + 1)) : Fin (d + 1) ≃ Fin (d + 1) where
  toFun i := if i = 0 then p else if i = p then 0 else i
  invFun i := if i = 0 then p else if i = p then 0 else i
  left_inv i := by
    by_cases h0 : i = 0
    · subst h0; simp
    · by_cases hp : i = p
      · subst hp; simp [h0]
      · simp [h0, hp]
  right_inv i := by
    by_cases h0 : i = 0
    · subst h0; simp
    · by_cases hp : i = p
      · subst hp; simp [h0]
      · simp [h0, hp]

private lemma exists_sparsify_rainbow_diameter_at {d s m : ℕ} (hd : 1 ≤ d) (hs : 1 ≤ s) (hm : 1 ≤ m)
    (p : Fin (d + 1)) :
    ∃ (ε₀ α : ℝ) (M : ℕ), 0 < ε₀ ∧ 0 < α ∧ m ≤ M ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
        ∀ {ℱ : Fin (d + 1) → Fin M → Set (EuclideanSpace ℝ (Fin d))},
          IsDiameterRainbowTuple 1 s ε ℱ →
          ∃ ℱ' : Fin (d + 1) → Fin m → Set (EuclideanSpace ℝ (Fin d)),
            (∀ I : Finset (Fin m), I.card = s → (⋂ j ∈ I, ℱ' p j) = ∅) ∧
            (∀ (i : Fin (d + 1)), i ≠ p → ∃ f : Fin m ↪ Fin M, ∀ j, ℱ' i j = ℱ i (f j)) ∧
            IsDiameterRainbowTuple α s ε ℱ' := by
  obtain ⟨ε₀, α, M, hε₀, hα, hmM, hsp⟩ := exists_sparsify_rainbow_diameter hd hs hm
  refine ⟨ε₀, α, M, hε₀, hα, hmM, fun {ε} hε_pos hε_le {ℱ} hRain ↦ ?_⟩
  let σ := swapZeroDiam p
  have hRain_σ : IsDiameterRainbowTuple 1 s ε (fun i ↦ ℱ (σ i)) := by
    refine ⟨fun i j ↦ hRain.1 (σ i) j, fun sel ↦ ?_, fun i I hI ↦ hRain.2.2 (σ i) I hI⟩
    have heq : (⋂ i : Fin (d + 1), ℱ (σ i) (sel i)) =
        ⋂ i : Fin (d + 1), ℱ i (sel (σ.symm i)) := by
      ext x
      simp only [mem_iInter]
      exact ⟨fun h i ↦ by simpa using h (σ.symm i),
        fun h i ↦ by have hi := h (σ i); rwa [Equiv.symm_apply_apply] at hi⟩
    rw [heq]
    exact hRain.2.1 _
  obtain ⟨ℱ_star, idx, hemp_star, hRain'⟩ := hsp hε_pos hε_le hRain_σ
  let G : Fin (d + 1) → Fin m → Set (EuclideanSpace ℝ (Fin d)) :=
    Fin.cases ℱ_star (fun k j ↦ ℱ (σ k.succ) (idx k j))
  let ℱ' : Fin (d + 1) → Fin m → Set (EuclideanSpace ℝ (Fin d)) :=
    fun i ↦ G (σ.symm i)
  have hσp : σ.symm p = 0 := by
    by_cases hp0 : p = 0
    · subst hp0; simp [σ, swapZeroDiam]
    · simp [σ, swapZeroDiam, hp0]
  refine ⟨ℱ', ?_, ?_, ?_⟩
  · intro I hI
    simpa [ℱ', hσp, G] using hemp_star I hI
  · intro i hip
    have hne0 : σ.symm i ≠ 0 := fun h0 ↦ hip (σ.symm.injective (h0.trans hσp.symm))
    let k : Fin d := (σ.symm i).pred hne0
    have hk_succ : k.succ = σ.symm i := Fin.succ_pred _ hne0
    have hσ_succ : σ k.succ = i := by rw [hk_succ, Equiv.apply_symm_apply]
    refine ⟨idx k, fun j ↦ ?_⟩
    change G (σ.symm i) j = ℱ i (idx k j)
    rw [← hk_succ]
    simp [G, hσ_succ]
  · refine ⟨fun i j ↦ hRain'.1 (σ.symm i) j, fun sel ↦ ?_, fun i I hI ↦ hRain'.2.2 (σ.symm i) I hI⟩
    have heq : (⋂ i : Fin (d + 1), ℱ' i (sel i)) =
        ⋂ i : Fin (d + 1), G i (sel (σ i)) := by
      ext x
      simp only [ℱ', mem_iInter]
      exact ⟨fun h i ↦ by simpa using h (σ i),
        fun h i ↦ by have hi := h (σ.symm i); rwa [Equiv.apply_symm_apply] at hi⟩
    rw [heq]
    exact hRain'.2.1 _

private lemma ediam_homothety_image {d : ℕ} {r : ℝ} (hr : 0 < r)
    (X : Set (EuclideanSpace ℝ (Fin d))) :
    Metric.ediam ((AffineEquiv.homothetyUnitsMulHom 0 (Units.mk0 r hr.ne')) '' X) =
      ENNReal.ofReal r * Metric.ediam X := by
  let e : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
    AffineEquiv.homothetyUnitsMulHom 0 (Units.mk0 r hr.ne')
  have he_edist : ∀ x y : EuclideanSpace ℝ (Fin d),
      edist (e x) (e y) = ENNReal.ofReal r * edist x y := by
    intro x y
    have hdiff : e x - e y = r • (x - y) := by
      simp only [e, AffineEquiv.coe_homothetyUnitsMulHom_apply, AffineMap.homothety_apply,
        Units.val_mk0, vsub_eq_sub, vadd_eq_add, add_zero, sub_zero]
      rw [smul_sub]
    rw [edist_dist, edist_dist, dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg hr.le,
      ← dist_eq_norm, ENNReal.ofReal_mul hr.le]
  refine le_antisymm ?_ ?_
  · rw [Metric.ediam_le_iff]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [he_edist]
    exact mul_le_mul_of_nonneg_left (Metric.edist_le_ediam_of_mem hx hy) bot_le
  · have hdiv : Metric.ediam X ≤ Metric.ediam (e '' X) / ENNReal.ofReal r := by
      rw [Metric.ediam_le_iff]
      intro x hx y hy
      rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hr).ne')
        (Or.inl ENNReal.ofReal_ne_top), mul_comm, ← he_edist]
      exact Metric.edist_le_ediam_of_mem (mem_image_of_mem e hx) (mem_image_of_mem e hy)
    rw [mul_comm]
    exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hr).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mp hdiv

/-- **Weak Quantitative Colorful Helly theorem for diameter (Section 6 analog of Lemma 4.2).**
Given positive integers `d` and `s`, there exist `N ≥ s` and `δ > 0` such that no
`(m, 1, s, δ)`-diameter-rainbow `(d + 1)`-tuple exists in `EuclideanSpace ℝ (Fin d)` for `m ≥ N`. -/
theorem weak_quantitative_colorful_helly_diameter {d s : ℕ} (hd : 1 ≤ d) (hs : 1 ≤ s) :
    ∃ (N : ℕ) (δ : ℝ), s ≤ N ∧ 0 < δ ∧
      ∀ {m : ℕ} {ℱ : Fin (d + 1) → Fin m → Set (EuclideanSpace ℝ (Fin d))},
        IsDiameterRainbowTuple 1 s δ ℱ → m < N := by
  classical
  have hstep : ∀ (r : ℕ) (hr : r ≤ d + 1),
      ∃ (Nr : ℕ) (δr : ℝ), s ≤ Nr ∧ 0 < δr ∧
        ∀ (ℱ : Fin (d + 1) → Fin Nr → Set (EuclideanSpace ℝ (Fin d))),
          IsDiameterRainbowTuple 1 s δr ℱ →
          ∃ ℱ' : Fin (d + 1) → Fin s → Set (EuclideanSpace ℝ (Fin d)),
            (∀ i j, Convex ℝ (ℱ' i j)) ∧
            (∀ (i : Fin (d + 1)), r ≤ (i : ℕ) → ∃ (f : Fin s ↪ Fin Nr)
              (e : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)),
              ∀ j : Fin s, ℱ' i j = e '' ℱ i (f j)) ∧
            (∀ (i : Fin (d + 1)), (i : ℕ) < r → (⋂ j : Fin s, ℱ' i j) = ∅) ∧
            (∀ sel : Fin (d + 1) → Fin s, (⋂ i, ℱ' i (sel i)).Nonempty) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨s, 1, le_rfl, zero_lt_one, fun ℱ hRain ↦
        ⟨ℱ, hRain.1, fun i _ ↦ ⟨Function.Embedding.refl (Fin s), AffineEquiv.refl ℝ _,
          fun j ↦ by simp⟩, fun i hi ↦ by omega, fun sel ↦ ?_⟩⟩
      have hpos : (0 : ℝ≥0∞) < Metric.ediam (⋂ i, ℱ i (sel i)) :=
        lt_of_lt_of_le (ENNReal.ofReal_pos.mpr zero_lt_one) (hRain.2.1 sel)
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Metric.ediam_empty] at hpos
      exact lt_irrefl 0 hpos
    | succ r ih =>
      intro hr
      obtain ⟨Nr, δr, hsNr, hδr_pos, hIH⟩ := ih (Nat.le_of_succ_le hr)
      let p : Fin (d + 1) := ⟨r, hr⟩
      obtain ⟨ε₀, α, M, hε₀_pos, hα_pos, hNrM, hSparsify⟩ :=
        exists_sparsify_rainbow_diameter_at hd hs (hs.trans hsNr) p
      let δ_next : ℝ := min ε₀ (δr * α)
      have hδ_next_pos : 0 < δ_next := lt_min hε₀_pos (mul_pos hδr_pos hα_pos)
      refine ⟨M, δ_next, hsNr.trans hNrM, hδ_next_pos, fun ℱ hRain ↦ ?_⟩
      obtain ⟨ℱ₁, hemp_p, hsub_other, hRain₁⟩ :=
        hSparsify hδ_next_pos (min_le_left _ _) hRain
      let scale : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
        AffineEquiv.homothetyUnitsMulHom 0 (Units.mk0 α⁻¹ (inv_ne_zero hα_pos.ne'))
      have hscale_ediam : ∀ X : Set (EuclideanSpace ℝ (Fin d)),
          Metric.ediam (scale '' X) = ENNReal.ofReal α⁻¹ * Metric.ediam X :=
        ediam_homothety_image (inv_pos.mpr hα_pos)
      let ℱ₁_scaled : Fin (d + 1) → Fin Nr → Set (EuclideanSpace ℝ (Fin d)) :=
        fun i j ↦ scale '' ℱ₁ i j
      have hRain₁_scaled : IsDiameterRainbowTuple 1 s δr ℱ₁_scaled := by
        refine ⟨fun i j ↦ (hRain₁.1 i j).affine_image scale.toAffineMap,
          fun sel ↦ ?_, fun i I hI ↦ ?_⟩
        · have himg : (⋂ i, ℱ₁_scaled i (sel i)) = scale '' (⋂ i, ℱ₁ i (sel i)) := by
            ext x
            simp only [ℱ₁_scaled, mem_iInter, mem_image]
            refine ⟨fun h ↦ ?_, fun ⟨y, hy, hyx⟩ i ↦ ⟨y, hy i, hyx⟩⟩
            obtain ⟨y, hy0, rfl⟩ := h 0
            refine ⟨y, fun i ↦ ?_, rfl⟩
            obtain ⟨y', hy', heq⟩ := h i
            exact scale.injective heq ▸ hy'
          rw [himg, hscale_ediam]
          calc ENNReal.ofReal 1 = ENNReal.ofReal α⁻¹ * ENNReal.ofReal α := by
                rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hα_pos.le),
                  inv_mul_cancel₀ hα_pos.ne', ENNReal.ofReal_one]
            _ ≤ ENNReal.ofReal α⁻¹ * Metric.ediam (⋂ i, ℱ₁ i (sel i)) :=
                mul_le_mul_of_nonneg_left (hRain₁.2.1 sel) bot_le
        · have himg : (⋂ j ∈ I, ℱ₁_scaled i j) = scale '' (⋂ j ∈ I, ℱ₁ i j) := by
            ext x
            simp only [ℱ₁_scaled, mem_iInter, mem_image]
            refine ⟨fun h ↦ ?_, fun ⟨y, hy, hyx⟩ j hj ↦ ⟨y, hy j hj, hyx⟩⟩
            obtain ⟨j₀, hj₀⟩ : I.Nonempty := Finset.card_pos.mp (by omega)
            obtain ⟨y, hy0, rfl⟩ := h j₀ hj₀
            refine ⟨y, fun j hj ↦ ?_, rfl⟩
            obtain ⟨y', hy', heq⟩ := h j hj
            exact scale.injective heq ▸ hy'
          rw [himg, hscale_ediam]
          calc ENNReal.ofReal α⁻¹ * Metric.ediam (⋂ j ∈ I, ℱ₁ i j)
              ≤ ENNReal.ofReal α⁻¹ * ENNReal.ofReal δ_next :=
                mul_le_mul_of_nonneg_left (hRain₁.2.2 i I hI) bot_le
            _ = ENNReal.ofReal (α⁻¹ * δ_next) :=
                (ENNReal.ofReal_mul (inv_nonneg.mpr hα_pos.le)).symm
            _ ≤ ENNReal.ofReal δr := by
                refine ENNReal.ofReal_le_ofReal ?_
                calc α⁻¹ * δ_next ≤ α⁻¹ * (δr * α) :=
                      mul_le_mul_of_nonneg_left (min_le_right _ _) (inv_nonneg.mpr hα_pos.le)
                  _ = δr := by field_simp [hα_pos.ne']
      obtain ⟨ℱ', hconv', hrest', hemp', hne'⟩ := hIH ℱ₁_scaled hRain₁_scaled
      refine ⟨ℱ', hconv', ?_, ?_, hne'⟩
      · intro i hi
        have hir : r ≤ (i : ℕ) := Nat.le_of_succ_le hi
        obtain ⟨f₂, e₂, hf₂⟩ := hrest' i hir
        have hip : i ≠ p := fun hEq ↦ by subst hEq; simp [p] at hi
        obtain ⟨f₁, hf₁⟩ := hsub_other i hip
        refine ⟨f₂.trans f₁, scale.trans e₂, fun j ↦ ?_⟩
        rw [hf₂ j]
        dsimp only [ℱ₁_scaled]
        rw [hf₁ (f₂ j), AffineEquiv.coe_trans, Set.image_comp]
        rfl
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · exact hemp' i hlt
        · have hip : i = p := Fin.ext heq
          subst hip
          obtain ⟨f₂, e₂, hf₂⟩ := hrest' p le_rfl
          have hemp_img : (⋂ j : Fin s, ℱ₁ p (f₂ j)) = ∅ := by
            have hbi : (⋂ j : Fin s, ℱ₁ p (f₂ j)) =
                ⋂ l ∈ (Finset.univ : Finset (Fin s)).image f₂, ℱ₁ p l := by
              ext x; simp
            rw [hbi]
            refine hemp_p ((Finset.univ : Finset (Fin s)).image f₂) ?_
            rw [Finset.card_image_of_injective _ f₂.injective, Finset.card_univ, Fintype.card_fin]
          have hinter_img : (⋂ j : Fin s, ℱ' p j) = e₂ '' (⋂ j : Fin s, ℱ₁_scaled p (f₂ j)) := by
            ext x
            simp only [hf₂, mem_iInter, mem_image]
            refine ⟨fun h ↦ ?_, fun ⟨y, hy, hyx⟩ j ↦ ⟨y, hy j, hyx⟩⟩
            obtain ⟨y, hy0, rfl⟩ := h ⟨0, hs⟩
            refine ⟨y, fun j ↦ ?_, rfl⟩
            obtain ⟨y', hy', heq'⟩ := h j
            exact e₂.injective heq' ▸ hy'
          have hemp_scaled : (⋂ j : Fin s, ℱ₁_scaled p (f₂ j)) = ∅ := by
            ext x
            simp only [ℱ₁_scaled, mem_iInter, mem_image, mem_empty_iff_false, iff_false]
            intro h
            obtain ⟨y, hy0, rfl⟩ := h ⟨0, hs⟩
            have hy_all : y ∈ ⋂ j : Fin s, ℱ₁ p (f₂ j) := by
              rw [mem_iInter]
              intro j
              obtain ⟨y', hy', heq'⟩ := h j
              exact scale.injective heq' ▸ hy'
            rw [hemp_img] at hy_all
            exact hy_all
          rw [hinter_img, hemp_scaled, Set.image_empty]
  obtain ⟨N, δ, hsN, hδ_pos, hAll⟩ := hstep (d + 1) le_rfl
  refine ⟨N, δ, hsN, hδ_pos, fun {m} {ℱ} hRain ↦ ?_⟩
  by_contra hNm
  push Not at hNm
  let ℱ_cut : Fin (d + 1) → Fin N → Set (EuclideanSpace ℝ (Fin d)) :=
    fun i j ↦ ℱ i (Fin.castLE hNm j)
  have hRain_cut : IsDiameterRainbowTuple 1 s δ ℱ_cut := by
    refine ⟨fun i j ↦ hRain.1 i _, fun sel ↦ hRain.2.1 _, fun i I hI ↦ ?_⟩
    have hbi : (⋂ j ∈ I, ℱ_cut i j) = ⋂ l ∈ I.image (Fin.castLE hNm), ℱ i l := by
      rw [Finset.set_biInter_finset_image]
    dsimp only [ℱ_cut]
    rw [hbi]
    refine hRain.2.2 i (I.image (Fin.castLE hNm)) ?_
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective hNm), hI]
  obtain ⟨ℱ', hconv', -, hemp', hne'⟩ := hAll ℱ_cut hRain_cut
  let 𝒞 : Fin (d + 1) → Finset (Set (EuclideanSpace ℝ (Fin d))) :=
    fun i ↦ Finset.univ.image (ℱ' i)
  have h𝒞_conv : ∀ i : Fin (d + 1), ∀ A ∈ 𝒞 i, Convex ℝ A := by
    intro i A hA
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hA
    exact hconv' i j
  have h𝒞_rain : ∀ A : Fin (d + 1) → Set (EuclideanSpace ℝ (Fin d)),
      (∀ i, A i ∈ 𝒞 i) → (⋂ i, A i).Nonempty := by
    intro A hA
    choose sel hsel using fun i ↦ Finset.mem_image.mp (hA i)
    have heq : (⋂ i : Fin (d + 1), A i) = ⋂ i : Fin (d + 1), ℱ' i (sel i) :=
      iInter_congr fun i ↦ (hsel i).2.symm
    rw [heq]
    exact hne' sel
  obtain ⟨i₀, x₀, hx₀⟩ := colorful_helly_finset h𝒞_conv h𝒞_rain
  have hemp := hemp' i₀ i₀.2
  have hx₀_all : x₀ ∈ ⋂ j : Fin s, ℱ' i₀ j :=
    mem_iInter.mpr fun j ↦ mem_iInter₂.mp hx₀ (ℱ' i₀ j)
      (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  rw [hemp] at hx₀_all
  exact hx₀_all

/-! ### 5. Quantitative Fractional Helly Theorem for Diameter (Theorem 1.4) -/

/-- **Quantitative Fractional Helly theorem for diameter (`(d + 1)`-tuples, Theorem 1.4 /
`thm:QFHdiameter_d+1`).** For every `1 ≤ d`, there exists `v > 0` such that for every
`α ∈ (0, 1)`, there exists `β > 0` such that for every finite family
`F : Fin n → Set (EuclideanSpace ℝ (Fin d))` (`n ≥ d + 1`) of convex sets, if at least
`α * n.choose (d + 1)` of the `(d + 1)`-element subfamilies have intersection of extended diameter
at least `1`, then there is a subfamily `S : Finset (Fin n)` of size at least `β * n` whose
intersection has extended diameter at least `ENNReal.ofReal v`. -/
theorem quantitative_fractional_helly_diameter_succ {d : ℕ} (hd : 1 ≤ d) :
    ∃ v : ℝ, 0 < v ∧
      ∀ {α : ℝ}, α ∈ Set.Ioo (0 : ℝ) 1 →
        ∃ β : ℝ, 0 < β ∧
          ∀ {n : ℕ}, d + 1 ≤ n →
            ∀ {F : Fin n → Set (EuclideanSpace ℝ (Fin d))},
              (∀ i : Fin n, Convex ℝ (F i)) →
              α * (n.choose (d + 1) : ℝ) ≤
                (Set.ncard {I : Finset (Fin n) |
                  I.card = d + 1 ∧ 1 ≤ Metric.ediam (⋂ i ∈ I, F i)} : ℝ) →
              ∃ S : Finset (Fin n),
                β * (n : ℝ) ≤ (#S : ℝ) ∧ ENNReal.ofReal v ≤ Metric.ediam (⋂ i ∈ S, F i) := by
  classical
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs_pos : 1 ≤ 2 * d := by omega
  obtain ⟨N, δ, hsN, hδ_pos, hQCFH⟩ := weak_quantitative_colorful_helly_diameter hd hs_pos
  have hN_pos : 1 ≤ N := by omega
  have hQFH2d := @Convex.fractional_helly_diameter_two_mul d hd
  let c₀ : ℝ := 1 / (2 * Real.sqrt d)
  have hc₀_pos : 0 < c₀ := by positivity
  let v : ℝ := min 1 (δ / (2 * Real.sqrt d))
  have hv_pos : 0 < v := lt_min zero_lt_one (by positivity)
  have hv_le1 : v ≤ 1 := min_le_left _ _
  refine ⟨v, hv_pos, fun {α} hα ↦ ?_⟩
  obtain ⟨γ, n₀, hγ_pos, hn₀_pos, hSat⟩ := exists_supersaturation_fin (Nat.succ_pos d) hN_pos hα.1
  let γ' : ℝ := min γ (1 / 2)
  have hγ'_mem : γ' ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_min hγ_pos (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
  obtain ⟨β₂, hβ₂_pos, hQFH2d_γ⟩ := hQFH2d hγ'_mem.1
  let n_cut : ℕ := max n₀ (2 * d)
  let β : ℝ := min β₂ (1 / ((n_cut : ℝ) + 1))
  have hβ_pos : 0 < β := lt_min hβ₂_pos (by positivity)
  refine ⟨β, hβ_pos, fun {n} hn {F} hconv hgood_ncard ↦ ?_⟩
  let H : Finset (Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard (d + 1)).filter
      (fun I ↦ 1 ≤ Metric.ediam (⋂ i ∈ I, F i))
  have hncard_eq : (Set.ncard {I : Finset (Fin n) |
      I.card = d + 1 ∧ 1 ≤ Metric.ediam (⋂ i ∈ I, F i)} : ℝ) = (#H : ℝ) := by
    have hset : (H : Set (Finset (Fin n))) =
        {I : Finset (Fin n) | I.card = d + 1 ∧ 1 ≤ Metric.ediam (⋂ i ∈ I, F i)} := by
      ext I; simp [H, Finset.mem_powersetCard]
    rw [← hset, Set.ncard_coe_finset]
  by_cases hn_small : n < n_cut
  · have hH_pos : 0 < #H := by
      have hchoose_pos : 0 < (n.choose (d + 1) : ℝ) := by exact_mod_cast Nat.choose_pos hn
      have hmul_pos : 0 < α * (n.choose (d + 1) : ℝ) := mul_pos hα.1 hchoose_pos
      rw [hncard_eq] at hgood_ncard
      exact Nat.cast_pos.mp (lt_of_lt_of_le hmul_pos hgood_ncard)
    obtain ⟨I₀, hI₀⟩ := Finset.card_pos.mp hH_pos
    have hI₀_mem := Finset.mem_filter.mp hI₀
    have hI₀_card : I₀.card = d + 1 := (Finset.mem_powersetCard.mp hI₀_mem.1).2
    refine ⟨I₀, ?_, ?_⟩
    · have hn_le : (n : ℝ) ≤ (n_cut : ℝ) + 1 := by
        have : (n : ℝ) ≤ (n_cut : ℝ) := by exact_mod_cast hn_small.le
        linarith
      calc β * (n : ℝ) ≤ (1 / ((n_cut : ℝ) + 1)) * ((n_cut : ℝ) + 1) :=
            mul_le_mul (min_le_right _ _) hn_le (Nat.cast_nonneg n) (by positivity)
        _ = 1 := div_mul_cancel₀ _ (by positivity)
        _ ≤ (d + 1 : ℝ) := by linarith
        _ = (#I₀ : ℝ) := by exact_mod_cast hI₀_card.symm
    · calc ENNReal.ofReal v ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hv_le1
        _ = 1 := ENNReal.ofReal_one
        _ ≤ Metric.ediam (⋂ i ∈ I₀, F i) := hI₀_mem.2
  · push Not at hn_small
    have hn_ge_n0 : n₀ ≤ n := (le_max_left _ _).trans hn_small
    have hn_ge_2d : 2 * d ≤ n := (le_max_right _ _).trans hn_small
    let H_hyp : TauCeti.UniformHypergraph (d + 1) (Fin n) :=
      { edges := H
        edge_card := fun e he ↦ (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2 }
    let Copies : Finset (Finset (Fin n)) := H_hyp.completePartiteSpanFinset N
    have hCopies_card : γ * (n : ℝ) ^ ((d + 1) * N) ≤ (#Copies : ℝ) := by
      refine hSat hn_ge_n0 H_hyp ?_
      dsimp only [H_hyp]
      rwa [← hncard_eq]
    let H' : Finset (Finset (Fin n)) :=
      ((Finset.univ : Finset (Fin n)).powersetCard (2 * d)).filter
        (fun I ↦ ENNReal.ofReal δ ≤ Metric.ediam (⋂ i ∈ I, F i))
    have hex_witness : ∀ S ∈ Copies, ∃ I ∈ H', I ⊆ S := by
      intro S hS
      obtain ⟨B, hB_disj, hB_card, hB_union, hB_edges⟩ :=
        PaperLib.UniformHypergraph.isCompletePartiteSpan_iff.mp
          (PaperLib.UniformHypergraph.mem_completePartiteSpanFinset_iff.mp hS)
      let eB : (i : Fin (d + 1)) → (Fin N ≃ B i) := fun i ↦
        (finCongr (hB_card i).symm).trans (B i).equivFin.symm
      let ℱ_S : Fin (d + 1) → Fin N → Set (EuclideanSpace ℝ (Fin d)) :=
        fun i j ↦ F (eB i j).1
      have hnot_rain : ¬ IsDiameterRainbowTuple 1 (2 * d) δ ℱ_S :=
        fun hr ↦ lt_irrefl N (hQCFH hr)
      have hconv_S : ∀ i j, Convex ℝ (ℱ_S i j) := fun i j ↦ hconv _
      have h1_S : ∀ sel : Fin (d + 1) → Fin N, 1 ≤ Metric.ediam (⋂ i, ℱ_S i (sel i)) := by
        intro sel
        let e_sel : Finset (Fin n) := Finset.univ.image (fun i : Fin (d + 1) ↦ (eB i (sel i)).1)
        have he_inj : Function.Injective (fun i : Fin (d + 1) ↦ (eB i (sel i)).1) := by
          intro i₁ i₂ hEq
          dsimp only at hEq
          by_contra hne
          have hdisj := hB_disj hne
          exact Finset.disjoint_left.mp hdisj (eB i₁ (sel i₁)).2 (hEq ▸ (eB i₂ (sel i₂)).2)
        have he_card : e_sel.card = d + 1 := by
          rw [Finset.card_image_of_injective _ he_inj, Finset.card_univ, Fintype.card_fin]
        have he_edge : e_sel ∈ H := by
          have hmem := hB_edges (fun i ↦ (eB i (sel i)).1) (fun i ↦ (eB i (sel i)).2)
          simpa [H_hyp, e_sel] using hmem
        have hinter_eq : (⋂ i : Fin (d + 1), ℱ_S i (sel i)) = ⋂ l ∈ e_sel, F l := by
          ext x
          simp only [e_sel, ℱ_S, mem_iInter, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun h l ⟨i, hi⟩ ↦ hi ▸ h i, fun h i ↦ h _ ⟨i, rfl⟩⟩
        rw [hinter_eq]
        exact (Finset.mem_filter.mp he_edge).2
      have hbad : ∃ (i₀ : Fin (d + 1)) (J : Finset (Fin N)),
          J.card = 2 * d ∧ ENNReal.ofReal δ < Metric.ediam (⋂ j ∈ J, ℱ_S i₀ j) := by
        by_contra hall
        push Not at hall
        exact hnot_rain ⟨hconv_S, fun sel ↦ by simpa using h1_S sel, hall⟩
      obtain ⟨i₀, J, hJ_card, hJ_gt⟩ := hbad
      let emb : Fin N ↪ Fin n :=
        ⟨fun j ↦ (eB i₀ j).1, fun j₁ j₂ hEq ↦ (eB i₀).injective (Subtype.ext hEq)⟩
      let I : Finset (Fin n) := J.map emb
      have hI_card : I.card = 2 * d := by
        rw [Finset.card_map, hJ_card]
      have hI_diam : ENNReal.ofReal δ ≤ Metric.ediam (⋂ l ∈ I, F l) := by
        have hbi : (⋂ l ∈ I, F l) = ⋂ j ∈ J, ℱ_S i₀ j := by
          ext x
          simp only [I, ℱ_S, emb, mem_iInter, Finset.mem_map]
          exact ⟨fun h j hj ↦ h _ ⟨j, hj, rfl⟩, fun h l ⟨j, hj, hl⟩ ↦ hl ▸ h j hj⟩
        rw [hbi]
        exact hJ_gt.le
      refine ⟨I, Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hI_card⟩, hI_diam⟩, ?_⟩
      intro l hl
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hl
      rw [← hB_union]
      exact Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _, (eB i₀ j).2⟩
    have hCopies_sub : Copies ⊆ H'.biUnion (fun I ↦ Copies.filter (I ⊆ ·)) := by
      intro S hS
      obtain ⟨I, hIH', hIS⟩ := hex_witness S hS
      exact Finset.mem_biUnion.mpr ⟨I, hIH', Finset.mem_filter.mpr ⟨hS, hIS⟩⟩
    have hCopies_le : (#Copies : ℝ) ≤ (#H' : ℝ) * (n : ℝ) ^ ((d + 1) * N - 2 * d) := by
      have hnat : #Copies ≤ #H' * n ^ ((d + 1) * N - 2 * d) := by
        calc #Copies ≤ #(H'.biUnion (fun I ↦ Copies.filter (I ⊆ ·))) :=
              Finset.card_le_card hCopies_sub
          _ ≤ ∑ I ∈ H', #(Copies.filter (I ⊆ ·)) := Finset.card_biUnion_le
          _ ≤ ∑ _I ∈ H', n ^ ((d + 1) * N - 2 * d) := Finset.sum_le_sum fun I hI ↦ by
              have hI_card : I.card = 2 * d :=
                (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI).1).2
              simpa [Copies, Fintype.card_fin] using
                PaperLib.UniformHypergraph.card_completePartiteSpanFinset_superset_le
                  H_hyp (by nlinarith) hI_card
          _ = #H' * n ^ ((d + 1) * N - 2 * d) := by rw [Finset.sum_const, smul_eq_mul]
      exact_mod_cast hnat
    have hH'_card_lb : γ * (n.choose (2 * d) : ℝ) ≤ (#H' : ℝ) := by
      have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hpow_split : (n : ℝ) ^ ((d + 1) * N) =
          (n : ℝ) ^ (2 * d) * (n : ℝ) ^ ((d + 1) * N - 2 * d) := by
        rw [← pow_add]
        congr 1
        have : 2 * d ≤ (d + 1) * N := by nlinarith
        omega
      have htail_pos : 0 < (n : ℝ) ^ ((d + 1) * N - 2 * d) := pow_pos hn_pos _
      have hchoose_le : (n.choose (2 * d) : ℝ) ≤ (n : ℝ) ^ (2 * d) := by
        exact_mod_cast Nat.choose_le_pow n (2 * d)
      have h1 : γ * (n : ℝ) ^ (2 * d) ≤ (#H' : ℝ) := by
        have h2 : (γ * (n : ℝ) ^ (2 * d)) * (n : ℝ) ^ ((d + 1) * N - 2 * d) ≤
            (#H' : ℝ) * (n : ℝ) ^ ((d + 1) * N - 2 * d) := by
          calc (γ * (n : ℝ) ^ (2 * d)) * (n : ℝ) ^ ((d + 1) * N - 2 * d)
              = γ * ((n : ℝ) ^ (2 * d) * (n : ℝ) ^ ((d + 1) * N - 2 * d)) := by ring
            _ = γ * (n : ℝ) ^ ((d + 1) * N) := by rw [hpow_split]
            _ ≤ (#Copies : ℝ) := hCopies_card
            _ ≤ (#H' : ℝ) * (n : ℝ) ^ ((d + 1) * N - 2 * d) := hCopies_le
        exact le_of_mul_le_mul_right h2 htail_pos
      calc γ * (n.choose (2 * d) : ℝ)
          ≤ γ * (n : ℝ) ^ (2 * d) := mul_le_mul_of_nonneg_left hchoose_le hγ_pos.le
        _ ≤ (#H' : ℝ) := h1
    let scale : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
      AffineEquiv.homothetyUnitsMulHom 0 (Units.mk0 δ⁻¹ (inv_ne_zero hδ_pos.ne'))
    have hscale_ediam : ∀ X : Set (EuclideanSpace ℝ (Fin d)),
        Metric.ediam (scale '' X) = ENNReal.ofReal δ⁻¹ * Metric.ediam X :=
      ediam_homothety_image (inv_pos.mpr hδ_pos)
    let F_scaled : Fin n → Set (EuclideanSpace ℝ (Fin d)) := fun l ↦ scale '' F l
    have hH'_sub_scaled : H' ⊆ ((Finset.univ : Finset (Fin n)).powersetCard (2 * d)).filter
        (fun I ↦ 1 ≤ Metric.ediam (⋂ l ∈ I, F_scaled l)) := by
      intro I hI
      rw [Finset.mem_filter] at hI ⊢
      refine ⟨hI.1, ?_⟩
      have himg_biInter : (⋂ l ∈ I, F_scaled l) = scale '' (⋂ l ∈ I, F l) := by
        ext x
        simp only [F_scaled, mem_iInter, mem_image]
        refine ⟨fun h ↦ ?_, fun ⟨y, hy, hyx⟩ l hl ↦ ⟨y, hy l hl, hyx⟩⟩
        obtain ⟨l₀, hl₀⟩ : I.Nonempty :=
          Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hI.1).2]; omega)
        obtain ⟨y, hy₀, rfl⟩ := h l₀ hl₀
        refine ⟨y, fun l hl ↦ ?_, rfl⟩
        obtain ⟨y', hy', heq⟩ := h l hl
        exact scale.injective heq ▸ hy'
      rw [himg_biInter, hscale_ediam]
      calc (1 : ℝ≥0∞) = ENNReal.ofReal δ⁻¹ * ENNReal.ofReal δ := by
            rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hδ_pos.le),
              inv_mul_cancel₀ hδ_pos.ne', ENNReal.ofReal_one]
        _ ≤ ENNReal.ofReal δ⁻¹ * Metric.ediam (⋂ l ∈ I, F l) :=
            mul_le_mul_of_nonneg_left hI.2 zero_le
    have hgood_2d : γ' * (n.choose (2 * d) : ℝ) ≤
        (Set.ncard {I : Finset (Fin n) |
          I.card = 2 * d ∧ 1 ≤ Metric.ediam (⋂ l ∈ I, F_scaled l)} : ℝ) := by
      have hset : (((Finset.univ : Finset (Fin n)).powersetCard (2 * d)).filter
          (fun I ↦ 1 ≤ Metric.ediam (⋂ l ∈ I, F_scaled l)) : Set (Finset (Fin n))) =
          {I : Finset (Fin n) | I.card = 2 * d ∧ 1 ≤ Metric.ediam (⋂ l ∈ I, F_scaled l)} := by
        ext I; simp [Finset.mem_powersetCard]
      rw [← hset, Set.ncard_coe_finset]
      calc γ' * (n.choose (2 * d) : ℝ)
          ≤ γ * (n.choose (2 * d) : ℝ) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
        _ ≤ (#H' : ℝ) := hH'_card_lb
        _ ≤ (#(((Finset.univ : Finset (Fin n)).powersetCard (2 * d)).filter
              (fun I ↦ 1 ≤ Metric.ediam (⋂ l ∈ I, F_scaled l))) : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card hH'_sub_scaled)
    obtain ⟨S, hS_card, hS_diam_scaled⟩ :=
      hQFH2d_γ hn_ge_2d (fun l ↦ (hconv l).affine_image scale.toAffineMap) hgood_2d
    refine ⟨S, ?_, ?_⟩
    · calc β * (n : ℝ) ≤ β₂ * (n : ℝ) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg n)
        _ ≤ (#S : ℝ) := hS_card
    · have himg_S : (⋂ l ∈ S, F_scaled l) = scale '' (⋂ l ∈ S, F l) := by
        ext x
        simp only [F_scaled, mem_iInter, mem_image]
        refine ⟨fun h ↦ ?_, fun ⟨y, hy, hyx⟩ l hl ↦ ⟨y, hy l hl, hyx⟩⟩
        by_cases hSne : S.Nonempty
        · obtain ⟨l₀, hl₀⟩ := hSne
          obtain ⟨y, hy₀, rfl⟩ := h l₀ hl₀
          refine ⟨y, fun l hl ↦ ?_, rfl⟩
          obtain ⟨y', hy', heq⟩ := h l hl
          exact scale.injective heq ▸ hy'
        · rw [Finset.not_nonempty_iff_eq_empty] at hSne
          subst hSne
          obtain ⟨y, hy⟩ := scale.surjective x
          exact ⟨y, by simp, hy⟩
      have hS_diam_scaled' : ENNReal.ofReal (1 / (2 * Real.sqrt d)) ≤
          Metric.ediam (scale '' (⋂ l ∈ S, F l)) := by
        rw [← himg_S]
        exact hS_diam_scaled
      rw [hscale_ediam] at hS_diam_scaled'
      have hmul : ENNReal.ofReal δ * ENNReal.ofReal (1 / (2 * Real.sqrt d)) ≤
          ENNReal.ofReal δ * (ENNReal.ofReal δ⁻¹ * Metric.ediam (⋂ l ∈ S, F l)) := by
        gcongr
      have hcancel : ENNReal.ofReal δ * (ENNReal.ofReal δ⁻¹ * Metric.ediam (⋂ l ∈ S, F l)) =
          Metric.ediam (⋂ l ∈ S, F l) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hδ_pos.le, mul_inv_cancel₀ hδ_pos.ne',
          ENNReal.ofReal_one, one_mul]
      rw [hcancel, ← ENNReal.ofReal_mul hδ_pos.le] at hmul
      refine (ENNReal.ofReal_le_ofReal ?_).trans hmul
      calc v ≤ δ / (2 * Real.sqrt d) := min_le_right _ _
        _ = δ * (1 / (2 * Real.sqrt d)) := by ring

/-- **Quantitative Fractional Helly theorem for diameter (`Finset` form).** -/
theorem quantitative_fractional_helly_diameter_succ_finset {d : ℕ} (hd : 1 ≤ d) :
    ∃ v : ℝ, 0 < v ∧
      ∀ {α : ℝ}, α ∈ Set.Ioo (0 : ℝ) 1 →
        ∃ β : ℝ, 0 < β ∧
          ∀ {ℱ : Finset (Set (EuclideanSpace ℝ (Fin d)))},
            d + 1 ≤ #ℱ →
            (∀ A ∈ ℱ, Convex ℝ A) →
            α * ((#ℱ).choose (d + 1) : ℝ) ≤
              (Set.ncard {I : Finset (Set (EuclideanSpace ℝ (Fin d))) |
                I ⊆ ℱ ∧ I.card = d + 1 ∧ 1 ≤ Metric.ediam (⋂ A ∈ I, A)} : ℝ) →
            ∃ S_sub ⊆ ℱ,
              β * (#ℱ : ℝ) ≤ (#S_sub : ℝ) ∧ ENNReal.ofReal v ≤ Metric.ediam (⋂ A ∈ S_sub, A) := by
  classical
  obtain ⟨v, hv_pos, hQFH⟩ := quantitative_fractional_helly_diameter_succ hd
  refine ⟨v, hv_pos, fun {α} hα ↦ ?_⟩
  obtain ⟨β, hβ_pos, hQFH_α⟩ := hQFH hα
  refine ⟨β, hβ_pos, fun {ℱ} hℱ_card hconv hgood ↦ ?_⟩
  let e : Fin #ℱ ≃ ℱ := ℱ.equivFin.symm
  let F : Fin #ℱ → Set (EuclideanSpace ℝ (Fin d)) := fun i ↦ (e i).1
  have hF_conv : ∀ i : Fin #ℱ, Convex ℝ (F i) := fun i ↦ hconv (e i).1 (e i).2
  let φ : Finset (Fin #ℱ) → Finset (Set (EuclideanSpace ℝ (Fin d))) :=
    fun I ↦ I.image F
  have hFinj : Function.Injective F := fun i₁ i₂ hEq ↦ e.injective (Subtype.ext hEq)
  let H_idx : Finset (Finset (Fin #ℱ)) :=
    ((Finset.univ : Finset (Fin #ℱ)).powersetCard (d + 1)).filter
      (fun I ↦ 1 ≤ Metric.ediam (⋂ i ∈ I, F i))
  let H_fin : Finset (Finset (Set (EuclideanSpace ℝ (Fin d)))) :=
    (ℱ.powersetCard (d + 1)).filter
      (fun J ↦ 1 ≤ Metric.ediam (⋂ A ∈ J, A))
  have hncard_le :
      (Set.ncard {J : Finset (Set (EuclideanSpace ℝ (Fin d))) |
        J ⊆ ℱ ∧ J.card = d + 1 ∧ 1 ≤ Metric.ediam (⋂ A ∈ J, A)} : ℝ) ≤
      (Set.ncard {I : Finset (Fin #ℱ) |
        I.card = d + 1 ∧ 1 ≤ Metric.ediam (⋂ i ∈ I, F i)} : ℝ) := by
    have hset_fin : (H_fin : Set (Finset (Set (EuclideanSpace ℝ (Fin d))))) =
        {J : Finset (Set (EuclideanSpace ℝ (Fin d))) |
          J ⊆ ℱ ∧ J.card = d + 1 ∧ 1 ≤ Metric.ediam (⋂ A ∈ J, A)} := by
      ext J; simp [H_fin, Finset.mem_powersetCard, and_assoc]
    have hset_idx : (H_idx : Set (Finset (Fin #ℱ))) =
        {I : Finset (Fin #ℱ) | I.card = d + 1 ∧ 1 ≤ Metric.ediam (⋂ i ∈ I, F i)} := by
      ext I; simp [H_idx, Finset.mem_powersetCard]
    rw [← hset_fin, ← hset_idx, Set.ncard_coe_finset, Set.ncard_coe_finset]
    have hsub : H_fin ⊆ H_idx.image φ := by
      intro J hJ
      obtain ⟨hJ_pow, hJ_diam⟩ := Finset.mem_filter.mp hJ
      obtain ⟨hJ_sub, hJ_card⟩ := Finset.mem_powersetCard.mp hJ_pow
      let I : Finset (Fin #ℱ) := J.attach.image fun A ↦ ℱ.equivFin ⟨A.1, hJ_sub A.2⟩
      have hI_img : φ I = J := by
        ext A
        simp only [φ, I, F, e, Finset.mem_image, Finset.mem_attach, true_and]
        refine ⟨?_, fun hA ↦ ⟨ℱ.equivFin ⟨A, hJ_sub hA⟩, ⟨⟨A, hA⟩, rfl⟩, by simp⟩⟩
        rintro ⟨_, ⟨B, rfl⟩, rfl⟩
        simp
      have hI_card : I.card = d + 1 := by
        have hc := Finset.card_image_of_injective I hFinj
        change (φ I).card = I.card at hc
        rw [hI_img, hJ_card] at hc
        exact hc.symm
      have hI_diam : 1 ≤ Metric.ediam (⋂ i ∈ I, F i) := by
        have hbi : (⋂ A ∈ φ I, A) = ⋂ i ∈ I, F i := by
          simp only [φ, Finset.set_biInter_finset_image]
        rwa [← hbi, hI_img]
      exact Finset.mem_image.mpr ⟨I, Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hI_card⟩, hI_diam⟩, hI_img⟩
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
  obtain ⟨S, hS_card, hS_diam⟩ := hQFH_α hℱ_card hF_conv (hgood.trans hncard_le)
  have hFinj : Function.Injective F := fun i₁ i₂ hEq ↦ e.injective (Subtype.ext hEq)
  refine ⟨S.image F, fun A hA ↦ ?_,
    by rw [Finset.card_image_of_injective _ hFinj]; exact hS_card, ?_⟩
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
    exact (e i).2
  · rwa [Finset.set_biInter_finset_image]

/-- **Quantitative Fractional Helly theorem for diameter (existential `v`, Theorem 1.4).** -/
theorem exists_quantitative_fractional_helly_diameter_succ {d : ℕ} (hd : 1 ≤ d) :
    ∃ v : ℝ, 0 < v ∧
      ∀ {α : ℝ}, α ∈ Set.Ioo (0 : ℝ) 1 →
        ∃ β : ℝ, 0 < β ∧
          ∀ {n : ℕ}, d + 1 ≤ n →
            ∀ {F : Fin n → Set (EuclideanSpace ℝ (Fin d))},
              (∀ i : Fin n, Convex ℝ (F i)) →
              α * (n.choose (d + 1) : ℝ) ≤
                (Set.ncard {I : Finset (Fin n) |
                  I.card = d + 1 ∧ 1 ≤ Metric.ediam (⋂ i ∈ I, F i)} : ℝ) →
              ∃ S : Finset (Fin n),
                β * (n : ℝ) ≤ (#S : ℝ) ∧ ENNReal.ofReal v ≤ Metric.ediam (⋂ i ∈ S, F i) :=
  quantitative_fractional_helly_diameter_succ hd

end Papers.arxiv_2402_12268

end
