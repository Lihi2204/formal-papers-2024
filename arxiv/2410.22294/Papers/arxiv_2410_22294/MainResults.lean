module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Dymond, Vojtěch Kaluža, "Planar
   bilipschitz extension from separated nets", arXiv:2410.22294,
   https://arxiv.org/abs/2410.22294, DOI: https://doi.org/10.1112/jlms.70540. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PlanarBiLipschitz.SeparatedNet
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.Polynomial.Eval.SMul
import Papers.arxiv_2410_22294.HorizontalLines
import Papers.arxiv_2410_22294.StripExtension
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Main Planar Bi-Lipschitz Extension Theorems (`arXiv:2410.22294`, Section 1)

This module assembles the main results of Dymond and Kaluža (`arXiv:2410.22294`,
`2d_p.tex`):

1. **Explicit polynomial bi-Lipschitz extension from `ℤ²`**: every
   symmetrically `L`-bi-Lipschitz mapping `f : ℤ² → ℝ²` (`L ≥ 1`) extends to a globally
   symmetrically `(10 ^ 20000 * L ^ 6000)`-bi-Lipschitz mapping `F : ℝ² → ℝ²`.
2. **Polynomial bi-Lipschitz extension from `ℤ²`**: there exists a real
   polynomial `p` such that every `L`-bi-Lipschitz mapping `f : ℤ² → ℝ²` (`L ≥ 1`) admits a
   `p(L)`-bi-Lipschitz extension `F : ℝ² → ℝ²`.
3. **Bi-Lipschitz extension from arbitrary separated nets in `ℝ²`** (Corollary 1.2): the same
   polynomial `p` yields a `K * p(50 * R ^ 2 * K ^ 3 * L)`-bi-Lipschitz extension on `ℝ²` for every
   `L`-bi-Lipschitz mapping on an `(r, R)`-separated net `X ⊆ ℝ²`, where `K = 16 * max (6 / r) 1`.

The proof combines the multi-strip horizontal-line extension (`exists_strips_extension`), the
strip-boundary-to-strip extension (`exists_strip_extension`), Brouwer's invariance of domain and
bi-Lipschitz gluing (`Metric.symmBiLipschitzOnWith_union_of_frontier_subset` and
`Metric.symmBiLipschitzOnWith_iUnion_of_pairwise`), the strip-partition equivalence
(`exists_lattice_extension_of_strip_partition`), and the planar separated-net reduction
(`EuclideanSpace.exists_separatedNet_extension_of_lattice_extension`). The extension theorems rely
on Kovalev's two published bi-Lipschitz extension megatheorems (`exists_kovalev_line_extension`
via `HorizontalLines` and `exists_kovalev_circle_extension` via `StripExtension`).

## Main declarations

- `Papers.arxiv_2410_22294.exists_lattice_bilipschitz_extension_explicit`: explicit
  `(10 ^ 20000 * L ^ 6000)`-bi-Lipschitz extension from `ℤ²`.
- `Papers.arxiv_2410_22294.exists_lattice_bilipschitz_extension_poly`: polynomial bi-Lipschitz
  extension from `ℤ²`.
- `Papers.arxiv_2410_22294.exists_separatedNet_bilipschitz_extension`: polynomial bi-Lipschitz
  extension from any `(r, R)`-separated net in `ℝ²` (Corollary after `\label{thm:mainres}`).
- `Papers.arxiv_2410_22294.exists_separatedNet_bilipschitz_extension_explicit`: explicit-bound
  separated-net bi-Lipschitz extension on `ℝ²`.
- `Papers.arxiv_2410_22294.exists_extension_witness_anisotropicStretch`: non-vacuity witness
  verifying the main theorem hypotheses jointly on a nontrivial map on `ℤ²`.

## Source correspondence

- `2d_p.tex` (`arXiv:2410.22294`):
  `\label{thm:mainres}`,
  Corollary after `\label{thm:mainres}` (lines 260–266),
  Proof of Theorems `\ref{thm:mainres}` and `\ref{thm:mainres2}` (lines 349–364).

## Formalization Notes

None.
-/

public section

open EuclideanSpace Function Metric Set Topology

namespace Papers.arxiv_2410_22294

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

/-! ### Helper Geometry for Closed and Open Horizontal Strips -/

private noncomputable def vShiftHomeo (c : ℝ) : R2 ≃ₜ R2 :=
  Homeomorph.addRight (!₂[(0 : ℝ), c])

private lemma vShiftHomeo_apply_one (c : ℝ) (z : R2) : (vShiftHomeo c z) 1 = z 1 + c := by
  change (z + !₂[(0 : ℝ), c]) 1 = z 1 + c
  simp

private lemma vShiftHomeo_symm_apply_one (c : ℝ) (z : R2) :
    ((vShiftHomeo c).symm z) 1 = z 1 - c := by
  change (z + -(!₂[(0 : ℝ), c])) 1 = z 1 - c
  simp [sub_eq_add_neg]

private lemma isometry_vShiftHomeo (c : ℝ) : Isometry (vShiftHomeo c) :=
  isometry_add_right (!₂[(0 : ℝ), c])

private lemma isometry_vShiftHomeo_symm (c : ℝ) : Isometry (vShiftHomeo c).symm :=
  isometry_add_right (-(!₂[(0 : ℝ), c]))

private def horizOpenStrip (T : ℕ) (i : ℤ) : Set R2 :=
  {z | (T : ℝ) * ((i : ℝ) - 1) + 1 / 2 < z 1 ∧ z 1 < (T : ℝ) * (i : ℝ) + 1 / 2}

private lemma mem_horizOpenStrip_iff {T : ℕ} {i : ℤ} {z : R2} :
    z ∈ horizOpenStrip T i ↔
      (T : ℝ) * ((i : ℝ) - 1) + 1 / 2 < z 1 ∧ z 1 < (T : ℝ) * (i : ℝ) + 1 / 2 :=
  Iff.rfl

private lemma horizOpenStrip_subset_closed (T : ℕ) (i : ℤ) :
    horizOpenStrip T i ⊆ horizClosedStrip T i := fun _ hz ↦
  mem_horizClosedStrip_iff.mpr ⟨hz.1.le, hz.2.le⟩

private lemma stripBoundaryLines_subset_closed (T : ℕ) (i : ℤ) :
    stripBoundaryLines T i ⊆ horizClosedStrip T i := by
  intro z hz
  rw [mem_stripBoundaryLines_iff] at hz
  rw [mem_horizClosedStrip_iff]
  have hT : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
  rcases hz with h1 | h2
  · exact ⟨h1.ge, by nlinarith⟩
  · exact ⟨by nlinarith, h2.le⟩

private lemma horizClosedStrip_diff_open (T : ℕ) (i : ℤ) :
    horizClosedStrip T i \ horizOpenStrip T i = stripBoundaryLines T i := by
  ext z
  simp only [mem_sdiff, mem_horizClosedStrip_iff, mem_horizOpenStrip_iff,
    mem_stripBoundaryLines_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, hno⟩
    by_cases h1' : z 1 = (T : ℝ) * ((i : ℝ) - 1) + 1 / 2
    · exact Or.inl h1'
    · right
      by_contra h2'
      exact hno ⟨lt_of_le_of_ne h1 (Ne.symm h1'), lt_of_le_of_ne h2 h2'⟩
  · rintro (h1 | h2)
    · have hT : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
      exact ⟨⟨h1.ge, by nlinarith⟩, fun h ↦ by linarith [h.1]⟩
    · have hT : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
      exact ⟨⟨by nlinarith, h2.le⟩, fun h ↦ by linarith [h.2]⟩

private lemma isOpen_horizOpenStrip (T : ℕ) (i : ℤ) : IsOpen (horizOpenStrip T i) := by
  have hcont : Continuous (fun z : R2 ↦ z 1) :=
    (EuclideanSpace.proj (1 : Fin 2) (𝕜 := ℝ)).continuous
  have h1 : IsOpen {z : R2 | (T : ℝ) * ((i : ℝ) - 1) + 1 / 2 < z 1} :=
    isOpen_lt continuous_const hcont
  have h2 : IsOpen {z : R2 | z 1 < (T : ℝ) * (i : ℝ) + 1 / 2} :=
    isOpen_lt hcont continuous_const
  exact h1.inter h2

private lemma isClosed_horizClosedStrip (T : ℕ) (i : ℤ) : IsClosed (horizClosedStrip T i) := by
  have hcont : Continuous (fun z : R2 ↦ z 1) :=
    (EuclideanSpace.proj (1 : Fin 2) (𝕜 := ℝ)).continuous
  have h1 : IsClosed {z : R2 | (T : ℝ) * ((i : ℝ) - 1) + 1 / 2 ≤ z 1} :=
    isClosed_le continuous_const hcont
  have h2 : IsClosed {z : R2 | z 1 ≤ (T : ℝ) * (i : ℝ) + 1 / 2} :=
    isClosed_le hcont continuous_const
  have heq : horizClosedStrip T i =
      {z : R2 | (T : ℝ) * ((i : ℝ) - 1) + 1 / 2 ≤ z 1} ∩
      {z : R2 | z 1 ≤ (T : ℝ) * (i : ℝ) + 1 / 2} := by
    ext z; simp [mem_horizClosedStrip_iff]
  rw [heq]
  exact h1.inter h2

private lemma isConnected_horizOpenStrip {T : ℕ} (hT : 0 < T) (i : ℤ) :
    IsConnected (horizOpenStrip T i) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hne : (horizOpenStrip T i).Nonempty := by
    refine ⟨!₂[0, (T : ℝ) * ((i : ℝ) - 1) + 1 / 2 + (T : ℝ) / 2], ?_⟩
    rw [mem_horizOpenStrip_iff]
    change (T : ℝ) * ((i : ℝ) - 1) + 1 / 2 <
        (T : ℝ) * ((i : ℝ) - 1) + 1 / 2 + (T : ℝ) / 2 ∧
      (T : ℝ) * ((i : ℝ) - 1) + 1 / 2 + (T : ℝ) / 2 < (T : ℝ) * (i : ℝ) + 1 / 2
    constructor <;> linarith
  have hconv : Convex ℝ (horizOpenStrip T i) := by
    intro x hx y hy a b ha hb hab
    rw [mem_horizOpenStrip_iff] at hx hy ⊢
    change (T : ℝ) * ((i : ℝ) - 1) + 1 / 2 < a * x 1 + b * y 1 ∧
      a * x 1 + b * y 1 < (T : ℝ) * (i : ℝ) + 1 / 2
    have hlo : (T : ℝ) * ((i : ℝ) - 1) + 1 / 2 =
        a * ((T : ℝ) * ((i : ℝ) - 1) + 1 / 2) + b * ((T : ℝ) * ((i : ℝ) - 1) + 1 / 2) := by
      rw [← add_mul, hab, one_mul]
    have hhi : (T : ℝ) * (i : ℝ) + 1 / 2 =
        a * ((T : ℝ) * (i : ℝ) + 1 / 2) + b * ((T : ℝ) * (i : ℝ) + 1 / 2) := by
      rw [← add_mul, hab, one_mul]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hy
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · have ha1 : a = 1 := by linarith
        subst ha1; simpa using hx
      · exact ⟨by nlinarith, by nlinarith⟩
  exact hconv.isConnected hne

private lemma interior_horizClosedStrip (T : ℕ) (i : ℤ) :
    interior (horizClosedStrip T i) = horizOpenStrip T i := by
  refine Subset.antisymm ?_
    (interior_maximal (horizOpenStrip_subset_closed T i) (isOpen_horizOpenStrip T i))
  intro z hz
  have hzS : (T : ℝ) * ((i : ℝ) - 1) + 1 / 2 ≤ z 1 ∧ z 1 ≤ (T : ℝ) * (i : ℝ) + 1 / 2 :=
    mem_horizClosedStrip_iff.mp (interior_subset hz)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  rw [mem_horizOpenStrip_iff]
  constructor
  · by_contra hle
    have heq : z 1 = (T : ℝ) * ((i : ℝ) - 1) + 1 / 2 := le_antisymm (not_lt.mp hle) hzS.1
    let w : R2 := !₂[z 0, z 1 - r / 2]
    have hw_ball : w ∈ Metric.ball z r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hn : ‖w - z‖ = r / 2 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        have h0 : (w - z) 0 = 0 := by change z 0 - z 0 = 0; ring
        have h1 : (w - z) 1 = -(r / 2) := by change (z 1 - r / 2) - z 1 = -(r / 2); ring
        rw [h0, h1]
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
          norm_neg, Real.norm_eq_abs, abs_of_pos (half_pos hr_pos)]
        exact Real.sqrt_sq (half_pos hr_pos).le
      rw [hn]; linarith
    have hwS := mem_horizClosedStrip_iff.mp (interior_subset (hr_sub hw_ball))
    have hw1 : w 1 = z 1 - r / 2 := rfl
    linarith [hwS.1]
  · by_contra hle
    have heq : z 1 = (T : ℝ) * (i : ℝ) + 1 / 2 := le_antisymm hzS.2 (not_lt.mp hle)
    let w : R2 := !₂[z 0, z 1 + r / 2]
    have hw_ball : w ∈ Metric.ball z r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hn : ‖w - z‖ = r / 2 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        have h0 : (w - z) 0 = 0 := by change z 0 - z 0 = 0; ring
        have h1 : (w - z) 1 = r / 2 := by change (z 1 + r / 2) - z 1 = r / 2; ring
        rw [h0, h1]
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
          Real.norm_eq_abs, abs_of_pos (half_pos hr_pos)]
        exact Real.sqrt_sq (half_pos hr_pos).le
      rw [hn]; linarith
    have hwS := mem_horizClosedStrip_iff.mp (interior_subset (hr_sub hw_ball))
    have hw1 : w 1 = z 1 + r / 2 := rfl
    linarith [hwS.2]

private lemma frontier_horizClosedStrip (T : ℕ) (i : ℤ) :
    frontier (horizClosedStrip T i) = stripBoundaryLines T i := by
  rw [frontier, (isClosed_horizClosedStrip T i).closure_eq, interior_horizClosedStrip T i,
    horizClosedStrip_diff_open T i]

private lemma horizClosedStrip_inter_horizGridLines {T : ℕ} (hT : 0 < T) (i : ℤ) :
    horizClosedStrip T i ∩ horizGridLines T = stripBoundaryLines T i := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  ext z
  simp only [mem_inter_iff, mem_horizClosedStrip_iff, mem_horizGridLines_iff,
    mem_stripBoundaryLines_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨j, hj⟩⟩
    have hj_ge : (i : ℝ) - 1 ≤ (j : ℝ) := by nlinarith
    have hj_le : (j : ℝ) ≤ (i : ℝ) := by nlinarith
    have hj_ge' : i - 1 ≤ j := by exact_mod_cast hj_ge
    have hj_le' : j ≤ i := by exact_mod_cast hj_le
    have hcases : j = i - 1 ∨ j = i := by omega
    rcases hcases with rfl | rfl
    · left; push_cast at hj; exact hj
    · right; exact hj
  · rintro (h1 | h2)
    · exact ⟨⟨h1.ge, by nlinarith⟩, ⟨i - 1, by push_cast; exact h1⟩⟩
    · exact ⟨⟨by nlinarith, h2.le⟩, ⟨i, h2⟩⟩

private lemma horizClosedStrip_inter_subset_boundary {T : ℕ} (hT : 0 < T) {i j : ℤ}
    (hij : i ≠ j) :
    horizClosedStrip T i ∩ horizClosedStrip T j ⊆ stripBoundaryLines T i := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  intro z ⟨hi, hj⟩
  rw [mem_horizClosedStrip_iff] at hi hj
  rw [mem_stripBoundaryLines_iff]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hle : i ≤ j - 1 := by omega
    have hle' : (i : ℝ) ≤ (j : ℝ) - 1 := by exact_mod_cast hle
    right; nlinarith
  · have hle : j ≤ i - 1 := by omega
    have hle' : (j : ℝ) ≤ (i : ℝ) - 1 := by exact_mod_cast hle
    left; nlinarith

private lemma iUnion_horizClosedStrip_eq_univ {T : ℕ} (hT : 0 < T) :
    (⋃ i : ℤ, horizClosedStrip T i) = Set.univ := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  ext z
  simp only [mem_iUnion, mem_horizClosedStrip_iff, mem_univ, iff_true]
  let i : ℤ := ⌈(z 1 - 1 / 2) / (T : ℝ)⌉
  have hhi : (z 1 - 1 / 2) / (T : ℝ) ≤ (i : ℝ) := Int.le_ceil _
  have hlt : (i : ℝ) < (z 1 - 1 / 2) / (T : ℝ) + 1 := Int.ceil_lt_add_one _
  have hlo : (i : ℝ) - 1 < (z 1 - 1 / 2) / (T : ℝ) := by linarith
  refine ⟨i, ?_, ?_⟩
  · have h1 := (lt_div_iff₀ hT_pos).mp hlo
    linarith
  · have h2 := (div_le_iff₀ hT_pos).mp hhi
    linarith

private lemma isClosed_image_horizClosedStrip {T : ℕ} {M : ℝ} {Fi : R2 → R2} (i : ℤ)
    (hFi : SymmBiLipschitzOnWith M Fi (horizClosedStrip T i)) :
    IsClosed (Fi '' horizClosedStrip T i) := by
  have hcomp : IsComplete (horizClosedStrip T i) := (isClosed_horizClosedStrip T i).isComplete
  have hind : IsUniformInducing ((horizClosedStrip T i).domRestrict Fi) := by
    have hbi := symmBiLipschitzOnWith_iff_restrict.mp hFi
    exact hbi.antilipschitzWith.isUniformInducing hbi.lipschitzWith.uniformContinuous
  have hrange : range ((horizClosedStrip T i).domRestrict Fi) = Fi '' horizClosedStrip T i := by
    ext u; simp
  rw [← hrange]
  have : CompleteSpace (horizClosedStrip T i) := hcomp.completeSpace_coe
  exact hind.isComplete_range.isClosed

private lemma closure_image_horizOpenStrip {T : ℕ} (hT : 0 < T) {M : ℝ} {Fi : R2 → R2} (i : ℤ)
    (hFi : SymmBiLipschitzOnWith M Fi (horizClosedStrip T i)) :
    closure (Fi '' horizOpenStrip T i) = Fi '' horizClosedStrip T i := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  refine Subset.antisymm
    ((isClosed_image_horizClosedStrip i hFi).closure_subset_iff.mpr
      (image_mono (horizOpenStrip_subset_closed T i))) ?_
  rintro _ ⟨x, hx, rfl⟩
  have hx' := mem_horizClosedStrip_iff.mp hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  let mid : ℝ := (T : ℝ) * ((i : ℝ) - 1) + 1 / 2 + (T : ℝ) / 2
  let t : ℝ := min (1 / 2) (ε / (2 * M * (T : ℝ)))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity [hFi.pos]))
  have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_le_eps : t ≤ ε / (2 * M * (T : ℝ)) := min_le_right _ _
  let y : R2 := !₂[x 0, (1 - t) * x 1 + t * mid]
  have hy_open : y ∈ horizOpenStrip T i := by
    rw [mem_horizOpenStrip_iff]
    change (T : ℝ) * ((i : ℝ) - 1) + 1 / 2 < (1 - t) * x 1 + t * mid ∧
      (1 - t) * x 1 + t * mid < (T : ℝ) * (i : ℝ) + 1 / 2
    have h1 : (T : ℝ) * ((i : ℝ) - 1) + 1 / 2 < mid := by dsimp only [mid]; linarith
    have h2 : mid < (T : ℝ) * (i : ℝ) + 1 / 2 := by dsimp only [mid]; linarith
    constructor <;> nlinarith [hx'.1, hx'.2]
  have hdist_xy : dist x y ≤ t * (T : ℝ) := by
    rw [dist_eq_norm]
    have h0 : (x - y) 0 = 0 := by change x 0 - x 0 = 0; ring
    have h1 : (x - y) 1 = t * (x 1 - mid) := by change x 1 - ((1 - t) * x 1 + t * mid) = _; ring
    have hnorm : ‖x - y‖ = |t * (x 1 - mid)| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, h0, h1]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
        Real.norm_eq_abs]
      exact Real.sqrt_sq (abs_nonneg _)
    rw [hnorm, abs_mul, abs_of_pos ht_pos]
    have habs : |x 1 - mid| ≤ (T : ℝ) := by
      rw [abs_le]; dsimp only [mid]; constructor <;> linarith [hx'.1, hx'.2]
    exact mul_le_mul_of_nonneg_left habs ht_pos.le
  refine ⟨Fi y, mem_image_of_mem Fi hy_open, ?_⟩
  calc dist (Fi x) (Fi y) ≤ M * dist x y :=
        hFi.dist_le_mul hx (horizOpenStrip_subset_closed T i hy_open)
    _ ≤ M * (t * (T : ℝ)) := mul_le_mul_of_nonneg_left hdist_xy hFi.pos.le
    _ = (M * (T : ℝ)) * t := by ring
    _ ≤ (M * (T : ℝ)) * (ε / (2 * M * (T : ℝ))) :=
        mul_le_mul_of_nonneg_left ht_le_eps (by positivity [hFi.pos])
    _ = ε / 2 := by
        have hM : M ≠ 0 := hFi.pos.ne'
        have hTn : (T : ℝ) ≠ 0 := hT_pos.ne'
        field_simp [hM, hTn]
    _ < ε := half_lt_self hε

/-! ### Main Results (`thm:mainres2`, `thm:mainres`, and Separated-Net Corollary) -/

/-- **Explicit planar lattice bi-Lipschitz extension theorem**.
For any `L ≥ 1` and any symmetrically `L`-bi-Lipschitz mapping `f : ℝ² → ℝ²` on `ℤ²`, there exists
a globally symmetrically `(10 ^ 20000 * L ^ 6000)`-bi-Lipschitz mapping `F : ℝ² → ℝ²` agreeing with
`f` on `ℤ²`. -/
theorem exists_lattice_bilipschitz_extension_explicit {L : ℝ} (hL : 1 ≤ L)
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : SymmBiLipschitzOnWith L f intLattice2) :
    ∃ F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      SymmBiLipschitzWith (10 ^ 20000 * L ^ 6000) F ∧ EqOn F f intLattice2 := by
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  let T : ℕ := Nat.ceil ((10 : ℝ) ^ 40 * L ^ 16)
  let M₁ : ℝ := 10 ^ 39 * L ^ 15
  let K : ℝ := 10 ^ 24 * L ^ 11
  let M₂ : ℝ := 10 ^ 200 * L ^ 77
  have hT_ge : (10 : ℝ) ^ 40 * L ^ 16 ≤ (T : ℝ) := Nat.le_ceil _
  have hT_pos : 0 < T := by
    have h1 : (1 : ℝ) ≤ (10 : ℝ) ^ 40 * L ^ 16 := by
      have hLp : (1 : ℝ) ≤ L ^ 16 := one_le_pow₀ hL
      have h10 : (1 : ℝ) ≤ (10 : ℝ) ^ 40 := one_le_pow₀ (by norm_num)
      nlinarith
    have hT1 : (1 : ℝ) ≤ (T : ℝ) := h1.trans hT_ge
    exact_mod_cast (lt_of_lt_of_le zero_lt_one hT1)
  have hT_pos_real : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
  have hT_le : (T : ℝ) ≤ 10 ^ 41 * L ^ 16 := by
    have hlt : (T : ℝ) < (10 : ℝ) ^ 40 * L ^ 16 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hLp : (1 : ℝ) ≤ L ^ 16 := one_le_pow₀ hL
    have h10 : (1 : ℝ) ≤ (10 : ℝ) ^ 40 * L ^ 16 := by
      have : (1 : ℝ) ≤ (10 : ℝ) ^ 40 := one_le_pow₀ (by norm_num)
      nlinarith
    have hcalc : (10 : ℝ) ^ 41 * L ^ 16 = 10 * ((10 : ℝ) ^ 40 * L ^ 16) := by ring
    linarith
  have hK_ge : 1 ≤ K := by
    have hLp : (1 : ℝ) ≤ L ^ 11 := one_le_pow₀ hL
    have h10 : (1 : ℝ) ≤ (10 : ℝ) ^ 24 := one_le_pow₀ (by norm_num)
    dsimp only [K]; nlinarith
  have hM₂_ge_raw : 10 ^ 19 * K ^ 7 ≤ M₂ := by
    dsimp only [K, M₂]
    have hpow : (10 : ℝ) ^ 19 * ((10 : ℝ) ^ 24 * L ^ 11) ^ 7 = (10 : ℝ) ^ 187 * L ^ 77 := by ring
    rw [hpow]
    have h10 : (10 : ℝ) ^ 187 ≤ (10 : ℝ) ^ 200 :=
      pow_le_pow_right₀ (by norm_num) (by norm_num)
    exact mul_le_mul_of_nonneg_right h10 (by positivity)
  have hK_le_M₂ : K ≤ M₂ := by
    have hK7 : K ≤ K ^ 7 := le_self_pow₀ hK_ge (by norm_num)
    have h1 : K ≤ 10 ^ 19 * K ^ 7 := by
      have h10 : (1 : ℝ) ≤ (10 : ℝ) ^ 19 := one_le_pow₀ (by norm_num)
      nlinarith [hK_ge]
    exact h1.trans hM₂_ge_raw
  -- Step 1: Apply `thm:strips` to obtain `Ftilde` and pairwise disjoint open strip domains `V i`.
  obtain ⟨Ftilde, V, hFtilde_all, hFtilde_eq, hFtilde_grid, hV_prop, hV_disj, hV_lat⟩ :=
    exists_strips_extension hL hT_ge hf
  -- Step 2: Apply `thm:ext_to_strip` (shifted) on each horizontal strip `S i`.
  have hex_strip : ∀ i : ℤ, ∃ Fi : R2 → R2,
      SymmBiLipschitzOnWith M₂ Fi (horizClosedStrip T i) ∧
      EqOn Fi Ftilde (stripBoundaryLines T i) := by
    intro i
    let c : ℝ := (T : ℝ) * ((i : ℝ) - 1) + 1 / 2
    let τ : R2 ≃ₜ R2 := vShiftHomeo c
    have hτ_bd : MapsTo τ {z : R2 | z 1 = 0 ∨ z 1 = (T : ℝ)} (horizGridLines T) := by
      intro z hz
      rw [mem_horizGridLines_iff]
      rcases hz with h0 | hT'
      · refine ⟨i - 1, ?_⟩
        rw [vShiftHomeo_apply_one]; push_cast; dsimp only [c]; linarith
      · refine ⟨i, ?_⟩
        rw [vShiftHomeo_apply_one]; dsimp only [c]; linarith
    have hft_bd : SymmBiLipschitzOnWith K (Ftilde ∘ τ) {z : R2 | z 1 = 0 ∨ z 1 = (T : ℝ)} := by
      simpa [mul_one] using hFtilde_grid.comp
        ((isometry_vShiftHomeo c).symmBiLipschitzOnWith _) hτ_bd
    obtain ⟨Hi, hHi_bi, hHi_eq⟩ := exists_strip_extension hK_ge hT_pos_real hft_bd
    refine ⟨Hi ∘ τ.symm, ?_, ?_⟩
    · have hτs_strip : MapsTo τ.symm (horizClosedStrip T i)
          {z : R2 | 0 ≤ z 1 ∧ z 1 ≤ (T : ℝ)} := by
        intro z hz
        rw [mem_horizClosedStrip_iff] at hz
        change 0 ≤ (τ.symm z) 1 ∧ (τ.symm z) 1 ≤ (T : ℝ)
        rw [vShiftHomeo_symm_apply_one]; dsimp only [c]; constructor <;> linarith
      have hbi_raw : SymmBiLipschitzOnWith (10 ^ 19 * K ^ 7) (Hi ∘ τ.symm)
          (horizClosedStrip T i) := by
        simpa [mul_one] using hHi_bi.comp
          ((isometry_vShiftHomeo_symm c).symmBiLipschitzOnWith _) hτs_strip
      exact hbi_raw.mono subset_rfl hM₂_ge_raw
    · intro z hz
      rw [mem_stripBoundaryLines_iff] at hz
      have hτs_z : τ.symm z ∈ {w : R2 | w 1 = 0 ∨ w 1 = (T : ℝ)} := by
        change (τ.symm z) 1 = 0 ∨ (τ.symm z) 1 = (T : ℝ)
        rw [vShiftHomeo_symm_apply_one]; dsimp only [c]
        rcases hz with h1 | h2
        · left; linarith
        · right; linarith
      change Hi (τ.symm z) = Ftilde z
      rw [hHi_eq hτs_z]
      exact congrArg Ftilde (τ.apply_symm_apply z)
  choose Fi hFi_bi hFi_eq using hex_strip
  -- Step 3: Identify `Fi '' horizOpenStrip T i = V i` and `Fi '' horizClosedStrip T i`.
  have hFi_open_eq : ∀ i : ℤ, Fi i '' horizOpenStrip T i = V i := by
    intro i
    have hU_open : IsOpen (horizOpenStrip T i) := isOpen_horizOpenStrip T i
    have hU_conn : IsConnected (horizOpenStrip T i) := isConnected_horizOpenStrip hT_pos i
    have hU_sub : horizOpenStrip T i ⊆ horizClosedStrip T i := horizOpenStrip_subset_closed T i
    have himg_open : IsOpen (Fi i '' horizOpenStrip T i) :=
      hU_open.image_of_continuousOn_of_injOn (E := R2) (F := R2)
        ((hFi_bi i).continuousOn.mono hU_sub) ((hFi_bi i).injOn.mono hU_sub) rfl
    have himg_conn : IsConnected (Fi i '' horizOpenStrip T i) :=
      hU_conn.image (Fi i) ((hFi_bi i).continuousOn.mono hU_sub)
    have himg_fr : frontier (Fi i '' horizOpenStrip T i) = Ftilde '' stripBoundaryLines T i := by
      rw [frontier, closure_image_horizOpenStrip hT_pos i (hFi_bi i), himg_open.interior_eq]
      have hdiff : Fi i '' horizClosedStrip T i \ Fi i '' horizOpenStrip T i =
          Fi i '' (horizClosedStrip T i \ horizOpenStrip T i) := by
        ext u; constructor
        · rintro ⟨⟨x, hxS, rfl⟩, hnot⟩
          exact ⟨x, ⟨hxS, fun hxU ↦ hnot ⟨x, hxU, rfl⟩⟩, rfl⟩
        · rintro ⟨x, ⟨hxS, hxU⟩, rfl⟩
          refine ⟨⟨x, hxS, rfl⟩, ?_⟩
          rintro ⟨y, hyU, hyx⟩
          have heq : y = x := (hFi_bi i).injOn (hU_sub hyU) hxS hyx
          exact hxU (heq ▸ hyU)
      rw [hdiff, horizClosedStrip_diff_open T i]
      exact image_congr (hFi_eq i)
    exact (hV_prop i).2.2.2 _ himg_open himg_conn himg_fr
  have hFi_closed_eq : ∀ i : ℤ,
      Fi i '' horizClosedStrip T i = V i ∪ Ftilde '' stripBoundaryLines T i := by
    intro i
    rw [← hFi_open_eq i, ← image_congr (hFi_eq i), ← image_union]
    congr 1
    ext z
    simp only [mem_union, mem_horizOpenStrip_iff, mem_stripBoundaryLines_iff,
      mem_horizClosedStrip_iff]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h1' : z 1 = (T : ℝ) * ((i : ℝ) - 1) + 1 / 2
      · exact Or.inr (Or.inl h1')
      · by_cases h2' : z 1 = (T : ℝ) * (i : ℝ) + 1 / 2
        · exact Or.inr (Or.inr h2')
        · exact Or.inl ⟨lt_of_le_of_ne h1 (Ne.symm h1'), lt_of_le_of_ne h2 h2'⟩
    · rintro (⟨h1, h2⟩ | h1 | h2)
      · exact ⟨h1.le, h2.le⟩
      · exact ⟨h1.ge, by linarith⟩
      · exact ⟨by linarith, h2.le⟩
  -- Step 4: Every `V i` is disjoint from `Ftilde '' horizGridLines T`.
  have hV_disj_grid : ∀ i : ℤ, Disjoint (V i) (Ftilde '' horizGridLines T) := by
    intro i
    rw [Set.disjoint_left]
    rintro u hu ⟨z, hz, rfl⟩
    rw [mem_horizGridLines_iff] at hz
    obtain ⟨j, hj⟩ := hz
    have hz_bdj : z ∈ stripBoundaryLines T j := by
      rw [mem_stripBoundaryLines_iff]; exact Or.inr hj
    have hu_frj : Ftilde z ∈ frontier (V j) := by
      rw [(hV_prop j).2.2.1]; exact mem_image_of_mem Ftilde hz_bdj
    by_cases hij : i = j
    · subst hij
      have hopen : IsOpen (V i) := (hV_prop i).1
      rw [frontier, hopen.interior_eq] at hu_frj
      exact hu_frj.2 hu
    · have hdisj_cl : Disjoint (V i) (closure (V j)) :=
        (hV_disj hij).closure_right (hV_prop i).1
      exact Set.disjoint_left.mp hdisj_cl hu hu_frj.1
  -- Step 5: Glue the strip extensions `Fi` into `G : R2 → R2`.
  let G : R2 → R2 := glueFamily (horizClosedStrip T) Fi Ftilde
  have hG_compat : PairwiseEqOn (horizClosedStrip T) Fi := by
    intro i j z hz
    by_cases hij : i = j
    · subst hij; rfl
    · have hzi : z ∈ stripBoundaryLines T i := horizClosedStrip_inter_subset_boundary hT_pos hij hz
      have hzj : z ∈ stripBoundaryLines T j :=
        horizClosedStrip_inter_subset_boundary hT_pos (Ne.symm hij) ⟨hz.2, hz.1⟩
      rw [hFi_eq i hzi, hFi_eq j hzj]
  have hG_eq_Fi : ∀ i : ℤ, EqOn G (Fi i) (horizClosedStrip T i) :=
    fun i _ hx ↦ glueFamily_of_mem hG_compat hx
  have hG_eq_grid : EqOn G Ftilde (horizGridLines T) := by
    intro z hz
    obtain ⟨j, hj⟩ := mem_horizGridLines_iff.mp hz
    have hz_bd : z ∈ stripBoundaryLines T j := by
      rw [mem_stripBoundaryLines_iff]; exact Or.inr hj
    rw [hG_eq_Fi j (stripBoundaryLines_subset_closed T j hz_bd), hFi_eq j hz_bd]
  -- Step 6: Prove `G` is `M₂`-bi-Lipschitz on each `S i ∪ horizGridLines T`, then pairwise on
  -- `S i ∪ S j`, and hence globally on `ℝ²`.
  have hG_SH : ∀ i : ℤ,
      SymmBiLipschitzOnWith M₂ G (horizClosedStrip T i ∪ horizGridLines T) := by
    intro i
    refine symmBiLipschitzOnWith_union_of_frontier_subset
      (hG_eq_Fi i) hG_eq_grid (hFi_bi i) (hFtilde_grid.mono subset_rfl hK_le_M₂) ?_ ?_
    · rw [frontier_horizClosedStrip T i, horizClosedStrip_inter_horizGridLines hT_pos i]
    · rw [horizClosedStrip_inter_horizGridLines hT_pos i, image_congr (hFi_eq i), hFi_closed_eq i]
      ext u; constructor
      · rintro ⟨hu1 | hu1, hu2⟩
        · exact (Set.disjoint_left.mp (hV_disj_grid i) hu1 hu2).elim
        · exact hu1
      · intro hu
        refine ⟨Or.inr hu, ?_⟩
        obtain ⟨z, hz, rfl⟩ := hu
        exact mem_image_of_mem Ftilde (horizClosedStrip_inter_horizGridLines hT_pos i ▸ hz).2
  have hG_pair : ∀ i j : ℤ,
      SymmBiLipschitzOnWith M₂ G (horizClosedStrip T i ∪ horizClosedStrip T j) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [union_self]
      exact (hG_SH i).mono subset_union_left le_rfl
    · have hinter_eq : horizClosedStrip T i ∩ (horizClosedStrip T j ∪ horizGridLines T) =
          stripBoundaryLines T i := by
        ext z; constructor
        · rintro ⟨hzi, hzj | hzg⟩
          · exact horizClosedStrip_inter_subset_boundary hT_pos hij ⟨hzi, hzj⟩
          · exact horizClosedStrip_inter_horizGridLines hT_pos i ▸ ⟨hzi, hzg⟩
        · intro hz
          have hpair := horizClosedStrip_inter_horizGridLines hT_pos i ▸ hz
          exact ⟨hpair.1, Or.inr hpair.2⟩
      have hG_img_Si : G '' horizClosedStrip T i = V i ∪ Ftilde '' stripBoundaryLines T i := by
        rw [image_congr (hG_eq_Fi i), hFi_closed_eq i]
      have hG_img_SjH : G '' (horizClosedStrip T j ∪ horizGridLines T) =
          V j ∪ Ftilde '' horizGridLines T := by
        rw [image_union, image_congr (hG_eq_Fi j), hFi_closed_eq j, image_congr hG_eq_grid]
        ext u; simp only [mem_union]; constructor
        · rintro ((hu | ⟨z, hz, rfl⟩) | hu)
          · exact Or.inl hu
          · exact Or.inr (mem_image_of_mem Ftilde
              (horizClosedStrip_inter_horizGridLines hT_pos j ▸ hz).2)
          · exact Or.inr hu
        · rintro (hu | hu)
          · exact Or.inl (Or.inl hu)
          · exact Or.inr hu
      have hbi_big : SymmBiLipschitzOnWith M₂ G
          (horizClosedStrip T i ∪ (horizClosedStrip T j ∪ horizGridLines T)) := by
        refine symmBiLipschitzOnWith_union_of_frontier_subset
          (eqOn_refl G _) (eqOn_refl G _)
          ((hG_SH i).mono subset_union_left le_rfl) (hG_SH j) ?_ ?_
        · rw [frontier_horizClosedStrip T i, hinter_eq]
        · rw [hinter_eq, hG_img_Si, hG_img_SjH]
          have hG_img_Bi : G '' stripBoundaryLines T i = Ftilde '' stripBoundaryLines T i := by
            refine image_congr fun z hz ↦ ?_
            rw [hG_eq_Fi i (stripBoundaryLines_subset_closed T i hz), hFi_eq i hz]
          rw [hG_img_Bi]
          ext u; constructor
          · rintro ⟨hu1 | hu1, hu2 | hu2⟩
            · exact (Set.disjoint_left.mp (hV_disj hij) hu1 hu2).elim
            · exact (Set.disjoint_left.mp (hV_disj_grid i) hu1 hu2).elim
            · obtain ⟨z, hz, rfl⟩ := hu1
              have hzg : z ∈ horizGridLines T :=
                (horizClosedStrip_inter_horizGridLines hT_pos i ▸ hz).2
              exact (Set.disjoint_left.mp (hV_disj_grid j) hu2
                (mem_image_of_mem Ftilde hzg)).elim
            · exact hu1
          · intro hu
            obtain ⟨z, hz, rfl⟩ := hu
            have hzg : z ∈ horizGridLines T :=
              (horizClosedStrip_inter_horizGridLines hT_pos i ▸ hz).2
            exact ⟨Or.inr (mem_image_of_mem Ftilde hz), Or.inr (mem_image_of_mem Ftilde hzg)⟩
      exact hbi_big.mono (fun _ hz ↦ hz.elim Or.inl (fun h ↦ Or.inr (Or.inl h))) le_rfl
  have hG_bi : SymmBiLipschitzWith M₂ G := by
    rw [← symmBiLipschitzOnWith_univ, ← iUnion_horizClosedStrip_eq_univ hT_pos]
    exact symmBiLipschitzOnWith_iUnion_of_pairwise (by positivity) hG_pair
  -- Step 7: Apply `thm:bil_ext_equiv` (`exists_lattice_extension_of_strip_partition`) and simplify
  -- the explicit constant bound.
  have hglue_bi : SymmBiLipschitzOnWith M₁ (gluePair intLattice2 f G)
      (intLattice2 ∪ horizGridLines T) := by
    refine hFtilde_all.congr fun z hz ↦ ?_
    by_cases hz_lat : z ∈ intLattice2
    · rw [gluePair_of_mem_left hz_lat, hFtilde_eq hz_lat]
    · have hz_grid : z ∈ horizGridLines T := hz.resolve_left hz_lat
      rw [gluePair_of_notMem_left hz_lat, hG_eq_grid hz_grid]
  have hpart : ∀ i : ℤ,
      f '' (intLattice2 ∩ horizClosedStrip T i) ⊆ G '' horizClosedStrip T i := by
    intro i u hu
    have huV : u ∈ V i := hV_lat i hu
    rw [image_congr (hG_eq_Fi i), hFi_closed_eq i]
    exact Or.inl huV
  obtain ⟨F, hF_bi, hF_eq⟩ :=
    exists_lattice_extension_of_strip_partition hT_pos hG_bi hglue_bi hpart
  have hconst_eq :
      (10 : ℝ) ^ 84 * M₁ ^ 52 * M₂ ^ 54 * ((10 : ℝ) ^ 41 * L ^ 16) ^ 30 =
        (10 : ℝ) ^ 14142 * L ^ 5418 := by
    dsimp only [M₁, M₂]
    have hmul : ∀ (a b : ℝ) (n : ℕ), (a * b) ^ n = a ^ n * b ^ n := mul_pow
    rw [hmul, hmul, hmul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
    have hcomm :
        (10 : ℝ) ^ 84 * ((10 : ℝ) ^ (39 * 52) * L ^ (15 * 52)) *
          ((10 : ℝ) ^ (200 * 54) * L ^ (77 * 54)) *
          ((10 : ℝ) ^ (41 * 30) * L ^ (16 * 30)) =
        ((10 : ℝ) ^ 84 * (10 : ℝ) ^ (39 * 52) * (10 : ℝ) ^ (200 * 54) * (10 : ℝ) ^ (41 * 30)) *
          (L ^ (15 * 52) * L ^ (77 * 54) * L ^ (16 * 30)) := by
      ac_rfl
    rw [hcomm, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
  have hconst_le :
      10 ^ 84 * M₁ ^ 52 * M₂ ^ 54 * (T : ℝ) ^ 30 ≤ (10 : ℝ) ^ 20000 * L ^ 6000 := by
    have hT30 : (T : ℝ) ^ 30 ≤ ((10 : ℝ) ^ 41 * L ^ 16) ^ 30 :=
      pow_le_pow_left₀ (Nat.cast_nonneg T) hT_le 30
    have h10_le : (10 : ℝ) ^ 14142 ≤ (10 : ℝ) ^ 20000 :=
      pow_le_pow_right₀ (by norm_num) (by norm_num)
    have hL_le : L ^ 5418 ≤ L ^ 6000 := pow_le_pow_right₀ hL (by norm_num)
    calc 10 ^ 84 * M₁ ^ 52 * M₂ ^ 54 * (T : ℝ) ^ 30
        ≤ 10 ^ 84 * M₁ ^ 52 * M₂ ^ 54 * ((10 : ℝ) ^ 41 * L ^ 16) ^ 30 :=
          mul_le_mul_of_nonneg_left hT30 (by positivity)
      _ = (10 : ℝ) ^ 14142 * L ^ 5418 := hconst_eq
      _ ≤ (10 : ℝ) ^ 20000 * L ^ 6000 :=
          mul_le_mul h10_le hL_le (by positivity) (by positivity)
  exact ⟨F, hF_bi.mono hconst_le, hF_eq⟩

/-- **Planar lattice bi-Lipschitz extension theorem**.
There exists a polynomial `p : Polynomial ℝ` such that for every `L ≥ 1` and every symmetrically
`L`-bi-Lipschitz mapping `f : ℝ² → ℝ²` on `ℤ²`, there exists a globally symmetrically
`(p.eval L)`-bi-Lipschitz mapping `F : ℝ² → ℝ²` agreeing with `f` on `ℤ²`. -/
theorem exists_lattice_bilipschitz_extension_poly :
    ∃ p : Polynomial ℝ,
      ∀ (L : ℝ), 1 ≤ L →
        ∀ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
          SymmBiLipschitzOnWith L f intLattice2 →
            ∃ F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
              SymmBiLipschitzWith (p.eval L) F ∧ EqOn F f intLattice2 := by
  refine ⟨Polynomial.C ((10 : ℝ) ^ 20000) * Polynomial.X ^ 6000, fun L hL f hf ↦ ?_⟩
  obtain ⟨F, hF_bi, hF_eq⟩ := exists_lattice_bilipschitz_extension_explicit hL hf
  refine ⟨F, ?_, hF_eq⟩
  simpa [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    using hF_bi

/-- **Planar separated-net bi-Lipschitz extension corollary** (after `\label{thm:mainres}`).
There exists a polynomial `p : Polynomial ℝ` witnessing Theorem 1.1 on `ℤ²` such that for every
`L ≥ 1`, every `r, R > 0`, every `(r, R)`-separated net `X ⊆ ℝ²`, and every symmetrically
`L`-bi-Lipschitz mapping `f : ℝ² → ℝ²` on `X`, there exists a globally symmetrically
`(K * p.eval (50 * R ^ 2 * K ^ 3 * L))`-bi-Lipschitz mapping `F : ℝ² → ℝ²` agreeing with `f` on
`X`, where `K = 16 * max (6 / r) 1`. -/
theorem exists_separatedNet_bilipschitz_extension :
    ∃ p : Polynomial ℝ,
      (∀ (L : ℝ), 1 ≤ L →
        ∀ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
          SymmBiLipschitzOnWith L f intLattice2 →
            ∃ F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
              SymmBiLipschitzWith (p.eval L) F ∧ EqOn F f intLattice2) ∧
      (∀ (L r R : ℝ), 1 ≤ L → 0 < r → 0 < R →
        ∀ (X : Set (EuclideanSpace ℝ (Fin 2))), IsSeparatedNet r R X →
          ∀ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
            SymmBiLipschitzOnWith L f X →
              ∃ F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
                SymmBiLipschitzWith
                  (16 * max (6 / r) 1 *
                    p.eval (50 * R ^ 2 * (16 * max (6 / r) 1) ^ 3 * L)) F ∧
                EqOn F f X) := by
  obtain ⟨p, hp⟩ := exists_lattice_bilipschitz_extension_poly
  refine ⟨p, hp, fun L r R hL hr hR X hX f hf ↦ ?_⟩
  exact exists_separatedNet_extension_of_lattice_extension
    (C := fun M ↦ p.eval M) (fun M hM g hg ↦ hp M hM g hg) hr hR hL hX hf

/-- **Explicit planar separated-net bi-Lipschitz extension**.
Specializes `exists_separatedNet_bilipschitz_extension` to the explicit polynomial
`p(M) = 10 ^ 20000 * M ^ 6000` from `\label{thm:mainres2}`. -/
theorem exists_separatedNet_bilipschitz_extension_explicit {L r R : ℝ}
    (hL : 1 ≤ L) (hr : 0 < r) (hR : 0 < R)
    {X : Set (EuclideanSpace ℝ (Fin 2))} (hX : IsSeparatedNet r R X)
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : SymmBiLipschitzOnWith L f X) :
    ∃ F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      SymmBiLipschitzWith
        (16 * max (6 / r) 1 *
          (10 ^ 20000 * (50 * R ^ 2 * (16 * max (6 / r) 1) ^ 3 * L) ^ 6000)) F ∧
      EqOn F f X :=
  exists_separatedNet_extension_of_lattice_extension
    (C := fun M ↦ 10 ^ 20000 * M ^ 6000)
    (fun _ hM _ hg ↦ exists_lattice_bilipschitz_extension_explicit hM hg) hr hR hL hX hf

/-! ### Non-Vacuity Witness on an Intended-Domain Object -/

/-- Non-vacuity witness: the nontrivial anisotropic stretch `Metric.planarAnisotropicStretch` on the
`(1, √2 / 2)`-separated net `EuclideanSpace.intLattice2` jointly satisfies every hypothesis of both
`exists_lattice_bilipschitz_extension_explicit` and
`exists_separatedNet_bilipschitz_extension_explicit`. -/
theorem exists_extension_witness_anisotropicStretch :
    (∃ F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      SymmBiLipschitzWith (10 ^ 20000 * (2 : ℝ) ^ 6000) F ∧
      EqOn F Metric.planarAnisotropicStretch intLattice2) ∧
    (∃ F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      SymmBiLipschitzWith
        (16 * max (6 / (1 : ℝ)) 1 *
          (10 ^ 20000 *
            (50 * (Real.sqrt 2 / 2) ^ 2 * (16 * max (6 / (1 : ℝ)) 1) ^ 3 * 2) ^ 6000)) F ∧
      EqOn F Metric.planarAnisotropicStretch intLattice2) := by
  have hf : SymmBiLipschitzOnWith 2 Metric.planarAnisotropicStretch intLattice2 :=
    Metric.symmBiLipschitzWith_anisotropicStretch.symmBiLipschitzOnWith intLattice2
  exact ⟨exists_lattice_bilipschitz_extension_explicit (by norm_num) hf,
    exists_separatedNet_bilipschitz_extension_explicit (by norm_num) zero_lt_one
      (div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num))
      EuclideanSpace.isSeparatedNet_intLattice2 hf⟩

end Papers.arxiv_2410_22294
