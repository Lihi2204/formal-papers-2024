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

import PaperLib.Analysis.PlanarBiLipschitz.Switching

/-!
# Strip-Partition Equivalence for Planar Bi-Lipschitz Extension (`arXiv:2410.22294`)

This module formalizes the horizontal strip grid geometry and the equivalence between global
planar bi-Lipschitz extension from `ℤ²` and strip-partition compatible extension along horizontal
grid lines `ℝ × (T ℤ + 1/2)`, together with its quantitative polynomial distortion bound, from
Dymond and Kaluža (`arXiv:2410.22294`, `2d_p.tex`).

Everything in this module is proved under standard Lean axioms via a 4-step simultaneous-switching
routing construction inside each open horizontal strip `ℝ × (T(i - 1) + 1/2, T i + 1/2)`. Because
both sides of the equivalence already force `f` to be bi-Lipschitz on `ℤ²` and the strip-partition
hypotheses automatically imply `1 ≤ M₁` and `1 ≤ M₂`,
`exists_lattice_extension_of_strip_partition` and `bilipschitz_extension_equiv_strip_partition`
omit redundant `1 ≤ L` and `L`-bi-Lipschitz hypotheses on `f`.

## Main declarations

- `Papers.arxiv_2410_22294.horizGridLines`, `Papers.arxiv_2410_22294.horizGridLines_def`,
  `Papers.arxiv_2410_22294.mem_horizGridLines_iff`: horizontal grid lines `ℝ × (T ℤ + 1/2)`.
- `Papers.arxiv_2410_22294.horizClosedStrip`, `Papers.arxiv_2410_22294.horizClosedStrip_def`,
  `Papers.arxiv_2410_22294.mem_horizClosedStrip_iff`: closed horizontal strips
  `ℝ × [T(i - 1) + 1/2, T i + 1/2]`.
- `Papers.arxiv_2410_22294.disjoint_intLattice2_horizGridLines`: disjointness of `ℤ²` from
  `horizGridLines T`.
- `Papers.arxiv_2410_22294.exists_lattice_extension_of_strip_partition`: quantitative global
  `(10 ^ 84 * M₁ ^ 52 * M₂ ^ 54 * T ^ 30)`-bi-Lipschitz extension of `f` from `ℤ²` to `ℝ²` from a
  strip-partition compatible pair `(f, G)`.
- `Papers.arxiv_2410_22294.bilipschitz_extension_equiv_strip_partition`: equivalence between
  existence of a global bi-Lipschitz extension `F : ℝ² → ℝ²` of `f` on `ℤ²` and existence of a
  strip-partition compatible bi-Lipschitz map `G : ℝ² → ℝ²`.

## Source correspondence

- `2d_p.tex` (`arXiv:2410.22294`):
  Theorem 1.3 (`2d_p.tex:272-293`),
  Theorem 1.3(ii) (`2d_p.tex:276-287`).

## Formalization Notes

None.
-/

public section

open EuclideanSpace Function Metric Set

namespace Papers.arxiv_2410_22294

/-! ### Horizontal Grid Lines and Closed Strips -/

/-- Horizontal grid lines `ℝ × (T ℤ + 1/2)` in `ℝ²`. -/
def horizGridLines (T : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∃ k : ℤ, x 1 = (T : ℝ) * (k : ℝ) + 1 / 2}

theorem horizGridLines_def (T : ℕ) :
    horizGridLines T = {x | ∃ k : ℤ, x 1 = (T : ℝ) * (k : ℝ) + 1 / 2} := by
  rfl

@[simp, grind =]
theorem mem_horizGridLines_iff {T : ℕ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ horizGridLines T ↔ ∃ k : ℤ, x 1 = (T : ℝ) * (k : ℝ) + 1 / 2 := by
  rfl

/-- Closed horizontal strip `ℝ × [T (i - 1) + 1/2, T i + 1/2]` in `ℝ²`. -/
def horizClosedStrip (T : ℕ) (i : ℤ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (T : ℝ) * ((i : ℝ) - 1) + 1 / 2 ≤ x 1 ∧ x 1 ≤ (T : ℝ) * (i : ℝ) + 1 / 2}

theorem horizClosedStrip_def (T : ℕ) (i : ℤ) :
    horizClosedStrip T i =
      {x | (T : ℝ) * ((i : ℝ) - 1) + 1 / 2 ≤ x 1 ∧ x 1 ≤ (T : ℝ) * (i : ℝ) + 1 / 2} := by
  rfl

@[simp, grind =]
theorem mem_horizClosedStrip_iff {T : ℕ} {i : ℤ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ horizClosedStrip T i ↔
      (T : ℝ) * ((i : ℝ) - 1) + 1 / 2 ≤ x 1 ∧ x 1 ≤ (T : ℝ) * (i : ℝ) + 1 / 2 := by
  rfl

private lemma norm_sq_eq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
  simp [Real.norm_eq_abs, sq_abs]

private lemma abs_coord_le_norm (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |x i| ≤ ‖x‖ := by
  have hsq : |x i| ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [sq_abs, norm_sq_eq]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  exact le_of_sq_le_sq hsq (norm_nonneg x)

private lemma norm_le_add_abs_coords (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ≤ |x 0| + |x 1| := by
  have hsq : ‖x‖ ^ 2 ≤ (|x 0| + |x 1|) ^ 2 := by
    rw [norm_sq_eq]
    nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), sq_abs (x 0), sq_abs (x 1)]
  exact le_of_sq_le_sq hsq (by positivity)

private lemma one_le_abs_sub_int_cast {a b : ℤ} (h : a ≠ b) :
    (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
  have habs : (1 : ℤ) ≤ |a - b| := Int.one_le_abs (sub_ne_zero.mpr h)
  have hcast : ((|a - b| : ℤ) : ℝ) = |(a : ℝ) - (b : ℝ)| := by push_cast; rfl
  exact hcast ▸ (by exact_mod_cast habs)

private lemma half_le_norm_sub_of_intLattice2_horizGridLines {T : ℕ}
    {z p : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ intLattice2) (hp : p ∈ horizGridLines T) :
    1 / 2 ≤ ‖z - p‖ := by
  obtain ⟨_, n, -, hz1⟩ := mem_intLattice2_iff.mp hz
  obtain ⟨k, hp1⟩ := mem_horizGridLines_iff.mp hp
  set m : ℤ := n - (T : ℤ) * k
  have habs : (1 : ℝ) ≤ |((2 * m : ℤ) : ℝ) - ((1 : ℤ) : ℝ)| :=
    one_le_abs_sub_int_cast (by omega)
  have heq : ((2 * m : ℤ) : ℝ) - ((1 : ℤ) : ℝ) = 2 * ((z - p) 1) := by
    dsimp only [m]
    simp only [PiLp.sub_apply, hz1, hp1, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
      Int.cast_natCast, Int.cast_one]
    ring
  rw [heq, abs_mul, abs_of_pos two_pos] at habs
  linarith [abs_coord_le_norm (z - p) 1]

/-- The integer lattice `ℤ²` is disjoint from the horizontal grid lines `ℝ × (T ℤ + 1/2)`. -/
theorem disjoint_intLattice2_horizGridLines (T : ℕ) :
    Disjoint intLattice2 (horizGridLines T) := by
  rw [disjoint_left]
  intro x hx₁ hx₂
  have h := half_le_norm_sub_of_intLattice2_horizGridLines hx₁ hx₂
  simp at h
  linarith

/-! ### 4-Step Simultaneous-Switching Routing -/

private def latPt (w : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(w.1 : ℝ), (w.2 : ℝ)]

private def stripIdx (T : ℕ) (k : ℤ) : ℤ :=
  (k - 1) / (T : ℤ) + 1

private def stripRem (T : ℕ) (k : ℤ) : ℤ :=
  (k - 1) % (T : ℤ) + 1

private noncomputable def stripBase (T : ℕ) (i : ℤ) : ℝ :=
  (T : ℝ) * ((i : ℝ) - 1) + 1 / 2

private lemma stripIdx_stripRem_spec {T : ℕ} (hT : 0 < T) (k : ℤ) :
    1 ≤ stripRem T k ∧ stripRem T k ≤ (T : ℤ) ∧
      k = (T : ℤ) * (stripIdx T k - 1) + stripRem T k ∧
      (k : ℝ) = stripBase T (stripIdx T k) + ((stripRem T k : ℝ) - 1 / 2) := by
  have hTz : (0 : ℤ) < (T : ℤ) := by exact_mod_cast hT
  have hmod0 : 0 ≤ (k - 1) % (T : ℤ) := Int.emod_nonneg (k - 1) hTz.ne'
  have hmodT : (k - 1) % (T : ℤ) < (T : ℤ) := Int.emod_lt_of_pos (k - 1) hTz
  have hdiv := Int.mul_ediv_add_emod (k - 1) (T : ℤ)
  have hk_eq : k = (T : ℤ) * (stripIdx T k - 1) + stripRem T k := by
    dsimp only [stripIdx, stripRem]; linarith
  refine ⟨by dsimp only [stripRem]; omega, by dsimp only [stripRem]; omega, hk_eq, ?_⟩
  have hcast : (k : ℝ) = (T : ℝ) * ((stripIdx T k : ℝ) - 1) + (stripRem T k : ℝ) := by
    conv_lhs => rw [hk_eq]
    push_cast; ring
  rw [hcast, stripBase]; ring

private lemma stripRem_real_bounds {T : ℕ} (hT : 0 < T) (k : ℤ) :
    (1 : ℝ) ≤ (stripRem T k : ℝ) ∧ (stripRem T k : ℝ) ≤ (T : ℝ) ∧
      0 ≤ (stripRem T k : ℝ) / (2 * (T : ℝ)) ∧ (stripRem T k : ℝ) / (2 * (T : ℝ)) ≤ 1 / 2 := by
  obtain ⟨hj1, hjT, -, -⟩ := stripIdx_stripRem_spec hT k
  have hj1R : (1 : ℝ) ≤ (stripRem T k : ℝ) := by exact_mod_cast hj1
  have hjTR : (stripRem T k : ℝ) ≤ (T : ℝ) := by exact_mod_cast hjT
  have hTR_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  exact ⟨hj1R, hjTR, div_nonneg (by linarith) (by positivity),
    (div_le_div_iff₀ (by positivity) two_pos).mpr (by linarith)⟩

private lemma latPt_mem_horizClosedStrip {T : ℕ} (hT : 0 < T) (w : ℤ × ℤ) :
    latPt w ∈ horizClosedStrip T (stripIdx T w.2) := by
  obtain ⟨hj1, hjT, -, -⟩ := stripRem_real_bounds hT w.2
  have hk_real := (stripIdx_stripRem_spec hT w.2).2.2.2
  rw [mem_horizClosedStrip_iff]
  change _ ≤ (w.2 : ℝ) ∧ (w.2 : ℝ) ≤ _
  rw [hk_real, stripBase]
  exact ⟨by linarith, by linarith⟩

private lemma disjoint_segmentThickening_of_sep {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {x₁ y₁ x₂ y₂ : E} {r₁ r₂ : ℝ}
    (hsep : ∀ q₁ ∈ segment ℝ x₁ y₁, ∀ q₂ ∈ segment ℝ x₂ y₂, r₁ + r₂ ≤ ‖q₁ - q₂‖) :
    Disjoint (segmentThickening x₁ y₁ r₁) (segmentThickening x₂ y₂ r₂) := by
  rw [disjoint_left]
  rintro z ⟨q₁, hq₁, hzq₁⟩ ⟨q₂, hq₂, hzq₂⟩
  rw [dist_eq_norm] at hzq₁ hzq₂
  have htri : ‖q₁ - q₂‖ ≤ ‖z - q₁‖ + ‖z - q₂‖ := by
    have h := norm_sub_le_norm_sub_add_norm_sub q₁ z q₂
    rw [norm_sub_rev q₁ z] at h; exact h
  linarith [hsep q₁ hq₁ q₂ hq₂]

private lemma segmentThickening_coord1_mem_Ioo {T : ℕ} {i : ℤ}
    {x y : EuclideanSpace ℝ (Fin 2)} {r μ : ℝ} (hμ : r ≤ μ)
    (hx : stripBase T i + μ ≤ x 1 ∧ x 1 ≤ stripBase T i + (T : ℝ) - μ)
    (hy : stripBase T i + μ ≤ y 1 ∧ y 1 ≤ stripBase T i + (T : ℝ) - μ)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ segmentThickening x y r) :
    z 1 ∈ Ioo (stripBase T i) (stripBase T i + (T : ℝ)) := by
  obtain ⟨q, hq, hzq⟩ := hz
  rw [segment_eq_image] at hq
  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hq
  have hq1 : ((1 - s) • x + s • y) 1 = (1 - s) * x 1 + s * y 1 := by simp
  have hq_lo : stripBase T i + μ ≤ ((1 - s) • x + s • y) 1 := by rw [hq1]; nlinarith
  have hq_hi : ((1 - s) • x + s • y) 1 ≤ stripBase T i + (T : ℝ) - μ := by rw [hq1]; nlinarith
  have hzq1 : |z 1 - ((1 - s) • x + s • y) 1| < r :=
    (abs_coord_le_norm (z - ((1 - s) • x + s • y)) 1).trans_lt (by rwa [← dist_eq_norm])
  rw [abs_lt] at hzq1
  exact ⟨by linarith, by linarith⟩

private lemma disjoint_of_strip_ne {T : ℕ} (hT : 0 < T) {i i' : ℤ} (hii' : i ≠ i')
    {U U' : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : ∀ z ∈ U, z 1 ∈ Ioo (stripBase T i) (stripBase T i + (T : ℝ)))
    (hU' : ∀ z ∈ U', z 1 ∈ Ioo (stripBase T i') (stripBase T i' + (T : ℝ))) :
    Disjoint U U' := by
  rw [disjoint_left]
  intro z hz hz'
  have hi := hU z hz
  have hi' := hU' z hz'
  have hTR : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  rcases lt_or_gt_of_ne hii' with hlt | hgt
  · have hle : (i : ℝ) ≤ (i' : ℝ) - 1 := by exact_mod_cast (by omega : i ≤ i' - 1)
    have hb : stripBase T i + (T : ℝ) ≤ stripBase T i' := by dsimp only [stripBase]; nlinarith
    linarith [hi.2, hi'.1]
  · have hle : (i' : ℝ) ≤ (i : ℝ) - 1 := by exact_mod_cast (by omega : i' ≤ i - 1)
    have hb : stripBase T i' + (T : ℝ) ≤ stripBase T i := by dsimp only [stripBase]; nlinarith
    linarith [hi'.2, hi.1]

private lemma min_radius_ratio_bound {d r_sep M : ℝ} (hd : 0 < d)
    (h16 : 16 ≤ M) (hsep : 4 * d ^ 2 / r_sep ^ 2 ≤ M) :
    4 * d ^ 2 / (min r_sep (d / 2)) ^ 2 ≤ M := by
  rcases le_total r_sep (d / 2) with hle | hge
  · rwa [min_eq_left hle]
  · rw [min_eq_right hge]
    have heq : 4 * d ^ 2 / (d / 2) ^ 2 = 16 := by field_simp [hd.ne']; ring
    linarith

private lemma exists_strip_guarded_switch {T : ℕ} (hT : 0 < T)
    {x y : ℤ × ℤ → EuclideanSpace ℝ (Fin 2)} {r_sep μ D_max M : ℝ}
    (hr_sep : 0 < r_sep) (hr_μ : r_sep ≤ μ)
    (h16 : 16 ≤ M) (hM_sep : 4 * D_max ^ 2 / r_sep ^ 2 ≤ M)
    (hlen : ∀ w, ‖y w - x w‖ ≤ D_max)
    (hx_in : ∀ w, stripBase T (stripIdx T w.2) + μ ≤ (x w) 1 ∧
      (x w) 1 ≤ stripBase T (stripIdx T w.2) + (T : ℝ) - μ)
    (hy_in : ∀ w, stripBase T (stripIdx T w.2) + μ ≤ (y w) 1 ∧
      (y w) 1 ≤ stripBase T (stripIdx T w.2) + (T : ℝ) - μ)
    (hsep : ∀ {w w'}, w ≠ w' → stripIdx T w.2 = stripIdx T w'.2 →
      ∀ q ∈ segment ℝ (x w) (y w), ∀ q' ∈ segment ℝ (x w') (y w'),
        2 * r_sep ≤ ‖q - q'‖) :
    ∃ Γ : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2),
      SymmBiLipschitzWith M Γ ∧ ∀ w, Γ (x w) = y w := by
  let r : ℤ × ℤ → ℝ := fun w ↦ if y w = x w then r_sep else min r_sep (‖y w - x w‖ / 2)
  have hr_pos : ∀ w, 0 < r w := fun w ↦ by
    by_cases hw : y w = x w <;> simp only [r, hw, ↓reduceIte]
    · exact hr_sep
    · exact lt_min hr_sep (half_pos (norm_sub_pos_iff.mpr hw))
  have hr_le : ∀ w, r w ≤ r_sep := fun w ↦ by
    by_cases hw : y w = x w <;> simp [r, hw]
  have hr_half : ∀ w, y w ≠ x w → r w ≤ ‖y w - x w‖ / 2 := fun w hw ↦ by simp [r, hw]
  have hM_bound : ∀ w, y w ≠ x w → 4 * ‖y w - x w‖ ^ 2 / (r w) ^ 2 ≤ M := fun w hw ↦ by
    simp only [r, hw, ↓reduceIte]
    have hd_pos : 0 < ‖y w - x w‖ := norm_sub_pos_iff.mpr hw
    have hd_sq : 4 * ‖y w - x w‖ ^ 2 / r_sep ^ 2 ≤ M :=
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd_pos.le (hlen w) 2) (by positivity))
        (by positivity)).trans hM_sep
    exact min_radius_ratio_bound hd_pos h16 hd_sq
  have hdisj : Pairwise (Disjoint on fun w ↦ segmentThickening (x w) (y w) (r w)) := by
    intro w w' hww'
    by_cases hstrip : stripIdx T w.2 = stripIdx T w'.2
    · refine disjoint_segmentThickening_of_sep fun q hq q' hq' ↦ ?_
      linarith [hr_le w, hr_le w', hsep hww' hstrip q hq q' hq']
    · exact disjoint_of_strip_ne hT hstrip
        (fun z hz ↦
          segmentThickening_coord1_mem_Ioo ((hr_le w).trans hr_μ) (hx_in w) (hy_in w) hz)
        (fun z hz ↦
          segmentThickening_coord1_mem_Ioo ((hr_le w').trans hr_μ) (hx_in w') (hy_in w') hz)
  obtain ⟨Γ, hΓ_bi, -, hΓ_swap, -, -, -⟩ :=
    exists_simultaneousSwitch_family hr_pos hdisj hr_half (by linarith) hM_bound
  exact ⟨Γ, hΓ_bi, fun w ↦ (hΓ_swap w).1⟩

private def slotIdx (Q T : ℕ) (w : ℤ × ℤ) : ℕ :=
  (w.1 % (Q : ℤ)).toNat * T + (stripRem T w.2 - 1).toNat

private lemma slotIdx_lt {Q T : ℕ} (hQ : 0 < Q) (hT : 0 < T) (w : ℤ × ℤ) :
    slotIdx Q T w < Q * T := by
  obtain ⟨hj1, hjT, -, -⟩ := stripIdx_stripRem_spec hT w.2
  have hQz : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ
  have hm0 : 0 ≤ w.1 % (Q : ℤ) := Int.emod_nonneg w.1 hQz.ne'
  have hmQ : w.1 % (Q : ℤ) < (Q : ℤ) := Int.emod_lt_of_pos w.1 hQz
  have ha : (w.1 % (Q : ℤ)).toNat + 1 ≤ Q := by omega
  have hb : (stripRem T w.2 - 1).toNat < T := by omega
  calc slotIdx Q T w
      = (w.1 % (Q : ℤ)).toNat * T + (stripRem T w.2 - 1).toNat := rfl
    _ < (w.1 % (Q : ℤ)).toNat * T + T := Nat.add_lt_add_left hb _
    _ = ((w.1 % (Q : ℤ)).toNat + 1) * T := by ring
    _ ≤ Q * T := Nat.mul_le_mul_right T ha

private lemma slotIdx_eq_imp_dist {Q T : ℕ} (hQ : 0 < Q) (hT : 0 < T) {w w' : ℤ × ℤ}
    (hw : w ≠ w') (hstrip : stripIdx T w.2 = stripIdx T w'.2)
    (hslot : slotIdx Q T w = slotIdx Q T w') :
    (Q : ℝ) ≤ |(w.1 : ℝ) - (w'.1 : ℝ)| := by
  obtain ⟨hj1, hjT, hk, -⟩ := stripIdx_stripRem_spec hT w.2
  obtain ⟨hj1', hjT', hk', -⟩ := stripIdx_stripRem_spec hT w'.2
  have hQz : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ
  have hm0 : 0 ≤ w.1 % (Q : ℤ) := Int.emod_nonneg w.1 hQz.ne'
  have hm0' : 0 ≤ w'.1 % (Q : ℤ) := Int.emod_nonneg w'.1 hQz.ne'
  have hb : (stripRem T w.2 - 1).toNat < T := by omega
  have hb' : (stripRem T w'.2 - 1).toNat < T := by omega
  dsimp only [slotIdx] at hslot
  have hrem_nat : (stripRem T w.2 - 1).toNat = (stripRem T w'.2 - 1).toNat := by
    have hmod := congrArg (· % T) hslot
    rwa [mul_comm _ T, mul_comm _ T, Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hb,
      Nat.mod_eq_of_lt hb'] at hmod
  have hmod_nat : (w.1 % (Q : ℤ)).toNat = (w'.1 % (Q : ℤ)).toNat :=
    Nat.eq_of_mul_eq_mul_right hT (by omega)
  have hj_eq : stripRem T w.2 = stripRem T w'.2 := by omega
  have hk_eq : w.2 = w'.2 := by rw [hk, hk', hstrip, hj_eq]
  have hn_ne : w.1 ≠ w'.1 := fun hn ↦ hw (Prod.ext hn hk_eq)
  have hmod_eq : w.1 % (Q : ℤ) = w'.1 % (Q : ℤ) := by omega
  have hdvd : w.1 - w'.1 = (Q : ℤ) * (w.1 / (Q : ℤ) - w'.1 / (Q : ℤ)) := by
    have h1 := Int.mul_ediv_add_emod w.1 (Q : ℤ)
    have h2 := Int.mul_ediv_add_emod w'.1 (Q : ℤ)
    linarith
  have hq_ne : w.1 / (Q : ℤ) - w'.1 / (Q : ℤ) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hdvd; omega
  have habs_int : (Q : ℤ) ≤ |w.1 - w'.1| := by
    rw [hdvd, abs_mul, abs_of_pos hQz]
    exact le_mul_of_one_le_right hQz.le (Int.one_le_abs hq_ne)
  have hcast : ((|w.1 - w'.1| : ℤ) : ℝ) = |(w.1 : ℝ) - (w'.1 : ℝ)| := by push_cast; rfl
  exact hcast ▸ (by exact_mod_cast habs_int)

private lemma step1_same_col_sep {T : ℕ} (hT : 0 < T) {δ₀ : ℝ} (hδ₀_le : δ₀ ≤ 1 / 2)
    {n j j' : ℤ} {b y y' : ℝ} (hj'1 : 1 ≤ j') (hjlt : j' < j)
    (hy_lo : b ≤ y) (hy'_hi : y' ≤ b + 1 / 8)
    {q q' : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ segment ℝ (!₂[(n : ℝ), b + ((j : ℝ) - 1 / 2)] : EuclideanSpace ℝ (Fin 2))
      !₂[(n : ℝ) + (j : ℝ) / (2 * (T : ℝ)), y])
    (hq' : q' ∈ segment ℝ (!₂[(n : ℝ), b + ((j' : ℝ) - 1 / 2)] : EuclideanSpace ℝ (Fin 2))
      !₂[(n : ℝ) + (j' : ℝ) / (2 * (T : ℝ)), y']) :
    2 * (δ₀ / (32 * (T : ℝ) ^ 2)) ≤ ‖q - q'‖ := by
  have hTR : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hTR_pos : (0 : ℝ) < (T : ℝ) := zero_lt_one.trans_le hTR
  rw [segment_eq_image] at hq hq'
  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hq
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hq'
  have hj'1R : (1 : ℝ) ≤ (j' : ℝ) := by exact_mod_cast hj'1
  have hjdiffR : (1 : ℝ) ≤ (j : ℝ) - (j' : ℝ) := by
    have h1 : (j' : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (by omega : j' + 1 ≤ j)
    linarith
  have hj2R : (2 : ℝ) ≤ (j : ℝ) := by linarith
  have h2r_16 : 2 * (δ₀ / (32 * (T : ℝ) ^ 2)) ≤ 1 / (16 * (T : ℝ) ^ 2) := by
    rw [show 2 * (δ₀ / (32 * (T : ℝ) ^ 2)) = δ₀ / (16 * (T : ℝ) ^ 2) by ring]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  by_cases hdx : 1 / (8 * (T : ℝ)) ≤ |s * (j : ℝ) - t * (j' : ℝ)|
  · have hq0 : (((1 - s) • (!₂[(n : ℝ), b + ((j : ℝ) - 1 / 2)] : EuclideanSpace ℝ (Fin 2)) +
          s • !₂[(n : ℝ) + (j : ℝ) / (2 * (T : ℝ)), y]) -
        ((1 - t) • !₂[(n : ℝ), b + ((j' : ℝ) - 1 / 2)] +
          t • !₂[(n : ℝ) + (j' : ℝ) / (2 * (T : ℝ)), y'])) 0 =
        (s * (j : ℝ) - t * (j' : ℝ)) / (2 * (T : ℝ)) := by
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero]; ring
    have hx_ge : 1 / (16 * (T : ℝ) ^ 2) ≤ |(s * (j : ℝ) - t * (j' : ℝ)) / (2 * (T : ℝ))| := by
      rw [abs_div, abs_of_pos (mul_pos two_pos hTR_pos)]
      calc 1 / (16 * (T : ℝ) ^ 2) = (1 / (8 * (T : ℝ))) / (2 * (T : ℝ)) := by
            field_simp [hTR_pos.ne']; ring
        _ ≤ |s * (j : ℝ) - t * (j' : ℝ)| / (2 * (T : ℝ)) :=
            div_le_div_of_nonneg_right hdx (by positivity)
    exact (h2r_16.trans hx_ge).trans (hq0 ▸ abs_coord_le_norm _ 0)
  · push Not at hdx
    rw [abs_lt] at hdx
    have h1_8T : 1 / (8 * (T : ℝ)) ≤ 1 / 8 :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    set ε : ℝ := s * (j : ℝ) - t * (j' : ℝ)
    have hq1 : (((1 - s) • (!₂[(n : ℝ), b + ((j : ℝ) - 1 / 2)] : EuclideanSpace ℝ (Fin 2)) +
          s • !₂[(n : ℝ) + (j : ℝ) / (2 * (T : ℝ)), y]) -
        ((1 - t) • !₂[(n : ℝ), b + ((j' : ℝ) - 1 / 2)] +
          t • !₂[(n : ℝ) + (j' : ℝ) / (2 * (T : ℝ)), y'])) 1 =
        ((1 - s) * ((j : ℝ) - 1 / 2) - (1 - t) * ((j' : ℝ) - 1 / 2)) +
          (s * (y - b) - t * (y' - b)) := by
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
    have hid : (1 - s) * ((j : ℝ) - 1 / 2) - (1 - t) * ((j' : ℝ) - 1 / 2) =
        ((j : ℝ) - (j' : ℝ)) * ((j : ℝ) - t / 2) / (j : ℝ) -
          ε * (((j : ℝ) - 1 / 2) / (j : ℝ)) := by
      have hj_ne : (j : ℝ) ≠ 0 := by linarith
      dsimp only [ε]; field_simp [hj_ne]; ring
    have hmain : 3 / 4 ≤ ((j : ℝ) - (j' : ℝ)) * ((j : ℝ) - t / 2) / (j : ℝ) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    have herr : ε * (((j : ℝ) - 1 / 2) / (j : ℝ)) ≤ 1 / 8 := by
      have hfrac_le : ((j : ℝ) - 1 / 2) / (j : ℝ) ≤ 1 :=
        (div_le_one (by linarith)).mpr (by linarith)
      have hfrac_nn : 0 ≤ ((j : ℝ) - 1 / 2) / (j : ℝ) := div_nonneg (by linarith) (by linarith)
      have hε_hi : ε ≤ 1 / 8 := hdx.2.le.trans h1_8T
      nlinarith
    have hrem : -(1 / 8) ≤ s * (y - b) - t * (y' - b) := by nlinarith
    have hdiff_ge : 1 / 2 ≤ ((1 - s) * ((j : ℝ) - 1 / 2) - (1 - t) * ((j' : ℝ) - 1 / 2)) +
        (s * (y - b) - t * (y' - b)) := by rw [hid]; linarith
    have h2r_half : 2 * (δ₀ / (32 * (T : ℝ) ^ 2)) ≤ 1 / 2 :=
      h2r_16.trans (div_le_div_of_nonneg_left zero_le_one two_pos (by nlinarith))
    have habs_ge : 1 / 2 ≤ |(((1 - s) •
          (!₂[(n : ℝ), b + ((j : ℝ) - 1 / 2)] : EuclideanSpace ℝ (Fin 2)) +
          s • !₂[(n : ℝ) + (j : ℝ) / (2 * (T : ℝ)), y]) -
        ((1 - t) • !₂[(n : ℝ), b + ((j' : ℝ) - 1 / 2)] +
          t • !₂[(n : ℝ) + (j' : ℝ) / (2 * (T : ℝ)), y'])) 1| := by
      rw [hq1, abs_of_nonneg (by linarith)]; exact hdiff_ge
    exact (h2r_half.trans habs_ge).trans (abs_coord_le_norm _ 1)

private lemma exists_step1_switch {T : ℕ} (hT : 0 < T) {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀)
    (hδ₀_le : δ₀ ≤ 1 / 2) {y_lane : ℤ × ℤ → ℝ}
    (hy_lane : ∀ w : ℤ × ℤ,
      stripBase T (stripIdx T w.2) + δ₀ / (8 * (T : ℝ)) ≤ y_lane w ∧
        y_lane w ≤ stripBase T (stripIdx T w.2) + δ₀ / (4 * (T : ℝ))) :
    let p₁ : ℤ × ℤ → EuclideanSpace ℝ (Fin 2) :=
      fun w ↦ !₂[(w.1 : ℝ) + (stripRem T w.2 : ℝ) / (2 * (T : ℝ)), y_lane w]
    ∃ Γ₁ : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2),
      SymmBiLipschitzWith (10 ^ 5 * (1 / (2 * δ₀)) ^ 2 * (T : ℝ) ^ 6) Γ₁ ∧
      ∀ w : ℤ × ℤ, Γ₁ (latPt w) = p₁ w := by
  intro p₁
  have hTR : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hTR_pos : (0 : ℝ) < (T : ℝ) := zero_lt_one.trans_le hTR
  let r_sep : ℝ := δ₀ / (32 * (T : ℝ) ^ 2)
  let μ : ℝ := δ₀ / (8 * (T : ℝ))
  let M₁_sw : ℝ := 10 ^ 5 * (1 / (2 * δ₀)) ^ 2 * (T : ℝ) ^ 6
  have h8_pos : 0 < δ₀ / (8 * (T : ℝ)) := by positivity
  have h4_le_8 : δ₀ / (4 * (T : ℝ)) ≤ 1 / 8 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hμ_le_16 : μ ≤ 1 / 16 := by
    dsimp only [μ]; rw [div_le_iff₀ (by positivity)]; linarith
  have h16 : 16 ≤ M₁_sw := by
    have h1 : 1 ≤ 1 / (2 * δ₀) := (one_le_div (by positivity)).mpr (by linarith)
    have h2 : 1 ≤ (1 / (2 * δ₀)) ^ 2 * (T : ℝ) ^ 6 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) (one_le_pow₀ hTR)
    dsimp only [M₁_sw]; linarith
  have hM_sep : 4 * (2 * (T : ℝ)) ^ 2 / r_sep ^ 2 ≤ M₁_sw := by
    have heq : 4 * (2 * (T : ℝ)) ^ 2 / r_sep ^ 2 =
        65536 * (1 / (2 * δ₀)) ^ 2 * (T : ℝ) ^ 6 := by
      dsimp only [r_sep]; field_simp [hδ₀_pos.ne', hTR_pos.ne']; ring
    rw [heq]; dsimp only [M₁_sw]
    have : 0 ≤ (1 / (2 * δ₀)) ^ 2 * (T : ℝ) ^ 6 := by positivity
    linarith
  have hlen : ∀ w, ‖p₁ w - latPt w‖ ≤ 2 * (T : ℝ) := fun w ↦ by
    obtain ⟨hj1', hjT', hsh_nn, hsh_le⟩ := stripRem_real_bounds hT w.2
    have hk_real := (stripIdx_stripRem_spec hT w.2).2.2.2
    have hyl := hy_lane w
    refine (norm_le_add_abs_coords _).trans ?_
    have hc0 : |(p₁ w - latPt w) 0| ≤ 1 / 2 := by
      have h0 : (p₁ w - latPt w) 0 = (stripRem T w.2 : ℝ) / (2 * (T : ℝ)) := by simp [p₁, latPt]
      rw [h0, abs_of_nonneg hsh_nn]; exact hsh_le
    have hc1 : |(p₁ w - latPt w) 1| ≤ (T : ℝ) := by
      have h1 : (p₁ w - latPt w) 1 =
          y_lane w - (stripBase T (stripIdx T w.2) + ((stripRem T w.2 : ℝ) - 1 / 2)) := by
        change y_lane w - (w.2 : ℝ) = _; rw [hk_real]
      rw [h1, abs_le]
      exact ⟨by linarith [hyl.1], by linarith [hyl.2]⟩
    linarith
  have hx_in : ∀ w, stripBase T (stripIdx T w.2) + μ ≤ (latPt w) 1 ∧
      (latPt w) 1 ≤ stripBase T (stripIdx T w.2) + (T : ℝ) - μ := fun w ↦ by
    obtain ⟨hj1', hjT', -, -⟩ := stripRem_real_bounds hT w.2
    change _ ≤ (w.2 : ℝ) ∧ (w.2 : ℝ) ≤ _
    rw [(stripIdx_stripRem_spec hT w.2).2.2.2]; exact ⟨by linarith, by linarith⟩
  have hy_in : ∀ w, stripBase T (stripIdx T w.2) + μ ≤ (p₁ w) 1 ∧
      (p₁ w) 1 ≤ stripBase T (stripIdx T w.2) + (T : ℝ) - μ := fun w ↦ by
    have hyl := hy_lane w
    exact ⟨hyl.1, by change y_lane w ≤ _; linarith [hyl.2]⟩
  refine exists_strip_guarded_switch hT (by positivity)
    (div_le_div_of_nonneg_left hδ₀_pos.le (by positivity) (by nlinarith))
    h16 hM_sep hlen hx_in hy_in ?_
  intro w w' hww' hstrip q hq q' hq'
  obtain ⟨hj1, _, hk, hk_real⟩ := stripIdx_stripRem_spec hT w.2
  obtain ⟨hj1', _, hk', hk'_real⟩ := stripIdx_stripRem_spec hT w'.2
  by_cases hn : w.1 = w'.1
  · have hj_ne : stripRem T w.2 ≠ stripRem T w'.2 := fun hjeq ↦
      hww' (Prod.ext hn (by rw [hk, hk', hstrip, hjeq]))
    have hlat_w : latPt w =
        !₂[(w.1 : ℝ), stripBase T (stripIdx T w.2) + ((stripRem T w.2 : ℝ) - 1 / 2)] := by
      ext c; fin_cases c <;> simp [latPt, hk_real]
    have hlat_w' : latPt w' =
        !₂[(w.1 : ℝ), stripBase T (stripIdx T w.2) + ((stripRem T w'.2 : ℝ) - 1 / 2)] := by
      ext c; fin_cases c <;> simp [latPt, hn, hstrip, hk'_real]
    have hp₁_w' : p₁ w' =
        !₂[(w.1 : ℝ) + (stripRem T w'.2 : ℝ) / (2 * (T : ℝ)), y_lane w'] := by
      ext c; fin_cases c <;> simp [p₁, hn]
    have hyl := hy_lane w
    have hyl' := hy_lane w'
    rw [← hstrip] at hyl'
    rw [hlat_w] at hq
    rw [hlat_w', hp₁_w'] at hq'
    rcases lt_or_gt_of_ne hj_ne with hlt | hgt
    · rw [norm_sub_rev]
      exact step1_same_col_sep hT hδ₀_le hj1 hlt (by linarith [hyl'.1]) (by linarith [hyl.2])
        hq' hq
    · exact step1_same_col_sep hT hδ₀_le hj1' hgt (by linarith [hyl.1]) (by linarith [hyl'.2])
        hq hq'
  · rw [segment_eq_image] at hq hq'
    obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hq
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hq'
    have hseg_x : ∀ z : ℤ × ℤ, ∀ r ∈ Icc (0 : ℝ) 1,
        (z.1 : ℝ) ≤ ((1 - r) • latPt z + r • p₁ z) 0 ∧
          ((1 - r) • latPt z + r • p₁ z) 0 ≤ (z.1 : ℝ) + 1 / 2 := by
      intro z r ⟨hr0, hr1⟩
      obtain ⟨-, -, hsh_nn, hsh_le⟩ := stripRem_real_bounds hT z.2
      have heq : ((1 - r) • latPt z + r • p₁ z) 0 =
          (z.1 : ℝ) + r * ((stripRem T z.2 : ℝ) / (2 * (T : ℝ))) := by
        simp [latPt, p₁]; ring
      rw [heq]; exact ⟨by nlinarith, by nlinarith⟩
    have h1 := hseg_x w s ⟨hs0, hs1⟩
    have h2 := hseg_x w' t ⟨ht0, ht1⟩
    have hgap : 1 / 2 ≤ |(((1 - s) • latPt w + s • p₁ w) -
        ((1 - t) • latPt w' + t • p₁ w')) 0| := by
      simp only [PiLp.sub_apply]
      rcases lt_or_gt_of_ne hn with hlt | hgt
      · have hle : (w.1 : ℝ) + 1 ≤ (w'.1 : ℝ) := by exact_mod_cast (by omega : w.1 + 1 ≤ w'.1)
        rw [abs_of_neg (by linarith)]; linarith
      · have hle : (w'.1 : ℝ) + 1 ≤ (w.1 : ℝ) := by exact_mod_cast (by omega : w'.1 + 1 ≤ w.1)
        rw [abs_of_nonneg (by linarith)]; linarith
    have h2r_half : 2 * r_sep ≤ 1 / 2 := by
      dsimp only [r_sep]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    exact (h2r_half.trans hgap).trans (abs_coord_le_norm _ 0)

private lemma step23_sep_ratio_bound {T Q N : ℕ} (hT : 0 < T) (hQ : 0 < Q) (hN_eq : N = Q * T)
    {M₁ M₂ δ₀ D : ℝ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (hδ₀ : δ₀ = 1 / (2 * M₁ * M₂)) (hD : D = 2 * M₁ * M₂ * (T : ℝ))
    (hQ_hi : (Q : ℝ) ≤ 6 * D + 5) :
    let r_sep : ℝ := δ₀ / (16 * (T : ℝ) * (N : ℝ))
    let M_23 : ℝ := 10 ^ 8 * M₁ ^ 6 * M₂ ^ 6 * (T : ℝ) ^ 8
    16 ≤ M_23 ∧ 4 * (2 * D) ^ 2 / r_sep ^ 2 ≤ M_23 := by
  intro r_sep M_23
  have hTR : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (hN_eq ▸ Nat.mul_pos hQ hT)
  have hD_two : 2 ≤ D := by
    rw [hD]
    have : 1 ≤ M₁ * M₂ * (T : ℝ) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM₁ hM₂) hTR
    linarith
  have hQ_9D : (Q : ℝ) ≤ 9 * D := by linarith
  have hN_hi : (N : ℝ) ≤ 18 * M₁ * M₂ * (T : ℝ) ^ 2 := by
    have hN_cast : (N : ℝ) = (Q : ℝ) * (T : ℝ) := by exact_mod_cast hN_eq
    rw [hN_cast]
    calc (Q : ℝ) * (T : ℝ) ≤ (9 * D) * (T : ℝ) :=
          mul_le_mul_of_nonneg_right hQ_9D (by positivity)
      _ = 18 * M₁ * M₂ * (T : ℝ) ^ 2 := by rw [hD]; ring
  have h16 : 16 ≤ M_23 := by
    have : 1 ≤ M₁ ^ 6 * M₂ ^ 6 * (T : ℝ) ^ 8 :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM₁) (one_le_pow₀ hM₂)) (one_le_pow₀ hTR)
    dsimp only [M_23]; linarith
  refine ⟨h16, ?_⟩
  have hratio : 2 * D / r_sep ≤ 2304 * M₁ ^ 3 * M₂ ^ 3 * (T : ℝ) ^ 4 := by
    have hinv : 1 / r_sep ≤ 576 * M₁ ^ 2 * M₂ ^ 2 * (T : ℝ) ^ 3 := by
      dsimp only [r_sep]
      rw [one_div_div, hδ₀]
      have h1 : 16 * (T : ℝ) * (N : ℝ) / (1 / (2 * M₁ * M₂)) =
          32 * M₁ * M₂ * (T : ℝ) * (N : ℝ) := by field_simp; ring
      rw [h1]
      calc 32 * M₁ * M₂ * (T : ℝ) * (N : ℝ)
          ≤ 32 * M₁ * M₂ * (T : ℝ) * (18 * M₁ * M₂ * (T : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hN_hi (by positivity)
        _ = 576 * M₁ ^ 2 * M₂ ^ 2 * (T : ℝ) ^ 3 := by ring
    calc 2 * D / r_sep = 2 * D * (1 / r_sep) := div_eq_mul_one_div _ _
      _ ≤ 2 * D * (576 * M₁ ^ 2 * M₂ ^ 2 * (T : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = 2304 * M₁ ^ 3 * M₂ ^ 3 * (T : ℝ) ^ 4 := by rw [hD]; ring
  have hδ₀_pos : 0 < δ₀ := by rw [hδ₀]; positivity
  calc 4 * (2 * D) ^ 2 / r_sep ^ 2
      = 4 * (2 * D / r_sep) ^ 2 := by ring
    _ ≤ 4 * (2304 * M₁ ^ 3 * M₂ ^ 3 * (T : ℝ) ^ 4) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio 2) (by positivity)
    _ = 21233664 * M₁ ^ 6 * M₂ ^ 6 * (T : ℝ) ^ 8 := by ring
    _ ≤ M_23 := by
        dsimp only [M_23]
        have : 0 ≤ M₁ ^ 6 * M₂ ^ 6 * (T : ℝ) ^ 8 := by positivity
        linarith

private lemma exists_step2_switch {T Q N : ℕ} (hT : 0 < T) (hQ : 0 < Q) (hN_eq : N = Q * T)
    {δ₀ D M_23 : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ 1 / 2) (hD_two : 2 ≤ D)
    (hQ_lo : 6 * D + 4 ≤ (Q : ℝ)) (h16 : 16 ≤ M_23)
    (hM_sep : 4 * (2 * D) ^ 2 / (δ₀ / (16 * (T : ℝ) * (N : ℝ))) ^ 2 ≤ M_23)
    {y_lane u : ℤ × ℤ → ℝ}
    (hyl_sub : ∀ {w w'}, stripIdx T w.2 = stripIdx T w'.2 →
      y_lane w - y_lane w' =
        ((slotIdx Q T w : ℝ) - (slotIdx Q T w' : ℝ)) / (N : ℝ) * (δ₀ / (8 * (T : ℝ))))
    (hyl_in : ∀ w, stripBase T (stripIdx T w.2) + δ₀ / (8 * (T : ℝ)) ≤ y_lane w ∧
      y_lane w ≤ stripBase T (stripIdx T w.2) + (T : ℝ) - δ₀ / (8 * (T : ℝ)))
    (hu_close_n : ∀ w, |u w - (w.1 : ℝ)| ≤ D + 1) :
    let p₁ : ℤ × ℤ → EuclideanSpace ℝ (Fin 2) :=
      fun w ↦ !₂[(w.1 : ℝ) + (stripRem T w.2 : ℝ) / (2 * (T : ℝ)), y_lane w]
    let p₂ : ℤ × ℤ → EuclideanSpace ℝ (Fin 2) := fun w ↦ !₂[u w, y_lane w]
    ∃ Γ₂ : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2),
      SymmBiLipschitzWith M_23 Γ₂ ∧ ∀ w, Γ₂ (p₁ w) = p₂ w := by
  intro p₁ p₂
  have hTR : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hTR_pos : (0 : ℝ) < (T : ℝ) := zero_lt_one.trans_le hTR
  have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (hN_eq ▸ Nat.mul_pos hQ hT)
  have hNR_pos : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans_le hNR
  let r_sep : ℝ := δ₀ / (16 * (T : ℝ) * (N : ℝ))
  have hlen : ∀ w, ‖p₂ w - p₁ w‖ ≤ 2 * D := fun w ↦ by
    obtain ⟨-, -, hsh_nn, hsh_le⟩ := stripRem_real_bounds hT w.2
    refine (norm_le_add_abs_coords _).trans ?_
    have hc1 : (p₂ w - p₁ w) 1 = 0 := by simp [p₂, p₁]
    have hc0 : |(p₂ w - p₁ w) 0| ≤ D + 3 / 2 := by
      have heq : (p₂ w - p₁ w) 0 = (u w - (w.1 : ℝ)) - (stripRem T w.2 : ℝ) / (2 * (T : ℝ)) := by
        simp [p₂, p₁]; ring
      have hu := abs_le.mp (hu_close_n w)
      rw [heq, abs_le]
      exact ⟨by linarith, by linarith⟩
    rw [hc1, abs_zero, add_zero]; linarith
  refine exists_strip_guarded_switch hT (by positivity)
    (div_le_div_of_nonneg_left hδ₀_pos.le (by positivity) (by nlinarith))
    h16 hM_sep hlen hyl_in hyl_in ?_
  intro w w' hww' hstrip q hq q' hq'
  rw [segment_eq_image] at hq hq'
  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hq
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hq'
  by_cases hsl : slotIdx Q T w = slotIdx Q T w'
  · have hnn' : 6 * D + 4 ≤ |(w.1 : ℝ) - (w'.1 : ℝ)| :=
      hQ_lo.trans (slotIdx_eq_imp_dist hQ hT hww' hstrip hsl)
    have hseg0 : ∀ z : ℤ × ℤ, ∀ r ∈ Icc (0 : ℝ) 1,
        |((1 - r) • p₁ z + r • p₂ z) 0 - (z.1 : ℝ)| ≤ D + 1 := by
      intro z r ⟨hr0, hr1⟩
      obtain ⟨-, -, hsh_nn, hsh_le⟩ := stripRem_real_bounds hT z.2
      have heq : ((1 - r) • p₁ z + r • p₂ z) 0 - (z.1 : ℝ) =
          (1 - r) * ((stripRem T z.2 : ℝ) / (2 * (T : ℝ))) + r * (u z - (z.1 : ℝ)) := by
        simp [p₁, p₂]; ring
      have huz := abs_le.mp (hu_close_n z)
      rw [heq, abs_le]
      exact ⟨by nlinarith, by nlinarith⟩
    have h1 := hseg0 w s ⟨hs0, hs1⟩
    rw [abs_sub_comm] at h1
    have h2 := hseg0 w' t ⟨ht0, ht1⟩
    have htri1 := abs_sub_le (w.1 : ℝ) (((1 - s) • p₁ w + s • p₂ w) 0)
      (((1 - t) • p₁ w' + t • p₂ w') 0)
    have htri2 := abs_sub_le (w.1 : ℝ) (((1 - t) • p₁ w' + t • p₂ w') 0) (w'.1 : ℝ)
    have h2sep : 2 * r_sep ≤ 2 := by
      dsimp only [r_sep]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    have hgap : 2 ≤ |(((1 - s) • p₁ w + s • p₂ w) - ((1 - t) • p₁ w' + t • p₂ w')) 0| := by
      simp only [PiLp.sub_apply]; linarith
    exact (h2sep.trans hgap).trans (abs_coord_le_norm _ 0)
  · have hq1 : (((1 - s) • p₁ w + s • p₂ w) - ((1 - t) • p₁ w' + t • p₂ w')) 1 =
        y_lane w - y_lane w' := by simp [p₁, p₂]; ring
    have hsl1 : (1 : ℝ) ≤ |(slotIdx Q T w : ℝ) - (slotIdx Q T w' : ℝ)| :=
      one_le_abs_sub_int_cast (fun heq ↦ hsl (Int.ofNat.inj heq))
    have hgap : 2 * r_sep ≤ |y_lane w - y_lane w'| := by
      rw [hyl_sub hstrip, abs_mul, abs_div, abs_of_pos hNR_pos,
        abs_of_pos (by positivity : 0 < δ₀ / (8 * (T : ℝ)))]
      calc 2 * r_sep = 1 / (N : ℝ) * (δ₀ / (8 * (T : ℝ))) := by
            dsimp only [r_sep]; field_simp [hNR_pos.ne', hTR_pos.ne']; ring
        _ ≤ |(slotIdx Q T w : ℝ) - (slotIdx Q T w' : ℝ)| / (N : ℝ) *
              (δ₀ / (8 * (T : ℝ))) := by gcongr
    exact hgap.trans (hq1 ▸ abs_coord_le_norm _ 1)

private lemma exists_step4_switch {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀)
    {p₃ h : ℤ × ℤ → EuclideanSpace ℝ (Fin 2)}
    (hp₃_close : ∀ w, ‖h w - p₃ w‖ ≤ δ₀ / 8)
    (hP2 : ∀ {w w'}, w ≠ w' → 2 * δ₀ ≤ ‖h w - h w'‖) :
    ∃ Γ₄ : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2),
      SymmBiLipschitzWith 16 Γ₄ ∧ ∀ w, Γ₄ (p₃ w) = h w := by
  let r₄ : ℤ × ℤ → ℝ := fun w ↦ if h w = p₃ w then δ₀ / 8 else min (δ₀ / 8) (‖h w - p₃ w‖ / 2)
  have hr₄_pos : ∀ w, 0 < r₄ w := fun w ↦ by
    by_cases hw : h w = p₃ w <;> simp only [r₄, hw, ↓reduceIte]
    · positivity
    · exact lt_min (by positivity) (half_pos (norm_sub_pos_iff.mpr hw))
  have hM₄_bound : ∀ w, h w ≠ p₃ w → 4 * ‖h w - p₃ w‖ ^ 2 / (r₄ w) ^ 2 ≤ 16 := fun w hw ↦ by
    have hle : ‖h w - p₃ w‖ / 2 ≤ δ₀ / 8 := by linarith [hp₃_close w]
    simp only [r₄, hw, ↓reduceIte, min_eq_right hle]
    have hne0 : ‖h w - p₃ w‖ ≠ 0 := (norm_sub_pos_iff.mpr hw).ne'
    exact le_of_eq (by field_simp [hne0]; ring)
  have hdisj₄ : Pairwise (Disjoint on fun w ↦ segmentThickening (p₃ w) (h w) (r₄ w)) := by
    intro w w' hww'
    have hsub : ∀ z, segmentThickening (p₃ z) (h z) (r₄ z) ⊆ ball (h z) δ₀ := fun z ↦ by
      rw [segmentThickening_comm]
      refine (segmentThickening_subset_ball_left (h z) (p₃ z) (r₄ z)).trans (ball_subset_ball ?_)
      have hr₄_le : r₄ z ≤ δ₀ / 8 := by by_cases hz : h z = p₃ z <;> simp [r₄, hz]
      rw [norm_sub_rev]; linarith [hp₃_close z]
    exact (ball_disjoint_ball (by rw [dist_eq_norm]; linarith [hP2 hww'])).mono (hsub w) (hsub w')
  obtain ⟨Γ₄, hΓ₄_bi, -, hΓ₄_swap, -, -, -⟩ :=
    exists_simultaneousSwitch_family hr₄_pos hdisj₄
      (fun w hw ↦ by simp [r₄, hw]) (by norm_num : (1 : ℝ) ≤ 16) hM₄_bound
  exact ⟨Γ₄, hΓ₄_bi, fun w ↦ (hΓ₄_swap w).1⟩

private lemma exists_four_step_routing {T : ℕ} (hT : 0 < T) {M₁ M₂ : ℝ}
    (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) {h : ℤ × ℤ → EuclideanSpace ℝ (Fin 2)}
    (hP1 : ∀ w, stripBase T (stripIdx T w.2) + 1 / (2 * M₁ * M₂) ≤ (h w) 1 ∧
      (h w) 1 ≤ stripBase T (stripIdx T w.2) + (T : ℝ) - 1 / (2 * M₁ * M₂))
    (hP2 : ∀ {w w'}, w ≠ w' → 2 * (1 / (2 * M₁ * M₂)) ≤ ‖h w - h w'‖)
    (hP3 : ∀ w, ‖h w - latPt w‖ ≤ 2 * M₁ * M₂ * (T : ℝ)) :
    ∃ Ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      SymmBiLipschitzWith ((16 * 10 ^ 21) * M₁ ^ 14 * M₂ ^ 14 * (T : ℝ) ^ 22) Ψ ∧
      ∀ w, Ψ (latPt w) = h w := by
  have hTR : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  let δ₀ : ℝ := 1 / (2 * M₁ * M₂)
  let D : ℝ := 2 * M₁ * M₂ * (T : ℝ)
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hδ₀_le : δ₀ ≤ 1 / 2 :=
    div_le_div_of_nonneg_left zero_le_one two_pos (by nlinarith : (2 : ℝ) ≤ 2 * M₁ * M₂)
  have hD_two : 2 ≤ D := by
    have : 1 ≤ M₁ * M₂ * (T : ℝ) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM₁ hM₂) hTR
    dsimp only [D]; linarith
  let Q : ℕ := ⌈6 * D⌉₊ + 4
  have hQ_pos : 0 < Q := by positivity
  have hQ_lo : 6 * D + 4 ≤ (Q : ℝ) := by dsimp only [Q]; push_cast; linarith [Nat.le_ceil (6 * D)]
  have hQ_hi : (Q : ℝ) ≤ 6 * D + 5 := by
    dsimp only [Q]; push_cast; linarith [(Nat.ceil_lt_add_one (by positivity : 0 ≤ 6 * D)).le]
  let N : ℕ := Q * T
  have hN_pos : 0 < N := Nat.mul_pos hQ_pos hT
  let y_lane : ℤ × ℤ → ℝ := fun w ↦
    stripBase T (stripIdx T w.2) + δ₀ / (8 * (T : ℝ)) +
      (slotIdx Q T w : ℝ) / (N : ℝ) * (δ₀ / (8 * (T : ℝ)))
  have hy_lane_bounds : ∀ w, stripBase T (stripIdx T w.2) + δ₀ / (8 * (T : ℝ)) ≤ y_lane w ∧
      y_lane w ≤ stripBase T (stripIdx T w.2) + δ₀ / (4 * (T : ℝ)) := fun w ↦ by
    set μ : ℝ := δ₀ / (8 * (T : ℝ))
    have hμ_pos : 0 < μ := by positivity
    have h2μ : 2 * μ = δ₀ / (4 * (T : ℝ)) := by dsimp only [μ]; ring
    have hsl_lt : (slotIdx Q T w : ℝ) < (N : ℝ) := by exact_mod_cast slotIdx_lt hQ_pos hT w
    have hfrac_nn : 0 ≤ (slotIdx Q T w : ℝ) / (N : ℝ) := by positivity
    have hfrac_le : (slotIdx Q T w : ℝ) / (N : ℝ) ≤ 1 :=
      (div_le_one (by positivity)).mpr hsl_lt.le
    change stripBase T (stripIdx T w.2) + μ ≤ stripBase T (stripIdx T w.2) + μ + _ * μ ∧
      stripBase T (stripIdx T w.2) + μ + _ * μ ≤ _
    rw [← h2μ]; exact ⟨by nlinarith, by nlinarith⟩
  have hy_lane_margin : ∀ w, stripBase T (stripIdx T w.2) + δ₀ / (8 * (T : ℝ)) ≤ y_lane w ∧
      y_lane w ≤ stripBase T (stripIdx T w.2) + (T : ℝ) - δ₀ / (8 * (T : ℝ)) := fun w ↦ by
    obtain ⟨hlo, hhi⟩ := hy_lane_bounds w
    have h1 : δ₀ / (4 * (T : ℝ)) ≤ 1 / 8 := by rw [div_le_iff₀ (by positivity)]; linarith
    have h2 : δ₀ / (8 * (T : ℝ)) ≤ 1 / 16 := by rw [div_le_iff₀ (by positivity)]; linarith
    exact ⟨hlo, by linarith⟩
  let η : ℝ := δ₀ / (8 * (N : ℝ))
  have hη_pos : 0 < η := by positivity
  have hηN : η * (N : ℝ) = δ₀ / 8 := by
    dsimp only [η]; field_simp [(by positivity : (N : ℝ) ≠ 0)]
  let u : ℤ × ℤ → ℝ := fun w ↦
    η * ((N : ℝ) * (⌊(h w) 0 / (η * (N : ℝ))⌋ : ℝ) + (slotIdx Q T w : ℝ))
  have hu_close_h : ∀ w, |u w - (h w) 0| ≤ δ₀ / 8 := fun w ↦ by
    set m : ℤ := ⌊(h w) 0 / (η * (N : ℝ))⌋
    have hηN_pos : 0 < η * (N : ℝ) := by positivity
    have hfl_le : (η * (N : ℝ)) * (m : ℝ) ≤ (h w) 0 :=
      (le_div_iff₀' hηN_pos).mp (Int.floor_le _)
    have hlt_fl : (h w) 0 < (η * (N : ℝ)) * ((m : ℝ) + 1) :=
      (div_lt_iff₀' hηN_pos).mp (Int.lt_floor_add_one _)
    have hsl_nn : 0 ≤ η * (slotIdx Q T w : ℝ) := by positivity
    have hsl_lt : η * (slotIdx Q T w : ℝ) < η * (N : ℝ) :=
      mul_lt_mul_of_pos_left (by exact_mod_cast slotIdx_lt hQ_pos hT w) hη_pos
    rw [show u w = (η * (N : ℝ)) * (m : ℝ) + η * (slotIdx Q T w : ℝ) by dsimp only [u]; ring,
      ← hηN, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hu_close_n : ∀ w, |u w - (w.1 : ℝ)| ≤ D + 1 := fun w ↦ by
    have h1 : |(h w) 0 - (w.1 : ℝ)| ≤ D := (abs_coord_le_norm (h w - latPt w) 0).trans (hP3 w)
    have h2 : |u w - (h w) 0| ≤ 1 := (hu_close_h w).trans (by linarith)
    linarith [abs_sub_le (u w) ((h w) 0) (w.1 : ℝ)]
  have hu_sep : ∀ {w w'}, w ≠ w' → stripIdx T w.2 = stripIdx T w'.2 → η ≤ |u w - u w'| := by
    intro w w' hww' hstrip
    by_cases hsl : slotIdx Q T w = slotIdx Q T w'
    · have hnn' := hQ_lo.trans (slotIdx_eq_imp_dist hQ_pos hT hww' hstrip hsl)
      have h1w : |(w.1 : ℝ) - u w| ≤ D + 1 := by rw [abs_sub_comm]; exact hu_close_n w
      have hη_le : η ≤ 1 := by
        have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
        dsimp only [η]; rw [div_le_iff₀ (by positivity)]; linarith
      linarith [hu_close_n w', abs_sub_le (w.1 : ℝ) (u w) (u w'),
        abs_sub_le (w.1 : ℝ) (u w') (w'.1 : ℝ)]
    · let K : ℤ × ℤ → ℤ := fun z ↦ (N : ℤ) * ⌊(h z) 0 / (η * (N : ℝ))⌋ + (slotIdx Q T z : ℤ)
      have hK_ne : K w ≠ K w' := fun hKeq ↦ by
        have hc_lt : (slotIdx Q T w : ℤ) < (N : ℤ) := by exact_mod_cast slotIdx_lt hQ_pos hT w
        have hc'_lt : (slotIdx Q T w' : ℤ) < (N : ℤ) := by exact_mod_cast slotIdx_lt hQ_pos hT w'
        have hmod := congrArg (· % (N : ℤ)) hKeq
        simp only [K, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg _) hc_lt,
          Int.emod_eq_of_lt (Int.natCast_nonneg _) hc'_lt] at hmod
        exact hsl (Int.ofNat.inj hmod)
      rw [show u w - u w' = η * ((K w : ℝ) - (K w' : ℝ)) by dsimp only [u, K]; push_cast; ring,
        abs_mul, abs_of_pos hη_pos]
      exact le_mul_of_one_le_right hη_pos.le (one_le_abs_sub_int_cast hK_ne)
  obtain ⟨Γ₁, hΓ₁_bi, hΓ₁_ev⟩ := exists_step1_switch hT hδ₀_pos hδ₀_le hy_lane_bounds
  rw [show 1 / (2 * δ₀) = M₁ * M₂ by dsimp only [δ₀]; field_simp] at hΓ₁_bi
  obtain ⟨h16_23, hM23_sep⟩ := step23_sep_ratio_bound hT hQ_pos rfl hM₁ hM₂ rfl rfl hQ_hi
  obtain ⟨Γ₂, hΓ₂_bi, hΓ₂_ev⟩ := exists_step2_switch hT hQ_pos rfl hδ₀_pos hδ₀_le hD_two
    hQ_lo h16_23 hM23_sep (fun {w w'} hst ↦ by dsimp only [y_lane]; rw [hst]; ring)
    hy_lane_margin hu_close_n
  let p₂ : ℤ × ℤ → EuclideanSpace ℝ (Fin 2) := fun w ↦ !₂[u w, y_lane w]
  let p₃ : ℤ × ℤ → EuclideanSpace ℝ (Fin 2) := fun w ↦ !₂[u w, (h w) 1]
  have hh_margin : ∀ w, stripBase T (stripIdx T w.2) + δ₀ / (8 * (T : ℝ)) ≤ (h w) 1 ∧
      (h w) 1 ≤ stripBase T (stripIdx T w.2) + (T : ℝ) - δ₀ / (8 * (T : ℝ)) := fun w ↦ by
    obtain ⟨hlo, hhi⟩ := hP1 w
    have hμ_δ : δ₀ / (8 * (T : ℝ)) ≤ δ₀ := div_le_self hδ₀_pos.le (by linarith)
    exact ⟨by linarith, by linarith⟩
  have hlen₃ : ∀ w, ‖p₃ w - p₂ w‖ ≤ 2 * D := fun w ↦ by
    refine (norm_le_add_abs_coords _).trans ?_
    have hc0 : (p₃ w - p₂ w) 0 = 0 := by simp [p₃, p₂]
    have hyl := hy_lane_margin w
    have hh1 := hh_margin w
    have hμ_nn : 0 ≤ δ₀ / (8 * (T : ℝ)) := by positivity
    have hc1 : |(p₃ w - p₂ w) 1| ≤ (T : ℝ) := by
      change |(h w) 1 - y_lane w| ≤ (T : ℝ)
      rw [abs_le]; exact ⟨by linarith [hyl.2, hh1.1], by linarith [hyl.1, hh1.2]⟩
    have hT_le_2D : (T : ℝ) ≤ 2 * D := by
      dsimp only [D]; have : 1 ≤ 4 * M₁ * M₂ := by nlinarith
      nlinarith
    rw [hc0, abs_zero, zero_add]; exact hc1.trans hT_le_2D
  obtain ⟨Γ₃, hΓ₃_bi, hΓ₃_ev⟩ := exists_strip_guarded_switch hT (by positivity)
    (div_le_div_of_nonneg_left hδ₀_pos.le (by positivity)
      (by have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
          nlinarith))
    h16_23 hM23_sep hlen₃ hy_lane_margin hh_margin fun {w w'} hww' hstrip q hq q' hq' ↦ by
      rw [segment_eq_image] at hq hq'
      obtain ⟨s, -, rfl⟩ := hq; obtain ⟨t, -, rfl⟩ := hq'
      have hq0 : (((1 - s) • p₂ w + s • p₃ w) - ((1 - t) • p₂ w' + t • p₃ w')) 0 =
          u w - u w' := by simp [p₂, p₃]; ring
      have h2sep_η : 2 * (δ₀ / (16 * (T : ℝ) * (N : ℝ))) ≤ η := by
        dsimp only [η]
        rw [show 2 * (δ₀ / (16 * (T : ℝ) * (N : ℝ))) = δ₀ / (8 * (T : ℝ) * (N : ℝ)) by ring]
        exact div_le_div_of_nonneg_left hδ₀_pos.le (by positivity)
          (by have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
              nlinarith)
      exact (h2sep_η.trans (hu_sep hww' hstrip)).trans (hq0 ▸ abs_coord_le_norm _ 0)
  obtain ⟨Γ₄, hΓ₄_bi, hΓ₄_ev⟩ := exists_step4_switch hδ₀_pos (fun w ↦ by
    refine (norm_le_add_abs_coords _).trans ?_
    have hc1 : (h w - p₃ w) 1 = 0 := by simp [p₃]
    rw [hc1, abs_zero, add_zero, show |(h w - p₃ w) 0| = |u w - (h w) 0| from abs_sub_comm _ _]
    exact hu_close_h w) hP2
  refine ⟨Γ₄ ∘ Γ₃ ∘ Γ₂ ∘ Γ₁, ?_, fun w ↦ ?_⟩
  · have hcomp := hΓ₄_bi.comp (hΓ₃_bi.comp (hΓ₂_bi.comp hΓ₁_bi))
    exact hcomp.mono (le_of_eq (by ring))
  · change Γ₄ (Γ₃ (Γ₂ (Γ₁ (latPt w)))) = h w
    rw [hΓ₁_ev w, hΓ₂_ev w, hΓ₃_ev w, hΓ₄_ev w]

private lemma strip_target_props {M₁ M₂ : ℝ} {T : ℕ} (hT : 0 < T)
    {f G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hG : SymmBiLipschitzWith M₂ G)
    (hFtilde : SymmBiLipschitzOnWith M₁ (gluePair intLattice2 f G)
      (intLattice2 ∪ horizGridLines T))
    (hpart : ∀ i : ℤ,
      f '' (intLattice2 ∩ horizClosedStrip T i) ⊆ G '' horizClosedStrip T i) :
    let h : ℤ × ℤ → EuclideanSpace ℝ (Fin 2) := fun w ↦ hG.toHomeomorph.symm (f (latPt w))
    1 ≤ M₁ ∧ 1 ≤ M₂ ∧
      (∀ w, stripBase T (stripIdx T w.2) + 1 / (2 * M₁ * M₂) ≤ (h w) 1 ∧
        (h w) 1 ≤ stripBase T (stripIdx T w.2) + (T : ℝ) - 1 / (2 * M₁ * M₂)) ∧
      (∀ {w w'}, w ≠ w' → 2 * (1 / (2 * M₁ * M₂)) ≤ ‖h w - h w'‖) ∧
      (∀ w, ‖h w - latPt w‖ ≤ 2 * M₁ * M₂ * (T : ℝ)) := by
  intro h
  have hTR : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hM₂ : 1 ≤ M₂ := hG.one_le
  have hM₁ : 1 ≤ M₁ := by
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ intLattice2 ∪ horizGridLines T :=
      mem_union_left _ zero_mem_intLattice2
    have h1 : (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈ intLattice2 ∪ horizGridLines T :=
      mem_union_left _ (by simpa using intPt_mem_intLattice2 1 0)
    have hd : 0 < dist (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 0 :=
      dist_pos.mpr fun heq ↦ by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
        norm_num at this
    exact hFtilde.one_le_of_dist_pos h1 h0 hd
  have hG_symm : SymmBiLipschitzWith M₂ hG.toHomeomorph.symm :=
    hG.symmBiLipschitzWith_toHomeomorph_symm
  let δ₀ : ℝ := 1 / (2 * M₁ * M₂)
  have h_grid_dist : ∀ (w : ℤ × ℤ) {q : EuclideanSpace ℝ (Fin 2)},
      q ∈ horizGridLines T →
      δ₀ ≤ ‖h w - q‖ ∧ ‖h w - q‖ ≤ M₁ * M₂ * ‖latPt w - q‖ := by
    intro w q hq
    have hw_lat : latPt w ∈ intLattice2 := intPt_mem_intLattice2 w.1 w.2
    have hq_not : q ∉ intLattice2 := fun hmem ↦
      disjoint_left.mp (disjoint_intLattice2_horizGridLines T) hmem hq
    have hF_lo := hFtilde.inv_mul_dist_le (mem_union_left _ hw_lat) (mem_union_right _ hq)
    have hF_hi := hFtilde.dist_le_mul (mem_union_left _ hw_lat) (mem_union_right _ hq)
    rw [gluePair_of_mem_left hw_lat, gluePair_of_notMem_left hq_not, dist_eq_norm,
      dist_eq_norm] at hF_lo hF_hi
    have hGs_lo := hG_symm.inv_mul_dist_le (f (latPt w)) (G q)
    have hGs_hi := hG_symm.dist_le_mul (f (latPt w)) (G q)
    rw [hG.toHomeomorph_symm_apply_apply q, dist_eq_norm, dist_eq_norm] at hGs_lo hGs_hi
    have hlo_half := half_le_norm_sub_of_intLattice2_horizGridLines hw_lat hq
    refine ⟨?_, ?_⟩
    · calc δ₀ = M₂⁻¹ * (M₁⁻¹ * (1 / 2)) := by dsimp only [δ₀]; ring
        _ ≤ M₂⁻¹ * (M₁⁻¹ * ‖latPt w - q‖) := by gcongr
        _ ≤ M₂⁻¹ * ‖f (latPt w) - G q‖ := mul_le_mul_of_nonneg_left hF_lo (by positivity)
        _ ≤ ‖h w - q‖ := hGs_lo
    · calc ‖h w - q‖ ≤ M₂ * ‖f (latPt w) - G q‖ := hGs_hi
        _ ≤ M₂ * (M₁ * ‖latPt w - q‖) := mul_le_mul_of_nonneg_left hF_hi (by positivity)
        _ = M₁ * M₂ * ‖latPt w - q‖ := by ring
  refine ⟨hM₁, hM₂, fun w ↦ ?_, fun {w w'} hww' ↦ ?_, fun w ↦ ?_⟩
  · set i := stripIdx T w.2
    have hw_mem : latPt w ∈ intLattice2 ∩ horizClosedStrip T i :=
      ⟨intPt_mem_intLattice2 w.1 w.2, latPt_mem_horizClosedStrip hT w⟩
    obtain ⟨q, hq_strip, hGq⟩ := hpart i (mem_image_of_mem f hw_mem)
    have hhw_eq : h w = q := by
      change hG.toHomeomorph.symm (f (latPt w)) = q
      rw [← hGq, hG.toHomeomorph_symm_apply_apply]
    rw [mem_horizClosedStrip_iff] at hq_strip
    have hhw_in : stripBase T i ≤ (h w) 1 ∧ (h w) 1 ≤ stripBase T i + (T : ℝ) := by
      rw [hhw_eq, stripBase]; exact ⟨hq_strip.1, by linarith [hq_strip.2]⟩
    let q_bot : EuclideanSpace ℝ (Fin 2) := !₂[(h w) 0, stripBase T i]
    have hq_bot : q_bot ∈ horizGridLines T := ⟨i - 1, by simp [q_bot, stripBase]⟩
    have hd_bot : ‖h w - q_bot‖ = (h w) 1 - stripBase T i := by
      have hsq : ‖h w - q_bot‖ ^ 2 = ((h w) 1 - stripBase T i) ^ 2 := by
        rw [norm_sq_eq]; simp [q_bot]
      nlinarith [norm_nonneg (h w - q_bot), sub_nonneg.mpr hhw_in.1]
    let q_top : EuclideanSpace ℝ (Fin 2) := !₂[(h w) 0, stripBase T i + (T : ℝ)]
    have hq_top : q_top ∈ horizGridLines T := ⟨i, by simp [q_top, stripBase]; ring⟩
    have hd_top : ‖h w - q_top‖ = stripBase T i + (T : ℝ) - (h w) 1 := by
      have hsq : ‖h w - q_top‖ ^ 2 = (stripBase T i + (T : ℝ) - (h w) 1) ^ 2 := by
        rw [norm_sq_eq]; simp only [PiLp.sub_apply, q_top, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
      nlinarith [norm_nonneg (h w - q_top), sub_nonneg.mpr hhw_in.2]
    exact ⟨by linarith [(h_grid_dist w hq_bot).1], by linarith [(h_grid_dist w hq_top).1]⟩
  · have hw_lat : latPt w ∈ intLattice2 := intPt_mem_intLattice2 w.1 w.2
    have hw'_lat : latPt w' ∈ intLattice2 := intPt_mem_intLattice2 w'.1 w'.2
    have hlat_ne : latPt w ≠ latPt w' := fun heq ↦ hww' <| Prod.ext
      (by simpa [latPt] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq)
      (by simpa [latPt] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq)
    have hsep1 : 1 ≤ ‖latPt w - latPt w'‖ := by
      rw [← dist_eq_norm]; exact isSeparatedBy_one_intLattice2 hw_lat hw'_lat hlat_ne
    have hF_lo := hFtilde.inv_mul_dist_le (mem_union_left _ hw_lat) (mem_union_left _ hw'_lat)
    rw [gluePair_of_mem_left hw_lat, gluePair_of_mem_left hw'_lat, dist_eq_norm,
      dist_eq_norm] at hF_lo
    have hGs_lo := hG_symm.inv_mul_dist_le (f (latPt w)) (f (latPt w'))
    rw [dist_eq_norm, dist_eq_norm] at hGs_lo
    calc 2 * δ₀ = M₂⁻¹ * (M₁⁻¹ * 1) := by dsimp only [δ₀]; ring
      _ ≤ M₂⁻¹ * (M₁⁻¹ * ‖latPt w - latPt w'‖) := by gcongr
      _ ≤ M₂⁻¹ * ‖f (latPt w) - f (latPt w')‖ := mul_le_mul_of_nonneg_left hF_lo (by positivity)
      _ ≤ ‖h w - h w'‖ := hGs_lo
  · set i := stripIdx T w.2
    obtain ⟨hj1', hjT', -, -⟩ := stripRem_real_bounds hT w.2
    have hk_real := (stripIdx_stripRem_spec hT w.2).2.2.2
    let q_w : EuclideanSpace ℝ (Fin 2) := !₂[(w.1 : ℝ), stripBase T i + (T : ℝ)]
    have hq_w : q_w ∈ horizGridLines T := ⟨i, by simp [q_w, stripBase]; ring⟩
    have hd_qw : ‖latPt w - q_w‖ ≤ (T : ℝ) := by
      refine (norm_le_add_abs_coords _).trans ?_
      have hc0 : (latPt w - q_w) 0 = 0 := by simp [latPt, q_w]
      have hc1 : (latPt w - q_w) 1 = (stripRem T w.2 : ℝ) - 1 / 2 - (T : ℝ) := by
        change (w.2 : ℝ) - (stripBase T i + (T : ℝ)) = _; rw [hk_real]; ring
      rw [hc0, hc1, abs_zero, zero_add, abs_of_neg (by linarith)]; linarith
    have hhq : ‖h w - q_w‖ ≤ M₁ * M₂ * (T : ℝ) :=
      ((h_grid_dist w hq_w).2).trans (mul_le_mul_of_nonneg_left hd_qw (by positivity))
    have htri := norm_sub_le_norm_sub_add_norm_sub (h w) q_w (latPt w)
    rw [norm_sub_rev q_w (latPt w)] at htri
    have hT_le : (T : ℝ) ≤ M₁ * M₂ * (T : ℝ) :=
      le_mul_of_one_le_left (by linarith) (one_le_mul_of_one_le_of_one_le hM₁ hM₂)
    linarith

/-! ### Main Strip-Partition Equivalence Theorems -/

/-- For any positive strip height `T > 0`, any map `f : ℝ² → ℝ²`, and any symmetrically
`M₂`-bi-Lipschitz map `G : ℝ² → ℝ²` such that `gluePair intLattice2 f G` is symmetrically
`M₁`-bi-Lipschitz on `ℤ² ∪ (ℝ × (T ℤ + 1/2))` and `f(ℤ² ∩ S_i) ⊆ G(S_i)` on every closed
horizontal strip `S_i = ℝ × [T(i - 1) + 1/2, T i + 1/2]`, there exists a global symmetrically
`(10 ^ 84 * M₁ ^ 52 * M₂ ^ 54 * T ^ 30)`-bi-Lipschitz map `F : ℝ² → ℝ²` agreeing with `f` on
`ℤ²`. -/
theorem exists_lattice_extension_of_strip_partition {M₁ M₂ : ℝ} {T : ℕ} (hT : 0 < T)
    {f G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hG : SymmBiLipschitzWith M₂ G)
    (hFtilde : SymmBiLipschitzOnWith M₁ (gluePair intLattice2 f G)
      (intLattice2 ∪ horizGridLines T))
    (hpart : ∀ i : ℤ,
      f '' (intLattice2 ∩ horizClosedStrip T i) ⊆ G '' horizClosedStrip T i) :
    ∃ F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      SymmBiLipschitzWith (10 ^ 84 * M₁ ^ 52 * M₂ ^ 54 * (T : ℝ) ^ 30) F ∧
      EqOn F f intLattice2 := by
  have hTR : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  obtain ⟨hM₁, hM₂, hP1, hP2, hP3⟩ := strip_target_props hT hG hFtilde hpart
  obtain ⟨Ψ, hΨ_bi, hΨ_ev⟩ := exists_four_step_routing hT hM₁ hM₂ hP1 hP2 hP3
  have hF_raw := hG.comp hΨ_bi
  have hconst_le :
      ((16 * 10 ^ 21) * M₁ ^ 14 * M₂ ^ 14 * (T : ℝ) ^ 22) * M₂ ≤
        10 ^ 84 * M₁ ^ 52 * M₂ ^ 54 * (T : ℝ) ^ 30 := by
    have hM₁_pow : M₁ ^ 14 ≤ M₁ ^ 52 := pow_le_pow_right₀ hM₁ (by norm_num)
    have hM₂_pow : M₂ ^ 15 ≤ M₂ ^ 54 := pow_le_pow_right₀ hM₂ (by norm_num)
    have hT_pow : (T : ℝ) ^ 22 ≤ (T : ℝ) ^ 30 := pow_le_pow_right₀ hTR (by norm_num)
    have h1 : M₁ ^ 14 * M₂ ^ 15 ≤ M₁ ^ 52 * M₂ ^ 54 :=
      mul_le_mul hM₁_pow hM₂_pow (by positivity) (by positivity)
    have h2 : M₁ ^ 14 * M₂ ^ 15 * (T : ℝ) ^ 22 ≤ M₁ ^ 52 * M₂ ^ 54 * (T : ℝ) ^ 30 :=
      mul_le_mul h1 hT_pow (by positivity) (by positivity)
    calc ((16 * 10 ^ 21) * M₁ ^ 14 * M₂ ^ 14 * (T : ℝ) ^ 22) * M₂
        = (16 * 10 ^ 21) * (M₁ ^ 14 * M₂ ^ 15 * (T : ℝ) ^ 22) := by ring
      _ ≤ 10 ^ 84 * (M₁ ^ 52 * M₂ ^ 54 * (T : ℝ) ^ 30) :=
          mul_le_mul (by norm_num) h2 (by positivity) (by positivity)
      _ = 10 ^ 84 * M₁ ^ 52 * M₂ ^ 54 * (T : ℝ) ^ 30 := by ring
  refine ⟨G ∘ Ψ, hF_raw.mono hconst_le, fun z hz ↦ ?_⟩
  obtain ⟨m, n, hz0, hz1⟩ := mem_intLattice2_iff.mp hz
  have hz_eq : z = latPt (m, n) := by ext c; fin_cases c <;> simp [latPt, hz0, hz1]
  rw [hz_eq]
  change G (Ψ (latPt (m, n))) = f (latPt (m, n))
  rw [hΨ_ev (m, n)]
  exact hG.apply_toHomeomorph_symm_apply (f (latPt (m, n)))

/-- A map `f : ℝ² → ℝ²` admits a global bi-Lipschitz extension `F : ℝ² → ℝ²` agreeing with `f` on
`ℤ²` if and only if there exist a positive strip height `T > 0` and a global bi-Lipschitz map
`G : ℝ² → ℝ²` such that `gluePair intLattice2 f G` is bi-Lipschitz on `ℤ² ∪ (ℝ × (T ℤ + 1/2))` and
`f(ℤ² ∩ S_i) ⊆ G(S_i)` on every closed horizontal strip
`S_i = ℝ × [T(i - 1) + 1/2, T i + 1/2]`. -/
theorem bilipschitz_extension_equiv_strip_partition
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    (∃ (K : ℝ) (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      SymmBiLipschitzWith K F ∧ EqOn F f intLattice2) ↔
    (∃ (T : ℕ), 0 < T ∧
      ∃ (M₁ M₂ : ℝ) (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
        SymmBiLipschitzWith M₂ G ∧
        SymmBiLipschitzOnWith M₁ (gluePair intLattice2 f G)
          (intLattice2 ∪ horizGridLines T) ∧
        ∀ i : ℤ, f '' (intLattice2 ∩ horizClosedStrip T i) ⊆
          G '' horizClosedStrip T i) := by
  constructor
  · rintro ⟨K, F, hF, hEq⟩
    refine ⟨1, zero_lt_one, K, K, F, hF, ?_, fun i ↦ ?_⟩
    · refine (hF.symmBiLipschitzOnWith (intLattice2 ∪ horizGridLines 1)).congr fun x _ ↦ ?_
      by_cases hx : x ∈ intLattice2
      · rw [gluePair_of_mem_left hx, hEq hx]
      · rw [gluePair_of_notMem_left hx]
    · rintro _ ⟨x, ⟨hx_lat, hx_strip⟩, rfl⟩
      exact ⟨x, hx_strip, hEq hx_lat⟩
  · rintro ⟨T, hT, M₁, M₂, G, hG, hFtilde, hpart⟩
    obtain ⟨F, hF_bi, hF_eq⟩ :=
      exists_lattice_extension_of_strip_partition hT hG hFtilde hpart
    exact ⟨_, F, hF_bi, hF_eq⟩

end Papers.arxiv_2410_22294
