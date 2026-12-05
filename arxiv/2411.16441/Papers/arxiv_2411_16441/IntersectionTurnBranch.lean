module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gourab Ghatak, Sanjoy Kumar Jhawar, Martin
   Haenggi, "Line-constrained nearest-neighbor distance distributions and two-turn bounds for
   Poisson line Cox processes", arXiv:2411.16441 (v3), https://arxiv.org/abs/2411.16441. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticGeometry.PoissonLineProcess.Basic
public import Papers.arxiv_2411_16441.IntersectionTurnKernel

/-!
# Spatial Two-Axis One-Turn Reachable Set, Chord Length, and Joint Measurability (Section 4.2)

This module formalizes the geometric reachable set and measurability infrastructure for Section 4.2
(`sections/04_typical_intersection_distribution.tex`) of `arXiv:2411.16441v3`:

1. **Reachable Set and Closedness**:
   - `intersectionBranchRel`, `isClosed_intersectionBranchRel`,
     `isClosed_intersectionBranchRel_joint`, `intersectionBranchReachableSet`, and
     `intersectionBranchReachableSet_subset_closedBall`.
2. **Exact 1D Chord Length Along Every Residual Line**:
   - `planarChordLengthENN_intersectionBranchReachableSet` showing that along every non-singular
     atom `q = (α, r)` of `μ_L`, the 1D chord length equals `ENNReal.ofReal
     (exactSpatialVoidLength t θ q.1 q.2)`.
3. **Measurability Witnesses**:
   - `exists_intersectionBranchWitness` (fixed angle $\theta$) and `exists_jointVoidMeasurableSet`
     (jointly measurable in the random angle $\Theta$ and the residual/initial point processes).
-/

public section

namespace Papers.arxiv_2411_16441

open MeasureTheory ProbabilityTheory PaperLib PaperLib.ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology Papers.arxiv_2411_16441

/-! ## Spatial Two-Axis One-Turn Reachable Set and Chord Length -/

/-- Closed geometric relation on `(ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)` characterizing when `z` lies
on `Geometry.planarLineCarrier α r` within 1-turn path distance `t` from the origin via either
$L_0$ or $L_\theta$. -/
noncomputable def intersectionBranchRel (t θ : ℝ) :
    Set ((ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)) :=
  {p | p.2 0 * cos p.1.1 + p.2 1 * sin p.1.1 = p.1.2 ∧
    (|p.1.2| + |p.2 1| ≤ t * |cos p.1.1| ∨
      |p.1.2| + |-(p.2 0) * sin θ + p.2 1 * cos θ| ≤ t * |cos (p.1.1 - θ)|) ∧
    p.2 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) t}

theorem isClosed_intersectionBranchRel (t θ : ℝ) : IsClosed (intersectionBranchRel t θ) := by
  have h1 : IsClosed {p : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2) |
      p.2 0 * cos p.1.1 + p.2 1 * sin p.1.1 = p.1.2} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have h2a : IsClosed {p : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2) |
      |p.1.2| + |p.2 1| ≤ t * |cos p.1.1|} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have h2b : IsClosed {p : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2) |
      |p.1.2| + |-(p.2 0) * sin θ + p.2 1 * cos θ| ≤ t * |cos (p.1.1 - θ)|} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have h3 : IsClosed {p : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2) |
      p.2 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) t} :=
    Metric.isClosed_closedBall.preimage continuous_snd
  exact h1.inter ((h2a.union h2b).inter h3)

theorem isClosed_intersectionBranchRel_joint (t : ℝ) :
    IsClosed {p : (ℝ × ℝ) × (ℝ × EuclideanSpace ℝ (Fin 2)) |
      (p.1, p.2.2) ∈ intersectionBranchRel t p.2.1} := by
  unfold intersectionBranchRel
  have hc_z0 : Continuous fun p : (ℝ × ℝ) × (ℝ × EuclideanSpace ℝ (Fin 2)) ↦ p.2.2 0 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp (continuous_snd.comp continuous_snd)
  have hc_z1 : Continuous fun p : (ℝ × ℝ) × (ℝ × EuclideanSpace ℝ (Fin 2)) ↦ p.2.2 1 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp (continuous_snd.comp continuous_snd)
  have hc_α : Continuous fun p : (ℝ × ℝ) × (ℝ × EuclideanSpace ℝ (Fin 2)) ↦ p.1.1 :=
    continuous_fst.comp continuous_fst
  have hc_r : Continuous fun p : (ℝ × ℝ) × (ℝ × EuclideanSpace ℝ (Fin 2)) ↦ p.1.2 :=
    continuous_snd.comp continuous_fst
  have hc_θ : Continuous fun p : (ℝ × ℝ) × (ℝ × EuclideanSpace ℝ (Fin 2)) ↦ p.2.1 :=
    continuous_fst.comp continuous_snd
  have h1 : IsClosed {p : (ℝ × ℝ) × (ℝ × EuclideanSpace ℝ (Fin 2)) |
      p.2.2 0 * cos p.1.1 + p.2.2 1 * sin p.1.1 = p.1.2} :=
    isClosed_eq ((hc_z0.mul (continuous_cos.comp hc_α)).add
      (hc_z1.mul (continuous_sin.comp hc_α))) hc_r
  have h2a : IsClosed {p : (ℝ × ℝ) × (ℝ × EuclideanSpace ℝ (Fin 2)) |
      |p.1.2| + |p.2.2 1| ≤ t * |cos p.1.1|} :=
    isClosed_le (hc_r.abs.add hc_z1.abs) (continuous_const.mul (continuous_cos.comp hc_α).abs)
  have h2b : IsClosed {p : (ℝ × ℝ) × (ℝ × EuclideanSpace ℝ (Fin 2)) |
      |p.1.2| + |-(p.2.2 0) * sin p.2.1 + p.2.2 1 * cos p.2.1| ≤ t * |cos (p.1.1 - p.2.1)|} :=
    isClosed_le
      (hc_r.abs.add (((hc_z0.neg.mul (continuous_sin.comp hc_θ)).add
        (hc_z1.mul (continuous_cos.comp hc_θ))).abs))
      (continuous_const.mul (continuous_cos.comp (hc_α.sub hc_θ)).abs)
  have h3 : IsClosed {p : (ℝ × ℝ) × (ℝ × EuclideanSpace ℝ (Fin 2)) |
      p.2.2 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) t} :=
    Metric.isClosed_closedBall.preimage (continuous_snd.comp continuous_snd)
  exact h1.inter ((h2a.union h2b).inter h3)

/-- Exact 2D spatial 1-turn reachable set along residual lines of `μ_L` from the typical
intersection (along $L_0$ or $L_\theta$) within path distance `t`. -/
def intersectionBranchReachableSet (t θ : ℝ) (μ_L : Measure (ℝ × ℝ)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | ∃ q ∈ singleTurnBox t, 1 ≤ μ_L {q} ∧ (q, z) ∈ intersectionBranchRel t θ}

theorem intersectionBranchReachableSet_subset_closedBall (t θ : ℝ) (μ_L : Measure (ℝ × ℝ)) :
    intersectionBranchReachableSet t θ μ_L ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) t := by
  rintro z ⟨_, _, _, hrel⟩
  exact hrel.2.2

private theorem sin_sub_ne_zero_of_mem_Ico' {θ₁ θ₂ : ℝ}
    (h1 : θ₁ ∈ Ico 0 π) (h2 : θ₂ ∈ Ico 0 π) (hne : θ₁ ≠ θ₂) :
    sin (θ₂ - θ₁) ≠ 0 := by
  intro hsin
  rw [sin_eq_zero_iff] at hsin
  obtain ⟨k, hk⟩ := hsin
  have hlt1 : -π < θ₂ - θ₁ := by linarith [h1.1, h1.2, h2.1, h2.2]
  have hlt2 : θ₂ - θ₁ < π := by linarith [h1.1, h1.2, h2.1, h2.2]
  have hk0 : k = 0 := by
    have : (-1 : ℤ) < k := by exact_mod_cast (by nlinarith [pi_pos] : (-1 : ℝ) < k)
    have : k < (1 : ℤ) := by exact_mod_cast (by nlinarith [pi_pos] : (k : ℝ) < 1)
    omega
  rw [hk0, Int.cast_zero, zero_mul] at hk
  exact hne (by linarith)

private theorem norm_planarLineParam_le_of_rel_rot {t θ α r v : ℝ} (ht : 0 ≤ t)
    (hcos : cos (α - θ) ≠ 0)
    (hrel : |r| + |-(Geometry.planarLineParam α r v) 0 * sin θ +
      (Geometry.planarLineParam α r v) 1 * cos θ| ≤ t * |cos (α - θ)|) :
    Geometry.planarLineParam α r v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) t := by
  rw [Metric.mem_closedBall, dist_zero_right]
  let z := Geometry.planarLineParam α r v
  have hz_mem : z ∈ Geometry.planarLineCarrier α r :=
    (Geometry.planarLineCarrier_eq_range α r).symm ▸ ⟨v, rfl⟩
  have hlin : z 0 * cos α + z 1 * sin α = r := Geometry.mem_planarLineCarrier_iff.mp hz_mem
  let a : ℝ := z 0 * cos θ + z 1 * sin θ
  let b : ℝ := -(z 0) * sin θ + z 1 * cos θ
  have hnorm : ‖z‖ ^ 2 = a ^ 2 + b ^ 2 := by
    have h0 : ‖z‖ = √(z 0 ^ 2 + z 1 ^ 2) := by
      rw [EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    have hsc : cos θ ^ 2 + sin θ ^ 2 = 1 := cos_sq_add_sin_sq θ
    rw [h0, Real.sq_sqrt (by positivity)]
    dsimp [a, b]
    calc
      z 0 ^ 2 + z 1 ^ 2 = (z 0 ^ 2 + z 1 ^ 2) * (cos θ ^ 2 + sin θ ^ 2) := by rw [hsc, mul_one]
      _ = (z 0 * cos θ + z 1 * sin θ) ^ 2 + (-(z 0) * sin θ + z 1 * cos θ) ^ 2 := by ring
  have hrot_lin : a * cos (α - θ) + b * sin (α - θ) = r := by
    have hcosα : cos θ * cos (α - θ) - sin θ * sin (α - θ) = cos α := by
      rw [← cos_add, show θ + (α - θ) = α by ring]
    have hsinα : sin θ * cos (α - θ) + cos θ * sin (α - θ) = sin α := by
      rw [← sin_add, show θ + (α - θ) = α by ring]
    dsimp [a, b]
    calc
      (z 0 * cos θ + z 1 * sin θ) * cos (α - θ) +
          (-(z 0) * sin θ + z 1 * cos θ) * sin (α - θ) =
          z 0 * (cos θ * cos (α - θ) - sin θ * sin (α - θ)) +
            z 1 * (sin θ * cos (α - θ) + cos θ * sin (α - θ)) := by ring
      _ = z 0 * cos α + z 1 * sin α := by rw [hcosα, hsinα]
      _ = r := hlin
  have hsq : ‖z‖ ^ 2 * cos (α - θ) ^ 2 = r ^ 2 + b ^ 2 - 2 * r * b * sin (α - θ) := by
    have hac : a * cos (α - θ) = r - b * sin (α - θ) := by linarith
    have hsc : cos (α - θ) ^ 2 + sin (α - θ) ^ 2 = 1 := cos_sq_add_sin_sq (α - θ)
    rw [hnorm]
    calc
      (a ^ 2 + b ^ 2) * cos (α - θ) ^ 2 =
          (a * cos (α - θ)) ^ 2 + b ^ 2 * cos (α - θ) ^ 2 := by ring
      _ = (r - b * sin (α - θ)) ^ 2 + b ^ 2 * (1 - sin (α - θ) ^ 2) := by
        rw [hac, show cos (α - θ) ^ 2 = 1 - sin (α - θ) ^ 2 by linarith]
      _ = r ^ 2 + b ^ 2 - 2 * r * b * sin (α - θ) := by ring
  have hle_rhs : r ^ 2 + b ^ 2 - 2 * r * b * sin (α - θ) ≤ (|r| + |b|) ^ 2 := by
    have h1 : r ^ 2 = |r| ^ 2 := (sq_abs r).symm
    have h2 : b ^ 2 = |b| ^ 2 := (sq_abs b).symm
    have hab : |r * b * sin (α - θ)| ≤ |r| * |b| := by
      calc
        |r * b * sin (α - θ)| = |r| * |b| * |sin (α - θ)| := by simp [abs_mul]
        _ ≤ |r| * |b| * 1 := mul_le_mul_of_nonneg_left (abs_sin_le_one _) (by positivity)
        _ = |r| * |b| := mul_one _
    have hneg : -(|r| * |b|) ≤ r * b * sin (α - θ) := (abs_le.mp hab).1
    nlinarith [h1, h2, hneg]
  have hsq_le : (|r| + |b|) ^ 2 ≤ (t * |cos (α - θ)|) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hrel 2
  have hmul_le : ‖z‖ ^ 2 * cos (α - θ) ^ 2 ≤ t ^ 2 * cos (α - θ) ^ 2 := by
    calc
      ‖z‖ ^ 2 * cos (α - θ) ^ 2 = r ^ 2 + b ^ 2 - 2 * r * b * sin (α - θ) := hsq
      _ ≤ (|r| + |b|) ^ 2 := hle_rhs
      _ ≤ (t * |cos (α - θ)|) ^ 2 := hsq_le
      _ = t ^ 2 * cos (α - θ) ^ 2 := by rw [mul_pow, sq_abs]
  have hnorm2 : ‖z‖ ^ 2 ≤ t ^ 2 := le_of_mul_le_mul_right hmul_le (sq_pos_of_ne_zero hcos)
  simpa [sq_le_sq, abs_of_nonneg (norm_nonneg z), abs_of_nonneg ht] using hnorm2

private theorem norm_planarLineParam_le_of_rel_x {t α r v : ℝ} (ht : 0 ≤ t)
    (hcos : cos α ≠ 0)
    (hrel : |r| + |(Geometry.planarLineParam α r v) 1| ≤ t * |cos α|) :
    Geometry.planarLineParam α r v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) t := by
  exact norm_planarLineParam_le_of_rel_rot (θ := 0) ht (by simpa using hcos) (by simpa using hrel)

private theorem rotCoord_planarLineParam (θ α r v : ℝ) (hcos : cos (α - θ) ≠ 0) :
    -(Geometry.planarLineParam α r v) 0 * sin θ +
      (Geometry.planarLineParam α r v) 1 * cos θ =
        cos (α - θ) * (v - (-r * tan (α - θ))) := by
  rw [Geometry.planarLineParam_apply_zero, Geometry.planarLineParam_apply_one,
    tan_eq_sin_div_cos, cos_sub, sin_sub]
  have hsub_ne : cos α * cos θ + sin α * sin θ ≠ 0 := by rwa [← cos_sub]
  field_simp [hcos, hsub_ne]
  ring

private theorem planarLineParam_at_neg_tan_x {α r : ℝ} (hcos : cos α ≠ 0) :
    Geometry.planarLineParam α r (-r * tan α) = xAxisEmbed (r / cos α) := by
  ext i
  fin_cases i <;> dsimp
  · rw [Geometry.planarLineParam_apply_zero, xAxisEmbed_apply_zero, tan_eq_sin_div_cos]
    have hsc := cos_sq_add_sin_sq α
    field_simp [hcos]
    linear_combination r * hsc
  · rw [Geometry.planarLineParam_apply_one, xAxisEmbed_apply_one, tan_eq_sin_div_cos]
    field_simp [hcos]
    ring

private theorem planarLineParam_at_neg_tan_y {θ α r : ℝ} (hcos : cos (α - θ) ≠ 0) :
    Geometry.planarLineParam α r (-r * tan (α - θ)) = yAxisEmbed θ (r / cos (α - θ)) := by
  ext i
  fin_cases i <;> dsimp
  · rw [Geometry.planarLineParam_apply_zero, yAxisEmbed_apply_zero, tan_eq_sin_div_cos]
    have hcos_sub : cos (α - θ) = cos α * cos θ + sin α * sin θ := cos_sub α θ
    have hsin_sub : sin (α - θ) = sin α * cos θ - cos α * sin θ := sin_sub α θ
    have hsc : cos α ^ 2 + sin α ^ 2 = 1 := cos_sq_add_sin_sq α
    field_simp [hcos]
    rw [hcos_sub, hsin_sub]
    linear_combination r * cos θ * hsc
  · rw [Geometry.planarLineParam_apply_one, yAxisEmbed_apply_one, tan_eq_sin_div_cos]
    have hcos_sub : cos (α - θ) = cos α * cos θ + sin α * sin θ := cos_sub α θ
    have hsin_sub : sin (α - θ) = sin α * cos θ - cos α * sin θ := sin_sub α θ
    have hsc : cos α ^ 2 + sin α ^ 2 = 1 := cos_sq_add_sin_sq α
    field_simp [hcos]
    rw [hcos_sub, hsin_sub]
    linear_combination r * sin θ * hsc

private theorem volume_union_Icc_symm_le {c₁ c₂ R₁ R₂ : ℝ}
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (_hc : c₁ ≤ c₂) (htri : |R₁ - R₂| ≤ c₂ - c₁) :
    volume (Icc (c₁ - R₁) (c₁ + R₁) ∪ Icc (c₂ - R₂) (c₂ + R₂)) =
      ENNReal.ofReal (min (2 * R₁ + 2 * R₂) (R₁ + R₂ + (c₂ - c₁))) := by
  have hleft : c₁ - R₁ ≤ c₂ - R₂ := by linarith [(abs_le.mp htri).1]
  have hright : c₁ + R₁ ≤ c₂ + R₂ := by linarith [(abs_le.mp htri).2]
  by_cases hgap : c₁ + R₁ ≤ c₂ - R₂
  · have hinter_sub : Icc (c₁ - R₁) (c₁ + R₁) ∩ Icc (c₂ - R₂) (c₂ + R₂) ⊆ {c₁ + R₁} := by
      intro x hx
      rw [mem_singleton_iff]
      linarith [hx.1.2, hx.2.1]
    have hinter_zero : volume (Icc (c₁ - R₁) (c₁ + R₁) ∩ Icc (c₂ - R₂) (c₂ + R₂)) = 0 :=
      measure_mono_null hinter_sub (by simp)
    have hsum := measure_union_add_inter (μ := (volume : Measure ℝ))
      (s := Icc (c₁ - R₁) (c₁ + R₁)) (t := Icc (c₂ - R₂) (c₂ + R₂)) measurableSet_Icc
    rw [hinter_zero, add_zero, Real.volume_Icc, Real.volume_Icc,
      show (c₁ + R₁) - (c₁ - R₁) = 2 * R₁ by ring,
      show (c₂ + R₂) - (c₂ - R₂) = 2 * R₂ by ring,
      ← ENNReal.ofReal_add (by linarith) (by linarith)] at hsum
    rwa [min_eq_left (by linarith)]
  · have hlt : c₂ - R₂ < c₁ + R₁ := lt_of_not_ge hgap
    have hunion : Icc (c₁ - R₁) (c₁ + R₁) ∪ Icc (c₂ - R₂) (c₂ + R₂) =
        Icc (c₁ - R₁) (c₂ + R₂) := by
      ext x
      simp only [mem_union, mem_Icc]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2.trans hright⟩
        · exact ⟨hleft.trans h1, h2⟩
      · rintro ⟨h1, h2⟩
        rcases le_or_gt x (c₁ + R₁) with hx | hx
        · exact Or.inl ⟨h1, hx⟩
        · exact Or.inr ⟨by linarith, h2⟩
    rw [hunion, Real.volume_Icc, min_eq_right (by linarith)]
    congr 1
    ring

private theorem volume_union_Icc_symm {c₁ c₂ R₁ R₂ : ℝ}
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (htri : |R₁ - R₂| ≤ |c₁ - c₂|) :
    volume (Icc (c₁ - R₁) (c₁ + R₁) ∪ Icc (c₂ - R₂) (c₂ + R₂)) =
      ENNReal.ofReal (min (2 * R₁ + 2 * R₂) (R₁ + R₂ + |c₁ - c₂|)) := by
  rcases le_total c₁ c₂ with hle | hle
  · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at htri ⊢
    exact volume_union_Icc_symm_le hR₁ hR₂ hle htri
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at htri ⊢
    rw [union_comm, show 2 * R₁ + 2 * R₂ = 2 * R₂ + 2 * R₁ by ring, add_comm R₁ R₂]
    exact volume_union_Icc_symm_le hR₂ hR₁ hle (by rwa [abs_sub_comm])

private theorem planarLineParam_preimage_rot_band (θ α r t : ℝ) (hcos : cos (α - θ) ≠ 0) :
    (Geometry.planarLineParam α r) ⁻¹'
        {z | |r| + |-(z 0) * sin θ + z 1 * cos θ| ≤ t * |cos (α - θ)|} =
      if |r / cos (α - θ)| ≤ t then
        Icc (-r * tan (α - θ) - segBranchRadius t (α - θ) r)
          (-r * tan (α - θ) + segBranchRadius t (α - θ) r)
      else ∅ := by
  let y_c := r / cos (α - θ)
  let c := -r * tan (α - θ)
  let R := segBranchRadius t (α - θ) r
  have hcos_pos : 0 < |cos (α - θ)| := abs_pos.mpr hcos
  by_cases hyt : |y_c| ≤ t
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hyt h)]
    have hR_eq : R = t - |r| / |cos (α - θ)| := by
      dsimp [R]
      rw [segBranchRadius_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hcos), abs_div]
      exact max_eq_right (sub_nonneg.mpr (by simpa [y_c, abs_div] using hyt))
    ext v
    simp only [mem_preimage, mem_ofPred_eq, mem_Icc]
    rw [rotCoord_planarLineParam θ α r v hcos, abs_mul]
    change |r| + |cos (α - θ)| * |v - c| ≤ t * |cos (α - θ)| ↔ _
    constructor
    · intro hle
      have hvc : |v - c| ≤ R := by
        rw [hR_eq, le_sub_iff_add_le']
        calc
          |r| / |cos (α - θ)| + |v - c| =
              (|r| + |cos (α - θ)| * |v - c|) / |cos (α - θ)| := by
            field_simp [ne_of_gt hcos_pos]
          _ ≤ (t * |cos (α - θ)|) / |cos (α - θ)| :=
            div_le_div_of_nonneg_right hle hcos_pos.le
          _ = t := mul_div_cancel_right₀ t (ne_of_gt hcos_pos)
      exact ⟨by linarith [(abs_le.mp hvc).1], by linarith [(abs_le.mp hvc).2]⟩
    · intro hv
      have hvc : |v - c| ≤ R := abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩
      rw [hR_eq] at hvc
      calc
        |r| + |cos (α - θ)| * |v - c| =
            |cos (α - θ)| * (|r| / |cos (α - θ)| + |v - c|) := by
          field_simp [ne_of_gt hcos_pos]
        _ ≤ |cos (α - θ)| * t := mul_le_mul_of_nonneg_left (by linarith) hcos_pos.le
        _ = t * |cos (α - θ)| := mul_comm _ _
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hyt)]
    ext v
    simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    intro hle
    have hle' : |r| ≤ t * |cos (α - θ)| := by
      linarith [abs_nonneg (-(Geometry.planarLineParam α r v) 0 * sin θ +
        (Geometry.planarLineParam α r v) 1 * cos θ)]
    have hy_le : |y_c| ≤ t := by
      dsimp [y_c]
      rw [abs_div, div_le_iff₀ hcos_pos]
      exact hle'
    exact hyt hy_le

/-- Exact 1D chord length of `intersectionBranchReachableSet t θ μ_L` along every non-singular
atom `q = (α, r)` of `μ_L`. -/
theorem planarChordLengthENN_intersectionBranchReachableSet {t θ : ℝ} (ht : 0 ≤ t)
    {μ_L : Measure (ℝ × ℝ)} (hint : μ_L.IsIntegerValued)
    (hsupp : μ_L ((Ico 0 π)ᶜ ×ˢ univ) = 0) (hfin : μ_L (singleTurnBox t) < ∞)
    {q : ℝ × ℝ} (hq_mem : q ∈ μ_L.positiveSingletons)
    (hq_angle : q.1 ∈ Ico 0 π) (hq_cos1 : cos q.1 ≠ 0) (hq_cos2 : cos (q.1 - θ) ≠ 0) :
    Geometry.planarChordLengthENN (intersectionBranchReachableSet t θ μ_L) q.1 q.2 =
      ENNReal.ofReal (exactSpatialVoidLength t θ q.1 q.2) := by
  rw [Geometry.planarChordLengthENN_def]
  let B := intersectionBranchReachableSet t θ μ_L
  let S_self : Set ℝ :=
    {v : ℝ | q ∈ singleTurnBox t ∧ 1 ≤ μ_L {q} ∧
      (q, Geometry.planarLineParam q.1 q.2 v) ∈ intersectionBranchRel t θ}
  let S_other : Set ℝ :=
    {v : ℝ | ∃ q' ∈ μ_L.positiveSingletons ∩ singleTurnBox t,
      q' ≠ q ∧ (q', Geometry.planarLineParam q.1 q.2 v) ∈ intersectionBranchRel t θ}
  have hsub1 : S_self ⊆ (Geometry.planarLineParam q.1 q.2) ⁻¹' B := by
    rintro v ⟨hqK, hq1, hrel⟩
    exact ⟨q, hqK, hq1, hrel⟩
  have hsub2 : (Geometry.planarLineParam q.1 q.2) ⁻¹' B ⊆ S_self ∪ S_other := by
    rintro v ⟨q', hq'K, hq'1, hrel⟩
    by_cases hqq' : q' = q
    · left; subst hqq'; exact ⟨hq'K, hq'1, hrel⟩
    · right
      have hpos : q' ∈ μ_L.positiveSingletons := by
        rw [Measure.mem_positiveSingletons_iff]
        intro h0
        rw [h0] at hq'1
        exact absurd hq'1 (by norm_num)
      exact ⟨q', ⟨hpos, hq'K⟩, hqq', hrel⟩
  have hother_null : volume S_other = 0 := by
    have hF := positiveSingletons_inter_finite_of_lt_top hint hfin
    let F_fin := hF.toFinset
    have hcov : S_other ⊆ ⋃ q' ∈ (F_fin : Set (ℝ × ℝ)),
        {v : ℝ | q' ≠ q ∧ (q', Geometry.planarLineParam q.1 q.2 v) ∈
          intersectionBranchRel t θ} := by
      rintro v ⟨q', hq'mem, hne, hrel⟩
      exact mem_iUnion₂.mpr ⟨q', hF.mem_toFinset.mpr hq'mem, hne, hrel⟩
    refine measure_mono_null hcov ?_
    rw [measure_biUnion_null_iff F_fin.countable_toSet]
    intro q' hq'F
    have hq'mem : q' ∈ μ_L.positiveSingletons ∩ singleTurnBox t := hF.mem_toFinset.mp hq'F
    have hq'_ang : q'.1 ∈ Ico 0 π := by
      by_contra hnot
      have h1 : 1 ≤ μ_L {q'} :=
        hint.one_le_apply ((Measure.mem_positiveSingletons_iff _ _).mp hq'mem.1)
      have hsub : ({q'} : Set (ℝ × ℝ)) ⊆ (Ico 0 π)ᶜ ×ˢ univ :=
        singleton_subset_iff.mpr ⟨hnot, mem_univ _⟩
      exact absurd (h1.trans ((measure_mono hsub).trans hsupp.le)) (by norm_num)
    have hsubsing :
        {v : ℝ | q' ≠ q ∧
          (q', Geometry.planarLineParam q.1 q.2 v) ∈
            intersectionBranchRel t θ}.Subsingleton := by
      intro v₁ hv₁ v₂ hv₂
      have hne : q' ≠ q := hv₁.1
      have hang_ne : q'.1 ≠ q.1 := by
        intro heq
        have hz1 : Geometry.planarLineParam q.1 q.2 v₁ ∈ Geometry.planarLineCarrier q.1 q.2 :=
          (Geometry.planarLineCarrier_eq_range q.1 q.2).symm ▸ ⟨v₁, rfl⟩
        have hlin1 := Geometry.mem_planarLineCarrier_iff.mp hz1
        have hlin1' := hv₁.2.1
        rw [heq] at hlin1'
        exact hne (Prod.ext heq (by linarith))
      have hsin : sin (q'.1 - q.1) ≠ 0 :=
        sin_sub_ne_zero_of_mem_Ico' hq_angle hq'_ang hang_ne.symm
      have hz1 : Geometry.planarLineParam q.1 q.2 v₁ ∈
          Geometry.planarLineCarrier q.1 q.2 ∩ Geometry.planarLineCarrier q'.1 q'.2 :=
        ⟨(Geometry.planarLineCarrier_eq_range q.1 q.2).symm ▸ ⟨v₁, rfl⟩,
          Geometry.mem_planarLineCarrier_iff.mpr hv₁.2.1⟩
      have hz2 : Geometry.planarLineParam q.1 q.2 v₂ ∈
          Geometry.planarLineCarrier q.1 q.2 ∩ Geometry.planarLineCarrier q'.1 q'.2 :=
        ⟨(Geometry.planarLineCarrier_eq_range q.1 q.2).symm ▸ ⟨v₂, rfl⟩,
          Geometry.mem_planarLineCarrier_iff.mpr hv₂.2.1⟩
      rw [planarLineCarrier_inter_eq_singleton hsin, mem_singleton_iff] at hz1 hz2
      exact (Geometry.isometry_planarLineParam q.1 q.2).injective (hz1.trans hz2.symm)
    exact hsubsing.measure_zero volume
  have hvol_eq : volume ((Geometry.planarLineParam q.1 q.2) ⁻¹' B) = volume S_self := by
    refine le_antisymm ?_ (measure_mono hsub1)
    calc
      volume ((Geometry.planarLineParam q.1 q.2) ⁻¹' B) ≤ volume (S_self ∪ S_other) :=
        measure_mono hsub2
      _ ≤ volume S_self + volume S_other := measure_union_le _ _
      _ = volume S_self := by rw [hother_null, add_zero]
  rw [hvol_eq]
  have hq1 : 1 ≤ μ_L {q} := hint.one_le_apply ((Measure.mem_positiveSingletons_iff _ _).mp hq_mem)
  let x_c := q.2 / cos q.1
  let y_c := q.2 / cos (q.1 - θ)
  let c₁ : ℝ := -q.2 * tan q.1
  let c₂ : ℝ := -q.2 * tan (q.1 - θ)
  let R₁ : ℝ := segBranchRadius t q.1 q.2
  let R₂ : ℝ := segBranchRadius t (q.1 - θ) q.2
  have hc₁_eq : (Geometry.planarLineParam q.1 q.2) ⁻¹' {z | |q.2| + |z 1| ≤ t * |cos q.1|} =
      if |x_c| ≤ t then Icc (c₁ - R₁) (c₁ + R₁) else ∅ := by
    simpa [x_c, c₁, R₁] using
      planarLineParam_preimage_rot_band 0 q.1 q.2 t (by simpa using hq_cos1)
  have hc₂_eq : (Geometry.planarLineParam q.1 q.2) ⁻¹'
      {z | |q.2| + |-(z 0) * sin θ + z 1 * cos θ| ≤ t * |cos (q.1 - θ)|} =
      if |y_c| ≤ t then Icc (c₂ - R₂) (c₂ + R₂) else ∅ :=
    planarLineParam_preimage_rot_band θ q.1 q.2 t hq_cos2
  have hS_self_eq : S_self =
      (if |x_c| ≤ t then Icc (c₁ - R₁) (c₁ + R₁) else ∅) ∪
      (if |y_c| ≤ t then Icc (c₂ - R₂) (c₂ + R₂) else ∅) := by
    rw [← hc₁_eq, ← hc₂_eq]
    ext v
    simp only [S_self, mem_ofPred_eq, mem_union, mem_preimage]
    constructor
    · rintro ⟨_, _, _, hdisj, _⟩
      exact hdisj
    · rintro (hx | hy)
      · have hqK : q ∈ singleTurnBox t := by
          refine mem_singleTurnBox_iff.mpr ⟨⟨hq_angle.1, le_of_lt hq_angle.2⟩, abs_le.mp ?_⟩
          have h1 : |q.2| ≤ t * |cos q.1| := by
            linarith [hx, abs_nonneg ((Geometry.planarLineParam q.1 q.2 v) 1)]
          exact h1.trans (mul_le_of_le_one_right ht (abs_cos_le_one q.1))
        have hlin : (Geometry.planarLineParam q.1 q.2 v) 0 * cos q.1 +
            (Geometry.planarLineParam q.1 q.2 v) 1 * sin q.1 = q.2 :=
          Geometry.mem_planarLineCarrier_iff.mp
            ((Geometry.planarLineCarrier_eq_range q.1 q.2).symm ▸ ⟨v, rfl⟩)
        exact ⟨hqK, hq1, hlin, Or.inl hx, norm_planarLineParam_le_of_rel_x ht hq_cos1 hx⟩
      · have hqK : q ∈ singleTurnBox t := by
          refine mem_singleTurnBox_iff.mpr ⟨⟨hq_angle.1, le_of_lt hq_angle.2⟩, abs_le.mp ?_⟩
          have h1 : |q.2| ≤ t * |cos (q.1 - θ)| := by
            linarith [hy, abs_nonneg (-(Geometry.planarLineParam q.1 q.2 v) 0 * sin θ +
              (Geometry.planarLineParam q.1 q.2 v) 1 * cos θ)]
          exact h1.trans (mul_le_of_le_one_right ht (abs_cos_le_one _))
        have hlin : (Geometry.planarLineParam q.1 q.2 v) 0 * cos q.1 +
            (Geometry.planarLineParam q.1 q.2 v) 1 * sin q.1 = q.2 :=
          Geometry.mem_planarLineCarrier_iff.mp
            ((Geometry.planarLineCarrier_eq_range q.1 q.2).symm ▸ ⟨v, rfl⟩)
        exact ⟨hqK, hq1, hlin, Or.inr hy,
          norm_planarLineParam_le_of_rel_rot ht hq_cos2 hy⟩
  have hdist_eq : dist (xAxisEmbed x_c) (yAxisEmbed θ y_c) = |c₁ - c₂| := by
    rw [← planarLineParam_at_neg_tan_x hq_cos1, ← planarLineParam_at_neg_tan_y hq_cos2]
    exact (Geometry.isometry_planarLineParam q.1 q.2).dist_eq c₁ c₂
  have htri_xy : abs (|x_c| - |y_c|) ≤ |c₁ - c₂| := by
    rw [← hdist_eq]
    have hx_norm : |x_c| = dist (xAxisEmbed x_c) (0 : EuclideanSpace ℝ (Fin 2)) := by
      rw [dist_comm, ← xAxisEmbed_zero, isometry_xAxisEmbed.dist_eq, Real.dist_eq, zero_sub,
        abs_neg]
    have hy_norm : |y_c| = dist (yAxisEmbed θ y_c) (0 : EuclideanSpace ℝ (Fin 2)) := by
      rw [dist_comm, ← yAxisEmbed_zero θ, (isometry_yAxisEmbed θ).dist_eq, Real.dist_eq, zero_sub,
        abs_neg]
    rw [hx_norm, hy_norm]
    exact abs_dist_sub_le (xAxisEmbed x_c) (yAxisEmbed θ y_c) 0
  rw [exactSpatialVoidLength_def]
  dsimp only
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_or.mpr ⟨hq_cos1, hq_cos2⟩))]
  change volume S_self = ENNReal.ofReal (min (2 * R₁ + 2 * R₂)
    (R₁ + R₂ + dist (xAxisEmbed x_c) (yAxisEmbed θ y_c)))
  rw [hS_self_eq, hdist_eq]
  by_cases hx : |x_c| ≤ t <;> by_cases hy : |y_c| ≤ t
  · simp only [hx, hy, ↓reduceIte]
    have hR1_eq : R₁ = t - |x_c| := by
      dsimp [R₁, x_c]
      rw [segBranchRadius_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hq_cos1),
        max_eq_right (sub_nonneg.mpr hx)]
    have hR2_eq : R₂ = t - |y_c| := by
      dsimp [R₂, y_c]
      rw [segBranchRadius_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hq_cos2),
        max_eq_right (sub_nonneg.mpr hy)]
    have htri : |R₁ - R₂| ≤ |c₁ - c₂| := by
      rw [hR1_eq, hR2_eq, show (t - |x_c|) - (t - |y_c|) = -(|x_c| - |y_c|) by ring, abs_neg]
      exact htri_xy
    exact volume_union_Icc_symm (segBranchRadius_nonneg _ _ _) (segBranchRadius_nonneg _ _ _) htri
  · simp only [hx, hy, ↓reduceIte, union_empty, Real.volume_Icc]
    have hR1_nn : 0 ≤ R₁ := segBranchRadius_nonneg _ _ _
    have hR2_zero : R₂ = 0 := by
      dsimp [R₂, y_c]; rw [segBranchRadius_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hq_cos2)]
      exact max_eq_left (sub_nonpos.mpr (not_le.mp hy).le)
    have hR1_eq : R₁ = t - |x_c| := by
      dsimp [R₁, x_c]
      rw [segBranchRadius_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hq_cos1),
        max_eq_right (sub_nonneg.mpr hx)]
    have hlt_c : R₁ < |c₁ - c₂| := by
      have h1 : |y_c| - |x_c| ≤ |c₁ - c₂| := by
        linarith [neg_le_abs (|x_c| - |y_c|), htri_xy]
      linarith [not_le.mp hy]
    rw [hR2_zero, show (c₁ + R₁) - (c₁ - R₁) = 2 * R₁ by ring, min_eq_left (by linarith),
      mul_zero, add_zero]
  · simp only [hx, hy, ↓reduceIte, empty_union, Real.volume_Icc]
    have hR2_nn : 0 ≤ R₂ := segBranchRadius_nonneg _ _ _
    have hR1_zero : R₁ = 0 := by
      dsimp [R₁, x_c]; rw [segBranchRadius_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hq_cos1)]
      exact max_eq_left (sub_nonpos.mpr (not_le.mp hx).le)
    have hR2_eq : R₂ = t - |y_c| := by
      dsimp [R₂, y_c]
      rw [segBranchRadius_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hq_cos2),
        max_eq_right (sub_nonneg.mpr hy)]
    have hlt_c : R₂ < |c₁ - c₂| := by
      have h1 : |x_c| - |y_c| ≤ |c₁ - c₂| := le_trans (le_abs_self _) htri_xy
      linarith [not_le.mp hx]
    rw [hR1_zero, show (c₂ + R₂) - (c₂ - R₂) = 2 * R₂ by ring, min_eq_left (by linarith),
      mul_zero, zero_add]
  · simp only [hx, hy, ↓reduceIte, union_empty, measure_empty]
    have hR1_zero : R₁ = 0 := by
      dsimp [R₁, x_c]; rw [segBranchRadius_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hq_cos1)]
      exact max_eq_left (sub_nonpos.mpr (not_le.mp hx).le)
    have hR2_zero : R₂ = 0 := by
      dsimp [R₂, y_c]; rw [segBranchRadius_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hq_cos2)]
      exact max_eq_left (sub_nonpos.mpr (not_le.mp hy).le)
    rw [hR1_zero, hR2_zero, mul_zero, add_zero, zero_add,
      min_eq_left (abs_nonneg _), ENNReal.ofReal_zero]

/-! ## Measurability Witnesses for Fixed and Random Intersection Angles -/

/-- Fixed-angle measurable witness for `intersectionBranchReachableSet t θ (Φ_L ω)`. -/
theorem exists_intersectionBranchWitness {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam : ℝ} {Φ_L : Ω → Measure (ℝ × ℝ)}
    (hPLP : IsPlanarPoissonLineProcess P Φ_L lam) (mu t θ : ℝ) :
    ∃ E : Set (Measure (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)),
      MeasurableSet E ∧
      E ⊆ univ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) t ∧
      (∀ᵐ ω ∂P, plcpDirectedMeasure mu (Φ_L ω)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) t) < ∞) ∧
      (∀ᵐ ω ∂P, Φ_L ω (singleTurnBox t) < ∞) ∧
      (∀ᵐ ω ∂P, intersectionBranchReachableSet t θ (Φ_L ω) = {z | (Φ_L ω, z) ∈ E}) := by
  obtain ⟨E_raw, hE_raw, hE_iff⟩ :=
    exists_measurableSet_compactClosedWitness (isCompact_singleTurnBox t)
      (isClosed_intersectionBranchRel t θ)
  let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) t
  have hB : MeasurableSet B := measurableSet_closedBall
  let E := E_raw ∩ (univ ×ˢ B)
  have hE : MeasurableSet E := hE_raw.inter (MeasurableSet.univ.prod hB)
  have hEB : E ⊆ univ ×ˢ B := inter_subset_right
  have hfin_B : ∀ᵐ ω ∂P, plcpDirectedMeasure mu (Φ_L ω) B < ∞ :=
    plcpDirectedMeasure_closedBall_lt_top mu hPLP t
  have hfin_box : ∀ᵐ ω ∂P, Φ_L ω (singleTurnBox t) < ∞ := by
    obtain ⟨n, hn⟩ := exists_nat_ge t
    filter_upwards [hPLP.ae_isSimple_full] with ω hω
    have hsub : singleTurnBox t ⊆ Icc 0 π ×ˢ Icc (-(n : ℝ)) n := by
      rw [singleTurnBox_def]
      exact prod_mono le_rfl (Icc_subset_Icc (by linarith) hn)
    exact (measure_mono hsub).trans_lt (hω.2.2.2.2.2 n)
  have hae_set : ∀ᵐ ω ∂P,
      intersectionBranchReachableSet t θ (Φ_L ω) = {z | (Φ_L ω, z) ∈ E} := by
    filter_upwards [hfin_box] with ω hω
    ext z
    constructor
    · intro hz
      refine ⟨(hE_iff (Φ_L ω) z hω).mpr hz, ?_⟩
      exact ⟨mem_univ _, intersectionBranchReachableSet_subset_closedBall t θ (Φ_L ω) hz⟩
    · rintro ⟨hz1, _⟩
      exact (hE_iff (Φ_L ω) z hω).mp hz1
  exact ⟨E, hE, hEB, hfin_B, hfin_box, hae_set⟩

/-- Jointly measurable void-event set in `(θ, (Φ_x, Φ_y, Φ_L, Φ_branches))` enabling Fubini
integration over the random intersection angle $\Theta$ in Theorem 4.2. -/
theorem exists_jointVoidMeasurableSet {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam mu t : ℝ} {Θ : Ω → ℝ}
    {Φ_L : Ω → Measure (ℝ × ℝ)} {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {Φ_x Φ_y : Ω → Measure ℝ}
    (h : IsRandomAngleTypicalIntersectionPLCP P lam mu Θ Φ_L Φ_branches Φ_x Φ_y) :
    ∃ S_joint : Set (ℝ × (Measure ℝ × Measure ℝ × Measure (ℝ × ℝ) ×
        Measure (EuclideanSpace ℝ (Fin 2)))),
      MeasurableSet S_joint ∧
      (({ω | Φ_x ω (Icc (-t) t) = 0} ∩ {ω | Φ_y ω (Icc (-t) t) = 0} ∩
          {ω | Φ_branches ω (intersectionBranchReachableSet t (Θ ω) (Φ_L ω)) = 0} : Set Ω) =ᵐ[P]
        (fun ω ↦ (Θ ω, (Φ_x ω, Φ_y ω, Φ_L ω, Φ_branches ω))) ⁻¹' S_joint) ∧
      (∀ θ : ℝ,
        ({ω | Φ_x ω (Icc (-t) t) = 0} ∩ {ω | Φ_y ω (Icc (-t) t) = 0} ∩
          {ω | Φ_branches ω (intersectionBranchReachableSet t θ (Φ_L ω)) = 0} : Set Ω) =ᵐ[P]
        (fun ω ↦ (Φ_x ω, Φ_y ω, Φ_L ω, Φ_branches ω)) ⁻¹' (Prod.mk θ ⁻¹' S_joint)) := by
  let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) t
  have hB : MeasurableSet B := measurableSet_closedBall
  obtain ⟨E_raw, hE_raw, hE_iff⟩ :=
    exists_measurableSet_compactClosedWitness (isCompact_singleTurnBox t)
      (isClosed_intersectionBranchRel_joint t)
  let swap : (ℝ × Measure (ℝ × ℝ)) × EuclideanSpace ℝ (Fin 2) →
      Measure (ℝ × ℝ) × (ℝ × EuclideanSpace ℝ (Fin 2)) :=
    fun p ↦ (p.1.2, (p.1.1, p.2))
  have hswap_meas : Measurable swap :=
    (measurable_snd.comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  let E : Set ((ℝ × Measure (ℝ × ℝ)) × EuclideanSpace ℝ (Fin 2)) :=
    (swap ⁻¹' E_raw) ∩ (univ ×ˢ B)
  have hE : MeasurableSet E := (hswap_meas hE_raw).inter (MeasurableSet.univ.prod hB)
  have hEx (p : ℝ × Measure (ℝ × ℝ)) : {z | (p, z) ∈ E} ⊆ B := fun _ hz ↦ hz.2.2
  have hEx_meas (p : ℝ × Measure (ℝ × ℝ)) : MeasurableSet {z | (p, z) ∈ E} :=
    measurable_prodMk_left hE
  let evalB (p : (ℝ × Measure (ℝ × ℝ)) × Measure (EuclideanSpace ℝ (Fin 2))) : ℝ≥0∞ :=
    if p.2.restrict B univ < ∞ then (p.2.restrict B) {z | (p.1, z) ∈ E} else 0
  have hm_eval : Measurable evalB :=
    (measurable_finEval_set E hE).comp
      (measurable_fst.prodMk ((Measure.measurable_restrict_const hB).comp measurable_snd))
  let Y := Measure ℝ × Measure ℝ × Measure (ℝ × ℝ) × Measure (EuclideanSpace ℝ (Fin 2))
  let S_joint : Set (ℝ × Y) :=
    {p : ℝ × Y | p.2.1 (Icc (-t) t) = 0 ∧ p.2.2.1 (Icc (-t) t) = 0 ∧
      evalB ((p.1, p.2.2.2.1), p.2.2.2.2) = 0}
  have hS_meas : MeasurableSet S_joint := by
    have hm1 : MeasurableSet {p : ℝ × Y | p.2.1 (Icc (-t) t) = 0} :=
      ((Measure.measurable_coe measurableSet_Icc).comp (measurable_fst.comp measurable_snd))
        (measurableSet_singleton 0)
    have hm2 : MeasurableSet {p : ℝ × Y | p.2.2.1 (Icc (-t) t) = 0} :=
      ((Measure.measurable_coe measurableSet_Icc).comp
        (measurable_fst.comp (measurable_snd.comp measurable_snd)))
        (measurableSet_singleton 0)
    have hm3 : MeasurableSet {p : ℝ × Y | evalB ((p.1, p.2.2.2.1), p.2.2.2.2) = 0} := by
      have harg : Measurable fun p : ℝ × Y ↦ ((p.1, p.2.2.2.1), p.2.2.2.2) :=
        (measurable_fst.prodMk
          (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))).prodMk
          (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
      exact (hm_eval.comp harg) (measurableSet_singleton 0)
    exact hm1.inter (hm2.inter hm3)
  have hfin_box : ∀ᵐ ω ∂P, Φ_L ω (singleTurnBox t) < ∞ := by
    obtain ⟨n, hn⟩ := exists_nat_ge t
    filter_upwards [h.isPlanarPoissonLineProcess.ae_isSimple_full] with ω hω
    have hsub : singleTurnBox t ⊆ Icc 0 π ×ˢ Icc (-(n : ℝ)) n := by
      rw [singleTurnBox_def]
      exact prod_mono le_rfl (Icc_subset_Icc (by linarith) hn)
    exact (measure_mono hsub).trans_lt (hω.2.2.2.2.2 n)
  have hfin_B : ∀ᵐ ω ∂P, plcpDirectedMeasure mu (Φ_L ω) B < ∞ :=
    plcpDirectedMeasure_closedBall_lt_top mu h.isPlanarPoissonLineProcess t
  have hNB_lt : ∀ᵐ ω ∂P, Φ_branches ω B < ∞ := by
    have hlt := (h.isDirectedPoisson.isCoxProcess.restrict hB).ae_lt_top .univ (by
      filter_upwards [hfin_B] with ω hω
      simpa [Measure.restrict_apply_univ] using hω)
    filter_upwards [hlt] with ω hω
    simpa [Measure.restrict_apply_univ] using hω
  have hset_eq : ∀ {ω : Ω} (θ : ℝ), Φ_L ω (singleTurnBox t) < ∞ →
      intersectionBranchReachableSet t θ (Φ_L ω) = {z | ((θ, Φ_L ω), z) ∈ E} := by
    intro ω θ hω
    ext z
    constructor
    · intro hz
      refine ⟨(hE_iff (Φ_L ω) (θ, z) hω).mpr hz, ?_⟩
      exact ⟨mem_univ _, intersectionBranchReachableSet_subset_closedBall t θ (Φ_L ω) hz⟩
    · rintro ⟨hz1, _⟩
      exact (hE_iff (Φ_L ω) (θ, z) hω).mp hz1
  refine ⟨S_joint, hS_meas, ?_, fun θ ↦ ?_⟩
  · filter_upwards [hfin_box, hNB_lt] with ω hω_box hω_B
    have hω' : (Φ_branches ω).restrict B univ < ∞ := by
      simpa [Measure.restrict_apply_univ] using hω_B
    have hev : evalB ((Θ ω, Φ_L ω), Φ_branches ω) =
        Φ_branches ω (intersectionBranchReachableSet t (Θ ω) (Φ_L ω)) := by
      simp only [evalB, hω', ↓reduceIte, Measure.restrict_apply (hEx_meas (Θ ω, Φ_L ω)),
        inter_eq_left.mpr (hEx (Θ ω, Φ_L ω)), hset_eq (Θ ω) hω_box]
    change ((Φ_x ω (Icc (-t) t) = 0 ∧ Φ_y ω (Icc (-t) t) = 0) ∧
        Φ_branches ω (intersectionBranchReachableSet t (Θ ω) (Φ_L ω)) = 0) ↔
      (Φ_x ω (Icc (-t) t) = 0 ∧ Φ_y ω (Icc (-t) t) = 0 ∧
        evalB ((Θ ω, Φ_L ω), Φ_branches ω) = 0)
    rw [hev, and_assoc]
  · filter_upwards [hfin_box, hNB_lt] with ω hω_box hω_B
    have hω' : (Φ_branches ω).restrict B univ < ∞ := by
      simpa [Measure.restrict_apply_univ] using hω_B
    have hev : evalB ((θ, Φ_L ω), Φ_branches ω) =
        Φ_branches ω (intersectionBranchReachableSet t θ (Φ_L ω)) := by
      simp only [evalB, hω', ↓reduceIte, Measure.restrict_apply (hEx_meas (θ, Φ_L ω)),
        inter_eq_left.mpr (hEx (θ, Φ_L ω)), hset_eq θ hω_box]
    change ((Φ_x ω (Icc (-t) t) = 0 ∧ Φ_y ω (Icc (-t) t) = 0) ∧
        Φ_branches ω (intersectionBranchReachableSet t θ (Φ_L ω)) = 0) ↔
      (Φ_x ω (Icc (-t) t) = 0 ∧ Φ_y ω (Icc (-t) t) = 0 ∧
        evalB ((θ, Φ_L ω), Φ_branches ω) = 0)
    rw [hev, and_assoc]

end Papers.arxiv_2411_16441
