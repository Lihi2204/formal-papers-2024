module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ionel-Dumitrel Ghiba, Franz Gmeineder,
   Sebastian Holthausen, Robert J. Martin, Patrizio Neff, "The Biot stress -- right stretch
   relation for the compressible Neo-Hooke-Ciarlet-Geymonat model and Rivlin's cube problem",
   arXiv:2408.03821v1, https://arxiv.org/abs/2408.03821. Original paper Copyright © 2024
   Ionel-Dumitrel Ghiba, Franz Gmeineder, Sebastian Holthausen, Robert J. Martin, Patrizio Neff,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md.
-/

public import Papers.arxiv_2408_03821.RivlinRadial

import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Local Strong Monotonicity and Energetic Stability Along the Radial Branch

Formalization of the local strong monotonicity characterization (Sections 5 and 6.1) and the
second-variation energetic stability analysis (Sections 3.3 and 6.1) along the radial solution
branch `U = β • 1` of the compressible Neo-Hooke-Ciarlet-Geymonat model from
`arXiv:2408.03821v1`:

1. **Local strong monotonicity along the radial branch**:
   iff characterization of local strong vector monotonicity of `cgPrincipalBiot M` at
   `![β, β, β]` and local strong Hilbert monotonicity of `cgBiotStress M` at `β • 1` via
   `β < critRadialStretch M`, together with local uniqueness of positive definite solutions near
   subcritical radial solutions.
2. **Second variation and radial energetic stability**:
   exact nine-dimensional orthogonal decomposition of the second directional variation
   `secondVar (cgEnergy M) (β • 1) H` into skew-symmetric, deviatoric-symmetric, and volumetric
   parts, proving nonnegativity for all `H : Matrix (Fin 3) (Fin 3) ℝ` iff
   `1 ≤ β ∧ β ≤ critRadialStretch M`, as well as equivalence with the radial principal-stretch
   stability inequalities.

## Main declarations

- `Papers.«arxiv-2408.03821».IsLocallyStronglyMonotoneAt`,
  `Papers.«arxiv-2408.03821».IsLocallyStronglyVecMonotoneAt`,
  `Papers.«arxiv-2408.03821».IsLocallyStronglyMonotoneAt.exists_ball_unique`,
  `Papers.«arxiv-2408.03821».isLocallyStronglyVecMonotoneAt_cgPrincipalBiot_radial_iff`,
  `Papers.«arxiv-2408.03821».isLocallyStronglyMonotoneAt_cgBiotStress_radial_iff`.
- `Papers.«arxiv-2408.03821».secondVar`,
  `Papers.«arxiv-2408.03821».hasDerivAt_deriv_cgEnergy_radial`,
  `Papers.«arxiv-2408.03821».secondVar_cgEnergy_radial_eq`,
  `Papers.«arxiv-2408.03821».energeticStability_cgEnergy_radial_iff`,
  `Papers.«arxiv-2408.03821».principalStretchStability_radial_iff`.

## Source correspondence

- `main-file2.tex` (`arXiv:2408.03821v1`):
  - Section 3.3 (`\label{ssc1}`, `\label{staine1}`): second-variation energetic stability.
  - Section 5 (`\label{Tbiot12}`): local strong Hilbert monotonicity and local uniqueness.
  - Section 6.1 (`\label{bneg}`): loss of local strong monotonicity at `λ*` and radial energetic
    stability interval `1 ≤ λ₁ ≤ λ*`.

## Formalization notes

None in this module (the radial stability interval `1 ≤ λ₁ ≤ λ*` in Eq. (1951) is verified; note
that the prose summary in Section 6.2 line 2180 reverses the inequality signs as `1 ≥ λ₁ ≥ λ*`).
-/

@[expose] public section

namespace Papers.arxiv_2408_03821

open Filter Matrix Set Topology
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### Section 1: Local Strong Monotonicity Along the Radial Branch -/

section LocalStrongMonotonicity

/-- Local strong Hilbert monotonicity of a tensor map `Φ` at `U ∈ Sym++(3)`: there exist `c > 0`
and `ε > 0` such that `c * ‖V - U‖ ^ 2 < ⟪Φ V - Φ U, V - U⟫_ℝ` for all `V.PosDef` with `V ≠ U` and
`‖V - U‖ < ε`. -/
def IsLocallyStronglyMonotoneAt
    (Φ : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (U : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∃ c > 0, ∃ ε > 0, ∀ V : Matrix (Fin 3) (Fin 3) ℝ,
    V.PosDef → V ≠ U → ‖V - U‖ < ε → c * ‖V - U‖ ^ 2 < ⟪Φ V - Φ U, V - U⟫_ℝ

theorem isLocallyStronglyMonotoneAt_def
    (Φ : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (U : Matrix (Fin 3) (Fin 3) ℝ) :
    IsLocallyStronglyMonotoneAt Φ U =
      (∃ c > 0, ∃ ε > 0, ∀ V : Matrix (Fin 3) (Fin 3) ℝ,
        V.PosDef → V ≠ U → ‖V - U‖ < ε → c * ‖V - U‖ ^ 2 < ⟪Φ V - Φ U, V - U⟫_ℝ) := rfl

@[simp, grind =]
theorem isLocallyStronglyMonotoneAt_iff
    {Φ : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {U : Matrix (Fin 3) (Fin 3) ℝ} :
    IsLocallyStronglyMonotoneAt Φ U ↔
      ∃ c > 0, ∃ ε > 0, ∀ V : Matrix (Fin 3) (Fin 3) ℝ,
        V.PosDef → V ≠ U → ‖V - U‖ < ε → c * ‖V - U‖ ^ 2 < ⟪Φ V - Φ U, V - U⟫_ℝ := Iff.rfl

/-- Local strong vector monotonicity of `f : (Fin 3 → ℝ) → (Fin 3 → ℝ)` at `v ∈ ℝ₊³` with respect
to the Euclidean dot product `w ⬝ᵥ w = ∑ i, (w i) ^ 2`. -/
def IsLocallyStronglyVecMonotoneAt (f : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (v : Fin 3 → ℝ) : Prop :=
  ∃ c > 0, ∃ ε > 0, ∀ w : Fin 3 → ℝ,
    (∀ i, 0 < w i) → w ≠ v → ‖w - v‖ < ε → c * ((w - v) ⬝ᵥ (w - v)) < (f w - f v) ⬝ᵥ (w - v)

theorem isLocallyStronglyVecMonotoneAt_def (f : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (v : Fin 3 → ℝ) :
    IsLocallyStronglyVecMonotoneAt f v =
      (∃ c > 0, ∃ ε > 0, ∀ w : Fin 3 → ℝ,
        (∀ i, 0 < w i) → w ≠ v → ‖w - v‖ < ε →
          c * ((w - v) ⬝ᵥ (w - v)) < (f w - f v) ⬝ᵥ (w - v)) := rfl

@[simp, grind =]
theorem isLocallyStronglyVecMonotoneAt_iff {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {v : Fin 3 → ℝ} :
    IsLocallyStronglyVecMonotoneAt f v ↔
      ∃ c > 0, ∃ ε > 0, ∀ w : Fin 3 → ℝ,
        (∀ i, 0 < w i) → w ≠ v → ‖w - v‖ < ε →
          c * ((w - v) ⬝ᵥ (w - v)) < (f w - f v) ⬝ᵥ (w - v) := Iff.rfl

/-- Local strong Hilbert monotonicity at `U` implies local uniqueness of positive definite
solutions to `Φ V = Φ U`. -/
theorem IsLocallyStronglyMonotoneAt.exists_ball_unique
    {Φ : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {U : Matrix (Fin 3) (Fin 3) ℝ} (hmono : IsLocallyStronglyMonotoneAt Φ U) :
    ∃ ε > 0, ∀ V : Matrix (Fin 3) (Fin 3) ℝ, V.PosDef → ‖V - U‖ < ε → Φ V = Φ U → V = U := by
  obtain ⟨c, _, ε, hε, hbound⟩ := hmono
  refine ⟨ε, hε, fun V hV hdist heq ↦ ?_⟩
  refine eq_of_local_strict_hilbertMonotone (ε := ε)
    (fun W hW hd hne ↦ lt_of_le_of_lt (by positivity) (hbound W hW hne hd)) hV hdist heq

/-- A nonzero vector `h : Fin 3 → ℝ` has strictly positive Euclidean dot square `0 < h ⬝ᵥ h`. -/
lemma dotProduct_self_fin3_pos_of_ne_zero {h : Fin 3 → ℝ} (hh : h ≠ 0) :
    0 < h ⬝ᵥ h := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hh
  exact Finset.sum_pos' (fun k _ ↦ mul_self_nonneg (h k))
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

/-- The sup-norm squared on `Fin 3 → ℝ` is bounded above by the Euclidean dot square. -/
lemma norm_sq_le_dotProduct_self_fin3 (h : Fin 3 → ℝ) :
    ‖h‖ ^ 2 ≤ h ⬝ᵥ h := by
  have hle : ‖h‖ ≤ Real.sqrt (h ⬝ᵥ h) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt <| by
      simpa only [dotProduct, sq] using
        Finset.single_le_sum (fun k _ ↦ sq_nonneg (h k)) (Finset.mem_univ i)
  calc ‖h‖ ^ 2 ≤ (Real.sqrt (h ⬝ᵥ h)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg h) hle 2
    _ = h ⬝ᵥ h := Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (h k))

/-- Cauchy–Schwarz bound comparing `|r ⬝ᵥ h|` with the sup-norm of `r` and Euclidean norm of `h`
on `Fin 3 → ℝ`. -/
lemma dotProduct_le_three_mul_norm_mul_dotProduct (r h : Fin 3 → ℝ) :
    |r ⬝ᵥ h| ≤ 3 * ‖r‖ * Real.sqrt (h ⬝ᵥ h) := by
  have h1 : |r ⬝ᵥ h| ≤ ∑ i : Fin 3, |r i| * |h i| := by
    simpa only [dotProduct, abs_mul] using
      Finset.abs_sum_le_sum_abs (fun i : Fin 3 ↦ r i * h i) Finset.univ
  have h2 : ∀ i : Fin 3, |r i| ≤ ‖r‖ := fun i ↦ by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm r i
  have h3 : ∀ i : Fin 3, |h i| ≤ Real.sqrt (h ⬝ᵥ h) := fun i ↦ by
    rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    simpa only [dotProduct, sq] using
      Finset.single_le_sum (fun k _ ↦ sq_nonneg (h k)) (Finset.mem_univ i)
  have hsum : ∑ i : Fin 3, |r i| * |h i| ≤ ∑ _i : Fin 3, ‖r‖ * Real.sqrt (h ⬝ᵥ h) :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul (h2 i) (h3 i) (abs_nonneg _) (norm_nonneg r)
  simpa only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_assoc] using
    h1.trans hsum

private lemma cgPrincipalBiotJac_radial_quad_lower {M : ℝ} {β : ℝ} (hβ : 0 < β)
    (x : Fin 3 → ℝ) :
    min (critPoly M (β ^ 2) / (6 * β ^ 2))
        ((5 * (3 * M - 2) * β ^ 6 + 6 * β ^ 2 + 4 + 3 * M) / (6 * β ^ 2)) * (x ⬝ᵥ x) ≤
      x ⬝ᵥ (cgPrincipalBiotJac M ![β, β, β] *ᵥ x) := by
  set a := critPoly M (β ^ 2) / (6 * β ^ 2)
  set b := (5 * (3 * M - 2) * β ^ 6 + 6 * β ^ 2 + 4 + 3 * M) / (6 * β ^ 2)
  have hid : x ⬝ᵥ (cgPrincipalBiotJac M ![β, β, β] *ᵥ x) =
      a * (((x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 + (x 2 - x 0) ^ 2) / 3) +
        b * ((x 0 + x 1 + x 2) ^ 2 / 3) := by
    simp only [a, b, dotProduct, mulVec, Fin.sum_univ_three, cgPrincipalBiotJac_def,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, critPoly_def]
    field_simp [hβ.ne']
    ring
  have hnorm_id : x ⬝ᵥ x =
      ((x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 + (x 2 - x 0) ^ 2) / 3 +
        (x 0 + x 1 + x 2) ^ 2 / 3 := by
    simp only [dotProduct, Fin.sum_univ_three]; ring
  have hd1 : 0 ≤ ((x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 + (x 2 - x 0) ^ 2) / 3 := by positivity
  have hd2 : 0 ≤ (x 0 + x 1 + x 2) ^ 2 / 3 := by positivity
  rw [hid, hnorm_id, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left a b) hd1)
    (mul_le_mul_of_nonneg_right (min_le_right a b) hd2)

/-- **Iff characterization of local strong vector monotonicity of `cgPrincipalBiot M` along the
radial ray**: for `M > 2 / 3` and `β > 0`, `cgPrincipalBiot M` is locally strongly monotone at
`![β, β, β]` if and only if `β < critRadialStretch M`. -/
theorem isLocallyStronglyVecMonotoneAt_cgPrincipalBiot_radial_iff {M : ℝ} (hM : 2 / 3 < M)
    {β : ℝ} (hβ : 0 < β) :
    IsLocallyStronglyVecMonotoneAt (cgPrincipalBiot M) ![β, β, β] ↔ β < critRadialStretch M := by
  set v₀ : Fin 3 → ℝ := ![β, β, β]
  have hv₀ : ∀ i : Fin 3, 0 < v₀ i := fun i ↦ by fin_cases i <;> exact hβ
  constructor
  · rintro ⟨c, hc, ε, hε, hbound⟩
    by_contra hge
    push Not at hge
    let dir : Fin 3 → ℝ := ![1, -1, 0]
    have hfd_at : HasFDerivAt (cgPrincipalBiot M)
        (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (cgPrincipalBiotJac M v₀)))
        (v₀ + (0 : ℝ) • dir) := by
      simpa only [zero_smul, add_zero] using hasFDerivAt_cgPrincipalBiot M hv₀
    have hfd := hfd_at.comp_hasDerivAt 0
      (show HasDerivAt (fun t : ℝ ↦ v₀ + t • dir) dir 0 by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const dir).const_add v₀)
    have hslope := hasDerivAt_iff_tendsto_slope.mp hfd
    have hlim_val : (LinearMap.toContinuousLinearMap
        (Matrix.mulVecLin (cgPrincipalBiotJac M v₀)) dir) ⬝ᵥ dir =
        critPoly M (β ^ 2) / (3 * β ^ 2) := by
      simp only [v₀, dir, LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, dotProduct,
        mulVec, Fin.sum_univ_three, cgPrincipalBiotJac_def, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, critPoly_def]
      field_simp [hβ.ne']
      ring
    have hcp_le : critPoly M (β ^ 2) ≤ 0 := by
      rcases eq_or_lt_of_le hge with rfl | hgt
      · exact (critPoly_critRadialStretch_sq hM).le
      · exact ((critPoly_sq_neg_iff hM hβ).mpr hgt).le
    have hlim_nonpos : (LinearMap.toContinuousLinearMap
        (Matrix.mulVecLin (cgPrincipalBiotJac M v₀)) dir) ⬝ᵥ dir ≤ 0 := by
      rw [hlim_val]; exact div_nonpos_of_nonpos_of_nonneg hcp_le (by positivity)
    let dotDir : (Fin 3 → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun u ↦ u ⬝ᵥ dir
        map_add' := fun a b ↦ add_dotProduct a b dir
        map_smul' := fun r a ↦ smul_dotProduct r a dir }
    have htend : Tendsto (fun t : ℝ ↦
        (t⁻¹ • (cgPrincipalBiot M (v₀ + t • dir) - cgPrincipalBiot M v₀)) ⬝ᵥ dir)
        (𝓝[≠] 0) (𝓝 ((LinearMap.toContinuousLinearMap
          (Matrix.mulVecLin (cgPrincipalBiotJac M v₀)) dir) ⬝ᵥ dir)) := by
      have h1 := (dotDir.continuous.tendsto _).comp hslope
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      simp [dotDir, slope_def_module, zero_smul]
    have hev_lt : ∀ᶠ t : ℝ in 𝓝[≠] 0,
        (t⁻¹ • (cgPrincipalBiot M (v₀ + t • dir) - cgPrincipalBiot M v₀)) ⬝ᵥ dir < c :=
      htend.eventually (Iio_mem_nhds (hlim_nonpos.trans_lt hc))
    obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev_lt)
    set t := min (δ / 2) (min (β / 2) (ε / 2))
    have ht_pos : 0 < t := lt_min (half_pos hδ) (lt_min (half_pos hβ) (half_pos hε))
    have ht_δ : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    have ht_β : t < β := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hβ))
    have ht_ε : t < ε := (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hε))
    have hw_pos : ∀ i : Fin 3, 0 < (v₀ + t • dir) i := fun i ↦ by
      fin_cases i <;> simp [v₀, dir] <;> linarith
    have hw_ne : v₀ + t • dir ≠ v₀ := fun heq ↦ by
      have h0 := congrFun heq 0; simp [v₀, dir] at h0; linarith
    have hw_norm : ‖(v₀ + t • dir) - v₀‖ < ε := by
      rw [add_sub_cancel_left, pi_norm_lt_iff hε]
      intro i; fin_cases i <;> simp [dir, abs_of_pos ht_pos, ht_ε, hε]
    have hstrict := hbound (v₀ + t • dir) hw_pos hw_ne hw_norm
    have hq_lt := hδ_prop ht_δ ht_pos.ne'
    rw [add_sub_cancel_left] at hstrict
    have hdot_dir : (t • dir) ⬝ᵥ (t • dir) = 2 * t ^ 2 := by
      simp [dir, dotProduct, Fin.sum_univ_three]; ring
    have hdot_f : (cgPrincipalBiot M (v₀ + t • dir) - cgPrincipalBiot M v₀) ⬝ᵥ (t • dir) =
        t ^ 2 * ((t⁻¹ • (cgPrincipalBiot M (v₀ + t • dir) - cgPrincipalBiot M v₀)) ⬝ᵥ dir) := by
      rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      field_simp [ht_pos.ne']
    rw [hdot_dir, hdot_f] at hstrict
    nlinarith [sq_pos_of_pos ht_pos]
  · intro hlt
    have h3M : 0 < 3 * M - 2 := by linarith
    have h3M4 : 0 < 4 + 3 * M := by linarith
    have hcp : 0 < critPoly M (β ^ 2) := (critPoly_sq_pos_iff hM hβ).mpr hlt
    set μ₀ := min (critPoly M (β ^ 2) / (6 * β ^ 2))
      ((5 * (3 * M - 2) * β ^ 6 + 6 * β ^ 2 + 4 + 3 * M) / (6 * β ^ 2))
    have hμ₀ : 0 < μ₀ := lt_min (by positivity) (by positivity)
    have hfd := hasFDerivAt_cgPrincipalBiot M hv₀
    have ho := Asymptotics.isLittleO_iff.mp hfd.isLittleO (show 0 < μ₀ / 12 by positivity)
    obtain ⟨ε, hε, hε_prop⟩ := Metric.eventually_nhds_iff.mp ho
    refine ⟨μ₀ / 2, half_pos hμ₀, ε, hε, fun w _ hw_ne hw_dist ↦ ?_⟩
    set h := w - v₀
    have hh_ne : h ≠ 0 := sub_ne_zero.mpr hw_ne
    have hh_dot_pos : 0 < h ⬝ᵥ h := dotProduct_self_fin3_pos_of_ne_zero hh_ne
    have hrem_norm : ‖cgPrincipalBiot M w - cgPrincipalBiot M v₀ -
        (cgPrincipalBiotJac M v₀ *ᵥ h)‖ ≤ (μ₀ / 12) * ‖h‖ := by
      simpa only [LinearMap.coe_toContinuousLinearMap', mulVecLin_apply] using
        hε_prop (by simpa [dist_eq_norm] using hw_dist)
    set r := cgPrincipalBiot M w - cgPrincipalBiot M v₀ - (cgPrincipalBiotJac M v₀ *ᵥ h)
    have hrem_dot : |r ⬝ᵥ h| ≤ (μ₀ / 4) * (h ⬝ᵥ h) := by
      have h1 := dotProduct_le_three_mul_norm_mul_dotProduct r h
      have h2 : ‖h‖ ≤ Real.sqrt (h ⬝ᵥ h) :=
        Real.le_sqrt_of_sq_le (norm_sq_le_dotProduct_self_fin3 h)
      have h3 : 3 * ‖r‖ * Real.sqrt (h ⬝ᵥ h) ≤ 3 * ((μ₀ / 12) * ‖h‖) * Real.sqrt (h ⬝ᵥ h) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrem_norm (by norm_num))
          (Real.sqrt_nonneg _)
      have h4 : 3 * ((μ₀ / 12) * ‖h‖) * Real.sqrt (h ⬝ᵥ h) ≤
          3 * ((μ₀ / 12) * Real.sqrt (h ⬝ᵥ h)) * Real.sqrt (h ⬝ᵥ h) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) (by norm_num))
          (Real.sqrt_nonneg _)
      have h5 : 3 * ((μ₀ / 12) * Real.sqrt (h ⬝ᵥ h)) * Real.sqrt (h ⬝ᵥ h) =
          (μ₀ / 4) * (h ⬝ᵥ h) := by
        calc 3 * ((μ₀ / 12) * Real.sqrt (h ⬝ᵥ h)) * Real.sqrt (h ⬝ᵥ h)
            = (μ₀ / 4) * (Real.sqrt (h ⬝ᵥ h) * Real.sqrt (h ⬝ᵥ h)) := by ring
          _ = (μ₀ / 4) * (h ⬝ᵥ h) := by rw [Real.mul_self_sqrt hh_dot_pos.le]
      exact h1.trans (h3.trans (h4.trans_eq h5))
    have hquad := cgPrincipalBiotJac_radial_quad_lower (M := M) hβ h
    have hdecomp : (cgPrincipalBiot M w - cgPrincipalBiot M v₀) ⬝ᵥ h =
        h ⬝ᵥ (cgPrincipalBiotJac M v₀ *ᵥ h) + r ⬝ᵥ h := by
      have hw_diff : cgPrincipalBiot M w - cgPrincipalBiot M v₀ =
          (cgPrincipalBiotJac M v₀ *ᵥ h) + r := by simp [r]
      rw [hw_diff, add_dotProduct, dotProduct_comm (cgPrincipalBiotJac M v₀ *ᵥ h) h]
    have hneg_r : -(μ₀ / 4) * (h ⬝ᵥ h) ≤ r ⬝ᵥ h := by
      have := (abs_le.mp hrem_dot).1
      linarith
    rw [hdecomp]
    nlinarith

private lemma frobenius_inner_conj_orthogonal_fin3 {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    ⟪Qᵀ * A * Q, Qᵀ * B * Q⟫_ℝ = ⟪A, B⟫_ℝ := by
  have hQ_R : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hQ
  rw [frobenius_inner_eq_trace_conjTranspose_mul, frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial]
  have hprod : (Qᵀ * A * Q)ᵀ * (Qᵀ * B * Q) = Qᵀ * (Aᵀ * B) * Q := by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q Qᵀ, hQ_R, Matrix.one_mul]
  rw [hprod, trace_mul_cycle, hQ_R, Matrix.one_mul]

private lemma frobenius_norm_sq_conj_orthogonal_fin3 {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    ‖Qᵀ * A * Q‖ ^ 2 = ‖A‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_inner_conj_orthogonal_fin3 hQ,
    real_inner_self_eq_norm_sq]

private lemma frobenius_norm_sq_diagonal_fin3 (v : Fin 3 → ℝ) :
    ‖Matrix.diagonal v‖ ^ 2 = v ⬝ᵥ v := by
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
  simp only [Fin.sum_univ_three, diagonal_apply, dotProduct]
  norm_num

private lemma frobenius_inner_diagonal_fin3 (u v : Fin 3 → ℝ) :
    ⟪Matrix.diagonal u, Matrix.diagonal v⟫_ℝ = u ⬝ᵥ v := by
  rw [frobenius_real_inner_eq_sum_mul]
  simp only [Fin.sum_univ_three, diagonal_apply, dotProduct]
  norm_num

private lemma diagonal_fin3_const_eq_smul_one (β : ℝ) :
    Matrix.diagonal ![β, β, β] = β • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma diagonal_sub_fin3 (a b : Fin 3 → ℝ) :
    Matrix.diagonal a - Matrix.diagonal b = Matrix.diagonal (a - b) := by
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- **Iff characterization of local strong Hilbert monotonicity of `cgBiotStress M` along the
radial ray**: for `M > 2 / 3` and `β > 0`, `cgBiotStress M` is locally strongly Hilbert-monotone at
`β • 1` if and only if `β < critRadialStretch M`. -/
theorem isLocallyStronglyMonotoneAt_cgBiotStress_radial_iff {M : ℝ} (hM : 2 / 3 < M)
    {β : ℝ} (hβ : 0 < β) :
    IsLocallyStronglyMonotoneAt (cgBiotStress M) (β • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ↔
      β < critRadialStretch M := by
  rw [← isLocallyStronglyVecMonotoneAt_cgPrincipalBiot_radial_iff hM hβ]
  set v₀ : Fin 3 → ℝ := ![β, β, β]
  have hv₀ : ∀ i : Fin 3, 0 < v₀ i := fun i ↦ by fin_cases i <;> exact hβ
  constructor
  · rintro ⟨c, hc, ε, hε, hbound⟩
    refine ⟨c, hc, ε / 2, half_pos hε, fun w hw_pos hw_ne hw_dist ↦ ?_⟩
    set V := Matrix.diagonal w
    set U := β • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    have hU_eq : U = Matrix.diagonal v₀ := (diagonal_fin3_const_eq_smul_one β).symm
    have hV_pd : V.PosDef := Matrix.posDef_diagonal_iff.mpr hw_pos
    have hV_ne : V ≠ U := fun heq ↦ hw_ne <| funext fun i ↦ by
      have h0 := congrFun (congrFun (heq.trans hU_eq) i) i
      simpa only [V, diagonal_apply_eq] using h0
    have hdiff_eq : V - U = Matrix.diagonal (w - v₀) := by
      rw [hU_eq]; dsimp [V]; exact diagonal_sub_fin3 w v₀
    have hnorm_sq : ‖V - U‖ ^ 2 = (w - v₀) ⬝ᵥ (w - v₀) := by
      rw [hdiff_eq, frobenius_norm_sq_diagonal_fin3]
    have hnorm_le_sq : ‖V - U‖ ^ 2 ≤ 3 * ‖w - v₀‖ ^ 2 := by
      rw [hnorm_sq, dotProduct, Fin.sum_univ_three]
      have hb : ∀ i : Fin 3, (w - v₀) i ^ 2 ≤ ‖w - v₀‖ ^ 2 := fun i ↦ by
        rw [← sq_abs ((w - v₀) i)]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (w - v₀) i) 2
      linarith [hb 0, hb 1, hb 2]
    have hnorm_lt : ‖V - U‖ < ε := by
      have h3 : ‖V - U‖ ≤ 2 * ‖w - v₀‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow]
        linarith [sq_nonneg ‖w - v₀‖]
      linarith
    have hstrict := hbound V hV_pd hV_ne hnorm_lt
    have hinner_eq : ⟪cgBiotStress M V - cgBiotStress M U, V - U⟫_ℝ =
        (cgPrincipalBiot M w - cgPrincipalBiot M v₀) ⬝ᵥ (w - v₀) := by
      dsimp [V]
      rw [hU_eq, cgBiotStress_diagonal_eq M hw_pos, cgBiotStress_diagonal_eq M hv₀,
        diagonal_sub_fin3, diagonal_sub_fin3, frobenius_inner_diagonal_fin3]
    rwa [hnorm_sq, hinner_eq] at hstrict
  · rintro ⟨c, hc, ε, hε, hbound⟩
    refine ⟨c, hc, ε, hε, fun V hV_pd hV_ne hV_dist ↦ ?_⟩
    set hVH := hV_pd.isHermitian
    let Q : Matrix (Fin 3) (Fin 3) ℝ := (hVH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)ᵀ
    have hQ_R : Q * Qᵀ = 1 := by
      dsimp [Q]; rw [transpose_transpose]
      simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
        Matrix.mem_unitaryGroup_iff'.mp hVH.eigenvectorUnitary.prop
    have hQ_L : Qᵀ * Q = 1 := by
      dsimp [Q]; rw [transpose_transpose]
      simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
        Matrix.mem_unitaryGroup_iff.mp hVH.eigenvectorUnitary.prop
    have hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
      (Matrix.mem_orthogonalGroup_iff _ _).mpr hQ_R
    set μ := hVH.eigenvalues
    have hμ_pos : ∀ i : Fin 3, 0 < μ i := fun i ↦ hV_pd.eigenvalues_pos i
    have hV_spec : V = Qᵀ * Matrix.diagonal μ * Q := by
      simpa only [Q, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose,
        conjTranspose_eq_transpose_of_trivial, transpose_transpose, RCLike.ofReal_real_eq_id,
        Function.id_comp] using hVH.spectral_theorem
    have hU_spec : β • (1 : Matrix (Fin 3) (Fin 3) ℝ) = Qᵀ * Matrix.diagonal v₀ * Q := by
      rw [diagonal_fin3_const_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQ_L]
    have hdiff_conj : V - β • (1 : Matrix (Fin 3) (Fin 3) ℝ) =
        Qᵀ * Matrix.diagonal (μ - v₀) * Q := by
      rw [hV_spec, hU_spec]
      simp only [← Matrix.mul_sub, ← Matrix.sub_mul, diagonal_sub_fin3]
    have hnorm_sq : ‖V - β • (1 : Matrix (Fin 3) (Fin 3) ℝ)‖ ^ 2 = (μ - v₀) ⬝ᵥ (μ - v₀) := by
      rw [hdiff_conj, frobenius_norm_sq_conj_orthogonal_fin3 hQ, frobenius_norm_sq_diagonal_fin3]
    have hμ_ne : μ ≠ v₀ := fun heq ↦ hV_ne <| by
      rw [hV_spec, heq, ← hU_spec]
    have hμ_pi : ‖μ - v₀‖ < ε := by
      have hsq : ‖μ - v₀‖ ^ 2 ≤ (μ - v₀) ⬝ᵥ (μ - v₀) := norm_sq_le_dotProduct_self_fin3 (μ - v₀)
      rw [← hnorm_sq] at hsq
      have hle : ‖μ - v₀‖ ≤ ‖V - β • (1 : Matrix (Fin 3) (Fin 3) ℝ)‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]; exact hsq
      exact hle.trans_lt hV_dist
    have hstrict := hbound μ hμ_pos hμ_ne hμ_pi
    have hTV : cgBiotStress M V = Qᵀ * Matrix.diagonal (cgPrincipalBiot M μ) * Q := by
      conv_lhs => rw [hV_spec]
      rw [cgBiotStress_conj_orthogonal M hQ (Matrix.posDef_diagonal_iff.mpr hμ_pos),
        cgBiotStress_diagonal_eq M hμ_pos]
    have hTU : cgBiotStress M (β • (1 : Matrix (Fin 3) (Fin 3) ℝ)) =
        Qᵀ * Matrix.diagonal (cgPrincipalBiot M v₀) * Q := by
      rw [cgBiotStress_smul_one M hβ]
      have hdiag : Matrix.diagonal (cgPrincipalBiot M v₀) =
          fBiot M β • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
        have hv0_eq : ∀ i : Fin 3, cgPrincipalBiot M v₀ i = fBiot M β := fun i ↦ by
          dsimp [v₀]
          rw [cgPrincipalBiot_def, fBiot_def]
          fin_cases i <;>
            · simp; field_simp [hβ.ne']; ring
        ext i j; by_cases hij : i = j
        · subst hij; simp [hv0_eq i]
        · simp [diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
      rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQ_L]
    have hT_diff : cgBiotStress M V - cgBiotStress M (β • (1 : Matrix (Fin 3) (Fin 3) ℝ)) =
        Qᵀ * Matrix.diagonal (cgPrincipalBiot M μ - cgPrincipalBiot M v₀) * Q := by
      rw [hTV, hTU]
      simp only [← Matrix.mul_sub, ← Matrix.sub_mul, diagonal_sub_fin3]
    have hinner : ⟪cgBiotStress M V - cgBiotStress M (β • (1 : Matrix (Fin 3) (Fin 3) ℝ)),
        V - β • (1 : Matrix (Fin 3) (Fin 3) ℝ)⟫_ℝ =
        (cgPrincipalBiot M μ - cgPrincipalBiot M v₀) ⬝ᵥ (μ - v₀) := by
      rw [hT_diff, hdiff_conj, frobenius_inner_conj_orthogonal_fin3 hQ,
        frobenius_inner_diagonal_fin3]
    rw [hnorm_sq, hinner]
    exact hstrict

end LocalStrongMonotonicity

/-! ### Section 2: Second Variation and Radial Energetic Stability -/

section RadialEnergeticStability

/-- Second directional variation `d²/ds² |_{s=0} W(F + s • H)` of a stored-energy function
`W : Matrix (Fin 3) (Fin 3) ℝ → ℝ` at `F` along `H`. -/
noncomputable def secondVar (W : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (F H : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦ W (F + t • H)) s) 0

theorem secondVar_def (W : Matrix (Fin 3) (Fin 3) ℝ → ℝ) (F H : Matrix (Fin 3) (Fin 3) ℝ) :
    secondVar W F H = deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦ W (F + t • H)) s) 0 := rfl

private lemma det_radial_add_smul (β s : ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ) :
    (β • (1 : Matrix (Fin 3) (Fin 3) ℝ) + s • H).det =
      β ^ 3 + β ^ 2 * H.trace * s +
        (β / 2) * (H.trace ^ 2 - (H * H).trace) * s ^ 2 + H.det * s ^ 3 := by
  simp only [Matrix.det_fin_three, Matrix.trace_fin_three, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_three, smul_eq_mul]
  norm_num; ring

private lemma frobenius_inner_smul_one_fin3 (β : ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ) :
    ⟪β • (1 : Matrix (Fin 3) (Fin 3) ℝ), H⟫_ℝ = β * H.trace := by
  rw [frobenius_real_inner_eq_sum_mul, Matrix.trace_fin_three]
  simp only [Fin.sum_univ_three, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  norm_num; ring

private lemma frobenius_norm_sq_smul_one_add_smul (β s : ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ) :
    ‖β • (1 : Matrix (Fin 3) (Fin 3) ℝ) + s • H‖ ^ 2 =
      3 * β ^ 2 + 2 * β * H.trace * s + ‖H‖ ^ 2 * s ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
  have hH : ‖H‖ ^ 2 = ∑ i : Fin 3, ∑ j : Fin 3, H i j * H i j := by
    rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
  rw [hH, Matrix.trace_fin_three]
  simp only [Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  norm_num; ring

private lemma deriv_cgEnergy_radial_near_zero (M : ℝ) {β : ℝ} (hβ : 0 < β)
    (H : Matrix (Fin 3) (Fin 3) ℝ) :
    ∀ᶠ s in nhds (0 : ℝ),
      deriv (fun t : ℝ ↦ cgEnergy M (β • (1 : Matrix (Fin 3) (Fin 3) ℝ) + t • H)) s =
        β * H.trace + ‖H‖ ^ 2 * s +
          ((M / 2 - 1 / 3) * ((β • (1 : Matrix (Fin 3) (Fin 3) ℝ) + s • H).det -
              1 / (β • (1 : Matrix (Fin 3) (Fin 3) ℝ) + s • H).det) -
            1 / (β • (1 : Matrix (Fin 3) (Fin 3) ℝ) + s • H).det) *
            (β ^ 2 * H.trace + β * (H.trace ^ 2 - (H * H).trace) * s +
              3 * H.det * s ^ 2) := by
  let J : ℝ → ℝ := fun s ↦ (β • (1 : Matrix (Fin 3) (Fin 3) ℝ) + s • H).det
  have hJ0 : 0 < J 0 := by
    simpa [J, det_smul, det_one] using pow_pos hβ 3
  have hJcont : Continuous J := by
    change Continuous fun s ↦ (β • (1 : Matrix (Fin 3) (Fin 3) ℝ) + s • H).det
    simp_rw [det_radial_add_smul]
    fun_prop
  filter_upwards [hJcont.continuousAt.eventually (lt_mem_nhds hJ0)] with s hs_pos
  have hnorm_deriv : HasDerivAt
      (fun t : ℝ ↦ (1 / 2 : ℝ) * ‖β • (1 : Matrix (Fin 3) (Fin 3) ℝ) + t • H‖ ^ 2)
      (β * H.trace + ‖H‖ ^ 2 * s) s := by
    have hpoly : HasDerivAt
        (fun t : ℝ ↦ (1 / 2 : ℝ) * (3 * β ^ 2 + 2 * β * H.trace * t + ‖H‖ ^ 2 * t ^ 2))
        (β * H.trace + ‖H‖ ^ 2 * s) s := by
      have hd := (((hasDerivAt_const s (3 * β ^ 2)).add
        ((hasDerivAt_id s).const_mul (2 * β * H.trace))).add
        ((hasDerivAt_pow 2 s).const_mul (‖H‖ ^ 2))).const_mul (1 / 2 : ℝ)
      exact hd.congr_deriv (by norm_num; ring)
    exact hpoly.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by
        dsimp only; rw [frobenius_norm_sq_smul_one_add_smul])
  have hJderiv : HasDerivAt J
      (β ^ 2 * H.trace + β * (H.trace ^ 2 - (H * H).trace) * s + 3 * H.det * s ^ 2) s := by
    have hd := ((((hasDerivAt_const s (β ^ 3)).add
        ((hasDerivAt_id s).const_mul (β ^ 2 * H.trace))).add
        ((hasDerivAt_pow 2 s).const_mul ((β / 2) * (H.trace ^ 2 - (H * H).trace)))).add
        ((hasDerivAt_pow 3 s).const_mul H.det))
    refine (hd.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by
        simp only [Pi.add_apply, id_eq, J, det_radial_add_smul])).congr_deriv ?_
    norm_num; ring
  have hvol_deriv := (hasDerivAt_hCGNormalized M hs_pos).comp s hJderiv
  have htot : HasDerivAt
      (fun t : ℝ ↦ cgEnergy M (β • (1 : Matrix (Fin 3) (Fin 3) ℝ) + t • H)) _ s :=
    (hnorm_deriv.add hvol_deriv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by
        simp only [Pi.add_apply, Function.comp_apply, J, cgEnergy_def])
  exact htot.deriv

/-- Exact second directional derivative of `cgEnergy M` at `β • 1` (`β > 0`) along any
`H : Matrix (Fin 3) (Fin 3) ℝ`. -/
theorem hasDerivAt_deriv_cgEnergy_radial (M : ℝ) {β : ℝ} (hβ : 0 < β)
    (H : Matrix (Fin 3) (Fin 3) ℝ) :
    HasDerivAt (fun s : ℝ ↦ deriv (fun t : ℝ ↦ cgEnergy M (β • 1 + t • H)) s)
      (‖H‖ ^ 2 + ((M / 2 - 1 / 3) * (1 + 1 / β ^ 6) + 1 / β ^ 6) * (β ^ 2 * H.trace) ^ 2 +
        ((M / 2 - 1 / 3) * (β ^ 3 - 1 / β ^ 3) - 1 / β ^ 3) *
          (β * (H.trace ^ 2 - (H * H).trace))) 0 := by
  let J : ℝ → ℝ := fun s ↦ (β • (1 : Matrix (Fin 3) (Fin 3) ℝ) + s • H).det
  let J' : ℝ → ℝ := fun s ↦
    β ^ 2 * H.trace + β * (H.trace ^ 2 - (H * H).trace) * s + 3 * H.det * s ^ 2
  have hJ0_val : J 0 = β ^ 3 := by simp [J, det_one]
  have hJ'0_val : J' 0 = β ^ 2 * H.trace := by simp [J']
  have hJ0_pos : 0 < J 0 := by rw [hJ0_val]; exact pow_pos hβ 3
  have hJderiv : HasDerivAt J (J' 0) 0 := by
    have hd := ((((hasDerivAt_const (0 : ℝ) (β ^ 3)).add
        ((hasDerivAt_id (0 : ℝ)).const_mul (β ^ 2 * H.trace))).add
        ((hasDerivAt_pow 2 (0 : ℝ)).const_mul ((β / 2) * (H.trace ^ 2 - (H * H).trace)))).add
        ((hasDerivAt_pow 3 (0 : ℝ)).const_mul H.det))
    refine (hd.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by
        simp only [Pi.add_apply, id_eq, J, det_radial_add_smul])).congr_deriv ?_
    simp [J']
  have hJ'deriv : HasDerivAt J' (β * (H.trace ^ 2 - (H * H).trace)) 0 := by
    have hd := ((hasDerivAt_const (0 : ℝ) (β ^ 2 * H.trace)).add
        ((hasDerivAt_id (0 : ℝ)).const_mul (β * (H.trace ^ 2 - (H * H).trace)))).add
        ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (3 * H.det))
    exact hd.congr_deriv (by simp)
  have h1 : HasDerivAt (fun s : ℝ ↦ β * H.trace + ‖H‖ ^ 2 * s) (‖H‖ ^ 2) 0 := by
    have hd := (hasDerivAt_const (0 : ℝ) (β * H.trace)).add
      ((hasDerivAt_id (0 : ℝ)).const_mul (‖H‖ ^ 2))
    exact hd.congr_deriv (by ring)
  have hinvJ : HasDerivAt (fun s : ℝ ↦ 1 / J s) (-(J' 0) / (J 0) ^ 2) 0 := by
    have := (hasDerivAt_inv hJ0_pos.ne').comp 0 hJderiv
    refine (this.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ one_div (J s))).congr_deriv ?_
    ring
  have hK : HasDerivAt (fun s : ℝ ↦ (M / 2 - 1 / 3) * (J s - 1 / J s) - 1 / J s)
      (((M / 2 - 1 / 3) * (1 + 1 / (J 0) ^ 2) + 1 / (J 0) ^ 2) * J' 0) 0 := by
    refine (((hJderiv.sub hinvJ).const_mul (M / 2 - 1 / 3)).sub hinvJ).congr_deriv ?_
    field_simp [hJ0_pos.ne']; ring
  have htot := h1.add (hK.mul hJ'deriv)
  refine (htot.congr_of_eventuallyEq (deriv_cgEnergy_radial_near_zero M hβ H)).congr_deriv ?_
  rw [hJ0_val, hJ'0_val, show (β ^ 3) ^ 2 = β ^ 6 by ring]
  ring

/-- Orthogonal decomposition of the nine-dimensional second variation of `cgEnergy M` at `β • 1`
(`β > 0`) into skew-symmetric part `(1/2)(H - Hᵀ)`, traceless symmetric (deviatoric) part
`(1/2)(H + Hᵀ) - (H.trace / 3) • 1`, and trace part `H.trace`. -/
theorem secondVar_cgEnergy_radial_eq (M : ℝ) {β : ℝ} (hβ : 0 < β)
    (H : Matrix (Fin 3) (Fin 3) ℝ) :
    secondVar (cgEnergy M) (β • (1 : Matrix (Fin 3) (Fin 3) ℝ)) H =
      (fBiot M β / β) * ‖((1 / 2 : ℝ) • (H - Hᵀ))‖ ^ 2 +
      (critPoly M (β ^ 2) / (6 * β ^ 2)) *
        ‖((1 / 2 : ℝ) • (H + Hᵀ) - (H.trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ))‖ ^ 2 +
      ((5 * (3 * M - 2) * β ^ 6 + 6 * β ^ 2 + 4 + 3 * M) / (18 * β ^ 2)) * H.trace ^ 2 := by
  rw [secondVar_def, (hasDerivAt_deriv_cgEnergy_radial M hβ H).deriv]
  have hnorm_H : ‖H‖ ^ 2 = ∑ i : Fin 3, ∑ j : Fin 3, (H i j) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
    simp only [sq]
  have hnorm_skew : ‖((1 / 2 : ℝ) • (H - Hᵀ))‖ ^ 2 =
      ∑ i : Fin 3, ∑ j : Fin 3, (((1 / 2 : ℝ) • (H - Hᵀ)) i j) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
    simp only [sq]
  have hnorm_dev : ‖((1 / 2 : ℝ) • (H + Hᵀ) - (H.trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ))‖ ^ 2 =
      ∑ i : Fin 3, ∑ j : Fin 3,
        (((1 / 2 : ℝ) • (H + Hᵀ) - (H.trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) i j) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
    simp only [sq]
  rw [hnorm_H, hnorm_skew, hnorm_dev, fBiot_def, critPoly_def]
  simp only [Fin.sum_univ_three, Matrix.trace_fin_three, Matrix.mul_apply, Matrix.sub_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply, Matrix.one_apply, smul_eq_mul]
  norm_num
  field_simp [hβ.ne']
  ring

/-- **Iff characterization of energetic stability along the radial branch**: for `M > 2 / 3` and
`β > 0`, the nine-dimensional second directional variation `secondVar (cgEnergy M) (β • 1) H` is
nonnegative for every `H : Matrix (Fin 3) (Fin 3) ℝ` if and only if
`1 ≤ β ∧ β ≤ critRadialStretch M`. -/
theorem energeticStability_cgEnergy_radial_iff {M : ℝ} (hM : 2 / 3 < M) {β : ℝ} (hβ : 0 < β) :
    (∀ H : Matrix (Fin 3) (Fin 3) ℝ,
        0 ≤ secondVar (cgEnergy M) (β • (1 : Matrix (Fin 3) (Fin 3) ℝ)) H) ↔
      1 ≤ β ∧ β ≤ critRadialStretch M := by
  constructor
  · intro hstab
    refine ⟨?_, ?_⟩
    · let Hskew : Matrix (Fin 3) (Fin 3) ℝ := Matrix.single 0 1 1 - Matrix.single 1 0 1
      have hnonneg := hstab Hskew
      rw [secondVar_cgEnergy_radial_eq M hβ] at hnonneg
      have htr : Hskew.trace = 0 := by simp [Hskew]
      have hdev : (1 / 2 : ℝ) • (Hskew + Hskewᵀ) -
          (Hskew.trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Hskew, htr]
      have hsk_norm : ‖((1 / 2 : ℝ) • (Hskew - Hskewᵀ))‖ ^ 2 = 2 := by
        rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
        simp [Hskew, Fin.sum_univ_three]
        norm_num
      rw [hdev, htr, norm_zero, hsk_norm] at hnonneg
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        add_zero] at hnonneg
      have hf_nonneg : 0 ≤ fBiot M β := by
        nlinarith [div_mul_cancel₀ (fBiot M β) hβ.ne']
      exact (fBiot_nonneg_iff hM hβ).mp hf_nonneg
    · let Hdev : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, -1, 0]
      have hnonneg := hstab Hdev
      rw [secondVar_cgEnergy_radial_eq M hβ] at hnonneg
      have htr : Hdev.trace = 0 := by simp [Hdev, Fin.sum_univ_three]
      have hsk : (1 / 2 : ℝ) • (Hdev - Hdevᵀ) = 0 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Hdev]
      have hdev_norm : ‖(1 / 2 : ℝ) • (Hdev + Hdevᵀ) -
          (Hdev.trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ)‖ ^ 2 = 2 := by
        rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
        simp [Hdev, htr, Fin.sum_univ_three]
        norm_num
      rw [hdev_norm, htr, hsk, norm_zero] at hnonneg
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        zero_add, add_zero] at hnonneg
      have hcp_nonneg : 0 ≤ critPoly M (β ^ 2) := by
        have h6 : 0 < 6 * β ^ 2 := by positivity
        nlinarith [div_mul_cancel₀ (critPoly M (β ^ 2)) h6.ne']
      by_contra hgt
      push Not at hgt
      linarith [(critPoly_sq_neg_iff hM hβ).mpr hgt]
  · rintro ⟨h1, h2⟩ H
    rw [secondVar_cgEnergy_radial_eq M hβ]
    have h3M : 0 < 3 * M - 2 := by linarith
    have h3M4 : 0 < 4 + 3 * M := by linarith
    have hf : 0 ≤ fBiot M β := (fBiot_nonneg_iff hM hβ).mpr h1
    have hcp : 0 ≤ critPoly M (β ^ 2) := by
      rcases eq_or_lt_of_le h2 with rfl | hlt
      · exact (critPoly_critRadialStretch_sq hM).ge
      · exact ((critPoly_sq_pos_iff hM hβ).mpr hlt).le
    have hbulk : 0 ≤ 5 * (3 * M - 2) * β ^ 6 + 6 * β ^ 2 + 4 + 3 * M := by positivity
    positivity

/-- Equivalence between radial energetic stability and the Section 6.1 principal-stretch stability
conditions (`(T_1 + T_2) / (2 β) ≥ 0`, `∂_{11} g - ∂_{12} g ≥ 0`, and
`D T̂(β, β, β).PosSemidef`), all holding if and only if `1 ≤ β ∧ β ≤ critRadialStretch M`. -/
theorem principalStretchStability_radial_iff {M : ℝ} (hM : 2 / 3 < M) {β : ℝ} (hβ : 0 < β) :
    (0 ≤ (cgPrincipalBiot M ![β, β, β] 0 + cgPrincipalBiot M ![β, β, β] 1) / (2 * β) ∧
        0 ≤ cgPrincipalBiotJac M ![β, β, β] 0 0 - cgPrincipalBiotJac M ![β, β, β] 0 1 ∧
        (cgPrincipalBiotJac M ![β, β, β]).PosSemidef) ↔
      1 ≤ β ∧ β ≤ critRadialStretch M := by
  have hsym_id : cgPrincipalBiotJac M ![β, β, β] 0 0 - cgPrincipalBiotJac M ![β, β, β] 0 1 =
      critPoly M (β ^ 2) / (6 * β ^ 2) := by
    simp only [cgPrincipalBiotJac_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, critPoly_def]
    field_simp [hβ.ne']; ring
  have hsum_id : (cgPrincipalBiot M ![β, β, β] 0 + cgPrincipalBiot M ![β, β, β] 1) / (2 * β) =
      fBiot M β / β := by
    simp only [cgPrincipalBiot_apply_zero, cgPrincipalBiot_apply_one, fBiot_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    field_simp [hβ.ne']; ring
  rw [hsum_id, hsym_id, posSemidef_cgPrincipalBiotJac_radial_iff hM hβ]
  constructor
  · rintro ⟨hfdiv, _, hle⟩
    have hf : 0 ≤ fBiot M β := by nlinarith [div_mul_cancel₀ (fBiot M β) hβ.ne']
    exact ⟨(fBiot_nonneg_iff hM hβ).mp hf, hle⟩
  · rintro ⟨h1, h2⟩
    have hf : 0 ≤ fBiot M β := (fBiot_nonneg_iff hM hβ).mpr h1
    have hcp : 0 ≤ critPoly M (β ^ 2) := by
      rcases eq_or_lt_of_le h2 with rfl | hlt
      · exact (critPoly_critRadialStretch_sq hM).ge
      · exact ((critPoly_sq_pos_iff hM hβ).mpr hlt).le
    exact ⟨div_nonneg hf hβ.le, div_nonneg hcp (by positivity), h2⟩

end RadialEnergeticStability

end Papers.arxiv_2408_03821
