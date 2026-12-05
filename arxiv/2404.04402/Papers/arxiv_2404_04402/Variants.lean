module

/- Source paper attribution (adapted work):
   Adapted from: Heinz H. Bauschke and Yuan Gao,
   "On a result by Baillon, Bruck, and Reich", arXiv:2404.04402 (2024-04-05),
   https://arxiv.org/abs/2404.04402. Copyright (c) 2024 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (Section 5 of CC BY 4.0). Modifications:
   AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2404_04402.MainTheorem

/-!
# Section 3 Variants (`arxiv-2404.04402`)

This module formalizes all three subsections of Section 3 (`\label{s:var}`) of
Heinz H. Bauschke and Yuan Gao, *"On a result by Baillon, Bruck, and Reich"* (`arXiv:2404.04402`,
2024-04-05):

- **Subsection 3.1 (Averaged mappings)**:
  - `IsKappaAveraged` (`κ ∈ [0, 1]` and `S = (1 - κ) Id + κ N` with `1`-Lipschitz `N`),
    `kappaModulus` (`κ(S) := sInf {k ∈ Icc 0 1 | IsKappaAveraged k S}`), Hilbert-space quadratic
    characterizations (`isKappaAveraged_iff_norm_sq`, `isKappaAveraged_iff_two_mul_kappa`,
    `isKappaAveraged_linear_iff`), attainment of the minimum when `S` is linear nonexpansive
    (`isKappaAveraged_kappaModulus_linear`), plus the nonlinear counterexample
    `not_isKappaAveraged_kappaModulus_of_add_const` (on `S x = x + c`, `c ≠ 0`, `κ(S) = 0` is not
    attained because `{k ∈ [0, 1] | IsKappaAveraged k S} = (0, 1]`), and when `R` is linear
    nonexpansive with `R ≠ id`:
    - `criticalParam_eq_inv_two_mul_kappaModulus` (`\overline{λ}_R = 1 / (2 * κ(R))`, eq. 1066),
    - `criticalParam_gt_one_half_iff_kappaModulus_lt_one` (`\overline{λ}_R > 1 / 2 ↔ κ(R) < 1`,
      eq. 1070),
    - `main_theorem_averaged` (`short.tex:1076-1085`, both for `R : X → X` and `R : X →L[ℝ] X`).
- **Subsection 3.2 (Affine mappings)**:
  - For linear nonexpansive `R : X → X`, `b : X`, and `S x := R x + b` with `(Fix S).Nonempty`:
    - `affine_fixedPoints_shift` (`\label{f:BLM}`, Fact 3.2): existence of `a` with `b = a - R a`,
      `Fix S = (fun w ↦ a + w) '' Fix R`, `P_{Fix S} x = a + P_{Fix R} (x - a)`, and
      `S x = a + R (x - a)`,
    - `relaxedOpComp_affine_eq` (`\label{c:BLM}`):
      `T_{λ_n, S} ⋯ T_{λ_0, S} x₀ = a + T_{λ_n, R} ⋯ T_{λ_0, R} (x₀ - a)`,
    - `main_theorem_affine` (`\label{t:mainaffine}`).
- **Subsection 3.3 (aBBR adaptive algorithm)**:
  - `abBRParam`, `abBRStep`, `abBRSeq`: generating `x_{n+1} = x_n` if `x_n ∈ Fix R` and
    `T_{min λ_{x_n} (1 - ε), R} x_n` otherwise, with `abBR_convergence` (`\label{t:aBBR}`).

## Main declarations

- `IsKappaAveraged`, `isKappaAveraged_def`, `isKappaAveraged_iff`, `kappaModulus`,
  `kappaModulus_def`, `isKappaAveraged_one_of_lipschitzWith`, `isKappaAveraged_iff_norm_sq`,
  `isKappaAveraged_iff_two_mul_kappa`, `isKappaAveraged_linear_iff`,
  `isKappaAveraged_kappaModulus_linear`, `not_isKappaAveraged_kappaModulus_of_add_const`,
  `kappaModulus_pos_of_ne_id`, `criticalParam_eq_inv_two_mul_kappaModulus`,
  `criticalParam_gt_one_half_iff_kappaModulus_lt_one`, `main_theorem_averaged`,
  `main_theorem_averaged_clm`
- `affine_fixedPoints_shift`, `relaxedOp_affine_eq`, `relaxedOpComp_affine_eq`,
  `main_theorem_affine`, `main_theorem_affine_clm`
- `abBRParam`, `abBRStep`, `abBRSeq`, `abBRSeq_zero`, `abBRSeq_succ`, `abBR_convergence`,
  `abBR_convergence_clm`

## Source correspondence

Anchored to `short.tex`:
- Subsection 3.1 (lines 1049–1108): `IsKappaAveraged`, `kappaModulus`,
  `isKappaAveraged_kappaModulus_linear`, `not_isKappaAveraged_kappaModulus_of_add_const`,
  `criticalParam_eq_inv_two_mul_kappaModulus`, `criticalParam_gt_one_half_iff_kappaModulus_lt_one`,
  `main_theorem_averaged`, `main_theorem_averaged_clm` (Theorem 3.1)
- Subsection 3.2 (lines 1114–1231): `affine_fixedPoints_shift` (Fact 3.2),
  `relaxedOpComp_affine_eq` (Corollary 3.3), `main_theorem_affine` (Theorem 3.4),
  `main_theorem_affine_clm`
- Subsection 3.3 (lines 1235–1265): `abBRParam`, `abBRStep`, `abBRSeq`,
  `abBR_convergence` (Theorem 3.5), `abBR_convergence_clm`
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2404_04402

section AveragedMappings

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- In a real inner product space, `S : X → X` is `κ`-averaged (`κ ∈ Set.Icc 0 1`) if
`S = (1 - κ) • Id + κ • N` for some `1`-Lipschitz mapping `N : X → X`. -/
def IsKappaAveraged (κ : ℝ) (S : X → X) : Prop :=
  κ ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ N : X → X, LipschitzWith 1 N ∧ ∀ x : X, S x = (1 - κ) • x + κ • N x

/-- Definitional equality for `IsKappaAveraged`. -/
theorem isKappaAveraged_def (κ : ℝ) (S : X → X) :
    IsKappaAveraged κ S =
      (κ ∈ Set.Icc (0 : ℝ) 1 ∧
        ∃ N : X → X, LipschitzWith 1 N ∧ ∀ x : X, S x = (1 - κ) • x + κ • N x) := rfl

/-- Characterization of `IsKappaAveraged`. -/
@[simp, grind =]
theorem isKappaAveraged_iff {κ : ℝ} {S : X → X} :
    IsKappaAveraged κ S ↔
      κ ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ N : X → X, LipschitzWith 1 N ∧
        ∀ x : X, S x = (1 - κ) • x + κ • N x := Iff.rfl

/-- Every `κ`-averaged mapping is nonexpansive (`LipschitzWith 1`). -/
theorem IsKappaAveraged.lipschitzWith_one {κ : ℝ} {S : X → X} (hS : IsKappaAveraged κ S) :
    LipschitzWith 1 S := by
  obtain ⟨hκ, N, hN, hSN⟩ := hS
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, hSN x, hSN y]
  have hsub : ((1 - κ) • x + κ • N x) - ((1 - κ) • y + κ • N y) =
      (1 - κ) • (x - y) + κ • (N x - N y) := by
    rw [smul_sub, smul_sub]
    abel
  have hNxy : ‖N x - N y‖ ≤ ‖x - y‖ := by
    simpa [dist_eq_norm] using hN.dist_le_mul x y
  rw [hsub]
  calc ‖(1 - κ) • (x - y) + κ • (N x - N y)‖
      ≤ ‖(1 - κ) • (x - y)‖ + ‖κ • (N x - N y)‖ := norm_add_le _ _
    _ = (1 - κ) * ‖x - y‖ + κ * ‖N x - N y‖ := by
        rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hκ.2),
          norm_smul, Real.norm_of_nonneg hκ.1]
    _ ≤ (1 - κ) * ‖x - y‖ + κ * ‖x - y‖ :=
        add_le_add_right (mul_le_mul_of_nonneg_left hNxy hκ.1) _
    _ = ‖x - y‖ := by ring

/-- Every `1`-Lipschitz mapping is `1`-averaged. -/
theorem isKappaAveraged_one_of_lipschitzWith {S : X → X} (hS : LipschitzWith 1 S) :
    IsKappaAveraged 1 S :=
  ⟨⟨zero_le_one, le_rfl⟩, S, hS, fun x ↦ by simp⟩

/-- The identity mapping is `0`-averaged. -/
theorem isKappaAveraged_zero_id : IsKappaAveraged (0 : ℝ) (id : X → X) :=
  ⟨⟨le_rfl, zero_le_one⟩, id, LipschitzWith.id, fun x ↦ by simp⟩

/-- Modulus of averagedness `sInf {κ ∈ Set.Icc 0 1 | IsKappaAveraged κ S}` of `S : X → X`. -/
noncomputable def kappaModulus (S : X → X) : ℝ :=
  sInf {κ ∈ Set.Icc (0 : ℝ) 1 | IsKappaAveraged κ S}

/-- Definitional equality for `kappaModulus`. -/
theorem kappaModulus_def (S : X → X) :
    kappaModulus S = sInf {κ ∈ Set.Icc (0 : ℝ) 1 | IsKappaAveraged κ S} := rfl

/-- When `0 < κ` and `κ ≤ 1`, `S` is `κ`-averaged iff
`∀ x y, ‖S x - S y‖ ^ 2 ≤ ‖x - y‖ ^ 2 - (1 - κ) / κ * ‖(x - S x) - (y - S y)‖ ^ 2`. -/
theorem isKappaAveraged_iff_norm_sq {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) {S : X → X} :
    IsKappaAveraged κ S ↔
      ∀ x y : X,
        ‖S x - S y‖ ^ 2 ≤ ‖x - y‖ ^ 2 - (1 - κ) / κ * ‖(x - S x) - (y - S y)‖ ^ 2 := by
  constructor
  · rintro ⟨-, N, hN, hSN⟩ x y
    have hsubS : S x - S y = (1 - κ) • (x - y) + κ • (N x - N y) := by
      rw [hSN x, hSN y, smul_sub, smul_sub]
      abel
    have hsubI : (x - S x) - (y - S y) = κ • ((x - N x) - (y - N y)) := by
      rw [hSN x, hSN y, sub_smul, sub_smul, one_smul, one_smul, smul_sub, smul_sub, smul_sub]
      abel
    have hdiff : (x - y) - (N x - N y) = (x - N x) - (y - N y) := by abel
    have hN_le : ‖N x - N y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      have hd : ‖N x - N y‖ ≤ ‖x - y‖ := by
        simpa [dist_eq_norm] using hN.dist_le_mul x y
      exact pow_le_pow_left₀ (norm_nonneg _) hd 2
    have hIsq : (1 - κ) / κ * ‖(x - S x) - (y - S y)‖ ^ 2 =
        κ * (1 - κ) * ‖(x - N x) - (y - N y)‖ ^ 2 := by
      rw [hsubI, norm_smul, Real.norm_of_nonneg hκ0.le, mul_pow]
      field_simp [hκ0.ne']
    rw [hsubS, norm_one_sub_smul_add_smul_sq, hdiff, hIsq]
    nlinarith
  · intro hineq
    refine ⟨⟨hκ0.le, hκ1⟩, fun x ↦ κ⁻¹ • (S x - (1 - κ) • x), ?_, fun x ↦ ?_⟩
    · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
      have hsub : κ⁻¹ • (S x - (1 - κ) • x) - κ⁻¹ • (S y - (1 - κ) • y) =
          (x - y) - κ⁻¹ • ((x - S x) - (y - S y)) := by
        rw [← smul_sub]
        have hlin : (S x - (1 - κ) • x) - (S y - (1 - κ) • y) =
            κ • (x - y) - ((x - S x) - (y - S y)) := by
          module
        rw [hlin, smul_sub, inv_smul_smul₀ hκ0.ne']
      have hNsq : ‖κ⁻¹ • (S x - (1 - κ) • x) - κ⁻¹ • (S y - (1 - κ) • y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
        have h0 := hineq x y
        rw [hsub, norm_sub_sq_real, real_inner_smul_right, norm_smul, norm_inv,
          Real.norm_of_nonneg hκ0.le, mul_pow]
        have hSxy : S x - S y = (x - y) - ((x - S x) - (y - S y)) := by abel
        have hSxy_sq : ‖S x - S y‖ ^ 2 =
            ‖x - y‖ ^ 2 - 2 * ⟪x - y, (x - S x) - (y - S y)⟫_ℝ +
              ‖(x - S x) - (y - S y)‖ ^ 2 := by
          rw [hSxy, norm_sub_sq_real]
        have hnormN : ‖x - y‖ ^ 2 - 2 * (κ⁻¹ * ⟪x - y, (x - S x) - (y - S y)⟫_ℝ) +
            (κ⁻¹) ^ 2 * ‖(x - S x) - (y - S y)‖ ^ 2 =
            ‖x - y‖ ^ 2 + κ⁻¹ * (‖S x - S y‖ ^ 2 - ‖x - y‖ ^ 2 +
              (1 - κ) / κ * ‖(x - S x) - (y - S y)‖ ^ 2) := by
          rw [hSxy_sq]
          have hκne : κ ≠ 0 := hκ0.ne'
          field_simp [hκne]
          ring
        rw [hnormN]
        have hnonpos : ‖S x - S y‖ ^ 2 - ‖x - y‖ ^ 2 +
            (1 - κ) / κ * ‖(x - S x) - (y - S y)‖ ^ 2 ≤ 0 := by linarith
        nlinarith [inv_nonneg.mpr hκ0.le]
      exact (abs_le_of_sq_le_sq' hNsq (norm_nonneg _)).2
    · rw [smul_inv_smul₀ hκ0.ne']
      abel

private lemma norm_sq_sub_le_iff_sub_sq_le_two_mul_kappa {κ : ℝ} (hκ0 : 0 < κ) {S : X → X}
    (x y : X) :
    ‖S x - S y‖ ^ 2 ≤ ‖x - y‖ ^ 2 - (1 - κ) / κ * ‖(x - S x) - (y - S y)‖ ^ 2 ↔
      ‖(x - S x) - (y - S y)‖ ^ 2 ≤ 2 * κ * ⟪x - y, (x - S x) - (y - S y)⟫_ℝ := by
  have hSxy : S x - S y = (x - y) - ((x - S x) - (y - S y)) := by abel
  have hexp : ‖x - y‖ ^ 2 - ‖S x - S y‖ ^ 2 =
      2 * ⟪x - y, (x - S x) - (y - S y)⟫_ℝ - ‖(x - S x) - (y - S y)‖ ^ 2 := by
    rw [hSxy, norm_sub_sq_real (x - y) ((x - S x) - (y - S y))]
    ring
  have h1 : ‖S x - S y‖ ^ 2 ≤ ‖x - y‖ ^ 2 - (1 - κ) / κ * ‖(x - S x) - (y - S y)‖ ^ 2 ↔
      (1 - κ) / κ * ‖(x - S x) - (y - S y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 - ‖S x - S y‖ ^ 2 := by
    constructor <;> intro h <;> linarith
  rw [h1, hexp]
  have hid : (1 - κ) / κ * ‖(x - S x) - (y - S y)‖ ^ 2 + ‖(x - S x) - (y - S y)‖ ^ 2 =
      (1 / κ) * ‖(x - S x) - (y - S y)‖ ^ 2 := by
    have hκne : κ ≠ 0 := hκ0.ne'
    field_simp [hκne]
    ring
  have h2 : (1 - κ) / κ * ‖(x - S x) - (y - S y)‖ ^ 2 ≤
      2 * ⟪x - y, (x - S x) - (y - S y)⟫_ℝ - ‖(x - S x) - (y - S y)‖ ^ 2 ↔
      (1 / κ) * ‖(x - S x) - (y - S y)‖ ^ 2 ≤ 2 * ⟪x - y, (x - S x) - (y - S y)⟫_ℝ := by
    constructor <;> intro h <;> linarith
  rw [h2, one_div, ← div_eq_inv_mul, div_le_iff₀ hκ0]
  constructor <;> intro h <;> linarith

/-- In a real inner product space, for `0 < κ` and `κ ≤ 1`, `IsKappaAveraged κ S` holds iff
`∀ x y, ‖(x - S x) - (y - S y)‖ ^ 2 ≤ 2 * κ * ⟪x - y, (x - S x) - (y - S y)⟫_ℝ`. -/
theorem isKappaAveraged_iff_two_mul_kappa {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) {S : X → X} :
    IsKappaAveraged κ S ↔
      ∀ x y : X, ‖(x - S x) - (y - S y)‖ ^ 2 ≤ 2 * κ * ⟪x - y, (x - S x) - (y - S y)⟫_ℝ := by
  rw [isKappaAveraged_iff_norm_sq hκ0 hκ1]
  refine forall₂_congr fun x y ↦ norm_sq_sub_le_iff_sub_sq_le_two_mul_kappa hκ0 x y

/-- In a real inner product space, for linear `R : X → X`, `0 < κ`, and `κ ≤ 1`,
`IsKappaAveraged κ R` holds iff `∀ x, ‖x - R x‖ ^ 2 ≤ 2 * κ * ⟪x, x - R x⟫_ℝ`. -/
theorem isKappaAveraged_linear_iff {R : X → X} (hRlin : IsLinearMap ℝ R) {κ : ℝ}
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) :
    IsKappaAveraged κ R ↔ ∀ x : X, ‖x - R x‖ ^ 2 ≤ 2 * κ * ⟪x, x - R x⟫_ℝ := by
  rw [isKappaAveraged_iff_two_mul_kappa hκ0 hκ1]
  constructor
  · intro h x
    have hx0 := h x 0
    simp only [hRlin.map_zero, sub_zero] at hx0
    exact hx0
  · intro h x y
    have hxy := h (x - y)
    have hRxy : R (x - y) = R x - R y := hRlin.map_sub x y
    have hres : (x - y) - (R x - R y) = (x - R x) - (y - R y) := by abel
    rwa [hRxy, hres] at hxy

/-- If `S` is `0`-averaged, then `S = id`. -/
theorem eq_id_of_isKappaAveraged_zero {S : X → X} (hS : IsKappaAveraged 0 S) : S = id := by
  obtain ⟨-, N, -, hSN⟩ := hS
  ext x
  simpa using hSN x

/-- On any nontrivial real inner product space `E`, there exists a `1`-Lipschitz mapping
`S : E → E` (specifically `S x = x + c` with `c ≠ 0`) that is `κ`-averaged for every `κ ∈ (0, 1]`
and hence has `kappaModulus S = 0`, yet `¬ IsKappaAveraged (kappaModulus S) S`. Thus the infimum in
`kappaModulus S` need not be attained for general nonlinear nonexpansive mappings. -/
theorem not_isKappaAveraged_kappaModulus_of_add_const {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] :
    ∃ S : E → E, LipschitzWith 1 S ∧ ¬ IsKappaAveraged (kappaModulus S) S := by
  obtain ⟨c, hc⟩ := exists_ne (0 : E)
  let S : E → E := fun x ↦ x + c
  refine ⟨S, LipschitzWith.of_dist_le_mul fun x y ↦ ?_, ?_⟩
  · simp [S, dist_eq_norm]
  · have hmem : ∀ κ ∈ Set.Ioc (0 : ℝ) 1, IsKappaAveraged κ S := fun κ hκ ↦ by
      rw [isKappaAveraged_iff_two_mul_kappa hκ.1 hκ.2]
      intro x y
      have hdisp : (x - S x) - (y - S y) = 0 := by
        dsimp only [S]
        abel
      simp [hdisp]
    have hle : kappaModulus S ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let κ := min 1 ε
      have hκ_pos : 0 < κ := lt_min zero_lt_one hε
      have hκ_le1 : κ ≤ 1 := min_le_left 1 ε
      have hκ_mem : κ ∈ {k ∈ Set.Icc (0 : ℝ) 1 | IsKappaAveraged k S} :=
        ⟨⟨hκ_pos.le, hκ_le1⟩, hmem κ ⟨hκ_pos, hκ_le1⟩⟩
      have hcs : kappaModulus S ≤ κ := csInf_le ⟨0, fun _ h ↦ h.1.1⟩ hκ_mem
      linarith [min_le_right 1 ε]
    have hge : 0 ≤ kappaModulus S :=
      le_csInf ⟨1, ⟨⟨zero_le_one, le_rfl⟩, hmem 1 ⟨zero_lt_one, le_rfl⟩⟩⟩ fun _ h ↦ h.1.1
    have h0 : kappaModulus S = 0 := le_antisymm hle hge
    rw [h0]
    intro havg
    have hid := eq_id_of_isKappaAveraged_zero havg
    have h0' : S 0 = 0 := congrFun hid 0
    have h0'' : 0 + c = 0 := by simpa only [S] using h0'
    rw [zero_add] at h0''
    exact hc h0''

/-- In a real inner product space, for a linear nonexpansive operator `R : X → X` with `R ≠ id`,
`0 < kappaModulus R`. -/
theorem kappaModulus_pos_of_ne_id {R : X → X} (hRlin : IsLinearMap ℝ R) (hR : LipschitzWith 1 R)
    (hRne : R ≠ id) : 0 < kappaModulus R := by
  obtain ⟨x, hx⟩ := exists_not_mem_fixedPoints_of_ne_id hRne
  have hne : x - R x ≠ 0 := sub_ne_zero.mpr (fun h ↦ hx h.symm)
  have hnorm_pos : 0 < ‖x - R x‖ := norm_pos_iff.mpr hne
  have hx_pos : 0 < ‖x‖ := by
    by_contra h0
    have hx0 : x = 0 := norm_le_zero_iff.mp (not_lt.mp h0)
    subst hx0
    exact hx hRlin.map_zero
  have h_lower : ∀ κ ∈ {k ∈ Set.Icc (0 : ℝ) 1 | IsKappaAveraged k R},
      ‖x - R x‖ / (2 * ‖x‖) ≤ κ := by
    rintro κ ⟨hκ, hRκ⟩
    have hκ0 : 0 < κ := by
      rcases eq_or_lt_of_le hκ.1 with rfl | hpos
      · exact absurd (eq_id_of_isKappaAveraged_zero hRκ) hRne
      · exact hpos
    have hineq := (isKappaAveraged_linear_iff hRlin hκ0 hκ.2).mp hRκ x
    have hcs : ⟪x, x - R x⟫_ℝ ≤ ‖x‖ * ‖x - R x‖ := real_inner_le_norm x (x - R x)
    have hmul : ‖x - R x‖ ^ 2 ≤ 2 * κ * (‖x‖ * ‖x - R x‖) :=
      hineq.trans (mul_le_mul_of_nonneg_left hcs (by positivity))
    have hmul' : ‖x - R x‖ * ‖x - R x‖ ≤ (2 * κ * ‖x‖) * ‖x - R x‖ := by linarith
    have hdiv : ‖x - R x‖ ≤ 2 * κ * ‖x‖ := le_of_mul_le_mul_right hmul' hnorm_pos
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h1_mem : (1 : ℝ) ∈ {k ∈ Set.Icc (0 : ℝ) 1 | IsKappaAveraged k R} :=
    ⟨⟨zero_le_one, le_rfl⟩, isKappaAveraged_one_of_lipschitzWith hR⟩
  have hge : ‖x - R x‖ / (2 * ‖x‖) ≤ kappaModulus R := le_csInf ⟨1, h1_mem⟩ h_lower
  exact lt_of_lt_of_le (div_pos hnorm_pos (by positivity)) hge

/-- In a real inner product space, for any linear nonexpansive operator `R : X → X`, the infimum
`kappaModulus R` is attained: `IsKappaAveraged (kappaModulus R) R`. -/
theorem isKappaAveraged_kappaModulus_linear {R : X → X} (hRlin : IsLinearMap ℝ R)
    (hR : LipschitzWith 1 R) : IsKappaAveraged (kappaModulus R) R := by
  by_cases hRne : R = id
  · subst hRne
    have hset0 : (0 : ℝ) ∈ {κ ∈ Set.Icc (0 : ℝ) 1 | IsKappaAveraged κ (id : X → X)} :=
      ⟨⟨le_rfl, zero_le_one⟩, isKappaAveraged_zero_id⟩
    have hle : kappaModulus (id : X → X) ≤ 0 := csInf_le ⟨0, fun _ h ↦ h.1.1⟩ hset0
    have hge : 0 ≤ kappaModulus (id : X → X) := le_csInf ⟨0, hset0⟩ fun _ h ↦ h.1.1
    rw [le_antisymm hle hge]
    exact isKappaAveraged_zero_id
  · have hκ0 : 0 < kappaModulus R := kappaModulus_pos_of_ne_id hRlin hR hRne
    have h1_mem : (1 : ℝ) ∈ {k ∈ Set.Icc (0 : ℝ) 1 | IsKappaAveraged k R} :=
      ⟨⟨zero_le_one, le_rfl⟩, isKappaAveraged_one_of_lipschitzWith hR⟩
    have hκ1 : kappaModulus R ≤ 1 := csInf_le ⟨0, fun _ h ↦ h.1.1⟩ h1_mem
    refine (isKappaAveraged_linear_iff hRlin hκ0 hκ1).mpr fun x ↦ ?_
    by_cases hx : x ∈ Function.fixedPoints R
    · have hRx : R x = x := hx
      simp [hRx]
    · have h_all : ∀ κ ∈ {k ∈ Set.Icc (0 : ℝ) 1 | IsKappaAveraged k R},
          ‖x - R x‖ ^ 2 ≤ 2 * κ * ⟪x, x - R x⟫_ℝ := by
        rintro κ ⟨hκ, hRκ⟩
        have hpos : 0 < κ := by
          rcases eq_or_lt_of_le hκ.1 with rfl | hpos'
          · exact absurd (eq_id_of_isKappaAveraged_zero hRκ) hRne
          · exact hpos'
        exact (isKappaAveraged_linear_iff hRlin hpos hκ.2).mp hRκ x
      have hinner_pos : 0 < ⟪x, x - R x⟫_ℝ := by
        have hlamx := one_half_le_pointwiseOptimalStep hRlin hR hx
        have hne : x - R x ≠ 0 := sub_ne_zero.mpr (fun h ↦ hx h.symm)
        have hnorm_pos : 0 < ‖x - R x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
        rw [pointwiseOptimalStep_def, le_div_iff₀ hnorm_pos] at hlamx
        linarith
      have h_le : ∀ κ ∈ {k ∈ Set.Icc (0 : ℝ) 1 | IsKappaAveraged k R},
          ‖x - R x‖ ^ 2 / (2 * ⟪x, x - R x⟫_ℝ) ≤ κ := fun κ hκ ↦ by
        rw [div_le_iff₀ (by positivity)]
        linarith [h_all κ hκ]
      have hcs : ‖x - R x‖ ^ 2 / (2 * ⟪x, x - R x⟫_ℝ) ≤ kappaModulus R :=
        le_csInf ⟨1, h1_mem⟩ h_le
      rw [div_le_iff₀ (by positivity)] at hcs
      linarith

/-- In a real inner product space, for a linear nonexpansive operator `R : X → X` with `R ≠ id`,
`criticalParam R = 1 / (2 * kappaModulus R)`. -/
theorem criticalParam_eq_inv_two_mul_kappaModulus {R : X → X} (hRlin : IsLinearMap ℝ R)
    (hR : LipschitzWith 1 R) (hRne : R ≠ id) :
    criticalParam R = 1 / (2 * kappaModulus R) := by
  have hκ0 : 0 < kappaModulus R := kappaModulus_pos_of_ne_id hRlin hR hRne
  have h1_mem : (1 : ℝ) ∈ {k ∈ Set.Icc (0 : ℝ) 1 | IsKappaAveraged k R} :=
    ⟨⟨zero_le_one, le_rfl⟩, isKappaAveraged_one_of_lipschitzWith hR⟩
  have hκ1 : kappaModulus R ≤ 1 := csInf_le ⟨0, fun _ h ↦ h.1.1⟩ h1_mem
  have hκ_avg : IsKappaAveraged (kappaModulus R) R :=
    isKappaAveraged_kappaModulus_linear hRlin hR
  obtain ⟨x₀, hx₀⟩ := exists_not_mem_fixedPoints_of_ne_id hRne
  have hne_set : (pointwiseOptimalStep R '' (Set.univ \ Function.fixedPoints R)).Nonempty :=
    ⟨pointwiseOptimalStep R x₀, x₀, ⟨mem_univ x₀, hx₀⟩, rfl⟩
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    let c : ℝ := 1 / (2 * criticalParam R)
    have hcrit_pos : 0 < criticalParam R :=
      lt_of_lt_of_le (by norm_num) (one_half_le_criticalParam hRlin hR hRne)
    have hc_lt : c < kappaModulus R := by
      dsimp only [c]
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ (by positivity)] at hgt
      linarith
    have hc_pos : 0 < c := by dsimp only [c]; positivity
    have hcrit_ge : (1 / 2 : ℝ) ≤ criticalParam R := one_half_le_criticalParam hRlin hR hRne
    have hc_le1 : c ≤ 1 := by
      dsimp only [c]
      rw [div_le_one (by positivity)]
      linarith
    have hc_avg : IsKappaAveraged c R := by
      rw [isKappaAveraged_linear_iff hRlin hc_pos hc_le1]
      intro x
      by_cases hx : x ∈ Function.fixedPoints R
      · have hRx : R x = x := hx
        simp [hRx]
      · have hle : criticalParam R ≤ pointwiseOptimalStep R x :=
          criticalParam_le_of_notMem hRlin hR hx
        have hne : x - R x ≠ 0 := sub_ne_zero.mpr (fun h ↦ hx h.symm)
        have hnorm_pos : 0 < ‖x - R x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
        rw [pointwiseOptimalStep_def, le_div_iff₀ hnorm_pos] at hle
        dsimp only [c]
        have hmul : 2 * (1 / (2 * criticalParam R)) * ⟪x, x - R x⟫_ℝ =
            ⟪x, x - R x⟫_ℝ / criticalParam R := by
          field_simp [hcrit_pos.ne']
        rw [hmul, le_div_iff₀ hcrit_pos]
        linarith
    have hκ_le : kappaModulus R ≤ c :=
      csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hc_pos.le, hc_le1⟩, hc_avg⟩
    linarith
  · refine le_csInf hne_set ?_
    rintro _ ⟨x, ⟨-, hx⟩, rfl⟩
    have hineq := (isKappaAveraged_linear_iff hRlin hκ0 hκ1).mp hκ_avg x
    have hne : x - R x ≠ 0 := sub_ne_zero.mpr (fun h ↦ hx h.symm)
    have hnorm_pos : 0 < ‖x - R x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    have hlamx := one_half_le_pointwiseOptimalStep hRlin hR hx
    have hinner_pos : 0 < ⟪x, x - R x⟫_ℝ := by
      rw [pointwiseOptimalStep_def, le_div_iff₀ hnorm_pos] at hlamx
      linarith
    rw [pointwiseOptimalStep_def, div_le_div_iff₀ (by positivity) hnorm_pos]
    linarith

/-- In a real inner product space, for a linear nonexpansive operator `R : X → X` with `R ≠ id`,
`1 / 2 < criticalParam R ↔ kappaModulus R < 1`. -/
theorem criticalParam_gt_one_half_iff_kappaModulus_lt_one {R : X → X} (hRlin : IsLinearMap ℝ R)
    (hR : LipschitzWith 1 R) (hRne : R ≠ id) :
    (1 / 2 : ℝ) < criticalParam R ↔ kappaModulus R < 1 := by
  rw [criticalParam_eq_inv_two_mul_kappaModulus hRlin hR hRne]
  have hκ0 : 0 < kappaModulus R := kappaModulus_pos_of_ne_id hRlin hR hRne
  rw [lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- In a real Hilbert space, if `R : X → X` is linear and `κ`-averaged for some `κ ∈ Set.Ioo 0 1`,
`0 < δ`, and `mu : ℕ → ℝ` satisfies `∀ n, δ ≤ mu n ∧ mu n ≤ 1 / κ - δ`, then for any `x₀ : X`,
`relaxedSeq R mu x₀` converges strongly to `fixProj R x₀`. -/
theorem main_theorem_averaged [CompleteSpace X] {R : X → X} (hRlin : IsLinearMap ℝ R) {κ : ℝ}
    (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) (hRavg : IsKappaAveraged κ R) {mu : ℕ → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hband : ∀ n : ℕ, δ ≤ mu n ∧ mu n ≤ 1 / κ - δ) (x₀ : X) :
    Tendsto (relaxedSeq R mu x₀) atTop (𝓝 (fixProj R x₀)) := by
  let N : X → X := fun x ↦ κ⁻¹ • (R x - (1 - κ) • x)
  have hN_lip : LipschitzWith 1 N := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    obtain ⟨M, hM, hRM⟩ := hRavg.2
    have hNM : ∀ z, N z = M z := fun z ↦ by
      dsimp only [N]
      rw [hRM z, add_sub_cancel_left, inv_smul_smul₀ hκ.1.ne']
    rw [hNM x, hNM y]
    simpa [dist_eq_norm] using hM.dist_le_mul x y
  have hN_lin : IsLinearMap ℝ N := by
    refine ⟨fun x y ↦ ?_, fun c x ↦ ?_⟩
    · dsimp only [N]
      rw [hRlin.map_add, smul_add]
      module
    · dsimp only [N]
      rw [hRlin.map_smul]
      module
  have hfix : Function.fixedPoints N = Function.fixedPoints R := by
    ext x
    simp only [Function.mem_fixedPoints_iff]
    constructor
    · intro hNx
      have h1 := congrArg (fun z ↦ κ • z + (1 - κ) • x) hNx
      dsimp only [N] at h1
      rw [smul_inv_smul₀ hκ.1.ne', sub_add_cancel] at h1
      have h2 : R x = κ • x + (1 - κ) • x := h1
      rw [← add_smul, add_sub_cancel, one_smul] at h2
      exact h2
    · intro hRx
      dsimp only [N]
      have hRx' : R x = x := hRx
      rw [hRx', show x - (1 - κ) • x = κ • x by module, inv_smul_smul₀ hκ.1.ne']
  let ε : ℝ := κ * δ
  let lam : ℕ → ℝ := fun n ↦ κ * mu n
  have hε : 0 < ε := mul_pos hκ.1 hδ
  have hband' : ∀ n : ℕ, ε ≤ lam n ∧ lam n ≤ 1 - ε := fun n ↦ by
    have hn := hband n
    refine ⟨mul_le_mul_of_nonneg_left hn.1 hκ.1.le, ?_⟩
    have hmul : κ * mu n ≤ κ * (1 / κ - δ) := mul_le_mul_of_nonneg_left hn.2 hκ.1.le
    have hsimp : κ * (1 / κ - δ) = 1 - ε := by
      dsimp only [ε]
      field_simp [hκ.1.ne']
    exact hsimp ▸ hmul
  have hseq : relaxedSeq N lam x₀ = relaxedSeq R mu x₀ := by
    ext n
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [relaxedSeq_succ, relaxedSeq_succ, ih, relaxedOp_apply, relaxedOp_apply]
      dsimp only [N, lam]
      have hsub : (1 - κ * mu k) • relaxedSeq R mu x₀ k +
          (κ * mu k) • κ⁻¹ • (R (relaxedSeq R mu x₀ k) - (1 - κ) • relaxedSeq R mu x₀ k) =
          (1 - κ * mu k) • relaxedSeq R mu x₀ k +
            mu k • (R (relaxedSeq R mu x₀ k) - (1 - κ) • relaxedSeq R mu x₀ k) := by
        rw [smul_smul]
        congr 2
        field_simp [hκ.1.ne']
      rw [hsub]
      module
  have hproj : fixProj N x₀ = fixProj R x₀ := by
    rw [fixProj_def, fixProj_def, hfix]
  have hconv := main_theorem_linear hN_lin hN_lip hε hband' x₀
  rwa [hseq, hproj] at hconv

/-- In a real Hilbert space, if `R : X →L[ℝ] X` is `κ`-averaged for some `κ ∈ Set.Ioo 0 1`, `0 < δ`,
and `mu : ℕ → ℝ` satisfies `∀ n, δ ≤ mu n ∧ mu n ≤ 1 / κ - δ`, then for any `x₀ : X`,
`relaxedSeq R mu x₀` converges strongly to `fixProj R x₀`. -/
theorem main_theorem_averaged_clm [CompleteSpace X] {R : X →L[ℝ] X} {κ : ℝ}
    (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) (hRavg : IsKappaAveraged κ R) {mu : ℕ → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hband : ∀ n : ℕ, δ ≤ mu n ∧ mu n ≤ 1 / κ - δ) (x₀ : X) :
    Tendsto (relaxedSeq R mu x₀) atTop (𝓝 (fixProj R x₀)) :=
  main_theorem_averaged R.toLinearMap.isLinear hκ hRavg hδ hband x₀

end AveragedMappings

section AffineMappings

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- In a real Hilbert space, for linear nonexpansive `R : X → X`, `b : X`, and
`S x := R x + b` with `(Function.fixedPoints S).Nonempty`, there exists `a : X` such that
`b = a - R a`, `Function.fixedPoints S = (fun w ↦ a + w) '' Function.fixedPoints R`,
`∀ x, fixProj S x = a + fixProj R (x - a)`, and `∀ x, R x + b = a + R (x - a)` (`\label{f:BLM}`). -/
theorem affine_fixedPoints_shift [CompleteSpace X] {R : X → X} (hRlin : IsLinearMap ℝ R)
    (hR : LipschitzWith 1 R) (b : X)
    (hSfix : (Function.fixedPoints (fun x ↦ R x + b)).Nonempty) :
    ∃ a : X, b = a - R a ∧
      Function.fixedPoints (fun x ↦ R x + b) =
        (fun w ↦ a + w) '' Function.fixedPoints R ∧
      (∀ x : X, fixProj (fun x ↦ R x + b) x = a + fixProj R (x - a)) ∧
      (∀ x : X, R x + b = a + R (x - a)) := by
  obtain ⟨a, ha⟩ := hSfix
  have ha' : R a + b = a := ha
  have hb : b = a - R a := eq_sub_of_add_eq' ha'
  have hS_eq : ∀ x : X, R x + b = a + R (x - a) := fun x ↦ by
    rw [hb, hRlin.map_sub]
    abel
  have hfix_eq : Function.fixedPoints (fun x ↦ R x + b) =
      (fun w ↦ a + w) '' Function.fixedPoints R := by
    ext x
    simp only [Function.mem_fixedPoints_iff, mem_image]
    constructor
    · intro hx
      refine ⟨x - a, ?_, add_sub_cancel a x⟩
      have h1 : a + R (x - a) = x := (hS_eq x).symm.trans hx
      exact eq_sub_of_add_eq ((add_comm a (R (x - a))).symm.trans h1)
    · rintro ⟨w, hw, rfl⟩
      have hw' : R w = w := hw
      rw [hS_eq (a + w), add_sub_cancel_left, hw']
  have hproj_eq : ∀ x : X, fixProj (fun x ↦ R x + b) x = a + fixProj R (x - a) := fun x ↦ by
    have ⟨hne, hcl, hconv⟩ := fixedPoints_nonempty_closed_convex hRlin hR
    rw [fixProj_def, hfix_eq, convexProjection_vadd hne hcl hconv a x, ← fixProj_def]
  exact ⟨a, hb, hfix_eq, hproj_eq, hS_eq⟩

/-- Single-step translation identity `relaxedOp (fun z ↦ R z + b) t u = a + relaxedOp R t (u - a)`
whenever `∀ x, R x + b = a + R (x - a)`. -/
theorem relaxedOp_affine_eq {R : X → X} {a b : X} (hb : ∀ x : X, R x + b = a + R (x - a)) :
    ∀ t : ℝ, ∀ u : X, relaxedOp (fun z ↦ R z + b) t u = a + relaxedOp R t (u - a) := by
  intro t u
  rw [relaxedOp_apply, hb u, relaxedOp_apply]
  module

/-- For any `R : X → X` and `a b : X` satisfying `∀ x, R x + b = a + R (x - a)`, any
`lam : ℕ → ℝ`, `x₀ : X`, and `n : ℕ`,
`relaxedOpComp (fun x ↦ R x + b) lam n x₀ = a + relaxedOpComp R lam n (x₀ - a)`
(`\label{c:BLM}`). -/
theorem relaxedOpComp_affine_eq {R : X → X} {a b : X}
    (hb : ∀ x : X, R x + b = a + R (x - a)) (lam : ℕ → ℝ) (x₀ : X) (n : ℕ) :
    relaxedOpComp (fun x ↦ R x + b) lam n x₀ = a + relaxedOpComp R lam n (x₀ - a) := by
  induction n with
  | zero =>
    rw [relaxedOpComp_zero, relaxedOpComp_zero, relaxedOp_apply, hb x₀, relaxedOp_apply]
    module
  | succ k ih =>
    rw [relaxedOpComp_succ, relaxedOpComp_succ, ih, relaxedOp_apply, hb, add_sub_cancel_left,
      relaxedOp_apply]
    module

/-- In a real Hilbert space, for linear nonexpansive `R : X → X`, `b : X`,
`(Function.fixedPoints (fun x ↦ R x + b)).Nonempty`, `0 < ε`, and
`∀ n, ε ≤ lam n ∧ lam n ≤ 1 - ε`, `relaxedSeq (fun x ↦ R x + b) lam x₀` converges strongly to
`fixProj (fun x ↦ R x + b) x₀` (`\label{t:mainaffine}`). -/
theorem main_theorem_affine [CompleteSpace X] {R : X → X} (hRlin : IsLinearMap ℝ R)
    (hR : LipschitzWith 1 R) (b : X) (hSfix : (Function.fixedPoints (fun x ↦ R x + b)).Nonempty)
    {lam : ℕ → ℝ} {ε : ℝ} (hε : 0 < ε) (hband : ∀ n : ℕ, ε ≤ lam n ∧ lam n ≤ 1 - ε)
    (x₀ : X) :
    Tendsto (relaxedSeq (fun x ↦ R x + b) lam x₀) atTop
      (𝓝 (fixProj (fun x ↦ R x + b) x₀)) := by
  obtain ⟨a, -, -, hproj, hS_eq⟩ := affine_fixedPoints_shift hRlin hR b hSfix
  have hconv : Tendsto (relaxedSeq R lam (x₀ - a)) atTop (𝓝 (fixProj R (x₀ - a))) :=
    main_theorem_linear hRlin hR hε hband (x₀ - a)
  have hadd : Tendsto (fun n ↦ a + relaxedSeq R lam (x₀ - a) n) atTop
      (𝓝 (a + fixProj R (x₀ - a))) := tendsto_const_nhds.add hconv
  have hseq : relaxedSeq (fun x ↦ R x + b) lam x₀ = fun n ↦ a + relaxedSeq R lam (x₀ - a) n := by
    ext n
    cases n with
    | zero => simp
    | succ k =>
      rw [relaxedSeq_succ_eq_relaxedOpComp, relaxedOpComp_affine_eq hS_eq lam x₀ k,
        relaxedSeq_succ_eq_relaxedOpComp]
  rw [hseq, hproj x₀]
  exact hadd

/-- Continuous-linear-map version of `main_theorem_affine` (`\label{t:mainaffine}`): in a real
Hilbert space, for `R : X →L[ℝ] X` with `‖R‖ ≤ 1`, `b : X`,
`(Function.fixedPoints (fun x ↦ R x + b)).Nonempty`, `0 < ε`, and
`∀ n, ε ≤ lam n ∧ lam n ≤ 1 - ε`, `relaxedSeq (fun x ↦ R x + b) lam x₀` converges strongly to
`fixProj (fun x ↦ R x + b) x₀`. -/
theorem main_theorem_affine_clm [CompleteSpace X] {R : X →L[ℝ] X} (hR : ‖R‖ ≤ 1) (b : X)
    (hSfix : (Function.fixedPoints (fun x ↦ R x + b)).Nonempty) {lam : ℕ → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hband : ∀ n : ℕ, ε ≤ lam n ∧ lam n ≤ 1 - ε) (x₀ : X) :
    Tendsto (relaxedSeq (fun x ↦ R x + b) lam x₀) atTop
      (𝓝 (fixProj (fun x ↦ R x + b) x₀)) :=
  main_theorem_affine R.toLinearMap.isLinear (R.lipschitzWith.weaken hR) b hSfix hε hband x₀

end AffineMappings

section AdaptiveBBR

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Adaptive relaxation parameter `λ_x` at iterate `x` in a real inner product space
(`\label{t:aBBR}`): equals `1 / 2` when `x ∈ Function.fixedPoints R` (since the adaptive step
keeps `x` unchanged), and `min (pointwiseOptimalStep R x) (1 - ε)` otherwise. -/
noncomputable def abBRParam (R : X → X) (ε : ℝ) (x : X) : ℝ := by
  classical
  exact if x ∈ Function.fixedPoints R then 1 / 2 else min (pointwiseOptimalStep R x) (1 - ε)

/-- Single step of the adaptive Baillon--Bruck--Reich (`aBBR`) iteration (`\label{t:aBBR}`):
returns `x` when `x ∈ Function.fixedPoints R`, and `relaxedOp R (abBRParam R ε x) x` otherwise. -/
noncomputable def abBRStep (R : X → X) (ε : ℝ) (x : X) : X := by
  classical
  exact if x ∈ Function.fixedPoints R then x else relaxedOp R (abBRParam R ε x) x

/-- Sequence generated by iterating `abBRStep R ε` from `x₀` (`\label{t:aBBR}`). -/
noncomputable def abBRSeq (R : X → X) (ε : ℝ) (x₀ : X) : ℕ → X
  | 0 => x₀
  | n + 1 => abBRStep R ε (abBRSeq R ε x₀ n)

/-- Initial iterate `abBRSeq R ε x₀ 0 = x₀`. -/
@[simp, grind =]
theorem abBRSeq_zero (R : X → X) (ε : ℝ) (x₀ : X) : abBRSeq R ε x₀ 0 = x₀ := rfl

/-- Recursive step `abBRSeq R ε x₀ (n + 1) = abBRStep R ε (abBRSeq R ε x₀ n)`. -/
@[simp, grind =]
theorem abBRSeq_succ (R : X → X) (ε : ℝ) (x₀ : X) (n : ℕ) :
    abBRSeq R ε x₀ (n + 1) = abBRStep R ε (abBRSeq R ε x₀ n) := rfl

/-- On any iterate `x`, `abBRStep R ε x = relaxedOp R (abBRParam R ε x) x`. -/
theorem abBRStep_eq_relaxedOp (R : X → X) (ε : ℝ) (x : X) :
    abBRStep R ε x = relaxedOp R (abBRParam R ε x) x := by
  classical
  dsimp only [abBRStep, abBRParam]
  split_ifs with hx
  · exact (relaxedOp_eq_self_of_isFixedPt hx (1 / 2)).symm
  · rfl

/-- In a real inner product space, for linear nonexpansive `R : X → X`, `ε ≤ 1 / 2`, and any
`x : X`, `abBRParam R ε x ∈ Set.Icc (1 / 2) (1 - ε)`. -/
theorem abBRParam_mem_Icc {R : X → X} (hRlin : IsLinearMap ℝ R) (hR : LipschitzWith 1 R)
    {ε : ℝ} (hε1 : ε ≤ 1 / 2) (x : X) :
    abBRParam R ε x ∈ Set.Icc (1 / 2 : ℝ) (1 - ε) := by
  classical
  dsimp only [abBRParam]
  split_ifs with hx
  · exact ⟨le_rfl, by linarith⟩
  · have hlamx := one_half_le_pointwiseOptimalStep hRlin hR hx
    exact ⟨le_min hlamx (by linarith), min_le_right _ _⟩

/-- In a real Hilbert space, for any linear nonexpansive `R : X → X`, `0 < ε`, `ε ≤ 1 / 2`, and
`x₀ : X`, the adaptive sequence `abBRSeq R ε x₀` converges strongly to `fixProj R x₀`
(`\label{t:aBBR}`). -/
theorem abBR_convergence [CompleteSpace X] {R : X → X} (hRlin : IsLinearMap ℝ R)
    (hR : LipschitzWith 1 R) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (x₀ : X) :
    Tendsto (abBRSeq R ε x₀) atTop (𝓝 (fixProj R x₀)) := by
  let lam : ℕ → ℝ := fun n ↦ abBRParam R ε (abBRSeq R ε x₀ n)
  have hband : ∀ n : ℕ, (1 / 2 : ℝ) ≤ lam n ∧ lam n ≤ 1 - ε :=
    fun n ↦ abBRParam_mem_Icc hRlin hR hε1 (abBRSeq R ε x₀ n)
  have hband' : ∀ n : ℕ, ε ≤ lam n ∧ lam n ≤ 1 - ε := fun n ↦
    ⟨hε1.trans (hband n).1, (hband n).2⟩
  have hseq : abBRSeq R ε x₀ = relaxedSeq R lam x₀ := by
    ext n
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [abBRSeq_succ, relaxedSeq_succ, ← ih, abBRStep_eq_relaxedOp]
  rw [hseq]
  exact main_theorem_linear hRlin hR hε0 hband' x₀

/-- Continuous-linear-map version of `abBR_convergence` (`\label{t:aBBR}`): in a real Hilbert
space, for `R : X →L[ℝ] X` with `‖R‖ ≤ 1`, `0 < ε`, `ε ≤ 1 / 2`, and `x₀ : X`, `abBRSeq R ε x₀`
converges strongly to `fixProj R x₀`. -/
theorem abBR_convergence_clm [CompleteSpace X] {R : X →L[ℝ] X} (hR : ‖R‖ ≤ 1) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (x₀ : X) :
    Tendsto (abBRSeq R ε x₀) atTop (𝓝 (fixProj R x₀)) :=
  abBR_convergence R.toLinearMap.isLinear (R.lipschitzWith.weaken hR) hε0 hε1 x₀

end AdaptiveBBR

end Papers.arxiv_2404_04402
