module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Li, Bruno Clerckx, "Non-Reciprocal
   Beyond Diagonal RIS: Multiport Network Models and Performance Benefits in Full-Duplex
   Systems", arXiv:2411.04370 (v1), https://arxiv.org/abs/2411.04370v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04370.ChannelReduction

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Channel-Strength Bounds, Alignment Conditions, and Reciprocal Design (`arXiv:2411.04370v1`)

This module formalizes Sections IV.B and IV.C of Hongyu Li and Bruno Clerckx,
*Non-Reciprocal Beyond Diagonal RIS: Multiport Network Models and Performance Benefits in
Full-Duplex Systems* (`arXiv:2411.04370v1`):

1. **Section IV.B Upper Bounds** (Eqs. (30), (32), (34), (36)):
   `strengthSS_D_le_maxStrengthSS_D`, `strengthSS_U_le_maxStrengthSS_U`,
   `strengthNoSS_D_le_maxStrengthNoSS_D`, and `strengthNoSS_U_le_maxStrengthNoSS_U`.
2. **Section IV.B Equality Conditions** (Eqs. (31), (33), (35), (37)):
   sufficiency (`*_of_cond`), exact equivalences (`*_iff`), and phase-invariant
   characterizations (`*_iff_exists_phase`).
3. **Section IV.C Transpose Equivalences** (Eqs. (33) ↔ (38), (37) ↔ (39)):
   `strengthSS_U_eq_transpose`, `strengthNoSS_U_eq_transpose`, `condUplink_iff_transpose`,
   `condUplinkSS_iff_transpose`, and `condUplinkNoSS_iff_transpose`.
4. **Section IV.C Symmetric Unitary Two-Vector Attainment & Reciprocal Limits**:
   `exists_symm_unitary_mulVec_eq` (Takagi factorization `Θ = Qᵀ * Q` mapping `u ↦ w`),
   simultaneous-achievement characterizations (`exists_symm_unitary_condSS_iff`,
   `exists_symm_unitary_condNoSS_iff`, `exists_symm_unitary_maxStrengthSS_iff`,
   `exists_symm_unitary_maxStrengthNoSS_iff`), and the explicit `Fin 3` misaligned counterexample
   `exists_misaligned_not_symm_unitary_maxStrength`.

## Source correspondence

- `FINAL_VERSION.tex` Sec. IV.B, Eqs. (30)–(37): `strengthSS_D_le_maxStrengthSS_D` through
  `strengthNoSS_U_eq_maxStrengthNoSS_U_iff`.
- `FINAL_VERSION.tex` Sec. IV.C, Eqs. (38)–(39): `strengthSS_U_eq_transpose`,
  `strengthNoSS_U_eq_transpose`, `condUplink_iff_transpose`, `condUplinkSS_iff_transpose`,
  `condUplinkNoSS_iff_transpose`, `exists_symm_unitary_mulVec_eq`,
  `exists_symm_unitary_condSS_iff`, `exists_symm_unitary_condNoSS_iff`,
  `exists_symm_unitary_maxStrengthSS_iff`, `exists_symm_unitary_maxStrengthNoSS_iff`,
  `exists_misaligned_not_symm_unitary_maxStrength`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_04370

open Matrix
open scoped InnerProductSpace

/-! ### 1. Euclidean Helpers and Section IV.B Upper Bounds -/

section UpperBounds

private lemma inner_toLp_star_left {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    ⟪WithLp.toLp 2 (star u), WithLp.toLp 2 v⟫_ℂ = u ⬝ᵥ v := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

private lemma norm_toLp_star {ι : Type*} [Fintype ι] (u : ι → ℂ) :
    ‖WithLp.toLp 2 (star u)‖ = ‖WithLp.toLp 2 u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp [EuclideanSpace.norm_sq_eq]

private lemma norm_toLp_pos_of_ne_zero {ι : Type*} [Fintype ι] {v : ι → ℂ} (hv : v ≠ 0) :
    0 < ‖WithLp.toLp 2 v‖ :=
  norm_pos_iff.mpr fun h ↦ hv (funext fun i ↦ congrFun (congrArg WithLp.ofLp h) i)

private lemma eq_norm_smul_normalizeVec {ι : Type*} [Fintype ι] {v : ι → ℂ} (hv : v ≠ 0) :
    v = (‖WithLp.toLp 2 v‖ : ℂ) • normalizeVec v := by
  have hpos := norm_toLp_pos_of_ne_zero hv
  rw [normalizeVec_def, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne'),
    one_smul]

private lemma dotProduct_star_normalizeVec {ι : Type*} [Fintype ι] {v : ι → ℂ} (hv : v ≠ 0) :
    v ⬝ᵥ star (normalizeVec v) = (‖WithLp.toLp 2 v‖ : ℂ) := by
  have hpos := norm_toLp_pos_of_ne_zero hv
  have hsum : v ⬝ᵥ star v = ((‖WithLp.toLp 2 v‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_toLp_star_left v (star v), inner_self_eq_norm_sq_to_K, norm_toLp_star,
      Complex.ofReal_pow]
    rfl
  have hstar : star (normalizeVec v) = ((‖WithLp.toLp 2 v‖ : ℂ)⁻¹) • star v := by
    rw [normalizeVec_def]; ext i; simp
  rw [hstar, dotProduct_smul, hsum, smul_eq_mul, Complex.ofReal_pow, sq]
  field_simp [hpos.ne']

private lemma inner_toLp_mulVec_of_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θ : Matrix ι ι ℂ} (hΘ : Θ ∈ Matrix.unitaryGroup ι ℂ) (u v : ι → ℂ) :
    ⟪WithLp.toLp 2 (Θ *ᵥ u), WithLp.toLp 2 (Θ *ᵥ v)⟫_ℂ =
      ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫_ℂ := by
  have hU : Θᴴ * Θ = 1 := by
    simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hΘ
  simp only [PiLp.inner_apply, RCLike.inner_apply', Matrix.mulVec, dotProduct]
  calc ∑ i : ι, (starRingEnd ℂ) (∑ j : ι, Θ i j * u j) * ∑ k : ι, Θ i k * v k
      = ∑ i : ι, ∑ j : ι, ∑ k : ι,
          (starRingEnd ℂ) (u j) * ((starRingEnd ℂ) (Θ i j) * Θ i k) * v k := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ j : ι, ∑ k : ι, (starRingEnd ℂ) (u j) * (Θᴴ * Θ) j k * v k := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
          Finset.sum_mul, Finset.mul_sum]
    _ = ∑ j : ι, (starRingEnd ℂ) (u j) * v j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hU]; simp [Matrix.one_apply]

private lemma norm_toLp_mulVec_of_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θ : Matrix ι ι ℂ} (hΘ : Θ ∈ Matrix.unitaryGroup ι ℂ) (v : ι → ℂ) :
    ‖WithLp.toLp 2 (Θ *ᵥ v)‖ = ‖WithLp.toLp 2 v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (WithLp.toLp 2 (Θ *ᵥ v))
  have h2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (WithLp.toLp 2 v)
  rw [inner_toLp_mulVec_of_mem_unitaryGroup hΘ v v] at h1
  simpa [← Complex.ofReal_pow] using congrArg Complex.re (h1.symm.trans h2)

private lemma norm_dotProduct_mulVec_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θ : Matrix ι ι ℂ} (hΘ : Θ ∈ Matrix.unitaryGroup ι ℂ) (u v : ι → ℂ) :
    ‖u ⬝ᵥ (Θ *ᵥ v)‖ ≤ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  rw [← inner_toLp_star_left u (Θ *ᵥ v)]
  calc ‖⟪WithLp.toLp 2 (star u), WithLp.toLp 2 (Θ *ᵥ v)⟫_ℂ‖
      ≤ ‖WithLp.toLp 2 (star u)‖ * ‖WithLp.toLp 2 (Θ *ᵥ v)‖ := norm_inner_le_norm _ _
    _ = ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
        rw [norm_toLp_star, norm_toLp_mulVec_of_mem_unitaryGroup hΘ]

/-- Downlink channel-strength upper bound $\bar{P}_D \le \bar{P}_D^{\max}$ with structural
scattering, Eq. (30). -/
theorem strengthSS_D_le_maxStrengthSS_D {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h_RDI h_BI : ι → ℂ) {Θ : Matrix ι ι ℂ} (hΘ : Θ ∈ Matrix.unitaryGroup ι ℂ) :
    strengthSS_D h_RDI h_BI Θ ≤ maxStrengthSS_D h_RDI h_BI := by
  rw [strengthSS_D_def, maxStrengthSS_D_def, Complex.normSq_eq_norm_sq,
    Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
  have htri : ‖h_RDI ⬝ᵥ (Θ *ᵥ h_BI) - h_RDI ⬝ᵥ h_BI‖ ≤
      ‖h_RDI ⬝ᵥ h_BI‖ + ‖WithLp.toLp 2 h_RDI‖ * ‖WithLp.toLp 2 h_BI‖ := by
    calc ‖h_RDI ⬝ᵥ (Θ *ᵥ h_BI) - h_RDI ⬝ᵥ h_BI‖
        ≤ ‖h_RDI ⬝ᵥ (Θ *ᵥ h_BI)‖ + ‖h_RDI ⬝ᵥ h_BI‖ := norm_sub_le _ _
      _ ≤ ‖WithLp.toLp 2 h_RDI‖ * ‖WithLp.toLp 2 h_BI‖ + ‖h_RDI ⬝ᵥ h_BI‖ :=
          add_le_add (norm_dotProduct_mulVec_le hΘ h_RDI h_BI) le_rfl
      _ = ‖h_RDI ⬝ᵥ h_BI‖ + ‖WithLp.toLp 2 h_RDI‖ * ‖WithLp.toLp 2 h_BI‖ := add_comm _ _
  exact pow_le_pow_left₀ (norm_nonneg _) htri 2

/-- Uplink channel-strength upper bound $\bar{P}_U \le \bar{P}_U^{\max}$ with structural
scattering, Eq. (32). -/
theorem strengthSS_U_le_maxStrengthSS_U {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h_BI h_ITU : ι → ℂ) {Θ : Matrix ι ι ℂ} (hΘ : Θ ∈ Matrix.unitaryGroup ι ℂ) :
    strengthSS_U h_BI h_ITU Θ ≤ maxStrengthSS_U h_BI h_ITU := by
  rw [strengthSS_U_def, ← strengthSS_D_def, maxStrengthSS_U_def, dotProduct_comm h_ITU h_BI,
    mul_comm ‖WithLp.toLp 2 h_ITU‖, ← maxStrengthSS_D_def]
  exact strengthSS_D_le_maxStrengthSS_D h_BI h_ITU hΘ

/-- Downlink channel-strength upper bound $\tilde{P}_D \le \tilde{P}_D^{\max}$ without
structural scattering, Eq. (34). -/
theorem strengthNoSS_D_le_maxStrengthNoSS_D {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h_RDI h_BI : ι → ℂ) {Θ : Matrix ι ι ℂ} (hΘ : Θ ∈ Matrix.unitaryGroup ι ℂ) :
    strengthNoSS_D h_RDI h_BI Θ ≤ maxStrengthNoSS_D h_RDI h_BI := by
  rw [strengthNoSS_D_def, maxStrengthNoSS_D_def, Complex.normSq_eq_norm_sq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_dotProduct_mulVec_le hΘ h_RDI h_BI) 2

/-- Uplink channel-strength upper bound $\tilde{P}_U \le \tilde{P}_U^{\max}$ without structural
scattering, Eq. (36). -/
theorem strengthNoSS_U_le_maxStrengthNoSS_U {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h_BI h_ITU : ι → ℂ) {Θ : Matrix ι ι ℂ} (hΘ : Θ ∈ Matrix.unitaryGroup ι ℂ) :
    strengthNoSS_U h_BI h_ITU Θ ≤ maxStrengthNoSS_U h_BI h_ITU := by
  rw [strengthNoSS_U_def, ← strengthNoSS_D_def, maxStrengthNoSS_U_def, mul_comm,
    ← maxStrengthNoSS_D_def]
  exact strengthNoSS_D_le_maxStrengthNoSS_D h_BI h_ITU hΘ

end UpperBounds

/-! ### 2. Section IV.B Exact Equality Conditions -/

section EqualityConditions

private lemma inner_eq_smul_of_norm_eq_one {ι : Type*} [Fintype ι]
    {x y : EuclideanSpace ℂ ι} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hinner : ‖⟪x, y⟫_ℂ‖ = 1) :
    ⟪x, y⟫_ℂ • x = y := by
  set c : ℂ := ⟪x, y⟫_ℂ
  have hsq : ‖c • x - y‖ ^ 2 = 0 := by
    rw [norm_sub_sq (𝕜 := ℂ) (c • x) y, norm_smul, hx, hy, mul_one, hinner, one_pow,
      inner_smul_left]
    have hre : RCLike.re (starRingEnd ℂ c * c) = 1 := by rw [RCLike.conj_mul, hinner]; simp
    simp only [RCLike.re_to_complex] at hre ⊢
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

private lemma dotProduct_mulVec_normalized_setup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u v : ι → ℂ} (hu : u ≠ 0) (hv : v ≠ 0) {Θ : Matrix ι ι ℂ}
    (hΘ : Θ ∈ Matrix.unitaryGroup ι ℂ) :
    let c := ⟪WithLp.toLp 2 (star (normalizeVec u)), WithLp.toLp 2 (Θ *ᵥ normalizeVec v)⟫_ℂ
    0 < ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ ∧ ‖c‖ ≤ 1 ∧
      u ⬝ᵥ (Θ *ᵥ v) = ((‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ : ℝ) : ℂ) * c ∧
      (‖c‖ = 1 → c • star (normalizeVec u) = Θ *ᵥ normalizeVec v) := by
  intro c
  have hu0 : ‖WithLp.toLp 2 (star (normalizeVec u))‖ = 1 := by
    rw [norm_toLp_star]; exact norm_normalizeVec hu
  have hv0 : ‖WithLp.toLp 2 (Θ *ᵥ normalizeVec v)‖ = 1 := by
    rw [norm_toLp_mulVec_of_mem_unitaryGroup hΘ]; exact norm_normalizeVec hv
  refine ⟨mul_pos (norm_toLp_pos_of_ne_zero hu) (norm_toLp_pos_of_ne_zero hv), ?_, ?_, ?_⟩
  · calc ‖c‖ ≤ ‖WithLp.toLp 2 (star (normalizeVec u))‖ *
            ‖WithLp.toLp 2 (Θ *ᵥ normalizeVec v)‖ := norm_inner_le_norm _ _
      _ = 1 := by rw [hu0, hv0, mul_one]
  · conv_lhs => rw [eq_norm_smul_normalizeVec hu, eq_norm_smul_normalizeVec hv]
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, ← inner_toLp_star_left,
      smul_eq_mul, smul_eq_mul, Complex.ofReal_mul]
    ring
  · intro hc
    exact funext fun i ↦ congrFun (congrArg WithLp.ofLp
      (inner_eq_smul_of_norm_eq_one hu0 hv0 hc)) i

private lemma strengthSS_D_eq_of_phase {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h_RDI h_BI : ι → ℂ} (hRDI : h_RDI ≠ 0) (hBI : h_BI ≠ 0) {Θ : Matrix ι ι ℂ}
    {c : ℂ} (hc : ‖c‖ = 1) (hcond : c • star (normalizeVec h_RDI) = Θ *ᵥ normalizeVec h_BI)
    (hphase : h_RDI ⬝ᵥ h_BI ≠ 0 → c = alphaD h_RDI h_BI) :
    strengthSS_D h_RDI h_BI Θ = maxStrengthSS_D h_RDI h_BI := by
  rw [strengthSS_D_def, maxStrengthSS_D_def, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
  have hmul : h_RDI ⬝ᵥ (Θ *ᵥ h_BI) =
      ((‖WithLp.toLp 2 h_RDI‖ * ‖WithLp.toLp 2 h_BI‖ : ℝ) : ℂ) * c := by
    conv_lhs => rw [eq_norm_smul_normalizeVec hBI]
    rw [Matrix.mulVec_smul, dotProduct_smul, ← hcond, dotProduct_smul,
      dotProduct_star_normalizeVec hRDI, smul_eq_mul, smul_eq_mul, Complex.ofReal_mul]
    ring
  rw [hmul, Complex.normSq_eq_norm_sq]
  by_cases hdot : h_RDI ⬝ᵥ h_BI = 0
  · rw [hdot, sub_zero, norm_zero, zero_add, norm_mul, hc, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  · have hz : -(h_RDI ⬝ᵥ h_BI) = ((‖h_RDI ⬝ᵥ h_BI‖ : ℝ) : ℂ) * alphaD h_RDI h_BI := by
      rw [alphaD_def]; simpa [norm_neg] using (norm_mul_phaseFactor (-(h_RDI ⬝ᵥ h_BI))).symm
    have hdiff : ((‖WithLp.toLp 2 h_RDI‖ * ‖WithLp.toLp 2 h_BI‖ : ℝ) : ℂ) * c - h_RDI ⬝ᵥ h_BI =
        ((‖h_RDI ⬝ᵥ h_BI‖ + ‖WithLp.toLp 2 h_RDI‖ * ‖WithLp.toLp 2 h_BI‖ : ℝ) : ℂ) *
          alphaD h_RDI h_BI := by
      rw [hphase hdot, sub_eq_add_neg, hz, Complex.ofReal_add]; ring
    rw [hdiff, norm_mul, alphaD_def, norm_phaseFactor, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (add_nonneg (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)))]

/-- Sufficiency of the structural-scattering downlink alignment condition Eq. (31). -/
theorem strengthSS_D_eq_maxStrengthSS_D_of_cond {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h_RDI h_BI : ι → ℂ} (hRDI : h_RDI ≠ 0) (hBI : h_BI ≠ 0) {Θ : Matrix ι ι ℂ}
    (hcond : alphaD h_RDI h_BI • star (normalizeVec h_RDI) = Θ *ᵥ normalizeVec h_BI) :
    strengthSS_D h_RDI h_BI Θ = maxStrengthSS_D h_RDI h_BI :=
  strengthSS_D_eq_of_phase hRDI hBI (by rw [alphaD_def, norm_phaseFactor]) hcond (fun _ ↦ rfl)

/-- Phase-invariant exact equivalence for structural-scattering downlink maximization (valid
whether or not `h_RDI ⬝ᵥ h_BI = 0`). -/
theorem strengthSS_D_eq_maxStrengthSS_D_iff_exists_phase {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h_RDI h_BI : ι → ℂ} (hRDI : h_RDI ≠ 0) (hBI : h_BI ≠ 0)
    {Θ : Matrix ι ι ℂ} (hΘ : Θ ∈ Matrix.unitaryGroup ι ℂ) :
    strengthSS_D h_RDI h_BI Θ = maxStrengthSS_D h_RDI h_BI ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧ c • star (normalizeVec h_RDI) = Θ *ᵥ normalizeVec h_BI ∧
        (h_RDI ⬝ᵥ h_BI ≠ 0 → c = alphaD h_RDI h_BI) := by
  refine ⟨fun heq ↦ ?_, fun ⟨c, hc, hcond, hp⟩ ↦ strengthSS_D_eq_of_phase hRDI hBI hc hcond hp⟩
  obtain ⟨hR_pos, hc_le, ha_eq, halign⟩ := dotProduct_mulVec_normalized_setup hRDI hBI hΘ
  set R : ℝ := ‖WithLp.toLp 2 h_RDI‖ * ‖WithLp.toLp 2 h_BI‖
  set c : ℂ := ⟪WithLp.toLp 2 (star (normalizeVec h_RDI)),
    WithLp.toLp 2 (Θ *ᵥ normalizeVec h_BI)⟫_ℂ
  let a : ℂ := (R : ℂ) * c
  let z : ℂ := -(h_RDI ⬝ᵥ h_BI)
  have hstrength : ‖a + z‖ = ‖z‖ + R := by
    have hsq : ‖a + z‖ ^ 2 = (‖z‖ + R) ^ 2 := by
      rw [strengthSS_D_def, maxStrengthSS_D_def, Complex.normSq_eq_norm_sq, Matrix.sub_mulVec,
        Matrix.one_mulVec, dotProduct_sub, ha_eq, sub_eq_add_neg] at heq
      simpa [a, z, R, norm_neg] using heq
    have h := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (add_nonneg (norm_nonneg _) hR_pos.le)] at h
  have ha_norm : ‖a‖ = R * ‖c‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
  have hc_norm : ‖c‖ = 1 := by
    have hnorm_a_ge : R ≤ ‖a‖ := by linarith [norm_add_le a z]
    have h1 : 1 ≤ ‖c‖ := (mul_le_mul_iff_right₀ hR_pos).mp (by linarith)
    linarith
  refine ⟨c, hc_norm, halign hc_norm, fun hdot ↦ ?_⟩
  have ha_norm_eq : ‖a‖ = R := by rw [ha_norm, hc_norm, mul_one]
  have hre : (star a * z).re = ‖a‖ * ‖z‖ := by
    have hexp := norm_add_sq (𝕜 := ℂ) a z
    rw [show ‖a + z‖ ^ 2 = (‖a‖ + ‖z‖) ^ 2 by rw [hstrength, ha_norm_eq, add_comm]] at hexp
    simp only [RCLike.inner_apply', RCLike.re_to_complex, ← Complex.star_def] at hexp
    linarith
  have him : (star a * z).im = 0 := by
    have hsq : (star a * z).re ^ 2 + (star a * z).im ^ 2 = (‖a‖ * ‖z‖) ^ 2 := by
      rw [← Complex.normSq_add_mul_I, Complex.re_add_im, Complex.normSq_eq_norm_sq, norm_mul,
        norm_star, mul_pow]
    rw [hre] at hsq; nlinarith
  have hprod : star a * z = ((R * ‖z‖ : ℝ) : ℂ) :=
    Complex.ext (by simpa [ha_norm_eq] using hre) (by simpa using him)
  have hmul_c : ((R ^ 2 * ‖z‖ : ℝ) : ℂ) * c = ((R ^ 2 * ‖z‖ : ℝ) : ℂ) * alphaD h_RDI h_BI := by
    have h1 : a * (star a * z) = ((R ^ 2 * ‖z‖ : ℝ) : ℂ) * c := by
      rw [hprod]; simp only [a, Complex.ofReal_mul, Complex.ofReal_pow]; ring
    have haa : a * star a = ((R ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, RCLike.mul_conj, ha_norm_eq]; push_cast; rfl
    have h2 : a * (star a * z) = ((R ^ 2 * ‖z‖ : ℝ) : ℂ) * alphaD h_RDI h_BI := by
      calc a * (star a * z) = (a * star a) * z := by ring
        _ = ((R ^ 2 : ℝ) : ℂ) * (((‖z‖ : ℝ) : ℂ) * alphaD h_RDI h_BI) := by
            rw [haa, alphaD_def]; dsimp only [z]; rw [norm_mul_phaseFactor]
        _ = ((R ^ 2 * ‖z‖ : ℝ) : ℂ) * alphaD h_RDI h_BI := by
            simp only [Complex.ofReal_mul, Complex.ofReal_pow]; ring
    exact h1.symm.trans h2
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hR_pos.ne')
    (norm_ne_zero_iff.mpr (neg_ne_zero.mpr hdot)))) hmul_c

/-- Exact structural-scattering downlink equivalence Eq. (31) when `h_RDI ⬝ᵥ h_BI ≠ 0`. -/
theorem strengthSS_D_eq_maxStrengthSS_D_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h_RDI h_BI : ι → ℂ} (hRDI : h_RDI ≠ 0) (hBI : h_BI ≠ 0)
    (hdot : h_RDI ⬝ᵥ h_BI ≠ 0) {Θ : Matrix ι ι ℂ} (hΘ : Θ ∈ Matrix.unitaryGroup ι ℂ) :
    strengthSS_D h_RDI h_BI Θ = maxStrengthSS_D h_RDI h_BI ↔
      alphaD h_RDI h_BI • star (normalizeVec h_RDI) = Θ *ᵥ normalizeVec h_BI := by
  rw [strengthSS_D_eq_maxStrengthSS_D_iff_exists_phase hRDI hBI hΘ]
  exact ⟨fun ⟨_, _, hcond, hp⟩ ↦ (hp hdot) ▸ hcond,
    fun hcond ↦ ⟨alphaD h_RDI h_BI, by rw [alphaD_def, norm_phaseFactor], hcond, fun _ ↦ rfl⟩⟩

/-- Sufficiency of the structural-scattering uplink alignment condition Eq. (33). -/
theorem strengthSS_U_eq_maxStrengthSS_U_of_cond {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h_BI h_ITU : ι → ℂ} (hBI : h_BI ≠ 0) (hITU : h_ITU ≠ 0) {Θ : Matrix ι ι ℂ}
    (hcond : alphaU h_BI h_ITU • star (normalizeVec h_BI) = Θ *ᵥ normalizeVec h_ITU) :
    strengthSS_U h_BI h_ITU Θ = maxStrengthSS_U h_BI h_ITU := by
  rw [strengthSS_U_def, ← strengthSS_D_def, maxStrengthSS_U_def, dotProduct_comm h_ITU h_BI,
    mul_comm ‖WithLp.toLp 2 h_ITU‖, ← maxStrengthSS_D_def]
  exact strengthSS_D_eq_maxStrengthSS_D_of_cond hBI hITU
    (by rw [alphaD_def, ← alphaU_def]; exact hcond)

/-- Phase-invariant exact equivalence for structural-scattering uplink maximization. -/
theorem strengthSS_U_eq_maxStrengthSS_U_iff_exists_phase {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h_BI h_ITU : ι → ℂ} (hBI : h_BI ≠ 0) (hITU : h_ITU ≠ 0)
    {Θ : Matrix ι ι ℂ} (hΘ : Θ ∈ Matrix.unitaryGroup ι ℂ) :
    strengthSS_U h_BI h_ITU Θ = maxStrengthSS_U h_BI h_ITU ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧ c • star (normalizeVec h_BI) = Θ *ᵥ normalizeVec h_ITU ∧
        (h_BI ⬝ᵥ h_ITU ≠ 0 → c = alphaU h_BI h_ITU) := by
  rw [strengthSS_U_def, ← strengthSS_D_def, maxStrengthSS_U_def, dotProduct_comm h_ITU h_BI,
    mul_comm ‖WithLp.toLp 2 h_ITU‖, ← maxStrengthSS_D_def, alphaU_def, ← alphaD_def]
  exact strengthSS_D_eq_maxStrengthSS_D_iff_exists_phase hBI hITU hΘ

/-- Exact structural-scattering uplink equivalence Eq. (33) when `h_BI ⬝ᵥ h_ITU ≠ 0`. -/
theorem strengthSS_U_eq_maxStrengthSS_U_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h_BI h_ITU : ι → ℂ} (hBI : h_BI ≠ 0) (hITU : h_ITU ≠ 0)
    (hdot : h_BI ⬝ᵥ h_ITU ≠ 0) {Θ : Matrix ι ι ℂ} (hΘ : Θ ∈ Matrix.unitaryGroup ι ℂ) :
    strengthSS_U h_BI h_ITU Θ = maxStrengthSS_U h_BI h_ITU ↔
      alphaU h_BI h_ITU • star (normalizeVec h_BI) = Θ *ᵥ normalizeVec h_ITU := by
  rw [strengthSS_U_def, ← strengthSS_D_def, maxStrengthSS_U_def, dotProduct_comm h_ITU h_BI,
    mul_comm ‖WithLp.toLp 2 h_ITU‖, ← maxStrengthSS_D_def, alphaU_def, ← alphaD_def]
  exact strengthSS_D_eq_maxStrengthSS_D_iff hBI hITU hdot hΘ

private lemma strengthNoSS_D_eq_of_phase {ι : Type*} [Fintype ι]
    {h_RDI h_BI : ι → ℂ} (hRDI : h_RDI ≠ 0) (hBI : h_BI ≠ 0) {Θ : Matrix ι ι ℂ}
    {c : ℂ} (hc : ‖c‖ = 1) (hcond : c • star (normalizeVec h_RDI) = Θ *ᵥ normalizeVec h_BI) :
    strengthNoSS_D h_RDI h_BI Θ = maxStrengthNoSS_D h_RDI h_BI := by
  rw [strengthNoSS_D_def, maxStrengthNoSS_D_def]
  have hmul : h_RDI ⬝ᵥ (Θ *ᵥ h_BI) =
      ((‖WithLp.toLp 2 h_RDI‖ * ‖WithLp.toLp 2 h_BI‖ : ℝ) : ℂ) * c := by
    conv_lhs => rw [eq_norm_smul_normalizeVec hBI]
    rw [Matrix.mulVec_smul, dotProduct_smul, ← hcond, dotProduct_smul,
      dotProduct_star_normalizeVec hRDI, smul_eq_mul, smul_eq_mul, Complex.ofReal_mul]
    ring
  rw [hmul, Complex.normSq_eq_norm_sq, norm_mul, hc, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_pow]

/-- Sufficiency of the no-structural-scattering downlink alignment condition Eq. (35). -/
theorem strengthNoSS_D_eq_maxStrengthNoSS_D_of_cond {ι : Type*} [Fintype ι]
    {h_RDI h_BI : ι → ℂ} (hRDI : h_RDI ≠ 0) (hBI : h_BI ≠ 0) {Θ : Matrix ι ι ℂ}
    (hcond : star (normalizeVec h_RDI) = Θ *ᵥ normalizeVec h_BI) :
    strengthNoSS_D h_RDI h_BI Θ = maxStrengthNoSS_D h_RDI h_BI :=
  strengthNoSS_D_eq_of_phase hRDI hBI norm_one (by simpa using hcond)

/-- Exact equivalence for no-structural-scattering downlink maximization up to a unit-modulus
phase factor, generalizing Eq. (35). -/
theorem strengthNoSS_D_eq_maxStrengthNoSS_D_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h_RDI h_BI : ι → ℂ} (hRDI : h_RDI ≠ 0) (hBI : h_BI ≠ 0)
    {Θ : Matrix ι ι ℂ} (hΘ : Θ ∈ Matrix.unitaryGroup ι ℂ) :
    strengthNoSS_D h_RDI h_BI Θ = maxStrengthNoSS_D h_RDI h_BI ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧ c • star (normalizeVec h_RDI) = Θ *ᵥ normalizeVec h_BI := by
  refine ⟨fun heq ↦ ?_, fun ⟨c, hc, hcond⟩ ↦ strengthNoSS_D_eq_of_phase hRDI hBI hc hcond⟩
  obtain ⟨hR_pos, _, ha_eq, halign⟩ := dotProduct_mulVec_normalized_setup hRDI hBI hΘ
  set R : ℝ := ‖WithLp.toLp 2 h_RDI‖ * ‖WithLp.toLp 2 h_BI‖
  set c : ℂ := ⟪WithLp.toLp 2 (star (normalizeVec h_RDI)),
    WithLp.toLp 2 (Θ *ᵥ normalizeVec h_BI)⟫_ℂ
  have hsq : R ^ 2 * ‖c‖ ^ 2 = R ^ 2 := by
    rw [strengthNoSS_D_def, maxStrengthNoSS_D_def, Complex.normSq_eq_norm_sq, ha_eq, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hR_pos.le, mul_pow] at heq
    simpa [R, mul_pow] using heq
  have hcnorm_sq : ‖c‖ ^ 2 = 1 :=
    mul_left_cancel₀ (pow_ne_zero 2 hR_pos.ne') (by simpa [mul_one] using hsq)
  have hc_norm : ‖c‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg c) zero_le_one).mp (by simpa using hcnorm_sq)
  exact ⟨c, hc_norm, halign hc_norm⟩

/-- Sufficiency of the no-structural-scattering uplink alignment condition Eq. (37). -/
theorem strengthNoSS_U_eq_maxStrengthNoSS_U_of_cond {ι : Type*} [Fintype ι]
    {h_BI h_ITU : ι → ℂ} (hBI : h_BI ≠ 0) (hITU : h_ITU ≠ 0) {Θ : Matrix ι ι ℂ}
    (hcond : star (normalizeVec h_BI) = Θ *ᵥ normalizeVec h_ITU) :
    strengthNoSS_U h_BI h_ITU Θ = maxStrengthNoSS_U h_BI h_ITU := by
  rw [strengthNoSS_U_def, ← strengthNoSS_D_def, maxStrengthNoSS_U_def, mul_comm,
    ← maxStrengthNoSS_D_def]
  exact strengthNoSS_D_eq_maxStrengthNoSS_D_of_cond hBI hITU hcond

/-- Exact equivalence for no-structural-scattering uplink maximization up to a unit-modulus phase
factor, generalizing Eq. (37). -/
theorem strengthNoSS_U_eq_maxStrengthNoSS_U_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h_BI h_ITU : ι → ℂ} (hBI : h_BI ≠ 0) (hITU : h_ITU ≠ 0)
    {Θ : Matrix ι ι ℂ} (hΘ : Θ ∈ Matrix.unitaryGroup ι ℂ) :
    strengthNoSS_U h_BI h_ITU Θ = maxStrengthNoSS_U h_BI h_ITU ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧ c • star (normalizeVec h_BI) = Θ *ᵥ normalizeVec h_ITU := by
  rw [strengthNoSS_U_def, ← strengthNoSS_D_def, maxStrengthNoSS_U_def, mul_comm,
    ← maxStrengthNoSS_D_def]
  exact strengthNoSS_D_eq_maxStrengthNoSS_D_iff hBI hITU hΘ

end EqualityConditions

/-! ### 3. Section IV.C Transpose Equivalences -/

section TransposeEquivalence

private lemma transpose_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θ : Matrix ι ι ℂ} (hΘ : Θ ∈ Matrix.unitaryGroup ι ℂ) :
    Θᵀ ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hmul : Θᴴ * Θ = 1 := by
    simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hΘ
  have hct : star Θᵀ = (Θᴴ)ᵀ := by ext i j; rfl
  rw [hct, ← Matrix.transpose_mul, hmul, Matrix.transpose_one]

private lemma transpose_mul_map_star {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θ : Matrix ι ι ℂ} (hΘ : Θ ∈ Matrix.unitaryGroup ι ℂ) :
    Θᵀ * Θ.map star = 1 := by
  have hT := Matrix.mem_unitaryGroup_iff.mp (transpose_mem_unitaryGroup hΘ)
  have hst : star Θᵀ = Θ.map star := by ext i j; rfl
  rwa [hst] at hT

/-- Transpose rewriting of `strengthSS_U` in Section IV.C:
$\bar{P}_U = |\mathbf{h}_{IT_U}^\mathsf{T}(\mathbf{\Theta}^\mathsf{T}-\mathbf{I})
\mathbf{h}_{BI}|^2$. -/
theorem strengthSS_U_eq_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h_BI h_ITU : ι → ℂ) (Θ : Matrix ι ι ℂ) :
    strengthSS_U h_BI h_ITU Θ = Complex.normSq (h_ITU ⬝ᵥ ((Θᵀ - 1) *ᵥ h_BI)) := by
  rw [strengthSS_U_def, dotProduct_mulVec, ← mulVec_transpose, transpose_sub, transpose_one,
    dotProduct_comm]

/-- Transpose rewriting of `strengthNoSS_U` in Section IV.C:
$\tilde{P}_U = |\mathbf{h}_{IT_U}^\mathsf{T}\mathbf{\Theta}^\mathsf{T}\mathbf{h}_{BI}|^2$. -/
theorem strengthNoSS_U_eq_transpose {ι : Type*} [Fintype ι]
    (h_BI h_ITU : ι → ℂ) (Θ : Matrix ι ι ℂ) :
    strengthNoSS_U h_BI h_ITU Θ = Complex.normSq (h_ITU ⬝ᵥ (Θᵀ *ᵥ h_BI)) := by
  rw [strengthNoSS_U_def, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

private lemma condUplink_imp_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θ : Matrix ι ι ℂ} (hΘ : Θ ∈ Matrix.unitaryGroup ι ℂ) {c : ℂ} (hc : ‖c‖ = 1)
    {u v : ι → ℂ} (h : c • star u = Θ *ᵥ v) :
    c • star v = Θᵀ *ᵥ u := by
  have hmul_c : c * star c = 1 := by rw [RCLike.star_def, RCLike.mul_conj, hc]; simp
  have hstar_mulVec : star (Θ *ᵥ v) = Θ.map star *ᵥ star v := by
    ext i; simp [Matrix.mulVec, dotProduct]
  have hstar := congrArg star h
  rw [star_smul, star_star, hstar_mulVec] at hstar
  have hT := congrArg (fun x ↦ Θᵀ *ᵥ x) hstar
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, transpose_mul_map_star hΘ,
    Matrix.one_mulVec] at hT
  have hscaled := congrArg (c • ·) hT.symm
  rwa [smul_smul, hmul_c, one_smul] at hscaled

/-- General unitary transpose equivalence for the alignment condition:
`c • star u = Θ *ᵥ v ↔ c • star v = Θᵀ *ᵥ u` whenever `Θ ∈ unitaryGroup ι ℂ` and `‖c‖ = 1`. -/
theorem condUplink_iff_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θ : Matrix ι ι ℂ} (hΘ : Θ ∈ Matrix.unitaryGroup ι ℂ) {c : ℂ} (hc : ‖c‖ = 1)
    (u v : ι → ℂ) :
    c • star u = Θ *ᵥ v ↔ c • star v = Θᵀ *ᵥ u :=
  ⟨condUplink_imp_transpose hΘ hc, fun h ↦ by
    have h' := condUplink_imp_transpose (transpose_mem_unitaryGroup hΘ) hc h
    rwa [Matrix.transpose_transpose] at h'⟩

/-- Structural-scattering uplink transpose equivalence Eq. (33) ↔ Eq. (38). -/
theorem condUplinkSS_iff_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θ : Matrix ι ι ℂ} (hΘ : Θ ∈ Matrix.unitaryGroup ι ℂ) (h_BI h_ITU : ι → ℂ) :
    alphaU h_BI h_ITU • star (normalizeVec h_BI) = Θ *ᵥ normalizeVec h_ITU ↔
      alphaU h_BI h_ITU • star (normalizeVec h_ITU) = Θᵀ *ᵥ normalizeVec h_BI :=
  condUplink_iff_transpose hΘ (by rw [alphaU_def, norm_phaseFactor])
    (normalizeVec h_BI) (normalizeVec h_ITU)

/-- No-structural-scattering uplink transpose equivalence Eq. (37) ↔ Eq. (39). -/
theorem condUplinkNoSS_iff_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θ : Matrix ι ι ℂ} (hΘ : Θ ∈ Matrix.unitaryGroup ι ℂ) (h_BI h_ITU : ι → ℂ) :
    star (normalizeVec h_BI) = Θ *ᵥ normalizeVec h_ITU ↔
      star (normalizeVec h_ITU) = Θᵀ *ᵥ normalizeVec h_BI := by
  simpa only [one_smul] using
    condUplink_iff_transpose hΘ norm_one (normalizeVec h_BI) (normalizeVec h_ITU)

end TransposeEquivalence

/-! ### 4. Section IV.C Symmetric Unitary Two-Vector Attainment Theorem -/

section SymmetricUnitaryAttainment

private lemma unitary_from_orthonormal_domRestrict {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : Set ι} {v_in v_out : ι → EuclideanSpace ℂ ι}
    (hv_in : Orthonormal ℂ (s.domRestrict v_in))
    (hv_out : Orthonormal ℂ (s.domRestrict v_out)) :
    ∃ Q ∈ Matrix.unitaryGroup ι ℂ,
      ∀ i ∈ s, Q *ᵥ WithLp.ofLp (v_in i) = WithLp.ofLp (v_out i) := by
  obtain ⟨b_in, hb_in⟩ :=
    hv_in.exists_orthonormalBasis_extension_of_card_eq finrank_euclideanSpace
  obtain ⟨b_out, hb_out⟩ :=
    hv_out.exists_orthonormalBasis_extension_of_card_eq finrank_euclideanSpace
  let std := EuclideanSpace.basisFun ι ℂ
  let Q₁ := std.toBasis.toMatrix b_out.toBasis
  let Q₂ := b_in.toBasis.toMatrix std.toBasis
  refine ⟨Q₁ * Q₂, Submonoid.mul_mem _ (std.toMatrix_orthonormalBasis_mem_unitary b_out)
      (b_in.toMatrix_orthonormalBasis_mem_unitary std), fun i hi ↦ ?_⟩
  rw [← hb_in i hi, ← hb_out i hi]
  have hstep1 := Module.Basis.toMatrix_mulVec_repr std.toBasis b_in.toBasis (b_in i)
  have hrepr : ⇑(b_in.toBasis.repr (b_in i)) = ⇑(b_out.toBasis.repr (b_out i)) := by
    change ⇑(b_in.toBasis.repr (b_in.toBasis i)) = ⇑(b_out.toBasis.repr (b_out.toBasis i))
    rw [b_in.toBasis.repr_self, b_out.toBasis.repr_self]
  have hstep2 := Module.Basis.toMatrix_mulVec_repr b_out.toBasis std.toBasis (b_out i)
  have hstd (x : EuclideanSpace ℂ ι) : ⇑(std.toBasis.repr x) = WithLp.ofLp x := rfl
  rw [← Matrix.mulVec_mulVec, ← hstd (b_in i), hstep1, hrepr, hstep2, hstd (b_out i)]

private lemma orthonormal_pair_domRestrict {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ι₀ ι₁ : ι} (hne : ι₀ ≠ ι₁) {v₀ v₁ : EuclideanSpace ℂ ι} (hv : Orthonormal ℂ ![v₀, v₁]) :
    Orthonormal ℂ (({ι₀, ι₁} : Set ι).domRestrict fun i ↦ if i = ι₀ then v₀ else v₁) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨a, ha⟩
    rcases ha with rfl | rfl
    · simpa using hv.1 0
    · simpa [hne.symm] using hv.1 1
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    have hab' : a ≠ b := fun h ↦ hab (Subtype.ext h)
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab'
    · simpa [hne.symm] using hv.2 (by decide : (0 : Fin 2) ≠ 1)
    · simpa [hne.symm] using hv.2 (by decide : (1 : Fin 2) ≠ 0)
    · exact absurd rfl hab'

private lemma gram_schmidt_pair {ι : Type*} [Fintype ι]
    {v₀ v₁ : EuclideanSpace ℂ ι} (hv₀ : ‖v₀‖ = 1) (hv₁ : ‖v₁‖ = 1)
    {α : ℂ} (hα : ⟪v₀, v₁⟫_ℂ = α) (hr : ‖α‖ < 1) :
    let d : ℝ := Real.sqrt (1 - ‖α‖ ^ 2)
    let e₁ : EuclideanSpace ℂ ι := ((d : ℂ)⁻¹) • (v₁ - α • v₀)
    0 < d ∧ Orthonormal ℂ ![v₀, e₁] ∧ v₁ = α • v₀ + (d : ℂ) • e₁ := by
  dsimp only
  have hsq : ‖α‖ ^ 2 < 1 := by nlinarith [norm_nonneg α]
  have hd_pos : 0 < Real.sqrt (1 - ‖α‖ ^ 2) := Real.sqrt_pos.mpr (by linarith)
  let d : ℝ := Real.sqrt (1 - ‖α‖ ^ 2)
  let y : EuclideanSpace ℂ ι := v₁ - α • v₀
  let e₁ : EuclideanSpace ℂ ι := ((d : ℂ)⁻¹) • y
  have hy_inner : ⟪v₀, y⟫_ℂ = 0 := by
    rw [inner_sub_right, inner_smul_right, hα, inner_self_eq_norm_sq_to_K, hv₀]; simp
  have hy_norm : ‖y‖ = d := by
    have hy_sq : ‖y‖ ^ 2 = d ^ 2 := by
      rw [norm_sub_sq (𝕜 := ℂ) v₁ (α • v₀), hv₁, one_pow, norm_smul, hv₀, mul_one]
      have hre : RCLike.re ⟪v₁, α • v₀⟫_ℂ = ‖α‖ ^ 2 := by
        rw [inner_smul_right, ← inner_conj_symm, hα, RCLike.mul_conj]
        simp [← Complex.ofReal_pow]
      rw [hre, Real.sq_sqrt (by linarith)]
      ring
    exact (sq_eq_sq₀ (norm_nonneg y) hd_pos.le).mp hy_sq
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hd_pos.le, hy_norm,
      inv_mul_cancel₀ hd_pos.ne']
  have he₀₁ : ⟪v₀, e₁⟫_ℂ = 0 := by rw [inner_smul_right, hy_inner, mul_zero]
  have he₁₀ : ⟪e₁, v₀⟫_ℂ = 0 := by rw [← inner_conj_symm, he₀₁, map_zero]
  have horth : Orthonormal ℂ ![v₀, e₁] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hv₀, he₁_norm, he₀₁, he₁₀, inner_self_eq_norm_sq_to_K]
  have hv₁_eq : v₁ = α • v₀ + (d : ℂ) • e₁ := by
    rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hd_pos.ne'), one_smul]
    exact (add_sub_cancel (α • v₀) v₁).symm
  exact ⟨hd_pos, horth, hv₁_eq⟩

private lemma symmetric_unitary_mulVec_of_takagi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℂ} (hQ : Q ∈ Matrix.unitaryGroup ι ℂ) {u w q : ι → ℂ}
    (hQu : Q *ᵥ u = q) (hQw : Q *ᵥ star w = star q) :
    (Qᵀ * Q) ∈ Matrix.unitaryGroup ι ℂ ∧ (Qᵀ * Q).IsSymm ∧ (Qᵀ * Q) *ᵥ u = w := by
  have hΘ : Qᵀ * Q ∈ Matrix.unitaryGroup ι ℂ :=
    Submonoid.mul_mem _ (transpose_mem_unitaryGroup hQ) hQ
  have hsymm : (Qᵀ * Q).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hQH : Qᴴ * Q = 1 := by
    simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hQ
  have hQTq : Qᵀ *ᵥ q = w := by
    have hQHq : Qᴴ *ᵥ star q = star w := by
      rw [← hQw, Matrix.mulVec_mulVec, hQH, Matrix.one_mulVec]
    have hstar := congrArg star hQHq
    rw [star_star] at hstar
    rw [← hstar]
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.transpose_apply]
  exact ⟨hΘ, hsymm, by rw [← Matrix.mulVec_mulVec, hQu, hQTq]⟩

private lemma sum_two_of_support {ι α : Type*} [Fintype ι] [AddCommMonoid α]
    {ι₀ ι₁ : ι} (hne : ι₀ ≠ ι₁) (f : ι → α) (hf : ∀ i, i ≠ ι₀ → i ≠ ι₁ → f i = 0) :
    ∑ i : ι, f i = f ι₀ + f ι₁ := by
  classical
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ ι₀),
    ← Finset.add_sum_erase (Finset.univ.erase ι₀) f
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ ι₁⟩)]
  have hzero : ∑ i ∈ (Finset.univ.erase ι₀).erase ι₁, f i = 0 :=
    Finset.sum_eq_zero fun i hi ↦
      hf i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Finset.mem_erase.mp hi).1
  rw [hzero, add_zero]

/-- Every pair of unit vectors `u, w : ι → ℂ` (`[Nonempty ι]`) is mapped `Θ *ᵥ u = w` by a
symmetric unitary matrix `Θ ∈ Matrix.unitaryGroup ι ℂ` (Takagi factorization `Θ = Qᵀ * Q`). -/
theorem exists_symm_unitary_mulVec_eq {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {u w : ι → ℂ} (hu : ‖WithLp.toLp 2 u‖ = 1) (hw : ‖WithLp.toLp 2 w‖ = 1) :
    ∃ Θ ∈ Matrix.unitaryGroup ι ℂ, Θ.IsSymm ∧ Θ *ᵥ u = w := by
  let z : ℂ := u ⬝ᵥ w
  let r : ℝ := ‖z‖
  let ω : ℂ := Complex.exp (((Complex.arg z / 2 : ℝ) : ℂ) * Complex.I)
  have hω_norm : ‖ω‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hω_sq : ω ^ 2 = phaseFactor z := by
    rw [sq, ← Complex.exp_add, phaseFactor_def]; congr 1; push_cast; ring
  have hω_z : ω ^ 2 * (r : ℂ) = z := by rw [hω_sq, mul_comm]; exact norm_mul_phaseFactor z
  have hr_le : r ≤ 1 := by
    have hz : z = ⟪WithLp.toLp 2 (star u), WithLp.toLp 2 w⟫_ℂ := (inner_toLp_star_left u w).symm
    calc r = ‖⟪WithLp.toLp 2 (star u), WithLp.toLp 2 w⟫_ℂ‖ := by rw [← hz]
      _ ≤ ‖WithLp.toLp 2 (star u)‖ * ‖WithLp.toLp 2 w‖ := norm_inner_le_norm _ _
      _ = 1 := by rw [norm_toLp_star, hu, hw, mul_one]
  rcases eq_or_lt_of_le hr_le with hr1 | hr_lt
  · let i₀ : ι := Classical.arbitrary ι
    let q : ι → ℂ := ω • Pi.single i₀ (1 : ℂ)
    have hq_norm : ‖WithLp.toLp 2 q‖ = 1 := by
      have hsq : ‖WithLp.toLp 2 q‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [q, Pi.smul_apply, smul_eq_mul, norm_mul, hω_norm, one_mul]
        rw [Finset.sum_eq_single i₀ (fun _ _ hb ↦ by simp [Pi.single_eq_of_ne hb])
          (fun h ↦ absurd (Finset.mem_univ i₀) h)]
        simp
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
    have hv_in : Orthonormal ℂ (({i₀} : Set ι).domRestrict fun _ ↦ WithLp.toLp 2 u) :=
      ⟨fun _ ↦ hu, fun ⟨_, ha⟩ ⟨_, hb⟩ hab ↦ by
        rcases ha with rfl; rcases hb with rfl; exact absurd rfl hab⟩
    have hv_out : Orthonormal ℂ (({i₀} : Set ι).domRestrict fun _ ↦ WithLp.toLp 2 q) :=
      ⟨fun _ ↦ hq_norm, fun ⟨_, ha⟩ ⟨_, hb⟩ hab ↦ by
        rcases ha with rfl; rcases hb with rfl; exact absurd rfl hab⟩
    obtain ⟨Q, hQ, hQ_map⟩ := unitary_from_orthonormal_domRestrict hv_in hv_out
    have hQu : Q *ᵥ u = q := hQ_map i₀ (Set.mem_singleton i₀)
    have hw_eq : w = z • star u := by
      have hinner : ‖⟪WithLp.toLp 2 (star u), WithLp.toLp 2 w⟫_ℂ‖ = 1 := by
        rw [inner_toLp_star_left]; exact hr1
      have hlp := inner_eq_smul_of_norm_eq_one (by rw [norm_toLp_star, hu]) hw hinner
      rw [inner_toLp_star_left] at hlp
      ext i; exact (congrFun (congrArg WithLp.ofLp hlp) i).symm
    have hstar_w : star w = star z • u := by rw [hw_eq, star_smul, star_star]
    have hω_star_mul : star ω * ω = 1 := by
      rw [RCLike.star_def, RCLike.conj_mul, hω_norm]; simp
    have hstar_q : star z • q = star q := by
      have hz_eq : z = ω ^ 2 := by simpa [r, hr1] using hω_z.symm
      ext i
      simp only [q, hz_eq, star_pow, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_mul']
      by_cases hi : i = i₀
      · subst hi; simp only [Pi.single_eq_same, mul_one, star_one]
        calc star ω ^ 2 * ω = star ω * (star ω * ω) := by ring
          _ = star ω := by rw [hω_star_mul, mul_one]
      · simp [Pi.single_eq_of_ne hi]
    obtain ⟨hΘ, hsymm, hmul⟩ :=
      symmetric_unitary_mulVec_of_takagi hQ hQu
        (by rw [hstar_w, Matrix.mulVec_smul, hQu, hstar_q])
    exact ⟨Qᵀ * Q, hΘ, hsymm, hmul⟩
  · let a₀ : ℝ := Real.sqrt ((1 + r) / 2)
    let a₁ : ℝ := Real.sqrt ((1 - r) / 2)
    let x₀ : EuclideanSpace ℂ ι := WithLp.toLp 2 u
    let x₁ : EuclideanSpace ℂ ι := WithLp.toLp 2 (star w)
    have hx₁_norm : ‖x₁‖ = 1 := by rw [norm_toLp_star, hw]
    have hx_inner : ⟪x₀, x₁⟫_ℂ = star z := by
      simp [x₀, x₁, PiLp.inner_apply, z, dotProduct, mul_comm]
    have hstar_r : ‖star z‖ < 1 := by simpa [norm_star, r] using hr_lt
    obtain ⟨_, he_orth, hx₁_eq⟩ := gram_schmidt_pair hu hx₁_norm hx_inner hstar_r
    have hcard : 2 ≤ Fintype.card ι := by
      have hle := he_orth.linearIndependent.fintype_card_le_finrank
      rwa [Fintype.card_fin, finrank_euclideanSpace] at hle
    let κ : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    let ι₀ : ι := κ ⟨0, by omega⟩
    let ι₁ : ι := κ ⟨1, by omega⟩
    have hne : ι₀ ≠ ι₁ := fun h ↦ absurd (congrArg Fin.val (κ.injective h)) (by norm_num)
    let q : ι → ℂ := fun i ↦
      if i = ι₀ then ω * (a₀ : ℂ) else if i = ι₁ then ω * Complex.I * (a₁ : ℂ) else 0
    have ha₀_sq : a₀ ^ 2 = (1 + r) / 2 :=
      Real.sq_sqrt (by have : 0 ≤ r := norm_nonneg z; linarith)
    have ha₁_sq : a₁ ^ 2 = (1 - r) / 2 := Real.sq_sqrt (by linarith)
    have hq_norm : ‖WithLp.toLp 2 q‖ = 1 := by
      have hsq : ‖WithLp.toLp 2 q‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq,
          sum_two_of_support hne _ (fun i h0 h1 ↦ by simp [q, h0, h1])]
        simp only [q, ↓reduceIte, hne.symm, norm_mul, hω_norm, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs]
        rw [sq_abs, sq_abs, ha₀_sq, ha₁_sq]
        linarith
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
    let y₀ : EuclideanSpace ℂ ι := WithLp.toLp 2 q
    let y₁ : EuclideanSpace ℂ ι := WithLp.toLp 2 (star q)
    have hy₁_norm : ‖y₁‖ = 1 := by rw [norm_toLp_star, hq_norm]
    have hy_inner : ⟪y₀, y₁⟫_ℂ = star z := by
      have hdot_q : ∑ i : ι, q i * q i = z := by
        rw [sum_two_of_support hne _ (fun i h0 h1 ↦ by simp [q, h0, h1])]
        simp only [q, ↓reduceIte, hne.symm]
        calc (ω * (a₀ : ℂ)) * (ω * (a₀ : ℂ)) +
              (ω * Complex.I * (a₁ : ℂ)) * (ω * Complex.I * (a₁ : ℂ))
            = ω ^ 2 * ((a₀ : ℂ) ^ 2 + Complex.I ^ 2 * (a₁ : ℂ) ^ 2) := by ring
          _ = ω ^ 2 * ((a₀ ^ 2 - a₁ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.I_sq, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_pow]; ring
          _ = z := by rw [ha₀_sq, ha₁_sq, show ((1 + r) / 2 - (1 - r) / 2 : ℝ) = r by ring, hω_z]
      have hinner_eq : ⟪y₀, y₁⟫_ℂ = star (∑ i : ι, q i * q i) := by
        simp only [y₀, y₁, PiLp.inner_apply, RCLike.inner_apply', Pi.star_apply,
          Complex.star_def, map_sum, map_mul]
      rw [hinner_eq, hdot_q]
    obtain ⟨_, hf_orth, hy₁_eq⟩ := gram_schmidt_pair hq_norm hy₁_norm hy_inner hstar_r
    obtain ⟨Q, hQ, hQ_map⟩ := unitary_from_orthonormal_domRestrict
      (orthonormal_pair_domRestrict hne he_orth) (orthonormal_pair_domRestrict hne hf_orth)
    have hQu : Q *ᵥ WithLp.ofLp x₀ = WithLp.ofLp y₀ := by
      simpa using hQ_map ι₀ (Set.mem_insert ι₀ _)
    have hQe₁ : Q *ᵥ WithLp.ofLp (((Real.sqrt (1 - ‖star z‖ ^ 2) : ℂ)⁻¹) • (x₁ - star z • x₀)) =
        WithLp.ofLp (((Real.sqrt (1 - ‖star z‖ ^ 2) : ℂ)⁻¹) • (y₁ - star z • y₀)) := by
      simpa [hne.symm] using hQ_map ι₁ (Set.mem_insert_of_mem ι₀ (Set.mem_singleton ι₁))
    have hlin (c₁ c₂ : ℂ) (a b : EuclideanSpace ℂ ι) :
        Q *ᵥ WithLp.ofLp (c₁ • a + c₂ • b) =
          c₁ • (Q *ᵥ WithLp.ofLp a) + c₂ • (Q *ᵥ WithLp.ofLp b) := by
      change Q *ᵥ (c₁ • WithLp.ofLp a + c₂ • WithLp.ofLp b) = _
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    have hQw : Q *ᵥ star w = star q := by
      change Q *ᵥ WithLp.ofLp x₁ = WithLp.ofLp y₁
      rw [hx₁_eq, hy₁_eq, hlin, hQu, hQe₁]
      rfl
    obtain ⟨hΘ, hsymm, hmul⟩ := symmetric_unitary_mulVec_of_takagi hQ hQu hQw
    exact ⟨Qᵀ * Q, hΘ, hsymm, hmul⟩

end SymmetricUnitaryAttainment

/-! ### 5. Section IV.C Reciprocal Simultaneous Achievement IFFs & Counterexample -/

section ReciprocalSimultaneous

/-- Reciprocal (symmetric unitary) BD-RIS can simultaneously satisfy the structural-scattering
downlink Eq. (31) and uplink Eq. (33) alignment conditions if and only if
`alphaD h_RDI h_BI • star (normalizeVec h_RDI)` equals
`alphaU h_BI h_ITU • star (normalizeVec h_ITU)`. -/
theorem exists_symm_unitary_condSS_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h_RDI h_BI h_ITU : ι → ℂ} (hRDI : h_RDI ≠ 0) (hBI : h_BI ≠ 0) :
    (∃ Θ ∈ Matrix.unitaryGroup ι ℂ, Θ.IsSymm ∧
      alphaD h_RDI h_BI • star (normalizeVec h_RDI) = Θ *ᵥ normalizeVec h_BI ∧
      alphaU h_BI h_ITU • star (normalizeVec h_BI) = Θ *ᵥ normalizeVec h_ITU) ↔
      alphaD h_RDI h_BI • star (normalizeVec h_RDI) =
        alphaU h_BI h_ITU • star (normalizeVec h_ITU) := by
  constructor
  · rintro ⟨Θ, hΘ, hsymm, hD, hU⟩
    rw [condUplinkSS_iff_transpose hΘ, hsymm.eq] at hU
    exact hD.trans hU.symm
  · intro heq
    have hne : Nonempty ι := not_isEmpty_iff.mp fun _ ↦ hBI (Subsingleton.elim _ _)
    let _ := hne
    have hw : ‖WithLp.toLp 2 (alphaD h_RDI h_BI • star (normalizeVec h_RDI))‖ = 1 := by
      have hsmul : WithLp.toLp 2 (alphaD h_RDI h_BI • star (normalizeVec h_RDI)) =
          alphaD h_RDI h_BI • WithLp.toLp 2 (star (normalizeVec h_RDI)) := rfl
      rw [hsmul, norm_smul, alphaD_def, norm_phaseFactor, one_mul, norm_toLp_star]
      exact norm_normalizeVec hRDI
    obtain ⟨Θ, hΘ, hsymm, hmul⟩ := exists_symm_unitary_mulVec_eq (norm_normalizeVec hBI) hw
    refine ⟨Θ, hΘ, hsymm, hmul.symm, ?_⟩
    rw [condUplinkSS_iff_transpose hΘ, hsymm.eq, ← heq]
    exact hmul.symm

/-- Reciprocal (symmetric unitary) BD-RIS can simultaneously satisfy the
no-structural-scattering downlink Eq. (35) and uplink Eq. (37) alignment conditions if and only
if `star (normalizeVec h_RDI) = star (normalizeVec h_ITU)`. -/
theorem exists_symm_unitary_condNoSS_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h_RDI h_BI h_ITU : ι → ℂ} (hRDI : h_RDI ≠ 0) (hBI : h_BI ≠ 0) :
    (∃ Θ ∈ Matrix.unitaryGroup ι ℂ, Θ.IsSymm ∧
      star (normalizeVec h_RDI) = Θ *ᵥ normalizeVec h_BI ∧
      star (normalizeVec h_BI) = Θ *ᵥ normalizeVec h_ITU) ↔
      star (normalizeVec h_RDI) = star (normalizeVec h_ITU) := by
  constructor
  · rintro ⟨Θ, hΘ, hsymm, hD, hU⟩
    rw [condUplinkNoSS_iff_transpose hΘ, hsymm.eq] at hU
    exact hD.trans hU.symm
  · intro heq
    have hne : Nonempty ι := not_isEmpty_iff.mp fun _ ↦ hBI (Subsingleton.elim _ _)
    let _ := hne
    have hw : ‖WithLp.toLp 2 (star (normalizeVec h_RDI))‖ = 1 := by
      rw [norm_toLp_star]; exact norm_normalizeVec hRDI
    obtain ⟨Θ, hΘ, hsymm, hmul⟩ := exists_symm_unitary_mulVec_eq (norm_normalizeVec hBI) hw
    refine ⟨Θ, hΘ, hsymm, hmul.symm, ?_⟩
    rw [condUplinkNoSS_iff_transpose hΘ, hsymm.eq, ← heq]
    exact hmul.symm

/-- When `h_RDI ⬝ᵥ h_BI ≠ 0` and `h_BI ⬝ᵥ h_ITU ≠ 0`, a reciprocal BD-RIS can simultaneously
maximize `strengthSS_D` and `strengthSS_U` if and only if
`alphaD h_RDI h_BI • star (normalizeVec h_RDI)` equals
`alphaU h_BI h_ITU • star (normalizeVec h_ITU)`. -/
theorem exists_symm_unitary_maxStrengthSS_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h_RDI h_BI h_ITU : ι → ℂ} (hRDI : h_RDI ≠ 0) (hBI : h_BI ≠ 0) (hITU : h_ITU ≠ 0)
    (hdotD : h_RDI ⬝ᵥ h_BI ≠ 0) (hdotU : h_BI ⬝ᵥ h_ITU ≠ 0) :
    (∃ Θ ∈ Matrix.unitaryGroup ι ℂ, Θ.IsSymm ∧
      strengthSS_D h_RDI h_BI Θ = maxStrengthSS_D h_RDI h_BI ∧
      strengthSS_U h_BI h_ITU Θ = maxStrengthSS_U h_BI h_ITU) ↔
      alphaD h_RDI h_BI • star (normalizeVec h_RDI) =
        alphaU h_BI h_ITU • star (normalizeVec h_ITU) := by
  rw [← exists_symm_unitary_condSS_iff hRDI hBI]
  constructor <;> rintro ⟨Θ, hΘ, hsymm, hD, hU⟩
  · exact ⟨Θ, hΘ, hsymm, (strengthSS_D_eq_maxStrengthSS_D_iff hRDI hBI hdotD hΘ).mp hD,
      (strengthSS_U_eq_maxStrengthSS_U_iff hBI hITU hdotU hΘ).mp hU⟩
  · exact ⟨Θ, hΘ, hsymm, strengthSS_D_eq_maxStrengthSS_D_of_cond hRDI hBI hD,
      strengthSS_U_eq_maxStrengthSS_U_of_cond hBI hITU hU⟩

/-- A reciprocal BD-RIS can simultaneously maximize `strengthNoSS_D` and `strengthNoSS_U` if and
only if `star (normalizeVec h_RDI)` and `star (normalizeVec h_ITU)` agree up to a unit-modulus
complex phase. -/
theorem exists_symm_unitary_maxStrengthNoSS_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h_RDI h_BI h_ITU : ι → ℂ} (hRDI : h_RDI ≠ 0) (hBI : h_BI ≠ 0) (hITU : h_ITU ≠ 0) :
    (∃ Θ ∈ Matrix.unitaryGroup ι ℂ, Θ.IsSymm ∧
      strengthNoSS_D h_RDI h_BI Θ = maxStrengthNoSS_D h_RDI h_BI ∧
      strengthNoSS_U h_BI h_ITU Θ = maxStrengthNoSS_U h_BI h_ITU) ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧ star (normalizeVec h_RDI) = c • star (normalizeVec h_ITU) := by
  constructor
  · rintro ⟨Θ, hΘ, hsymm, hD, hU⟩
    obtain ⟨c₁, hc₁, hD'⟩ := (strengthNoSS_D_eq_maxStrengthNoSS_D_iff hRDI hBI hΘ).mp hD
    obtain ⟨c₂, hc₂, hU'⟩ := (strengthNoSS_U_eq_maxStrengthNoSS_U_iff hBI hITU hΘ).mp hU
    rw [condUplink_iff_transpose hΘ hc₂, hsymm.eq] at hU'
    have heq : c₁ • star (normalizeVec h_RDI) = c₂ • star (normalizeVec h_ITU) :=
      hD'.trans hU'.symm
    have hc₁_ne : c₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [hc₁]; exact one_ne_zero)
    refine ⟨c₁⁻¹ * c₂, by rw [norm_mul, norm_inv, hc₁, hc₂, inv_one, one_mul], ?_⟩
    have hinv := congrArg (c₁⁻¹ • ·) heq
    rwa [smul_smul, inv_mul_cancel₀ hc₁_ne, one_smul, smul_smul] at hinv
  · rintro ⟨c, hc, heq⟩
    have hne : Nonempty ι := not_isEmpty_iff.mp fun _ ↦ hBI (Subsingleton.elim _ _)
    let _ := hne
    have hw : ‖WithLp.toLp 2 (star (normalizeVec h_RDI))‖ = 1 := by
      rw [norm_toLp_star]; exact norm_normalizeVec hRDI
    obtain ⟨Θ, hΘ, hsymm, hmul⟩ := exists_symm_unitary_mulVec_eq (norm_normalizeVec hBI) hw
    refine ⟨Θ, hΘ, hsymm, strengthNoSS_D_eq_maxStrengthNoSS_D_of_cond hRDI hBI hmul.symm, ?_⟩
    rw [strengthNoSS_U_eq_maxStrengthNoSS_U_iff hBI hITU hΘ]
    refine ⟨c, hc, ?_⟩
    rw [condUplink_iff_transpose hΘ hc, hsymm.eq, ← heq]
    exact hmul.symm

/-- Explicit `Fin 3` counterexample showing that for misaligned nonzero channels with nonzero
direct links, no symmetric unitary (reciprocal) BD-RIS matrix can simultaneously maximize downlink
and uplink channel strengths (either with or without structural scattering). -/
theorem exists_misaligned_not_symm_unitary_maxStrength :
    ∃ h_RDI h_BI h_ITU : Fin 3 → ℂ,
      h_RDI ≠ 0 ∧ h_BI ≠ 0 ∧ h_ITU ≠ 0 ∧
      h_RDI ⬝ᵥ h_BI ≠ 0 ∧ h_BI ⬝ᵥ h_ITU ≠ 0 ∧
      (∀ Θ ∈ Matrix.unitaryGroup (Fin 3) ℂ, Θ.IsSymm →
        ¬ (strengthSS_D h_RDI h_BI Θ = maxStrengthSS_D h_RDI h_BI ∧
          strengthSS_U h_BI h_ITU Θ = maxStrengthSS_U h_BI h_ITU)) ∧
      (∀ Θ ∈ Matrix.unitaryGroup (Fin 3) ℂ, Θ.IsSymm →
        ¬ (strengthNoSS_D h_RDI h_BI Θ = maxStrengthNoSS_D h_RDI h_BI ∧
          strengthNoSS_U h_BI h_ITU Θ = maxStrengthNoSS_U h_BI h_ITU)) := by
  let h_RDI : Fin 3 → ℂ := ![1, 1, 0]
  let h_BI : Fin 3 → ℂ := ![1, 0, 0]
  let h_ITU : Fin 3 → ℂ := ![1, 0, 1]
  have h1ne : (1 : ℂ) ≠ 0 := one_ne_zero
  have hRDI : h_RDI ≠ 0 := fun h ↦ h1ne (by simpa [h_RDI] using congrFun h 0)
  have hBI : h_BI ≠ 0 := fun h ↦ h1ne (by simpa [h_BI] using congrFun h 0)
  have hITU : h_ITU ≠ 0 := fun h ↦ h1ne (by simpa [h_ITU] using congrFun h 0)
  have hdotD : h_RDI ⬝ᵥ h_BI = 1 := by simp [h_RDI, h_BI, dotProduct, Fin.sum_univ_three]
  have hdotU : h_BI ⬝ᵥ h_ITU = 1 := by simp [h_BI, h_ITU, dotProduct, Fin.sum_univ_three]
  have hITU1 : star (normalizeVec h_ITU) 1 = 0 := by
    rw [Pi.star_apply, normalizeVec_def, Pi.smul_apply, smul_eq_mul]; simp [h_ITU]
  have hRDI1_ne : star (normalizeVec h_RDI) 1 ≠ 0 := by
    have hRDI1 : star (normalizeVec h_RDI) 1 = ((‖WithLp.toLp 2 h_RDI‖ : ℂ)⁻¹) := by
      rw [Pi.star_apply, normalizeVec_def, Pi.smul_apply, smul_eq_mul]
      simp [h_RDI]
    rw [hRDI1]
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_toLp_pos_of_ne_zero hRDI).ne')
  have hnot_SS : ¬ (alphaD h_RDI h_BI • star (normalizeVec h_RDI) =
      alphaU h_BI h_ITU • star (normalizeVec h_ITU)) := by
    intro h
    have h1 := congrFun h 1
    have hα_ne : alphaD h_RDI h_BI ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [alphaD_def, norm_phaseFactor]; exact one_ne_zero)
    rw [Pi.smul_apply, Pi.smul_apply, hITU1, smul_zero, smul_eq_mul] at h1
    exact hRDI1_ne ((mul_eq_zero.mp h1).resolve_left hα_ne)
  have hnot_NoSS : ¬ ∃ c : ℂ, ‖c‖ = 1 ∧
      star (normalizeVec h_RDI) = c • star (normalizeVec h_ITU) := by
    rintro ⟨c, _, heq⟩
    have h1 := congrFun heq 1
    rw [Pi.smul_apply, hITU1, smul_zero] at h1
    exact hRDI1_ne h1
  refine ⟨h_RDI, h_BI, h_ITU, hRDI, hBI, hITU, by rw [hdotD]; exact h1ne,
    by rw [hdotU]; exact h1ne, ?_, ?_⟩
  · intro Θ hΘ hsymm hmax
    exact hnot_SS ((exists_symm_unitary_maxStrengthSS_iff hRDI hBI hITU
      (by rw [hdotD]; exact h1ne) (by rw [hdotU]; exact h1ne)).mp ⟨Θ, hΘ, hsymm, hmax.1, hmax.2⟩)
  · intro Θ hΘ hsymm hmax
    exact hnot_NoSS ((exists_symm_unitary_maxStrengthNoSS_iff hRDI hBI hITU).mp
      ⟨Θ, hΘ, hsymm, hmax.1, hmax.2⟩)

end ReciprocalSimultaneous

end Papers.arxiv_2411_04370
