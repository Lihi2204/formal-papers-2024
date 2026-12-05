module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chi-Kwong Li, Ming-Cheng Tsai, Ya-Shu Wang, and Ngai-Ching Wong, "Linear maps preserving
ℓ_p-norm parallel vectors", arXiv:2407.19276 (v1), https://arxiv.org/abs/2407.19276.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2407_19276.FiniteL1
public import Papers.arxiv_2407_19276.InfiniteChar

/-!
# Classification of `ℓ₁(Λ)` TEA and Norm-Parallel Pair Preservers

Formalizes Theorem 3.2 of `arXiv:2407.19276v1` over
`𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`) for a bounded linear operator `T : lp (fun _ : Λ ↦ 𝕜) 1 →L[𝕜]
lp (fun _ : Λ ↦ 𝕜) 1`, proved under standard Lean axioms:

- `lp.preservesTEAPairs_one_iff` (Theorem 3.2(a)): `T` preserves TEA pairs if and only if each
  row of its infinite matrix representation `lp.repMatrix T.toLinearMap` has at most one nonzero
  entry.
- `lp.preservesNormParallel_one_iff` (Theorem 3.2(b)): `T` preserves norm-parallel pairs if and
  only if `T` preserves TEA pairs or `T x = (∑' l : Λ, u l * x l) • v` for some
  `u : lp (fun _ : Λ ↦ 𝕜) ∞` and `v : lp (fun _ : Λ ↦ 𝕜) 1`.

## Main declarations

- `lp.preservesTEAPairs_one_iff`
- `lp.preservesNormParallel_one_iff`

## Source correspondence

- Section 3 (`\label{s:inf-dim}`, `arXiv:2407.19276v1`, lines 904–974):
  - `\label{thm:inf-1-preservers}` (a): `lp.preservesTEAPairs_one_iff`.
  - `\label{thm:inf-1-preservers}` (b): `lp.preservesNormParallel_one_iff`.

## Formalization Notes

None.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2407_19276

namespace lp

section Helpers

private lemma eq_one_of_norm_eq_one_of_isNonnegReal_mul_pos {𝕜 : Type*} [RCLike 𝕜] {μ : 𝕜}
    (hμ : ‖μ‖ = 1) {r : ℝ} (hr : 0 < r) (h : RCLike.IsNonnegReal (μ * (r : 𝕜))) :
    μ = 1 := by
  obtain ⟨s, hs, hsr⟩ := RCLike.isNonnegReal_iff.mp h
  have hnorm : ‖μ * (r : 𝕜)‖ = ‖(s : 𝕜)‖ := congrArg norm hsr
  rw [norm_mul, hμ, one_mul, RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_nonneg hr.le,
    abs_of_nonneg hs] at hnorm
  subst hnorm
  exact mul_right_cancel₀ (RCLike.ofReal_ne_zero.mpr hr.ne') (by rw [one_mul, hsr])

private lemma eq_zero_of_isNonnegReal_and_neg {𝕜 : Type*} [RCLike 𝕜] {z : 𝕜}
    (h₁ : RCLike.IsNonnegReal z) (h₂ : RCLike.IsNonnegReal (-z)) : z = 0 := by
  obtain ⟨hre₁, him₁⟩ := RCLike.isNonnegReal_iff_re_im.mp h₁
  obtain ⟨hre₂, -⟩ := RCLike.isNonnegReal_iff_re_im.mp h₂
  rw [map_neg] at hre₂
  have hre : RCLike.re z = 0 := by linarith
  exact RCLike.ext (by simp [hre]) (by simp [him₁])

private lemma single_one_tea {𝕜 Λ : Type*} [RCLike 𝕜] [DecidableEq Λ] (j : Λ) {c b : 𝕜}
    (hcb : RCLike.IsNonnegReal (star c * b)) :
    NormedSpace.IsTEAPair
      (lp.single (E := fun _ : Λ ↦ 𝕜) 1 j c)
      (lp.single (E := fun _ : Λ ↦ 𝕜) 1 j b) := by
  rw [lp.isTEAPair_one_iff]
  intro k
  by_cases hkj : k = j
  · subst hkj; simpa only [lp.single_apply, Pi.single_eq_same] using hcb
  · rw [lp.single_apply, Pi.single_eq_of_ne hkj, star_zero, zero_mul]
    exact RCLike.isNonnegReal_zero

private lemma disjoint_tea_add {𝕜 Λ : Type*} [RCLike 𝕜]
    {x₁ y₁ x₂ y₂ : lp (fun _ : Λ ↦ 𝕜) 1}
    (h₁ : NormedSpace.IsTEAPair x₁ y₁) (h₂ : NormedSpace.IsTEAPair x₂ y₂)
    (hdisj : ∀ k : Λ, (x₁ k = 0 ∧ y₁ k = 0) ∨ (x₂ k = 0 ∧ y₂ k = 0)) :
    NormedSpace.IsTEAPair (x₁ + x₂) (y₁ + y₂) := by
  rw [lp.isTEAPair_one_iff] at h₁ h₂ ⊢
  intro k
  simp only [lp.coeFn_add, Pi.add_apply]
  rcases hdisj k with ⟨hx₁, hy₁⟩ | ⟨hx₂, hy₂⟩
  · rw [hx₁, hy₁, zero_add, zero_add]; exact h₂ k
  · rw [hx₂, hy₂, add_zero, add_zero]; exact h₁ k

private lemma two_scaled_single_tea {𝕜 Λ : Type*} [RCLike 𝕜] [DecidableEq Λ] {j₁ j₂ : Λ}
    (hjj : j₁ ≠ j₂) (u₁ u₂ c₁ c₂ b₁ b₂ : 𝕜)
    (h₁ : RCLike.IsNonnegReal (star c₁ * b₁)) (h₂ : RCLike.IsNonnegReal (star c₂ * b₂)) :
    NormedSpace.IsTEAPair
      ((c₁ * u₁) • (lp.single (E := fun _ : Λ ↦ 𝕜) 1 j₁ 1) +
        (c₂ * u₂) • lp.single (E := fun _ : Λ ↦ 𝕜) 1 j₂ 1)
      ((b₁ * u₁) • (lp.single (E := fun _ : Λ ↦ 𝕜) 1 j₁ 1) +
        (b₂ * u₂) • lp.single (E := fun _ : Λ ↦ 𝕜) 1 j₂ 1) := by
  have hsmul (j : Λ) (s : 𝕜) :
      s • (lp.single (E := fun _ : Λ ↦ 𝕜) 1 j 1) = lp.single (E := fun _ : Λ ↦ 𝕜) 1 j s := by
    ext k
    simp only [lp.coeFn_smul, Pi.smul_apply, lp.single_apply, Pi.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
  rw [hsmul, hsmul, hsmul, hsmul]
  have hmul_nn (c b u : 𝕜) (h : RCLike.IsNonnegReal (star c * b)) :
      RCLike.IsNonnegReal (star (c * u) * (b * u)) := by
    have heq : star (c * u) * (b * u) = (star u * u) * (star c * b) := by rw [star_mul']; ring
    exact heq ▸ (RCLike.isNonnegReal_conj_mul_self u).mul h
  refine disjoint_tea_add (single_one_tea j₁ (hmul_nn c₁ b₁ u₁ h₁))
    (single_one_tea j₂ (hmul_nn c₂ b₂ u₂ h₂)) fun k ↦ ?_
  by_cases hkj : k = j₁
  · subst hkj
    exact Or.inr ⟨by rw [lp.single_apply, Pi.single_eq_of_ne hjj],
      by rw [lp.single_apply, Pi.single_eq_of_ne hjj]⟩
  · exact Or.inl ⟨by rw [lp.single_apply, Pi.single_eq_of_ne hkj],
      by rw [lp.single_apply, Pi.single_eq_of_ne hkj]⟩

private lemma apply_two_scaled_single {𝕜 Λ : Type*} [RCLike 𝕜] [DecidableEq Λ]
    (T : lp (fun _ : Λ ↦ 𝕜) 1 →ₗ[𝕜] lp (fun _ : Λ ↦ 𝕜) 1)
    (j₁ j₂ i : Λ) (s₁ s₂ : 𝕜) :
    T (s₁ • lp.single (E := fun _ : Λ ↦ 𝕜) 1 j₁ 1 +
        s₂ • lp.single (E := fun _ : Λ ↦ 𝕜) 1 j₂ 1) i =
      s₁ * lp.repMatrix T i j₁ + s₂ * lp.repMatrix T i j₂ := by
  simp only [map_add, map_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, lp.repMatrix_apply]

private lemma isNonnegReal_of_forall_pos_quadratic {𝕜 : Type*} [RCLike 𝕜] {a : 𝕜}
    (hpair : ∀ m : ℝ, 0 < m → RCLike.IsNonnegReal (((m : 𝕜) + a) * (1 + (m : 𝕜) * star a))) :
    RCLike.IsNonnegReal a := by
  have him_a : RCLike.im a = 0 := by
    have h2 := (RCLike.isNonnegReal_iff_re_im.mp (hpair 2 (by norm_num))).2
    have hexp : (((2 : ℝ) : 𝕜) + a) * (1 + ((2 : ℝ) : 𝕜) * star a) =
        (((2 + 2 * ‖a‖ ^ 2 : ℝ) : 𝕜)) + a + ((4 : ℝ) : 𝕜) * star a := by
      have haa : a * star a = ((‖a‖ ^ 2 : ℝ) : 𝕜) := by
        rw [mul_comm, RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]
      calc
        (((2 : ℝ) : 𝕜) + a) * (1 + ((2 : ℝ) : 𝕜) * star a) =
            ((2 : ℝ) : 𝕜) + ((2 : ℝ) : 𝕜) * (a * star a) + a +
              (((2 : ℝ) * (2 : ℝ) : ℝ) : 𝕜) * star a := by push_cast; ring
        _ = (((2 + 2 * ‖a‖ ^ 2 : ℝ) : 𝕜)) + a + ((4 : ℝ) : 𝕜) * star a := by
          rw [haa]; push_cast; ring
    rw [hexp] at h2
    simp only [map_add, RCLike.ofReal_im, RCLike.mul_im, RCLike.ofReal_re, RCLike.star_def,
      RCLike.conj_im, zero_mul, add_zero, zero_add] at h2
    linarith
  let r : ℝ := RCLike.re a
  have ha_real : a = (r : 𝕜) := RCLike.ext (by simp [r]) (by simp [him_a])
  have hr_nonneg : 0 ≤ r := by
    by_contra hlt
    push Not at hlt
    let p : ℝ := -r
    have hp : 0 < p := neg_pos.mpr hlt
    let m : ℝ := min (p / 2) (1 / (2 * p))
    have hm_pos : 0 < m := lt_min (half_pos hp) (one_div_pos.mpr (by positivity))
    have hmr_neg : m + r < 0 := by linarith [min_le_left (p / 2) (1 / (2 * p))]
    have h1mr_pos : 0 < 1 + m * r := by
      have hmp : m * p ≤ 1 / 2 := by
        calc
          m * p ≤ (1 / (2 * p)) * p :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hp.le
          _ = 1 / 2 := by field_simp [hp.ne']
      linarith
    have hnn := hpair m hm_pos
    rw [ha_real, RCLike.star_def, RCLike.conj_ofReal] at hnn
    have hcast : ((m : 𝕜) + (r : 𝕜)) * (1 + (m : 𝕜) * (r : 𝕜)) =
        (((m + r) * (1 + m * r) : ℝ) : 𝕜) := by push_cast; ring
    rw [hcast, RCLike.isNonnegReal_ofReal_iff] at hnn
    linarith [mul_neg_of_neg_of_pos hmr_neg h1mr_pos]
  exact ⟨r, hr_nonneg, ha_real⟩

private lemma not_unequal_ratios_of_preservesNormParallel {𝕜 Λ : Type*} [RCLike 𝕜]
    [DecidableEq Λ] {T : lp (fun _ : Λ ↦ 𝕜) 1 →ₗ[𝕜] lp (fun _ : Λ ↦ 𝕜) 1}
    (hT : NormedSpace.PreservesNormParallel T) {i₁ i₂ j₁ j₂ : Λ} (hjj : j₁ ≠ j₂)
    (h₁₁ : lp.repMatrix T i₁ j₁ ≠ 0) (h₁₂ : lp.repMatrix T i₁ j₂ ≠ 0)
    (h₂₁ : lp.repMatrix T i₂ j₁ ≠ 0) :
    lp.repMatrix T i₂ j₁ * (lp.repMatrix T i₁ j₁)⁻¹ =
      lp.repMatrix T i₂ j₂ * (lp.repMatrix T i₁ j₂)⁻¹ := by
  set A := lp.repMatrix T
  by_contra hne
  let d : 𝕜 := A i₂ j₁ * (A i₁ j₁)⁻¹
  have hd_ne : d ≠ 0 := mul_ne_zero h₂₁ (inv_ne_zero h₁₁)
  let a : 𝕜 := (A i₂ j₂ * (A i₁ j₂)⁻¹) * d⁻¹
  have ha_ne_one : a ≠ 1 := fun ha1 ↦ hne <| by
    have hmul := congrArg (· * d) ha1
    dsimp only [a] at hmul
    rwa [inv_mul_cancel_right₀ hd_ne, one_mul, eq_comm] at hmul
  have hd_eq : A i₂ j₂ * (A i₁ j₂)⁻¹ = d * a := by
    dsimp only [a]; rw [mul_comm d, inv_mul_cancel_right₀ hd_ne]
  have ha_nn : RCLike.IsNonnegReal a := isNonnegReal_of_forall_pos_quadratic fun m hm ↦ by
    let x := ((m : 𝕜) * (A i₁ j₁)⁻¹) • (lp.single (E := fun _ : Λ ↦ 𝕜) 1 j₁ 1) +
      (star a * (A i₁ j₂)⁻¹) • lp.single (E := fun _ : Λ ↦ 𝕜) 1 j₂ 1
    let y := ((1 : 𝕜) * (A i₁ j₁)⁻¹) • (lp.single (E := fun _ : Λ ↦ 𝕜) 1 j₁ 1) +
      (((m : 𝕜) * star a) * (A i₁ j₂)⁻¹) • lp.single (E := fun _ : Λ ↦ 𝕜) 1 j₂ 1
    have hnn₁ : RCLike.IsNonnegReal (star (m : 𝕜) * (1 : 𝕜)) := by
      rw [RCLike.star_def, RCLike.conj_ofReal, mul_one]
      exact RCLike.isNonnegReal_ofReal_iff.mpr hm.le
    have hnn₂ : RCLike.IsNonnegReal (star (star a) * ((m : 𝕜) * star a)) := by
      have heq : star (star a) * ((m : 𝕜) * star a) = (m : 𝕜) * (star a * a) := by
        rw [star_star]; ring
      exact heq ▸ (RCLike.isNonnegReal_ofReal_iff.mpr hm.le).mul
        (RCLike.isNonnegReal_conj_mul_self a)
    have htea := two_scaled_single_tea hjj (A i₁ j₁)⁻¹ (A i₁ j₂)⁻¹ (m : 𝕜) (star a) 1
      ((m : 𝕜) * star a) hnn₁ hnn₂
    obtain ⟨μ, hμ, hcoord⟩ := lp.isNormParallel_one_iff.mp
      ((NormedSpace.preservesNormParallel_iff.mp hT) x y htea.isNormParallel)
    have hTx₁ : T x i₁ = (m : 𝕜) + star a := by
      rw [apply_two_scaled_single, mul_assoc, inv_mul_cancel₀ h₁₁, mul_one, mul_assoc,
        inv_mul_cancel₀ h₁₂, mul_one]
    have hTy₁ : T y i₁ = 1 + (m : 𝕜) * star a := by
      rw [apply_two_scaled_single, mul_assoc, inv_mul_cancel₀ h₁₁, mul_one, mul_assoc,
        inv_mul_cancel₀ h₁₂, mul_one]
    have hTx₂ : T x i₂ = d * (((m + ‖a‖ ^ 2 : ℝ) : 𝕜)) := by
      rw [apply_two_scaled_single]
      calc (m : 𝕜) * (A i₁ j₁)⁻¹ * A i₂ j₁ + star a * (A i₁ j₂)⁻¹ * A i₂ j₂
          = (m : 𝕜) * d + star a * (d * a) := by rw [← hd_eq]; ring
        _ = d * ((m : 𝕜) + star a * a) := by ring
        _ = d * (((m + ‖a‖ ^ 2 : ℝ) : 𝕜)) := by
          rw [RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_add, RCLike.ofReal_pow]
    have hTy₂ : T y i₂ = d * (((1 + m * ‖a‖ ^ 2 : ℝ) : 𝕜)) := by
      rw [apply_two_scaled_single]
      calc (1 : 𝕜) * (A i₁ j₁)⁻¹ * A i₂ j₁ + (m : 𝕜) * star a * (A i₁ j₂)⁻¹ * A i₂ j₂
          = d + (m : 𝕜) * star a * (d * a) := by rw [← hd_eq]; ring
        _ = d * (1 + (m : 𝕜) * (star a * a)) := by ring
        _ = d * (((1 + m * ‖a‖ ^ 2 : ℝ) : 𝕜)) := by
          rw [RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_add, RCLike.ofReal_one,
            RCLike.ofReal_mul, RCLike.ofReal_pow]
    let q : ℝ := ‖d‖ ^ 2 * (m + ‖a‖ ^ 2) * (1 + m * ‖a‖ ^ 2)
    have hq_pos : 0 < q := mul_pos (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hd_ne))
      (add_pos_of_pos_of_nonneg hm (sq_nonneg _)))
      (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hm.le (sq_nonneg _)))
    have hi₂ := hcoord i₂
    rw [hTx₂, hTy₂] at hi₂
    have hi₂_alg : μ * (star (d * ((m + ‖a‖ ^ 2 : ℝ) : 𝕜)) *
        (d * ((1 + m * ‖a‖ ^ 2 : ℝ) : 𝕜))) = μ * (q : 𝕜) := by
      calc μ * (star (d * ((m + ‖a‖ ^ 2 : ℝ) : 𝕜)) * (d * ((1 + m * ‖a‖ ^ 2 : ℝ) : 𝕜)))
          = μ * ((star d * d) * (star ((m + ‖a‖ ^ 2 : ℝ) : 𝕜) *
              ((1 + m * ‖a‖ ^ 2 : ℝ) : 𝕜))) := by rw [star_mul]; ring
        _ = μ * (q : 𝕜) := by
          simp only [q, RCLike.star_def, RCLike.conj_mul, RCLike.conj_ofReal]; push_cast; ring
    rw [hi₂_alg] at hi₂
    have hμ1 : μ = 1 := eq_one_of_norm_eq_one_of_isNonnegReal_mul_pos hμ hq_pos hi₂
    have hi₁ := hcoord i₁
    rwa [hμ1, one_mul, hTx₁, hTy₁, star_add, RCLike.star_def, RCLike.conj_ofReal,
      ← RCLike.star_def, star_star] at hi₁
  obtain ⟨r, hr_nonneg, ha_real⟩ := RCLike.isNonnegReal_iff.mp ha_nn
  have hr_ne_one : r ≠ 1 := fun hr1 ↦ ha_ne_one (by rw [ha_real, hr1, RCLike.ofReal_one])
  let m : ℝ := (1 + r) / 2
  have hm_pos : 0 < m := by dsimp only [m]; linarith
  have hm_ne_one : m - 1 ≠ 0 := fun hm1 ↦ hr_ne_one (by dsimp only [m] at hm1; linarith)
  let x₂ := ((m : 𝕜) * (A i₁ j₁)⁻¹) • (lp.single (E := fun _ : Λ ↦ 𝕜) 1 j₁ 1) +
    ((-1 : 𝕜) * (A i₁ j₂)⁻¹) • lp.single (E := fun _ : Λ ↦ 𝕜) 1 j₂ 1
  let y₂ := ((1 : 𝕜) * (A i₁ j₁)⁻¹) • (lp.single (E := fun _ : Λ ↦ 𝕜) 1 j₁ 1) +
    ((-(m : 𝕜)) * (A i₁ j₂)⁻¹) • lp.single (E := fun _ : Λ ↦ 𝕜) 1 j₂ 1
  have hnn_m : RCLike.IsNonnegReal (m : 𝕜) := RCLike.isNonnegReal_ofReal_iff.mpr hm_pos.le
  have htea₂ : NormedSpace.IsTEAPair x₂ y₂ :=
    two_scaled_single_tea hjj (A i₁ j₁)⁻¹ (A i₁ j₂)⁻¹ (m : 𝕜) (-1) 1 (-(m : 𝕜))
      (by simpa [RCLike.star_def] using hnn_m) (by simpa using hnn_m)
  obtain ⟨μ, hμ, hcoord₂⟩ := lp.isNormParallel_one_iff.mp
    ((NormedSpace.preservesNormParallel_iff.mp hT) x₂ y₂ htea₂.isNormParallel)
  have hTx₂_₁ : T x₂ i₁ = ((m - 1 : ℝ) : 𝕜) := by
    rw [apply_two_scaled_single, mul_assoc, inv_mul_cancel₀ h₁₁, mul_one, mul_assoc,
      inv_mul_cancel₀ h₁₂, mul_one, RCLike.ofReal_sub, RCLike.ofReal_one]; ring
  have hTy₂_₁ : T y₂ i₁ = ((1 - m : ℝ) : 𝕜) := by
    rw [apply_two_scaled_single, mul_assoc, inv_mul_cancel₀ h₁₁, mul_one, mul_assoc,
      inv_mul_cancel₀ h₁₂, mul_one, RCLike.ofReal_sub, RCLike.ofReal_one]; ring
  have hTx₂_₂ : T x₂ i₂ = d * (((m - r : ℝ) : 𝕜)) := by
    rw [apply_two_scaled_single]
    calc (m : 𝕜) * (A i₁ j₁)⁻¹ * A i₂ j₁ + (-1 : 𝕜) * (A i₁ j₂)⁻¹ * A i₂ j₂
        = (m : 𝕜) * d - (A i₂ j₂ * (A i₁ j₂)⁻¹) := by ring
      _ = d * (((m - r : ℝ) : 𝕜)) := by rw [hd_eq, ha_real, RCLike.ofReal_sub]; ring
  have hTy₂_₂ : T y₂ i₂ = d * (((1 - r * m : ℝ) : 𝕜)) := by
    rw [apply_two_scaled_single]
    calc (1 : 𝕜) * (A i₁ j₁)⁻¹ * A i₂ j₁ + -(m : 𝕜) * (A i₁ j₂)⁻¹ * A i₂ j₂
        = d - (m : 𝕜) * (A i₂ j₂ * (A i₁ j₂)⁻¹) := by ring
      _ = d * (((1 - r * m : ℝ) : 𝕜)) := by rw [hd_eq, ha_real]; push_cast; ring
  have hi₁_₂ := hcoord₂ i₁
  rw [hTx₂_₁, hTy₂_₁] at hi₁_₂
  have hi₁_alg : μ * (star ((m - 1 : ℝ) : 𝕜) * ((1 - m : ℝ) : 𝕜)) =
      (-μ) * (((m - 1) ^ 2 : ℝ) : 𝕜) := by
    rw [RCLike.star_def, RCLike.conj_ofReal]; push_cast; ring
  rw [hi₁_alg] at hi₁_₂
  have hnegμ : -μ = 1 :=
    eq_one_of_norm_eq_one_of_isNonnegReal_mul_pos (by rw [norm_neg, hμ])
      (sq_pos_of_ne_zero hm_ne_one) hi₁_₂
  have hμ_neg_one : μ = -1 := by simpa using congrArg Neg.neg hnegμ
  have hi₂_₂ := hcoord₂ i₂
  rw [hμ_neg_one, hTx₂_₂, hTy₂_₂] at hi₂_₂
  have hi₂_alg : (-1 : 𝕜) * (star (d * ((m - r : ℝ) : 𝕜)) * (d * ((1 - r * m : ℝ) : 𝕜))) =
      (((-‖d‖ ^ 2 * (m - r) * (1 - r * m) : ℝ) : 𝕜)) := by
    calc (-1 : 𝕜) * (star (d * ((m - r : ℝ) : 𝕜)) * (d * ((1 - r * m : ℝ) : 𝕜)))
        = (-1 : 𝕜) * (star d * d) *
            (star ((m - r : ℝ) : 𝕜) * ((1 - r * m : ℝ) : 𝕜)) := by rw [star_mul]; ring
      _ = (((-‖d‖ ^ 2 * (m - r) * (1 - r * m) : ℝ) : 𝕜)) := by
        simp only [RCLike.star_def, RCLike.conj_mul, RCLike.conj_ofReal]; push_cast; ring
  rw [hi₂_alg, RCLike.isNonnegReal_ofReal_iff] at hi₂_₂
  have hd_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd_ne)
  have hpoly_pos : 0 < (m - r) * (1 - r * m) := by
    have hfactor : (m - r) * (1 - r * m) = (1 - r) ^ 2 * (2 + r) / 4 := by dsimp only [m]; ring
    have hsq : 0 < (1 - r) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hr_ne_one.symm)
    rw [hfactor]; positivity
  nlinarith

private lemma not_disjoint_two_one_of_preservesNormParallel {𝕜 Λ : Type*} [RCLike 𝕜]
    [DecidableEq Λ] {T : lp (fun _ : Λ ↦ 𝕜) 1 →ₗ[𝕜] lp (fun _ : Λ ↦ 𝕜) 1}
    (hT : NormedSpace.PreservesNormParallel T) {i₁ i₂ j₁ j₂ j₃ : Λ}
    (hj₁₂ : j₁ ≠ j₂) (hj₁₃ : j₁ ≠ j₃) (hj₂₃ : j₂ ≠ j₃)
    (h₁₁ : lp.repMatrix T i₁ j₁ ≠ 0) (h₁₂ : lp.repMatrix T i₁ j₂ ≠ 0)
    (h₁₃ : lp.repMatrix T i₁ j₃ = 0)
    (h₂₁ : lp.repMatrix T i₂ j₁ = 0) (h₂₂ : lp.repMatrix T i₂ j₂ = 0)
    (h₂₃ : lp.repMatrix T i₂ j₃ ≠ 0) : False := by
  let A := lp.repMatrix T
  let x₁₂ := ((2 : 𝕜) * (A i₁ j₁)⁻¹) • (lp.single (E := fun _ : Λ ↦ 𝕜) 1 j₁ 1) +
    ((-1 : 𝕜) * (A i₁ j₂)⁻¹) • lp.single (E := fun _ : Λ ↦ 𝕜) 1 j₂ 1
  let y₁₂ := ((1 : 𝕜) * (A i₁ j₁)⁻¹) • (lp.single (E := fun _ : Λ ↦ 𝕜) 1 j₁ 1) +
    ((-2 : 𝕜) * (A i₁ j₂)⁻¹) • lp.single (E := fun _ : Λ ↦ 𝕜) 1 j₂ 1
  let z₃ := (A i₂ j₃)⁻¹ • (lp.single (E := fun _ : Λ ↦ 𝕜) 1 j₃ 1)
  have h2nn : RCLike.IsNonnegReal (2 : 𝕜) := ⟨2, by norm_num, (RCLike.ofReal_ofNat 2).symm⟩
  have htea₁₂ : NormedSpace.IsTEAPair x₁₂ y₁₂ := by
    refine two_scaled_single_tea hj₁₂ (A i₁ j₁)⁻¹ (A i₁ j₂)⁻¹ 2 (-1) 1 (-2) ?_ ?_
    · simpa using h2nn
    · have h : star (-1 : 𝕜) * (-2 : 𝕜) = (2 : 𝕜) := by norm_num
      rwa [h]
  have hz₃_single : z₃ = lp.single (E := fun _ : Λ ↦ 𝕜) 1 j₃ (A i₂ j₃)⁻¹ := by
    ext k
    simp only [z₃, lp.coeFn_smul, Pi.smul_apply, lp.single_apply, Pi.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
  have htea₃ : NormedSpace.IsTEAPair z₃ z₃ := by
    rw [hz₃_single]; exact single_one_tea j₃ (RCLike.isNonnegReal_conj_mul_self _)
  have htea : NormedSpace.IsTEAPair (x₁₂ + z₃) (y₁₂ + z₃) := by
    refine disjoint_tea_add htea₁₂ htea₃ fun k ↦ ?_
    by_cases hkj₃ : k = j₃
    · subst hkj₃; left
      simp only [x₁₂, y₁₂, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
        lp.single_apply, Pi.single_eq_of_ne hj₁₃.symm, Pi.single_eq_of_ne hj₂₃.symm,
        smul_zero, add_zero, and_self]
    · right
      rw [hz₃_single, lp.single_apply, Pi.single_eq_of_ne hkj₃]
      exact ⟨rfl, rfl⟩
  obtain ⟨μ, hμ, hcoord⟩ := lp.isNormParallel_one_iff.mp
    ((NormedSpace.preservesNormParallel_iff.mp hT) (x₁₂ + z₃) (y₁₂ + z₃) htea.isNormParallel)
  have hTz₃_₁ : T z₃ i₁ = 0 := by
    simp only [z₃, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ← lp.repMatrix_apply,
      h₁₃, mul_zero]
  have hTz₃_₂ : T z₃ i₂ = 1 := by
    simp only [z₃, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ← lp.repMatrix_apply]
    exact inv_mul_cancel₀ h₂₃
  have hTx_₁ : T (x₁₂ + z₃) i₁ = 1 := by
    rw [map_add, lp.coeFn_add, Pi.add_apply, hTz₃_₁, add_zero, apply_two_scaled_single, mul_assoc,
      inv_mul_cancel₀ h₁₁, mul_one, mul_assoc, inv_mul_cancel₀ h₁₂, mul_one]; norm_num
  have hTy_₁ : T (y₁₂ + z₃) i₁ = -1 := by
    rw [map_add, lp.coeFn_add, Pi.add_apply, hTz₃_₁, add_zero, apply_two_scaled_single, mul_assoc,
      inv_mul_cancel₀ h₁₁, mul_one, mul_assoc, inv_mul_cancel₀ h₁₂, mul_one]; norm_num
  have hTx_₂ : T (x₁₂ + z₃) i₂ = 1 := by
    rw [map_add, lp.coeFn_add, Pi.add_apply, hTz₃_₂, apply_two_scaled_single, h₂₁, h₂₂]; norm_num
  have hTy_₂ : T (y₁₂ + z₃) i₂ = 1 := by
    rw [map_add, lp.coeFn_add, Pi.add_apply, hTz₃_₂, apply_two_scaled_single, h₂₁, h₂₂]; norm_num
  have hi₁ := hcoord i₁
  have hi₂ := hcoord i₂
  rw [hTx_₁, hTy_₁, star_one, one_mul, mul_neg_one] at hi₁
  rw [hTx_₂, hTy_₂, star_one, mul_one, mul_one] at hi₂
  have hμ0 : μ = 0 := eq_zero_of_isNonnegReal_and_neg hi₂ hi₁
  rw [hμ0, norm_zero] at hμ
  exact zero_ne_one hμ

end Helpers

section Classification

/-- **Theorem 3.2(a)**: a bounded linear operator `T` on
`lp (fun _ : Λ ↦ 𝕜) 1` preserves TEA pairs if and only if each row of its representation matrix
`lp.repMatrix T.toLinearMap` contains at most one nonzero entry. -/
theorem preservesTEAPairs_one_iff {𝕜 Λ : Type*} [RCLike 𝕜] [DecidableEq Λ]
    (T : lp (fun _ : Λ ↦ 𝕜) 1 →L[𝕜] lp (fun _ : Λ ↦ 𝕜) 1) :
    NormedSpace.PreservesTEAPairs T.toLinearMap ↔
      Matrix.AtMostOneNonzeroPerRow (lp.repMatrix T.toLinearMap) := by
  let A : Matrix Λ Λ 𝕜 := lp.repMatrix T.toLinearMap
  constructor
  · intro hT
    rw [Matrix.atMostOneNonzeroPerRow_iff (A := A)]
    intro i j₁ j₂ h₁ h₂
    by_contra hjj
    let x := ((2 : 𝕜) * (A i j₁)⁻¹) • (lp.single (E := fun _ : Λ ↦ 𝕜) 1 j₁ 1) +
      ((-1 : 𝕜) * (A i j₂)⁻¹) • lp.single (E := fun _ : Λ ↦ 𝕜) 1 j₂ 1
    let y := ((1 : 𝕜) * (A i j₁)⁻¹) • (lp.single (E := fun _ : Λ ↦ 𝕜) 1 j₁ 1) +
      ((-2 : 𝕜) * (A i j₂)⁻¹) • lp.single (E := fun _ : Λ ↦ 𝕜) 1 j₂ 1
    have h2nn : RCLike.IsNonnegReal (2 : 𝕜) := ⟨2, by norm_num, (RCLike.ofReal_ofNat 2).symm⟩
    have htea : NormedSpace.IsTEAPair x y := by
      refine two_scaled_single_tea hjj (A i j₁)⁻¹ (A i j₂)⁻¹ 2 (-1) 1 (-2) ?_ ?_
      · simpa using h2nn
      · have h : star (-1 : 𝕜) * (-2 : 𝕜) = (2 : 𝕜) := by norm_num
        rwa [h]
    have hi : RCLike.IsNonnegReal (star (T x i) * T y i) :=
      lp.isTEAPair_one_iff.mp ((NormedSpace.preservesTEAPairs_iff.mp hT) x y htea) i
    have hTx : T x i = 1 := by
      change T.toLinearMap x i = 1
      rw [apply_two_scaled_single, mul_assoc, inv_mul_cancel₀ h₁, mul_one, mul_assoc,
        inv_mul_cancel₀ h₂, mul_one]; norm_num
    have hTy : T y i = -1 := by
      change T.toLinearMap y i = -1
      rw [apply_two_scaled_single, mul_assoc, inv_mul_cancel₀ h₁, mul_one, mul_assoc,
        inv_mul_cancel₀ h₂, mul_one]; norm_num
    rw [hTx, hTy, star_one, one_mul] at hi
    have hre := (RCLike.isNonnegReal_iff_re_im.mp hi).1
    simp at hre
    linarith
  · intro hA
    rw [Matrix.atMostOneNonzeroPerRow_iff (A := A)] at hA
    rw [NormedSpace.preservesTEAPairs_iff]
    intro x y hxy
    rw [lp.isTEAPair_one_iff] at hxy ⊢
    intro α
    have hx_sum := lp.hasSum_repMatrix_mul ENNReal.one_ne_top T x α
    have hy_sum := lp.hasSum_repMatrix_mul ENNReal.one_ne_top T y α
    by_cases hex : ∃ β₀ : Λ, A α β₀ ≠ 0
    · obtain ⟨β₀, hβ₀⟩ := hex
      have hcoord (z : lp (fun _ : Λ ↦ 𝕜) 1)
          (hz : HasSum (fun β ↦ A α β * z β) (T z α)) :
          T z α = A α β₀ * z β₀ := by
        refine hz.unique (hasSum_single β₀ fun β hββ₀ ↦ ?_)
        have hzero : A α β = 0 := by by_contra hne; exact hββ₀ (hA α β β₀ hne hβ₀)
        rw [hzero, zero_mul]
      change RCLike.IsNonnegReal (star (T x α) * T y α)
      rw [hcoord x hx_sum, hcoord y hy_sum]
      have halg : star (A α β₀ * x β₀) * (A α β₀ * y β₀) =
          (star (A α β₀) * A α β₀) * (star (x β₀) * y β₀) := by rw [star_mul']; ring
      exact halg ▸ (RCLike.isNonnegReal_conj_mul_self (A α β₀)).mul (hxy β₀)
    · push Not at hex
      have hzero : T x α = 0 := by
        refine hx_sum.unique ?_
        have hfun : (fun β ↦ A α β * x β) = fun _ ↦ 0 :=
          funext fun β ↦ by rw [hex β, zero_mul]
        rw [hfun]
        exact hasSum_zero
      change RCLike.IsNonnegReal (star (T x α) * T y α)
      rw [hzero, star_zero, zero_mul]
      exact RCLike.isNonnegReal_zero

/-- **Theorem 3.2(b)**: a bounded linear operator `T` on
`lp (fun _ : Λ ↦ 𝕜) 1` preserves norm-parallel pairs if and only if `T` preserves TEA pairs or
`T x = (∑' l : Λ, u l * x l) • v` for some `u : lp (fun _ : Λ ↦ 𝕜) ∞` and
`v : lp (fun _ : Λ ↦ 𝕜) 1`. -/
theorem preservesNormParallel_one_iff {𝕜 Λ : Type*} [RCLike 𝕜]
    (T : lp (fun _ : Λ ↦ 𝕜) 1 →L[𝕜] lp (fun _ : Λ ↦ 𝕜) 1) :
    NormedSpace.PreservesNormParallel T.toLinearMap ↔
      NormedSpace.PreservesTEAPairs T.toLinearMap ∨
        ∃ (u : lp (fun _ : Λ ↦ 𝕜) ∞) (v : lp (fun _ : Λ ↦ 𝕜) 1),
          ∀ x : lp (fun _ : Λ ↦ 𝕜) 1, T x = (∑' l : Λ, u l * x l) • v := by
  classical
  set A : Matrix Λ Λ 𝕜 := lp.repMatrix T.toLinearMap
  constructor
  · intro hT
    by_cases hrow : Matrix.AtMostOneNonzeroPerRow A
    · exact Or.inl ((preservesTEAPairs_one_iff T).mpr hrow)
    · right
      rw [Matrix.atMostOneNonzeroPerRow_iff (A := A)] at hrow
      push Not at hrow
      obtain ⟨α₁, β₁, β₂, h₁₁, h₁₂, hβ₁₂⟩ := hrow
      have hall_rows : ∀ α₂ : Λ, ∃ c : 𝕜, ∀ β : Λ, A α₂ β = c * A α₁ β := by
        intro α₂
        let c : 𝕜 := A α₂ β₁ * (A α₁ β₁)⁻¹
        have hon_supp : ∀ β : Λ, A α₁ β ≠ 0 → A α₂ β = c * A α₁ β := by
          intro β h₁β
          have hrat : A α₂ β * (A α₁ β)⁻¹ = c := by
            by_cases hββ₁ : β = β₁
            · subst hββ₁; rfl
            · by_cases h₂₁ : A α₂ β₁ ≠ 0
              · exact (not_unequal_ratios_of_preservesNormParallel hT (Ne.symm hββ₁)
                  h₁₁ h₁β h₂₁).symm
              · push Not at h₂₁
                by_contra hne
                have h₂β : A α₂ β ≠ 0 := fun h0 ↦ hne (by
                  dsimp only [c]; rw [h0, h₂₁, zero_mul, zero_mul])
                exact hne (not_unequal_ratios_of_preservesNormParallel hT hββ₁ h₁β h₁₁ h₂β)
          calc A α₂ β = (A α₂ β * (A α₁ β)⁻¹) * A α₁ β := by
                rw [mul_assoc, inv_mul_cancel₀ h₁β, mul_one]
            _ = c * A α₁ β := by rw [hrat]
        refine ⟨c, fun β ↦ ?_⟩
        by_cases h₁β : A α₁ β ≠ 0
        · exact hon_supp β h₁β
        · push Not at h₁β
          rw [h₁β, mul_zero]
          by_contra h₂β
          by_cases hc : c = 0
          · have h₂₁ : A α₂ β₁ = 0 := by rw [hon_supp β₁ h₁₁, hc, zero_mul]
            have h₂₂ : A α₂ β₂ = 0 := by rw [hon_supp β₂ h₁₂, hc, zero_mul]
            exact not_disjoint_two_one_of_preservesNormParallel hT hβ₁₂
              (fun h ↦ h₁₁ (h ▸ h₁β)) (fun h ↦ h₁₂ (h ▸ h₁β)) h₁₁ h₁₂ h₁β h₂₁ h₂₂ h₂β
          · have h₂₁ : A α₂ β₁ ≠ 0 := by
              rw [hon_supp β₁ h₁₁]; exact mul_ne_zero hc h₁₁
            have h₂₂ : A α₂ β₂ ≠ 0 := by
              rw [hon_supp β₂ h₁₂]; exact mul_ne_zero hc h₁₂
            have hββ₁ : β ≠ β₁ := fun h ↦ h₁₁ (h ▸ h₁β)
            have hrat := not_unequal_ratios_of_preservesNormParallel (T := T.toLinearMap)
              hT hββ₁.symm h₂₁ h₂β h₁₁
            change A α₁ β₁ * (A α₂ β₁)⁻¹ = A α₁ β * (A α₂ β)⁻¹ at hrat
            rw [h₁β, zero_mul] at hrat
            exact mul_ne_zero h₁₁ (inv_ne_zero h₂₁) hrat
      choose v_fn hv_fn using hall_rows
      have hv_mem : Memℓp v_fn 1 := by
        have hv_eq : v_fn = fun α ↦ (A α₁ β₁)⁻¹ * T (lp.single (E := fun _ : Λ ↦ 𝕜) 1 β₁ 1) α := by
          ext α
          have hA : A α β₁ = T (lp.single (E := fun _ : Λ ↦ 𝕜) 1 β₁ 1) α := rfl
          rw [← hA, hv_fn α β₁, mul_comm (v_fn α), ← mul_assoc, inv_mul_cancel₀ h₁₁, one_mul]
        rw [hv_eq]
        exact (lp.memℓp (((A α₁ β₁)⁻¹) • T (lp.single (E := fun _ : Λ ↦ 𝕜) 1 β₁ 1)))
      have hu_mem : Memℓp (A α₁) ∞ := by
        refine memℓp_infty ⟨‖T‖, ?_⟩
        rintro _ ⟨β, rfl⟩
        change ‖A α₁ β‖ ≤ ‖T‖
        have hA : A α₁ β = T (lp.single (E := fun _ : Λ ↦ 𝕜) 1 β 1) α₁ := rfl
        rw [hA]
        calc ‖T (lp.single (E := fun _ : Λ ↦ 𝕜) 1 β 1) α₁‖
            ≤ ‖T (lp.single (E := fun _ : Λ ↦ 𝕜) 1 β 1)‖ :=
              lp.norm_apply_le_norm one_ne_zero _ α₁
          _ ≤ ‖T‖ * ‖(lp.single (E := fun _ : Λ ↦ 𝕜) 1 β 1)‖ := T.le_opNorm _
          _ = ‖T‖ := by simp [lp.norm_single]
      let u : lp (fun _ : Λ ↦ 𝕜) ∞ := ⟨A α₁, hu_mem⟩
      let v : lp (fun _ : Λ ↦ 𝕜) 1 := ⟨v_fn, hv_mem⟩
      refine ⟨u, v, fun x ↦ ?_⟩
      ext α
      have hx_sum := lp.hasSum_repMatrix_mul ENNReal.one_ne_top T x α
      have hsumm : Summable fun l : Λ ↦ u l * x l := by
        refine Summable.of_norm_bounded (((lp.memℓp x).summable (by simp)).mul_left ‖u‖) fun l ↦ ?_
        simpa [norm_mul, Real.rpow_one] using mul_le_mul_of_nonneg_right
          (lp.norm_apply_le_norm ENNReal.top_ne_zero u l) (norm_nonneg (x l))
      have hprod_sum : HasSum (fun l : Λ ↦ A α l * x l) (v_fn α * ∑' l : Λ, u l * x l) := by
        have hmul := hsumm.hasSum.mul_left (v_fn α)
        refine hmul.congr_fun fun l ↦ ?_
        dsimp only [Function.comp_def, u]
        rw [hv_fn α l, mul_assoc]
      rw [hx_sum.unique hprod_sum, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  · rintro (htea | ⟨u, v, hrank⟩)
    · exact htea.preservesNormParallel
    · rw [NormedSpace.preservesNormParallel_iff]
      intro x y _
      change NormedSpace.IsNormParallel 𝕜 (T x) (T y)
      rw [hrank x, hrank y]
      by_cases hx : (∑' l : Λ, u l * x l) = 0
      · rw [hx, zero_smul]
        exact NormedSpace.isNormParallel_zero_left _
      · refine NormedSpace.isNormParallel_of_linearDependent (Or.inr ?_)
        refine ⟨(∑' l : Λ, u l * y l) * (∑' l : Λ, u l * x l)⁻¹, ?_⟩
        rw [smul_smul, mul_assoc, inv_mul_cancel₀ hx, mul_one]

end Classification

end lp

end Papers.arxiv_2407_19276
