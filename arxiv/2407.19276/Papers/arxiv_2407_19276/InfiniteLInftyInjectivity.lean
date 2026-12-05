module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chi-Kwong Li, Ming-Cheng Tsai, Ya-Shu Wang, and Ngai-Ching Wong, "Linear maps preserving
ℓ_p-norm parallel vectors", arXiv:2407.19276 (v1), https://arxiv.org/abs/2407.19276.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2407_19276.AMatrix
public import Papers.arxiv_2407_19276.InfiniteChar
public import Papers.arxiv_2407_19276.InfiniteLInfty

import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# Injectivity of Norm-Parallel Preservers and Right-Shift Sharpness in `ℓ_∞(Λ)`

Formalizes Lemma 3.3(b)(ii) (`\label{lem:inf-par-1dim-F}`, `main.tex:1044-1061`) and the
non-surjective right-shift isometry example (`main.tex:1064-1068`) for
`lp (fun _ : Λ ↦ 𝕜) ∞` over `𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`). Also provides an explicit Case-1
counterexample showing that the intermediate proof claim in `main.tex:1049-1054` (asserting
eventual parallelism for all perturbations supported on `Λ' = {λ | |v_λ| < 1}`) fails when
`sup_{λ ∈ Λ'} |v_λ| = 1`, while Lemma 3.3(b)(ii) itself holds unconditionally via a repaired
two-case argument.

All results are proved under standard Lean axioms.

## Main declarations

- Lemma 3.3(b)(ii) for `ℓ_∞(Λ)`:
  `lp.injective_of_preservesNormParallel_of_one_lt_rank_top`,
  `lp.injective_of_preservesNormParallel_of_one_lt_finrank_top`.
- Right-shift non-surjective isometry sharpness (`main.tex:1064-1068`) for `ℓ_∞(ℕ)`:
  `lp.exists_isometry_preservesTEAPairs_and_normParallel_not_surjective_top`.
- Proof-step Case-1 erratum counterexample (`main.tex:1049-1054`):
  `lp.exists_counterexample_proof_lem_inf_par_1dim_F_b_ii`.

## Source correspondence

- Section 3 (`\label{s:inf-dim}`, `arXiv:2407.19276v1`, lines 1044–1068):
  - `\label{lem:inf-par-1dim-F}` (Lemma 3.3(b)(ii) for `ℓ_∞(Λ)`):
    `lp.injective_of_preservesNormParallel_of_one_lt_rank_top`,
    `lp.injective_of_preservesNormParallel_of_one_lt_finrank_top`.
  - Right-shift non-surjective isometry example for `ℓ_∞(ℕ)` (lines 1064–1068):
    `lp.exists_isometry_preservesTEAPairs_and_normParallel_not_surjective_top`.
  - Intermediate proof claim counterexample (lines 1049–1054):
    `lp.exists_counterexample_proof_lem_inf_par_1dim_F_b_ii`.

## Formalization Notes

- **Proof of Lemma 3.3(b)(ii) (`main.tex:1049-1054`)**: taking `Λ' = {λ ∈ Λ : |v_λ| < 1}`, the
  proof claims that for any `x, y ∈ ℓ_∞(Λ)` vanishing outside `Λ'`, `ξ v + x` and `ξ v + y` are
  parallel for large `ξ > 0`. This intermediate claim fails when `sup_{λ ∈ Λ'} |v_λ| = 1`, as
  refuted on `ℓ_∞(ℕ)` by `lp.exists_counterexample_proof_lem_inf_par_1dim_F_b_ii`. Lemma 3.3(b)(ii)
  itself remains true unconditionally and is proved cleanly by splitting on whether at least two
  coordinates satisfy `‖v λ‖ < 1` or at most one coordinate satisfies `‖v λ‖ < 1` (leaving
  infinitely many coordinates of modulus `1`).
-/

public section

open Filter Topology
open scoped Cardinal ENNReal

namespace Papers.arxiv_2407_19276

namespace lp

section InjectivityParallelTop

private lemma norm_top_eq_of_le_of_apply_eq {𝕜 Λ : Type*} [RCLike 𝕜]
    {x : lp (fun _ : Λ ↦ 𝕜) ∞} {r : ℝ} (hr : 0 ≤ r)
    (hall : ∀ l : Λ, ‖x l‖ ≤ r) {l₀ : Λ} (hl₀ : ‖x l₀‖ = r) : ‖x‖ = r :=
  le_antisymm (lp.norm_le_of_forall_le hr hall)
    (hl₀ ▸ lp.norm_apply_le_norm ENNReal.top_ne_zero x l₀)

private lemma norm_top_eq_of_le_of_forall_lt {𝕜 Λ : Type*} [RCLike 𝕜]
    {x : lp (fun _ : Λ ↦ 𝕜) ∞} {R : ℝ} (hR : 0 ≤ R)
    (hall : ∀ l : Λ, ‖x l‖ ≤ R) (hnear : ∀ r : ℝ, r < R → ∃ l : Λ, r < ‖x l‖) :
    ‖x‖ = R := by
  refine le_antisymm (lp.norm_le_of_forall_le hR hall) ?_
  by_contra hlt
  push Not at hlt
  obtain ⟨l, hl⟩ := hnear ‖x‖ hlt
  have hle := lp.norm_apply_le_norm ENNReal.top_ne_zero x l
  linarith

private lemma isNormParallel_top_of_peak {𝕜 Λ : Type*} [RCLike 𝕜]
    {x y : lp (fun _ : Λ ↦ 𝕜) ∞} {k : Λ} (hx : ‖x k‖ = ‖x‖) (hy : ‖y k‖ = ‖y‖) :
    NormedSpace.IsNormParallel 𝕜 x y := by
  have hne : Nonempty Λ := ⟨k⟩
  refine lp.isNormParallel_top_iff.mpr ⟨pure k, ?_⟩
  have heq : ‖star (x k) * y k‖ = ‖x‖ * ‖y‖ := by rw [norm_mul, norm_star, hx, hy]
  rw [← heq]
  exact tendsto_pure_nhds (fun l ↦ ‖star (x l) * y l‖) k

private lemma isNormParallel_cMap_of_peak {𝕜 X : Type*} [RCLike 𝕜] [TopologicalSpace X]
    [CompactSpace X] {F G : C(X, 𝕜)} {k : X} (hF : ‖F k‖ = ‖F‖) (hG : ‖G k‖ = ‖G‖) :
    NormedSpace.IsNormParallel 𝕜 F G := by
  obtain ⟨μ, hμ, hμ_eq⟩ := RCLike.exists_unimodular_mul_eq_norm (star (F k) * G k)
  refine NormedSpace.isNormParallel_iff.mpr ⟨μ, hμ, ?_⟩
  have hnn : RCLike.IsNonnegReal (star (F k) * (μ * G k)) := by
    refine RCLike.isNonnegReal_iff.mpr ⟨‖star (F k) * G k‖, norm_nonneg _, ?_⟩
    calc star (F k) * (μ * G k) = μ * (star (F k) * G k) := by ring
      _ = ↑‖star (F k) * G k‖ := hμ_eq
  have hadd_pt : ‖F k + μ * G k‖ = ‖F‖ + ‖G‖ := by
    rw [RCLike.norm_add_eq_iff_isNonnegReal_conj_mul.mpr hnn, norm_mul, hμ, one_mul, hF, hG]
  have hle₁ : ‖F k + μ * G k‖ ≤ ‖F + μ • G‖ := by
    simpa using ContinuousMap.norm_coe_le_norm (F + μ • G) k
  have hle₂ : ‖F + μ • G‖ ≤ ‖F‖ + ‖μ • G‖ := norm_add_le F (μ • G)
  have hμG : ‖μ • G‖ = ‖G‖ := by rw [norm_smul, hμ, one_mul]
  linarith

private lemma rank_range_le_one_of_le_span_singleton_top {𝕜 V W : Type*} [DivisionRing 𝕜]
    [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]
    (T : V →ₗ[𝕜] W) (u₀ : W)
    (hle : LinearMap.range T ≤ Submodule.span 𝕜 ({u₀} : Set W)) :
    Module.rank 𝕜 (LinearMap.range T) ≤ 1 := by
  classical
  rw [rank_le_one_iff]
  by_cases hu₀ : u₀ ∈ LinearMap.range T
  · refine ⟨⟨u₀, hu₀⟩, fun ⟨w, hw⟩ ↦ ?_⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hle hw)
    exact ⟨c, Subtype.ext hc⟩
  · refine ⟨0, fun ⟨w, hw⟩ ↦ ⟨0, Subtype.ext ?_⟩⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hle hw)
    by_cases hc0 : c = 0
    · simpa [hc0] using hc
    · exfalso
      apply hu₀
      have : u₀ = c⁻¹ • w := by rw [← hc, inv_smul_smul₀ hc0]
      rw [this]
      exact (LinearMap.range T).smul_mem c⁻¹ hw

private lemma exists_nontrivial_combo_of_rank_map_le_one {𝕜 V W : Type*} [Field 𝕜]
    [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]
    {T : V →ₗ[𝕜] W} {w₁ w₂ : V}
    (hrank : Module.rank 𝕜 (Submodule.map T (Submodule.span 𝕜 ({w₁, w₂} : Set V))) ≤ 1) :
    ∃ a b : 𝕜, (a ≠ 0 ∨ b ≠ 0) ∧ a • T w₁ + b • T w₂ = 0 := by
  rw [rank_le_one_iff] at hrank
  obtain ⟨v₀, hv₀⟩ := hrank
  obtain ⟨c₁, hc₁⟩ := hv₀ ⟨T w₁, w₁, Submodule.subset_span (by simp), rfl⟩
  obtain ⟨c₂, hc₂⟩ := hv₀ ⟨T w₂, w₂, Submodule.subset_span (by simp), rfl⟩
  have h1 : T w₁ = c₁ • (v₀ : W) := (congrArg Subtype.val hc₁).symm
  have h2 : T w₂ = c₂ • (v₀ : W) := (congrArg Subtype.val hc₂).symm
  by_cases hc1 : c₁ = 0
  · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
    simp [h1, hc1]
  · refine ⟨c₂, -c₁, Or.inr (neg_ne_zero.mpr hc1), ?_⟩
    rw [h1, h2, smul_smul, smul_smul, ← add_smul]
    simp [mul_comm]

private lemma one_lt_rank_of_one_lt_finrank_top {𝕜 V : Type*} [Ring 𝕜]
    [AddCommGroup V] [Module 𝕜 V] (h : 1 < Module.finrank 𝕜 V) :
    (1 : Cardinal) < Module.rank 𝕜 V := by
  by_contra hle
  push Not at hle
  have hto : Module.finrank 𝕜 V ≤ 1 := by
    rw [Module.finrank]
    have := Cardinal.toNat_le_toNat hle Cardinal.one_lt_aleph0
    simpa using this
  omega

private lemma rank_range_le_one_of_pairwise_isNormParallel_top' {𝕜 Λ : Type*} [RCLike 𝕜]
    {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    (T : V →ₗ[𝕜] lp (fun _ : Λ ↦ 𝕜) ∞)
    (hpar : ∀ u ∈ LinearMap.range T, ∀ w ∈ LinearMap.range T, NormedSpace.IsNormParallel 𝕜 u w) :
    Module.rank 𝕜 (LinearMap.range T) ≤ 1 :=
  lp.rank_le_one_of_pairwise_isNormParallel_top hpar

private lemma rank_range_le_one_of_apply_single_eq_zero_top {𝕜 Λ : Type*} [RCLike 𝕜]
    [DecidableEq Λ] {T : lp (fun _ : Λ ↦ 𝕜) ∞ →ₗ[𝕜] lp (fun _ : Λ ↦ 𝕜) ∞}
    (hT : NormedSpace.PreservesNormParallel T)
    {l₀ : Λ} (hl₀ : T (lp.single (E := fun _ : Λ ↦ 𝕜) ∞ l₀ 1) = 0) :
    Module.rank 𝕜 (LinearMap.range T) ≤ 1 := by
  classical
  refine rank_range_le_one_of_pairwise_isNormParallel_top' T ?_
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  let e₀ : lp (fun _ : Λ ↦ 𝕜) ∞ := lp.single (E := fun _ : Λ ↦ 𝕜) ∞ l₀ 1
  let M : ℝ := ‖x‖ + ‖y‖ + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  let x' : lp (fun _ : Λ ↦ 𝕜) ∞ := x + (((M : ℝ) : 𝕜) - x l₀) • e₀
  let y' : lp (fun _ : Λ ↦ 𝕜) ∞ := y + (((M : ℝ) : 𝕜) - y l₀) • e₀
  have hx'_l₀ : x' l₀ = ((M : ℝ) : 𝕜) := by
    change x l₀ + (((M : ℝ) : 𝕜) - x l₀) * e₀ l₀ = ((M : ℝ) : 𝕜)
    simp [e₀]
  have hy'_l₀ : y' l₀ = ((M : ℝ) : 𝕜) := by
    change y l₀ + (((M : ℝ) : 𝕜) - y l₀) * e₀ l₀ = ((M : ℝ) : 𝕜)
    simp [e₀]
  have hx'_norm : ‖x'‖ = M := by
    refine norm_top_eq_of_le_of_apply_eq hM_pos.le (fun l ↦ ?_) (l₀ := l₀) ?_
    · by_cases hll₀ : l = l₀
      · subst hll₀; rw [hx'_l₀, RCLike.norm_ofReal, abs_of_pos hM_pos]
      · have hxl : x' l = x l := by
          change x l + (((M : ℝ) : 𝕜) - x l₀) * e₀ l = x l
          simp [e₀, Pi.single_eq_of_ne hll₀]
        rw [hxl]
        calc ‖x l‖ ≤ ‖x‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero x l
          _ ≤ M := by dsimp [M]; linarith [norm_nonneg y]
    · rw [hx'_l₀, RCLike.norm_ofReal, abs_of_pos hM_pos]
  have hy'_norm : ‖y'‖ = M := by
    refine norm_top_eq_of_le_of_apply_eq hM_pos.le (fun l ↦ ?_) (l₀ := l₀) ?_
    · by_cases hll₀ : l = l₀
      · subst hll₀; rw [hy'_l₀, RCLike.norm_ofReal, abs_of_pos hM_pos]
      · have hyl : y' l = y l := by
          change y l + (((M : ℝ) : 𝕜) - y l₀) * e₀ l = y l
          simp [e₀, Pi.single_eq_of_ne hll₀]
        rw [hyl]
        calc ‖y l‖ ≤ ‖y‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero y l
          _ ≤ M := by dsimp [M]; linarith [norm_nonneg x]
    · rw [hy'_l₀, RCLike.norm_ofReal, abs_of_pos hM_pos]
  have hsum_l₀ : (x' + y') l₀ = ((2 * M : ℝ) : 𝕜) := by
    change x' l₀ + y' l₀ = ((2 * M : ℝ) : 𝕜)
    rw [hx'_l₀, hy'_l₀, RCLike.ofReal_mul, RCLike.ofReal_ofNat]
    ring
  have hsum_le : ‖x' + y'‖ ≤ ‖x'‖ + ‖y'‖ := norm_add_le x' y'
  have hsum_ge : 2 * M ≤ ‖x' + y'‖ := by
    calc 2 * M = ‖(x' + y') l₀‖ := by rw [hsum_l₀, RCLike.norm_ofReal, abs_of_pos (by positivity)]
      _ ≤ ‖x' + y'‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero (x' + y') l₀
  have htea : NormedSpace.IsTEAPair x' y' := by
    rw [NormedSpace.isTEAPair_iff]
    linarith
  have hTx' : T x' = T x := by
    dsimp [x', e₀]
    rw [map_add, map_smul, hl₀, smul_zero, add_zero]
  have hTy' : T y' = T y := by
    dsimp [y', e₀]
    rw [map_add, map_smul, hl₀, smul_zero, add_zero]
  simpa only [hTx', hTy'] using hT x' y' htea.isNormParallel

private lemma rank_range_le_one_of_ker_unique_max_top {𝕜 Λ : Type*} [RCLike 𝕜]
    {T : lp (fun _ : Λ ↦ 𝕜) ∞ →ₗ[𝕜] lp (fun _ : Λ ↦ 𝕜) ∞}
    (hT : NormedSpace.PreservesNormParallel T) {v : lp (fun _ : Λ ↦ 𝕜) ∞}
    (hv_ker : T v = 0) {j₀ : Λ} (hj₀ : ‖v j₀‖ = 1)
    {M : ℝ} (hM_lt : M < 1) (hother : ∀ l : Λ, l ≠ j₀ → ‖v l‖ ≤ M) :
    Module.rank 𝕜 (LinearMap.range T) ≤ 1 := by
  let M' : ℝ := max M 0
  have hM'_lt : M' < 1 := max_lt hM_lt zero_lt_one
  have hother' : ∀ l : Λ, l ≠ j₀ → ‖v l‖ ≤ M' :=
    fun l hl ↦ le_trans (hother l hl) (le_max_left M 0)
  let E : Submodule 𝕜 (lp (fun _ : Λ ↦ 𝕜) ∞) :=
    { carrier := {x | x j₀ = 0}
      add_mem' := fun {a b} ha hb ↦ by
        change a j₀ + b j₀ = 0
        rw [show a j₀ = 0 from ha, show b j₀ = 0 from hb, add_zero]
      zero_mem' := rfl
      smul_mem' := fun c {a} ha ↦ by
        change c * a j₀ = 0
        rw [show a j₀ = 0 from ha, mul_zero] }
  have hE_par : ∀ u ∈ Submodule.map T E, ∀ w ∈ Submodule.map T E,
      NormedSpace.IsNormParallel 𝕜 u w := by
    rintro _ ⟨x, hxE, rfl⟩ _ ⟨y, hyE, rfl⟩
    have h1M : 0 < 1 - M' := sub_pos.mpr hM'_lt
    let r : ℝ := (‖x‖ + ‖y‖ + 1) / (1 - M') + 1
    have hr_pos : 0 < r := by dsimp [r]; positivity
    have hr_bound : ∀ z : lp (fun _ : Λ ↦ 𝕜) ∞, ‖z‖ ≤ ‖x‖ + ‖y‖ →
        ∀ l : Λ, l ≠ j₀ → r * ‖v l‖ + ‖z‖ ≤ r := by
      intro z hz l hlj
      have hmul : ((‖x‖ + ‖y‖ + 1) / (1 - M')) * (1 - M') = ‖x‖ + ‖y‖ + 1 :=
        div_mul_cancel₀ _ h1M.ne'
      have hvl : ‖v l‖ ≤ M' := hother' l hlj
      have h1 : r * ‖v l‖ ≤ r * M' := mul_le_mul_of_nonneg_left hvl hr_pos.le
      dsimp [r] at h1 ⊢
      nlinarith
    have hnorm_rvz : ∀ z : lp (fun _ : Λ ↦ 𝕜) ∞, z j₀ = 0 → ‖z‖ ≤ ‖x‖ + ‖y‖ →
        ‖((r : ℝ) : 𝕜) • v + z‖ = r := by
      intro z hz0 hzle
      refine norm_top_eq_of_le_of_apply_eq hr_pos.le (fun l ↦ ?_) (l₀ := j₀) ?_
      · by_cases hlj : l = j₀
        · subst hlj
          change ‖((r : ℝ) : 𝕜) * v l + z l‖ ≤ r
          rw [hz0, add_zero, norm_mul, RCLike.norm_ofReal, abs_of_pos hr_pos, hj₀, mul_one]
        · calc ‖(((r : ℝ) : 𝕜) • v + z) l‖
              ≤ ‖(((r : ℝ) : 𝕜) • v) l‖ + ‖z l‖ := norm_add_le _ _
            _ ≤ r * ‖v l‖ + ‖z‖ := by
              change ‖((r : ℝ) : 𝕜) * v l‖ + ‖z l‖ ≤ r * ‖v l‖ + ‖z‖
              rw [norm_mul, RCLike.norm_ofReal, abs_of_pos hr_pos]
              exact add_le_add le_rfl (lp.norm_apply_le_norm ENNReal.top_ne_zero z l)
            _ ≤ r := hr_bound z hzle l hlj
      · change ‖((r : ℝ) : 𝕜) * v j₀ + z j₀‖ = r
        rw [hz0, add_zero, norm_mul, RCLike.norm_ofReal, abs_of_pos hr_pos, hj₀, mul_one]
    have hx_norm := hnorm_rvz x hxE (le_add_of_nonneg_right (norm_nonneg y))
    have hy_norm := hnorm_rvz y hyE (le_add_of_nonneg_left (norm_nonneg x))
    have hx0 : x j₀ = 0 := hxE
    have hy0 : y j₀ = 0 := hyE
    have h2r : 0 < 2 * r := by positivity
    have hsum_j₀ : ‖((((r : ℝ) : 𝕜) • v + x) + (((r : ℝ) : 𝕜) • v + y)) j₀‖ = 2 * r := by
      simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx0,
        hy0, add_zero]
      rw [← two_mul, ← mul_assoc, ← RCLike.ofReal_ofNat, ← RCLike.ofReal_mul, norm_mul,
        RCLike.norm_ofReal, abs_of_pos h2r, hj₀, mul_one]
    have hsum_ge : 2 * r ≤ ‖(((r : ℝ) : 𝕜) • v + x) + (((r : ℝ) : 𝕜) • v + y)‖ :=
      hsum_j₀ ▸ lp.norm_apply_le_norm ENNReal.top_ne_zero _ j₀
    have hsum_le := norm_add_le (((r : ℝ) : 𝕜) • v + x) (((r : ℝ) : 𝕜) • v + y)
    have htea : NormedSpace.IsTEAPair (((r : ℝ) : 𝕜) • v + x) (((r : ℝ) : 𝕜) • v + y) := by
      rw [NormedSpace.isTEAPair_iff]; linarith
    have hTx : T (((r : ℝ) : 𝕜) • v + x) = T x := by simp [map_add, hv_ker]
    have hTy : T (((r : ℝ) : 𝕜) • v + y) = T y := by simp [map_add, hv_ker]
    simpa only [hTx, hTy] using hT _ _ htea.isNormParallel
  have hrange_eq : LinearMap.range T = Submodule.map T E := by
    apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      have hvj₀_ne : v j₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hj₀]; exact one_ne_zero)
      let c : 𝕜 := z j₀ * (v j₀)⁻¹
      refine ⟨z - c • v, ?_, ?_⟩
      · change z j₀ - c * v j₀ = 0
        simp [c, mul_assoc, inv_mul_cancel₀ hvj₀_ne]
      · simp [map_sub, map_smul, hv_ker]
    · rintro _ ⟨z, -, rfl⟩
      exact ⟨z, rfl⟩
  refine rank_range_le_one_of_pairwise_isNormParallel_top' T ?_
  intro u hu w hw
  rw [hrange_eq] at hu hw
  exact hE_par u hu w hw

private lemma rank_range_le_one_of_ker_two_unit_top {𝕜 Λ : Type*} [RCLike 𝕜]
    {T : lp (fun _ : Λ ↦ 𝕜) ∞ →ₗ[𝕜] lp (fun _ : Λ ↦ 𝕜) ∞}
    (hT : NormedSpace.PreservesNormParallel T) {v : lp (fun _ : Λ ↦ 𝕜) ∞}
    (hv_ker : T v = 0) {j₁ j₂ : Λ} (hj₁₂ : j₁ ≠ j₂)
    (hj₁ : ‖v j₁‖ = 1) (hj₂ : ‖v j₂‖ = 1) (hzero : ∀ l : Λ, l ≠ j₁ → l ≠ j₂ → v l = 0) :
    Module.rank 𝕜 (LinearMap.range T) ≤ 1 := by
  classical
  let w₁ : lp (fun _ : Λ ↦ 𝕜) ∞ := v j₁ • lp.single (E := fun _ : Λ ↦ 𝕜) ∞ j₁ 1
  let w₂ : lp (fun _ : Λ ↦ 𝕜) ∞ := v j₂ • lp.single (E := fun _ : Λ ↦ 𝕜) ∞ j₂ 1
  have hv_eq_w : v = w₁ + w₂ := by
    ext l
    by_cases hl1 : l = j₁
    · subst hl1
      change v l = v l * (lp.single (E := fun _ : Λ ↦ 𝕜) ∞ l 1) l +
        v j₂ * (lp.single (E := fun _ : Λ ↦ 𝕜) ∞ j₂ 1) l
      simp [hj₁₂]
    · by_cases hl2 : l = j₂
      · subst hl2
        change v l = v j₁ * (lp.single (E := fun _ : Λ ↦ 𝕜) ∞ j₁ 1) l +
          v l * (lp.single (E := fun _ : Λ ↦ 𝕜) ∞ l 1) l
        simp [hj₁₂.symm]
      · change v l = v j₁ * (lp.single (E := fun _ : Λ ↦ 𝕜) ∞ j₁ 1) l +
          v j₂ * (lp.single (E := fun _ : Λ ↦ 𝕜) ∞ j₂ 1) l
        simp [Pi.single_eq_of_ne hl1, Pi.single_eq_of_ne hl2, hzero l hl1 hl2]
  have hTw₂ : T w₂ = -T w₁ := by
    have h1 : T w₁ + T w₂ = 0 := by rw [← map_add, ← hv_eq_w, hv_ker]
    exact eq_neg_of_add_eq_zero_right h1
  by_cases hTw1 : T w₁ = 0
  · have hvj1_ne : v j₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [hj₁]; exact one_ne_zero)
    have hsingle : T (lp.single (E := fun _ : Λ ↦ 𝕜) ∞ j₁ 1) = 0 := by
      have h1 : v j₁ • T (lp.single (E := fun _ : Λ ↦ 𝕜) ∞ j₁ 1) = 0 := by
        simpa [w₁, map_smul] using hTw1
      exact (smul_eq_zero.mp h1).resolve_left hvj1_ne
    exact rank_range_le_one_of_apply_single_eq_zero_top hT hsingle
  · let _ : TopologicalSpace Λ := ⊥
    let _ : DiscreteTopology Λ := ⟨rfl⟩
    let Φ := topLinearIsometryEquivContinuousMapStoneCech 𝕜 Λ
    have hw₁_ne : ∀ l : Λ, l ≠ j₁ → w₁ l = 0 := fun l hl ↦ by
      change v j₁ * (lp.single (E := fun _ : Λ ↦ 𝕜) ∞ j₁ 1) l = 0
      simp [Pi.single_eq_of_ne hl]
    have hdep_unit : ∀ u : lp (fun _ : Λ ↦ 𝕜) ∞, ‖u‖ = 1 → u j₁ = 0 → u j₂ = 0 →
        ∃ c : 𝕜, T u = c • T w₁ := by
      intro u hu_norm huj1 huj2
      by_cases hTu0 : T u = 0
      · exact ⟨0, by simp [hTu0]⟩
      · have hΦu_norm : ‖Φ u‖ = 1 := by rw [Φ.norm_map, hu_norm]
        have : Nonempty Λ := ⟨j₁⟩
        have : Nonempty (StoneCech Λ) := ⟨stoneCechUnit j₁⟩
        obtain ⟨k₀, -, hk₀_max⟩ :=
          (isCompact_univ : IsCompact (Set.univ : Set (StoneCech Λ))).exists_isMaxOn
            Set.univ_nonempty (continuous_norm.comp (Φ u).continuous).continuousOn
        have hk₀ : ‖(Φ u) k₀‖ = 1 := by
          rw [← hΦu_norm]
          exact le_antisymm ((Φ u).norm_coe_le_norm k₀)
            ((ContinuousMap.norm_le (Φ u) (norm_nonneg _)).mpr fun y ↦ hk₀_max (Set.mem_univ y))
        have hk₀j₁ : k₀ ≠ stoneCechUnit j₁ := by
          intro heq
          rw [heq, topLinearIsometryEquivContinuousMapStoneCech_apply_unit, huj1, norm_zero] at hk₀
          norm_num at hk₀
        have hΦw₁_k₀ : (Φ w₁) k₀ = 0 := by
          by_contra hne0
          let U : Set (StoneCech Λ) := {k | (Φ w₁) k ≠ 0} ∩ {stoneCechUnit j₁}ᶜ
          have hU_open : IsOpen U :=
            (isOpen_ne.preimage (Φ w₁).continuous).inter isOpen_compl_singleton
          obtain ⟨l, hlU⟩ := denseRange_stoneCechUnit.exists_mem_open hU_open ⟨k₀, hne0, hk₀j₁⟩
          have hlj₁ : l ≠ j₁ := fun h ↦ hlU.2 (by simp [h])
          have hzero_pt : (Φ w₁) (stoneCechUnit l) = 0 := by
            rw [topLinearIsometryEquivContinuousMapStoneCech_apply_unit, hw₁_ne l hlj₁]
          exact hlU.1 hzero_pt
        let W : Submodule 𝕜 (lp (fun _ : Λ ↦ 𝕜) ∞) := Submodule.span 𝕜 ({w₁, u} : Set _)
        have hW_par : ∀ p ∈ Submodule.map T W, ∀ q ∈ Submodule.map T W,
            NormedSpace.IsNormParallel 𝕜 p q := by
          rintro _ ⟨x, hxW, rfl⟩ _ ⟨y, hyW, rfl⟩
          change x ∈ Submodule.span 𝕜 ({w₁, u} : Set _) at hxW
          change y ∈ Submodule.span 𝕜 ({w₁, u} : Set _) at hyW
          rw [Submodule.mem_span_pair] at hxW hyW
          obtain ⟨α, β, rfl⟩ := hxW
          obtain ⟨γ, δ, rfl⟩ := hyW
          have hcombo_norm : ∀ a b : 𝕜, ‖a • w₁ + b • u‖ = max ‖a‖ ‖b‖ := by
            intro a b
            by_cases hba : ‖b‖ ≤ ‖a‖
            · rw [max_eq_left hba]
              refine norm_top_eq_of_le_of_apply_eq (norm_nonneg a) (fun l ↦ ?_) (l₀ := j₁) ?_
              · by_cases hl1 : l = j₁
                · subst hl1
                  change ‖a * w₁ l + b * u l‖ ≤ ‖a‖
                  have hw1l : w₁ l = v l := by
                    change v l * (lp.single (E := fun _ : Λ ↦ 𝕜) ∞ l 1) l = v l
                    simp
                  rw [huj1, mul_zero, add_zero, hw1l, norm_mul, hj₁, mul_one]
                · change ‖a * w₁ l + b * u l‖ ≤ ‖a‖
                  rw [hw₁_ne l hl1, mul_zero, zero_add, norm_mul]
                  exact le_trans (mul_le_of_le_one_right (norm_nonneg b)
                    (hu_norm ▸ lp.norm_apply_le_norm ENNReal.top_ne_zero u l)) hba
              · change ‖a * w₁ j₁ + b * u j₁‖ = ‖a‖
                have hw1j : w₁ j₁ = v j₁ := by
                  change v j₁ * (lp.single (E := fun _ : Λ ↦ 𝕜) ∞ j₁ 1) j₁ = v j₁
                  simp
                rw [huj1, mul_zero, add_zero, hw1j, norm_mul, hj₁, mul_one]
            · push Not at hba
              rw [max_eq_right hba.le]
              refine le_antisymm (lp.norm_le_of_forall_le (norm_nonneg b) fun l ↦ ?_) ?_
              · by_cases hl1 : l = j₁
                · subst hl1
                  change ‖a * w₁ l + b * u l‖ ≤ ‖b‖
                  have hw1l : w₁ l = v l := by
                    change v l * (lp.single (E := fun _ : Λ ↦ 𝕜) ∞ l 1) l = v l
                    simp
                  rw [huj1, mul_zero, add_zero, hw1l, norm_mul, hj₁, mul_one]
                  exact hba.le
                · change ‖a * w₁ l + b * u l‖ ≤ ‖b‖
                  rw [hw₁_ne l hl1, mul_zero, zero_add, norm_mul]
                  exact mul_le_of_le_one_right (norm_nonneg b)
                    (hu_norm ▸ lp.norm_apply_le_norm ENNReal.top_ne_zero u l)
              · have hbk₀ : ‖b‖ = ‖(Φ (a • w₁ + b • u)) k₀‖ := by
                  rw [Φ.map_add, Φ.map_smul a w₁, Φ.map_smul b u, ContinuousMap.add_apply,
                    ContinuousMap.smul_apply, ContinuousMap.smul_apply, smul_eq_mul,
                    smul_eq_mul, hΦw₁_k₀, mul_zero, zero_add, norm_mul, hk₀, mul_one]
                calc
                  ‖b‖ = ‖(Φ (a • w₁ + b • u)) k₀‖ := hbk₀
                  _ ≤ ‖Φ (a • w₁ + b • u)‖ := (Φ (a • w₁ + b • u)).norm_coe_le_norm k₀
                  _ = ‖a • w₁ + b • u‖ := Φ.norm_map _
          have hcombo_j1 : ∀ a b : 𝕜, ‖b‖ ≤ ‖a‖ →
              ‖(Φ (a • w₁ + b • u)) (stoneCechUnit j₁)‖ = ‖Φ (a • w₁ + b • u)‖ := by
            intro a b hba
            rw [Φ.norm_map, hcombo_norm, max_eq_left hba,
              topLinearIsometryEquivContinuousMapStoneCech_apply_unit]
            change ‖a * w₁ j₁ + b * u j₁‖ = ‖a‖
            have hw1j : w₁ j₁ = v j₁ := by
              change v j₁ * (lp.single (E := fun _ : Λ ↦ 𝕜) ∞ j₁ 1) j₁ = v j₁
              simp
            rw [huj1, mul_zero, add_zero, hw1j, norm_mul, hj₁, mul_one]
          have hcombo_k₀ : ∀ a b : 𝕜, ‖a‖ ≤ ‖b‖ →
              ‖(Φ (a • w₁ + b • u)) k₀‖ = ‖Φ (a • w₁ + b • u)‖ := by
            intro a b hab
            rw [Φ.norm_map, hcombo_norm, max_eq_right hab, Φ.map_add, Φ.map_smul a w₁,
              Φ.map_smul b u, ContinuousMap.add_apply, ContinuousMap.smul_apply,
              ContinuousMap.smul_apply, smul_eq_mul, smul_eq_mul, hΦw₁_k₀, mul_zero, zero_add,
              norm_mul, hk₀, mul_one]
          have hpar_Φ : ∀ {p q : lp (fun _ : Λ ↦ 𝕜) ∞} {k : StoneCech Λ},
              ‖(Φ p) k‖ = ‖Φ p‖ → ‖(Φ q) k‖ = ‖Φ q‖ →
              NormedSpace.IsNormParallel 𝕜 (T p) (T q) := by
            intro p q k hp hq
            exact hT p q
              ((NormedSpace.isNormParallel_iff_of_linearIsometry Φ.toLinearIsometry p q).mp
                (isNormParallel_cMap_of_peak hp hq))
          have par_of_lt_gt : ∀ a b c d : 𝕜, ‖b‖ < ‖a‖ → ‖c‖ < ‖d‖ →
              NormedSpace.IsNormParallel 𝕜 (T (a • w₁ + b • u)) (T (c • w₁ + d • u)) := by
            intro a b c d hba hcd
            have ha_ne : a ≠ 0 :=
              norm_ne_zero_iff.mp (ne_of_gt (lt_of_le_of_lt (norm_nonneg b) hba))
            have hd_ne : d ≠ 0 :=
              norm_ne_zero_iff.mp (ne_of_gt (lt_of_le_of_lt (norm_nonneg c) hcd))
            let b' : 𝕜 := a⁻¹ * b
            let c' : 𝕜 := d⁻¹ * c
            have hb'_lt : ‖b'‖ < 1 := by
              dsimp [b']
              rw [norm_mul, norm_inv, inv_mul_lt_iff₀ (norm_pos_iff.mpr ha_ne), mul_one]
              exact hba
            have hc'_lt : ‖c'‖ < 1 := by
              dsimp [c']
              rw [norm_mul, norm_inv, inv_mul_lt_iff₀ (norm_pos_iff.mpr hd_ne), mul_one]
              exact hcd
            have hx_smul : a⁻¹ • (a • w₁ + b • u) = w₁ + b' • u := by
              dsimp [b']; rw [smul_add, smul_smul, inv_mul_cancel₀ ha_ne, one_smul, smul_smul]
            have hy_smul : d⁻¹ • (c • w₁ + d • u) = c' • w₁ + u := by
              dsimp [c']; rw [smul_add, smul_smul, inv_smul_smul₀ hd_ne]
            suffices hmain : NormedSpace.IsNormParallel 𝕜 (T (w₁ + b' • u)) (T (c' • w₁ + u)) by
              have h1 : T (w₁ + b' • u) = a⁻¹ • T (a • w₁ + b • u) := by rw [← map_smul, hx_smul]
              have h2 : T (c' • w₁ + u) = d⁻¹ • T (c • w₁ + d • u) := by rw [← map_smul, hy_smul]
              rw [h1, h2] at hmain
              have h3 := (hmain.smul_left a).smul_right d
              rwa [smul_inv_smul₀ ha_ne, smul_inv_smul₀ hd_ne] at h3
            have hx'_unit : ‖Φ (w₁ + b' • u) (stoneCechUnit j₁)‖ = ‖Φ (w₁ + b' • u)‖ := by
              simpa using hcombo_j1 1 b' (by simpa using hb'_lt.le)
            have hw1j : w₁ j₁ = v j₁ := by
              change v j₁ * (lp.single (E := fun _ : Λ ↦ 𝕜) ∞ j₁ 1) j₁ = v j₁
              simp
            by_cases hc'_ne : c' = 0
            · rw [hc'_ne, zero_smul, zero_add]
              let z : lp (fun _ : Λ ↦ 𝕜) ∞ := u - v
              have hz_j1 : ‖z j₁‖ = 1 := by
                change ‖u j₁ - v j₁‖ = 1
                rw [huj1, zero_sub, norm_neg, hj₁]
              have hz_norm : ‖z‖ = 1 := by
                refine norm_top_eq_of_le_of_apply_eq zero_le_one (fun l ↦ ?_) (l₀ := j₁) hz_j1
                by_cases hl1 : l = j₁
                · subst hl1; exact hz_j1.le
                · by_cases hl2 : l = j₂
                  · rw [hl2]
                    change ‖u j₂ - v j₂‖ ≤ 1
                    rw [huj2, zero_sub, norm_neg, hj₂]
                  · have h3 : z l = u l := by change u l - v l = u l; simp [hzero l hl1 hl2]
                    rw [h3]
                    exact hu_norm ▸ lp.norm_apply_le_norm ENNReal.top_ne_zero u l
              have hz_unit : ‖Φ z (stoneCechUnit j₁)‖ = ‖Φ z‖ := by
                rw [topLinearIsometryEquivContinuousMapStoneCech_apply_unit, Φ.norm_map,
                  hz_j1, hz_norm]
              have hTz : T z = T u := by simp [z, map_sub, hv_ker]
              simpa only [hTz] using hpar_Φ hx'_unit hz_unit
            · have hg_pos : 0 < ‖c'‖ := norm_pos_iff.mpr hc'_ne
              let s : ℝ := 1 / ‖c'‖ - 1
              have hs_pos : 0 < s := sub_pos.mpr ((one_lt_div hg_pos).mpr hc'_lt)
              let z : lp (fun _ : Λ ↦ 𝕜) ∞ := (((s : ℝ) : 𝕜) * c') • v + (c' • w₁ + u)
              have hz_j1 : ‖z j₁‖ = 1 := by
                have h1 : z j₁ = ((((s : ℝ) : 𝕜) + 1) * c') * v j₁ := by
                  change (((s : ℝ) : 𝕜) * c') * v j₁ + (c' * w₁ j₁ + u j₁) = _
                  rw [hw1j, huj1, add_zero]
                  ring
                rw [h1, norm_mul, norm_mul, hj₁, mul_one, ← RCLike.ofReal_one, ← RCLike.ofReal_add,
                  RCLike.norm_ofReal, abs_of_pos (by linarith)]
                dsimp [s]
                have hmul : (1 / ‖c'‖) * ‖c'‖ = 1 := one_div_mul_cancel hg_pos.ne'
                linarith
              have hz_norm : ‖z‖ = 1 := by
                refine norm_top_eq_of_le_of_apply_eq zero_le_one (fun l ↦ ?_) (l₀ := j₁) hz_j1
                by_cases hl1 : l = j₁
                · subst hl1; exact hz_j1.le
                · by_cases hl2 : l = j₂
                  · rw [hl2]
                    have h2 : z j₂ = (((s : ℝ) : 𝕜) * c') * v j₂ := by
                      change (((s : ℝ) : 𝕜) * c') * v j₂ + (c' * w₁ j₂ + u j₂) = _
                      rw [hw₁_ne j₂ hj₁₂.symm, huj2, mul_zero, add_zero, add_zero]
                    rw [h2, norm_mul, norm_mul, RCLike.norm_ofReal, abs_of_pos hs_pos, hj₂, mul_one]
                    dsimp [s]
                    have hmul : (1 / ‖c'‖) * ‖c'‖ = 1 := one_div_mul_cancel hg_pos.ne'
                    linarith
                  · have h3 : z l = u l := by
                      change (((s : ℝ) : 𝕜) * c') * v l + (c' * w₁ l + u l) = u l
                      rw [hzero l hl1 hl2, hw₁_ne l hl1, mul_zero, mul_zero, zero_add, zero_add]
                    rw [h3]
                    exact hu_norm ▸ lp.norm_apply_le_norm ENNReal.top_ne_zero u l
              have hz_unit : ‖Φ z (stoneCechUnit j₁)‖ = ‖Φ z‖ := by
                rw [topLinearIsometryEquivContinuousMapStoneCech_apply_unit, Φ.norm_map,
                  hz_j1, hz_norm]
              have hTz : T z = T (c' • w₁ + u) := by simp [z, map_add, map_smul, hv_ker]
              simpa only [hTz] using hpar_Φ hx'_unit hz_unit
          by_cases hba : ‖β‖ ≤ ‖α‖
          · by_cases hdc : ‖δ‖ ≤ ‖γ‖
            · exact hpar_Φ (hcombo_j1 α β hba) (hcombo_j1 γ δ hdc)
            · push Not at hdc
              by_cases hab_lt : ‖β‖ < ‖α‖
              · exact par_of_lt_gt α β γ δ hab_lt hdc
              · have heq : ‖β‖ = ‖α‖ := le_antisymm hba (not_lt.mp hab_lt)
                exact hpar_Φ (hcombo_k₀ α β heq.symm.le) (hcombo_k₀ γ δ hdc.le)
          · push Not at hba
            by_cases hcd : ‖γ‖ ≤ ‖δ‖
            · exact hpar_Φ (hcombo_k₀ α β hba.le) (hcombo_k₀ γ δ hcd)
            · push Not at hcd
              exact (par_of_lt_gt γ δ α β hcd hba).symm
        have hW_rank : Module.rank 𝕜 (Submodule.map T W) ≤ 1 :=
          lp.rank_le_one_of_pairwise_isNormParallel_top hW_par
        obtain ⟨a, b, hab_ne, hab_sum⟩ := exists_nontrivial_combo_of_rank_map_le_one hW_rank
        by_cases hb0 : b = 0
        · exfalso
          have ha0 : a ≠ 0 := by rcases hab_ne with h | h <;> [exact h; exact absurd hb0 h]
          rw [hb0, zero_smul, add_zero, smul_eq_zero] at hab_sum
          exact hTw1 (hab_sum.resolve_left ha0)
        · refine ⟨-b⁻¹ * a, ?_⟩
          have h1 := congrArg (fun z : lp (fun _ : Λ ↦ 𝕜) ∞ ↦ b⁻¹ • z) hab_sum
          rw [smul_zero, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hb0, one_smul] at h1
          rw [neg_mul, neg_smul, eq_neg_iff_add_eq_zero, add_comm]
          exact h1
    refine rank_range_le_one_of_le_span_singleton_top T (T w₁) ?_
    rintro _ ⟨x, rfl⟩
    have hvj1_ne : v j₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [hj₁]; exact one_ne_zero)
    have hvj2_ne : v j₂ ≠ 0 := norm_ne_zero_iff.mp (by rw [hj₂]; exact one_ne_zero)
    let u' : lp (fun _ : Λ ↦ 𝕜) ∞ := x - (x j₁ * (v j₁)⁻¹) • w₁ - (x j₂ * (v j₂)⁻¹) • w₂
    have hx_decomp : x = (x j₁ * (v j₁)⁻¹) • w₁ + (x j₂ * (v j₂)⁻¹) • w₂ + u' := by
      dsimp [u']; abel
    have hu'1 : u' j₁ = 0 := by
      change x j₁ - (x j₁ * (v j₁)⁻¹) * (v j₁ * (lp.single (E := fun _ : Λ ↦ 𝕜) ∞ j₁ 1) j₁) -
        (x j₂ * (v j₂)⁻¹) * (v j₂ * (lp.single (E := fun _ : Λ ↦ 𝕜) ∞ j₂ 1) j₁) = 0
      simp [Pi.single_eq_of_ne hj₁₂, mul_assoc, inv_mul_cancel₀ hvj1_ne]
    have hu'2 : u' j₂ = 0 := by
      change x j₂ - (x j₁ * (v j₁)⁻¹) * (v j₁ * (lp.single (E := fun _ : Λ ↦ 𝕜) ∞ j₁ 1) j₂) -
        (x j₂ * (v j₂)⁻¹) * (v j₂ * (lp.single (E := fun _ : Λ ↦ 𝕜) ∞ j₂ 1) j₂) = 0
      simp [Pi.single_eq_of_ne hj₁₂.symm, mul_assoc, inv_mul_cancel₀ hvj2_ne]
    have hTu'_mem : T u' ∈ Submodule.span 𝕜 ({T w₁} : Set _) := by
      by_cases hu'0 : u' = 0
      · simp [hu'0]
      · have hu'_pos : 0 < ‖u'‖ := norm_pos_iff.mpr hu'0
        let u₁ : lp (fun _ : Λ ↦ 𝕜) ∞ := (((‖u'‖ : ℝ) : 𝕜)⁻¹) • u'
        have hu₁_norm : ‖u₁‖ = 1 := by
          rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hu'_pos,
            inv_mul_cancel₀ hu'_pos.ne']
        obtain ⟨c, hc⟩ := hdep_unit u₁ hu₁_norm (by simp [u₁, hu'1]) (by simp [u₁, hu'2])
        have hu'_eq : u' = ((‖u'‖ : ℝ) : 𝕜) • u₁ := by
          dsimp [u₁]
          rw [smul_smul, mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr hu'_pos.ne'), one_smul]
        have hT_smul : T (((‖u'‖ : ℝ) : 𝕜) • u₁) = ((‖u'‖ : ℝ) : 𝕜) • T u₁ :=
          T.map_smul ((‖u'‖ : ℝ) : 𝕜) u₁
        rw [hu'_eq, hT_smul, hc, smul_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    rw [hx_decomp]
    simp only [map_add, map_smul]
    rw [hTw₂]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.subset_span (by simp)))))
      hTu'_mem

private lemma rank_range_le_one_of_ker_two_coord {𝕜 Λ : Type*} [RCLike 𝕜]
    {T : lp (fun _ : Λ ↦ 𝕜) ∞ →ₗ[𝕜] lp (fun _ : Λ ↦ 𝕜) ∞}
    (hT : NormedSpace.PreservesNormParallel T)
    {w₁ w₂ : lp (fun _ : Λ ↦ 𝕜) ∞} {j₁ j₂ : Λ} (hj₁₂ : j₁ ≠ j₂)
    (hw₁_norm : ‖w₁ j₁‖ = 1) (hw₂_norm : ‖w₂ j₂‖ = 1)
    (hw₁_supp : ∀ l : Λ, l ≠ j₁ → w₁ l = 0) (hw₂_supp : ∀ l : Λ, l ≠ j₂ → w₂ l = 0)
    (hdep : ∃ a b : 𝕜, (a ≠ 0 ∨ b ≠ 0) ∧ a • T w₁ + b • T w₂ = 0) :
    Module.rank 𝕜 (LinearMap.range T) ≤ 1 := by
  obtain ⟨a, b, hab_ne, hab_sum⟩ := hdep
  let vtilde : lp (fun _ : Λ ↦ 𝕜) ∞ := a • w₁ + b • w₂
  have hTvtilde : T vtilde = 0 := by simpa [vtilde, map_add, map_smul] using hab_sum
  have hvtilde_j1 : ‖vtilde j₁‖ = ‖a‖ := by
    change ‖a * w₁ j₁ + b * w₂ j₁‖ = ‖a‖
    rw [hw₂_supp j₁ hj₁₂, mul_zero, add_zero, norm_mul, hw₁_norm, mul_one]
  have hvtilde_j2 : ‖vtilde j₂‖ = ‖b‖ := by
    change ‖a * w₁ j₂ + b * w₂ j₂‖ = ‖b‖
    rw [hw₁_supp j₂ hj₁₂.symm, mul_zero, zero_add, norm_mul, hw₂_norm, mul_one]
  have hvtilde_other : ∀ l : Λ, l ≠ j₁ → l ≠ j₂ → vtilde l = 0 := by
    intro l hl1 hl2
    change a * w₁ l + b * w₂ l = 0
    rw [hw₁_supp l hl1, hw₂_supp l hl2, mul_zero, mul_zero, add_zero]
  by_cases hnorm_eq : ‖a‖ = ‖b‖
  · have ha_ne : a ≠ 0 := by
      rcases hab_ne with h | h
      · exact h
      · exact norm_ne_zero_iff.mp (hnorm_eq ▸ norm_ne_zero_iff.mpr h)
    have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha_ne
    let v' : lp (fun _ : Λ ↦ 𝕜) ∞ := (((‖a‖ : ℝ) : 𝕜)⁻¹) • vtilde
    have hTv' : T v' = 0 := by simp [v', map_smul, hTvtilde]
    have hv'1 : ‖v' j₁‖ = 1 := by
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, RCLike.norm_ofReal,
        abs_of_pos ha_pos, hvtilde_j1, inv_mul_cancel₀ ha_pos.ne']
    have hv'2 : ‖v' j₂‖ = 1 := by
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, RCLike.norm_ofReal,
        abs_of_pos ha_pos, hvtilde_j2, ← hnorm_eq, inv_mul_cancel₀ ha_pos.ne']
    exact rank_range_le_one_of_ker_two_unit_top hT hTv' hj₁₂ hv'1 hv'2
      (fun l hl1 hl2 ↦ by simp [v', hvtilde_other l hl1 hl2])
  · rcases lt_or_gt_of_ne hnorm_eq with hlt | hgt
    · have hb_pos : 0 < ‖b‖ := lt_of_le_of_lt (norm_nonneg a) hlt
      let v' : lp (fun _ : Λ ↦ 𝕜) ∞ := (((‖b‖ : ℝ) : 𝕜)⁻¹) • vtilde
      have hTv' : T v' = 0 := by simp [v', map_smul, hTvtilde]
      have hv'2 : ‖v' j₂‖ = 1 := by
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, RCLike.norm_ofReal,
          abs_of_pos hb_pos, hvtilde_j2, inv_mul_cancel₀ hb_pos.ne']
      refine rank_range_le_one_of_ker_unique_max_top hT hTv' hv'2 (M := ‖a‖ / ‖b‖)
        ((div_lt_one hb_pos).mpr hlt) (fun l hl2 ↦ ?_)
      by_cases hl1 : l = j₁
      · subst hl1
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, RCLike.norm_ofReal,
          abs_of_pos hb_pos, hvtilde_j1, inv_mul_eq_div]
      · rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hvtilde_other l hl1 hl2, mul_zero,
          norm_zero]
        exact div_nonneg (norm_nonneg a) hb_pos.le
    · have ha_pos : 0 < ‖a‖ := lt_of_le_of_lt (norm_nonneg b) hgt
      let v' : lp (fun _ : Λ ↦ 𝕜) ∞ := (((‖a‖ : ℝ) : 𝕜)⁻¹) • vtilde
      have hTv' : T v' = 0 := by simp [v', map_smul, hTvtilde]
      have hv'1 : ‖v' j₁‖ = 1 := by
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, RCLike.norm_ofReal,
          abs_of_pos ha_pos, hvtilde_j1, inv_mul_cancel₀ ha_pos.ne']
      refine rank_range_le_one_of_ker_unique_max_top hT hTv' hv'1 (M := ‖b‖ / ‖a‖)
        ((div_lt_one ha_pos).mpr hgt) (fun l hl1 ↦ ?_)
      by_cases hl2 : l = j₂
      · subst hl2
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, RCLike.norm_ofReal,
          abs_of_pos ha_pos, hvtilde_j2, inv_mul_eq_div]
      · rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hvtilde_other l hl1 hl2, mul_zero,
          norm_zero]
        exact div_nonneg (norm_nonneg b) ha_pos.le

/-- **Lemma 3.3(b)(ii)** for `ℓ_∞(Λ)`: every linear map
`T : lp (fun _ : Λ ↦ 𝕜) ∞ →ₗ[𝕜] lp (fun _ : Λ ↦ 𝕜) ∞` on an infinite index set `Λ` that preserves
norm-parallel pairs and has range of dimension greater than `1` is injective. -/
theorem injective_of_preservesNormParallel_of_one_lt_rank_top {𝕜 Λ : Type*} [RCLike 𝕜]
    [Infinite Λ] {T : lp (fun _ : Λ ↦ 𝕜) ∞ →ₗ[𝕜] lp (fun _ : Λ ↦ 𝕜) ∞}
    (hT : NormedSpace.PreservesNormParallel T)
    (hrank : (1 : Cardinal) < Module.rank 𝕜 (LinearMap.range T)) :
    Function.Injective T := by
  classical
  rw [injective_iff_map_eq_zero]
  intro v hv
  by_contra hv_ne
  have hle_one : Module.rank 𝕜 (LinearMap.range T) ≤ 1 := by
    by_cases hsingle : ∃ l₀ : Λ, T (lp.single (E := fun _ : Λ ↦ 𝕜) ∞ l₀ 1) = 0
    · obtain ⟨l₀, hl₀⟩ := hsingle
      exact rank_range_le_one_of_apply_single_eq_zero_top hT hl₀
    · push Not at hsingle
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      let v₁ : lp (fun _ : Λ ↦ 𝕜) ∞ := (((‖v‖ : ℝ) : 𝕜)⁻¹) • v
      have hv₁_norm : ‖v₁‖ = 1 := by
        rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hv_pos, inv_mul_cancel₀ hv_pos.ne']
      have hv₁_ker : T v₁ = 0 := by simp [v₁, map_smul, hv]
      by_cases htwo_lt : ∃ l₁ l₂ : Λ, l₁ ≠ l₂ ∧ ‖v₁ l₁‖ < 1 ∧ ‖v₁ l₂‖ < 1
      · obtain ⟨l₁, l₂, hl₁₂, hl₁_lt, hl₂_lt⟩ := htwo_lt
        let M : ℝ := max ‖v₁ l₁‖ ‖v₁ l₂‖
        have hM_lt : M < 1 := max_lt hl₁_lt hl₂_lt
        let M' : ℝ := max M 0
        have hM'_lt : M' < 1 := max_lt hM_lt zero_lt_one
        have hM'_nonneg : 0 ≤ M' := le_max_right M 0
        have hnear_v₁ : ∀ r : ℝ, r < 1 → ∃ l : Λ, l ≠ l₁ ∧ l ≠ l₂ ∧ r < ‖v₁ l‖ := by
          intro r hr
          let r' : ℝ := max r M
          have hr'_lt : r' < 1 := max_lt hr hM_lt
          obtain ⟨_, ⟨l, rfl⟩, hl_gt, _⟩ := (lp.isLUB_norm v₁).exists_between (hv₁_norm ▸ hr'_lt)
          refine ⟨l, ?_, ?_, (le_max_left r M).trans_lt hl_gt⟩
          · intro h
            subst h
            have hle : ‖v₁ l‖ ≤ M := le_max_left _ _
            have := (le_max_right r M).trans_lt hl_gt
            linarith
          · intro h
            subst h
            have hle : ‖v₁ l‖ ≤ M := le_max_right _ _
            have := (le_max_right r M).trans_lt hl_gt
            linarith
        let e₁ : lp (fun _ : Λ ↦ 𝕜) ∞ := lp.single (E := fun _ : Λ ↦ 𝕜) ∞ l₁ 1
        let e₂ : lp (fun _ : Λ ↦ 𝕜) ∞ := lp.single (E := fun _ : Λ ↦ 𝕜) ∞ l₂ 1
        let W : Submodule 𝕜 (lp (fun _ : Λ ↦ 𝕜) ∞) := Submodule.span 𝕜 ({e₁, e₂} : Set _)
        have hW_par : ∀ p ∈ Submodule.map T W, ∀ q ∈ Submodule.map T W,
            NormedSpace.IsNormParallel 𝕜 p q := by
          rintro _ ⟨z₁, hz₁W, rfl⟩ _ ⟨z₂, hz₂W, rfl⟩
          change z₁ ∈ Submodule.span 𝕜 ({e₁, e₂} : Set _) at hz₁W
          change z₂ ∈ Submodule.span 𝕜 ({e₁, e₂} : Set _) at hz₂W
          have hsupp : ∀ z ∈ W, ∀ l : Λ, l ≠ l₁ → l ≠ l₂ → z l = 0 := by
            intro z hzW l h1 h2
            rw [Submodule.mem_span_pair] at hzW
            obtain ⟨a, b, rfl⟩ := hzW
            change a * (lp.single (E := fun _ : Λ ↦ 𝕜) ∞ l₁ 1) l +
              b * (lp.single (E := fun _ : Λ ↦ 𝕜) ∞ l₂ 1) l = 0
            simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
          have h1M : 0 < 1 - M' := sub_pos.mpr hM'_lt
          let ξ : ℝ := (‖z₁‖ + ‖z₂‖ + 1) / (1 - M') + 1
          have hξ_pos : 0 < ξ := by dsimp [ξ]; positivity
          have hξ_bound : ∀ z : lp (fun _ : Λ ↦ 𝕜) ∞, ‖z‖ ≤ ‖z₁‖ + ‖z₂‖ →
              ∀ l : Λ, ξ * M' + ‖z‖ ≤ ξ := by
            intro z hz_le l
            have hmul : ((‖z₁‖ + ‖z₂‖ + 1) / (1 - M')) * (1 - M') = ‖z₁‖ + ‖z₂‖ + 1 :=
              div_mul_cancel₀ _ h1M.ne'
            have h1 : ξ * M' ≤ ξ * M' := le_rfl
            dsimp [ξ] at hz_le ⊢
            nlinarith
          have hnorm_ξ : ∀ z ∈ W, ‖z‖ ≤ ‖z₁‖ + ‖z₂‖ → ‖((ξ : ℝ) : 𝕜) • v₁ + z‖ = ξ := by
            intro z hzW hz_le
            refine norm_top_eq_of_le_of_forall_lt hξ_pos.le (fun l ↦ ?_) (fun r hr ↦ ?_)
            · by_cases h1 : l = l₁
              · subst h1
                calc ‖(((ξ : ℝ) : 𝕜) • v₁ + z) l‖
                      ≤ ‖(((ξ : ℝ) : 𝕜) • v₁) l‖ + ‖z l‖ := norm_add_le _ _
                    _ ≤ ξ * M' + ‖z‖ := by
                        change ‖((ξ : ℝ) : 𝕜) * v₁ l‖ + ‖z l‖ ≤ _
                        rw [norm_mul, RCLike.norm_ofReal, abs_of_pos hξ_pos]
                        exact add_le_add
                          (mul_le_mul_of_nonneg_left
                            (le_trans (le_max_left _ _) (le_max_left M 0)) hξ_pos.le)
                          (lp.norm_apply_le_norm ENNReal.top_ne_zero z l)
                    _ ≤ ξ := hξ_bound z hz_le l
              · by_cases h2 : l = l₂
                · subst h2
                  calc ‖(((ξ : ℝ) : 𝕜) • v₁ + z) l‖
                        ≤ ‖(((ξ : ℝ) : 𝕜) • v₁) l‖ + ‖z l‖ := norm_add_le _ _
                      _ ≤ ξ * M' + ‖z‖ := by
                          change ‖((ξ : ℝ) : 𝕜) * v₁ l‖ + ‖z l‖ ≤ _
                          rw [norm_mul, RCLike.norm_ofReal, abs_of_pos hξ_pos]
                          exact add_le_add
                            (mul_le_mul_of_nonneg_left
                              (le_trans (le_max_right _ _) (le_max_left M 0)) hξ_pos.le)
                            (lp.norm_apply_le_norm ENNReal.top_ne_zero z l)
                      _ ≤ ξ := hξ_bound z hz_le l
                · have hz0 : z l = 0 := hsupp z hzW l h1 h2
                  change ‖((ξ : ℝ) : 𝕜) * v₁ l + z l‖ ≤ ξ
                  rw [hz0, add_zero, norm_mul, RCLike.norm_ofReal, abs_of_pos hξ_pos]
                  exact mul_le_of_le_one_right hξ_pos.le
                    (hv₁_norm ▸ lp.norm_apply_le_norm ENNReal.top_ne_zero v₁ l)
            · have hr_div : r / ξ < 1 := (div_lt_one hξ_pos).mpr hr
              obtain ⟨l, h1, h2, hl_gt⟩ := hnear_v₁ (r / ξ) hr_div
              refine ⟨l, ?_⟩
              have hz0 : z l = 0 := hsupp z hzW l h1 h2
              change r < ‖((ξ : ℝ) : 𝕜) * v₁ l + z l‖
              rw [hz0, add_zero, norm_mul, RCLike.norm_ofReal, abs_of_pos hξ_pos]
              have := mul_lt_mul_of_pos_left hl_gt hξ_pos
              rwa [mul_div_cancel₀ _ hξ_pos.ne'] at this
          have hx_norm := hnorm_ξ z₁ hz₁W (le_add_of_nonneg_right (norm_nonneg z₂))
          have hy_norm := hnorm_ξ z₂ hz₂W (le_add_of_nonneg_left (norm_nonneg z₁))
          have hsum_ge : 2 * ξ ≤ ‖(((ξ : ℝ) : 𝕜) • v₁ + z₁) + (((ξ : ℝ) : 𝕜) • v₁ + z₂)‖ := by
            refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
            have hr_div : r / (2 * ξ) < 1 := (div_lt_one (by positivity)).mpr hr
            obtain ⟨l, h1, h2, hl_gt⟩ := hnear_v₁ (r / (2 * ξ)) hr_div
            have hz1_0 : z₁ l = 0 := hsupp z₁ hz₁W l h1 h2
            have hz2_0 : z₂ l = 0 := hsupp z₂ hz₂W l h1 h2
            have h2ξ : 0 < 2 * ξ := by positivity
            have hpt : r < ‖((((ξ : ℝ) : 𝕜) • v₁ + z₁) + (((ξ : ℝ) : 𝕜) • v₁ + z₂)) l‖ := by
              simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
                hz1_0, hz2_0, add_zero]
              rw [← two_mul, ← mul_assoc, ← RCLike.ofReal_ofNat, ← RCLike.ofReal_mul, norm_mul,
                RCLike.norm_ofReal, abs_of_pos h2ξ]
              have := mul_lt_mul_of_pos_left hl_gt h2ξ
              rwa [mul_div_cancel₀ _ h2ξ.ne'] at this
            exact hpt.le.trans (lp.norm_apply_le_norm ENNReal.top_ne_zero _ l)
          have hsum_le := norm_add_le (((ξ : ℝ) : 𝕜) • v₁ + z₁) (((ξ : ℝ) : 𝕜) • v₁ + z₂)
          have htea : NormedSpace.IsTEAPair
              (((ξ : ℝ) : 𝕜) • v₁ + z₁) (((ξ : ℝ) : 𝕜) • v₁ + z₂) := by
            rw [NormedSpace.isTEAPair_iff]; linarith
          have hTz1 : T (((ξ : ℝ) : 𝕜) • v₁ + z₁) = T z₁ := by simp [map_add, hv₁_ker]
          have hTz2 : T (((ξ : ℝ) : 𝕜) • v₁ + z₂) = T z₂ := by simp [map_add, hv₁_ker]
          simpa only [hTz1, hTz2] using hT _ _ htea.isNormParallel
        have hW_rank : Module.rank 𝕜 (Submodule.map T W) ≤ 1 :=
          lp.rank_le_one_of_pairwise_isNormParallel_top hW_par
        exact rank_range_le_one_of_ker_two_coord hT hl₁₂
          (by change ‖(lp.single (E := fun _ : Λ ↦ 𝕜) ∞ l₁ 1) l₁‖ = 1; simp)
          (by change ‖(lp.single (E := fun _ : Λ ↦ 𝕜) ∞ l₂ 1) l₂‖ = 1; simp)
          (fun l h ↦ by
            change (lp.single (E := fun _ : Λ ↦ 𝕜) ∞ l₁ 1) l = 0
            simp [Pi.single_eq_of_ne h])
          (fun l h ↦ by
            change (lp.single (E := fun _ : Λ ↦ 𝕜) ∞ l₂ 1) l = 0
            simp [Pi.single_eq_of_ne h])
          (exists_nontrivial_combo_of_rank_map_le_one hW_rank)
      · push Not at htwo_lt
        let S_lt : Set Λ := {l : Λ | ‖v₁ l‖ < 1}
        have hS_sub : S_lt.Subsingleton := by
          intro a ha b hb
          by_contra hab
          exact absurd hb (not_lt.mpr (htwo_lt a b hab ha))
        have hS_fin : S_lt.Finite := hS_sub.finite
        obtain ⟨j₁, hj₁_mem, _⟩ := hS_fin.infinite_compl.exists_notMem_finset (∅ : Finset Λ)
        obtain ⟨j₂, hj₂_mem, hj₂_not⟩ :=
          hS_fin.infinite_compl.exists_notMem_finset ({j₁} : Finset Λ)
        obtain ⟨j₃, hj₃_mem, hj₃_not⟩ :=
          hS_fin.infinite_compl.exists_notMem_finset ({j₁, j₂} : Finset Λ)
        simp only [Finset.mem_singleton, Finset.mem_insert, not_or] at hj₂_not hj₃_not
        have hj₁₂ : j₁ ≠ j₂ := Ne.symm hj₂_not
        have hj₁₃ : j₁ ≠ j₃ := Ne.symm hj₃_not.1
        have hj₂₃ : j₂ ≠ j₃ := Ne.symm hj₃_not.2
        have hj_eq : ∀ j : Λ, j ∈ S_ltᶜ → ‖v₁ j‖ = 1 := fun j hj ↦
          le_antisymm (hv₁_norm ▸ lp.norm_apply_le_norm ENNReal.top_ne_zero v₁ j)
            (not_lt.mp hj)
        have hj₁ : ‖v₁ j₁‖ = 1 := hj_eq j₁ hj₁_mem
        have hj₂ : ‖v₁ j₂‖ = 1 := hj_eq j₂ hj₂_mem
        have hj₃ : ‖v₁ j₃‖ = 1 := hj_eq j₃ hj₃_mem
        have hv₁_le : ∀ l : Λ, ‖v₁ l‖ ≤ 1 := fun l ↦
          hv₁_norm ▸ lp.norm_apply_le_norm ENNReal.top_ne_zero v₁ l
        let w₁ : lp (fun _ : Λ ↦ 𝕜) ∞ := v₁ j₁ • lp.single (E := fun _ : Λ ↦ 𝕜) ∞ j₁ 1
        let w₂ : lp (fun _ : Λ ↦ 𝕜) ∞ := v₁ j₂ • lp.single (E := fun _ : Λ ↦ 𝕜) ∞ j₂ 1
        have hw₁_j1 : w₁ j₁ = v₁ j₁ := by
          change v₁ j₁ * (lp.single (E := fun _ : Λ ↦ 𝕜) ∞ j₁ 1) j₁ = v₁ j₁; simp
        have hw₂_j2 : w₂ j₂ = v₁ j₂ := by
          change v₁ j₂ * (lp.single (E := fun _ : Λ ↦ 𝕜) ∞ j₂ 1) j₂ = v₁ j₂; simp
        have hw₁_supp : ∀ l : Λ, l ≠ j₁ → w₁ l = 0 := fun l hl ↦ by
          change v₁ j₁ * (lp.single (E := fun _ : Λ ↦ 𝕜) ∞ j₁ 1) l = 0
          simp [Pi.single_eq_of_ne hl]
        have hw₂_supp : ∀ l : Λ, l ≠ j₂ → w₂ l = 0 := fun l hl ↦ by
          change v₁ j₂ * (lp.single (E := fun _ : Λ ↦ 𝕜) ∞ j₂ 1) l = 0
          simp [Pi.single_eq_of_ne hl]
        let W : Submodule 𝕜 (lp (fun _ : Λ ↦ 𝕜) ∞) := Submodule.span 𝕜 ({w₁, w₂} : Set _)
        have hW_par : ∀ p ∈ Submodule.map T W, ∀ q ∈ Submodule.map T W,
            NormedSpace.IsNormParallel 𝕜 p q := by
          rintro _ ⟨x, hxW, rfl⟩ _ ⟨y, hyW, rfl⟩
          change x ∈ Submodule.span 𝕜 ({w₁, w₂} : Set _) at hxW
          change y ∈ Submodule.span 𝕜 ({w₁, w₂} : Set _) at hyW
          rw [Submodule.mem_span_pair] at hxW hyW
          obtain ⟨α, β, rfl⟩ := hxW
          obtain ⟨γ, δ, rfl⟩ := hyW
          have hcombo_norm : ∀ a b : 𝕜, ‖a • w₁ + b • w₂‖ = max ‖a‖ ‖b‖ := by
            intro a b
            by_cases hba : ‖b‖ ≤ ‖a‖
            · rw [max_eq_left hba]
              refine norm_top_eq_of_le_of_apply_eq (norm_nonneg a) (fun l ↦ ?_) (l₀ := j₁) ?_
              · by_cases hl1 : l = j₁
                · subst hl1
                  change ‖a * w₁ l + b * w₂ l‖ ≤ ‖a‖
                  rw [hw₂_supp l hj₁₂, mul_zero, add_zero, hw₁_j1, norm_mul, hj₁, mul_one]
                · by_cases hl2 : l = j₂
                  · subst hl2
                    change ‖a * w₁ l + b * w₂ l‖ ≤ ‖a‖
                    rw [hw₁_supp l hj₁₂.symm, mul_zero, zero_add, hw₂_j2, norm_mul, hj₂, mul_one]
                    exact hba
                  · change ‖a * w₁ l + b * w₂ l‖ ≤ ‖a‖
                    rw [hw₁_supp l hl1, hw₂_supp l hl2, mul_zero, mul_zero, add_zero, norm_zero]
                    exact norm_nonneg a
              · change ‖a * w₁ j₁ + b * w₂ j₁‖ = ‖a‖
                rw [hw₂_supp j₁ hj₁₂, mul_zero, add_zero, hw₁_j1, norm_mul, hj₁, mul_one]
            · push Not at hba
              rw [max_eq_right hba.le]
              refine norm_top_eq_of_le_of_apply_eq (norm_nonneg b) (fun l ↦ ?_) (l₀ := j₂) ?_
              · by_cases hl1 : l = j₁
                · subst hl1
                  change ‖a * w₁ l + b * w₂ l‖ ≤ ‖b‖
                  rw [hw₂_supp l hj₁₂, mul_zero, add_zero, hw₁_j1, norm_mul, hj₁, mul_one]
                  exact hba.le
                · by_cases hl2 : l = j₂
                  · subst hl2
                    change ‖a * w₁ l + b * w₂ l‖ ≤ ‖b‖
                    rw [hw₁_supp l hj₁₂.symm, mul_zero, zero_add, hw₂_j2, norm_mul, hj₂, mul_one]
                  · change ‖a * w₁ l + b * w₂ l‖ ≤ ‖b‖
                    rw [hw₁_supp l hl1, hw₂_supp l hl2, mul_zero, mul_zero, add_zero, norm_zero]
                    exact norm_nonneg b
              · change ‖a * w₁ j₂ + b * w₂ j₂‖ = ‖b‖
                rw [hw₁_supp j₂ hj₁₂.symm, mul_zero, zero_add, hw₂_j2, norm_mul, hj₂, mul_one]
          have hcombo_j1 : ∀ a b : 𝕜, ‖b‖ ≤ ‖a‖ →
              ‖(a • w₁ + b • w₂) j₁‖ = ‖a • w₁ + b • w₂‖ := by
            intro a b hba
            rw [hcombo_norm, max_eq_left hba]
            change ‖a * w₁ j₁ + b * w₂ j₁‖ = ‖a‖
            rw [hw₂_supp j₁ hj₁₂, mul_zero, add_zero, hw₁_j1, norm_mul, hj₁, mul_one]
          have hcombo_j2 : ∀ a b : 𝕜, ‖a‖ ≤ ‖b‖ →
              ‖(a • w₁ + b • w₂) j₂‖ = ‖a • w₁ + b • w₂‖ := by
            intro a b hab
            rw [hcombo_norm, max_eq_right hab]
            change ‖a * w₁ j₂ + b * w₂ j₂‖ = ‖b‖
            rw [hw₁_supp j₂ hj₁₂.symm, mul_zero, zero_add, hw₂_j2, norm_mul, hj₂, mul_one]
          have par_of_lt_gt : ∀ a b c d : 𝕜, ‖b‖ < ‖a‖ → ‖c‖ < ‖d‖ →
              NormedSpace.IsNormParallel 𝕜 (T (a • w₁ + b • w₂)) (T (c • w₁ + d • w₂)) := by
            intro a b c d hba hcd
            have ha_ne : a ≠ 0 :=
              norm_ne_zero_iff.mp (ne_of_gt (lt_of_le_of_lt (norm_nonneg b) hba))
            have hd_ne : d ≠ 0 :=
              norm_ne_zero_iff.mp (ne_of_gt (lt_of_le_of_lt (norm_nonneg c) hcd))
            let μ : 𝕜 := a⁻¹ * b
            let ν : 𝕜 := d⁻¹ * c
            have hμ_lt : ‖μ‖ < 1 := by
              dsimp [μ]; rw [norm_mul, norm_inv, inv_mul_lt_iff₀ (norm_pos_iff.mpr ha_ne), mul_one]
              exact hba
            have hν_lt : ‖ν‖ < 1 := by
              dsimp [ν]; rw [norm_mul, norm_inv, inv_mul_lt_iff₀ (norm_pos_iff.mpr hd_ne), mul_one]
              exact hcd
            have hx_smul : a⁻¹ • (a • w₁ + b • w₂) = w₁ + μ • w₂ := by
              dsimp [μ]; rw [smul_add, smul_smul, inv_mul_cancel₀ ha_ne, one_smul, smul_smul]
            have hy_smul : d⁻¹ • (c • w₁ + d • w₂) = ν • w₁ + w₂ := by
              dsimp [ν]; rw [smul_add, smul_smul, inv_smul_smul₀ hd_ne]
            suffices hmain : NormedSpace.IsNormParallel 𝕜 (T (w₁ + μ • w₂)) (T (ν • w₁ + w₂)) by
              have h1 : T (w₁ + μ • w₂) = a⁻¹ • T (a • w₁ + b • w₂) := by rw [← map_smul, hx_smul]
              have h2 : T (ν • w₁ + w₂) = d⁻¹ • T (c • w₁ + d • w₂) := by rw [← map_smul, hy_smul]
              rw [h1, h2] at hmain
              have h3 := (hmain.smul_left a).smul_right d
              rwa [smul_inv_smul₀ ha_ne, smul_inv_smul₀ hd_ne] at h3
            let x' : lp (fun _ : Λ ↦ 𝕜) ∞ := w₁ + μ • w₂
            let y' : lp (fun _ : Λ ↦ 𝕜) ∞ := ν • w₁ + w₂
            let cx : 𝕜 := (1 + μ) / 2
            let cy : 𝕜 := (1 + ν) / 2
            let zx : lp (fun _ : Λ ↦ 𝕜) ∞ := x' - cx • v₁
            let zy : lp (fun _ : Λ ↦ 𝕜) ∞ := y' - cy • v₁
            have h2_norm : ‖(2 : 𝕜)‖ = 2 := by
              rw [← RCLike.ofReal_ofNat, RCLike.norm_ofReal, abs_of_nonneg (by norm_num)]
            have hzx_j1 : ‖zx j₁‖ = ‖1 - μ‖ / 2 := by
              have h1 : zx j₁ = ((1 - μ) / 2) * v₁ j₁ := by
                change w₁ j₁ + μ * w₂ j₁ - ((1 + μ) / 2) * v₁ j₁ = _
                rw [hw₁_j1, hw₂_supp j₁ hj₁₂, mul_zero, add_zero]; ring
              rw [h1, norm_mul, norm_div, h2_norm, hj₁, mul_one]
            have hzx_j2 : ‖zx j₂‖ = ‖1 - μ‖ / 2 := by
              have h1 : zx j₂ = ((-(1 - μ)) / 2) * v₁ j₂ := by
                change w₁ j₂ + μ * w₂ j₂ - ((1 + μ) / 2) * v₁ j₂ = _
                rw [hw₁_supp j₂ hj₁₂.symm, hw₂_j2, zero_add]; ring
              rw [h1, norm_mul, norm_div, norm_neg, h2_norm, hj₂, mul_one]
            have hzx_other : ∀ l : Λ, l ≠ j₁ → l ≠ j₂ → ‖zx l‖ = (‖1 + μ‖ / 2) * ‖v₁ l‖ := by
              intro l hl1 hl2
              have h1 : zx l = (-((1 + μ) / 2)) * v₁ l := by
                change w₁ l + μ * w₂ l - ((1 + μ) / 2) * v₁ l = _
                rw [hw₁_supp l hl1, hw₂_supp l hl2, mul_zero, zero_add, zero_sub]; ring
              rw [h1, norm_mul, norm_neg, norm_div, h2_norm]
            have hzy_j1 : ‖zy j₁‖ = ‖1 - ν‖ / 2 := by
              have h1 : zy j₁ = ((-(1 - ν)) / 2) * v₁ j₁ := by
                change ν * w₁ j₁ + w₂ j₁ - ((1 + ν) / 2) * v₁ j₁ = _
                rw [hw₁_j1, hw₂_supp j₁ hj₁₂, add_zero]; ring
              rw [h1, norm_mul, norm_div, norm_neg, h2_norm, hj₁, mul_one]
            have hzy_j2 : ‖zy j₂‖ = ‖1 - ν‖ / 2 := by
              have h1 : zy j₂ = ((1 - ν) / 2) * v₁ j₂ := by
                change ν * w₁ j₂ + w₂ j₂ - ((1 + ν) / 2) * v₁ j₂ = _
                rw [hw₁_supp j₂ hj₁₂.symm, hw₂_j2, mul_zero, zero_add]; ring
              rw [h1, norm_mul, norm_div, h2_norm, hj₂, mul_one]
            have hzy_other : ∀ l : Λ, l ≠ j₁ → l ≠ j₂ → ‖zy l‖ = (‖1 + ν‖ / 2) * ‖v₁ l‖ := by
              intro l hl1 hl2
              have h1 : zy l = (-((1 + ν) / 2)) * v₁ l := by
                change ν * w₁ l + w₂ l - ((1 + ν) / 2) * v₁ l = _
                rw [hw₁_supp l hl1, hw₂_supp l hl2, mul_zero, add_zero, zero_sub]; ring
              rw [h1, norm_mul, norm_neg, norm_div, h2_norm]
            have hy'_j2 : ‖y' j₂‖ = 1 := by
              change ‖ν * w₁ j₂ + w₂ j₂‖ = 1
              rw [hw₁_supp j₂ hj₁₂.symm, mul_zero, zero_add, hw₂_j2, hj₂]
            have hy'_norm : ‖y'‖ = 1 := by
              simpa [max_eq_right hν_lt.le] using hcombo_norm ν 1
            have hx'_j1 : ‖x' j₁‖ = 1 := by
              change ‖w₁ j₁ + μ * w₂ j₁‖ = 1
              rw [hw₂_supp j₁ hj₁₂, mul_zero, add_zero, hw₁_j1, hj₁]
            have hx'_norm : ‖x'‖ = 1 := by
              simpa [max_eq_left hμ_lt.le] using hcombo_norm 1 μ
            by_cases hcase1 : ‖1 + μ‖ ≤ ‖1 - μ‖
            · have hzx_norm : ‖zx‖ = ‖1 - μ‖ / 2 := by
                refine norm_top_eq_of_le_of_apply_eq (by positivity) (fun l ↦ ?_) (l₀ := j₂) hzx_j2
                by_cases hl1 : l = j₁
                · subst hl1; exact hzx_j1.le
                · by_cases hl2 : l = j₂
                  · subst hl2; exact hzx_j2.le
                  · rw [hzx_other l hl1 hl2]
                    calc (‖1 + μ‖ / 2) * ‖v₁ l‖ ≤ (‖1 + μ‖ / 2) * 1 :=
                          mul_le_mul_of_nonneg_left (hv₁_le l) (by positivity)
                      _ ≤ ‖1 - μ‖ / 2 := by linarith
              have hpar := isNormParallel_top_of_peak (k := j₂)
                (hzx_j2.trans hzx_norm.symm) (hy'_j2.trans hy'_norm.symm)
              have hTzx : T zx = T x' := by simp [zx, map_sub, map_smul, hv₁_ker]
              simpa only [hTzx] using hT _ _ hpar
            · push Not at hcase1
              by_cases hcase2 : ‖1 + ν‖ ≤ ‖1 - ν‖
              · have hzy_norm : ‖zy‖ = ‖1 - ν‖ / 2 := by
                  refine norm_top_eq_of_le_of_apply_eq (by positivity) (fun l ↦ ?_)
                    (l₀ := j₁) hzy_j1
                  by_cases hl1 : l = j₁
                  · subst hl1; exact hzy_j1.le
                  · by_cases hl2 : l = j₂
                    · subst hl2; exact hzy_j2.le
                    · rw [hzy_other l hl1 hl2]
                      calc (‖1 + ν‖ / 2) * ‖v₁ l‖ ≤ (‖1 + ν‖ / 2) * 1 :=
                            mul_le_mul_of_nonneg_left (hv₁_le l) (by positivity)
                        _ ≤ ‖1 - ν‖ / 2 := by linarith
                have hpar := isNormParallel_top_of_peak (k := j₁)
                  (hx'_j1.trans hx'_norm.symm) (hzy_j1.trans hzy_norm.symm)
                have hTzy : T zy = T y' := by simp [zy, map_sub, map_smul, hv₁_ker]
                simpa only [hTzy] using hT _ _ hpar
              · push Not at hcase2
                have hzx_j3 : ‖zx j₃‖ = ‖1 + μ‖ / 2 := by
                  rw [hzx_other j₃ hj₁₃.symm hj₂₃.symm, hj₃, mul_one]
                have hzy_j3 : ‖zy j₃‖ = ‖1 + ν‖ / 2 := by
                  rw [hzy_other j₃ hj₁₃.symm hj₂₃.symm, hj₃, mul_one]
                have hzx_norm : ‖zx‖ = ‖1 + μ‖ / 2 := by
                  refine norm_top_eq_of_le_of_apply_eq (by positivity) (fun l ↦ ?_)
                    (l₀ := j₃) hzx_j3
                  by_cases hl1 : l = j₁
                  · subst hl1; rw [hzx_j1]; linarith
                  · by_cases hl2 : l = j₂
                    · subst hl2; rw [hzx_j2]; linarith
                    · rw [hzx_other l hl1 hl2]
                      exact mul_le_of_le_one_right (by positivity) (hv₁_le l)
                have hzy_norm : ‖zy‖ = ‖1 + ν‖ / 2 := by
                  refine norm_top_eq_of_le_of_apply_eq (by positivity) (fun l ↦ ?_)
                    (l₀ := j₃) hzy_j3
                  by_cases hl1 : l = j₁
                  · subst hl1; rw [hzy_j1]; linarith
                  · by_cases hl2 : l = j₂
                    · subst hl2; rw [hzy_j2]; linarith
                    · rw [hzy_other l hl1 hl2]
                      exact mul_le_of_le_one_right (by positivity) (hv₁_le l)
                have hpar := isNormParallel_top_of_peak (k := j₃)
                  (hzx_j3.trans hzx_norm.symm) (hzy_j3.trans hzy_norm.symm)
                have hTzx : T zx = T x' := by simp [zx, map_sub, map_smul, hv₁_ker]
                have hTzy : T zy = T y' := by simp [zy, map_sub, map_smul, hv₁_ker]
                simpa only [hTzx, hTzy] using hT _ _ hpar
          by_cases hba : ‖β‖ ≤ ‖α‖
          · by_cases hdc : ‖δ‖ ≤ ‖γ‖
            · exact hT _ _ (isNormParallel_top_of_peak (k := j₁)
                (hcombo_j1 α β hba) (hcombo_j1 γ δ hdc))
            · push Not at hdc
              by_cases hab_lt : ‖β‖ < ‖α‖
              · exact par_of_lt_gt α β γ δ hab_lt hdc
              · have heq : ‖β‖ = ‖α‖ := le_antisymm hba (not_lt.mp hab_lt)
                exact hT _ _ (isNormParallel_top_of_peak (k := j₂)
                  (hcombo_j2 α β heq.symm.le) (hcombo_j2 γ δ hdc.le))
          · push Not at hba
            by_cases hcd : ‖γ‖ ≤ ‖δ‖
            · exact hT _ _ (isNormParallel_top_of_peak (k := j₂)
                (hcombo_j2 α β hba.le) (hcombo_j2 γ δ hcd))
            · push Not at hcd
              exact (par_of_lt_gt γ δ α β hcd hba).symm
        have hW_rank : Module.rank 𝕜 (Submodule.map T W) ≤ 1 :=
          lp.rank_le_one_of_pairwise_isNormParallel_top hW_par
        exact rank_range_le_one_of_ker_two_coord hT hj₁₂
          (by rw [hw₁_j1, hj₁]) (by rw [hw₂_j2, hj₂]) hw₁_supp hw₂_supp
          (exists_nontrivial_combo_of_rank_map_le_one hW_rank)
  exact not_lt_of_ge hle_one hrank

/-- **Lemma 3.3(b)(ii)** for `ℓ_∞(Λ)` (finite-rank hypothesis):
if `1 < Module.finrank 𝕜 (LinearMap.range T)` and `T` preserves norm-parallel pairs on
`lp (fun _ : Λ ↦ 𝕜) ∞`, then `T` is injective. -/
theorem injective_of_preservesNormParallel_of_one_lt_finrank_top {𝕜 Λ : Type*} [RCLike 𝕜]
    [Infinite Λ] {T : lp (fun _ : Λ ↦ 𝕜) ∞ →ₗ[𝕜] lp (fun _ : Λ ↦ 𝕜) ∞}
    (hT : NormedSpace.PreservesNormParallel T)
    (hrank : 1 < Module.finrank 𝕜 (LinearMap.range T)) :
    Function.Injective T :=
  injective_of_preservesNormParallel_of_one_lt_rank_top hT
    (one_lt_rank_of_one_lt_finrank_top hrank)

end InjectivityParallelTop

section RightShiftTop

/-- Sharpness example for **Lemma 3.3** (`main.tex:1064-1068`) in `ℓ_∞(ℕ)`: the right shift
isometry `S : lp (fun _ : ℕ ↦ 𝕜) ∞ →ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) ∞` sending `e_n ↦ e_{n+1}`
preserves both TEA pairs and norm-parallel pairs, yet is not surjective. -/
theorem exists_isometry_preservesTEAPairs_and_normParallel_not_surjective_top
    {𝕜 : Type*} [RCLike 𝕜] :
    ∃ S : lp (fun _ : ℕ ↦ 𝕜) ∞ →ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) ∞,
      (∀ n : ℕ, S (lp.single (E := fun _ : ℕ ↦ 𝕜) ∞ n 1) =
        lp.single (E := fun _ : ℕ ↦ 𝕜) ∞ (n + 1) 1) ∧
      NormedSpace.PreservesTEAPairs S.toLinearMap ∧
      NormedSpace.PreservesNormParallel S.toLinearMap ∧
      ¬ Function.Surjective S := by
  let shiftMem (x : lp (fun _ : ℕ ↦ 𝕜) ∞) :
      Memℓp (fun n : ℕ ↦ match n with | 0 => (0 : 𝕜) | m + 1 => x m) ∞ := by
    refine memℓp_infty ⟨‖x‖, ?_⟩
    rintro _ ⟨n, rfl⟩
    cases n with
    | zero => simp [norm_nonneg x]
    | succ m => exact lp.norm_apply_le_norm ENNReal.top_ne_zero x m
  let shiftFun (x : lp (fun _ : ℕ ↦ 𝕜) ∞) : lp (fun _ : ℕ ↦ 𝕜) ∞ :=
    ⟨fun n ↦ match n with | 0 => 0 | m + 1 => x m, shiftMem x⟩
  let S : lp (fun _ : ℕ ↦ 𝕜) ∞ →ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) ∞ :=
    { toFun := shiftFun
      map_add' := fun x y ↦ by
        refine lp.ext (funext fun n ↦ ?_)
        change shiftFun (x + y) n = (shiftFun x + shiftFun y) n
        rw [lp.coeFn_add, Pi.add_apply]
        cases n with
        | zero => simp [shiftFun]
        | succ m => simp [shiftFun]
      map_smul' := fun c x ↦ by
        refine lp.ext (funext fun n ↦ ?_)
        change shiftFun (c • x) n = (c • shiftFun x) n
        rw [lp.coeFn_smul, Pi.smul_apply]
        cases n with
        | zero => simp [shiftFun]
        | succ m => simp [shiftFun, lp.coeFn_smul]
      norm_map' := fun x ↦ by
        refine le_antisymm ?_ ?_
        · refine lp.norm_le_of_forall_le (norm_nonneg x) fun n ↦ ?_
          cases n with
          | zero => simp [shiftFun, norm_nonneg x]
          | succ m => exact lp.norm_apply_le_norm ENNReal.top_ne_zero x m
        · refine lp.norm_le_of_forall_le (norm_nonneg (shiftFun x)) fun m ↦ ?_
          exact lp.norm_apply_le_norm ENNReal.top_ne_zero (shiftFun x) (m + 1) }
  have hsingle : ∀ n : ℕ, S (lp.single (E := fun _ : ℕ ↦ 𝕜) ∞ n 1) =
      lp.single (E := fun _ : ℕ ↦ 𝕜) ∞ (n + 1) 1 := by
    intro n
    ext m
    cases m with
    | zero =>
      change (0 : 𝕜) = (lp.single (E := fun _ : ℕ ↦ 𝕜) ∞ (n + 1) 1) 0
      simp [Pi.single_eq_of_ne]
    | succ k =>
      change (lp.single (E := fun _ : ℕ ↦ 𝕜) ∞ n (1 : 𝕜)) k =
        (lp.single (E := fun _ : ℕ ↦ 𝕜) ∞ (n + 1) (1 : 𝕜)) (k + 1)
      simp [Pi.single_apply]
  have htea : NormedSpace.PreservesTEAPairs S.toLinearMap :=
    NormedSpace.preservesTEAPairs_of_smul_isometry (γ := 1) fun x ↦ by
      rw [one_mul]
      exact S.norm_map x
  refine ⟨S, hsingle, htea, htea.preservesNormParallel, ?_⟩
  intro hsurj
  obtain ⟨x, hx⟩ := hsurj (lp.single (E := fun _ : ℕ ↦ 𝕜) ∞ 0 1)
  have h0 := congrArg (fun y : lp (fun _ : ℕ ↦ 𝕜) ∞ ↦ y 0) hx
  change (0 : 𝕜) = (lp.single (E := fun _ : ℕ ↦ 𝕜) ∞ 0 (1 : 𝕜)) 0 at h0
  simp at h0

end RightShiftTop

section ProofStepCounterexample

/-- **Case-1 Proof-Step Erratum Counterexample (`main.tex:1049-1054`)**:
there exists a unit vector `v : lp (fun _ : ℕ ↦ 𝕜) ∞` with `Λ' := {n | ‖v n‖ < 1} = Set.univ`
(so `sup_{n ∈ Λ'} ‖v n‖ = 1`) and bounded sequences `x, y : lp (fun _ : ℕ ↦ 𝕜) ∞` vanishing
outside `Λ'` such that for **every** `ξ > 0`, `ξ • v + x` and `ξ • v + y` fail to be
norm-parallel. -/
theorem exists_counterexample_proof_lem_inf_par_1dim_F_b_ii {𝕜 : Type*} [RCLike 𝕜] :
    ∃ (v x y : lp (fun _ : ℕ ↦ 𝕜) ∞),
      ‖v‖ = 1 ∧
      (∀ n : ℕ, ‖v n‖ < 1) ∧
      (∀ n : ℕ, ¬ (‖v n‖ < 1) → x n = 0 ∧ y n = 0) ∧
      ∀ ξ : ℝ, 0 < ξ →
        ¬ NormedSpace.IsNormParallel 𝕜 (((ξ : ℝ) : 𝕜) • v + x) (((ξ : ℝ) : 𝕜) • v + y) := by
  let vseq : ℕ → 𝕜 := fun n ↦ ((1 - 1 / ((n : ℝ) + 2) : ℝ) : 𝕜)
  have hvseq_nonneg (n : ℕ) : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by
    have h1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    linarith
  have hvseq_lt (n : ℕ) : 1 - 1 / ((n : ℝ) + 2) < 1 := by
    have : 0 < (1 : ℝ) / ((n : ℝ) + 2) := by positivity
    linarith
  have hvseq_norm (n : ℕ) : ‖vseq n‖ = 1 - 1 / ((n : ℝ) + 2) := by
    dsimp [vseq]
    rw [RCLike.norm_ofReal, abs_of_nonneg (hvseq_nonneg n)]
  let v : lp (fun _ : ℕ ↦ 𝕜) ∞ := ⟨vseq, memℓp_infty ⟨1, by
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [hvseq_norm n]
    exact (hvseq_lt n).le⟩⟩
  let x : lp (fun _ : ℕ ↦ 𝕜) ∞ := ⟨fun n ↦ if Even n then 1 else 0, memℓp_infty ⟨1, by
    rintro _ ⟨n, rfl⟩
    dsimp only
    split_ifs <;> simp⟩⟩
  let y : lp (fun _ : ℕ ↦ 𝕜) ∞ := ⟨fun n ↦ if Odd n then 1 else 0, memℓp_infty ⟨1, by
    rintro _ ⟨n, rfl⟩
    dsimp only
    split_ifs <;> simp⟩⟩
  have hv_norm : ‖v‖ = 1 := by
    refine norm_top_eq_of_le_of_forall_lt zero_le_one
      (fun n ↦ by change ‖vseq n‖ ≤ 1; rw [hvseq_norm n]; exact (hvseq_lt n).le)
      (fun r hr ↦ ?_)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hr)
    refine ⟨n, ?_⟩
    change r < ‖vseq n‖
    rw [hvseq_norm n]
    have hle : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  refine ⟨v, x, y, hv_norm, fun n ↦ by change ‖vseq n‖ < 1; rw [hvseq_norm]; exact hvseq_lt n,
    fun n hn ↦ absurd (by change ‖vseq n‖ < 1; rw [hvseq_norm]; exact hvseq_lt n) hn, ?_⟩
  intro ξ hξ hpar
  have hnorm_x : ‖((ξ : ℝ) : 𝕜) • v + x‖ = ξ + 1 := by
    refine norm_top_eq_of_le_of_forall_lt (by positivity) (fun n ↦ ?_) (fun r hr ↦ ?_)
    · calc ‖(((ξ : ℝ) : 𝕜) • v + x) n‖ ≤ ‖(((ξ : ℝ) : 𝕜) • v) n‖ + ‖x n‖ := norm_add_le _ _
        _ ≤ ξ + 1 := by
          change ‖((ξ : ℝ) : 𝕜) * vseq n‖ + ‖if Even n then (1 : 𝕜) else 0‖ ≤ ξ + 1
          rw [norm_mul, RCLike.norm_ofReal, abs_of_pos hξ, hvseq_norm n]
          have h1 : ξ * (1 - 1 / ((n : ℝ) + 2)) ≤ ξ := mul_le_of_le_one_right hξ.le (hvseq_lt n).le
          have h2 : ‖if Even n then (1 : 𝕜) else 0‖ ≤ 1 := by split_ifs <;> simp
          linarith
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr hr) hξ)
      refine ⟨2 * k, ?_⟩
      have hev : Even (2 * k) := even_two_mul k
      change r < ‖((ξ : ℝ) : 𝕜) * vseq (2 * k) + (if Even (2 * k) then (1 : 𝕜) else 0)‖
      simp only [hev, ↓reduceIte]
      have hcast : ((ξ : ℝ) : 𝕜) * vseq (2 * k) + (1 : 𝕜) =
          ((ξ * (1 - 1 / (((2 * k : ℕ) : ℝ) + 2)) + 1 : ℝ) : 𝕜) := by
        dsimp [vseq]; push_cast; ring
      have hpos1 : 0 < ξ * (1 - 1 / (((2 * k : ℕ) : ℝ) + 2)) + 1 := by
        linarith [mul_nonneg hξ.le (hvseq_nonneg (2 * k))]
      rw [hcast, RCLike.norm_ofReal, abs_of_pos hpos1]
      have hle1 : (1 : ℝ) / (((2 * k : ℕ) : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        push_cast; linarith
      have hlt2 : ξ * (1 / ((k : ℝ) + 1)) < ξ + 1 - r := by
        have := mul_lt_mul_of_pos_left hk hξ
        rwa [mul_div_cancel₀ _ hξ.ne'] at this
      nlinarith
  have hnorm_y : ‖((ξ : ℝ) : 𝕜) • v + y‖ = ξ + 1 := by
    refine norm_top_eq_of_le_of_forall_lt (by positivity) (fun n ↦ ?_) (fun r hr ↦ ?_)
    · calc ‖(((ξ : ℝ) : 𝕜) • v + y) n‖ ≤ ‖(((ξ : ℝ) : 𝕜) • v) n‖ + ‖y n‖ := norm_add_le _ _
        _ ≤ ξ + 1 := by
          change ‖((ξ : ℝ) : 𝕜) * vseq n‖ + ‖if Odd n then (1 : 𝕜) else 0‖ ≤ ξ + 1
          rw [norm_mul, RCLike.norm_ofReal, abs_of_pos hξ, hvseq_norm n]
          have h1 : ξ * (1 - 1 / ((n : ℝ) + 2)) ≤ ξ := mul_le_of_le_one_right hξ.le (hvseq_lt n).le
          have h2 : ‖if Odd n then (1 : 𝕜) else 0‖ ≤ 1 := by split_ifs <;> simp
          linarith
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr hr) hξ)
      refine ⟨2 * k + 1, ?_⟩
      have hodd : Odd (2 * k + 1) := odd_two_mul_add_one k
      change r < ‖((ξ : ℝ) : 𝕜) * vseq (2 * k + 1) + (if Odd (2 * k + 1) then (1 : 𝕜) else 0)‖
      simp only [hodd, ↓reduceIte]
      have hcast : ((ξ : ℝ) : 𝕜) * vseq (2 * k + 1) + (1 : 𝕜) =
          ((ξ * (1 - 1 / (((2 * k + 1 : ℕ) : ℝ) + 2)) + 1 : ℝ) : 𝕜) := by
        dsimp [vseq]; push_cast; ring
      have hpos2 : 0 < ξ * (1 - 1 / (((2 * k + 1 : ℕ) : ℝ) + 2)) + 1 := by
        linarith [mul_nonneg hξ.le (hvseq_nonneg (2 * k + 1))]
      rw [hcast, RCLike.norm_ofReal, abs_of_pos hpos2]
      have hle1 : (1 : ℝ) / (((2 * k + 1 : ℕ) : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        push_cast; linarith
      have hlt2 : ξ * (1 / ((k : ℝ) + 1)) < ξ + 1 - r := by
        have := mul_lt_mul_of_pos_left hk hξ
        rwa [mul_div_cancel₀ _ hξ.ne'] at this
      nlinarith
  obtain ⟨μ, hμ, hadd⟩ := NormedSpace.isNormParallel_iff.mp hpar
  have hle_combo : ‖(((ξ : ℝ) : 𝕜) • v + x) + μ • (((ξ : ℝ) : 𝕜) • v + y)‖ ≤ 2 * ξ + 1 := by
    refine lp.norm_le_of_forall_le (by positivity) fun n ↦ ?_
    change ‖((ξ : ℝ) : 𝕜) * vseq n + x n + μ * (((ξ : ℝ) : 𝕜) * vseq n + y n)‖ ≤ 2 * ξ + 1
    have hv_le : ‖((ξ : ℝ) : 𝕜) * vseq n‖ ≤ ξ := by
      rw [norm_mul, RCLike.norm_ofReal, abs_of_pos hξ, hvseq_norm n]
      exact mul_le_of_le_one_right hξ.le (hvseq_lt n).le
    have hμv_le : ‖μ * (((ξ : ℝ) : 𝕜) * vseq n)‖ ≤ ξ := by
      rw [norm_mul, hμ, one_mul]; exact hv_le
    rcases Nat.even_or_odd n with hev | hodd
    · have hyn : y n = 0 := by
        change (if Odd n then (1 : 𝕜) else 0) = 0
        simp only [Nat.not_odd_iff_even.mpr hev, ↓reduceIte]
      have hxn : ‖x n‖ ≤ 1 := by change ‖if Even n then (1 : 𝕜) else 0‖ ≤ 1; split_ifs; simp
      calc ‖((ξ : ℝ) : 𝕜) * vseq n + x n + μ * (((ξ : ℝ) : 𝕜) * vseq n + y n)‖
          = ‖((ξ : ℝ) : 𝕜) * vseq n + μ * (((ξ : ℝ) : 𝕜) * vseq n) + x n‖ := by
              rw [hyn, add_zero]; ring_nf
        _ ≤ ‖((ξ : ℝ) : 𝕜) * vseq n‖ + ‖μ * (((ξ : ℝ) : 𝕜) * vseq n)‖ + ‖x n‖ := by
              exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ 2 * ξ + 1 := by linarith
    · have hxn : x n = 0 := by
        change (if Even n then (1 : 𝕜) else 0) = 0
        simp only [Nat.not_even_iff_odd.mpr hodd, ↓reduceIte]
      have hyn : ‖y n‖ ≤ 1 := by change ‖if Odd n then (1 : 𝕜) else 0‖ ≤ 1; split_ifs; simp
      calc ‖((ξ : ℝ) : 𝕜) * vseq n + x n + μ * (((ξ : ℝ) : 𝕜) * vseq n + y n)‖
          = ‖((ξ : ℝ) : 𝕜) * vseq n + μ * (((ξ : ℝ) : 𝕜) * vseq n) + μ * y n‖ := by
              rw [hxn, add_zero]; ring_nf
        _ ≤ ‖((ξ : ℝ) : 𝕜) * vseq n‖ + ‖μ * (((ξ : ℝ) : 𝕜) * vseq n)‖ + ‖μ * y n‖ := by
              exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ 2 * ξ + 1 := by
              have hμy : ‖μ * y n‖ ≤ 1 := by rw [norm_mul, hμ, one_mul]; exact hyn
              linarith
  rw [hnorm_x, hnorm_y] at hadd
  linarith

end ProofStepCounterexample

end lp

end Papers.arxiv_2407_19276
