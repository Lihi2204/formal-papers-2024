module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Hesoun, Petr Stehlík, "Heterogeneous
   carrying capacities and global extinction in metapopulations", arXiv:2412.17461,
   https://arxiv.org/abs/2412.17461. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_17461.Model

import PaperLib.Analysis.Calculus.ParametricImplicit

/-!
# Small-Diffusion Multiplicity of Stationary Solutions

Formalization of the small-diffusion multiplicity theorem for the two-patch bistable
reaction-diffusion system `ODE.twoPatchField` from Section 2 of Jakub Hesoun and Petr Stehlík,
*Heterogeneous carrying capacities and global extinction in metapopulations* (`arXiv:2412.17461v1`).

## Main declarations

* `Papers.arxiv_2412_17461.exists_small_diffusion_nine_stationary`: for positive reaction strengths
  and carrying capacities, sufficiently small diffusion `D > 0` yields a `Finset (ℝ × ℝ)` of
  cardinality `9` consisting of all stationary points of `Papers.arxiv_2412_17461.twoPatchField`,
  all nonnegative.
* `Papers.arxiv_2412_17461.exists_small_diffusion_nine_nonneg_stationary`: injective
  `Fin 9 → ℝ × ℝ` version yielding nine distinct nonnegative stationary solutions for sufficiently
  small diffusion `D > 0`.

## Source correspondence

- `paper.tex` (`arXiv:2412.17461v1`):
  - Theorem 2: `Papers.arxiv_2412_17461.exists_small_diffusion_nine_stationary`,
    `Papers.arxiv_2412_17461.exists_small_diffusion_nine_nonneg_stationary`.
-/

@[expose] public section

open Filter Metric Set Topology ODE

namespace Papers.arxiv_2412_17461

private noncomputable def rootCoord (k : ℝ) : Fin 3 → ℝ
  | 0 => 0
  | 1 => k / 2
  | 2 => k

private noncomputable def rootDerivFactor (lam : ℝ) : Fin 3 → ℝ
  | 0 => -lam / 2
  | 1 => lam / 4
  | 2 => -lam / 2

private lemma rootDerivFactor_ne_zero {lam : ℝ} (hlam : 0 < lam) (i : Fin 3) :
    rootDerivFactor lam i ≠ 0 := by
  fin_cases i <;> simp only [rootDerivFactor] <;> linarith

private lemma rootCoord_reaction_eq_zero {lam k : ℝ} (hk : k ≠ 0) (i : Fin 3) :
    lam * rootCoord k i * (1 - rootCoord k i / k) * (rootCoord k i / k - 1 / 2) = 0 := by
  fin_cases i <;> simp only [rootCoord] <;> field_simp [hk] <;> norm_num

private lemma rootCoord_deriv_eq {lam k : ℝ} (hk : k ≠ 0) (i : Fin 3) :
    lam * (-3 * (rootCoord k i / k) ^ 2 + 3 * (rootCoord k i / k) - 1 / 2) =
      rootDerivFactor lam i := by
  fin_cases i <;> simp only [rootCoord, rootDerivFactor] <;> field_simp [hk] <;> ring

private lemma eq_rootCoord_of_reaction_eq_zero {lam k x : ℝ} (hlam : 0 < lam) (hk : 0 < k)
    (hx : lam * x * (1 - x / k) * (x / k - 1 / 2) = 0) :
    ∃ i : Fin 3, x = rootCoord k i := by
  rcases mul_eq_zero.mp hx with h123 | h4
  · rcases mul_eq_zero.mp h123 with h12 | h3
    · rcases mul_eq_zero.mp h12 with hlam0 | hx0
      · exact absurd hlam0 hlam.ne'
      · exact ⟨0, hx0⟩
    · refine ⟨2, (div_eq_one_iff_eq hk.ne').mp ?_⟩
      linarith
  · refine ⟨1, ?_⟩
    have hdiv : x / k = 1 / 2 := by linarith
    dsimp [rootCoord]
    rw [← div_mul_cancel₀ x hk.ne', hdiv]
    ring

private lemma twoPatchField_zero_eq_zero_iff {lam₁ lam₂ k₁ k₂ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (p : ℝ × ℝ) :
    twoPatchField 0 lam₁ lam₂ k₁ k₂ p = 0 ↔
      ∃ ij : Fin 3 × Fin 3, p = (rootCoord k₁ ij.1, rootCoord k₂ ij.2) := by
  constructor
  · intro hp
    have hp₁ := congrArg Prod.fst hp
    have hp₂ := congrArg Prod.snd hp
    simp only [twoPatchField_apply, zero_mul, zero_add, Prod.fst_zero, Prod.snd_zero] at hp₁ hp₂
    obtain ⟨i, hi⟩ := eq_rootCoord_of_reaction_eq_zero hlam₁ hk₁ hp₁
    obtain ⟨j, hj⟩ := eq_rootCoord_of_reaction_eq_zero hlam₂ hk₂ hp₂
    exact ⟨(i, j), Prod.ext hi hj⟩
  · rintro ⟨⟨i, j⟩, rfl⟩
    ext <;> simp only [twoPatchField_apply, zero_mul, zero_add, Prod.fst_zero, Prod.snd_zero]
    · exact rootCoord_reaction_eq_zero hk₁.ne' i
    · exact rootCoord_reaction_eq_zero hk₂.ne' j

private lemma half_le_abs_rootCoord_sub {k : ℝ} (hk : 0 < k) {i₁ i₂ : Fin 3} (hne : i₁ ≠ i₂) :
    k / 2 ≤ |rootCoord k i₁ - rootCoord k i₂| := by
  rw [le_abs]
  fin_cases i₁ <;> fin_cases i₂ <;> simp only [rootCoord] <;>
    first | exact absurd rfl hne | (left; linarith) | (right; linarith)

private lemma disjoint_ball_roots {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    {ij₁ ij₂ : Fin 3 × Fin 3} (hne : ij₁ ≠ ij₂) :
    Disjoint (ball (rootCoord k₁ ij₁.1, rootCoord k₂ ij₁.2) (min k₁ k₂ / 4))
      (ball (rootCoord k₁ ij₂.1, rootCoord k₂ ij₂.2) (min k₁ k₂ / 4)) := by
  let p₁ : ℝ × ℝ := (rootCoord k₁ ij₁.1, rootCoord k₂ ij₁.2)
  let p₂ : ℝ × ℝ := (rootCoord k₁ ij₂.1, rootCoord k₂ ij₂.2)
  have hdist_ge : min k₁ k₂ / 2 ≤ dist p₁ p₂ := by
    rw [dist_eq_norm]
    have hfst : |p₁.1 - p₂.1| ≤ ‖p₁ - p₂‖ := le_max_left _ _
    have hsnd : |p₁.2 - p₂.2| ≤ ‖p₁ - p₂‖ := le_max_right _ _
    rcases not_and_or.mp (mt Prod.ext_iff.mpr hne) with h1 | h2
    · exact (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)).trans
        ((half_le_abs_rootCoord_sub hk₁ h1).trans hfst)
    · exact (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)).trans
        ((half_le_abs_rootCoord_sub hk₂ h2).trans hsnd)
  refine Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
  rw [mem_ball, dist_comm] at hp₁
  rw [mem_ball] at hp₂
  have htri : dist p₁ p₂ < min k₁ k₂ / 4 + min k₁ k₂ / 4 :=
    (dist_triangle p₁ p p₂).trans_lt (add_lt_add hp₁ hp₂)
  linarith

private noncomputable def twoPatchD₂F (lam₁ lam₂ k₁ k₂ : ℝ) (q : ℝ × (ℝ × ℝ)) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  prodMatrixCLM (Matrix.of fun i j : Fin 2 ↦
    if i = 0 then
      (if j = 0 then -q.1 + lam₁ * (-3 * (q.2.1 / k₁) ^ 2 + 3 * (q.2.1 / k₁) - 1 / 2) else q.1)
    else
      (if j = 0 then q.1
       else -q.1 + lam₂ * (-3 * (q.2.2 / k₂) ^ 2 + 3 * (q.2.2 / k₂) - 1 / 2)))

private lemma continuous_twoPatchD₂F (lam₁ lam₂ k₁ k₂ : ℝ) :
    Continuous (twoPatchD₂F lam₁ lam₂ k₁ k₂) := by
  have heq : twoPatchD₂F lam₁ lam₂ k₁ k₂ = fun q : ℝ × (ℝ × ℝ) ↦
      (ContinuousLinearMap.inl ℝ ℝ ℝ).comp
        ((-q.1 + lam₁ * (-3 * (q.2.1 / k₁) ^ 2 + 3 * (q.2.1 / k₁) - 1 / 2)) •
            ContinuousLinearMap.fst ℝ ℝ ℝ +
          q.1 • ContinuousLinearMap.snd ℝ ℝ ℝ) +
      (ContinuousLinearMap.inr ℝ ℝ ℝ).comp
        (q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (-q.1 + lam₂ * (-3 * (q.2.2 / k₂) ^ 2 + 3 * (q.2.2 / k₂) - 1 / 2)) •
            ContinuousLinearMap.snd ℝ ℝ ℝ) := by
    funext q
    refine ContinuousLinearMap.ext fun p ↦ ?_
    ext <;> simp [twoPatchD₂F, prodMatrixCLM_apply]
  rw [heq]
  have hcomp_inl : Continuous (fun f : (ℝ × ℝ) →L[ℝ] ℝ ↦
      (ContinuousLinearMap.inl ℝ ℝ ℝ).comp f) :=
    (ContinuousLinearMap.compL ℝ (ℝ × ℝ) ℝ (ℝ × ℝ) (ContinuousLinearMap.inl ℝ ℝ ℝ)).continuous
  have hcomp_inr : Continuous (fun f : (ℝ × ℝ) →L[ℝ] ℝ ↦
      (ContinuousLinearMap.inr ℝ ℝ ℝ).comp f) :=
    (ContinuousLinearMap.compL ℝ (ℝ × ℝ) ℝ (ℝ × ℝ) (ContinuousLinearMap.inr ℝ ℝ ℝ)).continuous
  refine (hcomp_inl.comp ?_).add (hcomp_inr.comp ?_)
  · exact ((by fun_prop : Continuous fun q : ℝ × (ℝ × ℝ) ↦
      -q.1 + lam₁ * (-3 * (q.2.1 / k₁) ^ 2 + 3 * (q.2.1 / k₁) - 1 / 2)).smul
        continuous_const).add ((by fun_prop : Continuous fun q : ℝ × (ℝ × ℝ) ↦ q.1).smul
        continuous_const)
  · exact ((by fun_prop : Continuous fun q : ℝ × (ℝ × ℝ) ↦ q.1).smul
        continuous_const).add ((by fun_prop : Continuous fun q : ℝ × (ℝ × ℝ) ↦
      -q.1 + lam₂ * (-3 * (q.2.2 / k₂) ^ 2 + 3 * (q.2.2 / k₂) - 1 / 2)).smul
        continuous_const)

private noncomputable def diagCLE (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearEquiv.equivOfInverse
    ((a • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (b • ContinuousLinearMap.snd ℝ ℝ ℝ))
    ((a⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (b⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ))
    (fun p ↦ by ext <;> simp [ha, hb])
    (fun p ↦ by ext <;> simp [ha, hb])

private lemma exists_implicit_branch
    {lam₁ lam₂ k₁ k₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (ij : Fin 3 × Fin 3) :
    ∃ (N₁ : Set ℝ) (N₂ : Set (ℝ × ℝ)) (g : ℝ → ℝ × ℝ),
      IsOpen N₁ ∧ (0 : ℝ) ∈ N₁ ∧
      IsOpen N₂ ∧ (rootCoord k₁ ij.1, rootCoord k₂ ij.2) ∈ N₂ ∧
      N₂ ⊆ ball (rootCoord k₁ ij.1, rootCoord k₂ ij.2) (min k₁ k₂ / 4) ∧
      (∀ D ∈ N₁, g D ∈ N₂ ∧ twoPatchField D lam₁ lam₂ k₁ k₂ (g D) = 0) ∧
      (∀ D ∈ N₁, ∀ p ∈ N₂, twoPatchField D lam₁ lam₂ k₁ k₂ p = 0 → p = g D) := by
  let r : ℝ := min k₁ k₂ / 4
  have hr : 0 < r := div_pos (lt_min hk₁ hk₂) (by norm_num)
  let y₀ : ℝ × ℝ := (rootCoord k₁ ij.1, rootCoord k₂ ij.2)
  let F : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun q ↦ twoPatchField q.1 lam₁ lam₂ k₁ k₂ q.2
  have hF_cont : ContinuousOn F (univ ×ˢ ball y₀ r) := by
    have hF : Continuous F := by
      rw [show F = fun q : ℝ × (ℝ × ℝ) ↦
          (q.1 * (q.2.2 - q.2.1) + lam₁ * q.2.1 * (1 - q.2.1 / k₁) * (q.2.1 / k₁ - 1 / 2),
           q.1 * (q.2.1 - q.2.2) + lam₂ * q.2.2 * (1 - q.2.2 / k₂) * (q.2.2 / k₂ - 1 / 2)) from
        funext fun q ↦ twoPatchField_apply q.1 lam₁ lam₂ k₁ k₂ q.2]
      fun_prop
    exact hF.continuousOn
  have hD₂F_cont : ContinuousOn (twoPatchD₂F lam₁ lam₂ k₁ k₂) (univ ×ˢ ball y₀ r) :=
    (continuous_twoPatchD₂F lam₁ lam₂ k₁ k₂).continuousOn
  have hderiv : ∀ q ∈ (univ : Set ℝ) ×ˢ ball y₀ r,
      HasFDerivAt (fun y ↦ F (q.1, y)) (twoPatchD₂F lam₁ lam₂ k₁ k₂ q) q.2 :=
    fun q _ ↦ hasFDerivAt_twoPatchField q.1 lam₁ lam₂ hk₁.ne' hk₂.ne' q.2
  have hF0 : F (0, y₀) = 0 :=
    (twoPatchField_zero_eq_zero_iff hlam₁ hlam₂ hk₁ hk₂ y₀).mpr ⟨ij, rfl⟩
  let a : ℝ := rootDerivFactor lam₁ ij.1
  let b : ℝ := rootDerivFactor lam₂ ij.2
  let L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    diagCLE a b (rootDerivFactor_ne_zero hlam₁ ij.1) (rootDerivFactor_ne_zero hlam₂ ij.2)
  have hL : (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = twoPatchD₂F lam₁ lam₂ k₁ k₂ (0, y₀) := by
    refine ContinuousLinearMap.ext fun p ↦ ?_
    simp only [L, diagCLE, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.equivOfInverse_apply, ContinuousLinearMap.prod_apply,
      smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, twoPatchD₂F, prodMatrixCLM_apply,
      Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero, neg_zero, zero_add, zero_mul,
      add_zero]
    ext
    · dsimp [a, y₀]
      rw [rootCoord_deriv_eq hk₁.ne' ij.1]
    · dsimp [b, y₀]
      rw [rootCoord_deriv_eq hk₂.ne' ij.2]
  obtain ⟨N₁, N₂, g, hN₁_open, h0N₁, -, hN₂_open, hy₀N₂, hN₂V, -, -, hg_sol, hg_uniq⟩ :=
    exists_implicit_function_continuousOn isOpen_univ isOpen_ball (mem_univ 0)
      (mem_ball_self hr) hF_cont hD₂F_cont hderiv hF0 L hL
  exact ⟨N₁, N₂, g, hN₁_open, h0N₁, hN₂_open, hy₀N₂, hN₂V, hg_sol, hg_uniq⟩

/-- For positive reaction strengths and carrying capacities, there exists `D₀ > 0` such that
for every `D ∈ (0, D₀)`, the stationary points of `ODE.twoPatchField D lam₁ lam₂ k₁ k₂` form
a finite set `S : Finset (ℝ × ℝ)` of cardinality `9`, all with nonnegative coordinates. -/
theorem exists_small_diffusion_nine_stationary
    {lam₁ lam₂ k₁ k₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hk₁ : 0 < k₁)
    (hk₂ : 0 < k₂) :
    ∃ D₀ > 0, ∀ D : ℝ, 0 < D → D < D₀ →
      ∃ S : Finset (ℝ × ℝ), S.card = 9 ∧
        (∀ p ∈ S, 0 ≤ p.1 ∧ 0 ≤ p.2) ∧
        (∀ p : ℝ × ℝ, twoPatchField D lam₁ lam₂ k₁ k₂ p = 0 ↔ p ∈ S) := by
  classical
  let hex := fun ij : Fin 3 × Fin 3 ↦ exists_implicit_branch hlam₁ hlam₂ hk₁ hk₂ ij
  let N₁ : Fin 3 × Fin 3 → Set ℝ := fun ij ↦ (hex ij).choose
  let N₂ : Fin 3 × Fin 3 → Set (ℝ × ℝ) := fun ij ↦ (hex ij).choose_spec.choose
  let g : Fin 3 × Fin 3 → ℝ → ℝ × ℝ := fun ij ↦ (hex ij).choose_spec.choose_spec.choose
  have hN₁_open : ∀ ij, IsOpen (N₁ ij) := fun ij ↦ (hex ij).choose_spec.choose_spec.choose_spec.1
  have h0N₁ : ∀ ij, (0 : ℝ) ∈ N₁ ij :=
    fun ij ↦ (hex ij).choose_spec.choose_spec.choose_spec.2.1
  have hN₂_open : ∀ ij, IsOpen (N₂ ij) :=
    fun ij ↦ (hex ij).choose_spec.choose_spec.choose_spec.2.2.1
  have hy₀N₂ : ∀ ij, (rootCoord k₁ ij.1, rootCoord k₂ ij.2) ∈ N₂ ij :=
    fun ij ↦ (hex ij).choose_spec.choose_spec.choose_spec.2.2.2.1
  have hN₂_ball : ∀ ij, N₂ ij ⊆ ball (rootCoord k₁ ij.1, rootCoord k₂ ij.2) (min k₁ k₂ / 4) :=
    fun ij ↦ (hex ij).choose_spec.choose_spec.choose_spec.2.2.2.2.1
  have hg_sol : ∀ ij, ∀ D ∈ N₁ ij,
      g ij D ∈ N₂ ij ∧ twoPatchField D lam₁ lam₂ k₁ k₂ (g ij D) = 0 :=
    fun ij ↦ (hex ij).choose_spec.choose_spec.choose_spec.2.2.2.2.2.1
  have hg_uniq : ∀ ij, ∀ D ∈ N₁ ij, ∀ p ∈ N₂ ij,
      twoPatchField D lam₁ lam₂ k₁ k₂ p = 0 → p = g ij D :=
    fun ij ↦ (hex ij).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2
  have hN₁_inter_open : IsOpen (⋂ ij : Fin 3 × Fin 3, N₁ ij) :=
    isOpen_iInter_of_finite hN₁_open
  have h0N₁_inter : (0 : ℝ) ∈ ⋂ ij : Fin 3 × Fin 3, N₁ ij := mem_iInter.mpr h0N₁
  obtain ⟨δ₁, hδ₁_pos, hδ₁_ball⟩ := Metric.isOpen_iff.mp hN₁_inter_open 0 h0N₁_inter
  let M : ℝ := max k₁ k₂
  have hM_pos : 0 < M := lt_of_lt_of_le hk₁ (le_max_left k₁ k₂)
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) M ×ˢ Icc (0 : ℝ) M
  let U : Set (ℝ × ℝ) := ⋃ ij : Fin 3 × Fin 3, N₂ ij
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hU_open : IsOpen U := isOpen_iUnion hN₂_open
  let K₀ : Set (ℝ × ℝ) := K \ U
  have hK₀_compact : IsCompact K₀ := hK_compact.diff hU_open
  have hK₀_ne_zero : ∀ q ∈ K₀, twoPatchField 0 lam₁ lam₂ k₁ k₂ q ≠ 0 := by
    intro q hq hq0
    obtain ⟨ij, rfl⟩ := (twoPatchField_zero_eq_zero_iff hlam₁ hlam₂ hk₁ hk₂ q).mp hq0
    exact hq.2 (mem_iUnion.mpr ⟨ij, hy₀N₂ ij⟩)
  have hdiff_bound : ∀ {D : ℝ} {q : ℝ × ℝ}, 0 < D → q ∈ K →
      ‖twoPatchField D lam₁ lam₂ k₁ k₂ q - twoPatchField 0 lam₁ lam₂ k₁ k₂ q‖ ≤ D * M := by
    intro D q hD hq
    have heq : twoPatchField D lam₁ lam₂ k₁ k₂ q - twoPatchField 0 lam₁ lam₂ k₁ k₂ q =
        (D * (q.2 - q.1), D * (q.1 - q.2)) := by
      ext <;> simp only [Prod.fst_sub, Prod.snd_sub, twoPatchField_apply, zero_mul, zero_add] <;>
        ring
    rw [heq]
    have hq₁ : |q.2 - q.1| ≤ M :=
      abs_le.mpr ⟨by linarith [hq.1.2, hq.2.1], by linarith [hq.1.1, hq.2.2]⟩
    have hq₂ : |q.1 - q.2| ≤ M :=
      abs_le.mpr ⟨by linarith [hq.1.1, hq.2.2], by linarith [hq.1.2, hq.2.1]⟩
    change max |D * (q.2 - q.1)| |D * (q.1 - q.2)| ≤ D * M
    rw [abs_mul, abs_mul, abs_of_pos hD]
    exact max_le (mul_le_mul_of_nonneg_left hq₁ hD.le) (mul_le_mul_of_nonneg_left hq₂ hD.le)
  have hD₀_exists : ∃ D₀ > 0, D₀ ≤ δ₁ ∧
      ∀ D : ℝ, 0 < D → D < D₀ → ∀ q ∈ K₀, twoPatchField D lam₁ lam₂ k₁ k₂ q ≠ 0 := by
    rcases K₀.eq_empty_or_nonempty with hK₀_empty | hK₀_ne
    · refine ⟨δ₁, hδ₁_pos, le_rfl, fun D _ _ q hq ↦ ?_⟩
      rw [hK₀_empty] at hq
      exact False.elim hq
    · have hnorm_cont : Continuous (fun q : ℝ × ℝ ↦ ‖twoPatchField 0 lam₁ lam₂ k₁ k₂ q‖) :=
        ((contDiff_twoPatchField (n := 0) 0 lam₁ lam₂ k₁ k₂).continuous).norm
      obtain ⟨qₘ, hqₘ_mem, hqₘ_min⟩ := hK₀_compact.exists_isMinOn hK₀_ne hnorm_cont.continuousOn
      let m : ℝ := ‖twoPatchField 0 lam₁ lam₂ k₁ k₂ qₘ‖
      have hm_pos : 0 < m := norm_pos_iff.mpr (hK₀_ne_zero qₘ hqₘ_mem)
      refine ⟨min δ₁ (m / M), lt_min hδ₁_pos (div_pos hm_pos hM_pos), min_le_left _ _,
        fun D hD hD_lt q hq hq0 ↦ ?_⟩
      have hm_le : m ≤ ‖twoPatchField 0 lam₁ lam₂ k₁ k₂ q‖ := hqₘ_min hq
      have hnorm_lt : ‖twoPatchField 0 lam₁ lam₂ k₁ k₂ q‖ < m := by
        have hsub : ‖twoPatchField 0 lam₁ lam₂ k₁ k₂ q‖ =
            ‖twoPatchField D lam₁ lam₂ k₁ k₂ q - twoPatchField 0 lam₁ lam₂ k₁ k₂ q‖ := by
          rw [hq0, zero_sub, norm_neg]
        rw [hsub]
        have hDM : D * M < m := by
          calc D * M < (m / M) * M :=
              mul_lt_mul_of_pos_right (hD_lt.trans_le (min_le_right _ _)) hM_pos
            _ = m := div_mul_cancel₀ m hM_pos.ne'
        exact (hdiff_bound hD hq.1).trans_lt hDM
      linarith
  obtain ⟨D₀, hD₀_pos, hD₀_le, hno_zero_K₀⟩ := hD₀_exists
  refine ⟨D₀, hD₀_pos, fun D hD_pos hD_lt ↦ ?_⟩
  have hD_mem : ∀ ij : Fin 3 × Fin 3, D ∈ N₁ ij := fun ij ↦
    mem_iInter.mp (hδ₁_ball (by
      rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hD_pos]
      exact hD_lt.trans_le hD₀_le)) ij
  let S : Finset (ℝ × ℝ) := Finset.univ.image (fun ij : Fin 3 × Fin 3 ↦ g ij D)
  have hinj : Function.Injective (fun ij : Fin 3 × Fin 3 ↦ g ij D) := by
    intro ij₁ ij₂ hij
    by_contra hne
    have hdisj := disjoint_ball_roots hk₁ hk₂ hne
    have h1 : g ij₁ D ∈ ball (rootCoord k₁ ij₁.1, rootCoord k₂ ij₁.2) (min k₁ k₂ / 4) :=
      hN₂_ball ij₁ (hg_sol ij₁ D (hD_mem ij₁)).1
    have h2 : g ij₁ D ∈ ball (rootCoord k₁ ij₂.1, rootCoord k₂ ij₂.2) (min k₁ k₂ / 4) := by
      dsimp only at hij
      rw [hij]
      exact hN₂_ball ij₂ (hg_sol ij₂ D (hD_mem ij₂)).1
    exact Set.disjoint_left.mp hdisj h1 h2
  have hcard : S.card = 9 := by
    rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin]
  have heq_zero_iff : ∀ p : ℝ × ℝ, twoPatchField D lam₁ lam₂ k₁ k₂ p = 0 ↔ p ∈ S := by
    intro p
    constructor
    · intro hp
      have hbox := twoPatchField_stationary_mem_box hD_pos hlam₁ hlam₂ hk₁ hk₂ hp
      have hpK : p ∈ K := ⟨⟨hbox.1, hbox.2.1⟩, ⟨hbox.2.2.1, hbox.2.2.2⟩⟩
      have hpU : p ∈ U := by
        by_contra hp_not
        exact hno_zero_K₀ D hD_pos hD_lt p ⟨hpK, hp_not⟩ hp
      obtain ⟨ij, hp_N₂⟩ := mem_iUnion.mp hpU
      have hp_eq : p = g ij D := hg_uniq ij D (hD_mem ij) p hp_N₂ hp
      exact Finset.mem_image.mpr ⟨ij, Finset.mem_univ ij, hp_eq.symm⟩
    · intro hp
      obtain ⟨ij, -, rfl⟩ := Finset.mem_image.mp hp
      exact (hg_sol ij D (hD_mem ij)).2
  have hnonneg : ∀ p ∈ S, 0 ≤ p.1 ∧ 0 ≤ p.2 := by
    intro p hp
    have hbox := twoPatchField_stationary_mem_box hD_pos hlam₁ hlam₂ hk₁ hk₂
      ((heq_zero_iff p).mpr hp)
    exact ⟨hbox.1, hbox.2.2.1⟩
  exact ⟨S, hcard, hnonneg, heq_zero_iff⟩

/-- For positive reaction strengths and carrying capacities, there exists `D₀ > 0` such that
for every `D ∈ (0, D₀)`, `ODE.twoPatchField D lam₁ lam₂ k₁ k₂` admits an injective family of
`9` nonnegative stationary solutions indexed by `Fin 9`. -/
theorem exists_small_diffusion_nine_nonneg_stationary
    {lam₁ lam₂ k₁ k₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hk₁ : 0 < k₁)
    (hk₂ : 0 < k₂) :
    ∃ D₀ > 0, ∀ D : ℝ, 0 < D → D < D₀ →
      ∃ p : Fin 9 → ℝ × ℝ, Function.Injective p ∧
        (∀ i : Fin 9, 0 ≤ (p i).1 ∧ 0 ≤ (p i).2 ∧
          twoPatchField D lam₁ lam₂ k₁ k₂ (p i) = 0) := by
  obtain ⟨D₀, hD₀_pos, hD₀⟩ := exists_small_diffusion_nine_stationary hlam₁ hlam₂ hk₁ hk₂
  refine ⟨D₀, hD₀_pos, fun D hD_pos hD_lt ↦ ?_⟩
  obtain ⟨S, hcard, hnonneg, hzero⟩ := hD₀ D hD_pos hD_lt
  let e : S ≃ Fin 9 := S.equivFinOfCardEq hcard
  refine ⟨fun i ↦ (e.symm i).1, Subtype.val_injective.comp e.symm.injective, fun i ↦ ?_⟩
  have hmem : (e.symm i).1 ∈ S := (e.symm i).2
  exact ⟨(hnonneg _ hmem).1, (hnonneg _ hmem).2, (hzero _).mpr hmem⟩

end Papers.arxiv_2412_17461
