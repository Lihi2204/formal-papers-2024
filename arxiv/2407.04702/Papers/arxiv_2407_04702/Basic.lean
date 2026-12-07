module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengyang Tang, Shuqiang Zhu, "On the
   Nonexistence of Centered Co-Circular Central Configurations With Three Unequal masses",
   arXiv:2407.04702 (v2), https://arxiv.org/abs/2407.04702v2. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.NBody.PowerLaw
public import PaperLib.Dynamics.Hamiltonian.NBodyGeometry.Cocircular

import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Co-Circular Angle Ordering, Planar Normalization, and Cors–Hall–Roberts Equations

Foundational unit-circle setup for `arXiv:2407.04702v2` (*On the Nonexistence of Centered
Co-Circular Central Configurations With Three Unequal masses*, Zhengyang Tang & Shuqiang Zhu),
built directly on `PaperLib.Dynamics.NBody.PowerLaw` and
`PaperLib.Dynamics.NBodyGeometry.Cocircular`.

## Main declarations

- `Papers.arxiv_2407_04702.IsCircleAngleOrder`, `Papers.arxiv_2407_04702.regularAngle`:
  ordered unit-circle angles $\mathcal{K}_0 = \{0 < \theta_0 < \dots < \theta_{n-1} = 2\pi\}$.
- `Papers.arxiv_2407_04702.circlePos`, `Papers.arxiv_2407_04702.circleTangent`,
  `Papers.arxiv_2407_04702.IsCenteredCocircularCC`: unit-circle positions
  $q_k = (\cos \theta_k, \sin \theta_k)$, centered co-circular central configurations
  $\mathcal{CC}_0$, and $\alpha = 1$ equivalence with `Dynamics.IsCentralConfig` and
  `Dynamics.NBodyGeometry.IsCocircularCenteredAtCircleCenter`.
- `Papers.arxiv_2407_04702.planeRot`, `Papers.arxiv_2407_04702.planeReflX`,
  `Papers.arxiv_2407_04702.exists_perm_angleOrder_of_isCenteredCospherical`: normalization and
  angle-sorting reduction from arbitrary planar
  `Dynamics.IsCenteredCosphericalPowerLawCentralConfig` to $\mathcal{CC}_0$.
- `Papers.arxiv_2407_04702.deriv_powerLawPotential_circlePos_update`,
  `Papers.arxiv_2407_04702.isCenteredCocircularCC_iff_deriv_and_radialSum`: the
  Cors–Hall–Roberts characterization (`eq:cce2`).

## Source correspondence

From `n+3_20241009.tex` (`arXiv:2407.04702v2`):
- Section `\label{sec:basic}` (L100–149): $\mathcal{K}_0$, $\mathcal{CC}_0$, chord lengths
  $r_{jk} = |2 \sin((\theta_j - \theta_k)/2)|$, and `\label{eq:cce2}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_04702

open Dynamics PaperLib.Dynamics.NBodyGeometry
open scoped InnerProductSpace Real

/-! ### Ordered unit-circle angles and co-circular configurations -/

section CircleOrder

/-- Ordered unit-circle configuration space
$\mathcal{K}_0 = \{\theta : 0 < \theta_0 < \theta_1 < \dots < \theta_{n-1} = 2\pi\}$. -/
def IsCircleAngleOrder {n : ℕ} (θ : Fin n → ℝ) : Prop :=
  ∃ hn : 0 < n, 0 < θ ⟨0, hn⟩ ∧ StrictMono θ ∧ θ ⟨n - 1, Nat.sub_lt hn one_pos⟩ = 2 * π

lemma isCircleAngleOrder_def {n : ℕ} (θ : Fin n → ℝ) :
    IsCircleAngleOrder θ =
      ∃ hn : 0 < n, 0 < θ ⟨0, hn⟩ ∧ StrictMono θ ∧ θ ⟨n - 1, Nat.sub_lt hn one_pos⟩ = 2 * π := by
  rfl

@[simp, grind =]
lemma isCircleAngleOrder_iff {n : ℕ} {θ : Fin n → ℝ} :
    IsCircleAngleOrder θ ↔
      ∃ hn : 0 < n, 0 < θ ⟨0, hn⟩ ∧ StrictMono θ ∧ θ ⟨n - 1, Nat.sub_lt hn one_pos⟩ = 2 * π := by
  rfl

lemma IsCircleAngleOrder.n_pos {n : ℕ} {θ : Fin n → ℝ} (hθ : IsCircleAngleOrder θ) : 0 < n := by
  rw [isCircleAngleOrder_iff] at hθ; exact hθ.1

lemma IsCircleAngleOrder.zero_pos {n : ℕ} {θ : Fin n → ℝ} (hθ : IsCircleAngleOrder θ) :
    0 < θ ⟨0, hθ.n_pos⟩ := by
  rw [isCircleAngleOrder_iff] at hθ; exact hθ.2.1

lemma IsCircleAngleOrder.strictMono {n : ℕ} {θ : Fin n → ℝ} (hθ : IsCircleAngleOrder θ) :
    StrictMono θ := by
  rw [isCircleAngleOrder_iff] at hθ; exact hθ.2.2.1

lemma IsCircleAngleOrder.last_eq {n : ℕ} {θ : Fin n → ℝ} (hθ : IsCircleAngleOrder θ) :
    θ ⟨n - 1, Nat.sub_lt hθ.n_pos one_pos⟩ = 2 * π := by
  rw [isCircleAngleOrder_iff] at hθ; exact hθ.2.2.2

lemma IsCircleAngleOrder.pos {n : ℕ} {θ : Fin n → ℝ} (hθ : IsCircleAngleOrder θ) (k : Fin n) :
    0 < θ k := by
  by_cases hk : k.val = 0
  · convert hθ.zero_pos using 1; exact congrArg θ (Fin.ext hk)
  · exact hθ.zero_pos.trans (hθ.strictMono (Nat.pos_of_ne_zero hk))

lemma IsCircleAngleOrder.le_two_pi {n : ℕ} {θ : Fin n → ℝ} (hθ : IsCircleAngleOrder θ)
    (k : Fin n) : θ k ≤ 2 * π := by
  have hle : k ≤ ⟨n - 1, Nat.sub_lt hθ.n_pos one_pos⟩ := by
    change k.val ≤ n - 1; have := k.isLt; omega
  exact (hθ.strictMono.monotone hle).trans_eq hθ.last_eq

lemma IsCircleAngleOrder.lt_two_pi_of_lt_last {n : ℕ} {θ : Fin n → ℝ} (hθ : IsCircleAngleOrder θ)
    {k : Fin n} (hk : k.val + 1 < n) : θ k < 2 * π := by
  have hlt : k < ⟨n - 1, Nat.sub_lt hθ.n_pos one_pos⟩ := by
    change k.val < n - 1; omega
  exact (hθ.strictMono hlt).trans_eq hθ.last_eq

lemma IsCircleAngleOrder.sub_pos_of_lt {n : ℕ} {θ : Fin n → ℝ} (hθ : IsCircleAngleOrder θ)
    {i j : Fin n} (hij : i < j) : 0 < θ j - θ i :=
  sub_pos.mpr (hθ.strictMono hij)

lemma IsCircleAngleOrder.sub_lt_two_pi_of_lt {n : ℕ} {θ : Fin n → ℝ} (hθ : IsCircleAngleOrder θ)
    {i j : Fin n} (_hij : i < j) : θ j - θ i < 2 * π := by
  linarith [hθ.pos i, hθ.le_two_pi j]

/-- Standard regular $n$-gon angles $\theta_k = 2\pi(k + 1)/n \in \mathcal{K}_0$. -/
noncomputable def regularAngle (n : ℕ) : Fin n → ℝ :=
  fun k ↦ 2 * π * ((k : ℝ) + 1) / n

lemma regularAngle_def (n : ℕ) (k : Fin n) :
    regularAngle n k = 2 * π * ((k : ℝ) + 1) / n := by rfl

@[simp, grind =]
lemma regularAngle_apply (n : ℕ) (k : Fin n) :
    regularAngle n k = 2 * π * ((k : ℝ) + 1) / n := by rfl

/-- For every $n \ge 1$, `regularAngle n` belongs to $\mathcal{K}_0$. -/
theorem regularAngle_isCircleAngleOrder {n : ℕ} (hn : 0 < n) :
    IsCircleAngleOrder (regularAngle n) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [isCircleAngleOrder_iff]
  refine ⟨hn, ?_, ?_, ?_⟩
  · simp only [regularAngle_apply, Nat.cast_zero, zero_add, mul_one]
    exact div_pos Real.two_pi_pos hnR
  · intro a b hab
    simp only [regularAngle_apply]
    have hlt : (a : ℝ) + 1 < (b : ℝ) + 1 := by
      have : (a : ℝ) < b := Nat.cast_lt.mpr hab
      linarith
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt Real.two_pi_pos) hnR
  · simp only [regularAngle_apply]
    have hlast : (((n - 1 : ℕ) : ℝ) + 1) = n := by
      have : (1 : ℕ) ≤ n := hn
      exact_mod_cast Nat.sub_add_cancel this
    rw [hlast, mul_div_cancel_right₀ _ hnR.ne']

/-- Unit-circle position $q_k(\theta) = (\cos \theta_k, \sin \theta_k) \in \mathbb{R}^2$. -/
noncomputable def circlePos {n : ℕ} (θ : Fin n → ℝ) (k : Fin n) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos (θ k), Real.sin (θ k)]

lemma circlePos_def {n : ℕ} (θ : Fin n → ℝ) (k : Fin n) :
    circlePos θ k = WithLp.toLp 2 ![Real.cos (θ k), Real.sin (θ k)] := by rfl

@[simp, grind =]
lemma circlePos_apply_zero {n : ℕ} (θ : Fin n → ℝ) (k : Fin n) :
    circlePos θ k 0 = Real.cos (θ k) := by rfl

@[simp, grind =]
lemma circlePos_apply_one {n : ℕ} (θ : Fin n → ℝ) (k : Fin n) :
    circlePos θ k 1 = Real.sin (θ k) := by rfl

/-- Unit tangent vector $(-\sin t, \cos t)$ at angle $t$. -/
noncomputable def circleTangent (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-Real.sin t, Real.cos t]

lemma circleTangent_def (t : ℝ) :
    circleTangent t = WithLp.toLp 2 ![-Real.sin t, Real.cos t] := by rfl

@[simp, grind =]
lemma circleTangent_apply_zero (t : ℝ) : circleTangent t 0 = -Real.sin t := by rfl

@[simp, grind =]
lemma circleTangent_apply_one (t : ℝ) : circleTangent t 1 = Real.cos t := by rfl

@[simp]
lemma circlePos_norm {n : ℕ} (θ : Fin n → ℝ) (k : Fin n) : ‖circlePos θ k‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [circlePos_def, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]

@[simp]
lemma circleTangent_norm (t : ℝ) : ‖circleTangent t‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [circleTangent_def, Fin.sum_univ_two, Real.sin_sq_add_cos_sq]

lemma circlePos_inner_self_tangent {n : ℕ} (θ : Fin n → ℝ) (k : Fin n) :
    ⟪circlePos θ k, circleTangent (θ k)⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Fin.isValue, RCLike.inner_apply, conj_trivial, circlePos_apply_zero,
    circlePos_apply_one, circleTangent_apply_zero, circleTangent_apply_one]
  ring

lemma circlePos_sub_inner_tangent {n : ℕ} (θ : Fin n → ℝ) (j k : Fin n) :
    ⟪circlePos θ j - circlePos θ k, circleTangent (θ k)⟫_ℝ = Real.sin (θ j - θ k) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Fin.isValue, PiLp.sub_apply, RCLike.inner_apply, conj_trivial, circlePos_apply_zero,
    circlePos_apply_one, circleTangent_apply_zero, circleTangent_apply_one, Real.sin_sub]
  ring

lemma circlePos_dist_sq_eq (a b : ℝ) :
    ‖WithLp.toLp 2 ![Real.cos a, Real.sin a] -
        WithLp.toLp 2 ![Real.cos b, Real.sin b]‖ ^ 2 =
      2 - 2 * Real.cos (a - b) := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Fin.isValue, PiLp.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  have hca := Real.cos_sq_add_sin_sq a
  have hcb := Real.cos_sq_add_sin_sq b
  rw [Real.cos_sub]
  linarith

lemma circlePos_dist_sq_eq_four_sin_sq {n : ℕ} (θ : Fin n → ℝ) (i j : Fin n) :
    ‖circlePos θ i - circlePos θ j‖ ^ 2 = 4 * Real.sin ((θ j - θ i) / 2) ^ 2 := by
  rw [circlePos_def, circlePos_def, circlePos_dist_sq_eq,
    show θ i - θ j = -(θ j - θ i) by ring, Real.cos_neg]
  have hcos : Real.cos (θ j - θ i) = 1 - 2 * Real.sin ((θ j - θ i) / 2) ^ 2 := by
    have h := Real.cos_two_mul ((θ j - θ i) / 2)
    have hsq := Real.cos_sq_add_sin_sq ((θ j - θ i) / 2)
    rw [show 2 * ((θ j - θ i) / 2) = θ j - θ i by ring] at h
    linarith
  rw [hcos]; ring

/-- Chord distance formula $r_{ij} = 2 \sin((\theta_j - \theta_i)/2)$ when $i < j$ and
$\theta \in \mathcal{K}_0$. -/
theorem circlePos_dist_eq_two_sin {n : ℕ} {θ : Fin n → ℝ} (hθ : IsCircleAngleOrder θ)
    {i j : Fin n} (hij : i < j) :
    ‖circlePos θ i - circlePos θ j‖ = 2 * Real.sin ((θ j - θ i) / 2) := by
  have hsin_pos : 0 < Real.sin ((θ j - θ i) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.sub_pos_of_lt hij])
      (by linarith [hθ.sub_lt_two_pi_of_lt hij])
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), circlePos_dist_sq_eq_four_sin_sq]
  ring

/-- Every ordered configuration $\theta \in \mathcal{K}_0$ produces collision-free planar
positions `circlePos θ`. -/
theorem IsCircleAngleOrder.isCollisionFree {n : ℕ} {θ : Fin n → ℝ} (hθ : IsCircleAngleOrder θ) :
    IsCollisionFree (circlePos θ) := by
  rw [isCollisionFree_iff]
  suffices hlt : ∀ {a b : Fin n}, a < b → circlePos θ a ≠ circlePos θ b by
    intro a b hab
    rcases lt_or_gt_of_ne hab with h | h
    exacts [hlt h, (hlt h).symm]
  intro a b hab heq
  have hd : ‖circlePos θ a - circlePos θ b‖ = 0 := by rw [heq, sub_self, norm_zero]
  have hpos : 0 < 2 * Real.sin ((θ b - θ a) / 2) :=
    mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.sub_pos_of_lt hab])
      (by linarith [hθ.sub_lt_two_pi_of_lt hab]))
  linarith [circlePos_dist_eq_two_sin hθ hab]

/-- Centered co-circular $\alpha$-power-law central configurations $\mathcal{CC}_0$: ordered
angles $\theta \in \mathcal{K}_0$ for which `circlePos θ` is a centered unit-circle
$\alpha$-power-law central configuration at the origin. -/
def IsCenteredCocircularCC {n : ℕ} (α : ℝ) (m : Fin n → ℝ) (θ : Fin n → ℝ) : Prop :=
  IsCircleAngleOrder θ ∧
    ∃ lam : ℝ, IsCenteredCosphericalPowerLawCentralConfigWith α m (circlePos θ) 0 1 lam

lemma isCenteredCocircularCC_def {n : ℕ} (α : ℝ) (m : Fin n → ℝ) (θ : Fin n → ℝ) :
    IsCenteredCocircularCC α m θ =
      (IsCircleAngleOrder θ ∧
        ∃ lam : ℝ, IsCenteredCosphericalPowerLawCentralConfigWith α m (circlePos θ) 0 1 lam) := by
  rfl

@[simp, grind =]
lemma isCenteredCocircularCC_iff {n : ℕ} {α : ℝ} {m : Fin n → ℝ} {θ : Fin n → ℝ} :
    IsCenteredCocircularCC α m θ ↔
      IsCircleAngleOrder θ ∧
        ∃ lam : ℝ, IsCenteredCosphericalPowerLawCentralConfigWith α m (circlePos θ) 0 1 lam := by
  rfl

/-- For $n \ge 3$ and $\theta \in \mathcal{K}_0$, `IsCenteredCocircularCC α m θ` is equivalent
to `Dynamics.IsCenteredCosphericalPowerLawCentralConfig α m (circlePos θ)`. -/
theorem isCenteredCocircularCC_iff_isCenteredCospherical {n : ℕ} (hn : 3 ≤ n) {α : ℝ}
    {m : Fin n → ℝ} {θ : Fin n → ℝ} :
    IsCenteredCocircularCC α m θ ↔
      IsCircleAngleOrder θ ∧ IsCenteredCosphericalPowerLawCentralConfig α m (circlePos θ) := by
  rw [isCenteredCocircularCC_iff, isCenteredCosphericalPowerLawCentralConfig_iff]
  constructor
  · rintro ⟨hθ, lam, h⟩
    exact ⟨hθ, 0, 1, lam, h⟩
  · rintro ⟨hθ, c₀, R, lam, h⟩
    refine ⟨hθ, lam, ?_⟩
    have hnorm : ∀ k, ‖circlePos θ k‖ = 1 := circlePos_norm θ
    have hd : ∀ k, ‖circlePos θ k - c₀‖ = R := fun k ↦ by
      simpa [dist_eq_norm] using h.dist_eq k
    have hc₀_orth : ∀ i j : Fin n, ⟪circlePos θ i - circlePos θ j, c₀⟫_ℝ = 0 := fun i j ↦ by
      have hi := congrArg (· ^ 2) (hd i)
      have hj := congrArg (· ^ 2) (hd j)
      rw [norm_sub_sq_real] at hi hj
      rw [hnorm i] at hi
      rw [hnorm j] at hj
      rw [inner_sub_left]
      linarith
    have haff : AffineIndependent ℝ (fun i : Fin 3 ↦ circlePos θ ⟨i.val, by omega⟩) := by
      rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0, Fintype.linearIndependent_iff]
      intro g hg j
      let p : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i ↦ circlePos θ ⟨i.val, by omega⟩
      have hcf := hθ.isCollisionFree
      have h10 : p 1 - p 0 ≠ 0 := sub_ne_zero.mpr (hcf.ne (by simp [Fin.ext_iff]))
      have h20 : p 2 - p 0 ≠ 0 := sub_ne_zero.mpr (hcf.ne (by simp [Fin.ext_iff]))
      have h21 : p 2 - p 1 ≠ 0 := sub_ne_zero.mpr (hcf.ne (by simp [Fin.ext_iff]))
      have hp_norm : ∀ i, ‖p i‖ = 1 := fun i ↦ hnorm _
      let g1 := g ⟨1, by decide⟩
      let g2 := g ⟨2, by decide⟩
      have hsum : g1 • (p 1 - p 0) + g2 • (p 2 - p 0) = 0 := by
        have huniv : (Finset.univ : Finset {j : Fin 3 // j ≠ 0}) =
            {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
        have h12 : (⟨1, by decide⟩ : {j : Fin 3 // j ≠ 0}) ≠ ⟨2, by decide⟩ := by decide
        simpa [huniv, Finset.sum_pair h12, g1, g2, vsub_eq_sub, p] using hg
      have hg1_zero : g1 = 0 := by
        by_contra hg1
        let t : ℝ := -g2 / g1
        have hp1 : p 1 = p 0 + t • (p 2 - p 0) := by
          have h1 : g1 • (p 1 - p 0) = (-g2) • (p 2 - p 0) := by
            linear_combination (norm := module) hsum
          have h2 : p 1 - p 0 = t • (p 2 - p 0) := by
            rw [← inv_smul_smul₀ hg1 (p 1 - p 0), h1, smul_smul, show g1⁻¹ * -g2 = t by ring]
          rw [← h2]; abel
        have hnorm2 : ‖p 2‖ ^ 2 = ‖p 0‖ ^ 2 + 2 * ⟪p 0, p 2 - p 0⟫_ℝ + ‖p 2 - p 0‖ ^ 2 := by
          nth_rw 1 [show p 2 = p 0 + (p 2 - p 0) by abel]; rw [norm_add_sq_real]
        have hinner : 2 * ⟪p 0, p 2 - p 0⟫_ℝ = -‖p 2 - p 0‖ ^ 2 := by
          rw [hp_norm 2, hp_norm 0] at hnorm2; linarith
        have hnorm1 : ‖p 1‖ ^ 2 = ‖p 0‖ ^ 2 + t * (t - 1) * ‖p 2 - p 0‖ ^ 2 := by
          rw [hp1, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
            mul_pow, sq_abs]
          linear_combination t * hinner
        rw [hp_norm 1, hp_norm 0] at hnorm1
        have htt : t * (t - 1) = 0 :=
          (mul_eq_zero.mp (by linarith)).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr h20))
        rcases mul_eq_zero.mp htt with ht0 | ht1
        exacts [h10 (by simp [hp1, ht0]), h21 (by simp [hp1, sub_eq_zero.mp ht1])]
      have hg2_zero : g2 = 0 := by
        rw [hg1_zero, zero_smul, zero_add] at hsum
        exact (smul_eq_zero.mp hsum).resolve_right h20
      rcases j with ⟨j, hj⟩; fin_cases j
      exacts [absurd rfl hj, hg1_zero, hg2_zero]
    have hspan : Submodule.span ℝ {circlePos θ ⟨1, by omega⟩ - circlePos θ ⟨0, by omega⟩,
        circlePos θ ⟨2, by omega⟩ - circlePos θ ⟨0, by omega⟩} = ⊤ := by
      have hli : LinearIndependent ℝ ![circlePos θ ⟨1, by omega⟩ - circlePos θ ⟨0, by omega⟩,
          circlePos θ ⟨2, by omega⟩ - circlePos θ ⟨0, by omega⟩] := by
        have hli' := (affineIndependent_iff_linearIndependent_vsub ℝ
          (fun i : Fin 3 ↦ circlePos θ ⟨i.val, by omega⟩) 0).mp haff
        rw [Fintype.linearIndependent_iff] at hli' ⊢
        intro g hg i
        let g' : {x : Fin 3 // x ≠ 0} → ℝ := fun x ↦ if x.1 = 1 then g 0 else g 1
        have hg' : ∑ x : {x : Fin 3 // x ≠ 0}, g' x •
            (circlePos θ ⟨x.1.val, by omega⟩ -ᵥ circlePos θ ⟨0, by omega⟩) = 0 := by
          have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
              {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
          have h12 : (⟨1, by decide⟩ : {x : Fin 3 // x ≠ 0}) ≠ ⟨2, by decide⟩ := by decide
          simpa [huniv, Finset.sum_pair h12, g', vsub_eq_sub, Fin.sum_univ_two] using hg
        have hzero := hli' g' hg'
        fin_cases i
        · simpa [g'] using hzero ⟨1, by decide⟩
        · simpa [g'] using hzero ⟨2, by decide⟩
      refine Submodule.eq_top_of_finrank_eq ?_
      have hset : Set.range ![circlePos θ ⟨1, by omega⟩ - circlePos θ ⟨0, by omega⟩,
          circlePos θ ⟨2, by omega⟩ - circlePos θ ⟨0, by omega⟩] =
          {circlePos θ ⟨1, by omega⟩ - circlePos θ ⟨0, by omega⟩,
            circlePos θ ⟨2, by omega⟩ - circlePos θ ⟨0, by omega⟩} := by
        ext x; simp [or_comm]
      rw [finrank_euclideanSpace_fin, ← hset]
      exact (finrank_span_eq_card hli).trans (Fintype.card_fin 2)
    have hc₀_zero : c₀ = 0 := by
      have hmem : c₀ ∈ Submodule.span ℝ {circlePos θ ⟨1, by omega⟩ - circlePos θ ⟨0, by omega⟩,
          circlePos θ ⟨2, by omega⟩ - circlePos θ ⟨0, by omega⟩} := by
        rw [hspan]; trivial
      have horth : ⟪c₀, c₀⟫_ℝ = 0 := by
        refine Submodule.span_induction (p := fun y _ ↦ ⟪y, c₀⟫_ℝ = 0)
          (fun y hy ↦ ?_) (inner_zero_left _)
          (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
          (fun a x _ hx ↦ by rw [real_inner_smul_left, hx, mul_zero]) hmem
        rcases hy with rfl | rfl
        exacts [hc₀_orth ⟨1, by omega⟩ ⟨0, by omega⟩, hc₀_orth ⟨2, by omega⟩ ⟨0, by omega⟩]
      exact inner_self_eq_zero.mp horth
    have hR_one : R = 1 := by
      have h0 := hd ⟨0, by omega⟩
      rw [hc₀_zero, sub_zero, hnorm] at h0
      exact h0.symm
    simpa [hc₀_zero, hR_one] using h

/-- At $\alpha = 1$, `IsCenteredCocircularCC 1 m θ` recovers `Dynamics.IsCentralConfig` and
`Dynamics.NBodyGeometry.IsCocircularCenteredAtCircleCenter`. -/
theorem isCenteredCocircularCC_one_imp {n : ℕ} {m : Fin n → ℝ}
    {θ : Fin n → ℝ} (hcc : IsCenteredCocircularCC 1 m θ) :
    IsCentralConfig m (circlePos θ) ∧ IsCocircularCenteredAtCircleCenter m (circlePos θ) := by
  rw [isCenteredCocircularCC_iff] at hcc
  rcases hcc with ⟨hθ, lam, h⟩
  refine ⟨?_, ?_⟩
  · exact isCentralConfig_iff.mpr ⟨lam, isPowerLawCentralConfigWith_one_iff.mp
      h.isPowerLawCentralConfigWith⟩
  · refine isCocircularCenteredAtCircleCenter_iff.mpr
      ⟨hθ.isCollisionFree, 1, zero_lt_one, fun k ↦ ?_⟩
    rw [h.barycenter_eq]
    exact h.dist_eq k

end CircleOrder

/-! ### Planar normalization and angle sorting -/

section PlanarNormalization

private noncomputable def circleAngle (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let a := Complex.arg ⟨x 0, x 1⟩
  if a ≤ 0 then a + 2 * π else a

private lemma circleAngle_pos (x : EuclideanSpace ℝ (Fin 2)) : 0 < circleAngle x := by
  dsimp [circleAngle]
  split_ifs with h
  · linarith [Complex.neg_pi_lt_arg ⟨x 0, x 1⟩, Real.pi_pos]
  · exact lt_of_not_ge h

private lemma circleAngle_le_two_pi (x : EuclideanSpace ℝ (Fin 2)) : circleAngle x ≤ 2 * π := by
  dsimp [circleAngle]
  split_ifs with h
  · linarith
  · linarith [Complex.arg_le_pi ⟨x 0, x 1⟩, Real.pi_pos]

private lemma circlePos_circleAngle_eq_self {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ = 1) :
    WithLp.toLp 2 ![Real.cos (circleAngle x), Real.sin (circleAngle x)] = x := by
  let z : ℂ := ⟨x 0, x 1⟩
  have hz_norm : ‖z‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    have hxsq : x 0 ^ 2 + x 1 ^ 2 = 1 := by
      have h := congrArg (· ^ 2) hx
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
      simpa [Real.norm_eq_abs, sq_abs] using h
    rw [hxsq, Real.sqrt_one]
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz_norm]; exact one_ne_zero)
  have hcos : Real.cos (Complex.arg z) = x 0 := by
    simpa [z, hz_norm] using Complex.cos_arg hz_ne
  have hsin : Real.sin (Complex.arg z) = x 1 := by
    simpa [z, hz_norm] using Complex.sin_arg (x := z)
  ext j; fin_cases j
  · dsimp [circleAngle]
    split_ifs
    · rw [Real.cos_add_two_pi]; exact hcos
    · exact hcos
  · dsimp [circleAngle]
    split_ifs
    · rw [Real.sin_add_two_pi]; exact hsin
    · exact hsin

/-- Linear isometry on $\mathbb{R}^2$ rotating angles by `φ`. -/
noncomputable def planeRot (φ : ℝ) : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap :=
        { toFun := fun v ↦ WithLp.toLp 2
            ![Real.cos φ * v 0 - Real.sin φ * v 1, Real.sin φ * v 0 + Real.cos φ * v 1]
          map_add' := fun u v ↦ by
            ext j; fin_cases j <;> simp <;> ring
          map_smul' := fun c v ↦ by
            ext j; fin_cases j <;> simp <;> ring }
      norm_map' := fun v ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [Fin.isValue, Real.norm_eq_abs, sq_abs]
        have hcs := Real.cos_sq_add_sin_sq φ
        calc (Real.cos φ * v 0 - Real.sin φ * v 1) ^ 2 +
              (Real.sin φ * v 0 + Real.cos φ * v 1) ^ 2
            = (Real.cos φ ^ 2 + Real.sin φ ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by ring
          _ = v 0 ^ 2 + v 1 ^ 2 := by rw [hcs, one_mul] }
    (LinearMap.surjective_of_injective (by
      intro u v huv
      have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) huv
      have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) huv
      dsimp at h0 h1
      have hcs := Real.cos_sq_add_sin_sq φ
      ext j; fin_cases j
      · calc u 0 = Real.cos φ * (Real.cos φ * u 0 - Real.sin φ * u 1) +
                Real.sin φ * (Real.sin φ * u 0 + Real.cos φ * u 1) := by
              rw [show Real.cos φ * (Real.cos φ * u 0 - Real.sin φ * u 1) +
                Real.sin φ * (Real.sin φ * u 0 + Real.cos φ * u 1) =
                (Real.cos φ ^ 2 + Real.sin φ ^ 2) * u 0 by ring, hcs, one_mul]
          _ = Real.cos φ * (Real.cos φ * v 0 - Real.sin φ * v 1) +
                Real.sin φ * (Real.sin φ * v 0 + Real.cos φ * v 1) := by rw [h0, h1]
          _ = v 0 := by
              rw [show Real.cos φ * (Real.cos φ * v 0 - Real.sin φ * v 1) +
                Real.sin φ * (Real.sin φ * v 0 + Real.cos φ * v 1) =
                (Real.cos φ ^ 2 + Real.sin φ ^ 2) * v 0 by ring, hcs, one_mul]
      · calc u 1 = -Real.sin φ * (Real.cos φ * u 0 - Real.sin φ * u 1) +
                Real.cos φ * (Real.sin φ * u 0 + Real.cos φ * u 1) := by
              rw [show -Real.sin φ * (Real.cos φ * u 0 - Real.sin φ * u 1) +
                Real.cos φ * (Real.sin φ * u 0 + Real.cos φ * u 1) =
                (Real.cos φ ^ 2 + Real.sin φ ^ 2) * u 1 by ring, hcs, one_mul]
          _ = -Real.sin φ * (Real.cos φ * v 0 - Real.sin φ * v 1) +
                Real.cos φ * (Real.sin φ * v 0 + Real.cos φ * v 1) := by rw [h0, h1]
          _ = v 1 := by
              rw [show -Real.sin φ * (Real.cos φ * v 0 - Real.sin φ * v 1) +
                Real.cos φ * (Real.sin φ * v 0 + Real.cos φ * v 1) =
                (Real.cos φ ^ 2 + Real.sin φ ^ 2) * v 1 by ring, hcs, one_mul]))

lemma planeRot_circlePos (φ t : ℝ) :
    planeRot φ (WithLp.toLp 2 ![Real.cos t, Real.sin t]) =
      WithLp.toLp 2 ![Real.cos (t + φ), Real.sin (t + φ)] := by
  ext j; fin_cases j
  · change Real.cos φ * Real.cos t - Real.sin φ * Real.sin t = Real.cos (t + φ)
    rw [Real.cos_add]; ring
  · change Real.sin φ * Real.cos t + Real.cos φ * Real.sin t = Real.sin (t + φ)
    rw [Real.sin_add]; ring

/-- Planar reflection across the horizontal axis $(x, y) \mapsto (x, -y)$. -/
noncomputable def planeReflX : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap :=
        { toFun := fun v ↦ WithLp.toLp 2 ![v 0, -v 1]
          map_add' := fun u v ↦ by ext j; fin_cases j <;> simp; ring
          map_smul' := fun c v ↦ by ext j; fin_cases j <;> simp }
      norm_map' := fun v ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        simp }
    (LinearMap.surjective_of_injective (by
      intro u v huv
      ext j; fin_cases j
      · simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) huv
      · have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) huv
        dsimp at h1
        exact neg_inj.mp h1))

lemma planeReflX_circlePos (t : ℝ) :
    planeReflX (WithLp.toLp 2 ![Real.cos t, Real.sin t]) =
      WithLp.toLp 2 ![Real.cos (2 * π - t), Real.sin (2 * π - t)] := by
  ext j; fin_cases j
  · change Real.cos t = Real.cos (2 * π - t); rw [Real.cos_two_pi_sub]
  · change -Real.sin t = Real.sin (2 * π - t); rw [Real.sin_two_pi_sub]

/-- Every centered cospherical $\alpha$-power-law central configuration $q : \mathrm{Fin}\, n \to
\mathbb{R}^2$ ($n \ge 2$) normalizes by translation, positive scaling, rotation, and a vertex
permutation $\sigma$ to an ordered unit-circle configuration $(m \circ \sigma, \theta) \in
\mathcal{CC}_0$. -/
theorem exists_perm_angleOrder_of_isCenteredCospherical {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    {m : Fin n → ℝ} {q : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hq : IsCenteredCosphericalPowerLawCentralConfig α m q) :
    ∃ (σ : Equiv.Perm (Fin n)) (θ : Fin n → ℝ), IsCenteredCocircularCC α (m ∘ σ) θ := by
  classical
  rw [isCenteredCosphericalPowerLawCentralConfig_iff] at hq
  rcases hq with ⟨c₀, R, lam, h⟩
  have h1 := h.inv_smul_sub
  let u : Fin n → EuclideanSpace ℝ (Fin 2) := fun k ↦ R⁻¹ • (q k - c₀)
  have hu_norm : ∀ k, ‖u k‖ = 1 := fun k ↦ by simpa [dist_zero_right] using h1.dist_eq k
  have hu_cf : IsCollisionFree u := h1.isCollisionFree
  let ang : Fin n → ℝ := fun k ↦ circleAngle (u k)
  have hang_inj : Function.Injective ang := by
    intro a b hab
    by_contra hne
    apply hu_cf.ne hne
    have hab' : circleAngle (u a) = circleAngle (u b) := hab
    rw [← circlePos_circleAngle_eq_self (hu_norm a), ← circlePos_circleAngle_eq_self (hu_norm b),
      hab']
  let S : Finset ℝ := Finset.univ.image ang
  have hScard : S.card = n := (Finset.card_image_of_injective Finset.univ hang_inj).trans
    (Fintype.card_fin n)
  let eFin : Fin n ≃o S := S.orderIsoOfFin hScard
  have heFin_mem : ∀ i : Fin n, (eFin i : ℝ) ∈ S := fun i ↦ (eFin i).2
  let equivIdx : Fin n ≃ Fin n :=
    Equiv.ofBijective (fun i ↦ Classical.choose (Finset.mem_image.mp (heFin_mem i)))
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j hij ↦ by
        have hi := (Classical.choose_spec (Finset.mem_image.mp (heFin_mem i))).2
        have hj := (Classical.choose_spec (Finset.mem_image.mp (heFin_mem j))).2
        have hch : Classical.choose (Finset.mem_image.mp (heFin_mem i)) =
            Classical.choose (Finset.mem_image.mp (heFin_mem j)) := hij
        have hval : (eFin i : ℝ) = (eFin j : ℝ) := by rw [← hi, hch, hj]
        exact eFin.injective (Subtype.ext hval), rfl⟩)
  have hequiv_ang : ∀ i, ang (equivIdx i) = (eFin i : ℝ) := fun i ↦
    (Classical.choose_spec (Finset.mem_image.mp (heFin_mem i))).2
  let lastIdx : Fin n := ⟨n - 1, by omega⟩
  let φ : ℝ := (eFin lastIdx : ℝ)
  let θ : Fin n → ℝ := fun i ↦
    if i.val + 1 < n then (eFin i : ℝ) - φ + 2 * π else 2 * π
  have hθ_ord : IsCircleAngleOrder θ := by
    have hn0 : 0 < n := by omega
    rw [isCircleAngleOrder_iff]
    refine ⟨hn0, ?_, ?_, ?_⟩
    · dsimp [θ]
      split_ifs with hlt
      · have h0 : 0 < (eFin ⟨0, hn0⟩ : ℝ) := by
          rw [← hequiv_ang]; exact circleAngle_pos _
        have hle : φ ≤ 2 * π := by
          dsimp [φ]; rw [← hequiv_ang]; exact circleAngle_le_two_pi _
        linarith
      · exact Real.two_pi_pos
    · intro a b hab
      by_cases hb : b.val + 1 < n
      · have ha : a.val + 1 < n := by omega
        dsimp only [θ]; simp only [ha, hb, ↓reduceIte]
        have hlt : (eFin a : ℝ) < (eFin b : ℝ) := eFin.strictMono hab
        linarith
      · have hb_lt : b.val < n := b.isLt
        have hab_val : a.val < b.val := hab
        have hbv : b.val = n - 1 := by omega
        have hbn : b = lastIdx := Fin.ext hbv
        have ha : a.val + 1 < n := by omega
        dsimp only [θ]; simp only [ha, hb, ↓reduceIte]
        have hlt : (eFin a : ℝ) < φ := eFin.strictMono (by rw [← hbn]; exact hab)
        linarith
    · dsimp [θ]
      have hlast : ¬ (n - 1 + 1 < n) := by omega
      change (if (⟨n - 1, Nat.sub_lt hn0 one_pos⟩ : Fin n).val + 1 < n then _ else _) = _
      simp [hlast]
  have hcircle : circlePos θ = (planeRot (-φ)).toLinearIsometry ∘ u ∘ equivIdx := by
    funext i
    have hi_pos : u (equivIdx i) =
        WithLp.toLp 2 ![Real.cos (eFin i : ℝ), Real.sin (eFin i : ℝ)] := by
      rw [← hequiv_ang]
      exact (circlePos_circleAngle_eq_self (hu_norm (equivIdx i))).symm
    have hpt : circlePos θ i = planeRot (-φ) (u (equivIdx i)) := by
      rw [circlePos_def, hi_pos, planeRot_circlePos]
      dsimp only [θ]
      split_ifs with hi
      · have heq : (eFin i : ℝ) - φ + 2 * π = (eFin i : ℝ) + -φ + 2 * π := by ring
        rw [heq, Real.cos_add_two_pi, Real.sin_add_two_pi]
      · have hilt := i.isLt
        have hil : i = lastIdx := Fin.ext (by change i.val = n - 1; omega)
        have heq : (eFin i : ℝ) + -φ = 0 := by rw [hil]; dsimp [φ]; ring
        rw [Real.cos_two_pi, Real.sin_two_pi, heq, Real.cos_zero, Real.sin_zero]
    exact hpt
  refine ⟨equivIdx, θ, ?_⟩
  rw [isCenteredCocircularCC_iff]
  refine ⟨hθ_ord, R ^ (α + 2) * lam, ?_⟩
  rw [hcircle]
  have hcomp := (isCenteredCosphericalPowerLawCentralConfigWith_comp_equiv_iff
    (α := α) (m := m) (q := u) (c₀ := 0) (R := 1) (lam := R ^ (α + 2) * lam) equivIdx).mpr h1
  have hiso := (isCenteredCosphericalPowerLawCentralConfigWith_comp_linearIsometry_iff
    (planeRot (-φ)).toLinearIsometry (α := α) (m := m ∘ equivIdx) (q := u ∘ equivIdx)
    (c₀ := 0) (R := 1) (lam := R ^ (α + 2) * lam)).mpr hcomp
  simpa using hiso

end PlanarNormalization

/-! ### Cors–Hall–Roberts equations (`eq:cce2`) -/

section CorsHallRobertsEq

lemma hasDerivAt_powerLawPotential_circlePos_update {n : ℕ} {α : ℝ} (m : Fin n → ℝ)
    {θ : Fin n → ℝ} (hθ : IsCircleAngleOrder θ) (k : Fin n) :
    HasDerivAt (fun t ↦ powerLawPotential α m (circlePos (Function.update θ k t)))
      (α * m k * ∑ j ∈ Finset.univ.erase k,
        m j * Real.sin (θ j - θ k) / ‖circlePos θ j - circlePos θ k‖ ^ (α + 2))
      (θ k) := by
  let pairs := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
  have hfun : (fun t ↦ powerLawPotential α m (circlePos (Function.update θ k t))) =
      fun t ↦ ∑ p ∈ pairs, m p.1 * m p.2 *
        (2 - 2 * Real.cos (Function.update θ k t p.1 - Function.update θ k t p.2)) ^ (-α / 2) := by
    ext t
    rw [powerLawPotential_def]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hnorm_sq : ‖circlePos (Function.update θ k t) p.1 -
        circlePos (Function.update θ k t) p.2‖ ^ 2 =
        2 - 2 * Real.cos (Function.update θ k t p.1 - Function.update θ k t p.2) := by
      simpa [circlePos_def] using circlePos_dist_sq_eq _ _
    have hnn : 0 ≤ ‖circlePos (Function.update θ k t) p.1 -
        circlePos (Function.update θ k t) p.2‖ := norm_nonneg _
    rw [div_eq_mul_inv, ← Real.rpow_neg hnn]
    congr 1
    calc ‖circlePos (Function.update θ k t) p.1 - circlePos (Function.update θ k t) p.2‖ ^ (-α)
        = (‖circlePos (Function.update θ k t) p.1 -
              circlePos (Function.update θ k t) p.2‖ ^ ((2 : ℕ) : ℝ)) ^ (-α / 2) := by
            rw [← Real.rpow_mul hnn]; congr 1; ring
      _ = (2 - 2 * Real.cos (Function.update θ k t p.1 - Function.update θ k t p.2)) ^
            (-α / 2) := by
            rw [Real.rpow_natCast, hnorm_sq]
  have hd_pair : ∀ p ∈ pairs, HasDerivAt
      (fun t ↦ m p.1 * m p.2 *
        (2 - 2 * Real.cos (Function.update θ k t p.1 - Function.update θ k t p.2)) ^ (-α / 2))
      (if p.1 = k then α * m k * (m p.2 * Real.sin (θ p.2 - θ k) /
          ‖circlePos θ p.2 - circlePos θ k‖ ^ (α + 2))
        else if p.2 = k then α * m k * (m p.1 * Real.sin (θ p.1 - θ k) /
          ‖circlePos θ p.1 - circlePos θ k‖ ^ (α + 2))
        else 0)
      (θ k) := by
    intro p hp
    simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    by_cases h1 : p.1 = k
    · subst h1
      have h2ne : p.2 ≠ p.1 := ne_of_gt hp
      have hcf := hθ.isCollisionFree
      have hdist_pos : 0 < ‖circlePos θ p.1 - circlePos θ p.2‖ := hcf.norm_sub_pos hp.ne
      have hbase_pos : 0 < 2 - 2 * Real.cos (θ p.1 - θ p.2) := by
        rw [← circlePos_dist_sq_eq]; exact sq_pos_of_pos hdist_pos
      have hlin : HasDerivAt (fun t ↦ t - θ p.2) 1 (θ p.1) := (hasDerivAt_id _).sub_const _
      have hcos : HasDerivAt (fun t ↦ 2 - 2 * Real.cos (t - θ p.2))
          (2 * Real.sin (θ p.1 - θ p.2)) (θ p.1) := by
        have hd := ((hlin.cos).const_mul 2).const_sub 2
        convert hd using 1; ring
      have hrpow := hcos.rpow_const (p := -α / 2) (Or.inl hbase_pos.ne')
      have hfull := hrpow.const_mul (m p.1 * m p.2)
      refine hfull.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
      · simp [h2ne]
      · simp only [↓reduceIte]
        have hr_sq : 2 - 2 * Real.cos (θ p.1 - θ p.2) =
            ‖circlePos θ p.2 - circlePos θ p.1‖ ^ 2 := by
          rw [norm_sub_rev]
          simpa [circlePos_def] using (circlePos_dist_sq_eq (θ p.1) (θ p.2)).symm
        have hr_pos : 0 < ‖circlePos θ p.2 - circlePos θ p.1‖ := hcf.norm_sub_pos h2ne
        rw [hr_sq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hr_pos.le,
          show ((2 : ℕ) : ℝ) * (-α / 2 - 1) = -(α + 2) by norm_num; ring,
          Real.rpow_neg hr_pos.le,
          show θ p.1 - θ p.2 = -(θ p.2 - θ p.1) by ring, Real.sin_neg]
        ring
    · by_cases h2 : p.2 = k
      · subst h2
        have h1ne : p.1 ≠ p.2 := ne_of_lt hp
        have hcf := hθ.isCollisionFree
        have hdist_pos : 0 < ‖circlePos θ p.1 - circlePos θ p.2‖ := hcf.norm_sub_pos h1ne
        have hbase_pos : 0 < 2 - 2 * Real.cos (θ p.1 - θ p.2) := by
          rw [← circlePos_dist_sq_eq]; exact sq_pos_of_pos hdist_pos
        have hlin : HasDerivAt (fun t ↦ θ p.1 - t) (-1) (θ p.2) :=
          (hasDerivAt_id _).const_sub _
        have hcos : HasDerivAt (fun t ↦ 2 - 2 * Real.cos (θ p.1 - t))
            (-2 * Real.sin (θ p.1 - θ p.2)) (θ p.2) := by
          have hd := ((hlin.cos).const_mul 2).const_sub 2
          convert hd using 1; ring
        have hrpow := hcos.rpow_const (p := -α / 2) (Or.inl hbase_pos.ne')
        have hfull := hrpow.const_mul (m p.1 * m p.2)
        refine (hfull.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
        · simp [h1ne]
        · simp only [h1, ↓reduceIte]
          have hr_sq : 2 - 2 * Real.cos (θ p.1 - θ p.2) =
              ‖circlePos θ p.1 - circlePos θ p.2‖ ^ 2 := by
            simpa [circlePos_def] using (circlePos_dist_sq_eq (θ p.1) (θ p.2)).symm
          rw [hr_sq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hdist_pos.le,
            show ((2 : ℕ) : ℝ) * (-α / 2 - 1) = -(α + 2) by norm_num; ring,
            Real.rpow_neg hdist_pos.le]
          ring
      · simp only [h1, h2, ↓reduceIte]
        have hconst : (fun t ↦ m p.1 * m p.2 *
            (2 - 2 * Real.cos (Function.update θ k t p.1 - Function.update θ k t p.2)) ^
              (-α / 2)) =
            fun _ ↦ m p.1 * m p.2 * (2 - 2 * Real.cos (θ p.1 - θ p.2)) ^ (-α / 2) := by
          ext t; simp [h1, h2]
        rw [hconst]
        exact hasDerivAt_const _ _
  have hsum := HasDerivAt.fun_sum hd_pair
  rw [← hfun] at hsum
  refine hsum.congr_deriv ?_
  let f : Fin n → ℝ := fun j ↦
    α * m k * (m j * Real.sin (θ j - θ k) / ‖circlePos θ j - circlePos θ k‖ ^ (α + 2))
  have hsplit : (∑ p ∈ pairs, if p.1 = k then f p.2 else if p.2 = k then f p.1 else 0) =
      ∑ j ∈ Finset.univ.erase k, f j := by
    have h_gt : (∑ p ∈ pairs, if p.1 = k then f p.2 else 0) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k < j), f j := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij' (fun p _ ↦ p.2) (fun j _ ↦ (k, j)) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        rw [← hp.2]; exact hp.1
      · intro j hj
        simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact ⟨hj, trivial⟩
      · intro p hp
        simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact Prod.ext hp.2.symm rfl
      · intro _ _; rfl
      · intro _ _; rfl
    have h_lt : (∑ p ∈ pairs, if p.2 = k then f p.1 else 0) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < k), f j := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij' (fun p _ ↦ p.1) (fun j _ ↦ (j, k)) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        rw [← hp.2]; exact hp.1
      · intro j hj
        simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact ⟨hj, trivial⟩
      · intro p hp
        simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact Prod.ext rfl hp.2.symm
      · intro _ _; rfl
      · intro _ _; rfl
    have hadd : (∑ p ∈ pairs, if p.1 = k then f p.2 else if p.2 = k then f p.1 else 0) =
        (∑ p ∈ pairs, if p.1 = k then f p.2 else 0) +
          (∑ p ∈ pairs, if p.2 = k then f p.1 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      split_ifs with h1 h2
      · subst h1; exact absurd h2 hp.ne'
      · ring
      · ring
      · ring
    rw [hadd, h_gt, h_lt, ← Finset.sum_disjUnion (Finset.disjoint_filter.mpr
      fun j _ hkj hjk ↦ lt_asymm hkj hjk)]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j
    simp only [Finset.disjUnion_eq_union, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_erase, and_true]
    exact ⟨fun h ↦ h.elim ne_of_gt ne_of_lt, fun h ↦ lt_or_gt_of_ne h |>.symm⟩
  rw [hsplit, ← Finset.mul_sum]

/-- Explicit formula for $\frac{\partial U_\alpha}{\partial \theta_k}(m, \theta)$ on
$\mathcal{K}_0$. -/
theorem deriv_powerLawPotential_circlePos_update {n : ℕ} {α : ℝ} (m : Fin n → ℝ)
    {θ : Fin n → ℝ} (hθ : IsCircleAngleOrder θ) (k : Fin n) :
    deriv (fun t ↦ powerLawPotential α m (circlePos (Function.update θ k t))) (θ k) =
      α * m k * ∑ j ∈ Finset.univ.erase k,
        m j * Real.sin (θ j - θ k) / ‖circlePos θ j - circlePos θ k‖ ^ (α + 2) :=
  (hasDerivAt_powerLawPotential_circlePos_update m hθ k).deriv

private lemma eq_zero_of_inner_circlePos_and_tangent {n : ℕ} {θ : Fin n → ℝ} (k : Fin n)
    {v : EuclideanSpace ℝ (Fin 2)}
    (hr : ⟪v, circlePos θ k⟫_ℝ = 0) (ht : ⟪v, circleTangent (θ k)⟫_ℝ = 0) : v = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two] at hr ht
  simp only [Fin.isValue, RCLike.inner_apply, conj_trivial, circlePos_apply_zero,
    circlePos_apply_one, circleTangent_apply_zero, circleTangent_apply_one] at hr ht
  have hcs := Real.cos_sq_add_sin_sq (θ k)
  ext j; fin_cases j
  · change v 0 = 0
    calc v 0 = Real.cos (θ k) * (Real.cos (θ k) * v 0 + Real.sin (θ k) * v 1) -
            Real.sin (θ k) * (-Real.sin (θ k) * v 0 + Real.cos (θ k) * v 1) := by
          rw [show Real.cos (θ k) * (Real.cos (θ k) * v 0 + Real.sin (θ k) * v 1) -
            Real.sin (θ k) * (-Real.sin (θ k) * v 0 + Real.cos (θ k) * v 1) =
            (Real.cos (θ k) ^ 2 + Real.sin (θ k) ^ 2) * v 0 by ring, hcs, one_mul]
      _ = 0 := by rw [hr, ht]; ring
  · change v 1 = 0
    calc v 1 = Real.sin (θ k) * (Real.cos (θ k) * v 0 + Real.sin (θ k) * v 1) +
            Real.cos (θ k) * (-Real.sin (θ k) * v 0 + Real.cos (θ k) * v 1) := by
          rw [show Real.sin (θ k) * (Real.cos (θ k) * v 0 + Real.sin (θ k) * v 1) +
            Real.cos (θ k) * (-Real.sin (θ k) * v 0 + Real.cos (θ k) * v 1) =
            (Real.cos (θ k) ^ 2 + Real.sin (θ k) ^ 2) * v 1 by ring, hcs, one_mul]
      _ = 0 := by rw [hr, ht]; ring

/-- **Cors–Hall–Roberts characterization (`eq:cce2`)**: for $\alpha > 0$, $n \ge 2$, positive
masses $m$, and $\theta \in \mathcal{K}_0$, $(m, \theta) \in \mathcal{CC}_0$ with multiplier
$\lambda$ if and only if $\partial_{\theta_k} U_\alpha(m, \theta) = 0$ and
$\sum_{j \ne k} m_j / r_{jk}^\alpha = 2\lambda / \alpha$ for all $k$. -/
theorem isCenteredCosphericalWith_circlePos_iff_deriv_and_radialSum {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ} (hα : 0 < α) {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) {θ : Fin n → ℝ}
    (hθ : IsCircleAngleOrder θ) {lam : ℝ} :
    IsCenteredCosphericalPowerLawCentralConfigWith α m (circlePos θ) 0 1 lam ↔
      (∀ k, deriv (fun t ↦ powerLawPotential α m (circlePos (Function.update θ k t)))
          (θ k) = 0) ∧
        ∀ k, ∑ j ∈ Finset.univ.erase k, m j / ‖circlePos θ j - circlePos θ k‖ ^ α =
          2 * lam / α := by
  rw [isCenteredCosphericalPowerLawCentralConfigWith_zero_one_iff hα hn hm (circlePos_norm θ)]
  rw [and_iff_right hθ.isCollisionFree]
  refine ⟨fun h ↦ ⟨fun k ↦ ?_, fun k ↦ ?_⟩, fun ⟨hder, hrad⟩ k ↦ ?_⟩
  · rw [deriv_powerLawPotential_circlePos_update m hθ k]
    have htang := congrArg (fun w ↦ ⟪w, circleTangent (θ k)⟫_ℝ) (h k)
    simp only [inner_zero_left, inner_add_left, sum_inner, real_inner_smul_left,
      circlePos_inner_self_tangent, mul_zero, add_zero] at htang
    have hsum : (∑ j ∈ Finset.univ.erase k,
        m j * Real.sin (θ j - θ k) / ‖circlePos θ j - circlePos θ k‖ ^ (α + 2)) = 0 := by
      refine htang.symm.trans (Finset.sum_congr rfl fun j _ ↦ ?_) |>.symm
      rw [circlePos_sub_inner_tangent]; ring
    rw [hsum, mul_zero]
  · exact sum_div_rpow_eq_two_mul_div_of_unit_sphere hθ.isCollisionFree (circlePos_norm θ) k
      (h k)
  · refine eq_zero_of_inner_circlePos_and_tangent (θ := θ) k ?_ ?_
    · simp only [inner_add_left, sum_inner, real_inner_smul_left,
        real_inner_self_eq_norm_sq, circlePos_norm, one_pow, mul_one]
      have hsum_rad : (∑ j ∈ Finset.univ.erase k,
          (m j / ‖circlePos θ j - circlePos θ k‖ ^ (α + 2)) *
            ⟪circlePos θ j - circlePos θ k, circlePos θ k⟫_ℝ) =
          -(1 / 2) * ∑ j ∈ Finset.univ.erase k,
            m j / ‖circlePos θ j - circlePos θ k‖ ^ α := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hd_pos : 0 < ‖circlePos θ j - circlePos θ k‖ :=
          hθ.isCollisionFree.norm_sub_pos (Finset.ne_of_mem_erase hj)
        have hd_sq_ne : ‖circlePos θ j - circlePos θ k‖ ^ 2 ≠ 0 := pow_ne_zero 2 hd_pos.ne'
        have hrpow : ‖circlePos θ j - circlePos θ k‖ ^ (α + 2) =
            ‖circlePos θ j - circlePos θ k‖ ^ α * ‖circlePos θ j - circlePos θ k‖ ^ 2 := by
          rw [Real.rpow_add hd_pos, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [inner_sub_unit_right (circlePos_norm θ k) (circlePos_norm θ j), hrpow]
        calc (m j / (‖circlePos θ j - circlePos θ k‖ ^ α *
                ‖circlePos θ j - circlePos θ k‖ ^ 2)) *
              (-(‖circlePos θ j - circlePos θ k‖ ^ 2 / 2))
            = -(1 / 2) * ((m j / ‖circlePos θ j - circlePos θ k‖ ^ α) /
                ‖circlePos θ j - circlePos θ k‖ ^ 2 *
                ‖circlePos θ j - circlePos θ k‖ ^ 2) := by ring
          _ = -(1 / 2) * (m j / ‖circlePos θ j - circlePos θ k‖ ^ α) := by
                rw [div_mul_cancel₀ _ hd_sq_ne]
      rw [hsum_rad, hrad k]; ring
    · have hk := hder k
      rw [deriv_powerLawPotential_circlePos_update m hθ k] at hk
      have hsum_zero : (∑ j ∈ Finset.univ.erase k,
          m j * Real.sin (θ j - θ k) / ‖circlePos θ j - circlePos θ k‖ ^ (α + 2)) = 0 :=
        (mul_eq_zero.mp hk).resolve_left (mul_pos hα (hm k)).ne'
      simp only [inner_add_left, sum_inner, real_inner_smul_left,
        circlePos_inner_self_tangent, mul_zero, add_zero]
      rw [← hsum_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [circlePos_sub_inner_tangent]; ring

/-- Characterization of $\mathcal{CC}_0$: for $\alpha > 0$, $n \ge 2$, positive masses $m$,
$(m, \theta) \in \mathcal{CC}_0$ if and only if $\theta \in \mathcal{K}_0$, all partial
derivatives $\partial_{\theta_k} U_\alpha$ vanish, and $\sum_{j \ne k} m_j / r_{jk}^\alpha$ is
independent of $k$. -/
theorem isCenteredCocircularCC_iff_deriv_and_radialSum {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : 0 < α)
    {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) {θ : Fin n → ℝ} :
    IsCenteredCocircularCC α m θ ↔
      IsCircleAngleOrder θ ∧
        (∀ k, deriv (fun t ↦ powerLawPotential α m (circlePos (Function.update θ k t)))
            (θ k) = 0) ∧
        ∃ lam : ℝ, ∀ k, ∑ j ∈ Finset.univ.erase k,
          m j / ‖circlePos θ j - circlePos θ k‖ ^ α = 2 * lam / α := by
  rw [isCenteredCocircularCC_iff]
  constructor
  · rintro ⟨hθ, lam, h⟩
    have h' := (isCenteredCosphericalWith_circlePos_iff_deriv_and_radialSum hn hα hm hθ).mp h
    exact ⟨hθ, h'.1, lam, h'.2⟩
  · rintro ⟨hθ, hder, lam, hrad⟩
    exact ⟨hθ, lam,
      (isCenteredCosphericalWith_circlePos_iff_deriv_and_radialSum hn hα hm hθ).mpr ⟨hder, hrad⟩⟩

end CorsHallRobertsEq

end Papers.arxiv_2407_04702
