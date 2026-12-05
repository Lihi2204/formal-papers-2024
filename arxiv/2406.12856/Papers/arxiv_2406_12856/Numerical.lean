module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanzeela Kanwal, Azhar Hussain, İbrahim
   Avcı, Sina Etemad, Shahram Rezapour, Delfim F. M. Torres, "Dynamics of a Model of Polluted
   Lakes via Fractal-Fractional Operators with Two Different Numerical Algorithms",
   arXiv:2406.12856, https://arxiv.org/abs/2406.12856, DOI:
   https://doi.org/10.1016/j.chaos.2024.114653. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12856.Operators

/-!
# Numerical Algorithms for the Polluted Lake System (Adams–Bashforth and Newton Polynomials)

Formalizes the discrete temporal grid, weighted right-hand-side kernel, two-step Lagrange
Adams–Bashforth quadrature scheme (ABM), and three-node Newton interpolating polynomial quadrature
scheme (NPM) for the fractal-fractional Atangana–Baleanu polluted lake model from Kanwal, Hussain,
Avcı, Etemad, Rezapour, and Torres (*Dynamics of a Model of Polluted Lakes via Fractal-Fractional
Operators with Two Different Numerical Algorithms*, `arXiv:2406.12856`).

## Main declarations

- **Temporal grid and weighted star kernel** (Section 7):
  - `gridPoint`, `gridPoint_zero`, `gridPoint_succ`,
    `Papers.arxiv_2406_12856.gridPoint_sub`, `Papers.arxiv_2406_12856.gridPoint_mono`,
    `Papers.arxiv_2406_12856.gridPoint_strictMono`.
  - `Papers.arxiv_2406_12856.ffmlStarKernel`, `Papers.arxiv_2406_12856.ffmlStarKernel_one_right`,
    `Papers.arxiv_2406_12856.ffmlIntegral_eq_ffmlStarKernel`, `Papers.arxiv_2406_12856.starRhs`,
    `starRhs_zero`, `starRhs_one`, `starRhs_two`.
- **Two-step Lagrange Adams–Bashforth method** (Section 6, eqs. `\eqref{eqq61}`–`\eqref{eqq63}`):
  - `abmWeight₁`, `abmWeight₂`, `abmWeight₁_def`,
    `Papers.arxiv_2406_12856.abmWeight₂_def`, `Papers.arxiv_2406_12856.abmLagrange`,
    `Papers.arxiv_2406_12856.abmLagrange_eq_left`, `Papers.arxiv_2406_12856.abmLagrange_eq_prev`.
  - `integral_abmLagrange_mul_rpow_eq`, `abmPrefactor_eq`,
    `Papers.arxiv_2406_12856.abmStep`, `Papers.arxiv_2406_12856.abmStep_eq_discretized_integral`,
    `Papers.arxiv_2406_12856.abmStepNetwork`, `Papers.arxiv_2406_12856.abmStepNetwork_comp`,
    `Papers.arxiv_2406_12856.abmTrajectory`, `Papers.arxiv_2406_12856.abmTrajectory_zero`,
    `Papers.arxiv_2406_12856.abmTrajectory_succ`.
- **Newton polynomials method** (Section 7, eqs. `\eqref{eq72}`–`\eqref{eq712}`):
  - `Papers.arxiv_2406_12856.newtonPoly`, `Papers.arxiv_2406_12856.newtonPoly_at_sub_two`,
    `Papers.arxiv_2406_12856.newtonPoly_at_sub_one`, `Papers.arxiv_2406_12856.newtonPoly_at_self`.
  - `npmWeight₁`, `npmWeight₂`, `npmWeight₃`,
    `npmWeight₁_def`, `npmWeight₂_def`, `npmWeight₃_def`.
  - `Papers.arxiv_2406_12856.integral_sub_rpow_eq_npmWeight₁`,
    `Papers.arxiv_2406_12856.integral_sub_mul_sub_rpow_eq_npmWeight₂`,
    `Papers.arxiv_2406_12856.integral_quadratic_mul_sub_rpow_eq_npmWeight₃`,
    `Papers.arxiv_2406_12856.integral_newtonPoly_mul_rpow_eq`.
  - `Papers.arxiv_2406_12856.npmStep`, `Papers.arxiv_2406_12856.npmStep_eq_discretized_integral`,
    `Papers.arxiv_2406_12856.npmStepNetwork`, `Papers.arxiv_2406_12856.npmStepNetwork_comp`,
    `Papers.arxiv_2406_12856.npmTrajectory`, `Papers.arxiv_2406_12856.npmTrajectory_zero`,
    `Papers.arxiv_2406_12856.npmTrajectory_succ`.
- **Statement-discrepancy counterexamples**:
  - `Papers.arxiv_2406_12856.not_abmPrefactor_literal`, `Papers.arxiv_2406_12856.not_eqq61_literal`,
    `Papers.arxiv_2406_12856.not_eq75_literal`, `Papers.arxiv_2406_12856.not_eq77_literal`.

## Source correspondence

* `Kanwal_Hussain_Avci_Etemad_Rezapour_Torres-rv.tex`,
  Sections 6–7 (`\label{sec:6}`, `\label{sec:7}`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2406_12856

/-! ### Uniform Temporal Grid and Weighted Star Kernel -/

/-- Uniform temporal grid point $s_k = k \mathbf{h}$ of step size $\mathbf{h}$. -/
def gridPoint (h : ℝ) (k : ℕ) : ℝ := (k : ℝ) * h

/-- Definitional unfolding of `PollutedLake.gridPoint`. -/
lemma gridPoint_def (h : ℝ) (k : ℕ) : gridPoint h k = (k : ℝ) * h := rfl

@[simp, grind =] theorem gridPoint_zero (h : ℝ) : gridPoint h 0 = 0 := by
  simp [gridPoint_def]

/-- Step increment identity $s_{k+1} = s_k + \mathbf{h}$. -/
theorem gridPoint_succ (h : ℝ) (k : ℕ) : gridPoint h (k + 1) = gridPoint h k + h := by
  simp [gridPoint_def, add_mul]

/-- Difference identity $s_k - s_\ell = (k - \ell) \mathbf{h}$. -/
theorem gridPoint_sub (h : ℝ) (k l : ℕ) :
    gridPoint h k - gridPoint h l = ((k : ℝ) - l) * h := by
  simp [gridPoint_def, sub_mul]

/-- Monotonicity of the uniform grid $k \mapsto k \mathbf{h}$ for $\mathbf{h} \ge 0$. -/
theorem gridPoint_mono {h : ℝ} (hh : 0 ≤ h) : Monotone (gridPoint h) :=
  fun _ _ hkl ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkl) hh

/-- Strict monotonicity of the uniform grid $k \mapsto k \mathbf{h}$ for $\mathbf{h} > 0$. -/
theorem gridPoint_strictMono {h : ℝ} (hh : 0 < h) : StrictMono (gridPoint h) :=
  fun _ _ hkl ↦ mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hkl) hh

/-- Weighted star kernel $\mathbb{Q}^*(s, x) = \sigma s^{\sigma - 1} \mathbb{Q}(s, x)$
introduced in Section 7. -/
noncomputable def ffmlStarKernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : ℝ) (Q : ℝ → E → E) (s : ℝ) (x : E) : E :=
  (σ * s ^ (σ - 1)) • Q s x

/-- Definitional unfolding of `PollutedLake.ffmlStarKernel`. -/
lemma ffmlStarKernel_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : ℝ) (Q : ℝ → E → E) (s : ℝ) (x : E) :
    ffmlStarKernel σ Q s x = (σ * s ^ (σ - 1)) • Q s x := rfl

@[simp, grind =] theorem ffmlStarKernel_one_right {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (Q : ℝ → E → E) (s : ℝ) (x : E) :
    ffmlStarKernel 1 Q s x = Q s x := by
  simp [ffmlStarKernel_def]

/-- Reduction of the $(\theta, \sigma)$-fractal-fractional integral operator to the $(\theta, 1)$
operator applied to the weighted star kernel $\mathbb{Q}^*$. -/
theorem ffmlIntegral_eq_ffmlStarKernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (θ σ a : ℝ) (Q : ℝ → E → E) (K : ℝ → E) (s : ℝ) :
    ffmlIntegral θ σ a (fun w ↦ Q w (K w)) s =
      ffmlIntegral θ 1 a (fun w ↦ ffmlStarKernel σ Q w (K w)) s := by
  rw [ffmlIntegral_def, ffmlIntegral_def]
  have hint :
      (∫ w in a..s, (w ^ ((1 : ℝ) - 1) * (s - w) ^ (θ - 1)) • ffmlStarKernel σ Q w (K w)) =
        σ • ∫ w in a..s, (w ^ (σ - 1) * (s - w) ^ (θ - 1)) • Q w (K w) := by
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun w _ ↦ ?_
    simp only [sub_self, Real.rpow_zero, one_mul, ffmlStarKernel_def, smul_smul]
    congr 1
    ring
  rw [hint, smul_smul]
  simp only [sub_self, Real.rpow_zero, mul_one, ffmlStarKernel_def, smul_smul]
  congr 1 <;> congr 1 <;> ring

/-- Weighted star right-hand side $\mathbb{Q}^*(s, x)$ for a compartmental `LakeNetwork`. -/
noncomputable def starRhs (N : LakeNetwork) (c : ℝ → ℝ) (σ s : ℝ) (x : LakeState) : LakeState :=
  ffmlStarKernel σ (N.rhs c) s x

/-- Definitional unfolding of `PollutedLake.starRhs`. -/
lemma starRhs_def (N : LakeNetwork) (c : ℝ → ℝ) (σ s : ℝ) (x : LakeState) :
    starRhs N c σ s x = ffmlStarKernel σ (N.rhs c) s x := rfl

@[simp, grind =] theorem starRhs_one_right (N : LakeNetwork) (c : ℝ → ℝ) (s : ℝ)
    (x : LakeState) :
    starRhs N c 1 s x = N.rhs c s x := by
  simp [starRhs_def]

@[simp, grind =] theorem starRhs_zero (N : LakeNetwork) (c : ℝ → ℝ) (σ s : ℝ) (x : LakeState) :
    starRhs N c σ s x 0 = σ * s ^ (σ - 1) * N.rhs₁ c s x := by
  simp [starRhs_def, ffmlStarKernel_def]

@[simp, grind =] theorem starRhs_one (N : LakeNetwork) (c : ℝ → ℝ) (σ s : ℝ) (x : LakeState) :
    starRhs N c σ s x 1 = σ * s ^ (σ - 1) * N.rhs₂ x := by
  simp [starRhs_def, ffmlStarKernel_def]

@[simp, grind =] theorem starRhs_two (N : LakeNetwork) (c : ℝ → ℝ) (σ s : ℝ) (x : LakeState) :
    starRhs N c σ s x 2 = σ * s ^ (σ - 1) * N.rhs₃ x := by
  simp [starRhs_def, ffmlStarKernel_def]

/-! ### Shared Power-Kernel Quadrature Helpers -/

private lemma rpow_mul_self_sub_one {θ x : ℝ} (hθ : 0 < θ) (hx : 0 ≤ x) :
    x * x ^ (θ - 1) = x ^ θ := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp [Real.zero_rpow hθ.ne']
  · calc x * x ^ (θ - 1) = x ^ (1 : ℝ) * x ^ (θ - 1) := by rw [Real.rpow_one]
      _ = x ^ (1 + (θ - 1)) := (Real.rpow_add hpos _ _).symm
      _ = x ^ θ := by ring_nf

private lemma sq_mul_rpow_sub_one {θ x : ℝ} (hθ : 0 < θ) (hx : 0 ≤ x) :
    x ^ 2 * x ^ (θ - 1) = x ^ (θ + 1) := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp [Real.zero_rpow (by linarith : θ + 1 ≠ 0)]
  · rw [← Real.rpow_two x, ← Real.rpow_add hpos]
    congr 1
    ring

private lemma rpow_add_one_of_nonneg {u α : ℝ} (hu : 0 ≤ u) (hα : 0 < α) :
    u ^ (α + 1) = u ^ α * u := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · simp [Real.zero_rpow (by linarith : α + 1 ≠ 0)]
  · rw [Real.rpow_add hpos, Real.rpow_one]

private lemma rpow_add_two_of_nonneg {u α : ℝ} (hu : 0 ≤ u) (hα : 0 < α) :
    u ^ (α + 2) = u ^ α * u ^ 2 := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · simp [Real.zero_rpow (by linarith : α + 2 ≠ 0)]
  · rw [Real.rpow_add hpos, Real.rpow_two]

private lemma integral_sub_gridPoint_rpow {α h : ℝ} (hα : -1 < α) (hh : 0 < h)
    {k l : ℕ} (hlk : l ≤ k) :
    (∫ t in ((k : ℝ) - l) * h..((k : ℝ) - l + 1) * h, t ^ α) =
      h ^ (α + 1) / (α + 1) * (((k : ℝ) - l + 1) ^ (α + 1) - ((k : ℝ) - l) ^ (α + 1)) := by
  have hu : 0 ≤ (k : ℝ) - l := sub_nonneg.mpr (Nat.cast_le.mpr hlk)
  rw [integral_rpow (Or.inl hα), Real.mul_rpow (by linarith) hh.le, Real.mul_rpow hu hh.le]
  ring

private lemma npmWeight₂_alg {u θ : ℝ} (hu : 0 ≤ u) (hθ : 0 < θ) :
    (u + 3) * (θ + 1) * ((u + 1) ^ θ - u ^ θ) - θ * ((u + 1) ^ (θ + 1) - u ^ (θ + 1)) =
      (u + 1) ^ θ * (u + 3 + 2 * θ) - u ^ θ * (u + 3 + 3 * θ) := by
  rw [rpow_add_one_of_nonneg (by linarith) hθ, rpow_add_one_of_nonneg hu hθ]
  ring

private lemma npmWeight₃_alg {u θ : ℝ} (hu : 0 ≤ u) (hθ : 0 < θ) :
    (θ + 1) * (θ + 2) * (u + 3) * (u + 2) * ((u + 1) ^ θ - u ^ θ) -
        θ * (θ + 2) * (2 * u + 5) * ((u + 1) ^ (θ + 1) - u ^ (θ + 1)) +
        θ * (θ + 1) * ((u + 1) ^ (θ + 2) - u ^ (θ + 2)) =
      (u + 1) ^ θ * (2 * u ^ 2 + (3 * θ + 10) * u + 2 * θ ^ 2 + 9 * θ + 12) -
        u ^ θ * (2 * u ^ 2 + (5 * θ + 10) * u + 6 * θ ^ 2 + 18 * θ + 12) := by
  rw [rpow_add_one_of_nonneg (by linarith) hθ, rpow_add_one_of_nonneg hu hθ,
    rpow_add_two_of_nonneg (by linarith) hθ, rpow_add_two_of_nonneg hu hθ]
  ring

private lemma natRecPrefix_eq {α : Type*} (K₀ : α) (step : (ℕ → α) → ℕ → α) :
    ∀ n m : ℕ, m ≤ n →
      (Nat.rec (motive := fun _ ↦ ℕ → α) (fun _ ↦ K₀)
        (fun k prev j ↦ if j ≤ k then prev j else step prev k) n) m =
      (Nat.rec (motive := fun _ ↦ ℕ → α) (fun _ ↦ K₀)
        (fun k prev j ↦ if j ≤ k then prev j else step prev k) m) m
  | 0, m, hm => by
      obtain rfl := Nat.le_zero.mp hm
      rfl
  | k + 1, m, hm => by
      rcases Nat.lt_or_eq_of_le hm with hlt | rfl
      · have hmk : m ≤ k := Nat.lt_succ_iff.mp hlt
        change (if m ≤ k then _ else _) = _
        simp only [hmk, ↓reduceIte]
        exact natRecPrefix_eq K₀ step k m hmk
      · rfl

/-! ### Section 6: Two-Step Lagrange Adams–Bashforth Method -/

/-- First Adams–Bashforth weight $\hat{Y}_1(k, \ell) =
(k + 1 - \ell)^\theta (k - \ell + 2 + \theta) - (k - \ell)^\theta (k - \ell + 2 + 2\theta)$. -/
noncomputable def abmWeight₁ (θ : ℝ) (k l : ℕ) : ℝ :=
  ((k : ℝ) + 1 - l) ^ θ * ((k : ℝ) - l + 2 + θ) -
    ((k : ℝ) - l) ^ θ * ((k : ℝ) - l + 2 + 2 * θ)

/-- Second Adams–Bashforth weight $\hat{Y}_2(k, \ell) =
(k + 1 - \ell)^{\theta + 1} - (k - \ell)^\theta (k - \ell + 1 + \theta)$. -/
noncomputable def abmWeight₂ (θ : ℝ) (k l : ℕ) : ℝ :=
  ((k : ℝ) + 1 - l) ^ (θ + 1) - ((k : ℝ) - l) ^ θ * ((k : ℝ) - l + 1 + θ)

/-- Definitional unfolding of `PollutedLake.abmWeight₁`. -/
lemma abmWeight₁_def (θ : ℝ) (k l : ℕ) :
    abmWeight₁ θ k l =
      ((k : ℝ) + 1 - l) ^ θ * ((k : ℝ) - l + 2 + θ) -
        ((k : ℝ) - l) ^ θ * ((k : ℝ) - l + 2 + 2 * θ) := rfl

/-- Definitional unfolding of `PollutedLake.abmWeight₂`. -/
lemma abmWeight₂_def (θ : ℝ) (k l : ℕ) :
    abmWeight₂ θ k l =
      ((k : ℝ) + 1 - l) ^ (θ + 1) - ((k : ℝ) - l) ^ θ * ((k : ℝ) - l + 1 + θ) := rfl

@[simp] theorem abmWeight₁_one_left (k l : ℕ) : abmWeight₁ 1 k l = 3 := by
  rw [abmWeight₁_def, Real.rpow_one, Real.rpow_one]
  ring

@[simp] theorem abmWeight₂_one_left (k l : ℕ) : abmWeight₂ 1 k l = 1 := by
  rw [abmWeight₂_def, show (1 : ℝ) + 1 = 2 by ring, Real.rpow_two, Real.rpow_one]
  ring

/-- Two-step Lagrange linear interpolant through $(s_{\ell-1}, g_p)$ and $(s_\ell, g_\ell)$:
$$\frac{\mathfrak{w} - s_{\ell-1}}{\mathbf{h}} g_\ell -
\frac{\mathfrak{w} - s_\ell}{\mathbf{h}} g_p.$$ -/
noncomputable def abmLagrange {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℝ) (l : ℕ) (gₗ gₚ : E) (w : ℝ) : E :=
  ((w - gridPoint h (l - 1)) / h) • gₗ - ((w - gridPoint h l) / h) • gₚ

/-- Definitional unfolding of `PollutedLake.abmLagrange`. -/
lemma abmLagrange_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℝ) (l : ℕ) (gₗ gₚ : E) (w : ℝ) :
    abmLagrange h l gₗ gₚ w =
      ((w - gridPoint h (l - 1)) / h) • gₗ - ((w - gridPoint h l) / h) • gₚ := rfl

/-- Exact interpolation of `abmLagrange` at the right node $s_\ell$ for $\ell \ge 1$ and
$\mathbf{h} \neq 0$. -/
theorem abmLagrange_eq_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℝ} (hh : h ≠ 0) {l : ℕ} (hl : 1 ≤ l) (gₗ gₚ : E) :
    abmLagrange h l gₗ gₚ (gridPoint h l) = gₗ := by
  rw [abmLagrange_def, sub_self, zero_div, zero_smul, sub_zero, gridPoint_sub,
    Nat.cast_sub hl, Nat.cast_one]
  have h1 : ((l : ℝ) - ((l : ℝ) - 1)) * h / h = 1 := by
    rw [show (l : ℝ) - ((l : ℝ) - 1) = 1 by ring, one_mul, div_self hh]
  rw [h1, one_smul]

/-- Exact interpolation of `abmLagrange` at the left node $s_{\ell-1}$ for $\ell \ge 1$ and
$\mathbf{h} \neq 0$. -/
theorem abmLagrange_eq_prev {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℝ} (hh : h ≠ 0) {l : ℕ} (hl : 1 ≤ l) (gₗ gₚ : E) :
    abmLagrange h l gₗ gₚ (gridPoint h (l - 1)) = gₚ := by
  rw [abmLagrange_def, sub_self, zero_div, zero_smul, zero_sub, gridPoint_sub,
    Nat.cast_sub hl, Nat.cast_one]
  have h1 : (((l : ℝ) - 1) - (l : ℝ)) * h / h = -1 := by
    rw [show ((l : ℝ) - 1) - (l : ℝ) = -1 by ring, neg_one_mul, neg_div, div_self hh]
  rw [h1, neg_one_smul, neg_neg]

/-- Exact Adams–Bashforth quadrature identity on $[s_\ell, s_{\ell+1}]$:
$$\int_{s_\ell}^{s_{\ell+1}} (s_{k+1} - \mathfrak{w})^{\theta - 1} P_\ell(\mathfrak{w})\,
\mathrm{d}\mathfrak{w} = \frac{\mathbf{h}^\theta}{\theta(\theta + 1)}
\big( \hat{Y}_1(k, \ell) g_\ell - \hat{Y}_2(k, \ell) g_p \big)$$
for $\theta > 0$, $\mathbf{h} > 0$, and $1 \le \ell \le k$. -/
theorem integral_abmLagrange_mul_rpow_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {θ h : ℝ} (hθ : 0 < θ) (hh : 0 < h) {k l : ℕ} (hl1 : 1 ≤ l)
    (hlk : l ≤ k) (gₗ gₚ : E) :
    (∫ w in gridPoint h l..gridPoint h (l + 1),
        (gridPoint h (k + 1) - w) ^ (θ - 1) • abmLagrange h l gₗ gₚ w) =
      (h ^ θ / (θ * (θ + 1))) • (abmWeight₁ θ k l • gₗ - abmWeight₂ θ k l • gₚ) := by
  have hu : 0 ≤ (k : ℝ) - l := sub_nonneg.mpr (Nat.cast_le.mpr hlk)
  have hle : ((k : ℝ) - l) * h ≤ ((k : ℝ) - l + 1) * h := by linarith
  let F : ℝ → E := fun t ↦
    (((k : ℝ) - l + 2 - t / h) * t ^ (θ - 1)) • gₗ -
      (((k : ℝ) - l + 1 - t / h) * t ^ (θ - 1)) • gₚ
  have hrew :
      (∫ w in gridPoint h l..gridPoint h (l + 1),
          (gridPoint h (k + 1) - w) ^ (θ - 1) • abmLagrange h l gₗ gₚ w) =
        ∫ w in gridPoint h l..gridPoint h (l + 1), F (gridPoint h (k + 1) - w) := by
    refine intervalIntegral.integral_congr fun w _ ↦ ?_
    have hw1 : (w - gridPoint h (l - 1)) / h =
        (k : ℝ) - l + 2 - (gridPoint h (k + 1) - w) / h := by
      rw [show (gridPoint h (k + 1) - w) / h = (gridPoint h (k + 1) - gridPoint h (l - 1)) / h -
          (w - gridPoint h (l - 1)) / h by ring, gridPoint_sub, Nat.cast_add, Nat.cast_one,
        Nat.cast_sub hl1, Nat.cast_one]
      have hdiv : (((k : ℝ) + 1) - ((l : ℝ) - 1)) * h / h = (k : ℝ) - l + 2 := by
        rw [mul_div_cancel_right₀ _ hh.ne']; ring
      rw [hdiv]; ring
    have hw2 : (w - gridPoint h l) / h = (k : ℝ) - l + 1 - (gridPoint h (k + 1) - w) / h := by
      rw [show (gridPoint h (k + 1) - w) / h = (gridPoint h (k + 1) - gridPoint h l) / h -
          (w - gridPoint h l) / h by ring, gridPoint_sub, Nat.cast_add, Nat.cast_one]
      have hdiv : (((k : ℝ) + 1) - l) * h / h = (k : ℝ) - l + 1 := by
        rw [mul_div_cancel_right₀ _ hh.ne']; ring
      rw [hdiv]; ring
    dsimp only [F]
    rw [abmLagrange_def, smul_sub, smul_smul, smul_smul, hw1, hw2,
      mul_comm ((gridPoint h (k + 1) - w) ^ (θ - 1)),
      mul_comm ((gridPoint h (k + 1) - w) ^ (θ - 1))]
  have hcomp :
      (∫ w in gridPoint h l..gridPoint h (l + 1), F (gridPoint h (k + 1) - w)) =
        ∫ t in ((k : ℝ) - l) * h..((k : ℝ) - l + 1) * h, F t := by
    rw [intervalIntegral.integral_comp_sub_left F (gridPoint h (k + 1))]
    have ha : gridPoint h (k + 1) - gridPoint h (l + 1) = ((k : ℝ) - l) * h := by
      rw [gridPoint_sub]; push_cast; ring
    have hb : gridPoint h (k + 1) - gridPoint h l = ((k : ℝ) - l + 1) * h := by
      rw [gridPoint_sub]; push_cast; ring
    rw [ha, hb]
  have hint_rpow0 : IntervalIntegrable (fun t : ℝ ↦ t ^ (θ - 1)) volume
      (((k : ℝ) - l) * h) (((k : ℝ) - l + 1) * h) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hint_rpow1 : IntervalIntegrable (fun t : ℝ ↦ t ^ θ) volume
      (((k : ℝ) - l) * h) (((k : ℝ) - l + 1) * h) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hint_div : IntervalIntegrable (fun t : ℝ ↦ t / h * t ^ (θ - 1)) volume
      (((k : ℝ) - l) * h) (((k : ℝ) - l + 1) * h) := by
    refine (hint_rpow1.const_mul h⁻¹).congr fun t ht ↦ ?_
    rw [Set.uIoc_of_le hle] at ht
    have ht0 : 0 ≤ t := le_trans (mul_nonneg hu hh.le) ht.1.le
    rw [div_eq_inv_mul, mul_assoc, rpow_mul_self_sub_one hθ ht0, mul_comm h⁻¹]
  have hint_scalar : ∀ c : ℝ,
      IntervalIntegrable (fun t : ℝ ↦ (c - t / h) * t ^ (θ - 1)) volume
        (((k : ℝ) - l) * h) (((k : ℝ) - l + 1) * h) := fun c ↦
    ((hint_rpow0.const_mul c).sub hint_div).congr fun t _ ↦ by
      exact show c * t ^ (θ - 1) - t / h * t ^ (θ - 1) = (c - t / h) * t ^ (θ - 1) by ring
  have heval_scalar : ∀ c : ℝ,
      (∫ t in ((k : ℝ) - l) * h..((k : ℝ) - l + 1) * h, (c - t / h) * t ^ (θ - 1)) =
        h ^ θ / (θ * (θ + 1)) *
          (c * (θ + 1) * (((k : ℝ) - l + 1) ^ θ - ((k : ℝ) - l) ^ θ) -
            θ * (((k : ℝ) - l + 1) ^ (θ + 1) - ((k : ℝ) - l) ^ (θ + 1))) := by
    intro c
    have hdiv_eq :
        (∫ t in ((k : ℝ) - l) * h..((k : ℝ) - l + 1) * h, t / h * t ^ (θ - 1)) =
          h⁻¹ * ∫ t in ((k : ℝ) - l) * h..((k : ℝ) - l + 1) * h, t ^ θ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hle] at ht
      have ht0 : 0 ≤ t := le_trans (mul_nonneg hu hh.le) ht.1
      rw [div_eq_inv_mul, mul_assoc, rpow_mul_self_sub_one hθ ht0, mul_comm h⁻¹]
    have hsplit :
        (∫ t in ((k : ℝ) - l) * h..((k : ℝ) - l + 1) * h, (c - t / h) * t ^ (θ - 1)) =
          c * (∫ t in ((k : ℝ) - l) * h..((k : ℝ) - l + 1) * h, t ^ (θ - 1)) -
            ∫ t in ((k : ℝ) - l) * h..((k : ℝ) - l + 1) * h, t / h * t ^ (θ - 1) := by
      have hfn : (fun t : ℝ ↦ (c - t / h) * t ^ (θ - 1)) =
          fun t ↦ c * t ^ (θ - 1) - t / h * t ^ (θ - 1) := funext fun t ↦ by ring
      rw [hfn, intervalIntegral.integral_sub (hint_rpow0.const_mul c) hint_div,
        intervalIntegral.integral_const_mul]
    rw [hsplit, hdiv_eq, integral_sub_gridPoint_rpow (by linarith) hh hlk,
      integral_sub_gridPoint_rpow (by linarith) hh hlk]
    have hpow : h⁻¹ * h ^ (θ + 1) = h ^ θ := by
      rw [Real.rpow_add hh, Real.rpow_one]; field_simp [hh.ne']
    have hθ1 : θ + 1 ≠ 0 := by linarith
    have hsub1 : (θ - 1) + 1 = θ := by ring
    rw [hsub1, show h⁻¹ * (h ^ (θ + 1) / (θ + 1) *
        (((k : ℝ) - l + 1) ^ (θ + 1) - ((k : ℝ) - l) ^ (θ + 1))) =
        (h⁻¹ * h ^ (θ + 1)) / (θ + 1) *
          (((k : ℝ) - l + 1) ^ (θ + 1) - ((k : ℝ) - l) ^ (θ + 1)) by ring, hpow]
    field_simp [hθ.ne', hθ1]
  have hF_split :
      (∫ t in ((k : ℝ) - l) * h..((k : ℝ) - l + 1) * h, F t) =
        (∫ t in ((k : ℝ) - l) * h..((k : ℝ) - l + 1) * h,
            ((k : ℝ) - l + 2 - t / h) * t ^ (θ - 1)) • gₗ -
          (∫ t in ((k : ℝ) - l) * h..((k : ℝ) - l + 1) * h,
            ((k : ℝ) - l + 1 - t / h) * t ^ (θ - 1)) • gₚ := by
    dsimp only [F]
    rw [intervalIntegral.integral_sub ((hint_scalar _).smul_continuousOn continuousOn_const)
        ((hint_scalar _).smul_continuousOn continuousOn_const),
      intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const]
  rw [hrew, hcomp, hF_split, heval_scalar ((k : ℝ) - l + 2), heval_scalar ((k : ℝ) - l + 1)]
  have hw1 :
      h ^ θ / (θ * (θ + 1)) *
          (((k : ℝ) - l + 2) * (θ + 1) * (((k : ℝ) - l + 1) ^ θ - ((k : ℝ) - l) ^ θ) -
            θ * (((k : ℝ) - l + 1) ^ (θ + 1) - ((k : ℝ) - l) ^ (θ + 1))) =
        h ^ θ / (θ * (θ + 1)) * abmWeight₁ θ k l := by
    congr 1
    rw [abmWeight₁_def, rpow_add_one_of_nonneg (by linarith) hθ,
      rpow_add_one_of_nonneg hu hθ, show (k : ℝ) + 1 - l = (k : ℝ) - l + 1 by ring]
    ring
  have hw2 :
      h ^ θ / (θ * (θ + 1)) *
          (((k : ℝ) - l + 1) * (θ + 1) * (((k : ℝ) - l + 1) ^ θ - ((k : ℝ) - l) ^ θ) -
            θ * (((k : ℝ) - l + 1) ^ (θ + 1) - ((k : ℝ) - l) ^ (θ + 1))) =
        h ^ θ / (θ * (θ + 1)) * abmWeight₂ θ k l := by
    congr 1
    rw [abmWeight₂_def, rpow_add_one_of_nonneg hu hθ,
      show (k : ℝ) + 1 - l = (k : ℝ) - l + 1 by ring,
      rpow_add_one_of_nonneg (by linarith : 0 ≤ (k : ℝ) - l + 1) hθ]
    ring
  rw [hw1, hw2, smul_sub, smul_smul, smul_smul]

/-- Gamma-function prefactor identity for the Adams–Bashforth update:
$$\frac{\theta \sigma}{\mathcal{AB}(\theta)\Gamma(\theta)} \cdot
\frac{\mathbf{h}^\theta}{\theta(\theta + 1)} =
\frac{\theta \sigma \mathbf{h}^\theta}{\mathcal{AB}(\theta)\Gamma(\theta + 2)}.$$ -/
theorem abmPrefactor_eq {θ : ℝ} (hθ : 0 < θ) (σ h : ℝ) :
    (θ * σ / (abConst θ * Real.Gamma θ)) * (h ^ θ / (θ * (θ + 1))) =
      θ * σ * h ^ θ / (abConst θ * Real.Gamma (θ + 2)) := by
  have hGθ : Real.Gamma θ ≠ 0 := (Real.Gamma_pos_of_pos hθ).ne'
  have hθ1 : θ + 1 ≠ 0 := by linarith
  have hG2 : Real.Gamma (θ + 2) = (θ + 1) * (θ * Real.Gamma θ) := by
    rw [show θ + 2 = (θ + 1) + 1 by ring, Real.Gamma_add_one hθ1, Real.Gamma_add_one hθ.ne']
  rw [hG2]
  by_cases hab : abConst θ = 0
  · simp [hab]
  · field_simp [hab, hGθ, hθ.ne', hθ1]

/-- Counterexample refuting the literal prefactor printed in `\eqref{eqq61}`–`\eqref{eqq63}`
(missing the numerator factor $\theta$) at $\theta = 1/2$, $\sigma = \mathbf{h} = 1$. -/
theorem not_abmPrefactor_literal :
    ((1 / 2 : ℝ) * 1 / (abConst (1 / 2) * Real.Gamma (1 / 2))) *
        ((1 : ℝ) ^ (1 / 2 : ℝ) / ((1 / 2 : ℝ) * ((1 / 2 : ℝ) + 1))) ≠
      1 * (1 : ℝ) ^ (1 / 2 : ℝ) / (abConst (1 / 2) * Real.Gamma ((1 / 2 : ℝ) + 2)) := by
  rw [abmPrefactor_eq (by norm_num : (0 : ℝ) < 1 / 2) 1 1]
  have hab : abConst (1 / 2) ≠ 0 := abConst_ne_zero (by norm_num) (by norm_num)
  have hG : Real.Gamma ((1 / 2 : ℝ) + 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2 + 2)).ne'
  intro heq
  have heq' : (1 / 2 : ℝ) = 1 := by
    have hmul := congrArg (· * (abConst (1 / 2) * Real.Gamma ((1 / 2 : ℝ) + 2))) heq
    have hden : abConst (1 / 2) * Real.Gamma ((1 / 2 : ℝ) + 2) ≠ 0 := mul_ne_zero hab hG
    simp only [Real.one_rpow, mul_one, div_mul_cancel₀ _ hden] at hmul
    exact hmul
  norm_num at heq'

/-- General two-step Lagrange Adams–Bashforth update step $k \mapsto k + 1$ for a vector field
$Q : \mathbb{R} \to E \to E$, using the corrected quadrature prefactor
$\frac{\theta\sigma\mathbf{h}^\theta}{\mathcal{AB}(\theta)\Gamma(\theta+2)}$. -/
noncomputable def abmStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : ℝ → E → E) (θ σ h : ℝ) (K₀ : E) (L : ℕ → E) (k : ℕ) : E :=
  K₀ + ((1 - θ) * σ * (gridPoint h k) ^ (σ - 1) / abConst θ) • Q (gridPoint h k) (L k) +
    (θ * σ * h ^ θ / (abConst θ * Real.Gamma (θ + 2))) •
      ∑ l ∈ Finset.Icc 1 k,
        (abmWeight₁ θ k l • ((gridPoint h l) ^ (σ - 1) • Q (gridPoint h l) (L l)) -
         abmWeight₂ θ k l •
           ((gridPoint h (l - 1)) ^ (σ - 1) • Q (gridPoint h (l - 1)) (L (l - 1))))

/-- Definitional unfolding of `PollutedLake.abmStep`. -/
lemma abmStep_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : ℝ → E → E) (θ σ h : ℝ) (K₀ : E) (L : ℕ → E) (k : ℕ) :
    abmStep Q θ σ h K₀ L k =
      K₀ + ((1 - θ) * σ * (gridPoint h k) ^ (σ - 1) / abConst θ) • Q (gridPoint h k) (L k) +
        (θ * σ * h ^ θ / (abConst θ * Real.Gamma (θ + 2))) •
          ∑ l ∈ Finset.Icc 1 k,
            (abmWeight₁ θ k l • ((gridPoint h l) ^ (σ - 1) • Q (gridPoint h l) (L l)) -
             abmWeight₂ θ k l •
               ((gridPoint h (l - 1)) ^ (σ - 1) • Q (gridPoint h (l - 1)) (L (l - 1)))) := rfl

/-- Derivation of `PollutedLake.abmStep` from the piecewise two-step Lagrange approximation of the
fractal-fractional integral on $[s_\ell, s_{\ell+1}]$ for $1 \le \ell \le k$. -/
theorem abmStep_eq_discretized_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (Q : ℝ → E → E) {θ h : ℝ} (hθ : 0 < θ) (hh : 0 < h) (σ : ℝ) (K₀ : E)
    (L : ℕ → E) (k : ℕ) :
    K₀ + ((1 - θ) * σ * (gridPoint h k) ^ (σ - 1) / abConst θ) • Q (gridPoint h k) (L k) +
      (θ * σ / (abConst θ * Real.Gamma θ)) • ∑ l ∈ Finset.Icc 1 k,
        ∫ w in gridPoint h l..gridPoint h (l + 1),
          (gridPoint h (k + 1) - w) ^ (θ - 1) •
            abmLagrange h l ((gridPoint h l) ^ (σ - 1) • Q (gridPoint h l) (L l))
              ((gridPoint h (l - 1)) ^ (σ - 1) • Q (gridPoint h (l - 1)) (L (l - 1))) w =
      abmStep Q θ σ h K₀ L k := by
  have hsum :
      (∑ l ∈ Finset.Icc 1 k,
          ∫ w in gridPoint h l..gridPoint h (l + 1),
            (gridPoint h (k + 1) - w) ^ (θ - 1) •
              abmLagrange h l ((gridPoint h l) ^ (σ - 1) • Q (gridPoint h l) (L l))
                ((gridPoint h (l - 1)) ^ (σ - 1) • Q (gridPoint h (l - 1)) (L (l - 1))) w) =
        (h ^ θ / (θ * (θ + 1))) • ∑ l ∈ Finset.Icc 1 k,
          (abmWeight₁ θ k l • ((gridPoint h l) ^ (σ - 1) • Q (gridPoint h l) (L l)) -
           abmWeight₂ θ k l •
             ((gridPoint h (l - 1)) ^ (σ - 1) • Q (gridPoint h (l - 1)) (L (l - 1)))) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_Icc] at hl
    exact integral_abmLagrange_mul_rpow_eq hθ hh hl.1 hl.2 _ _
  rw [abmStep_def, hsum, smul_smul, abmPrefactor_eq hθ σ h]

/-- Adams–Bashforth update step specialized to a compartmental `LakeNetwork` with source $c$. -/
noncomputable def abmStepNetwork (N : LakeNetwork) (c : ℝ → ℝ) (θ σ h : ℝ)
    (K₀ : LakeState) (L : ℕ → LakeState) (k : ℕ) : LakeState :=
  abmStep (N.rhs c) θ σ h K₀ L k

/-- Definitional unfolding of `PollutedLake.abmStepNetwork`. -/
lemma abmStepNetwork_def (N : LakeNetwork) (c : ℝ → ℝ) (θ σ h : ℝ)
    (K₀ : LakeState) (L : ℕ → LakeState) (k : ℕ) :
    abmStepNetwork N c θ σ h K₀ L k = abmStep (N.rhs c) θ σ h K₀ L k := rfl

private lemma lakeState_sum_apply {ι : Type*} (s : Finset ι) (f : ι → LakeState) (i : Fin 3) :
    (∑ x ∈ s, f x) i = ∑ x ∈ s, f x i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

/-- Componentwise expansion of `PollutedLake.abmStepNetwork`, matching the corrected
`\eqref{eqq61}`, `\eqref{eqq62}`, and `\eqref{eqq63}` (with restored numerator factor $\theta$)
in coordinates `0`, `1`, and `2`. -/
theorem abmStepNetwork_comp (N : LakeNetwork) (c : ℝ → ℝ) (θ σ h : ℝ)
    (K₀ : LakeState) (L : ℕ → LakeState) (k : ℕ) :
    ((abmStepNetwork N c θ σ h K₀ L k) 0 =
      K₀ 0 + (1 - θ) * σ * (gridPoint h k) ^ (σ - 1) / abConst θ *
          N.rhs₁ c (gridPoint h k) (L k) +
        θ * σ * h ^ θ / (abConst θ * Real.Gamma (θ + 2)) *
          ∑ l ∈ Finset.Icc 1 k,
            ((gridPoint h l) ^ (σ - 1) * N.rhs₁ c (gridPoint h l) (L l) * abmWeight₁ θ k l -
              (gridPoint h (l - 1)) ^ (σ - 1) *
                N.rhs₁ c (gridPoint h (l - 1)) (L (l - 1)) * abmWeight₂ θ k l)) ∧
    ((abmStepNetwork N c θ σ h K₀ L k) 1 =
      K₀ 1 + (1 - θ) * σ * (gridPoint h k) ^ (σ - 1) / abConst θ * N.rhs₂ (L k) +
        θ * σ * h ^ θ / (abConst θ * Real.Gamma (θ + 2)) *
          ∑ l ∈ Finset.Icc 1 k,
            ((gridPoint h l) ^ (σ - 1) * N.rhs₂ (L l) * abmWeight₁ θ k l -
              (gridPoint h (l - 1)) ^ (σ - 1) * N.rhs₂ (L (l - 1)) * abmWeight₂ θ k l)) ∧
    ((abmStepNetwork N c θ σ h K₀ L k) 2 =
      K₀ 2 + (1 - θ) * σ * (gridPoint h k) ^ (σ - 1) / abConst θ * N.rhs₃ (L k) +
        θ * σ * h ^ θ / (abConst θ * Real.Gamma (θ + 2)) *
          ∑ l ∈ Finset.Icc 1 k,
            ((gridPoint h l) ^ (σ - 1) * N.rhs₃ (L l) * abmWeight₁ θ k l -
              (gridPoint h (l - 1)) ^ (σ - 1) * N.rhs₃ (L (l - 1)) * abmWeight₂ θ k l)) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [abmStepNetwork_def, abmStep_def]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lakeState_sum_apply,
      PiLp.sub_apply, LakeNetwork.rhs_zero, LakeNetwork.rhs_one, LakeNetwork.rhs_two]
    congr 2
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring

private lemma abmStep_congr_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : ℝ → E → E) (θ σ h : ℝ) (K₀ : E) {L₁ L₂ : ℕ → E} {k : ℕ}
    (hL : ∀ j ≤ k, L₁ j = L₂ j) :
    abmStep Q θ σ h K₀ L₁ k = abmStep Q θ σ h K₀ L₂ k := by
  rw [abmStep_def, abmStep_def, hL k le_rfl]
  congr 2
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.mem_Icc] at hl
  rw [hL l hl.2, hL (l - 1) (Nat.sub_le_of_le_add (le_trans hl.2 (Nat.le_add_right k 1)))]

/-- Discrete Adams–Bashforth numerical trajectory $n \mapsto \mathbb{K}_n$ for a compartmental
`LakeNetwork` starting from initial state $K_0$. -/
noncomputable def abmTrajectory (N : LakeNetwork) (c : ℝ → ℝ) (θ σ h : ℝ)
    (K₀ : LakeState) (n : ℕ) : LakeState :=
  (Nat.rec (motive := fun _ ↦ ℕ → LakeState) (fun _ ↦ K₀)
    (fun k prev j ↦ if j ≤ k then prev j else abmStepNetwork N c θ σ h K₀ prev k) n) n

@[simp, grind =] theorem abmTrajectory_zero (N : LakeNetwork) (c : ℝ → ℝ) (θ σ h : ℝ)
    (K₀ : LakeState) :
    abmTrajectory N c θ σ h K₀ 0 = K₀ := rfl

/-- Recurrence relation satisfied by `PollutedLake.abmTrajectory` at step $k + 1$. -/
theorem abmTrajectory_succ (N : LakeNetwork) (c : ℝ → ℝ) (θ σ h : ℝ)
    (K₀ : LakeState) (k : ℕ) :
    abmTrajectory N c θ σ h K₀ (k + 1) =
      abmStepNetwork N c θ σ h K₀ (abmTrajectory N c θ σ h K₀) k := by
  have hk : ¬ (k + 1 ≤ k) := Nat.not_succ_le_self k
  change (if k + 1 ≤ k then _ else _) = _
  simp only [hk, ↓reduceIte, abmStepNetwork_def]
  exact abmStep_congr_of_le (N.rhs c) θ σ h K₀
    (fun j hj ↦ natRecPrefix_eq K₀ (abmStepNetwork N c θ σ h K₀) k j hj)

/-- Counterexample refuting the literal printed prefactor in `\eqref{eqq61}` on `biazarLakeNetwork`
with constant pollutant input $c(s) = 1$, $\theta = 1/2$, $\sigma = \mathbf{h} = 1$, $K_0 = 0$,
$L = 0$, and $k = 1$: the `0`-th coordinate of `abmStepNetwork` differs from the literal
`\eqref{eqq61}` right-hand side. -/
theorem not_eqq61_literal :
    let K₀ : LakeState := 0
    let L : ℕ → LakeState := fun _ ↦ 0
    let θ : ℝ := 1 / 2
    let σ : ℝ := 1
    let h : ℝ := 1
    let k : ℕ := 1
    (abmStepNetwork biazarLakeNetwork (fun _ ↦ 1) θ σ h K₀ L k) 0 ≠
      K₀ 0 + (1 - θ) * σ * (gridPoint h k) ^ (σ - 1) / abConst θ *
          biazarLakeNetwork.rhs₁ (fun _ ↦ 1) (gridPoint h k) (L k) +
        σ * h ^ θ / (abConst θ * Real.Gamma (θ + 2)) *
          ∑ l ∈ Finset.Icc 1 k,
            ((gridPoint h l) ^ (σ - 1) *
                biazarLakeNetwork.rhs₁ (fun _ ↦ 1) (gridPoint h l) (L l) * abmWeight₁ θ k l -
              (gridPoint h (l - 1)) ^ (σ - 1) *
                biazarLakeNetwork.rhs₁ (fun _ ↦ 1) (gridPoint h (l - 1)) (L (l - 1)) *
                abmWeight₂ θ k l) := by
  dsimp only
  have hcomp := (abmStepNetwork_comp biazarLakeNetwork (fun _ ↦ 1) (1 / 2) 1 1 0 (fun _ ↦ 0) 1).1
  have hr : ∀ s : ℝ, biazarLakeNetwork.rhs₁ (fun _ ↦ 1) s 0 = 1 := fun s ↦ by
    simp [LakeNetwork.rhs₁_def]
  rw [hcomp]
  simp only [Finset.Icc_self, Finset.sum_singleton, sub_self, Real.rpow_zero, mul_one, one_mul,
    hr, PiLp.zero_apply, Real.one_rpow, zero_add]
  have hw : abmWeight₁ (1 / 2) 1 1 - abmWeight₂ (1 / 2) 1 1 = 3 / 2 := by
    rw [abmWeight₁_def, abmWeight₂_def]
    norm_num
  rw [hw]
  have hab : abConst (1 / 2) ≠ 0 := abConst_ne_zero (by norm_num) (by norm_num)
  have hG : Real.Gamma ((1 / 2 : ℝ) + 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2 + 2)).ne'
  intro heq
  have hdiff := sub_eq_zero.mpr heq
  have hden : abConst (1 / 2) * Real.Gamma ((1 / 2 : ℝ) + 2) ≠ 0 := mul_ne_zero hab hG
  have hmul := congrArg (· * (abConst (1 / 2) * Real.Gamma ((1 / 2 : ℝ) + 2))) hdiff
  simp only [zero_mul] at hmul
  have hsimp :
      ((1 - (1 / 2 : ℝ)) / abConst (1 / 2) +
          (1 / 2 : ℝ) / (abConst (1 / 2) * Real.Gamma ((1 / 2 : ℝ) + 2)) * (3 / 2) -
        ((1 - (1 / 2 : ℝ)) / abConst (1 / 2) +
          1 / (abConst (1 / 2) * Real.Gamma ((1 / 2 : ℝ) + 2)) * (3 / 2))) *
          (abConst (1 / 2) * Real.Gamma ((1 / 2 : ℝ) + 2)) =
        -(3 / 4) := by
    field_simp [hab, hG]
    ring
  rw [hsimp] at hmul
  norm_num at hmul

/-! ### Section 7: Newton Polynomials Method -/

/-- Three-node Newton interpolating polynomial $P_\ell^*(\mathfrak{w})$ through
$(s_{\ell-2}, g_2)$, $(s_{\ell-1}, g_1)$, and $(s_\ell, g_0)$:
$$g_2 + \frac{\mathfrak{w} - s_{\ell-2}}{\mathbf{h}}(g_1 - g_2) +
\frac{(\mathfrak{w} - s_{\ell-2})(\mathfrak{w} - s_{\ell-1})}{2\mathbf{h}^2}
(g_0 - 2 g_1 + g_2).$$ -/
noncomputable def newtonPoly {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℝ) (l : ℕ) (g₂ g₁ g₀ : E) (w : ℝ) : E :=
  g₂ + ((w - gridPoint h (l - 2)) / h) • (g₁ - g₂) +
    (((w - gridPoint h (l - 2)) * (w - gridPoint h (l - 1))) / (2 * h ^ 2)) •
      (g₀ - (2 : ℝ) • g₁ + g₂)

/-- Definitional unfolding of `PollutedLake.newtonPoly`. -/
lemma newtonPoly_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℝ) (l : ℕ) (g₂ g₁ g₀ : E) (w : ℝ) :
    newtonPoly h l g₂ g₁ g₀ w =
      g₂ + ((w - gridPoint h (l - 2)) / h) • (g₁ - g₂) +
        (((w - gridPoint h (l - 2)) * (w - gridPoint h (l - 1))) / (2 * h ^ 2)) •
          (g₀ - (2 : ℝ) • g₁ + g₂) := rfl

/-- Exact interpolation of `newtonPoly` at the left node $s_{\ell-2}$. -/
theorem newtonPoly_at_sub_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℝ) (l : ℕ) (g₂ g₁ g₀ : E) :
    newtonPoly h l g₂ g₁ g₀ (gridPoint h (l - 2)) = g₂ := by
  simp [newtonPoly_def]

/-- Exact interpolation of `newtonPoly` at the middle node $s_{\ell-1}$ for $\ell \ge 2$ and
$\mathbf{h} \neq 0$. -/
theorem newtonPoly_at_sub_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℝ} (hh : h ≠ 0) {l : ℕ} (hl : 2 ≤ l) (g₂ g₁ g₀ : E) :
    newtonPoly h l g₂ g₁ g₀ (gridPoint h (l - 1)) = g₁ := by
  have hl1 : 1 ≤ l := le_trans (by decide : 1 ≤ 2) hl
  rw [newtonPoly_def, sub_self, mul_zero, zero_div, zero_smul, add_zero, gridPoint_sub,
    Nat.cast_sub hl1, Nat.cast_sub hl]
  have h1 : (((l : ℝ) - 1) - ((l : ℝ) - 2)) * h / h = 1 := by
    rw [show ((l : ℝ) - 1) - ((l : ℝ) - 2) = 1 by ring, one_mul, div_self hh]
  rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, Nat.cast_one, h1, one_smul]
  abel

/-- Exact interpolation of `newtonPoly` at the right node $s_\ell$ for $\ell \ge 2$ and
$\mathbf{h} \neq 0$. -/
theorem newtonPoly_at_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℝ} (hh : h ≠ 0) {l : ℕ} (hl : 2 ≤ l) (g₂ g₁ g₀ : E) :
    newtonPoly h l g₂ g₁ g₀ (gridPoint h l) = g₀ := by
  have hl1 : 1 ≤ l := le_trans (by decide : 1 ≤ 2) hl
  rw [newtonPoly_def, gridPoint_sub, gridPoint_sub, Nat.cast_sub hl1, Nat.cast_sub hl,
    show ((2 : ℕ) : ℝ) = 2 by norm_num, Nat.cast_one]
  have h1 : ((l : ℝ) - ((l : ℝ) - 2)) * h / h = 2 := by
    rw [show (l : ℝ) - ((l : ℝ) - 2) = 2 by ring, mul_div_cancel_right₀ _ hh]
  have h2 : (((l : ℝ) - ((l : ℝ) - 2)) * h * (((l : ℝ) - ((l : ℝ) - 1)) * h)) /
      (2 * h ^ 2) = 1 := by
    rw [show (l : ℝ) - ((l : ℝ) - 2) = 2 by ring, show (l : ℝ) - ((l : ℝ) - 1) = 1 by ring]
    field_simp [hh]
  rw [h1, h2, one_smul]
  module

/-- First Newton polynomial quadrature weight
$\hat{\Psi}_1(k, \ell, \theta) = (k - \ell + 1)^\theta - (k - \ell)^\theta$. -/
noncomputable def npmWeight₁ (θ : ℝ) (k l : ℕ) : ℝ :=
  ((k : ℝ) - l + 1) ^ θ - ((k : ℝ) - l) ^ θ

/-- Second Newton polynomial quadrature weight
$\hat{\Psi}_2(k, \ell, \theta) =
(k - \ell + 1)^\theta (k - \ell + 3 + 2\theta) -
(k - \ell)^\theta (k - \ell + 3 + 3\theta)$. -/
noncomputable def npmWeight₂ (θ : ℝ) (k l : ℕ) : ℝ :=
  ((k : ℝ) - l + 1) ^ θ * ((k : ℝ) - l + 3 + 2 * θ) -
    ((k : ℝ) - l) ^ θ * ((k : ℝ) - l + 3 + 3 * θ)

/-- Third Newton polynomial quadrature weight
$\hat{\Psi}_3(k, \ell, \theta) =
(k - \ell + 1)^\theta [2(k - \ell)^2 + (3\theta + 10)(k - \ell) + 2\theta^2 + 9\theta + 12] -
(k - \ell)^\theta [2(k - \ell)^2 + (5\theta + 10)(k - \ell) + 6\theta^2 + 18\theta + 12]$. -/
noncomputable def npmWeight₃ (θ : ℝ) (k l : ℕ) : ℝ :=
  ((k : ℝ) - l + 1) ^ θ *
      (2 * ((k : ℝ) - l) ^ 2 + (3 * θ + 10) * ((k : ℝ) - l) + 2 * θ ^ 2 + 9 * θ + 12) -
    ((k : ℝ) - l) ^ θ *
      (2 * ((k : ℝ) - l) ^ 2 + (5 * θ + 10) * ((k : ℝ) - l) + 6 * θ ^ 2 + 18 * θ + 12)

/-- Definitional unfolding of `PollutedLake.npmWeight₁`. -/
lemma npmWeight₁_def (θ : ℝ) (k l : ℕ) :
    npmWeight₁ θ k l = ((k : ℝ) - l + 1) ^ θ - ((k : ℝ) - l) ^ θ := rfl

/-- Definitional unfolding of `PollutedLake.npmWeight₂`. -/
lemma npmWeight₂_def (θ : ℝ) (k l : ℕ) :
    npmWeight₂ θ k l =
      ((k : ℝ) - l + 1) ^ θ * ((k : ℝ) - l + 3 + 2 * θ) -
        ((k : ℝ) - l) ^ θ * ((k : ℝ) - l + 3 + 3 * θ) := rfl

/-- Definitional unfolding of `PollutedLake.npmWeight₃`. -/
lemma npmWeight₃_def (θ : ℝ) (k l : ℕ) :
    npmWeight₃ θ k l =
      ((k : ℝ) - l + 1) ^ θ *
          (2 * ((k : ℝ) - l) ^ 2 + (3 * θ + 10) * ((k : ℝ) - l) + 2 * θ ^ 2 + 9 * θ + 12) -
        ((k : ℝ) - l) ^ θ *
          (2 * ((k : ℝ) - l) ^ 2 + (5 * θ + 10) * ((k : ℝ) - l) + 6 * θ ^ 2 + 18 * θ + 12) := rfl

@[simp] theorem npmWeight₁_one_left (k l : ℕ) : npmWeight₁ 1 k l = 1 := by
  rw [npmWeight₁_def, Real.rpow_one, Real.rpow_one]
  ring

@[simp] theorem npmWeight₂_one_left (k l : ℕ) : npmWeight₂ 1 k l = 5 := by
  rw [npmWeight₂_def, Real.rpow_one, Real.rpow_one]
  ring

@[simp] theorem npmWeight₃_one_left (k l : ℕ) : npmWeight₃ 1 k l = 23 := by
  rw [npmWeight₃_def, Real.rpow_one, Real.rpow_one]
  ring

private lemma integral_gridPoint_sub_rpow {α h : ℝ} (hα : -1 < α) (hh : 0 < h)
    {k l : ℕ} (hlk : l ≤ k) :
    (∫ w in gridPoint h l..gridPoint h (l + 1), (gridPoint h (k + 1) - w) ^ α) =
      h ^ (α + 1) / (α + 1) * (((k : ℝ) - l + 1) ^ (α + 1) - ((k : ℝ) - l) ^ (α + 1)) := by
  rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t ^ α) (gridPoint h (k + 1))]
  have ha : gridPoint h (k + 1) - gridPoint h (l + 1) = ((k : ℝ) - l) * h := by
    rw [gridPoint_sub]; push_cast; ring
  have hb : gridPoint h (k + 1) - gridPoint h l = ((k : ℝ) - l + 1) * h := by
    rw [gridPoint_sub]; push_cast; ring
  rw [ha, hb]
  exact integral_sub_gridPoint_rpow hα hh hlk

/-- Exact integral evaluation `\eqref{eq74}`:
$$\int_{s_\ell}^{s_{\ell+1}} (s_{k+1} - \mathfrak{w})^{\theta - 1}\,\mathrm{d}\mathfrak{w} =
\frac{\mathbf{h}^\theta}{\theta} \hat{\Psi}_1(k, \ell, \theta)$$
for $\theta > 0$, $\mathbf{h} > 0$, and $\ell \le k$. -/
theorem integral_sub_rpow_eq_npmWeight₁ {θ h : ℝ} (hθ : 0 < θ) (hh : 0 < h)
    {k l : ℕ} (hlk : l ≤ k) :
    (∫ w in gridPoint h l..gridPoint h (l + 1), (gridPoint h (k + 1) - w) ^ (θ - 1)) =
      h ^ θ / θ * npmWeight₁ θ k l := by
  rw [integral_gridPoint_sub_rpow (by linarith) hh hlk,
    show (θ - 1) + 1 = θ by ring, npmWeight₁_def]

/-- Exact integral evaluation (repaired `\eqref{eq75}`):
$$\int_{s_\ell}^{s_{\ell+1}} (\mathfrak{w} - s_{\ell-2})
(s_{k+1} - \mathfrak{w})^{\theta - 1}\,\mathrm{d}\mathfrak{w} =
\frac{\mathbf{h}^{\theta+1}}{\theta(\theta + 1)} \hat{\Psi}_2(k, \ell, \theta)$$
for $\theta > 0$, $\mathbf{h} > 0$, and $2 \le \ell \le k$. -/
theorem integral_sub_mul_sub_rpow_eq_npmWeight₂ {θ h : ℝ} (hθ : 0 < θ) (hh : 0 < h)
    {k l : ℕ} (hl2 : 2 ≤ l) (hlk : l ≤ k) :
    (∫ w in gridPoint h l..gridPoint h (l + 1),
        (w - gridPoint h (l - 2)) * (gridPoint h (k + 1) - w) ^ (θ - 1)) =
      h ^ (θ + 1) / (θ * (θ + 1)) * npmWeight₂ θ k l := by
  have hu : 0 ≤ (k : ℝ) - l := sub_nonneg.mpr (Nat.cast_le.mpr hlk)
  have hle : ((k : ℝ) - l) * h ≤ ((k : ℝ) - l + 1) * h := by linarith
  have hrew :
      (∫ w in gridPoint h l..gridPoint h (l + 1),
          (w - gridPoint h (l - 2)) * (gridPoint h (k + 1) - w) ^ (θ - 1)) =
        ∫ t in ((k : ℝ) - l) * h..((k : ℝ) - l + 1) * h,
          (((k : ℝ) - l + 3) * h - t) * t ^ (θ - 1) := by
    have hcongr :
        (∫ w in gridPoint h l..gridPoint h (l + 1),
            (w - gridPoint h (l - 2)) * (gridPoint h (k + 1) - w) ^ (θ - 1)) =
          ∫ w in gridPoint h l..gridPoint h (l + 1),
            (((k : ℝ) - l + 3) * h - (gridPoint h (k + 1) - w)) *
              (gridPoint h (k + 1) - w) ^ (θ - 1) := by
      refine intervalIntegral.integral_congr fun w _ ↦ ?_
      have hdiff : gridPoint h (k + 1) - gridPoint h (l - 2) = ((k : ℝ) - l + 3) * h := by
        rw [gridPoint_sub, Nat.cast_add, Nat.cast_one, Nat.cast_sub hl2,
          show ((2 : ℕ) : ℝ) = 2 by norm_num]
        ring
      rw [← hdiff]
      ring
    rw [hcongr, intervalIntegral.integral_comp_sub_left
      (fun t : ℝ ↦ (((k : ℝ) - l + 3) * h - t) * t ^ (θ - 1)) (gridPoint h (k + 1))]
    have ha : gridPoint h (k + 1) - gridPoint h (l + 1) = ((k : ℝ) - l) * h := by
      rw [gridPoint_sub]; push_cast; ring
    have hb : gridPoint h (k + 1) - gridPoint h l = ((k : ℝ) - l + 1) * h := by
      rw [gridPoint_sub]; push_cast; ring
    rw [ha, hb]
  have hint0 : IntervalIntegrable (fun t : ℝ ↦ t ^ (θ - 1)) volume
      (((k : ℝ) - l) * h) (((k : ℝ) - l + 1) * h) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ t ^ θ) volume
      (((k : ℝ) - l) * h) (((k : ℝ) - l + 1) * h) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hint_t : IntervalIntegrable (fun t : ℝ ↦ t * t ^ (θ - 1)) volume
      (((k : ℝ) - l) * h) (((k : ℝ) - l + 1) * h) := by
    refine hint1.congr fun t ht ↦ ?_
    rw [Set.uIoc_of_le hle] at ht
    exact (rpow_mul_self_sub_one hθ (le_trans (mul_nonneg hu hh.le) ht.1.le)).symm
  have hsplit :
      (∫ t in ((k : ℝ) - l) * h..((k : ℝ) - l + 1) * h,
          (((k : ℝ) - l + 3) * h - t) * t ^ (θ - 1)) =
        ((k : ℝ) - l + 3) * h *
            (∫ t in ((k : ℝ) - l) * h..((k : ℝ) - l + 1) * h, t ^ (θ - 1)) -
          ∫ t in ((k : ℝ) - l) * h..((k : ℝ) - l + 1) * h, t ^ θ := by
    have hfn : (fun t : ℝ ↦ (((k : ℝ) - l + 3) * h - t) * t ^ (θ - 1)) =
        fun t ↦ (((k : ℝ) - l + 3) * h) * t ^ (θ - 1) - t * t ^ (θ - 1) := funext fun t ↦ by ring
    rw [hfn, intervalIntegral.integral_sub (hint0.const_mul _) hint_t,
      intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hle] at ht
    exact rpow_mul_self_sub_one hθ (le_trans (mul_nonneg hu hh.le) ht.1)
  rw [hrew, hsplit, integral_sub_gridPoint_rpow (by linarith) hh hlk,
    integral_sub_gridPoint_rpow (by linarith) hh hlk]
  have hsub1 : (θ - 1) + 1 = θ := by ring
  have hmul_h : h * h ^ θ = h ^ (θ + 1) := by
    rw [Real.rpow_add hh, Real.rpow_one, mul_comm]
  have hθ1 : θ + 1 ≠ 0 := by linarith
  rw [hsub1, show ((k : ℝ) - l + 3) * h * (h ^ θ / θ *
      (((k : ℝ) - l + 1) ^ θ - ((k : ℝ) - l) ^ θ)) =
      ((k : ℝ) - l + 3) * (h * h ^ θ) / θ *
        (((k : ℝ) - l + 1) ^ θ - ((k : ℝ) - l) ^ θ) by ring, hmul_h]
  set u : ℝ := (k : ℝ) - l
  have halg :
      (u + 3) * h ^ (θ + 1) / θ * ((u + 1) ^ θ - u ^ θ) -
          h ^ (θ + 1) / (θ + 1) * ((u + 1) ^ (θ + 1) - u ^ (θ + 1)) =
        h ^ (θ + 1) / (θ * (θ + 1)) *
          ((u + 3) * (θ + 1) * ((u + 1) ^ θ - u ^ θ) -
            θ * ((u + 1) ^ (θ + 1) - u ^ (θ + 1))) := by
    field_simp [hθ.ne', hθ1]
  rw [halg, npmWeight₂_alg hu hθ, npmWeight₂_def]

/-- Exact integral evaluation `\eqref{eq76}`:
$$\int_{s_\ell}^{s_{\ell+1}} (\mathfrak{w} - s_{\ell-2})(\mathfrak{w} - s_{\ell-1})
(s_{k+1} - \mathfrak{w})^{\theta - 1}\,\mathrm{d}\mathfrak{w} =
\frac{\mathbf{h}^{\theta+2}}{\theta(\theta + 1)(\theta + 2)} \hat{\Psi}_3(k, \ell, \theta)$$
for $\theta > 0$, $\mathbf{h} > 0$, and $2 \le \ell \le k$. -/
theorem integral_quadratic_mul_sub_rpow_eq_npmWeight₃ {θ h : ℝ} (hθ : 0 < θ) (hh : 0 < h)
    {k l : ℕ} (hl2 : 2 ≤ l) (hlk : l ≤ k) :
    (∫ w in gridPoint h l..gridPoint h (l + 1),
        (w - gridPoint h (l - 2)) * (w - gridPoint h (l - 1)) *
          (gridPoint h (k + 1) - w) ^ (θ - 1)) =
      h ^ (θ + 2) / (θ * (θ + 1) * (θ + 2)) * npmWeight₃ θ k l := by
  have hl1 : 1 ≤ l := le_trans (by decide : 1 ≤ 2) hl2
  have hu : 0 ≤ (k : ℝ) - l := sub_nonneg.mpr (Nat.cast_le.mpr hlk)
  have hle : ((k : ℝ) - l) * h ≤ ((k : ℝ) - l + 1) * h := by linarith
  let c₂ : ℝ := ((k : ℝ) - l + 3) * ((k : ℝ) - l + 2) * h ^ 2
  let c₁ : ℝ := (2 * ((k : ℝ) - l) + 5) * h
  have hrew :
      (∫ w in gridPoint h l..gridPoint h (l + 1),
          (w - gridPoint h (l - 2)) * (w - gridPoint h (l - 1)) *
            (gridPoint h (k + 1) - w) ^ (θ - 1)) =
        ∫ t in ((k : ℝ) - l) * h..((k : ℝ) - l + 1) * h,
          (c₂ - c₁ * t + t ^ 2) * t ^ (θ - 1) := by
    have hcongr :
        (∫ w in gridPoint h l..gridPoint h (l + 1),
            (w - gridPoint h (l - 2)) * (w - gridPoint h (l - 1)) *
              (gridPoint h (k + 1) - w) ^ (θ - 1)) =
          ∫ w in gridPoint h l..gridPoint h (l + 1),
            (c₂ - c₁ * (gridPoint h (k + 1) - w) + (gridPoint h (k + 1) - w) ^ 2) *
              (gridPoint h (k + 1) - w) ^ (θ - 1) := by
      refine intervalIntegral.integral_congr fun w _ ↦ ?_
      have hd2 : gridPoint h (k + 1) - gridPoint h (l - 2) = ((k : ℝ) - l + 3) * h := by
        rw [gridPoint_sub, Nat.cast_add, Nat.cast_one, Nat.cast_sub hl2,
          show ((2 : ℕ) : ℝ) = 2 by norm_num]
        ring
      have hd1 : gridPoint h (k + 1) - gridPoint h (l - 1) = ((k : ℝ) - l + 2) * h := by
        rw [gridPoint_sub, Nat.cast_add, Nat.cast_one, Nat.cast_sub hl1, Nat.cast_one]
        ring
      have hquad :
          (w - gridPoint h (l - 2)) * (w - gridPoint h (l - 1)) =
            c₂ - c₁ * (gridPoint h (k + 1) - w) + (gridPoint h (k + 1) - w) ^ 2 := by
        have hw2 : w - gridPoint h (l - 2) =
            ((k : ℝ) - l + 3) * h - (gridPoint h (k + 1) - w) := by
          rw [← hd2]; ring
        have hw1 : w - gridPoint h (l - 1) =
            ((k : ℝ) - l + 2) * h - (gridPoint h (k + 1) - w) := by
          rw [← hd1]; ring
        rw [hw2, hw1]
        dsimp only [c₂, c₁]
        ring
      rw [hquad]
    rw [hcongr, intervalIntegral.integral_comp_sub_left
      (fun t : ℝ ↦ (c₂ - c₁ * t + t ^ 2) * t ^ (θ - 1)) (gridPoint h (k + 1))]
    have ha : gridPoint h (k + 1) - gridPoint h (l + 1) = ((k : ℝ) - l) * h := by
      rw [gridPoint_sub]; push_cast; ring
    have hb : gridPoint h (k + 1) - gridPoint h l = ((k : ℝ) - l + 1) * h := by
      rw [gridPoint_sub]; push_cast; ring
    rw [ha, hb]
  have hint0 : IntervalIntegrable (fun t : ℝ ↦ t ^ (θ - 1)) volume
      (((k : ℝ) - l) * h) (((k : ℝ) - l + 1) * h) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ t ^ θ) volume
      (((k : ℝ) - l) * h) (((k : ℝ) - l + 1) * h) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ t ^ (θ + 1)) volume
      (((k : ℝ) - l) * h) (((k : ℝ) - l + 1) * h) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hint_t1 : IntervalIntegrable (fun t : ℝ ↦ c₁ * t * t ^ (θ - 1)) volume
      (((k : ℝ) - l) * h) (((k : ℝ) - l + 1) * h) := by
    refine (hint1.const_mul c₁).congr fun t ht ↦ ?_
    rw [Set.uIoc_of_le hle] at ht
    rw [← rpow_mul_self_sub_one hθ (le_trans (mul_nonneg hu hh.le) ht.1.le)]
    dsimp only [c₁]
    ring
  have hint_t2 : IntervalIntegrable (fun t : ℝ ↦ t ^ 2 * t ^ (θ - 1)) volume
      (((k : ℝ) - l) * h) (((k : ℝ) - l + 1) * h) := by
    refine hint2.congr fun t ht ↦ ?_
    rw [Set.uIoc_of_le hle] at ht
    exact (sq_mul_rpow_sub_one hθ (le_trans (mul_nonneg hu hh.le) ht.1.le)).symm
  have hsplit :
      (∫ t in ((k : ℝ) - l) * h..((k : ℝ) - l + 1) * h,
          (c₂ - c₁ * t + t ^ 2) * t ^ (θ - 1)) =
        c₂ * (∫ t in ((k : ℝ) - l) * h..((k : ℝ) - l + 1) * h, t ^ (θ - 1)) -
          c₁ * (∫ t in ((k : ℝ) - l) * h..((k : ℝ) - l + 1) * h, t ^ θ) +
          (∫ t in ((k : ℝ) - l) * h..((k : ℝ) - l + 1) * h, t ^ (θ + 1)) := by
    have hfn : (fun t : ℝ ↦ (c₂ - c₁ * t + t ^ 2) * t ^ (θ - 1)) =
        fun t ↦ (c₂ * t ^ (θ - 1) - c₁ * t * t ^ (θ - 1)) + t ^ 2 * t ^ (θ - 1) :=
      funext fun t ↦ by ring
    rw [hfn, intervalIntegral.integral_add ((hint0.const_mul c₂).sub hint_t1) hint_t2,
      intervalIntegral.integral_sub (hint0.const_mul c₂) hint_t1,
      intervalIntegral.integral_const_mul]
    congr 1
    · congr 1
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hle] at ht
      rw [mul_assoc, rpow_mul_self_sub_one hθ (le_trans (mul_nonneg hu hh.le) ht.1)]
    · refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hle] at ht
      exact sq_mul_rpow_sub_one hθ (le_trans (mul_nonneg hu hh.le) ht.1)
  rw [hrew, hsplit, integral_sub_gridPoint_rpow (by linarith) hh hlk,
    integral_sub_gridPoint_rpow (by linarith) hh hlk,
    integral_sub_gridPoint_rpow (by linarith) hh hlk]
  have hsub1 : (θ - 1) + 1 = θ := by ring
  have hadd2 : (θ + 1) + 1 = θ + 2 := by ring
  have hp2 : h ^ 2 * h ^ θ = h ^ (θ + 2) := by
    rw [Real.rpow_add hh, Real.rpow_two]; ring
  have hp1 : h * h ^ (θ + 1) = h ^ (θ + 2) := by
    rw [Real.rpow_add hh, Real.rpow_add hh, Real.rpow_one, Real.rpow_two]; ring
  have hθ1 : θ + 1 ≠ 0 := by linarith
  have hθ2 : θ + 2 ≠ 0 := by linarith
  rw [hsub1, hadd2]
  dsimp only [c₂, c₁]
  rw [show ((k : ℝ) - l + 3) * ((k : ℝ) - l + 2) * h ^ 2 * (h ^ θ / θ *
      (((k : ℝ) - l + 1) ^ θ - ((k : ℝ) - l) ^ θ)) =
      ((k : ℝ) - l + 3) * ((k : ℝ) - l + 2) * (h ^ 2 * h ^ θ) / θ *
        (((k : ℝ) - l + 1) ^ θ - ((k : ℝ) - l) ^ θ) by ring,
    show (2 * ((k : ℝ) - l) + 5) * h * (h ^ (θ + 1) / (θ + 1) *
      (((k : ℝ) - l + 1) ^ (θ + 1) - ((k : ℝ) - l) ^ (θ + 1))) =
      (2 * ((k : ℝ) - l) + 5) * (h * h ^ (θ + 1)) / (θ + 1) *
        (((k : ℝ) - l + 1) ^ (θ + 1) - ((k : ℝ) - l) ^ (θ + 1)) by ring,
    hp2, hp1]
  set u : ℝ := (k : ℝ) - l
  have halg :
      (u + 3) * (u + 2) * h ^ (θ + 2) / θ * ((u + 1) ^ θ - u ^ θ) -
          (2 * u + 5) * h ^ (θ + 2) / (θ + 1) * ((u + 1) ^ (θ + 1) - u ^ (θ + 1)) +
          h ^ (θ + 2) / (θ + 2) * ((u + 1) ^ (θ + 2) - u ^ (θ + 2)) =
        h ^ (θ + 2) / (θ * (θ + 1) * (θ + 2)) *
          ((θ + 1) * (θ + 2) * (u + 3) * (u + 2) * ((u + 1) ^ θ - u ^ θ) -
            θ * (θ + 2) * (2 * u + 5) * ((u + 1) ^ (θ + 1) - u ^ (θ + 1)) +
            θ * (θ + 1) * ((u + 1) ^ (θ + 2) - u ^ (θ + 2))) := by
    field_simp [hθ.ne', hθ1, hθ2]
  rw [halg, npmWeight₃_alg hu hθ, npmWeight₃_def]

/-- Exact Newton interpolating polynomial quadrature identity on $[s_\ell, s_{\ell+1}]$:
$$\int_{s_\ell}^{s_{\ell+1}} (s_{k+1} - \mathfrak{w})^{\theta - 1} P_\ell^*(\mathfrak{w})\,
\mathrm{d}\mathfrak{w} =
\frac{\mathbf{h}^\theta}{\theta}\hat{\Psi}_1 g_2 +
\frac{\mathbf{h}^\theta}{\theta(\theta + 1)}\hat{\Psi}_2 (g_1 - g_2) +
\frac{\mathbf{h}^\theta}{2\theta(\theta + 1)(\theta + 2)}\hat{\Psi}_3 (g_0 - 2 g_1 + g_2)$$
for $\theta > 0$, $\mathbf{h} > 0$, and $2 \le \ell \le k$. -/
theorem integral_newtonPoly_mul_rpow_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {θ h : ℝ} (hθ : 0 < θ) (hh : 0 < h) {k l : ℕ} (hl2 : 2 ≤ l)
    (hlk : l ≤ k) (g₂ g₁ g₀ : E) :
    (∫ w in gridPoint h l..gridPoint h (l + 1),
        (gridPoint h (k + 1) - w) ^ (θ - 1) • newtonPoly h l g₂ g₁ g₀ w) =
      (h ^ θ / θ) • (npmWeight₁ θ k l • g₂) +
      (h ^ θ / (θ * (θ + 1))) • (npmWeight₂ θ k l • (g₁ - g₂)) +
      (h ^ θ / (2 * θ * (θ + 1) * (θ + 2))) • (npmWeight₃ θ k l • (g₀ - (2 : ℝ) • g₁ + g₂)) := by
  have hint0 : IntervalIntegrable (fun w : ℝ ↦ (gridPoint h (k + 1) - w) ^ (θ - 1)) volume
      (gridPoint h l) (gridPoint h (l + 1)) := by
    have hr := (intervalIntegral.intervalIntegrable_rpow' (r := θ - 1) (by linarith)
      (a := gridPoint h (k + 1) - gridPoint h l)
      (b := gridPoint h (k + 1) - gridPoint h (l + 1))).comp_sub_left (gridPoint h (k + 1))
    simpa only [sub_sub_cancel] using hr
  have hint1 : IntervalIntegrable
      (fun w : ℝ ↦ (gridPoint h (k + 1) - w) ^ (θ - 1) * ((w - gridPoint h (l - 2)) / h))
      volume (gridPoint h l) (gridPoint h (l + 1)) :=
    hint0.mul_continuousOn ((continuous_id.sub continuous_const).div_const h).continuousOn
  have hint2 : IntervalIntegrable
      (fun w : ℝ ↦ (gridPoint h (k + 1) - w) ^ (θ - 1) *
        (((w - gridPoint h (l - 2)) * (w - gridPoint h (l - 1))) / (2 * h ^ 2)))
      volume (gridPoint h l) (gridPoint h (l + 1)) :=
    hint0.mul_continuousOn
      (((continuous_id.sub continuous_const).mul (continuous_id.sub continuous_const)).div_const
        (2 * h ^ 2)).continuousOn
  have hsplit :
      (∫ w in gridPoint h l..gridPoint h (l + 1),
          (gridPoint h (k + 1) - w) ^ (θ - 1) • newtonPoly h l g₂ g₁ g₀ w) =
        (∫ w in gridPoint h l..gridPoint h (l + 1), (gridPoint h (k + 1) - w) ^ (θ - 1)) • g₂ +
        (∫ w in gridPoint h l..gridPoint h (l + 1),
            (gridPoint h (k + 1) - w) ^ (θ - 1) * ((w - gridPoint h (l - 2)) / h)) • (g₁ - g₂) +
        (∫ w in gridPoint h l..gridPoint h (l + 1),
            (gridPoint h (k + 1) - w) ^ (θ - 1) *
              (((w - gridPoint h (l - 2)) * (w - gridPoint h (l - 1))) / (2 * h ^ 2))) •
          (g₀ - (2 : ℝ) • g₁ + g₂) := by
    have hfn :
        (fun w : ℝ ↦ (gridPoint h (k + 1) - w) ^ (θ - 1) • newtonPoly h l g₂ g₁ g₀ w) =
          fun w ↦
            ((gridPoint h (k + 1) - w) ^ (θ - 1)) • g₂ +
            ((gridPoint h (k + 1) - w) ^ (θ - 1) * ((w - gridPoint h (l - 2)) / h)) • (g₁ - g₂) +
            ((gridPoint h (k + 1) - w) ^ (θ - 1) *
              (((w - gridPoint h (l - 2)) * (w - gridPoint h (l - 1))) / (2 * h ^ 2))) •
              (g₀ - (2 : ℝ) • g₁ + g₂) := by
      ext w
      rw [newtonPoly_def, smul_add, smul_add, smul_smul, smul_smul]
    rw [hfn, intervalIntegral.integral_add
        ((hint0.smul_continuousOn continuousOn_const).add
          (hint1.smul_continuousOn continuousOn_const))
        (hint2.smul_continuousOn continuousOn_const),
      intervalIntegral.integral_add (hint0.smul_continuousOn continuousOn_const)
        (hint1.smul_continuousOn continuousOn_const),
      intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const,
      intervalIntegral.integral_smul_const]
  have hi1 :
      (∫ w in gridPoint h l..gridPoint h (l + 1),
          (gridPoint h (k + 1) - w) ^ (θ - 1) * ((w - gridPoint h (l - 2)) / h)) =
        h ^ θ / (θ * (θ + 1)) * npmWeight₂ θ k l := by
    have hpull :
        (∫ w in gridPoint h l..gridPoint h (l + 1),
            (gridPoint h (k + 1) - w) ^ (θ - 1) * ((w - gridPoint h (l - 2)) / h)) =
          h⁻¹ * ∫ w in gridPoint h l..gridPoint h (l + 1),
            (w - gridPoint h (l - 2)) * (gridPoint h (k + 1) - w) ^ (θ - 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun w _ ↦ ?_
      ring
    rw [hpull, integral_sub_mul_sub_rpow_eq_npmWeight₂ hθ hh hl2 hlk, Real.rpow_add hh,
      Real.rpow_one]
    field_simp [hh.ne']
  have hi2 :
      (∫ w in gridPoint h l..gridPoint h (l + 1),
          (gridPoint h (k + 1) - w) ^ (θ - 1) *
            (((w - gridPoint h (l - 2)) * (w - gridPoint h (l - 1))) / (2 * h ^ 2))) =
        h ^ θ / (2 * θ * (θ + 1) * (θ + 2)) * npmWeight₃ θ k l := by
    have hpull :
        (∫ w in gridPoint h l..gridPoint h (l + 1),
            (gridPoint h (k + 1) - w) ^ (θ - 1) *
              (((w - gridPoint h (l - 2)) * (w - gridPoint h (l - 1))) / (2 * h ^ 2))) =
          (2 * h ^ 2)⁻¹ * ∫ w in gridPoint h l..gridPoint h (l + 1),
            (w - gridPoint h (l - 2)) * (w - gridPoint h (l - 1)) *
              (gridPoint h (k + 1) - w) ^ (θ - 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun w _ ↦ ?_
      ring
    rw [hpull, integral_quadratic_mul_sub_rpow_eq_npmWeight₃ hθ hh hl2 hlk, Real.rpow_add hh,
      Real.rpow_two]
    field_simp [hh.ne']
  rw [hsplit, integral_sub_rpow_eq_npmWeight₁ hθ hh hlk, hi1, hi2, smul_smul, smul_smul,
    smul_smul]

/-- Counterexample refuting the literal misprint in `\eqref{eq75}` at $\theta = \mathbf{h} = 1$,
$k = \ell = 2$: the integral evaluates to $5/2$ whereas the printed expression evaluates to
$-1/2$. -/
theorem not_eq75_literal :
    (∫ w in gridPoint 1 2..gridPoint 1 3,
        (w - gridPoint 1 0) * (gridPoint 1 3 - w) ^ ((1 : ℝ) - 1)) ≠
      (1 ^ (1 + 1) / (1 * (1 + 1))) *
        (((2 : ℝ) - 2 + 1) ^ 1 * ((2 : ℝ) - 2 + 3 + 2 * 1) -
          ((2 : ℝ) - 2 + 1) ^ 1 * ((2 : ℝ) - 2 + 3 + 3 * 1)) := by
  have hLHS :
      (∫ w in gridPoint 1 2..gridPoint 1 3,
          (w - gridPoint 1 0) * (gridPoint 1 3 - w) ^ ((1 : ℝ) - 1)) = 5 / 2 := by
    have h :
        (∫ w in gridPoint 1 2..gridPoint 1 (2 + 1),
            (w - gridPoint 1 (2 - 2)) * (gridPoint 1 (2 + 1) - w) ^ ((1 : ℝ) - 1)) = 5 / 2 := by
      rw [integral_sub_mul_sub_rpow_eq_npmWeight₂ zero_lt_one zero_lt_one (le_refl 2) (le_refl 2)]
      norm_num [npmWeight₂_def]
    exact h
  rw [hLHS]
  norm_num

/-- General Newton polynomial update step $k \mapsto k + 1$ (`\eqref{eq78}`) for a vector field
$Q : \mathbb{R} \to E \to E$. -/
noncomputable def npmStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : ℝ → E → E) (θ σ h : ℝ) (K₀ : E) (L : ℕ → E) (k : ℕ) : E :=
  K₀ + ((1 - θ) * σ * (gridPoint h k) ^ (σ - 1) / abConst θ) • Q (gridPoint h k) (L k) +
    (θ * σ * h ^ θ / (abConst θ * Real.Gamma (θ + 1))) •
      ∑ l ∈ Finset.Icc 2 k,
        npmWeight₁ θ k l •
          ((gridPoint h (l - 2)) ^ (σ - 1) • Q (gridPoint h (l - 2)) (L (l - 2))) +
    (θ * σ * h ^ θ / (abConst θ * Real.Gamma (θ + 2))) •
      ∑ l ∈ Finset.Icc 2 k,
        npmWeight₂ θ k l •
          ((gridPoint h (l - 1)) ^ (σ - 1) • Q (gridPoint h (l - 1)) (L (l - 1)) -
           (gridPoint h (l - 2)) ^ (σ - 1) • Q (gridPoint h (l - 2)) (L (l - 2))) +
    (θ * σ * h ^ θ / (2 * abConst θ * Real.Gamma (θ + 3))) •
      ∑ l ∈ Finset.Icc 2 k,
        npmWeight₃ θ k l •
          ((gridPoint h l) ^ (σ - 1) • Q (gridPoint h l) (L l) -
           (2 : ℝ) • ((gridPoint h (l - 1)) ^ (σ - 1) • Q (gridPoint h (l - 1)) (L (l - 1))) +
           (gridPoint h (l - 2)) ^ (σ - 1) • Q (gridPoint h (l - 2)) (L (l - 2)))

/-- Definitional unfolding of `PollutedLake.npmStep`. -/
lemma npmStep_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : ℝ → E → E) (θ σ h : ℝ) (K₀ : E) (L : ℕ → E) (k : ℕ) :
    npmStep Q θ σ h K₀ L k =
      K₀ + ((1 - θ) * σ * (gridPoint h k) ^ (σ - 1) / abConst θ) • Q (gridPoint h k) (L k) +
        (θ * σ * h ^ θ / (abConst θ * Real.Gamma (θ + 1))) •
          ∑ l ∈ Finset.Icc 2 k,
            npmWeight₁ θ k l •
              ((gridPoint h (l - 2)) ^ (σ - 1) • Q (gridPoint h (l - 2)) (L (l - 2))) +
        (θ * σ * h ^ θ / (abConst θ * Real.Gamma (θ + 2))) •
          ∑ l ∈ Finset.Icc 2 k,
            npmWeight₂ θ k l •
              ((gridPoint h (l - 1)) ^ (σ - 1) • Q (gridPoint h (l - 1)) (L (l - 1)) -
               (gridPoint h (l - 2)) ^ (σ - 1) • Q (gridPoint h (l - 2)) (L (l - 2))) +
        (θ * σ * h ^ θ / (2 * abConst θ * Real.Gamma (θ + 3))) •
          ∑ l ∈ Finset.Icc 2 k,
            npmWeight₃ θ k l •
              ((gridPoint h l) ^ (σ - 1) • Q (gridPoint h l) (L l) -
               (2 : ℝ) • ((gridPoint h (l - 1)) ^ (σ - 1) • Q (gridPoint h (l - 1)) (L (l - 1))) +
               (gridPoint h (l - 2)) ^ (σ - 1) • Q (gridPoint h (l - 2)) (L (l - 2))) := rfl

/-- Derivation of `PollutedLake.npmStep` (`\eqref{eq78}`) from the piecewise Newton polynomial
quadrature of the weighted star kernel $\mathbb{Q}^*$ on $[s_\ell, s_{\ell+1}]$ for
$2 \le \ell \le k$. -/
theorem npmStep_eq_discretized_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (Q : ℝ → E → E) {θ h : ℝ} (hθ : 0 < θ) (hh : 0 < h) (σ : ℝ) (K₀ : E)
    (L : ℕ → E) (k : ℕ) :
    K₀ + ((1 - θ) / abConst θ) • ffmlStarKernel σ Q (gridPoint h k) (L k) +
      (θ / (abConst θ * Real.Gamma θ)) • ∑ l ∈ Finset.Icc 2 k,
        ∫ w in gridPoint h l..gridPoint h (l + 1),
          (gridPoint h (k + 1) - w) ^ (θ - 1) •
            newtonPoly h l
              (ffmlStarKernel σ Q (gridPoint h (l - 2)) (L (l - 2)))
              (ffmlStarKernel σ Q (gridPoint h (l - 1)) (L (l - 1)))
              (ffmlStarKernel σ Q (gridPoint h l) (L l)) w =
      npmStep Q θ σ h K₀ L k := by
  have hGθ : Real.Gamma θ ≠ 0 := (Real.Gamma_pos_of_pos hθ).ne'
  have hθ1 : θ + 1 ≠ 0 := by linarith
  have hθ2 : θ + 2 ≠ 0 := by linarith
  have hG1 : Real.Gamma (θ + 1) = θ * Real.Gamma θ := Real.Gamma_add_one hθ.ne'
  have hG2 : Real.Gamma (θ + 2) = (θ + 1) * (θ * Real.Gamma θ) := by
    rw [show θ + 2 = (θ + 1) + 1 by ring, Real.Gamma_add_one hθ1, hG1]
  have hG3 : Real.Gamma (θ + 3) = (θ + 2) * ((θ + 1) * (θ * Real.Gamma θ)) := by
    rw [show θ + 3 = (θ + 2) + 1 by ring, Real.Gamma_add_one hθ2, hG2]
  have hp1 : (θ / (abConst θ * Real.Gamma θ)) * (h ^ θ / θ * σ) =
      θ * σ * h ^ θ / (abConst θ * Real.Gamma (θ + 1)) := by
    rw [hG1]
    by_cases hab : abConst θ = 0
    · simp [hab]
    · field_simp [hab, hGθ, hθ.ne']
  have hp2 : (θ / (abConst θ * Real.Gamma θ)) * (h ^ θ / (θ * (θ + 1)) * σ) =
      θ * σ * h ^ θ / (abConst θ * Real.Gamma (θ + 2)) := by
    rw [hG2]
    by_cases hab : abConst θ = 0
    · simp [hab]
    · field_simp [hab, hGθ, hθ.ne', hθ1]
  have hp3 : (θ / (abConst θ * Real.Gamma θ)) * (h ^ θ / (2 * θ * (θ + 1) * (θ + 2)) * σ) =
      θ * σ * h ^ θ / (2 * abConst θ * Real.Gamma (θ + 3)) := by
    rw [hG3]
    by_cases hab : abConst θ = 0
    · simp [hab]
    · field_simp [hab, hGθ, hθ.ne', hθ1, hθ2]
  have hsum :
      (∑ l ∈ Finset.Icc 2 k,
          ∫ w in gridPoint h l..gridPoint h (l + 1),
            (gridPoint h (k + 1) - w) ^ (θ - 1) •
              newtonPoly h l
                (ffmlStarKernel σ Q (gridPoint h (l - 2)) (L (l - 2)))
                (ffmlStarKernel σ Q (gridPoint h (l - 1)) (L (l - 1)))
                (ffmlStarKernel σ Q (gridPoint h l) (L l)) w) =
        (h ^ θ / θ * σ) •
          (∑ l ∈ Finset.Icc 2 k,
            npmWeight₁ θ k l •
              ((gridPoint h (l - 2)) ^ (σ - 1) • Q (gridPoint h (l - 2)) (L (l - 2)))) +
        (h ^ θ / (θ * (θ + 1)) * σ) •
          (∑ l ∈ Finset.Icc 2 k,
            npmWeight₂ θ k l •
              ((gridPoint h (l - 1)) ^ (σ - 1) • Q (gridPoint h (l - 1)) (L (l - 1)) -
               (gridPoint h (l - 2)) ^ (σ - 1) • Q (gridPoint h (l - 2)) (L (l - 2)))) +
        (h ^ θ / (2 * θ * (θ + 1) * (θ + 2)) * σ) •
          (∑ l ∈ Finset.Icc 2 k,
            npmWeight₃ θ k l •
              ((gridPoint h l) ^ (σ - 1) • Q (gridPoint h l) (L l) -
               (2 : ℝ) • ((gridPoint h (l - 1)) ^ (σ - 1) • Q (gridPoint h (l - 1)) (L (l - 1))) +
               (gridPoint h (l - 2)) ^ (σ - 1) • Q (gridPoint h (l - 2)) (L (l - 2)))) := by
    have hcongr :
        (∑ l ∈ Finset.Icc 2 k,
            ∫ w in gridPoint h l..gridPoint h (l + 1),
              (gridPoint h (k + 1) - w) ^ (θ - 1) •
                newtonPoly h l
                  (ffmlStarKernel σ Q (gridPoint h (l - 2)) (L (l - 2)))
                  (ffmlStarKernel σ Q (gridPoint h (l - 1)) (L (l - 1)))
                  (ffmlStarKernel σ Q (gridPoint h l) (L l)) w) =
          ∑ l ∈ Finset.Icc 2 k,
            ((h ^ θ / θ * σ) •
              (npmWeight₁ θ k l •
                ((gridPoint h (l - 2)) ^ (σ - 1) • Q (gridPoint h (l - 2)) (L (l - 2)))) +
             (h ^ θ / (θ * (θ + 1)) * σ) •
              (npmWeight₂ θ k l •
                ((gridPoint h (l - 1)) ^ (σ - 1) • Q (gridPoint h (l - 1)) (L (l - 1)) -
                 (gridPoint h (l - 2)) ^ (σ - 1) • Q (gridPoint h (l - 2)) (L (l - 2)))) +
             (h ^ θ / (2 * θ * (θ + 1) * (θ + 2)) * σ) •
              (npmWeight₃ θ k l •
                ((gridPoint h l) ^ (σ - 1) • Q (gridPoint h l) (L l) -
                 (2 : ℝ) •
                   ((gridPoint h (l - 1)) ^ (σ - 1) • Q (gridPoint h (l - 1)) (L (l - 1))) +
                 (gridPoint h (l - 2)) ^ (σ - 1) • Q (gridPoint h (l - 2)) (L (l - 2))))) := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Finset.mem_Icc] at hl
      rw [integral_newtonPoly_mul_rpow_eq hθ hh hl.1 hl.2]
      simp only [ffmlStarKernel_def, smul_sub, smul_add, smul_smul]
      refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) ?_ ?_) ?_
      · congr 1; ring
      · refine congr_arg₂ (· - ·) ?_ ?_ <;> (congr 1; ring)
      · refine congr_arg₂ (· + ·) (congr_arg₂ (· - ·) ?_ ?_) ?_ <;> (congr 1; ring)
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.smul_sum,
      ← Finset.smul_sum, ← Finset.smul_sum]
  rw [npmStep_def, hsum, smul_add, smul_add, smul_smul, smul_smul, smul_smul, hp1, hp2, hp3,
    ffmlStarKernel_def, smul_smul,
    show (1 - θ) / abConst θ * (σ * (gridPoint h k) ^ (σ - 1)) =
      (1 - θ) * σ * (gridPoint h k) ^ (σ - 1) / abConst θ by ring]
  simp only [add_assoc]

/-- Newton polynomial update step specialized to a compartmental `LakeNetwork` with source $c$. -/
noncomputable def npmStepNetwork (N : LakeNetwork) (c : ℝ → ℝ) (θ σ h : ℝ)
    (K₀ : LakeState) (L : ℕ → LakeState) (k : ℕ) : LakeState :=
  npmStep (N.rhs c) θ σ h K₀ L k

/-- Definitional unfolding of `PollutedLake.npmStepNetwork`. -/
lemma npmStepNetwork_def (N : LakeNetwork) (c : ℝ → ℝ) (θ σ h : ℝ)
    (K₀ : LakeState) (L : ℕ → LakeState) (k : ℕ) :
    npmStepNetwork N c θ σ h K₀ L k = npmStep (N.rhs c) θ σ h K₀ L k := rfl

/-- Componentwise expansion of `PollutedLake.npmStepNetwork`, matching `\eqref{eq710}`,
`\eqref{eq711}`, and `\eqref{eq712}` verbatim in coordinates `0`, `1`, and `2`. -/
theorem npmStepNetwork_comp (N : LakeNetwork) (c : ℝ → ℝ) (θ σ h : ℝ)
    (K₀ : LakeState) (L : ℕ → LakeState) (k : ℕ) :
    ((npmStepNetwork N c θ σ h K₀ L k) 0 =
      K₀ 0 + (1 - θ) * σ * (gridPoint h k) ^ (σ - 1) / abConst θ *
          N.rhs₁ c (gridPoint h k) (L k) +
        θ * σ * h ^ θ / (abConst θ * Real.Gamma (θ + 1)) *
          ∑ l ∈ Finset.Icc 2 k,
            (gridPoint h (l - 2)) ^ (σ - 1) * N.rhs₁ c (gridPoint h (l - 2)) (L (l - 2)) *
              npmWeight₁ θ k l +
        θ * σ * h ^ θ / (abConst θ * Real.Gamma (θ + 2)) *
          ∑ l ∈ Finset.Icc 2 k,
            ((gridPoint h (l - 1)) ^ (σ - 1) * N.rhs₁ c (gridPoint h (l - 1)) (L (l - 1)) -
              (gridPoint h (l - 2)) ^ (σ - 1) * N.rhs₁ c (gridPoint h (l - 2)) (L (l - 2))) *
              npmWeight₂ θ k l +
        θ * σ * h ^ θ / (2 * abConst θ * Real.Gamma (θ + 3)) *
          ∑ l ∈ Finset.Icc 2 k,
            ((gridPoint h l) ^ (σ - 1) * N.rhs₁ c (gridPoint h l) (L l) -
              2 * ((gridPoint h (l - 1)) ^ (σ - 1) *
                N.rhs₁ c (gridPoint h (l - 1)) (L (l - 1))) +
              (gridPoint h (l - 2)) ^ (σ - 1) * N.rhs₁ c (gridPoint h (l - 2)) (L (l - 2))) *
              npmWeight₃ θ k l) ∧
    ((npmStepNetwork N c θ σ h K₀ L k) 1 =
      K₀ 1 + (1 - θ) * σ * (gridPoint h k) ^ (σ - 1) / abConst θ * N.rhs₂ (L k) +
        θ * σ * h ^ θ / (abConst θ * Real.Gamma (θ + 1)) *
          ∑ l ∈ Finset.Icc 2 k,
            (gridPoint h (l - 2)) ^ (σ - 1) * N.rhs₂ (L (l - 2)) * npmWeight₁ θ k l +
        θ * σ * h ^ θ / (abConst θ * Real.Gamma (θ + 2)) *
          ∑ l ∈ Finset.Icc 2 k,
            ((gridPoint h (l - 1)) ^ (σ - 1) * N.rhs₂ (L (l - 1)) -
              (gridPoint h (l - 2)) ^ (σ - 1) * N.rhs₂ (L (l - 2))) * npmWeight₂ θ k l +
        θ * σ * h ^ θ / (2 * abConst θ * Real.Gamma (θ + 3)) *
          ∑ l ∈ Finset.Icc 2 k,
            ((gridPoint h l) ^ (σ - 1) * N.rhs₂ (L l) -
              2 * ((gridPoint h (l - 1)) ^ (σ - 1) * N.rhs₂ (L (l - 1))) +
              (gridPoint h (l - 2)) ^ (σ - 1) * N.rhs₂ (L (l - 2))) * npmWeight₃ θ k l) ∧
    ((npmStepNetwork N c θ σ h K₀ L k) 2 =
      K₀ 2 + (1 - θ) * σ * (gridPoint h k) ^ (σ - 1) / abConst θ * N.rhs₃ (L k) +
        θ * σ * h ^ θ / (abConst θ * Real.Gamma (θ + 1)) *
          ∑ l ∈ Finset.Icc 2 k,
            (gridPoint h (l - 2)) ^ (σ - 1) * N.rhs₃ (L (l - 2)) * npmWeight₁ θ k l +
        θ * σ * h ^ θ / (abConst θ * Real.Gamma (θ + 2)) *
          ∑ l ∈ Finset.Icc 2 k,
            ((gridPoint h (l - 1)) ^ (σ - 1) * N.rhs₃ (L (l - 1)) -
              (gridPoint h (l - 2)) ^ (σ - 1) * N.rhs₃ (L (l - 2))) * npmWeight₂ θ k l +
        θ * σ * h ^ θ / (2 * abConst θ * Real.Gamma (θ + 3)) *
          ∑ l ∈ Finset.Icc 2 k,
            ((gridPoint h l) ^ (σ - 1) * N.rhs₃ (L l) -
              2 * ((gridPoint h (l - 1)) ^ (σ - 1) * N.rhs₃ (L (l - 1))) +
              (gridPoint h (l - 2)) ^ (σ - 1) * N.rhs₃ (L (l - 2))) * npmWeight₃ θ k l) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [npmStepNetwork_def, npmStep_def]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lakeState_sum_apply,
      PiLp.sub_apply, LakeNetwork.rhs_zero, LakeNetwork.rhs_one, LakeNetwork.rhs_two]
    refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) (congr_arg₂ (· + ·) rfl ?_) ?_) ?_ <;>
    · congr 1
      exact Finset.sum_congr rfl fun l _ ↦ by ring

private lemma npmStep_congr_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : ℝ → E → E) (θ σ h : ℝ) (K₀ : E) {L₁ L₂ : ℕ → E} {k : ℕ}
    (hL : ∀ j ≤ k, L₁ j = L₂ j) :
    npmStep Q θ σ h K₀ L₁ k = npmStep Q θ σ h K₀ L₂ k := by
  rw [npmStep_def, npmStep_def, hL k le_rfl]
  have hterm : ∀ l ∈ Finset.Icc 2 k,
      L₁ l = L₂ l ∧ L₁ (l - 1) = L₂ (l - 1) ∧ L₁ (l - 2) = L₂ (l - 2) := by
    intro l hl
    rw [Finset.mem_Icc] at hl
    exact ⟨hL l hl.2, hL (l - 1) (le_trans (Nat.sub_le l 1) hl.2),
      hL (l - 2) (le_trans (Nat.sub_le l 2) hl.2)⟩
  refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) (congr_arg₂ (· + ·) rfl ?_) ?_) ?_
  · congr 1
    exact Finset.sum_congr rfl fun l hl ↦ by rw [(hterm l hl).2.2]
  · congr 1
    exact Finset.sum_congr rfl fun l hl ↦ by rw [(hterm l hl).2.1, (hterm l hl).2.2]
  · congr 1
    exact Finset.sum_congr rfl fun l hl ↦ by rw [(hterm l hl).1, (hterm l hl).2.1, (hterm l hl).2.2]

/-- Discrete Newton polynomials numerical trajectory $n \mapsto \mathbb{K}_n$ for a
compartmental `LakeNetwork` starting from initial state $K_0$. -/
noncomputable def npmTrajectory (N : LakeNetwork) (c : ℝ → ℝ) (θ σ h : ℝ)
    (K₀ : LakeState) (n : ℕ) : LakeState :=
  (Nat.rec (motive := fun _ ↦ ℕ → LakeState) (fun _ ↦ K₀)
    (fun k prev j ↦ if j ≤ k then prev j else npmStepNetwork N c θ σ h K₀ prev k) n) n

@[simp, grind =] theorem npmTrajectory_zero (N : LakeNetwork) (c : ℝ → ℝ) (θ σ h : ℝ)
    (K₀ : LakeState) :
    npmTrajectory N c θ σ h K₀ 0 = K₀ := rfl

/-- Recurrence relation satisfied by `PollutedLake.npmTrajectory` at step $k + 1$. -/
theorem npmTrajectory_succ (N : LakeNetwork) (c : ℝ → ℝ) (θ σ h : ℝ)
    (K₀ : LakeState) (k : ℕ) :
    npmTrajectory N c θ σ h K₀ (k + 1) =
      npmStepNetwork N c θ σ h K₀ (npmTrajectory N c θ σ h K₀) k := by
  have hk : ¬ (k + 1 ≤ k) := Nat.not_succ_le_self k
  change (if k + 1 ≤ k then _ else _) = _
  simp only [hk, ↓reduceIte, npmStepNetwork_def]
  exact npmStep_congr_of_le (N.rhs c) θ σ h K₀
    (fun j hj ↦ natRecPrefix_eq K₀ (npmStepNetwork N c θ σ h K₀) k j hj)

/-- Counterexample refuting the literal misprint in `\eqref{eq77}` on `biazarLakeNetwork` with
linear pollutant input $c(s) = s$, $\theta = \sigma = \mathbf{h} = 1$, $K_0 = 0$, $L = 0$, and
$k = 2$: the misprinted $\hat{\Psi}_2$ coefficient disagrees with the `0`-th coordinate of
`npmStepNetwork` (which yields $19/3$ instead of $10/3$). -/
theorem not_eq77_literal :
    let K₀ : LakeState := 0
    let L : ℕ → LakeState := fun _ ↦ 0
    let θ : ℝ := 1
    let σ : ℝ := 1
    let h : ℝ := 1
    let k : ℕ := 2
    (npmStepNetwork biazarLakeNetwork id θ σ h K₀ L k) 0 ≠
      K₀ 0 + (1 - θ) / abConst θ * starRhs biazarLakeNetwork id σ (gridPoint h k) (L k) 0 +
        θ * h ^ θ / (abConst θ * Real.Gamma (θ + 1)) *
          ∑ l ∈ Finset.Icc 2 k,
            starRhs biazarLakeNetwork id σ (gridPoint h (l - 2)) (L (l - 2)) 0 *
              npmWeight₁ θ k l +
        θ * h ^ θ / (abConst θ * Real.Gamma (θ + 2)) *
          ∑ l ∈ Finset.Icc 2 k,
            (starRhs biazarLakeNetwork id σ (gridPoint h (l - 1)) (L (l - 1)) 0 -
              starRhs biazarLakeNetwork id σ (gridPoint h (l - 2)) (L (l - 2)) 0) *
              (((k : ℝ) - l + 1) ^ θ * ((k : ℝ) - l + 3 + 2 * θ) -
                ((k : ℝ) - l + 1) ^ θ * ((k : ℝ) - l + 3 + 3 * θ)) +
        θ * h ^ θ / (2 * abConst θ * Real.Gamma (θ + 3)) *
          ∑ l ∈ Finset.Icc 2 k,
            (starRhs biazarLakeNetwork id σ (gridPoint h l) (L l) 0 -
              2 * starRhs biazarLakeNetwork id σ (gridPoint h (l - 1)) (L (l - 1)) 0 +
              starRhs biazarLakeNetwork id σ (gridPoint h (l - 2)) (L (l - 2)) 0) *
              npmWeight₃ θ k l := by
  dsimp only
  have hcomp := (npmStepNetwork_comp biazarLakeNetwork id 1 1 1 0 (fun _ ↦ 0) 2).1
  have hr0 : biazarLakeNetwork.rhs₁ id (gridPoint 1 0) 0 = 0 := by
    simp [LakeNetwork.rhs₁_def]
  have hr1 : biazarLakeNetwork.rhs₁ id (gridPoint 1 1) 0 = 1 := by
    simp [LakeNetwork.rhs₁_def, gridPoint_def]
  have hr2 : biazarLakeNetwork.rhs₁ id (gridPoint 1 2) 0 = 2 := by
    simp [LakeNetwork.rhs₁_def, gridPoint_def]
  have hG2 : Real.Gamma ((1 : ℝ) + 1) = 1 := by
    rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  have hG3 : Real.Gamma ((1 : ℝ) + 2) = 2 := by
    rw [show (1 : ℝ) + 2 = (1 + 1) + 1 by ring, Real.Gamma_add_one (by norm_num), hG2]
    norm_num
  have hG4 : Real.Gamma ((1 : ℝ) + 3) = 6 := by
    rw [show (1 : ℝ) + 3 = (1 + 2) + 1 by ring, Real.Gamma_add_one (by norm_num), hG3]
    norm_num
  rw [hcomp]
  simp only [Finset.Icc_self, Finset.sum_singleton, sub_self, Real.rpow_zero, mul_one, one_mul,
    zero_mul, sub_zero, zero_add, abConst_one, div_one, hG2, hG3, hG4, hr0, hr1, hr2,
    starRhs_zero, npmWeight₁_one_left, npmWeight₂_one_left, npmWeight₃_one_left,
    PiLp.zero_apply]
  norm_num

end Papers.arxiv_2406_12856
