module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengwei Xu, Yu-Hong Dai, Xin-Wei Liu, Bo
   Wang, "Enhanced Barrier-Smoothing Technique for Bilevel Optimization with Nonsmooth
   Mappings", arXiv:2408.09661v2, https://arxiv.org/abs/2408.09661v2. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09661.SBALDefs

/-!
# Algebraic, Complementarity, and Differential Properties of SBAL Mappings

Algebraic identities, perturbed complementarity equivalence, weight bounds, and Fréchet/gradient
formulas for the smoothing barrier augmented Lagrangian (SBAL) auxiliary mappings $z_i$ and
$\kappa_i$ and the combined KKT perturbation mapping $C^{r,\rho}$.

## Main declarations

- `Papers.arxiv_2408_09661.BilevelProblem.sbalZ_nonneg`, `sbalZ_pos`, `sbalKappa_nonneg`,
  `sbalKappa_pos`, `sbalZ_add_lowerIneq_eq_sub`, `sbalZ_mul_sbalKappa`: nonnegativity, strict
  positivity, and product identities.
- `Papers.arxiv_2408_09661.BilevelProblem.sbalZ_add_lowerIneq_eq_zero_iff`,
  `sbalMapC_eq_zero_iff`: perturbed complementarity equivalences.
- `Papers.arxiv_2408_09661.BilevelProblem.sbalWeight_mem_Icc`,
  `sbalWeight_eq_neg_div_of_mapC_eq_zero`: weight bounds $w_i^{r,\rho} \in [0, 1]$ and solution
  identity with positive denominator guard.
- `Papers.arxiv_2408_09661.BilevelProblem.hasGradientAt_sbalZ_xy`, `hasGradientAt_sbalKappa_xy`,
  `hasGradientAt_sbalZ_s`, `hasGradientAt_sbalKappa_s`, `differentiableAt_sbalZ_rho`,
  `differentiableAt_sbalKappa_rho`: partial gradients and differentiability of $z_i$ and
  $\kappa_i$.
- `Papers.arxiv_2408_09661.BilevelProblem.isMinOn_sbalAugLagrangian_z`,
  `hasGradientAt_sbalReducedObj_y`, `hasGradientAt_sbalReducedObj_s`: strict minimization of
  $f_r^\rho$ in $z > 0$ at $z(x, y, s, r, \rho)$ and partial gradients
  $\nabla_y \tilde{f}_r^\rho = \phi^{r,\rho}$ and $\nabla_s \tilde{f}_r^\rho = \psi^{r,\rho}$.

## Source correspondence

- `arXiv:2408.09661v2`, Section 2.2 (`\label{zkproperty}`, lines 869-885).
- `arXiv:2408.09661v2`, Section 3 (`\label{kkt1}`, lines 1071-1080, 1588-1590).

## Formalization Notes

None in this file.
-/

public section

namespace Papers.arxiv_2408_09661

open Filter Topology BigOperators
open scoped Gradient

namespace BilevelProblem

variable {d l m p q : ℕ}

theorem sbalKappa_apply_eq_half_sqrt_add (P : BilevelProblem d l m p q)
    (r ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    P.sbalKappa r ρ x y s i =
      (1 / 2 : ℝ) *
        (Real.sqrt ((ρ * s i + P.lowerIneq x y i) ^ 2 + 4 * r * ρ) +
          (ρ * s i + P.lowerIneq x y i)) := by
  simp only [sbalKappa_apply, sbalZ_apply]
  ring

theorem sbalZ_add_sbalKappa_apply (P : BilevelProblem d l m p q)
    (r ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    P.sbalZ r ρ x y s i + P.sbalKappa r ρ x y s i =
      Real.sqrt ((ρ * s i + P.lowerIneq x y i) ^ 2 + 4 * r * ρ) := by
  rw [sbalKappa_apply_eq_half_sqrt_add, sbalZ_apply]
  ring

private lemma abs_le_sqrt_sq_add {a b : ℝ} (hb : 0 ≤ b) :
    |a| ≤ Real.sqrt (a ^ 2 + b) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith)

/-- Nonnegativity $z_i(x, y, s_i, r, \rho) \ge 0$ for $r \ge 0$ and $\rho > 0$. -/
theorem sbalZ_nonneg (P : BilevelProblem d l m p q)
    {r ρ : ℝ} (hr : 0 ≤ r) (hρ : 0 < ρ)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    0 ≤ P.sbalZ r ρ x y s i := by
  rw [sbalZ_apply]
  have hle : ρ * s i + P.lowerIneq x y i ≤
      Real.sqrt ((ρ * s i + P.lowerIneq x y i) ^ 2 + 4 * r * ρ) :=
    (le_abs_self _).trans (abs_le_sqrt_sq_add (by positivity))
  linarith

/-- Strict positivity $z_i(x, y, s_i, r, \rho) > 0$ for $r > 0$ and $\rho > 0$. -/
theorem sbalZ_pos (P : BilevelProblem d l m p q)
    {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    0 < P.sbalZ r ρ x y s i := by
  rw [sbalZ_apply]
  set t := ρ * s i + P.lowerIneq x y i
  have hmul : 0 < 4 * r * ρ := by positivity
  have hlt : t < Real.sqrt (t ^ 2 + 4 * r * ρ) := by
    by_cases ht : t ≤ 0
    · have hpos : 0 < Real.sqrt (t ^ 2 + 4 * r * ρ) := Real.sqrt_pos.mpr (by positivity)
      linarith
    · push Not at ht
      calc
        t = Real.sqrt (t ^ 2) := (Real.sqrt_sq ht.le).symm
        _ < Real.sqrt (t ^ 2 + 4 * r * ρ) :=
          Real.sqrt_lt_sqrt (sq_nonneg t) (lt_add_of_pos_right _ hmul)
  linarith

/-- Nonnegativity $\kappa_i(x, y, s_i, r, \rho) \ge 0$ for $r \ge 0$ and $\rho > 0$. -/
theorem sbalKappa_nonneg (P : BilevelProblem d l m p q)
    {r ρ : ℝ} (hr : 0 ≤ r) (hρ : 0 < ρ)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    0 ≤ P.sbalKappa r ρ x y s i := by
  rw [sbalKappa_apply_eq_half_sqrt_add]
  have hle : -(ρ * s i + P.lowerIneq x y i) ≤
      Real.sqrt ((ρ * s i + P.lowerIneq x y i) ^ 2 + 4 * r * ρ) :=
    (neg_le_abs _).trans (abs_le_sqrt_sq_add (by positivity))
  linarith

/-- Strict positivity $\kappa_i(x, y, s_i, r, \rho) > 0$ for $r > 0$ and $\rho > 0$. -/
theorem sbalKappa_pos (P : BilevelProblem d l m p q)
    {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    0 < P.sbalKappa r ρ x y s i := by
  rw [sbalKappa_apply_eq_half_sqrt_add]
  set t := ρ * s i + P.lowerIneq x y i
  have hmul : 0 < 4 * r * ρ := by positivity
  have hlt : -t < Real.sqrt (t ^ 2 + 4 * r * ρ) := by
    by_cases ht : 0 ≤ t
    · have hpos : 0 < Real.sqrt (t ^ 2 + 4 * r * ρ) := Real.sqrt_pos.mpr (by positivity)
      linarith
    · push Not at ht
      have hneg : 0 ≤ -t := by linarith
      calc
        -t = Real.sqrt ((-t) ^ 2) := (Real.sqrt_sq hneg).symm
        _ = Real.sqrt (t ^ 2) := by ring_nf
        _ < Real.sqrt (t ^ 2 + 4 * r * ρ) :=
          Real.sqrt_lt_sqrt (sq_nonneg t) (lt_add_of_pos_right _ hmul)
  linarith

/-- Strict positivity $z_i + \kappa_i > 0$ when $r > 0$ and $\rho > 0$. -/
theorem sbalZ_add_sbalKappa_pos (P : BilevelProblem d l m p q)
    {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    0 < P.sbalZ r ρ x y s i + P.sbalKappa r ρ x y s i :=
  add_pos (P.sbalZ_pos hr hρ x y s i) (P.sbalKappa_pos hr hρ x y s i)

/-- Linear shift identity $z_i + g_i(x, y) = \kappa_i - \rho s_i$. -/
theorem sbalZ_add_lowerIneq_eq_sub (P : BilevelProblem d l m p q)
    (r ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    P.sbalZ r ρ x y s i + P.lowerIneq x y i = P.sbalKappa r ρ x y s i - ρ * s i := by
  rw [sbalKappa_apply]
  ring

/-- Product identity $z_i \kappa_i = \rho r$ for $r \ge 0$ and $\rho > 0$. -/
theorem sbalZ_mul_sbalKappa (P : BilevelProblem d l m p q)
    {r ρ : ℝ} (hr : 0 ≤ r) (hρ : 0 < ρ)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    P.sbalZ r ρ x y s i * P.sbalKappa r ρ x y s i = ρ * r := by
  rw [sbalZ_apply, sbalKappa_apply_eq_half_sqrt_add]
  set t := ρ * s i + P.lowerIneq x y i
  have hnonneg : 0 ≤ t ^ 2 + 4 * r * ρ := by positivity
  calc
    (1 / 2 : ℝ) * (Real.sqrt (t ^ 2 + 4 * r * ρ) - t) *
        ((1 / 2 : ℝ) * (Real.sqrt (t ^ 2 + 4 * r * ρ) + t))
      = (1 / 4 : ℝ) * (Real.sqrt (t ^ 2 + 4 * r * ρ) ^ 2 - t ^ 2) := by ring
    _ = (1 / 4 : ℝ) * ((t ^ 2 + 4 * r * ρ) - t ^ 2) := by rw [Real.sq_sqrt hnonneg]
    _ = ρ * r := by ring

/-- Perturbed complementarity characterization: for $r \ge 0$ and $\rho > 0$,
$g_i(x, y) + z_i = 0$ holds if and only if $g_i(x, y) \le 0$, $s_i \ge 0$, and
$s_i g_i(x, y) = -r$. -/
theorem sbalZ_add_lowerIneq_eq_zero_iff (P : BilevelProblem d l m p q)
    {r ρ : ℝ} (hr : 0 ≤ r) (hρ : 0 < ρ)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    P.lowerIneq x y i + P.sbalZ r ρ x y s i = 0 ↔
      P.lowerIneq x y i ≤ 0 ∧ 0 ≤ s i ∧ s i * P.lowerIneq x y i = -r := by
  constructor
  · intro h
    have hz : P.sbalZ r ρ x y s i = -P.lowerIneq x y i := by linarith
    have hz_nn : 0 ≤ P.sbalZ r ρ x y s i := P.sbalZ_nonneg hr hρ x y s i
    have hg : P.lowerIneq x y i ≤ 0 := by linarith
    have hκ : P.sbalKappa r ρ x y s i = ρ * s i := by
      have hsub := P.sbalZ_add_lowerIneq_eq_sub r ρ x y s i
      linarith
    have hκ_nn : 0 ≤ P.sbalKappa r ρ x y s i := P.sbalKappa_nonneg hr hρ x y s i
    have hs : 0 ≤ s i := nonneg_of_mul_nonneg_right (hκ ▸ hκ_nn) hρ
    have hprod := P.sbalZ_mul_sbalKappa hr hρ x y s i
    rw [hz, hκ] at hprod
    have hsg : s i * P.lowerIneq x y i = -r := by
      apply mul_left_cancel₀ hρ.ne'
      linarith
    exact ⟨hg, hs, hsg⟩
  · rintro ⟨hg, hs, hsg⟩
    have hsq : (ρ * s i + P.lowerIneq x y i) ^ 2 + 4 * r * ρ =
        (ρ * s i - P.lowerIneq x y i) ^ 2 := by
      have h1 : 4 * r * ρ = -(4 * ρ * (s i * P.lowerIneq x y i)) := by
        rw [hsg]; ring
      rw [h1]; ring
    have hdiff_nn : 0 ≤ ρ * s i - P.lowerIneq x y i := by
      have : 0 ≤ ρ * s i := mul_nonneg hρ.le hs
      linarith
    rw [sbalZ_apply, hsq, Real.sqrt_sq hdiff_nn]
    ring

/-- Equivalence of the smoothing equation $C^{r,\rho}(x, y, s) = 0$ (for $r \ge 0, \rho > 0$)
with the $r$-perturbed KKT system $\nabla_y f(x, y) + \sum_{i=1}^m s_i \nabla_y g_i(x, y) = 0$,
$g_i(x, y) \le 0$, $s_i \ge 0$, and $s_i g_i(x, y) = -r$. -/
theorem sbalMapC_eq_zero_iff (P : BilevelProblem d l m p q)
    {r ρ : ℝ} (hr : 0 ≤ r) (hρ : 0 < ρ)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) :
    P.sbalMapC r ρ x y s = 0 ↔
      ∇ (P.lowerObj x) y + ∑ i : Fin m, s i • ∇ (fun y' ↦ P.lowerIneq x y' i) y = 0 ∧
        ∀ i : Fin m, P.lowerIneq x y i ≤ 0 ∧ 0 ≤ s i ∧ s i * P.lowerIneq x y i = -r := by
  have hzero : P.sbalMapC r ρ x y s = 0 ↔
      P.sbalPhi r ρ x y s = 0 ∧ ∀ i : Fin m, P.sbalPsi r ρ x y s i = 0 := by
    constructor
    · intro h
      have h1 : (P.sbalMapC r ρ x y s).ofLp = 0 := congr_arg WithLp.ofLp h
      rw [sbalMapC_ofLp] at h1
      have h2 : P.sbalPsi r ρ x y s = 0 := congr_arg Prod.snd h1
      exact ⟨congr_arg Prod.fst h1, fun i ↦ congr_fun (congr_arg WithLp.ofLp h2) i⟩
    · rintro ⟨h1, h2⟩
      rw [sbalMapC_def]
      apply WithLp.ofLp_injective 2
      ext : 1
      · exact h1
      · ext i; exact h2 i
  rw [hzero]
  constructor
  · rintro ⟨hphi, hpsi⟩
    have hcond : ∀ i : Fin m,
        P.lowerIneq x y i ≤ 0 ∧ 0 ≤ s i ∧ s i * P.lowerIneq x y i = -r := by
      intro i
      rw [← P.sbalZ_add_lowerIneq_eq_zero_iff hr hρ x y s i]
      linarith [hpsi i, sbalPsi_apply P r ρ x y s i]
    have hκs : ∀ i : Fin m, P.sbalKappa r ρ x y s i / ρ = s i := by
      intro i
      have hsub := P.sbalZ_add_lowerIneq_eq_sub r ρ x y s i
      have hps := hpsi i
      rw [sbalPsi_apply] at hps
      have hκ : P.sbalKappa r ρ x y s i = ρ * s i := by linarith
      rw [hκ, mul_div_cancel_left₀ _ hρ.ne']
    rw [sbalPhi_def] at hphi
    simp only [hκs] at hphi
    exact ⟨hphi, hcond⟩
  · rintro ⟨hstat, hcond⟩
    have hpsi : ∀ i : Fin m, P.sbalPsi r ρ x y s i = 0 := by
      intro i
      have hi := (P.sbalZ_add_lowerIneq_eq_zero_iff hr hρ x y s i).mpr (hcond i)
      rw [sbalPsi_apply]
      linarith
    have hκs : ∀ i : Fin m, P.sbalKappa r ρ x y s i / ρ = s i := by
      intro i
      have hsub := P.sbalZ_add_lowerIneq_eq_sub r ρ x y s i
      have hps := hpsi i
      rw [sbalPsi_apply] at hps
      have hκ : P.sbalKappa r ρ x y s i = ρ * s i := by linarith
      rw [hκ, mul_div_cancel_left₀ _ hρ.ne']
    refine ⟨?_, hpsi⟩
    rw [sbalPhi_def]
    simp only [hκs]
    exact hstat

/-- Bounds $0 \le w_i^{r,\rho}(x, y, s) \le 1$ on the SBAL diagonal weights for
$r > 0, \rho > 0$. -/
theorem sbalWeight_mem_Icc (P : BilevelProblem d l m p q)
    {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    P.sbalWeight r ρ x y s i ∈ Set.Icc (0 : ℝ) 1 := by
  have hz : 0 < P.sbalZ r ρ x y s i := P.sbalZ_pos hr hρ x y s i
  have hκ : 0 < P.sbalKappa r ρ x y s i / ρ := div_pos (P.sbalKappa_pos hr hρ x y s i) hρ
  rw [sbalWeight_def]
  refine ⟨div_nonneg hz.le (by linarith), ?_⟩
  rw [div_le_one (by linarith)]
  linarith

/-- At any solution of $C^{r,\rho}(x, y, s) = 0$ with $r > 0, \rho > 0$, the denominator
$s_i - g_i(x, y)$ is strictly positive and
$w_i^{r,\rho}(x, y, s) = \frac{-g_i(x, y)}{s_i - g_i(x, y)}$. -/
theorem sbalWeight_eq_neg_div_of_mapC_eq_zero (P : BilevelProblem d l m p q)
    {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin l)}
    {s : EuclideanSpace ℝ (Fin m)} (hC : P.sbalMapC r ρ x y s = 0) (i : Fin m) :
    0 < s i - P.lowerIneq x y i ∧
      P.sbalWeight r ρ x y s i = -P.lowerIneq x y i / (s i - P.lowerIneq x y i) := by
  have hpsi : P.sbalZ r ρ x y s i + P.lowerIneq x y i = 0 := by
    have h1 : (P.sbalMapC r ρ x y s).ofLp = 0 := congr_arg WithLp.ofLp hC
    rw [sbalMapC_ofLp] at h1
    have h2 : P.sbalPsi r ρ x y s = 0 := congr_arg Prod.snd h1
    simpa [sbalPsi_apply] using congr_fun (congr_arg WithLp.ofLp h2) i
  have hz : P.sbalZ r ρ x y s i = -P.lowerIneq x y i := by linarith
  have hκ : P.sbalKappa r ρ x y s i / ρ = s i := by
    have hsub := P.sbalZ_add_lowerIneq_eq_sub r ρ x y s i
    have : P.sbalKappa r ρ x y s i = ρ * s i := by linarith
    rw [this, mul_div_cancel_left₀ _ hρ.ne']
  have hz_pos : 0 < P.sbalZ r ρ x y s i := P.sbalZ_pos hr hρ x y s i
  have hs_pos : 0 < s i := by
    rw [← hκ]
    exact div_pos (P.sbalKappa_pos hr hρ x y s i) hρ
  refine ⟨by linarith, ?_⟩
  rw [sbalWeight_def, hz, hκ]
  ring

private lemma hasDerivAt_half_sqrt_sub {c : ℝ} (hc : 0 < c) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * (Real.sqrt (u ^ 2 + c) - u))
      (-(1 / 2 : ℝ) * (Real.sqrt (t ^ 2 + c) - t) / Real.sqrt (t ^ 2 + c)) t := by
  have hpos : 0 < t ^ 2 + c := by positivity
  have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2 + c) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).add_const c
  have hsqrt : HasDerivAt (fun u : ℝ ↦ Real.sqrt (u ^ 2 + c))
      ((2 * t) / (2 * Real.sqrt (t ^ 2 + c))) t := hsq.sqrt hpos.ne'
  have hsub : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * (Real.sqrt (u ^ 2 + c) - u))
      ((1 / 2 : ℝ) * ((2 * t) / (2 * Real.sqrt (t ^ 2 + c)) - 1)) t :=
    (hsqrt.sub (hasDerivAt_id t)).const_mul (1 / 2 : ℝ)
  convert hsub using 1
  have hne : Real.sqrt (t ^ 2 + c) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hne]
  ring

private lemma hasDerivAt_half_sqrt_add {c : ℝ} (hc : 0 < c) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * (Real.sqrt (u ^ 2 + c) + u))
      ((1 / 2 : ℝ) * (Real.sqrt (t ^ 2 + c) + t) / Real.sqrt (t ^ 2 + c)) t := by
  have hpos : 0 < t ^ 2 + c := by positivity
  have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2 + c) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).add_const c
  have hsqrt : HasDerivAt (fun u : ℝ ↦ Real.sqrt (u ^ 2 + c))
      ((2 * t) / (2 * Real.sqrt (t ^ 2 + c))) t := hsq.sqrt hpos.ne'
  have hadd : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * (Real.sqrt (u ^ 2 + c) + u))
      ((1 / 2 : ℝ) * ((2 * t) / (2 * Real.sqrt (t ^ 2 + c)) + 1)) t :=
    (hsqrt.add (hasDerivAt_id t)).const_mul (1 / 2 : ℝ)
  convert hadd using 1
  have hne : Real.sqrt (t ^ 2 + c) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hne]
  ring

/-- Joint gradient formula $\nabla_{(x, y)} z_i = \frac{-z_i}{z_i + \kappa_i}
\nabla_{(x, y)} g_i(x, y)$ for $r > 0, \rho > 0$. -/
theorem hasGradientAt_sbalZ_xy (P : BilevelProblem d l m p q)
    {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    {xy : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l))}
    (s : EuclideanSpace ℝ (Fin m)) (i : Fin m)
    (hg : DifferentiableAt ℝ
      (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) ↦
        P.lowerIneq z.ofLp.1 z.ofLp.2 i) xy) :
    HasGradientAt
      (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) ↦
        P.sbalZ r ρ z.ofLp.1 z.ofLp.2 s i)
      ((-P.sbalZ r ρ xy.ofLp.1 xy.ofLp.2 s i /
          (P.sbalZ r ρ xy.ofLp.1 xy.ofLp.2 s i + P.sbalKappa r ρ xy.ofLp.1 xy.ofLp.2 s i)) •
        ∇ (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) ↦
          P.lowerIneq z.ofLp.1 z.ofLp.2 i) xy) xy := by
  have hc : 0 < 4 * r * ρ := by positivity
  let gxy : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) → ℝ :=
    fun z ↦ P.lowerIneq z.ofLp.1 z.ofLp.2 i
  let coeff : ℝ := -P.sbalZ r ρ xy.ofLp.1 xy.ofLp.2 s i /
    (P.sbalZ r ρ xy.ofLp.1 xy.ofLp.2 s i + P.sbalKappa r ρ xy.ofLp.1 xy.ofLp.2 s i)
  have hinner : HasFDerivAt (fun z ↦ ρ * s i + gxy z) (fderiv ℝ gxy xy) xy :=
    (hg.hasFDerivAt).const_add (ρ * s i)
  have h1 := (hasDerivAt_half_sqrt_sub hc (ρ * s i + gxy xy)).comp_hasFDerivAt xy hinner
  have hfn : ((fun u : ℝ ↦ (1 / 2 : ℝ) * (Real.sqrt (u ^ 2 + 4 * r * ρ) - u)) ∘
      fun z ↦ ρ * s i + gxy z) =
      fun z ↦ P.sbalZ r ρ z.ofLp.1 z.ofLp.2 s i := by
    ext z
    simp [Function.comp_apply, gxy]
  have hcoeff :
      -(1 / 2 : ℝ) * (Real.sqrt ((ρ * s i + gxy xy) ^ 2 + 4 * r * ρ) - (ρ * s i + gxy xy)) /
          Real.sqrt ((ρ * s i + gxy xy) ^ 2 + 4 * r * ρ) = coeff := by
    dsimp only [gxy, coeff]
    rw [P.sbalZ_add_sbalKappa_apply r ρ xy.ofLp.1 xy.ofLp.2 s i, sbalZ_apply]
    ring
  rw [hfn, hcoeff] at h1
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]
  have hdual : (InnerProductSpace.toDual ℝ _) (∇ gxy xy) = fderiv ℝ gxy xy :=
    (InnerProductSpace.toDual ℝ _).apply_symm_apply (fderiv ℝ gxy xy)
  simpa [gxy, coeff, hdual] using h1

/-- Joint gradient formula $\nabla_{(x, y)} \kappa_i = \frac{\kappa_i}{z_i + \kappa_i}
\nabla_{(x, y)} g_i(x, y)$ for $r > 0, \rho > 0$. -/
theorem hasGradientAt_sbalKappa_xy (P : BilevelProblem d l m p q)
    {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    {xy : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l))}
    (s : EuclideanSpace ℝ (Fin m)) (i : Fin m)
    (hg : DifferentiableAt ℝ
      (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) ↦
        P.lowerIneq z.ofLp.1 z.ofLp.2 i) xy) :
    HasGradientAt
      (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) ↦
        P.sbalKappa r ρ z.ofLp.1 z.ofLp.2 s i)
      ((P.sbalKappa r ρ xy.ofLp.1 xy.ofLp.2 s i /
          (P.sbalZ r ρ xy.ofLp.1 xy.ofLp.2 s i + P.sbalKappa r ρ xy.ofLp.1 xy.ofLp.2 s i)) •
        ∇ (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) ↦
          P.lowerIneq z.ofLp.1 z.ofLp.2 i) xy) xy := by
  have hc : 0 < 4 * r * ρ := by positivity
  let gxy : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) → ℝ :=
    fun z ↦ P.lowerIneq z.ofLp.1 z.ofLp.2 i
  let coeff : ℝ := P.sbalKappa r ρ xy.ofLp.1 xy.ofLp.2 s i /
    (P.sbalZ r ρ xy.ofLp.1 xy.ofLp.2 s i + P.sbalKappa r ρ xy.ofLp.1 xy.ofLp.2 s i)
  have hinner : HasFDerivAt (fun z ↦ ρ * s i + gxy z) (fderiv ℝ gxy xy) xy :=
    (hg.hasFDerivAt).const_add (ρ * s i)
  have h1 := (hasDerivAt_half_sqrt_add hc (ρ * s i + gxy xy)).comp_hasFDerivAt xy hinner
  have hfn : ((fun u : ℝ ↦ (1 / 2 : ℝ) * (Real.sqrt (u ^ 2 + 4 * r * ρ) + u)) ∘
      fun z ↦ ρ * s i + gxy z) =
      fun z ↦ P.sbalKappa r ρ z.ofLp.1 z.ofLp.2 s i := by
    ext z
    simpa [Function.comp_apply, gxy] using
      (P.sbalKappa_apply_eq_half_sqrt_add r ρ z.ofLp.1 z.ofLp.2 s i).symm
  have hcoeff :
      (1 / 2 : ℝ) * (Real.sqrt ((ρ * s i + gxy xy) ^ 2 + 4 * r * ρ) + (ρ * s i + gxy xy)) /
          Real.sqrt ((ρ * s i + gxy xy) ^ 2 + 4 * r * ρ) = coeff := by
    dsimp only [gxy, coeff]
    rw [P.sbalZ_add_sbalKappa_apply r ρ xy.ofLp.1 xy.ofLp.2 s i,
      P.sbalKappa_apply_eq_half_sqrt_add]
  rw [hfn, hcoeff] at h1
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]
  have hdual : (InnerProductSpace.toDual ℝ _) (∇ gxy xy) = fderiv ℝ gxy xy :=
    (InnerProductSpace.toDual ℝ _).apply_symm_apply (fderiv ℝ gxy xy)
  simpa [gxy, coeff, hdual] using h1

/-- Dual gradient formula $\nabla_s z_i = \frac{-\rho z_i}{z_i + \kappa_i} e_i$ for
$r > 0, \rho > 0$. -/
theorem hasGradientAt_sbalZ_s (P : BilevelProblem d l m p q)
    {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    HasGradientAt (fun s' : EuclideanSpace ℝ (Fin m) ↦ P.sbalZ r ρ x y s' i)
      ((-ρ * P.sbalZ r ρ x y s i /
          (P.sbalZ r ρ x y s i + P.sbalKappa r ρ x y s i)) •
        EuclideanSpace.single i (1 : ℝ)) s := by
  have hc : 0 < 4 * r * ρ := by positivity
  let projCLM : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hinner : HasFDerivAt (fun s' : EuclideanSpace ℝ (Fin m) ↦ ρ * s' i + P.lowerIneq x y i)
      (ρ • projCLM) s := (projCLM.hasFDerivAt.const_mul ρ).add_const (P.lowerIneq x y i)
  have h1 :=
    (hasDerivAt_half_sqrt_sub hc (ρ * s i + P.lowerIneq x y i)).comp_hasFDerivAt s hinner
  have hfn : ((fun u : ℝ ↦ (1 / 2 : ℝ) * (Real.sqrt (u ^ 2 + 4 * r * ρ) - u)) ∘
      fun s' : EuclideanSpace ℝ (Fin m) ↦ ρ * s' i + P.lowerIneq x y i) =
      fun s' ↦ P.sbalZ r ρ x y s' i := by
    ext s'
    simp [Function.comp_apply]
  rw [hfn] at h1
  rw [hasGradientAt_iff_hasFDerivAt]
  convert h1 using 1
  ext v
  have hp : projCLM v = v i := rfl
  simp only [smul_apply, hp, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
    inner_smul_left, RCLike.conj_to_real, EuclideanSpace.inner_single_left, one_mul]
  rw [P.sbalZ_add_sbalKappa_apply r ρ x y s i, sbalZ_apply]
  ring

/-- Dual gradient formula $\nabla_s \kappa_i = \frac{\rho \kappa_i}{z_i + \kappa_i} e_i$ for
$r > 0, \rho > 0$. -/
theorem hasGradientAt_sbalKappa_s (P : BilevelProblem d l m p q)
    {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    HasGradientAt (fun s' : EuclideanSpace ℝ (Fin m) ↦ P.sbalKappa r ρ x y s' i)
      ((ρ * P.sbalKappa r ρ x y s i /
          (P.sbalZ r ρ x y s i + P.sbalKappa r ρ x y s i)) •
        EuclideanSpace.single i (1 : ℝ)) s := by
  have hc : 0 < 4 * r * ρ := by positivity
  let projCLM : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hinner : HasFDerivAt (fun s' : EuclideanSpace ℝ (Fin m) ↦ ρ * s' i + P.lowerIneq x y i)
      (ρ • projCLM) s := (projCLM.hasFDerivAt.const_mul ρ).add_const (P.lowerIneq x y i)
  have h1 :=
    (hasDerivAt_half_sqrt_add hc (ρ * s i + P.lowerIneq x y i)).comp_hasFDerivAt s hinner
  have hfn : ((fun u : ℝ ↦ (1 / 2 : ℝ) * (Real.sqrt (u ^ 2 + 4 * r * ρ) + u)) ∘
      fun s' : EuclideanSpace ℝ (Fin m) ↦ ρ * s' i + P.lowerIneq x y i) =
      fun s' ↦ P.sbalKappa r ρ x y s' i := by
    ext s'
    simpa [Function.comp_apply] using (P.sbalKappa_apply_eq_half_sqrt_add r ρ x y s' i).symm
  rw [hfn] at h1
  rw [hasGradientAt_iff_hasFDerivAt]
  convert h1 using 1
  ext v
  have hp : projCLM v = v i := rfl
  simp only [smul_apply, hp, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
    inner_smul_left, RCLike.conj_to_real, EuclideanSpace.inner_single_left, one_mul]
  rw [P.sbalZ_add_sbalKappa_apply r ρ x y s i, P.sbalKappa_apply_eq_half_sqrt_add]
  ring

/-- Differentiability of $z_i$ with respect to $\rho > 0$ when $r > 0$. -/
theorem differentiableAt_sbalZ_rho (P : BilevelProblem d l m p q)
    {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    DifferentiableAt ℝ (fun ρ' : ℝ ↦ P.sbalZ r ρ' x y s i) ρ := by
  have hpos : 0 < (ρ * s i + P.lowerIneq x y i) ^ 2 + 4 * r * ρ := by positivity
  have hpoly : DifferentiableAt ℝ
      (fun ρ' : ℝ ↦ (ρ' * s i + P.lowerIneq x y i) ^ 2 + 4 * r * ρ') ρ := by fun_prop
  have hsqrt : DifferentiableAt ℝ
      (fun ρ' : ℝ ↦ Real.sqrt ((ρ' * s i + P.lowerIneq x y i) ^ 2 + 4 * r * ρ')) ρ :=
    hpoly.sqrt hpos.ne'
  have hlin : DifferentiableAt ℝ (fun ρ' : ℝ ↦ ρ' * s i + P.lowerIneq x y i) ρ := by fun_prop
  simp only [sbalZ_apply]
  exact (hsqrt.sub hlin).const_mul (1 / 2 : ℝ)

/-- Differentiability of $\kappa_i$ with respect to $\rho > 0$ when $r > 0$. -/
theorem differentiableAt_sbalKappa_rho (P : BilevelProblem d l m p q)
    {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    DifferentiableAt ℝ (fun ρ' : ℝ ↦ P.sbalKappa r ρ' x y s i) ρ := by
  simp only [sbalKappa_apply]
  exact ((P.differentiableAt_sbalZ_rho hr hρ x y s i).add_const _).add (by fun_prop)

private lemma sbalZ_stationarity_coord (P : BilevelProblem d l m p q)
    {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    -r / P.sbalZ r ρ x y s i + s i +
      (P.sbalZ r ρ x y s i + P.lowerIneq x y i) / ρ = 0 := by
  have hz : 0 < P.sbalZ r ρ x y s i := P.sbalZ_pos hr hρ x y s i
  have hprod := P.sbalZ_mul_sbalKappa hr.le hρ x y s i
  rw [sbalKappa_apply] at hprod
  field_simp [hz.ne', hρ.ne']
  linarith

/-- Quadratic growth of the barrier augmented Lagrangian $f_r^\rho(x, y, z', s)$ around
$z(x, y, s, r, \rho)$ on the positive orthant $\{z' \in \mathbb{R}^m : z' > 0\}$. -/
theorem sbalReducedObj_add_sq_le_sbalAugLagrangian (P : BilevelProblem d l m p q)
    {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s z' : EuclideanSpace ℝ (Fin m)) (hz' : ∀ i : Fin m, 0 < z' i) :
    P.sbalReducedObj r ρ x y s +
        ∑ i : Fin m, (1 / (2 * ρ)) * (z' i - P.sbalZ r ρ x y s i) ^ 2 ≤
      P.sbalAugLagrangian r ρ x y z' s := by
  rw [sbalReducedObj_def, sbalAugLagrangian_def, sbalAugLagrangian_def, add_assoc]
  gcongr
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  set zi := P.sbalZ r ρ x y s i
  set gi := P.lowerIneq x y i
  have hzi : 0 < zi := P.sbalZ_pos hr hρ x y s i
  have hti : 0 < z' i := hz' i
  have hlog : Real.log (z' i) - Real.log zi ≤ (z' i - zi) / zi := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hti hzi)
    rw [Real.log_div hti.ne' hzi.ne'] at h1
    have h2 : z' i / zi - 1 = (z' i - zi) / zi := by field_simp [hzi.ne']
    linarith
  have hrlog : -r * Real.log zi - r * ((z' i - zi) / zi) ≤ -r * Real.log (z' i) := by
    have := mul_le_mul_of_nonpos_left hlog (by linarith : -r ≤ 0)
    linarith
  have hquad :
      (1 / (2 * ρ)) * (zi + gi) ^ 2 + ((zi + gi) / ρ) * (z' i - zi) +
          (1 / (2 * ρ)) * (z' i - zi) ^ 2 =
        (1 / (2 * ρ)) * (z' i + gi) ^ 2 := by
    field_simp [hρ.ne']
    ring
  have hstat : -r / zi + s i + (zi + gi) / ρ = 0 := P.sbalZ_stationarity_coord hr hρ x y s i
  have hstat_mul : (-r / zi + s i + (zi + gi) / ρ) * (z' i - zi) = 0 := by
    rw [hstat, zero_mul]
  have hexpand : (-r / zi + s i + (zi + gi) / ρ) * (z' i - zi) =
      -(r * ((z' i - zi) / zi)) + (s i * (z' i + gi) - s i * (zi + gi)) +
        ((zi + gi) / ρ) * (z' i - zi) := by
    ring
  linarith

/-- Global minimization of $z' \mapsto f_r^\rho(x, y, z', s)$ over $\{z' : z' > 0\}$ at the
closed-form barrier slack $z(x, y, s, r, \rho)$ for $r > 0, \rho > 0$. -/
theorem isMinOn_sbalAugLagrangian_z (P : BilevelProblem d l m p q)
    {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) :
    IsMinOn (fun z' ↦ P.sbalAugLagrangian r ρ x y z' s)
      {z' : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, 0 < z' i}
      (P.sbalZ r ρ x y s) := by
  rw [isMinOn_iff]
  intro z' hz'
  have hq := P.sbalReducedObj_add_sq_le_sbalAugLagrangian hr hρ x y s z' hz'
  have hnn : 0 ≤ ∑ i : Fin m, (1 / (2 * ρ)) * (z' i - P.sbalZ r ρ x y s i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ by positivity
  rw [sbalReducedObj_def] at hq
  linarith

private lemma hasDerivAt_neg_mul_log {r t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ -r * Real.log u) (-r / t) t := by
  have h := (Real.hasDerivAt_log ht).const_mul (-r)
  have heq : -r * t⁻¹ = -r / t := by ring
  rwa [heq] at h

private lemma hasDerivAt_half_inv_sq {ρ : ℝ} (hρ : ρ ≠ 0) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (1 / (2 * ρ)) * u ^ 2) (t / ρ) t := by
  have h := (hasDerivAt_pow 2 t).const_mul (1 / (2 * ρ))
  have heq : (1 / (2 * ρ)) * ((2 : ℕ) * t ^ (2 - 1)) = t / ρ := by
    field_simp [hρ]
    ring
  rwa [heq] at h

/-- Primal gradient identity $\nabla_y \tilde{f}_r^\rho(x, y, s) = \phi^{r,\rho}(x, y, s)$ for
$r > 0, \rho > 0$. -/
theorem hasGradientAt_sbalReducedObj_y (P : BilevelProblem d l m p q)
    {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m))
    (hf : DifferentiableAt ℝ (P.lowerObj x) y)
    (hg : ∀ i : Fin m, DifferentiableAt ℝ (fun y' ↦ P.lowerIneq x y' i) y) :
    HasGradientAt (fun y' ↦ P.sbalReducedObj r ρ x y' s) (P.sbalPhi r ρ x y s) y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hterm : ∀ i : Fin m,
      HasFDerivAt
        (fun y' ↦ -r * Real.log (P.sbalZ r ρ x y' s i) +
          s i * (P.sbalZ r ρ x y' s i + P.lowerIneq x y' i) +
          (1 / (2 * ρ)) * (P.sbalZ r ρ x y' s i + P.lowerIneq x y' i) ^ 2)
        ((P.sbalKappa r ρ x y s i / ρ) • fderiv ℝ (fun y' ↦ P.lowerIneq x y' i) y) y := by
    intro i
    let u : EuclideanSpace ℝ (Fin l) → ℝ := fun y' ↦ P.sbalZ r ρ x y' s i
    let v : EuclideanSpace ℝ (Fin l) → ℝ := fun y' ↦ P.lowerIneq x y' i
    have hpos : 0 < (ρ * s i + v y) ^ 2 + 4 * r * ρ := by positivity
    have hu_diff : DifferentiableAt ℝ u y := by
      have hpoly : DifferentiableAt ℝ (fun y' ↦ (ρ * s i + v y') ^ 2 + 4 * r * ρ) y :=
        ((((hg i).const_add (ρ * s i)).pow 2).add_const (4 * r * ρ))
      have hd := ((hpoly.sqrt hpos.ne').sub ((hg i).const_add (ρ * s i))).const_mul (1 / 2 : ℝ)
      refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y' ↦ ?_)
      simp only [u, v, sbalZ_apply, Pi.sub_apply]
    have hu : HasFDerivAt u (fderiv ℝ u y) y := hu_diff.hasFDerivAt
    have hv : HasFDerivAt v (fderiv ℝ v y) y := (hg i).hasFDerivAt
    have huv : HasFDerivAt (fun y' ↦ u y' + v y') (fderiv ℝ u y + fderiv ℝ v y) y := hu.add hv
    have hzi : 0 < u y := P.sbalZ_pos hr hρ x y s i
    have hlog : HasFDerivAt (fun y' ↦ -r * Real.log (u y'))
        ((-r / u y) • fderiv ℝ u y) y :=
      (hasDerivAt_neg_mul_log hzi.ne').comp_hasFDerivAt y hu
    have hlin : HasFDerivAt (fun y' ↦ s i * (u y' + v y'))
        (s i • (fderiv ℝ u y + fderiv ℝ v y)) y := huv.const_mul (s i)
    have hsq : HasFDerivAt (fun y' ↦ (1 / (2 * ρ)) * (u y' + v y') ^ 2)
        (((u y + v y) / ρ) • (fderiv ℝ u y + fderiv ℝ v y)) y :=
      ((hasDerivAt_half_inv_sq hρ.ne' (u y + v y)).comp_hasFDerivAt y huv).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hsum : HasFDerivAt
        (fun y' ↦ -r * Real.log (u y') + s i * (u y' + v y') +
          (1 / (2 * ρ)) * (u y' + v y') ^ 2)
        ((-r / u y) • fderiv ℝ u y + s i • (fderiv ℝ u y + fderiv ℝ v y) +
          ((u y + v y) / ρ) • (fderiv ℝ u y + fderiv ℝ v y)) y :=
      ((hlog.add hlin).add hsq).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hstat : -r / u y + s i + (u y + v y) / ρ = 0 := P.sbalZ_stationarity_coord hr hρ x y s i
    have hκ : s i + (u y + v y) / ρ = P.sbalKappa r ρ x y s i / ρ := by
      dsimp only [u, v]
      rw [sbalKappa_apply]
      field_simp [hρ.ne']
      ring
    have hderiv_eq :
        (-r / u y) • fderiv ℝ u y + s i • (fderiv ℝ u y + fderiv ℝ v y) +
            ((u y + v y) / ρ) • (fderiv ℝ u y + fderiv ℝ v y) =
          (P.sbalKappa r ρ x y s i / ρ) • fderiv ℝ v y := by
      ext dy
      simp only [add_apply, smul_apply, smul_eq_mul]
      calc
        -r / u y * fderiv ℝ u y dy + s i * (fderiv ℝ u y dy + fderiv ℝ v y dy) +
            (u y + v y) / ρ * (fderiv ℝ u y dy + fderiv ℝ v y dy)
          = (-r / u y + s i + (u y + v y) / ρ) * fderiv ℝ u y dy +
              (s i + (u y + v y) / ρ) * fderiv ℝ v y dy := by ring
        _ = (P.sbalKappa r ρ x y s i / ρ) * fderiv ℝ v y dy := by
            rw [hstat, zero_mul, zero_add, hκ]
    rwa [hderiv_eq] at hsum
  have hall :
      HasFDerivAt (fun y' ↦ P.sbalReducedObj r ρ x y' s)
        (fderiv ℝ (P.lowerObj x) y +
          ∑ i : Fin m,
            (P.sbalKappa r ρ x y s i / ρ) • fderiv ℝ (fun y' ↦ P.lowerIneq x y' i) y) y :=
    (hf.hasFDerivAt.add
      (HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ hterm i)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y' ↦ by
        dsimp only
        rw [sbalReducedObj_def, sbalAugLagrangian_def]
        simp only [Pi.add_apply, Finset.sum_apply])
  have hphi_eq :
      fderiv ℝ (P.lowerObj x) y +
          ∑ i : Fin m, (P.sbalKappa r ρ x y s i / ρ) • fderiv ℝ (fun y' ↦ P.lowerIneq x y' i) y =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin l))) (P.sbalPhi r ρ x y s) := by
    rw [sbalPhi_def, map_add, map_sum]
    congr 1
    · exact ((InnerProductSpace.toDual ℝ _).apply_symm_apply _).symm
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul]
      congr 1
      exact ((InnerProductSpace.toDual ℝ _).apply_symm_apply _).symm
  rwa [hphi_eq] at hall

/-- Dual gradient identity $\nabla_s \tilde{f}_r^\rho(x, y, s) = \psi^{r,\rho}(x, y, s)$ for
$r > 0, \rho > 0$. -/
theorem hasGradientAt_sbalReducedObj_s (P : BilevelProblem d l m p q)
    {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (fun s' ↦ P.sbalReducedObj r ρ x y s') (P.sbalPsi r ρ x y s) s := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hterm : ∀ i : Fin m,
      HasFDerivAt
        (fun s' ↦ -r * Real.log (P.sbalZ r ρ x y s' i) +
          s' i * (P.sbalZ r ρ x y s' i + P.lowerIneq x y i) +
          (1 / (2 * ρ)) * (P.sbalZ r ρ x y s' i + P.lowerIneq x y i) ^ 2)
        ((P.sbalPsi r ρ x y s i) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ))
        s := by
    intro i
    let w : EuclideanSpace ℝ (Fin m) → ℝ := fun s' ↦ P.sbalZ r ρ x y s' i
    let gi : ℝ := P.lowerIneq x y i
    let projCLM : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := EuclideanSpace.proj i
    have hw : HasFDerivAt w (fderiv ℝ w s) s :=
      (P.hasGradientAt_sbalZ_s hr hρ x y s i).differentiableAt.hasFDerivAt
    have hwg : HasFDerivAt (fun s' ↦ w s' + gi) (fderiv ℝ w s) s := hw.add_const gi
    have hzi : 0 < w s := P.sbalZ_pos hr hρ x y s i
    have hlog : HasFDerivAt (fun s' ↦ -r * Real.log (w s'))
        ((-r / w s) • fderiv ℝ w s) s :=
      (hasDerivAt_neg_mul_log hzi.ne').comp_hasFDerivAt s hw
    have hprod : HasFDerivAt (fun s' : EuclideanSpace ℝ (Fin m) ↦ s' i * (w s' + gi))
        (s i • fderiv ℝ w s + (w s + gi) • projCLM) s :=
      (projCLM.hasFDerivAt.mul hwg).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hsq : HasFDerivAt (fun s' ↦ (1 / (2 * ρ)) * (w s' + gi) ^ 2)
        (((w s + gi) / ρ) • fderiv ℝ w s) s :=
      ((hasDerivAt_half_inv_sq hρ.ne' (w s + gi)).comp_hasFDerivAt s hwg).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hsum : HasFDerivAt
        (fun s' : EuclideanSpace ℝ (Fin m) ↦
          -r * Real.log (w s') + s' i * (w s' + gi) + (1 / (2 * ρ)) * (w s' + gi) ^ 2)
        ((-r / w s) • fderiv ℝ w s + (s i • fderiv ℝ w s + (w s + gi) • projCLM) +
          ((w s + gi) / ρ) • fderiv ℝ w s) s :=
      ((hlog.add hprod).add hsq).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hstat : -r / w s + s i + (w s + gi) / ρ = 0 := P.sbalZ_stationarity_coord hr hρ x y s i
    have hderiv_eq :
        (-r / w s) • fderiv ℝ w s + (s i • fderiv ℝ w s + (w s + gi) • projCLM) +
            ((w s + gi) / ρ) • fderiv ℝ w s =
          (P.sbalPsi r ρ x y s i) • projCLM := by
      ext ds
      have hp : projCLM ds = ds i := rfl
      simp only [add_apply, smul_apply, hp, smul_eq_mul, sbalPsi_apply]
      calc
        -r / w s * fderiv ℝ w s ds + (s i * fderiv ℝ w s ds + (w s + gi) * ds i) +
            (w s + gi) / ρ * fderiv ℝ w s ds
          = (-r / w s + s i + (w s + gi) / ρ) * fderiv ℝ w s ds + (w s + gi) * ds i := by ring
        _ = (w s + gi) * ds i := by rw [hstat, zero_mul, zero_add]
    rwa [hderiv_eq] at hsum
  have hall :
      HasFDerivAt (fun s' ↦ P.sbalReducedObj r ρ x y s')
        (∑ i : Fin m,
          (P.sbalPsi r ρ x y s i) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)) s :=
    ((HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ hterm i).const_add
      (P.lowerObj x y)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s' ↦ by
        dsimp only
        rw [sbalReducedObj_def, sbalAugLagrangian_def]
        simp only [Finset.sum_apply])
  have hpsi_eq :
      (∑ i : Fin m,
          (P.sbalPsi r ρ x y s i) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)) =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))) (P.sbalPsi r ρ x y s) := by
    ext ds
    simp only [InnerProductSpace.toDual_apply_apply, sum_apply, smul_apply,
      smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hp : (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) ds = ds i := rfl
    rw [hp, mul_comm]
  rwa [hpsi_eq] at hall

end BilevelProblem

end Papers.arxiv_2408_09661
