module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xinpeng Li, Jingxu Niu, Ke Zhou, "On the upper and lower covariances under multiple
probabilities", arXiv:2402.17462 (v1), https://arxiv.org/abs/2402.17462. Original paper copyright
(c) 2024 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2402.17462/README.md.
-/

public import Mathlib.Analysis.Normed.Order.Lattice

/-!
# Pairwise Covariance Polynomials and Two-Point Maximization

Closed-form pairwise covariance polynomials and exact maximization of the two-point concave/convex
quadratic $(1 - \lambda) c_1 + \lambda c_2 + \lambda(1 - \lambda)(a_2 - a_1)(b_2 - b_1)$ over
$\lambda \in [0, 1]$, declared inside `namespace Papers.«arxiv-2402.17462»`.

## Main declarations (in `Papers.«arxiv-2402.17462»`)

* `pairCovQuad`, `pairCovQuad_def`, `pairCovQuad_apply`, `pairCovClamp`, `pairCovClamp_def`,
  `pairCovClamp_apply`, `pairCovClamp_mem_Icc`.
* `qpPairQuad`, `qpPairQuad_def`, `qpPairQuad_apply`, `qpPairClamp`, `qpPairClamp_def`,
  `qpPairClamp_apply`, `qpPairQuad_eq_pairCovQuad`, `qpPairClamp_eq_pairCovClamp`.
* `pairCovQuad_linear_param`, `isGreatest_image_Icc_convexQuad`, `sSup_image_Icc_convexQuad`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2402.17462v1`):

* `\label{eq_qij}`, `\label{eq_muij}`, `\label{eq_qij2}`, `\label{eq_muij2}` (lines 812–825,
  993–1009, 1019–1031): `pairCovQuad`, `pairCovClamp`, `pairCovClamp_mem_Icc`, `qpPairQuad`,
  `qpPairClamp`, `qpPairQuad_eq_pairCovQuad`, `qpPairClamp_eq_pairCovClamp`,
  `pairCovQuad_linear_param`, `isGreatest_image_Icc_convexQuad`, `sSup_image_Icc_convexQuad`.
-/

@[expose] public section

namespace Papers.arxiv_2402_17462

/-! ### Closed-form pairwise covariance polynomials and convex-combination maximum -/

section PairwiseCovariancePolynomials

/-- Pairwise covariance polynomial $q_{ij}(x)$ in parameters $(a_i, b_i, c_i, a_j, b_j, c_j)$:
equal to $\frac{1}{b_j - b_i}((x - b_i)(x - b_j)(a_i - a_j) + (x - b_i)(c_j - c_i)) + c_i$ when
$a_i \ne a_j$ and $b_i \ne b_j$, and equal to $c_i$ otherwise. -/
noncomputable def pairCovQuad (a_i b_i c_i a_j b_j c_j x : ℝ) : ℝ :=
  if a_i ≠ a_j ∧ b_i ≠ b_j then
    ((x - b_i) * (x - b_j) * (a_i - a_j) + (x - b_i) * (c_j - c_i)) / (b_j - b_i) + c_i
  else c_i

/-- Unapplied definitional formula for `Papers.«arxiv-2402.17462».pairCovQuad`. -/
theorem pairCovQuad_def (a_i b_i c_i a_j b_j c_j : ℝ) :
    pairCovQuad a_i b_i c_i a_j b_j c_j = fun x ↦
      if a_i ≠ a_j ∧ b_i ≠ b_j then
        ((x - b_i) * (x - b_j) * (a_i - a_j) + (x - b_i) * (c_j - c_i)) / (b_j - b_i) + c_i
      else c_i :=
  rfl

@[simp, grind =]
theorem pairCovQuad_apply (a_i b_i c_i a_j b_j c_j x : ℝ) :
    pairCovQuad a_i b_i c_i a_j b_j c_j x =
      if a_i ≠ a_j ∧ b_i ≠ b_j then
        ((x - b_i) * (x - b_j) * (a_i - a_j) + (x - b_i) * (c_j - c_i)) / (b_j - b_i) + c_i
      else c_i :=
  rfl

/-- Clamped critical point $\tilde{\mu}_{ij}$ for `pairCovQuad`: equal to
$\bigl((\frac{c_j - c_i}{2(a_j - a_i)} + \frac{b_i + b_j}{2}) \sqcup \min(b_i, b_j)\bigr) \sqcap
\max(b_i, b_j)$ when $a_i \ne a_j$ and $b_i \ne b_j$, and equal to $b_i$ otherwise. -/
noncomputable def pairCovClamp (a_i b_i c_i a_j b_j c_j : ℝ) : ℝ :=
  if a_i ≠ a_j ∧ b_i ≠ b_j then
    (((c_j - c_i) / (2 * (a_j - a_i)) + (b_i + b_j) / 2) ⊔ min b_i b_j) ⊓ max b_i b_j
  else b_i

/-- Definitional formula for `Papers.«arxiv-2402.17462».pairCovClamp`. -/
theorem pairCovClamp_def (a_i b_i c_i a_j b_j c_j : ℝ) :
    pairCovClamp a_i b_i c_i a_j b_j c_j =
      if a_i ≠ a_j ∧ b_i ≠ b_j then
        (((c_j - c_i) / (2 * (a_j - a_i)) + (b_i + b_j) / 2) ⊔ min b_i b_j) ⊓ max b_i b_j
      else b_i :=
  rfl

@[simp, grind =]
theorem pairCovClamp_apply (a_i b_i c_i a_j b_j c_j : ℝ) :
    pairCovClamp a_i b_i c_i a_j b_j c_j =
      if a_i ≠ a_j ∧ b_i ≠ b_j then
        (((c_j - c_i) / (2 * (a_j - a_i)) + (b_i + b_j) / 2) ⊔ min b_i b_j) ⊓ max b_i b_j
      else b_i :=
  rfl

/-- `pairCovClamp` always belongs to $[\min(b_i, b_j), \max(b_i, b_j)]$. -/
theorem pairCovClamp_mem_Icc (a_i b_i c_i a_j b_j c_j : ℝ) :
    pairCovClamp a_i b_i c_i a_j b_j c_j ∈ Set.Icc (min b_i b_j) (max b_i b_j) := by
  rw [pairCovClamp_def]
  split_ifs with h
  · exact ⟨le_inf le_sup_right min_le_max, inf_le_right⟩
  · exact ⟨min_le_left _ _, le_max_left _ _⟩

/-- Quadratic-programming pairwise polynomial $q_{ij}(x)$ in terms of vectors
$\mu, \nu, \kappa : \mathrm{Fin}\, K \to \mathbb{R}$. -/
noncomputable def qpPairQuad {K : ℕ} (μ ν κ : Fin K → ℝ) (i j : Fin K) (x : ℝ) : ℝ :=
  if μ i ≠ μ j ∧ ν i ≠ ν j then
    ((x - ν i) * (x - ν j) * (μ i - μ j) +
        (x - ν i) * (κ j - κ i - μ j * ν j + μ i * ν i)) / (ν j - ν i) +
      κ i - μ i * ν i
  else κ i - μ i * ν i

/-- Unapplied definitional formula for `Papers.«arxiv-2402.17462».qpPairQuad`. -/
theorem qpPairQuad_def {K : ℕ} (μ ν κ : Fin K → ℝ) (i j : Fin K) :
    qpPairQuad μ ν κ i j = fun x ↦
      if μ i ≠ μ j ∧ ν i ≠ ν j then
        ((x - ν i) * (x - ν j) * (μ i - μ j) +
            (x - ν i) * (κ j - κ i - μ j * ν j + μ i * ν i)) / (ν j - ν i) +
          κ i - μ i * ν i
      else κ i - μ i * ν i :=
  rfl

@[simp, grind =]
theorem qpPairQuad_apply {K : ℕ} (μ ν κ : Fin K → ℝ) (i j : Fin K) (x : ℝ) :
    qpPairQuad μ ν κ i j x =
      if μ i ≠ μ j ∧ ν i ≠ ν j then
        ((x - ν i) * (x - ν j) * (μ i - μ j) +
            (x - ν i) * (κ j - κ i - μ j * ν j + μ i * ν i)) / (ν j - ν i) +
          κ i - μ i * ν i
      else κ i - μ i * ν i :=
  rfl

/-- Quadratic-programming clamped point $\tilde{\mu}_{ij}$ in terms of vectors
$\mu, \nu, \kappa : \mathrm{Fin}\, K \to \mathbb{R}$. -/
noncomputable def qpPairClamp {K : ℕ} (μ ν κ : Fin K → ℝ) (i j : Fin K) : ℝ :=
  if μ i ≠ μ j ∧ ν i ≠ ν j then
    (((κ j - μ j * ν j - κ i + μ i * ν i) / (2 * (μ j - μ i)) + (ν i + ν j) / 2) ⊔
        min (ν i) (ν j)) ⊓
      max (ν i) (ν j)
  else ν i

/-- Definitional formula for `Papers.«arxiv-2402.17462».qpPairClamp`. -/
theorem qpPairClamp_def {K : ℕ} (μ ν κ : Fin K → ℝ) (i j : Fin K) :
    qpPairClamp μ ν κ i j =
      if μ i ≠ μ j ∧ ν i ≠ ν j then
        (((κ j - μ j * ν j - κ i + μ i * ν i) / (2 * (μ j - μ i)) + (ν i + ν j) / 2) ⊔
            min (ν i) (ν j)) ⊓
          max (ν i) (ν j)
      else ν i :=
  rfl

@[simp, grind =]
theorem qpPairClamp_apply {K : ℕ} (μ ν κ : Fin K → ℝ) (i j : Fin K) :
    qpPairClamp μ ν κ i j =
      if μ i ≠ μ j ∧ ν i ≠ ν j then
        (((κ j - μ j * ν j - κ i + μ i * ν i) / (2 * (μ j - μ i)) + (ν i + ν j) / 2) ⊔
            min (ν i) (ν j)) ⊓
          max (ν i) (ν j)
      else ν i :=
  rfl

/-- Identification of `qpPairQuad` with `pairCovQuad` at $a_i = \mu_i$, $b_i = \nu_i$,
$c_i = \kappa_i - \mu_i \nu_i$. -/
theorem qpPairQuad_eq_pairCovQuad {K : ℕ} (μ ν κ : Fin K → ℝ) (i j : Fin K) (x : ℝ) :
    qpPairQuad μ ν κ i j x =
      pairCovQuad (μ i) (ν i) (κ i - μ i * ν i) (μ j) (ν j) (κ j - μ j * ν j) x := by
  rw [qpPairQuad_apply, pairCovQuad_apply]; split_ifs <;> ring

/-- Identification of `qpPairClamp` with `pairCovClamp` at $a_i = \mu_i$, $b_i = \nu_i$,
$c_i = \kappa_i - \mu_i \nu_i$. -/
theorem qpPairClamp_eq_pairCovClamp {K : ℕ} (μ ν κ : Fin K → ℝ) (i j : Fin K) :
    qpPairClamp μ ν κ i j =
      pairCovClamp (μ i) (ν i) (κ i - μ i * ν i) (μ j) (ν j) (κ j - μ j * ν j) := by
  rw [qpPairClamp_apply, pairCovClamp_apply]
  split_ifs with h
  · congr 4; ring
  · rfl

/-- Linear reparametrization of `pairCovQuad` along $x(\lambda) = b_1 + \lambda (b_2 - b_1)$ when
$a_1 \ne a_2$ and $b_1 \ne b_2$. -/
theorem pairCovQuad_linear_param {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ} (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂)
    (lam : ℝ) :
    pairCovQuad a₁ b₁ c₁ a₂ b₂ c₂ (b₁ + lam * (b₂ - b₁)) =
      (1 - lam) * c₁ + lam * c₂ + lam * (1 - lam) * (a₂ - a₁) * (b₂ - b₁) := by
  rw [pairCovQuad_apply, ite_eq_left ⟨ha, hb⟩]
  have hsub : b₂ - b₁ ≠ 0 := sub_ne_zero.mpr hb.symm
  field_simp [hsub]; ring

/-- **Two-variable convex-combination maximum identity**: for any real parameters
$a_1, b_1, c_1, a_2, b_2, c_2 \in \mathbb{R}$, the concave/convex quadratic
$\lambda \mapsto (1 - \lambda) c_1 + \lambda c_2 + \lambda (1 - \lambda) (a_2 - a_1)(b_2 - b_1)$
over $\lambda \in [0, 1]$ attains its global maximum with greatest value
$\max(\max(c_1, c_2),\, q_{12}(\tilde{\mu}_{12}))$. -/
theorem isGreatest_image_Icc_convexQuad (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    IsGreatest
      ((fun lam : ℝ ↦ (1 - lam) * c₁ + lam * c₂ + lam * (1 - lam) * (a₂ - a₁) * (b₂ - b₁)) ''
        Set.Icc 0 1)
      (max (max c₁ c₂) (pairCovQuad a₁ b₁ c₁ a₂ b₂ c₂ (pairCovClamp a₁ b₁ c₁ a₂ b₂ c₂))) := by
  set f : ℝ → ℝ :=
    fun lam ↦ (1 - lam) * c₁ + lam * c₂ + lam * (1 - lam) * (a₂ - a₁) * (b₂ - b₁)
  set V : ℝ := max (max c₁ c₂) (pairCovQuad a₁ b₁ c₁ a₂ b₂ c₂ (pairCovClamp a₁ b₁ c₁ a₂ b₂ c₂))
  have hmem_lam : ∀ {b₁ b₂ : ℝ}, b₁ ≠ b₂ → ∀ x ∈ Set.Icc (min b₁ b₂) (max b₁ b₂),
      (x - b₁) / (b₂ - b₁) ∈ Set.Icc (0 : ℝ) 1 := by
    intro b₁ b₂ hb x hx
    rcases lt_or_gt_of_ne hb with hblt | hbgt
    · exact ⟨div_nonneg (by linarith [min_eq_left hblt.le ▸ hx.1]) (by linarith),
        (div_le_one (by linarith)).mpr (by linarith [max_eq_right hblt.le ▸ hx.2])⟩
    · exact ⟨div_nonneg_of_nonpos (by linarith [max_eq_left hbgt.le ▸ hx.2]) (by linarith),
        (div_le_one_of_neg (by linarith)).mpr (by linarith [min_eq_right hbgt.le ▸ hx.1])⟩
  have hlin_bound : ∀ lam ∈ Set.Icc (0 : ℝ) 1, (1 - lam) * c₁ + lam * c₂ ≤ max c₁ c₂ :=
    fun lam hlam ↦ by
      have h1 := mul_le_mul_of_nonneg_left (le_max_left c₁ c₂) (by linarith [hlam.2] : 0 ≤ 1 - lam)
      have h2 := mul_le_mul_of_nonneg_left (le_max_right c₁ c₂) hlam.1
      linarith
  have hend_mem : ∀ c : ℝ, (c = max c₁ c₂) → c ∈ f '' Set.Icc 0 1 := by
    intro c hc
    rcases le_total c₁ c₂ with h | h
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [f, hc, max_eq_right h]⟩
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [f, hc, max_eq_left h]⟩
  by_cases hne : a₁ ≠ a₂ ∧ b₁ ≠ b₂
  · rcases hne with ⟨ha, hb⟩
    set D : ℝ := (a₂ - a₁) * (b₂ - b₁)
    have hD_ne : D ≠ 0 := mul_ne_zero (sub_ne_zero.mpr ha.symm) (sub_ne_zero.mpr hb.symm)
    have hb_sub : b₂ - b₁ ≠ 0 := sub_ne_zero.mpr hb.symm
    set lamC : ℝ := (pairCovClamp a₁ b₁ c₁ a₂ b₂ c₂ - b₁) / (b₂ - b₁)
    have hlamC_mem : lamC ∈ Set.Icc (0 : ℝ) 1 :=
      hmem_lam hb _ (pairCovClamp_mem_Icc a₁ b₁ c₁ a₂ b₂ c₂)
    have hq_eq : pairCovQuad a₁ b₁ c₁ a₂ b₂ c₂ (pairCovClamp a₁ b₁ c₁ a₂ b₂ c₂) = f lamC := by
      rw [show pairCovClamp a₁ b₁ c₁ a₂ b₂ c₂ = b₁ + lamC * (b₂ - b₁) by
          dsimp only [lamC]; field_simp [hb_sub]; ring]
      exact pairCovQuad_linear_param ha hb lamC
    rcases lt_or_gt_of_ne hD_ne with hD_neg | hD_pos
    · have hf_le : ∀ lam ∈ Set.Icc (0 : ℝ) 1, f lam ≤ max c₁ c₂ := fun lam hlam ↦ by
        have hterm : lam * (1 - lam) * D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg hlam.1 (by linarith [hlam.2])) hD_neg.le
        have hlin := hlin_bound lam hlam
        dsimp only [f, D] at hterm ⊢
        linarith [show lam * (1 - lam) * (a₂ - a₁) * (b₂ - b₁) =
          lam * (1 - lam) * ((a₂ - a₁) * (b₂ - b₁)) by ring]
      have hV_eq : V = max c₁ c₂ := by
        dsimp only [V]; rw [hq_eq]; exact max_eq_left (hf_le lamC hlamC_mem)
      exact hV_eq ▸ ⟨hend_mem _ rfl, fun _ ⟨lam, hlam, h⟩ ↦ h ▸ hf_le lam hlam⟩
    · set r : ℝ := (c₂ - c₁) / (2 * (a₂ - a₁)) + (b₁ + b₂) / 2
      set lamStar : ℝ := 1 / 2 + (c₂ - c₁) / (2 * D)
      have ha_sub : 2 * (a₂ - a₁) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr ha.symm)
      have hlamStar_eq : (r - b₁) / (b₂ - b₁) = lamStar := by
        dsimp only [r, lamStar, D]; field_simp [ha_sub, hb_sub]; ring
      have hf_sq : ∀ lam : ℝ, f lam = f lamStar - D * (lam - lamStar) ^ 2 := fun lam ↦ by
        dsimp only [f, lamStar, D]; field_simp [hD_ne]; ring
      have hclamp_def : pairCovClamp a₁ b₁ c₁ a₂ b₂ c₂ = (r ⊔ min b₁ b₂) ⊓ max b₁ b₂ := by
        rw [pairCovClamp_apply, ite_eq_left ⟨ha, hb⟩]
      have hV_mem : V ∈ f '' Set.Icc 0 1 := by
        rcases le_total (max c₁ c₂) (f lamC) with hmax | hmax
        · exact ⟨lamC, hlamC_mem, by dsimp only [V]; rw [hq_eq, max_eq_right hmax]⟩
        · exact hend_mem V (by dsimp only [V]; rw [hq_eq, max_eq_left hmax])
      refine ⟨hV_mem, ?_⟩
      rintro _ ⟨lam, hlam, rfl⟩
      rcases le_total lamStar 0 with h0 | h0
      · have hsq : (0 - lamStar) ^ 2 ≤ (lam - lamStar) ^ 2 := by nlinarith [hlam.1]
        have hle_f0 : f lam ≤ f 0 := by
          rw [hf_sq lam, hf_sq 0]; linarith [mul_le_mul_of_nonneg_left hsq hD_pos.le]
        exact hle_f0.trans ((by simp [f] : f 0 = c₁) ▸ (le_max_left c₁ c₂).trans (le_max_left _ _))
      · rcases le_or_gt lamStar 1 with h1 | h1
        · have hr_eq : r = b₁ + lamStar * (b₂ - b₁) := by
            rw [← hlamStar_eq]; field_simp [hb_sub]; ring
          have hr_mem : r ∈ Set.Icc (min b₁ b₂) (max b₁ b₂) := by
            rcases lt_or_gt_of_ne hb with hblt | hbgt
            · rw [min_eq_left hblt.le, max_eq_right hblt.le, hr_eq]
              exact ⟨by linarith [mul_nonneg h0 (sub_nonneg.mpr hblt.le)],
                by nlinarith [sub_nonneg.mpr hblt.le]⟩
            · rw [min_eq_right hbgt.le, max_eq_left hbgt.le, hr_eq]
              exact ⟨by nlinarith [sub_nonneg.mpr hbgt.le],
                by linarith [mul_nonneg h0 (sub_nonneg.mpr hbgt.le)]⟩
          have hlamC_eq : lamC = lamStar := by
            dsimp only [lamC]
            rw [hclamp_def, sup_eq_left.mpr hr_mem.1, inf_eq_left.mpr hr_mem.2, hlamStar_eq]
          have hle_max : f lam ≤ f lamStar := by
            rw [hf_sq lam]; linarith [mul_nonneg hD_pos.le (sq_nonneg (lam - lamStar))]
          rw [← hlamC_eq, ← hq_eq] at hle_max
          exact hle_max.trans (le_max_right _ _)
        · have hsq : (1 - lamStar) ^ 2 ≤ (lam - lamStar) ^ 2 := by nlinarith [hlam.2]
          have hle_f1 : f lam ≤ f 1 := by
            rw [hf_sq lam, hf_sq 1]; linarith [mul_le_mul_of_nonneg_left hsq hD_pos.le]
          exact hle_f1.trans
            ((by simp [f] : f 1 = c₂) ▸ (le_max_right c₁ c₂).trans (le_max_left _ _))
  · have hprod_zero : (a₂ - a₁) * (b₂ - b₁) = 0 := by
      by_contra hnz
      exact hne ⟨sub_ne_zero.mp (left_ne_zero_of_mul hnz) |>.symm,
        sub_ne_zero.mp (right_ne_zero_of_mul hnz) |>.symm⟩
    have hf_simp : ∀ lam : ℝ, f lam = (1 - lam) * c₁ + lam * c₂ := fun lam ↦ by
      dsimp only [f]; rw [mul_assoc _ (a₂ - a₁) (b₂ - b₁), hprod_zero, mul_zero, add_zero]
    have hV_eq : V = max c₁ c₂ := by
      dsimp only [V]
      rw [pairCovQuad_apply, ite_eq_right hne, max_eq_left (le_max_left _ _)]
    exact hV_eq ▸ ⟨hend_mem _ rfl,
      fun _ ⟨lam, hlam, h⟩ ↦ h ▸ (hf_simp lam).symm ▸ hlin_bound lam hlam⟩

/-- Closed-form `sSup` of the two-variable convex-combination quadratic over
$\lambda \in [0, 1]$. -/
theorem sSup_image_Icc_convexQuad (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    sSup
        ((fun lam : ℝ ↦ (1 - lam) * c₁ + lam * c₂ + lam * (1 - lam) * (a₂ - a₁) * (b₂ - b₁)) ''
          Set.Icc 0 1) =
      max (max c₁ c₂) (pairCovQuad a₁ b₁ c₁ a₂ b₂ c₂ (pairCovClamp a₁ b₁ c₁ a₂ b₂ c₂)) :=
  (isGreatest_image_Icc_convexQuad a₁ b₁ c₁ a₂ b₂ c₂).csSup_eq

end PairwiseCovariancePolynomials

end Papers.arxiv_2402_17462
