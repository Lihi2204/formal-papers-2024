module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Misha Feigin, Leo Kaminski, Ian A. B.
   Strachan, "Legendre transforms for type $A_{n}$ and $B_{n}$ $\vee$-systems",
   arXiv:2407.20349v1, https://arxiv.org/abs/2407.20349, DOI:
   https://doi.org/10.1088/1751-8121/ad8cb3. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_20349.BCTrigonometric

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Forward Comparison from Type $B_n$ Rational to Type $BC_{n-1}$ Trigonometric WDVV Solutions

Formalization of the forward comparison theorem (Theorem 5.2) in Section 5.2 of
Feigin--Kaminski--Strachan (`arXiv:2407.20349v1`), comparing the
Legendre-transformed type $B_n$ rational prepotential `bnRatLegendrePotential`
(`\eqref{eqn: Bn rat LT}`) with the Alkadhem--Feigin type $BC_{n-1}$ trigonometric WDVV
prepotential `bcTrigPotential` (`\eqref{eqn: AFBCn}`). See `BCTrigonometric.lean` for the
$BC_{n-1}$ prepotential setup and `ComparisonTypeBInverse.lean` for Theorem 5.3.

## Main declarations

* `Papers.arxiv_2407_20349.b2bcQ`, `Papers.arxiv_2407_20349.b2bcRParam`,
  `Papers.arxiv_2407_20349.b2bcS`, `Papers.arxiv_2407_20349.b2bcM`,
  `Papers.arxiv_2407_20349.b2bcLambda`, `Papers.arxiv_2407_20349.b2bcCoord`,
  `Papers.arxiv_2407_20349.b2bcCoordInv`, `Papers.arxiv_2407_20349.b2bcLinearEquiv`
* `Papers.arxiv_2407_20349.b2bc_paramSum_eq`, `Papers.arxiv_2407_20349.b2bc_h_eq`,
  `Papers.arxiv_2407_20349.b2bc_h_ne_zero`, `Papers.arxiv_2407_20349.b2bc_cond_eq`,
  `Papers.arxiv_2407_20349.b2bc_cond_ne_zero`,
  `Papers.arxiv_2407_20349.b2bc_sigma0_ne_zero`,
  `Papers.arxiv_2407_20349.b2bc_lambda_ne_zero`, `Papers.arxiv_2407_20349.b2bc_lambda_sq`
* `Papers.arxiv_2407_20349.b2bc_diff_eq_sum_cothPotential_sub`,
  `Papers.arxiv_2407_20349.b2bcDomain`, `Papers.arxiv_2407_20349.isOpen_b2bcDomain`,
  `Papers.arxiv_2407_20349.b2bcWitness_mem_b2bcDomain`,
  `Papers.arxiv_2407_20349.b2bcDomain_nonempty`,
  `Papers.arxiv_2407_20349.bnRat_to_bcTrig_eq_mod_quadPoly`

## Source correspondence

Corresponds to `main.tex` Section 5.2 (`\label{sn.Bnr2t}`,
lines 1112--1170): Theorem 5.2, `\eqref{eqn.B2BC.q}`--`\eqref{eqn.B2BC.m}`,
and `\eqref{eqn.Btrigrat.B2BCrel}`--`\eqref{eqn.Btrigrat.B2BCl}`.

## Formalization notes

In `main.tex` Theorem 5.2 (`\label{thm: B2BC}`, line 1129),
the paper prints exact equality $\frac{R}{\lambda}\widetilde{F}(\xi) = \widehat{F}(\hat{x})$.
Because $\tilde{f}(z) = -f(-iz)$ evaluates $f$ at $+\frac{K}{k_\gamma}\hat{x}$ whereas
$\widehat{F}$ evaluates $f$ at $-\frac{K}{k_\gamma}\hat{x}$, the relation holds up to a
complex quadratic polynomial (from $f(z) - f(-z)$) and requires the compatible square-root
branch $\lambda = \frac{2(K - k_\gamma)}{K}\sigma_0$ matching $\xi_0 = \sigma_0 \hat{x}^\gamma$
with $\sigma_0^2 = \frac{4 k_\gamma (K - k_\gamma)}{R}$. See `SourceCounterexamples.lean` and
`Papers/arxiv_2407_20349/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2407_20349

open Filter Matrix Set
open scoped ContDiff Topology

/-! ### Forward Comparison $B_{d+1} \to BC_d$ -/

section B2BCComparison

variable {d : ℕ}

/-- Parameter $q = -\frac{2 k_\gamma^2}{R K^2}$ (`\eqref{eqn.B2BC.q}`). -/
noncomputable def b2bcQ (k0 : ℂ) (k : Fin (d + 1) → ℂ) (γ : Fin (d + 1)) (R : ℂ) : ℂ :=
  -2 * k γ ^ 2 / (R * bnRatParamSum k0 k ^ 2)

/-- Definitional unfolding of `b2bcQ`. -/
theorem b2bcQ_def (k0 : ℂ) (k : Fin (d + 1) → ℂ) (γ : Fin (d + 1)) (R : ℂ) :
    b2bcQ k0 k γ R = -2 * k γ ^ 2 / (R * bnRatParamSum k0 k ^ 2) := by rfl

/-- Parameter $r = -\frac{4 k_\gamma^2 (k_0 + K)}{R K^2}$ (`\eqref{eqn.B2BC.r}`). -/
noncomputable def b2bcRParam (k0 : ℂ) (k : Fin (d + 1) → ℂ) (γ : Fin (d + 1)) (R : ℂ) : ℂ :=
  -4 * k γ ^ 2 * (k0 + bnRatParamSum k0 k) / (R * bnRatParamSum k0 k ^ 2)

/-- Definitional unfolding of `b2bcRParam`. -/
theorem b2bcRParam_def (k0 : ℂ) (k : Fin (d + 1) → ℂ) (γ : Fin (d + 1)) (R : ℂ) :
    b2bcRParam k0 k γ R =
      -4 * k γ ^ 2 * (k0 + bnRatParamSum k0 k) / (R * bnRatParamSum k0 k ^ 2) := by rfl

/-- Parameter $s = \frac{k_\gamma^2 (K - 1)}{R K^2}$ (`\eqref{eqn.B2BC.s}`). -/
noncomputable def b2bcS (k0 : ℂ) (k : Fin (d + 1) → ℂ) (γ : Fin (d + 1)) (R : ℂ) : ℂ :=
  k γ ^ 2 * (bnRatParamSum k0 k - 1) / (R * bnRatParamSum k0 k ^ 2)

/-- Definitional unfolding of `b2bcS`. -/
theorem b2bcS_def (k0 : ℂ) (k : Fin (d + 1) → ℂ) (γ : Fin (d + 1)) (R : ℂ) :
    b2bcS k0 k γ R = k γ ^ 2 * (bnRatParamSum k0 k - 1) / (R * bnRatParamSum k0 k ^ 2) := by rfl

/-- Reduced multiplicity parameters $m_\alpha = k_{\gamma.\mathrm{succAbove}\,\alpha}$
(`\eqref{eqn.B2BC.m}`). -/
def b2bcM (k : Fin (d + 1) → ℂ) (γ : Fin (d + 1)) : Fin d → ℂ :=
  fun α ↦ k (γ.succAbove α)

/-- Definitional unfolding of `b2bcM`. -/
theorem b2bcM_def (k : Fin (d + 1) → ℂ) (γ : Fin (d + 1)) :
    b2bcM k γ = fun α ↦ k (γ.succAbove α) := by rfl

/-- Entry evaluation of `b2bcM`. -/
@[simp, grind =]
theorem b2bcM_apply (k : Fin (d + 1) → ℂ) (γ : Fin (d + 1)) (α : Fin d) :
    b2bcM k γ α = k (γ.succAbove α) := by rfl

/-- Compatible branch $\lambda = \frac{2(K - k_\gamma)}{K}\sigma_0$ matching
$\xi_0 = \sigma_0 \hat{x}^\gamma$ where $\sigma_0^2 = \frac{4 k_\gamma (K - k_\gamma)}{R}$. -/
noncomputable def b2bcLambda (k0 : ℂ) (k : Fin (d + 1) → ℂ) (γ : Fin (d + 1)) (σ0 : ℂ) : ℂ :=
  (2 * (bnRatParamSum k0 k - k γ) / bnRatParamSum k0 k) * σ0

/-- Definitional unfolding of `b2bcLambda`. -/
theorem b2bcLambda_def (k0 : ℂ) (k : Fin (d + 1) → ℂ) (γ : Fin (d + 1)) (σ0 : ℂ) :
    b2bcLambda k0 k γ σ0 = (2 * (bnRatParamSum k0 k - k γ) / bnRatParamSum k0 k) * σ0 := by rfl

/-- Linear coordinate transformation $\hat{x} \mapsto \xi$ from $B_{d+1}$ Legendre coordinates
to $BC_d$ trigonometric coordinates (`\eqref{eqn.Btrigrat.B2BCy}`,
`\eqref{eqn.Btrigrat.B2BCxi}`). -/
noncomputable def b2bcCoord (k0 : ℂ) (k : Fin (d + 1) → ℂ) (γ : Fin (d + 1)) (σ0 : ℂ)
    (hx : Fin (d + 1) → ℂ) : Fin (d + 1) → ℂ :=
  Fin.cases (σ0 * hx γ)
    (fun α ↦ (Complex.I * bnRatParamSum k0 k / k γ) * hx (γ.succAbove α))

/-- Definitional unfolding of `b2bcCoord`. -/
theorem b2bcCoord_def (k0 : ℂ) (k : Fin (d + 1) → ℂ) (γ : Fin (d + 1)) (σ0 : ℂ)
    (hx : Fin (d + 1) → ℂ) :
    b2bcCoord k0 k γ σ0 hx =
      Fin.cases (σ0 * hx γ)
        (fun α ↦ (Complex.I * bnRatParamSum k0 k / k γ) * hx (γ.succAbove α)) := by rfl

/-- Zero-coordinate evaluation of `b2bcCoord`. -/
@[simp, grind =]
theorem b2bcCoord_zero (k0 : ℂ) (k : Fin (d + 1) → ℂ) (γ : Fin (d + 1)) (σ0 : ℂ)
    (hx : Fin (d + 1) → ℂ) :
    b2bcCoord k0 k γ σ0 hx 0 = σ0 * hx γ := by rfl

/-- Successor-coordinate evaluation of `b2bcCoord`. -/
@[simp, grind =]
theorem b2bcCoord_succ (k0 : ℂ) (k : Fin (d + 1) → ℂ) (γ : Fin (d + 1)) (σ0 : ℂ)
    (hx : Fin (d + 1) → ℂ) (α : Fin d) :
    b2bcCoord k0 k γ σ0 hx α.succ =
      (Complex.I * bnRatParamSum k0 k / k γ) * hx (γ.succAbove α) := by rfl

/-- Inverse linear coordinate transformation $\xi \mapsto \hat{x}$ for `b2bcCoord`. -/
noncomputable def b2bcCoordInv (k0 : ℂ) (k : Fin (d + 1) → ℂ) (γ : Fin (d + 1)) (σ0 : ℂ)
    (ξ : Fin (d + 1) → ℂ) : Fin (d + 1) → ℂ :=
  fun α ↦
    if hlt : (α : ℕ) < (γ : ℕ) then
      (-Complex.I * k γ / bnRatParamSum k0 k) * ξ ⟨(α : ℕ) + 1, by omega⟩
    else if α = γ then
      σ0⁻¹ * ξ 0
    else
      (-Complex.I * k γ / bnRatParamSum k0 k) * ξ α

/-- Definitional unfolding of `b2bcCoordInv`. -/
theorem b2bcCoordInv_def (k0 : ℂ) (k : Fin (d + 1) → ℂ) (γ : Fin (d + 1)) (σ0 : ℂ)
    (ξ : Fin (d + 1) → ℂ) :
    b2bcCoordInv k0 k γ σ0 ξ = fun α : Fin (d + 1) ↦
      if hlt : (α : ℕ) < (γ : ℕ) then
        (-Complex.I * k γ / bnRatParamSum k0 k) * ξ ⟨(α : ℕ) + 1, by omega⟩
      else if α = γ then σ0⁻¹ * ξ 0
      else (-Complex.I * k γ / bnRatParamSum k0 k) * ξ α := by rfl

/-- Evaluation of `b2bcCoordInv` at the distinguished index `γ`. -/
@[simp, grind =]
theorem b2bcCoordInv_gamma (k0 : ℂ) (k : Fin (d + 1) → ℂ) (γ : Fin (d + 1)) (σ0 : ℂ)
    (ξ : Fin (d + 1) → ℂ) :
    b2bcCoordInv k0 k γ σ0 ξ γ = σ0⁻¹ * ξ 0 := by
  simp [b2bcCoordInv_def]

/-- Evaluation of `b2bcCoordInv` at `γ.succAbove α`. -/
@[simp, grind =]
theorem b2bcCoordInv_succAbove (k0 : ℂ) (k : Fin (d + 1) → ℂ) (γ : Fin (d + 1)) (σ0 : ℂ)
    (ξ : Fin (d + 1) → ℂ) (α : Fin d) :
    b2bcCoordInv k0 k γ σ0 ξ (γ.succAbove α) =
      (-Complex.I * k γ / bnRatParamSum k0 k) * ξ α.succ := by
  rw [b2bcCoordInv_def]; dsimp only
  by_cases h : (α : ℕ) < (γ : ℕ)
  · have hlt : ((γ.succAbove α : Fin (d + 1)) : ℕ) < (γ : ℕ) := by
      rw [Fin.succAbove_of_castSucc_lt _ _ h]; exact h
    simp only [hlt, ↓reduceDIte]
    congr 2; ext; simp [Fin.succAbove_of_castSucc_lt _ _ h]
  · have hle : γ ≤ α.castSucc := Fin.le_def.mpr (Nat.le_of_not_lt h)
    have hgt : ¬(((γ.succAbove α : Fin (d + 1)) : ℕ) < (γ : ℕ)) := by
      rw [Fin.succAbove_of_le_castSucc _ _ hle]; simp only [Fin.val_succ]; omega
    simp only [hgt, ↓reduceDIte, γ.succAbove_ne α, ↓reduceIte]
    congr 2; ext; simp [Fin.succAbove_of_le_castSucc _ _ hle]

/-- Left inverse identity `b2bcCoordInv k0 k γ σ0 (b2bcCoord k0 k γ σ0 hx) = hx`. -/
theorem b2bcCoordInv_b2bcCoord {k0 : ℂ} {k : Fin (d + 1) → ℂ} {γ : Fin (d + 1)} {σ0 : ℂ}
    (hk : k γ ≠ 0) (hK : bnRatParamSum k0 k ≠ 0) (hσ0 : σ0 ≠ 0) (hx : Fin (d + 1) → ℂ) :
    b2bcCoordInv k0 k γ σ0 (b2bcCoord k0 k γ σ0 hx) = hx := by
  ext α; by_cases hα : α = γ
  · subst hα; simp [hσ0]
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hα
    rw [b2bcCoordInv_succAbove, b2bcCoord_succ]
    field_simp [hk, hK]; rw [Complex.I_sq]; ring

/-- Right inverse identity `b2bcCoord k0 k γ σ0 (b2bcCoordInv k0 k γ σ0 ξ) = ξ`. -/
theorem b2bcCoord_b2bcCoordInv {k0 : ℂ} {k : Fin (d + 1) → ℂ} {γ : Fin (d + 1)} {σ0 : ℂ}
    (hk : k γ ≠ 0) (hK : bnRatParamSum k0 k ≠ 0) (hσ0 : σ0 ≠ 0) (ξ : Fin (d + 1) → ℂ) :
    b2bcCoord k0 k γ σ0 (b2bcCoordInv k0 k γ σ0 ξ) = ξ := by
  ext α; refine Fin.cases ?_ (fun i ↦ ?_) α
  · simp [hσ0]
  · rw [b2bcCoord_succ, b2bcCoordInv_succAbove]
    field_simp [hk, hK]; rw [Complex.I_sq]; ring

/-- The coordinate change `b2bcCoord k0 k γ σ0` packaged as a `ℂ`-linear equivalence. -/
noncomputable def b2bcLinearEquiv {k0 : ℂ} {k : Fin (d + 1) → ℂ} {γ : Fin (d + 1)} {σ0 : ℂ}
    (hk : k γ ≠ 0) (hK : bnRatParamSum k0 k ≠ 0) (hσ0 : σ0 ≠ 0) :
    (Fin (d + 1) → ℂ) ≃ₗ[ℂ] (Fin (d + 1) → ℂ) where
  toFun := b2bcCoord k0 k γ σ0
  map_add' u v := by ext α; refine Fin.cases ?_ (fun i ↦ ?_) α <;> simp <;> ring
  map_smul' c u := by ext α; refine Fin.cases ?_ (fun i ↦ ?_) α <;> simp <;> ring
  invFun := b2bcCoordInv k0 k γ σ0
  left_inv := b2bcCoordInv_b2bcCoord hk hK hσ0
  right_inv := b2bcCoord_b2bcCoordInv hk hK hσ0

/-- Forward evaluation of `b2bcLinearEquiv`. -/
@[simp, grind =]
theorem b2bcLinearEquiv_apply {k0 : ℂ} {k : Fin (d + 1) → ℂ} {γ : Fin (d + 1)} {σ0 : ℂ}
    (hk : k γ ≠ 0) (hK : bnRatParamSum k0 k ≠ 0) (hσ0 : σ0 ≠ 0) (hx : Fin (d + 1) → ℂ) :
    b2bcLinearEquiv hk hK hσ0 hx = b2bcCoord k0 k γ σ0 hx := by rfl

/-- Inverse evaluation of `b2bcLinearEquiv`. -/
@[simp, grind =]
theorem b2bcLinearEquiv_symm_apply {k0 : ℂ} {k : Fin (d + 1) → ℂ} {γ : Fin (d + 1)} {σ0 : ℂ}
    (hk : k γ ≠ 0) (hK : bnRatParamSum k0 k ≠ 0) (hσ0 : σ0 ≠ 0) (ξ : Fin (d + 1) → ℂ) :
    (b2bcLinearEquiv hk hK hσ0).symm ξ = b2bcCoordInv k0 k γ σ0 ξ := by rfl

/-- Parameter sum identity $M = K - k_0 - k_\gamma$ (`\eqref{eqn.BCn.M}`). -/
theorem b2bc_paramSum_eq (k0 : ℂ) (k : Fin (d + 1) → ℂ) (γ : Fin (d + 1)) :
    bcTrigParamSum (b2bcM k γ) = bnRatParamSum k0 k - k0 - k γ := by
  rw [bcTrigParamSum_def, bnRatParamSum_def, Fin.sum_univ_succAbove k γ]
  simp only [b2bcM_apply]; ring

/-- Value of $h = \frac{4 k_\gamma^2 (k_\gamma - K)}{R K^2}$ (`\eqref{eqn.Btrigrat.B2BCh}`). -/
theorem b2bc_h_eq {k0 : ℂ} {k : Fin (d + 1) → ℂ} {γ : Fin (d + 1)} {R : ℂ}
    (hK : bnRatParamSum k0 k ≠ 0) (hR : R ≠ 0) :
    bcTrigH (b2bcQ k0 k γ R) (b2bcRParam k0 k γ R) (b2bcS k0 k γ R) (b2bcM k γ) =
      4 * k γ ^ 2 * (k γ - bnRatParamSum k0 k) / (R * bnRatParamSum k0 k ^ 2) := by
  rw [bcTrigH_def, b2bcQ_def, b2bcRParam_def, b2bcS_def, b2bc_paramSum_eq k0 k γ]
  field_simp [hK, hR]; ring

/-- Nonvanishing of `bcTrigH` under the $B_{d+1} \to BC_d$ parameter map. -/
theorem b2bc_h_ne_zero {k0 : ℂ} {k : Fin (d + 1) → ℂ} {γ : Fin (d + 1)} {R : ℂ}
    (hk : k γ ≠ 0) (hK : bnRatParamSum k0 k ≠ 0) (hKγ : bnRatParamSum k0 k ≠ k γ) (hR : R ≠ 0) :
    bcTrigH (b2bcQ k0 k γ R) (b2bcRParam k0 k γ R) (b2bcS k0 k γ R) (b2bcM k γ) ≠ 0 := by
  rw [b2bc_h_eq hK hR]
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hk)) (sub_ne_zero.mpr hKγ.symm))
    (mul_ne_zero hR (pow_ne_zero 2 hK))

/-- Value of the non-degeneracy quantity
$q(r + 8s + 2q(M - 2)) = -\frac{8 k_\gamma^5}{R^2 K^4}$ (`\eqref{eqn: BCn cond}`). -/
theorem b2bc_cond_eq {k0 : ℂ} {k : Fin (d + 1) → ℂ} {γ : Fin (d + 1)} {R : ℂ}
    (hK : bnRatParamSum k0 k ≠ 0) (hR : R ≠ 0) :
    b2bcQ k0 k γ R * (b2bcRParam k0 k γ R + 8 * b2bcS k0 k γ R +
        2 * b2bcQ k0 k γ R * (bcTrigParamSum (b2bcM k γ) - 2)) =
      -8 * k γ ^ 5 / (R ^ 2 * bnRatParamSum k0 k ^ 4) := by
  rw [b2bcQ_def, b2bcRParam_def, b2bcS_def, b2bc_paramSum_eq k0 k γ]
  field_simp [hK, hR]; ring

/-- Nonvanishing of `\eqref{eqn: BCn cond}` under the $B_{d+1} \to BC_d$ parameter map. -/
theorem b2bc_cond_ne_zero {k0 : ℂ} {k : Fin (d + 1) → ℂ} {γ : Fin (d + 1)} {R : ℂ}
    (hk : k γ ≠ 0) (hK : bnRatParamSum k0 k ≠ 0) (hR : R ≠ 0) :
    b2bcQ k0 k γ R * (b2bcRParam k0 k γ R + 8 * b2bcS k0 k γ R +
        2 * b2bcQ k0 k γ R * (bcTrigParamSum (b2bcM k γ) - 2)) ≠ 0 := by
  rw [b2bc_cond_eq hK hR]
  exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 5 hk))
    (mul_ne_zero (pow_ne_zero 2 hR) (pow_ne_zero 4 hK))

/-- Nonvanishing of $\sigma_0$ from $\sigma_0^2 = \frac{4 k_\gamma (K - k_\gamma)}{R}$. -/
theorem b2bc_sigma0_ne_zero {k0 : ℂ} {k : Fin (d + 1) → ℂ} {γ : Fin (d + 1)} {R σ0 : ℂ}
    (hk : k γ ≠ 0) (hKγ : bnRatParamSum k0 k ≠ k γ) (hR : R ≠ 0)
    (hσ : σ0 ^ 2 = 4 * k γ * (bnRatParamSum k0 k - k γ) / R) : σ0 ≠ 0 := by
  intro h0; rw [h0, zero_pow two_ne_zero] at hσ
  exact (div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hk) (sub_ne_zero.mpr hKγ)) hR)
    hσ.symm

/-- Nonvanishing of `b2bcLambda` under the compatible square-root branch. -/
theorem b2bc_lambda_ne_zero {k0 : ℂ} {k : Fin (d + 1) → ℂ} {γ : Fin (d + 1)} {R σ0 : ℂ}
    (hk : k γ ≠ 0) (hK : bnRatParamSum k0 k ≠ 0) (hKγ : bnRatParamSum k0 k ≠ k γ) (hR : R ≠ 0)
    (hσ : σ0 ^ 2 = 4 * k γ * (bnRatParamSum k0 k - k γ) / R) :
    b2bcLambda k0 k γ σ0 ≠ 0 := by
  rw [b2bcLambda_def]
  exact mul_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hKγ)) hK)
    (b2bc_sigma0_ne_zero hk hKγ hR hσ)

/-- Branch identities for $\lambda^2$ (`\eqref{eqn.Btrigrat.B2BCl}` and `\eqref{eqn.BCn.lambda}`):
$\lambda^2 = \frac{16 k_\gamma (K - k_\gamma)^3}{R K^2} =
\frac{2 h^3}{q(r + 8s + 2q(M - 2))}$. -/
theorem b2bc_lambda_sq {k0 : ℂ} {k : Fin (d + 1) → ℂ} {γ : Fin (d + 1)} {R σ0 : ℂ}
    (hk : k γ ≠ 0) (hK : bnRatParamSum k0 k ≠ 0) (hR : R ≠ 0)
    (hσ : σ0 ^ 2 = 4 * k γ * (bnRatParamSum k0 k - k γ) / R) :
    b2bcLambda k0 k γ σ0 ^ 2 =
        16 * k γ * (bnRatParamSum k0 k - k γ) ^ 3 / (R * bnRatParamSum k0 k ^ 2) ∧
      b2bcLambda k0 k γ σ0 ^ 2 =
        2 * bcTrigH (b2bcQ k0 k γ R) (b2bcRParam k0 k γ R) (b2bcS k0 k γ R) (b2bcM k γ) ^ 3 /
          (b2bcQ k0 k γ R * (b2bcRParam k0 k γ R + 8 * b2bcS k0 k γ R +
            2 * b2bcQ k0 k γ R * (bcTrigParamSum (b2bcM k γ) - 2))) := by
  have h1 : b2bcLambda k0 k γ σ0 ^ 2 =
      16 * k γ * (bnRatParamSum k0 k - k γ) ^ 3 / (R * bnRatParamSum k0 k ^ 2) := by
    rw [b2bcLambda_def, mul_pow, hσ]; field_simp [hK, hR]; ring
  refine ⟨h1, ?_⟩
  rw [h1, b2bc_h_eq hK hR, b2bc_cond_eq hK hR]
  field_simp [hk, hK, hR]; ring

/-- Exact pointwise difference formula between $\frac{R}{\lambda}\widetilde{F}(\xi)$ and
$\widehat{F}(\hat{x})$ for all $\hat{x} \in \mathbb{C}^{d+1}$: the cubic parts cancel
identically and the remainder is a finite linear combination of $f(z) - f(-z)$ terms. -/
theorem b2bc_diff_eq_sum_cothPotential_sub {k0 : ℂ} {k : Fin (d + 1) → ℂ} {γ : Fin (d + 1)}
    {R σ0 : ℂ} (hk : k γ ≠ 0) (hK : bnRatParamSum k0 k ≠ 0) (hKγ : bnRatParamSum k0 k ≠ k γ)
    (hR : R ≠ 0) (hσ : σ0 ^ 2 = 4 * k γ * (bnRatParamSum k0 k - k γ) / R)
    (hx : Fin (d + 1) → ℂ) :
    let K := bnRatParamSum k0 k
    let m := b2bcM k γ
    let lam := b2bcLambda k0 k γ σ0
    (R / lam) * bcTrigPotential (b2bcQ k0 k γ R) (b2bcRParam k0 k γ R) (b2bcS k0 k γ R) lam m
        (b2bcCoord k0 k γ σ0 hx) - bnRatLegendrePotential k0 k γ hx =
      (∑ i : Fin d, (4 * m i * k γ ^ 2 * (k0 + K) / K ^ 2) *
          (Complex.cothPotential ((K / k γ) * hx (γ.succAbove i)) -
            Complex.cothPotential (-((K / k γ) * hx (γ.succAbove i))))) +
        (∑ i : Fin d, (m i * k γ ^ 2 * (m i - K) / K ^ 2) *
          (Complex.cothPotential ((2 * K / k γ) * hx (γ.succAbove i)) -
            Complex.cothPotential (-((2 * K / k γ) * hx (γ.succAbove i))))) +
        ∑ i : Fin d, ∑ j : Fin d, if i < j then
          (2 * m i * m j * k γ ^ 2 / K ^ 2) *
            ((Complex.cothPotential ((K / k γ) * (hx (γ.succAbove i) + hx (γ.succAbove j))) -
                Complex.cothPotential
                  (-((K / k γ) * (hx (γ.succAbove i) + hx (γ.succAbove j))))) +
              (Complex.cothPotential ((K / k γ) * (hx (γ.succAbove i) - hx (γ.succAbove j))) -
                Complex.cothPotential
                  (-((K / k γ) * (hx (γ.succAbove i) - hx (γ.succAbove j))))))
        else 0 := by
  intro K m lam
  have hσ0 := b2bc_sigma0_ne_zero hk hKγ hR hσ
  have hlam : lam ≠ 0 := b2bc_lambda_ne_zero hk hK hKγ hR hσ
  have hKγ' : K - k γ ≠ 0 := sub_ne_zero.mpr hKγ
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hmiI : -Complex.I * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
  have harg1 : ∀ i : Fin d,
      -Complex.I * b2bcCoord k0 k γ σ0 hx i.succ = (K / k γ) * hx (γ.succAbove i) := fun i ↦ by
    rw [b2bcCoord_succ]
    calc -Complex.I * (Complex.I * K / k γ * hx (γ.succAbove i))
        = (-Complex.I * Complex.I) * ((K / k γ) * hx (γ.succAbove i)) := by ring
      _ = (K / k γ) * hx (γ.succAbove i) := by rw [hmiI, one_mul]
  have hcubic0 : (R / lam) * ((1 / 3 : ℂ) * b2bcCoord k0 k γ σ0 hx 0 ^ 3) =
      bnRatMetric k0 k γ γ / 6 * hx γ ^ 3 := by
    rw [b2bcCoord_zero, bnRatMetric_apply]; simp only [↓reduceIte]
    have hcoeff : (R / lam) * ((1 / 3 : ℂ) * σ0 ^ 3) = 4 * k γ * K / 6 := by
      have hσ3 : σ0 ^ 3 = σ0 ^ 2 * σ0 := by ring
      rw [hσ3, hσ]; dsimp only [lam, b2bcLambda, K]; field_simp [hK, hKγ', hR, hσ0]; ring
    calc (R / lam) * ((1 / 3 : ℂ) * (σ0 * hx γ) ^ 3)
        = ((R / lam) * ((1 / 3 : ℂ) * σ0 ^ 3)) * hx γ ^ 3 := by ring
      _ = 4 * k γ * K / 6 * hx γ ^ 3 := by rw [hcoeff]
  have hcubic1 : (R / lam) * (bcTrigH (b2bcQ k0 k γ R) (b2bcRParam k0 k γ R) (b2bcS k0 k γ R) m *
        b2bcCoord k0 k γ σ0 hx 0 * ∑ i : Fin d, m i * b2bcCoord k0 k γ σ0 hx i.succ ^ 2) =
      ∑ a : Fin (d + 1), if a = γ then 0 else bnRatMetric k0 k a a / 2 * hx γ * hx a ^ 2 := by
    rw [sum_ne_succAbove γ (fun a ↦ bnRatMetric k0 k a a / 2 * hx γ * hx a ^ 2),
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [b2bcCoord_zero, b2bcCoord_succ, b2bc_h_eq hK hR, bnRatMetric_apply]; simp only [↓reduceIte]
    have hsq : (Complex.I * K / k γ * hx (γ.succAbove i)) ^ 2 =
        -(K ^ 2 / k γ ^ 2) * hx (γ.succAbove i) ^ 2 := by
      calc (Complex.I * K / k γ * hx (γ.succAbove i)) ^ 2
          = Complex.I ^ 2 * (K ^ 2 / k γ ^ 2) * hx (γ.succAbove i) ^ 2 := by ring
        _ = -(K ^ 2 / k γ ^ 2) * hx (γ.succAbove i) ^ 2 := by rw [hI2]; ring
    rw [hsq]
    dsimp only [lam, b2bcLambda, m, b2bcM, K]; field_simp [hk, hK, hKγ', hR, hσ0]; ring
  have hdiag1 : (R / lam) * (lam * b2bcRParam k0 k γ R *
        ∑ i : Fin d, m i * fTilde (b2bcCoord k0 k γ σ0 hx i.succ)) =
      ∑ i : Fin d, (4 * m i * k γ ^ 2 * (k0 + K) / K ^ 2) *
        Complex.cothPotential ((K / k γ) * hx (γ.succAbove i)) := by
    rw [Finset.mul_sum (f := fun i ↦ m i * fTilde (b2bcCoord k0 k γ σ0 hx i.succ)),
      Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fTilde_def, harg1 i, b2bcRParam_def]; dsimp only [K]; field_simp [hlam, hK, hR]
  have hdiag2 : (R / lam) * (lam * ∑ i : Fin d,
        (b2bcS k0 k γ R * m i + (1 / 2 : ℂ) * b2bcQ k0 k γ R * m i * (m i - 1)) *
          fTilde (2 * b2bcCoord k0 k γ σ0 hx i.succ)) =
      ∑ i : Fin d, (m i * k γ ^ 2 * (m i - K) / K ^ 2) *
        Complex.cothPotential ((2 * K / k γ) * hx (γ.succAbove i)) := by
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fTilde_def, show -Complex.I * (2 * b2bcCoord k0 k γ σ0 hx i.succ) =
        2 * (-Complex.I * b2bcCoord k0 k γ σ0 hx i.succ) by ring, harg1 i,
      show 2 * (K / k γ * hx (γ.succAbove i)) = (2 * K / k γ) * hx (γ.succAbove i) by ring,
      b2bcS_def, b2bcQ_def]
    dsimp only [K]; field_simp [hlam, hK, hR]; ring
  have hpair : (R / lam) * (lam * b2bcQ k0 k γ R * ∑ i : Fin d, ∑ j : Fin d,
        if i < j then m i * m j * (fTilde (b2bcCoord k0 k γ σ0 hx i.succ +
            b2bcCoord k0 k γ σ0 hx j.succ) +
          fTilde (b2bcCoord k0 k γ σ0 hx i.succ - b2bcCoord k0 k γ σ0 hx j.succ)) else 0) =
      ∑ i : Fin d, ∑ j : Fin d, if i < j then (2 * m i * m j * k γ ^ 2 / K ^ 2) *
        (Complex.cothPotential ((K / k γ) * (hx (γ.succAbove i) + hx (γ.succAbove j))) +
          Complex.cothPotential ((K / k γ) * (hx (γ.succAbove i) - hx (γ.succAbove j))))
      else 0 := by
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hij
    · rw [fTilde_def, fTilde_def, mul_add (-Complex.I), mul_sub (-Complex.I), harg1 i, harg1 j,
        ← mul_add, ← mul_sub, b2bcQ_def]
      dsimp only [K]; field_simp [hlam, hK, hR]; ring
    · ring
  have hhat_pair : (∑ a : Fin (d + 1), ∑ b : Fin (d + 1), if a < b ∧ a ≠ γ ∧ b ≠ γ then
        (2 * k a * k b * k γ ^ 2 / K ^ 2) *
          (Complex.cothPotential (-(K / k γ) * (hx a + hx b)) +
            Complex.cothPotential (-(K / k γ) * (hx a - hx b))) else 0) =
      ∑ i : Fin d, ∑ j : Fin d, if i < j then (2 * m i * m j * k γ ^ 2 / K ^ 2) *
        (Complex.cothPotential (-((K / k γ) * (hx (γ.succAbove i) + hx (γ.succAbove j)))) +
          Complex.cothPotential (-((K / k γ) * (hx (γ.succAbove i) - hx (γ.succAbove j)))))
      else 0 := by
    rw [sum_pair_succAbove γ]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hij
    · simp only [m, b2bcM_apply, neg_mul]
    · rfl
  have hhat_diag : (∑ a : Fin (d + 1), if a = γ then 0 else
        (4 * k a * k γ ^ 2 * (k0 + K) / K ^ 2) * Complex.cothPotential (-(K / k γ) * hx a) +
          (k a * k γ ^ 2 * (k a - K) / K ^ 2) * Complex.cothPotential (-(2 * K / k γ) * hx a)) =
      (∑ i : Fin d, (4 * m i * k γ ^ 2 * (k0 + K) / K ^ 2) *
          Complex.cothPotential (-((K / k γ) * hx (γ.succAbove i)))) +
        ∑ i : Fin d, (m i * k γ ^ 2 * (m i - K) / K ^ 2) *
          Complex.cothPotential (-((2 * K / k γ) * hx (γ.succAbove i))) := by
    rw [sum_ne_succAbove γ, Finset.sum_add_distrib]
    simp only [m, b2bcM_apply, neg_mul]
  rw [bcTrigPotential_def, bnRatLegendrePotential_def]
  dsimp only
  rw [mul_add, mul_add, mul_add, mul_add]
  rw [hcubic0, hcubic1, hdiag1, hdiag2, hpair, hhat_pair, hhat_diag]
  have hs1 : (∑ i : Fin d, (4 * m i * k γ ^ 2 * (k0 + K) / K ^ 2) *
        Complex.cothPotential ((K / k γ) * hx (γ.succAbove i))) -
      (∑ i : Fin d, (4 * m i * k γ ^ 2 * (k0 + K) / K ^ 2) *
        Complex.cothPotential (-((K / k γ) * hx (γ.succAbove i)))) =
      ∑ i : Fin d, (4 * m i * k γ ^ 2 * (k0 + K) / K ^ 2) *
        (Complex.cothPotential ((K / k γ) * hx (γ.succAbove i)) -
          Complex.cothPotential (-((K / k γ) * hx (γ.succAbove i)))) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hs2 : (∑ i : Fin d, (m i * k γ ^ 2 * (m i - K) / K ^ 2) *
        Complex.cothPotential ((2 * K / k γ) * hx (γ.succAbove i))) -
      (∑ i : Fin d, (m i * k γ ^ 2 * (m i - K) / K ^ 2) *
        Complex.cothPotential (-((2 * K / k γ) * hx (γ.succAbove i)))) =
      ∑ i : Fin d, (m i * k γ ^ 2 * (m i - K) / K ^ 2) *
        (Complex.cothPotential ((2 * K / k γ) * hx (γ.succAbove i)) -
          Complex.cothPotential (-((2 * K / k γ) * hx (γ.succAbove i)))) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hs3 : (∑ i : Fin d, ∑ j : Fin d, if i < j then (2 * m i * m j * k γ ^ 2 / K ^ 2) *
        (Complex.cothPotential ((K / k γ) * (hx (γ.succAbove i) + hx (γ.succAbove j))) +
          Complex.cothPotential ((K / k γ) * (hx (γ.succAbove i) - hx (γ.succAbove j))))
        else 0) -
      (∑ i : Fin d, ∑ j : Fin d, if i < j then (2 * m i * m j * k γ ^ 2 / K ^ 2) *
        (Complex.cothPotential (-((K / k γ) * (hx (γ.succAbove i) + hx (γ.succAbove j)))) +
          Complex.cothPotential (-((K / k γ) * (hx (γ.succAbove i) - hx (γ.succAbove j)))))
        else 0) =
      ∑ i : Fin d, ∑ j : Fin d, if i < j then (2 * m i * m j * k γ ^ 2 / K ^ 2) *
        ((Complex.cothPotential ((K / k γ) * (hx (γ.succAbove i) + hx (γ.succAbove j))) -
            Complex.cothPotential (-((K / k γ) * (hx (γ.succAbove i) + hx (γ.succAbove j))))) +
          (Complex.cothPotential ((K / k γ) * (hx (γ.succAbove i) - hx (γ.succAbove j))) -
            Complex.cothPotential (-((K / k γ) * (hx (γ.succAbove i) - hx (γ.succAbove j))))))
        else 0 := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  linear_combination hs1 + hs2 + hs3

/-- Common two-sided slit-plane regularity domain for comparing `bnRatLegendrePotential` and
`bcTrigPotential` under `b2bcCoord`. -/
def b2bcDomain (k0 : ℂ) (k : Fin (d + 1) → ℂ) (γ : Fin (d + 1)) (σ0 : ℂ) :
    Set (Fin (d + 1) → ℂ) :=
  bnRatTargetDomain k0 k γ ∩ {hx | b2bcCoord k0 k γ σ0 hx ∈ bcTrigDomain d}

/-- Membership characterization of `b2bcDomain`. -/
theorem b2bcDomain_def (k0 : ℂ) (k : Fin (d + 1) → ℂ) (γ : Fin (d + 1)) (σ0 : ℂ)
    (hx : Fin (d + 1) → ℂ) :
    hx ∈ b2bcDomain k0 k γ σ0 ↔
      hx ∈ bnRatTargetDomain k0 k γ ∧ b2bcCoord k0 k γ σ0 hx ∈ bcTrigDomain d := by rfl

/-- `b2bcDomain k0 k γ σ0` is open in `Fin (d + 1) → ℂ`. -/
theorem isOpen_b2bcDomain (k0 : ℂ) (k : Fin (d + 1) → ℂ) (γ : Fin (d + 1)) (σ0 : ℂ) :
    IsOpen (b2bcDomain k0 k γ σ0) := by
  have hcont : Continuous (b2bcCoord k0 k γ σ0) := continuous_pi fun α ↦
    Fin.cases (continuous_const.mul (continuous_apply γ))
      (fun i ↦ continuous_const.mul (continuous_apply (γ.succAbove i))) α
  exact (isOpen_bnRatTargetDomain k0 k γ).inter ((isOpen_bcTrigDomain d).preimage hcont)

/-- The pulled-back witness `b2bcCoordInv k0 k γ σ0 (bcTrigWitness d)` lies in
`b2bcDomain k0 k γ σ0`. -/
theorem b2bcWitness_mem_b2bcDomain {k0 : ℂ} {k : Fin (d + 1) → ℂ} {γ : Fin (d + 1)} {σ0 : ℂ}
    (hk : k γ ≠ 0) (hK : bnRatParamSum k0 k ≠ 0) (hσ0 : σ0 ≠ 0) :
    b2bcCoordInv k0 k γ σ0 (bcTrigWitness d) ∈ b2bcDomain k0 k γ σ0 := by
  have hboth := bcTrigWitness_slit_both d
  have hcoord : b2bcCoord k0 k γ σ0 (b2bcCoordInv k0 k γ σ0 (bcTrigWitness d)) =
      bcTrigWitness d := b2bcCoord_b2bcCoordInv hk hK hσ0 (bcTrigWitness d)
  have harg : ∀ i : Fin d,
      (bnRatParamSum k0 k / k γ) * b2bcCoordInv k0 k γ σ0 (bcTrigWitness d) (γ.succAbove i) =
        -Complex.I * bcTrigWitness d i.succ := fun i ↦ by
    rw [b2bcCoordInv_succAbove]; field_simp [hk, hK]
  refine (b2bcDomain_def k0 k γ σ0 _).mpr ⟨(bnRatTargetDomain_def k0 k γ _).mpr ⟨?_, ?_⟩, ?_⟩
  · intro a ha; obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq ha
    rw [mul_assoc 2, mul_assoc 4, harg i,
      show 2 * (-Complex.I * bcTrigWitness d i.succ) =
        -(2 * Complex.I * bcTrigWitness d i.succ) by ring,
      show 4 * (-Complex.I * bcTrigWitness d i.succ) =
        -(4 * Complex.I * bcTrigWitness d i.succ) by ring]
    exact ⟨(hboth.1 i).1.2, (hboth.1 i).2.2⟩
  · intro a b hab ha hb
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq ha
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hb
    have hij : i < j := γ.succAbove_lt_succAbove_iff.mp hab
    rw [mul_assoc 2, mul_assoc 2, mul_add, mul_sub, harg i, harg j,
      show 2 * (-Complex.I * bcTrigWitness d i.succ + -Complex.I * bcTrigWitness d j.succ) =
        -(2 * Complex.I * (bcTrigWitness d i.succ + bcTrigWitness d j.succ)) by ring,
      show 2 * (-Complex.I * bcTrigWitness d i.succ - -Complex.I * bcTrigWitness d j.succ) =
        -(2 * Complex.I * (bcTrigWitness d i.succ - bcTrigWitness d j.succ)) by ring]
    exact ⟨(hboth.2 i j hij).1.2, (hboth.2 i j hij).2.2⟩
  · rw [hcoord]; exact bcTrigWitness_mem_bcTrigDomain d

/-- `b2bcDomain k0 k γ σ0` is nonempty whenever `k γ ≠ 0`, `K ≠ 0`, and `σ0 ≠ 0`. -/
theorem b2bcDomain_nonempty {k0 : ℂ} {k : Fin (d + 1) → ℂ} {γ : Fin (d + 1)} {σ0 : ℂ}
    (hk : k γ ≠ 0) (hK : bnRatParamSum k0 k ≠ 0) (hσ0 : σ0 ≠ 0) :
    (b2bcDomain k0 k γ σ0).Nonempty :=
  ⟨b2bcCoordInv k0 k γ σ0 (bcTrigWitness d), b2bcWitness_mem_b2bcDomain hk hK hσ0⟩

/-- Forward comparison theorem (`\label{thm: B2BC}`, `\eqref{eqn.Btrigrat.B2BCrel}`): on any open
preconnected subset $U \subseteq \mathrm{b2bcDomain}(k_0, k, \gamma, \sigma_0)$,
$\frac{R}{\lambda}\widetilde{F}(\xi)$ and $\widehat{F}(\hat{x})$ agree up to a complex quadratic
polynomial `quadPoly c0 c1 q2 hx`. -/
theorem bnRat_to_bcTrig_eq_mod_quadPoly {k0 : ℂ} {k : Fin (d + 1) → ℂ} {γ : Fin (d + 1)}
    {R σ0 : ℂ} (hk : k γ ≠ 0) (hK : bnRatParamSum k0 k ≠ 0) (hKγ : bnRatParamSum k0 k ≠ k γ)
    (hR : R ≠ 0) (hσ : σ0 ^ 2 = 4 * k γ * (bnRatParamSum k0 k - k γ) / R)
    {U : Set (Fin (d + 1) → ℂ)} (hU_open : IsOpen U) (hU_conn : IsPreconnected U)
    (hU_sub : U ⊆ b2bcDomain k0 k γ σ0) :
    ∃ (c0 : ℂ) (c1 : Fin (d + 1) → ℂ) (q2 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ),
      ∀ hx ∈ U,
        (R / b2bcLambda k0 k γ σ0) *
          bcTrigPotential (b2bcQ k0 k γ R) (b2bcRParam k0 k γ R) (b2bcS k0 k γ R)
            (b2bcLambda k0 k γ σ0) (b2bcM k γ) (b2bcCoord k0 k γ σ0 hx) =
          bnRatLegendrePotential k0 k γ hx + quadPoly c0 c1 q2 hx := by
  set K := bnRatParamSum k0 k
  set m := b2bcM k γ
  have hKγ_div : K / k γ ≠ 0 := div_ne_zero hK hk
  have h2Kγ_div : 2 * K / k γ ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hK) hk
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hq1 : ∀ i : Fin d, ∃ c0 c1 q2, ∀ hx ∈ U,
      Complex.cothPotential ((K / k γ) * hx (γ.succAbove i)) -
        Complex.cothPotential (-((K / k γ) * hx (γ.succAbove i))) = quadPoly c0 c1 q2 hx := by
    intro i
    let L : (Fin (d + 1) → ℂ) →ₗ[ℂ] ℂ := (K / k γ) • LinearMap.proj (γ.succAbove i)
    refine cothDiff_quadPoly_of_linear L (r := γ.succAbove i) (by simp [L, hKγ_div])
      hU_open hU_conn (fun hx hxU ↦ ?_) (fun hx hxU ↦ ?_)
    · have h := ((bcTrigDomain_def d _).mp (hU_sub hxU).2).1 i |>.1
      rw [b2bcCoord_succ] at h
      rwa [show -2 * L hx = 2 * Complex.I * ((Complex.I * K / k γ) * hx (γ.succAbove i)) by
        simp only [L, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
        calc -2 * (K / k γ * hx (γ.succAbove i))
            = 2 * Complex.I ^ 2 * (K / k γ * hx (γ.succAbove i)) := by rw [hI2]; ring
          _ = 2 * Complex.I * (Complex.I * K / k γ * hx (γ.succAbove i)) := by ring]
    · have h := ((bnRatTargetDomain_def k0 k γ hx).mp (hU_sub hxU).1).1 (γ.succAbove i)
        (γ.succAbove_ne i) |>.1
      rwa [show 2 * L hx = 2 * (K / k γ) * hx (γ.succAbove i) by
        simp only [L, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]; ring]
  have hq2 : ∀ i : Fin d, ∃ c0 c1 q2, ∀ hx ∈ U,
      Complex.cothPotential ((2 * K / k γ) * hx (γ.succAbove i)) -
        Complex.cothPotential (-((2 * K / k γ) * hx (γ.succAbove i))) = quadPoly c0 c1 q2 hx := by
    intro i
    let L : (Fin (d + 1) → ℂ) →ₗ[ℂ] ℂ := (2 * K / k γ) • LinearMap.proj (γ.succAbove i)
    refine cothDiff_quadPoly_of_linear L (r := γ.succAbove i) (by simp [L, h2Kγ_div])
      hU_open hU_conn (fun hx hxU ↦ ?_) (fun hx hxU ↦ ?_)
    · have h := ((bcTrigDomain_def d _).mp (hU_sub hxU).2).1 i |>.2
      rw [b2bcCoord_succ] at h
      rwa [show -2 * L hx = 4 * Complex.I * ((Complex.I * K / k γ) * hx (γ.succAbove i)) by
        simp only [L, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
        calc -2 * (2 * K / k γ * hx (γ.succAbove i))
            = 4 * Complex.I ^ 2 * (K / k γ * hx (γ.succAbove i)) := by rw [hI2]; ring
          _ = 4 * Complex.I * (Complex.I * K / k γ * hx (γ.succAbove i)) := by ring]
    · have h := ((bnRatTargetDomain_def k0 k γ hx).mp (hU_sub hxU).1).1 (γ.succAbove i)
        (γ.succAbove_ne i) |>.2
      rwa [show 2 * L hx = 4 * (K / k γ) * hx (γ.succAbove i) by
        simp only [L, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]; ring]
  have hqp : ∀ i j : Fin d, i < j → ∃ c0 c1 q2, ∀ hx ∈ U,
      (Complex.cothPotential ((K / k γ) * (hx (γ.succAbove i) + hx (γ.succAbove j))) -
          Complex.cothPotential (-((K / k γ) * (hx (γ.succAbove i) + hx (γ.succAbove j))))) +
        (Complex.cothPotential ((K / k γ) * (hx (γ.succAbove i) - hx (γ.succAbove j))) -
          Complex.cothPotential (-((K / k γ) * (hx (γ.succAbove i) - hx (γ.succAbove j))))) =
        quadPoly c0 c1 q2 hx := by
    intro i j hij
    have hne : γ.succAbove i ≠ γ.succAbove j := (γ.succAbove_lt_succAbove_iff.mpr hij).ne
    let La : (Fin (d + 1) → ℂ) →ₗ[ℂ] ℂ :=
      (K / k γ) • ((LinearMap.proj (γ.succAbove i) : (Fin (d + 1) → ℂ) →ₗ[ℂ] ℂ) +
        (LinearMap.proj (γ.succAbove j) : (Fin (d + 1) → ℂ) →ₗ[ℂ] ℂ))
    let Ls : (Fin (d + 1) → ℂ) →ₗ[ℂ] ℂ :=
      (K / k γ) • ((LinearMap.proj (γ.succAbove i) : (Fin (d + 1) → ℂ) →ₗ[ℂ] ℂ) -
        (LinearMap.proj (γ.succAbove j) : (Fin (d + 1) → ℂ) →ₗ[ℂ] ℂ))
    obtain ⟨ca0, ca1, qa2, ha⟩ := cothDiff_quadPoly_of_linear La (r := γ.succAbove i)
      (by simp [La, hne, hKγ_div]) hU_open hU_conn
      (fun hx hxU ↦ by
        have h := ((bcTrigDomain_def d _).mp (hU_sub hxU).2).2 i j hij |>.1
        rw [b2bcCoord_succ, b2bcCoord_succ] at h
        rwa [show -2 * La hx = 2 * Complex.I * ((Complex.I * K / k γ) * hx (γ.succAbove i) +
            (Complex.I * K / k γ) * hx (γ.succAbove j)) by
          simp only [La, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.proj_apply,
            smul_eq_mul]
          calc -2 * (K / k γ * (hx (γ.succAbove i) + hx (γ.succAbove j)))
              = 2 * Complex.I ^ 2 * (K / k γ * (hx (γ.succAbove i) + hx (γ.succAbove j))) := by
                  rw [hI2]; ring
            _ = _ := by ring])
      (fun hx hxU ↦ by
        have h := ((bnRatTargetDomain_def k0 k γ hx).mp (hU_sub hxU).1).2
          (γ.succAbove i) (γ.succAbove j) (γ.succAbove_lt_succAbove_iff.mpr hij)
          (γ.succAbove_ne i) (γ.succAbove_ne j) |>.1
        rwa [show 2 * La hx = 2 * (K / k γ) * (hx (γ.succAbove i) + hx (γ.succAbove j)) by
          simp only [La, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.proj_apply,
            smul_eq_mul]; ring])
    obtain ⟨cs0, cs1, qs2, hs⟩ := cothDiff_quadPoly_of_linear Ls (r := γ.succAbove i)
      (by simp [Ls, hne, hKγ_div]) hU_open hU_conn
      (fun hx hxU ↦ by
        have h := ((bcTrigDomain_def d _).mp (hU_sub hxU).2).2 i j hij |>.2
        rw [b2bcCoord_succ, b2bcCoord_succ] at h
        rwa [show -2 * Ls hx = 2 * Complex.I * ((Complex.I * K / k γ) * hx (γ.succAbove i) -
            (Complex.I * K / k γ) * hx (γ.succAbove j)) by
          simp only [Ls, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.proj_apply,
            smul_eq_mul]
          calc -2 * (K / k γ * (hx (γ.succAbove i) - hx (γ.succAbove j)))
              = 2 * Complex.I ^ 2 * (K / k γ * (hx (γ.succAbove i) - hx (γ.succAbove j))) := by
                  rw [hI2]; ring
            _ = _ := by ring])
      (fun hx hxU ↦ by
        have h := ((bnRatTargetDomain_def k0 k γ hx).mp (hU_sub hxU).1).2
          (γ.succAbove i) (γ.succAbove j) (γ.succAbove_lt_succAbove_iff.mpr hij)
          (γ.succAbove_ne i) (γ.succAbove_ne j) |>.2
        rwa [show 2 * Ls hx = 2 * (K / k γ) * (hx (γ.succAbove i) - hx (γ.succAbove j)) by
          simp only [Ls, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.proj_apply,
            smul_eq_mul]; ring])
    exact ⟨ca0 + cs0, fun p ↦ ca1 p + cs1 p, Matrix.of fun p q ↦ qa2 p q + qs2 p q,
      fun hx hxU ↦ by
        have h1 := ha hx hxU
        have h2 := hs hx hxU
        simp only [La, Ls, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
          LinearMap.proj_apply, smul_eq_mul] at h1 h2
        rw [h1, h2, quadPoly_add]⟩
  choose a0 a1 a2 ha using hq1
  choose b0 b1 b2 hb using hq2
  choose p0 p1 p2 hp using hqp
  let w1 : Fin d → ℂ := fun i ↦ 4 * m i * k γ ^ 2 * (k0 + K) / K ^ 2
  let w2 : Fin d → ℂ := fun i ↦ m i * k γ ^ 2 * (m i - K) / K ^ 2
  let wp : Fin d → Fin d → ℂ := fun i j ↦ 2 * m i * m j * k γ ^ 2 / K ^ 2
  let P0 : Fin d → Fin d → ℂ := fun i j ↦ if hij : i < j then wp i j * p0 i j hij else 0
  let P1 : Fin d → Fin d → Fin (d + 1) → ℂ :=
    fun i j r ↦ if hij : i < j then wp i j * p1 i j hij r else 0
  let P2 : Fin d → Fin d → Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
    fun i j ↦ Matrix.of fun r s ↦ if hij : i < j then wp i j * p2 i j hij r s else 0
  refine ⟨(∑ i, w1 i * a0 i) + (∑ i, w2 i * b0 i) + ∑ i, ∑ j, P0 i j,
    fun r ↦ (∑ i, w1 i * a1 i r) + (∑ i, w2 i * b1 i r) + ∑ i, ∑ j, P1 i j r,
    Matrix.of fun r s ↦ (∑ i, w1 i * a2 i r s) + (∑ i, w2 i * b2 i r s) + ∑ i, ∑ j, P2 i j r s,
    fun hx hxU ↦ ?_⟩
  have hdiff := b2bc_diff_eq_sum_cothPotential_sub hk hK hKγ hR hσ hx
  have hs1 : (∑ i : Fin d, w1 i * (Complex.cothPotential ((K / k γ) * hx (γ.succAbove i)) -
        Complex.cothPotential (-((K / k γ) * hx (γ.succAbove i))))) =
      quadPoly (∑ i, w1 i * a0 i) (fun r ↦ ∑ i, w1 i * a1 i r)
        (Matrix.of fun r s ↦ ∑ i, w1 i * a2 i r s) hx := by
    have hq := quadPoly_sum Finset.univ (fun i ↦ w1 i * a0 i) (fun i r ↦ w1 i * a1 i r)
      (fun i ↦ Matrix.of fun r s ↦ w1 i * a2 i r s) hx
    simp only [Matrix.of_apply] at hq
    rw [← hq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [ha i hx hxU, quadPoly_smul]
  have hs2 : (∑ i : Fin d, w2 i * (Complex.cothPotential ((2 * K / k γ) * hx (γ.succAbove i)) -
        Complex.cothPotential (-((2 * K / k γ) * hx (γ.succAbove i))))) =
      quadPoly (∑ i, w2 i * b0 i) (fun r ↦ ∑ i, w2 i * b1 i r)
        (Matrix.of fun r s ↦ ∑ i, w2 i * b2 i r s) hx := by
    have hq := quadPoly_sum Finset.univ (fun i ↦ w2 i * b0 i) (fun i r ↦ w2 i * b1 i r)
      (fun i ↦ Matrix.of fun r s ↦ w2 i * b2 i r s) hx
    simp only [Matrix.of_apply] at hq
    rw [← hq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hb i hx hxU, quadPoly_smul]
  have hs3 : (∑ i : Fin d, ∑ j : Fin d, if i < j then wp i j *
        ((Complex.cothPotential ((K / k γ) * (hx (γ.succAbove i) + hx (γ.succAbove j))) -
            Complex.cothPotential (-((K / k γ) * (hx (γ.succAbove i) + hx (γ.succAbove j))))) +
          (Complex.cothPotential ((K / k γ) * (hx (γ.succAbove i) - hx (γ.succAbove j))) -
            Complex.cothPotential (-((K / k γ) * (hx (γ.succAbove i) - hx (γ.succAbove j))))))
        else 0) =
      quadPoly (∑ i, ∑ j, P0 i j) (fun r ↦ ∑ i, ∑ j, P1 i j r)
        (Matrix.of fun r s ↦ ∑ i, ∑ j, P2 i j r s) hx := by
    have hq := quadPoly_sum Finset.univ (fun i ↦ ∑ j, P0 i j) (fun i r ↦ ∑ j, P1 i j r)
      (fun i ↦ Matrix.of fun r s ↦ ∑ j, P2 i j r s) hx
    simp only [Matrix.of_apply] at hq
    rw [← hq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hq' := quadPoly_sum Finset.univ (P0 i) (P1 i) (P2 i) hx
    rw [← hq']
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte, ↓reduceDIte, P0, P1, P2]
      rw [hp i j hij hx hxU, quadPoly_smul]
    · simp [hij, P0, P1, P2, quadPoly_def, Matrix.of_apply]
  have hsum_q : quadPoly (∑ i, w1 i * a0 i) (fun r ↦ ∑ i, w1 i * a1 i r)
        (Matrix.of fun r s ↦ ∑ i, w1 i * a2 i r s) hx +
      quadPoly (∑ i, w2 i * b0 i) (fun r ↦ ∑ i, w2 i * b1 i r)
        (Matrix.of fun r s ↦ ∑ i, w2 i * b2 i r s) hx +
      quadPoly (∑ i, ∑ j, P0 i j) (fun r ↦ ∑ i, ∑ j, P1 i j r)
        (Matrix.of fun r s ↦ ∑ i, ∑ j, P2 i j r s) hx =
      quadPoly ((∑ i, w1 i * a0 i) + (∑ i, w2 i * b0 i) + ∑ i, ∑ j, P0 i j)
        (fun r ↦ (∑ i, w1 i * a1 i r) + (∑ i, w2 i * b1 i r) + ∑ i, ∑ j, P1 i j r)
        (Matrix.of fun r s ↦ (∑ i, w1 i * a2 i r s) + (∑ i, w2 i * b2 i r s) +
          ∑ i, ∑ j, P2 i j r s) hx := by
    rw [quadPoly_add, quadPoly_add]; simp only [Matrix.of_apply]
  dsimp only [K, m, w1, w2, wp] at hdiff hs1 hs2 hs3 hsum_q
  linear_combination hdiff + hs1 + hs2 + hs3 + hsum_q

end B2BCComparison

end Papers.arxiv_2407_20349
