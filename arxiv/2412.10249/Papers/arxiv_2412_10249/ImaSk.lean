module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Perelli, Carola-Bibiane
   Schonlieb, Matthias J. Ehrhardt, "Stochastic Multiresolution Image Sketching for Inverse
   Imaging Problems", arXiv:2412.10249, https://arxiv.org/abs/2412.10249. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Alessandro Perelli, Carola-Bibiane Schönlieb, and Matthias J. Ehrhardt,
"Stochastic Multiresolution Image Sketching for Inverse Imaging Problems",
arXiv:2412.10249 (v1), https://arxiv.org/abs/2412.10249.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See Papers/arxiv_2412_10249/README.md.
-/

public import Papers.arxiv_2412_10249.Convergence
public import Papers.arxiv_2412_10249.Multiresolution

import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# ImaSk Algorithm, Linear Convergence, and Sequential ImaSk-Seq Variant

This module formalizes the `ImaSk` primal-dual algorithm (`Sec2_ImaSk_Algorithm.tex`, Algorithm
2.1), the $L_2$ data-fit Fenchel conjugate and proximal operator, the correlation
operators $\bar{K}_1, \bar{K}_2$ and their adjoint counterparts, the linear convergence theorem
for `ImaSk` together with a concrete $2 \times 2$ multiresolution
counterexample to the literal statement of Theorem 2.2, and the sequential extrapolated variant
`ImaSk-Seq` (`Sec4_Simulations_Results.tex`, Algorithm 4.1) in
`namespace Papers.arxiv_2412_10249`.

## Main declarations

* `l2DataFit`, `l2DataFitConj`, `fenchelConjugate_l2DataFit`, `proximalMap_l2DataFitConj`:
  quadratic data fidelity $f(y) = \frac{1}{2}\|b - y\|^2$, Fenchel conjugate
  $f^*(y) = \langle b, y \rangle + \frac{1}{2}\|y\|^2$, `1`-strong convexity, and proximal map
  $\mathrm{prox}_{\sigma f^*}(p) = (1 + \sigma)^{-1}(p - \sigma b)$.
* `imaSkStep`, `imaSkTrajectory`: single-step transition and sample-path trajectory of Algorithm 2.1
  (`ImaSk`).
* `imaSkRescaleEquiv`, `imaSkRescaleEquiv_imaSkTrajectory`: exact trajectory conjugation between
  `ImaSk` and normalized primal-dual SAGA under $(\tilde{x}, \tilde{y}) = (\sqrt{\mu} x, y)$.
* `imaSkCorrOp1`, `imaSkCorrOp2`, `imaSkAdjCorrOp1`, `imaSkAdjCorrOp2`, `imaSkConvTheta`,
  `imaSk_expected_norm_sq_le`, `imaSk_expected_norm_sq_le_of_adjoint_eq`: correlation operators,
  repaired linear convergence bound, and symmetric-sketch corollary.
* `imaSkCounterexampleForwardOp`, `imaSk_counterexample_corr_norms`: concrete $2 \times 2$
  multiresolution sketch counterexample showing that $\|\bar{K}_1^{\mathrm{adj}}\|^2$ and
  $\|\bar{K}_2^{\mathrm{adj}}\|^2$ strictly exceed $\|\bar{K}_1\|^2$ and $\|\bar{K}_2\|^2$.
* `imaSkSeqStep`, `imaSkSeqTrajectory`: sequential dual-before-primal extrapolated variant
  `ImaSk-Seq`.

## Source correspondence

Read against `arXiv:2412.10249v1`:

* `Sec2_ImaSk_Algorithm.tex`, Algorithm 2.1 (`\label{table:ImaSk}`, lines 80–96):
  `imaSkStep`, `imaSkTrajectory`.
* `Sec2_ImaSk_Algorithm.tex`, correlation operators and Theorem 2.2 (`\label{thm:convImaSk}`,
  lines 103–118): `imaSkCorrOp1`, `imaSkCorrOp2`, `imaSkAdjCorrOp1`, `imaSkAdjCorrOp2`,
  `imaSkConvTheta`, `imaSk_expected_norm_sq_le`, `imaSk_expected_norm_sq_le_of_adjoint_eq`.
* `Sec4_Simulations_Results.tex`, Section 4.2 (lines 97–102): `l2DataFit`, `l2DataFitConj`,
  `fenchelConjugate_l2DataFit`, `isStronglyConvex_one_l2DataFitConj`, `proximalMap_l2DataFitConj`.
* `Sec4_Simulations_Results.tex`, Algorithm 4.1 (`\label{table:ImaSk_seq}`, lines 378–395):
  `imaSkSeqStep`, `imaSkSeqTrajectory`.

## Formalization Notes

* `Sec2_ImaSk_Algorithm.tex`, Theorem 2.2 (`\label{thm:convImaSk}`, lines 115–117):
  1. Line 116 writes $\frac{b}{\mu}\|\bar{\mathbf{K}}_2\mathbf{x}\|^2$ with an unbound vector
     $\mathbf{x}$ in place of the squared operator norm $\|\bar{\mathbf{K}}_2\|^2$ (or
     $\max(\|\bar{\mathbf{K}}_2\|^2, \|\bar{\mathbf{K}}_2^{\mathrm{adj}}\|^2)$).
  2. When the sketched operators $\mathbf{K}_i = \mathbf{K}\mathbf{S}_i$ are not self-adjoint
     (which occurs generically even when $\mathbf{S}_i^* = \mathbf{S}_i$, because $\mathbf{K}$ and
     $\mathbf{S}_i$ do not commute), the block operators
     $\mathbf{B}_i(x, y) = (p_i \mathbf{K}_i^\dagger y, -p_i \mathbf{K}_i x)$ in Theorem 3.3 yield
     $\mu\bar{L}_p^2 = \max(\|\bar{\mathbf{K}}_1\|^2, \|\bar{\mathbf{K}}_1^{\mathrm{adj}}\|^2)$ and
     $\mu\bar{L}^2 = \max(\|\bar{\mathbf{K}}_2\|^2, \|\bar{\mathbf{K}}_2^{\mathrm{adj}}\|^2)$.
     `imaSk_counterexample_corr_norms` exhibits a $2 \times 2$ multiresolution sketch family where
     $\|\bar{\mathbf{K}}_1\|^2 \le 20 < 321/16 \le \|\bar{\mathbf{K}}_1^{\mathrm{adj}}\|^2$ and
     $\|\bar{\mathbf{K}}_2\|^2 \le 10 < 321/32 \le \|\bar{\mathbf{K}}_2^{\mathrm{adj}}\|^2$.
-/

public section

noncomputable section

open scoped ENNReal NNReal RealInnerProductSpace InnerProduct

namespace Papers.arxiv_2412_10249

/-! ### L2 data fidelity, Fenchel conjugate, and proximal operator -/

section L2DataFidelity

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Quadratic $L_2$ data-fit functional $f(y) = \frac{1}{2}\|b - y\|^2$. -/
def l2DataFit (b y : Y) : EReal :=
  ((1 / 2 * ‖b - y‖ ^ 2 : ℝ) : EReal)

omit [InnerProductSpace ℝ Y] in
@[simp, grind =]
theorem l2DataFit_apply (b y : Y) :
    l2DataFit b y = ((1 / 2 * ‖b - y‖ ^ 2 : ℝ) : EReal) := (rfl)

/-- Fenchel conjugate $f^*(y) = \langle b, y \rangle + \frac{1}{2}\|y\|^2$ of
$f(y) = \frac{1}{2}\|b - y\|^2$. -/
def l2DataFitConj (b y : Y) : EReal :=
  ((⟪b, y⟫ + 1 / 2 * ‖y‖ ^ 2 : ℝ) : EReal)

@[simp, grind =]
theorem l2DataFitConj_apply (b y : Y) :
    l2DataFitConj b y = ((⟪b, y⟫ + 1 / 2 * ‖y‖ ^ 2 : ℝ) : EReal) := (rfl)

/-- `l2DataFitConj b` is proper on `Y`. -/
theorem isProper_l2DataFitConj (b : Y) : TauCeti.IsProper (l2DataFitConj b) := by
  rw [TauCeti.isProper_iff]
  exact ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩

/-- `l2DataFitConj b` is continuous and hence lower semicontinuous. -/
theorem lowerSemicontinuous_l2DataFitConj (b : Y) :
    LowerSemicontinuous (l2DataFitConj b) := by
  have hcont : Continuous fun y : Y ↦ ⟪b, y⟫ + 1 / 2 * ‖y‖ ^ 2 :=
    (continuous_const.inner continuous_id).add (continuous_const.mul (continuous_norm.pow 2))
  exact EReal.continuous_coe_iff.2 hcont |>.lowerSemicontinuous

/-- `l2DataFitConj b` is `1`-strongly convex on `Y`. -/
theorem isStronglyConvex_one_l2DataFitConj (b : Y) :
    IsStronglyConvex 1 (l2DataFitConj b) := by
  rw [isStronglyConvex_iff]
  have hlin : Convex ℝ {p : Y × ℝ | ((⟪b, p.1⟫ : ℝ) : EReal) ≤ p.2} := by
    intro p₁ hp₁ p₂ hp₂ a b' ha hb' hab
    simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff, Prod.fst_add, Prod.smul_fst,
      Prod.snd_add, Prod.smul_snd, smul_eq_mul, inner_add_right, inner_smul_right] at hp₁ hp₂ ⊢
    nlinarith
  convert hlin using 1
  ext ⟨y, r⟩
  simp only [Set.mem_ofPred_eq, l2DataFitConj_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  constructor <;> intro h <;> linarith

/-- Exact Fenchel conjugate identity `fenchelConjugate (innerₗ Y) (l2DataFit b) = l2DataFitConj b`.
-/
theorem fenchelConjugate_l2DataFit (b : Y) :
    TauCeti.fenchelConjugate (innerₗ Y) (l2DataFit b) = l2DataFitConj b := by
  ext y
  rw [TauCeti.fenchelConjugate_apply, l2DataFitConj_apply]
  refine le_antisymm (iSup_le fun x ↦ ?_) ?_
  · simp only [innerₗ_apply_apply, l2DataFit_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hsq : 0 ≤ 1 / 2 * ‖x - (b + y)‖ ^ 2 := by positivity
    have hid : 1 / 2 * ‖x - (b + y)‖ ^ 2 =
        1 / 2 * ‖b - x‖ ^ 2 - ⟪x, y⟫ + ⟪b, y⟫ + 1 / 2 * ‖y‖ ^ 2 := by
      have h1 : ‖x - (b + y)‖ ^ 2 = ‖(x - b) - y‖ ^ 2 := by
        congr 1; abel_nf
      rw [h1, norm_sub_sq_real, norm_sub_rev x b, inner_sub_left]
      ring
    linarith
  · refine le_trans ?_ (le_iSup (fun x : Y ↦
        ((innerₗ Y x y : ℝ) : EReal) - l2DataFit b x) (b + y))
    simp only [innerₗ_apply_apply, l2DataFit_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff,
      sub_add_cancel_left, norm_neg, inner_add_left]
    have hself : ⟪y, y⟫ = ‖y‖ ^ 2 := real_inner_self_eq_norm_sq y
    linarith

/-- Subdifferential characterization `u ∈ ∂(l2DataFitConj b)(y) ↔ u = b + y`. -/
theorem mem_subdifferential_l2DataFitConj_iff (b y u : Y) :
    u ∈ TauCeti.subdifferential (innerₗ Y) (l2DataFitConj b) y ↔ u = b + y := by
  rw [TauCeti.mem_subdifferential_iff]
  refine ⟨fun ⟨_, _, hle⟩ ↦ ?_, fun hu ↦ ?_⟩
  · have h1 := hle (y + (u - (b + y)))
    simp only [l2DataFitConj_apply, innerₗ_apply_apply, ← EReal.coe_add, EReal.coe_le_coe_iff,
      add_sub_cancel_left] at h1
    have hexp : ‖y + (u - (b + y))‖ ^ 2 =
        ‖y‖ ^ 2 + 2 * ⟪y, u - (b + y)⟫ + ‖u - (b + y)‖ ^ 2 := norm_add_sq_real _ _
    rw [inner_add_right, hexp] at h1
    have hnorm_zero : ‖u - (b + y)‖ ^ 2 = 0 := by
      have hinner_u : ⟪u - (b + y), u⟫ =
          ⟪u - (b + y), b⟫ + ⟪u - (b + y), y⟫ + ‖u - (b + y)‖ ^ 2 := by
        calc ⟪u - (b + y), u⟫ = ⟪u - (b + y), (b + y) + (u - (b + y))⟫ := by
              congr 1; abel
          _ = ⟪u - (b + y), b + y⟫ + ⟪u - (b + y), u - (b + y)⟫ := inner_add_right _ _ _
          _ = ⟪u - (b + y), b⟫ + ⟪u - (b + y), y⟫ + ‖u - (b + y)‖ ^ 2 := by
              rw [inner_add_right, real_inner_self_eq_norm_sq]
      linarith [sq_nonneg ‖u - (b + y)‖,
        real_inner_comm (u - (b + y)) b, real_inner_comm (u - (b + y)) y]
    have hv : u - (b + y) = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm_zero)
    exact sub_eq_zero.1 hv
  · subst hu
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun y' ↦ ?_⟩
    simp only [l2DataFitConj_apply, innerₗ_apply_apply, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hsq : 0 ≤ 1 / 2 * ‖y' - y‖ ^ 2 := by positivity
    have hexp : ‖y' - y‖ ^ 2 = ‖y'‖ ^ 2 - 2 * ⟪y, y'⟫ + ‖y‖ ^ 2 := by
      rw [norm_sub_sq_real y' y, real_inner_comm y' y]
    rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_comm y y',
      real_inner_comm b y', real_inner_comm b y, real_inner_self_eq_norm_sq]
    linarith

/-- Closed-form proximal operator of `l2DataFitConj b` on a complete real Hilbert space `Y`:
`proximalMap (l2DataFitConj b) σ p = (1 + σ)⁻¹ • (p - σ • b)`. -/
theorem proximalMap_l2DataFitConj [CompleteSpace Y] (b : Y) {σ : ℝ≥0} (hσ : 0 < σ) (p : Y) :
    TauCeti.proximalMap (l2DataFitConj b) σ p =
      (1 + (σ : ℝ))⁻¹ • (p - (σ : ℝ) • b) := by
  have hprop := isProper_l2DataFitConj b
  have hconv := (isStronglyConvex_one_l2DataFitConj b).convex_epigraph zero_le_one
  have hlsc := lowerSemicontinuous_l2DataFitConj b
  symm
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hprop hconv hlsc hσ,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hprop hconv hσ,
    mem_subdifferential_l2DataFitConj_iff]
  have hσ' : (σ : ℝ) ≠ 0 := (NNReal.coe_pos.2 hσ).ne'
  have h1σ : 1 + (σ : ℝ) ≠ 0 := by positivity
  calc (σ : ℝ)⁻¹ • (p - (1 + (σ : ℝ))⁻¹ • (p - (σ : ℝ) • b))
      = ((σ : ℝ)⁻¹ * (1 - (1 + (σ : ℝ))⁻¹)) • p +
          ((σ : ℝ)⁻¹ * (1 + (σ : ℝ))⁻¹ * (σ : ℝ)) • b := by
        module
    _ = (1 + (σ : ℝ))⁻¹ • p + (1 - (1 + (σ : ℝ))⁻¹ * (σ : ℝ)) • b := by
        congr 2
        · field_simp [hσ', h1σ]; ring
        · field_simp [hσ', h1σ]; ring
    _ = b + (1 + (σ : ℝ))⁻¹ • (p - (σ : ℝ) • b) := by
        module

end L2DataFidelity

/-! ### ImaSk algorithm (Algorithm 2.1) and rescaling equivalence -/

section ImaSkAlgorithm

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Single-step transition of `ImaSk` (`Sec2_ImaSk_Algorithm.tex`, Algorithm 2.1) for minimizing
`1 / 2 * ‖K x - b‖ ^ 2 + R x` with `μ`-strongly convex `R`. -/
def imaSkStep {r : ℕ} (R : X → EReal) (K : Fin r → X →L[ℝ] Y) (b : Y)
    (p : Fin r → ℝ) (μ : ℝ) (hμ : 0 < μ) (σ : ℝ≥0)
    (state : X × Y × (Fin r → X) × (Fin r → Y)) (idx : Fin r) :
    X × Y × (Fin r → X) × (Fin r → Y) :=
  let φ' := Function.update state.2.2.1 idx (((K idx)†) state.2.1)
  let ψ' := Function.update state.2.2.2 idx (K idx state.1)
  let ξ := φ' idx - state.2.2.1 idx + ∑ i : Fin r, p i • state.2.2.1 i
  let ζ := ψ' idx - state.2.2.2 idx + ∑ i : Fin r, p i • state.2.2.2 i
  (TauCeti.proximalMap R (σ * ⟨μ⁻¹, inv_nonneg.2 hμ.le⟩)
      (state.1 - ((σ : ℝ) * μ⁻¹) • ξ),
    (1 + (σ : ℝ))⁻¹ • (state.2.1 + (σ : ℝ) • ζ - (σ : ℝ) • b),
    φ', ψ')

@[simp, grind =]
theorem imaSkStep_fst {r : ℕ} (R : X → EReal) (K : Fin r → X →L[ℝ] Y) (b : Y)
    (p : Fin r → ℝ) (μ : ℝ) (hμ : 0 < μ) (σ : ℝ≥0)
    (state : X × Y × (Fin r → X) × (Fin r → Y)) (idx : Fin r) :
    (imaSkStep R K b p μ hμ σ state idx).1 =
      TauCeti.proximalMap R (σ * ⟨μ⁻¹, inv_nonneg.2 hμ.le⟩)
        (state.1 - ((σ : ℝ) * μ⁻¹) •
          ((((K idx)†) state.2.1) - state.2.2.1 idx + ∑ i : Fin r, p i • state.2.2.1 i)) := by
  simp [imaSkStep]

@[simp, grind =]
theorem imaSkStep_snd_fst {r : ℕ} (R : X → EReal) (K : Fin r → X →L[ℝ] Y) (b : Y)
    (p : Fin r → ℝ) (μ : ℝ) (hμ : 0 < μ) (σ : ℝ≥0)
    (state : X × Y × (Fin r → X) × (Fin r → Y)) (idx : Fin r) :
    (imaSkStep R K b p μ hμ σ state idx).2.1 =
      (1 + (σ : ℝ))⁻¹ •
        (state.2.1 + (σ : ℝ) • (K idx state.1 - state.2.2.2 idx +
          ∑ i : Fin r, p i • state.2.2.2 i) - (σ : ℝ) • b) := by
  simp [imaSkStep]

@[simp, grind =]
theorem imaSkStep_snd_snd_fst {r : ℕ} (R : X → EReal) (K : Fin r → X →L[ℝ] Y) (b : Y)
    (p : Fin r → ℝ) (μ : ℝ) (hμ : 0 < μ) (σ : ℝ≥0)
    (state : X × Y × (Fin r → X) × (Fin r → Y)) (idx : Fin r) :
    (imaSkStep R K b p μ hμ σ state idx).2.2.1 =
      Function.update state.2.2.1 idx (((K idx)†) state.2.1) := (rfl)

@[simp, grind =]
theorem imaSkStep_snd_snd_snd {r : ℕ} (R : X → EReal) (K : Fin r → X →L[ℝ] Y) (b : Y)
    (p : Fin r → ℝ) (μ : ℝ) (hμ : 0 < μ) (σ : ℝ≥0)
    (state : X × Y × (Fin r → X) × (Fin r → Y)) (idx : Fin r) :
    (imaSkStep R K b p μ hμ σ state idx).2.2.2 =
      Function.update state.2.2.2 idx (K idx state.1) := (rfl)

/-- Sample-path trajectory of `ImaSk` driven by `ω : ℕ → Fin r`. -/
def imaSkTrajectory {r : ℕ} (R : X → EReal) (K : Fin r → X →L[ℝ] Y) (b : Y)
    (p : Fin r → ℝ) (μ : ℝ) (hμ : 0 < μ) (σ : ℝ≥0)
    (init : X × Y × (Fin r → X) × (Fin r → Y)) (ω : ℕ → Fin r) :
    ℕ → X × Y × (Fin r → X) × (Fin r → Y)
  | 0 => init
  | k + 1 => imaSkStep R K b p μ hμ σ (imaSkTrajectory R K b p μ hμ σ init ω k) (ω k)

@[simp, grind =]
theorem imaSkTrajectory_zero {r : ℕ} (R : X → EReal) (K : Fin r → X →L[ℝ] Y) (b : Y)
    (p : Fin r → ℝ) (μ : ℝ) (hμ : 0 < μ) (σ : ℝ≥0)
    (init : X × Y × (Fin r → X) × (Fin r → Y)) (ω : ℕ → Fin r) :
    imaSkTrajectory R K b p μ hμ σ init ω 0 = init := (rfl)

@[simp, grind =]
theorem imaSkTrajectory_succ {r : ℕ} (R : X → EReal) (K : Fin r → X →L[ℝ] Y) (b : Y)
    (p : Fin r → ℝ) (μ : ℝ) (hμ : 0 < μ) (σ : ℝ≥0)
    (init : X × Y × (Fin r → X) × (Fin r → Y)) (ω : ℕ → Fin r) (k : ℕ) :
    imaSkTrajectory R K b p μ hμ σ init ω (k + 1) =
      imaSkStep R K b p μ hμ σ (imaSkTrajectory R K b p μ hμ σ init ω k) (ω k) := (rfl)

/-- Rescaling map sending an `ImaSk` state `(x, y, φ, ψ)` to the normalized primal-dual SAGA state
`(√μ • x, y, fun i ↦ p i • ψ i, fun i ↦ ((√μ)⁻¹ * p i) • φ i)`. -/
def imaSkRescaleMap {r : ℕ} (p : Fin r → ℝ) (μ : ℝ)
    (state : X × Y × (Fin r → X) × (Fin r → Y)) :
    X × Y × (Fin r → Y) × (Fin r → X) :=
  (Real.sqrt μ • state.1, state.2.1,
    fun i ↦ p i • state.2.2.2 i,
    fun i ↦ ((Real.sqrt μ)⁻¹ * p i) • state.2.2.1 i)

omit [CompleteSpace X] [CompleteSpace Y] in
@[simp, grind =]
theorem imaSkRescaleMap_apply {r : ℕ} (p : Fin r → ℝ) (μ : ℝ)
    (state : X × Y × (Fin r → X) × (Fin r → Y)) :
    imaSkRescaleMap p μ state =
      (Real.sqrt μ • state.1, state.2.1,
        fun i ↦ p i • state.2.2.2 i,
        fun i ↦ ((Real.sqrt μ)⁻¹ * p i) • state.2.2.1 i) := (rfl)

/-- Exact one-step conjugation between `imaSkStep` and `normalizedSagaPrimalDualStep` applied to
`rescaleFunc μ R`, `l2DataFitConj b`, and `A i := rescaleOp μ 1 (p i • K i)`. -/
theorem imaSkRescaleMap_imaSkStep {r : ℕ} {R : X → EReal}
    (hR : TauCeti.IsProper R) (hR_conv : Convex ℝ {q : X × ℝ | R q.1 ≤ q.2})
    (hR_lsc : LowerSemicontinuous R) (K : Fin r → X →L[ℝ] Y) (b : Y)
    {p : Fin r → ℝ} (hp : ∀ i, 0 < p i) {μ : ℝ} (hμ : 0 < μ) {σ : ℝ≥0} (hσ : 0 < σ)
    (state : X × Y × (Fin r → X) × (Fin r → Y)) (idx : Fin r) :
    imaSkRescaleMap p μ (imaSkStep R K b p μ hμ σ state idx) =
      normalizedSagaPrimalDualStep (rescaleFunc μ R) (l2DataFitConj b)
        (fun i ↦ rescaleOp μ 1 (p i • K i)) p σ (imaSkRescaleMap p μ state) idx := by
  have hs : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.2 hμ).ne'
  have hp_idx : p idx ≠ 0 := (hp idx).ne'
  have hsqrt_mul : Real.sqrt (μ * 1) = Real.sqrt μ := by rw [mul_one]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp only [imaSkRescaleMap_apply, imaSkStep_fst, normalizedSagaPrimalDualStep_fst,
      proximalMap_rescaleFunc hμ hR hR_conv hR_lsc hσ]
    congr 1
    rw [smul_sub, inv_smul_smul₀ hs]
    congr 1
    simp only [adjoint_rescaleOp, hsqrt_mul, map_smulₛₗ, starRingEnd_apply, star_trivial,
      FunLike.coe_smul, Pi.smul_apply]
    have hterm1 : (p idx)⁻¹ •
        ((Real.sqrt μ)⁻¹ • (p idx • (((K idx)†) state.2.1)) -
          ((Real.sqrt μ)⁻¹ * p idx) • state.2.2.1 idx) =
        (Real.sqrt μ)⁻¹ • ((((K idx)†) state.2.1) - state.2.2.1 idx) := by
      have h1 : (p idx)⁻¹ • ((Real.sqrt μ)⁻¹ • (p idx • (((K idx)†) state.2.1))) =
          (Real.sqrt μ)⁻¹ • (((K idx)†) state.2.1) := by
        rw [smul_smul, smul_smul]
        congr 1
        field_simp [hp_idx, hs]
      have h2 : (p idx)⁻¹ • (((Real.sqrt μ)⁻¹ * p idx) • state.2.2.1 idx) =
          (Real.sqrt μ)⁻¹ • state.2.2.1 idx := by
        rw [smul_smul]
        congr 1
        field_simp [hp_idx, hs]
      rw [smul_sub, h1, h2, ← smul_sub]
    have hsum : ∑ i : Fin r, ((Real.sqrt μ)⁻¹ * p i) • state.2.2.1 i =
        (Real.sqrt μ)⁻¹ • ∑ i : Fin r, p i • state.2.2.1 i := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul]
    rw [hterm1, hsum, ← smul_add, smul_smul, smul_smul]
    congr 2
    field_simp [hs]
    rw [Real.sq_sqrt hμ.le]
  · simp only [imaSkRescaleMap_apply, imaSkStep_snd_fst, normalizedSagaPrimalDualStep_snd_fst,
      proximalMap_l2DataFitConj b hσ]
    congr 2
    simp only [rescaleOp_apply, hsqrt_mul, FunLike.coe_smul, Pi.smul_apply]
    have hterm1 : (p idx)⁻¹ •
        ((Real.sqrt μ)⁻¹ • (p idx • (K idx (Real.sqrt μ • state.1))) - p idx • state.2.2.2 idx) =
        K idx state.1 - state.2.2.2 idx := by
      have h1 : (p idx)⁻¹ • ((Real.sqrt μ)⁻¹ • (p idx • (K idx (Real.sqrt μ • state.1)))) =
          K idx state.1 := by
        rw [map_smul, smul_smul, smul_smul, smul_smul]
        convert one_smul ℝ (K idx state.1)
        field_simp [hp_idx, hs]
      have h2 : (p idx)⁻¹ • (p idx • state.2.2.2 idx) = state.2.2.2 idx := by
        rw [smul_smul, inv_mul_cancel₀ hp_idx, one_smul]
      rw [smul_sub, h1, h2]
    rw [hterm1]
  · funext i
    simp only [imaSkRescaleMap_apply, imaSkStep_snd_snd_snd,
      normalizedSagaPrimalDualStep_snd_snd_fst, rescaleOp_apply, hsqrt_mul,
      FunLike.coe_smul, Pi.smul_apply, map_smul]
    by_cases h : i = idx
    · subst h
      simp only [Function.update_self, smul_smul]
      congr 1
      field_simp [hs]
    · simp [h]
  · funext i
    simp only [imaSkRescaleMap_apply, imaSkStep_snd_snd_fst,
      normalizedSagaPrimalDualStep_snd_snd_snd, adjoint_rescaleOp, hsqrt_mul,
      map_smulₛₗ, starRingEnd_apply, star_trivial, FunLike.coe_smul, Pi.smul_apply]
    by_cases h : i = idx
    · subst h
      simp only [Function.update_self, smul_smul]
    · simp [h]

/-- Exact trajectory-level conjugation between `imaSkTrajectory` and
`normalizedSagaPrimalDualTrajectory` for every iteration `k : ℕ`. -/
theorem imaSkRescaleMap_imaSkTrajectory {r : ℕ} {R : X → EReal}
    (hR : TauCeti.IsProper R) (hR_conv : Convex ℝ {q : X × ℝ | R q.1 ≤ q.2})
    (hR_lsc : LowerSemicontinuous R) (K : Fin r → X →L[ℝ] Y) (b : Y)
    {p : Fin r → ℝ} (hp : ∀ i, 0 < p i) {μ : ℝ} (hμ : 0 < μ) {σ : ℝ≥0} (hσ : 0 < σ)
    (init : X × Y × (Fin r → X) × (Fin r → Y)) (ω : ℕ → Fin r) (k : ℕ) :
    imaSkRescaleMap p μ (imaSkTrajectory R K b p μ hμ σ init ω k) =
      normalizedSagaPrimalDualTrajectory (rescaleFunc μ R) (l2DataFitConj b)
        (fun i ↦ rescaleOp μ 1 (p i • K i)) p σ (imaSkRescaleMap p μ init) ω k := by
  induction k with
  | zero => simp [imaSkTrajectory_zero, normalizedSagaPrimalDualTrajectory_zero]
  | succ k ih =>
    simp only [imaSkTrajectory_succ, normalizedSagaPrimalDualTrajectory_succ, ← ih]
    exact imaSkRescaleMap_imaSkStep hR hR_conv hR_lsc K b hp hμ hσ _ (ω k)

end ImaSkAlgorithm

/-! ### Correlation operators and linear convergence of ImaSk (Theorem 2.2) -/

section ImaSkConvergence

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- First correlation operator `K̄₁ : X →L[ℝ] PiLp 2 (fun _ : Fin r ↦ Y)` with
`(K̄₁ x)_i = √(p_i) • K_i x`. -/
def imaSkCorrOp1 {r : ℕ} (K : Fin r → X →L[ℝ] Y) (p : Fin r → ℝ) :
    X →L[ℝ] PiLp 2 (fun _ : Fin r ↦ Y) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin r ↦ Y)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi (fun i ↦ Real.sqrt (p i) • K i)

omit [CompleteSpace X] [CompleteSpace Y] in
@[simp, grind =]
theorem imaSkCorrOp1_apply {r : ℕ} (K : Fin r → X →L[ℝ] Y) (p : Fin r → ℝ) (x : X) (i : Fin r) :
    imaSkCorrOp1 K p x i = Real.sqrt (p i) • K i x := (rfl)

/-- Second correlation operator `K̄₂ : X →L[ℝ] PiLp 2 (fun _ : Fin r ↦ Y)` with
`(K̄₂ x)_i = p_i • K_i x`. -/
def imaSkCorrOp2 {r : ℕ} (K : Fin r → X →L[ℝ] Y) (p : Fin r → ℝ) :
    X →L[ℝ] PiLp 2 (fun _ : Fin r ↦ Y) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin r ↦ Y)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi (fun i ↦ p i • K i)

omit [CompleteSpace X] [CompleteSpace Y] in
@[simp, grind =]
theorem imaSkCorrOp2_apply {r : ℕ} (K : Fin r → X →L[ℝ] Y) (p : Fin r → ℝ) (x : X) (i : Fin r) :
    imaSkCorrOp2 K p x i = p i • K i x := (rfl)

/-- Adjoint first correlation operator `K̄₁^adj : Y →L[ℝ] PiLp 2 (fun _ : Fin r ↦ X)` with
`(K̄₁^adj y)_i = √(p_i) • K_i† y`. -/
def imaSkAdjCorrOp1 {r : ℕ} (K : Fin r → X →L[ℝ] Y) (p : Fin r → ℝ) :
    Y →L[ℝ] PiLp 2 (fun _ : Fin r ↦ X) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin r ↦ X)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi (fun i ↦ Real.sqrt (p i) • ((K i)†))

@[simp, grind =]
theorem imaSkAdjCorrOp1_apply {r : ℕ} (K : Fin r → X →L[ℝ] Y) (p : Fin r → ℝ) (y : Y) (i : Fin r) :
    imaSkAdjCorrOp1 K p y i = Real.sqrt (p i) • (((K i)†) y) := (rfl)

/-- Adjoint second correlation operator `K̄₂^adj : Y →L[ℝ] PiLp 2 (fun _ : Fin r ↦ X)` with
`(K̄₂^adj y)_i = p_i • K_i† y`. -/
def imaSkAdjCorrOp2 {r : ℕ} (K : Fin r → X →L[ℝ] Y) (p : Fin r → ℝ) :
    Y →L[ℝ] PiLp 2 (fun _ : Fin r ↦ X) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin r ↦ X)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi (fun i ↦ p i • ((K i)†))

@[simp, grind =]
theorem imaSkAdjCorrOp2_apply {r : ℕ} (K : Fin r → X →L[ℝ] Y) (p : Fin r → ℝ) (y : Y) (i : Fin r) :
    imaSkAdjCorrOp2 K p y i = p i • (((K i)†) y) := (rfl)

/-- When each sketched operator `K i : X →L[ℝ] X` is self-adjoint, `‖K̄₁^adj‖ = ‖K̄₁‖`. -/
theorem norm_imaSkAdjCorrOp1_eq_of_adjoint_eq {r : ℕ} (K : Fin r → X →L[ℝ] X) (p : Fin r → ℝ)
    (hadj : ∀ i, (K i)† = K i) :
    ‖imaSkAdjCorrOp1 K p‖ = ‖imaSkCorrOp1 K p‖ := by
  congr 1; ext x i; simp [imaSkAdjCorrOp1_apply, imaSkCorrOp1_apply, hadj i]

/-- When each sketched operator `K i : X →L[ℝ] X` is self-adjoint, `‖K̄₂^adj‖ = ‖K̄₂‖`. -/
theorem norm_imaSkAdjCorrOp2_eq_of_adjoint_eq {r : ℕ} (K : Fin r → X →L[ℝ] X) (p : Fin r → ℝ)
    (hadj : ∀ i, (K i)† = K i) :
    ‖imaSkAdjCorrOp2 K p‖ = ‖imaSkCorrOp2 K p‖ := by
  congr 1; ext x i; simp [imaSkAdjCorrOp2_apply, imaSkCorrOp2_apply, hadj i]

/-- Exact norm-squared relation
`‖saddleWeightedCorrOp (fun i ↦ rescaleOp μ 1 (p i • K i)) p‖ ^ 2 =
  max (‖imaSkCorrOp1 K p‖ ^ 2) (‖imaSkAdjCorrOp1 K p‖ ^ 2) / μ`. -/
theorem norm_saddleWeightedCorrOp_imaSk_sq {r : ℕ} (K : Fin r → X →L[ℝ] Y)
    {p : Fin r → ℝ} (hp : ∀ i, 0 < p i) {μ : ℝ} (hμ : 0 < μ) :
    ‖saddleWeightedCorrOp (fun i ↦ rescaleOp μ 1 (p i • K i)) p‖ ^ 2 =
      max (‖imaSkCorrOp1 K p‖ ^ 2) (‖imaSkAdjCorrOp1 K p‖ ^ 2) / μ := by
  set Bw := saddleWeightedCorrOp (fun i ↦ rescaleOp μ 1 (p i • K i)) p
  have hsqrt_mul : Real.sqrt (μ * 1) = Real.sqrt μ := by rw [mul_one]
  have hpoint : ∀ z : WithLp 2 (X × Y),
      ‖Bw z‖ ^ 2 = (‖imaSkCorrOp1 K p z.ofLp.1‖ ^ 2 + ‖imaSkAdjCorrOp1 K p z.ofLp.2‖ ^ 2) / μ := by
    intro z
    rw [norm_saddleWeightedCorrOp_apply_sq _ hp, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp only [norm_saddleBlockOp_apply_sq, adjoint_rescaleOp, rescaleOp_apply, hsqrt_mul,
      map_smulₛₗ, starRingEnd_apply, star_trivial, FunLike.coe_smul, Pi.smul_apply,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg μ)),
      Real.norm_of_nonneg (hp _).le, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      imaSkCorrOp1_apply, imaSkAdjCorrOp1_apply]
    simp_rw [add_div, mul_add, Finset.sum_add_distrib, Finset.sum_div]
    rw [add_comm]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      (Finset.sum_congr rfl fun i _ ↦ ?_)
    · have hpi : p i ≠ 0 := (hp i).ne'
      have hsq1 : Real.sqrt (p i) ^ 2 = p i := Real.sq_sqrt (hp i).le
      have hsq2 : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ.le
      calc (p i)⁻¹ * ((Real.sqrt μ)⁻¹ * (p i * ‖K i z.ofLp.1‖)) ^ 2
          = (p i)⁻¹ * (Real.sqrt μ ^ 2)⁻¹ * p i ^ 2 * ‖K i z.ofLp.1‖ ^ 2 := by ring
        _ = (Real.sqrt (p i) ^ 2 * ‖K i z.ofLp.1‖ ^ 2) / μ := by
            rw [hsq1, hsq2]; field_simp [hpi, hμ.ne']
        _ = (Real.sqrt (p i) * ‖K i z.ofLp.1‖) ^ 2 / μ := by ring
    · have hpi : p i ≠ 0 := (hp i).ne'
      have hsq1 : Real.sqrt (p i) ^ 2 = p i := Real.sq_sqrt (hp i).le
      have hsq2 : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ.le
      calc (p i)⁻¹ * ((Real.sqrt μ)⁻¹ * (p i * ‖((K i)†) z.ofLp.2‖)) ^ 2
          = (p i)⁻¹ * (Real.sqrt μ ^ 2)⁻¹ * p i ^ 2 * ‖((K i)†) z.ofLp.2‖ ^ 2 := by ring
        _ = (Real.sqrt (p i) ^ 2 * ‖((K i)†) z.ofLp.2‖ ^ 2) / μ := by
            rw [hsq1, hsq2]; field_simp [hpi, hμ.ne']
        _ = (Real.sqrt (p i) * ‖((K i)†) z.ofLp.2‖) ^ 2 / μ := by ring
  refine le_antisymm ?_ ?_
  · have hbound : ‖Bw‖ ≤
        Real.sqrt (max (‖imaSkCorrOp1 K p‖ ^ 2) (‖imaSkAdjCorrOp1 K p‖ ^ 2) / μ) := by
      refine ContinuousLinearMap.opNorm_le_bound Bw (Real.sqrt_nonneg _) fun z ↦ ?_
      rw [← Real.sqrt_sq (norm_nonneg (Bw z)), hpoint z,
        ← Real.sqrt_sq (norm_nonneg z), ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hμ.le
      have h1 : ‖imaSkCorrOp1 K p z.ofLp.1‖ ^ 2 ≤
          max (‖imaSkCorrOp1 K p‖ ^ 2) (‖imaSkAdjCorrOp1 K p‖ ^ 2) * ‖z.ofLp.1‖ ^ 2 := by
        calc ‖imaSkCorrOp1 K p z.ofLp.1‖ ^ 2
            ≤ (‖imaSkCorrOp1 K p‖ * ‖z.ofLp.1‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) ((imaSkCorrOp1 K p).le_opNorm _) 2
          _ = ‖imaSkCorrOp1 K p‖ ^ 2 * ‖z.ofLp.1‖ ^ 2 := by ring
          _ ≤ max (‖imaSkCorrOp1 K p‖ ^ 2) (‖imaSkAdjCorrOp1 K p‖ ^ 2) * ‖z.ofLp.1‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
      have h2 : ‖imaSkAdjCorrOp1 K p z.ofLp.2‖ ^ 2 ≤
          max (‖imaSkCorrOp1 K p‖ ^ 2) (‖imaSkAdjCorrOp1 K p‖ ^ 2) * ‖z.ofLp.2‖ ^ 2 := by
        calc ‖imaSkAdjCorrOp1 K p z.ofLp.2‖ ^ 2
            ≤ (‖imaSkAdjCorrOp1 K p‖ * ‖z.ofLp.2‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) ((imaSkAdjCorrOp1 K p).le_opNorm _) 2
          _ = ‖imaSkAdjCorrOp1 K p‖ ^ 2 * ‖z.ofLp.2‖ ^ 2 := by ring
          _ ≤ max (‖imaSkCorrOp1 K p‖ ^ 2) (‖imaSkAdjCorrOp1 K p‖ ^ 2) * ‖z.ofLp.2‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
      have hsum_z : ‖z.ofLp.1‖ ^ 2 + ‖z.ofLp.2‖ ^ 2 = ‖z‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
      rw [← hsum_z]
      linarith
    calc ‖Bw‖ ^ 2 ≤
        (Real.sqrt (max (‖imaSkCorrOp1 K p‖ ^ 2) (‖imaSkAdjCorrOp1 K p‖ ^ 2) / μ)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hbound 2
      _ = max (‖imaSkCorrOp1 K p‖ ^ 2) (‖imaSkAdjCorrOp1 K p‖ ^ 2) / μ :=
          Real.sq_sqrt (by positivity)
  · rw [div_le_iff₀ hμ, max_le_iff]
    refine ⟨?_, ?_⟩
    · have h1 : ‖imaSkCorrOp1 K p‖ ≤ Real.sqrt μ * ‖Bw‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
        have hnorm_x : ‖(WithLp.toLp 2 (x, (0 : Y)) : WithLp 2 (X × Y))‖ = ‖x‖ := by
          rw [WithLp.prod_norm_eq_of_L2]
          simp [Real.sqrt_sq (norm_nonneg x)]
        have hx := Bw.le_opNorm (WithLp.toLp 2 (x, (0 : Y)))
        rw [hnorm_x] at hx
        have hp0 := hpoint (WithLp.toLp 2 (x, (0 : Y)))
        simp only [map_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, add_zero] at hp0
        have hsq : ‖imaSkCorrOp1 K p x‖ ^ 2 ≤ (Real.sqrt μ * ‖Bw‖ * ‖x‖) ^ 2 := by
          have hxsq : ‖Bw (WithLp.toLp 2 (x, (0 : Y)))‖ ^ 2 ≤ (‖Bw‖ * ‖x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hx 2
          rw [hp0, div_le_iff₀ hμ] at hxsq
          calc ‖imaSkCorrOp1 K p x‖ ^ 2 ≤ (‖Bw‖ * ‖x‖) ^ 2 * μ := hxsq
            _ = (‖Bw‖ * ‖x‖) ^ 2 * Real.sqrt μ ^ 2 := by rw [Real.sq_sqrt hμ.le]
            _ = (Real.sqrt μ * ‖Bw‖ * ‖x‖) ^ 2 := by ring
        exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
      calc ‖imaSkCorrOp1 K p‖ ^ 2 ≤ (Real.sqrt μ * ‖Bw‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = ‖Bw‖ ^ 2 * μ := by rw [mul_pow, Real.sq_sqrt hμ.le]; ring
    · have h2 : ‖imaSkAdjCorrOp1 K p‖ ≤ Real.sqrt μ * ‖Bw‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
        have hnorm_y : ‖(WithLp.toLp 2 ((0 : X), y) : WithLp 2 (X × Y))‖ = ‖y‖ := by
          rw [WithLp.prod_norm_eq_of_L2]
          simp [Real.sqrt_sq (norm_nonneg y)]
        have hy := Bw.le_opNorm (WithLp.toLp 2 ((0 : X), y))
        rw [hnorm_y] at hy
        have hp0 := hpoint (WithLp.toLp 2 ((0 : X), y))
        simp only [map_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, zero_add] at hp0
        have hsq : ‖imaSkAdjCorrOp1 K p y‖ ^ 2 ≤ (Real.sqrt μ * ‖Bw‖ * ‖y‖) ^ 2 := by
          have hysq : ‖Bw (WithLp.toLp 2 ((0 : X), y))‖ ^ 2 ≤ (‖Bw‖ * ‖y‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hy 2
          rw [hp0, div_le_iff₀ hμ] at hysq
          calc ‖imaSkAdjCorrOp1 K p y‖ ^ 2 ≤ (‖Bw‖ * ‖y‖) ^ 2 * μ := hysq
            _ = (‖Bw‖ * ‖y‖) ^ 2 * Real.sqrt μ ^ 2 := by rw [Real.sq_sqrt hμ.le]
            _ = (Real.sqrt μ * ‖Bw‖ * ‖y‖) ^ 2 := by ring
        exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
      calc ‖imaSkAdjCorrOp1 K p‖ ^ 2 ≤ (Real.sqrt μ * ‖Bw‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h2 2
        _ = ‖Bw‖ ^ 2 * μ := by rw [mul_pow, Real.sq_sqrt hμ.le]; ring

/-- Exact norm-squared relation
`‖saddleCorrOp (fun i ↦ rescaleOp μ 1 (p i • K i))‖ ^ 2 =
  max (‖imaSkCorrOp2 K p‖ ^ 2) (‖imaSkAdjCorrOp2 K p‖ ^ 2) / μ`. -/
theorem norm_saddleCorrOp_imaSk_sq {r : ℕ} (K : Fin r → X →L[ℝ] Y)
    {p : Fin r → ℝ} (hp : ∀ i, 0 ≤ p i) {μ : ℝ} (hμ : 0 < μ) :
    ‖saddleCorrOp (fun i ↦ rescaleOp μ 1 (p i • K i))‖ ^ 2 =
      max (‖imaSkCorrOp2 K p‖ ^ 2) (‖imaSkAdjCorrOp2 K p‖ ^ 2) / μ := by
  set Bc := saddleCorrOp (fun i ↦ rescaleOp μ 1 (p i • K i))
  have hsqrt_mul : Real.sqrt (μ * 1) = Real.sqrt μ := by rw [mul_one]
  have hpoint : ∀ z : WithLp 2 (X × Y),
      ‖Bc z‖ ^ 2 = (‖imaSkCorrOp2 K p z.ofLp.1‖ ^ 2 + ‖imaSkAdjCorrOp2 K p z.ofLp.2‖ ^ 2) / μ := by
    intro z
    rw [norm_saddleCorrOp_apply_sq, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp only [norm_saddleBlockOp_apply_sq, adjoint_rescaleOp, rescaleOp_apply, hsqrt_mul,
      map_smulₛₗ, starRingEnd_apply, star_trivial, FunLike.coe_smul, Pi.smul_apply,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg μ)),
      Real.norm_of_nonneg (hp _), imaSkCorrOp2_apply, imaSkAdjCorrOp2_apply]
    simp_rw [add_div, Finset.sum_add_distrib, Finset.sum_div]
    rw [add_comm]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      (Finset.sum_congr rfl fun i _ ↦ ?_)
    · have hsq : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ.le
      calc ((Real.sqrt μ)⁻¹ * (p i * ‖K i z.ofLp.1‖)) ^ 2
          = (Real.sqrt μ ^ 2)⁻¹ * (p i * ‖K i z.ofLp.1‖) ^ 2 := by ring
        _ = (p i * ‖K i z.ofLp.1‖) ^ 2 / μ := by rw [hsq, inv_mul_eq_div]
    · have hsq : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ.le
      calc ((Real.sqrt μ)⁻¹ * (p i * ‖((K i)†) z.ofLp.2‖)) ^ 2
          = (Real.sqrt μ ^ 2)⁻¹ * (p i * ‖((K i)†) z.ofLp.2‖) ^ 2 := by ring
        _ = (p i * ‖((K i)†) z.ofLp.2‖) ^ 2 / μ := by rw [hsq, inv_mul_eq_div]
  refine le_antisymm ?_ ?_
  · have hbound : ‖Bc‖ ≤
        Real.sqrt (max (‖imaSkCorrOp2 K p‖ ^ 2) (‖imaSkAdjCorrOp2 K p‖ ^ 2) / μ) := by
      refine ContinuousLinearMap.opNorm_le_bound Bc (Real.sqrt_nonneg _) fun z ↦ ?_
      rw [← Real.sqrt_sq (norm_nonneg (Bc z)), hpoint z,
        ← Real.sqrt_sq (norm_nonneg z), ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hμ.le
      have h1 : ‖imaSkCorrOp2 K p z.ofLp.1‖ ^ 2 ≤
          max (‖imaSkCorrOp2 K p‖ ^ 2) (‖imaSkAdjCorrOp2 K p‖ ^ 2) * ‖z.ofLp.1‖ ^ 2 := by
        calc ‖imaSkCorrOp2 K p z.ofLp.1‖ ^ 2
            ≤ (‖imaSkCorrOp2 K p‖ * ‖z.ofLp.1‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) ((imaSkCorrOp2 K p).le_opNorm _) 2
          _ = ‖imaSkCorrOp2 K p‖ ^ 2 * ‖z.ofLp.1‖ ^ 2 := by ring
          _ ≤ max (‖imaSkCorrOp2 K p‖ ^ 2) (‖imaSkAdjCorrOp2 K p‖ ^ 2) * ‖z.ofLp.1‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
      have h2 : ‖imaSkAdjCorrOp2 K p z.ofLp.2‖ ^ 2 ≤
          max (‖imaSkCorrOp2 K p‖ ^ 2) (‖imaSkAdjCorrOp2 K p‖ ^ 2) * ‖z.ofLp.2‖ ^ 2 := by
        calc ‖imaSkAdjCorrOp2 K p z.ofLp.2‖ ^ 2
            ≤ (‖imaSkAdjCorrOp2 K p‖ * ‖z.ofLp.2‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) ((imaSkAdjCorrOp2 K p).le_opNorm _) 2
          _ = ‖imaSkAdjCorrOp2 K p‖ ^ 2 * ‖z.ofLp.2‖ ^ 2 := by ring
          _ ≤ max (‖imaSkCorrOp2 K p‖ ^ 2) (‖imaSkAdjCorrOp2 K p‖ ^ 2) * ‖z.ofLp.2‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
      have hsum_z : ‖z.ofLp.1‖ ^ 2 + ‖z.ofLp.2‖ ^ 2 = ‖z‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
      rw [← hsum_z]
      linarith
    calc ‖Bc‖ ^ 2 ≤
        (Real.sqrt (max (‖imaSkCorrOp2 K p‖ ^ 2) (‖imaSkAdjCorrOp2 K p‖ ^ 2) / μ)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hbound 2
      _ = max (‖imaSkCorrOp2 K p‖ ^ 2) (‖imaSkAdjCorrOp2 K p‖ ^ 2) / μ :=
          Real.sq_sqrt (by positivity)
  · rw [div_le_iff₀ hμ, max_le_iff]
    refine ⟨?_, ?_⟩
    · have h1 : ‖imaSkCorrOp2 K p‖ ≤ Real.sqrt μ * ‖Bc‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
        have hnorm_x : ‖(WithLp.toLp 2 (x, (0 : Y)) : WithLp 2 (X × Y))‖ = ‖x‖ := by
          rw [WithLp.prod_norm_eq_of_L2]
          simp [Real.sqrt_sq (norm_nonneg x)]
        have hx := Bc.le_opNorm (WithLp.toLp 2 (x, (0 : Y)))
        rw [hnorm_x] at hx
        have hp0 := hpoint (WithLp.toLp 2 (x, (0 : Y)))
        simp only [map_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, add_zero] at hp0
        have hsq : ‖imaSkCorrOp2 K p x‖ ^ 2 ≤ (Real.sqrt μ * ‖Bc‖ * ‖x‖) ^ 2 := by
          have hxsq : ‖Bc (WithLp.toLp 2 (x, (0 : Y)))‖ ^ 2 ≤ (‖Bc‖ * ‖x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hx 2
          rw [hp0, div_le_iff₀ hμ] at hxsq
          calc ‖imaSkCorrOp2 K p x‖ ^ 2 ≤ (‖Bc‖ * ‖x‖) ^ 2 * μ := hxsq
            _ = (‖Bc‖ * ‖x‖) ^ 2 * Real.sqrt μ ^ 2 := by rw [Real.sq_sqrt hμ.le]
            _ = (Real.sqrt μ * ‖Bc‖ * ‖x‖) ^ 2 := by ring
        exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
      calc ‖imaSkCorrOp2 K p‖ ^ 2 ≤ (Real.sqrt μ * ‖Bc‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = ‖Bc‖ ^ 2 * μ := by rw [mul_pow, Real.sq_sqrt hμ.le]; ring
    · have h2 : ‖imaSkAdjCorrOp2 K p‖ ≤ Real.sqrt μ * ‖Bc‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
        have hnorm_y : ‖(WithLp.toLp 2 ((0 : X), y) : WithLp 2 (X × Y))‖ = ‖y‖ := by
          rw [WithLp.prod_norm_eq_of_L2]
          simp [Real.sqrt_sq (norm_nonneg y)]
        have hy := Bc.le_opNorm (WithLp.toLp 2 ((0 : X), y))
        rw [hnorm_y] at hy
        have hp0 := hpoint (WithLp.toLp 2 ((0 : X), y))
        simp only [map_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, zero_add] at hp0
        have hsq : ‖imaSkAdjCorrOp2 K p y‖ ^ 2 ≤ (Real.sqrt μ * ‖Bc‖ * ‖y‖) ^ 2 := by
          have hysq : ‖Bc (WithLp.toLp 2 ((0 : X), y))‖ ^ 2 ≤ (‖Bc‖ * ‖y‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hy 2
          rw [hp0, div_le_iff₀ hμ] at hysq
          calc ‖imaSkAdjCorrOp2 K p y‖ ^ 2 ≤ (‖Bc‖ * ‖y‖) ^ 2 * μ := hysq
            _ = (‖Bc‖ * ‖y‖) ^ 2 * Real.sqrt μ ^ 2 := by rw [Real.sq_sqrt hμ.le]
            _ = (Real.sqrt μ * ‖Bc‖ * ‖y‖) ^ 2 := by ring
        exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
      calc ‖imaSkAdjCorrOp2 K p‖ ^ 2 ≤ (Real.sqrt μ * ‖Bc‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h2 2
        _ = ‖Bc‖ ^ 2 * μ := by rw [mul_pow, Real.sq_sqrt hμ.le]; ring

/-- Convergence factor $\theta$ of `ImaSk` (Theorem 2.2). -/
def imaSkConvTheta (normK μLbarP_sq μLbar_sq pMin μ σ a b : ℝ) : ℝ :=
  max ((μ + σ ^ 2 * (normK ^ 2 + (1 + a) * μLbarP_sq)) / (μ * (1 + σ) ^ 2) +
        b / μ * μLbar_sq)
      ((1 + a⁻¹) * σ ^ 2 / (b * (1 + σ) ^ 2) + 1 - pMin)

theorem imaSkConvTheta_def (normK μLbarP_sq μLbar_sq pMin μ σ a b : ℝ) :
    imaSkConvTheta normK μLbarP_sq μLbar_sq pMin μ σ a b =
      max ((μ + σ ^ 2 * (normK ^ 2 + (1 + a) * μLbarP_sq)) / (μ * (1 + σ) ^ 2) +
            b / μ * μLbar_sq)
          ((1 + a⁻¹) * σ ^ 2 / (b * (1 + σ) ^ 2) + 1 - pMin) := (rfl)

/-- Linear convergence theorem for `ImaSk` (repaired Theorem 2.2):
when $\sum_{i=1}^r p_i K_i = K$, $R$ is proper, lower semicontinuous, and $\mu$-strongly convex,
the iterates $x^K$ produced by Algorithm 2.1 satisfy $\mathbb{E}\|x^K - x^*\|^2 \le \theta^K C$
with $\mu \bar{L}_p^2 = \max(\|\bar{K}_1\|^2, \|\bar{K}_1^{\mathrm{adj}}\|^2)$ and
$\mu \bar{L}^2 = \max(\|\bar{K}_2\|^2, \|\bar{K}_2^{\mathrm{adj}}\|^2)$. -/
theorem imaSk_expected_norm_sq_le {r : ℕ} [NeZero r]
    {R : X → EReal} (hR : TauCeti.IsProper R) (hR_lsc : LowerSemicontinuous R)
    {μ : ℝ} (hμ : 0 < μ) (hR_sc : IsStronglyConvex μ R)
    (K : Fin r → X →L[ℝ] Y) (Kfull : X →L[ℝ] Y) (b : Y)
    {p : Fin r → ℝ} (hp : ∀ i, 0 < p i) (hp_sum : ∑ i : Fin r, p i = 1)
    (hK_unbiased : ∑ i : Fin r, p i • K i = Kfull)
    {σ : ℝ≥0} (hσ : 0 < σ) {a b_lyap : ℝ} (ha : 0 < a) (hb : 0 < b_lyap)
    (init : X × Y × (Fin r → X) × (Fin r → Y)) (K_iter : ℕ) :
    let gTilde := rescaleFunc μ R
    let fStarTilde := l2DataFitConj b
    let A : Fin r → X →L[ℝ] Y := fun i ↦ rescaleOp μ 1 (p i • K i)
    let zStar := normalizedSaddlePoint gTilde fStarTilde (∑ i : Fin r, A i)
    let xStar := (Real.sqrt μ)⁻¹ • zStar.ofLp.1
    let θ := imaSkConvTheta ‖Kfull‖
      (max (‖imaSkCorrOp1 K p‖ ^ 2) (‖imaSkAdjCorrOp1 K p‖ ^ 2))
      (max (‖imaSkCorrOp2 K p‖ ^ 2) (‖imaSkAdjCorrOp2 K p‖ ^ 2))
      (minProb p) μ (σ : ℝ) a b_lyap
    ∑ ω : Fin K_iter → Fin r, (∏ k : Fin K_iter, p (ω k)) *
        ‖(imaSkTrajectory R K b p μ hμ σ init (samplePathExtend ω) K_iter).1 - xStar‖ ^ 2 ≤
      θ ^ K_iter * (μ⁻¹ * lyapunovPotential A p b_lyap zStar
        (sagaPrimalDualJointEquiv X Y r (imaSkRescaleMap p μ init))) := by
  dsimp only
  set gTilde := rescaleFunc μ R
  set fStarTilde := l2DataFitConj b
  set A : Fin r → X →L[ℝ] Y := fun i ↦ rescaleOp μ 1 (p i • K i)
  set zStar := normalizedSaddlePoint gTilde fStarTilde (∑ i : Fin r, A i)
  set xStar := (Real.sqrt μ)⁻¹ • zStar.ofLp.1
  have hs : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.2 hμ).ne'
  have hsumA : ∑ i : Fin r, A i = rescaleOp μ 1 Kfull := by
    simp only [A, ← rescaleOp_sum, hK_unbiased]
  have hL_sq : ‖saddleBlockOp (∑ i : Fin r, A i)‖ ^ 2 = ‖Kfull‖ ^ 2 / μ := by
    rw [norm_saddleBlockOp, hsumA, norm_rescaleOp_sq hμ zero_lt_one, mul_one]
  have hLp_sq : ‖saddleWeightedCorrOp A p‖ ^ 2 =
      max (‖imaSkCorrOp1 K p‖ ^ 2) (‖imaSkAdjCorrOp1 K p‖ ^ 2) / μ :=
    norm_saddleWeightedCorrOp_imaSk_sq K hp hμ
  have hLbar_sq : ‖saddleCorrOp A‖ ^ 2 =
      max (‖imaSkCorrOp2 K p‖ ^ 2) (‖imaSkAdjCorrOp2 K p‖ ^ 2) / μ :=
    norm_saddleCorrOp_imaSk_sq K (fun i ↦ (hp i).le) hμ
  have hθ_eq :
      convThetaAB ‖saddleBlockOp (∑ i : Fin r, A i)‖ ‖saddleWeightedCorrOp A p‖
          ‖saddleCorrOp A‖ (minProb p) a b_lyap (stepEta (σ : ℝ)) =
        imaSkConvTheta ‖Kfull‖
          (max (‖imaSkCorrOp1 K p‖ ^ 2) (‖imaSkAdjCorrOp1 K p‖ ^ 2))
          (max (‖imaSkCorrOp2 K p‖ ^ 2) (‖imaSkAdjCorrOp2 K p‖ ^ 2))
          (minProb p) μ (σ : ℝ) a b_lyap := by
    rw [convThetaAB_stepEta (NNReal.coe_pos.2 hσ) ha, imaSkConvTheta_def,
      hL_sq, hLp_sq, hLbar_sq]
    congr 1
    field_simp [hμ.ne']
  have hg_prop : TauCeti.IsProper gTilde := (isProper_rescaleFunc_iff hμ R).2 hR
  have hg_lsc : LowerSemicontinuous gTilde := (lowerSemicontinuous_rescaleFunc_iff hμ R).2 hR_lsc
  have hg_sc : IsStronglyConvex 1 gTilde := (isStronglyConvex_one_rescaleFunc_iff hμ R).2 hR_sc
  have hpd := normalizedSagaPrimalDual_expected_norm_sq_le hg_prop hg_lsc hg_sc
    (isProper_l2DataFitConj b) (lowerSemicontinuous_l2DataFitConj b)
    (isStronglyConvex_one_l2DataFitConj b) A hp hp_sum hσ ha hb
    (imaSkRescaleMap p μ init) K_iter
  rw [hθ_eq] at hpd
  have hdiff : ∀ ω : Fin K_iter → Fin r,
      ‖(imaSkTrajectory R K b p μ hμ σ init (samplePathExtend ω) K_iter).1 - xStar‖ ^ 2 ≤
        μ⁻¹ * ‖WithLp.toLp 2
            ((normalizedSagaPrimalDualTrajectory gTilde fStarTilde A p σ
                (imaSkRescaleMap p μ init) (samplePathExtend ω) K_iter).1,
              (normalizedSagaPrimalDualTrajectory gTilde fStarTilde A p σ
                (imaSkRescaleMap p μ init) (samplePathExtend ω) K_iter).2.1) -
          zStar‖ ^ 2 := by
    intro ω
    have hconj := imaSkRescaleMap_imaSkTrajectory hR (hR_sc.convex_epigraph hμ.le) hR_lsc
      K b hp hμ hσ init (samplePathExtend ω) K_iter
    have hfst : (normalizedSagaPrimalDualTrajectory gTilde fStarTilde A p σ
          (imaSkRescaleMap p μ init) (samplePathExtend ω) K_iter).1 =
        Real.sqrt μ • (imaSkTrajectory R K b p μ hμ σ init (samplePathExtend ω) K_iter).1 := by
      simpa [imaSkRescaleMap_apply] using (congrArg Prod.fst hconj).symm
    have hscale :
        (imaSkTrajectory R K b p μ hμ σ init (samplePathExtend ω) K_iter).1 - xStar =
          (Real.sqrt μ)⁻¹ • ((normalizedSagaPrimalDualTrajectory gTilde fStarTilde A p σ
            (imaSkRescaleMap p μ init) (samplePathExtend ω) K_iter).1 - zStar.ofLp.1) := by
      rw [hfst, smul_sub, inv_smul_smul₀ hs]
    rw [hscale, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg μ)), mul_pow,
      inv_pow, Real.sq_sqrt hμ.le]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hμ.le)
    rw [WithLp.prod_norm_sq_eq_of_L2]
    exact le_add_of_nonneg_right (sq_nonneg _)
  calc ∑ ω : Fin K_iter → Fin r, (∏ k : Fin K_iter, p (ω k)) *
          ‖(imaSkTrajectory R K b p μ hμ σ init (samplePathExtend ω) K_iter).1 - xStar‖ ^ 2
      ≤ ∑ ω : Fin K_iter → Fin r, (∏ k : Fin K_iter, p (ω k)) *
          (μ⁻¹ * ‖WithLp.toLp 2
              ((normalizedSagaPrimalDualTrajectory gTilde fStarTilde A p σ
                  (imaSkRescaleMap p μ init) (samplePathExtend ω) K_iter).1,
                (normalizedSagaPrimalDualTrajectory gTilde fStarTilde A p σ
                  (imaSkRescaleMap p μ init) (samplePathExtend ω) K_iter).2.1) -
            zStar‖ ^ 2) :=
        Finset.sum_le_sum fun ω _ ↦
          mul_le_mul_of_nonneg_left (hdiff ω) (Finset.prod_nonneg fun k _ ↦ (hp (ω k)).le)
    _ = μ⁻¹ * ∑ ω : Fin K_iter → Fin r, (∏ k : Fin K_iter, p (ω k)) *
          ‖WithLp.toLp 2
              ((normalizedSagaPrimalDualTrajectory gTilde fStarTilde A p σ
                  (imaSkRescaleMap p μ init) (samplePathExtend ω) K_iter).1,
                (normalizedSagaPrimalDualTrajectory gTilde fStarTilde A p σ
                  (imaSkRescaleMap p μ init) (samplePathExtend ω) K_iter).2.1) -
            zStar‖ ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ ↦ by ring
    _ ≤ μ⁻¹ * (imaSkConvTheta ‖Kfull‖
          (max (‖imaSkCorrOp1 K p‖ ^ 2) (‖imaSkAdjCorrOp1 K p‖ ^ 2))
          (max (‖imaSkCorrOp2 K p‖ ^ 2) (‖imaSkAdjCorrOp2 K p‖ ^ 2))
          (minProb p) μ (σ : ℝ) a b_lyap ^ K_iter *
        lyapunovPotential A p b_lyap zStar
          (sagaPrimalDualJointEquiv X Y r (imaSkRescaleMap p μ init))) :=
        mul_le_mul_of_nonneg_left hpd (inv_nonneg.2 hμ.le)
    _ = imaSkConvTheta ‖Kfull‖
          (max (‖imaSkCorrOp1 K p‖ ^ 2) (‖imaSkAdjCorrOp1 K p‖ ^ 2))
          (max (‖imaSkCorrOp2 K p‖ ^ 2) (‖imaSkAdjCorrOp2 K p‖ ^ 2))
          (minProb p) μ (σ : ℝ) a b_lyap ^ K_iter *
        (μ⁻¹ * lyapunovPotential A p b_lyap zStar
          (sagaPrimalDualJointEquiv X Y r (imaSkRescaleMap p μ init))) := by ring

/-- Symmetric-sketch specialization of `imaSk_expected_norm_sq_le`: when `X = Y` and every
sketched operator `K i` is self-adjoint (`(K i)† = K i`), the adjoint correlation norms coincide
with `‖imaSkCorrOp1 K p‖` and `‖imaSkCorrOp2 K p‖`. -/
theorem imaSk_expected_norm_sq_le_of_adjoint_eq {r : ℕ} [NeZero r]
    {R : X → EReal} (hR : TauCeti.IsProper R) (hR_lsc : LowerSemicontinuous R)
    {μ : ℝ} (hμ : 0 < μ) (hR_sc : IsStronglyConvex μ R)
    (K : Fin r → X →L[ℝ] X) (Kfull : X →L[ℝ] X) (b : X)
    (hadj : ∀ i, (K i)† = K i)
    {p : Fin r → ℝ} (hp : ∀ i, 0 < p i) (hp_sum : ∑ i : Fin r, p i = 1)
    (hK_unbiased : ∑ i : Fin r, p i • K i = Kfull)
    {σ : ℝ≥0} (hσ : 0 < σ) {a b_lyap : ℝ} (ha : 0 < a) (hb : 0 < b_lyap)
    (init : X × X × (Fin r → X) × (Fin r → X)) (K_iter : ℕ) :
    let gTilde := rescaleFunc μ R
    let fStarTilde := l2DataFitConj b
    let A : Fin r → X →L[ℝ] X := fun i ↦ rescaleOp μ 1 (p i • K i)
    let zStar := normalizedSaddlePoint gTilde fStarTilde (∑ i : Fin r, A i)
    let xStar := (Real.sqrt μ)⁻¹ • zStar.ofLp.1
    let θ := imaSkConvTheta ‖Kfull‖ (‖imaSkCorrOp1 K p‖ ^ 2) (‖imaSkCorrOp2 K p‖ ^ 2)
      (minProb p) μ (σ : ℝ) a b_lyap
    ∑ ω : Fin K_iter → Fin r, (∏ k : Fin K_iter, p (ω k)) *
        ‖(imaSkTrajectory R K b p μ hμ σ init (samplePathExtend ω) K_iter).1 - xStar‖ ^ 2 ≤
      θ ^ K_iter * (μ⁻¹ * lyapunovPotential A p b_lyap zStar
        (sagaPrimalDualJointEquiv X X r (imaSkRescaleMap p μ init))) := by
  have h1 : max (‖imaSkCorrOp1 K p‖ ^ 2) (‖imaSkAdjCorrOp1 K p‖ ^ 2) = ‖imaSkCorrOp1 K p‖ ^ 2 := by
    rw [norm_imaSkAdjCorrOp1_eq_of_adjoint_eq K p hadj, max_self]
  have h2 : max (‖imaSkCorrOp2 K p‖ ^ 2) (‖imaSkAdjCorrOp2 K p‖ ^ 2) = ‖imaSkCorrOp2 K p‖ ^ 2 := by
    rw [norm_imaSkAdjCorrOp2_eq_of_adjoint_eq K p hadj, max_self]
  simpa only [h1, h2] using imaSk_expected_norm_sq_le hR hR_lsc hμ hR_sc K Kfull b hp hp_sum
    hK_unbiased hσ ha hb init K_iter

end ImaSkConvergence

/-! ### Multiresolution counterexample to omitting adjoint correlation norms (Theorem 2.2) -/

section Counterexample

private def imaSkCounterexampleLinear :
    EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun x := (3 * x 0 + x 1 + x 2 + x 3) • EuclideanSpace.single 0 (1 : ℝ)
  map_add' x y := by
    simp only [PiLp.add_apply]
    rw [← add_smul]
    congr 1
    ring
  map_smul' c x := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_smul]
    congr 1
    ring

/-- Forward operator `K(x) = (3 x₀ + x₁ + x₂ + x₃) e₀` on `2 × 2` images (`Fin 4`). -/
def imaSkCounterexampleForwardOp :
    EuclideanSpace ℝ (Fin (2 ^ 1 * 2 ^ 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 ^ 1 * 2 ^ 1)) :=
  imaSkCounterexampleLinear.toContinuousLinearMap

@[simp]
theorem imaSkCounterexampleForwardOp_apply (x : EuclideanSpace ℝ (Fin (2 ^ 1 * 2 ^ 1))) :
    imaSkCounterexampleForwardOp x =
      (3 * x 0 + x 1 + x 2 + x 3) • EuclideanSpace.single 0 (1 : ℝ) := (rfl)

/-- Concrete `2 × 2` multiresolution image-sketching counterexample (`q = 1`, `levels = ![1]`,
`pLow = ![1 / 2]`): for `K_i = K ∘L S_i`, the adjoint correlation norms satisfy
`‖K̄₁‖ ^ 2 ≤ 20 < 321 / 16 ≤ ‖K̄₁^adj‖ ^ 2` and
`‖K̄₂‖ ^ 2 ≤ 10 < 321 / 32 ≤ ‖K̄₂^adj‖ ^ 2`. -/
theorem imaSk_counterexample_corr_norms :
    let levels : Fin 1 → ℕ := ![1]
    let hlev : ∀ s : Fin 1, levels s ≤ 1 := fun s ↦ by fin_cases s; exact le_rfl
    let pLow : Fin 1 → ℝ := ![1 / 2]
    let p := multiresProbFamily pLow
    let K := multiresForwardFamily 1 imaSkCounterexampleForwardOp levels hlev pLow
    ‖imaSkCorrOp1 K p‖ ^ 2 < ‖imaSkAdjCorrOp1 K p‖ ^ 2 ∧
      ‖imaSkCorrOp2 K p‖ ^ 2 < ‖imaSkAdjCorrOp2 K p‖ ^ 2 := by
  intro levels hlev pLow p K
  have hp0 : p 0 = 1 / 2 := by
    simpa [p, pLow] using multiresProbFamily_castSucc pLow 0
  have hp1 : p 1 = 1 / 2 := by
    have h := multiresProbFamily_last pLow
    simp only [pLow, Fin.last, Fin.sum_univ_one, Matrix.cons_val_zero] at h
    exact h.trans (by norm_num)
  have hK0 : ∀ x : EuclideanSpace ℝ (Fin 4),
      K 0 x = (3 / 8 * (x 0 + x 1 + x 2 + x 3)) • EuclideanSpace.single 0 (1 : ℝ) := by
    intro x
    have hK0_eq : K 0 x = imaSkCounterexampleForwardOp (lowResSketchOp 1 1 le_rfl x) := by
      dsimp [K]
      rw [multiresForwardFamily_apply]
      congr 1
      have h0 : (0 : Fin 2) = Fin.castSucc 0 := rfl
      rw [h0, multiresSketchFamily_castSucc]
      rfl
    rw [hK0_eq, imaSkCounterexampleForwardOp_apply]
    congr 1
    have hlow : ∀ idx : Fin 4, lowResSketchOp 1 1 le_rfl x idx =
        (1 / 16 : ℝ) * (x 0 + x 1 + x 2 + x 3) := by
      intro idx
      rw [lowResSketchOp_eq_smul_blockAvgProjOp, smul_apply, PiLp.smul_apply, blockAvgProjOp_apply,
        replicateUpsampleOp_apply, decimateOp_apply]
      simp only [Fin.isValue, smul_eq_mul]
      fin_cases idx <;> (simp [Fin.sum_univ_two, finProdFinEquiv]; ring)
    rw [hlow 0, hlow 1, hlow 2, hlow 3]
    ring
  have hK1 : ∀ x : EuclideanSpace ℝ (Fin 4),
      K 1 x = (45 / 8 * x 0 + 13 / 8 * x 1 + 13 / 8 * x 2 + 13 / 8 * x 3) •
        EuclideanSpace.single 0 (1 : ℝ) := by
    intro x
    have hK1_eq : K 1 x =
        imaSkCounterexampleForwardOp (residualSketchOp 1 levels hlev pLow x) := by
      dsimp [K]
      rw [multiresForwardFamily_apply]
      congr 1
      have h1 : (1 : Fin 2) = Fin.last 1 := rfl
      rw [h1, multiresSketchFamily_last]
    rw [hK1_eq, residualSketchOp_def, smul_apply, sub_apply,
      ContinuousLinearMap.id_apply]
    have hsum_eval :
        (∑ s : Fin 1, pLow s • lowResSketchOp 1 (levels s) (hlev s)) x =
          (1 / 2 : ℝ) • lowResSketchOp 1 (levels 0) (hlev 0) x := by
      simp [pLow]
    rw [hsum_eval]
    have hcoeff : (1 - pLow 0)⁻¹ = (2 : ℝ) := by simp [pLow]; norm_num
    rw [Fin.sum_univ_one, hcoeff, map_smul, map_sub, map_smul]
    have hlow_eval : imaSkCounterexampleForwardOp (lowResSketchOp 1 (levels 0) (hlev 0) x) =
        (3 / 8 * (x 0 + x 1 + x 2 + x 3)) • EuclideanSpace.single 0 (1 : ℝ) := by
      have heq : imaSkCounterexampleForwardOp (lowResSketchOp 1 (levels 0) (hlev 0) x) = K 0 x := by
        dsimp [K]
        rw [multiresForwardFamily_apply]
        congr 1
        have h0 : (0 : Fin 2) = Fin.castSucc 0 := rfl
        rw [h0, multiresSketchFamily_castSucc]
      exact heq.trans (hK0 x)
    rw [hlow_eval, imaSkCounterexampleForwardOp_apply, smul_smul, ← sub_smul, smul_smul]
    congr 1
    ring
  have hprimal2 : ‖imaSkCorrOp2 K p‖ ^ 2 ≤ 10 := by
    have hbound : ‖imaSkCorrOp2 K p‖ ≤ Real.sqrt 10 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
      rw [← Real.sqrt_sq (norm_nonneg _),
        ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt 10 * ‖x‖)]
      refine Real.sqrt_le_sqrt ?_
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, imaSkCorrOp2_apply, imaSkCorrOp2_apply,
        hp0, hp1, hK0 x, hK1 x, norm_smul, norm_smul, norm_smul, norm_smul]
      have he0_norm : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 4))‖ = 1 := by
        simp
      rw [he0_norm, mul_one, mul_one]
      have hx_norm_sq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        change ∑ i : Fin 4, ‖x i‖ ^ 2 = _
        rw [Fin.sum_univ_four]
        simp only [Real.norm_eq_abs, sq_abs]
      have hsqrt_b : (Real.sqrt 10 * ‖x‖) ^ 2 = 10 * ‖x‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]
      rw [hsqrt_b, hx_norm_sq, mul_pow, mul_pow]
      simp only [Real.norm_eq_abs, sq_abs]
      set s := x 1 + x 2 + x 3
      have hs_sq : s ^ 2 ≤ 3 * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by
        have hsos : 0 ≤ (x 1 - x 2) ^ 2 + (x 2 - x 3) ^ 2 + (x 3 - x 1) ^ 2 := by positivity
        dsimp [s]; linarith
      have hsos_diff : 0 ≤ (891 * x 0 - 1013 * s) ^ 2 := sq_nonneg _
      nlinarith
    calc ‖imaSkCorrOp2 K p‖ ^ 2 ≤ (Real.sqrt 10) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hbound 2
      _ = 10 := Real.sq_sqrt (by norm_num)
  have hprimal1 : ‖imaSkCorrOp1 K p‖ ^ 2 ≤ 20 := by
    have hnorm1 : ∀ x : EuclideanSpace ℝ (Fin 4),
        ‖imaSkCorrOp1 K p x‖ ^ 2 = 2 * ‖imaSkCorrOp2 K p x‖ ^ 2 := fun x ↦ by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [imaSkCorrOp1_apply, imaSkCorrOp2_apply, hp0, hp1, norm_smul,
        Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      ring
    have hbound : ‖imaSkCorrOp1 K p‖ ≤ Real.sqrt 2 * ‖imaSkCorrOp2 K p‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
      have hx := (imaSkCorrOp2 K p).le_opNorm x
      have hsq : ‖imaSkCorrOp1 K p x‖ ^ 2 ≤ (Real.sqrt 2 * ‖imaSkCorrOp2 K p‖ * ‖x‖) ^ 2 := by
        rw [hnorm1 x]
        have hxsq : ‖imaSkCorrOp2 K p x‖ ^ 2 ≤ (‖imaSkCorrOp2 K p‖ * ‖x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hx 2
        calc 2 * ‖imaSkCorrOp2 K p x‖ ^ 2 ≤ 2 * (‖imaSkCorrOp2 K p‖ * ‖x‖) ^ 2 := by linarith
          _ = Real.sqrt 2 ^ 2 * ‖imaSkCorrOp2 K p‖ ^ 2 * ‖x‖ ^ 2 := by
              rw [Real.sq_sqrt (by norm_num)]; ring
          _ = (Real.sqrt 2 * ‖imaSkCorrOp2 K p‖ * ‖x‖) ^ 2 := by ring
      exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
    calc ‖imaSkCorrOp1 K p‖ ^ 2 ≤ (Real.sqrt 2 * ‖imaSkCorrOp2 K p‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hbound 2
      _ = 2 * ‖imaSkCorrOp2 K p‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
      _ ≤ 2 * 10 := by linarith
      _ = 20 := by norm_num
  let e0 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have hadj0 : ∀ j : Fin 4, (((K 0)†) e0) j = 3 / 8 := by
    intro j
    have hinner : ⟪((K 0)†) e0, EuclideanSpace.single j (1 : ℝ)⟫ =
        ⟪e0, K 0 (EuclideanSpace.single j (1 : ℝ))⟫ :=
      ContinuousLinearMap.adjoint_inner_left (K 0) (EuclideanSpace.single j (1 : ℝ)) e0
    rw [EuclideanSpace.inner_single_right, one_mul, hK0, inner_smul_right,
      real_inner_self_eq_norm_sq, he0_norm] at hinner
    fin_cases j <;> (simp at hinner ⊢; linarith)
  have hadj1_coord : ∀ j : Fin 4, (((K 1)†) e0) j = if j = 0 then 45 / 8 else 13 / 8 := by
    intro j
    have hinner := ContinuousLinearMap.adjoint_inner_left (K 1) (EuclideanSpace.single j (1 : ℝ)) e0
    rw [EuclideanSpace.inner_single_right, one_mul, hK1, inner_smul_right,
      real_inner_self_eq_norm_sq, he0_norm] at hinner
    fin_cases j <;> (simp at hinner ⊢; linarith)
  have hadj_norm0 : ‖((K 0)†) e0‖ ^ 2 = 9 / 16 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    change ∑ j : Fin 4, (((K 0)†) e0) j ^ 2 = 9 / 16
    rw [Fin.sum_univ_four, hadj0 0, hadj0 1, hadj0 2, hadj0 3]
    norm_num
  have hadj_norm1 : ‖((K 1)†) e0‖ ^ 2 = 633 / 16 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    change ∑ j : Fin 4, (((K 1)†) e0) j ^ 2 = 633 / 16
    rw [Fin.sum_univ_four, hadj1_coord 0, hadj1_coord 1, hadj1_coord 2, hadj1_coord 3]
    norm_num
  have hadj2_lb : 321 / 32 ≤ ‖imaSkAdjCorrOp2 K p‖ ^ 2 := by
    have heval : ‖imaSkAdjCorrOp2 K p e0‖ ^ 2 = 321 / 32 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, imaSkAdjCorrOp2_apply, imaSkAdjCorrOp2_apply,
        hp0, hp1, norm_smul, norm_smul, mul_pow, mul_pow, hadj_norm0, hadj_norm1]
      norm_num
    have hop := (imaSkAdjCorrOp2 K p).le_opNorm e0
    rw [he0_norm, mul_one] at hop
    have hsq : ‖imaSkAdjCorrOp2 K p e0‖ ^ 2 ≤ ‖imaSkAdjCorrOp2 K p‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hop 2
    linarith
  have hadj1_lb : 321 / 16 ≤ ‖imaSkAdjCorrOp1 K p‖ ^ 2 := by
    have heval : ‖imaSkAdjCorrOp1 K p e0‖ ^ 2 = 321 / 16 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, imaSkAdjCorrOp1_apply, imaSkAdjCorrOp1_apply,
        hp0, hp1, norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2), hadj_norm0, hadj_norm1]
      norm_num
    have hop := (imaSkAdjCorrOp1 K p).le_opNorm e0
    rw [he0_norm, mul_one] at hop
    have hsq : ‖imaSkAdjCorrOp1 K p e0‖ ^ 2 ≤ ‖imaSkAdjCorrOp1 K p‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hop 2
    linarith
  exact ⟨by linarith, by linarith⟩

end Counterexample

/-! ### Sequential extrapolated variant ImaSk-Seq (Algorithm 4.1) -/

section ImaSkSeq

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Single-step transition of `ImaSk-Seq` (`Sec4_Simulations_Results.tex`, Algorithm 4.1):
updates dual memory using the extrapolated iterate `x̄^k`, updates
`y^{k+1}`, updates primal memory using `y^{k+1}`, computes `x^{k+1}`, and extrapolates
`x̄^{k+1} = x^{k+1} + θ • (x^{k+1} - x^k)`. -/
def imaSkSeqStep {r : ℕ} (R : X → EReal) (K : Fin r → X →L[ℝ] Y) (b : Y)
    (p : Fin r → ℝ) (μ : ℝ) (hμ : 0 < μ) (σ : ℝ≥0) (θ : ℝ)
    (state : X × X × Y × (Fin r → X) × (Fin r → Y)) (idx : Fin r) :
    X × X × Y × (Fin r → X) × (Fin r → Y) :=
  let ψ' := Function.update state.2.2.2.2 idx (K idx state.2.1)
  let ζ := ψ' idx - state.2.2.2.2 idx + ∑ i : Fin r, p i • state.2.2.2.2 i
  let y' := (1 + (σ : ℝ))⁻¹ • (state.2.2.1 + (σ : ℝ) • ζ - (σ : ℝ) • b)
  let φ' := Function.update state.2.2.2.1 idx (((K idx)†) y')
  let ξ := φ' idx - state.2.2.2.1 idx + ∑ i : Fin r, p i • state.2.2.2.1 i
  let x' := TauCeti.proximalMap R (σ * ⟨μ⁻¹, inv_nonneg.2 hμ.le⟩)
    (state.1 - ((σ : ℝ) * μ⁻¹) • ξ)
  (x', x' + θ • (x' - state.1), y', φ', ψ')

@[simp, grind =]
theorem imaSkSeqStep_fst {r : ℕ} (R : X → EReal) (K : Fin r → X →L[ℝ] Y) (b : Y)
    (p : Fin r → ℝ) (μ : ℝ) (hμ : 0 < μ) (σ : ℝ≥0) (θ : ℝ)
    (state : X × X × Y × (Fin r → X) × (Fin r → Y)) (idx : Fin r) :
    (imaSkSeqStep R K b p μ hμ σ θ state idx).1 =
      let y' := (imaSkSeqStep R K b p μ hμ σ θ state idx).2.2.1
      TauCeti.proximalMap R (σ * ⟨μ⁻¹, inv_nonneg.2 hμ.le⟩)
        (state.1 - ((σ : ℝ) * μ⁻¹) •
          ((((K idx)†) y') - state.2.2.2.1 idx + ∑ i : Fin r, p i • state.2.2.2.1 i)) := by
  simp [imaSkSeqStep]

@[simp, grind =]
theorem imaSkSeqStep_snd_fst {r : ℕ} (R : X → EReal) (K : Fin r → X →L[ℝ] Y) (b : Y)
    (p : Fin r → ℝ) (μ : ℝ) (hμ : 0 < μ) (σ : ℝ≥0) (θ : ℝ)
    (state : X × X × Y × (Fin r → X) × (Fin r → Y)) (idx : Fin r) :
    (imaSkSeqStep R K b p μ hμ σ θ state idx).2.1 =
      let x' := (imaSkSeqStep R K b p μ hμ σ θ state idx).1
      x' + θ • (x' - state.1) := by
  simp [imaSkSeqStep]

@[simp, grind =]
theorem imaSkSeqStep_snd_snd_fst {r : ℕ} (R : X → EReal) (K : Fin r → X →L[ℝ] Y) (b : Y)
    (p : Fin r → ℝ) (μ : ℝ) (hμ : 0 < μ) (σ : ℝ≥0) (θ : ℝ)
    (state : X × X × Y × (Fin r → X) × (Fin r → Y)) (idx : Fin r) :
    (imaSkSeqStep R K b p μ hμ σ θ state idx).2.2.1 =
      (1 + (σ : ℝ))⁻¹ •
        (state.2.2.1 + (σ : ℝ) • (K idx state.2.1 - state.2.2.2.2 idx +
          ∑ i : Fin r, p i • state.2.2.2.2 i) - (σ : ℝ) • b) := by
  simp [imaSkSeqStep]

/-- Sample-path trajectory of `ImaSk-Seq` driven by `ω : ℕ → Fin r`. -/
def imaSkSeqTrajectory {r : ℕ} (R : X → EReal) (K : Fin r → X →L[ℝ] Y) (b : Y)
    (p : Fin r → ℝ) (μ : ℝ) (hμ : 0 < μ) (σ : ℝ≥0) (θ : ℝ)
    (init : X × X × Y × (Fin r → X) × (Fin r → Y)) (ω : ℕ → Fin r) :
    ℕ → X × X × Y × (Fin r → X) × (Fin r → Y)
  | 0 => init
  | k + 1 =>
      imaSkSeqStep R K b p μ hμ σ θ (imaSkSeqTrajectory R K b p μ hμ σ θ init ω k) (ω k)

@[simp, grind =]
theorem imaSkSeqTrajectory_zero {r : ℕ} (R : X → EReal) (K : Fin r → X →L[ℝ] Y) (b : Y)
    (p : Fin r → ℝ) (μ : ℝ) (hμ : 0 < μ) (σ : ℝ≥0) (θ : ℝ)
    (init : X × X × Y × (Fin r → X) × (Fin r → Y)) (ω : ℕ → Fin r) :
    imaSkSeqTrajectory R K b p μ hμ σ θ init ω 0 = init := (rfl)

@[simp, grind =]
theorem imaSkSeqTrajectory_succ {r : ℕ} (R : X → EReal) (K : Fin r → X →L[ℝ] Y) (b : Y)
    (p : Fin r → ℝ) (μ : ℝ) (hμ : 0 < μ) (σ : ℝ≥0) (θ : ℝ)
    (init : X × X × Y × (Fin r → X) × (Fin r → Y)) (ω : ℕ → Fin r) (k : ℕ) :
    imaSkSeqTrajectory R K b p μ hμ σ θ init ω (k + 1) =
      imaSkSeqStep R K b p μ hμ σ θ (imaSkSeqTrajectory R K b p μ hμ σ θ init ω k) (ω k) := (rfl)

end ImaSkSeq

end Papers.arxiv_2412_10249

end

end
