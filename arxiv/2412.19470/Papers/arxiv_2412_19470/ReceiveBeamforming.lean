module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingze Ding, Zijian Zhou, Xiaodan Shao,
   Bingli Jiao, Rui Zhang, "Movable Antenna-Aided Near-Field Integrated Sensing and
   Communication", arXiv:2412.19470 (v1), https://arxiv.org/abs/2412.19470, DOI:
   https://doi.org/10.1109/TWC.2025.3584833. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19470.MetricsAndFormulation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Closed-Form MVDR Receive Beamforming for Sensing and Uplink Reception

Formalizes Section III-A1 of `arXiv:2412.19470v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), decoupling WSR receive beamforming into Rayleigh-quotient SINR
maximizations solved in closed form via MVDR beamforming.

## Main declarations

- `Papers.arxiv_2412_19470.norm_sq_dotProduct_mulVec_le_quadForm`, `mvdrBeamformer`,
  `mvdrBeamformer_norm_sq`, `rayleigh_mvdrBeamformer_eq`, `rayleigh_le_mvdrBeamformer`.
- `Papers.arxiv_2412_19470.sensingRate_le_sensingRate_iff`, `ulRate_le_ulRate_iff`,
  `weightedSumRate_le_of_sinr_max`.
- `Papers.arxiv_2412_19470.paperOptUlBeamformer`, `totalOptUlBeamformer`,
  `paperSensingSteeringVec`, `paperOptSensingBeamformer`, `quadForm_sensingChannel_conj`,
  `uswOptSensingBeamformer`, `weightedSumRate_le_optReceive`.

## Source correspondence

- Section III-A1, `MA_ISAC.tex:162-183`, equations (16)--(19), Proposition 1.

## Formalization Notes

Equation (18) (`\label{receive_beam1}`, `MA_ISAC.tex:176,179`) uses $\mathbf{g}_l =
\mathbf{G}_l(\sum_k \mathbf{w}_k + \sum_{l'} \mathbf{s}_{l'})$, depending on untracked waveform
realizations $\mathbf{s}_{l'}$ and yielding $0/0$ when $\mathbf{g}_l = \mathbf{0}$; equation (19)
(`\label{receive_beam2}`, `MA_ISAC.tex:177`) yields $0/0$ when $\tilde{\mathbf{f}}_j =
\mathbf{0}$. Both literal formulas (`paperOptSensingBeamformer`, `paperOptUlBeamformer`) are proved
optimal when nonzero alongside `uswOptSensingBeamformer` and `totalOptUlBeamformer`.
-/

public section

namespace Papers.arxiv_2412_19470

open Matrix Complex BigOperators
open scoped ComplexOrder ComplexInnerProductSpace

noncomputable section

/-! ### Positive Semidefinite Cauchy--Schwarz and MVDR Rayleigh-Quotient Maximization -/

private lemma star_mul_self_eq_norm_sq (c : ℂ) : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
  rw [RCLike.star_def, Complex.conj_mul']; norm_cast

section SesquilinearMVDR
variable {m : Type*} [Fintype m]

private lemma quadForm_smul_right (Q : Matrix m m ℂ) (c : ℂ) (u : EuclideanSpace ℂ m) :
    quadForm Q (c • u) = ‖c‖ ^ 2 * quadForm Q u := by
  have h : star (c • u).ofLp ⬝ᵥ (Q *ᵥ (c • u).ofLp) =
      ((‖c‖ ^ 2 : ℝ) : ℂ) * (star u.ofLp ⬝ᵥ (Q *ᵥ u.ofLp)) := by
    change star (c • u.ofLp) ⬝ᵥ (Q *ᵥ (c • u.ofLp)) = _
    rw [star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, star_mul_self_eq_norm_sq]
  rw [quadForm_def, quadForm_def, h, RCLike.re_eq_complex_re, Complex.re_ofReal_mul]

private lemma quadForm_add_smul_of_isHermitian {Q : Matrix m m ℂ} (hQ : Q.IsHermitian)
    (x y : EuclideanSpace ℂ m) (c : ℂ) : quadForm Q (x + c • y) =
      quadForm Q x + 2 * (c * (star x.ofLp ⬝ᵥ (Q *ᵥ y.ofLp))).re + ‖c‖ ^ 2 * quadForm Q y := by
  have hsymm : star y.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) = star (star x.ofLp ⬝ᵥ (Q *ᵥ y.ofLp)) := by
    symm
    calc star (star x.ofLp ⬝ᵥ (Q *ᵥ y.ofLp))
        = star (Q *ᵥ y.ofLp) ⬝ᵥ x.ofLp := by rw [Matrix.star_dotProduct, star_star, dotProduct_comm]
      _ = star y.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) := by
          rw [Matrix.star_mulVec, hQ.eq, Matrix.dotProduct_mulVec]
  set z : ℂ := star x.ofLp ⬝ᵥ (Q *ᵥ y.ofLp)
  have hexp : star (x + c • y).ofLp ⬝ᵥ (Q *ᵥ (x + c • y).ofLp) = (star x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp)) +
      c * z + star (c * z) + ((‖c‖ ^ 2 : ℝ) : ℂ) * (star y.ofLp ⬝ᵥ (Q *ᵥ y.ofLp)) := by
    change star (x.ofLp + c • y.ofLp) ⬝ᵥ (Q *ᵥ (x.ofLp + c • y.ofLp)) = _
    rw [star_add, star_smul, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      dotProduct_add, dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hsymm, star_mul, ← mul_assoc,
      star_mul_self_eq_norm_sq]; ring
  rw [quadForm_def, quadForm_def, quadForm_def, hexp]
  simp only [RCLike.re_eq_complex_re, RCLike.star_def, Complex.add_re, Complex.conj_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring

/-- Sesquilinear Cauchy--Schwarz inequality $|x^H Q y|^2 \le (x^H Q x)(y^H Q y)$ for
$Q \succeq \mathbf{0}$. -/
theorem norm_sq_dotProduct_mulVec_le_quadForm {Q : Matrix m m ℂ} (hQ : Q.PosSemidef)
    (x y : EuclideanSpace ℂ m) :
    ‖star x.ofLp ⬝ᵥ (Q *ᵥ y.ofLp)‖ ^ 2 ≤ quadForm Q x * quadForm Q y := by
  set z : ℂ := star x.ofLp ⬝ᵥ (Q *ᵥ y.ofLp)
  have hquad : ∀ r : ℝ, 0 ≤ quadForm Q x - 2 * r * ‖z‖ ^ 2 + r ^ 2 * ‖z‖ ^ 2 * quadForm Q y := by
    intro r; set c : ℂ := -(r : ℂ) * star z
    have h0 := quadForm_nonneg_of_posSemidef hQ (x + c • y)
    have hc : c * z = -((r * ‖z‖ ^ 2 : ℝ) : ℂ) := by
      calc c * z = -(r : ℂ) * (star z * z) := by dsimp [c]; ring
        _ = -((r * ‖z‖ ^ 2 : ℝ) : ℂ) := by rw [star_mul_self_eq_norm_sq]; push_cast; ring
    have hn : ‖c‖ = |r| * ‖z‖ := by
      rw [show c = -(r : ℂ) * star z from rfl, norm_mul, norm_neg, Complex.norm_real,
        Real.norm_eq_abs, norm_star]
    rw [quadForm_add_smul_of_isHermitian hQ.isHermitian, hc, Complex.neg_re, Complex.ofReal_re, hn,
      mul_pow, sq_abs] at h0; linarith
  rcases (quadForm_nonneg_of_posSemidef hQ y).eq_or_lt with hy0 | hy_pos
  · rw [← hy0, mul_zero]; by_cases hz : z = 0
    · simp [hz]
    · exfalso; have hz2 : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
      have h0 := hquad ((quadForm Q x + 1) / (2 * ‖z‖ ^ 2))
      rw [← hy0, mul_zero, add_zero] at h0
      have h1 : 2 * ((quadForm Q x + 1) / (2 * ‖z‖ ^ 2)) * ‖z‖ ^ 2 = quadForm Q x + 1 := by
        field_simp [hz2.ne']
      linarith
  · have h0 := hquad (quadForm Q y)⁻¹
    have h1 : 2 * (quadForm Q y)⁻¹ * ‖z‖ ^ 2 -
        (quadForm Q y)⁻¹ ^ 2 * ‖z‖ ^ 2 * quadForm Q y = ‖z‖ ^ 2 / quadForm Q y := by
      field_simp [hy_pos.ne']; ring
    exact (div_le_iff₀ hy_pos).mp (by linarith)

private lemma inner_eq_star_dotProduct (x y : EuclideanSpace ℂ m) :
    inner ℂ x y = star x.ofLp ⬝ᵥ y.ofLp := by
  rw [PiLp.inner_apply, dotProduct]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
private lemma ne_zero_of_norm_sq_eq_one {u : EuclideanSpace ℂ m} (hu : ‖u‖ ^ 2 = 1) : u ≠ 0 := by
  intro h0; rw [h0, norm_zero, zero_pow two_ne_zero] at hu; norm_num at hu

section PosDefMVDR
variable [DecidableEq m]
private lemma mul_inv_of_posDef {Q : Matrix m m ℂ} (hQ : Q.PosDef) : Q * Q⁻¹ = 1 :=
  Matrix.mul_nonsing_inv Q ((Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit)
private lemma quadForm_toLp_inv_mulVec {Q : Matrix m m ℂ} (hQ : Q.PosDef)
    (v : EuclideanSpace ℂ m) : quadForm Q (WithLp.toLp 2 (Q⁻¹ *ᵥ v.ofLp)) = quadForm Q⁻¹ v := by
  rw [quadForm_def, quadForm_def]; congr 1
  calc star (Q⁻¹ *ᵥ v.ofLp) ⬝ᵥ (Q *ᵥ (Q⁻¹ *ᵥ v.ofLp))
      = star (Q⁻¹ *ᵥ v.ofLp) ⬝ᵥ v.ofLp := by
          rw [Matrix.mulVec_mulVec, mul_inv_of_posDef hQ, Matrix.one_mulVec]
    _ = star v.ofLp ⬝ᵥ (Q⁻¹ *ᵥ v.ofLp) := by
          rw [Matrix.star_mulVec, hQ.inv.isHermitian.eq, Matrix.dotProduct_mulVec]
private lemma toLp_inv_mulVec_ne_zero {Q : Matrix m m ℂ} (hQ : Q.PosDef) {v : EuclideanSpace ℂ m}
    (hv : v ≠ 0) : (WithLp.toLp 2 (Q⁻¹ *ᵥ v.ofLp) : EuclideanSpace ℂ m) ≠ 0 := fun h0 =>
  lt_irrefl 0 ((quadForm_toLp_inv_mulVec hQ v ▸ h0 ▸ quadForm_zero_right Q) ▸
    quadForm_pos_of_posDef hQ.inv hv)

/-- Normalized MVDR beamformer $\|Q^{-1} v\|_2^{-1} Q^{-1} v \in \mathbb{C}^m$. -/
def mvdrBeamformer (Q : Matrix m m ℂ) (v : EuclideanSpace ℂ m) : EuclideanSpace ℂ m :=
  (‖(WithLp.toLp 2 (Q⁻¹ *ᵥ v.ofLp) : EuclideanSpace ℂ m)‖⁻¹ : ℂ) • WithLp.toLp 2 (Q⁻¹ *ᵥ v.ofLp)
theorem mvdrBeamformer_def (Q : Matrix m m ℂ) (v : EuclideanSpace ℂ m) :
    mvdrBeamformer Q v = (‖(WithLp.toLp 2 (Q⁻¹ *ᵥ v.ofLp) : EuclideanSpace ℂ m)‖⁻¹ : ℂ) •
      WithLp.toLp 2 (Q⁻¹ *ᵥ v.ofLp) := by rfl

private lemma mvdrBeamformer_smul_ne_zero (Q : Matrix m m ℂ) {c : ℂ} (hc : c ≠ 0)
    (v : EuclideanSpace ℂ m) : mvdrBeamformer Q (c • v) = (c / (‖c‖ : ℂ)) • mvdrBeamformer Q v := by
  set y : EuclideanSpace ℂ m := WithLp.toLp 2 (Q⁻¹ *ᵥ v.ofLp)
  have hcy : (WithLp.toLp 2 (Q⁻¹ *ᵥ (c • v).ofLp) : EuclideanSpace ℂ m) = c • y := by
    ext i; simp [y, Matrix.mulVec_smul]
  rw [mvdrBeamformer_def, mvdrBeamformer_def, hcy]
  change (‖c • y‖⁻¹ : ℂ) • (c • y) = (c / (‖c‖ : ℂ)) • ((‖y‖⁻¹ : ℂ) • y)
  rw [norm_smul, smul_smul, smul_smul]; congr 1
  have hnc : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc)
  push_cast; field_simp [hnc]

/-- For $Q \succ \mathbf{0}$ and $v \ne 0$, `mvdrBeamformer Q v` has unit squared Euclidean norm. -/
theorem mvdrBeamformer_norm_sq {Q : Matrix m m ℂ} (hQ : Q.PosDef) {v : EuclideanSpace ℂ m}
    (hv : v ≠ 0) : ‖mvdrBeamformer Q v‖ ^ 2 = 1 := by
  set y : EuclideanSpace ℂ m := WithLp.toLp 2 (Q⁻¹ *ᵥ v.ofLp)
  have hy : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr (toLp_inv_mulVec_ne_zero hQ hv)
  have hn : ‖mvdrBeamformer Q v‖ = 1 := by
    rw [mvdrBeamformer_def]; change ‖(‖y‖⁻¹ : ℂ) • y‖ = 1
    rw [norm_smul, norm_inv, Complex.norm_of_nonneg (norm_nonneg y), inv_mul_cancel₀ hy]
  rw [hn, one_pow]

/-- At `mvdrBeamformer Q v`, the Rayleigh quotient $|v^H u|^2 / (u^H Q u)$ equals $v^H Q^{-1} v$. -/
theorem rayleigh_mvdrBeamformer_eq {Q : Matrix m m ℂ} (hQ : Q.PosDef) {v : EuclideanSpace ℂ m}
    (hv : v ≠ 0) :
    ‖inner ℂ v (mvdrBeamformer Q v)‖ ^ 2 / quadForm Q (mvdrBeamformer Q v) = quadForm Q⁻¹ v := by
  set y : EuclideanSpace ℂ m := WithLp.toLp 2 (Q⁻¹ *ᵥ v.ofLp)
  set c : ℂ := (‖y‖⁻¹ : ℂ)
  have hy : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr (toLp_inv_mulVec_ne_zero hQ hv)
  have hc2 : ‖c‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (inv_ne_zero (Complex.ofReal_ne_zero.mpr hy)))
  have hinner_y : inner ℂ v y = (quadForm Q⁻¹ v : ℂ) := by
    rw [inner_eq_star_dotProduct, ← coe_quadForm_of_isHermitian hQ.inv.isHermitian v]
  have hpos : 0 < quadForm Q⁻¹ v := quadForm_pos_of_posDef hQ.inv hv
  rw [mvdrBeamformer_def]; change ‖inner ℂ v (c • y)‖ ^ 2 / quadForm Q (c • y) = quadForm Q⁻¹ v
  rw [inner_smul_right, norm_mul, mul_pow, quadForm_smul_right, mul_div_mul_left _ _ hc2,
    hinner_y, Complex.norm_of_nonneg hpos.le, quadForm_toLp_inv_mulVec hQ v, sq,
    mul_div_cancel_right₀ _ hpos.ne']

private lemma rayleigh_le_quadForm_inv {Q : Matrix m m ℂ} (hQ : Q.PosDef) (v : EuclideanSpace ℂ m)
    {u : EuclideanSpace ℂ m} (hu : u ≠ 0) : ‖inner ℂ v u‖ ^ 2 / quadForm Q u ≤ quadForm Q⁻¹ v := by
  set y : EuclideanSpace ℂ m := WithLp.toLp 2 (Q⁻¹ *ᵥ v.ofLp)
  have hdot : star u.ofLp ⬝ᵥ (Q *ᵥ y.ofLp) = inner ℂ u v := by
    rw [show y.ofLp = Q⁻¹ *ᵥ v.ofLp from rfl, Matrix.mulVec_mulVec, mul_inv_of_posDef hQ,
      Matrix.one_mulVec, inner_eq_star_dotProduct]
  have hcs := norm_sq_dotProduct_mulVec_le_quadForm hQ.posSemidef u y
  rw [hdot, norm_inner_symm u v, quadForm_toLp_inv_mulVec hQ v, mul_comm] at hcs
  exact (div_le_iff₀ (quadForm_pos_of_posDef hQ hu)).mpr hcs

/-- Optimality of `mvdrBeamformer Q v` for maximizing $|v^H u|^2 / (u^H Q u)$ on $u \ne 0$. -/
theorem rayleigh_le_mvdrBeamformer {Q : Matrix m m ℂ} (hQ : Q.PosDef) {v : EuclideanSpace ℂ m}
    (hv : v ≠ 0) {u : EuclideanSpace ℂ m} (hu : u ≠ 0) : ‖inner ℂ v u‖ ^ 2 / quadForm Q u ≤
      ‖inner ℂ v (mvdrBeamformer Q v)‖ ^ 2 / quadForm Q (mvdrBeamformer Q v) := by
  rw [rayleigh_mvdrBeamformer_eq hQ hv]; exact rayleigh_le_quadForm_inv hQ v hu
end PosDefMVDR
end SesquilinearMVDR

/-! ### Decoupling Receive-Beamforming WSR Maximization into SINR Maximization -/

private lemma logb_two_one_add_le_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.logb 2 (1 + x) ≤ Real.logb 2 (1 + y) ↔ x ≤ y := by
  rw [Real.logb_le_logb (by norm_num) (by linarith) (by linarith), add_le_add_iff_left]

section RateMonotonicity
variable {N M J L : ℕ} (f : Fin J → EuclideanSpace ℂ (Fin M))
  (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
  {R : Matrix (Fin N) (Fin N) ℂ} {p : Fin J → ℝ} {sigmaBS_sq : ℝ}

/-- Monotonicity equivalence between sensing rate and sensing SINR under nonnegative resources. -/
theorem sensingRate_le_sensingRate_iff (hR : R.PosSemidef) (hp : ∀ j, 0 ≤ p j)
    (hsigma : 0 ≤ sigmaBS_sq) (l : Fin L) (u₁ u₂ : EuclideanSpace ℂ (Fin M)) :
    sensingRate f G H_SI R p sigmaBS_sq l u₁ ≤ sensingRate f G H_SI R p sigmaBS_sq l u₂ ↔
      sensingSINR f G H_SI R p sigmaBS_sq l u₁ ≤ sensingSINR f G H_SI R p sigmaBS_sq l u₂ := by
  rw [sensingRate_def, sensingRate_def]
  exact logb_two_one_add_le_iff (sensingSINR_nonneg f G H_SI hR hp hsigma l u₁)
    (sensingSINR_nonneg f G H_SI hR hp hsigma l u₂)

/-- Monotonicity equivalence between uplink rate and uplink SINR under nonnegative resources. -/
theorem ulRate_le_ulRate_iff (hR : R.PosSemidef) (hp : ∀ i, 0 ≤ p i)
    (hsigma : 0 ≤ sigmaBS_sq) (j : Fin J) (b₁ b₂ : EuclideanSpace ℂ (Fin M)) :
    ulRate f G H_SI R p sigmaBS_sq j b₁ ≤ ulRate f G H_SI R p sigmaBS_sq j b₂ ↔
      ulSINR f G H_SI R p sigmaBS_sq j b₁ ≤ ulSINR f G H_SI R p sigmaBS_sq j b₂ := by
  rw [ulRate_def, ulRate_def]
  exact logb_two_one_add_le_iff (ulSINR_nonneg f G H_SI hR hp hsigma j b₁)
    (ulSINR_nonneg f G H_SI hR hp hsigma j b₂)
end RateMonotonicity

/-- Maximizing each sensing SINR over $\|\mathbf{u}_l\|_2^2 = 1$ and each uplink SINR over
$\|\mathbf{b}_j\|_2^2 = 1$ maximizes `weightedSumRate` over all unit-norm receive beamformers. -/
theorem weightedSumRate_le_of_sinr_max {N M K J L : ℕ} {wS : Fin L → ℝ} {wU : Fin J → ℝ}
    (hwS : ∀ l, 0 ≤ wS l) (hwU : ∀ j, 0 ≤ wU j) (wD : Fin K → ℝ)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ) {sigmaBS_sq : ℝ}
    (hsigma : 0 ≤ sigmaBS_sq) (sigmaD_sq : Fin K → ℝ) {S : Fin L → Matrix (Fin N) (Fin N) ℂ}
    (hS : ∀ l, (S l).PosSemidef) (w : Fin K → EuclideanSpace ℂ (Fin N)) {p : Fin J → ℝ}
    (hp : ∀ j, 0 ≤ p j) {u uStar : Fin L → EuclideanSpace ℂ (Fin M)}
    {b bStar : Fin J → EuclideanSpace ℂ (Fin M)} (hu : IsUnitNormFamily u)
    (hb : IsUnitNormFamily b)
    (huStar : ∀ l u_l, ‖u_l‖ ^ 2 = 1 → sensingSINR f G H_SI (txCovariance S w) p sigmaBS_sq l u_l ≤
      sensingSINR f G H_SI (txCovariance S w) p sigmaBS_sq l (uStar l))
    (hbStar : ∀ j b_j, ‖b_j‖ ^ 2 = 1 → ulSINR f G H_SI (txCovariance S w) p sigmaBS_sq j b_j ≤
      ulSINR f G H_SI (txCovariance S w) p sigmaBS_sq j (bStar j)) :
    weightedSumRate wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b S w p ≤
      weightedSumRate wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq uStar bStar S w p := by
  have hR : (txCovariance S w).PosSemidef := posSemidef_txCovariance hS w
  rw [weightedSumRate_def, weightedSumRate_def]
  have hS_sum := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => mul_le_mul_of_nonneg_left
    ((sensingRate_le_sensingRate_iff f G H_SI hR hp hsigma l _ _).mpr
      (huStar l (u l) ((isUnitNormFamily_iff u).mp hu l))) (hwS l)
  have hU_sum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => mul_le_mul_of_nonneg_left
    ((ulRate_le_ulRate_iff f G H_SI hR hp hsigma j _ _).mpr
      (hbStar j (b j) ((isUnitNormFamily_iff b).mp hb j))) (hwU j)
  linarith

/-! ### Closed-Form Uplink MVDR Receive Beamformers -/

/-- Nonvanishing $\tilde{\mathbf{f}}_j \ne \mathbf{0} \iff p_j > 0 \wedge \mathbf{f}_j \ne 0$
under $p_j \ge 0$. -/
theorem scaledUlChannel_ne_zero_iff {M J : ℕ} {p : Fin J → ℝ}
    (f : Fin J → EuclideanSpace ℂ (Fin M)) {j : Fin J} (hp : 0 ≤ p j) :
    scaledUlChannel p f j ≠ 0 ↔ 0 < p j ∧ f j ≠ 0 := by
  rw [scaledUlChannel_def, smul_ne_zero_iff, Complex.ofReal_ne_zero, Real.sqrt_ne_zero hp]
  exact ⟨fun ⟨hp0, hf⟩ => ⟨lt_of_le_of_ne hp hp0.symm, hf⟩, fun ⟨hp0, hf⟩ => ⟨hp0.ne', hf⟩⟩

section Uplink
variable {N M J L : ℕ} (f : Fin J → EuclideanSpace ℂ (Fin M))
  (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)

/-- Literal power-scaled uplink MVDR receive beamformer $\mathbf{b}_j^*$ from `scaledUlChannel`. -/
def paperOptUlBeamformer (R : Matrix (Fin N) (Fin N) ℂ) (p : Fin J → ℝ) (sigmaBS_sq : ℝ)
    (j : Fin J) : EuclideanSpace ℂ (Fin M) :=
  mvdrBeamformer (ulInterfCov f G H_SI R p sigmaBS_sq j) (scaledUlChannel p f j)
theorem paperOptUlBeamformer_def (R : Matrix (Fin N) (Fin N) ℂ) (p : Fin J → ℝ) (sigmaBS_sq : ℝ)
    (j : Fin J) : paperOptUlBeamformer f G H_SI R p sigmaBS_sq j =
      mvdrBeamformer (ulInterfCov f G H_SI R p sigmaBS_sq j) (scaledUlChannel p f j) := by rfl

section TotalUplinkDefs
variable [NeZero M] (R : Matrix (Fin N) (Fin N) ℂ)

/-- Totalized uplink MVDR receive beamformer using $\mathbf{f}_j$ when $\mathbf{f}_j \ne \mathbf{0}$
and defaulting to the first canonical basis vector otherwise. -/
def totalOptUlBeamformer (p : Fin J → ℝ) (sigmaBS_sq : ℝ) (j : Fin J) :
    EuclideanSpace ℂ (Fin M) := by
  classical
  exact if f j = 0 then EuclideanSpace.single ⟨0, NeZero.pos M⟩ 1
    else mvdrBeamformer (ulInterfCov f G H_SI R p sigmaBS_sq j) (f j)
theorem totalOptUlBeamformer_of_eq_zero (p : Fin J → ℝ) (sigmaBS_sq : ℝ) {j : Fin J}
    (hfj : f j = 0) :
    totalOptUlBeamformer f G H_SI R p sigmaBS_sq j = EuclideanSpace.single ⟨0, NeZero.pos M⟩ 1 := by
  dsimp [totalOptUlBeamformer]; exact ite_eq_left_iff.mpr fun h => (h hfj).elim
theorem totalOptUlBeamformer_of_ne_zero (p : Fin J → ℝ) (sigmaBS_sq : ℝ) {j : Fin J}
    (hfj : f j ≠ 0) : totalOptUlBeamformer f G H_SI R p sigmaBS_sq j =
      mvdrBeamformer (ulInterfCov f G H_SI R p sigmaBS_sq j) (f j) := by
  dsimp [totalOptUlBeamformer]; exact ite_eq_right_iff.mpr fun h => (hfj h).elim

/-- Agreement of `totalOptUlBeamformer` and `paperOptUlBeamformer` when $p_j > 0$,
$\mathbf{f}_j \ne \mathbf{0}$. -/
theorem totalOptUlBeamformer_eq_paperOptUlBeamformer {p : Fin J → ℝ} (sigmaBS_sq : ℝ) {j : Fin J}
    (hpj : 0 < p j) (hfj : f j ≠ 0) : totalOptUlBeamformer f G H_SI R p sigmaBS_sq j =
      paperOptUlBeamformer f G H_SI R p sigmaBS_sq j := by
  have hr : 0 < Real.sqrt (p j) := Real.sqrt_pos.mpr hpj
  have hc : (Real.sqrt (p j) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [totalOptUlBeamformer_of_ne_zero f G H_SI R p sigmaBS_sq hfj, paperOptUlBeamformer_def,
    scaledUlChannel_def, mvdrBeamformer_smul_ne_zero _ hc, Complex.norm_of_nonneg hr.le,
    div_self hc, one_smul]
end TotalUplinkDefs

section UplinkOptimality
variable {R : Matrix (Fin N) (Fin N) ℂ} {p : Fin J → ℝ} {sigmaBS_sq : ℝ}
private lemma ulSINR_eq_scaled_rayleigh (j : Fin J) (hpj : 0 ≤ p j)
    (b_j : EuclideanSpace ℂ (Fin M)) : ulSINR f G H_SI R p sigmaBS_sq j b_j =
      ‖inner ℂ (scaledUlChannel p f j) b_j‖ ^ 2 /
        quadForm (ulInterfCov f G H_SI R p sigmaBS_sq j) b_j := by
  rw [ulSINR_def, ← quadForm_smul_real_left, ← outerProd_scaledUlChannel_self j hpj f,
    quadForm_outerProd_self]

/-- Unit-norm property $\|\mathbf{b}_j^*\|_2^2 = 1$ of `paperOptUlBeamformer` when
$\tilde{\mathbf{f}}_j \ne \mathbf{0}$. -/
theorem paperOptUlBeamformer_unit_norm (hR : R.PosSemidef) (hp : ∀ i, 0 ≤ p i)
    (hsigma : 0 < sigmaBS_sq) {j : Fin J} (hf : scaledUlChannel p f j ≠ 0) :
    ‖paperOptUlBeamformer f G H_SI R p sigmaBS_sq j‖ ^ 2 = 1 :=
  mvdrBeamformer_norm_sq (posDef_ulInterfCov f G H_SI hR hp hsigma j) hf

/-- Maximum uplink SINR $p_j \mathbf{f}_j^H \mathbf{Q}_{\mathrm{U}_j}^{-1} \mathbf{f}_j$ achieved
by `paperOptUlBeamformer` when $\tilde{\mathbf{f}}_j \ne \mathbf{0}$. -/
theorem ulSINR_paperOptUlBeamformer (hR : R.PosSemidef) (hp : ∀ i, 0 ≤ p i)
    (hsigma : 0 < sigmaBS_sq) {j : Fin J} (hf : scaledUlChannel p f j ≠ 0) :
    ulSINR f G H_SI R p sigmaBS_sq j (paperOptUlBeamformer f G H_SI R p sigmaBS_sq j) =
      p j * quadForm (ulInterfCov f G H_SI R p sigmaBS_sq j)⁻¹ (f j) := by
  rw [ulSINR_eq_scaled_rayleigh f G H_SI j (hp j), paperOptUlBeamformer_def,
    rayleigh_mvdrBeamformer_eq (posDef_ulInterfCov f G H_SI hR hp hsigma j) hf,
    scaledUlChannel_def, quadForm_smul_right, Complex.norm_of_nonneg (Real.sqrt_nonneg (p j)),
    Real.sq_sqrt (hp j)]

/-- Optimality of `paperOptUlBeamformer` over $\|\mathbf{b}_j\|_2^2 = 1$ when
$\tilde{\mathbf{f}}_j \ne \mathbf{0}$. -/
theorem paperOptUlBeamformer_optimal (hR : R.PosSemidef) (hp : ∀ i, 0 ≤ p i)
    (hsigma : 0 < sigmaBS_sq) {j : Fin J} (hf : scaledUlChannel p f j ≠ 0)
    {b_j : EuclideanSpace ℂ (Fin M)} (hb : ‖b_j‖ ^ 2 = 1) : ulSINR f G H_SI R p sigmaBS_sq j b_j ≤
      ulSINR f G H_SI R p sigmaBS_sq j (paperOptUlBeamformer f G H_SI R p sigmaBS_sq j) := by
  rw [ulSINR_eq_scaled_rayleigh f G H_SI j (hp j), ulSINR_eq_scaled_rayleigh f G H_SI j (hp j),
    paperOptUlBeamformer_def]
  exact rayleigh_le_mvdrBeamformer (posDef_ulInterfCov f G H_SI hR hp hsigma j) hf
    (ne_zero_of_norm_sq_eq_one hb)

/-- Unconditional unit-norm feasibility of `totalOptUlBeamformer` for all $p_i \ge 0$. -/
theorem isUnitNormFamily_totalOptUlBeamformer [NeZero M] (hR : R.PosSemidef) (hp : ∀ i, 0 ≤ p i)
    (hsigma : 0 < sigmaBS_sq) :
    IsUnitNormFamily (totalOptUlBeamformer f G H_SI R p sigmaBS_sq) := by
  rw [isUnitNormFamily_iff]; intro j; by_cases hfj : f j = 0
  · rw [totalOptUlBeamformer_of_eq_zero f G H_SI R p sigmaBS_sq hfj,
      (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin M)).1 ⟨0, NeZero.pos M⟩, one_pow]
  · rw [totalOptUlBeamformer_of_ne_zero f G H_SI R p sigmaBS_sq hfj]
    exact mvdrBeamformer_norm_sq (posDef_ulInterfCov f G H_SI hR hp hsigma j) hfj

/-- Exact uplink SINR $p_j \mathbf{f}_j^H \mathbf{Q}_{\mathrm{U}_j}^{-1} \mathbf{f}_j$ attained by
`totalOptUlBeamformer` for every $p_i \ge 0$. -/
theorem ulSINR_totalOptUlBeamformer [NeZero M] (hR : R.PosSemidef) (hp : ∀ i, 0 ≤ p i)
    (hsigma : 0 < sigmaBS_sq) (j : Fin J) :
    ulSINR f G H_SI R p sigmaBS_sq j (totalOptUlBeamformer f G H_SI R p sigmaBS_sq j) =
      p j * quadForm (ulInterfCov f G H_SI R p sigmaBS_sq j)⁻¹ (f j) := by
  by_cases hfj : f j = 0
  · simp [ulSINR_def, hfj]
  · rw [totalOptUlBeamformer_of_ne_zero f G H_SI R p sigmaBS_sq hfj, ulSINR_def,
      quadForm_outerProd_self, mul_div_assoc,
      rayleigh_mvdrBeamformer_eq (posDef_ulInterfCov f G H_SI hR hp hsigma j) hfj]

/-- Global optimality of `totalOptUlBeamformer` for uplink SINR over $\|\mathbf{b}_j\|_2^2 = 1$. -/
theorem totalOptUlBeamformer_optimal [NeZero M] (hR : R.PosSemidef) (hp : ∀ i, 0 ≤ p i)
    (hsigma : 0 < sigmaBS_sq) (j : Fin J) {b_j : EuclideanSpace ℂ (Fin M)} (hb : ‖b_j‖ ^ 2 = 1) :
    ulSINR f G H_SI R p sigmaBS_sq j b_j ≤
      ulSINR f G H_SI R p sigmaBS_sq j (totalOptUlBeamformer f G H_SI R p sigmaBS_sq j) := by
  rw [ulSINR_totalOptUlBeamformer f G H_SI hR hp hsigma j, ulSINR_def, quadForm_outerProd_self,
    mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (rayleigh_le_quadForm_inv
    (posDef_ulInterfCov f G H_SI hR hp hsigma j) (f j) (ne_zero_of_norm_sq_eq_one hb)) (hp j)

/-- Global optimality of `totalOptUlBeamformer` for uplink rate over $\|\mathbf{b}_j\|_2^2 = 1$. -/
theorem totalOptUlBeamformer_rate_optimal [NeZero M] (hR : R.PosSemidef) (hp : ∀ i, 0 ≤ p i)
    (hsigma : 0 < sigmaBS_sq) (j : Fin J) {b_j : EuclideanSpace ℂ (Fin M)} (hb : ‖b_j‖ ^ 2 = 1) :
    ulRate f G H_SI R p sigmaBS_sq j b_j ≤
      ulRate f G H_SI R p sigmaBS_sq j (totalOptUlBeamformer f G H_SI R p sigmaBS_sq j) :=
  (ulRate_le_ulRate_iff f G H_SI hR hp hsigma.le j _ _).mpr
    (totalOptUlBeamformer_optimal f G H_SI hR hp hsigma j hb)
end UplinkOptimality
end Uplink

/-! ### Closed-Form Sensing MVDR Receive Beamformers and Sub-Problem 1 Optimality -/

/-- Waveform-dependent sensing steering vector
$\mathbf{g}_l = \mathbf{G}_l(\sum_k \mathbf{w}_k + \sum_{l'} \mathbf{s}_{l'}) \in \mathbb{C}^M$. -/
def paperSensingSteeringVec {N M K L : ℕ} (G : Fin L → Matrix (Fin M) (Fin N) ℂ)
    (w : Fin K → EuclideanSpace ℂ (Fin N)) (s : Fin L → EuclideanSpace ℂ (Fin N)) (l : Fin L) :
    EuclideanSpace ℂ (Fin M) := WithLp.toLp 2 ((G l).mulVec ((∑ k, w k) + (∑ i, s i)).ofLp)
theorem paperSensingSteeringVec_def {N M K L : ℕ} (G : Fin L → Matrix (Fin M) (Fin N) ℂ)
    (w : Fin K → EuclideanSpace ℂ (Fin N)) (s : Fin L → EuclideanSpace ℂ (Fin N)) (l : Fin L) :
    paperSensingSteeringVec G w s l =
      WithLp.toLp 2 ((G l).mulVec ((∑ k, w k) + (∑ i, s i)).ofLp) := by rfl

/-- Literal waveform-dependent sensing MVDR receive beamformer $\mathbf{u}_l^*$. -/
def paperOptSensingBeamformer {N M K J L : ℕ} (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (R : Matrix (Fin N) (Fin N) ℂ) (p : Fin J → ℝ) (sigmaBS_sq : ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin N)) (s : Fin L → EuclideanSpace ℂ (Fin N)) (l : Fin L) :
    EuclideanSpace ℂ (Fin M) :=
  mvdrBeamformer (sensingInterfCov f G H_SI R p sigmaBS_sq l) (paperSensingSteeringVec G w s l)
theorem paperOptSensingBeamformer_def {N M K J L : ℕ} (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (R : Matrix (Fin N) (Fin N) ℂ) (p : Fin J → ℝ) (sigmaBS_sq : ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin N)) (s : Fin L → EuclideanSpace ℂ (Fin N)) (l : Fin L) :
    paperOptSensingBeamformer f G H_SI R p sigmaBS_sq w s l =
      mvdrBeamformer (sensingInterfCov f G H_SI R p sigmaBS_sq l)
        (paperSensingSteeringVec G w s l) := by rfl

private lemma toLp_outerProd_mulVec {m n : Type*} [Fintype n] (x : EuclideanSpace ℂ m)
    (y u : EuclideanSpace ℂ n) :
    (WithLp.toLp 2 (outerProd x y *ᵥ u.ofLp) : EuclideanSpace ℂ m) = inner ℂ y u • x := by
  ext i; simp [outerProd_def, Matrix.vecMulVec_mulVec, inner_eq_star_dotProduct, mul_comm]

/-- Rank-one factorization $\mathbf{u}_l^H \mathbf{G}_l \mathbf{R} \mathbf{G}_l^H \mathbf{u}_l =
|\rho_{\mathrm{S}_l}|^2 (\mathbf{g}_{\mathrm{t},l}^H \mathbf{R} \mathbf{g}_{\mathrm{t},l})
|\mathbf{g}_{\mathrm{r},l}^H \mathbf{u}_l|^2$ under the USW sensing channel model. -/
theorem quadForm_sensingChannel_conj {N M : ℕ} (lam : ℝ) (rhoSl : ℂ)
    (qSl : EuclideanSpace ℝ (Fin 3)) (t : Fin N → EuclideanSpace ℝ (Fin 3))
    (r : Fin M → EuclideanSpace ℝ (Fin 3)) (R : Matrix (Fin N) (Fin N) ℂ)
    (u_l : EuclideanSpace ℂ (Fin M)) :
    quadForm (sensingChannel lam rhoSl qSl t r * R * (sensingChannel lam rhoSl qSl t r)ᴴ) u_l =
      ‖rhoSl‖ ^ 2 * quadForm R (txNearFieldVec lam qSl t) *
        ‖inner ℂ (rxNearFieldVec lam qSl r) u_l‖ ^ 2 := by
  have hvec : (WithLp.toLp 2 ((sensingChannel lam rhoSl qSl t r)ᴴ *ᵥ u_l.ofLp) :
      EuclideanSpace ℂ (Fin N)) =
      (star rhoSl * inner ℂ (rxNearFieldVec lam qSl r) u_l) • txNearFieldVec lam qSl t := by
    rw [sensingChannel_def, conjTranspose_smul, conjTranspose_outerProd, Matrix.smul_mulVec]
    change star rhoSl • (WithLp.toLp 2 (outerProd (txNearFieldVec lam qSl t)
      (rxNearFieldVec lam qSl r) *ᵥ u_l.ofLp) : EuclideanSpace ℂ (Fin N)) = _
    rw [toLp_outerProd_mulVec, smul_smul]
  rw [quadForm_conj_mul_conjTranspose, hvec, quadForm_smul_right, norm_mul, norm_star, mul_pow]
  ring

section USWSensingDefs
variable {N M J L : ℕ} (lam : ℝ) (qS : Fin L → EuclideanSpace ℝ (Fin 3))
  (r : Fin M → EuclideanSpace ℝ (Fin 3)) (f : Fin J → EuclideanSpace ℂ (Fin M))
  (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)

/-- Realization-free USW sensing MVDR receive beamformer from $\mathbf{g}_{\mathrm{r},l}$. -/
def uswOptSensingBeamformer (R : Matrix (Fin N) (Fin N) ℂ) (p : Fin J → ℝ) (sigmaBS_sq : ℝ)
    (l : Fin L) : EuclideanSpace ℂ (Fin M) :=
  mvdrBeamformer (sensingInterfCov f G H_SI R p sigmaBS_sq l) (rxNearFieldVec lam (qS l) r)
theorem uswOptSensingBeamformer_def (R : Matrix (Fin N) (Fin N) ℂ) (p : Fin J → ℝ)
    (sigmaBS_sq : ℝ) (l : Fin L) : uswOptSensingBeamformer lam qS r f G H_SI R p sigmaBS_sq l =
      mvdrBeamformer (sensingInterfCov f G H_SI R p sigmaBS_sq l)
        (rxNearFieldVec lam (qS l) r) := by rfl

/-- Unconditional unit-norm feasibility of `uswOptSensingBeamformer` for $M \ge 1$. -/
theorem isUnitNormFamily_uswOptSensingBeamformer [NeZero M] {R : Matrix (Fin N) (Fin N) ℂ}
    (hR : R.PosSemidef) {p : Fin J → ℝ} (hp : ∀ j, 0 ≤ p j) {sigmaBS_sq : ℝ}
    (hsigma : 0 < sigmaBS_sq) :
    IsUnitNormFamily (uswOptSensingBeamformer lam qS r f G H_SI R p sigmaBS_sq) :=
  (isUnitNormFamily_iff _).mpr fun l =>
    mvdrBeamformer_norm_sq (posDef_sensingInterfCov f G H_SI hR hp hsigma l)
      (rxNearFieldVec_ne_zero lam (qS l) r)
end USWSensingDefs

private lemma paperSensingSteeringVec_eq_smul_rxNearFieldVec {N M K L : ℕ} (lam : ℝ) (rhoSl : ℂ)
    (qSl : EuclideanSpace ℝ (Fin 3)) (t : Fin N → EuclideanSpace ℝ (Fin 3))
    (r : Fin M → EuclideanSpace ℝ (Fin 3)) {G : Fin L → Matrix (Fin M) (Fin N) ℂ} {l : Fin L}
    (hGl : G l = sensingChannel lam rhoSl qSl t r) (w : Fin K → EuclideanSpace ℂ (Fin N))
    (s : Fin L → EuclideanSpace ℂ (Fin N)) : paperSensingSteeringVec G w s l =
      (rhoSl * inner ℂ (txNearFieldVec lam qSl t) ((∑ k, w k) + (∑ i, s i))) •
        rxNearFieldVec lam qSl r := by
  rw [paperSensingSteeringVec_def, hGl, sensingChannel_def, Matrix.smul_mulVec]
  change rhoSl • (WithLp.toLp 2 (outerProd (rxNearFieldVec lam qSl r) (txNearFieldVec lam qSl t) *ᵥ
    ((∑ k, w k) + (∑ i, s i)).ofLp) : EuclideanSpace ℂ (Fin M)) = _
  rw [toLp_outerProd_mulVec, smul_smul]

section SensingOptimality
variable {N M J L : ℕ} (lam : ℝ) (rhoSl : ℂ) (qS : Fin L → EuclideanSpace ℝ (Fin 3))
  (t : Fin N → EuclideanSpace ℝ (Fin 3)) (r : Fin M → EuclideanSpace ℝ (Fin 3))
  (f : Fin J → EuclideanSpace ℂ (Fin M)) {G : Fin L → Matrix (Fin M) (Fin N) ℂ}
  (H_SI : Matrix (Fin M) (Fin N) ℂ)

/-- When `paperSensingSteeringVec` is nonzero under the USW sensing channel model,
`paperOptSensingBeamformer` achieves the exact same sensing SINR as `uswOptSensingBeamformer`. -/
theorem sensingSINR_paperOptSensingBeamformer_eq_uswOptSensingBeamformer {K : ℕ}
    (R : Matrix (Fin N) (Fin N) ℂ) (p : Fin J → ℝ) (sigmaBS_sq : ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin N)) (s : Fin L → EuclideanSpace ℂ (Fin N)) {l : Fin L}
    (hGl : G l = sensingChannel lam rhoSl (qS l) t r) (hg : paperSensingSteeringVec G w s l ≠ 0) :
    sensingSINR f G H_SI R p sigmaBS_sq l
        (paperOptSensingBeamformer f G H_SI R p sigmaBS_sq w s l) =
      sensingSINR f G H_SI R p sigmaBS_sq l
        (uswOptSensingBeamformer lam qS r f G H_SI R p sigmaBS_sq l) := by
  have hsteer := paperSensingSteeringVec_eq_smul_rxNearFieldVec lam rhoSl (qS l) t r hGl w s
  set c : ℂ := rhoSl * inner ℂ (txNearFieldVec lam (qS l) t) ((∑ k, w k) + (∑ i, s i))
  have hc : c ≠ 0 := fun hc0 => hg (by rw [hsteer, hc0, zero_smul])
  have hunit : ‖c / (‖c‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self (norm_ne_zero_iff.mpr hc)]
  rw [paperOptSensingBeamformer_def, hsteer, mvdrBeamformer_smul_ne_zero _ hc,
    ← uswOptSensingBeamformer_def, sensingSINR_def, sensingSINR_def, quadForm_smul_right,
    quadForm_smul_right, hunit, one_pow, one_mul, one_mul]

section SensingPosDef
variable {R : Matrix (Fin N) (Fin N) ℂ} {p : Fin J → ℝ} {sigmaBS_sq : ℝ}
private lemma sensingSINR_le_uswOpt_of_rx_ne_zero (hR : R.PosSemidef) (hp : ∀ j, 0 ≤ p j)
    (hsigma : 0 < sigmaBS_sq) {l : Fin L} (hGl : G l = sensingChannel lam rhoSl (qS l) t r)
    (hgr : rxNearFieldVec lam (qS l) r ≠ 0) {u_l : EuclideanSpace ℂ (Fin M)} (hu : ‖u_l‖ ^ 2 = 1) :
    sensingSINR f G H_SI R p sigmaBS_sq l u_l ≤ sensingSINR f G H_SI R p sigmaBS_sq l
      (uswOptSensingBeamformer lam qS r f G H_SI R p sigmaBS_sq l) := by
  rw [sensingSINR_def, sensingSINR_def, hGl, quadForm_sensingChannel_conj,
    quadForm_sensingChannel_conj, mul_div_assoc, mul_div_assoc, uswOptSensingBeamformer_def]
  exact mul_le_mul_of_nonneg_left (rayleigh_le_mvdrBeamformer
    (posDef_sensingInterfCov f G H_SI hR hp hsigma l) hgr (ne_zero_of_norm_sq_eq_one hu))
    (mul_nonneg (sq_nonneg _) (quadForm_nonneg_of_posSemidef hR _))

/-- Unit-norm feasibility and global sensing-SINR optimality of `paperOptSensingBeamformer`
whenever $\mathbf{g}_l \ne \mathbf{0}$. -/
theorem paperOptSensingBeamformer_optimal_of_ne_zero {K : ℕ} (hR : R.PosSemidef)
    (hp : ∀ j, 0 ≤ p j) (hsigma : 0 < sigmaBS_sq) (w : Fin K → EuclideanSpace ℂ (Fin N))
    (s : Fin L → EuclideanSpace ℂ (Fin N)) {l : Fin L}
    (hGl : G l = sensingChannel lam rhoSl (qS l) t r) (hg : paperSensingSteeringVec G w s l ≠ 0) :
    ‖paperOptSensingBeamformer f G H_SI R p sigmaBS_sq w s l‖ ^ 2 = 1 ∧
      ∀ u_l : EuclideanSpace ℂ (Fin M), ‖u_l‖ ^ 2 = 1 →
        sensingSINR f G H_SI R p sigmaBS_sq l u_l ≤ sensingSINR f G H_SI R p sigmaBS_sq l
          (paperOptSensingBeamformer f G H_SI R p sigmaBS_sq w s l) := by
  refine ⟨mvdrBeamformer_norm_sq (posDef_sensingInterfCov f G H_SI hR hp hsigma l) hg,
    fun u_l hu => ?_⟩
  have hgr : rxNearFieldVec lam (qS l) r ≠ 0 := fun h0 => hg (by
    rw [paperSensingSteeringVec_eq_smul_rxNearFieldVec lam rhoSl (qS l) t r hGl w s, h0, smul_zero])
  rw [sensingSINR_paperOptSensingBeamformer_eq_uswOptSensingBeamformer lam rhoSl qS t r f H_SI R p
    sigmaBS_sq w s hGl hg]
  exact sensingSINR_le_uswOpt_of_rx_ne_zero lam rhoSl qS t r f H_SI hR hp hsigma hGl hgr hu

/-- Maximum sensing SINR achieved unconditionally by `uswOptSensingBeamformer`. -/
theorem sensingSINR_uswOptSensingBeamformer [NeZero M] (hR : R.PosSemidef) (hp : ∀ j, 0 ≤ p j)
    (hsigma : 0 < sigmaBS_sq) {l : Fin L} (hGl : G l = sensingChannel lam rhoSl (qS l) t r) :
    sensingSINR f G H_SI R p sigmaBS_sq l
        (uswOptSensingBeamformer lam qS r f G H_SI R p sigmaBS_sq l) =
      ‖rhoSl‖ ^ 2 * quadForm R (txNearFieldVec lam (qS l) t) *
        quadForm (sensingInterfCov f G H_SI R p sigmaBS_sq l)⁻¹ (rxNearFieldVec lam (qS l) r) := by
  rw [sensingSINR_def, hGl, quadForm_sensingChannel_conj, mul_div_assoc,
    uswOptSensingBeamformer_def, rayleigh_mvdrBeamformer_eq
      (posDef_sensingInterfCov f G H_SI hR hp hsigma l) (rxNearFieldVec_ne_zero lam _ r)]

/-- Global optimality of `uswOptSensingBeamformer` for sensing SINR over
$\|\mathbf{u}_l\|_2^2 = 1$. -/
theorem uswOptSensingBeamformer_optimal [NeZero M] (hR : R.PosSemidef) (hp : ∀ j, 0 ≤ p j)
    (hsigma : 0 < sigmaBS_sq) {l : Fin L} (hGl : G l = sensingChannel lam rhoSl (qS l) t r)
    {u_l : EuclideanSpace ℂ (Fin M)} (hu : ‖u_l‖ ^ 2 = 1) :
    sensingSINR f G H_SI R p sigmaBS_sq l u_l ≤ sensingSINR f G H_SI R p sigmaBS_sq l
      (uswOptSensingBeamformer lam qS r f G H_SI R p sigmaBS_sq l) :=
  sensingSINR_le_uswOpt_of_rx_ne_zero lam rhoSl qS t r f H_SI hR hp hsigma hGl
    (rxNearFieldVec_ne_zero lam _ r) hu

/-- Global optimality of `uswOptSensingBeamformer` for sensing rate over
$\|\mathbf{u}_l\|_2^2 = 1$. -/
theorem uswOptSensingBeamformer_rate_optimal [NeZero M] (hR : R.PosSemidef) (hp : ∀ j, 0 ≤ p j)
    (hsigma : 0 < sigmaBS_sq) {l : Fin L} (hGl : G l = sensingChannel lam rhoSl (qS l) t r)
    {u_l : EuclideanSpace ℂ (Fin M)} (hu : ‖u_l‖ ^ 2 = 1) :
    sensingRate f G H_SI R p sigmaBS_sq l u_l ≤ sensingRate f G H_SI R p sigmaBS_sq l
      (uswOptSensingBeamformer lam qS r f G H_SI R p sigmaBS_sq l) :=
  (sensingRate_le_sensingRate_iff f G H_SI hR hp hsigma.le l _ _).mpr
    (uswOptSensingBeamformer_optimal lam rhoSl qS t r f H_SI hR hp hsigma hGl hu)
end SensingPosDef
end SensingOptimality

/-- Joint global optimality of `(uswOptSensingBeamformer, totalOptUlBeamformer)` for maximizing
`weightedSumRate` over all unit-norm families `IsUnitNormFamily u` and `IsUnitNormFamily b`. -/
theorem weightedSumRate_le_optReceive {N M K J L : ℕ} [NeZero M] (lam : ℝ) (rhoS : Fin L → ℂ)
    (qS : Fin L → EuclideanSpace ℝ (Fin 3)) (t : Fin N → EuclideanSpace ℝ (Fin 3))
    (r : Fin M → EuclideanSpace ℝ (Fin 3)) {wS : Fin L → ℝ} {wU : Fin J → ℝ} (hwS : ∀ l, 0 ≤ wS l)
    (hwU : ∀ j, 0 ≤ wU j) (wD : Fin K → ℝ) (f : Fin J → EuclideanSpace ℂ (Fin M))
    (h : Fin K → EuclideanSpace ℂ (Fin N)) {G : Fin L → Matrix (Fin M) (Fin N) ℂ}
    (hG : ∀ l, G l = sensingChannel lam (rhoS l) (qS l) t r) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    {sigmaBS_sq : ℝ} (hsigma : 0 < sigmaBS_sq) (sigmaD_sq : Fin K → ℝ)
    {S : Fin L → Matrix (Fin N) (Fin N) ℂ} (hS : ∀ l, (S l).PosSemidef)
    (w : Fin K → EuclideanSpace ℂ (Fin N)) {p : Fin J → ℝ} (hp : ∀ j, 0 ≤ p j)
    {u : Fin L → EuclideanSpace ℂ (Fin M)} (hu : IsUnitNormFamily u)
    {b : Fin J → EuclideanSpace ℂ (Fin M)} (hb : IsUnitNormFamily b) :
    weightedSumRate wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b S w p ≤
      weightedSumRate wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq
        (uswOptSensingBeamformer lam qS r f G H_SI (txCovariance S w) p sigmaBS_sq)
        (totalOptUlBeamformer f G H_SI (txCovariance S w) p sigmaBS_sq) S w p := by
  have hR : (txCovariance S w).PosSemidef := posSemidef_txCovariance hS w
  exact weightedSumRate_le_of_sinr_max hwS hwU wD f h G H_SI hsigma.le sigmaD_sq hS w hp hu hb
    (fun l _ hu_l =>
      uswOptSensingBeamformer_optimal lam (rhoS l) qS t r f H_SI hR hp hsigma (hG l) hu_l)
    (fun j _ hb_j => totalOptUlBeamformer_optimal f G H_SI hR hp hsigma j hb_j)

end

end Papers.arxiv_2412_19470
