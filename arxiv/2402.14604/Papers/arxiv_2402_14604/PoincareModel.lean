module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunku Park, Antoine Vigneron, "Embeddings
   and near-neighbor searching with constant additive error for hyperbolic spaces",
   arXiv:2402.14604, https://arxiv.org/abs/2402.14604. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Poincaré Half-Space Model (`arXiv:2402.14604`, Section 2)

This module formalizes the $D$-dimensional Poincaré half-space $(\mathbb{H}^D, d_H)$ from
Section 2 (`sec:models`) of Park and Vigneron (`arXiv:2402.14604`): points $(x, z)$ with
$x \in \mathbb{R}^{D-1}$ (`EuclideanSpace ℝ (Fin (D - 1))`) and $z > 0$, equipped with the
hyperbolic distance $d_H(p, q) = 2 \mathrm{arsinh}(\|p - q\| / (2 \sqrt{z(p) z(q)}))$.

## Main definitions

* `PoincareHalfSpace`: the $D$-dimensional Poincaré half-space $\mathbb{H}^D$.
* `PoincareHalfSpace.euclidDist`: ambient Euclidean distance in $\mathbb{R}^D$.
* `hypDist`: the hyperbolic distance $d_H$ on `PoincareHalfSpace D`.
* `instMetricSpacePoincareHalfSpace`: `MetricSpace` instance on `PoincareHalfSpace D`.

## Main results

* `cosh_hypDist`: $\cosh d_H(p, q) = (\|x(p) - x(q)\|^2 + z(p)^2 + z(q)^2) / (2 z(p) z(q))$.
* `hypDist_vertical`, `abs_log_height_le_hypDist`: vertical distance formula and height lower bound.
* `hypDist_triangle`: triangle inequality proved via the Minkowski hyperboloid embedding.
* `hypDist_scale_translate`: invariance under scaling and horizontal translation.
-/

public section

namespace Papers.arxiv_2402_14604

/-- The `D`-dimensional Poincaré half-space `ℍ^D = {(x, z) ∈ ℝ^{D-1} × ℝ | z > 0}`. -/
@[ext]
structure PoincareHalfSpace (D : ℕ) where
  /-- Horizontal coordinate `x(p) ∈ ℝ^{D-1}`. -/
  horiz : EuclideanSpace ℝ (Fin (D - 1))
  /-- Vertical coordinate `z(p) ∈ ℝ`. -/
  vert : ℝ
  /-- Positivity `z(p) > 0`. -/
  vert_pos : 0 < vert

namespace PoincareHalfSpace

/-- Constructor from horizontal coordinates `x ∈ ℝ^{D-1}` and positive height `z > 0`. -/
abbrev mk' {D : ℕ} (x : EuclideanSpace ℝ (Fin (D - 1))) (z : ℝ) (hz : 0 < z) :
    PoincareHalfSpace D :=
  ⟨x, z, hz⟩

/-- Ambient Euclidean distance `‖p - q‖` in `ℝ^{D-1} × ℝ`. -/
noncomputable def euclidDist {D : ℕ} (p q : PoincareHalfSpace D) : ℝ :=
  Real.sqrt (‖p.horiz - q.horiz‖ ^ 2 + (p.vert - q.vert) ^ 2)

theorem euclidDist_nonneg {D : ℕ} (p q : PoincareHalfSpace D) : 0 ≤ euclidDist p q :=
  Real.sqrt_nonneg _

theorem euclidDist_sq {D : ℕ} (p q : PoincareHalfSpace D) :
    euclidDist p q ^ 2 = ‖p.horiz - q.horiz‖ ^ 2 + (p.vert - q.vert) ^ 2 :=
  Real.sq_sqrt (by positivity)

@[simp]
theorem euclidDist_self {D : ℕ} (p : PoincareHalfSpace D) : euclidDist p p = 0 := by
  simp [euclidDist]

theorem euclidDist_comm {D : ℕ} (p q : PoincareHalfSpace D) :
    euclidDist p q = euclidDist q p := by
  unfold euclidDist
  rw [norm_sub_rev, show (p.vert - q.vert) ^ 2 = (q.vert - p.vert) ^ 2 by ring]

theorem euclidDist_eq_zero_iff {D : ℕ} {p q : PoincareHalfSpace D} :
    euclidDist p q = 0 ↔ p = q := by
  constructor
  · intro h
    have hsq : ‖p.horiz - q.horiz‖ ^ 2 + (p.vert - q.vert) ^ 2 = 0 := by
      rw [← euclidDist_sq, h, zero_pow two_ne_zero]
    have h1 : 0 ≤ ‖p.horiz - q.horiz‖ ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (p.vert - q.vert) ^ 2 := sq_nonneg _
    have hx : ‖p.horiz - q.horiz‖ = 0 := by nlinarith
    have hz : p.vert - q.vert = 0 := by nlinarith
    exact PoincareHalfSpace.ext (sub_eq_zero.mp (norm_eq_zero.mp hx)) (sub_eq_zero.mp hz)
  · rintro rfl
    exact euclidDist_self p

end PoincareHalfSpace

/-- Hyperbolic distance `d_H(p, q) = 2 * arsinh (‖p - q‖ / (2 * √(z(p) * z(q))))` on `ℍ^D`. -/
noncomputable def hypDist {D : ℕ} (p q : PoincareHalfSpace D) : ℝ :=
  2 * Real.arsinh (PoincareHalfSpace.euclidDist p q / (2 * Real.sqrt (p.vert * q.vert)))

theorem hypDist_nonneg {D : ℕ} (p q : PoincareHalfSpace D) : 0 ≤ hypDist p q := by
  unfold hypDist
  have harg : 0 ≤ PoincareHalfSpace.euclidDist p q / (2 * Real.sqrt (p.vert * q.vert)) :=
    div_nonneg (PoincareHalfSpace.euclidDist_nonneg p q) (by positivity)
  have harsinh : 0 ≤ Real.arsinh
      (PoincareHalfSpace.euclidDist p q / (2 * Real.sqrt (p.vert * q.vert))) := by
    rw [← Real.arsinh_zero]
    exact Real.arsinh_strictMono.monotone harg
  linarith

@[simp]
theorem hypDist_self {D : ℕ} (p : PoincareHalfSpace D) : hypDist p p = 0 := by
  simp [hypDist]

theorem hypDist_comm {D : ℕ} (p q : PoincareHalfSpace D) : hypDist p q = hypDist q p := by
  simp [hypDist, PoincareHalfSpace.euclidDist_comm, mul_comm]

theorem hypDist_eq_zero_iff {D : ℕ} {p q : PoincareHalfSpace D} :
    hypDist p q = 0 ↔ p = q := by
  constructor
  · intro h
    have hars : Real.arsinh
        (PoincareHalfSpace.euclidDist p q / (2 * Real.sqrt (p.vert * q.vert))) = 0 := by
      unfold hypDist at h
      linarith
    have hdiv : PoincareHalfSpace.euclidDist p q / (2 * Real.sqrt (p.vert * q.vert)) = 0 := by
      have h0 := congrArg Real.sinh hars
      simpa using h0
    have hden : 0 < 2 * Real.sqrt (p.vert * q.vert) := by
      have hp := p.vert_pos
      have hq := q.vert_pos
      positivity
    have hd : PoincareHalfSpace.euclidDist p q = 0 :=
      (div_eq_zero_iff.mp hdiv).resolve_right hden.ne'
    exact PoincareHalfSpace.euclidDist_eq_zero_iff.mp hd
  · rintro rfl
    exact hypDist_self p

theorem sinh_half_hypDist {D : ℕ} (p q : PoincareHalfSpace D) :
    Real.sinh (hypDist p q / 2) =
      PoincareHalfSpace.euclidDist p q / (2 * Real.sqrt (p.vert * q.vert)) := by
  unfold hypDist
  ring_nf
  exact Real.sinh_arsinh _

theorem cosh_hypDist {D : ℕ} (p q : PoincareHalfSpace D) :
    Real.cosh (hypDist p q) =
      (‖p.horiz - q.horiz‖ ^ 2 + p.vert ^ 2 + q.vert ^ 2) / (2 * p.vert * q.vert) := by
  have hp : 0 < p.vert := p.vert_pos
  have hq : 0 < q.vert := q.vert_pos
  have hsq : Real.cosh (hypDist p q) = 1 + 2 * Real.sinh (hypDist p q / 2) ^ 2 := by
    have h1 := Real.cosh_two_mul (hypDist p q / 2)
    have h2 := Real.cosh_sq (hypDist p q / 2)
    have h3 : 2 * (hypDist p q / 2) = hypDist p q := by ring
    rw [h3] at h1
    linarith
  rw [hsq, sinh_half_hypDist, div_pow, PoincareHalfSpace.euclidDist_sq]
  have hsq_den : (2 * Real.sqrt (p.vert * q.vert)) ^ 2 = 4 * (p.vert * q.vert) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  rw [hsq_den]
  field_simp [hp.ne', hq.ne']
  ring

private theorem eq_of_cosh_eq_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : Real.cosh x = Real.cosh y) : x = y :=
  Real.cosh_strictMonoOn.injOn hx hy h

/-- Hyperbolic distance along a vertical line: `d_H((x, z₁), (x, z₂)) = |ln (z₂ / z₁)|`. -/
theorem hypDist_vertical_abs {D : ℕ} {p q : PoincareHalfSpace D} (hx : p.horiz = q.horiz) :
    hypDist p q = |Real.log (q.vert / p.vert)| := by
  have hp : 0 < p.vert := p.vert_pos
  have hq : 0 < q.vert := q.vert_pos
  have hcosh : Real.cosh (hypDist p q) = Real.cosh |Real.log (q.vert / p.vert)| := by
    rw [Real.cosh_abs, cosh_hypDist, hx, sub_self, norm_zero, zero_pow two_ne_zero, zero_add]
    rw [Real.cosh_eq, Real.exp_log (div_pos hq hp), Real.exp_neg, Real.exp_log (div_pos hq hp)]
    field_simp [hp.ne', hq.ne']
    ring
  exact eq_of_cosh_eq_of_nonneg (hypDist_nonneg p q) (abs_nonneg _) hcosh

/-- Hyperbolic distance along a vertical segment with `z(p) ≤ z(q)`:
`d_H(p, q) = ln (z(q) / z(p))`. -/
theorem hypDist_vertical {D : ℕ} {p q : PoincareHalfSpace D}
    (hx : p.horiz = q.horiz) (hz : p.vert ≤ q.vert) :
    hypDist p q = Real.log (q.vert / p.vert) := by
  rw [hypDist_vertical_abs hx, abs_of_nonneg]
  exact Real.log_nonneg ((one_le_div p.vert_pos).mpr hz)

/-- Lower bound by vertical height ratio: `|ln (z(q) / z(p))| ≤ d_H(p, q)`. -/
theorem abs_log_height_le_hypDist {D : ℕ} (p q : PoincareHalfSpace D) :
    |Real.log (q.vert / p.vert)| ≤ hypDist p q := by
  have hp : 0 < p.vert := p.vert_pos
  have hq : 0 < q.vert := q.vert_pos
  have hle : Real.cosh |Real.log (q.vert / p.vert)| ≤ Real.cosh (hypDist p q) := by
    rw [Real.cosh_abs, cosh_hypDist, Real.cosh_eq, Real.exp_log (div_pos hq hp), Real.exp_neg,
      Real.exp_log (div_pos hq hp)]
    have h1 : (q.vert / p.vert + (q.vert / p.vert)⁻¹) / 2 =
        (p.vert ^ 2 + q.vert ^ 2) / (2 * p.vert * q.vert) := by
      field_simp [hp.ne', hq.ne']
      ring
    rw [h1]
    have hnum : 0 ≤ ‖p.horiz - q.horiz‖ ^ 2 := sq_nonneg _
    have hden : 0 < 2 * p.vert * q.vert := by positivity
    exact div_le_div_of_nonneg_right (by linarith) hden.le
  by_contra hlt
  push Not at hlt
  have hlt' : Real.cosh (hypDist p q) < Real.cosh |Real.log (q.vert / p.vert)| :=
    Real.cosh_strictMonoOn (hypDist_nonneg p q) (abs_nonneg _) hlt
  linarith

private theorem le_add_of_cosh_sub_sq_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsq : (Real.cosh c - Real.cosh a * Real.cosh b) ^ 2 ≤ Real.sinh a ^ 2 * Real.sinh b ^ 2) :
    c ≤ a + b := by
  have hsa : 0 ≤ Real.sinh a := Real.sinh_nonneg_iff.mpr ha
  have hsb : 0 ≤ Real.sinh b := Real.sinh_nonneg_iff.mpr hb
  have hprod : Real.cosh c - Real.cosh a * Real.cosh b ≤ Real.sinh a * Real.sinh b := by
    have habs : |Real.cosh c - Real.cosh a * Real.cosh b| ≤ Real.sinh a * Real.sinh b := by
      rw [← Real.sqrt_sq (mul_nonneg hsa hsb), ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by simpa [mul_pow] using hsq)
    exact (le_abs_self _).trans habs
  have hcosh_le : Real.cosh c ≤ Real.cosh (a + b) := by
    rw [Real.cosh_add]; linarith
  by_contra hlt
  push Not at hlt
  have hlt' : Real.cosh (a + b) < Real.cosh c :=
    Real.cosh_strictMonoOn (add_nonneg ha hb) hc hlt
  linarith

/-- Triangle inequality for the hyperbolic distance `d_H` on `ℍ^D`, proved via the hyperboloid
isometric embedding into Minkowski space `ℝ^{D,1}`. -/
theorem hypDist_triangle {D : ℕ} (p q r : PoincareHalfSpace D) :
    hypDist p r ≤ hypDist p q + hypDist q r := by
  -- Hyperboloid coordinates `Φ(x, z) = (t, y, s)` in `ℝ × ℝ^{D-1} × ℝ`
  let t (u : PoincareHalfSpace D) : ℝ := (‖u.horiz‖ ^ 2 + u.vert ^ 2 + 1) / (2 * u.vert)
  let s (u : PoincareHalfSpace D) : ℝ := (‖u.horiz‖ ^ 2 + u.vert ^ 2 - 1) / (2 * u.vert)
  let y (u : PoincareHalfSpace D) : EuclideanSpace ℝ (Fin (D - 1)) := u.vert⁻¹ • u.horiz
  have ht_pos : ∀ u, 0 < t u := fun u => by
    have hu := u.vert_pos; positivity
  have hnorm_v : ∀ u, t u ^ 2 - (‖y u‖ ^ 2 + s u ^ 2) = 1 := fun u => by
    have hu := u.vert_pos
    simp only [y, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu, mul_pow, inv_pow, t, s]
    field_simp [hu.ne']
    ring
  have hmink : ∀ u w, t u * t w - (inner ℝ (y u) (y w) + s u * s w) = Real.cosh (hypDist u w) :=
    fun u w => by
      have hu := u.vert_pos
      have hw := w.vert_pos
      rw [cosh_hypDist]
      simp only [y, inner_smul_left, inner_smul_right, RCLike.conj_to_real, t, s]
      have hsub : ‖u.horiz - w.horiz‖ ^ 2 =
          ‖u.horiz‖ ^ 2 - 2 * inner ℝ u.horiz w.horiz + ‖w.horiz‖ ^ 2 := norm_sub_sq_real _ _
      rw [hsub]
      field_simp [hu.ne', hw.ne']
      ring
  set a := hypDist p q
  set b := hypDist q r
  set c := hypDist p r
  have ha : 0 ≤ a := hypDist_nonneg p q
  have hb : 0 ≤ b := hypDist_nonneg q r
  have hc : 0 ≤ c := hypDist_nonneg p r
  have h_pq : t p * t q - (inner ℝ (y p) (y q) + s p * s q) = Real.cosh a := hmink p q
  have h_qr : t q * t r - (inner ℝ (y q) (y r) + s q * s r) = Real.cosh b := hmink q r
  have h_pr : t p * t r - (inner ℝ (y p) (y r) + s p * s r) = Real.cosh c := hmink p r
  have h_qp : inner ℝ (y q) (y p) = inner ℝ (y p) (y q) := real_inner_comm _ _
  have h_rq : inner ℝ (y r) (y q) = inner ℝ (y q) (y r) := real_inner_comm _ _
  -- Positive-definiteness of `‖xy‖² + xs² - xt²` on `Φ(q)^⊥`
  have hpd : ∀ (xt xs : ℝ) (xy : EuclideanSpace ℝ (Fin (D - 1))),
      t q * xt = inner ℝ (y q) xy + s q * xs → 0 ≤ ‖xy‖ ^ 2 + xs ^ 2 - xt ^ 2 := by
    intro xt xs xy horth
    have hqpos : 0 < t q := ht_pos q
    have hcs1 : |inner ℝ (y q) xy| ≤ ‖y q‖ * ‖xy‖ := abs_real_inner_le_norm (y q) xy
    have h1 : inner ℝ (y q) xy ^ 2 ≤ ‖y q‖ ^ 2 * ‖xy‖ ^ 2 := by
      rw [← mul_pow, ← sq_abs (inner ℝ (y q) xy)]
      exact pow_le_pow_left₀ (abs_nonneg _) hcs1 2
    have h2 : 0 ≤ (‖y q‖ * |xs| - |s q| * ‖xy‖) ^ 2 := sq_nonneg _
    have h3 : inner ℝ (y q) xy * (s q * xs) ≤ ‖y q‖ * ‖xy‖ * (|s q| * |xs|) := by
      calc inner ℝ (y q) xy * (s q * xs)
          ≤ |inner ℝ (y q) xy * (s q * xs)| := le_abs_self _
        _ = |inner ℝ (y q) xy| * (|s q| * |xs|) := by rw [abs_mul, abs_mul]
        _ ≤ (‖y q‖ * ‖xy‖) * (|s q| * |xs|) :=
            mul_le_mul_of_nonneg_right hcs1 (by positivity)
    have hsq_s : |s q| ^ 2 = s q ^ 2 := sq_abs _
    have hsq_x : |xs| ^ 2 = xs ^ 2 := sq_abs _
    have hcs2 : (inner ℝ (y q) xy + s q * xs) ^ 2 ≤
        (‖y q‖ ^ 2 + s q ^ 2) * (‖xy‖ ^ 2 + xs ^ 2) := by
      nlinarith
    have hsq1 : (t q * xt) ^ 2 ≤ (‖y q‖ ^ 2 + s q ^ 2) * (‖xy‖ ^ 2 + xs ^ 2) := by
      rw [horth]; exact hcs2
    have hsq2 : ‖y q‖ ^ 2 + s q ^ 2 = t q ^ 2 - 1 := by linarith [hnorm_v q]
    have hsq3 : ‖xy‖ ^ 2 + xs ^ 2 ≤ t q ^ 2 * (‖xy‖ ^ 2 + xs ^ 2 - xt ^ 2) := by nlinarith
    have hnn : 0 ≤ ‖xy‖ ^ 2 + xs ^ 2 := by positivity
    nlinarith [sq_pos_of_pos hqpos]
  let xp_t : ℝ := t p - Real.cosh a * t q
  let xp_s : ℝ := s p - Real.cosh a * s q
  let xp_y : EuclideanSpace ℝ (Fin (D - 1)) := y p - Real.cosh a • y q
  let xr_t : ℝ := t r - Real.cosh b * t q
  let xr_s : ℝ := s r - Real.cosh b * s q
  let xr_y : EuclideanSpace ℝ (Fin (D - 1)) := y r - Real.cosh b • y q
  have hxp_orth : t q * xp_t = inner ℝ (y q) xp_y + s q * xp_s := by
    simp only [xp_t, xp_s, xp_y, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, h_qp]
    have hnq := hnorm_v q
    linear_combination h_pq - Real.cosh a * hnq
  have hxr_orth : t q * xr_t = inner ℝ (y q) xr_y + s q * xr_s := by
    simp only [xr_t, xr_s, xr_y, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have hnq := hnorm_v q
    linear_combination h_qr - Real.cosh b * hnq
  have hxp_norm : ‖xp_y‖ ^ 2 + xp_s ^ 2 - xp_t ^ 2 = Real.sinh a ^ 2 := by
    simp only [xp_y, xp_s, xp_t, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.cosh_pos a), inner_smul_right]
    have hnp := hnorm_v p
    have hnq := hnorm_v q
    have hcs := Real.cosh_sq_sub_sinh_sq a
    linear_combination -hnp + 2 * Real.cosh a * h_pq - Real.cosh a ^ 2 * hnq + hcs
  have hxr_norm : ‖xr_y‖ ^ 2 + xr_s ^ 2 - xr_t ^ 2 = Real.sinh b ^ 2 := by
    simp only [xr_y, xr_s, xr_t, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.cosh_pos b), inner_smul_right, h_rq]
    have hnr := hnorm_v r
    have hnq := hnorm_v q
    have hcs := Real.cosh_sq_sub_sinh_sq b
    linear_combination -hnr + 2 * Real.cosh b * h_qr - Real.cosh b ^ 2 * hnq + hcs
  have hxpr_inner : inner ℝ xp_y xr_y + xp_s * xr_s - xp_t * xr_t =
      Real.cosh a * Real.cosh b - Real.cosh c := by
    simp only [xp_y, xr_y, xp_s, xr_s, xp_t, xr_t, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    have hnq := hnorm_v q
    linear_combination -h_pr + Real.cosh b * h_pq + Real.cosh a * h_qr -
      Real.cosh a * Real.cosh b * hnq
  have hquad : ∀ k : ℝ,
      0 ≤ k ^ 2 * Real.sinh a ^ 2 +
          2 * k * (Real.cosh a * Real.cosh b - Real.cosh c) + Real.sinh b ^ 2 := by
    intro k
    have horth : t q * (k * xp_t + xr_t) =
        inner ℝ (y q) (k • xp_y + xr_y) + s q * (k * xp_s + xr_s) := by
      rw [inner_add_right, inner_smul_right]
      linear_combination k * hxp_orth + hxr_orth
    have hnn := hpd (k * xp_t + xr_t) (k * xp_s + xr_s) (k • xp_y + xr_y) horth
    have hexp : ‖k • xp_y + xr_y‖ ^ 2 + (k * xp_s + xr_s) ^ 2 - (k * xp_t + xr_t) ^ 2 =
        k ^ 2 * (‖xp_y‖ ^ 2 + xp_s ^ 2 - xp_t ^ 2) +
          2 * k * (inner ℝ xp_y xr_y + xp_s * xr_s - xp_t * xr_t) +
          (‖xr_y‖ ^ 2 + xr_s ^ 2 - xr_t ^ 2) := by
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_left,
        RCLike.conj_to_real]
      ring
    rw [hexp, hxp_norm, hxr_norm, hxpr_inner] at hnn
    exact hnn
  have hcs_mink : (Real.cosh c - Real.cosh a * Real.cosh b) ^ 2 ≤
      Real.sinh a ^ 2 * Real.sinh b ^ 2 := by
    by_cases hsa : Real.sinh a = 0
    · have ha0 : a = 0 := Real.sinh_eq_zero.mp hsa
      have hpq : p = q := hypDist_eq_zero_iff.mp ha0
      subst hpq
      simp [a, b, c]
    · set A := Real.sinh a ^ 2
      set B := Real.cosh a * Real.cosh b - Real.cosh c
      set C := Real.sinh b ^ 2
      have hA : 0 < A := sq_pos_of_ne_zero hsa
      have hmin : 0 ≤ (-B / A) ^ 2 * A + 2 * (-B / A) * B + C := hquad (-B / A)
      have hmul : 0 ≤ A * ((-B / A) ^ 2 * A + 2 * (-B / A) * B + C) := mul_nonneg hA.le hmin
      have hsimp : A * ((-B / A) ^ 2 * A + 2 * (-B / A) * B + C) = A * C - B ^ 2 := by
        field_simp [hA.ne']
        ring
      have hBsq : (Real.cosh c - Real.cosh a * Real.cosh b) ^ 2 = B ^ 2 := by
        simp only [B]; ring
      linarith
  exact le_add_of_cosh_sub_sq_le ha hb hc hcs_mink

/-- `MetricSpace` instance on `PoincareHalfSpace D` with `dist = hypDist`. -/
noncomputable instance instMetricSpacePoincareHalfSpace {D : ℕ} :
    MetricSpace (PoincareHalfSpace D) where
  dist := hypDist
  dist_self := hypDist_self
  dist_comm := hypDist_comm
  dist_triangle := hypDist_triangle
  eq_of_dist_eq_zero := fun h => hypDist_eq_zero_iff.mp h

theorem dist_eq_hypDist {D : ℕ} (p q : PoincareHalfSpace D) : dist p q = hypDist p q := rfl

/-- Invariance of `hypDist` under positive scaling and horizontal translation
`(x, z) ↦ (λ x + b, λ z)`. -/
theorem hypDist_scale_translate {D : ℕ} (c : ℝ) (hc : 0 < c)
    (b : EuclideanSpace ℝ (Fin (D - 1))) (p q : PoincareHalfSpace D) :
    hypDist (PoincareHalfSpace.mk' (c • p.horiz + b) (c * p.vert) (mul_pos hc p.vert_pos))
      (PoincareHalfSpace.mk' (c • q.horiz + b) (c * q.vert) (mul_pos hc q.vert_pos)) =
      hypDist p q := by
  have hp := p.vert_pos
  have hq := q.vert_pos
  apply eq_of_cosh_eq_of_nonneg (hypDist_nonneg _ _) (hypDist_nonneg _ _)
  rw [cosh_hypDist, cosh_hypDist]
  have hdiff : c • p.horiz + b - (c • q.horiz + b) = c • (p.horiz - q.horiz) := by
    rw [add_sub_add_right_eq_sub, smul_sub]
  change (‖c • p.horiz + b - (c • q.horiz + b)‖ ^ 2 + (c * p.vert) ^ 2 + (c * q.vert) ^ 2) /
      (2 * (c * p.vert) * (c * q.vert)) =
    (‖p.horiz - q.horiz‖ ^ 2 + p.vert ^ 2 + q.vert ^ 2) / (2 * p.vert * q.vert)
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_pow]
  field_simp [hc.ne', hp.ne', hq.ne']

end Papers.arxiv_2402_14604
