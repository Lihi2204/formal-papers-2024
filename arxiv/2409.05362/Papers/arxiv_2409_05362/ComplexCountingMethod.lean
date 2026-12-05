module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takashi Imoto, Tetsuo Deguchi, "Exact Bethe
   quantum numbers of the massive XXZ chain in the two down-spin sector", arXiv:2409.05362 (v1),
   https://arxiv.org/abs/2409.05362. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_05362.Defs
public import Papers.arxiv_2409_05362.CountingFunction

/-!
# Complex Counting Function and Quadratic Solution Method

Formalization of Section 10.1 (`sec:get_solution`) of Imoto and Deguchi (`arXiv:2409.05362v1`):
- Continuous phase branch `complexPhasePsi`, complex counting function `complexCountingZ1`
  (`eq:complex_counting_func`), ratios `complexRatioA` and `complexRatioBTrue` (correcting
  $(1 + \tan^2 x) w^{2 t^2}$), `complex_tan_shift_eq_ratio`, and `complexRatioBTrue_ne_printed`.
- Quadratic coefficients `complexQuadA`, `complexQuadB`, `complexQuadC`, exact factorization
  `complexQuad_factor`, discriminant identity `complexQuad_disc_eq_sq`, positivity
  `complexQuadC_pos`, linear root `complexTanSqX_eq_linear`, and direct/converse equivalence with
  `SatisfiesMultBAE` (`complexQuad_eq_zero_of_satisfiesMultBAE`,
  `satisfiesMultBAE_of_complexCountingZ1`).
- Polar factorization (`complexCountingZ1_eq_phase`), complex counting-function BAE
  (`complexCountingZ1_eq_bqn_div_of_satisfiesMultBAE`), $x < 0$ symmetry, reduced single-variable
  maps `complexCountingZ1OfW` / `complexCountingZ1OfWNeg`, and the $w = 1$ ($\delta = 0$) singular
  limit (`singularSol_of_complexTanSqX_at_one`).
-/

public section

namespace Papers.arxiv_2409_05362

/-! ## Complex Counting Function Definitions and Ratio Identity -/

/-- Heaviside step function equal to $1$ on $(0, \infty)$ and $0$ on $(-\infty, 0]$. -/
noncomputable def heaviside (u : ℝ) : ℝ := if 0 < u then 1 else 0
/-- Definitional expansion of `heaviside`. -/
lemma heaviside_def (u : ℝ) : heaviside u = if 0 < u then 1 else 0 := by rfl
/-- Evaluation of `heaviside` on positive arguments. -/
@[simp] lemma heaviside_of_pos {u : ℝ} (hu : 0 < u) : heaviside u = 1 := by
  rw [heaviside_def, ite_eq_left_iff.mpr fun h ↦ absurd hu h]
/-- Evaluation of `heaviside` on non-positive arguments. -/
@[simp] lemma heaviside_of_nonpos {u : ℝ} (hu : u ≤ 0) : heaviside u = 0 := by
  rw [heaviside_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hu)]

/-- Real part $a$ of $\tan(x + i(\zeta/2 + \delta)) / t$. -/
noncomputable def complexRatioA (x w t : ℝ) : ℝ :=
  Real.tan x * (1 - w ^ 2 * t ^ 2) / (t * (1 + Real.tan x ^ 2 * w ^ 2 * t ^ 2))
/-- Definitional expansion of `complexRatioA`. -/
lemma complexRatioA_def (x w t : ℝ) : complexRatioA x w t =
    Real.tan x * (1 - w ^ 2 * t ^ 2) / (t * (1 + Real.tan x ^ 2 * w ^ 2 * t ^ 2)) := by rfl

/-- Corrected imaginary part $b$ of $\tan(x + i(\zeta/2 + \delta)) / t$. -/
noncomputable def complexRatioBTrue (x w t : ℝ) : ℝ :=
  (1 + Real.tan x ^ 2) * w / (1 + Real.tan x ^ 2 * w ^ 2 * t ^ 2)
/-- Definitional expansion of `complexRatioBTrue`. -/
lemma complexRatioBTrue_def (x w t : ℝ) : complexRatioBTrue x w t =
    (1 + Real.tan x ^ 2) * w / (1 + Real.tan x ^ 2 * w ^ 2 * t ^ 2) := by rfl

/-- Quadratic coefficient $A(w)$ determining $\tan^2 x$ for complex solutions. -/
noncomputable def complexQuadA (N : ℕ) (w t : ℝ) : ℝ :=
  w ^ 2 * (1 + w * t ^ 2) ^ 2 *
      (((-(1 - w) * (1 - w * t ^ 2) / (1 + w ^ 2 * t ^ 2)) ^ 2) ^ (1 / (N : ℝ))) -
    w ^ 2 * (1 - w * t ^ 2) ^ 2 *
      ((((1 + w) * (1 + w * t ^ 2) / (1 + w ^ 2 * t ^ 2)) ^ 2) ^ (1 / (N : ℝ)))
/-- Definitional expansion of `complexQuadA`. -/
lemma complexQuadA_def (N : ℕ) (w t : ℝ) : complexQuadA N w t =
    w ^ 2 * (1 + w * t ^ 2) ^ 2 *
        (((-(1 - w) * (1 - w * t ^ 2) / (1 + w ^ 2 * t ^ 2)) ^ 2) ^ (1 / (N : ℝ))) -
      w ^ 2 * (1 - w * t ^ 2) ^ 2 *
        ((((1 + w) * (1 + w * t ^ 2) / (1 + w ^ 2 * t ^ 2)) ^ 2) ^ (1 / (N : ℝ))) := by rfl

/-- Quadratic coefficient $B(w)$ determining $\tan^2 x$ for complex solutions. -/
noncomputable def complexQuadB (N : ℕ) (w t : ℝ) : ℝ :=
  ((1 - w ^ 2 * t ^ 2) ^ 2 / t ^ 2 + 2 * w * (1 + w) * (1 + w * t ^ 2)) *
      (((-(1 - w) * (1 - w * t ^ 2) / (1 + w ^ 2 * t ^ 2)) ^ 2) ^ (1 / (N : ℝ))) -
    ((1 - w ^ 2 * t ^ 2) ^ 2 / t ^ 2 - 2 * w * (1 - w) * (1 - w * t ^ 2)) *
      ((((1 + w) * (1 + w * t ^ 2) / (1 + w ^ 2 * t ^ 2)) ^ 2) ^ (1 / (N : ℝ)))
/-- Definitional expansion of `complexQuadB`. -/
lemma complexQuadB_def (N : ℕ) (w t : ℝ) : complexQuadB N w t =
    ((1 - w ^ 2 * t ^ 2) ^ 2 / t ^ 2 + 2 * w * (1 + w) * (1 + w * t ^ 2)) *
        (((-(1 - w) * (1 - w * t ^ 2) / (1 + w ^ 2 * t ^ 2)) ^ 2) ^ (1 / (N : ℝ))) -
      ((1 - w ^ 2 * t ^ 2) ^ 2 / t ^ 2 - 2 * w * (1 - w) * (1 - w * t ^ 2)) *
        ((((1 + w) * (1 + w * t ^ 2) / (1 + w ^ 2 * t ^ 2)) ^ 2) ^ (1 / (N : ℝ))) := by rfl

/-- Quadratic coefficient $C(w)$ determining $\tan^2 x$ for complex solutions. -/
noncomputable def complexQuadC (N : ℕ) (w t : ℝ) : ℝ :=
  (1 + w) ^ 2 * (((-(1 - w) * (1 - w * t ^ 2) / (1 + w ^ 2 * t ^ 2)) ^ 2) ^ (1 / (N : ℝ))) -
    (1 - w) ^ 2 * ((((1 + w) * (1 + w * t ^ 2) / (1 + w ^ 2 * t ^ 2)) ^ 2) ^ (1 / (N : ℝ)))
/-- Definitional expansion of `complexQuadC`. -/
lemma complexQuadC_def (N : ℕ) (w t : ℝ) : complexQuadC N w t =
    (1 + w) ^ 2 * (((-(1 - w) * (1 - w * t ^ 2) / (1 + w ^ 2 * t ^ 2)) ^ 2) ^ (1 / (N : ℝ))) -
      (1 - w) ^ 2 *
        ((((1 + w) * (1 + w * t ^ 2) / (1 + w ^ 2 * t ^ 2)) ^ 2) ^ (1 / (N : ℝ))) := by rfl

/-- String-center tangent-squared formula $\tan^2 x$ as a function of $w$ and $t$. -/
noncomputable def complexTanSqX (N : ℕ) (w t : ℝ) : ℝ :=
  1 / (2 * complexQuadA N w t) * (-complexQuadB N w t -
    Real.sqrt (complexQuadB N w t ^ 2 - 4 * complexQuadA N w t * complexQuadC N w t))
/-- Definitional expansion of `complexTanSqX`. -/
lemma complexTanSqX_def (N : ℕ) (w t : ℝ) : complexTanSqX N w t =
    1 / (2 * complexQuadA N w t) * (-complexQuadB N w t - Real.sqrt
      (complexQuadB N w t ^ 2 - 4 * complexQuadA N w t * complexQuadC N w t)) := by rfl

/-- Continuous phase branch $\psi(a, b) = \arg((1 - b) + i a) \in [0, 2\pi)$ extending
$\arctan(a/(1-b)) + \pi(H(b-1) + 2 H(1-b) H(-a))$ across $b = 1$ for $a \ne 0$. -/
noncomputable def complexPhasePsi (a b : ℝ) : ℝ :=
  if b = 1 then (if 0 < a then Real.pi / 2 else if a < 0 then 3 * Real.pi / 2 else 0)
  else Real.arctan (a / (1 - b)) +
    Real.pi * (heaviside (b - 1) + 2 * heaviside (1 - b) * heaviside (-a))
/-- Definitional expansion of `complexPhasePsi`. -/
lemma complexPhasePsi_def (a b : ℝ) : complexPhasePsi a b =
    if b = 1 then (if 0 < a then Real.pi / 2 else if a < 0 then 3 * Real.pi / 2 else 0)
    else Real.arctan (a / (1 - b)) +
      Real.pi * (heaviside (b - 1) + 2 * heaviside (1 - b) * heaviside (-a)) := by rfl

/-- Printed step-function formula for `complexPhasePsi` when $b \ne 1$. -/
lemma complexPhasePsi_of_ne_one {a b : ℝ} (hb : b ≠ 1) :
    complexPhasePsi a b = Real.arctan (a / (1 - b)) +
      Real.pi * (heaviside (b - 1) + 2 * heaviside (1 - b) * heaviside (-a)) := by
  simp [complexPhasePsi_def, hb]

/-- Global smooth identity for `complexPhasePsi` when $a > 0$, valid for all $b$. -/
theorem complexPhasePsi_of_pos {a b : ℝ} (ha : 0 < a) :
    complexPhasePsi a b = Real.pi / 2 + Real.arctan ((b - 1) / a) := by
  by_cases hb : b = 1; · subst hb; simp [complexPhasePsi_def, ha]
  rw [complexPhasePsi_of_ne_one hb]; rcases lt_or_gt_of_ne hb with h | h
  · have hu := Real.arctan_inv_of_pos (div_pos (sub_pos.mpr h) ha)
    rw [inv_div, show (1 - b) / a = -((b - 1) / a) by ring, Real.arctan_neg] at hu
    rw [heaviside_of_nonpos (by linarith), heaviside_of_pos (sub_pos.mpr h),
      heaviside_of_nonpos (by linarith)]; linarith
  · have hu := Real.arctan_inv_of_pos (div_pos (sub_pos.mpr h) ha); rw [inv_div] at hu
    rw [show a / (1 - b) = -(a / (b - 1)) by field_simp [sub_ne_zero.mpr h.ne']; ring,
      Real.arctan_neg, hu, heaviside_of_pos (sub_pos.mpr h),
      heaviside_of_nonpos (by linarith)]; ring

/-- Global smooth identity for `complexPhasePsi` when $a < 0$, valid for all $b$. -/
theorem complexPhasePsi_of_neg {a b : ℝ} (ha : a < 0) :
    complexPhasePsi a b = 3 * Real.pi / 2 + Real.arctan ((b - 1) / a) := by
  have hpos := complexPhasePsi_of_pos (neg_pos.mpr ha) (b := b)
  have hsum : complexPhasePsi a b + complexPhasePsi (-a) b = 2 * Real.pi := by
    by_cases hb : b = 1; · subst hb; simp [complexPhasePsi_def, ha, not_lt.mpr ha.le]; ring
    rw [complexPhasePsi_of_ne_one hb, complexPhasePsi_of_ne_one hb,
      show (-a) / (1 - b) = -(a / (1 - b)) by ring, Real.arctan_neg]
    rcases lt_or_gt_of_ne hb with h | h
    · rw [heaviside_of_nonpos (by linarith), heaviside_of_pos (sub_pos.mpr h),
        heaviside_of_pos (neg_pos.mpr ha), heaviside_of_nonpos (by linarith)]; ring
    · rw [heaviside_of_pos (sub_pos.mpr h), heaviside_of_nonpos (by linarith)]; ring
  rw [show (b - 1) / (-a) = -((b - 1) / a) by ring, Real.arctan_neg] at hpos; linarith

/-- Complex counting function $Z_1(\delta, x, \zeta)$ using the continuous phase extension
`complexPhasePsi` across $b = 1$ and the corrected denominator for `complexRatioBTrue`. -/
noncomputable def complexCountingZ1 (N : ℕ) (δ x ζ : ℝ) : ℝ :=
  let t := Real.tanh (ζ / 2); let w := Real.tanh (ζ / 2 + δ) / t
  let a := complexRatioA x w t; let b := complexRatioBTrue x w t
  1 / (2 * Real.pi) * (complexPhasePsi a b + Real.arctan (a / (1 + b))) -
    1 / (2 * (N : ℝ)) * heaviside δ
/-- Definitional expansion of `complexCountingZ1`. -/
lemma complexCountingZ1_def (N : ℕ) (δ x ζ : ℝ) : complexCountingZ1 N δ x ζ =
    let t := Real.tanh (ζ / 2); let w := Real.tanh (ζ / 2 + δ) / t
    let a := complexRatioA x w t; let b := complexRatioBTrue x w t
    1 / (2 * Real.pi) * (complexPhasePsi a b + Real.arctan (a / (1 + b))) -
      1 / (2 * (N : ℝ)) * heaviside δ := by rfl

/-- Scaled phase form of `complexCountingZ1` in terms of `complexPhasePsi` for $N \ge 1$. -/
lemma two_pi_mul_complexCountingZ1 (N : ℕ) (hN : 0 < N) (δ x ζ : ℝ) :
    let t := Real.tanh (ζ / 2); let w := Real.tanh (ζ / 2 + δ) / t
    let a := complexRatioA x w t; let b := complexRatioBTrue x w t
    2 * Real.pi * complexCountingZ1 N δ x ζ =
      complexPhasePsi a b + Real.arctan (a / (1 + b)) - Real.pi / (N : ℝ) * heaviside δ := by
  rw [complexCountingZ1_def]; field_simp [Real.pi_ne_zero, Nat.cast_ne_zero.mpr hN.ne']

/-- Printed step-function scaled phase form of `complexCountingZ1` (`eq:complex_counting_func`)
for $N \ge 1$ whenever $b \ne 1$. -/
lemma two_pi_mul_complexCountingZ1_of_ne_one {N : ℕ} (hN : 0 < N) {δ x ζ : ℝ}
    (hb : complexRatioBTrue x (Real.tanh (ζ / 2 + δ) / Real.tanh (ζ / 2))
      (Real.tanh (ζ / 2)) ≠ 1) :
    let t := Real.tanh (ζ / 2); let w := Real.tanh (ζ / 2 + δ) / t
    let a := complexRatioA x w t; let b := complexRatioBTrue x w t
    2 * Real.pi * complexCountingZ1 N δ x ζ =
      Real.arctan (a / (1 - b)) + Real.arctan (a / (1 + b)) +
        Real.pi * (heaviside (b - 1) + 2 * heaviside (1 - b) * heaviside (-a) -
          1 / (N : ℝ) * heaviside δ) := by
  rw [two_pi_mul_complexCountingZ1 N hN, complexPhasePsi_of_ne_one hb]; ring

/-- Value of `complexCountingZ1` at $b = 1$ with $a > 0$, showing the continuous $+1/4$ limit. -/
theorem complexCountingZ1_at_b_eq_one_of_pos (N : ℕ) {δ x ζ : ℝ}
    (hb : complexRatioBTrue x (Real.tanh (ζ / 2 + δ) / Real.tanh (ζ / 2))
      (Real.tanh (ζ / 2)) = 1)
    (ha : 0 < complexRatioA x (Real.tanh (ζ / 2 + δ) / Real.tanh (ζ / 2))
      (Real.tanh (ζ / 2))) :
    complexCountingZ1 N δ x ζ = 1 / 4 + 1 / (2 * Real.pi) * Real.arctan
      (complexRatioA x (Real.tanh (ζ / 2 + δ) / Real.tanh (ζ / 2))
        (Real.tanh (ζ / 2)) / 2) - 1 / (2 * (N : ℝ)) * heaviside δ := by
  rw [complexCountingZ1_def]; dsimp only; rw [complexPhasePsi_of_pos ha, hb]
  norm_num; field_simp [Real.pi_ne_zero]; ring

/-- Value of `complexCountingZ1` at $b = 1$ with $a < 0$, showing the continuous $+3/4$ limit. -/
theorem complexCountingZ1_at_b_eq_one_of_neg (N : ℕ) {δ x ζ : ℝ}
    (hb : complexRatioBTrue x (Real.tanh (ζ / 2 + δ) / Real.tanh (ζ / 2))
      (Real.tanh (ζ / 2)) = 1)
    (ha : complexRatioA x (Real.tanh (ζ / 2 + δ) / Real.tanh (ζ / 2))
      (Real.tanh (ζ / 2)) < 0) :
    complexCountingZ1 N δ x ζ = 3 / 4 + 1 / (2 * Real.pi) * Real.arctan
      (complexRatioA x (Real.tanh (ζ / 2 + δ) / Real.tanh (ζ / 2))
        (Real.tanh (ζ / 2)) / 2) - 1 / (2 * (N : ℝ)) * heaviside δ := by
  rw [complexCountingZ1_def]; dsimp only; rw [complexPhasePsi_of_neg ha, hb]
  norm_num; field_simp [Real.pi_ne_zero]; ring

private lemma complex_cos_shift_ne_zero {x y : ℝ} (hcos : Real.cos x ≠ 0) :
    Complex.cos ((x : ℂ) + Complex.I * (y : ℂ)) ≠ 0 := by
  rw [Complex.cos_add, mul_comm Complex.I (y : ℂ), Complex.sin_mul_I, Complex.cos_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  exact fun h0 ↦ absurd (congrArg Complex.re h0) (by
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, Complex.mul_re, hcos, (Real.cosh_pos y).ne'])

/-- Exact complex tangent identity $\tan(x + i(\zeta/2 + \delta))/t = a + i b$ with the
corrected denominator in `complexRatioBTrue`. -/
theorem complex_tan_shift_eq_ratio {ζ δ x : ℝ} (hζ : 0 < ζ) (hcos : Real.cos x ≠ 0) :
    let t := Real.tanh (ζ / 2); let w := Real.tanh (ζ / 2 + δ) / t
    Complex.tan ((x : ℂ) + Complex.I * ((ζ / 2 + δ : ℝ) : ℂ)) / (t : ℂ) =
      (complexRatioA x w t : ℂ) + Complex.I * (complexRatioBTrue x w t : ℂ) := by
  intro t w; set y : ℝ := ζ / 2 + δ; have ht_pos : 0 < t := (tanh_half_mem_Ioo hζ).1
  rw [Complex.tan_eq_sin_div_cos, div_div, div_eq_iff (mul_ne_zero
    (complex_cos_shift_ne_zero hcos) (Complex.ofReal_ne_zero.mpr ht_pos.ne')),
    Complex.sin_add, Complex.cos_add, mul_comm Complex.I (y : ℂ), Complex.sin_mul_I,
    Complex.cos_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh,
    ← Complex.ofReal_cosh]
  apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im] <;>
    rw [complexRatioA_def, complexRatioBTrue_def, show w = Real.tanh y / t from rfl,
      Real.tan_eq_sin_div_cos, Real.tanh_eq_sinh_div_cosh] <;>
    field_simp [ht_pos.ne', hcos, (Real.cosh_pos y).ne', (by positivity : 1 +
      (Real.sin x / Real.cos x) ^ 2 * (Real.sinh y / Real.cosh y / t) ^ 2 * t ^ 2 ≠ 0)] <;>
    nlinarith [Real.sin_sq_add_cos_sq x]

/-- Counterexample showing the printed denominator $(1 + \tan^2 x) w^{2 t^2}$ differs from the
true value of $b$ in `complexRatioBTrue`. -/
theorem complexRatioBTrue_ne_printed :
    complexRatioBTrue 0 2 (1 / 2) ≠ ((1 + Real.tan 0 ^ 2) * 2) /
      ((1 + Real.tan 0 ^ 2) * (2 : ℝ) ^ (2 * (1 / 2 : ℝ) ^ 2)) := by
  rw [complexRatioBTrue_def, Real.tan_zero]; norm_num; intro h
  have h1 : (2 : ℝ) ^ (1 / 2 : ℝ) = 1 := by
    linarith [(eq_div_iff (Real.rpow_pos_of_pos (by norm_num) _).ne').mp h]
  have h2 := congrArg (fun u : ℝ ↦ u * u) h1; rw [← Real.rpow_add (by norm_num)] at h2
  norm_num at h2

/-! ## Quadratic Factorization, Linear Root, and Reduced Single-Variable Maps -/

/-- Exact relation $B = A / (w^2 t^2) + C w^2 t^2$ linking the quadratic coefficients. -/
theorem complexQuadB_eq (N : ℕ) {w t : ℝ} (hw : w ≠ 0) (ht : t ≠ 0) : complexQuadB N w t =
    complexQuadA N w t / (w ^ 2 * t ^ 2) + complexQuadC N w t * w ^ 2 * t ^ 2 := by
  rw [complexQuadA_def, complexQuadB_def, complexQuadC_def]; field_simp [hw, ht]; ring

/-- Exact factorization of $A(w) X^2 + B(w) X + C(w)$ separating the spurious root
$-1/(w^2 t^2)$ from the linear branch $A(w)/(w^2 t^2) X + C(w)$. -/
theorem complexQuad_factor (N : ℕ) {w t : ℝ} (hw : w ≠ 0) (ht : t ≠ 0) (X : ℝ) :
    complexQuadA N w t * X ^ 2 + complexQuadB N w t * X + complexQuadC N w t =
      (1 + w ^ 2 * t ^ 2 * X) *
        (complexQuadA N w t / (w ^ 2 * t ^ 2) * X + complexQuadC N w t) := by
  rw [complexQuadB_eq N hw ht]; field_simp [hw, ht]; ring

/-- Exact square representation of the quadratic discriminant $B^2 - 4 A C \ge 0$. -/
theorem complexQuad_disc_eq_sq (N : ℕ) {w t : ℝ} (hw : w ≠ 0) (ht : t ≠ 0) :
    complexQuadB N w t ^ 2 - 4 * complexQuadA N w t * complexQuadC N w t =
      (complexQuadA N w t / (w ^ 2 * t ^ 2) - complexQuadC N w t * w ^ 2 * t ^ 2) ^ 2 := by
  rw [complexQuadB_eq N hw ht]; field_simp [hw, ht]; ring

/-- `complexTanSqX N w t` is a root of $A(w) X^2 + B(w) X + C(w) = 0$ whenever $A(w) \ne 0$
and $B(w)^2 - 4 A(w) C(w) \ge 0$. -/
theorem complexTanSqX_isRoot (N : ℕ) (w t : ℝ) (hA : complexQuadA N w t ≠ 0)
    (hdisc : 0 ≤ complexQuadB N w t ^ 2 - 4 * complexQuadA N w t * complexQuadC N w t) :
    complexQuadA N w t * complexTanSqX N w t ^ 2 +
      complexQuadB N w t * complexTanSqX N w t + complexQuadC N w t = 0 := by
  rw [complexTanSqX_def]
  set A := complexQuadA N w t; set B := complexQuadB N w t; set C := complexQuadC N w t
  have hp : A * (1 / (2 * A) * (-B - Real.sqrt (B ^ 2 - 4 * A * C))) ^ 2 +
      B * (1 / (2 * A) * (-B - Real.sqrt (B ^ 2 - 4 * A * C))) + C =
      1 / (4 * A) * (Real.sqrt (B ^ 2 - 4 * A * C) ^ 2 - (B ^ 2 - 4 * A * C)) := by
    field_simp [hA, mul_ne_zero two_ne_zero hA]; ring
  rw [hp, Real.sq_sqrt hdisc, sub_self, mul_zero]

private lemma rpow_one_div_nat_pow {y : ℝ} (hy : 0 ≤ y) {N : ℕ} (hN : 1 ≤ N) :
    (y ^ (1 / (N : ℝ))) ^ N = y := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]

/-- On the valid parameter domain ($N \ge 2$, $0 < t < 1$, $0 < w$, $w t < 1$, $w \ne 1$),
the constant coefficient `complexQuadC N w t` is strictly positive. -/
theorem complexQuadC_pos {N : ℕ} (hN : 2 ≤ N) {w t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hw0 : 0 < w) (hwt : w * t < 1) (hw1 : w ≠ 1) : 0 < complexQuadC N w t := by
  rw [complexQuadC_def]
  have h1w : 0 < (1 - w) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hw1.symm)
  have hwt2 : 0 < 1 - w ^ 2 * t ^ 2 := by nlinarith [mul_pos hw0 ht0]
  have hcore : (1 - w) ^ 2 * (1 + w * t ^ 2) ^ 2 < (1 + w) ^ 2 * (1 - w * t ^ 2) ^ 2 := by
    linarith [mul_pos (by positivity : 0 < 4 * w) (mul_pos (by nlinarith : 0 < 1 - t ^ 2) hwt2),
      show (1 + w) ^ 2 * (1 - w * t ^ 2) ^ 2 - (1 - w) ^ 2 * (1 + w * t ^ 2) ^ 2 =
        4 * w * ((1 - t ^ 2) * (1 - w ^ 2 * t ^ 2)) by ring]
  have hfac (a b c : ℝ) : a ^ (2 * N) * (b * c / (1 + w ^ 2 * t ^ 2)) ^ 2 =
      (a ^ 2) ^ (N - 2) * (a ^ 2 * c ^ 2) * (a ^ 2 * b ^ 2 / (1 + w ^ 2 * t ^ 2) ^ 2) := by
    rw [show 2 * N = 2 * (N - 2) + 4 by omega, pow_add, pow_mul]
    field_simp [(by positivity : 1 + w ^ 2 * t ^ 2 ≠ 0)]
  have hpow : ((1 - w) ^ 2 * (((1 + w) * (1 + w * t ^ 2) / (1 + w ^ 2 * t ^ 2)) ^ 2) ^
      (1 / (N : ℝ))) ^ N < ((1 + w) ^ 2 * (((-(1 - w) * (1 - w * t ^ 2) /
      (1 + w ^ 2 * t ^ 2)) ^ 2) ^ (1 / (N : ℝ)))) ^ N := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, rpow_one_div_nat_pow (sq_nonneg _) (by omega),
      rpow_one_div_nat_pow (sq_nonneg _) (by omega), hfac (1 + w) (-(1 - w)) (1 - w * t ^ 2),
      hfac (1 - w) (1 + w) (1 + w * t ^ 2), neg_sq]
    have hm1 : ((1 - w) ^ 2) ^ (N - 2) ≤ ((1 + w) ^ 2) ^ (N - 2) :=
      pow_le_pow_left₀ (sq_nonneg _) (by nlinarith) _
    have h12 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hm1 (by positivity))
      (mul_lt_mul_of_pos_left hcore (pow_pos (by positivity) _))
    rw [show (1 + w) ^ 2 * (1 - w) ^ 2 = (1 - w) ^ 2 * (1 + w) ^ 2 by ring]
    exact mul_lt_mul_of_pos_right h12 (div_pos (mul_pos h1w (by positivity)) (by positivity))
  by_contra hle; exact absurd (pow_le_pow_left₀ (by positivity) (by linarith) N) hpow.not_ge

/-- Closed-form linear expression `complexTanSqX N w t = -C(w) w^2 t^2 / A(w)` whenever
$A(w) < 0$ on the valid parameter domain. -/
theorem complexTanSqX_eq_linear {N : ℕ} (hN : 2 ≤ N) {w t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hw0 : 0 < w) (hwt : w * t < 1) (hw1 : w ≠ 1) (hA : complexQuadA N w t < 0) :
    complexTanSqX N w t = -complexQuadC N w t * w ^ 2 * t ^ 2 / complexQuadA N w t := by
  have _ := complexQuadC_pos hN ht0 ht1 hw0 hwt hw1
  have hneg : complexQuadA N w t / (w ^ 2 * t ^ 2) - complexQuadC N w t * w ^ 2 * t ^ 2 ≤ 0 :=
    sub_nonpos.mpr (le_of_lt (lt_trans (div_neg_of_neg_of_pos hA (by positivity)) (by positivity)))
  rw [complexTanSqX_def, complexQuad_disc_eq_sq N hw0.ne' ht0.ne', Real.sqrt_sq_eq_abs,
    abs_of_nonpos hneg, complexQuadB_eq N hw0.ne' ht0.ne']
  field_simp [hA.ne, hw0.ne', ht0.ne']; ring

/-- On the valid domain ($N \ge 2$, $0 < t < 1$, $0 < w$, $w t < 1$, $w \ne 1$, $A(w) \ne 0$),
`0 < complexTanSqX N w t ↔ complexQuadA N w t < 0`. -/
theorem complexTanSqX_pos_iff {N : ℕ} (hN : 2 ≤ N) {w t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hw0 : 0 < w) (hwt : w * t < 1) (hw1 : w ≠ 1) (hA : complexQuadA N w t ≠ 0) :
    0 < complexTanSqX N w t ↔ complexQuadA N w t < 0 := by
  have hC := complexQuadC_pos hN ht0 ht1 hw0 hwt hw1
  refine ⟨fun hpos ↦ by_contra fun hge ↦ ?_, fun hA ↦ ?_⟩
  · rcases eq_or_lt_of_le (not_lt.mp hge) with h0 | hApos
    · exact absurd h0.symm hA
    have hB : 0 < complexQuadB N w t := by rw [complexQuadB_eq N hw0.ne' ht0.ne']; positivity
    have hS := Real.sqrt_nonneg
      (complexQuadB N w t ^ 2 - 4 * complexQuadA N w t * complexQuadC N w t)
    rw [complexTanSqX_def] at hpos
    exact absurd hpos (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)))
  · rw [complexTanSqX_eq_linear hN ht0 ht1 hw0 hwt hw1 hA]
    exact div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (neg_neg_of_pos hC) (sq_pos_of_pos hw0)) (sq_pos_of_pos ht0)) hA

/-- Reduced imaginary shift
$\delta(w) = \frac{1}{2}\ln\frac{1+wt}{1-wt} - \frac{\zeta}{2}$ as a function of $w$. -/
noncomputable def complexDeltaOfW (ζ w : ℝ) : ℝ :=
  1 / 2 * Real.log ((1 + w * Real.tanh (ζ / 2)) / (1 - w * Real.tanh (ζ / 2))) - ζ / 2
/-- Definitional expansion of `complexDeltaOfW`. -/
lemma complexDeltaOfW_def (ζ w : ℝ) : complexDeltaOfW ζ w =
    1 / 2 * Real.log ((1 + w * Real.tanh (ζ / 2)) / (1 - w * Real.tanh (ζ / 2))) - ζ / 2 := by
  rfl

/-- Hyperbolic tangent identity $\tanh(\zeta/2 + \delta(w)) = w \tanh(\zeta/2)$. -/
theorem tanh_half_add_complexDeltaOfW {ζ w : ℝ} (hζ : 0 < ζ) (hw0 : 0 < w)
    (hwt : w * Real.tanh (ζ / 2) < 1) :
    Real.tanh (ζ / 2 + complexDeltaOfW ζ w) = w * Real.tanh (ζ / 2) := by
  set t := Real.tanh (ζ / 2); have ht := (tanh_half_mem_Ioo hζ).1
  have h1mu : 0 < 1 - w * t := by linarith
  set u := Real.exp (Real.log ((1 + w * t) / (1 - w * t)) / 2)
  have hu0 : u ≠ 0 := Real.exp_ne_zero _
  have hu2 : u ^ 2 = (1 + w * t) / (1 - w * t) := by
    dsimp [u]; rw [sq, ← Real.exp_add, add_halves,
      Real.exp_log (div_pos (by linarith [mul_pos hw0 ht]) h1mu)]
  rw [show ζ / 2 + complexDeltaOfW ζ w = Real.log ((1 + w * t) / (1 - w * t)) / 2 by
      rw [complexDeltaOfW_def]; ring, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
    Real.exp_neg]
  change (u - u⁻¹) / 2 / ((u + u⁻¹) / 2) = w * t
  rw [show (u - u⁻¹) / 2 / ((u + u⁻¹) / 2) = (u ^ 2 - 1) / (u ^ 2 + 1) by field_simp [hu0], hu2]
  field_simp [h1mu.ne']; ring

private lemma sinh_pos_local {u : ℝ} (hu : 0 < u) : 0 < Real.sinh u := by
  rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (show -u < u by linarith)]
private lemma sinh_ne_local {u : ℝ} (hu : u ≠ 0) : Real.sinh u ≠ 0 := by
  rw [Real.sinh_eq]
  rcases lt_or_gt_of_ne hu with h | h
  · linarith [Real.exp_lt_exp.mpr (show u < -u by linarith)]
  · linarith [Real.exp_lt_exp.mpr (show -u < u by linarith)]
private lemma tanh_strictMono : StrictMono Real.tanh := fun u v h ↦ by
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    div_lt_div_iff₀ (Real.cosh_pos _) (Real.cosh_pos _)]
  linarith [sinh_pos_local (sub_pos.mpr h), Real.sinh_sub v u]
private lemma tanh_mem_Ioo_of_pos {y : ℝ} (hy : 0 < y) : Real.tanh y ∈ Set.Ioo (0 : ℝ) 1 := by
  simpa [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using
    tanh_half_mem_Ioo (show 0 < 2 * y by linarith)
private lemma tanh_ratio_lt_one {ζ δ : ℝ} (hζ : 0 < ζ) (hδ : δ < 0) :
    Real.tanh (ζ / 2 + δ) / Real.tanh (ζ / 2) < 1 :=
  (div_lt_one (tanh_half_mem_Ioo hζ).1).mpr (tanh_strictMono (by linarith))
private lemma tanh_ratio_gt_one {ζ δ : ℝ} (hζ : 0 < ζ) (hδ : 0 < δ) :
    1 < Real.tanh (ζ / 2 + δ) / Real.tanh (ζ / 2) :=
  (one_lt_div (tanh_half_mem_Ioo hζ).1).mpr (tanh_strictMono (by linarith))

/-- On $(0, 1/t)$, $\zeta/2 + \delta(w) > 0$. -/
lemma half_add_complexDeltaOfW_pos {ζ w : ℝ} (hζ : 0 < ζ) (hw0 : 0 < w)
    (hwt : w * Real.tanh (ζ / 2) < 1) : 0 < ζ / 2 + complexDeltaOfW ζ w := by
  have hu0 : 0 < w * Real.tanh (ζ / 2) := mul_pos hw0 (tanh_half_mem_Ioo hζ).1
  rw [show ζ / 2 + complexDeltaOfW ζ w = 1 / 2 * Real.log ((1 + w * Real.tanh (ζ / 2)) /
    (1 - w * Real.tanh (ζ / 2))) by rw [complexDeltaOfW_def]; ring]
  exact mul_pos (by norm_num) (Real.log_pos ((one_lt_div (sub_pos.mpr hwt)).mpr (by linarith)))

/-- Sign equivalence $\delta(w) < 0 \iff w < 1$ on $(0, 1/t)$. -/
theorem complexDeltaOfW_lt_zero_iff {ζ w : ℝ} (hζ : 0 < ζ) (hw0 : 0 < w)
    (hwt : w * Real.tanh (ζ / 2) < 1) : complexDeltaOfW ζ w < 0 ↔ w < 1 := by
  have ht := (tanh_half_mem_Ioo hζ).1
  rw [← add_lt_add_iff_left (ζ / 2), add_zero, ← tanh_strictMono.lt_iff_lt,
    tanh_half_add_complexDeltaOfW hζ hw0 hwt]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- Sign equivalence $\delta(w) > 0 \iff w > 1$ on $(0, 1/t)$. -/
theorem complexDeltaOfW_pos_iff {ζ w : ℝ} (hζ : 0 < ζ) (hw0 : 0 < w)
    (hwt : w * Real.tanh (ζ / 2) < 1) : 0 < complexDeltaOfW ζ w ↔ 1 < w := by
  have ht := (tanh_half_mem_Ioo hζ).1
  rw [← add_lt_add_iff_left (ζ / 2), add_zero, ← tanh_strictMono.lt_iff_lt,
    tanh_half_add_complexDeltaOfW hζ hw0 hwt]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

private lemma delta_ne_of_w_ne_one {ζ w : ℝ} (hζ : 0 < ζ) (hw0 : 0 < w)
    (hwt : w * Real.tanh (ζ / 2) < 1) (hw1 : w ≠ 1) : complexDeltaOfW ζ w ≠ 0 :=
  (lt_or_gt_of_ne hw1).elim (fun h ↦ ((complexDeltaOfW_lt_zero_iff hζ hw0 hwt).mpr h).ne)
    (fun h ↦ ((complexDeltaOfW_pos_iff hζ hw0 hwt).mpr h).ne')

/-- Positive string center
$x_+(w) = \arctan\sqrt{\mathrm{complexTanSqX}(N, w, t)} \in (0, \pi/2)$. -/
noncomputable def complexCenterXPos (N : ℕ) (w t : ℝ) : ℝ :=
  Real.arctan (Real.sqrt (complexTanSqX N w t))
/-- Definitional expansion of `complexCenterXPos`. -/
lemma complexCenterXPos_def (N : ℕ) (w t : ℝ) :
    complexCenterXPos N w t = Real.arctan (Real.sqrt (complexTanSqX N w t)) := by rfl

/-- Reduced single-variable complex counting function $Z_1(w) := Z_1(\delta(w), x_+(w), \zeta)$ on
the positive string-center branch $x > 0$. -/
noncomputable def complexCountingZ1OfW (N : ℕ) (ζ w : ℝ) : ℝ :=
  complexCountingZ1 N (complexDeltaOfW ζ w) (complexCenterXPos N w (Real.tanh (ζ / 2))) ζ
/-- Definitional expansion of `complexCountingZ1OfW`. -/
lemma complexCountingZ1OfW_def (N : ℕ) (ζ w : ℝ) : complexCountingZ1OfW N ζ w =
    complexCountingZ1 N (complexDeltaOfW ζ w)
      (complexCenterXPos N w (Real.tanh (ζ / 2))) ζ := by rfl

/-- Reduced single-variable complex counting function
$Z_1^{(-)}(w) := Z_1(\delta(w), -x_+(w), \zeta)$ on the negative string-center branch $x < 0$. -/
noncomputable def complexCountingZ1OfWNeg (N : ℕ) (ζ w : ℝ) : ℝ :=
  complexCountingZ1 N (complexDeltaOfW ζ w) (-complexCenterXPos N w (Real.tanh (ζ / 2))) ζ
/-- Definitional expansion of `complexCountingZ1OfWNeg`. -/
lemma complexCountingZ1OfWNeg_def (N : ℕ) (ζ w : ℝ) : complexCountingZ1OfWNeg N ζ w =
    complexCountingZ1 N (complexDeltaOfW ζ w)
      (-complexCenterXPos N w (Real.tanh (ζ / 2))) ζ := by rfl

private lemma complex_sin_shift_ne_zero {x y : ℝ} (hcos : Real.cos x ≠ 0) (hy : y ≠ 0) :
    Complex.sin ((x : ℂ) + Complex.I * (y : ℂ)) ≠ 0 := by
  rw [Complex.sin_add, mul_comm Complex.I (y : ℂ), Complex.sin_mul_I, Complex.cos_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  exact fun h0 ↦ absurd (congrArg Complex.im h0) (by
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, -Complex.ofReal_sinh,
      Complex.mul_im, hcos, sinh_ne_local hy])

/-- Express the shifted single-particle BAE ratio $\sin(l_1 + i\zeta/2)/\sin(l_1 - i\zeta/2)$
in terms of `a = complexRatioA x w t` and `b = complexRatioBTrue x w t` for $\delta \ne 0$. -/
theorem complex_sin_shift_ratio_eq_ab {ζ δ x : ℝ} (hζ : 0 < ζ) (hδ : δ ≠ 0)
    (hcos : Real.cos x ≠ 0) :
    let t := Real.tanh (ζ / 2); let w := Real.tanh (ζ / 2 + δ) / t
    let a := complexRatioA x w t; let b := complexRatioBTrue x w t
    let l₁ : ℂ := (x : ℂ) + Complex.I * ((ζ / 2 + δ : ℝ) : ℂ)
    Complex.sin (l₁ + Complex.I * (ζ / 2 : ℂ)) / Complex.sin (l₁ - Complex.I * (ζ / 2 : ℂ)) =
      ((a : ℂ) + Complex.I * ((b + 1 : ℝ) : ℂ)) /
        ((a : ℂ) + Complex.I * ((b - 1 : ℝ) : ℂ)) := by
  intro t w a b l₁; have hch := (Real.cosh_pos (ζ / 2)).ne'
  have hcl : Complex.cos l₁ ≠ 0 := complex_cos_shift_ne_zero (y := ζ / 2 + δ) hcos
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (tanh_half_mem_Ioo hζ).1.ne'
  set F : ℂ := Complex.cos l₁ * (Real.cosh (ζ / 2) : ℂ) * (t : ℂ)
  have hsh : (Real.sinh (ζ / 2) : ℂ) = (t : ℂ) * (Real.cosh (ζ / 2) : ℂ) := by
    rw [← Complex.ofReal_mul, show t = Real.tanh (ζ / 2) from rfl,
      Real.tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ hch]
  have hIz : Complex.I * (ζ / 2 : ℂ) = ((ζ / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hnum : Complex.sin (l₁ + Complex.I * (ζ / 2 : ℂ)) =
      F * (Complex.tan l₁ / (t : ℂ) + Complex.I) := by
    rw [Complex.sin_add, hIz, Complex.cos_mul_I, Complex.sin_mul_I, ← Complex.ofReal_cosh,
      ← Complex.ofReal_sinh, hsh, Complex.tan_eq_sin_div_cos]; dsimp [F]; field_simp [hcl, htC]
  have hden : Complex.sin (l₁ - Complex.I * (ζ / 2 : ℂ)) =
      F * (Complex.tan l₁ / (t : ℂ) - Complex.I) := by
    rw [Complex.sin_sub, hIz, Complex.cos_mul_I, Complex.sin_mul_I, ← Complex.ofReal_cosh,
      ← Complex.ofReal_sinh, hsh, Complex.tan_eq_sin_div_cos]; dsimp [F]; field_simp [hcl, htC]
  have hs_ne : Complex.sin (l₁ - Complex.I * (ζ / 2 : ℂ)) ≠ 0 := by
    rw [show l₁ - Complex.I * (ζ / 2 : ℂ) = (x : ℂ) + Complex.I * (δ : ℂ) by
      dsimp [l₁]; push_cast; ring]
    exact complex_sin_shift_ne_zero hcos hδ
  have hden_ab : (a : ℂ) + Complex.I * ((b - 1 : ℝ) : ℂ) ≠ 0 := by
    have h1 : Complex.tan l₁ / (t : ℂ) - Complex.I ≠ 0 := right_ne_zero_of_mul (hden ▸ hs_ne)
    rw [complex_tan_shift_eq_ratio hζ hcos] at h1
    change (a : ℂ) + Complex.I * (b : ℂ) - Complex.I ≠ 0 at h1
    rw [show (a : ℂ) + Complex.I * ((b - 1 : ℝ) : ℂ) =
      (a : ℂ) + Complex.I * (b : ℂ) - Complex.I by push_cast; ring]
    exact h1
  rw [div_eq_div_iff hs_ne hden_ab, hnum, hden, complex_tan_shift_eq_ratio hζ hcos]
  push_cast; ring

/-- Squared modulus of the single-particle BAE ratio in terms of `a` and `b` for $\delta \ne 0$. -/
theorem norm_sq_complex_sin_shift_ratio {ζ δ x : ℝ} (hζ : 0 < ζ) (hδ : δ ≠ 0)
    (hcos : Real.cos x ≠ 0) :
    let t := Real.tanh (ζ / 2); let w := Real.tanh (ζ / 2 + δ) / t
    let a := complexRatioA x w t; let b := complexRatioBTrue x w t
    let l₁ : ℂ := (x : ℂ) + Complex.I * ((ζ / 2 + δ : ℝ) : ℂ)
    ‖Complex.sin (l₁ + Complex.I * (ζ / 2 : ℂ)) /
        Complex.sin (l₁ - Complex.I * (ζ / 2 : ℂ))‖ ^ 2 =
      (a ^ 2 + (b + 1) ^ 2) / (a ^ 2 + (b - 1) ^ 2) := by
  intro t w a b l₁
  rw [complex_sin_shift_ratio_eq_ab hζ hδ hcos, norm_div, div_pow, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, mul_comm Complex.I ((b + 1 : ℝ) : ℂ),
    mul_comm Complex.I ((b - 1 : ℝ) : ℂ), Complex.normSq_add_mul_I, Complex.normSq_add_mul_I]

private lemma sinh_double_ratio_formula (y z : ℝ) (hz : Real.tanh z ≠ 0) :
    let t := Real.tanh z; let w := Real.tanh y / t
    Real.sinh (2 * y + 2 * z) / Real.sinh (2 * y - 2 * z) =
      (1 + w) * (1 + w * t ^ 2) / (-(1 - w) * (1 - w * t ^ 2)) := by
  intro t w
  have hwt : Real.sinh y = w * t * Real.cosh y := by
    rw [show w * t = Real.tanh y from div_mul_cancel₀ _ hz, Real.tanh_eq_sinh_div_cosh,
      div_mul_cancel₀ _ (Real.cosh_pos y).ne']
  have htz : Real.sinh z = t * Real.cosh z := by
    dsimp [t]; rw [Real.tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ (Real.cosh_pos z).ne']
  rw [show 2 * y + 2 * z = 2 * (y + z) by ring, show 2 * y - 2 * z = 2 * (y - z) by ring,
    Real.sinh_two_mul, Real.sinh_two_mul, Real.sinh_add, Real.cosh_add, Real.sinh_sub,
    Real.cosh_sub, hwt, htz]
  set F := 2 * Real.cosh y ^ 2 * Real.cosh z ^ 2 * t
  have hF : F ≠ 0 := mul_ne_zero (by positivity) hz
  rw [show 2 * (w * t * Real.cosh y * Real.cosh z + Real.cosh y * (t * Real.cosh z)) *
        (Real.cosh y * Real.cosh z + w * t * Real.cosh y * (t * Real.cosh z)) =
      F * ((1 + w) * (1 + w * t ^ 2)) by dsimp [F]; ring,
    show 2 * (w * t * Real.cosh y * Real.cosh z - Real.cosh y * (t * Real.cosh z)) *
        (Real.cosh y * Real.cosh z - w * t * Real.cosh y * (t * Real.cosh z)) =
      F * (-(1 - w) * (1 - w * t ^ 2)) by dsimp [F]; ring, mul_div_mul_left _ _ hF]

/-- Hyperbolic ratio identity relating the quadratic weights to `sinh (2 * y ± ζ)`. -/
lemma E_div_eq_sinh_sq {ζ w y : ℝ} (ht0 : Real.tanh (ζ / 2) ≠ 0)
    (hw : Real.tanh y / Real.tanh (ζ / 2) = w) : let t := Real.tanh (ζ / 2)
    (((1 + w) * (1 + w * t ^ 2) / (1 + w ^ 2 * t ^ 2)) ^ 2) /
      ((-(1 - w) * (1 - w * t ^ 2) / (1 + w ^ 2 * t ^ 2)) ^ 2) =
      (Real.sinh (2 * y + ζ) / Real.sinh (2 * y - ζ)) ^ 2 := by
  intro t; have hR := sinh_double_ratio_formula y (ζ / 2) ht0; dsimp only at hR
  rw [show Real.tanh (ζ / 2) = t from rfl, hw, show 2 * (ζ / 2) = ζ by ring] at hR
  rw [← div_pow, div_div_div_cancel_right₀ (by positivity : 1 + w ^ 2 * t ^ 2 ≠ 0), ← hR]

/-- Exact real expression for the two-body BAE scattering ratio of a conjugate pair
$(x + i(\zeta/2 + \delta), x - i(\zeta/2 + \delta))$ in terms of $w$ and $t$ for $\delta \ne 0$. -/
theorem complex_sin_diff_ratio_eq_w {ζ δ x : ℝ} (hζ : 0 < ζ) (hδ : δ ≠ 0) :
    let t := Real.tanh (ζ / 2); let w := Real.tanh (ζ / 2 + δ) / t
    let l₁ : ℂ := (x : ℂ) + Complex.I * ((ζ / 2 + δ : ℝ) : ℂ)
    let l₂ : ℂ := (x : ℂ) - Complex.I * ((ζ / 2 + δ : ℝ) : ℂ)
    Complex.sin (l₁ - l₂ + Complex.I * (ζ : ℂ)) / Complex.sin (l₁ - l₂ - Complex.I * (ζ : ℂ)) =
      (((1 + w) * (1 + w * t ^ 2) / (-(1 - w) * (1 - w * t ^ 2)) : ℝ) : ℂ) := by
  intro t w l₁ l₂
  have ht := tanh_half_mem_Ioo hζ
  have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr fun h1 ↦ hδ (by
    linarith [tanh_strictMono.injective ((div_eq_one_iff_eq ht.1.ne').mp h1.symm)])
  have hwt2 : 1 - w * t ^ 2 ≠ 0 := by
    have hty_lt : Real.tanh (ζ / 2 + δ) < 1 := by
      rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos _), Real.sinh_eq, Real.cosh_eq]
      linarith [Real.exp_pos (-(ζ / 2 + δ))]
    have hty_gt : -1 < Real.tanh (ζ / 2 + δ) := by
      rw [Real.tanh_eq_sinh_div_cosh, lt_div_iff₀ (Real.cosh_pos _), Real.sinh_eq, Real.cosh_eq]
      linarith [Real.exp_pos (ζ / 2 + δ)]
    rw [show w * t ^ 2 = Real.tanh (ζ / 2 + δ) * t by
      dsimp [w]; rw [sq, ← mul_assoc, div_mul_cancel₀ _ ht.1.ne']]
    nlinarith [ht.1, ht.2]
  have hsh_ne : Real.sinh (2 * (ζ / 2 + δ) - 2 * (ζ / 2)) ≠ 0 := by
    rw [show 2 * (ζ / 2 + δ) - 2 * (ζ / 2) = 2 * δ by ring]
    exact sinh_ne_local (mul_ne_zero two_ne_zero hδ)
  have hden_ne : -(1 - w) * (1 - w * t ^ 2) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr h1w) hwt2
  rw [show l₁ - l₂ + Complex.I * (ζ : ℂ) = ((2 * (ζ / 2 + δ) + 2 * (ζ / 2) : ℝ) : ℂ) * Complex.I
      by dsimp [l₁, l₂]; push_cast; ring,
    show l₁ - l₂ - Complex.I * (ζ : ℂ) = ((2 * (ζ / 2 + δ) - 2 * (ζ / 2) : ℝ) : ℂ) * Complex.I
      by dsimp [l₁, l₂]; push_cast; ring,
    Complex.sin_mul_I, Complex.sin_mul_I, ← Complex.ofReal_sinh, ← Complex.ofReal_sinh,
    mul_div_mul_right _ _ Complex.I_ne_zero, ← Complex.ofReal_div]
  refine congrArg ((↑) : ℝ → ℂ) ((div_eq_div_iff hsh_ne hden_ne).mpr ?_)
  have hR := sinh_double_ratio_formula (ζ / 2 + δ) (ζ / 2) ht.1.ne'
  dsimp only at hR
  exact (div_eq_div_iff hsh_ne hden_ne).mp hR

private lemma complex_param_bounds {ζ δ : ℝ} (hζ : 0 < ζ) (hδ_lo : -ζ / 2 < δ) (hδ : δ ≠ 0) :
    let t := Real.tanh (ζ / 2); let w := Real.tanh (ζ / 2 + δ) / t
    0 < t ∧ t < 1 ∧ 0 < w ∧ w ≠ 1 ∧ w * t < 1 ∧ 1 - w * t ^ 2 > 0 ∧ 1 + w ^ 2 * t ^ 2 > 0 := by
  intro t w; have ht := tanh_half_mem_Ioo hζ
  have hty := tanh_mem_Ioo_of_pos (show 0 < ζ / 2 + δ by linarith)
  have hwt : w * t < 1 := by
    rw [show w * t = Real.tanh (ζ / 2 + δ) from div_mul_cancel₀ _ ht.1.ne']; exact hty.2
  have hw1 : w ≠ 1 := fun h1 ↦ hδ (by
    linarith [tanh_strictMono.injective ((div_eq_one_iff_eq ht.1.ne').mp h1)])
  exact ⟨ht.1, ht.2, div_pos hty.1 ht.1, hw1, hwt, by nlinarith [ht.1, ht.2, hty.1], by positivity⟩

private lemma ratio_ab_ne_zero_or_ne_one {ζ δ x : ℝ} (hζ : 0 < ζ) (hδ_lo : -ζ / 2 < δ)
    (hδ : δ ≠ 0) : let t := Real.tanh (ζ / 2); let w := Real.tanh (ζ / 2 + δ) / t
    complexRatioA x w t ≠ 0 ∨ complexRatioBTrue x w t ≠ 1 := by
  intro t w; rcases complex_param_bounds hζ hδ_lo hδ with ⟨ht_pos, _, hw_pos, hw_ne, _, _, _⟩
  by_cases ha0 : complexRatioA x w t = 0
  · right; rw [complexRatioA_def] at ha0
    have h1w2t2 : 1 - w ^ 2 * t ^ 2 > 0 := by
      have : w * t < 1 := (complex_param_bounds hζ hδ_lo hδ).2.2.2.2.1
      rw [show w ^ 2 * t ^ 2 = (w * t) ^ 2 by ring]; nlinarith [mul_pos hw_pos ht_pos]
    have htan0 : Real.tan x = 0 := (mul_eq_zero.mp
      ((div_eq_zero_iff.mp ha0).resolve_right (by positivity))).resolve_right h1w2t2.ne'
    rw [complexRatioBTrue_def, htan0]; norm_num; exact hw_ne
  · exact Or.inl ha0

private lemma hab_den_pos_of_ne_zero {ζ δ x : ℝ} (hζ : 0 < ζ) (hδ_lo : -ζ / 2 < δ) (hδ : δ ≠ 0) :
    0 < complexRatioA x (Real.tanh (ζ / 2 + δ) / Real.tanh (ζ / 2)) (Real.tanh (ζ / 2)) ^ 2 +
      (complexRatioBTrue x (Real.tanh (ζ / 2 + δ) / Real.tanh (ζ / 2))
        (Real.tanh (ζ / 2)) - 1) ^ 2 :=
  (ratio_ab_ne_zero_or_ne_one hζ hδ_lo hδ (x := x)).elim (fun h ↦ by positivity)
    (fun h ↦ add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr h)))

private lemma R_polar_eq {ζ δ : ℝ} (hζ : 0 < ζ) (hδ_lo : -ζ / 2 < δ) (hδ : δ ≠ 0) :
    let t := Real.tanh (ζ / 2); let w := Real.tanh (ζ / 2 + δ) / t
    let R : ℝ := (1 + w) * (1 + w * t ^ 2) / (-(1 - w) * (1 - w * t ^ 2))
    (R : ℂ) = ((|R| : ℝ) : ℂ) *
      Complex.exp (Real.pi * Complex.I * ((1 - heaviside δ : ℝ) : ℂ)) := by
  intro t w R; rcases complex_param_bounds hζ hδ_lo hδ with ⟨_, _, hw_pos, _, _, hwt2_pos, _⟩
  have hnum : 0 < (1 + w) * (1 + w * t ^ 2) := by positivity
  rcases lt_or_gt_of_ne hδ with h | h
  · rw [abs_of_neg (div_neg_of_pos_of_neg hnum (mul_neg_of_neg_of_pos
        (neg_lt_zero.mpr (sub_pos.mpr (tanh_ratio_lt_one hζ h))) hwt2_pos)),
      heaviside_of_nonpos h.le, show (1 - 0 : ℝ) = 1 by ring, Complex.ofReal_one, mul_one,
      Complex.exp_pi_mul_I, Complex.ofReal_neg]; ring
  · rw [abs_of_pos (div_pos hnum (mul_pos (by linarith [tanh_ratio_gt_one hζ h]) hwt2_pos)),
      heaviside_of_pos h, sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]

private lemma quad_poly_cross_id (N : ℕ) {x w t : ℝ} (ht : t ≠ 0) :
    let X := Real.tan x ^ 2; let a := complexRatioA x w t; let b := complexRatioBTrue x w t
    let U := ((-(1 - w) * (1 - w * t ^ 2) / (1 + w ^ 2 * t ^ 2)) ^ 2) ^ (1 / (N : ℝ))
    let V := (((1 + w) * (1 + w * t ^ 2) / (1 + w ^ 2 * t ^ 2)) ^ 2) ^ (1 / (N : ℝ))
    (1 + X * w ^ 2 * t ^ 2) ^ 2 * ((a ^ 2 + (b + 1) ^ 2) * U - (a ^ 2 + (b - 1) ^ 2) * V) =
      complexQuadA N w t * X ^ 2 + complexQuadB N w t * X + complexQuadC N w t := by
  intro X a b U V; set D := 1 + X * w ^ 2 * t ^ 2; have hD : D ≠ 0 := by dsimp [D, X]; positivity
  have hP1 : D ^ 2 * (a ^ 2 + (b + 1) ^ 2) = w ^ 2 * (1 + w * t ^ 2) ^ 2 * X ^ 2 +
      ((1 - w ^ 2 * t ^ 2) ^ 2 / t ^ 2 + 2 * w * (1 + w) * (1 + w * t ^ 2)) * X + (1 + w) ^ 2 := by
    dsimp [a, b, D, X]; rw [complexRatioA_def, complexRatioBTrue_def]; field_simp [ht, hD]; ring
  have hP2 : D ^ 2 * (a ^ 2 + (b - 1) ^ 2) = w ^ 2 * (1 - w * t ^ 2) ^ 2 * X ^ 2 +
      ((1 - w ^ 2 * t ^ 2) ^ 2 / t ^ 2 - 2 * w * (1 - w) * (1 - w * t ^ 2)) * X + (1 - w) ^ 2 := by
    dsimp [a, b, D, X]; rw [complexRatioA_def, complexRatioBTrue_def]; field_simp [ht, hD]; ring
  rw [complexQuadA_def, complexQuadB_def, complexQuadC_def]
  change D ^ 2 * ((a ^ 2 + (b + 1) ^ 2) * U - (a ^ 2 + (b - 1) ^ 2) * V) = _
  linear_combination U * hP1 - V * hP2

/-- Derives the quadratic equation $A(w) \tan^4 x + B(w) \tan^2 x + C(w) = 0$ from the complex
multiplicative BAE (`SatisfiesMultBAE`) for a conjugate pair $(x \pm i(\zeta/2 + \delta))$. -/
theorem complexQuad_eq_zero_of_satisfiesMultBAE {N : ℕ} (hN : 1 ≤ N) {ζ δ x : ℝ}
    (hζ : 0 < ζ) (hδ_lo : -ζ / 2 < δ) (hδ : δ ≠ 0) (hcos : Real.cos x ≠ 0)
    (hBAE : SatisfiesMultBAE N ζ
      ((x : ℂ) + Complex.I * ((ζ / 2 + δ : ℝ) : ℂ))
      ((x : ℂ) - Complex.I * ((ζ / 2 + δ : ℝ) : ℂ))) :
    let t := Real.tanh (ζ / 2); let w := Real.tanh (ζ / 2 + δ) / t; let X := Real.tan x ^ 2
    complexQuadA N w t * X ^ 2 + complexQuadB N w t * X + complexQuadC N w t = 0 := by
  intro t w X; set a := complexRatioA x w t; set b := complexRatioBTrue x w t
  rcases complex_param_bounds hζ hδ_lo hδ with ⟨ht_pos, _, _, hw_ne, _, hwt2_pos, hden_pos⟩
  have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw_ne.symm
  have hnorm : ((a ^ 2 + (b + 1) ^ 2) / (a ^ 2 + (b - 1) ^ 2)) ^ N =
      ((1 + w) * (1 + w * t ^ 2) / (-(1 - w) * (1 - w * t ^ 2))) ^ 2 := by
    have h1 := congrArg (‖·‖ ^ 2) ((satisfiesMultBAE_iff _ _ _ _).mp hBAE).1
    rwa [norm_pow, pow_right_comm, norm_sq_complex_sin_shift_ratio hζ hδ hcos (x := x),
      complex_sin_diff_ratio_eq_w hζ hδ (x := x), Complex.norm_real, Real.norm_eq_abs,
      sq_abs] at h1
  set E₁ := (-(1 - w) * (1 - w * t ^ 2) / (1 + w ^ 2 * t ^ 2)) ^ 2
  set U := E₁ ^ (1 / (N : ℝ))
  set V := (((1 + w) * (1 + w * t ^ 2) / (1 + w ^ 2 * t ^ 2)) ^ 2) ^ (1 / (N : ℝ))
  have hE1 : 0 < E₁ := sq_pos_of_ne_zero
    (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr h1w) hwt2_pos.ne') hden_pos.ne')
  have hU := Real.rpow_pos_of_pos hE1 (1 / (N : ℝ))
  have hVU : (V / U) ^ N = ((a ^ 2 + (b + 1) ^ 2) / (a ^ 2 + (b - 1) ^ 2)) ^ N := by
    rw [div_pow, rpow_one_div_nat_pow (sq_nonneg _) hN, rpow_one_div_nat_pow hE1.le hN, hnorm]
    dsimp [E₁]; field_simp [hden_pos.ne', h1w, hwt2_pos.ne']
  have hcross : (a ^ 2 + (b + 1) ^ 2) * U - (a ^ 2 + (b - 1) ^ 2) * V = 0 := by
    have hEq := (pow_left_inj₀ (div_nonneg (Real.rpow_nonneg (sq_nonneg _) _) hU.le)
      (div_nonneg (by positivity) (by positivity)) (by omega : N ≠ 0)).mp hVU
    linarith [(div_eq_div_iff hU.ne' (hab_den_pos_of_ne_zero hζ hδ_lo hδ (x := x)).ne').mp hEq]
  have hid := quad_poly_cross_id N ht_pos.ne' (x := x) (w := w); dsimp only at hid
  rw [hcross, mul_zero] at hid; linarith


/-! ## Counting-Function Phase, Symmetry, and Direct / Converse Complex BAE -/

private lemma complex_ofReal_add_I_polar {u v : ℝ} (hu : 0 < u) :
    ((u : ℂ) + Complex.I * (v : ℂ)) = ((Real.sqrt (u ^ 2 + v ^ 2) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (Real.arctan (v / u) : ℂ)) := by
  have hrad : 0 < Real.sqrt (1 + (v / u) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt : Real.sqrt (u ^ 2 + v ^ 2) = u * Real.sqrt (1 + (v / u) ^ 2) := by
    rw [show u ^ 2 + v ^ 2 = u ^ 2 * (1 + (v / u) ^ 2) by field_simp [hu.ne'],
      Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq hu.le]
  rw [mul_comm Complex.I (Real.arctan (v / u) : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Real.cos_arctan, Real.sin_arctan, hsqrt]
  apply Complex.ext <;> simp <;> field_simp [hu.ne', hrad.ne']

/-- Polar factorization of the single-particle complex BAE ratio in terms of `complexCountingZ1`
and `complexPhasePsi` (`eq:complex_counting_func`), valid for all $b$ including $b = 1$,
with $N \ge 1$. -/
theorem complexCountingZ1_eq_phase {N : ℕ} (hN : 0 < N) {ζ δ x : ℝ}
    (hζ : 0 < ζ) (hδ_lo : -ζ / 2 < δ) (hδ : δ ≠ 0) (hcos : Real.cos x ≠ 0) :
    let t := Real.tanh (ζ / 2); let w := Real.tanh (ζ / 2 + δ) / t
    let a := complexRatioA x w t; let b := complexRatioBTrue x w t
    let l₁ : ℂ := (x : ℂ) + Complex.I * ((ζ / 2 + δ : ℝ) : ℂ)
    (2 * Real.pi * complexCountingZ1 N δ x ζ =
        complexPhasePsi a b + Real.arctan (a / (1 + b)) - Real.pi / (N : ℝ) * heaviside δ ∧
      (b ≠ 1 → 2 * Real.pi * complexCountingZ1 N δ x ζ =
        Real.arctan (a / (1 - b)) + Real.arctan (a / (1 + b)) +
          Real.pi * (heaviside (b - 1) + 2 * heaviside (1 - b) * heaviside (-a) -
            1 / (N : ℝ) * heaviside δ))) ∧
    Complex.sin (l₁ + Complex.I * (ζ / 2 : ℂ)) / Complex.sin (l₁ - Complex.I * (ζ / 2 : ℂ)) =
      (Real.sqrt ((a ^ 2 + (b + 1) ^ 2) / (a ^ 2 + (b - 1) ^ 2)) : ℂ) *
        Complex.exp (Complex.I * (((Real.pi - (2 * Real.pi * complexCountingZ1 N δ x ζ +
          Real.pi / (N : ℝ) * heaviside δ) : ℝ)) : ℂ)) := by
  intro t w a b l₁
  refine ⟨⟨two_pi_mul_complexCountingZ1 N hN δ x ζ,
    fun h ↦ two_pi_mul_complexCountingZ1_of_ne_one hN h⟩, ?_⟩
  have hb_pos : 0 < b := by
    have : 0 < w := div_pos (tanh_mem_Ioo_of_pos (by linarith)).1 (tanh_half_mem_Ioo hζ).1
    dsimp [b]; rw [complexRatioBTrue_def]; positivity
  have hnum_polar : ((1 + b : ℝ) : ℂ) - Complex.I * (a : ℂ) =
      ((Real.sqrt (a ^ 2 + (b + 1) ^ 2) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (Real.arctan (a / (1 + b)) : ℂ)) := by
    have hpol := complex_ofReal_add_I_polar (by linarith : 0 < 1 + b) (v := -a)
    rw [show (1 + b) ^ 2 + (-a) ^ 2 = a ^ 2 + (b + 1) ^ 2 by ring, neg_div,
      Real.arctan_neg] at hpol
    push_cast at hpol ⊢; simpa [sub_eq_add_neg, mul_neg, neg_mul] using hpol
  set ψ : ℝ := complexPhasePsi a b
  have hden_polar : ((1 - b : ℝ) : ℂ) + Complex.I * (a : ℂ) =
      ((Real.sqrt (a ^ 2 + (b - 1) ^ 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (ψ : ℂ)) := by
    rcases lt_trichotomy a 0 with ha | ha0 | ha
    · rw [show ((1 - b : ℝ) : ℂ) + Complex.I * (a : ℂ) = (-Complex.I) * (((-a : ℝ) : ℂ) +
          Complex.I * ((1 - b : ℝ) : ℂ)) by push_cast; ring_nf; simp [Complex.I_sq]; ring,
        complex_ofReal_add_I_polar (neg_pos.mpr ha) (v := 1 - b),
        show (-a) ^ 2 + (1 - b) ^ 2 = a ^ 2 + (b - 1) ^ 2 by ring,
        show (1 - b) / (-a) = (b - 1) / a by field_simp [ha.ne]; ring,
        show Complex.I * (ψ : ℂ) = Real.pi * Complex.I + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I +
          Complex.I * (Real.arctan ((b - 1) / a) : ℂ) by
            rw [show ψ = _ from complexPhasePsi_of_neg ha]; push_cast; ring,
        Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_mul_I]; simp; ring
    · have hb_ne := (ratio_ab_ne_zero_or_ne_one hζ hδ_lo hδ (x := x)).resolve_left
        (not_not.mpr ha0)
      change b ≠ 1 at hb_ne
      rw [ha0, show ψ = Real.pi * heaviside (b - 1) by
        dsimp [ψ]; rw [complexPhasePsi_of_ne_one hb_ne, ha0]; simp]
      simp only [Complex.ofReal_zero, mul_zero, add_zero, zero_pow two_ne_zero, zero_add,
        Real.sqrt_sq_eq_abs]
      rcases lt_or_gt_of_ne hb_ne with h | h
      · rw [heaviside_of_nonpos (by linarith), abs_of_neg (sub_neg.mpr h), neg_sub]; simp
      · rw [heaviside_of_pos (sub_pos.mpr h), abs_of_pos (sub_pos.mpr h), mul_one,
          mul_comm Complex.I _, Complex.exp_pi_mul_I]; push_cast; ring
    · rw [show ((1 - b : ℝ) : ℂ) + Complex.I * (a : ℂ) = Complex.I * ((a : ℂ) + Complex.I *
          ((b - 1 : ℝ) : ℂ)) by push_cast; ring_nf; simp [Complex.I_sq]; ring,
        complex_ofReal_add_I_polar ha (v := b - 1),
        show Complex.I * (ψ : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I +
          Complex.I * (Real.arctan ((b - 1) / a) : ℂ) by
            rw [show ψ = _ from complexPhasePsi_of_pos ha]; push_cast; ring,
        Complex.exp_add, Complex.exp_mul_I]; simp; ring
  have hratio_eq : ((a : ℂ) + Complex.I * ((b + 1 : ℝ) : ℂ)) / ((a : ℂ) + Complex.I *
      ((b - 1 : ℝ) : ℂ)) = -(((1 + b : ℝ) : ℂ) - Complex.I * (a : ℂ)) /
      (((1 - b : ℝ) : ℂ) + Complex.I * (a : ℂ)) := by
    rw [show (a : ℂ) + Complex.I * ((b + 1 : ℝ) : ℂ) = Complex.I * (((1 + b : ℝ) : ℂ) -
        Complex.I * (a : ℂ)) by push_cast; ring_nf; simp [Complex.I_sq],
      show (a : ℂ) + Complex.I * ((b - 1 : ℝ) : ℂ) = (-Complex.I) * (((1 - b : ℝ) : ℂ) +
        Complex.I * (a : ℂ)) by push_cast; ring_nf; simp [Complex.I_sq],
      mul_div_mul_comm, div_neg, div_self Complex.I_ne_zero]; ring
  rw [complex_sin_shift_ratio_eq_ab hζ hδ hcos, hratio_eq, hnum_polar, hden_polar,
    show 2 * Real.pi * complexCountingZ1 N δ x ζ + Real.pi / (N : ℝ) * heaviside δ =
      Real.arctan (a / (1 + b)) + ψ from by
        rw [two_pi_mul_complexCountingZ1 N hN]; dsimp [ψ]; ring,
    Real.sqrt_div (by positivity), Complex.ofReal_div, neg_div, mul_div_mul_comm,
    neg_mul_eq_mul_neg, ← Complex.exp_sub]
  congr 1; rw [show Complex.I * ((Real.pi - (Real.arctan (a / (1 + b)) + ψ) : ℝ) : ℂ) =
    Real.pi * Complex.I + (-Complex.I * (Real.arctan (a / (1 + b)) : ℂ) - Complex.I * (ψ : ℂ))
      by push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I]; ring

/-- Complex counting-function BAE (`eq:BAE_complex_counting`): any complex conjugate pair
solving `SatisfiesMultBAE` satisfies $Z_1(\delta, x, \zeta) = J_1 / N$ for a valid Bethe
quantum number `IsValidBQN N J₁`, without requiring $b \ne 1$. -/
theorem complexCountingZ1_eq_bqn_div_of_satisfiesMultBAE {N : ℕ} (hN : 0 < N)
    {ζ δ x : ℝ} (hζ : 0 < ζ) (hδ_lo : -ζ / 2 < δ) (hδ : δ ≠ 0) (hcos : Real.cos x ≠ 0)
    (hBAE : SatisfiesMultBAE N ζ
      ((x : ℂ) + Complex.I * ((ζ / 2 + δ : ℝ) : ℂ))
      ((x : ℂ) - Complex.I * ((ζ / 2 + δ : ℝ) : ℂ))) :
    IsValidBQN N ((N : ℝ) * complexCountingZ1 N δ x ζ) ∧
      ∃ J₁ : ℝ, IsValidBQN N J₁ ∧ complexCountingZ1 N δ x ζ = J₁ / (N : ℝ) := by
  set t := Real.tanh (ζ / 2); set w := Real.tanh (ζ / 2 + δ) / t
  set a := complexRatioA x w t; set b := complexRatioBTrue x w t
  set r := Real.sqrt ((a ^ 2 + (b + 1) ^ 2) / (a ^ 2 + (b - 1) ^ 2))
  set θ := Real.pi - (2 * Real.pi * complexCountingZ1 N δ x ζ + Real.pi / (N : ℝ) * heaviside δ)
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h1 := ((satisfiesMultBAE_iff _ _ _ _).mp hBAE).1
  rw [(complexCountingZ1_eq_phase hN hζ hδ_lo hδ hcos (x := x)).2,
    complex_sin_diff_ratio_eq_w hζ hδ (x := x), mul_pow, ← Complex.exp_nat_mul] at h1
  have hr_pos : 0 < r := by
    have : 0 < w := div_pos (tanh_mem_Ioo_of_pos (by linarith)).1 (tanh_half_mem_Ioo hζ).1
    have : 0 < b := by dsimp [b]; rw [complexRatioBTrue_def]; positivity
    exact Real.sqrt_pos.mpr
      (div_pos (by positivity) (hab_den_pos_of_ne_zero hζ hδ_lo hδ (x := x)))
  have hnorm : r ^ N = |(1 + w) * (1 + w * t ^ 2) / (-(1 - w) * (1 - w * t ^ 2))| := by
    have h2 := congrArg (‖·‖) h1
    rwa [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos,
      show (N : ℂ) * (Complex.I * (θ : ℂ)) = (((N : ℝ) * θ : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs] at h2
  rw [R_polar_eq hζ hδ_lo hδ, ← Complex.ofReal_pow, hnorm] at h1
  rcases Complex.exp_eq_exp_iff_exists_int.mp (mul_left_cancel₀ (by
    rw [← hnorm]; exact Complex.ofReal_ne_zero.mpr (pow_ne_zero N hr_pos.ne')) h1) with ⟨k, hk⟩
  have hk_real : ((N : ℝ) - 1) / 2 - (N : ℝ) * complexCountingZ1 N δ x ζ = (k : ℝ) := by
    refine Complex.ofReal_inj.mp (mul_right_cancel₀ (b := 2 * (Real.pi : ℂ) * Complex.I)
      (by simp [Real.pi_ne_zero]) ?_)
    rw [show ((((N : ℝ) - 1) / 2 - (N : ℝ) * complexCountingZ1 N δ x ζ : ℝ) : ℂ) *
        (2 * Real.pi * Complex.I) = (N : ℂ) * (Complex.I * (θ : ℂ)) - Real.pi * Complex.I *
        ((1 - heaviside δ : ℝ) : ℂ) by
        dsimp [θ]; push_cast; field_simp [(Nat.cast_ne_zero.mpr hN.ne' : (N : ℂ) ≠ 0)]; ring,
      sub_eq_iff_eq_add, hk, add_comm]; simp
  have hvalid : IsValidBQN N ((N : ℝ) * complexCountingZ1 N δ x ζ) :=
    (isValidBQN_iff _ _).mpr ⟨-k, by push_cast; linarith⟩
  exact ⟨hvalid, (N : ℝ) * complexCountingZ1 N δ x ζ, hvalid, by field_simp [hNne]⟩

/-- Symmetry of `complexCountingZ1` under $x \mapsto -x$ for $N \ge 1$ and $x \in (0, \pi/2)$:
$Z_1(\delta, -x, \zeta) = 1 - \frac{1}{N} H(\delta) - Z_1(\delta, x, \zeta)$. -/
theorem complexCountingZ1_neg_x (N : ℕ) (hN : 0 < N) {ζ δ x : ℝ} (hζ : 0 < ζ) (hδ : -ζ / 2 < δ)
    (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    complexCountingZ1 N δ (-x) ζ =
      1 - 1 / (N : ℝ) * heaviside δ - complexCountingZ1 N δ x ζ := by
  set t := Real.tanh (ζ / 2); set w := Real.tanh (ζ / 2 + δ) / t
  have ht := (tanh_half_mem_Ioo hζ).1
  have hwt := tanh_mem_Ioo_of_pos (by linarith : 0 < ζ / 2 + δ)
  have h1wt : 0 < 1 - w ^ 2 * t ^ 2 := by
    rw [show w ^ 2 * t ^ 2 = (w * t) ^ 2 by ring,
      show w * t = Real.tanh (ζ / 2 + δ) from div_mul_cancel₀ _ ht.ne']; nlinarith [hwt.1, hwt.2]
  have ha : 0 < complexRatioA x w t := by
    rw [complexRatioA_def]
    exact div_pos (mul_pos (Real.tan_pos_of_pos_of_lt_pi_div_two hx.1 hx.2) h1wt) (by positivity)
  rw [complexCountingZ1_def, complexCountingZ1_def]; dsimp only
  rw [show Real.tanh (ζ / 2) = t from rfl, show Real.tanh (ζ / 2 + δ) / t = w from rfl,
    show complexRatioA (-x) w t = -complexRatioA x w t by
      simp [complexRatioA_def, Real.tan_neg]; ring,
    show complexRatioBTrue (-x) w t = complexRatioBTrue x w t by simp [complexRatioBTrue_def],
    complexPhasePsi_of_neg (neg_lt_zero.mpr ha), complexPhasePsi_of_pos ha]
  simp only [div_neg, neg_div, Real.arctan_neg]
  field_simp [Real.pi_ne_zero, Nat.cast_ne_zero.mpr hN.ne']; ring

/-- Modulus equation `r ^ N = |sinh (2 * y + ζ) / sinh (2 * y - ζ)|` on the quadratic root. -/
lemma r_pow_eq_abs_R_of_root {N : ℕ} (hN : 2 ≤ N) {ζ w x : ℝ} (hζ : 0 < ζ)
    (hw0 : 0 < w) (hwt : w * Real.tanh (ζ / 2) < 1) (hw1 : w ≠ 1)
    (hA : complexQuadA N w (Real.tanh (ζ / 2)) < 0)
    (hx_sq : Real.tan x ^ 2 = complexTanSqX N w (Real.tanh (ζ / 2))) :
    let t := Real.tanh (ζ / 2); let a := complexRatioA x w t; let b := complexRatioBTrue x w t
    let y := ζ / 2 + complexDeltaOfW ζ w
    Real.sqrt ((a ^ 2 + (b + 1) ^ 2) / (a ^ 2 + (b - 1) ^ 2)) ^ N =
      |Real.sinh (2 * y + ζ) / Real.sinh (2 * y - ζ)| := by
  intro t a b y; set δ := complexDeltaOfW ζ w; have ht := tanh_half_mem_Ioo hζ
  have hδ_lo : -ζ / 2 < δ := by linarith [half_add_complexDeltaOfW_pos hζ hw0 hwt]
  have hδ_ne := delta_ne_of_w_ne_one hζ hw0 hwt hw1
  have hw_eq : Real.tanh y / t = w := by
    dsimp [y, δ]; rw [tanh_half_add_complexDeltaOfW hζ hw0 hwt, mul_div_cancel_right₀ _ ht.1.ne']
  have hcross := quad_poly_cross_id N ht.1.ne' (x := x) (w := w); dsimp only at hcross
  rw [show complexQuadA N w t * (Real.tan x ^ 2) ^ 2 + complexQuadB N w t * Real.tan x ^ 2 +
      complexQuadC N w t = 0 from by
    rw [complexQuad_factor N hw0.ne' ht.1.ne', hx_sq,
      complexTanSqX_eq_linear hN ht.1 ht.2 hw0 hwt hw1 hA]
    field_simp [hA.ne, hw0.ne', ht.1.ne']; ring] at hcross
  have hUV := (mul_eq_zero.mp hcross).resolve_left (by positivity)
  rcases complex_param_bounds hζ hδ_lo hδ_ne with ⟨_, _, _, _, _, hwt2_pos, hden_pos⟩
  rw [hw_eq, show Real.tanh (ζ / 2) = t from rfl] at hwt2_pos hden_pos
  have hE1 : 0 < (-(1 - w) * (1 - w * t ^ 2) / (1 + w ^ 2 * t ^ 2)) ^ 2 := sq_pos_of_ne_zero
    (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hw1.symm)) hwt2_pos.ne')
      hden_pos.ne')
  have hab := hab_den_pos_of_ne_zero hζ hδ_lo hδ_ne (x := x)
  rw [show Real.tanh (ζ / 2) = t from rfl, hw_eq] at hab
  refine (sq_eq_sq₀ (pow_nonneg (Real.sqrt_nonneg _) _) (abs_nonneg _)).mp ?_
  rw [← pow_mul, mul_comm N 2, pow_mul, Real.sq_sqrt (div_nonneg (by positivity) hab.le),
    show (a ^ 2 + (b + 1) ^ 2) / (a ^ 2 + (b - 1) ^ 2) =
      (((1 + w) * (1 + w * t ^ 2) / (1 + w ^ 2 * t ^ 2)) ^ 2) ^ (1 / (N : ℝ)) /
        ((-(1 - w) * (1 - w * t ^ 2) / (1 + w ^ 2 * t ^ 2)) ^ 2) ^ (1 / (N : ℝ)) by
      rw [div_eq_div_iff hab.ne' (Real.rpow_pos_of_pos hE1 _).ne']; linarith,
    div_pow, rpow_one_div_nat_pow (sq_nonneg _) (by omega),
    rpow_one_div_nat_pow hE1.le (by omega), sq_abs, E_div_eq_sinh_sq ht.1.ne' hw_eq]

/-- Converse of `eq:BAE_complex_counting`: if $Z_1(\delta(w), \pm x_+(w), \zeta) = J_1 / N$ with
a valid Bethe quantum number $J_1$, $A(w) < 0$, and $w \ne 1$, then $(x + i(\zeta/2 + \delta(w)),
x - i(\zeta/2 + \delta(w)))$ satisfies `SatisfiesMultBAE N ζ`. -/
theorem satisfiesMultBAE_of_complexCountingZ1 {N : ℕ} (hN : 2 ≤ N) {ζ w x J₁ : ℝ}
    (hζ : 0 < ζ) (hw0 : 0 < w) (hwt : w * Real.tanh (ζ / 2) < 1) (hw1 : w ≠ 1)
    (hA : complexQuadA N w (Real.tanh (ζ / 2)) < 0) (hJ₁ : IsValidBQN N J₁)
    (hx : x = complexCenterXPos N w (Real.tanh (ζ / 2)) ∨
      x = -complexCenterXPos N w (Real.tanh (ζ / 2)))
    (hZ : complexCountingZ1 N (complexDeltaOfW ζ w) x ζ = J₁ / (N : ℝ)) :
    SatisfiesMultBAE N ζ
      ((x : ℂ) + Complex.I * ((ζ / 2 + complexDeltaOfW ζ w : ℝ) : ℂ))
      ((x : ℂ) - Complex.I * ((ζ / 2 + complexDeltaOfW ζ w : ℝ) : ℂ)) := by
  set t := Real.tanh (ζ / 2); set δ := complexDeltaOfW ζ w; set y := ζ / 2 + δ
  set l₁ : ℂ := (x : ℂ) + Complex.I * (y : ℂ); set l₂ : ℂ := (x : ℂ) - Complex.I * (y : ℂ)
  have ht := tanh_half_mem_Ioo hζ
  have hXpos := (complexTanSqX_pos_iff hN ht.1 ht.2 hw0 hwt hw1 hA.ne).mpr hA
  have hx0 : complexCenterXPos N w t ∈ Set.Ioo 0 (Real.pi / 2) := by
    rw [complexCenterXPos_def]
    exact ⟨Real.arctan_pos.mpr (Real.sqrt_pos.mpr hXpos), Real.arctan_lt_pi_div_two _⟩
  have hcos : Real.cos x ≠ 0 := by
    have hc := (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx0.1, Real.pi_pos], hx0.2⟩).ne'
    rcases hx with rfl | rfl; exacts [hc, by simpa [Real.cos_neg] using hc]
  have hx_sq : Real.tan x ^ 2 = complexTanSqX N w t := by
    rcases hx with rfl | rfl <;> [skip; rw [Real.tan_neg, neg_sq]] <;>
      rw [complexCenterXPos_def, Real.tan_arctan, Real.sq_sqrt hXpos.le]
  have hδ_lo : -ζ / 2 < δ := by linarith [half_add_complexDeltaOfW_pos hζ hw0 hwt]
  have hδ_ne := delta_ne_of_w_ne_one hζ hw0 hwt hw1
  have hw_eq : Real.tanh y / t = w := by
    dsimp [y, δ]; rw [tanh_half_add_complexDeltaOfW hζ hw0 hwt, mul_div_cancel_right₀ _ ht.1.ne']
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hphase := (complexCountingZ1_eq_phase (N := N) (by omega) hζ hδ_lo hδ_ne hcos).2
  rw [hw_eq] at hphase
  have hR_eq := sinh_double_ratio_formula y (ζ / 2) ht.1.ne'
  dsimp only at hR_eq; rw [hw_eq, show 2 * (ζ / 2) = ζ by ring] at hR_eq
  have hR_pol := R_polar_eq hζ hδ_lo hδ_ne; dsimp only at hR_pol; rw [hw_eq] at hR_pol
  rcases (isValidBQN_iff N J₁).mp hJ₁ with ⟨k, rfl⟩
  have hEq1 : (Complex.sin (l₁ + Complex.I * (ζ / 2 : ℂ)) /
      Complex.sin (l₁ - Complex.I * (ζ / 2 : ℂ))) ^ N =
      Complex.sin (l₁ - l₂ + Complex.I * (ζ : ℂ)) /
        Complex.sin (l₁ - l₂ - Complex.I * (ζ : ℂ)) := by
    rw [hphase, mul_pow, ← Complex.exp_nat_mul, ← Complex.ofReal_pow,
      r_pow_eq_abs_R_of_root hN hζ hw0 hwt hw1 hA hx_sq, hR_eq,
      complex_sin_diff_ratio_eq_w hζ hδ_ne (x := x), hw_eq, hR_pol]; congr 1
    refine Complex.exp_eq_exp_iff_exists_int.mpr ⟨-k, ?_⟩
    have hC := congrArg (fun r : ℝ ↦ (r : ℂ) * Complex.I) (show (N : ℝ) * (Real.pi -
      (2 * Real.pi * complexCountingZ1 N δ x ζ + Real.pi / (N : ℝ) * heaviside δ)) =
      Real.pi * (1 - heaviside δ) + ((-k : ℤ) : ℝ) * (2 * Real.pi) by
      have hsub : (N : ℝ) * (Real.pi - (2 * Real.pi * complexCountingZ1 N δ x ζ +
          Real.pi / (N : ℝ) * heaviside δ)) = (N : ℝ) * Real.pi -
          2 * Real.pi * ((N : ℝ) * complexCountingZ1 N δ x ζ) - Real.pi * heaviside δ := by
        field_simp [hN0]; ring
      rw [hsub, hZ]; field_simp [hN0]; push_cast; ring)
    push_cast at hC ⊢; linear_combination hC
  have hEq2 := congrArg (fun z : ℂ ↦ (starRingEnd ℂ z)⁻¹) hEq1
  simp only [map_pow, map_div₀, ← Complex.sin_conj, map_add, map_sub, map_mul, map_ofNat,
    Complex.conj_ofReal, Complex.conj_I, ← inv_pow, inv_div,
    show starRingEnd ℂ l₁ = l₂ by dsimp [l₁, l₂]; simp [map_add, map_mul]; ring,
    show starRingEnd ℂ l₂ = l₁ by dsimp [l₁, l₂]; simp [map_sub, map_mul]] at hEq2
  refine (satisfiesMultBAE_iff N ζ l₁ l₂).mpr ⟨hEq1, ?_⟩
  simpa only [neg_mul, sub_eq_add_neg, neg_neg] using hEq2


/-! ## Singular Limit ($w = 1$, $\delta = 0$) and Center Evaluations -/

/-- At $x = 0$, `complexRatioA` vanishes identically. -/
@[simp] lemma complexRatioA_zero_left (w t : ℝ) : complexRatioA 0 w t = 0 := by
  rw [complexRatioA_def, Real.tan_zero]; simp
/-- At $x = 0$, `complexRatioBTrue` equals $w$. -/
@[simp] lemma complexRatioBTrue_zero_left (w t : ℝ) : complexRatioBTrue 0 w t = w := by
  rw [complexRatioBTrue_def, Real.tan_zero]; norm_num
private lemma at_one_zero_rpow {N : ℕ} (hN : 1 ≤ N) {t : ℝ} :
    ((-(1 - 1) * (1 - 1 * t ^ 2) / (1 + 1 ^ 2 * t ^ 2)) ^ 2) ^ (1 / (N : ℝ)) = 0 := by
  simp [Real.zero_rpow (inv_ne_zero (Nat.cast_pos.mpr hN).ne')]
/-- At the singular limit $w = 1$ with $N \ge 1$, `complexQuadC N 1 t` vanishes. -/
lemma complexQuadC_at_one {N : ℕ} (hN : 1 ≤ N) (t : ℝ) : complexQuadC N 1 t = 0 := by
  rw [complexQuadC_def, at_one_zero_rpow hN]; simp
/-- At the singular limit $w = 1$ with $N \ge 1$ and $t \in (-1, 1)$, `complexQuadA N 1 t < 0`. -/
lemma complexQuadA_at_one_neg {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht1 : t < 1) (ht_neg1 : -1 < t) :
    complexQuadA N 1 t < 0 := by
  rw [complexQuadA_def, at_one_zero_rpow hN]; simp only [mul_zero, one_pow, one_mul, zero_sub]
  exact neg_lt_zero.mpr (mul_pos (sq_pos_of_ne_zero (by nlinarith)) (by positivity))
/-- At the singular limit $w = 1$ with $N \ge 1$ and $t \in (0, 1)$, `complexQuadB N 1 t < 0`. -/
lemma complexQuadB_at_one_neg {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    complexQuadB N 1 t < 0 := by
  rw [complexQuadB_def, at_one_zero_rpow hN]
  simp only [sub_self, mul_zero, zero_mul, one_pow, one_mul, sub_zero, zero_sub]
  exact neg_lt_zero.mpr (mul_pos (div_pos (sq_pos_of_ne_zero (by nlinarith)) (sq_pos_of_pos ht0))
    (by positivity))
/-- At the singular limit $w = 1$ ($\delta = 0$), `complexTanSqX N 1 t = 0`. -/
theorem complexTanSqX_at_one {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    complexTanSqX N 1 t = 0 := by
  rw [complexTanSqX_def, complexQuadC_at_one hN, mul_zero, sub_zero, Real.sqrt_sq_eq_abs,
    abs_of_neg (complexQuadB_at_one_neg hN ht0 ht1)]; ring
/-- Case `(iii)` link: at $w = 1$, `complexTanSqX` vanishes and $\lambda_{1,2} = \pm i\zeta/2$
solves `SatisfiesClearedBAE`. -/
theorem singularSol_of_complexTanSqX_at_one {N : ℕ} (hN : 1 ≤ N) {ζ : ℝ} (hζ : 0 < ζ) :
    complexTanSqX N 1 (Real.tanh (ζ / 2)) = 0 ∧
      SatisfiesClearedBAE N ζ (Complex.I * (ζ / 2 : ℂ)) (-Complex.I * (ζ / 2 : ℂ)) :=
  ⟨complexTanSqX_at_one hN (tanh_half_mem_Ioo hζ).1 (tanh_half_mem_Ioo hζ).2,
    singularSol_satisfiesClearedBAE hN ζ⟩
/-- Evaluation of `complexCountingZ1` at $x = 0$ for $\delta > 0$ (wide-pair branch). -/
theorem complexCountingZ1_zero_pos {N : ℕ} (hN : 0 < N) {ζ δ : ℝ} (hζ : 0 < ζ) (hδ : 0 < δ) :
    complexCountingZ1 N δ 0 ζ = (N - 1 : ℝ) / (2 * N) := by
  simp only [complexCountingZ1_def, complexRatioA_zero_left, complexRatioBTrue_zero_left,
    zero_div, Real.arctan_zero]
  rw [complexPhasePsi_of_ne_one (tanh_ratio_gt_one hζ hδ).ne', zero_div, Real.arctan_zero,
    zero_add, heaviside_of_pos (sub_pos.mpr (tanh_ratio_gt_one hζ hδ)),
    heaviside_of_nonpos (by linarith [tanh_ratio_gt_one hζ hδ]),
    neg_zero, heaviside_of_nonpos le_rfl, heaviside_of_pos hδ]
  field_simp [(Nat.cast_ne_zero.mpr hN.ne' : (N : ℝ) ≠ 0), Real.pi_ne_zero]; ring

end Papers.arxiv_2409_05362
