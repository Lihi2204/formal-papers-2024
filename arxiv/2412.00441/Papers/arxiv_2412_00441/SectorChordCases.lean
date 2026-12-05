module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Taha Shah, Gourab Ghatak, Shobha
   Sundar Ram, "Fine Grained Analysis and Optimization of Large Scale Automotive Radar
   Networks", arXiv:2412.00441 (v1), https://arxiv.org/abs/2412.00441. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_00441.ForwardTargetSector
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Piecewise Radar Sector Chord Formula (Lemma 1)

This module formalizes Lemma 1 (`\label{le:lemma_2}`, `\label{eq:lengthofline}`) from
Shah, Ghatak, and Ram, *"Fine Grained Analysis and Optimization of Large Scale Automotive Radar
Networks"* (`arXiv:2412.00441v1`), Section 3.1, comparing `paperPiecewiseLineLength` with the
exact chord length `lineSegmentLengthInSector` and witnessing the omitted $u > R$ cap.

## Main declarations

- `paperAlphaN`, `paperCosAlphaM`, `paperPiecewiseLineLength`: auxiliary boundary angle
  $\alpha_{\mathrm{n}}$, cosine $\cos\alpha_{\mathrm{m}}$, and piecewise formula $l(\theta, r)$
  from `\label{eq:lengthofline}`.
- `lineSegmentLengthInSector_eq_paperPiecewiseLineLength`: proof that
  `lineSegmentLengthInSector θ r R Ω = paperPiecewiseLineLength θ r R Ω` on all valid
  non-degenerate parameter regimes away from the omitted $u > R$ cap and boundary rays.
- `lemma1_omitted_cap_counterexample`: explicit counterexample ($\Omega = \theta = \pi/3$,
  $R = 1$, $r = 9/10$) witnessing the omitted $u > R$ full-chord cap in Lemma 1.

## Source correspondence

- `main.tex` (`arXiv:2412.00441v1`):
  - Section 3.1, Lemma 1 (`\label{le:lemma_2}`, `\label{eq:lengthofline}`):
    `paperAlphaN`, `paperCosAlphaM`, `paperPiecewiseLineLength`,
    `lineSegmentLengthInSector_eq_paperPiecewiseLineLength`,
    `lemma1_omitted_cap_counterexample`.

## Formalization notes

- **Section 3.1, Lemma 1 (`\label{le:lemma_2}`, `eq:lengthofline`) in `arXiv:2412.00441v1`**:
  1. *Unstated $y$-intercept substitution $u = r / \sin\theta$*: Lemma 1 states the line is
     parameterized by $(\theta, r)$, whereas `paperPiecewiseLineLength` and its regime intervals use
     $u = r / \sin\theta$.
  2. *Omitted $u > R$ full-chord cap when $|\theta - \pi/2| < \Omega$*: When
     $\theta \in (\pi/2 - \Omega, \pi/2 + \Omega)$ and
     $R \max(\sin(\theta + \Omega), \sin(\theta - \Omega), \sin\theta) < r < R$ (e.g.
     $\Omega = \theta = \pi/3$, $R = 1$, $r = 9/10$; see `lemma1_omitted_cap_counterexample`),
     `eq:lengthofline` returns `0` whereas `lineSegmentLengthInSector` equals
     $2\sqrt{R^2 - r^2} > 0$.
  3. *Degenerate boundary rays*: At $u = R\cos\Omega$, $|R\cos\Omega - u| = 0$ in
     $\alpha_{\mathrm{n}}$; at $r = 0$, $\theta \in \{\Omega, \pi - \Omega\}$ lies on the open
     sector boundary ray (`lineSegmentLengthInSector = 0` vs `p₁ = R`), while $\theta \in
     (\pi, \pi + \Omega) \cup (2\pi - \Omega, 2\pi)$ gives `lineSegmentLengthInSector = R` vs
     `eq:lengthofline = 0` ($u < 0$ requirement); and at $\theta \in \{0, \pi\}$ ($r > 0$) or
     $\{\pi/2, 3\pi/2\}$, $u$ or $\tan\theta$ diverges.
  4. *Range symbol $R_{\mathrm{P}}$*: In $p_0 = R_{\mathrm{P}}$ at $(\theta, r) = (0, 0)$,
     $R_{\mathrm{P}}$ denotes $R$.
-/

public section

namespace Papers.arxiv_2412_00441

open MeasureTheory Set

section SectorChordCases

/-- Auxiliary boundary angle $\alpha_{\mathrm{n}}(u, R, \Omega) =
\arctan(R \sin \Omega / |R \cos \Omega - u|)$ from Lemma 1 (`\label{eq:lengthofline}`). -/
noncomputable def paperAlphaN (u R Ω : ℝ) : ℝ :=
  Real.arctan (R * Real.sin Ω / |R * Real.cos Ω - u|)

lemma paperAlphaN_def (u R Ω : ℝ) :
    paperAlphaN u R Ω = Real.arctan (R * Real.sin Ω / |R * Real.cos Ω - u|) := (rfl)

/-- Auxiliary angle cosine $\cos \alpha_{\mathrm{m}}(\theta, u, R) =
\frac{u}{R}\sin^2\theta + \sqrt{\frac{u^2}{R^2}(\sin^4\theta - \sin^2\theta) + \cos^2\theta}$
from Lemma 1 (`\label{eq:lengthofline}`). -/
noncomputable def paperCosAlphaM (θ u R : ℝ) : ℝ :=
  (u / R) * Real.sin θ ^ 2 +
    √((u / R) ^ 2 * (Real.sin θ ^ 4 - Real.sin θ ^ 2) + Real.cos θ ^ 2)

lemma paperCosAlphaM_def (θ u R : ℝ) :
    paperCosAlphaM θ u R = (u / R) * Real.sin θ ^ 2 +
      √((u / R) ^ 2 * (Real.sin θ ^ 4 - Real.sin θ ^ 2) + Real.cos θ ^ 2) := (rfl)

/-- Piecewise chord-length formula $l(\theta, r)$ stated in Lemma 1 (`\label{eq:lengthofline}`)
of `arXiv:2412.00441v1` with $u = r / \sin\theta$. -/
noncomputable def paperPiecewiseLineLength (θ r R Ω : ℝ) : ℝ :=
  let u := r / Real.sin θ
  let αn := paperAlphaN u R Ω
  let p1 := u * Real.tan Ω / (|Real.sin θ| + |Real.cos θ| * Real.tan Ω) +
    √(R ^ 2 - u ^ 2 * Real.sin θ ^ 2) - u * |Real.cos θ|
  let p2 := 2 * u * Real.sin θ * Real.tan Ω /
    (Real.sin θ ^ 2 - Real.cos θ ^ 2 * Real.tan Ω ^ 2)
  let p3 := 2 * √(R ^ 2 - u ^ 2 * Real.sin θ ^ 2)
  let p4 := (R * paperCosAlphaM θ u R -
    u * |Real.tan θ| / (|Real.tan θ| + Real.tan Ω)) * |1 / Real.cos θ|
  let p5 := (R * paperCosAlphaM θ u R -
    u * |Real.tan θ| / (|Real.tan θ| - Real.tan Ω)) * |1 / Real.cos θ|
  if θ = 0 ∧ r = 0 then R
  else if 0 ≤ u ∧ u ≤ R ∧ ((0 ≤ θ ∧ θ ≤ αn) ∨ (Real.pi - αn ≤ θ ∧ θ ≤ Real.pi)) then p1
  else if 0 ≤ u ∧ u ≤ R * Real.cos Ω ∧ αn ≤ θ ∧ θ ≤ Real.pi - αn then p2
  else if R * Real.cos Ω ≤ u ∧ u ≤ R ∧ αn ≤ θ ∧ θ ≤ Real.pi - αn then p3
  else if R < u ∧ u ≤ R * (Real.cos Ω + |1 / Real.tan θ| * Real.sin Ω) ∧
      0 ≤ θ ∧ θ ≤ Real.pi then p4
  else if R * (Real.cos Ω - |1 / Real.tan θ| * Real.sin Ω) ≤ u ∧ u < 0 ∧
      Real.pi < θ ∧ θ ≤ 2 * Real.pi then p5
  else 0

lemma paperPiecewiseLineLength_def (θ r R Ω : ℝ) :
    paperPiecewiseLineLength θ r R Ω =
      let u := r / Real.sin θ
      let αn := paperAlphaN u R Ω
      let p1 := u * Real.tan Ω / (|Real.sin θ| + |Real.cos θ| * Real.tan Ω) +
        √(R ^ 2 - u ^ 2 * Real.sin θ ^ 2) - u * |Real.cos θ|
      let p2 := 2 * u * Real.sin θ * Real.tan Ω /
        (Real.sin θ ^ 2 - Real.cos θ ^ 2 * Real.tan Ω ^ 2)
      let p3 := 2 * √(R ^ 2 - u ^ 2 * Real.sin θ ^ 2)
      let p4 := (R * paperCosAlphaM θ u R -
        u * |Real.tan θ| / (|Real.tan θ| + Real.tan Ω)) * |1 / Real.cos θ|
      let p5 := (R * paperCosAlphaM θ u R -
        u * |Real.tan θ| / (|Real.tan θ| - Real.tan Ω)) * |1 / Real.cos θ|
      if θ = 0 ∧ r = 0 then R
      else if 0 ≤ u ∧ u ≤ R ∧ ((0 ≤ θ ∧ θ ≤ αn) ∨ (Real.pi - αn ≤ θ ∧ θ ≤ Real.pi)) then p1
      else if 0 ≤ u ∧ u ≤ R * Real.cos Ω ∧ αn ≤ θ ∧ θ ≤ Real.pi - αn then p2
      else if R * Real.cos Ω ≤ u ∧ u ≤ R ∧ αn ≤ θ ∧ θ ≤ Real.pi - αn then p3
      else if R < u ∧ u ≤ R * (Real.cos Ω + |1 / Real.tan θ| * Real.sin Ω) ∧
          0 ≤ θ ∧ θ ≤ Real.pi then p4
      else if R * (Real.cos Ω - |1 / Real.tan θ| * Real.sin Ω) ≤ u ∧ u < 0 ∧
          Real.pi < θ ∧ θ ≤ 2 * Real.pi then p5
      else 0 := (rfl)

private lemma exactSectorChordLength_pi_sub (θ r R Ω : ℝ) :
    exactSectorChordLength (Real.pi - θ) r R Ω = exactSectorChordLength θ r R Ω := by
  simp only [exactSectorChordLength_def,
    show Real.pi - θ + Ω = Real.pi - (θ - Ω) by ring,
    show Real.pi - θ - Ω = Real.pi - (θ + Ω) by ring,
    Real.sin_pi_sub, Real.cos_pi_sub]
  by_cases hRr : R ≤ r
  · simp [hRr]
  rw [ite_eq_right hRr, ite_eq_right hRr]
  by_cases hsin : Real.sin (θ + Ω) ≤ 0 ∧ Real.sin (θ - Ω) ≤ 0
  · have hsin' : Real.sin (θ - Ω) ≤ 0 ∧ Real.sin (θ + Ω) ≤ 0 := ⟨hsin.2, hsin.1⟩
    rw [ite_eq_left hsin', ite_eq_left hsin]
  have hsin' : ¬(Real.sin (θ - Ω) ≤ 0 ∧ Real.sin (θ + Ω) ≤ 0) :=
    fun h ↦ hsin ⟨h.2, h.1⟩
  rw [ite_eq_right hsin', ite_eq_right hsin]
  by_cases hr0 : r = 0 ∧ (Real.sin (θ + Ω) = 0 ∨ Real.sin (θ - Ω) = 0)
  · have hr0' : r = 0 ∧ (Real.sin (θ - Ω) = 0 ∨ Real.sin (θ + Ω) = 0) :=
      ⟨hr0.1, hr0.2.symm⟩
    rw [ite_eq_left hr0', ite_eq_left hr0]
  have hr0' : ¬(r = 0 ∧ (Real.sin (θ - Ω) = 0 ∨ Real.sin (θ + Ω) = 0)) :=
    fun h ↦ hr0 ⟨h.1, h.2.symm⟩
  rw [ite_eq_right hr0', ite_eq_right hr0]
  have hmin_neg : ∀ c a : ℝ, min c (-a) = -max (-c) a := fun c a ↦ by
    rw [← neg_neg c, min_neg_neg, neg_neg]
  by_cases hsp : 0 < Real.sin (θ + Ω) <;> by_cases hsm : 0 < Real.sin (θ - Ω)
  · simp only [hsp, hsm, ↓reduceIte, mul_neg, neg_div, max_neg_neg]
    rw [hmin_neg]
    ring_nf
  · simp only [hsp, hsm, ↓reduceIte, mul_neg, neg_div]
    rw [hmin_neg]
    ring_nf
  · simp only [hsp, hsm, ↓reduceIte, mul_neg, neg_div, max_neg_neg]
    ring_nf
  · simp [hsp, hsm]

private lemma exactSectorChordLength_three_pi_sub (θ r R Ω : ℝ) :
    exactSectorChordLength (3 * Real.pi - θ) r R Ω = exactSectorChordLength θ r R Ω := by
  have h1 : 3 * Real.pi - θ + Ω = (Real.pi - θ + Ω) + 2 * Real.pi := by ring
  have h2 : 3 * Real.pi - θ - Ω = (Real.pi - θ - Ω) + 2 * Real.pi := by ring
  have heq : exactSectorChordLength (3 * Real.pi - θ) r R Ω =
      exactSectorChordLength (Real.pi - θ) r R Ω := by
    simp only [exactSectorChordLength_def, h1, h2, Real.sin_add_two_pi, Real.cos_add_two_pi]
  exact heq.trans (exactSectorChordLength_pi_sub θ r R Ω)

private lemma paperPiecewiseLineLength_pi_sub {θ r R Ω : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    paperPiecewiseLineLength (Real.pi - θ) r R Ω = paperPiecewiseLineLength θ r R Ω := by
  simp only [paperPiecewiseLineLength_def, Real.sin_pi_sub, Real.cos_pi_sub, Real.tan_pi_sub,
    paperCosAlphaM_def, abs_neg, div_neg, neg_sq]
  have hne1 : Real.pi - θ ≠ 0 := by linarith
  have hne2 : θ ≠ 0 := hθ0.ne'
  simp only [hne1, hne2, false_and, ↓reduceIte]
  have h1 : (0 ≤ Real.pi - θ ∧ Real.pi - θ ≤ paperAlphaN (r / Real.sin θ) R Ω) ∨
      (Real.pi - paperAlphaN (r / Real.sin θ) R Ω ≤ Real.pi - θ ∧ Real.pi - θ ≤ Real.pi) ↔
      (0 ≤ θ ∧ θ ≤ paperAlphaN (r / Real.sin θ) R Ω) ∨
      (Real.pi - paperAlphaN (r / Real.sin θ) R Ω ≤ θ ∧ θ ≤ Real.pi) := by
    rw [or_comm]; constructor <;> rintro (⟨a, b⟩ | ⟨a, b⟩) <;>
      [exact Or.inl ⟨by linarith, by linarith⟩; exact Or.inr ⟨by linarith, by linarith⟩;
       exact Or.inl ⟨by linarith, by linarith⟩; exact Or.inr ⟨by linarith, by linarith⟩]
  have h2 : paperAlphaN (r / Real.sin θ) R Ω ≤ Real.pi - θ ∧
      Real.pi - θ ≤ Real.pi - paperAlphaN (r / Real.sin θ) R Ω ↔
      paperAlphaN (r / Real.sin θ) R Ω ≤ θ ∧ θ ≤ Real.pi - paperAlphaN (r / Real.sin θ) R Ω :=
    ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have h3 : (0 ≤ Real.pi - θ ∧ Real.pi - θ ≤ Real.pi) ↔ (0 ≤ θ ∧ θ ≤ Real.pi) :=
    ⟨fun _ ↦ ⟨hθ0.le, hθπ.le⟩, fun _ ↦ ⟨by linarith, by linarith⟩⟩
  have h4 : ¬(Real.pi < Real.pi - θ) := by linarith
  have h5 : ¬(Real.pi < θ) := by linarith
  simp only [h1, h2, h3, h4, h5, false_and]

private lemma paperPiecewiseLineLength_three_pi_sub {θ r R Ω : ℝ}
    (hθπ : Real.pi < θ) (hθ2π : θ < 2 * Real.pi)
    (hR : 0 < R) (hΩ0 : 0 < Ω) (hΩ1 : Ω < Real.pi / 2) (hr : 0 < r) :
    paperPiecewiseLineLength (3 * Real.pi - θ) r R Ω = paperPiecewiseLineLength θ r R Ω := by
  have hs : Real.sin (3 * Real.pi - θ) = Real.sin θ := by
    rw [show 3 * Real.pi - θ = (Real.pi - θ) + 2 * Real.pi by ring, Real.sin_add_two_pi,
      Real.sin_pi_sub]
  have hc : Real.cos (3 * Real.pi - θ) = -Real.cos θ := by
    rw [show 3 * Real.pi - θ = (Real.pi - θ) + 2 * Real.pi by ring, Real.cos_add_two_pi,
      Real.cos_pi_sub]
  have ht : Real.tan (3 * Real.pi - θ) = -Real.tan θ := by
    rw [show 3 * Real.pi - θ = ((Real.pi - θ) + Real.pi) + Real.pi by ring,
      Real.tan_add_pi, Real.tan_add_pi, Real.tan_pi_sub]
  have hsin_neg : Real.sin θ < 0 := by
    rw [show θ = (θ - Real.pi) + Real.pi by ring, Real.sin_add_pi]
    exact neg_neg_of_pos (Real.sin_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  have hu_neg : r / Real.sin θ < 0 := div_neg_of_pos_of_neg hr hsin_neg
  have hnot_u : ¬(0 ≤ r / Real.sin θ) := hu_neg.not_ge
  have hcos_pos : 0 < Real.cos Ω := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hΩ1⟩
  have hnot_cos : ¬(R * Real.cos Ω ≤ r / Real.sin θ) := by
    linarith [mul_pos hR hcos_pos]
  have hnot_R : ¬(R < r / Real.sin θ) := by linarith
  simp only [paperPiecewiseLineLength_def, paperCosAlphaM_def, hs, hc, ht, abs_neg, div_neg,
    neg_sq]
  have hne1 : 3 * Real.pi - θ ≠ 0 := by linarith
  have hne2 : θ ≠ 0 := by linarith
  have h31 : Real.pi < 3 * Real.pi - θ ∧ 3 * Real.pi - θ ≤ 2 * Real.pi :=
    ⟨by linarith, by linarith⟩
  have h32 : Real.pi < θ ∧ θ ≤ 2 * Real.pi := ⟨hθπ, hθ2π.le⟩
  simp only [hne1, hne2, hnot_u, hnot_cos, hnot_R, h31, h32, false_and, and_true, ↓reduceIte]

private lemma paper_p1_eq {θ r R Ω : ℝ} (hθ0 : 0 < θ) (hθπ : θ ≤ Real.pi / 2)
    (hΩ0 : 0 < Ω) (hΩ1 : Ω < Real.pi / 2) :
    (r / Real.sin θ) * Real.tan Ω / (|Real.sin θ| + |Real.cos θ| * Real.tan Ω) +
        √(R ^ 2 - (r / Real.sin θ) ^ 2 * Real.sin θ ^ 2) - (r / Real.sin θ) * |Real.cos θ| =
      √(R ^ 2 - r ^ 2) - r * Real.cos (θ + Ω) / Real.sin (θ + Ω) := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo ⟨hθ0, by linarith [Real.pi_pos]⟩
  have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθπ⟩
  have hcosΩ : 0 < Real.cos Ω := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hΩ1⟩
  have htanΩ : 0 < Real.tan Ω := Real.tan_pos_of_pos_of_lt_pi_div_two hΩ0 hΩ1
  have hsin_add : 0 < Real.sin (θ + Ω) :=
    Real.sin_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hden_sum : 0 < Real.sin θ + Real.cos θ * Real.tan Ω := by positivity
  have hsq : (r / Real.sin θ) ^ 2 * Real.sin θ ^ 2 = r ^ 2 := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hsin_pos.ne')]
  have hpart : (r / Real.sin θ) * Real.tan Ω / (Real.sin θ + Real.cos θ * Real.tan Ω) -
      (r / Real.sin θ) * Real.cos θ = -(r * Real.cos (θ + Ω) / Real.sin (θ + Ω)) := by
    have h1 : (r / Real.sin θ) * Real.tan Ω / (Real.sin θ + Real.cos θ * Real.tan Ω) =
        (r * Real.sin Ω) / (Real.sin θ * Real.sin (θ + Ω)) := by
      rw [Real.tan_eq_sin_div_cos,
        div_eq_div_iff (by simpa [Real.tan_eq_sin_div_cos] using hden_sum.ne')
          (mul_ne_zero hsin_pos.ne' hsin_add.ne'), Real.sin_add]
      field_simp [hsin_pos.ne', hcosΩ.ne']
    have h2 : (r / Real.sin θ) * Real.cos θ =
        (r * Real.cos θ * Real.sin (θ + Ω)) / (Real.sin θ * Real.sin (θ + Ω)) := by
      field_simp [hsin_pos.ne', hsin_add.ne']
    rw [h1, h2, ← sub_div, neg_div',
      div_eq_div_iff (mul_ne_zero hsin_pos.ne' hsin_add.ne') hsin_add.ne',
      Real.sin_add, Real.cos_add]
    calc (r * Real.sin Ω - r * Real.cos θ * (Real.sin θ * Real.cos Ω + Real.cos θ * Real.sin Ω)) *
          (Real.sin θ * Real.cos Ω + Real.cos θ * Real.sin Ω)
        = (r * Real.sin Ω * (1 - Real.cos θ ^ 2) - r * Real.sin θ * Real.cos θ * Real.cos Ω) *
            (Real.sin θ * Real.cos Ω + Real.cos θ * Real.sin Ω) := by ring
      _ = (r * Real.sin Ω * Real.sin θ ^ 2 - r * Real.sin θ * Real.cos θ * Real.cos Ω) *
            (Real.sin θ * Real.cos Ω + Real.cos θ * Real.sin Ω) := by
          have hsin2 : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by
            linarith [Real.sin_sq_add_cos_sq θ]
          rw [hsin2]
      _ = -(r * (Real.cos θ * Real.cos Ω - Real.sin θ * Real.sin Ω)) *
            (Real.sin θ * (Real.sin θ * Real.cos Ω + Real.cos θ * Real.sin Ω)) := by ring
  rw [abs_of_pos hsin_pos, abs_of_nonneg hcos_nn, hsq]
  linarith [hpart]

private lemma paper_p2_eq {θ r Ω : ℝ} (hθ0 : 0 < θ) (hθπ : θ ≤ Real.pi / 2)
    (hΩ0 : 0 < Ω) (hΩ1 : Ω < Real.pi / 2) (hsm : 0 < Real.sin (θ - Ω)) :
    2 * (r / Real.sin θ) * Real.sin θ * Real.tan Ω /
        (Real.sin θ ^ 2 - Real.cos θ ^ 2 * Real.tan Ω ^ 2) =
      r * Real.cos (θ - Ω) / Real.sin (θ - Ω) - r * Real.cos (θ + Ω) / Real.sin (θ + Ω) := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo ⟨hθ0, by linarith [Real.pi_pos]⟩
  have hcosΩ : 0 < Real.cos Ω := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hΩ1⟩
  have hsin_add : 0 < Real.sin (θ + Ω) := Real.sin_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hden_eq : (Real.sin θ ^ 2 - Real.cos θ ^ 2 * Real.tan Ω ^ 2) * Real.cos Ω ^ 2 =
      Real.sin (θ - Ω) * Real.sin (θ + Ω) := by
    rw [Real.tan_eq_sin_div_cos, div_pow, sub_mul, mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero 2 hcosΩ.ne'), Real.sin_sub, Real.sin_add]
    ring
  have hden_ne : Real.sin θ ^ 2 - Real.cos θ ^ 2 * Real.tan Ω ^ 2 ≠ 0 := by
    intro h; rw [h, zero_mul] at hden_eq
    exact mul_ne_zero hsm.ne' hsin_add.ne' hden_eq.symm
  have hnum_eq : r * Real.cos (θ - Ω) * Real.sin (θ + Ω) -
      r * Real.cos (θ + Ω) * Real.sin (θ - Ω) =
      2 * r * Real.sin Ω * Real.cos Ω := by
    rw [Real.cos_sub, Real.cos_add, Real.sin_sub, Real.sin_add]
    calc (r * (Real.cos θ * Real.cos Ω + Real.sin θ * Real.sin Ω) *
            (Real.sin θ * Real.cos Ω + Real.cos θ * Real.sin Ω) -
          r * (Real.cos θ * Real.cos Ω - Real.sin θ * Real.sin Ω) *
            (Real.sin θ * Real.cos Ω - Real.cos θ * Real.sin Ω))
        = 2 * r * Real.sin Ω * Real.cos Ω * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      _ = 2 * r * Real.sin Ω * Real.cos Ω := by rw [Real.sin_sq_add_cos_sq, mul_one]
  rw [div_sub_div _ _ hsm.ne' hsin_add.ne',
    div_eq_div_iff hden_ne (mul_ne_zero hsm.ne' hsin_add.ne'),
    ← hden_eq, mul_comm (Real.sin (θ - Ω)) (r * Real.cos (θ + Ω)), hnum_eq,
    Real.tan_eq_sin_div_cos]
  field_simp [hsin_pos.ne', hcosΩ.ne']

private lemma R_mul_paperCosAlphaM_eq {θ r R : ℝ} (hR : 0 < R) (hr : 0 ≤ r) (hrR : r ≤ R)
    (hsin : Real.sin θ ≠ 0) :
    R * paperCosAlphaM θ (r / Real.sin θ) R =
      (r / Real.sin θ) * Real.sin θ ^ 2 + |Real.cos θ| * √(R ^ 2 - r ^ 2) := by
  rw [paperCosAlphaM_def, mul_add, ← mul_assoc, mul_div_cancel₀ _ hR.ne']
  congr 1
  have hsq : ((r / Real.sin θ) / R) ^ 2 * (Real.sin θ ^ 4 - Real.sin θ ^ 2) + Real.cos θ ^ 2 =
      (|Real.cos θ| * √(R ^ 2 - r ^ 2) / R) ^ 2 := by
    have hc2 : √(R ^ 2 - r ^ 2) ^ 2 = R ^ 2 - r ^ 2 := Real.sq_sqrt (by nlinarith)
    have h4 : Real.sin θ ^ 4 - Real.sin θ ^ 2 = -Real.sin θ ^ 2 * Real.cos θ ^ 2 := by
      have hcos2 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq θ]
      rw [hcos2]; ring
    rw [h4, div_pow, div_pow, div_pow, mul_pow, sq_abs, hc2]
    field_simp [hsin, hR.ne']
    ring
  rw [hsq, Real.sqrt_sq (by positivity), mul_div_cancel₀ _ hR.ne']

private lemma paper_p4_eq {θ r R Ω : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi / 2)
    (hΩ0 : 0 < Ω) (hΩ1 : Ω < Real.pi / 2) (hR : 0 < R) (hr : 0 ≤ r) (hrR : r ≤ R) :
    (R * paperCosAlphaM θ (r / Real.sin θ) R -
        (r / Real.sin θ) * |Real.tan θ| / (|Real.tan θ| + Real.tan Ω)) * |1 / Real.cos θ| =
      √(R ^ 2 - r ^ 2) - r * Real.cos (θ + Ω) / Real.sin (θ + Ω) := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo ⟨hθ0, by linarith [Real.pi_pos]⟩
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθπ⟩
  have hcosΩ : 0 < Real.cos Ω := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hΩ1⟩
  have htan_pos : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ0 hθπ
  have htanΩ : 0 < Real.tan Ω := Real.tan_pos_of_pos_of_lt_pi_div_two hΩ0 hΩ1
  have hsin_add : 0 < Real.sin (θ + Ω) := Real.sin_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hden_add : Real.sin θ * Real.cos Ω + Real.cos θ * Real.sin Ω ≠ 0 := by
    rw [← Real.sin_add]; exact hsin_add.ne'
  have hden_tan : Real.sin θ / Real.cos θ + Real.sin Ω / Real.cos Ω ≠ 0 := by
    simpa [Real.tan_eq_sin_div_cos] using (add_pos htan_pos htanΩ).ne'
  have h1 : (r / Real.sin θ) * (Real.sin θ / Real.cos θ) /
      (Real.sin θ / Real.cos θ + Real.sin Ω / Real.cos Ω) =
      (r * Real.cos Ω) / Real.sin (θ + Ω) := by
    rw [div_eq_div_iff hden_tan hsin_add.ne', Real.sin_add]
    field_simp [hsin_pos.ne', hcos_pos.ne', hcosΩ.ne']
  rw [R_mul_paperCosAlphaM_eq hR hr hrR hsin_pos.ne', abs_of_pos hcos_pos, abs_of_pos htan_pos,
    abs_of_pos (one_div_pos.mpr hcos_pos), Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, h1]
  have h2 : ((r / Real.sin θ) * Real.sin θ ^ 2 + Real.cos θ * √(R ^ 2 - r ^ 2) -
      r * Real.cos Ω / Real.sin (θ + Ω)) * (1 / Real.cos θ) =
      √(R ^ 2 - r ^ 2) +
        (r * Real.sin θ * Real.sin (θ + Ω) - r * Real.cos Ω) /
          (Real.cos θ * Real.sin (θ + Ω)) := by
    field_simp [hsin_pos.ne', hcos_pos.ne', hsin_add.ne']; ring
  have h3 : (r * Real.sin θ * Real.sin (θ + Ω) - r * Real.cos Ω) /
      (Real.cos θ * Real.sin (θ + Ω)) = -(r * Real.cos (θ + Ω) / Real.sin (θ + Ω)) := by
    rw [neg_div', div_eq_div_iff (mul_ne_zero hcos_pos.ne' hsin_add.ne') hsin_add.ne',
      Real.sin_add, Real.cos_add]
    calc (r * Real.sin θ * (Real.sin θ * Real.cos Ω + Real.cos θ * Real.sin Ω) - r * Real.cos Ω) *
          (Real.sin θ * Real.cos Ω + Real.cos θ * Real.sin Ω)
        = (r * Real.cos Ω * -(1 - Real.sin θ ^ 2) + r * Real.sin θ * Real.cos θ * Real.sin Ω) *
            (Real.sin θ * Real.cos Ω + Real.cos θ * Real.sin Ω) := by ring
      _ = (r * Real.cos Ω * -Real.cos θ ^ 2 + r * Real.sin θ * Real.cos θ * Real.sin Ω) *
            (Real.sin θ * Real.cos Ω + Real.cos θ * Real.sin Ω) := by
          have hcos2 : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by
            linarith [Real.sin_sq_add_cos_sq θ]
          rw [show -(1 - Real.sin θ ^ 2) = -Real.cos θ ^ 2 by linarith]
      _ = -(r * (Real.cos θ * Real.cos Ω - Real.sin θ * Real.sin Ω)) *
            (Real.cos θ * (Real.sin θ * Real.cos Ω + Real.cos θ * Real.sin Ω)) := by ring
  rw [h2, h3]; ring

private lemma paper_p5_eq {θ r R Ω : ℝ} (hθπ : Real.pi < θ) (hθ3π : θ < 3 * Real.pi / 2)
    (hΩ0 : 0 < Ω) (hΩ1 : Ω < Real.pi / 2) (hR : 0 < R) (hr : 0 ≤ r) (hrR : r ≤ R)
    (hsm : 0 < Real.sin (θ - Ω)) :
    (R * paperCosAlphaM θ (r / Real.sin θ) R -
        (r / Real.sin θ) * |Real.tan θ| / (|Real.tan θ| - Real.tan Ω)) * |1 / Real.cos θ| =
      r * Real.cos (θ - Ω) / Real.sin (θ - Ω) - (-√(R ^ 2 - r ^ 2)) := by
  have hsin_neg : Real.sin θ < 0 := by
    rw [show θ = (θ - Real.pi) + Real.pi by ring, Real.sin_add_pi]
    exact neg_neg_of_pos (Real.sin_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  have hcos_neg : Real.cos θ < 0 := by
    rw [show θ = (θ - Real.pi) + Real.pi by ring, Real.cos_add_pi]
    exact neg_neg_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩)
  have hcosΩ : 0 < Real.cos Ω := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hΩ1⟩
  have htan_pos : 0 < Real.tan θ := by
    rw [Real.tan_eq_sin_div_cos]; exact div_pos_of_neg_of_neg hsin_neg hcos_neg
  have hden : Real.sin θ * Real.cos Ω - Real.cos θ * Real.sin Ω ≠ 0 := by
    rw [← Real.sin_sub]; exact hsm.ne'
  have hden_tan : Real.sin θ / Real.cos θ - Real.sin Ω / Real.cos Ω ≠ 0 := by
    intro h
    have hmul : (Real.sin θ / Real.cos θ - Real.sin Ω / Real.cos Ω) *
        (Real.cos θ * Real.cos Ω) = Real.sin θ * Real.cos Ω - Real.cos θ * Real.sin Ω := by
      field_simp [hcos_neg.ne, hcosΩ.ne']
    rw [h, zero_mul] at hmul
    exact hden hmul.symm
  have h1 : (r / Real.sin θ) * (Real.sin θ / Real.cos θ) /
      (Real.sin θ / Real.cos θ - Real.sin Ω / Real.cos Ω) =
      (r * Real.cos Ω) / Real.sin (θ - Ω) := by
    rw [div_eq_div_iff hden_tan hsm.ne', Real.sin_sub]
    field_simp [hsin_neg.ne, hcos_neg.ne, hcosΩ.ne']
  rw [R_mul_paperCosAlphaM_eq hR hr hrR hsin_neg.ne, abs_of_neg hcos_neg, abs_of_pos htan_pos,
    abs_of_neg (one_div_neg.mpr hcos_neg), Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, h1]
  have h2 : ((r / Real.sin θ) * Real.sin θ ^ 2 + -Real.cos θ * √(R ^ 2 - r ^ 2) -
      r * Real.cos Ω / Real.sin (θ - Ω)) * -(1 / Real.cos θ) =
      (r * Real.cos Ω - r * Real.sin θ * Real.sin (θ - Ω)) / (Real.cos θ * Real.sin (θ - Ω)) +
        √(R ^ 2 - r ^ 2) := by
    field_simp [hsin_neg.ne, hcos_neg.ne, hsm.ne']; ring
  have h3 : (r * Real.cos Ω - r * Real.sin θ * Real.sin (θ - Ω)) /
      (Real.cos θ * Real.sin (θ - Ω)) = r * Real.cos (θ - Ω) / Real.sin (θ - Ω) := by
    rw [div_eq_div_iff (mul_ne_zero hcos_neg.ne hsm.ne') hsm.ne', Real.sin_sub, Real.cos_sub]
    calc (r * Real.cos Ω - r * Real.sin θ * (Real.sin θ * Real.cos Ω - Real.cos θ * Real.sin Ω)) *
          (Real.sin θ * Real.cos Ω - Real.cos θ * Real.sin Ω)
        = (r * Real.cos Ω * (1 - Real.sin θ ^ 2) + r * Real.sin θ * Real.cos θ * Real.sin Ω) *
            (Real.sin θ * Real.cos Ω - Real.cos θ * Real.sin Ω) := by ring
      _ = (r * Real.cos Ω * Real.cos θ ^ 2 + r * Real.sin θ * Real.cos θ * Real.sin Ω) *
            (Real.sin θ * Real.cos Ω - Real.cos θ * Real.sin Ω) := by
          have hcos2 : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by
            linarith [Real.sin_sq_add_cos_sq θ]
          rw [hcos2]
      _ = r * (Real.cos θ * Real.cos Ω + Real.sin θ * Real.sin Ω) *
            (Real.cos θ * (Real.sin θ * Real.cos Ω - Real.cos θ * Real.sin Ω)) := by ring
  rw [h2, h3]; ring

private lemma abs_cot_mul_le_sqrt {r R φ : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R)
    (hsin : 0 < Real.sin φ) (hle : r ≤ R * Real.sin φ) :
    |r * Real.cos φ / Real.sin φ| ≤ √(R ^ 2 - r ^ 2) := by
  have hc_nn : 0 ≤ √(R ^ 2 - r ^ 2) := Real.sqrt_nonneg _
  apply abs_le.mpr (abs_le_of_sq_le_sq' _ hc_nn)
  rw [div_pow, mul_pow, Real.sq_sqrt (by nlinarith), div_le_iff₀ (sq_pos_of_pos hsin)]
  have hsq : r ^ 2 ≤ (R * Real.sin φ) ^ 2 := by nlinarith
  nlinarith [Real.sin_sq_add_cos_sq φ]

private lemma gt_sqrt_of_gt_sin {r R φ : ℝ} (hR : 0 < R) (hrR : r < R)
    (hsin : 0 < Real.sin φ) (hcos : 0 < Real.cos φ) (hgt : R * Real.sin φ < r) :
    √(R ^ 2 - r ^ 2) < r * Real.cos φ / Real.sin φ := by
  have hr_pos : 0 < r := (mul_pos hR hsin).trans hgt
  have hpos : 0 < r * Real.cos φ / Real.sin φ := div_pos (mul_pos hr_pos hcos) hsin
  have hsq : (√(R ^ 2 - r ^ 2)) ^ 2 < (r * Real.cos φ / Real.sin φ) ^ 2 := by
    rw [Real.sq_sqrt (by nlinarith), div_pow, mul_pow, lt_div_iff₀ (sq_pos_of_pos hsin)]
    have h1 : (R * Real.sin φ) ^ 2 < r ^ 2 :=
      sq_lt_sq' (by linarith [mul_pos hR hsin]) hgt
    nlinarith [Real.sin_sq_add_cos_sq φ]
  exact (abs_lt_of_sq_lt_sq' hsq hpos.le).2

private lemma lt_neg_sqrt_of_gt_sin {r R φ : ℝ} (hR : 0 < R) (hrR : r < R)
    (hsin : 0 < Real.sin φ) (hcos : Real.cos φ < 0) (hgt : R * Real.sin φ < r) :
    r * Real.cos φ / Real.sin φ < -√(R ^ 2 - r ^ 2) := by
  have hr_pos : 0 < r := (mul_pos hR hsin).trans hgt
  have hneg : r * Real.cos φ / Real.sin φ < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hr_pos hcos) hsin
  have hsq : (√(R ^ 2 - r ^ 2)) ^ 2 < (-(r * Real.cos φ / Real.sin φ)) ^ 2 := by
    rw [Real.sq_sqrt (by nlinarith), neg_sq, div_pow, mul_pow, lt_div_iff₀ (sq_pos_of_pos hsin)]
    have h1 : (R * Real.sin φ) ^ 2 < r ^ 2 :=
      sq_lt_sq' (by linarith [mul_pos hR hsin]) hgt
    nlinarith [Real.sin_sq_add_cos_sq φ]
  have hlt := (abs_lt_of_sq_lt_sq' hsq (neg_pos.mpr hneg).le).2
  linarith

private lemma cos_lt_one_of_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < Real.pi / 2) :
    Real.cos x < 1 := by
  rw [← Real.cos_zero]
  exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hx0.le, by linarith⟩ hx0

private lemma sin_lt_one_of_Ioo_pi_div_two {x : ℝ} (hx0 : 0 < x) (hx1 : x < Real.pi / 2) :
    Real.sin x < 1 := by
  rw [← Real.cos_pi_div_two_sub]
  exact cos_lt_one_of_Ioo (by linarith) (by linarith)

private lemma exactSectorChordLength_eq_paper_Ioc_zero_pi_div_two {θ r R Ω : ℝ}
    (hΩ0 : 0 < Ω) (hΩ1 : Ω < Real.pi / 2) (hR : 0 < R) (hr : 0 ≤ r)
    (hθ0 : 0 < θ) (hθπ : θ ≤ Real.pi / 2) (hu_ne : r / Real.sin θ ≠ R * Real.cos Ω)
    (hr0_Ω : ¬(r = 0 ∧ θ = Ω))
    (hcap : ¬(r < R ∧ R < r / Real.sin θ ∧
      R * (Real.cos Ω + |1 / Real.tan θ| * Real.sin Ω) < r / Real.sin θ)) :
    exactSectorChordLength θ r R Ω = paperPiecewiseLineLength θ r R Ω := by
  set u : ℝ := r / Real.sin θ
  set αn : ℝ := paperAlphaN u R Ω
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo ⟨hθ0, by linarith [Real.pi_pos]⟩
  have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθπ⟩
  have hu_nn : 0 ≤ u := div_nonneg hr hsin_pos.le
  have hsin_add : 0 < Real.sin (θ + Ω) := Real.sin_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcosΩ : 0 < Real.cos Ω := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hΩ1⟩
  have hsinΩ : 0 < Real.sin Ω := Real.sin_pos_of_mem_Ioo ⟨hΩ0, by linarith [Real.pi_pos]⟩
  have hαn_pos : 0 < αn := Real.arctan_pos.mpr
    (div_pos (mul_pos hR hsinΩ) (abs_pos.mpr (sub_ne_zero.mpr hu_ne.symm)))
  have hαn_lt : αn < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hr_eq : r = u * Real.sin θ := (div_mul_cancel₀ r hsin_pos.ne').symm
  have hpi_not : ¬(Real.pi < θ) := by linarith
  have hne0 : θ ≠ 0 := hθ0.ne'
  rw [paperPiecewiseLineLength_def]
  simp only [hne0, false_and, ↓reduceIte, hpi_not]
  by_cases hu_cos : u < R * Real.cos Ω
  · have huR : u ≤ R := hu_cos.le.trans (mul_le_of_le_one_right hR.le (Real.cos_le_one Ω))
    have hrR : r < R := by
      calc r = u * Real.sin θ := hr_eq
        _ ≤ (R * Real.cos Ω) * 1 :=
            mul_le_mul hu_cos.le (Real.sin_le_one θ) hsin_pos.le (mul_pos hR hcosΩ).le
        _ = R * Real.cos Ω := mul_one _
        _ < R * 1 := mul_lt_mul_of_pos_left (cos_lt_one_of_Ioo hΩ0 hΩ1) hR
        _ = R := mul_one _
    have hr_sin_add : r < R * Real.sin (θ + Ω) := by
      rw [hr_eq, Real.sin_add]
      nlinarith [mul_nonneg (mul_nonneg hR.le hsinΩ.le) hcos_nn]
    have htan_αn : Real.tan αn = R * Real.sin Ω / (R * Real.cos Ω - u) := by
      dsimp [αn, paperAlphaN]; rw [Real.tan_arctan, abs_of_pos (sub_pos.mpr hu_cos)]
    by_cases hθα : θ ≤ αn
    · have hθπ' : θ < Real.pi / 2 := hθα.trans_lt hαn_lt
      have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθπ'⟩
      have htan_le : Real.tan θ ≤ Real.tan αn :=
        Real.strictMonoOn_tan.monotoneOn ⟨by linarith [Real.pi_pos], hθπ'⟩
          ⟨by linarith [Real.pi_pos], hαn_lt⟩ hθα
      rw [htan_αn, Real.tan_eq_sin_div_cos, div_le_div_iff₀ hcos_pos (sub_pos.mpr hu_cos)]
        at htan_le
      have hr_sin_sub : R * Real.sin (θ - Ω) ≤ r := by
        rw [hr_eq, Real.sin_sub]; linarith
      have hr0_not : ¬(r = 0 ∧ (Real.sin (θ + Ω) = 0 ∨ Real.sin (θ - Ω) = 0)) := by
        rintro ⟨rfl, hsp0 | hsm0⟩
        · exact hsin_add.ne' hsp0
        · have hθ_eq : θ = Ω := by
            by_contra hne_Ω
            rcases lt_or_gt_of_ne hne_Ω with hlt_Ω | hgt_Ω
            · have hneg : Real.sin (θ - Ω) < 0 := by
                rw [← neg_neg (θ - Ω), Real.sin_neg, neg_lt_zero]
                exact Real.sin_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_pos]⟩
              exact hneg.ne hsm0
            · have hpos : 0 < Real.sin (θ - Ω) :=
                Real.sin_pos_of_mem_Ioo ⟨sub_pos.mpr hgt_Ω, by linarith⟩
              exact hpos.ne' hsm0
          exact hr0_Ω ⟨rfl, hθ_eq⟩
      have hlo_eq : max (-√(R ^ 2 - r ^ 2)) (r * Real.cos (θ + Ω) / Real.sin (θ + Ω)) =
          r * Real.cos (θ + Ω) / Real.sin (θ + Ω) :=
        max_eq_right (abs_le.mp (abs_cot_mul_le_sqrt hr hrR.le hsin_add hr_sin_add.le)).1
      have hhi_eq : (if 0 < Real.sin (θ - Ω)
          then min (√(R ^ 2 - r ^ 2)) (r * Real.cos (θ - Ω) / Real.sin (θ - Ω))
          else √(R ^ 2 - r ^ 2)) = √(R ^ 2 - r ^ 2) := by
        split_ifs with hsm
        · have hθΩ : θ - Ω < Real.pi / 2 := by linarith
          have hcos_sub : 0 < Real.cos (θ - Ω) :=
            Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθΩ⟩
          rcases eq_or_lt_of_le hr_sin_sub with hreq | hrgt
          · rw [← hreq, mul_right_comm R (Real.sin (θ - Ω)) (Real.cos (θ - Ω)),
              mul_div_cancel_right₀ _ hsm.ne']
            have hsq :
                (√(R ^ 2 - (R * Real.sin (θ - Ω)) ^ 2)) ^ 2 ≤ (R * Real.cos (θ - Ω)) ^ 2 := by
              have heq : R ^ 2 - (R * Real.sin (θ - Ω)) ^ 2 = (R * Real.cos (θ - Ω)) ^ 2 := by
                rw [show R ^ 2 = R ^ 2 * (Real.sin (θ - Ω) ^ 2 + Real.cos (θ - Ω) ^ 2) by
                  rw [Real.sin_sq_add_cos_sq, mul_one]]
                ring
              rw [Real.sq_sqrt (heq ▸ sq_nonneg _)]
              exact heq.le
            exact min_eq_left (abs_le_of_sq_le_sq' hsq (mul_pos hR hcos_sub).le).2
          · exact min_eq_left (gt_sqrt_of_gt_sin hR hrR hsm hcos_sub hrgt).le
        · rfl
      have hle_diff : r * Real.cos (θ + Ω) / Real.sin (θ + Ω) ≤ √(R ^ 2 - r ^ 2) :=
        (abs_le.mp (abs_cot_mul_le_sqrt hr hrR.le hsin_add hr_sin_add.le)).2
      rw [exactSectorChordLength_def, ite_eq_right hrR.not_ge,
        ite_eq_right (fun h ↦ hsin_add.not_ge h.1), ite_eq_right hr0_not]
      dsimp only
      rw [ite_eq_left hsin_add, hlo_eq, hhi_eq, max_eq_left (sub_nonneg.mpr hle_diff)]
      rw [ite_eq_left ⟨hu_nn, huR, Or.inl ⟨hθ0.le, hθα⟩⟩]
      exact (paper_p1_eq hθ0 hθπ hΩ0 hΩ1).symm
    · have hαθ : αn < θ := not_le.mp hθα
      have hr_sin_sub : r < R * Real.sin (θ - Ω) := by
        rcases eq_or_lt_of_le hθπ with rfl | hθπ'
        · rw [Real.sin_pi_div_two] at hr_eq
          rw [Real.sin_pi_div_two_sub]; linarith
        · have hcos_pos : 0 < Real.cos θ :=
            Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθπ'⟩
          have htan_lt : Real.tan αn < Real.tan θ :=
            Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], hαn_lt⟩
              ⟨by linarith [Real.pi_pos], hθπ'⟩ hαθ
          rw [htan_αn, Real.tan_eq_sin_div_cos, div_lt_div_iff₀ (sub_pos.mpr hu_cos) hcos_pos]
            at htan_lt
          rw [hr_eq, Real.sin_sub]; linarith
      have hsm : 0 < Real.sin (θ - Ω) := pos_of_mul_pos_right (hr.trans_lt hr_sin_sub) hR.le
      have hlo_eq : max (-√(R ^ 2 - r ^ 2)) (r * Real.cos (θ + Ω) / Real.sin (θ + Ω)) =
          r * Real.cos (θ + Ω) / Real.sin (θ + Ω) :=
        max_eq_right (abs_le.mp (abs_cot_mul_le_sqrt hr hrR.le hsin_add hr_sin_add.le)).1
      have hhi_eq : min (√(R ^ 2 - r ^ 2)) (r * Real.cos (θ - Ω) / Real.sin (θ - Ω)) =
          r * Real.cos (θ - Ω) / Real.sin (θ - Ω) :=
        min_eq_right (abs_le.mp (abs_cot_mul_le_sqrt hr hrR.le hsm hr_sin_sub.le)).2
      have hsub_nn : 0 ≤ r * Real.cos (θ - Ω) / Real.sin (θ - Ω) -
          r * Real.cos (θ + Ω) / Real.sin (θ + Ω) := by
        rw [← paper_p2_eq hθ0 hθπ hΩ0 hΩ1 hsm]
        have hden_pos : 0 < Real.sin θ ^ 2 - Real.cos θ ^ 2 * Real.tan Ω ^ 2 := by
          have hden_eq : (Real.sin θ ^ 2 - Real.cos θ ^ 2 * Real.tan Ω ^ 2) * Real.cos Ω ^ 2 =
              Real.sin (θ - Ω) * Real.sin (θ + Ω) := by
            rw [Real.tan_eq_sin_div_cos, div_pow, sub_mul, mul_assoc,
              div_mul_cancel₀ _ (pow_ne_zero 2 hcosΩ.ne'), Real.sin_sub, Real.sin_add]
            ring
          exact pos_of_mul_pos_left (hden_eq ▸ mul_pos hsm hsin_add) (sq_nonneg _)
        exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hu_nn) hsin_pos.le)
          (Real.tan_pos_of_pos_of_lt_pi_div_two hΩ0 hΩ1).le) hden_pos.le
      have hr0_not : ¬(r = 0 ∧ (Real.sin (θ + Ω) = 0 ∨ Real.sin (θ - Ω) = 0)) :=
        fun h ↦ h.2.elim hsin_add.ne' hsm.ne'
      rw [exactSectorChordLength_def, ite_eq_right hrR.not_ge,
        ite_eq_right (fun h ↦ hsin_add.not_ge h.1), ite_eq_right hr0_not]
      dsimp only
      rw [ite_eq_left hsin_add, ite_eq_left hsm, hlo_eq, hhi_eq, max_eq_left hsub_nn]
      have hcond1 : ¬(0 ≤ u ∧ u ≤ R ∧ ((0 ≤ θ ∧ θ ≤ αn) ∨ (Real.pi - αn ≤ θ ∧ θ ≤ Real.pi))) := by
        rintro ⟨_, _, h1 | h2⟩ <;> linarith
      have hcond2 : 0 ≤ u ∧ u ≤ R * Real.cos Ω ∧ αn ≤ θ ∧ θ ≤ Real.pi - αn :=
        ⟨hu_nn, hu_cos.le, hαθ.le, by linarith⟩
      rw [ite_eq_right hcond1, ite_eq_left hcond2]
      exact (paper_p2_eq hθ0 hθπ hΩ0 hΩ1 hsm).symm
  · have hcos_u : R * Real.cos Ω < u := lt_of_le_of_ne (not_lt.mp hu_cos) hu_ne.symm
    have hr_pos : 0 < r := by
      have hu_pos : 0 < u := (mul_pos hR hcosΩ).trans hcos_u
      rw [hr_eq]; exact mul_pos hu_pos hsin_pos
    have htan_αn : Real.tan αn = R * Real.sin Ω / (u - R * Real.cos Ω) := by
      dsimp [αn, paperAlphaN]; rw [Real.tan_arctan, abs_of_neg (sub_neg.mpr hcos_u), neg_sub]
    have hr_sin_sub : R * Real.sin (θ - Ω) < r := by
      rw [hr_eq, Real.sin_sub]
      nlinarith [mul_nonneg (mul_nonneg hR.le hsinΩ.le) hcos_nn]
    by_cases huR : u ≤ R
    · have hrR_le : r ≤ R := by
        rw [hr_eq]
        calc u * Real.sin θ ≤ R * 1 := mul_le_mul huR (Real.sin_le_one θ) hsin_pos.le hR.le
          _ = R := mul_one R
      by_cases hθα : θ ≤ αn
      · have hθπ' : θ < Real.pi / 2 := hθα.trans_lt hαn_lt
        have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθπ'⟩
        have hrR : r < R := by
          rw [hr_eq]
          calc u * Real.sin θ ≤ R * Real.sin θ := mul_le_mul_of_nonneg_right huR hsin_pos.le
            _ < R * 1 := mul_lt_mul_of_pos_left (sin_lt_one_of_Ioo_pi_div_two hθ0 hθπ') hR
            _ = R := mul_one R
        have htan_le : Real.tan θ ≤ Real.tan αn :=
          Real.strictMonoOn_tan.monotoneOn ⟨by linarith [Real.pi_pos], hθπ'⟩
            ⟨by linarith [Real.pi_pos], hαn_lt⟩ hθα
        rw [htan_αn, Real.tan_eq_sin_div_cos, div_le_div_iff₀ hcos_pos (sub_pos.mpr hcos_u)]
          at htan_le
        have hr_sin_add : r ≤ R * Real.sin (θ + Ω) := by rw [hr_eq, Real.sin_add]; linarith
        have hlo_eq : max (-√(R ^ 2 - r ^ 2)) (r * Real.cos (θ + Ω) / Real.sin (θ + Ω)) =
            r * Real.cos (θ + Ω) / Real.sin (θ + Ω) :=
          max_eq_right (abs_le.mp (abs_cot_mul_le_sqrt hr hrR.le hsin_add hr_sin_add)).1
        have hhi_eq : (if 0 < Real.sin (θ - Ω)
            then min (√(R ^ 2 - r ^ 2)) (r * Real.cos (θ - Ω) / Real.sin (θ - Ω))
            else √(R ^ 2 - r ^ 2)) = √(R ^ 2 - r ^ 2) := by
          split_ifs with hsm
          · have hcos_sub : 0 < Real.cos (θ - Ω) :=
              Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
            exact min_eq_left (gt_sqrt_of_gt_sin hR hrR hsm hcos_sub hr_sin_sub).le
          · rfl
        have hle_diff : r * Real.cos (θ + Ω) / Real.sin (θ + Ω) ≤ √(R ^ 2 - r ^ 2) :=
          (abs_le.mp (abs_cot_mul_le_sqrt hr hrR.le hsin_add hr_sin_add)).2
        rw [exactSectorChordLength_def, ite_eq_right hrR.not_ge,
          ite_eq_right (fun h ↦ hsin_add.not_ge h.1), ite_eq_right (fun h ↦ hr_pos.ne' h.1)]
        dsimp only
        rw [ite_eq_left hsin_add, hlo_eq, hhi_eq, max_eq_left (sub_nonneg.mpr hle_diff)]
        rw [ite_eq_left ⟨hu_nn, huR, Or.inl ⟨hθ0.le, hθα⟩⟩]
        exact (paper_p1_eq hθ0 hθπ hΩ0 hΩ1).symm
      · have hαθ : αn < θ := not_le.mp hθα
        have hcond1 : ¬(0 ≤ u ∧ u ≤ R ∧ ((0 ≤ θ ∧ θ ≤ αn) ∨ (Real.pi - αn ≤ θ ∧ θ ≤ Real.pi))) :=
          by rintro ⟨_, _, h1 | h2⟩ <;> linarith
        have hcond2 : ¬(0 ≤ u ∧ u ≤ R * Real.cos Ω ∧ αn ≤ θ ∧ θ ≤ Real.pi - αn) := by
          rintro ⟨_, hle, _⟩; linarith
        have hcond3 : R * Real.cos Ω ≤ u ∧ u ≤ R ∧ αn ≤ θ ∧ θ ≤ Real.pi - αn :=
          ⟨hcos_u.le, huR, hαθ.le, by linarith⟩
        rw [ite_eq_right hcond1, ite_eq_right hcond2, ite_eq_left hcond3]
        rw [show (r / Real.sin θ) ^ 2 * Real.sin θ ^ 2 = r ^ 2 by field_simp]
        rcases eq_or_lt_of_le hrR_le with rfl | hrR
        · rw [exactSectorChordLength_def, ite_eq_left le_rfl, sub_self, Real.sqrt_zero, mul_zero]
        · have hr_sin_add : R * Real.sin (θ + Ω) < r := by
            rcases eq_or_lt_of_le hθπ with rfl | hθπ'
            · rw [Real.sin_pi_div_two] at hr_eq
              rw [show Real.pi / 2 + Ω = Ω + Real.pi / 2 by ring, Real.sin_add_pi_div_two]
              linarith
            · have hcos_pos : 0 < Real.cos θ :=
                Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθπ'⟩
              have htan_lt : Real.tan αn < Real.tan θ :=
                Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], hαn_lt⟩
                  ⟨by linarith [Real.pi_pos], hθπ'⟩ hαθ
              rw [htan_αn, Real.tan_eq_sin_div_cos, div_lt_div_iff₀ (sub_pos.mpr hcos_u) hcos_pos]
                at htan_lt
              rw [hr_eq, Real.sin_add]; linarith
          have hpi_lt_add : Real.pi / 2 < θ + Ω := by
            by_contra hle
            rw [not_lt] at hle
            have hsin_lt : Real.sin θ < Real.sin (θ + Ω) :=
              Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], hθπ⟩
                ⟨by linarith [Real.pi_pos], hle⟩ (by linarith)
            nlinarith [mul_le_mul huR hsin_lt.le hsin_pos.le hR.le]
          have hcos_add : Real.cos (θ + Ω) < 0 :=
            Real.cos_neg_of_pi_div_two_lt_of_lt hpi_lt_add (by linarith)
          have hlo_eq : max (-√(R ^ 2 - r ^ 2)) (r * Real.cos (θ + Ω) / Real.sin (θ + Ω)) =
              -√(R ^ 2 - r ^ 2) :=
            max_eq_left (lt_neg_sqrt_of_gt_sin hR hrR hsin_add hcos_add hr_sin_add).le
          have hhi_eq : (if 0 < Real.sin (θ - Ω)
              then min (√(R ^ 2 - r ^ 2)) (r * Real.cos (θ - Ω) / Real.sin (θ - Ω))
              else √(R ^ 2 - r ^ 2)) = √(R ^ 2 - r ^ 2) := by
            split_ifs with hsm
            · have hcos_sub : 0 < Real.cos (θ - Ω) :=
                Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
              exact min_eq_left (gt_sqrt_of_gt_sin hR hrR hsm hcos_sub hr_sin_sub).le
            · rfl
          rw [exactSectorChordLength_def, ite_eq_right hrR.not_ge,
            ite_eq_right (fun h ↦ hsin_add.not_ge h.1), ite_eq_right (fun h ↦ hr_pos.ne' h.1)]
          dsimp only
          rw [ite_eq_left hsin_add, hlo_eq, hhi_eq, sub_neg_eq_add, ← two_mul,
            max_eq_left (by positivity)]
    · have hRu : R < u := not_le.mp huR
      have hcond1 : ¬(0 ≤ u ∧ u ≤ R ∧ ((0 ≤ θ ∧ θ ≤ αn) ∨ (Real.pi - αn ≤ θ ∧ θ ≤ Real.pi))) := by
        rintro ⟨_, hle, _⟩; linarith
      have hcond2 : ¬(0 ≤ u ∧ u ≤ R * Real.cos Ω ∧ αn ≤ θ ∧ θ ≤ Real.pi - αn) := by
        rintro ⟨_, hle, _⟩
        have : R * Real.cos Ω < R := mul_lt_of_lt_one_right hR (cos_lt_one_of_Ioo hΩ0 hΩ1)
        linarith
      have hcond3 : ¬(R * Real.cos Ω ≤ u ∧ u ≤ R ∧ αn ≤ θ ∧ θ ≤ Real.pi - αn) := by
        rintro ⟨_, hle, _⟩; linarith
      rw [ite_eq_right hcond1, ite_eq_right hcond2, ite_eq_right hcond3]
      by_cases hcap_le : u ≤ R * (Real.cos Ω + |1 / Real.tan θ| * Real.sin Ω)
      · have hθπ' : θ < Real.pi / 2 := by
          rcases eq_or_lt_of_le hθπ with rfl | hlt
          · rw [Real.tan_pi_div_two, div_zero, abs_zero, zero_mul, add_zero] at hcap_le
            have : R * Real.cos Ω < R := mul_lt_of_lt_one_right hR (cos_lt_one_of_Ioo hΩ0 hΩ1)
            linarith
          · exact hlt
        have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθπ'⟩
        have htan_pos : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ0 hθπ'
        have hr_sin_add : r ≤ R * Real.sin (θ + Ω) := by
          rw [abs_of_pos (one_div_pos.mpr htan_pos), Real.tan_eq_sin_div_cos, one_div_div]
            at hcap_le
          have h1 := mul_le_mul_of_nonneg_right hcap_le hsin_pos.le
          rw [← hr_eq] at h1
          have h2 : R * (Real.cos Ω + Real.cos θ / Real.sin θ * Real.sin Ω) * Real.sin θ =
              R * Real.sin (θ + Ω) := by
            rw [Real.sin_add]; field_simp [hsin_pos.ne']
          linarith
        have hrR_le : r ≤ R := hr_sin_add.trans (mul_le_of_le_one_right hR.le (Real.sin_le_one _))
        rw [ite_eq_left ⟨hRu, hcap_le, hθ0.le, hθπ.trans (by linarith [Real.pi_pos])⟩]
        rcases eq_or_lt_of_le hrR_le with rfl | hrR
        · rw [exactSectorChordLength_def, ite_eq_left le_rfl,
            paper_p4_eq hθ0 hθπ' hΩ0 hΩ1 hR hr le_rfl, sub_self, Real.sqrt_zero, zero_sub]
          have hsin_eq : Real.sin (θ + Ω) = 1 :=
            le_antisymm (Real.sin_le_one _) ((le_mul_iff_one_le_right hR).mp hr_sin_add)
          have hcos_eq : Real.cos (θ + Ω) = 0 := by
            have h1 := Real.sin_sq_add_cos_sq (θ + Ω)
            rw [hsin_eq, one_pow, add_eq_left] at h1
            exact sq_eq_zero_iff.mp h1
          rw [hcos_eq, mul_zero, zero_div, neg_zero]
        · have hlo_eq : max (-√(R ^ 2 - r ^ 2)) (r * Real.cos (θ + Ω) / Real.sin (θ + Ω)) =
              r * Real.cos (θ + Ω) / Real.sin (θ + Ω) :=
            max_eq_right (abs_le.mp (abs_cot_mul_le_sqrt hr hrR.le hsin_add hr_sin_add)).1
          have hhi_eq : (if 0 < Real.sin (θ - Ω)
              then min (√(R ^ 2 - r ^ 2)) (r * Real.cos (θ - Ω) / Real.sin (θ - Ω))
              else √(R ^ 2 - r ^ 2)) = √(R ^ 2 - r ^ 2) := by
            split_ifs with hsm
            · have hcos_sub : 0 < Real.cos (θ - Ω) :=
                Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
              exact min_eq_left (gt_sqrt_of_gt_sin hR hrR hsm hcos_sub hr_sin_sub).le
            · rfl
          have hle_diff : r * Real.cos (θ + Ω) / Real.sin (θ + Ω) ≤ √(R ^ 2 - r ^ 2) :=
            (abs_le.mp (abs_cot_mul_le_sqrt hr hrR.le hsin_add hr_sin_add)).2
          rw [exactSectorChordLength_def, ite_eq_right hrR.not_ge,
            ite_eq_right (fun h ↦ hsin_add.not_ge h.1), ite_eq_right (fun h ↦ hr_pos.ne' h.1)]
          dsimp only
          rw [ite_eq_left hsin_add, hlo_eq, hhi_eq, max_eq_left (sub_nonneg.mpr hle_diff),
            paper_p4_eq hθ0 hθπ' hΩ0 hΩ1 hR hr hrR.le]
      · have hRr : R ≤ r := by
          by_contra hrR
          exact hcap ⟨not_le.mp hrR, hRu, not_le.mp hcap_le⟩
        rw [exactSectorChordLength_def, ite_eq_left hRr,
          ite_eq_right (fun h ↦ hcap_le h.2.1),
          ite_eq_right (fun h ↦ (hR.trans hRu).not_gt h.2.1)]

private lemma exactSectorChordLength_eq_paper_Ioc_pi_three_pi_div_two {θ r R Ω : ℝ}
    (hΩ0 : 0 < Ω) (hΩ1 : Ω < Real.pi / 2) (hR : 0 < R) (hr : 0 < r)
    (hθπ : Real.pi < θ) (hθ3π : θ ≤ 3 * Real.pi / 2) :
    exactSectorChordLength θ r R Ω = paperPiecewiseLineLength θ r R Ω := by
  set u : ℝ := r / Real.sin θ
  have hsin_neg : Real.sin θ < 0 := by
    rw [show θ = (θ - Real.pi) + Real.pi by ring, Real.sin_add_pi]
    exact neg_neg_of_pos (Real.sin_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  have hu_neg : u < 0 := div_neg_of_pos_of_neg hr hsin_neg
  have hsin_add : Real.sin (θ + Ω) < 0 := by
    rw [show θ + Ω = (θ + Ω - Real.pi) + Real.pi by ring, Real.sin_add_pi]
    exact neg_neg_of_pos (Real.sin_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  have hcosΩ : 0 < Real.cos Ω := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hΩ1⟩
  have hne0 : θ ≠ 0 := by linarith [Real.pi_pos]
  have hnot_u : ¬(0 ≤ r / Real.sin θ) := hu_neg.not_ge
  have hnot_cos : ¬(R * Real.cos Ω ≤ r / Real.sin θ) := by
    change ¬(R * Real.cos Ω ≤ u); linarith [mul_pos hR hcosΩ]
  have hnot_R : ¬(R < r / Real.sin θ) := by
    change ¬(R < u); linarith
  rw [paperPiecewiseLineLength_def]
  simp only [hne0, hnot_u, hnot_cos, hnot_R, false_and, ↓reduceIte]
  by_cases hu_low : R * (Real.cos Ω - |1 / Real.tan θ| * Real.sin Ω) ≤ u
  · have hθ3π' : θ < 3 * Real.pi / 2 := by
      rcases eq_or_lt_of_le hθ3π with rfl | hlt
      · have h1 : Real.tan (3 * Real.pi / 2) = 0 := by
          rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.tan_add_pi,
            Real.tan_pi_div_two]
        rw [h1, div_zero, abs_zero, zero_mul, sub_zero] at hu_low
        linarith [mul_pos hR hcosΩ]
      · exact hlt
    have hcos_neg : Real.cos θ < 0 := by
      rw [show θ = (θ - Real.pi) + Real.pi by ring, Real.cos_add_pi]
      exact neg_neg_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩)
    have htan_pos : 0 < Real.tan θ := by
      rw [Real.tan_eq_sin_div_cos]; exact div_pos_of_neg_of_neg hsin_neg hcos_neg
    have hr_eq : r = u * Real.sin θ := (div_mul_cancel₀ r hsin_neg.ne).symm
    have hr_sin_sub : r ≤ R * Real.sin (θ - Ω) := by
      rw [abs_of_pos (one_div_pos.mpr htan_pos), Real.tan_eq_sin_div_cos, one_div_div] at hu_low
      have h1 := mul_le_mul_of_nonpos_right hu_low hsin_neg.le
      rw [← hr_eq] at h1
      have h2 : R * (Real.cos Ω - Real.cos θ / Real.sin θ * Real.sin Ω) * Real.sin θ =
          R * Real.sin (θ - Ω) := by
        rw [Real.sin_sub]; field_simp [hsin_neg.ne]
      linarith
    have hsm : 0 < Real.sin (θ - Ω) := pos_of_mul_pos_right (hr.trans_le hr_sin_sub) hR.le
    have hpi2_lt : Real.pi / 2 < θ - Ω := by linarith [Real.pi_pos]
    have hcos_sub : Real.cos (θ - Ω) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt hpi2_lt (by linarith)
    have hsin_lt : Real.sin (θ - Ω) < 1 := by
      have hlt_pi : θ - Ω < Real.pi := by
        by_contra hge
        rw [not_lt] at hge
        have hsin_sub_pi : Real.sin (θ - Ω) = -Real.sin ((θ - Ω) - Real.pi) := by
          have h := Real.sin_add_pi (θ - Ω - Real.pi)
          rwa [sub_add_cancel] at h
        have hnn : 0 ≤ Real.sin ((θ - Ω) - Real.pi) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hge) (by linarith)
        linarith
      rw [← Real.sin_pi_sub]
      exact sin_lt_one_of_Ioo_pi_div_two (sub_pos.mpr hlt_pi) (by linarith [Real.pi_pos])
    have hrR : r < R := by
      calc r ≤ R * Real.sin (θ - Ω) := hr_sin_sub
        _ < R * 1 := mul_lt_mul_of_pos_left hsin_lt hR
        _ = R := mul_one R
    have hlo_eq : (if 0 < Real.sin (θ + Ω)
        then max (-√(R ^ 2 - r ^ 2)) (r * Real.cos (θ + Ω) / Real.sin (θ + Ω))
        else -√(R ^ 2 - r ^ 2)) = -√(R ^ 2 - r ^ 2) :=
      ite_eq_right hsin_add.not_gt
    have hhi_eq : min (√(R ^ 2 - r ^ 2)) (r * Real.cos (θ - Ω) / Real.sin (θ - Ω)) =
        r * Real.cos (θ - Ω) / Real.sin (θ - Ω) :=
      min_eq_right (abs_le.mp (abs_cot_mul_le_sqrt hr.le hrR.le hsm hr_sin_sub)).2
    have hle_diff : -√(R ^ 2 - r ^ 2) ≤ r * Real.cos (θ - Ω) / Real.sin (θ - Ω) :=
      (abs_le.mp (abs_cot_mul_le_sqrt hr.le hrR.le hsm hr_sin_sub)).1
    rw [exactSectorChordLength_def, ite_eq_right hrR.not_ge,
      ite_eq_right (fun h ↦ hsm.not_ge h.2), ite_eq_right (fun h ↦ hr.ne' h.1)]
    dsimp only
    rw [hlo_eq, ite_eq_left hsm, hhi_eq, max_eq_left (sub_nonneg.mpr hle_diff),
      ite_eq_left ⟨hu_low, hu_neg, hθπ, by linarith⟩,
      paper_p5_eq hθπ hθ3π' hΩ0 hΩ1 hR hr.le hrR.le hsm]
  · rw [ite_eq_right (fun h ↦ hu_low h.1)]
    by_cases hRr : R ≤ r
    · rw [exactSectorChordLength_def, ite_eq_left hRr]
    have hrR : r < R := not_le.mp hRr
    rcases eq_or_lt_of_le hθ3π with rfl | hθ3π'
    · have hsm : Real.sin (3 * Real.pi / 2 - Ω) ≤ 0 := by
        rw [show 3 * Real.pi / 2 - Ω = (Real.pi / 2 - Ω) + Real.pi by ring, Real.sin_add_pi,
          Real.sin_pi_div_two_sub]
        exact neg_nonpos.mpr hcosΩ.le
      rw [exactSectorChordLength_def, ite_eq_right hRr, ite_eq_left ⟨hsin_add.le, hsm⟩]
    · have hcos_neg : Real.cos θ < 0 := by
        rw [show θ = (θ - Real.pi) + Real.pi by ring, Real.cos_add_pi]
        exact neg_neg_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩)
      have htan_pos : 0 < Real.tan θ := by
        rw [Real.tan_eq_sin_div_cos]; exact div_pos_of_neg_of_neg hsin_neg hcos_neg
      have hr_eq : r = u * Real.sin θ := (div_mul_cancel₀ r hsin_neg.ne).symm
      have hr_sin_sub : R * Real.sin (θ - Ω) < r := by
        have hlt := not_le.mp hu_low
        rw [abs_of_pos (one_div_pos.mpr htan_pos), Real.tan_eq_sin_div_cos, one_div_div] at hlt
        have h1 := mul_lt_mul_of_neg_right hlt hsin_neg
        rw [← hr_eq] at h1
        have h2 : R * (Real.cos Ω - Real.cos θ / Real.sin θ * Real.sin Ω) * Real.sin θ =
            R * Real.sin (θ - Ω) := by
          rw [Real.sin_sub]; field_simp [hsin_neg.ne]
        linarith
      by_cases hsm : 0 < Real.sin (θ - Ω)
      · have hcos_sub : Real.cos (θ - Ω) < 0 :=
          Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_pos]) (by linarith)
        have hhi_eq : min (√(R ^ 2 - r ^ 2)) (r * Real.cos (θ - Ω) / Real.sin (θ - Ω)) =
            r * Real.cos (θ - Ω) / Real.sin (θ - Ω) :=
          min_eq_right ((lt_neg_sqrt_of_gt_sin hR hrR hsm hcos_sub hr_sin_sub).le.trans
            (neg_le_self (Real.sqrt_nonneg _)))
        have hle_diff : r * Real.cos (θ - Ω) / Real.sin (θ - Ω) - (-√(R ^ 2 - r ^ 2)) ≤ 0 := by
          linarith [lt_neg_sqrt_of_gt_sin hR hrR hsm hcos_sub hr_sin_sub]
        rw [exactSectorChordLength_def, ite_eq_right hRr,
          ite_eq_right (fun h ↦ hsm.not_ge h.2), ite_eq_right (fun h ↦ hr.ne' h.1)]
        dsimp only
        rw [ite_eq_right hsin_add.not_gt, ite_eq_left hsm, hhi_eq, max_eq_right hle_diff]
      · rw [exactSectorChordLength_def, ite_eq_right hRr, ite_eq_left ⟨hsin_add.le, not_lt.mp hsm⟩]

/-- Fidelity theorem for Lemma 1 (`\label{le:lemma_2}`, `\label{eq:lengthofline}`):
`lineSegmentLengthInSector θ r R Ω` agrees with `paperPiecewiseLineLength θ r R Ω` on all
non-degenerate parameter regimes away from the open-sector boundary rays and the omitted
$u > R$ cap. -/
theorem lineSegmentLengthInSector_eq_paperPiecewiseLineLength {θ r R Ω : ℝ}
    (hΩ0 : 0 < Ω) (hΩ1 : Ω < Real.pi / 2) (hR : 0 < R) (hθ0 : 0 ≤ θ) (hθ2π : θ < 2 * Real.pi)
    (hr : 0 ≤ r) (hsin_ne : (θ = 0 ∧ r = 0) ∨ Real.sin θ ≠ 0)
    (hu_ne : r / Real.sin θ ≠ R * Real.cos Ω) (hr0_pi : ¬(r = 0 ∧ Real.pi < θ))
    (hr0_bdry : ¬(r = 0 ∧ (θ = Ω ∨ θ = Real.pi - Ω)))
    (hcap : ¬(r < R ∧ R < r / Real.sin θ ∧
      R * (Real.cos Ω + |1 / Real.tan θ| * Real.sin Ω) < r / Real.sin θ)) :
    lineSegmentLengthInSector θ r R Ω = paperPiecewiseLineLength θ r R Ω := by
  rw [lineSegmentLengthInSector_eq_exact hΩ0 hΩ1 hR.le hr]
  rcases hsin_ne with ⟨rfl, rfl⟩ | hsin
  · have hsinΩ : 0 < Real.sin Ω := Real.sin_pos_of_mem_Ioo ⟨hΩ0, by linarith [Real.pi_pos]⟩
    have hlo : max (-√(R ^ 2 - 0 ^ 2)) (0 * Real.cos (0 + Ω) / Real.sin (0 + Ω)) = 0 := by
      simp [Real.sqrt_sq hR.le, hR.le]
    have hsp : 0 < Real.sin (0 + Ω) := by simpa using hsinΩ
    have hsm : ¬(0 < Real.sin (0 - Ω)) := by simpa using hsinΩ.le
    rw [exactSectorChordLength_def, ite_eq_right hR.not_ge,
      ite_eq_right (fun h ↦ by simpa [hsinΩ.not_ge] using h.1),
      ite_eq_right (fun h ↦ h.2.elim (by simpa using hsinΩ.ne') (by simpa using hsinΩ.ne'))]
    dsimp only
    rw [ite_eq_right hsm, ite_eq_left hsp, hlo]
    simp [Real.sqrt_sq hR.le, hR.le, paperPiecewiseLineLength_def]
  · rcases lt_trichotomy θ Real.pi with hlt_pi | rfl | hgt_pi
    · have hθpos : 0 < θ := lt_of_le_of_ne hθ0 fun h ↦ hsin (by rw [← h, Real.sin_zero])
      rcases le_or_gt θ (Real.pi / 2) with hle_half | hgt_half
      · exact exactSectorChordLength_eq_paper_Ioc_zero_pi_div_two
          hΩ0 hΩ1 hR hr hθpos hle_half hu_ne (fun h ↦ hr0_bdry ⟨h.1, Or.inl h.2⟩) hcap
      · rw [← exactSectorChordLength_pi_sub, ← paperPiecewiseLineLength_pi_sub hθpos hlt_pi]
        have hu' : r / Real.sin (Real.pi - θ) ≠ R * Real.cos Ω := by
          simpa [Real.sin_pi_sub] using hu_ne
        have hr0_Ω' : ¬(r = 0 ∧ Real.pi - θ = Ω) :=
          fun h ↦ hr0_bdry ⟨h.1, Or.inr (by linarith)⟩
        have hcap' : ¬(r < R ∧ R < r / Real.sin (Real.pi - θ) ∧
            R * (Real.cos Ω + |1 / Real.tan (Real.pi - θ)| * Real.sin Ω) <
              r / Real.sin (Real.pi - θ)) := by
          simpa [Real.sin_pi_sub, Real.tan_pi_sub] using hcap
        exact exactSectorChordLength_eq_paper_Ioc_zero_pi_div_two
          hΩ0 hΩ1 hR hr (by linarith) (by linarith) hu' hr0_Ω' hcap'
    · exact False.elim (hsin Real.sin_pi)
    · have hrpos : 0 < r := lt_of_le_of_ne hr fun h ↦ hr0_pi ⟨h.symm, hgt_pi⟩
      rcases le_or_gt θ (3 * Real.pi / 2) with hle_3 | hgt_3
      · exact exactSectorChordLength_eq_paper_Ioc_pi_three_pi_div_two
          hΩ0 hΩ1 hR hrpos hgt_pi hle_3
      · rw [← exactSectorChordLength_three_pi_sub,
          ← paperPiecewiseLineLength_three_pi_sub hgt_pi hθ2π hR hΩ0 hΩ1 hrpos]
        exact exactSectorChordLength_eq_paper_Ioc_pi_three_pi_div_two
          hΩ0 hΩ1 hR hrpos (by linarith) (by linarith)

/-- Counterexample witnessing the omitted $u > R$ full-chord cap in Lemma 1
(`\label{eq:lengthofline}`) when $|\theta - \pi/2| < \Omega$ and
$R \max(\sin(\theta + \Omega), \sin(\theta - \Omega), \sin\theta) < r < R$:
for $\Omega = \theta = \pi/3$, $R = 1$, and $r = 9/10$, `paperPiecewiseLineLength` evaluates to
`0` whereas the true chord length `lineSegmentLengthInSector` is $2\sqrt{1 - (9/10)^2} > 0$. -/
theorem lemma1_omitted_cap_counterexample :
    let Ω : ℝ := Real.pi / 3
    let θ : ℝ := Real.pi / 3
    let R : ℝ := 1
    let r : ℝ := 9 / 10
    0 < Ω ∧ Ω < Real.pi / 2 ∧ 0 < θ ∧ θ < Real.pi / 2 ∧ 0 < r ∧ r < R ∧
      R < r / Real.sin θ ∧
      lineSegmentLengthInSector θ r R Ω = 2 * √(R ^ 2 - r ^ 2) ∧
      paperPiecewiseLineLength θ r R Ω = 0 ∧
      paperPiecewiseLineLength θ r R Ω < lineSegmentLengthInSector θ r R Ω := by
  intro Ω θ R r
  have hΩ0 : 0 < Ω := by dsimp [Ω]; positivity
  have hΩ1 : Ω < Real.pi / 2 := by dsimp [Ω]; linarith [Real.pi_pos]
  have hθ0 : 0 < θ := hΩ0
  have hθ1 : θ < Real.pi / 2 := hΩ1
  have hr0 : (0 : ℝ) < r := by dsimp [r]; norm_num
  have hrR : r < R := by dsimp [r, R]; norm_num
  have hsinθ : Real.sin θ = √3 / 2 := Real.sin_pi_div_three
  have hcosθ : Real.cos θ = 1 / 2 := Real.cos_pi_div_three
  have htanθ : Real.tan θ = √3 := Real.tan_pi_div_three
  have hu_gt : R < r / Real.sin θ := by
    dsimp [R, r]; rw [hsinθ, lt_div_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hcap_gt : R * (Real.cos Ω + |1 / Real.tan θ| * Real.sin Ω) < r / Real.sin θ := by
    have hcap_eq : R * (Real.cos Ω + |1 / Real.tan θ| * Real.sin Ω) = 1 := by
      dsimp [R, Ω, θ]; rw [hcosθ, htanθ, hsinθ, abs_of_pos (by positivity)]
      have hs : √(3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp
      norm_num
    rw [hcap_eq]; exact hu_gt
  have hpaper0 : paperPiecewiseLineLength θ r R Ω = 0 := by
    rw [paperPiecewiseLineLength_def]
    have hne : θ ≠ 0 := hθ0.ne'
    have hnot_u : ¬(r / Real.sin θ ≤ R) := hu_gt.not_ge
    have hnot_cos : ¬(r / Real.sin θ ≤ R * Real.cos Ω) := by
      have : R * Real.cos Ω ≤ R := mul_le_of_le_one_right zero_le_one (Real.cos_le_one _)
      linarith
    have hnot_cap : ¬(r / Real.sin θ ≤ R * (Real.cos Ω + |1 / Real.tan θ| * Real.sin Ω)) :=
      hcap_gt.not_ge
    have hnot_pi : ¬(Real.pi < θ) := by linarith [Real.pi_pos]
    simp only [hne, false_and, hnot_u, hnot_cos, hnot_cap, hnot_pi, and_false, ↓reduceIte]
  have htrue : lineSegmentLengthInSector θ r R Ω = 2 * √(R ^ 2 - r ^ 2) := by
    rw [lineSegmentLengthInSector_eq_exact hΩ0 hΩ1 (by dsimp [R]; positivity) hr0.le,
      exactSectorChordLength_def]
    have hsin_add : Real.sin (θ + Ω) = √3 / 2 := by
      rw [show θ + Ω = Real.pi - Real.pi / 3 by dsimp [θ, Ω]; ring, Real.sin_pi_sub,
        Real.sin_pi_div_three]
    have hcos_add : Real.cos (θ + Ω) = -(1 / 2) := by
      rw [show θ + Ω = Real.pi - Real.pi / 3 by dsimp [θ, Ω]; ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]
    have hsin_sub : Real.sin (θ - Ω) = 0 := by
      rw [show θ - Ω = 0 by dsimp [θ, Ω]; ring, Real.sin_zero]
    rw [ite_eq_right hrR.not_ge,
      ite_eq_right (fun h ↦ by linarith [h.1, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]),
      ite_eq_right (fun h ↦ hr0.ne' h.1)]
    dsimp only
    have hsp : 0 < Real.sin (θ + Ω) := by rw [hsin_add]; positivity
    have hsm : ¬(0 < Real.sin (θ - Ω)) := by rw [hsin_sub]; exact lt_irrefl 0
    rw [ite_eq_right hsm, ite_eq_left hsp]
    have hlo_le : r * Real.cos (θ + Ω) / Real.sin (θ + Ω) ≤ -√(R ^ 2 - r ^ 2) := by
      rw [hcos_add, hsin_add]
      dsimp [r, R]
      have hsq : (√(1 ^ 2 - (9 / 10 : ℝ) ^ 2)) ^ 2 < ((9 / 10 : ℝ) * (1 / 2) / (√3 / 2)) ^ 2 := by
        have h1 : (√(1 ^ 2 - (9 / 10 : ℝ) ^ 2)) ^ 2 = 19 / 100 := by
          rw [Real.sq_sqrt (by norm_num)]; norm_num
        have hs : (9 / 10 : ℝ) * (1 / 2) / (√3 / 2) = 9 / (10 * √3) := by ring
        have h3 : (√(3 : ℝ)) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        have h2 : (9 / (10 * √(3 : ℝ))) ^ 2 = 27 / 100 := by
          rw [div_pow, mul_pow, h3]; norm_num
        rw [hs, h1, h2]; norm_num
      have hlt := (abs_lt_of_sq_lt_sq' hsq (by positivity)).2
      linarith [show -((9 / 10 : ℝ) * (1 / 2) / (√3 / 2)) =
        (9 / 10 : ℝ) * -(1 / 2) / (√3 / 2) by ring]
    rw [max_eq_left hlo_le, sub_neg_eq_add, ← two_mul,
      max_eq_left (mul_nonneg zero_le_two (Real.sqrt_nonneg _))]
  have hpos : 0 < 2 * √(R ^ 2 - r ^ 2) :=
    mul_pos zero_lt_two (Real.sqrt_pos.mpr (by dsimp [R, r]; norm_num))
  exact ⟨hΩ0, hΩ1, hθ0, hθ1, hr0, hrR, hu_gt, htrue, hpaper0, by linarith⟩

end SectorChordCases

end Papers.arxiv_2412_00441

end
