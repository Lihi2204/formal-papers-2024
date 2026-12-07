module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mariángeles Gómez-Molleda, Joan-C. Lario,
   "Ruler and compass constructions in the Lemniscate and the 17-gon", arXiv:2410.14349 (v1),
   https://arxiv.org/abs/2410.14349v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2410_14349.RulerCompassToolbox

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Ruler-and-Compass Operations on Lemniscate Arcs and Regular Lemniscate Polygons

This module formalizes Section 2 of Gómez-Molleda and Lario (`arXiv:2410.14349v1`):

1. **Arc-length parametrization of the Bernoulli lemniscate** (`lemniscatePointAtArcLength`):
   maps every $s \in \mathbb{R}$ to its point on `lemniscateSet`, satisfying $2\omega$-periodicity,
   $\omega$-antiperiodicity (reflection across $O$), $(\omega - s)$-reflection across the focal
   axis, and constructibility equivalence with `lemniscateSin s`.
2. **Halving lemniscate arcs** (Section 2.1, Figs. 3--6): the degree-$8$ polynomial equation
   $u^2 r^8 + 4 r^6 + 2 u^2 r^4 - 4 r^2 + u^2 = 0$, its quartic factorization into two RAT
   quadratics $T^2 + 2(\sec(2\varphi) \pm \tan(2\varphi))T - 1 = 0$ for
   $T = r^2 = \cos(2\theta)$, and constructibility of the half-arc point $r_\theta$ with
   $2 s(r) = s(u)$.
3. **Doubling lemniscate arcs** (Section 2.2, Fig. 7): the identity
   $\sec(2\varphi) + \tan(2\varphi) = \tan(\varphi + \pi/4)$, the RAT quadratic
   $T^2 + 2\tan(\varphi + \pi/4) T - 1 = 0$, and constructibility of the double-arc point
   $u_\varphi$ with $s(u) = 2 s(r)$.
4. **Addition and subtraction of lemniscate arcs** (Section 2.3, Figs. 8--11): the RAT quadratic
   $X^2 + B X + C = 0$ with $B = -2r\sqrt{1 - u^4}/(1 + r^2 u^2)$ and
   $C = (r^2 - u^2)/(1 + r^2 u^2)$, the auxiliary angles $\tan\alpha = \cos(2\theta)$ and
   $\tan\beta = \cos(2\varphi)$ yielding $C = \tan(\alpha - \beta)$ and
   $B^2 = 2\sin(2\alpha)\cos(2\beta)\sec^2(\alpha - \beta)$, and constructibility of
   $s(r) \pm s(u)$.
5. **Arc transfer, arc bisection, and regular $N$-gon constructions** (Section 2.4, Fig. 12):
   transferring an arc $s(w) = s(u) - s(r) + s(t)$, bisecting an arbitrary arc
   $s(u) = (s(r) + s(t))/2$, constructing the regular $2N$-gon from the regular $N$-gon (for both
   odd and even $N$), and constructing the regular $NM$-gon from coprime $N$-gon and $M$-gon via
   Bézout's identity.

## Main declarations

* `Papers.arxiv_2410_14349.lemniscatePointAtArcLength`,
  `Papers.arxiv_2410_14349.lemniscatePointAtArcLength_mem_lemniscateSet`,
  `Papers.arxiv_2410_14349.constructibleFrom_lemniscatePointAtArcLength_iff`,
  `Papers.arxiv_2410_14349.constructiblePoint_lemniscatePointAtArcLength_iff`:
  global arc-length parametrization of `lemniscateSet` and its constructibility criteria.
* `Papers.arxiv_2410_14349.arcHalving_poly_factor`,
  `Papers.arxiv_2410_14349.constructibleFrom_lemniscateHalf_of`,
  `Papers.arxiv_2410_14349.constructibleFrom_lemniscateHalf`,
  `Papers.arxiv_2410_14349.constructible_lemniscateHalf`,
  `Papers.arxiv_2410_14349.constructibleFrom_lemniscateHalf_complement_of`,
  `Papers.arxiv_2410_14349.constructibleFrom_lemniscateHalf_complement`,
  `Papers.arxiv_2410_14349.constructible_lemniscateHalf_complement`:
  Section 2.1 arc-halving polynomial factorization and relative/absolute ruler-and-compass
  constructions of both half-arc points.
* `Papers.arxiv_2410_14349.sec_add_tan_eq_tan_add_pi_div_four`,
  `Papers.arxiv_2410_14349.constructibleFrom_lemniscateDouble_of`,
  `Papers.arxiv_2410_14349.constructibleFrom_lemniscateDouble`,
  `Papers.arxiv_2410_14349.constructible_lemniscateDouble`:
  Section 2.2 arc-doubling identity and relative/absolute ruler-and-compass constructions.
* `Papers.arxiv_2410_14349.arcAddSub_quadratic_coeffs`,
  `Papers.arxiv_2410_14349.arcAddSub_trig_formulas`,
  `Papers.arxiv_2410_14349.constructibleFrom_lemniscateAdd_of`,
  `Papers.arxiv_2410_14349.constructibleFrom_lemniscateAdd`,
  `Papers.arxiv_2410_14349.constructible_lemniscateAdd`,
  `Papers.arxiv_2410_14349.constructibleFrom_lemniscateSub_of`,
  `Papers.arxiv_2410_14349.constructibleFrom_lemniscateSub`,
  `Papers.arxiv_2410_14349.constructible_lemniscateSub`:
  Section 2.3 arc-addition and arc-subtraction RAT quadratic, trigonometric formulas, and
  relative/absolute constructibility.
* `Papers.arxiv_2410_14349.constructibleFrom_lemniscateTransfer_of`,
  `Papers.arxiv_2410_14349.constructibleFrom_lemniscateTransfer`,
  `Papers.arxiv_2410_14349.constructible_lemniscateTransfer`,
  `Papers.arxiv_2410_14349.constructibleFrom_lemniscateBisect_of`,
  `Papers.arxiv_2410_14349.constructibleFrom_lemniscateBisect`,
  `Papers.arxiv_2410_14349.constructible_lemniscateBisect`,
  `Papers.arxiv_2410_14349.lemniscateRegularPolygonVertex`,
  `Papers.arxiv_2410_14349.IsConstructibleLemniscatePolygonFrom`,
  `Papers.arxiv_2410_14349.IsConstructibleLemniscatePolygon`,
  `Papers.arxiv_2410_14349.constructibleFrom_lemniscatePolygon_two_mul`,
  `Papers.arxiv_2410_14349.constructibleLemniscatePolygon_two_mul`,
  `Papers.arxiv_2410_14349.constructibleFrom_lemniscatePolygon_mul_of_coprime`,
  `Papers.arxiv_2410_14349.constructibleLemniscatePolygon_mul_of_coprime`:
  Section 2.4 arc transfer, bisection, $N$-gon to $2N$-gon, and coprime $(N, M)$-gon to $NM$-gon.

## Source correspondence

* Section 2.1 (lines 250--390 of `Arxiv_main_lemniscate.tex`):
  `arcHalving_poly_factor`, `constructibleFrom_lemniscateHalf`,
  `constructibleFrom_lemniscateHalf_complement`, `constructible_lemniscateHalf`,
  `constructible_lemniscateHalf_complement`.
* Section 2.2 (lines 394--454 of `Arxiv_main_lemniscate.tex`):
  `sec_add_tan_eq_tan_add_pi_div_four`, `constructibleFrom_lemniscateDouble`,
  `constructible_lemniscateDouble`.
* Section 2.3 (lines 456--641 of `Arxiv_main_lemniscate.tex`):
  `arcAddSub_quadratic_coeffs`, `arcAddSub_trig_formulas`, `constructibleFrom_lemniscateAdd`,
  `constructibleFrom_lemniscateSub`, `constructible_lemniscateAdd`, `constructible_lemniscateSub`.
* Section 2.4 (lines 644--680 of `Arxiv_main_lemniscate.tex`):
  `constructibleFrom_lemniscateTransfer`, `constructibleFrom_lemniscateBisect`,
  `constructible_lemniscateTransfer`, `constructible_lemniscateBisect`,
  `lemniscateRegularPolygonVertex`, `IsConstructibleLemniscatePolygonFrom`,
  `IsConstructibleLemniscatePolygon`, `constructibleFrom_lemniscatePolygon_two_mul`,
  `constructibleLemniscatePolygon_two_mul`,
  `constructibleFrom_lemniscatePolygon_mul_of_coprime`,
  `constructibleLemniscatePolygon_mul_of_coprime`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_14349

open EuclideanGeometry Metric Real Set

/-! ### Global arc-length parametrization of the Bernoulli lemniscate -/

/-- The point on the Bernoulli lemniscate at signed arc-length parameter $s \in \mathbb{R}$,
following the figure-eight curve of total perimeter $2\omega$:
$x(s) = \varphi(s)\sqrt{(1 + \varphi(s)^2)/2}$ and
$y(s) = \mathrm{sgn}(\varphi'(s))\,\varphi(s)\sqrt{(1 - \varphi(s)^2)/2}$. -/
@[expose] noncomputable def lemniscatePointAtArcLength (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  let r : ℝ := lemniscateSin s
  let sgn : ℝ := if 0 ≤ lemniscateSinDeriv s then 1 else -1
  planarPoint (r * √((1 + r ^ 2) / 2)) (sgn * r * √((1 - r ^ 2) / 2))

/-- Definitional unfolding of `lemniscatePointAtArcLength`. -/
lemma lemniscatePointAtArcLength_def (s : ℝ) :
    lemniscatePointAtArcLength s =
      let r : ℝ := lemniscateSin s
      let sgn : ℝ := if 0 ≤ lemniscateSinDeriv s then 1 else -1
      planarPoint (r * √((1 + r ^ 2) / 2)) (sgn * r * √((1 - r ^ 2) / 2)) :=
  rfl

/-- Every point `lemniscatePointAtArcLength s` lies on the Bernoulli lemniscate `lemniscateSet`. -/
theorem lemniscatePointAtArcLength_mem_lemniscateSet (s : ℝ) :
    lemniscatePointAtArcLength s ∈ lemniscateSet := by
  rw [lemniscatePointAtArcLength_def, mem_lemniscateSet_iff]
  dsimp only
  simp only [planarPoint_apply_zero, planarPoint_apply_one]
  set r : ℝ := lemniscateSin s
  set sgn : ℝ := if 0 ≤ lemniscateSinDeriv s then 1 else -1
  have hr2 : r ^ 2 ≤ 1 := lemniscateSin_sq_le_one s
  have h1 : (√((1 + r ^ 2) / 2)) ^ 2 = (1 + r ^ 2) / 2 := Real.sq_sqrt (by positivity)
  have h2 : (√((1 - r ^ 2) / 2)) ^ 2 = (1 - r ^ 2) / 2 := Real.sq_sqrt (by linarith)
  have hsgn2 : sgn ^ 2 = 1 := by
    dsimp [sgn]
    split_ifs <;> norm_num
  have hsum : (r * √((1 + r ^ 2) / 2)) ^ 2 + (sgn * r * √((1 - r ^ 2) / 2)) ^ 2 = r ^ 2 := by
    calc (r * √((1 + r ^ 2) / 2)) ^ 2 + (sgn * r * √((1 - r ^ 2) / 2)) ^ 2
        = r ^ 2 * (√((1 + r ^ 2) / 2)) ^ 2 + sgn ^ 2 * r ^ 2 * (√((1 - r ^ 2) / 2)) ^ 2 := by
            ring
      _ = r ^ 2 * ((1 + r ^ 2) / 2) + 1 * r ^ 2 * ((1 - r ^ 2) / 2) := by rw [h1, h2, hsgn2]
      _ = r ^ 2 := by ring
  have hdiff : (r * √((1 + r ^ 2) / 2)) ^ 2 - (sgn * r * √((1 - r ^ 2) / 2)) ^ 2 = r ^ 4 := by
    calc (r * √((1 + r ^ 2) / 2)) ^ 2 - (sgn * r * √((1 - r ^ 2) / 2)) ^ 2
        = r ^ 2 * (√((1 + r ^ 2) / 2)) ^ 2 - sgn ^ 2 * r ^ 2 * (√((1 - r ^ 2) / 2)) ^ 2 := by
            ring
      _ = r ^ 2 * ((1 + r ^ 2) / 2) - 1 * r ^ 2 * ((1 - r ^ 2) / 2) := by rw [h1, h2, hsgn2]
      _ = r ^ 4 := by ring
  rw [hsum, hdiff]
  ring

/-- Squared distance from the origin to `lemniscatePointAtArcLength s` is `lemniscateSin s ^ 2`. -/
lemma lemniscatePointAtArcLength_norm_sq (s : ℝ) :
    (lemniscatePointAtArcLength s 0) ^ 2 + (lemniscatePointAtArcLength s 1) ^ 2 =
      lemniscateSin s ^ 2 := by
  rw [lemniscatePointAtArcLength_def]
  dsimp only
  simp only [planarPoint_apply_zero, planarPoint_apply_one]
  set r : ℝ := lemniscateSin s
  set sgn : ℝ := if 0 ≤ lemniscateSinDeriv s then 1 else -1
  have hr2 : r ^ 2 ≤ 1 := lemniscateSin_sq_le_one s
  have h1 : (√((1 + r ^ 2) / 2)) ^ 2 = (1 + r ^ 2) / 2 := Real.sq_sqrt (by positivity)
  have h2 : (√((1 - r ^ 2) / 2)) ^ 2 = (1 - r ^ 2) / 2 := Real.sq_sqrt (by linarith)
  have hsgn2 : sgn ^ 2 = 1 := by
    dsimp [sgn]
    split_ifs <;> norm_num
  calc (r * √((1 + r ^ 2) / 2)) ^ 2 + (sgn * r * √((1 - r ^ 2) / 2)) ^ 2
      = r ^ 2 * (√((1 + r ^ 2) / 2)) ^ 2 + sgn ^ 2 * r ^ 2 * (√((1 - r ^ 2) / 2)) ^ 2 := by ring
    _ = r ^ 2 * ((1 + r ^ 2) / 2) + 1 * r ^ 2 * ((1 - r ^ 2) / 2) := by rw [h1, h2, hsgn2]
    _ = r ^ 2 := by ring

/-- At $s = 0$, `lemniscatePointAtArcLength 0` is the origin $O = (0, 0)$. -/
@[simp]
lemma lemniscatePointAtArcLength_zero : lemniscatePointAtArcLength 0 = originPoint := by
  ext i
  fin_cases i <;> simp [lemniscatePointAtArcLength_def, lemniscateSin_zero]

/-- At $s = \omega / 2$, `lemniscatePointAtArcLength (ω / 2)` is $I = (1, 0)$. -/
@[simp]
lemma lemniscatePointAtArcLength_half_petalLength :
    lemniscatePointAtArcLength (lemniscatePetalLength / 2) = unitXPoint := by
  ext i
  fin_cases i <;>
    simp [lemniscatePointAtArcLength_def, lemniscateSin_half_petalLength]

/-- Periodicity of `lemniscatePointAtArcLength` with period $2\omega$. -/
theorem lemniscatePointAtArcLength_periodic (s : ℝ) :
    lemniscatePointAtArcLength (s + 2 * lemniscatePetalLength) =
      lemniscatePointAtArcLength s := by
  rw [lemniscatePointAtArcLength_def, lemniscatePointAtArcLength_def, lemniscateSin_periodic,
    lemniscateSinDeriv_periodic]

/-- Antiperiodicity of `lemniscatePointAtArcLength` by $\omega$: adding $\omega$ reflects the
point across the $y$-axis $(x, y) \mapsto (-x, y)$ (mapping the right lobe to the left lobe). -/
theorem lemniscatePointAtArcLength_add_petalLength (s : ℝ) :
    lemniscatePointAtArcLength (s + lemniscatePetalLength) =
      planarPoint (-lemniscatePointAtArcLength s 0) (lemniscatePointAtArcLength s 1) := by
  have hsin : lemniscateSin (s + lemniscatePetalLength) = -lemniscateSin s :=
    lemniscateSin_antiperiodic s
  have hderiv : lemniscateSinDeriv (s + lemniscatePetalLength) = -lemniscateSinDeriv s :=
    lemniscateSinDeriv_antiperiodic s
  by_cases hd0 : lemniscateSinDeriv s = 0
  · have hr2 : lemniscateSin s ^ 2 = 1 := by
      have hsq := lemniscateSinDeriv_sq s
      rw [hd0] at hsq
      have h4 : (lemniscateSin s ^ 2) ^ 2 = 1 ^ 2 := by
        have : lemniscateSin s ^ 4 = 1 := by linarith
        nlinarith [sq_nonneg (lemniscateSin s)]
      exact (sq_eq_sq₀ (sq_nonneg _) zero_le_one).mp h4
    ext i
    fin_cases i <;>
      simp [lemniscatePointAtArcLength_def, hsin, hderiv, hd0, hr2]
  · ext i
    fin_cases i
    · simp [lemniscatePointAtArcLength_def, hsin]
    · simp only [lemniscatePointAtArcLength_def, hsin, hderiv, neg_sq]
      split_ifs with h1 h2
      · exfalso; apply hd0; linarith
      · simp [planarPoint_apply_one]
      · simp [planarPoint_apply_one]
      · exfalso; linarith

/-- Reflecting the arc-length parameter across $\omega / 2$ ($s \mapsto \omega - s$) reflects the
lemniscate point across the focal axis $(x, y) \mapsto (x, -y)$. -/
theorem lemniscatePointAtArcLength_petalLength_sub (s : ℝ) :
    lemniscatePointAtArcLength (lemniscatePetalLength - s) =
      planarPoint (lemniscatePointAtArcLength s 0) (-lemniscatePointAtArcLength s 1) := by
  have hsin : lemniscateSin (lemniscatePetalLength - s) = lemniscateSin s := by
    have h1 := lemniscateSin_antiperiodic (-s)
    rw [neg_add_eq_sub, lemniscateSin_neg] at h1
    linarith
  have hderiv : lemniscateSinDeriv (lemniscatePetalLength - s) = -lemniscateSinDeriv s := by
    have h1 := lemniscateSinDeriv_antiperiodic (-s)
    rw [neg_add_eq_sub, lemniscateSinDeriv_neg] at h1
    exact h1
  by_cases hd0 : lemniscateSinDeriv s = 0
  · have hr2 : lemniscateSin s ^ 2 = 1 := by
      have hsq := lemniscateSinDeriv_sq s
      rw [hd0] at hsq
      have h4 : (lemniscateSin s ^ 2) ^ 2 = 1 ^ 2 := by
        have : lemniscateSin s ^ 4 = 1 := by linarith
        nlinarith [sq_nonneg (lemniscateSin s)]
      exact (sq_eq_sq₀ (sq_nonneg _) zero_le_one).mp h4
    ext i
    fin_cases i <;>
      simp [lemniscatePointAtArcLength_def, hsin, hderiv, hd0, hr2]
  · ext i
    fin_cases i
    · simp [lemniscatePointAtArcLength_def, hsin]
    · simp only [lemniscatePointAtArcLength_def, hsin, hderiv]
      split_ifs with h1 h2
      · exfalso; apply hd0; linarith
      · simp [planarPoint_apply_one]
      · simp [planarPoint_apply_one]
      · exfalso; linarith

/-- On the first-quadrant half-petal $s \in [0, \omega/2]$, `lemniscatePointAtArcLength s`
coincides with the polar point `polarLemniscatePoint (lemniscateSin s) θ` where
$\theta = \frac{1}{2}\arccos(\varphi(s)^2) \in [0, \pi/4]$. -/
theorem lemniscatePointAtArcLength_eq_polar_of_mem_Icc {s : ℝ}
    (hs : s ∈ Icc 0 (lemniscatePetalLength / 2)) :
    lemniscatePointAtArcLength s =
      polarLemniscatePoint (lemniscateSin s) (Real.arccos (lemniscateSin s ^ 2) / 2) := by
  set r : ℝ := lemniscateSin s
  set θ : ℝ := Real.arccos (r ^ 2) / 2
  have hr2_nn : 0 ≤ r ^ 2 := sq_nonneg r
  have hr2_le : r ^ 2 ≤ 1 := lemniscateSin_sq_le_one s
  have h2θ : 2 * θ = Real.arccos (r ^ 2) := by dsimp [θ]; ring
  have hcos2θ : cos (2 * θ) = r ^ 2 := by
    rw [h2θ, Real.cos_arccos (by linarith) hr2_le]
  have hθ_nn : 0 ≤ θ := div_nonneg (Real.arccos_nonneg _) (by norm_num)
  have hθ_le : θ ≤ π / 2 := by
    have : Real.arccos (r ^ 2) ≤ π := Real.arccos_le_pi _
    dsimp [θ]; linarith
  have hcos_nn : 0 ≤ cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hθ_le⟩
  have hsin_nn : 0 ≤ sin θ := Real.sin_nonneg_of_mem_Icc ⟨hθ_nn, by linarith⟩
  have hcos_sq : cos θ ^ 2 = (1 + r ^ 2) / 2 := by
    have h1 := cos_two_mul θ
    have h2 := sin_sq_add_cos_sq θ
    linarith
  have hsin_sq : sin θ ^ 2 = (1 - r ^ 2) / 2 := by
    have h1 := cos_two_mul' θ
    have h2 := sin_sq_add_cos_sq θ
    linarith
  have hcos_eq : cos θ = √((1 + r ^ 2) / 2) := by
    rw [← hcos_sq, Real.sqrt_sq hcos_nn]
  have hsin_eq : sin θ = √((1 - r ^ 2) / 2) := by
    rw [← hsin_sq, Real.sqrt_sq hsin_nn]
  have hs_wide : s ∈ Icc (-(lemniscatePetalLength / 2)) (lemniscatePetalLength / 2) :=
    ⟨by linarith [lemniscatePetalLength_pos, hs.1], hs.2⟩
  have hderiv_nn : 0 ≤ lemniscateSinDeriv s := lemniscateSinDeriv_nonneg_of_mem_Icc hs_wide
  ext i
  fin_cases i
  · simp [lemniscatePointAtArcLength_def, polarLemniscatePoint_def, hderiv_nn, hcos_eq, r, θ]
  · simp [lemniscatePointAtArcLength_def, polarLemniscatePoint_def, hderiv_nn, hsin_eq, r, θ]

/-- **Constructibility equivalence for lemniscate points** relative to `P₀`:
`lemniscatePointAtArcLength s` is constructible from `P₀` if and only if the radial coordinate
`(lemniscateSin s, 0)` is constructible from `P₀`. -/
theorem constructibleFrom_lemniscatePointAtArcLength_iff
    {P₀ : Set (EuclideanSpace ℝ (Fin 2))}
    (hO : ConstructibleFrom P₀ originPoint) (hI : ConstructibleFrom P₀ unitXPoint)
    (s : ℝ) :
    ConstructibleFrom P₀ (lemniscatePointAtArcLength s) ↔
      ConstructibleFrom P₀ (planarPoint (lemniscateSin s) 0) := by
  set r : ℝ := lemniscateSin s
  have hr2 : r ^ 2 ≤ 1 := lemniscateSin_sq_le_one s
  have htwo : ConstructibleFrom P₀ (planarPoint 2 0) := by
    convert constructibleFrom_real_add hO hI hI hI using 2
    norm_num
  constructor
  · intro hp
    obtain ⟨hx, hy⟩ := (constructibleFrom_iff_coords hO hI).mp hp
    have hr_sq : ConstructibleFrom P₀ (planarPoint (r ^ 2) 0) := by
      rw [← lemniscatePointAtArcLength_norm_sq s]
      simpa [sq] using
        constructibleFrom_real_add hO hI
          (constructibleFrom_real_mul hO hI hx hx)
          (constructibleFrom_real_mul hO hI hy hy)
    have habs_r : ConstructibleFrom P₀ (planarPoint |r| 0) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact constructibleFrom_real_sqrt hO hI (sq_nonneg r) hr_sq
    rcases le_total 0 r with hr0 | hr0
    · rwa [abs_of_nonneg hr0] at habs_r
    · rw [abs_of_nonpos hr0] at habs_r
      simpa using constructibleFrom_real_neg hO hI habs_r
  · intro hr
    have hr2_c : ConstructibleFrom P₀ (planarPoint (r ^ 2) 0) := by
      simpa [sq] using constructibleFrom_real_mul hO hI hr hr
    have hc1 : ConstructibleFrom P₀ (planarPoint (√((1 + r ^ 2) / 2)) 0) :=
      constructibleFrom_real_sqrt hO hI (by positivity)
        (constructibleFrom_real_div hO hI
          (constructibleFrom_real_add hO hI hI hr2_c) htwo (by norm_num))
    have hc2 : ConstructibleFrom P₀ (planarPoint (√((1 - r ^ 2) / 2)) 0) :=
      constructibleFrom_real_sqrt hO hI (by linarith)
        (constructibleFrom_real_div hO hI
          (constructibleFrom_real_sub hO hI hI hr2_c) htwo (by norm_num))
    rw [lemniscatePointAtArcLength_def]
    dsimp only
    refine constructibleFrom_of_coords hO hI (constructibleFrom_real_mul hO hI hr hc1) ?_
    split_ifs
    · simpa using constructibleFrom_real_mul hO hI hr hc2
    · have hneg : ConstructibleFrom P₀ (planarPoint (-r) 0) :=
        constructibleFrom_real_neg hO hI hr
      convert constructibleFrom_real_mul hO hI hneg hc2 using 2
      ring

/-- **Constructibility equivalence for lemniscate points**: `lemniscatePointAtArcLength s` is
ruler-and-compass constructible if and only if the radial coordinate `lemniscateSin s` is a
constructible real number. -/
theorem constructiblePoint_lemniscatePointAtArcLength_iff (s : ℝ) :
    ConstructiblePoint (lemniscatePointAtArcLength s) ↔ ConstructibleReal (lemniscateSin s) :=
  constructibleFrom_lemniscatePointAtArcLength_iff
    constructiblePoint_origin constructiblePoint_unitX s

/-! ### Section 2.1: Halving lemniscate arcs -/

/-- **Degree-8 arc-halving polynomial and RAT quadratic factorization** (Section 2.1, lines
281--290): for $u^2 = \cos(2\varphi) \ne 0$ and $T = r^2$,
$$T^4 + \frac{4}{u^2} T^3 + 2 T^2 - \frac{4}{u^2} T + 1 =
\bigl(T^2 + 2(\sec(2\varphi) + \tan(2\varphi))T - 1\bigr)
\bigl(T^2 + 2(\sec(2\varphi) - \tan(2\varphi))T - 1\bigr).$$ -/
theorem arcHalving_poly_factor {φ T : ℝ} (hcos : cos (2 * φ) ≠ 0) :
    T ^ 4 + (4 / cos (2 * φ)) * T ^ 3 + 2 * T ^ 2 - (4 / cos (2 * φ)) * T + 1 =
      (T ^ 2 + 2 * (1 / cos (2 * φ) + tan (2 * φ)) * T - 1) *
        (T ^ 2 + 2 * (1 / cos (2 * φ) - tan (2 * φ)) * T - 1) := by
  have htan : tan (2 * φ) = sin (2 * φ) / cos (2 * φ) := Real.tan_eq_sin_div_cos _
  have hsc : sin (2 * φ) ^ 2 + cos (2 * φ) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  rw [htan]
  field_simp [hcos]
  linear_combination 4 * T ^ 2 * hsc

private lemma quarter_petal_lemniscateSin_poly :
    1 - 6 * lemniscateSin (lemniscatePetalLength / 4) ^ 4 +
      lemniscateSin (lemniscatePetalLength / 4) ^ 8 = 0 := by
  have h1 := lemniscateSin_add (lemniscatePetalLength / 4) (lemniscatePetalLength / 4)
  have hq2 : lemniscatePetalLength / 4 + lemniscatePetalLength / 4 =
      lemniscatePetalLength / 2 := by ring
  rw [hq2, lemniscateSin_half_petalLength] at h1
  set q : ℝ := lemniscateSin (lemniscatePetalLength / 4)
  have hq_sq : lemniscateSinDeriv (lemniscatePetalLength / 4) ^ 2 = 1 - q ^ 4 :=
    lemniscateSinDeriv_sq _
  have hden : 1 + q ^ 4 ≠ 0 := by positivity
  have h1' : (1 : ℝ) =
      2 * q * lemniscateSinDeriv (lemniscatePetalLength / 4) / (1 + q ^ 4) := by
    conv_lhs => rw [h1]
    ring
  have hq_eq : (1 + q ^ 4) ^ 2 = 4 * q ^ 2 * (1 - q ^ 4) := by
    calc (1 + q ^ 4) ^ 2
        = (2 * q * lemniscateSinDeriv (lemniscatePetalLength / 4) / (1 + q ^ 4)) ^ 2 *
            (1 + q ^ 4) ^ 2 := by rw [← h1', one_pow, one_mul]
      _ = 4 * q ^ 2 * lemniscateSinDeriv (lemniscatePetalLength / 4) ^ 2 := by
            field_simp [hden]; ring
      _ = 4 * q ^ 2 * (1 - q ^ 4) := by rw [hq_sq]
  have hq_quad_sq : (q ^ 4 + 2 * q ^ 2 - 1) ^ 2 = 0 := by linear_combination hq_eq
  have hq_quad : q ^ 4 + 2 * q ^ 2 - 1 = 0 := sq_eq_zero_iff.mp hq_quad_sq
  calc 1 - 6 * q ^ 4 + q ^ 8 = (q ^ 4 - 2 * q ^ 2 - 1) * (q ^ 4 + 2 * q ^ 2 - 1) := by ring
    _ = 0 := by rw [hq_quad, mul_zero]

/-- **Ruler-and-compass arc-halving construction** relative to `P₀` (Section 2.1, Figs. 3--6):
if $s \in [0, \omega / 2]$ and `lemniscatePointAtArcLength s` is constructible from `P₀`, then
`lemniscatePointAtArcLength (s / 2)` is constructible from `P₀` and satisfies
$2 s(\varphi(s/2)) = s(\varphi(s))$. -/
theorem constructibleFrom_lemniscateHalf_of {P₀ : Set (EuclideanSpace ℝ (Fin 2))}
    (hO : ConstructibleFrom P₀ originPoint) (hI : ConstructibleFrom P₀ unitXPoint)
    {s : ℝ} (hs : s ∈ Icc 0 (lemniscatePetalLength / 2))
    (hp : ConstructibleFrom P₀ (lemniscatePointAtArcLength s)) :
    ConstructibleFrom P₀ (lemniscatePointAtArcLength (s / 2)) ∧
      2 * lemniscateArcLength (lemniscateSin (s / 2)) = lemniscateArcLength (lemniscateSin s) := by
  have hu_c : ConstructibleFrom P₀ (planarPoint (lemniscateSin s) 0) :=
    (constructibleFrom_lemniscatePointAtArcLength_iff hO hI s).mp hp
  set u : ℝ := lemniscateSin s
  set r : ℝ := lemniscateSin (s / 2)
  have hω := lemniscatePetalLength_pos
  have hs_wide : s ∈ Icc (-(lemniscatePetalLength / 2)) (lemniscatePetalLength / 2) :=
    ⟨by linarith [hs.1], hs.2⟩
  have hs2_wide : s / 2 ∈ Icc (-(lemniscatePetalLength / 2)) (lemniscatePetalLength / 2) :=
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hzero_wide : (0 : ℝ) ∈ Icc (-(lemniscatePetalLength / 2)) (lemniscatePetalLength / 2) :=
    ⟨by linarith, by linarith⟩
  have hu_nn : 0 ≤ u := by
    simpa [u, lemniscateSin_zero] using
      strictMonoOn_lemniscateSin.monotoneOn hzero_wide hs_wide hs.1
  have hu_le : u ≤ 1 := (abs_le.mp (lemniscateSin_abs_le_one s)).2
  have hr_nn : 0 ≤ r := by
    simpa [r, lemniscateSin_zero] using
      strictMonoOn_lemniscateSin.monotoneOn hzero_wide hs2_wide (by linarith [hs.1])
  have hr_le : r ≤ 1 := (abs_le.mp (lemniscateSin_abs_le_one (s / 2))).2
  have hdup : u = 2 * r * lemniscateSinDeriv (s / 2) / (1 + r ^ 4) := by
    have h := lemniscateSin_add (s / 2) (s / 2)
    have hs_eq : s / 2 + s / 2 = s := by ring
    rw [hs_eq] at h
    dsimp [u, r]
    rw [h]
    ring
  have hderiv_sq : lemniscateSinDeriv (s / 2) ^ 2 = 1 - r ^ 4 := lemniscateSinDeriv_sq (s / 2)
  have hdeg8 : u ^ 2 * r ^ 8 + 4 * r ^ 6 + 2 * u ^ 2 * r ^ 4 - 4 * r ^ 2 + u ^ 2 = 0 := by
    have hden_ne : 1 + r ^ 4 ≠ 0 := by positivity
    have hu_sq : u ^ 2 * (1 + r ^ 4) ^ 2 = 4 * r ^ 2 * (1 - r ^ 4) := by
      calc u ^ 2 * (1 + r ^ 4) ^ 2
          = (2 * r * lemniscateSinDeriv (s / 2) / (1 + r ^ 4)) ^ 2 * (1 + r ^ 4) ^ 2 := by
              rw [hdup]
        _ = 4 * r ^ 2 * lemniscateSinDeriv (s / 2) ^ 2 := by field_simp [hden_ne]; ring
        _ = 4 * r ^ 2 * (1 - r ^ 4) := by rw [hderiv_sq]
    linear_combination hu_sq
  have hr_c : ConstructibleFrom P₀ (planarPoint r 0) := by
    by_cases hu0 : u = 0
    · have hs0 : s = 0 :=
        strictMonoOn_lemniscateSin.injOn hs_wide hzero_wide
          (by simpa [u, lemniscateSin_zero] using hu0)
      have hr0 : r = 0 := by simp [r, hs0, lemniscateSin_zero]
      rw [hr0]
      exact hO
    · -- Solve the RAT quadratic `T^2 + 2 * a * T - 1 = 0` for `T = r^2`
      set a : ℝ := (1 + √(1 - u ^ 4)) / u ^ 2
      have hu2_ne : u ^ 2 ≠ 0 := pow_ne_zero 2 hu0
      have hu4_le : u ^ 4 ≤ 1 := by
        have h1 : u ^ 2 ≤ 1 := by nlinarith
        nlinarith
      have hsq_u4 : (√(1 - u ^ 4)) ^ 2 = 1 - u ^ 4 := Real.sq_sqrt (by linarith)
      have ha_c : ConstructibleFrom P₀ (planarPoint a 0) := by
        have hu2_c : ConstructibleFrom P₀ (planarPoint (u ^ 2) 0) := by
          simpa [sq] using constructibleFrom_real_mul hO hI hu_c hu_c
        have hu4_c : ConstructibleFrom P₀ (planarPoint (u ^ 4) 0) := by
          have : u ^ 4 = u ^ 2 * u ^ 2 := by ring
          rw [this]
          exact constructibleFrom_real_mul hO hI hu2_c hu2_c
        exact constructibleFrom_real_div hO hI
          (constructibleFrom_real_add hO hI hI
            (constructibleFrom_real_sqrt hO hI (by linarith)
              (constructibleFrom_real_sub hO hI hI hu4_c)))
          hu2_c hu2_ne
      have hquad : (r ^ 2) ^ 2 + (2 * a) * (r ^ 2) + (-1) = 0 := by
        have hrad_sq : (2 * r ^ 2 * √(1 - u ^ 4)) ^ 2 =
            (u ^ 2 * (1 - r ^ 4) - 2 * r ^ 2) ^ 2 := by
          calc (2 * r ^ 2 * √(1 - u ^ 4)) ^ 2
              = 4 * r ^ 4 * (√(1 - u ^ 4)) ^ 2 := by ring
            _ = 4 * r ^ 4 * (1 - u ^ 4) := by rw [hsq_u4]
            _ = (u ^ 2 * (1 - r ^ 4) - 2 * r ^ 2) ^ 2 -
                  u ^ 2 * (u ^ 2 * r ^ 8 + 4 * r ^ 6 + 2 * u ^ 2 * r ^ 4 - 4 * r ^ 2 + u ^ 2) := by
                    ring
            _ = (u ^ 2 * (1 - r ^ 4) - 2 * r ^ 2) ^ 2 := by rw [hdeg8]; ring
        have hq_wide : lemniscatePetalLength / 4 ∈
            Icc (-(lemniscatePetalLength / 2)) (lemniscatePetalLength / 2) :=
          ⟨by linarith, by linarith⟩
        have hr_le_quarter : r ≤ lemniscateSin (lemniscatePetalLength / 4) :=
          strictMonoOn_lemniscateSin.monotoneOn hs2_wide hq_wide (by linarith [hs.2])
        have hquarter_val := quarter_petal_lemniscateSin_poly
        have hpoly_nn : 0 ≤ 1 - 6 * r ^ 4 + r ^ 8 := by
          have hr4_le : r ^ 4 ≤ lemniscateSin (lemniscatePetalLength / 4) ^ 4 :=
            pow_le_pow_left₀ hr_nn hr_le_quarter 4
          have hr4_le1 : r ^ 4 ≤ 1 := by nlinarith
          have hq4_le1 : lemniscateSin (lemniscatePetalLength / 4) ^ 4 ≤ 1 := by
            have := lemniscateSin_sq_le_one (lemniscatePetalLength / 4)
            nlinarith
          have : (1 - 6 * r ^ 4 + r ^ 8) -
              (1 - 6 * lemniscateSin (lemniscatePetalLength / 4) ^ 4 +
                lemniscateSin (lemniscatePetalLength / 4) ^ 8) =
              (lemniscateSin (lemniscatePetalLength / 4) ^ 4 - r ^ 4) *
                (6 - (r ^ 4 + lemniscateSin (lemniscatePetalLength / 4) ^ 4)) := by ring
          nlinarith
        have hrhs_nn : 0 ≤ u ^ 2 * (1 - r ^ 4) - 2 * r ^ 2 := by
          have hmul : (1 + r ^ 4) ^ 2 * (u ^ 2 * (1 - r ^ 4) - 2 * r ^ 2) =
              2 * r ^ 2 * (1 - 6 * r ^ 4 + r ^ 8) +
                (1 - r ^ 4) *
                  (u ^ 2 * r ^ 8 + 4 * r ^ 6 + 2 * u ^ 2 * r ^ 4 - 4 * r ^ 2 + u ^ 2) := by
            ring
          rw [hdeg8, mul_zero, add_zero] at hmul
          have hprod_nn : 0 ≤ (1 + r ^ 4) ^ 2 * (u ^ 2 * (1 - r ^ 4) - 2 * r ^ 2) := by
            rw [hmul]
            positivity
          exact nonneg_of_mul_nonneg_right hprod_nn (by positivity)
        have hrad_eq : 2 * r ^ 2 * √(1 - u ^ 4) = u ^ 2 * (1 - r ^ 4) - 2 * r ^ 2 :=
          (sq_eq_sq₀ (by positivity) hrhs_nn).mp hrad_sq
        dsimp [a]
        field_simp [hu2_ne]
        linear_combination hrad_eq
      have htwo : ConstructibleFrom P₀ (planarPoint 2 0) := by
        convert constructibleFrom_real_add hO hI hI hI using 2
        norm_num
      have hr2_c : ConstructibleFrom P₀ (planarPoint (r ^ 2) 0) :=
        constructibleFrom_real_rat_roots hO hI
          (constructibleFrom_real_mul hO hI htwo ha_c)
          (constructibleFrom_real_neg hO hI hI) hquad
      rw [← Real.sqrt_sq hr_nn]
      exact constructibleFrom_real_sqrt hO hI (sq_nonneg r) hr2_c
  refine ⟨(constructibleFrom_lemniscatePointAtArcLength_iff hO hI (s / 2)).mpr hr_c, ?_⟩
  rw [lemniscateArcLength_lemniscateSin hs2_wide, lemniscateArcLength_lemniscateSin hs_wide]
  ring

/-- **Relative ruler-and-compass arc-halving construction** (Section 2.1, lines 251--254,
Figs. 3--6): given `{O, I}` and any lemniscate point `lemniscatePointAtArcLength s` with
$s \in [0, \omega/2]$, the half-arc point `lemniscatePointAtArcLength (s / 2)` is constructible from
`{O, I} ∪ {lemniscatePointAtArcLength s}` and satisfies $2 s(\varphi(s/2)) = s(\varphi(s))$. -/
theorem constructibleFrom_lemniscateHalf {s : ℝ} (hs : s ∈ Icc 0 (lemniscatePetalLength / 2)) :
    ConstructibleFrom ({originPoint, unitXPoint} ∪ {lemniscatePointAtArcLength s})
        (lemniscatePointAtArcLength (s / 2)) ∧
      2 * lemniscateArcLength (lemniscateSin (s / 2)) = lemniscateArcLength (lemniscateSin s) :=
  constructibleFrom_lemniscateHalf_of
    (ConstructibleFrom.of_mem (by simp))
    (ConstructibleFrom.of_mem (by simp))
    hs
    (ConstructibleFrom.of_mem (by simp))

/-- **Ruler-and-compass arc-halving construction** (Section 2.1, Figs. 3--6): if
$s \in [0, \omega / 2]$ and `lemniscatePointAtArcLength s` is constructible, then the half-arc
point `lemniscatePointAtArcLength (s / 2)` is constructible and satisfies
$2 s(\varphi(s/2)) = s(\varphi(s))$. -/
theorem constructible_lemniscateHalf {s : ℝ} (hs : s ∈ Icc 0 (lemniscatePetalLength / 2))
    (hp : ConstructiblePoint (lemniscatePointAtArcLength s)) :
    ConstructiblePoint (lemniscatePointAtArcLength (s / 2)) ∧
      2 * lemniscateArcLength (lemniscateSin (s / 2)) = lemniscateArcLength (lemniscateSin s) :=
  constructibleFrom_lemniscateHalf_of constructiblePoint_origin constructiblePoint_unitX hs hp

/-- **Complementary half-arc construction** relative to `P₀` (Section 2.1, lines 253--254 and
286--294, Fig. 3): for $s \in [0, \omega/2]$, the second quadratic factor
$T^2 + 2(\sec(2\varphi) - \tan(2\varphi))T - 1 = 0$ constructs the point
`lemniscatePointAtArcLength ((s + ω) / 2)` halving the complementary petal arc from $u_\varphi$
through $I$ back to $O$, satisfying $2 s(\varphi((s + \omega)/2)) = \omega - s(\varphi(s))$. -/
theorem constructibleFrom_lemniscateHalf_complement_of {P₀ : Set (EuclideanSpace ℝ (Fin 2))}
    (hO : ConstructibleFrom P₀ originPoint) (hI : ConstructibleFrom P₀ unitXPoint)
    {s : ℝ} (hs : s ∈ Icc 0 (lemniscatePetalLength / 2))
    (hp : ConstructibleFrom P₀ (lemniscatePointAtArcLength s)) :
    ConstructibleFrom P₀ (lemniscatePointAtArcLength ((s + lemniscatePetalLength) / 2)) ∧
      2 * lemniscateArcLength (lemniscateSin ((s + lemniscatePetalLength) / 2)) =
        lemniscatePetalLength - lemniscateArcLength (lemniscateSin s) := by
  have hu_c : ConstructibleFrom P₀ (planarPoint (lemniscateSin s) 0) :=
    (constructibleFrom_lemniscatePointAtArcLength_iff hO hI s).mp hp
  set u : ℝ := lemniscateSin s
  set s' : ℝ := (lemniscatePetalLength - s) / 2
  set r' : ℝ := lemniscateSin ((s + lemniscatePetalLength) / 2)
  have hω := lemniscatePetalLength_pos
  have hs_wide : s ∈ Icc (-(lemniscatePetalLength / 2)) (lemniscatePetalLength / 2) :=
    ⟨by linarith [hs.1], hs.2⟩
  have hs'_mem : s' ∈ Icc (lemniscatePetalLength / 4) (lemniscatePetalLength / 2) :=
    ⟨by dsimp [s']; linarith [hs.2], by dsimp [s']; linarith [hs.1]⟩
  have hs'_wide : s' ∈ Icc (-(lemniscatePetalLength / 2)) (lemniscatePetalLength / 2) :=
    ⟨by linarith [hs'_mem.1], hs'_mem.2⟩
  have hzero_wide : (0 : ℝ) ∈ Icc (-(lemniscatePetalLength / 2)) (lemniscatePetalLength / 2) :=
    ⟨by linarith, by linarith⟩
  have hr'_eq : r' = lemniscateSin s' := by
    have heq : (s + lemniscatePetalLength) / 2 = lemniscatePetalLength - s' := by
      dsimp [s']; ring
    have h1 := lemniscateSin_antiperiodic (-s')
    rw [neg_add_eq_sub, lemniscateSin_neg] at h1
    dsimp [r']
    rw [heq]
    linarith
  have hr'_nn : 0 ≤ r' := by
    rw [hr'_eq]
    simpa [lemniscateSin_zero] using
      strictMonoOn_lemniscateSin.monotoneOn hzero_wide hs'_wide (by linarith [hs'_mem.1])
  have hr'_le : r' ≤ 1 := (abs_le.mp (lemniscateSin_abs_le_one _)).2
  have hu_eq_sin_2s' : u = lemniscateSin (2 * s') := by
    have h2s' : 2 * s' = lemniscatePetalLength - s := by dsimp [s']; ring
    have h1 := lemniscateSin_antiperiodic (-s)
    rw [neg_add_eq_sub, lemniscateSin_neg] at h1
    dsimp [u]
    rw [h2s']
    linarith
  have hdup : u = 2 * r' * lemniscateSinDeriv s' / (1 + r' ^ 4) := by
    have h := lemniscateSin_add s' s'
    have h2 : s' + s' = 2 * s' := by ring
    rw [h2, ← hu_eq_sin_2s'] at h
    rw [h, hr'_eq]
    ring
  have hderiv_sq : lemniscateSinDeriv s' ^ 2 = 1 - r' ^ 4 := by
    rw [hr'_eq, lemniscateSinDeriv_sq s']
  have hdeg8 : u ^ 2 * r' ^ 8 + 4 * r' ^ 6 + 2 * u ^ 2 * r' ^ 4 - 4 * r' ^ 2 + u ^ 2 = 0 := by
    have hden_ne : 1 + r' ^ 4 ≠ 0 := by positivity
    have hu_sq : u ^ 2 * (1 + r' ^ 4) ^ 2 = 4 * r' ^ 2 * (1 - r' ^ 4) := by
      calc u ^ 2 * (1 + r' ^ 4) ^ 2
          = (2 * r' * lemniscateSinDeriv s' / (1 + r' ^ 4)) ^ 2 * (1 + r' ^ 4) ^ 2 := by
              rw [hdup]
        _ = 4 * r' ^ 2 * lemniscateSinDeriv s' ^ 2 := by field_simp [hden_ne]; ring
        _ = 4 * r' ^ 2 * (1 - r' ^ 4) := by rw [hderiv_sq]
    linear_combination hu_sq
  have hr'_c : ConstructibleFrom P₀ (planarPoint r' 0) := by
    by_cases hu0 : u = 0
    · have hs0 : s = 0 :=
        strictMonoOn_lemniscateSin.injOn hs_wide hzero_wide
          (by simpa [u, lemniscateSin_zero] using hu0)
      have hr'1 : r' = 1 := by simp [r', hs0, lemniscateSin_half_petalLength]
      rw [hr'1]
      exact hI
    · set b : ℝ := (1 - √(1 - u ^ 4)) / u ^ 2
      have hu2_ne : u ^ 2 ≠ 0 := pow_ne_zero 2 hu0
      have hu4_le : u ^ 4 ≤ 1 := by
        have h1 : u ^ 2 ≤ 1 := lemniscateSin_sq_le_one s
        nlinarith
      have hsq_u4 : (√(1 - u ^ 4)) ^ 2 = 1 - u ^ 4 := Real.sq_sqrt (by linarith)
      have hb_c : ConstructibleFrom P₀ (planarPoint b 0) := by
        have hu2_c : ConstructibleFrom P₀ (planarPoint (u ^ 2) 0) := by
          simpa [sq] using constructibleFrom_real_mul hO hI hu_c hu_c
        have hu4_c : ConstructibleFrom P₀ (planarPoint (u ^ 4) 0) := by
          have : u ^ 4 = u ^ 2 * u ^ 2 := by ring
          rw [this]
          exact constructibleFrom_real_mul hO hI hu2_c hu2_c
        exact constructibleFrom_real_div hO hI
          (constructibleFrom_real_sub hO hI hI
            (constructibleFrom_real_sqrt hO hI (by linarith)
              (constructibleFrom_real_sub hO hI hI hu4_c)))
          hu2_c hu2_ne
      have hquad : (r' ^ 2) ^ 2 + (2 * b) * (r' ^ 2) + (-1) = 0 := by
        have hrad_sq : (2 * r' ^ 2 * √(1 - u ^ 4)) ^ 2 =
            (2 * r' ^ 2 - u ^ 2 * (1 - r' ^ 4)) ^ 2 := by
          calc (2 * r' ^ 2 * √(1 - u ^ 4)) ^ 2
              = 4 * r' ^ 4 * (√(1 - u ^ 4)) ^ 2 := by ring
            _ = 4 * r' ^ 4 * (1 - u ^ 4) := by rw [hsq_u4]
            _ = (2 * r' ^ 2 - u ^ 2 * (1 - r' ^ 4)) ^ 2 -
                  u ^ 2 * (u ^ 2 * r' ^ 8 + 4 * r' ^ 6 + 2 * u ^ 2 * r' ^ 4 -
                    4 * r' ^ 2 + u ^ 2) := by ring
            _ = (2 * r' ^ 2 - u ^ 2 * (1 - r' ^ 4)) ^ 2 := by rw [hdeg8]; ring
        have hq_wide : lemniscatePetalLength / 4 ∈
            Icc (-(lemniscatePetalLength / 2)) (lemniscatePetalLength / 2) :=
          ⟨by linarith, by linarith⟩
        have hquarter_le_r' : lemniscateSin (lemniscatePetalLength / 4) ≤ r' := by
          rw [hr'_eq]
          exact strictMonoOn_lemniscateSin.monotoneOn hq_wide hs'_wide hs'_mem.1
        have hq_nn : 0 ≤ lemniscateSin (lemniscatePetalLength / 4) := by
          simpa [lemniscateSin_zero] using
            strictMonoOn_lemniscateSin.monotoneOn hzero_wide hq_wide (by positivity)
        have hpoly_np : 1 - 6 * r' ^ 4 + r' ^ 8 ≤ 0 := by
          have hq4_le : lemniscateSin (lemniscatePetalLength / 4) ^ 4 ≤ r' ^ 4 :=
            pow_le_pow_left₀ hq_nn hquarter_le_r' 4
          have hr4_le1 : r' ^ 4 ≤ 1 := by nlinarith
          have hq4_le1 : lemniscateSin (lemniscatePetalLength / 4) ^ 4 ≤ 1 := by
            have := lemniscateSin_sq_le_one (lemniscatePetalLength / 4)
            nlinarith
          have hdiff : (1 - 6 * r' ^ 4 + r' ^ 8) -
              (1 - 6 * lemniscateSin (lemniscatePetalLength / 4) ^ 4 +
                lemniscateSin (lemniscatePetalLength / 4) ^ 8) =
              -(r' ^ 4 - lemniscateSin (lemniscatePetalLength / 4) ^ 4) *
                (6 - (r' ^ 4 + lemniscateSin (lemniscatePetalLength / 4) ^ 4)) := by ring
          nlinarith [quarter_petal_lemniscateSin_poly]
        have hrhs_nn : 0 ≤ 2 * r' ^ 2 - u ^ 2 * (1 - r' ^ 4) := by
          have hmul : (1 + r' ^ 4) ^ 2 * (2 * r' ^ 2 - u ^ 2 * (1 - r' ^ 4)) =
              2 * r' ^ 2 * (-(1 - 6 * r' ^ 4 + r' ^ 8)) -
                (1 - r' ^ 4) *
                  (u ^ 2 * r' ^ 8 + 4 * r' ^ 6 + 2 * u ^ 2 * r' ^ 4 - 4 * r' ^ 2 + u ^ 2) := by
            ring
          rw [hdeg8, mul_zero, sub_zero] at hmul
          have hprod_nn : 0 ≤ (1 + r' ^ 4) ^ 2 * (2 * r' ^ 2 - u ^ 2 * (1 - r' ^ 4)) := by
            rw [hmul]
            have : 0 ≤ -(1 - 6 * r' ^ 4 + r' ^ 8) := by linarith
            positivity
          exact nonneg_of_mul_nonneg_right hprod_nn (by positivity)
        have hrad_eq : 2 * r' ^ 2 * √(1 - u ^ 4) = 2 * r' ^ 2 - u ^ 2 * (1 - r' ^ 4) :=
          (sq_eq_sq₀ (by positivity) hrhs_nn).mp hrad_sq
        dsimp [b]
        field_simp [hu2_ne]
        linear_combination -hrad_eq
      have htwo : ConstructibleFrom P₀ (planarPoint 2 0) := by
        convert constructibleFrom_real_add hO hI hI hI using 2
        norm_num
      have hr2_c : ConstructibleFrom P₀ (planarPoint (r' ^ 2) 0) :=
        constructibleFrom_real_rat_roots hO hI
          (constructibleFrom_real_mul hO hI htwo hb_c)
          (constructibleFrom_real_neg hO hI hI) hquad
      rw [← Real.sqrt_sq hr'_nn]
      exact constructibleFrom_real_sqrt hO hI (sq_nonneg r') hr2_c
  refine ⟨(constructibleFrom_lemniscatePointAtArcLength_iff hO hI
    ((s + lemniscatePetalLength) / 2)).mpr hr'_c, ?_⟩
  change 2 * lemniscateArcLength r' = lemniscatePetalLength - lemniscateArcLength (lemniscateSin s)
  rw [hr'_eq, lemniscateArcLength_lemniscateSin hs'_wide, lemniscateArcLength_lemniscateSin hs_wide]
  dsimp [s']
  ring

/-- **Relative complementary half-arc construction** (Section 2.1, lines 253--254 and 286--294):
given `{O, I}` and any `lemniscatePointAtArcLength s` with $s \in [0, \omega/2]$, the complementary
half-arc point `lemniscatePointAtArcLength ((s + ω) / 2)` is constructible from
`{O, I} ∪ {lemniscatePointAtArcLength s}`. -/
theorem constructibleFrom_lemniscateHalf_complement {s : ℝ}
    (hs : s ∈ Icc 0 (lemniscatePetalLength / 2)) :
    ConstructibleFrom ({originPoint, unitXPoint} ∪ {lemniscatePointAtArcLength s})
        (lemniscatePointAtArcLength ((s + lemniscatePetalLength) / 2)) ∧
      2 * lemniscateArcLength (lemniscateSin ((s + lemniscatePetalLength) / 2)) =
        lemniscatePetalLength - lemniscateArcLength (lemniscateSin s) :=
  constructibleFrom_lemniscateHalf_complement_of
    (ConstructibleFrom.of_mem (by simp))
    (ConstructibleFrom.of_mem (by simp))
    hs
    (ConstructibleFrom.of_mem (by simp))

/-- **Complementary half-arc construction** (Section 2.1, lines 253--254, Fig. 3): if
$s \in [0, \omega / 2]$ and `lemniscatePointAtArcLength s` is constructible, then the
complementary half-arc point `lemniscatePointAtArcLength ((s + ω) / 2)` is constructible and
satisfies $2 s(\varphi((s + \omega)/2)) = \omega - s(\varphi(s))$. -/
theorem constructible_lemniscateHalf_complement {s : ℝ}
    (hs : s ∈ Icc 0 (lemniscatePetalLength / 2))
    (hp : ConstructiblePoint (lemniscatePointAtArcLength s)) :
    ConstructiblePoint (lemniscatePointAtArcLength ((s + lemniscatePetalLength) / 2)) ∧
      2 * lemniscateArcLength (lemniscateSin ((s + lemniscatePetalLength) / 2)) =
        lemniscatePetalLength - lemniscateArcLength (lemniscateSin s) :=
  constructibleFrom_lemniscateHalf_complement_of
    constructiblePoint_origin constructiblePoint_unitX hs hp

/-! ### Section 2.2: Doubling lemniscate arcs -/

/-- Trigonometric identity from Section 2.2 (line 399):
$\sec(2\varphi) + \tan(2\varphi) = \tan(\varphi + \pi/4)$ whenever $\cos(2\varphi) \ne 0$ and
$\cos(\varphi + \pi/4) \ne 0$. -/
theorem sec_add_tan_eq_tan_add_pi_div_four (φ : ℝ)
    (hcos2 : cos (2 * φ) ≠ 0) (hcos_pi4 : cos (φ + π / 4) ≠ 0) :
    1 / cos (2 * φ) + tan (2 * φ) = tan (φ + π / 4) := by
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
  have h2 : (√2 : ℝ) ≠ 0 := by positivity
  have hsqrt2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcos2_eq : cos (2 * φ) = (cos φ - sin φ) * (cos φ + sin φ) := by
    rw [cos_two_mul']
    ring
  have hsin2_eq : sin (2 * φ) = 2 * sin φ * cos φ := sin_two_mul φ
  have hcos_p : cos (φ + π / 4) = (cos φ - sin φ) / √2 := by
    rw [cos_add, Real.cos_pi_div_four, Real.sin_pi_div_four]
    field_simp [h2]
    rw [hsqrt2]
  have hsin_p : sin (φ + π / 4) = (cos φ + sin φ) / √2 := by
    rw [sin_add, Real.cos_pi_div_four, Real.sin_pi_div_four]
    field_simp [h2]
    rw [hsqrt2]
    ring
  have hcos_diff : cos φ - sin φ ≠ 0 := by
    intro h
    rw [h, zero_div] at hcos_p
    exact hcos_pi4 hcos_p
  rw [hcos_p, hsin_p]
  field_simp [hcos2, hcos_pi4, h2, hcos_diff]
  have hsc : sin φ ^ 2 + cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  rw [hsin2_eq, hcos2_eq, ← hsc]
  ring

/-- **Ruler-and-compass arc-doubling construction** relative to `P₀` (Section 2.2, Fig. 7). -/
theorem constructibleFrom_lemniscateDouble_of {P₀ : Set (EuclideanSpace ℝ (Fin 2))}
    (hO : ConstructibleFrom P₀ originPoint) (hI : ConstructibleFrom P₀ unitXPoint)
    {s : ℝ} (hp : ConstructibleFrom P₀ (lemniscatePointAtArcLength s)) :
    ConstructibleFrom P₀ (lemniscatePointAtArcLength (2 * s)) := by
  have hr_c : ConstructibleFrom P₀ (planarPoint (lemniscateSin s) 0) :=
    (constructibleFrom_lemniscatePointAtArcLength_iff hO hI s).mp hp
  set r : ℝ := lemniscateSin s
  have hr2 : r ^ 2 ≤ 1 := lemniscateSin_sq_le_one s
  have hr4 : r ^ 4 ≤ 1 := by nlinarith
  have hdup : lemniscateSin (2 * s) = 2 * r * lemniscateSinDeriv s / (1 + r ^ 4) := by
    have h := lemniscateSin_add s s
    have hs2 : s + s = 2 * s := by ring
    rw [hs2] at h
    dsimp [r]
    rw [h]
    ring
  have hderiv_sq : lemniscateSinDeriv s ^ 2 = 1 - r ^ 4 := lemniscateSinDeriv_sq s
  have hr2_c : ConstructibleFrom P₀ (planarPoint (r ^ 2) 0) := by
    simpa [sq] using constructibleFrom_real_mul hO hI hr_c hr_c
  have hr4_c : ConstructibleFrom P₀ (planarPoint (r ^ 4) 0) := by
    have : r ^ 4 = r ^ 2 * r ^ 2 := by ring
    rw [this]
    exact constructibleFrom_real_mul hO hI hr2_c hr2_c
  have hsqrt_c : ConstructibleFrom P₀ (planarPoint (√(1 - r ^ 4)) 0) :=
    constructibleFrom_real_sqrt hO hI (by linarith) (constructibleFrom_real_sub hO hI hI hr4_c)
  have hderiv_c : ConstructibleFrom P₀ (planarPoint (lemniscateSinDeriv s) 0) := by
    have habs : |lemniscateSinDeriv s| = √(1 - r ^ 4) := by
      rw [← Real.sqrt_sq_eq_abs, hderiv_sq]
    rcases le_total 0 (lemniscateSinDeriv s) with hd0 | hd0
    · rw [← abs_of_nonneg hd0, habs]
      exact hsqrt_c
    · have : lemniscateSinDeriv s = -√(1 - r ^ 4) := by
        rw [← habs, abs_of_nonpos hd0, neg_neg]
      rw [this]
      exact constructibleFrom_real_neg hO hI hsqrt_c
  have htwo : ConstructibleFrom P₀ (planarPoint 2 0) := by
    convert constructibleFrom_real_add hO hI hI hI using 2
    norm_num
  have hu_c : ConstructibleFrom P₀ (planarPoint (lemniscateSin (2 * s)) 0) := by
    rw [hdup]
    exact constructibleFrom_real_div hO hI
      (constructibleFrom_real_mul hO hI (constructibleFrom_real_mul hO hI htwo hr_c) hderiv_c)
      (constructibleFrom_real_add hO hI hI hr4_c)
      (by positivity)
  exact (constructibleFrom_lemniscatePointAtArcLength_iff hO hI (2 * s)).mpr hu_c

/-- **Relative ruler-and-compass arc-doubling construction** (Section 2.2, line 397, Fig. 7):
given `{O, I}` and any lemniscate point `lemniscatePointAtArcLength s`, the doubled-arc point
`lemniscatePointAtArcLength (2 * s)` is constructible from
`{O, I} ∪ {lemniscatePointAtArcLength s}`. -/
theorem constructibleFrom_lemniscateDouble (s : ℝ) :
    ConstructibleFrom ({originPoint, unitXPoint} ∪ {lemniscatePointAtArcLength s})
      (lemniscatePointAtArcLength (2 * s)) :=
  constructibleFrom_lemniscateDouble_of
    (ConstructibleFrom.of_mem (by simp))
    (ConstructibleFrom.of_mem (by simp))
    (ConstructibleFrom.of_mem (by simp))

/-- **Ruler-and-compass arc-doubling construction** (Section 2.2, Fig. 7): if
`lemniscatePointAtArcLength s` is constructible, then `lemniscatePointAtArcLength (2 * s)` is
constructible. -/
theorem constructible_lemniscateDouble {s : ℝ}
    (hp : ConstructiblePoint (lemniscatePointAtArcLength s)) :
    ConstructiblePoint (lemniscatePointAtArcLength (2 * s)) :=
  constructibleFrom_lemniscateDouble_of constructiblePoint_origin constructiblePoint_unitX hp

/-! ### Section 2.3: Addition and subtraction of lemniscate arcs -/

/-- **RAT quadratic equation for arc addition and subtraction** (Section 2.3, lines 467--478):
$t = \frac{r\sqrt{1 - u^4} + u\sqrt{1 - r^4}}{1 + r^2 u^2}$ and
$v = \frac{r\sqrt{1 - u^4} - u\sqrt{1 - r^4}}{1 + r^2 u^2}$ are the two roots of
$X^2 + B X + C = 0$ where $B = \frac{-2r\sqrt{1 - u^4}}{1 + r^2 u^2}$ and
$C = \frac{r^2 - u^2}{1 + r^2 u^2}$. -/
theorem arcAddSub_quadratic_coeffs {r u : ℝ} (hr : r ^ 4 ≤ 1) (hu : u ^ 4 ≤ 1) :
    let B : ℝ := (-2 * r * √(1 - u ^ 4)) / (1 + r ^ 2 * u ^ 2)
    let C : ℝ := (r ^ 2 - u ^ 2) / (1 + r ^ 2 * u ^ 2)
    let t : ℝ := (r * √(1 - u ^ 4) + u * √(1 - r ^ 4)) / (1 + r ^ 2 * u ^ 2)
    let v : ℝ := (r * √(1 - u ^ 4) - u * √(1 - r ^ 4)) / (1 + r ^ 2 * u ^ 2)
    t + v = -B ∧ t * v = C ∧ t ^ 2 + B * t + C = 0 ∧ v ^ 2 + B * v + C = 0 := by
  dsimp only
  have hden : 1 + r ^ 2 * u ^ 2 ≠ 0 := by positivity
  have hsqr : (√(1 - r ^ 4)) ^ 2 = 1 - r ^ 4 := Real.sq_sqrt (by linarith)
  have hsqu : (√(1 - u ^ 4)) ^ 2 = 1 - u ^ 4 := Real.sq_sqrt (by linarith)
  have hsum : (r * √(1 - u ^ 4) + u * √(1 - r ^ 4)) / (1 + r ^ 2 * u ^ 2) +
      (r * √(1 - u ^ 4) - u * √(1 - r ^ 4)) / (1 + r ^ 2 * u ^ 2) =
      -((-2 * r * √(1 - u ^ 4)) / (1 + r ^ 2 * u ^ 2)) := by
    field_simp [hden]
    ring
  have hprod : ((r * √(1 - u ^ 4) + u * √(1 - r ^ 4)) / (1 + r ^ 2 * u ^ 2)) *
      ((r * √(1 - u ^ 4) - u * √(1 - r ^ 4)) / (1 + r ^ 2 * u ^ 2)) =
      (r ^ 2 - u ^ 2) / (1 + r ^ 2 * u ^ 2) := by
    field_simp [hden]
    calc (r * √(1 - u ^ 4) + u * √(1 - r ^ 4)) * (r * √(1 - u ^ 4) - u * √(1 - r ^ 4))
        = r ^ 2 * (√(1 - u ^ 4)) ^ 2 - u ^ 2 * (√(1 - r ^ 4)) ^ 2 := by ring
      _ = r ^ 2 * (1 - u ^ 4) - u ^ 2 * (1 - r ^ 4) := by rw [hsqu, hsqr]
      _ = (1 + r ^ 2 * u ^ 2) * (r ^ 2 - u ^ 2) := by ring
  have hB : (-2 * r * √(1 - u ^ 4)) / (1 + r ^ 2 * u ^ 2) =
      -((r * √(1 - u ^ 4) + u * √(1 - r ^ 4)) / (1 + r ^ 2 * u ^ 2) +
        (r * √(1 - u ^ 4) - u * √(1 - r ^ 4)) / (1 + r ^ 2 * u ^ 2)) := by
    linear_combination -hsum
  refine ⟨hsum, hprod, ?_, ?_⟩
  · rw [hB, ← hprod]
    ring
  · rw [hB, ← hprod]
    ring

/-- **Trigonometric expressions for $C$ and $B^2$** (Section 2.3, lines 488--500): when
$r^2 = \cos(2\theta) = \tan\alpha$ and $u^2 = \cos(2\varphi) = \tan\beta$,
$$C = \frac{r^2 - u^2}{1 + r^2 u^2} = \tan(\alpha - \beta), \qquad
B^2 = \frac{4 r^2 (1 - u^4)}{(1 + r^2 u^2)^2} =
2\sin(2\alpha)\cos(2\beta)\sec^2(\alpha - \beta).$$ -/
theorem arcAddSub_trig_formulas {α β : ℝ}
    (hca : cos α ≠ 0) (hcb : cos β ≠ 0) (hcab : cos (α - β) ≠ 0) :
    (tan α - tan β) / (1 + tan α * tan β) = tan (α - β) ∧
      4 * tan α * (1 - tan β ^ 2) / (1 + tan α * tan β) ^ 2 =
        2 * sin (2 * α) * cos (2 * β) / cos (α - β) ^ 2 := by
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos,
    sin_sub, cos_sub, sin_two_mul, cos_two_mul']
  have h1 : cos α * cos β + sin α * sin β ≠ 0 := by
    simpa [cos_sub] using hcab
  constructor
  · field_simp [hca, hcb, hcab, h1]
  · field_simp [hca, hcb, hcab, h1]
    ring

/-- **Ruler-and-compass arc addition** relative to `P₀` (Section 2.3, Figs. 8--11). -/
theorem constructibleFrom_lemniscateAdd_of {P₀ : Set (EuclideanSpace ℝ (Fin 2))}
    (hO : ConstructibleFrom P₀ originPoint) (hI : ConstructibleFrom P₀ unitXPoint)
    {s₁ s₂ : ℝ}
    (hp₁ : ConstructibleFrom P₀ (lemniscatePointAtArcLength s₁))
    (hp₂ : ConstructibleFrom P₀ (lemniscatePointAtArcLength s₂)) :
    ConstructibleFrom P₀ (lemniscatePointAtArcLength (s₁ + s₂)) := by
  have hr_c : ConstructibleFrom P₀ (planarPoint (lemniscateSin s₁) 0) :=
    (constructibleFrom_lemniscatePointAtArcLength_iff hO hI s₁).mp hp₁
  have hu_c : ConstructibleFrom P₀ (planarPoint (lemniscateSin s₂) 0) :=
    (constructibleFrom_lemniscatePointAtArcLength_iff hO hI s₂).mp hp₂
  set r : ℝ := lemniscateSin s₁
  set u : ℝ := lemniscateSin s₂
  have hr2_c : ConstructibleFrom P₀ (planarPoint (r ^ 2) 0) := by
    simpa [sq] using constructibleFrom_real_mul hO hI hr_c hr_c
  have hu2_c : ConstructibleFrom P₀ (planarPoint (u ^ 2) 0) := by
    simpa [sq] using constructibleFrom_real_mul hO hI hu_c hu_c
  have hderiv_c : ∀ x : ℝ, ConstructibleFrom P₀ (planarPoint (lemniscateSin x) 0) →
      ConstructibleFrom P₀ (planarPoint (lemniscateSinDeriv x) 0) := by
    intro x hx
    have hx2 : ConstructibleFrom P₀ (planarPoint (lemniscateSin x ^ 2) 0) := by
      simpa [sq] using constructibleFrom_real_mul hO hI hx hx
    have hx4 : ConstructibleFrom P₀ (planarPoint (lemniscateSin x ^ 4) 0) := by
      have : lemniscateSin x ^ 4 = lemniscateSin x ^ 2 * lemniscateSin x ^ 2 := by ring
      rw [this]
      exact constructibleFrom_real_mul hO hI hx2 hx2
    have hx4_le : lemniscateSin x ^ 4 ≤ 1 := by
      have := lemniscateSin_sq_le_one x
      nlinarith
    have hsq : ConstructibleFrom P₀ (planarPoint (√(1 - lemniscateSin x ^ 4)) 0) :=
      constructibleFrom_real_sqrt hO hI (by linarith) (constructibleFrom_real_sub hO hI hI hx4)
    have habs : |lemniscateSinDeriv x| = √(1 - lemniscateSin x ^ 4) := by
      rw [← Real.sqrt_sq_eq_abs, lemniscateSinDeriv_sq]
    rcases le_total 0 (lemniscateSinDeriv x) with hd | hd
    · rw [← abs_of_nonneg hd, habs]
      exact hsq
    · have : lemniscateSinDeriv x = -√(1 - lemniscateSin x ^ 4) := by
        rw [← habs, abs_of_nonpos hd, neg_neg]
      rw [this]
      exact constructibleFrom_real_neg hO hI hsq
  have hdr_c : ConstructibleFrom P₀ (planarPoint (lemniscateSinDeriv s₁) 0) := hderiv_c s₁ hr_c
  have hdu_c : ConstructibleFrom P₀ (planarPoint (lemniscateSinDeriv s₂) 0) := hderiv_c s₂ hu_c
  have hsum_c : ConstructibleFrom P₀ (planarPoint (lemniscateSin (s₁ + s₂)) 0) := by
    rw [lemniscateSin_add]
    exact constructibleFrom_real_div hO hI
      (constructibleFrom_real_add hO hI
        (constructibleFrom_real_mul hO hI hr_c hdu_c)
        (constructibleFrom_real_mul hO hI hu_c hdr_c))
      (constructibleFrom_real_add hO hI hI (constructibleFrom_real_mul hO hI hr2_c hu2_c))
      (by positivity)
  exact (constructibleFrom_lemniscatePointAtArcLength_iff hO hI (s₁ + s₂)).mpr hsum_c

/-- **Relative ruler-and-compass arc addition** (Section 2.3, lines 458--460, Figs. 8--11):
given `{O, I}` and any two lemniscate points `lemniscatePointAtArcLength s₁` and
`lemniscatePointAtArcLength s₂`, `lemniscatePointAtArcLength (s₁ + s₂)` is constructible from
`{O, I} ∪ {lemniscatePointAtArcLength s₁, lemniscatePointAtArcLength s₂}`. -/
theorem constructibleFrom_lemniscateAdd (s₁ s₂ : ℝ) :
    ConstructibleFrom
      ({originPoint, unitXPoint} ∪
        {lemniscatePointAtArcLength s₁, lemniscatePointAtArcLength s₂})
      (lemniscatePointAtArcLength (s₁ + s₂)) :=
  constructibleFrom_lemniscateAdd_of
    (ConstructibleFrom.of_mem (by simp))
    (ConstructibleFrom.of_mem (by simp))
    (ConstructibleFrom.of_mem (by simp))
    (ConstructibleFrom.of_mem (by simp))

/-- **Ruler-and-compass arc addition** (Section 2.3, Figs. 8--11): if
`lemniscatePointAtArcLength s₁` and `lemniscatePointAtArcLength s₂` are constructible, then
`lemniscatePointAtArcLength (s₁ + s₂)` is constructible. -/
theorem constructible_lemniscateAdd {s₁ s₂ : ℝ}
    (hp₁ : ConstructiblePoint (lemniscatePointAtArcLength s₁))
    (hp₂ : ConstructiblePoint (lemniscatePointAtArcLength s₂)) :
    ConstructiblePoint (lemniscatePointAtArcLength (s₁ + s₂)) :=
  constructibleFrom_lemniscateAdd_of constructiblePoint_origin constructiblePoint_unitX hp₁ hp₂

/-- **Ruler-and-compass arc subtraction** relative to `P₀` (Section 2.3, Figs. 8--11). -/
theorem constructibleFrom_lemniscateSub_of {P₀ : Set (EuclideanSpace ℝ (Fin 2))}
    (hO : ConstructibleFrom P₀ originPoint) (hI : ConstructibleFrom P₀ unitXPoint)
    {s₁ s₂ : ℝ}
    (hp₁ : ConstructibleFrom P₀ (lemniscatePointAtArcLength s₁))
    (hp₂ : ConstructibleFrom P₀ (lemniscatePointAtArcLength s₂)) :
    ConstructibleFrom P₀ (lemniscatePointAtArcLength (s₁ - s₂)) := by
  have hu_c : ConstructibleFrom P₀ (planarPoint (lemniscateSin s₂) 0) :=
    (constructibleFrom_lemniscatePointAtArcLength_iff hO hI s₂).mp hp₂
  have hneg_hp₂ : ConstructibleFrom P₀ (lemniscatePointAtArcLength (-s₂)) :=
    (constructibleFrom_lemniscatePointAtArcLength_iff hO hI (-s₂)).mpr
      (by simpa [lemniscateSin_neg] using constructibleFrom_real_neg hO hI hu_c)
  rw [sub_eq_add_neg]
  exact constructibleFrom_lemniscateAdd_of hO hI hp₁ hneg_hp₂

/-- **Relative ruler-and-compass arc subtraction** (Section 2.3, lines 458--460, Figs. 8--11):
given `{O, I}` and any two lemniscate points `lemniscatePointAtArcLength s₁` and
`lemniscatePointAtArcLength s₂`, `lemniscatePointAtArcLength (s₁ - s₂)` is constructible from
`{O, I} ∪ {lemniscatePointAtArcLength s₁, lemniscatePointAtArcLength s₂}`. -/
theorem constructibleFrom_lemniscateSub (s₁ s₂ : ℝ) :
    ConstructibleFrom
      ({originPoint, unitXPoint} ∪
        {lemniscatePointAtArcLength s₁, lemniscatePointAtArcLength s₂})
      (lemniscatePointAtArcLength (s₁ - s₂)) :=
  constructibleFrom_lemniscateSub_of
    (ConstructibleFrom.of_mem (by simp))
    (ConstructibleFrom.of_mem (by simp))
    (ConstructibleFrom.of_mem (by simp))
    (ConstructibleFrom.of_mem (by simp))

/-- **Ruler-and-compass arc subtraction** (Section 2.3, Figs. 8--11): if
`lemniscatePointAtArcLength s₁` and `lemniscatePointAtArcLength s₂` are constructible, then
`lemniscatePointAtArcLength (s₁ - s₂)` is constructible. -/
theorem constructible_lemniscateSub {s₁ s₂ : ℝ}
    (hp₁ : ConstructiblePoint (lemniscatePointAtArcLength s₁))
    (hp₂ : ConstructiblePoint (lemniscatePointAtArcLength s₂)) :
    ConstructiblePoint (lemniscatePointAtArcLength (s₁ - s₂)) :=
  constructibleFrom_lemniscateSub_of constructiblePoint_origin constructiblePoint_unitX hp₁ hp₂

/-! ### Section 2.4: Arc transfer, bisection, and regular $N$-gon constructions -/

/-- **Arc transfer** relative to `P₀` (Section 2.4, line 649). -/
theorem constructibleFrom_lemniscateTransfer_of {P₀ : Set (EuclideanSpace ℝ (Fin 2))}
    (hO : ConstructibleFrom P₀ originPoint) (hI : ConstructibleFrom P₀ unitXPoint)
    {s_r s_u s_t : ℝ}
    (hr : ConstructibleFrom P₀ (lemniscatePointAtArcLength s_r))
    (hu : ConstructibleFrom P₀ (lemniscatePointAtArcLength s_u))
    (ht : ConstructibleFrom P₀ (lemniscatePointAtArcLength s_t)) :
    ConstructibleFrom P₀ (lemniscatePointAtArcLength (s_u - s_r + s_t)) :=
  constructibleFrom_lemniscateAdd_of hO hI
    (constructibleFrom_lemniscateSub_of hO hI hu hr) ht

/-- **Relative arc transfer** (Section 2.4, lines 649--650): given `{O, I}` and arbitrary
lemniscate points at arc-lengths `s_r`, `s_u`, `s_t`, the transferred point at arc-length
`s_u - s_r + s_t` is constructible from `{O, I}` together with those three points. -/
theorem constructibleFrom_lemniscateTransfer (s_r s_u s_t : ℝ) :
    ConstructibleFrom
      ({originPoint, unitXPoint} ∪
        {lemniscatePointAtArcLength s_r, lemniscatePointAtArcLength s_u,
          lemniscatePointAtArcLength s_t})
      (lemniscatePointAtArcLength (s_u - s_r + s_t)) :=
  constructibleFrom_lemniscateTransfer_of
    (ConstructibleFrom.of_mem (by simp))
    (ConstructibleFrom.of_mem (by simp))
    (ConstructibleFrom.of_mem (by simp))
    (ConstructibleFrom.of_mem (by simp))
    (ConstructibleFrom.of_mem (by simp))

/-- **Arc transfer** (Section 2.4, line 649): transferring the arc determined by $(s_r, s_u)$ to
the origin $s_t$ yields the point at arc-length $s_w = s_u - s_r + s_t$, which is constructible
whenever $s_r, s_u, s_t$ are constructible. -/
theorem constructible_lemniscateTransfer {s_r s_u s_t : ℝ}
    (hr : ConstructiblePoint (lemniscatePointAtArcLength s_r))
    (hu : ConstructiblePoint (lemniscatePointAtArcLength s_u))
    (ht : ConstructiblePoint (lemniscatePointAtArcLength s_t)) :
    ConstructiblePoint (lemniscatePointAtArcLength (s_u - s_r + s_t)) :=
  constructibleFrom_lemniscateTransfer_of
    constructiblePoint_origin constructiblePoint_unitX hr hu ht

/-- **Bisection of an arbitrary lemniscate arc** relative to `P₀` (Section 2.4, line 652). -/
theorem constructibleFrom_lemniscateBisect_of {P₀ : Set (EuclideanSpace ℝ (Fin 2))}
    (hO : ConstructibleFrom P₀ originPoint) (hI : ConstructibleFrom P₀ unitXPoint)
    {s_r s_t : ℝ}
    (hr_mem : s_r ∈ Icc 0 (lemniscatePetalLength / 2))
    (ht_mem : s_t ∈ Icc 0 (lemniscatePetalLength / 2))
    (hr : ConstructibleFrom P₀ (lemniscatePointAtArcLength s_r))
    (ht : ConstructibleFrom P₀ (lemniscatePointAtArcLength s_t)) :
    ConstructibleFrom P₀ (lemniscatePointAtArcLength ((s_r + s_t) / 2)) := by
  have heq : (s_r + s_t) / 2 = s_r / 2 + s_t / 2 := by ring
  rw [heq]
  exact constructibleFrom_lemniscateAdd_of hO hI
    (constructibleFrom_lemniscateHalf_of hO hI hr_mem hr).1
    (constructibleFrom_lemniscateHalf_of hO hI ht_mem ht).1

/-- **Relative bisection of an arbitrary lemniscate arc** (Section 2.4, line 652): for any
$s_r, s_t \in [0, \omega/2]$, the midpoint at arc-length $(s_r + s_t)/2$ is constructible from
`{O, I} ∪ {lemniscatePointAtArcLength s_r, lemniscatePointAtArcLength s_t}`. -/
theorem constructibleFrom_lemniscateBisect {s_r s_t : ℝ}
    (hr_mem : s_r ∈ Icc 0 (lemniscatePetalLength / 2))
    (ht_mem : s_t ∈ Icc 0 (lemniscatePetalLength / 2)) :
    ConstructibleFrom
      ({originPoint, unitXPoint} ∪
        {lemniscatePointAtArcLength s_r, lemniscatePointAtArcLength s_t})
      (lemniscatePointAtArcLength ((s_r + s_t) / 2)) :=
  constructibleFrom_lemniscateBisect_of
    (ConstructibleFrom.of_mem (by simp))
    (ConstructibleFrom.of_mem (by simp))
    hr_mem ht_mem
    (ConstructibleFrom.of_mem (by simp))
    (ConstructibleFrom.of_mem (by simp))

/-- **Bisection of an arbitrary lemniscate arc** (Section 2.4, line 652): for any
$s_r, s_t \in [0, \omega/2]$ whose lemniscate points are constructible, the midpoint at arc-length
$(s_r + s_t) / 2$ is constructible. -/
theorem constructible_lemniscateBisect {s_r s_t : ℝ}
    (hr_mem : s_r ∈ Icc 0 (lemniscatePetalLength / 2))
    (ht_mem : s_t ∈ Icc 0 (lemniscatePetalLength / 2))
    (hr : ConstructiblePoint (lemniscatePointAtArcLength s_r))
    (ht : ConstructiblePoint (lemniscatePointAtArcLength s_t)) :
    ConstructiblePoint (lemniscatePointAtArcLength ((s_r + s_t) / 2)) :=
  constructibleFrom_lemniscateBisect_of
    constructiblePoint_origin constructiblePoint_unitX hr_mem ht_mem hr ht

/-- The $k$-th division vertex $V_k$ of the regular $N$-gon on the Bernoulli lemniscate
(Section 2.4 and Section 3.1, line 693), corresponding to arc length $2\omega k / N$. -/
@[expose] noncomputable def lemniscateRegularPolygonVertex (N : ℕ) (k : ℤ) :
    EuclideanSpace ℝ (Fin 2) :=
  lemniscatePointAtArcLength (2 * lemniscatePetalLength * (k : ℝ) / (N : ℝ))

/-- Definitional unfolding of `lemniscateRegularPolygonVertex`. -/
lemma lemniscateRegularPolygonVertex_def (N : ℕ) (k : ℤ) :
    lemniscateRegularPolygonVertex N k =
      lemniscatePointAtArcLength (2 * lemniscatePetalLength * (k : ℝ) / (N : ℝ)) :=
  rfl

/-- Every vertex of the regular $N$-gon lies on `lemniscateSet`. -/
theorem lemniscateRegularPolygonVertex_mem_lemniscateSet (N : ℕ) (k : ℤ) :
    lemniscateRegularPolygonVertex N k ∈ lemniscateSet :=
  lemniscatePointAtArcLength_mem_lemniscateSet _

/-- Periodicity $V_{k + N} = V_k$ of the regular $N$-gon vertices on the lemniscate ($N \ne 0$). -/
theorem lemniscateRegularPolygonVertex_add_period {N : ℕ} (hN : N ≠ 0) (k : ℤ) :
    lemniscateRegularPolygonVertex N (k + N) = lemniscateRegularPolygonVertex N k := by
  rw [lemniscateRegularPolygonVertex_def, lemniscateRegularPolygonVertex_def]
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have harg : 2 * lemniscatePetalLength * ((k + N : ℤ) : ℝ) / (N : ℝ) =
      2 * lemniscatePetalLength * (k : ℝ) / (N : ℝ) + 2 * lemniscatePetalLength := by
    push_cast
    field_simp [hN']
  rw [harg, lemniscatePointAtArcLength_periodic]

/-- A regular $N$-gon on the Bernoulli lemniscate is ruler-and-compass constructible from a
seed set `P₀` when all $N$ division vertices $V_k$ ($k \in \mathbb{Z}$) are constructible from
`P₀`. -/
@[expose] def IsConstructibleLemniscatePolygonFrom (P₀ : Set (EuclideanSpace ℝ (Fin 2)))
    (N : ℕ) : Prop :=
  ∀ k : ℤ, ConstructibleFrom P₀ (lemniscateRegularPolygonVertex N k)

/-- Definitional unfolding of `IsConstructibleLemniscatePolygonFrom`. -/
lemma isConstructibleLemniscatePolygonFrom_def (P₀ : Set (EuclideanSpace ℝ (Fin 2))) (N : ℕ) :
    IsConstructibleLemniscatePolygonFrom P₀ N ↔
      ∀ k : ℤ, ConstructibleFrom P₀ (lemniscateRegularPolygonVertex N k) :=
  Iff.rfl

/-- A regular $N$-gon on the Bernoulli lemniscate is ruler-and-compass constructible when all
$N$ division vertices $V_k$ ($k \in \mathbb{Z}$) are constructible. -/
@[expose] def IsConstructibleLemniscatePolygon (N : ℕ) : Prop :=
  IsConstructibleLemniscatePolygonFrom {originPoint, unitXPoint} N

/-- Definitional unfolding of `IsConstructibleLemniscatePolygon`. -/
lemma isConstructibleLemniscatePolygon_def (N : ℕ) :
    IsConstructibleLemniscatePolygon N ↔
      ∀ k : ℤ, ConstructiblePoint (lemniscateRegularPolygonVertex N k) :=
  Iff.rfl

/-- Characterization of `IsConstructibleLemniscatePolygonFrom P₀ N` for $N \ne 0$ by the `Fin N`
vertices $V_0, \dots, V_{N - 1}$. -/
theorem isConstructibleLemniscatePolygonFrom_iff_fin {P₀ : Set (EuclideanSpace ℝ (Fin 2))}
    {N : ℕ} (hN : N ≠ 0) :
    IsConstructibleLemniscatePolygonFrom P₀ N ↔
      ∀ k : Fin N, ConstructibleFrom P₀ (lemniscateRegularPolygonVertex N k.val) := by
  constructor
  · intro h k
    exact h k.val
  · intro h k
    have hmod : (k % (N : ℤ)).toNat < N := by
      have hpos : (0 : ℤ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      have hlt : k % (N : ℤ) < N := Int.emod_lt_of_pos k hpos
      have hnn : 0 ≤ k % (N : ℤ) := Int.emod_nonneg k hpos.ne'
      omega
    have hq : k = (k % (N : ℤ)).toNat + (k / (N : ℤ)) * (N : ℤ) := by
      have hnn : 0 ≤ k % (N : ℤ) :=
        Int.emod_nonneg k (Nat.cast_ne_zero.mpr hN)
      have hdiv := Int.emod_add_mul_ediv k (N : ℤ)
      have hto : ((k % (N : ℤ)).toNat : ℤ) = k % (N : ℤ) := Int.toNat_of_nonneg hnn
      linarith
    have hper : ∀ m : ℤ,
        lemniscateRegularPolygonVertex N (((k % (N : ℤ)).toNat : ℤ) + m * (N : ℤ)) =
          lemniscateRegularPolygonVertex N ((k % (N : ℤ)).toNat : ℤ) := by
      intro m
      induction m using Int.induction_on with
      | zero => simp
      | succ m ih =>
        have hstep : ((k % (N : ℤ)).toNat : ℤ) + ((m + 1 : ℤ)) * (N : ℤ) =
            (((k % (N : ℤ)).toNat : ℤ) + m * (N : ℤ)) + (N : ℤ) := by ring
        rw [hstep, lemniscateRegularPolygonVertex_add_period hN, ih]
      | pred m ih =>
        have hstep : (((k % (N : ℤ)).toNat : ℤ) + (-m - 1) * (N : ℤ)) + (N : ℤ) =
            ((k % (N : ℤ)).toNat : ℤ) + (-m) * (N : ℤ) := by ring
        rw [← ih, ← hstep, lemniscateRegularPolygonVertex_add_period hN]
    rw [hq, hper]
    exact h ⟨(k % (N : ℤ)).toNat, hmod⟩

/-- Characterization of `IsConstructibleLemniscatePolygon N` for $N \ne 0$ by the `Fin N`
vertices $V_0, \dots, V_{N - 1}$. -/
theorem isConstructibleLemniscatePolygon_iff_fin {N : ℕ} (hN : N ≠ 0) :
    IsConstructibleLemniscatePolygon N ↔
      ∀ k : Fin N, ConstructiblePoint (lemniscateRegularPolygonVertex N k.val) :=
  isConstructibleLemniscatePolygonFrom_iff_fin hN

/-- **Constructing the regular $2N$-gon from the regular $N$-gon** relative to `P₀` (Section 2.4,
lines 660--662, Fig. 12): if `O`, `I`, and all vertices of the regular $N$-gon are constructible
from `P₀` ($N \ne 0$), then all vertices of the regular $2N$-gon are constructible from `P₀`. -/
theorem constructibleFrom_lemniscatePolygon_two_mul_of
    {P₀ : Set (EuclideanSpace ℝ (Fin 2))}
    (hO : ConstructibleFrom P₀ originPoint) (hI : ConstructibleFrom P₀ unitXPoint)
    {N : ℕ} (hN : N ≠ 0) (hpoly : IsConstructibleLemniscatePolygonFrom P₀ N) :
    IsConstructibleLemniscatePolygonFrom P₀ (2 * N) := by
  have hN_pos : 0 < N := Nat.pos_of_ne_zero hN
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hstep : ConstructibleFrom P₀ (lemniscateRegularPolygonVertex (2 * N) 1) := by
    rcases Nat.even_or_odd N with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm1 : 1 ≤ m := by omega
      rcases eq_or_lt_of_le hm1 with rfl | hm2
      · rw [lemniscateRegularPolygonVertex_def]
        have harg : 2 * lemniscatePetalLength * ((1 : ℤ) : ℝ) / ((2 * (1 + 1) : ℕ) : ℝ) =
            lemniscatePetalLength / 2 := by
          push_cast
          ring
        rw [harg, lemniscatePointAtArcLength_half_petalLength]
        exact hI
      · have hV1 := hpoly 1
        rw [lemniscateRegularPolygonVertex_def] at hV1 ⊢
        have harg1 : 2 * lemniscatePetalLength * ((1 : ℤ) : ℝ) / ((m + m : ℕ) : ℝ) =
            lemniscatePetalLength / (m : ℝ) := by
          push_cast
          have hm0 : (m : ℝ) ≠ 0 := by positivity
          field_simp [hm0]
          ring
        have harg2 : 2 * lemniscatePetalLength * ((1 : ℤ) : ℝ) / ((2 * (m + m) : ℕ) : ℝ) =
            (lemniscatePetalLength / (m : ℝ)) / 2 := by
          push_cast
          have hm0 : (m : ℝ) ≠ 0 := by positivity
          field_simp [hm0]
          ring
        rw [harg1] at hV1
        rw [harg2]
        have hω := lemniscatePetalLength_pos
        have hm2R : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        have hmem : lemniscatePetalLength / (m : ℝ) ∈ Icc 0 (lemniscatePetalLength / 2) :=
          ⟨by positivity, div_le_div_of_nonneg_left hω.le (by norm_num) hm2R⟩
        exact (constructibleFrom_lemniscateHalf_of hO hI hmem hV1).1
    · have hVm := hpoly (m + 1)
      rw [lemniscateRegularPolygonVertex_def] at hVm ⊢
      have harg : 2 * lemniscatePetalLength * ((1 : ℤ) : ℝ) / ((2 * (2 * m + 1) : ℕ) : ℝ) =
          2 * lemniscatePetalLength * (((m + 1 : ℤ)) : ℝ) / ((2 * m + 1 : ℕ) : ℝ) -
            lemniscatePetalLength := by
        push_cast
        have hodd0 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hodd0]
        ring
      rw [harg, sub_eq_add_neg]
      have hneg_ω :
          ConstructibleFrom P₀ (lemniscatePointAtArcLength (-lemniscatePetalLength)) := by
        rw [constructibleFrom_lemniscatePointAtArcLength_iff hO hI]
        have : lemniscateSin (-lemniscatePetalLength) = 0 := by
          simp [lemniscateSin_neg, lemniscateSin_petalLength]
        rw [this]
        exact hO
      exact constructibleFrom_lemniscateAdd_of hO hI hVm hneg_ω
  intro k
  induction k using Int.induction_on with
  | zero =>
    simp only [lemniscateRegularPolygonVertex_def, Int.cast_zero, mul_zero, zero_div,
      lemniscatePointAtArcLength_zero]
    exact hO
  | succ k ih =>
    rw [lemniscateRegularPolygonVertex_def] at ih ⊢
    have harg : 2 * lemniscatePetalLength * ((k + 1 : ℤ) : ℝ) / ((2 * N : ℕ) : ℝ) =
        2 * lemniscatePetalLength * (k : ℝ) / ((2 * N : ℕ) : ℝ) +
          2 * lemniscatePetalLength * ((1 : ℤ) : ℝ) / ((2 * N : ℕ) : ℝ) := by
      push_cast
      ring
    rw [harg]
    exact constructibleFrom_lemniscateAdd_of hO hI ih hstep
  | pred k ih =>
    rw [lemniscateRegularPolygonVertex_def] at ih ⊢
    have harg : 2 * lemniscatePetalLength * ((-k - 1 : ℤ) : ℝ) / ((2 * N : ℕ) : ℝ) =
        2 * lemniscatePetalLength * ((-k : ℤ) : ℝ) / ((2 * N : ℕ) : ℝ) -
          2 * lemniscatePetalLength * ((1 : ℤ) : ℝ) / ((2 * N : ℕ) : ℝ) := by
      push_cast
      ring
    rw [harg]
    exact constructibleFrom_lemniscateSub_of hO hI ih hstep

/-- **Relative $N$-gon to $2N$-gon construction** (Section 2.4, lines 660--662, Fig. 12): from
`{O, I}` and the vertices of the regular lemniscate $N$-gon ($N \ne 0$), all vertices of the
regular $2N$-gon are constructible. -/
theorem constructibleFrom_lemniscatePolygon_two_mul {N : ℕ} (hN : N ≠ 0) :
    IsConstructibleLemniscatePolygonFrom
      ({originPoint, unitXPoint} ∪ Set.range (lemniscateRegularPolygonVertex N)) (2 * N) :=
  constructibleFrom_lemniscatePolygon_two_mul_of
    (ConstructibleFrom.of_mem (by simp))
    (ConstructibleFrom.of_mem (by simp))
    hN
    (fun k ↦ ConstructibleFrom.of_mem (by simp))

/-- **Constructing the regular $2N$-gon from the regular $N$-gon** (Section 2.4, lines 660--662,
Fig. 12): if the regular $N$-gon on the lemniscate is constructible ($N \ne 0$), then the
regular $2N$-gon is constructible (for $N$ odd, every $2N$-gon vertex is already an $N$-gon
vertex or its origin-reflection $s + \omega$; for $N$ even, bisecting the first-quadrant
fundamental arc $2\omega / N \in [0, \omega/2]$ yields $2\omega / (2N)$ and hence all multiples). -/
theorem constructibleLemniscatePolygon_two_mul {N : ℕ} (hN : N ≠ 0)
    (hpoly : IsConstructibleLemniscatePolygon N) :
    IsConstructibleLemniscatePolygon (2 * N) :=
  constructibleFrom_lemniscatePolygon_two_mul_of
    constructiblePoint_origin constructiblePoint_unitX hN hpoly

/-- **Constructing the regular $NM$-gon from coprime $N$-gon and $M$-gon** relative to `P₀`
(Section 2.4, lines 676--678): if `O`, `I`, and the vertices of both the regular $N$-gon and
$M$-gon ($\gcd(N, M) = 1$, $N, M \ne 0$) are constructible from `P₀`, then all vertices of the
regular $NM$-gon are constructible from `P₀`. -/
theorem constructibleFrom_lemniscatePolygon_mul_of_coprime_of
    {P₀ : Set (EuclideanSpace ℝ (Fin 2))}
    (hO : ConstructibleFrom P₀ originPoint) (hI : ConstructibleFrom P₀ unitXPoint)
    {N M : ℕ} (hN : N ≠ 0) (hM : M ≠ 0) (hcop : Nat.Coprime N M)
    (hpolyN : IsConstructibleLemniscatePolygonFrom P₀ N)
    (hpolyM : IsConstructibleLemniscatePolygonFrom P₀ M) :
    IsConstructibleLemniscatePolygonFrom P₀ (N * M) := by
  have hbez : (Nat.gcd N M : ℤ) = (N : ℤ) * Nat.gcdA N M + (M : ℤ) * Nat.gcdB N M :=
    Nat.gcd_eq_gcd_ab N M
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have hstep : ConstructibleFrom P₀ (lemniscateRegularPolygonVertex (N * M) 1) := by
    have hVb := hpolyN (Nat.gcdB N M)
    have hVa := hpolyM (Nat.gcdA N M)
    rw [lemniscateRegularPolygonVertex_def] at hVb hVa ⊢
    have hbezR : (1 : ℝ) = (N : ℝ) * (Nat.gcdA N M : ℝ) + (M : ℝ) * (Nat.gcdB N M : ℝ) := by
      exact_mod_cast hbez
    have harg : 2 * lemniscatePetalLength * ((1 : ℤ) : ℝ) / ((N * M : ℕ) : ℝ) =
        2 * lemniscatePetalLength * (Nat.gcdB N M : ℝ) / (N : ℝ) +
          2 * lemniscatePetalLength * (Nat.gcdA N M : ℝ) / (M : ℝ) := by
      push_cast
      calc 2 * lemniscatePetalLength * 1 / ((N : ℝ) * (M : ℝ))
          = 2 * lemniscatePetalLength *
              ((N : ℝ) * (Nat.gcdA N M : ℝ) + (M : ℝ) * (Nat.gcdB N M : ℝ)) /
              ((N : ℝ) * (M : ℝ)) := by rw [← hbezR]
        _ = 2 * lemniscatePetalLength * (Nat.gcdB N M : ℝ) / (N : ℝ) +
              2 * lemniscatePetalLength * (Nat.gcdA N M : ℝ) / (M : ℝ) := by
            field_simp [hN', hM']
            ring
    rw [harg]
    exact constructibleFrom_lemniscateAdd_of hO hI hVb hVa
  intro k
  induction k using Int.induction_on with
  | zero =>
    simp only [lemniscateRegularPolygonVertex_def, Int.cast_zero, mul_zero, zero_div,
      lemniscatePointAtArcLength_zero]
    exact hO
  | succ k ih =>
    rw [lemniscateRegularPolygonVertex_def] at ih ⊢
    have harg : 2 * lemniscatePetalLength * ((k + 1 : ℤ) : ℝ) / ((N * M : ℕ) : ℝ) =
        2 * lemniscatePetalLength * (k : ℝ) / ((N * M : ℕ) : ℝ) +
          2 * lemniscatePetalLength * ((1 : ℤ) : ℝ) / ((N * M : ℕ) : ℝ) := by
      push_cast
      ring
    rw [harg]
    exact constructibleFrom_lemniscateAdd_of hO hI ih hstep
  | pred k ih =>
    rw [lemniscateRegularPolygonVertex_def] at ih ⊢
    have harg : 2 * lemniscatePetalLength * ((-k - 1 : ℤ) : ℝ) / ((N * M : ℕ) : ℝ) =
        2 * lemniscatePetalLength * ((-k : ℤ) : ℝ) / ((N * M : ℕ) : ℝ) -
          2 * lemniscatePetalLength * ((1 : ℤ) : ℝ) / ((N * M : ℕ) : ℝ) := by
      push_cast
      ring
    rw [harg]
    exact constructibleFrom_lemniscateSub_of hO hI ih hstep

/-- **Relative coprime $(N, M)$-gon to $NM$-gon construction** (Section 2.4, lines 676--678):
given `{O, I}` and the regular $N$-gon and $M$-gon ($\gcd(N, M) = 1$, $N, M \ne 0$), all
vertices of the regular $NM$-gon are constructible. -/
theorem constructibleFrom_lemniscatePolygon_mul_of_coprime {N M : ℕ} (hN : N ≠ 0) (hM : M ≠ 0)
    (hcop : Nat.Coprime N M) :
    IsConstructibleLemniscatePolygonFrom
      ({originPoint, unitXPoint} ∪ Set.range (lemniscateRegularPolygonVertex N) ∪
        Set.range (lemniscateRegularPolygonVertex M)) (N * M) :=
  constructibleFrom_lemniscatePolygon_mul_of_coprime_of
    (ConstructibleFrom.of_mem (by simp))
    (ConstructibleFrom.of_mem (by simp))
    hN hM hcop
    (fun k ↦ ConstructibleFrom.of_mem (by simp))
    (fun k ↦ ConstructibleFrom.of_mem (by simp))

/-- **Constructing the regular $NM$-gon from coprime $N$-gon and $M$-gon** (Section 2.4, lines
676--678): if $\gcd(N, M) = 1$ ($N, M \ne 0$) and both the regular $N$-gon and regular $M$-gon
on the lemniscate are constructible, then Bézout's identity $a N + b M = 1$ yields the fundamental
arc $2\omega / (NM) = b (2\omega / N) + a (2\omega / M)$ and hence all vertices of the regular
$NM$-gon. -/
theorem constructibleLemniscatePolygon_mul_of_coprime {N M : ℕ} (hN : N ≠ 0) (hM : M ≠ 0)
    (hcop : Nat.Coprime N M)
    (hpolyN : IsConstructibleLemniscatePolygon N)
    (hpolyM : IsConstructibleLemniscatePolygon M) :
    IsConstructibleLemniscatePolygon (N * M) :=
  constructibleFrom_lemniscatePolygon_mul_of_coprime_of
    constructiblePoint_origin constructiblePoint_unitX hN hM hcop hpolyN hpolyM

end Papers.arxiv_2410_14349
