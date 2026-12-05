module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vilma D'Souza, Shantha Kumari Kurumujji,
   Arjun K. Rathie, "On the Distributions of Product and Quotient of two Independent
   $\hat{I}$-function variates", arXiv:2407.14554, https://arxiv.org/abs/2407.14554. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Density
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Papers.arxiv_2407_14554.MellinTransform

/-!
# $\hat{I}$-Function Probability Densities, Mellin Moments, and Multiplicative Convolution

Formalization of the density setup and Mellin moment identities in Section 4 of D'Souza,
Kurumujji, and Rathie (`arXiv:2407.14554`):
- The normalizing factor $\phi(s_0)$ (eqs. `(28a)`–`(28b)`) and $\hat{I}$-function probability
  density function `hatIPDF` (eqs. `(27)`–`(28)`).
- Complex Mellin moments $E(X^{s-1})$ (eqs. `(30)`–`(31)`) and unit-mass normalization
  $\int f(x)\,dx = 1$.
- Reflection symmetry for reciprocal variates $X^{-1}$ and pushforward density of the product
  $X_1 X_2$ via multiplicative Mellin convolution `hatIMulConv`.
-/

open Complex Real Set MeasureTheory Filter ProbabilityTheory
open scoped Topology ENNReal

namespace Papers.arxiv_2407_14554

@[expose] public section

section MellinConvolution

/-! ### Normalizing Factor $\phi(s_0)$ and $\hat{I}$-Function Density (Eqs. `(27)`–`(28)`) -/

/-- Normalizing gamma-ratio factor $\phi(s_0)$ in eqs. `(28a)`–`(28b)` (`\label{phi1s1}`):
$$\phi(s_0) = \frac{\prod_{j=n+1}^p \Gamma^{A_j}(a_j + \frac{s_0}{\sigma} e_j)
  \prod_{j=m+1}^q \Gamma^{B_j}(1 - b_j - \frac{s_0}{\sigma} f_j)}
  {\prod_{j=1}^n \Gamma(1 - a_j - \frac{s_0}{\sigma} e_j)
  \prod_{j=1}^m \Gamma(b_j + \frac{s_0}{\sigma} f_j)}.$$ -/
noncomputable def hatIPhi {p q m n : ℕ} (P : RathieParams p q m n) (σ s₀ : ℝ) : ℂ :=
  let u : ℂ := ((s₀ / σ : ℝ) : ℂ)
  ((∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ n ≤ j.1),
      gammaPow (P.A j) (P.a j + (P.e j : ℂ) * u)) *
    (∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.1),
      gammaPow (P.B j) (1 - P.b j - (P.f j : ℂ) * u))) /
  ((∏ j : Fin n,
      Complex.Gamma (1 - P.a ⟨j.1, lt_of_lt_of_le j.2 P.hn⟩ -
        (P.e ⟨j.1, lt_of_lt_of_le j.2 P.hn⟩ : ℂ) * u)) *
    (∏ j : Fin m,
      Complex.Gamma (P.b ⟨j.1, lt_of_lt_of_le j.2 P.hm⟩ +
        (P.f ⟨j.1, lt_of_lt_of_le j.2 P.hm⟩ : ℂ) * u)))

/-- For $\hat{I}$-function parameters ($A_j = 1$ for $j < n$ and $B_j = 1$ for $j < m$),
$\phi(s_0)$ is the exact reciprocal of $\theta(-s_0/\sigma)$. -/
theorem hatIPhi_eq_inv_hatIKernel_neg {p q m n : ℕ} {P : RathieParams p q m n}
    (hP : P.IsHatI) (σ s₀ : ℝ) :
    hatIPhi P σ s₀ = (hatIKernel P (-((s₀ / σ : ℝ) : ℂ)))⁻¹ := by
  let u : ℂ := ((s₀ / σ : ℝ) : ℂ)
  have hfn_eq :
      (∏ j : Fin n,
        Complex.Gamma (1 - P.a ⟨j.1, lt_of_lt_of_le j.2 P.hn⟩ -
          (P.e ⟨j.1, lt_of_lt_of_le j.2 P.hn⟩ : ℂ) * u)) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.1 < n),
        Complex.Gamma (1 - P.a j - (P.e j : ℂ) * u) :=
    Finset.prod_bij (fun (j : Fin n) _ ↦ (⟨j.1, lt_of_lt_of_le j.2 P.hn⟩ : Fin p))
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  have hfm_eq :
      (∏ j : Fin m,
        Complex.Gamma (P.b ⟨j.1, lt_of_lt_of_le j.2 P.hm⟩ +
          (P.f ⟨j.1, lt_of_lt_of_le j.2 P.hm⟩ : ℂ) * u)) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.1 < m),
        Complex.Gamma (P.b j + (P.f j : ℂ) * u) :=
    Finset.prod_bij (fun (j : Fin m) _ ↦ (⟨j.1, lt_of_lt_of_le j.2 P.hm⟩ : Fin q))
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  have hgp_a :
      (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.1 < n),
        gammaPow (P.A j) (1 - P.a j - (P.e j : ℂ) * u)) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.1 < n),
        Complex.Gamma (1 - P.a j - (P.e j : ℂ) * u) :=
    Finset.prod_congr rfl fun j hj ↦ by
      rw [hP.1 j (Finset.mem_filter.mp hj).2, gammaPow_one]
  have hgp_b :
      (∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.1 < m),
        gammaPow (P.B j) (P.b j + (P.f j : ℂ) * u)) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.1 < m),
        Complex.Gamma (P.b j + (P.f j : ℂ) * u) :=
    Finset.prod_congr rfl fun j hj ↦ by
      rw [hP.2 j (Finset.mem_filter.mp hj).2, gammaPow_one]
  dsimp only [hatIPhi]
  rw [hatIKernel_neg, inv_div, hfn_eq, hfm_eq, ← hgp_a, ← hgp_b,
    mul_comm (∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.1 < m),
      gammaPow (P.B j) (P.b j + (P.f j : ℂ) * u)),
    mul_comm (∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.1),
      gammaPow (P.B j) (1 - P.b j - (P.f j : ℂ) * u))]

/-- Complex-valued density formula in eqs. `(27)`–`(28)` for $x > 0$:
$$\sigma\, z^{s_0/\sigma}\, \phi(s_0)\, x^{s_0 - 1}\, \hat{I}_{p,q}^{m,n}[z x^\sigma].$$ -/
noncomputable def hatIPDFComplex {p q m n : ℕ} (P : RathieParams p q m n)
    (c σ z s₀ x : ℝ) : ℂ :=
  ((σ : ℂ) * ((z : ℂ) ^ ((s₀ / σ : ℝ) : ℂ)) * hatIPhi P σ s₀ *
    ((x : ℂ) ^ ((s₀ - 1 : ℝ) : ℂ))) * hatIFunction P c (z * x ^ σ)

/-- Real-valued $\hat{I}$-function probability density function on $\mathbb{R}$ (supported on
$(0, \infty)$), given for $x > 0$ by the real part of `hatIPDFComplex P c σ z s₀ x` and $0$ for
$x \le 0$. -/
noncomputable def hatIPDF {p q m n : ℕ} (P : RathieParams p q m n)
    (c σ z s₀ x : ℝ) : ℝ :=
  if 0 < x then (hatIPDFComplex P c σ z s₀ x).re else 0

lemma hatIPDF_of_pos {p q m n : ℕ} (P : RathieParams p q m n)
    (c σ z s₀ : ℝ) {x : ℝ} (hx : 0 < x) :
    hatIPDF P c σ z s₀ x = (hatIPDFComplex P c σ z s₀ x).re :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

lemma hatIPDF_of_nonpos {p q m n : ℕ} (P : RathieParams p q m n)
    (c σ z s₀ : ℝ) {x : ℝ} (hx : x ≤ 0) :
    hatIPDF P c σ z s₀ x = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)

private theorem measurable_complex_gamma : Measurable Complex.Gamma := by
  classical
  let poles : Set ℂ := Set.range (fun n : ℕ ↦ -(n : ℂ))
  have hpoles_meas : MeasurableSet poles := (Set.countable_range _).measurableSet
  have hcont : ContinuousOn Complex.Gamma polesᶜ := by
    intro z hz
    refine (Complex.differentiableAt_Gamma z fun n h ↦ hz ⟨n, h.symm⟩).continuousAt
      |>.continuousWithinAt
  have hpiece : Complex.Gamma = polesᶜ.piecewise Complex.Gamma 0 := by
    ext z
    by_cases hz : z ∈ poles
    · obtain ⟨n, rfl⟩ := hz
      have hnot : -(n : ℂ) ∉ polesᶜ := fun h ↦ h ⟨n, rfl⟩
      simp [hnot, Complex.Gamma_neg_nat_eq_zero]
    · have hmem : z ∈ polesᶜ := hz
      simp [hmem]
  rw [hpiece]
  exact hcont.measurable_piecewise continuousOn_const hpoles_meas.compl

theorem hatIPDF_measurable {p q m n : ℕ} {P : RathieParams p q m n}
    {c : ℝ} (hc : P.IsValidAbscissa c) (σ z s₀ : ℝ) :
    Measurable (hatIPDF P c σ z s₀) := by
  let g_pos : ℝ → ℝ := fun x : ℝ ↦
    (((σ : ℂ) * ((z : ℂ) ^ ((s₀ / σ : ℝ) : ℂ)) * hatIPhi P σ s₀ *
      ((x : ℂ) ^ ((s₀ - 1 : ℝ) : ℂ))) *
      (((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ y : ℝ, ((z * x ^ σ : ℝ) : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I)) *
          hatIKernel P (-((c : ℂ) + (y : ℂ) * Complex.I)))).re
  have hcpow_meas : Measurable (fun p : ℂ × ℂ ↦ p.1 ^ p.2) := by
    have heq : (fun p : ℂ × ℂ ↦ p.1 ^ p.2) =
        fun p ↦ if p.1 = 0 then (if p.2 = 0 then 1 else 0)
          else Complex.exp (Complex.log p.1 * p.2) := by
      ext ⟨w, z⟩; exact Complex.cpow_def w z
    rw [heq]
    exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
      (Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
        measurable_const measurable_const)
      (Complex.measurable_exp.comp
        ((Complex.measurable_log.comp measurable_fst).mul measurable_snd))
  have hker_meas : Measurable (fun y : ℝ ↦ hatIKernel P (-((c : ℂ) + (y : ℂ) * Complex.I))) := by
    have hker_eq : (fun y : ℝ ↦ hatIKernel P (-((c : ℂ) + (y : ℂ) * Complex.I))) =
        fun y : ℝ ↦
          ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.1 < m),
              Complex.Gamma (P.b j + (P.f j : ℂ) * ((c : ℂ) + (y : ℂ) * Complex.I))) *
            (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.1 < n),
              Complex.Gamma
                (1 - P.a j - (P.e j : ℂ) * ((c : ℂ) + (y : ℂ) * Complex.I)))) /
          ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.1),
              gammaPow (P.B j)
                (1 - P.b j - (P.f j : ℂ) * ((c : ℂ) + (y : ℂ) * Complex.I))) *
            (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ n ≤ j.1),
              gammaPow (P.A j) (P.a j + (P.e j : ℂ) * ((c : ℂ) + (y : ℂ) * Complex.I)))) :=
      funext fun y ↦ hatIKernel_neg P ((c : ℂ) + (y : ℂ) * Complex.I)
    rw [hker_eq]
    refine Measurable.div (Measurable.mul ?_ ?_) (Measurable.mul ?_ ?_)
    · exact Finset.measurable_prod _ fun j _ ↦ measurable_complex_gamma.comp (by fun_prop)
    · exact Finset.measurable_prod _ fun j _ ↦ measurable_complex_gamma.comp (by fun_prop)
    · refine Finset.measurable_prod _ fun j hj ↦ ?_
      by_cases hB : P.B j = 1
      · simp only [hB, gammaPow_one]
        exact measurable_complex_gamma.comp (by fun_prop)
      · refine Continuous.measurable ?_
        exact (differentiableOn_gammaPow _).continuousOn.comp_continuous (by fun_prop) fun y ↦
          P.one_sub_b_sub_mul_mem_slitPlane hc (Finset.mem_filter.mp hj).2 hB y
    · refine Finset.measurable_prod _ fun j hj ↦ ?_
      by_cases hA : P.A j = 1
      · simp only [hA, gammaPow_one]
        exact measurable_complex_gamma.comp (by fun_prop)
      · refine Continuous.measurable ?_
        exact (differentiableOn_gammaPow _).continuousOn.comp_continuous (by fun_prop) fun y ↦
          P.a_add_mul_mem_slitPlane hc (Finset.mem_filter.mp hj).2 hA y
  have hprod_meas : StronglyMeasurable (fun q : ℝ × ℝ ↦
      ((z * q.1 ^ σ : ℝ) : ℂ) ^ (-((c : ℂ) + (q.2 : ℂ) * Complex.I)) *
      hatIKernel P (-((c : ℂ) + (q.2 : ℂ) * Complex.I))) := by
    refine Measurable.stronglyMeasurable (Measurable.mul ?_ (hker_meas.comp measurable_snd))
    exact hcpow_meas.comp
      ((Complex.measurable_ofReal.comp
        (measurable_const.mul (measurable_fst.pow_const σ))).prodMk (by fun_prop))
  have hint_meas : Measurable (fun x : ℝ ↦
      ∫ y : ℝ, ((z * x ^ σ : ℝ) : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I)) *
      hatIKernel P (-((c : ℂ) + (y : ℂ) * Complex.I))) :=
    hprod_meas.integral_prod_right'.measurable
  have hg_meas : Measurable g_pos := by
    dsimp only [g_pos]
    refine Complex.measurable_re.comp (Measurable.mul ?_ (measurable_const.mul hint_meas))
    refine Measurable.mul measurable_const ?_
    exact hcpow_meas.comp (Complex.measurable_ofReal.prodMk measurable_const)
  have h_eq : hatIPDF P c σ z s₀ = (Ioi (0 : ℝ)).indicator g_pos := by
    ext x
    by_cases hx : 0 < x
    · simp only [hatIPDF, hx, ↓reduceIte, indicator_of_mem, mem_Ioi]
      dsimp only [hatIPDFComplex, g_pos]
      rw [hatIFunction_apply, mellinInv, real_smul]
      rfl
    · simp [hatIPDF, hx, indicator_of_notMem]
  rw [h_eq]
  exact hg_meas.indicator measurableSet_Ioi

/-- Predicate certifying that a real random variable $X$ on $(\Omega, \mathbb{P})$ is an
$\hat{I}$-function variate with density `hatIPDF P c σ z s₀` supported on $(0, \infty)$, where the
complex density expression in eqs. `(27)`–`(28)` is real-valued and nonneg on $(0, \infty)$. -/
structure IsHatIDistributed {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (X : Ω → ℝ) {p q m n : ℕ} (P : RathieParams p q m n)
    (c σ z s₀ : ℝ) : Prop where
  isHatI : P.IsHatI
  valid_c : P.IsValidAbscissa c
  hasPDF : HasPDF X ℙ volume
  pdf_ae : pdf X ℙ volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (hatIPDF P c σ z s₀ x)
  complex_im_zero : ∀ x : ℝ, 0 < x → (hatIPDFComplex P c σ z s₀ x).im = 0
  pdf_nonneg : ∀ x : ℝ, 0 < x → 0 ≤ hatIPDF P c σ z s₀ x

lemma IsHatIDistributed.ofReal_pdf_eq {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {X : Ω → ℝ} {p q m n : ℕ} {P : RathieParams p q m n} {c σ z s₀ : ℝ}
    (hX : IsHatIDistributed ℙ X P c σ z s₀) {x : ℝ} (hx : 0 < x) :
    ((hatIPDF P c σ z s₀ x : ℝ) : ℂ) = hatIPDFComplex P c σ z s₀ x := by
  rw [hatIPDF_of_pos P c σ z s₀ hx]
  exact Complex.ext rfl (hX.complex_im_zero x hx).symm

/-! ### Complex Mellin Moments (Eqs. `(30)`–`(31)`) and Total Mass -/

/-- **Equations `(30)`–`(31)` (`\label{ex1}`, `\label{ex2}`)**: complex Mellin moment
$$E(X^{s-1}) = \int_0^\infty x^{s-1} f(x)\,dx =
  z^{\frac{1-s}{\sigma}}\, \phi(s_0)\, \theta\!\left(-\frac{s_0 - 1 + s}{\sigma}\right)$$
for any $s \in \mathbb{C}$ such that `(P.scaleDiv hσ).IsValidAbscissa (s₀ - 1 + s.re)`. -/
theorem hasMellin_hatIPDF {p q m n : ℕ} {P : RathieParams p q m n}
    (hP : P.IsHatI) (hdelta : 0 < P.delta)
    {c σ z s₀ : ℝ} (hc : P.IsValidAbscissa c) (hσ : 0 < σ) (hz : 0 < z)
    (hreal : ∀ x : ℝ, 0 < x → (hatIPDFComplex P c σ z s₀ x).im = 0)
    {s : ℂ} (hs : (P.scaleDiv hσ).IsValidAbscissa (s₀ - 1 + s.re)) :
    HasMellin (fun x : ℝ ↦ ((hatIPDF P c σ z s₀ x : ℝ) : ℂ)) s
      ((z : ℂ) ^ ((1 - s) / (σ : ℂ)) * hatIPhi P σ s₀ *
        hatIKernel P (-(((s₀ - 1 : ℝ) : ℂ) + s) / (σ : ℂ))) := by
  let s' : ℂ := ((s₀ - 1 : ℝ) : ℂ) + s
  have hs'_re : s'.re = s₀ - 1 + s.re := by simp [s']
  have hm := hasMellin_hatIFunction_rpow hP hdelta hc hσ hz (by rwa [hs'_re])
  let C : ℂ := (σ : ℂ) * ((z : ℂ) ^ ((s₀ / σ : ℝ) : ℂ)) * hatIPhi P σ s₀
  have hσ_ne : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  have hz_ne : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.ne'
  have hval : C * (((1 / σ : ℝ) : ℂ) * (z : ℂ) ^ (-s' / (σ : ℂ)) *
      hatIKernel P (-s' / (σ : ℂ))) =
      (z : ℂ) ^ ((1 - s) / (σ : ℂ)) * hatIPhi P σ s₀ *
        hatIKernel P (-(((s₀ - 1 : ℝ) : ℂ) + s) / (σ : ℂ)) := by
    have hz_pow : ((z : ℂ) ^ ((s₀ / σ : ℝ) : ℂ)) * ((z : ℂ) ^ (-s' / (σ : ℂ))) =
        (z : ℂ) ^ ((1 - s) / (σ : ℂ)) := by
      rw [← Complex.cpow_add _ _ hz_ne]
      congr 1
      dsimp only [s']
      push_cast
      field_simp [hσ_ne]
      ring
    calc C * (((1 / σ : ℝ) : ℂ) * (z : ℂ) ^ (-s' / (σ : ℂ)) * hatIKernel P (-s' / (σ : ℂ)))
        = ((σ : ℂ) * ((1 / σ : ℝ) : ℂ)) *
            (((z : ℂ) ^ ((s₀ / σ : ℝ) : ℂ)) * ((z : ℂ) ^ (-s' / (σ : ℂ)))) *
            hatIPhi P σ s₀ * hatIKernel P (-s' / (σ : ℂ)) := by dsimp only [C]; ring
      _ = 1 * ((z : ℂ) ^ ((1 - s) / (σ : ℂ))) *
            hatIPhi P σ s₀ * hatIKernel P (-(((s₀ - 1 : ℝ) : ℂ) + s) / (σ : ℂ)) := by
          rw [hz_pow]
          congr 3
          push_cast
          field_simp [hσ_ne]
      _ = _ := by ring
  have hpt : EqOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) • ((hatIPDF P c σ z s₀ x : ℝ) : ℂ))
      (fun x : ℝ ↦ C * ((x : ℂ) ^ (s' - 1) • hatIFunction P c (z * x ^ σ))) (Ioi 0) := by
    intro x hx
    have hx0 : 0 < x := hx
    have hpdf_c : ((hatIPDF P c σ z s₀ x : ℝ) : ℂ) = hatIPDFComplex P c σ z s₀ x := by
      rw [hatIPDF_of_pos P c σ z s₀ hx0]
      exact Complex.ext rfl (hreal x hx0).symm
    change (x : ℂ) ^ (s - 1) • ((hatIPDF P c σ z s₀ x : ℝ) : ℂ) =
      C * ((x : ℂ) ^ (s' - 1) • hatIFunction P c (z * x ^ σ))
    rw [hpdf_c]
    dsimp only [hatIPDFComplex]
    rw [smul_eq_mul, smul_eq_mul]
    have hpow : (x : ℂ) ^ (s - 1) * (x : ℂ) ^ ((s₀ - 1 : ℝ) : ℂ) = (x : ℂ) ^ (s' - 1) := by
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx0.ne')]
      congr 1; dsimp only [s']; push_cast; ring
    calc (x : ℂ) ^ (s - 1) *
        (((σ : ℂ) * ((z : ℂ) ^ ((s₀ / σ : ℝ) : ℂ)) * hatIPhi P σ s₀ *
          ((x : ℂ) ^ ((s₀ - 1 : ℝ) : ℂ))) * hatIFunction P c (z * x ^ σ))
        = C * ((x : ℂ) ^ (s - 1) * (x : ℂ) ^ ((s₀ - 1 : ℝ) : ℂ)) *
            hatIFunction P c (z * x ^ σ) := by dsimp only [C]; ring
      _ = C * ((x : ℂ) ^ (s' - 1) * hatIFunction P c (z * x ^ σ)) := by rw [hpow]; ring
  refine ⟨IntegrableOn.congr_fun (hm.1.const_mul C) hpt.symm measurableSet_Ioi, ?_⟩
  rw [mellin, setIntegral_congr_fun measurableSet_Ioi hpt,
    MeasureTheory.integral_const_mul, ← mellin, hm.2, hval]

theorem mellin_hatIPDF {p q m n : ℕ} {P : RathieParams p q m n}
    (hP : P.IsHatI) (hdelta : 0 < P.delta)
    {c σ z s₀ : ℝ} (hc : P.IsValidAbscissa c) (hσ : 0 < σ) (hz : 0 < z)
    (hreal : ∀ x : ℝ, 0 < x → (hatIPDFComplex P c σ z s₀ x).im = 0)
    {s : ℂ} (hs : (P.scaleDiv hσ).IsValidAbscissa (s₀ - 1 + s.re)) :
    mellin (fun x : ℝ ↦ ((hatIPDF P c σ z s₀ x : ℝ) : ℂ)) s =
      (z : ℂ) ^ ((1 - s) / (σ : ℂ)) * hatIPhi P σ s₀ *
        hatIKernel P (-(((s₀ - 1 : ℝ) : ℂ) + s) / (σ : ℂ)) :=
  (hasMellin_hatIPDF hP hdelta hc hσ hz hreal hs).2

/-- At $s = 1$, the complex Mellin moment of `hatIPDF` equals $1$, verifying unit-mass
normalization $\int_0^\infty f(x)\,dx = 1$ whenever $s_0 / \sigma$ avoids denominator zeros of
$\theta(-u)$. -/
theorem mellin_hatIPDF_one {p q m n : ℕ} {P : RathieParams p q m n}
    (hP : P.IsHatI) (hdelta : 0 < P.delta)
    {c σ z s₀ : ℝ} (hc : P.IsValidAbscissa c) (hσ : 0 < σ) (hz : 0 < z)
    (hreal : ∀ x : ℝ, 0 < x → (hatIPDFComplex P c σ z s₀ x).im = 0)
    (hs₁ : (P.scaleDiv hσ).IsValidAbscissa s₀)
    (hker_ne : hatIKernel P (-((s₀ / σ : ℝ) : ℂ)) ≠ 0) :
    mellin (fun x : ℝ ↦ ((hatIPDF P c σ z s₀ x : ℝ) : ℂ)) 1 = 1 := by
  have hs1 : (P.scaleDiv hσ).IsValidAbscissa (s₀ - 1 + (1 : ℂ).re) := by
    simpa [sub_add_cancel] using hs₁
  rw [mellin_hatIPDF hP hdelta hc hσ hz hreal hs1, hatIPhi_eq_inv_hatIKernel_neg hP]
  have harg : -(((s₀ - 1 : ℝ) : ℂ) + 1) / (σ : ℂ) = -((s₀ / σ : ℝ) : ℂ) := by
    have hσ_ne : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
    push_cast
    field_simp [hσ_ne]
    ring
  rw [sub_self, zero_div, Complex.cpow_zero, one_mul, harg, inv_mul_cancel₀ hker_ne]

/-! ### Reflection of $\hat{I}$-Functions and Reciprocal Variates -/

/-- Algebraic transformation of `hatIPDFComplex` under reciprocal change of variable
$x \mapsto x^{-1}$:
$$x^{-2} f_{\mathbb{C}}(x^{-1} \mid P, c, \sigma, z, s_0) =
  f_{\mathbb{C}}(x \mid P.\text{reflect}, -c, \sigma, z^{-1}, -s_0).$$ -/
theorem hatIPDFComplex_inv {p q m n : ℕ} {P : RathieParams p q m n}
    (hP : P.IsHatI) (c σ z s₀ : ℝ) {x : ℝ} (hx : 0 < x) (hz : 0 < z) :
    ((x⁻¹ ^ 2 : ℝ) : ℂ) * hatIPDFComplex P c σ z s₀ x⁻¹ =
      hatIPDFComplex P.reflect (-c) σ z⁻¹ (-s₀) x := by
  dsimp only [hatIPDFComplex]
  have hphi : hatIPhi P σ s₀ = hatIPhi P.reflect σ (-s₀) := by
    rw [hatIPhi_eq_inv_hatIKernel_neg hP, hatIPhi_eq_inv_hatIKernel_neg hP.reflect]
    congr 1
    have hu : -(((-s₀ / σ : ℝ) : ℂ)) = ((s₀ / σ : ℝ) : ℂ) := by push_cast; ring
    rw [hu, hatIKernel_reflect, neg_neg]
  have hz_eq : ((z : ℂ) ^ ((s₀ / σ : ℝ) : ℂ)) =
      ((z⁻¹ : ℝ) : ℂ) ^ (((-s₀ / σ : ℝ) : ℂ)) := by
    rw [← Real.rpow_neg_one z, ← Complex.cpow_mul_ofReal_nonneg hz.le]
    congr 1
    push_cast
    ring
  have hx_eq : ((x⁻¹ ^ 2 : ℝ) : ℂ) * (((x⁻¹ : ℝ) : ℂ) ^ ((s₀ - 1 : ℝ) : ℂ)) =
      ((x : ℂ) ^ ((-s₀ - 1 : ℝ) : ℂ)) := by
    rw [← Complex.ofReal_cpow (inv_nonneg.mpr hx.le), ← Complex.ofReal_mul,
      ← Complex.ofReal_cpow hx.le]
    congr 1
    rw [Real.inv_rpow hx.le, ← Real.rpow_neg hx.le,
      ← Real.rpow_natCast (x⁻¹) 2, Real.inv_rpow hx.le, ← Real.rpow_neg hx.le,
      ← Real.rpow_add hx]
    congr 1
    ring
  have harg_inv : z * (x⁻¹) ^ σ = (z⁻¹ * x ^ σ)⁻¹ := by
    rw [mul_inv, inv_inv, Real.inv_rpow hx.le]
  rw [hphi, hz_eq, harg_inv,
    hatIFunction_inv P c (mul_pos (inv_pos.mpr hz) (Real.rpow_pos_of_pos hx _))]
  calc ((x⁻¹ ^ 2 : ℝ) : ℂ) * (((σ : ℂ) * (((z⁻¹ : ℝ) : ℂ) ^ ((-s₀ / σ : ℝ) : ℂ)) *
        hatIPhi P.reflect σ (-s₀) * (((x⁻¹ : ℝ) : ℂ) ^ ((s₀ - 1 : ℝ) : ℂ))) *
        hatIFunction P.reflect (-c) (z⁻¹ * x ^ σ))
      = ((σ : ℂ) * (((z⁻¹ : ℝ) : ℂ) ^ ((-s₀ / σ : ℝ) : ℂ)) * hatIPhi P.reflect σ (-s₀) *
          (((x⁻¹ ^ 2 : ℝ) : ℂ) * (((x⁻¹ : ℝ) : ℂ) ^ ((s₀ - 1 : ℝ) : ℂ)))) *
          hatIFunction P.reflect (-c) (z⁻¹ * x ^ σ) := by ring
    _ = _ := by rw [hx_eq]

/-- Valid contour abscissa reflection: `P.IsValidAbscissa c → P.reflect.IsValidAbscissa (-c)`. -/
theorem validAbscissa_reflect {p q m n : ℕ} {P : RathieParams p q m n} {c : ℝ}
    (hc : P.IsValidAbscissa c) : P.reflect.IsValidAbscissa (-c) := by
  rcases hc with ⟨h1, h2, h3, h4⟩
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · simp only [RathieParams.reflect_b, RathieParams.reflect_f, sub_re, one_re]
    have h := h2 j hj; rw [lt_div_iff₀ (P.he j)] at h; rw [div_lt_iff₀ (P.he j), neg_mul]
    linarith
  · simp only [RathieParams.reflect_a, RathieParams.reflect_e, sub_re, one_re]
    have h := h1 j hj; rw [div_lt_iff₀ (P.hf j)] at h; rw [lt_div_iff₀ (P.hf j), neg_mul]
    linarith
  · simp only [RathieParams.reflect_B, RathieParams.reflect_b, RathieParams.reflect_f,
      sub_re, one_re]
    rcases h4 j hj with hA | hlt
    · exact Or.inl hA
    · right; rw [div_lt_iff₀ (P.he j)] at hlt; rw [lt_div_iff₀ (P.he j), neg_mul]; linarith
  · simp only [RathieParams.reflect_A, RathieParams.reflect_a, RathieParams.reflect_e,
      sub_re, one_re]
    rcases h3 j hj with hB | hlt
    · exact Or.inl hB
    · right; rw [lt_div_iff₀ (P.hf j)] at hlt; rw [div_lt_iff₀ (P.hf j), neg_mul]; linarith

/-- Pushforward of `ℙ` under $X^{-1}$ has density `hatIPDF P.reflect (-c) σ z⁻¹ (-s₀)`
with respect to Lebesgue measure. -/
theorem map_inv_eq_withDensity {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {X : Ω → ℝ} {p q m n : ℕ} {P : RathieParams p q m n}
    (hP : P.IsHatI) {c σ z s₀ : ℝ} (hz : 0 < z)
    (hX : IsHatIDistributed ℙ X P c σ z s₀) :
    ℙ.map X⁻¹ = volume.withDensity
      (fun x : ℝ ↦ ENNReal.ofReal (hatIPDF P.reflect (-c) σ z⁻¹ (-s₀) x)) := by
  have hX_meas : AEMeasurable X ℙ := hX.hasPDF.aemeasurable
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.map_apply_of_aemeasurable hX_meas.inv hA, withDensity_apply _ hA]
  have hpre : X⁻¹ ⁻¹' A = X ⁻¹' ((fun x : ℝ ↦ x⁻¹) ⁻¹' A) := rfl
  rw [hpre, ← Measure.map_apply_of_aemeasurable hX_meas (hA.preimage measurable_inv),
    @map_eq_withDensity_pdf _ _ _ _ X ℙ volume hX.hasPDF, withDensity_congr_ae hX.pdf_ae,
    withDensity_apply _ (hA.preimage measurable_inv)]
  have h_eq_Ioi : (∫⁻ x in (fun x : ℝ ↦ x⁻¹) ⁻¹' A,
        ENNReal.ofReal (hatIPDF P c σ z s₀ x)) =
      ∫⁻ x in Ioi 0,
        A.indicator (fun _ ↦ (1 : ℝ≥0∞)) x⁻¹ * ENNReal.ofReal (hatIPDF P c σ z s₀ x) := by
    rw [← lintegral_indicator (hA.preimage measurable_inv),
      ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : 0 < x
    · by_cases hxA : x⁻¹ ∈ A
      · simp [hx, hxA]
      · simp [hx, hxA]
    · have hxle : x ≤ 0 := not_lt.mp hx
      simp [hx, hatIPDF_of_nonpos _ _ _ _ _ hxle]
  have h_eq_Ioi_rhs : (∫⁻ u in A,
        ENNReal.ofReal (hatIPDF P.reflect (-c) σ z⁻¹ (-s₀) u)) =
      ∫⁻ u in Ioi 0,
        ENNReal.ofReal (u⁻¹ ^ 2) *
          (A.indicator (fun _ ↦ (1 : ℝ≥0∞)) u * ENNReal.ofReal (hatIPDF P c σ z s₀ u⁻¹)) := by
    rw [← lintegral_indicator hA, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : 0 < u
    · have hpdf_u : hatIPDF P.reflect (-c) σ z⁻¹ (-s₀) u =
          u⁻¹ ^ 2 * hatIPDF P c σ z s₀ u⁻¹ := by
        rw [hatIPDF_of_pos _ _ _ _ _ hu,
          hatIPDF_of_pos _ _ _ _ _ (inv_pos.mpr hu),
          ← hatIPDFComplex_inv hP c σ z s₀ hu hz,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      by_cases huA : u ∈ A
      · simp only [hu, huA, indicator_of_mem, mem_Ioi, one_mul]
        rw [hpdf_u, ENNReal.ofReal_mul (by positivity : 0 ≤ u⁻¹ ^ 2)]
      · simp [hu, huA]
    · have hule : u ≤ 0 := not_lt.mp hu
      simp [hu, hatIPDF_of_nonpos _ _ _ _ _ hule]
  rw [h_eq_Ioi, h_eq_Ioi_rhs]
  have himg : (fun u : ℝ ↦ u⁻¹) '' Ioi 0 = Ioi 0 := by
    ext x
    simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨u, hu, hux⟩ ↦ hux ▸ inv_pos.mpr hu,
      fun hx ↦ ⟨x⁻¹, inv_pos.mpr hx, inv_inv x⟩⟩
  have hsub := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun u hu ↦ (hasDerivAt_inv (ne_of_gt hu)).hasDerivWithinAt)
    (inv_injective.injOn)
    (fun x : ℝ ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞)) x⁻¹ * ENNReal.ofReal (hatIPDF P c σ z s₀ x))
  rw [himg] at hsub
  rw [hsub]
  refine setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  simp only [inv_inv, abs_neg, abs_inv, abs_sq, inv_pow]

/-- If a positive random variable $X$ has density `hatIPDF P c σ z s₀`, then its reciprocal
$X^{-1}$ is an $\hat{I}$-function variate with density
`hatIPDF P.reflect (-c) σ z⁻¹ (-s₀)`. -/
theorem isHatIDistributed_inv {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {X : Ω → ℝ} {p q m n : ℕ} {P : RathieParams p q m n}
    (hP : P.IsHatI) {c σ z s₀ : ℝ} (hz : 0 < z)
    (hX : IsHatIDistributed ℙ X P c σ z s₀) :
    IsHatIDistributed ℙ X⁻¹ P.reflect (-c) σ z⁻¹ (-s₀) := by
  have hX_meas : AEMeasurable X ℙ := hX.hasPDF.aemeasurable
  have hc_refl := validAbscissa_reflect hX.valid_c
  have hmap := map_inv_eq_withDensity hP hz hX
  have hreal_inv : ∀ x : ℝ, 0 < x →
      (hatIPDFComplex P.reflect (-c) σ z⁻¹ (-s₀) x).im = 0 := by
    intro x hx
    rw [← hatIPDFComplex_inv hP c σ z s₀ hx hz, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero,
      hX.complex_im_zero x⁻¹ (inv_pos.mpr hx), mul_zero]
  have hnonneg_inv : ∀ x : ℝ, 0 < x →
      0 ≤ hatIPDF P.reflect (-c) σ z⁻¹ (-s₀) x := by
    intro x hx
    rw [hatIPDF_of_pos _ _ _ _ _ hx, ← hatIPDFComplex_inv hP c σ z s₀ hx hz,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hpdf_nn := hX.pdf_nonneg x⁻¹ (inv_pos.mpr hx)
    rw [hatIPDF_of_pos _ _ _ _ _ (inv_pos.mpr hx)] at hpdf_nn
    exact mul_nonneg (by positivity) hpdf_nn
  refine ⟨hP.reflect, hc_refl,
    hasPDF_of_map_eq_withDensity hX_meas.inv _
      (ENNReal.measurable_ofReal.comp (hatIPDF_measurable hc_refl _ _ _)).aemeasurable hmap,
    ?_, hreal_inv, hnonneg_inv⟩
  rw [pdf, hmap]
  exact Measure.rnDeriv_withDensity volume
    (ENNReal.measurable_ofReal.comp (hatIPDF_measurable hc_refl _ _ _))

/-! ### Multiplicative Mellin Convolution & Kernel Factorization -/

/-- Positivity of the characteristic parameter $\Delta > 0$ for `prodParams P₁ P₂`. -/
theorem delta_prodParams {p₁ q₁ m₁ n₁ p₂ q₂ m₂ n₂ : ℕ}
    {P₁ : RathieParams p₁ q₁ m₁ n₁} {P₂ : RathieParams p₂ q₂ m₂ n₂}
    (hP₁ : P₁.IsHatI) (hP₂ : P₂.IsHatI)
    (hdelta₁ : 0 < P₁.delta) (hdelta₂ : 0 < P₂.delta)
    {σ μ : ℝ} (hσ : 0 < σ) (hμ : 0 < μ) (s₁ s₂ : ℝ) :
    0 < (P₁.prodParams P₂ hσ hμ s₁ s₂).delta := by
  let Q₁ := (P₁.shift ((s₁ / σ : ℝ) : ℂ)).scaleDiv (inv_pos.mpr hμ)
  let Q₂ := (P₂.shift ((s₂ / μ : ℝ) : ℂ)).scaleDiv (inv_pos.mpr hσ)
  have hQ₁ : Q₁.IsHatI := (hP₁.shift _).scaleDiv _
  have hQ₂ : Q₂.IsHatI := (hP₂.shift _).scaleDiv _
  have hP_prod : (Q₁.concat Q₂).IsHatI := hQ₁.concat hQ₂
  change 0 < (Q₁.concat Q₂).delta
  rw [(Q₁.concat Q₂).delta_eq_hatIDelta hP_prod]
  have hd₁ : 0 < P₁.delta := hdelta₁
  have hd₂ : 0 < P₂.delta := hdelta₂
  rw [P₁.delta_eq_hatIDelta hP₁] at hd₁
  rw [P₂.delta_eq_hatIDelta hP₂] at hd₂
  have hsplit_sum : ∀ {k₁ k₂ l₁ l₂ : ℕ} (hl₁ : l₁ ≤ k₁) (hl₂ : l₂ ≤ k₂)
      (g₁ : Fin k₁ → ℝ) (g₂ : Fin k₂ → ℝ),
      (∑ j ∈ Finset.univ.filter (fun j : Fin (k₁ + k₂) ↦ j.1 < l₁ + l₂),
        Sum.elim g₁ g₂ (RathieParams.blockSplitEquiv hl₁ hl₂ j)) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin k₁ ↦ j.1 < l₁), g₁ j) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin k₂ ↦ j.1 < l₂), g₂ j) := by
    intro k₁ k₂ l₁ l₂ hl₁ hl₂ g₁ g₂
    let S₁ := Finset.univ.filter (fun j : Fin k₁ ↦ j.1 < l₁)
    let S₂ := Finset.univ.filter (fun j : Fin k₂ ↦ j.1 < l₂)
    have hdisj : (∑ x ∈ S₁.disjSum S₂, Sum.elim g₁ g₂ x) =
        (∑ j ∈ S₁, g₁ j) + (∑ j ∈ S₂, g₂ j) := by
      simp only [Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr]
    rw [← hdisj]
    refine Finset.sum_bij
      (fun (j : Fin (k₁ + k₂)) _ ↦ RathieParams.blockSplitEquiv hl₁ hl₂ j)
      (fun j hj ↦ ?_)
      (fun j₁ _ j₂ _ h ↦ (RathieParams.blockSplitEquiv hl₁ hl₂).injective h)
      (fun y hy ↦ ⟨(RathieParams.blockSplitEquiv hl₁ hl₂).symm y, ?_,
        Equiv.apply_symm_apply _ y⟩)
      (fun _ _ ↦ rfl)
    · rw [Finset.mem_filter] at hj
      have hlt := (RathieParams.blockSplitEquiv_lt_iff hl₁ hl₂ j).mp hj.2
      revert hlt
      cases RathieParams.blockSplitEquiv hl₁ hl₂ j with
      | inl i =>
        intro hlt
        exact Finset.inl_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      | inr i =>
        intro hlt
        exact Finset.inr_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, (RathieParams.blockSplitEquiv_lt_iff hl₁ hl₂ _).mpr ?_⟩
      rw [Equiv.apply_symm_apply]
      cases y with
      | inl i => exact (Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp hy)).2
      | inr i => exact (Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp hy)).2
  have hsplit_sum_ge : ∀ {k₁ k₂ l₁ l₂ : ℕ} (hl₁ : l₁ ≤ k₁) (hl₂ : l₂ ≤ k₂)
      (g₁ : Fin k₁ → ℝ) (g₂ : Fin k₂ → ℝ),
      (∑ j ∈ Finset.univ.filter (fun j : Fin (k₁ + k₂) ↦ l₁ + l₂ ≤ j.1),
        Sum.elim g₁ g₂ (RathieParams.blockSplitEquiv hl₁ hl₂ j)) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin k₁ ↦ l₁ ≤ j.1), g₁ j) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin k₂ ↦ l₂ ≤ j.1), g₂ j) := by
    intro k₁ k₂ l₁ l₂ hl₁ hl₂ g₁ g₂
    have htot : (∑ j : Fin (k₁ + k₂),
        Sum.elim g₁ g₂ (RathieParams.blockSplitEquiv hl₁ hl₂ j)) =
        (∑ j : Fin k₁, g₁ j) + (∑ j : Fin k₂, g₂ j) := by
      rw [Equiv.sum_comp (RathieParams.blockSplitEquiv hl₁ hl₂) (Sum.elim g₁ g₂)]
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    have hpart := hsplit_sum hl₁ hl₂ g₁ g₂
    have hcomp : ∀ {N L : ℕ} (h : Fin N → ℝ),
        (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 < L), h j) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ L ≤ j.1), h j) = ∑ j : Fin N, h j := by
      intro N L h
      simpa [not_lt] using Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin N ↦ j.1 < L) h
    linarith [htot, hpart,
      hcomp (fun j : Fin (k₁ + k₂) ↦ Sum.elim g₁ g₂ (RathieParams.blockSplitEquiv hl₁ hl₂ j))
        (L := l₁ + l₂),
      hcomp g₁ (L := l₁), hcomp g₂ (L := l₂)]
  have hmul_elim : ∀ {k₁ k₂ : ℕ} (u₁ : Fin k₁ → ℝ) (u₂ : Fin k₂ → ℝ)
      (v₁ : Fin k₁ → ℝ) (v₂ : Fin k₂ → ℝ) (z : Fin k₁ ⊕ Fin k₂),
      Sum.elim u₁ u₂ z * Sum.elim v₁ v₂ z =
        Sum.elim (fun j ↦ u₁ j * v₁ j) (fun j ↦ u₂ j * v₂ j) z := fun _ _ _ _ z ↦ by
    cases z <;> rfl
  have hf1 := hsplit_sum Q₁.hm Q₂.hm Q₁.f Q₂.f
  have he1 := hsplit_sum Q₁.hn Q₂.hn Q₁.e Q₂.e
  have hBf := hsplit_sum_ge Q₁.hm Q₂.hm (fun j ↦ Q₁.B j * Q₁.f j) (fun j ↦ Q₂.B j * Q₂.f j)
  have hAe := hsplit_sum_ge Q₁.hn Q₂.hn (fun j ↦ Q₁.A j * Q₁.e j) (fun j ↦ Q₂.A j * Q₂.e j)
  have hQ₁_f : ∀ j, Q₁.f j = μ * P₁.f j := fun j ↦ by
    change P₁.f j / μ⁻¹ = μ * P₁.f j; rw [div_inv_eq_mul, mul_comm]
  have hQ₂_f : ∀ j, Q₂.f j = σ * P₂.f j := fun j ↦ by
    change P₂.f j / σ⁻¹ = σ * P₂.f j; rw [div_inv_eq_mul, mul_comm]
  have hQ₁_e : ∀ j, Q₁.e j = μ * P₁.e j := fun j ↦ by
    change P₁.e j / μ⁻¹ = μ * P₁.e j; rw [div_inv_eq_mul, mul_comm]
  have hQ₂_e : ∀ j, Q₂.e j = σ * P₂.e j := fun j ↦ by
    change P₂.e j / σ⁻¹ = σ * P₂.e j; rw [div_inv_eq_mul, mul_comm]
  have h_eq :
      (∑ j ∈ Finset.univ.filter (fun j : Fin (q₁ + q₂) ↦ j.1 < m₁ + m₂), (Q₁.concat Q₂).f j -
        ∑ j ∈ Finset.univ.filter (fun j : Fin (q₁ + q₂) ↦ m₁ + m₂ ≤ j.1),
          (Q₁.concat Q₂).B j * (Q₁.concat Q₂).f j +
        ∑ j ∈ Finset.univ.filter (fun j : Fin (p₁ + p₂) ↦ j.1 < n₁ + n₂), (Q₁.concat Q₂).e j -
        ∑ j ∈ Finset.univ.filter (fun j : Fin (p₁ + p₂) ↦ n₁ + n₂ ≤ j.1),
          (Q₁.concat Q₂).A j * (Q₁.concat Q₂).e j) =
      μ * (∑ j ∈ Finset.univ.filter (fun j : Fin q₁ ↦ j.1 < m₁), P₁.f j -
        ∑ j ∈ Finset.univ.filter (fun j : Fin q₁ ↦ m₁ ≤ j.1), P₁.B j * P₁.f j +
        ∑ j ∈ Finset.univ.filter (fun j : Fin p₁ ↦ j.1 < n₁), P₁.e j -
        ∑ j ∈ Finset.univ.filter (fun j : Fin p₁ ↦ n₁ ≤ j.1), P₁.A j * P₁.e j) +
      σ * (∑ j ∈ Finset.univ.filter (fun j : Fin q₂ ↦ j.1 < m₂), P₂.f j -
        ∑ j ∈ Finset.univ.filter (fun j : Fin q₂ ↦ m₂ ≤ j.1), P₂.B j * P₂.f j +
        ∑ j ∈ Finset.univ.filter (fun j : Fin p₂ ↦ j.1 < n₂), P₂.e j -
        ∑ j ∈ Finset.univ.filter (fun j : Fin p₂ ↦ n₂ ≤ j.1), P₂.A j * P₂.e j) := by
    simp only [RathieParams.concat_f, RathieParams.concat_B, RathieParams.concat_e,
      RathieParams.concat_A]
    simp_rw [hmul_elim]
    rw [hf1, he1, hBf, hAe]
    simp only [hQ₁_f, hQ₂_f, hQ₁_e, hQ₂_e]
    dsimp only [Q₁, Q₂]
    simp only [RathieParams.scaleDiv_B, RathieParams.shift_B, RathieParams.scaleDiv_A,
      RathieParams.shift_A]
    simp_rw [mul_left_comm _ μ, mul_left_comm _ σ, ← Finset.mul_sum]
    ring
  rw [h_eq]
  positivity

/-- Kernel factorization for `prodParams`:
$$\theta_{\text{prod}}\!\left(-\frac{s - 1}{\mu\sigma}\right) =
  \theta_1\!\left(-\frac{s_1 - 1 + s}{\sigma}\right)
  \theta_2\!\left(-\frac{s_2 - 1 + s}{\mu}\right).$$ -/
theorem hatIKernel_prodParams_neg {p₁ q₁ m₁ n₁ p₂ q₂ m₂ n₂ : ℕ}
    (P₁ : RathieParams p₁ q₁ m₁ n₁) (P₂ : RathieParams p₂ q₂ m₂ n₂)
    {σ μ : ℝ} (hσ : 0 < σ) (hμ : 0 < μ) (s₁ s₂ : ℝ) (s : ℂ) :
    hatIKernel (P₁.prodParams P₂ hσ hμ s₁ s₂) (-((s - 1) / ((μ * σ : ℝ) : ℂ))) =
      hatIKernel P₁ (-(((s₁ - 1 : ℝ) : ℂ) + s) / (σ : ℂ)) *
        hatIKernel P₂ (-(((s₂ - 1 : ℝ) : ℂ) + s) / (μ : ℂ)) := by
  let Q₁ := (P₁.shift ((s₁ / σ : ℝ) : ℂ)).scaleDiv (inv_pos.mpr hμ)
  let Q₂ := (P₂.shift ((s₂ / μ : ℝ) : ℂ)).scaleDiv (inv_pos.mpr hσ)
  let u : ℂ := (s - 1) / ((μ * σ : ℝ) : ℂ)
  have hσ_ne : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  have hμ_ne : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
  have hQ₁_arg : ∀ r : ℝ, ((r / μ⁻¹ : ℝ) : ℂ) * u =
      (r : ℂ) * ((((s - 1) : ℂ)) / (σ : ℂ)) := by
    intro r
    dsimp only [u]
    rw [div_inv_eq_mul]
    push_cast
    field_simp [hσ_ne, hμ_ne]
  have hQ₂_arg : ∀ r : ℝ, ((r / σ⁻¹ : ℝ) : ℂ) * u =
      (r : ℂ) * ((((s - 1) : ℂ)) / (μ : ℂ)) := by
    intro r
    dsimp only [u]
    rw [div_inv_eq_mul]
    push_cast
    field_simp [hσ_ne, hμ_ne]
  have hQ₁_ker : hatIKernel Q₁ (-u) =
      hatIKernel P₁ (-(((s₁ - 1 : ℝ) : ℂ) + s) / (σ : ℂ)) := by
    rw [hatIKernel_neg, neg_div, hatIKernel_neg]
    dsimp only [Q₁]
    simp only [RathieParams.scaleDiv_a, RathieParams.scaleDiv_e, RathieParams.scaleDiv_A,
      RathieParams.scaleDiv_b, RathieParams.scaleDiv_f, RathieParams.scaleDiv_B,
      RathieParams.shift_a, RathieParams.shift_e, RathieParams.shift_A,
      RathieParams.shift_b, RathieParams.shift_f, RathieParams.shift_B]
    simp_rw [hQ₁_arg]
    have ha1 : ∀ j : Fin q₁, P₁.b j + (s₁ / σ : ℝ) * P₁.f j + P₁.f j * ((s - 1) / σ) =
        P₁.b j + P₁.f j * ((((s₁ - 1 : ℝ) : ℂ) + s) / σ) := fun j ↦ by
      push_cast; field_simp [hσ_ne]; ring
    have ha2 : ∀ j : Fin p₁, 1 - (P₁.a j + (s₁ / σ : ℝ) * P₁.e j) - P₁.e j * ((s - 1) / σ) =
        1 - P₁.a j - P₁.e j * ((((s₁ - 1 : ℝ) : ℂ) + s) / σ) := fun j ↦ by
      push_cast; field_simp [hσ_ne]; ring
    have ha3 : ∀ j : Fin q₁, 1 - (P₁.b j + (s₁ / σ : ℝ) * P₁.f j) - P₁.f j * ((s - 1) / σ) =
        1 - P₁.b j - P₁.f j * ((((s₁ - 1 : ℝ) : ℂ) + s) / σ) := fun j ↦ by
      push_cast; field_simp [hσ_ne]; ring
    have ha4 : ∀ j : Fin p₁, P₁.a j + (s₁ / σ : ℝ) * P₁.e j + P₁.e j * ((s - 1) / σ) =
        P₁.a j + P₁.e j * ((((s₁ - 1 : ℝ) : ℂ) + s) / σ) := fun j ↦ by
      push_cast; field_simp [hσ_ne]; ring
    simp_rw [ha1, ha2, ha3, ha4]
  have hQ₂_ker : hatIKernel Q₂ (-u) =
      hatIKernel P₂ (-(((s₂ - 1 : ℝ) : ℂ) + s) / (μ : ℂ)) := by
    rw [hatIKernel_neg, neg_div, hatIKernel_neg]
    dsimp only [Q₂]
    simp only [RathieParams.scaleDiv_a, RathieParams.scaleDiv_e, RathieParams.scaleDiv_A,
      RathieParams.scaleDiv_b, RathieParams.scaleDiv_f, RathieParams.scaleDiv_B,
      RathieParams.shift_a, RathieParams.shift_e, RathieParams.shift_A,
      RathieParams.shift_b, RathieParams.shift_f, RathieParams.shift_B]
    simp_rw [hQ₂_arg]
    have ha1 : ∀ j : Fin q₂, P₂.b j + (s₂ / μ : ℝ) * P₂.f j + P₂.f j * ((s - 1) / μ) =
        P₂.b j + P₂.f j * ((((s₂ - 1 : ℝ) : ℂ) + s) / μ) := fun j ↦ by
      push_cast; field_simp [hμ_ne]; ring
    have ha2 : ∀ j : Fin p₂, 1 - (P₂.a j + (s₂ / μ : ℝ) * P₂.e j) - P₂.e j * ((s - 1) / μ) =
        1 - P₂.a j - P₂.e j * ((((s₂ - 1 : ℝ) : ℂ) + s) / μ) := fun j ↦ by
      push_cast; field_simp [hμ_ne]; ring
    have ha3 : ∀ j : Fin q₂, 1 - (P₂.b j + (s₂ / μ : ℝ) * P₂.f j) - P₂.f j * ((s - 1) / μ) =
        1 - P₂.b j - P₂.f j * ((((s₂ - 1 : ℝ) : ℂ) + s) / μ) := fun j ↦ by
      push_cast; field_simp [hμ_ne]; ring
    have ha4 : ∀ j : Fin p₂, P₂.a j + (s₂ / μ : ℝ) * P₂.e j + P₂.e j * ((s - 1) / μ) =
        P₂.a j + P₂.e j * ((((s₂ - 1 : ℝ) : ℂ) + s) / μ) := fun j ↦ by
      push_cast; field_simp [hμ_ne]; ring
    simp_rw [ha1, ha2, ha3, ha4]
  change hatIKernel (Q₁.concat Q₂) (-u) = _
  rw [hatIKernel_concat_neg, hQ₁_ker, hQ₂_ker]

/-- `ℝ≥0∞`-valued multiplicative Mellin convolution of two $\hat{I}$-function densities on
$(0, \infty)$. -/
noncomputable def hatIMulConvENN {p₁ q₁ m₁ n₁ p₂ q₂ m₂ n₂ : ℕ}
    (P₁ : RathieParams p₁ q₁ m₁ n₁) (P₂ : RathieParams p₂ q₂ m₂ n₂)
    (c₁ c₂ σ μ z₁ z₂ s₁ s₂ y : ℝ) : ℝ≥0∞ :=
  if 0 < y then
    ∫⁻ x : ℝ in Ioi 0,
      ENNReal.ofReal
        (hatIPDF P₁ c₁ σ z₁ s₁ x * hatIPDF P₂ c₂ μ z₂ s₂ (y / x) * x⁻¹)
  else 0

/-- Real-valued multiplicative Mellin convolution $h_{\text{conv}}(y) = \int_0^\infty f_1(x)
f_2(y/x)\,x^{-1}\,dx$ for two $\hat{I}$-function densities on $(0, \infty)$. -/
noncomputable def hatIMulConv {p₁ q₁ m₁ n₁ p₂ q₂ m₂ n₂ : ℕ}
    (P₁ : RathieParams p₁ q₁ m₁ n₁) (P₂ : RathieParams p₂ q₂ m₂ n₂)
    (c₁ c₂ σ μ z₁ z₂ s₁ s₂ y : ℝ) : ℝ :=
  if 0 < y then
    ∫ x : ℝ in Ioi 0, hatIPDF P₁ c₁ σ z₁ s₁ x * hatIPDF P₂ c₂ μ z₂ s₂ (y / x) * x⁻¹
  else 0

/-- Unfolding lemma for `hatIMulConv`. -/
theorem hatIMulConv_def {p₁ q₁ m₁ n₁ p₂ q₂ m₂ n₂ : ℕ}
    (P₁ : RathieParams p₁ q₁ m₁ n₁) (P₂ : RathieParams p₂ q₂ m₂ n₂)
    (c₁ c₂ σ μ z₁ z₂ s₁ s₂ y : ℝ) :
    hatIMulConv P₁ P₂ c₁ c₂ σ μ z₁ z₂ s₁ s₂ y =
      if 0 < y then
        ∫ x : ℝ in Ioi 0, hatIPDF P₁ c₁ σ z₁ s₁ x * hatIPDF P₂ c₂ μ z₂ s₂ (y / x) * x⁻¹
      else 0 :=
  rfl

/-- Evaluation of `hatIMulConv` for $y > 0$. -/
@[simp]
theorem hatIMulConv_of_pos {p₁ q₁ m₁ n₁ p₂ q₂ m₂ n₂ : ℕ}
    (P₁ : RathieParams p₁ q₁ m₁ n₁) (P₂ : RathieParams p₂ q₂ m₂ n₂)
    (c₁ c₂ σ μ z₁ z₂ s₁ s₂ : ℝ) {y : ℝ} (hy : 0 < y) :
    hatIMulConv P₁ P₂ c₁ c₂ σ μ z₁ z₂ s₁ s₂ y =
      ∫ x : ℝ in Ioi 0, hatIPDF P₁ c₁ σ z₁ s₁ x * hatIPDF P₂ c₂ μ z₂ s₂ (y / x) * x⁻¹ := by
  simp [hatIMulConv_def, hy]

/-- Vanishing of `hatIMulConv` for $y \le 0$. -/
@[simp]
theorem hatIMulConv_of_not_pos {p₁ q₁ m₁ n₁ p₂ q₂ m₂ n₂ : ℕ}
    (P₁ : RathieParams p₁ q₁ m₁ n₁) (P₂ : RathieParams p₂ q₂ m₂ n₂)
    (c₁ c₂ σ μ z₁ z₂ s₁ s₂ : ℝ) {y : ℝ} (hy : ¬ 0 < y) :
    hatIMulConv P₁ P₂ c₁ c₂ σ μ z₁ z₂ s₁ s₂ y = 0 := by
  simp [hatIMulConv_def, hy]

/-- Pushforward of `ℙ` under $X_1 X_2$ for independent $\hat{I}$-function variates $X_1, X_2$
has `ℝ≥0∞`-density `hatIMulConvENN`, which coincides `volume`-a.e. with `ENNReal.ofReal ∘
hatIMulConv`. -/
theorem map_mul_eq_withDensity {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] {X₁ X₂ : Ω → ℝ} (hIndep : IndepFun X₁ X₂ ℙ)
    {p₁ q₁ m₁ n₁ p₂ q₂ m₂ n₂ : ℕ}
    {P₁ : RathieParams p₁ q₁ m₁ n₁} {P₂ : RathieParams p₂ q₂ m₂ n₂}
    {c₁ c₂ σ μ z₁ z₂ s₁ s₂ : ℝ}
    (hX₁ : IsHatIDistributed ℙ X₁ P₁ c₁ σ z₁ s₁)
    (hX₂ : IsHatIDistributed ℙ X₂ P₂ c₂ μ z₂ s₂) :
    HasPDF (X₁ * X₂) ℙ volume ∧
      pdf (X₁ * X₂) ℙ volume =ᵐ[volume]
        fun y : ℝ ↦ ENNReal.ofReal (hatIMulConv P₁ P₂ c₁ c₂ σ μ z₁ z₂ s₁ s₂ y) := by
  let f₁ := hatIPDF P₁ c₁ σ z₁ s₁
  let f₂ := hatIPDF P₂ c₂ μ z₂ s₂
  have hf₁_meas : Measurable f₁ := hatIPDF_measurable hX₁.valid_c σ z₁ s₁
  have hf₂_meas : Measurable f₂ := hatIPDF_measurable hX₂.valid_c μ z₂ s₂
  have hX₁_meas : AEMeasurable X₁ ℙ := hX₁.hasPDF.aemeasurable
  have hX₂_meas : AEMeasurable X₂ ℙ := hX₂.hasPDF.aemeasurable
  have hjoint : ℙ.map (fun ω ↦ (X₁ ω, X₂ ω)) =
      (volume.withDensity (fun x ↦ ENNReal.ofReal (f₁ x))).prod
        (volume.withDensity (fun y ↦ ENNReal.ofReal (f₂ y))) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hX₁_meas hX₂_meas] at hIndep
    rw [hIndep, @map_eq_withDensity_pdf _ _ _ _ X₁ ℙ volume hX₁.hasPDF,
      @map_eq_withDensity_pdf _ _ _ _ X₂ ℙ volume hX₂.hasPDF,
      withDensity_congr_ae hX₁.pdf_ae, withDensity_congr_ae hX₂.pdf_ae]
  have hprob2 : IsProbabilityMeasure (volume.withDensity (fun y ↦ ENNReal.ofReal (f₂ y))) := by
    refine ⟨?_⟩
    rw [← withDensity_congr_ae hX₂.pdf_ae,
      ← @map_eq_withDensity_pdf _ _ _ _ X₂ ℙ volume hX₂.hasPDF,
      Measure.map_apply_of_aemeasurable hX₂_meas MeasurableSet.univ]
    exact measure_univ
  have : SigmaFinite (volume.withDensity (fun y ↦ ENNReal.ofReal (f₂ y))) := inferInstance
  have hmeas_pair : Measurable (Function.uncurry
      (fun (x u : ℝ) ↦ ENNReal.ofReal (f₁ x * f₂ (u / x) * x⁻¹))) :=
    ENNReal.measurable_ofReal.comp
      (((hf₁_meas.comp measurable_fst).mul
        (hf₂_meas.comp (measurable_snd.div measurable_fst))).mul
        (measurable_inv.comp measurable_fst))
  have hconv_meas : Measurable (hatIMulConvENN P₁ P₂ c₁ c₂ σ μ z₁ z₂ s₁ s₂) := by
    refine Measurable.ite measurableSet_Ioi ?_ measurable_const
    exact hmeas_pair.lintegral_prod_left'
  have hmap : ℙ.map (X₁ * X₂) =
      volume.withDensity (hatIMulConvENN P₁ P₂ c₁ c₂ σ μ z₁ z₂ s₁ s₂) := by
    refine Measure.ext fun A hA ↦ ?_
    rw [Measure.map_apply_of_aemeasurable (hX₁_meas.mul hX₂_meas) hA, withDensity_apply _ hA]
    let S_prod : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 * p.2 ∈ A}
    have hS_meas : MeasurableSet S_prod := hA.preimage (measurable_fst.mul measurable_snd)
    have hpre_eq : (X₁ * X₂) ⁻¹' A = (fun ω ↦ (X₁ ω, X₂ ω)) ⁻¹' S_prod := rfl
    have hf1_enn_meas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (f₁ x)) :=
      ENNReal.measurable_ofReal.comp hf₁_meas
    rw [hpre_eq, ← Measure.map_apply_of_aemeasurable (hX₁_meas.prodMk hX₂_meas) hS_meas,
      hjoint, Measure.prod_apply hS_meas,
      lintegral_withDensity_eq_lintegral_mul _ hf1_enn_meas
        (measurable_measure_prodMk_left hS_meas)]
    have hinner : ∀ x : ℝ,
        ENNReal.ofReal (f₁ x) *
          (volume.withDensity (fun y ↦ ENNReal.ofReal (f₂ y))) (Prod.mk x ⁻¹' S_prod) =
        if 0 < x then
          ∫⁻ u in A, ENNReal.ofReal (f₁ x * f₂ (u / x) * x⁻¹)
        else 0 := by
      intro x
      by_cases hx : 0 < x
      · simp only [hx, ↓reduceIte]
        rw [withDensity_apply _ (hS_meas.preimage measurable_prodMk_left),
          ← lintegral_indicator (hS_meas.preimage measurable_prodMk_left)]
        have h_restrict_y :
            (∫⁻ y : ℝ, (Prod.mk x ⁻¹' S_prod).indicator
              (fun y ↦ ENNReal.ofReal (f₂ y)) y) =
            ∫⁻ y in Ioi 0,
              A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x * y) * ENNReal.ofReal (f₂ y) := by
          rw [← lintegral_indicator measurableSet_Ioi]
          refine lintegral_congr fun y ↦ ?_
          by_cases hy : 0 < y
          · by_cases hxyA : x * y ∈ A
            · simp [hy, S_prod, hxyA]
            · simp [hy, S_prod, hxyA]
          · have hyle : y ≤ 0 := not_lt.mp hy
            simp [hy, f₂, hatIPDF_of_nonpos _ _ _ _ _ hyle]
        rw [h_restrict_y]
        have himg : (fun y : ℝ ↦ x * y) '' Ioi 0 = Ioi 0 := by
          ext u
          simp only [mem_image, mem_Ioi]
          exact ⟨fun ⟨y, hy, hyu⟩ ↦ hyu ▸ mul_pos hx hy,
            fun hu ↦ ⟨u / x, div_pos hu hx, mul_div_cancel₀ u hx.ne'⟩⟩
        have hsub := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
          (measurableSet_Ioi (a := (0 : ℝ)))
          (fun y _ ↦ ((hasDerivAt_id' y).const_mul x).hasDerivWithinAt)
          ((mul_right_injective₀ hx.ne').injOn)
          (fun u : ℝ ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞)) u * ENNReal.ofReal (f₂ (u / x)))
        rw [himg] at hsub
        have hsub_lhs : (∫⁻ u in Ioi 0,
              A.indicator (fun _ ↦ (1 : ℝ≥0∞)) u * ENNReal.ofReal (f₂ (u / x))) =
            ∫⁻ y in Ioi 0,
              ENNReal.ofReal x *
                (A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x * y) * ENNReal.ofReal (f₂ y)) := by
          rw [hsub]
          refine setLIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
          simp only [mul_one, abs_of_pos hx, mul_div_cancel_left₀ y hx.ne']
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hsub_lhs
        have h_int_y : (∫⁻ y in Ioi 0,
              A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x * y) * ENNReal.ofReal (f₂ y)) =
            ENNReal.ofReal x⁻¹ * ∫⁻ u in Ioi 0,
              A.indicator (fun _ ↦ (1 : ℝ≥0∞)) u * ENNReal.ofReal (f₂ (u / x)) := by
          rw [hsub_lhs, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hx.le),
            inv_mul_cancel₀ hx.ne', ENNReal.ofReal_one, one_mul]
        rw [h_int_y, ← mul_assoc, mul_comm (ENNReal.ofReal (f₁ x)), mul_assoc,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator hA]
        refine lintegral_congr fun u ↦ ?_
        by_cases hu : 0 < u
        · by_cases huA : u ∈ A
          · have hf1_nn : 0 ≤ f₁ x := hX₁.pdf_nonneg x hx
            have hf2_nn : 0 ≤ f₂ (u / x) := hX₂.pdf_nonneg (u / x) (div_pos hu hx)
            simp only [hu, huA, indicator_of_mem, mem_Ioi, one_mul]
            rw [ENNReal.ofReal_mul (mul_nonneg hf1_nn hf2_nn),
              ENNReal.ofReal_mul hf1_nn]
            ring
          · simp [hu, huA]
        · have hule : u ≤ 0 := not_lt.mp hu
          have hdiv_le : u / x ≤ 0 := div_nonpos_of_nonpos_of_nonneg hule hx.le
          rw [indicator_of_notMem (mt mem_Ioi.mp hu)]
          by_cases huA : u ∈ A
          · simp [huA, f₂, hatIPDF_of_nonpos _ _ _ _ _ hdiv_le]
          · simp [huA]
      · have hxle : x ≤ 0 := not_lt.mp hx
        simp [hx, f₁, hatIPDF_of_nonpos _ _ _ _ _ hxle]
    simp only [Pi.mul_apply]
    rw [lintegral_congr hinner]
    have h_ind_eq : (∫⁻ a : ℝ,
          if 0 < a then ∫⁻ u in A, ENNReal.ofReal (f₁ a * f₂ (u / a) * a⁻¹) else 0) =
        ∫⁻ x : ℝ, (Ioi 0).indicator
          (fun x ↦ ∫⁻ u in A, ENNReal.ofReal (f₁ x * f₂ (u / x) * x⁻¹)) x := by
      congr 1
    have hswap_lhs : (∫⁻ x : ℝ, (Ioi 0).indicator
          (fun x ↦ ∫⁻ u in A, ENNReal.ofReal (f₁ x * f₂ (u / x) * x⁻¹)) x) =
        ∫⁻ x in Ioi 0, ∫⁻ u in A, ENNReal.ofReal (f₁ x * f₂ (u / x) * x⁻¹) :=
      lintegral_indicator measurableSet_Ioi _
    rw [h_ind_eq, hswap_lhs, lintegral_lintegral_swap hmeas_pair.aemeasurable]
    refine setLIntegral_congr_fun hA fun u _ ↦ ?_
    by_cases hu : 0 < u
    · dsimp only [f₁, f₂]
      simp [hatIMulConvENN, hu]
    · have hule : u ≤ 0 := not_lt.mp hu
      simp only [hatIMulConvENN, hu, ↓reduceIte]
      refine (lintegral_eq_zero_iff' ?_).mpr ?_
      · exact (ENNReal.measurable_ofReal.comp
          ((hf₁_meas.mul (hf₂_meas.comp (measurable_const.div measurable_id))).mul
            measurable_inv)).aemeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hdiv_le : u / x ≤ 0 := div_nonpos_of_nonpos_of_nonneg hule hx.le
        simp [f₂, hatIPDF_of_nonpos _ _ _ _ _ hdiv_le]
  refine ⟨hasPDF_of_map_eq_withDensity (hX₁_meas.mul hX₂_meas) _ hconv_meas.aemeasurable hmap, ?_⟩
  have hae_fin : ∀ᵐ u ∂volume, hatIMulConvENN P₁ P₂ c₁ c₂ σ μ z₁ z₂ s₁ s₂ u ≠ ⊤ := by
    refine (ae_lt_top hconv_meas ?_).mono fun _ h ↦ h.ne
    exact lt_top_iff_ne_top.mp (calc
      (∫⁻ u, hatIMulConvENN P₁ P₂ c₁ c₂ σ μ z₁ z₂ s₁ s₂ u)
        = (volume.withDensity (hatIMulConvENN P₁ P₂ c₁ c₂ σ μ z₁ z₂ s₁ s₂)) univ := by
            rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      _ = (ℙ.map (X₁ * X₂)) univ := by rw [hmap]
      _ = ℙ univ := Measure.map_apply_of_aemeasurable (hX₁_meas.mul hX₂_meas) MeasurableSet.univ
      _ < ⊤ := measure_lt_top ℙ univ)
  have hae_eq : hatIMulConvENN P₁ P₂ c₁ c₂ σ μ z₁ z₂ s₁ s₂ =ᵐ[volume]
      fun u : ℝ ↦ ENNReal.ofReal (hatIMulConv P₁ P₂ c₁ c₂ σ μ z₁ z₂ s₁ s₂ u) := by
    filter_upwards [hae_fin] with u hu_fin
    by_cases hu : 0 < u
    · simp only [hatIMulConvENN, hatIMulConv, hu, ↓reduceIte] at hu_fin ⊢
      have hnonneg_u : 0 ≤ᶠ[ae (volume.restrict (Ioi 0))] fun x : ℝ ↦
          f₁ x * f₂ (u / x) * x⁻¹ := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        exact mul_nonneg (mul_nonneg (hX₁.pdf_nonneg x hx)
          (hX₂.pdf_nonneg (u / x) (div_pos hu hx))) (inv_nonneg.mpr hx.le)
      have hint_u : IntegrableOn (fun x : ℝ ↦ f₁ x * f₂ (u / x) * x⁻¹) (Ioi 0) volume := by
        refine ⟨((hf₁_meas.mul (hf₂_meas.comp (measurable_const.div measurable_id))).mul
          measurable_inv).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_eNorm]
        refine lt_of_le_of_lt (lintegral_mono_ae ?_) (lt_top_iff_ne_top.mpr hu_fin)
        filter_upwards [hnonneg_u] with x hx
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hx]
      exact (ofReal_integral_eq_lintegral_ofReal hint_u hnonneg_u).symm
    · simp [hatIMulConvENN, hatIMulConv, hu]
  rw [pdf, hmap]
  exact (Measure.rnDeriv_withDensity volume hconv_meas).trans hae_eq

end MellinConvolution

end

end Papers.arxiv_2407_14554
