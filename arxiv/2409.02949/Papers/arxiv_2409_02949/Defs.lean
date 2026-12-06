module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Glenn Bruda, "An alternative proof of the
   Puiseux representation of the exponential integral", arXiv:2409.02949 (v1),
   https://arxiv.org/abs/2409.02949v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic
import Mathlib.Data.EReal.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cauchy Principal Value, Exponential Integral, and Harmonic Numbers

This module formalizes the foundational definitions from Section 1 and the start of Section 2 of
Glenn Bruda's *"An alternative proof of the Puiseux representation of the exponential integral"*
(`arXiv:2409.02949v1`):

- The symmetric Cauchy principal value $\dashint_a^b f(t)\,dt$ for extended real endpoints
  $a, b \in \overline{\mathbb{R}}$ (`EReal`) around an interior singularity $c \in (a, b)$.
- The exponential integral $\mathrm{Ei} : \mathbb{R}^\times \to \mathbb{R}$ defined via the
  Cauchy principal value $\dashint_{-\infty}^x \frac{e^t}{t}\,dt$, its reduction to the standard
  convergent improper integral $\int_{-\infty}^x \frac{e^t}{t}\,dt$ for $x < 0$, and its agreement
  with `Real.cauchyExpIntegral` on $\mathbb{R}^\times$.
- The real-valued harmonic numbers $H_n = \sum_{k=1}^n 1/k$ built on Mathlib's `harmonic`.

## Main declarations

- `Papers.arxiv_2409_02949.cauchyPVUpper`, `Papers.arxiv_2409_02949.cauchyPVLower`,
  `Papers.arxiv_2409_02949.cauchyPVApprox`, `Papers.arxiv_2409_02949.HasCauchyPV`,
  `Papers.arxiv_2409_02949.cauchyPV`: symmetric Cauchy principal value on extended real
  intervals $(a, b)$ around an interior point $c \in (a, b)$.
- `Papers.arxiv_2409_02949.ei`, `Papers.arxiv_2409_02949.ei_of_neg`,
  `Papers.arxiv_2409_02949.ei_of_pos`, `Papers.arxiv_2409_02949.hasCauchyPV_exp_div_of_pos`,
  `Papers.arxiv_2409_02949.ei_eq_cauchyExpIntegral`: the exponential integral $\mathrm{Ei}(x)$
  and its agreement with `Real.cauchyExpIntegral`.
- `Papers.arxiv_2409_02949.harmonicNum`, `Papers.arxiv_2409_02949.harmonicNum_eq_sum_Icc`:
  real-valued harmonic numbers $H_n$.

## Source correspondence

- `main.tex` (Definition of Cauchy principal value, lines 144–150):
  `cauchyPVUpper`, `cauchyPVLower`, `cauchyPVApprox`, `HasCauchyPV`, `cauchyPV`.
- `main.tex` (Definition of Exponential integral, lines 154–159):
  `ei`, `ei_of_pos`, `hasCauchyPV_exp_div_of_pos`, `ei_eq_cauchyExpIntegral`.
- `main.tex` (Remark on negative arguments, lines 161–166):
  `ei_of_neg`, `ei_eq_neg_expIntegralE1_neg`.
- `main.tex` (Definition of Harmonic numbers, lines 186–188):
  `harmonicNum`, `harmonicNum_eq_sum_Icc`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Lemma 1).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2409_02949

/-! ### Cauchy Principal Value on Extended Real Intervals -/

/-- The upper punctured-interval integral $\int_{c+\varepsilon}^b f(t)\,dt$ for an upper endpoint
$b \in \overline{\mathbb{R}}$, interior point $c \in \mathbb{R}$, and radius $\varepsilon > 0$. -/
@[expose] noncomputable def cauchyPVUpper (f : ℝ → ℝ) (b : EReal) (c ε : ℝ) : ℝ :=
  match b with
  | ⊤ => ∫ t in Ioi (c + ε), f t
  | (b₀ : ℝ) => ∫ t in (c + ε)..b₀, f t
  | ⊥ => 0

/-- Definitional unfolding lemma for `cauchyPVUpper`. -/
lemma cauchyPVUpper_def :
    cauchyPVUpper = fun (f : ℝ → ℝ) (b : EReal) (c ε : ℝ) ↦
      match b with
      | ⊤ => ∫ t in Ioi (c + ε), f t
      | (b₀ : ℝ) => ∫ t in (c + ε)..b₀, f t
      | ⊥ => 0 := rfl

/-- Evaluation of `cauchyPVUpper` at $b = +\infty$. -/
@[simp]
lemma cauchyPVUpper_top (f : ℝ → ℝ) (c ε : ℝ) :
    cauchyPVUpper f ⊤ c ε = ∫ t in Ioi (c + ε), f t := rfl

/-- Evaluation of `cauchyPVUpper` at a finite endpoint $b_0 \in \mathbb{R}$. -/
@[simp]
lemma cauchyPVUpper_coe (f : ℝ → ℝ) (b₀ c ε : ℝ) :
    cauchyPVUpper f (b₀ : EReal) c ε = ∫ t in (c + ε)..b₀, f t := rfl

/-- The lower punctured-interval integral $\int_a^{c-\varepsilon} f(t)\,dt$ for a lower endpoint
$a \in \overline{\mathbb{R}}$, interior point $c \in \mathbb{R}$, and radius $\varepsilon > 0$. -/
@[expose] noncomputable def cauchyPVLower (f : ℝ → ℝ) (a : EReal) (c ε : ℝ) : ℝ :=
  match a with
  | ⊥ => ∫ t in Iio (c - ε), f t
  | (a₀ : ℝ) => ∫ t in a₀..(c - ε), f t
  | ⊤ => 0

/-- Definitional unfolding lemma for `cauchyPVLower`. -/
lemma cauchyPVLower_def :
    cauchyPVLower = fun (f : ℝ → ℝ) (a : EReal) (c ε : ℝ) ↦
      match a with
      | ⊥ => ∫ t in Iio (c - ε), f t
      | (a₀ : ℝ) => ∫ t in a₀..(c - ε), f t
      | ⊤ => 0 := rfl

/-- Evaluation of `cauchyPVLower` at $a = -\infty$. -/
@[simp]
lemma cauchyPVLower_bot (f : ℝ → ℝ) (c ε : ℝ) :
    cauchyPVLower f ⊥ c ε = ∫ t in Iio (c - ε), f t := rfl

/-- Evaluation of `cauchyPVLower` at a finite endpoint $a_0 \in \mathbb{R}$. -/
@[simp]
lemma cauchyPVLower_coe (f : ℝ → ℝ) (a₀ c ε : ℝ) :
    cauchyPVLower f (a₀ : EReal) c ε = ∫ t in a₀..(c - ε), f t := rfl

/-- The symmetric $\varepsilon$-punctured integral
$\int_{c+\varepsilon}^b f(t)\,dt + \int_a^{c-\varepsilon} f(t)\,dt$. -/
@[expose] noncomputable def cauchyPVApprox (f : ℝ → ℝ) (a b : EReal) (c ε : ℝ) : ℝ :=
  cauchyPVUpper f b c ε + cauchyPVLower f a c ε

/-- Definitional unfolding lemma for `cauchyPVApprox`. -/
lemma cauchyPVApprox_def :
    cauchyPVApprox = fun (f : ℝ → ℝ) (a b : EReal) (c ε : ℝ) ↦
      cauchyPVUpper f b c ε + cauchyPVLower f a c ε := rfl

/-- Pointwise evaluation of `cauchyPVApprox`. -/
@[simp]
lemma cauchyPVApprox_apply (f : ℝ → ℝ) (a b : EReal) (c ε : ℝ) :
    cauchyPVApprox f a b c ε = cauchyPVUpper f b c ε + cauchyPVLower f a c ε := rfl

/-- Predicate asserting that $f$ admits Cauchy principal value $I \in \mathbb{R}$ on $(a, b)$
around the interior point $c \in (a, b)$:
$a < c < b$, $f$ is integrable on the punctured upper and lower regions $(c + \varepsilon, b)$ and
$(a, c - \varepsilon)$ for sufficiently small $\varepsilon > 0$, and
$\lim_{\varepsilon \to 0^+} \left(\int_{c+\varepsilon}^b f(t)\,dt +
\int_a^{c-\varepsilon} f(t)\,dt\right) = I$. -/
@[expose] def HasCauchyPV (f : ℝ → ℝ) (a b : EReal) (c I : ℝ) : Prop :=
  a < (c : EReal) ∧ (c : EReal) < b ∧
    (∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      match b with
      | ⊤ => IntegrableOn f (Ioi (c + ε))
      | (b₀ : ℝ) => IntervalIntegrable f volume (c + ε) b₀
      | ⊥ => False) ∧
    (∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      match a with
      | ⊥ => IntegrableOn f (Iio (c - ε))
      | (a₀ : ℝ) => IntervalIntegrable f volume a₀ (c - ε)
      | ⊤ => False) ∧
    Tendsto (cauchyPVApprox f a b c) (𝓝[>] (0 : ℝ)) (𝓝 I)

/-- Defining equivalence for `HasCauchyPV`. -/
lemma hasCauchyPV_def (f : ℝ → ℝ) (a b : EReal) (c I : ℝ) :
    HasCauchyPV f a b c I ↔
      a < (c : EReal) ∧ (c : EReal) < b ∧
        (∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
          match b with
          | ⊤ => IntegrableOn f (Ioi (c + ε))
          | (b₀ : ℝ) => IntervalIntegrable f volume (c + ε) b₀
          | ⊥ => False) ∧
        (∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
          match a with
          | ⊥ => IntegrableOn f (Iio (c - ε))
          | (a₀ : ℝ) => IntervalIntegrable f volume a₀ (c - ε)
          | ⊤ => False) ∧
        Tendsto (cauchyPVApprox f a b c) (𝓝[>] (0 : ℝ)) (𝓝 I) := Iff.rfl

/-- The Cauchy principal value $\dashint_a^b f(t)\,dt$ around $c \in (a, b)$, or `0` when the
principal-value limit does not exist. -/
@[expose] noncomputable def cauchyPV (f : ℝ → ℝ) (a b : EReal) (c : ℝ) : ℝ :=
  by classical exact if h : ∃ I : ℝ, HasCauchyPV f a b c I then h.choose else 0

/-- Definitional unfolding lemma for `cauchyPV`. -/
lemma cauchyPV_def :
    cauchyPV = fun (f : ℝ → ℝ) (a b : EReal) (c : ℝ) ↦
      by classical exact if h : ∃ I : ℝ, HasCauchyPV f a b c I then h.choose else 0 := rfl

/-- Extracting the principal-value limit from `HasCauchyPV`. -/
theorem HasCauchyPV.tendsto {f : ℝ → ℝ} {a b : EReal} {c I : ℝ}
    (h : HasCauchyPV f a b c I) :
    Tendsto (cauchyPVApprox f a b c) (𝓝[>] (0 : ℝ)) (𝓝 I) :=
  h.2.2.2.2

/-- Uniqueness of the Cauchy principal value. -/
theorem HasCauchyPV.unique {f : ℝ → ℝ} {a b : EReal} {c I₁ I₂ : ℝ}
    (h₁ : HasCauchyPV f a b c I₁) (h₂ : HasCauchyPV f a b c I₂) : I₁ = I₂ :=
  tendsto_nhds_unique h₁.tendsto h₂.tendsto

/-- Evaluation of `cauchyPV` when `HasCauchyPV f a b c I` holds. -/
theorem HasCauchyPV.cauchyPV_eq {f : ℝ → ℝ} {a b : EReal} {c I : ℝ}
    (h : HasCauchyPV f a b c I) : cauchyPV f a b c = I := by
  classical
  have hex : ∃ J : ℝ, HasCauchyPV f a b c J := ⟨I, h⟩
  simp only [cauchyPV, hex, dite_true]
  exact hex.choose_spec.unique h

/-- Default value `0` of `cauchyPV` when no Cauchy principal value exists. -/
theorem cauchyPV_of_not_exists {f : ℝ → ℝ} {a b : EReal} {c : ℝ}
    (h : ¬ ∃ I : ℝ, HasCauchyPV f a b c I) : cauchyPV f a b c = 0 := by
  classical
  simp only [cauchyPV, h, dite_false]

private lemma cauchyPVUpper_congr_of_lt {f g : ℝ → ℝ} {b : EReal} {c : ℝ}
    (hcb : (c : EReal) < b) (hfg : ∀ t : ℝ, t ≠ c → f t = g t) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), cauchyPVUpper f b c ε = cauchyPVUpper g b c ε := by
  cases b with
  | bot => exact absurd hcb not_lt_bot
  | top =>
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp only [cauchyPVUpper_top]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦
      hfg t (by linarith [show c + ε < t from ht])
  | coe b₀ =>
    rw [EReal.coe_lt_coe_iff] at hcb
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hcb)] with ε hε
    simp only [cauchyPVUpper_coe]
    refine intervalIntegral.integral_congr fun t ht ↦ hfg t ?_
    rw [uIcc_of_le (by linarith [hε.2])] at ht
    linarith [hε.1, ht.1]

private lemma cauchyPVLower_congr_of_lt {f g : ℝ → ℝ} {a : EReal} {c : ℝ}
    (hac : a < (c : EReal)) (hfg : ∀ t : ℝ, t ≠ c → f t = g t) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), cauchyPVLower f a c ε = cauchyPVLower g a c ε := by
  cases a with
  | top => exact absurd hac not_top_lt
  | bot =>
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp only [cauchyPVLower_bot]
    exact setIntegral_congr_fun measurableSet_Iio fun t ht ↦
      hfg t (by linarith [show t < c - ε from ht])
  | coe a₀ =>
    rw [EReal.coe_lt_coe_iff] at hac
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hac)] with ε hε
    simp only [cauchyPVLower_coe]
    refine intervalIntegral.integral_congr fun t ht ↦ hfg t ?_
    rw [uIcc_of_le (by linarith [hε.2])] at ht
    linarith [hε.1, ht.2]

/-- Congruence of `HasCauchyPV` for functions agreeing away from the singularity `c`. -/
theorem HasCauchyPV.congr {f g : ℝ → ℝ} {a b : EReal} {c I : ℝ}
    (h : HasCauchyPV f a b c I) (hfg : ∀ t : ℝ, t ≠ c → f t = g t) :
    HasCauchyPV g a b c I := by
  refine ⟨h.1, h.2.1, ?_, ?_, h.tendsto.congr' ?_⟩
  · cases b with
    | bot => exact absurd h.2.1 not_lt_bot
    | top =>
      filter_upwards [h.2.2.1, self_mem_nhdsWithin] with ε hf_int (hε : 0 < ε)
      exact hf_int.congr_fun
        (fun t ht ↦ hfg t (by linarith [show c + ε < t from ht])) measurableSet_Ioi
    | coe b₀ =>
      have hcb : c < b₀ := EReal.coe_lt_coe_iff.mp h.2.1
      filter_upwards [h.2.2.1, Ioo_mem_nhdsGT (sub_pos.mpr hcb)] with ε hf_int hε
      change IntervalIntegrable f volume (c + ε) b₀ at hf_int
      change IntervalIntegrable g volume (c + ε) b₀
      have hle : c + ε ≤ b₀ := by linarith [hε.2]
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle] at hf_int ⊢
      exact hf_int.congr_fun (fun t ht ↦ hfg t (by linarith [hε.1, ht.1])) measurableSet_Ioc
  · cases a with
    | top => exact absurd h.1 not_top_lt
    | bot =>
      filter_upwards [h.2.2.2.1, self_mem_nhdsWithin] with ε hf_int (hε : 0 < ε)
      exact hf_int.congr_fun
        (fun t ht ↦ hfg t (by linarith [show t < c - ε from ht])) measurableSet_Iio
    | coe a₀ =>
      have hac : a₀ < c := EReal.coe_lt_coe_iff.mp h.1
      filter_upwards [h.2.2.2.1, Ioo_mem_nhdsGT (sub_pos.mpr hac)] with ε hf_int hε
      change IntervalIntegrable f volume a₀ (c - ε) at hf_int
      change IntervalIntegrable g volume a₀ (c - ε)
      have hle : a₀ ≤ c - ε := by linarith [hε.2]
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle] at hf_int ⊢
      exact hf_int.congr_fun (fun t ht ↦ hfg t (by linarith [hε.1, ht.2])) measurableSet_Ioc
  · filter_upwards [cauchyPVUpper_congr_of_lt h.2.1 hfg,
      cauchyPVLower_congr_of_lt h.1 hfg] with ε hup hlow
    simp only [cauchyPVApprox_apply, hup, hlow]

/-- Addition of Cauchy principal values. -/
theorem HasCauchyPV.add {f g : ℝ → ℝ} {a b : EReal} {c I J : ℝ}
    (hf : HasCauchyPV f a b c I) (hg : HasCauchyPV g a b c J) :
    HasCauchyPV (fun t ↦ f t + g t) a b c (I + J) := by
  refine ⟨hf.1, hf.2.1, ?_, ?_, (hf.tendsto.add hg.tendsto).congr' ?_⟩
  · cases b with
    | bot => exact hf.2.2.1
    | top =>
      filter_upwards [hf.2.2.1, hg.2.2.1] with ε hfu hgu
      exact hfu.add hgu
    | coe b₀ =>
      filter_upwards [hf.2.2.1, hg.2.2.1] with ε hfu hgu
      exact hfu.add hgu
  · cases a with
    | top => exact hf.2.2.2.1
    | bot =>
      filter_upwards [hf.2.2.2.1, hg.2.2.2.1] with ε hfl hgl
      exact hfl.add hgl
    | coe a₀ =>
      filter_upwards [hf.2.2.2.1, hg.2.2.2.1] with ε hfl hgl
      exact hfl.add hgl
  · filter_upwards [hf.2.2.1, hg.2.2.1, hf.2.2.2.1, hg.2.2.2.1] with ε hfu hgu hfl hgl
    have hup_eq : cauchyPVUpper (fun t ↦ f t + g t) b c ε =
        cauchyPVUpper f b c ε + cauchyPVUpper g b c ε := by
      cases b with
      | bot => exact False.elim hfu
      | top =>
        simp only [cauchyPVUpper_top]
        exact integral_add hfu hgu
      | coe b₀ =>
        simp only [cauchyPVUpper_coe]
        exact intervalIntegral.integral_add hfu hgu
    have hlow_eq : cauchyPVLower (fun t ↦ f t + g t) a c ε =
        cauchyPVLower f a c ε + cauchyPVLower g a c ε := by
      cases a with
      | top => exact False.elim hfl
      | bot =>
        simp only [cauchyPVLower_bot]
        exact integral_add hfl hgl
      | coe a₀ =>
        simp only [cauchyPVLower_coe]
        exact intervalIntegral.integral_add hfl hgl
    simp only [cauchyPVApprox_apply, hup_eq, hlow_eq]
    ring

/-! ### Exponential Integral $\mathrm{Ei} : \mathbb{R}^\times \to \mathbb{R}$ -/

/-- The exponential integral $\mathrm{Ei}(x) = \dashint_{-\infty}^x \frac{e^t}{t}\,dt$ on
$\mathbb{R}^\times = \mathbb{R} \setminus \{0\}$, totalized to $0$ at $x = 0$.
For $x < 0$, the interval $(-\infty, x)$ avoids the singularity at $0$ and $\mathrm{Ei}(x)$ reduces
to the convergent improper integral $\int_{-\infty}^x \frac{e^t}{t}\,dt$; for $x > 0$, it is the
Cauchy principal value around $0$. -/
@[expose] noncomputable def ei (x : ℝ) : ℝ :=
  if x = 0 then 0
  else if x < 0 then ∫ t in Iio x, Real.exp t / t
  else cauchyPV (fun t : ℝ ↦ Real.exp t / t) ⊥ (x : EReal) 0

/-- Definitional unfolding lemma for `ei`. -/
lemma ei_def :
    ei = fun x : ℝ ↦
      if x = 0 then 0
      else if x < 0 then ∫ t in Iio x, Real.exp t / t
      else cauchyPV (fun t : ℝ ↦ Real.exp t / t) ⊥ (x : EReal) 0 := rfl

/-- Totalized value of `ei` at $x = 0 \notin \mathbb{R}^\times$. -/
@[simp]
lemma ei_zero : ei 0 = 0 := by
  simp [ei_def]

/-- For $x < 0$, $\mathrm{Ei}(x)$ coincides with the standard convergent improper integral
$\int_{-\infty}^x \frac{e^t}{t}\,dt$. -/
theorem ei_of_neg {x : ℝ} (hx : x < 0) :
    ei x = ∫ t in Iio x, Real.exp t / t := by
  simp [ei_def, hx.ne, hx]

/-- For $x > 0$, $\mathrm{Ei}(x)$ equals the Cauchy principal value
$\dashint_{-\infty}^x \frac{e^t}{t}\,dt$ around $0$. -/
theorem ei_of_pos {x : ℝ} (hx : 0 < x) :
    ei x = cauchyPV (fun t : ℝ ↦ Real.exp t / t) ⊥ (x : EReal) 0 := by
  simp [ei_def, hx.ne', not_lt.mpr hx.le]

/-- For $x < 0$, $\mathrm{Ei}(x) = -E_1(-x)$. -/
theorem ei_eq_neg_expIntegralE1_neg {x : ℝ} (hx : x < 0) :
    ei x = -Real.expIntegralE1 (-x) := by
  rw [ei_of_neg hx, Real.expIntegralE1_apply, ← integral_neg]
  have hpre : (Neg.neg ⁻¹' Iio x : Set ℝ) = Ioi (-x) := by
    ext t; simp
  have hmap := MeasureTheory.setIntegral_map (μ := (volume : Measure ℝ)) (g := Neg.neg)
    (f := fun t : ℝ ↦ Real.exp t / t) (s := Iio x) measurableSet_Iio
    (Measurable.aestronglyMeasurable (by fun_prop)) measurable_neg.aemeasurable
  rw [Measure.map_neg_eq_self, hpre] at hmap
  rw [hmap]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring

/-- For $x > 0$, the integrand $t \mapsto e^t / t$ admits Cauchy principal value
`Real.cauchyExpIntegral x` on $(-\infty, x)$ around $0$. -/
theorem hasCauchyPV_exp_div_of_pos {x : ℝ} (hx : 0 < x) :
    HasCauchyPV (fun t : ℝ ↦ Real.exp t / t) ⊥ (x : EReal) 0 (Real.cauchyExpIntegral x) := by
  refine ⟨EReal.bot_lt_coe 0, EReal.coe_lt_coe_iff.mpr hx, ?_, ?_, ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hx] with ε hε
    refine ContinuousOn.intervalIntegrable
      (Real.continuous_exp.continuousOn.div continuousOn_id ?_)
    intro t ht
    rw [zero_add, Set.uIcc_of_le hε.2.le] at ht
    linarith [hε.1, ht.1]
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [zero_sub]
    have hcomp : IntegrableOn ((fun t : ℝ ↦ Real.exp t / t) ∘ Neg.neg) (Ioi ε) := by
      refine (Real.integrableOn_exp_neg_div_Ioi hε).neg.congr_fun
        (fun t _ ↦ by dsimp; ring) measurableSet_Ioi
    have hmap :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding (f := fun t : ℝ ↦ Real.exp t / t)
        (s := Iio (-ε))
    have hpre : Neg.neg ⁻¹' Iio (-ε) = Ioi ε := by ext t; simp
    rw [hpre] at hmap
    exact hmap.mp hcomp
  · refine (Real.tendsto_cauchyPV_expIntegral_Iio hx).congr fun ε ↦ ?_
    simp only [cauchyPVApprox_apply, cauchyPVUpper_coe, cauchyPVLower_bot, zero_add, zero_sub]
    ring

/-- For all $x \in \mathbb{R}^\times$, $\mathrm{Ei}(x)$ agrees with `Real.cauchyExpIntegral x`. -/
theorem ei_eq_cauchyExpIntegral {x : ℝ} (hx : x ≠ 0) :
    ei x = Real.cauchyExpIntegral x := by
  rcases lt_trichotomy x 0 with hxlt | rfl | hxgt
  · rw [ei_eq_neg_expIntegralE1_neg hxlt, Real.cauchyExpIntegral_eq_neg_expIntegralE1_neg hxlt]
  · exact absurd rfl hx
  · rw [ei_of_pos hxgt, (hasCauchyPV_exp_div_of_pos hxgt).cauchyPV_eq]

/-! ### Harmonic Numbers -/

/-- The $n$-th harmonic number $H_n = \sum_{k=1}^n \frac{1}{k} \in \mathbb{R}$. -/
@[expose] def harmonicNum (n : ℕ) : ℝ :=
  (harmonic n : ℝ)

/-- Definitional unfolding lemma for `harmonicNum`. -/
lemma harmonicNum_def : harmonicNum = fun n : ℕ ↦ (harmonic n : ℝ) := rfl

/-- Evaluation of `harmonicNum` via Mathlib's `harmonic`. -/
@[simp]
lemma harmonicNum_apply (n : ℕ) : harmonicNum n = (harmonic n : ℝ) := rfl

/-- Base value $H_0 = 0$. -/
lemma harmonicNum_zero : harmonicNum 0 = 0 := by
  simp [harmonicNum_def]

/-- Recurrence $H_{n+1} = H_n + \frac{1}{n + 1}$. -/
lemma harmonicNum_succ (n : ℕ) :
    harmonicNum (n + 1) = harmonicNum n + 1 / ((n : ℝ) + 1) := by
  simp [harmonicNum_def, harmonic_succ]

/-- Explicit finite-sum representation $H_n = \sum_{k=1}^n \frac{1}{k}$. -/
theorem harmonicNum_eq_sum_Icc (n : ℕ) :
    harmonicNum n = ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [harmonicNum_succ, ih, Finset.sum_Icc_succ_top (Nat.succ_pos n)]
    push_cast
    rfl

end Papers.arxiv_2409_02949
