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

public import Papers.arxiv_2407_20349.TypeARationalTransform
public import Papers.arxiv_2407_20349.TypeATrigonometricWDVV

/-!
# Type $A_n$ Rational-to-Trigonometric Coordinate Change and Pointwise Comparison

First half of Section 5.1 of Feigin--Kaminski--Strachan (`arXiv:2407.20349v1`):
* trigonometric parameter assignments `anRat2TrigM`, `anRat2TrigA`, `anRat2TrigB`, `anRat2TrigC`
  (`\eqref{eqn.Anrat2trig.params}`);
* invertible linear coordinate change `anRat2TrigCoord` / `anRat2TrigCoordInv` /
  `anRat2TrigLinearEquiv` (`\eqref{eqn: An rat2trig coord}`) and basis contraction formula
  `sum_anRat2TrigBasis`;
* exact pointwise polynomial cancellation and difference identity
  `anRat2Trig_diff_eq_sum_cothPotential_sub`.

## Main declarations

* `Papers.arxiv_2407_20349.anRat2TrigM`, `Papers.arxiv_2407_20349.anRat2TrigM_ne_zero`,
  `Papers.arxiv_2407_20349.anRat2TrigA`, `Papers.arxiv_2407_20349.anRat2TrigB`,
  `Papers.arxiv_2407_20349.anRat2TrigC`
* `Papers.arxiv_2407_20349.anRat2TrigCoord`, `Papers.arxiv_2407_20349.anRat2TrigCoordInv`,
  `Papers.arxiv_2407_20349.anRat2TrigLinearEquiv`,
  `Papers.arxiv_2407_20349.sum_anRat2TrigBasis`
* `Papers.arxiv_2407_20349.anRat2Trig_diff_eq_sum_cothPotential_sub`

## Source correspondence

Corresponds to `main.tex` Section 5.1 (`\label{sn.Anr2t}`,
lines 982--1076): `\eqref{eqn.Anrat2trig.params}`, `\eqref{eqn: An rat2trig coord}`, and the
cubic/non-polynomial comparison calculation in the proof of Theorem 5.1.

## Formalization notes

None in the definitions and pointwise cancellation identity proved here; see `ComparisonTypeA.lean`,
`SourceCounterexamples.lean`, and `Papers/arxiv_2407_20349/README.md` (`## Formalization Notes`)
for line 1079 and the reflection quadratic term in Theorem 5.1.
-/

public section

namespace Papers.arxiv_2407_20349

open Filter Matrix Set
open scoped ContDiff Topology

/-! ### Parameter Assignments and Linear Coordinate Change -/

section AnRat2TrigParams

variable {n : ℕ}

/-- Trigonometric multiplicity parameters $m_\alpha = 1$ for $\alpha = \gamma$ and
$m_\alpha = k_\alpha$ otherwise (`\eqref{eqn.Anrat2trig.params}`). -/
def anRat2TrigM (k : Fin n → ℂ) (γ : Fin n) : Fin n → ℂ := fun α ↦ if α = γ then 1 else k α

/-- Definitional unfolding of `anRat2TrigM`. -/
theorem anRat2TrigM_def (k : Fin n → ℂ) (γ : Fin n) :
    anRat2TrigM k γ = fun α ↦ if α = γ then 1 else k α := by rfl

/-- Entry evaluation of `anRat2TrigM`. -/
@[simp, grind =]
theorem anRat2TrigM_apply (k : Fin n → ℂ) (γ α : Fin n) :
    anRat2TrigM k γ α = if α = γ then 1 else k α := by rfl

/-- Nonvanishing of `anRat2TrigM` whenever `∀ i, k i ≠ 0`. -/
theorem anRat2TrigM_ne_zero {k : Fin n → ℂ} (hk : ∀ i, k i ≠ 0) (γ α : Fin n) :
    anRat2TrigM k γ α ≠ 0 := by by_cases hα : α = γ <;> simp [hα, hk α]

/-- Trigonometric parameter $a = -\frac{2}{K + 1}$ (`\eqref{eqn.Anrat2trig.params}`). -/
noncomputable def anRat2TrigA (k : Fin n → ℂ) : ℂ := -2 / (anRatParamSum k + 1)

/-- Definitional unfolding of `anRat2TrigA`. -/
theorem anRat2TrigA_def (k : Fin n → ℂ) : anRat2TrigA k = -2 / (anRatParamSum k + 1) := by rfl

/-- Trigonometric parameter $b = 1$ (`\eqref{eqn.Anrat2trig.params}`). -/
def anRat2TrigB : ℂ := 1

/-- Definitional unfolding of `anRat2TrigB`. -/
theorem anRat2TrigB_def : anRat2TrigB = 1 := by rfl

/-- Trigonometric parameter $c = -(K + k_\gamma + 1)$ (`\eqref{eqn.Anrat2trig.params}`). -/
def anRat2TrigC (k : Fin n → ℂ) (γ : Fin n) : ℂ := -(anRatParamSum k + k γ + 1)

/-- Definitional unfolding of `anRat2TrigC`. -/
theorem anRat2TrigC_def (k : Fin n → ℂ) (γ : Fin n) :
    anRat2TrigC k γ = -(anRatParamSum k + k γ + 1) := by rfl

/-- Linear coordinate map $\hat{x} \mapsto y$ from rational Legendre coordinates to
trigonometric coordinates (`\eqref{eqn: An rat2trig coord}`). -/
noncomputable def anRat2TrigCoord (k : Fin n → ℂ) (γ : Fin n) (hx : Fin n → ℂ) : Fin n → ℂ :=
  fun α ↦ if α = γ then -((anRatParamSum k + 1) / (2 * k γ)) * hx γ
    else ((anRatParamSum k + 1) / (2 * k γ)) * (hx α - hx γ)

/-- Definitional unfolding of `anRat2TrigCoord`. -/
theorem anRat2TrigCoord_def (k : Fin n → ℂ) (γ : Fin n) (hx : Fin n → ℂ) :
    anRat2TrigCoord k γ hx = fun α ↦ if α = γ then -((anRatParamSum k + 1) / (2 * k γ)) * hx γ
      else ((anRatParamSum k + 1) / (2 * k γ)) * (hx α - hx γ) := by rfl

/-- Entry evaluation of `anRat2TrigCoord`. -/
@[simp, grind =]
theorem anRat2TrigCoord_apply (k : Fin n → ℂ) (γ : Fin n) (hx : Fin n → ℂ) (α : Fin n) :
    anRat2TrigCoord k γ hx α = if α = γ then -((anRatParamSum k + 1) / (2 * k γ)) * hx γ
      else ((anRatParamSum k + 1) / (2 * k γ)) * (hx α - hx γ) := by rfl

/-- Inverse linear coordinate map $y \mapsto \hat{x}$. -/
noncomputable def anRat2TrigCoordInv (k : Fin n → ℂ) (γ : Fin n) (y : Fin n → ℂ) : Fin n → ℂ :=
  fun α ↦ if α = γ then -(2 * k γ / (anRatParamSum k + 1)) * y γ
    else (2 * k γ / (anRatParamSum k + 1)) * (y α - y γ)

/-- Definitional unfolding of `anRat2TrigCoordInv`. -/
theorem anRat2TrigCoordInv_def (k : Fin n → ℂ) (γ : Fin n) (y : Fin n → ℂ) :
    anRat2TrigCoordInv k γ y = fun α ↦ if α = γ then -(2 * k γ / (anRatParamSum k + 1)) * y γ
      else (2 * k γ / (anRatParamSum k + 1)) * (y α - y γ) := by rfl

/-- Entry evaluation of `anRat2TrigCoordInv`. -/
@[simp, grind =]
theorem anRat2TrigCoordInv_apply (k : Fin n → ℂ) (γ : Fin n) (y : Fin n → ℂ) (α : Fin n) :
    anRat2TrigCoordInv k γ y α = if α = γ then -(2 * k γ / (anRatParamSum k + 1)) * y γ
      else (2 * k γ / (anRatParamSum k + 1)) * (y α - y γ) := by rfl

/-- Coordinate difference $y_\alpha - y_\gamma$ for $\alpha \neq \gamma$. -/
theorem anRat2TrigCoord_sub_gamma (k : Fin n → ℂ) {γ α : Fin n} (hα : α ≠ γ) (hx : Fin n → ℂ) :
    anRat2TrigCoord k γ hx α - anRat2TrigCoord k γ hx γ =
      ((anRatParamSum k + 1) / (2 * k γ)) * hx α := by
  simp only [anRat2TrigCoord_apply, hα, ↓reduceIte]; ring

/-- Coordinate difference $y_\gamma - y_\alpha$ for $\alpha \neq \gamma$. -/
theorem anRat2TrigCoord_gamma_sub (k : Fin n → ℂ) {γ α : Fin n} (hα : α ≠ γ) (hx : Fin n → ℂ) :
    anRat2TrigCoord k γ hx γ - anRat2TrigCoord k γ hx α =
      -(((anRatParamSum k + 1) / (2 * k γ)) * hx α) := by
  simp only [anRat2TrigCoord_apply, hα, ↓reduceIte]; ring

/-- Coordinate difference $y_\alpha - y_\beta$ for $\alpha, \beta \neq \gamma$. -/
theorem anRat2TrigCoord_sub (k : Fin n → ℂ) {γ α β : Fin n} (hα : α ≠ γ) (hβ : β ≠ γ)
    (hx : Fin n → ℂ) :
    anRat2TrigCoord k γ hx α - anRat2TrigCoord k γ hx β =
      ((anRatParamSum k + 1) / (2 * k γ)) * (hx α - hx β) := by
  simp only [anRat2TrigCoord_apply, hα, hβ, ↓reduceIte]; ring

/-- Left inverse identity `anRat2TrigCoordInv k γ (anRat2TrigCoord k γ hx) = hx`. -/
theorem anRat2TrigCoordInv_anRat2TrigCoord {k : Fin n → ℂ} {γ : Fin n} (hk : k γ ≠ 0)
    (hK : anRatParamSum k + 1 ≠ 0) (hx : Fin n → ℂ) :
    anRat2TrigCoordInv k γ (anRat2TrigCoord k γ hx) = hx := by
  ext α; by_cases hα : α = γ
  · simp only [anRat2TrigCoordInv_apply, anRat2TrigCoord_apply, hα, ↓reduceIte]
    field_simp [hk, hK]
  · simp only [anRat2TrigCoordInv_apply, anRat2TrigCoord_apply, hα, ↓reduceIte]
    field_simp [hk, hK]; ring

/-- Right inverse identity `anRat2TrigCoord k γ (anRat2TrigCoordInv k γ y) = y`. -/
theorem anRat2TrigCoord_anRat2TrigCoordInv {k : Fin n → ℂ} {γ : Fin n} (hk : k γ ≠ 0)
    (hK : anRatParamSum k + 1 ≠ 0) (y : Fin n → ℂ) :
    anRat2TrigCoord k γ (anRat2TrigCoordInv k γ y) = y := by
  ext α; by_cases hα : α = γ
  · simp only [anRat2TrigCoordInv_apply, anRat2TrigCoord_apply, hα, ↓reduceIte]
    field_simp [hk, hK]
  · simp only [anRat2TrigCoordInv_apply, anRat2TrigCoord_apply, hα, ↓reduceIte]
    field_simp [hk, hK]; ring

/-- The coordinate change `anRat2TrigCoord k γ` packaged as a `ℂ`-linear equivalence. -/
noncomputable def anRat2TrigLinearEquiv {k : Fin n → ℂ} {γ : Fin n} (hk : k γ ≠ 0)
    (hK : anRatParamSum k + 1 ≠ 0) : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) where
  toFun := anRat2TrigCoord k γ
  map_add' u v := by ext α; by_cases hα : α = γ <;> simp [anRat2TrigCoord_apply, hα] <;> ring
  map_smul' c u := by ext α; by_cases hα : α = γ <;> simp [anRat2TrigCoord_apply, hα] <;> ring
  invFun := anRat2TrigCoordInv k γ
  left_inv := anRat2TrigCoordInv_anRat2TrigCoord hk hK
  right_inv := anRat2TrigCoord_anRat2TrigCoordInv hk hK

/-- Forward evaluation of `anRat2TrigLinearEquiv`. -/
@[simp, grind =]
theorem anRat2TrigLinearEquiv_apply {k : Fin n → ℂ} {γ : Fin n} (hk : k γ ≠ 0)
    (hK : anRatParamSum k + 1 ≠ 0) (hx : Fin n → ℂ) :
    anRat2TrigLinearEquiv hk hK hx = anRat2TrigCoord k γ hx := by rfl

/-- Inverse evaluation of `anRat2TrigLinearEquiv`. -/
@[simp, grind =]
theorem anRat2TrigLinearEquiv_symm_apply {k : Fin n → ℂ} {γ : Fin n} (hk : k γ ≠ 0)
    (hK : anRatParamSum k + 1 ≠ 0) (y : Fin n → ℂ) :
    (anRat2TrigLinearEquiv hk hK).symm y = anRat2TrigCoordInv k γ y := by rfl

/-- Contraction of a test vector `g : Fin n → ℂ` against the `u`-th column of
`anRat2TrigLinearEquiv`. -/
theorem sum_anRat2TrigBasis {k : Fin n → ℂ} {γ : Fin n} (hk : k γ ≠ 0)
    (hK : anRatParamSum k + 1 ≠ 0) (u : Fin n) (g : Fin n → ℂ) :
    (∑ p : Fin n, (anRat2TrigLinearEquiv hk hK).toLinearMap (Pi.single u 1) p * g p) =
      if u = γ then -((anRatParamSum k + 1) / (2 * k γ)) * ∑ p : Fin n, g p
      else ((anRatParamSum k + 1) / (2 * k γ)) * g u := by
  by_cases hu : u = γ
  · subst hu; simp only [LinearEquiv.coe_coe, anRat2TrigLinearEquiv_apply, anRat2TrigCoord_apply,
      Pi.single_apply, ↓reduceIte, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by by_cases hp : p = u <;> simp [hp]
  · simp only [hu, ↓reduceIte, LinearEquiv.coe_coe, anRat2TrigLinearEquiv_apply,
      anRat2TrigCoord_apply, Pi.single_apply]
    rw [Finset.sum_eq_single u (fun p _ hp ↦ by by_cases hpγ : p = γ <;> simp [hp, hpγ, Ne.symm hu])
      (fun h ↦ absurd (Finset.mem_univ u) h)]
    simp [hu, Ne.symm hu]

end AnRat2TrigParams

/-! ### Exact Pointwise Comparison Identity -/

section AnRat2TrigIdentity

variable {n : ℕ}

private noncomputable def anRatLegendrePoly (k : Fin n → ℂ) (γ : Fin n) (hx : Fin n → ℂ) : ℂ :=
  let η := anRatMetric k
  η γ γ / 6 * hx γ ^ 3 +
    hx γ ^ 2 * ∑ i : Fin n, (if i = γ then 0 else η i γ / 2 * hx i) +
    hx γ * ∑ i : Fin n, (if i = γ then 0 else η i i / 2 * hx i ^ 2) -
    ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
      (if i < j ∧ j < l then 2 * k i * k j * k l / k γ * hx i * hx j * hx l else 0) +
    ∑ i : Fin n, (if i = γ then 0 else
      (k i * (η i i - η γ γ) / (12 * k γ) - η i i ^ 2 / (24 * k i * k γ) + η i γ / 12) *
        hx i ^ 3) +
    ∑ i : Fin n, ∑ j : Fin n, (if i ≠ j ∧ i ≠ γ ∧ j ≠ γ then
      (k j * η i i + k i * η i j) / (4 * k γ) * hx i ^ 2 * hx j else 0)

private noncomputable def anRatLegendreNonPoly (k : Fin n → ℂ) (γ : Fin n)
    (hx : Fin n → ℂ) : ℂ :=
  let K := anRatParamSum k
  (∑ i : Fin n, (if i = γ then 0 else
      8 * k γ ^ 2 * k i / (K + 1) ^ 2 *
        Complex.cothPotential ((K + 1) / (2 * k γ) * hx i))) +
    ∑ i : Fin n, ∑ j : Fin n, (if i < j ∧ i ≠ γ ∧ j ≠ γ then
      8 * k γ ^ 2 * k i * k j / (K + 1) ^ 2 *
        Complex.cothPotential ((K + 1) / (2 * k γ) * (hx i - hx j)) else 0)

private lemma anRatLegendrePotential_eq_poly_add_nonPoly (k : Fin n → ℂ) (γ : Fin n)
    (hx : Fin n → ℂ) :
    anRatLegendrePotential k γ hx =
      anRatLegendrePoly k γ hx + anRatLegendreNonPoly k γ hx := by
  rw [anRatLegendrePotential_def]; dsimp only [anRatLegendrePoly, anRatLegendreNonPoly]; ring

private noncomputable def anTrigPoly (a b c : ℂ) (m : Fin n → ℂ) (y : Fin n → ℂ) : ℂ :=
  (a / 6) * (∑ i : Fin n, m i * y i) ^ 3 +
    (b / 2) * (∑ i : Fin n, m i * y i) * (∑ j : Fin n, m j * y j ^ 2) +
    (c / 6) * ∑ i : Fin n, m i * y i ^ 3

private noncomputable def anTrigNonPoly (m : Fin n → ℂ) (y : Fin n → ℂ) : ℂ :=
  ∑ i : Fin n, ∑ j : Fin n,
    if i < j then m i * m j * Complex.cothPotential (y i - y j) else 0

private lemma anTrigPotential_eq_nonPoly_add_poly (a b c : ℂ) (m y : Fin n → ℂ) :
    anTrigPotential a b c m y = anTrigNonPoly m y + anTrigPoly a b c m y := by
  rw [anTrigPotential_def]; dsimp only [anTrigNonPoly, anTrigPoly]; ring

private lemma nonPoly_sub_nonPoly_eq {k : Fin n → ℂ} {γ : Fin n} (hk : k γ ≠ 0)
    (hK : anRatParamSum k + 1 ≠ 0) (hx : Fin n → ℂ) :
    ((anRatParamSum k + 1) ^ 2 / (8 * k γ ^ 2)) * anRatLegendreNonPoly k γ hx -
      anTrigNonPoly (anRat2TrigM k γ) (anRat2TrigCoord k γ hx) =
      ∑ i : Fin n, if γ < i then k i *
        (Complex.cothPotential (((anRatParamSum k + 1) / (2 * k γ)) * hx i) -
          Complex.cothPotential (-(((anRatParamSum k + 1) / (2 * k γ)) * hx i))) else 0 := by
  let lam := (anRatParamSum k + 1) / (2 * k γ)
  have hscale1 : ∀ i : Fin n, ((anRatParamSum k + 1) ^ 2 / (8 * k γ ^ 2)) *
      (if i = γ then 0 else 8 * k γ ^ 2 * k i / (anRatParamSum k + 1) ^ 2 *
        Complex.cothPotential (lam * hx i)) =
      if i = γ then 0 else k i * Complex.cothPotential (lam * hx i) := fun i ↦ by
    by_cases hi : i = γ
    · simp [hi]
    · simp only [hi, ↓reduceIte]; field_simp [hk, hK]
  have hscale2 : ∀ i j : Fin n, ((anRatParamSum k + 1) ^ 2 / (8 * k γ ^ 2)) *
      (if i < j ∧ i ≠ γ ∧ j ≠ γ then 8 * k γ ^ 2 * k i * k j / (anRatParamSum k + 1) ^ 2 *
        Complex.cothPotential (lam * (hx i - hx j)) else 0) =
      if i < j ∧ i ≠ γ ∧ j ≠ γ then k i * k j * Complex.cothPotential (lam * (hx i - hx j))
      else 0 := fun i j ↦ by
    by_cases hij : i < j ∧ i ≠ γ ∧ j ≠ γ
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hij h, ite_eq_left_iff.mpr fun h ↦ absurd hij h]
      field_simp [hk, hK]
    · simp [hij]
  dsimp only [anRatLegendreNonPoly, anTrigNonPoly]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  have hS1 : (∑ i : Fin n, ((anRatParamSum k + 1) ^ 2 / (8 * k γ ^ 2)) *
      if i = γ then 0 else 8 * k γ ^ 2 * k i / (anRatParamSum k + 1) ^ 2 *
        Complex.cothPotential (lam * hx i)) =
      ∑ i : Fin n, if i = γ then 0 else k i * Complex.cothPotential (lam * hx i) :=
    Finset.sum_congr rfl fun i _ ↦ hscale1 i
  have hS2 : (∑ i : Fin n, ((anRatParamSum k + 1) ^ 2 / (8 * k γ ^ 2)) *
      ∑ j : Fin n, if i < j ∧ i ≠ γ ∧ j ≠ γ then
        8 * k γ ^ 2 * k i * k j / (anRatParamSum k + 1) ^ 2 *
          Complex.cothPotential (lam * (hx i - hx j)) else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ i ≠ γ ∧ j ≠ γ then
        k i * k j * Complex.cothPotential (lam * (hx i - hx j)) else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ hscale2 i j
  rw [hS1, hS2]
  have htrig_split :
      (∑ i : Fin n, ∑ j : Fin n, if i < j then anRat2TrigM k γ i * anRat2TrigM k γ j *
          Complex.cothPotential (anRat2TrigCoord k γ hx i - anRat2TrigCoord k γ hx j) else 0) =
      (∑ i : Fin n, if i < γ then k i * Complex.cothPotential (lam * hx i) else 0) +
      (∑ i : Fin n, if γ < i then k i * Complex.cothPotential (-(lam * hx i)) else 0) +
      ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ i ≠ γ ∧ j ≠ γ then
        k i * k j * Complex.cothPotential (lam * (hx i - hx j)) else 0 := by
    have hterm : ∀ i j : Fin n, (if i < j then anRat2TrigM k γ i * anRat2TrigM k γ j *
          Complex.cothPotential (anRat2TrigCoord k γ hx i - anRat2TrigCoord k γ hx j) else 0) =
        (if j = γ then if i < γ then k i * Complex.cothPotential (lam * hx i) else 0 else 0) +
        (if i = γ then if γ < j then k j * Complex.cothPotential (-(lam * hx j)) else 0 else 0) +
        if i < j ∧ i ≠ γ ∧ j ≠ γ then k i * k j * Complex.cothPotential (lam * (hx i - hx j))
        else 0 := fun i j ↦ by
      by_cases hiγ : i = γ <;> by_cases hjγ : j = γ
      · rw [hiγ, hjγ]; simp
      · rw [hiγ]; by_cases hγj : γ < j
        · simp only [hγj, hjγ, anRat2TrigM_apply, ↓reduceIte, ne_eq, not_true_eq_false, false_and,
            and_false, one_mul, zero_add, add_zero]; rw [anRat2TrigCoord_gamma_sub k hjγ hx]
        · simp [hjγ, hγj]
      · rw [hjγ]; by_cases hiγ' : i < γ
        · simp only [hiγ', hiγ, anRat2TrigM_apply, ↓reduceIte, ne_eq, not_true_eq_false, and_false,
            mul_one, add_zero]; rw [anRat2TrigCoord_sub_gamma k hiγ hx]
        · simp [hiγ, hiγ']
      · simp only [hiγ, hjγ, anRat2TrigM_apply, ↓reduceIte, ne_eq, not_false_eq_true, and_self,
          and_true, zero_add]
        by_cases hij : i < j
        · simp only [hij, ↓reduceIte]; rw [anRat2TrigCoord_sub k hiγ hjγ hx]
        · simp [hij]
    simp_rw [hterm, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_comm (f := fun i j ↦
      if i = γ then if γ < j then k j * Complex.cothPotential (-(lam * hx j)) else 0 else 0)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hrat1 : (∑ i : Fin n, if i = γ then 0 else k i * Complex.cothPotential (lam * hx i)) =
      (∑ i : Fin n, if i < γ then k i * Complex.cothPotential (lam * hx i) else 0) +
        ∑ i : Fin n, if γ < i then k i * Complex.cothPotential (lam * hx i) else 0 := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases lt_trichotomy i γ with h | rfl | h
    · simp [h, h.ne, h.not_gt]
    · simp
    · simp [h, h.ne', h.not_gt]
  rw [htrig_split, hrat1]
  have hdiff_sum :
      (∑ i : Fin n, if γ < i then k i * Complex.cothPotential (lam * hx i) else 0) -
        (∑ i : Fin n, if γ < i then k i * Complex.cothPotential (-(lam * hx i)) else 0) =
      ∑ i : Fin n, if γ < i then k i *
        (Complex.cothPotential (lam * hx i) - Complex.cothPotential (-(lam * hx i))) else 0 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : γ < i <;> simp [hi, mul_sub]
  linear_combination hdiff_sum

private lemma linear_eq_sum_single (L : (Fin n → ℂ) →ₗ[ℂ] ℂ) (x : Fin n → ℂ) :
    L x = ∑ a : Fin n, x a * L (Pi.single a 1) := by
  have hx : x = ∑ a : Fin n, x a • Pi.single a (1 : ℂ) := by ext i; simp [Pi.single_apply]
  conv_lhs => rw [hx]
  rw [map_sum]; exact Finset.sum_congr rfl fun a _ ↦ by rw [map_smul, smul_eq_mul]

private lemma sum_mul_sum_mul_sum (f g h : Fin n → ℂ) :
    (∑ i : Fin n, f i) * (∑ j : Fin n, g j) * (∑ l : Fin n, h l) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, f i * g j * h l := by
  rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum (a := f i), Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]

private lemma thirdPartial_cubic_linear (L₁ L₂ L₃ : (Fin n → ℂ) →ₗ[ℂ] ℂ)
    (a b c : Fin n) (x : Fin n → ℂ) :
    thirdPartial a b c (fun y ↦ L₁ y * L₂ y * L₃ y) x =
      L₁ (Pi.single a 1) * L₂ (Pi.single b 1) * L₃ (Pi.single c 1) +
        L₁ (Pi.single a 1) * L₂ (Pi.single c 1) * L₃ (Pi.single b 1) +
        L₁ (Pi.single b 1) * L₂ (Pi.single a 1) * L₃ (Pi.single c 1) +
        L₁ (Pi.single b 1) * L₂ (Pi.single c 1) * L₃ (Pi.single a 1) +
        L₁ (Pi.single c 1) * L₂ (Pi.single a 1) * L₃ (Pi.single b 1) +
        L₁ (Pi.single c 1) * L₂ (Pi.single b 1) * L₃ (Pi.single a 1) := by
  have heq : (fun y : Fin n → ℂ ↦ L₁ y * L₂ y * L₃ y) =
      fun y ↦ ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
        (L₁ (Pi.single i 1) * L₂ (Pi.single j 1) * L₃ (Pi.single l 1)) * (y i * y j * y l) := by
    funext y
    rw [linear_eq_sum_single L₁ y, linear_eq_sum_single L₂ y, linear_eq_sum_single L₃ y,
      sum_mul_sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcd : ∀ i j l : Fin n, ContDiffAt ℂ 3 (fun y : Fin n → ℂ ↦
      (L₁ (Pi.single i 1) * L₂ (Pi.single j 1) * L₃ (Pi.single l 1)) * (y i * y j * y l)) x :=
    fun i j l ↦ (contDiff_const.mul (((contDiff_apply ℂ _ i).mul (contDiff_apply ℂ _ j)).mul
      (contDiff_apply ℂ _ l))).contDiffAt
  rw [heq, thirdPartial_sum Finset.univ _ (fun i _ ↦ ContDiffAt.sum fun j _ ↦
    ContDiffAt.sum fun l _ ↦ hcd i j l)]
  simp_rw [thirdPartial_sum Finset.univ _ (fun j _ ↦ ContDiffAt.sum fun l _ ↦ hcd _ j l),
    thirdPartial_sum Finset.univ _ (fun l _ ↦ hcd _ _ l),
    thirdPartial_const_mul, thirdPartial_cubic_term]
  simp only [mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib]
  have hpick : ∀ (p q r : Fin n) (f : Fin n → Fin n → Fin n → ℂ),
      (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
        if i = p ∧ j = q ∧ l = r then f i j l else 0) = f p q r := fun p q r f ↦ by
    rw [Finset.sum_eq_single p (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦
          Finset.sum_eq_zero fun l _ ↦ by simp [hi]) (fun hp ↦ absurd (Finset.mem_univ p) hp),
      Finset.sum_eq_single q (fun j _ hj ↦ Finset.sum_eq_zero fun l _ ↦ by simp [hj])
        (fun hq ↦ absurd (Finset.mem_univ q) hq),
      Finset.sum_eq_single r (fun l _ hl ↦ by simp [hl])
        (fun hr ↦ absurd (Finset.mem_univ r) hr)]
    simp
  rw [hpick a b c, hpick a c b, hpick b a c, hpick b c a, hpick c a b, hpick c b a]

private lemma cubic_linear_euler (L₁ L₂ L₃ : (Fin n → ℂ) →ₗ[ℂ] ℂ) (x : Fin n → ℂ) :
    (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
      x a * x b * x c * thirdPartial a b c (fun y ↦ L₁ y * L₂ y * L₃ y) 0) =
      6 * (L₁ x * L₂ x * L₃ x) := by
  simp_rw [thirdPartial_cubic_linear, mul_add, Finset.sum_add_distrib]
  have hbase : ∀ (M₁ M₂ M₃ : (Fin n → ℂ) →ₗ[ℂ] ℂ),
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        x a * x b * x c * (M₁ (Pi.single a 1) * M₂ (Pi.single b 1) * M₃ (Pi.single c 1))) =
      M₁ x * M₂ x * M₃ x := fun M₁ M₂ M₃ ↦ by
    rw [linear_eq_sum_single M₁ x, linear_eq_sum_single M₂ x, linear_eq_sum_single M₃ x,
      sum_mul_sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  have hswap : ∀ {f : Fin n → Fin n → Fin n → ℂ} (M₁ M₂ M₃ : (Fin n → ℂ) →ₗ[ℂ] ℂ),
      (∀ a b c, f a b c = M₁ (Pi.single a 1) * M₂ (Pi.single b 1) * M₃ (Pi.single c 1)) →
      M₁ x * M₂ x * M₃ x = L₁ x * L₂ x * L₃ x →
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, x a * x b * x c * f a b c) =
        L₁ x * L₂ x * L₃ x := fun M₁ M₂ M₃ hf hM ↦ by
    rw [← hM, ← hbase M₁ M₂ M₃]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ by rw [hf]
  rw [hbase,
    hswap L₁ L₃ L₂ (fun _ _ _ ↦ by ring) (by ring),
    hswap L₂ L₁ L₃ (fun _ _ _ ↦ by ring) (by ring),
    hswap L₃ L₁ L₂ (fun _ _ _ ↦ by ring) (by ring),
    hswap L₂ L₃ L₁ (fun _ _ _ ↦ by ring) (by ring),
    hswap L₃ L₂ L₁ (fun _ _ _ ↦ by ring) (by ring)]
  ring

private noncomputable def anRatProjLin (i : Fin n) : (Fin n → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj i

private noncomputable def anTrigParamLin (m : Fin n → ℂ) : (Fin n → ℂ) →ₗ[ℂ] ℂ where
  toFun z := ∑ i : Fin n, m i * z i
  map_add' u v := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' s u := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp]
private lemma anTrigParamLin_apply (m z : Fin n → ℂ) :
    anTrigParamLin m z = ∑ i : Fin n, m i * z i := rfl

private lemma anRatLegendrePoly_eq_parts (k : Fin n → ℂ) (γ : Fin n) :
    let η := anRatMetric k
    let p := anRatProjLin (n := n)
    anRatLegendrePoly k γ = fun y ↦
      (η γ γ / 6) * (p γ y * p γ y * p γ y) +
      (∑ i : Fin n, if i = γ then 0 else (η i γ / 2) * (p γ y * p γ y * p i y)) +
      (∑ i : Fin n, if i = γ then 0 else (η i i / 2) * (p i y * p i y * p γ y)) -
      (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
        if i < j ∧ j < l then (2 * k i * k j * k l / k γ) * (p i y * p j y * p l y) else 0) +
      (∑ i : Fin n, if i = γ then 0 else
        (k i * (η i i - η γ γ) / (12 * k γ) - η i i ^ 2 / (24 * k i * k γ) + η i γ / 12) *
          (p i y * p i y * p i y)) +
      (∑ i : Fin n, ∑ j : Fin n, if i ≠ j ∧ i ≠ γ ∧ j ≠ γ then
        (k j * η i i + k i * η i j) / (4 * k γ) * (p i y * p i y * p j y) else 0) := by
  intro η p; funext y
  dsimp only [anRatLegendrePoly, p, anRatProjLin, LinearMap.proj_apply]
  simp_rw [Finset.mul_sum]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· - ·)
    (congrArg₂ (· + ·) (congrArg₂ (· + ·) (by ring)
      (Finset.sum_congr rfl fun i _ ↦ by
        by_cases hi : i = γ <;> simp only [hi, ↓reduceIte, mul_zero]; ring))
      (Finset.sum_congr rfl fun i _ ↦ by
        by_cases hi : i = γ <;> simp only [hi, ↓reduceIte, mul_zero]; ring))
    (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun l _ ↦ by
        by_cases h : i < j ∧ j < l
        · rw [ite_eq_left_iff.mpr (by tauto), ite_eq_left_iff.mpr (by tauto)]; ring
        · rw [ite_eq_right_iff.mpr (by tauto), ite_eq_right_iff.mpr (by tauto)]))
    (Finset.sum_congr rfl fun i _ ↦ by
      by_cases hi : i = γ <;> simp only [hi, ↓reduceIte]; ring))
    (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      by_cases h : i ≠ j ∧ i ≠ γ ∧ j ≠ γ
      · rw [ite_eq_left_iff.mpr (by tauto), ite_eq_left_iff.mpr (by tauto)]; ring
      · rw [ite_eq_right_iff.mpr (by tauto), ite_eq_right_iff.mpr (by tauto)])

private lemma anTrigPoly_eq_parts (a b c : ℂ) (m : Fin n → ℂ) :
    let Lm := anTrigParamLin m
    let P := anRatProjLin (n := n)
    anTrigPoly a b c m = fun z ↦
      (a / 6) * (Lm z * Lm z * Lm z) +
      (∑ j : Fin n, ((b / 2) * m j) * (Lm z * P j z * P j z)) +
      (∑ i : Fin n, ((c / 6) * m i) * (P i z * P i z * P i z)) := by
  intro Lm P; funext z
  simp only [anTrigPoly, Lm, P, anTrigParamLin_apply, anRatProjLin, LinearMap.proj_apply]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (by ring) ?_) ?_
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma contDiff_cubic_lin (c0 : ℂ) (L₁ L₂ L₃ : (Fin n → ℂ) →ₗ[ℂ] ℂ) {m : ℕ∞ω} :
    ContDiff ℂ m (fun y : Fin n → ℂ ↦ c0 * (L₁ y * L₂ y * L₃ y)) :=
  contDiff_const.mul ((((L₁.toContinuousLinearMap.contDiff).mul
    (L₂.toContinuousLinearMap.contDiff)).mul (L₃.toContinuousLinearMap.contDiff)))

private lemma euler_const_cubic (c0 : ℂ) (L₁ L₂ L₃ : (Fin n → ℂ) →ₗ[ℂ] ℂ) (x : Fin n → ℂ) :
    (∑ a : Fin n, ∑ b : Fin n, ∑ d : Fin n,
      x a * x b * x d * thirdPartial a b d (fun y ↦ c0 * (L₁ y * L₂ y * L₃ y)) 0) =
    6 * (c0 * (L₁ x * L₂ x * L₃ x)) := by
  have hr : (∑ a : Fin n, ∑ b : Fin n, ∑ d : Fin n,
      x a * x b * x d * thirdPartial a b d (fun y ↦ c0 * (L₁ y * L₂ y * L₃ y)) 0) =
      c0 * ∑ a : Fin n, ∑ b : Fin n, ∑ d : Fin n,
        x a * x b * x d * thirdPartial a b d (fun y ↦ L₁ y * L₂ y * L₃ y) 0 := by
    simp_rw [thirdPartial_const_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hr, cubic_linear_euler]; ring

private lemma euler_sum_cubic {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (L₁ L₂ L₃ : ι → (Fin n → ℂ) →ₗ[ℂ] ℂ) (x : Fin n → ℂ) :
    (∑ a : Fin n, ∑ b : Fin n, ∑ d : Fin n,
      x a * x b * x d * thirdPartial a b d
        (fun y ↦ ∑ i ∈ s, c i * (L₁ i y * L₂ i y * L₃ i y)) 0) =
    6 * ∑ i ∈ s, c i * (L₁ i x * L₂ i x * L₃ i x) := by
  rw [Finset.mul_sum]
  simp_rw [thirdPartial_sum s _ (fun i _ ↦ (contDiff_cubic_lin _ _ _ _).contDiffAt),
    Finset.mul_sum, Finset.sum_comm (s := Finset.univ) (t := s)]
  exact Finset.sum_congr rfl fun i _ ↦ euler_const_cubic (c i) (L₁ i) (L₂ i) (L₃ i) x

private lemma thirdPartial_sum_cubic {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (L₁ L₂ L₃ : ι → (Fin n → ℂ) →ₗ[ℂ] ℂ) (a b d : Fin n) (y : Fin n → ℂ) :
    thirdPartial a b d (fun z ↦ ∑ i ∈ s, c i * (L₁ i z * L₂ i z * L₃ i z)) y =
      ∑ i ∈ s, c i * thirdPartial a b d (fun z ↦ L₁ i z * L₂ i z * L₃ i z) y := by
  rw [thirdPartial_sum s _ (fun i _ ↦ (contDiff_cubic_lin _ _ _ _).contDiffAt)]
  exact Finset.sum_congr rfl fun i _ ↦ thirdPartial_const_mul _ _ _ _ _ _

private noncomputable def anRatPolyC2 (k : Fin n → ℂ) (γ i : Fin n) : ℂ :=
  if i = γ then 0 else anRatMetric k i γ / 2

private noncomputable def anRatPolyC3 (k : Fin n → ℂ) (γ i : Fin n) : ℂ :=
  if i = γ then 0 else anRatMetric k i i / 2

private noncomputable def anRatPolyC4 (k : Fin n → ℂ) (γ : Fin n)
    (t : Fin n × Fin n × Fin n) : ℂ :=
  if t.1 < t.2.1 ∧ t.2.1 < t.2.2 then 2 * k t.1 * k t.2.1 * k t.2.2 / k γ else 0

private noncomputable def anRatPolyC5 (k : Fin n → ℂ) (γ i : Fin n) : ℂ :=
  let η := anRatMetric k
  if i = γ then 0 else
    k i * (η i i - η γ γ) / (12 * k γ) - η i i ^ 2 / (24 * k i * k γ) + η i γ / 12

private noncomputable def anRatPolyC6 (k : Fin n → ℂ) (γ : Fin n) (t : Fin n × Fin n) : ℂ :=
  let η := anRatMetric k
  if t.1 ≠ t.2 ∧ t.1 ≠ γ ∧ t.2 ≠ γ then
    (k t.2 * η t.1 t.1 + k t.1 * η t.1 t.2) / (4 * k γ) else 0

private lemma thirdPartial_anRatLegendrePoly_decomp (k : Fin n → ℂ) (γ a b c : Fin n)
    (y : Fin n → ℂ) :
    let η := anRatMetric k
    let p := anRatProjLin (n := n)
    thirdPartial a b c (anRatLegendrePoly k γ) y =
      thirdPartial a b c (fun z ↦ (η γ γ / 6) * (p γ z * p γ z * p γ z)) y +
      thirdPartial a b c (fun z ↦ ∑ i : Fin n, anRatPolyC2 k γ i * (p γ z * p γ z * p i z)) y +
      thirdPartial a b c (fun z ↦ ∑ i : Fin n, anRatPolyC3 k γ i * (p i z * p i z * p γ z)) y -
      thirdPartial a b c (fun z ↦
        ∑ t : Fin n × Fin n × Fin n, anRatPolyC4 k γ t * (p t.1 z * p t.2.1 z * p t.2.2 z)) y +
      thirdPartial a b c (fun z ↦ ∑ i : Fin n, anRatPolyC5 k γ i * (p i z * p i z * p i z)) y +
      thirdPartial a b c (fun z ↦
        ∑ t : Fin n × Fin n, anRatPolyC6 k γ t * (p t.1 z * p t.1 z * p t.2 z)) y := by
  intro η p
  have heq : anRatLegendrePoly k γ = fun z ↦
      (η γ γ / 6) * (p γ z * p γ z * p γ z) +
      (∑ i : Fin n, anRatPolyC2 k γ i * (p γ z * p γ z * p i z)) +
      (∑ i : Fin n, anRatPolyC3 k γ i * (p i z * p i z * p γ z)) -
      (∑ t : Fin n × Fin n × Fin n, anRatPolyC4 k γ t * (p t.1 z * p t.2.1 z * p t.2.2 z)) +
      (∑ i : Fin n, anRatPolyC5 k γ i * (p i z * p i z * p i z)) +
      (∑ t : Fin n × Fin n, anRatPolyC6 k γ t * (p t.1 z * p t.1 z * p t.2 z)) := by
    have hparts := anRatLegendrePoly_eq_parts k γ; dsimp only at hparts; rw [hparts]
    funext z
    dsimp only [η, p, anRatPolyC2, anRatPolyC3, anRatPolyC4, anRatPolyC5, anRatPolyC6]
    simp only [Fintype.sum_prod_type, ite_mul, zero_mul]
  have hcd : ∀ {ι : Type} [Fintype ι] (c : ι → ℂ) (L₁ L₂ L₃ : ι → (Fin n → ℂ) →ₗ[ℂ] ℂ),
      ContDiff ℂ 3 (fun z ↦ ∑ i : ι, c i * (L₁ i z * L₂ i z * L₃ i z)) :=
    fun _ _ _ _ ↦ ContDiff.sum fun _ _ ↦ contDiff_cubic_lin _ _ _ _
  have hcd1 : ContDiff ℂ 3 (fun z ↦ (η γ γ / 6) * (p γ z * p γ z * p γ z)) :=
    contDiff_cubic_lin _ _ _ _
  have hcd2 := hcd (anRatPolyC2 k γ) (fun _ ↦ p γ) (fun _ ↦ p γ) p
  have hcd3 := hcd (anRatPolyC3 k γ) p p (fun _ ↦ p γ)
  have hcd4 := hcd (anRatPolyC4 k γ) (fun t ↦ p t.1) (fun t ↦ p t.2.1) (fun t ↦ p t.2.2)
  have hcd5 := hcd (anRatPolyC5 k γ) p p p
  have hcd6 := hcd (anRatPolyC6 k γ) (fun t ↦ p t.1) (fun t ↦ p t.1) (fun t ↦ p t.2)
  rw [heq,
    thirdPartial_add ((((hcd1.add hcd2).add hcd3).sub hcd4).add hcd5).contDiffAt hcd6.contDiffAt,
    thirdPartial_add (((hcd1.add hcd2).add hcd3).sub hcd4).contDiffAt hcd5.contDiffAt,
    thirdPartial_sub ((hcd1.add hcd2).add hcd3).contDiffAt hcd4.contDiffAt,
    thirdPartial_add (hcd1.add hcd2).contDiffAt hcd3.contDiffAt,
    thirdPartial_add hcd1.contDiffAt hcd2.contDiffAt]

private lemma anRatLegendrePoly_euler (k : Fin n → ℂ) (γ : Fin n) (x : Fin n → ℂ) :
    (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
      x a * x b * x c * thirdPartial a b c (anRatLegendrePoly k γ) 0) =
      6 * anRatLegendrePoly k γ x := by
  have hdec := fun a b c ↦ thirdPartial_anRatLegendrePoly_decomp k γ a b c 0
  dsimp only at hdec
  simp_rw [hdec]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have he1 := euler_const_cubic (anRatMetric k γ γ / 6) (anRatProjLin γ) (anRatProjLin γ)
    (anRatProjLin γ) x
  have he2 := euler_sum_cubic Finset.univ (anRatPolyC2 k γ) (fun _ ↦ anRatProjLin γ)
    (fun _ ↦ anRatProjLin γ) anRatProjLin x
  have he3 := euler_sum_cubic Finset.univ (anRatPolyC3 k γ) anRatProjLin anRatProjLin
    (fun _ ↦ anRatProjLin γ) x
  have he4 := euler_sum_cubic Finset.univ (anRatPolyC4 k γ) (fun t ↦ anRatProjLin t.1)
    (fun t ↦ anRatProjLin t.2.1) (fun t ↦ anRatProjLin t.2.2) x
  have he5 := euler_sum_cubic Finset.univ (anRatPolyC5 k γ) anRatProjLin anRatProjLin
    anRatProjLin x
  have he6 := euler_sum_cubic Finset.univ (anRatPolyC6 k γ) (fun t ↦ anRatProjLin t.1)
    (fun t ↦ anRatProjLin t.1) (fun t ↦ anRatProjLin t.2) x
  rw [he1, he2, he3, he4, he5, he6]
  have hparts := anRatLegendrePoly_eq_parts k γ; dsimp only at hparts; rw [hparts]
  have hflat : ∀ (f : Fin n × Fin n → ℂ), (∑ t : Fin n × Fin n, f t) = ∑ i, ∑ j, f (i, j) :=
    Fintype.sum_prod_type
  have hflat3 : ∀ (f : Fin n × Fin n × Fin n → ℂ),
      (∑ t : Fin n × Fin n × Fin n, f t) = ∑ i, ∑ j, ∑ l, f (i, j, l) := fun f ↦ by
    simp only [Fintype.sum_prod_type]
  rw [hflat, hflat3]
  dsimp only [anRatPolyC2, anRatPolyC3, anRatPolyC4, anRatPolyC5, anRatPolyC6, anRatProjLin]
  simp_rw [ite_mul, zero_mul]; ring

private lemma anTrigPoly_euler (a b c : ℂ) (m : Fin n → ℂ) (y : Fin n → ℂ) :
    (∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n,
      y p * y q * y r * thirdPartial p q r (anTrigPoly a b c m) 0) =
      6 * anTrigPoly a b c m y := by
  have hparts := anTrigPoly_eq_parts a b c m; dsimp only at hparts; rw [hparts]
  simp_rw [thirdPartial_add ((contDiff_cubic_lin _ _ _ _).add
      (ContDiff.sum fun _ _ ↦ contDiff_cubic_lin _ _ _ _)).contDiffAt
      (ContDiff.sum fun _ _ ↦ contDiff_cubic_lin _ _ _ _).contDiffAt,
    thirdPartial_add (contDiff_cubic_lin _ _ _ _).contDiffAt
      (ContDiff.sum fun _ _ ↦ contDiff_cubic_lin _ _ _ _).contDiffAt,
    mul_add, Finset.sum_add_distrib, euler_const_cubic, euler_sum_cubic]

private lemma thirdPartial_proj_eq (i j l a b c : Fin n) (x : Fin n → ℂ) :
    thirdPartial a b c (fun y ↦ anRatProjLin i y * anRatProjLin j y * anRatProjLin l y) x =
      (if a = i ∧ b = j ∧ c = l then 1 else 0) + (if a = i ∧ c = j ∧ b = l then 1 else 0) +
      (if b = i ∧ a = j ∧ c = l then 1 else 0) + (if b = i ∧ c = j ∧ a = l then 1 else 0) +
      (if c = i ∧ a = j ∧ b = l then 1 else 0) + (if c = i ∧ b = j ∧ a = l then 1 else 0) := by
  have h1 : ∀ u v w : Fin n,
      (if u = i then (1 : ℂ) else 0) * (if v = j then 1 else 0) * (if w = l then 1 else 0) =
        if u = i ∧ v = j ∧ w = l then 1 else 0 := fun u v w ↦ by
    by_cases hu : u = i <;> by_cases hv : v = j <;> by_cases hw : w = l <;> simp [hu, hv, hw]
  rw [thirdPartial_cubic_linear]
  simp only [anRatProjLin, LinearMap.proj_apply, Pi.single_apply,
    eq_comm (a := i), eq_comm (a := j), eq_comm (a := l), h1]

private lemma thirdPartial_anTrigPoly (a b c : ℂ) (m : Fin n → ℂ) (y : Fin n → ℂ)
    (k r s : Fin n) :
    thirdPartial k r s (anTrigPoly a b c m) y =
      anTrigW a m k r s +
        (if k = r then b * m k * m s else 0) + (if k = s then b * m k * m r else 0) +
        (if r = s then b * m k * m r else 0) + (if k = r ∧ r = s then c * m k else 0) := by
  let Lm := anTrigParamLin m
  have hLm : ∀ t : Fin n, Lm (Pi.single t 1) = m t := fun t ↦ by simp [Lm, Pi.single_apply]
  have h1 : thirdPartial k r s (fun z ↦ (a / 6) * (Lm z * Lm z * Lm z)) y =
      anTrigW a m k r s := by
    rw [thirdPartial_const_mul, thirdPartial_cubic_linear, hLm, hLm, hLm, anTrigW_def]; ring
  have h2 : thirdPartial k r s (fun z ↦ ∑ j : Fin n,
      ((b / 2) * m j) * (Lm z * anRatProjLin j z * anRatProjLin j z)) y =
      (if k = r then b * m k * m s else 0) + (if k = s then b * m k * m r else 0) +
        (if r = s then b * m k * m r else 0) := by
    rw [thirdPartial_sum_cubic]
    simp_rw [thirdPartial_cubic_linear, hLm, anRatProjLin, LinearMap.proj_apply, Pi.single_apply]
    have hsplit : ∀ j : Fin n, ((b / 2) * m j) *
        (m k * (if j = r then 1 else 0) * (if j = s then 1 else 0) +
          m k * (if j = s then 1 else 0) * (if j = r then 1 else 0) +
          m r * (if j = k then 1 else 0) * (if j = s then 1 else 0) +
          m r * (if j = s then 1 else 0) * (if j = k then 1 else 0) +
          m s * (if j = k then 1 else 0) * (if j = r then 1 else 0) +
          m s * (if j = r then 1 else 0) * (if j = k then 1 else 0)) =
        (if j = r then if r = s then b * m k * m r else 0 else 0) +
        (if j = k then if k = s then b * m k * m r else 0 else 0) +
        (if j = k then if k = r then b * m k * m s else 0 else 0) := fun j ↦ by
      by_cases hjk : j = k <;> by_cases hjr : j = r <;> by_cases hjs : j = s
      · subst hjk; subst hjr; subst hjs; simp; ring
      · subst hjk; subst hjr; simp [hjs]; ring
      · subst hjk; subst hjs; simp [hjr]; ring
      · subst hjk; simp [hjr, hjs]
      · subst hjr; subst hjs; simp [hjk]; ring
      · subst hjr; simp [hjk, hjs]
      · subst hjs; simp [hjk, hjr]
      · simp [hjk, hjr, hjs]
    rw [Finset.sum_congr rfl fun j _ ↦ hsplit j, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  have h3 : thirdPartial k r s (fun z ↦ ∑ i : Fin n,
      ((c / 6) * m i) * (anRatProjLin i z * anRatProjLin i z * anRatProjLin i z)) y =
      if k = r ∧ r = s then c * m k else 0 := by
    rw [thirdPartial_sum_cubic]
    simp_rw [thirdPartial_proj_eq, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib]
    have hs : ∀ u v w : Fin n, (∑ i : Fin n, if u = i ∧ v = i ∧ w = i then c / 6 * m i else 0) =
        if u = v ∧ v = w then c / 6 * m u else 0 := fun u v w ↦ by
      rw [Finset.sum_eq_single u (fun i _ hi ↦ by simp [Ne.symm hi])
        (fun h ↦ absurd (Finset.mem_univ u) h)]
      by_cases huv : u = v
      · subst huv; by_cases huw : u = w <;> simp [huw, eq_comm]
      · simp [huv, eq_comm]
    rw [hs k r s, hs k s r, hs r k s, hs r s k, hs s k r, hs s r k]
    by_cases hkr : k = r <;> by_cases hrs : r = s
    · subst hkr; subst hrs; simp; ring
    · subst hkr; simp [hrs, Ne.symm hrs]
    · subst hrs; simp [hkr, Ne.symm hkr]
    · by_cases hks : k = s
      · subst hks; simp [hkr, hrs]
      · simp [hkr, hrs, hks, Ne.symm hkr, Ne.symm hrs, Ne.symm hks]
  have hparts := anTrigPoly_eq_parts a b c m; dsimp only at hparts; rw [hparts,
    thirdPartial_add ((contDiff_cubic_lin _ _ _ _).add
      (ContDiff.sum fun _ _ ↦ contDiff_cubic_lin _ _ _ _)).contDiffAt
      (ContDiff.sum fun _ _ ↦ contDiff_cubic_lin _ _ _ _).contDiffAt,
    thirdPartial_add (contDiff_cubic_lin _ _ _ _).contDiffAt
      (ContDiff.sum fun _ _ ↦ contDiff_cubic_lin _ _ _ _).contDiffAt, h1, h2, h3]
  ring

private lemma thirdPartial_anRatLegendrePoly {k : Fin n → ℂ} {γ : Fin n} (hkγ : k γ ≠ 0)
    (a b c : Fin n) :
    let η := anRatMetric k
    thirdPartial a b c (anRatLegendrePoly k γ) 0 =
      (if a = γ ∧ b = γ ∧ c = γ then η γ γ else 0) +
      (if a = γ ∧ b = γ ∧ c ≠ γ then η c γ else 0) +
      (if a = γ ∧ c = γ ∧ b ≠ γ then η b γ else 0) +
      (if b = γ ∧ c = γ ∧ a ≠ γ then η a γ else 0) +
      (if a = γ ∧ b ≠ γ ∧ c ≠ γ then η b c else 0) +
      (if b = γ ∧ a ≠ γ ∧ c ≠ γ then η a c else 0) +
      (if c = γ ∧ a ≠ γ ∧ b ≠ γ then η a b else 0) +
      (if a ≠ γ ∧ b ≠ γ ∧ c ≠ γ then
        (if a = b ∧ b = c then
          6 * (k a * (η a a - η γ γ) / (12 * k γ) - η a a ^ 2 / (24 * k a * k γ) + η a γ / 12)
        else if a = b then
          2 * ((k c * η a a + k a * η a c) / (4 * k γ))
        else if a = c then
          2 * ((k b * η a a + k a * η a b) / (4 * k γ))
        else if b = c then
          2 * ((k a * η b b + k b * η b a) / (4 * k γ))
        else
          -(2 * k a * k b * k c / k γ))
      else 0) := by
  intro η
  have h1 : thirdPartial a b c
      (fun y ↦ (η γ γ / 6) * (anRatProjLin γ y * anRatProjLin γ y * anRatProjLin γ y)) 0 =
      if a = γ ∧ b = γ ∧ c = γ then η γ γ else 0 := by
    rw [thirdPartial_const_mul, thirdPartial_proj_eq]
    by_cases ha : a = γ <;> by_cases hb : b = γ <;> by_cases hc : c = γ <;>
      simp [ha, hb, hc]; ring
  have h2 : thirdPartial a b c
      (fun y ↦ ∑ i : Fin n,
        anRatPolyC2 k γ i * (anRatProjLin γ y * anRatProjLin γ y * anRatProjLin i y)) 0 =
      (if a = γ ∧ b = γ ∧ c ≠ γ then η c γ else 0) +
      (if a = γ ∧ c = γ ∧ b ≠ γ then η b γ else 0) +
      (if b = γ ∧ c = γ ∧ a ≠ γ then η a γ else 0) := by
    rw [thirdPartial_sum_cubic]
    simp_rw [thirdPartial_proj_eq, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib]
    have hs : ∀ u v w : Fin n,
        (∑ i : Fin n, if u = γ ∧ v = γ ∧ w = i then anRatPolyC2 k γ i else 0) =
        if u = γ ∧ v = γ ∧ w ≠ γ then η w γ / 2 else 0 := fun u v w ↦ by
      rw [Finset.sum_eq_single w (fun i _ hi ↦ by simp [Ne.symm hi])
        (fun h ↦ absurd (Finset.mem_univ w) h)]
      by_cases hu : u = γ <;> by_cases hv : v = γ <;> by_cases hw : w = γ <;>
        simp [hu, hv, hw, anRatPolyC2, η]
    rw [hs a b c, hs a c b, hs b a c, hs b c a, hs c a b, hs c b a]
    by_cases ha : a = γ <;> by_cases hb : b = γ <;> by_cases hc : c = γ <;> simp [ha, hb, hc]
  have h3 : thirdPartial a b c
      (fun y ↦ ∑ i : Fin n,
        anRatPolyC3 k γ i * (anRatProjLin i y * anRatProjLin i y * anRatProjLin γ y)) 0 =
      (if a = γ ∧ b ≠ γ ∧ c ≠ γ ∧ b = c then η b b else 0) +
      (if b = γ ∧ a ≠ γ ∧ c ≠ γ ∧ a = c then η a a else 0) +
      (if c = γ ∧ a ≠ γ ∧ b ≠ γ ∧ a = b then η a a else 0) := by
    rw [thirdPartial_sum_cubic]
    simp_rw [thirdPartial_proj_eq, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib]
    have hs : ∀ u v w : Fin n,
        (∑ i : Fin n, if u = i ∧ v = i ∧ w = γ then anRatPolyC3 k γ i else 0) =
        if w = γ ∧ u ≠ γ ∧ v ≠ γ ∧ u = v then η u u / 2 else 0 := fun u v w ↦ by
      rw [Finset.sum_eq_single u (fun i _ hi ↦ by simp [Ne.symm hi])
        (fun h ↦ absurd (Finset.mem_univ u) h)]
      by_cases huv : u = v
      · subst huv; by_cases hu : u = γ <;> by_cases hw : w = γ <;>
          simp [hu, hw, anRatPolyC3, η]
      · by_cases hw : w = γ <;> simp [huv, hw, Ne.symm huv]
    rw [hs a b c, hs a c b, hs b a c, hs b c a, hs c a b, hs c b a]
    by_cases hab : a = b <;> by_cases hac : a = c <;> by_cases hbc : b = c
    · subst hab; subst hbc; by_cases ha : a = γ <;> simp [ha]
    · exact absurd (hab.symm.trans hac) hbc
    · exact absurd (hab.trans hbc) hac
    · subst hab; by_cases ha : a = γ <;> by_cases hc : c = γ <;> simp [ha, hc, hac, Ne.symm hac]
    · exact absurd (hac.trans hbc.symm) hab
    · subst hac; by_cases ha : a = γ <;> by_cases hb : b = γ <;> simp [ha, hb, hab, Ne.symm hab]
    · subst hbc; by_cases ha : a = γ <;> by_cases hb : b = γ <;> simp [ha, hb, hab, Ne.symm hab]
    · simp [hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc]
  have h4 : thirdPartial a b c (fun y ↦ ∑ t : Fin n × Fin n × Fin n,
      anRatPolyC4 k γ t * (anRatProjLin t.1 y * anRatProjLin t.2.1 y * anRatProjLin t.2.2 y)) 0 =
      if a ≠ b ∧ a ≠ c ∧ b ≠ c then 2 * k a * k b * k c / k γ else 0 := by
    rw [thirdPartial_sum_cubic]
    simp_rw [thirdPartial_proj_eq, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib]
    have hs : ∀ u v w : Fin n,
        (∑ t : Fin n × Fin n × Fin n,
          if u = t.1 ∧ v = t.2.1 ∧ w = t.2.2 then anRatPolyC4 k γ t else 0) =
        if u < v ∧ v < w then 2 * k u * k v * k w / k γ else 0 := fun u v w ↦ by
      rw [Finset.sum_eq_single (u, v, w) (fun t _ h ↦
            ite_eq_right_iff.mpr fun ⟨h1, h2, h3⟩ ↦
              (h (Prod.ext h1.symm (Prod.ext h2.symm h3.symm))).elim)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [anRatPolyC4]
    rw [hs a b c, hs a c b, hs b a c, hs b c a, hs c a b, hs c b a]
    rcases lt_trichotomy a b with hab | rfl | hba
    · rcases lt_trichotomy b c with hbc | rfl | hcb
      · have hac := hab.trans hbc
        simp [hab, hbc, hab.ne, hbc.ne, hac.ne, hab.not_gt, hbc.not_gt, hac.not_gt]
      · simp [hab.ne, hab.not_gt]
      · rcases lt_trichotomy a c with hac | rfl | hca
        · simp [hab.ne, hac.ne, hcb.ne', hac, hcb, hab.not_gt, hcb.not_gt, hac.not_gt]; ring
        · simp [hab.ne, hab.not_gt]
        · simp [hab.ne, hca.ne', hcb.ne', hca, hab, hcb.not_gt, hca.not_gt, hab.not_gt]; ring
    · rcases lt_trichotomy a c with hac | rfl | hca
      · simp [hac.ne, hac.not_gt]
      · simp
      · simp [hca.not_gt]
    · rcases lt_trichotomy a c with hac | rfl | hca
      · have hbc := hba.trans hac
        simp [hba.ne', hac.ne, hbc.ne, hba, hac, hba.not_gt, hac.not_gt, hbc.not_gt]; ring
      · simp [hba.ne, hba.not_gt]
      · rcases lt_trichotomy b c with hbc | rfl | hcb
        · simp [hba.ne', hca.ne', hbc.ne, hbc, hca, hba.not_gt, hca.not_gt, hbc.not_gt]; ring
        · simp [hba.not_gt]
        · simp [hba.ne', hca.ne', hcb.ne', hcb, hba, hcb.not_gt, hba.not_gt, hca.not_gt]; ring
  have h5 : thirdPartial a b c
      (fun y ↦ ∑ i : Fin n,
        anRatPolyC5 k γ i * (anRatProjLin i y * anRatProjLin i y * anRatProjLin i y)) 0 =
      if a = b ∧ b = c ∧ a ≠ γ then
        6 * (k a * (η a a - η γ γ) / (12 * k γ) - η a a ^ 2 / (24 * k a * k γ) + η a γ / 12)
      else 0 := by
    rw [thirdPartial_sum_cubic]
    simp_rw [thirdPartial_proj_eq, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib]
    have hs : ∀ u v w : Fin n,
        (∑ i : Fin n, if u = i ∧ v = i ∧ w = i then anRatPolyC5 k γ i else 0) =
        if u = v ∧ v = w ∧ u ≠ γ then anRatPolyC5 k γ u else 0 := fun u v w ↦ by
      rw [Finset.sum_eq_single u (fun i _ hi ↦ by simp [Ne.symm hi])
        (fun h ↦ absurd (Finset.mem_univ u) h)]
      by_cases huv : u = v
      · subst huv; by_cases huw : u = w
        · subst huw; by_cases hu : u = γ <;> simp [hu, anRatPolyC5]
        · simp [huw, Ne.symm huw]
      · simp [huv, Ne.symm huv]
    rw [hs a b c, hs a c b, hs b a c, hs b c a, hs c a b, hs c b a]
    by_cases hab : a = b <;> by_cases hbc : b = c
    · subst hab; subst hbc; by_cases ha : a = γ <;> simp [ha, anRatPolyC5, η]; ring
    · subst hab; simp [hbc, Ne.symm hbc]
    · subst hbc; simp [hab, Ne.symm hab]
    · by_cases hac : a = c <;> [subst hac; skip] <;> simp [hab, hbc, Ne.symm hab, Ne.symm hbc]
  have h6 : thirdPartial a b c (fun y ↦ ∑ t : Fin n × Fin n,
      anRatPolyC6 k γ t * (anRatProjLin t.1 y * anRatProjLin t.1 y * anRatProjLin t.2 y)) 0 =
      (if a = b ∧ a ≠ c ∧ a ≠ γ ∧ c ≠ γ then 2 * ((k c * η a a + k a * η a c) / (4 * k γ))
      else 0) +
      (if a = c ∧ a ≠ b ∧ a ≠ γ ∧ b ≠ γ then 2 * ((k b * η a a + k a * η a b) / (4 * k γ))
      else 0) +
      (if b = c ∧ b ≠ a ∧ b ≠ γ ∧ a ≠ γ then 2 * ((k a * η b b + k b * η b a) / (4 * k γ))
      else 0) := by
    rw [thirdPartial_sum_cubic]
    simp_rw [thirdPartial_proj_eq, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib]
    have hs : ∀ u v w : Fin n,
        (∑ t : Fin n × Fin n, if u = t.1 ∧ v = t.1 ∧ w = t.2 then anRatPolyC6 k γ t else 0) =
        if u = v ∧ u ≠ w ∧ u ≠ γ ∧ w ≠ γ then (k w * η u u + k u * η u w) / (4 * k γ) else 0 :=
      fun u v w ↦ by
        rw [Finset.sum_eq_single (u, w) (fun t _ h ↦
              ite_eq_right_iff.mpr fun ⟨h1, _, h3⟩ ↦
                (h (Prod.ext h1.symm h3.symm)).elim)
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        by_cases huv : u = v
        · subst huv; by_cases huw : u = w <;> by_cases hu : u = γ <;> by_cases hw : w = γ <;>
            simp [huw, hu, hw, anRatPolyC6, η]
        · simp [huv, Ne.symm huv]
    rw [hs a b c, hs a c b, hs b a c, hs b c a, hs c a b, hs c b a]
    by_cases hab : a = b <;> by_cases hac : a = c <;> by_cases hbc : b = c
    · subst hab; subst hbc; simp
    · exact absurd (hab.symm.trans hac) hbc
    · exact absurd (hab.trans hbc) hac
    · subst hab; by_cases ha : a = γ <;> by_cases hc : c = γ <;>
        simp [ha, hc, hac, Ne.symm hac]; ring
    · exact absurd (hac.trans hbc.symm) hab
    · subst hac; by_cases ha : a = γ <;> by_cases hb : b = γ <;>
        simp [ha, hb, hab, Ne.symm hab]; ring
    · subst hbc; by_cases ha : a = γ <;> by_cases hb : b = γ <;>
        simp [ha, hb, hab, Ne.symm hab]; ring
    · simp [hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc]
  rw [thirdPartial_anRatLegendrePoly_decomp k γ a b c 0, h1, h2, h3, h4, h5, h6]
  have hη_off : ∀ {u v : Fin n}, u ≠ v → η u v = -2 * k u * k v := fun h ↦ by
    simp [η, anRatMetric_apply, h]
  by_cases ha : a = γ <;> by_cases hb : b = γ <;> by_cases hc : c = γ
  · rw [ha, hb, hc]; simp
  · rw [ha, hb]; simp [hc]
  · rw [ha, hc]; simp [hb]
  · rw [ha]; by_cases hbc : b = c
    · rw [hbc]; simp [hc]
    · simp [hb, hc, hbc, Ne.symm hb, Ne.symm hc, hη_off hbc]; field_simp [hkγ]
  · rw [hb, hc]; simp [ha]
  · rw [hb]; by_cases hac : a = c
    · rw [hac]; simp [hc]
    · simp [ha, hc, hac, Ne.symm ha, Ne.symm hc, hη_off hac]; field_simp [hkγ]
  · rw [hc]; by_cases hab : a = b
    · rw [hab]; simp [hb]
    · simp [ha, hb, hab, hη_off hab]; field_simp [hkγ]
  · by_cases hab : a = b <;> by_cases hac : a = c <;> by_cases hbc : b = c
    · rw [hab, hbc]; simp [hc]
    · exact absurd (hab.symm.trans hac) hbc
    · exact absurd (hab.trans hbc) hac
    · rw [hab]; simp [hb, hc, hbc]
    · exact absurd (hac.trans hbc.symm) hab
    · rw [hac]; simp [hb, hc, hbc, Ne.symm hbc]
    · rw [hbc]; simp [ha, hc, hac, Ne.symm hac]
    · simp [ha, hb, hc, hab, hac, hbc]

private lemma sum_comm_1_3 (g : Fin n → Fin n → Fin n → Fin n → ℂ) :
    (∑ x : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n, g x p q r) =
      ∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n, ∑ x : Fin n, g x p q r := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_comm

private lemma anRat2Trig_cubic_eq {k : Fin n → ℂ} (hk : ∀ i, k i ≠ 0)
    (hK : anRatParamSum k + 1 ≠ 0) (γ : Fin n) (hx : Fin n → ℂ) :
    ((anRatParamSum k + 1) ^ 2 / (8 * k γ ^ 2)) * anRatLegendrePoly k γ hx =
      anTrigPoly (anRat2TrigA k) anRat2TrigB (anRat2TrigC k γ) (anRat2TrigM k γ)
        (anRat2TrigCoord k γ hx) := by
  let K := anRatParamSum k
  let lam := (K + 1) / (2 * k γ)
  let S := (K + 1) ^ 2 / (8 * k γ ^ 2)
  let A : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) := (anRat2TrigLinearEquiv (hk γ) hK).toLinearMap
  let P := anTrigPoly (anRat2TrigA k) anRat2TrigB (anRat2TrigC k γ) (anRat2TrigM k γ)
  have hcd_trig : ContDiff ℂ 3 P := by
    dsimp only [P]; rw [anTrigPoly_eq_parts]
    exact ((contDiff_cubic_lin _ _ _ _).add
      (ContDiff.sum fun _ _ ↦ contDiff_cubic_lin _ _ _ _)).add
        (ContDiff.sum fun _ _ ↦ contDiff_cubic_lin _ _ _ _)
  have hreord : ∀ (u v w : Fin n → ℂ),
      (∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n, u p * v q * w r * thirdPartial p q r P 0) =
      ∑ r : Fin n, w r * ∑ q : Fin n, v q * ∑ p : Fin n, u p * thirdPartial p q r P 0 := by
    intro u v w
    have hs1 : ∀ p : Fin n, (∑ q : Fin n, ∑ r : Fin n, u p * v q * w r * thirdPartial p q r P 0) =
        ∑ r : Fin n, w r * ∑ q : Fin n, v q * (u p * thirdPartial p q r P 0) := fun p ↦ by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring
    simp_rw [hs1]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun q _ ↦ by rw [← Finset.mul_sum]
  have hcomp_euler :
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        hx a * hx b * hx c * thirdPartial a b c (fun z ↦ P (anRat2TrigCoord k γ z)) 0) =
      6 * P (anRat2TrigCoord k γ hx) := by
    have htp : ∀ a b c : Fin n, thirdPartial a b c (fun z ↦ P (anRat2TrigCoord k γ z)) 0 =
        ∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n,
          A (Pi.single a 1) p * A (Pi.single b 1) q * A (Pi.single c 1) r *
            thirdPartial p q r P 0 := fun a b c ↦ by
      simpa [A, map_zero] using thirdPartial_comp_linearEquiv (anRat2TrigLinearEquiv (hk γ) hK) 0
        hcd_trig.contDiffAt (x := 0) a b c
    have hcoord_sum : ∀ u : Fin n,
        (∑ a : Fin n, hx a * A (Pi.single a 1) u) = anRat2TrigCoord k γ hx u := fun u ↦ by
      simpa [A] using (linear_eq_sum_single ((LinearMap.proj u).comp A) hx).symm
    simp_rw [htp]
    let f : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → ℂ := fun a b c p q r ↦
      hx a * hx b * hx c *
        (A (Pi.single a 1) p * A (Pi.single b 1) q * A (Pi.single c 1) r * thirdPartial p q r P 0)
    have hmove : (∑ a, ∑ b, ∑ c, hx a * hx b * hx c * ∑ p, ∑ q, ∑ r,
          A (Pi.single a 1) p * A (Pi.single b 1) q * A (Pi.single c 1) r *
            thirdPartial p q r P 0) =
        ∑ p, ∑ q, ∑ r, (∑ a, hx a * A (Pi.single a 1) p) *
            (∑ b, hx b * A (Pi.single b 1) q) * (∑ c, hx c * A (Pi.single c 1) r) *
              thirdPartial p q r P 0 := by
      simp_rw [sum_mul_sum_mul_sum, Finset.sum_mul, Finset.mul_sum]
      calc (∑ a, ∑ b, ∑ c, ∑ p, ∑ q, ∑ r, f a b c p q r)
          = ∑ a, ∑ b, ∑ p, ∑ q, ∑ r, ∑ c, f a b c p q r :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ sum_comm_1_3 _
        _ = ∑ a, ∑ p, ∑ q, ∑ r, ∑ b, ∑ c, f a b c p q r :=
            Finset.sum_congr rfl fun _ _ ↦ sum_comm_1_3 _
        _ = ∑ p, ∑ q, ∑ r, ∑ a, ∑ b, ∑ c, f a b c p q r := sum_comm_1_3 _
        _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
                  dsimp only [f]; ring
    rw [hmove]; simp_rw [hcoord_sum]
    exact anTrigPoly_euler (anRat2TrigA k) anRat2TrigB (anRat2TrigC k γ) (anRat2TrigM k γ)
      (anRat2TrigCoord k γ hx)
  have hs_sum : (∑ x : Fin n, if x = γ then (1 : ℂ) else k x) = K - k γ + 1 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ γ),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have htail : (∑ x ∈ Finset.univ.erase γ, if x = γ then (1 : ℂ) else k x) = K - k γ := by
      rw [Finset.sum_congr rfl fun x hx ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hx).1,
        eq_sub_iff_add_eq, add_comm,
        Finset.add_sum_erase Finset.univ k (Finset.mem_univ γ), ← anRatParamSum_def]
    rw [htail]; ring
  have hW_symm1 : ∀ p q r : Fin n, thirdPartial p q r P 0 = thirdPartial q p r P 0 := fun p q r ↦
    thirdPartial_comm_fst_snd hcd_trig.contDiffOn isOpen_univ (Set.mem_univ _) p q r
  have hW_symm2 : ∀ p q r : Fin n, thirdPartial p q r P 0 = thirdPartial r q p P 0 := fun p q r ↦
    thirdPartial_comm_fst_thd hcd_trig.contDiffOn isOpen_univ (Set.mem_univ _) p q r
  have hW_sum : ∀ q r : Fin n, (∑ p : Fin n, thirdPartial p q r P 0) =
      (if q = γ then 1 else k q) * (if r = γ then 1 else k r) / lam +
        if q = r then -2 * k γ * (if q = γ then 1 else k q) else 0 := by
    intro q r; dsimp only [P]
    simp_rw [thirdPartial_anTrigPoly, anTrigW_def, ite_and, Finset.sum_add_distrib,
      ← Finset.sum_mul, anRat2TrigM_apply]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hqr : q = r
    · subst hqr
      simp only [↓reduceIte, ← Finset.mul_sum, ← Finset.sum_mul, hs_sum,
        anRat2TrigA_def, anRat2TrigB_def, anRat2TrigC_def]
      dsimp only [K, lam]; field_simp [hk γ, hK]; ring
    · simp only [hqr, ↓reduceIte, Finset.sum_const_zero, ← Finset.mul_sum, hs_sum,
        anRat2TrigA_def, anRat2TrigB_def]
      dsimp only [K, lam]; field_simp [hk γ, hK]; ring
  have hW_sum2 : ∀ r : Fin n, (∑ q : Fin n, ∑ p : Fin n, thirdPartial p q r P 0) =
      ((K - k γ + 1) / lam - 2 * k γ) * (if r = γ then 1 else k r) := fun r ↦ by
    simp only [hW_sum, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hs_sum]; ring
  have hW_ggu : ∀ {u : Fin n}, u ≠ γ →
      (∑ r : Fin n, A (Pi.single u 1) r * ∑ q : Fin n, A (Pi.single γ 1) q *
        ∑ p : Fin n, A (Pi.single γ 1) p * thirdPartial p q r P 0) =
      S * anRatMetric k u γ := fun {u} hu ↦ by
    simp only [A, sum_anRat2TrigBasis (hk γ) hK, hu, ↓reduceIte, ← Finset.mul_sum, hW_sum2,
      anRatMetric_apply]
    dsimp only [S, K, lam]; field_simp [hk γ, hK]; ring
  have hW_guv : ∀ {u v : Fin n}, u ≠ γ → v ≠ γ →
      (∑ r : Fin n, A (Pi.single v 1) r * ∑ q : Fin n, A (Pi.single u 1) q *
        ∑ p : Fin n, A (Pi.single γ 1) p * thirdPartial p q r P 0) =
      S * anRatMetric k u v := fun {u v} hu hv ↦ by
    simp only [A, sum_anRat2TrigBasis (hk γ) hK, hu, hv, ↓reduceIte, hW_sum u v, anRatMetric_apply]
    by_cases huv : u = v <;> simp only [huv, ↓reduceIte] <;>
      dsimp only [S, K, lam] <;> field_simp [hk γ, hK] <;> ring
  have hW_swap12 : ∀ u v w : Fin n,
      (∑ r, A (Pi.single w 1) r * ∑ q, A (Pi.single v 1) q *
        ∑ p, A (Pi.single u 1) p * thirdPartial p q r P 0) =
      ∑ r, A (Pi.single w 1) r * ∑ q, A (Pi.single u 1) q *
        ∑ p, A (Pi.single v 1) p * thirdPartial p q r P 0 := fun _ _ _ ↦ by
    refine Finset.sum_congr rfl fun r _ ↦ ?_; congr 1
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ by rw [hW_symm1]; ring
  have hW_swap13 : ∀ u v w : Fin n,
      (∑ r, A (Pi.single w 1) r * ∑ q, A (Pi.single v 1) q *
        ∑ p, A (Pi.single u 1) p * thirdPartial p q r P 0) =
      ∑ r, A (Pi.single u 1) r * ∑ q, A (Pi.single v 1) q *
        ∑ p, A (Pi.single w 1) p * thirdPartial p q r P 0 := fun _ _ _ ↦ by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    conv_lhs => enter [2, q]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun q _ ↦
      Finset.sum_congr rfl fun p _ ↦ by rw [hW_symm2]; ring
  have h3_eq : ∀ a b c : Fin n,
      S * thirdPartial a b c (anRatLegendrePoly k γ) 0 =
        thirdPartial a b c (fun z ↦ P (anRat2TrigCoord k γ z)) 0 := by
    intro a b c
    have htp := thirdPartial_comp_linearEquiv (anRat2TrigLinearEquiv (hk γ) hK) 0
      hcd_trig.contDiffAt (x := 0) a b c
    simp only [map_zero, add_zero] at htp
    change thirdPartial a b c (fun z ↦ P (anRat2TrigCoord k γ z)) 0 =
      ∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n,
        A (Pi.single a 1) p * A (Pi.single b 1) q * A (Pi.single c 1) r *
          thirdPartial p q r P 0 at htp
    rw [htp, thirdPartial_anRatLegendrePoly (hk γ) a b c, hreord]
    by_cases ha : a = γ <;> by_cases hb : b = γ <;> by_cases hc : c = γ
    · rw [ha, hb, hc]
      simp only [↓reduceIte, ne_eq, not_true_eq_false, and_self, and_false, add_zero,
        anRatMetric_apply]
      dsimp only [A]
      simp_rw [sum_anRat2TrigBasis (hk γ) hK]
      simp only [↓reduceIte, ← Finset.mul_sum, hW_sum2, hs_sum]
      dsimp only [S, K, lam]; field_simp [hk γ, hK]; ring
    · rw [ha, hb, hW_ggu hc]; simp [hc]
    · rw [ha, hc, hW_swap12 γ b γ, hW_swap13 b γ γ, hW_ggu hb]; simp [hb]
    · rw [ha, hW_guv hb hc]; simp [hb, hc]
    · rw [hb, hc, hW_swap13 a γ γ, hW_ggu ha]; simp [ha]
    · rw [hb, hW_swap12 a γ c, hW_guv ha hc]; simp [ha, hc]
    · rw [hc, hW_swap13 a b γ, hW_guv hb ha]
      simp only [ha, hb, ↓reduceIte, ne_eq, not_false_eq_true, not_true_eq_false, and_self,
        false_and, and_false, zero_add, add_zero, anRatMetric_apply]
      by_cases hab : a = b
      · rw [hab]
      · simp only [hab, Ne.symm hab, ↓reduceIte]; ring
    · simp only [P, A, ha, hb, hc, sum_anRat2TrigBasis (hk γ) hK, ↓reduceIte, ne_eq,
        not_false_eq_true, and_self, false_and, zero_add, thirdPartial_anTrigPoly, anTrigW_def,
        anRat2TrigA_def, anRat2TrigB_def, anRat2TrigC_def, anRat2TrigM_apply]
      by_cases hab : a = b <;> by_cases hac : a = c <;> by_cases hbc : b = c
      · rw [hab, hbc]; simp only [↓reduceIte, and_self, anRatMetric_apply, hc]
        dsimp only [S, K, lam]; field_simp [hk c, hk γ, hK]; ring
      · exact absurd (hab.symm.trans hac) hbc
      · exact absurd (hab.trans hbc) hac
      · rw [hab]; simp only [hbc, ↓reduceIte, and_false, anRatMetric_apply]
        dsimp only [S, K, lam]; field_simp [hk γ, hK]; ring
      · exact absurd (hac.trans hbc.symm) hab
      · rw [hac]; simp only [hbc, Ne.symm hbc, ↓reduceIte, and_false, anRatMetric_apply]
        dsimp only [S, K, lam]; field_simp [hk γ, hK]; ring
      · rw [hbc]; simp only [hac, Ne.symm hac, ↓reduceIte, false_and, anRatMetric_apply]
        dsimp only [S, K, lam]; field_simp [hk γ, hK]; ring
      · simp only [hab, hac, hbc, ↓reduceIte, and_false]
        dsimp only [S, K, lam]; field_simp [hk γ, hK]; ring
  have h6_eq : 6 * (S * anRatLegendrePoly k γ hx) = 6 * P (anRat2TrigCoord k γ hx) := by
    rw [← hcomp_euler, show 6 * (S * anRatLegendrePoly k γ hx) =
        S * (6 * anRatLegendrePoly k γ hx) by ring, ← anRatLegendrePoly_euler k γ hx,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← h3_eq a b c]; ring
  exact mul_left_cancel₀ (by norm_num) h6_eq

/-- Exact pointwise comparison identity between the rescaled Legendre-transformed rational
prepotential and the trigonometric prepotential, valid for all `hx : Fin n → ℂ`:
$\frac{(K+1)^2}{8 k_\gamma^2}\widehat{F}(\hat{x}) - \widetilde{F}(y) =
\sum_{\gamma < i} k_i \bigl(f(\frac{K+1}{2 k_\gamma}\hat{x}^i) -
f(-\frac{K+1}{2 k_\gamma}\hat{x}^i)\bigr)$. -/
theorem anRat2Trig_diff_eq_sum_cothPotential_sub {k : Fin n → ℂ} (hk : ∀ i, k i ≠ 0)
    (hK : anRatParamSum k + 1 ≠ 0) (γ : Fin n) (hx : Fin n → ℂ) :
    ((anRatParamSum k + 1) ^ 2 / (8 * k γ ^ 2)) * anRatLegendrePotential k γ hx -
      anTrigPotential (anRat2TrigA k) anRat2TrigB (anRat2TrigC k γ) (anRat2TrigM k γ)
        (anRat2TrigCoord k γ hx) =
      ∑ i : Fin n, if γ < i then k i *
        (Complex.cothPotential (((anRatParamSum k + 1) / (2 * k γ)) * hx i) -
          Complex.cothPotential (-(((anRatParamSum k + 1) / (2 * k γ)) * hx i))) else 0 := by
  rw [anRatLegendrePotential_eq_poly_add_nonPoly, anTrigPotential_eq_nonPoly_add_poly, mul_add]
  have hcubic := anRat2Trig_cubic_eq hk hK γ hx
  have hnonpoly := nonPoly_sub_nonPoly_eq (hk γ) hK hx
  linear_combination hcubic + hnonpoly

end AnRat2TrigIdentity

end Papers.arxiv_2407_20349
