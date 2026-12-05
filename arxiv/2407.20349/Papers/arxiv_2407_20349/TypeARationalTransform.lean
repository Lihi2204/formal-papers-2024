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

public import PaperLib.Analysis.SpecialFunctions.CothPotential
public import Papers.arxiv_2407_20349.TypeARationalCoords

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Type $A_n$ Rational Legendre Transform and Theorem 2.3

Formalization of Lemma 2.2, the Legendre-transformed prepotential
`\eqref{eqn: An rat LT}`, target regularity domain `anRatTargetDomain`, and Theorem 2.3 from
Section 2 of Feigin--Kaminski--Strachan
(`arXiv:2407.20349v1`).

## Main declarations

* `Papers.arxiv_2407_20349.anRatPotential_secondPartial_gamma`,
  `Papers.arxiv_2407_20349.anRatPotential_secondPartial_diag_ne`,
  `Papers.arxiv_2407_20349.anRatPotential_secondPartial_offdiag_ne`
* `Papers.arxiv_2407_20349.anRatLegendrePotential`,
  `Papers.arxiv_2407_20349.anRatLegendrePotential_def`,
  `Papers.arxiv_2407_20349.anRatTargetDomain`,
  `Papers.arxiv_2407_20349.anRatTargetDomain_def`,
  `Papers.arxiv_2407_20349.isOpen_anRatTargetDomain`,
  `Papers.arxiv_2407_20349.anRatTransform_mapsTo`,
  `Papers.arxiv_2407_20349.contDiffOn_anRatLegendrePotential`
* `Papers.arxiv_2407_20349.anRatLegendrePotential_secondPartial_eq_anRatPotential`,
  `Papers.arxiv_2407_20349.isLegendreTransformModQuadOn_anRat`,
  `Papers.arxiv_2407_20349.satisfiesWDVVOn_anRatLegendrePotential_of_anRat`

## Source correspondence

Corresponds to `main.tex` Section 2,
Lemma 2.2, `\eqref{eqn.Anrat.f''}`, `\eqref{eqn: An rat LT}`, and
Theorem 2.3 (`\label{thm: An rat LT}`, lines 246–335).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2407_20349

open Filter Matrix Set TauCeti
open scoped ContDiff Topology

section TypeARationalTransform

variable {n : ℕ}

private lemma ite_l {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a :=
  ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h)

private lemma ite_r {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : ¬P) :
    (if P then a else b) = b :=
  ite_eq_right_iff.mpr fun hp ↦ False.elim (h hp)

private lemma sum_erase_eq_sub (a : Fin n) (f : Fin n → ℂ) :
    (∑ i : Fin n, if i = a then 0 else f i) = (∑ i : Fin n, f i) - f a := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a),
    ← Finset.add_sum_erase Finset.univ (fun i ↦ if i = a then 0 else f i) (Finset.mem_univ a)]
  simp only [↓reduceIte, zero_add]
  have heq : ∑ i ∈ Finset.univ.erase a, (if i = a then 0 else f i) =
      ∑ i ∈ Finset.univ.erase a, f i :=
    Finset.sum_congr rfl fun i hi ↦ by simp only [(Finset.mem_erase.mp hi).1, ↓reduceIte]
  rw [heq]; ring

private lemma sum_erase2_eq_sub {a b : Fin n} (hab : a ≠ b) (f : Fin n → ℂ) :
    (∑ i : Fin n, if i = a ∨ i = b then 0 else f i) = (∑ i : Fin n, f i) - f a - f b := by
  have hmem : a ∈ Finset.univ.erase b := Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ b),
    ← Finset.add_sum_erase Finset.univ (fun i ↦ if i = a ∨ i = b then 0 else f i)
      (Finset.mem_univ b),
    ← Finset.add_sum_erase (Finset.univ.erase b) f hmem,
    ← Finset.add_sum_erase (Finset.univ.erase b)
      (fun i ↦ if i = a ∨ i = b then 0 else f i) hmem]
  simp only [or_true, true_or, ↓reduceIte, zero_add]
  have heq : ∑ i ∈ (Finset.univ.erase b).erase a, (if i = a ∨ i = b then 0 else f i) =
      ∑ i ∈ (Finset.univ.erase b).erase a, f i :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hia : i ≠ a := (Finset.mem_erase.mp hi).1
      have hib : i ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp only [hia, hib, or_self, ↓reduceIte]
  rw [heq]; ring

/-! ### Exponential and Logarithmic Inversion Identities for Lemma 2.2 -/

private lemma anRat_log_gamma_sub {k : Fin n → ℂ} (hk : ∀ i, k i ≠ 0)
    (hK : anRatParamSum k + 1 ≠ 0) {γ i : Fin n} (hi : i ≠ γ) (x : Fin n → ℂ) :
    Complex.log (x γ - x i) =
      Complex.log (x γ) - ((anRatParamSum k + 1) / k γ) * anRatTransform k γ x i := by
  rw [anRatTransform_apply_ne k hi]; field_simp [hk γ, hK]; ring

private lemma anRat_one_sub_exp_coord {k : Fin n → ℂ} (hk : ∀ i, k i ≠ 0)
    (hK : anRatParamSum k + 1 ≠ 0) {γ : Fin n} {x : Fin n → ℂ} (hx : x ∈ anRatDomain γ)
    {α : Fin n} (hα : α ≠ γ) :
    1 - Complex.exp (-((anRatParamSum k + 1) / k γ) * anRatTransform k γ x α) =
      x α / x γ := by
  have hg0 := Complex.slitPlane_ne_zero (anRatDomain_slit_coord hx γ)
  rw [eq_div_iff hg0, ← anRat_coord_inv hk hK hx hα]

private lemma anRat_one_sub_exp_diff {k : Fin n → ℂ} (hk : ∀ i, k i ≠ 0)
    (hK : anRatParamSum k + 1 ≠ 0) {γ : Fin n} {x : Fin n → ℂ} (hx : x ∈ anRatDomain γ)
    {i j : Fin n} (hi : i ≠ γ) (hj : j ≠ γ) :
    1 - Complex.exp (-((anRatParamSum k + 1) / k γ) *
        (anRatTransform k γ x i - anRatTransform k γ x j)) =
      (x i - x j) / (x γ - x j) := by
  have hgi := Complex.slitPlane_ne_zero (anRatDomain_slit_gamma_sub hx hi)
  have hgj := Complex.slitPlane_ne_zero (anRatDomain_slit_gamma_sub hx hj)
  have hexp : -((anRatParamSum k + 1) / k γ) *
      (anRatTransform k γ x i - anRatTransform k γ x j) =
      Complex.log (x γ - x i) - Complex.log (x γ - x j) := by
    rw [anRatTransform_apply_ne k hi, anRatTransform_apply_ne k hj]
    field_simp [hk γ, hK]; ring
  rw [hexp, Complex.exp_sub, Complex.exp_log hgi, Complex.exp_log hgj]
  field_simp [hgj]; ring

private lemma anRat_log_one_sub_exp_coord {k : Fin n → ℂ} (hk : ∀ i, k i ≠ 0)
    (hK : anRatParamSum k + 1 ≠ 0) {γ : Fin n} {x : Fin n → ℂ} (hx : x ∈ anRatDomain γ)
    {α : Fin n} (hα : α ≠ γ) :
    Complex.log (1 - Complex.exp (-((anRatParamSum k + 1) / k γ) * anRatTransform k γ x α)) =
      Complex.log (x α) - Complex.log (x γ) := by
  rw [anRat_one_sub_exp_coord hk hK hx hα, anRatDomain_log_div_gamma hx α]

private lemma anRat_log_one_sub_exp_diff_lt {k : Fin n → ℂ} (hk : ∀ i, k i ≠ 0)
    (hK : anRatParamSum k + 1 ≠ 0) {γ : Fin n} {x : Fin n → ℂ} (hx : x ∈ anRatDomain γ)
    {i j : Fin n} (hij : i < j) (hi : i ≠ γ) (hj : j ≠ γ) :
    Complex.log (1 - Complex.exp (-((anRatParamSum k + 1) / k γ) *
        (anRatTransform k γ x i - anRatTransform k γ x j))) =
      Complex.log (x i - x j) - Complex.log (x γ - x j) := by
  rw [anRat_one_sub_exp_diff hk hK hx hi hj, anRatDomain_log_sub_div_gamma_sub hx hij hi hj]

private lemma anRat_log_one_sub_exp_diff_gt {k : Fin n → ℂ} (hk : ∀ i, k i ≠ 0)
    (hK : anRatParamSum k + 1 ≠ 0) {γ : Fin n} {x : Fin n → ℂ} (hx : x ∈ anRatDomain γ)
    {i j : Fin n} (hji : j < i) (hi : i ≠ γ) (hj : j ≠ γ) :
    Complex.log (1 - Complex.exp (-((anRatParamSum k + 1) / k γ) *
        (anRatTransform k γ x i - anRatTransform k γ x j))) =
      Complex.log (x i - x j) - Complex.log (x γ - x j) := by
  rw [anRat_one_sub_exp_diff hk hK hx hi hj, anRatDomain_log_sub_div_gamma_sub_rev hx hji hj hi]

private lemma anRat_log_flip {k : Fin n → ℂ} (hk : ∀ i, k i ≠ 0)
    (hK : anRatParamSum k + 1 ≠ 0) {γ : Fin n} {x : Fin n → ℂ} (hx : x ∈ anRatDomain γ)
    {i j : Fin n} (hij : i < j) (hi : i ≠ γ) (hj : j ≠ γ) :
    let hx_hat := anRatTransform k γ x
    let κ := (anRatParamSum k + 1) / k γ
    Complex.log (1 - Complex.exp (-κ * (hx_hat i - hx_hat j))) + κ * (hx_hat i - hx_hat j) =
      Complex.log (1 - Complex.exp (-κ * (hx_hat j - hx_hat i))) + Real.pi * Complex.I := by
  intro hx_hat κ
  rw [anRat_log_one_sub_exp_diff_lt hk hK hx hij hi hj,
    anRat_log_one_sub_exp_diff_gt hk hK hx hij hj hi,
    anRatDomain_log_sub_rev hx hij hi hj]
  have hdiff : κ * (hx_hat i - hx_hat j) = Complex.log (x γ - x j) - Complex.log (x γ - x i) := by
    simp only [hx_hat, κ, anRatTransform_apply_ne k hi, anRatTransform_apply_ne k hj]
    field_simp [hk γ, hK]; ring
  rw [hdiff]; ring

/-! ### Lemma 2.2: Second-Order Derivatives of $F$ in Contravariant Coordinates -/

private lemma anRatHessianShift_symm (k : Fin n → ℂ) (γ α β : Fin n) :
    anRatHessianShift k γ α β = anRatHessianShift k γ β α := by
  by_cases hα : α = γ <;> by_cases hβ : β = γ
  · rw [hα, hβ]
  · simp [anRatHessianShift_def, hα, hβ]
  · simp [anRatHessianShift_def, hα, hβ]
  · by_cases hαβ : α = β
    · rw [hαβ]
    · simp [anRatHessianShift_def, hα, hβ, hαβ, Ne.symm hαβ]; ring

/-- Second partial derivative of `anRatPotential` in the distinguished-coordinate case
$\alpha = \gamma$:
$\partial_\gamma \partial_\beta F(x) + \mathrm{shift}_{\gamma\beta} =
2 k_\beta (K - k_\beta + 1)\hat{x}^\beta - 2 k_\beta \sum_{i \ne \beta} k_i \hat{x}^i$. -/
theorem anRatPotential_secondPartial_gamma {k : Fin n → ℂ} (hk : ∀ i, k i ≠ 0)
    (hK : anRatParamSum k + 1 ≠ 0) {γ : Fin n} {x : Fin n → ℂ} (hx : x ∈ anRatDomain γ)
    (β : Fin n) :
    secondPartial γ β (anRatPotential k) x + anRatHessianShift k γ γ β =
      2 * k β * (anRatParamSum k - k β + 1) * anRatTransform k γ x β -
        2 * k β * ∑ i : Fin n, if i = β then 0 else k i * anRatTransform k γ x i := by
  have hcomm : secondPartial γ β (anRatPotential k) x = secondPartial β γ (anRatPotential k) x :=
    secondPartial_comm (contDiffOn_anRatPotential k γ |>.contDiffAt
      ((isOpen_anRatDomain γ).mem_nhds hx)) γ β
  rw [hcomm, anRatHessianShift_symm, ← anRatMetric_mulVec_anRatTransform hk hK hx β,
    Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ β),
    ← Finset.add_sum_erase Finset.univ (fun i ↦ if i = β then 0 else k i * anRatTransform k γ x i)
      (Finset.mem_univ β)]
  simp only [anRatMetric_apply, ↓reduceIte, zero_add]
  have htail : ∑ i ∈ Finset.univ.erase β,
      (if β = i then 2 * k β * (anRatParamSum k - k β + 1) else -2 * k β * k i) *
        anRatTransform k γ x i =
      -2 * k β * ∑ i ∈ Finset.univ.erase β,
        if i = β then 0 else k i * anRatTransform k γ x i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiβ : i ≠ β := (Finset.mem_erase.mp hi).1
    simp only [hiβ, hiβ.symm, ↓reduceIte]; ring
  rw [htail]; ring

/-- Second partial derivative of `anRatPotential` in the diagonal case
$\alpha = \beta \ne \gamma$. -/
theorem anRatPotential_secondPartial_diag_ne {k : Fin n → ℂ} (hk : ∀ i, k i ≠ 0)
    (hK : anRatParamSum k + 1 ≠ 0) {γ α : Fin n} (hα : α ≠ γ) {x : Fin n → ℂ}
    (hx : x ∈ anRatDomain γ) :
    let hx_hat := anRatTransform k γ x
    let κ := (anRatParamSum k + 1) / k γ
    secondPartial α α (anRatPotential k) x + anRatHessianShift k γ α α -
        2 * Real.pi * Complex.I * k α * (∑ i : Fin n, if i < α ∧ i ≠ γ then k i else 0) =
      2 * k α * (anRatParamSum k + 1) * hx_hat γ +
        (2 * k α / k γ) * (k α - k γ) * (anRatParamSum k + 1) * hx_hat α -
        (2 * k α ^ 2 / k γ) * ∑ i : Fin n, k i * hx_hat i +
        2 * k α * Complex.log (1 - Complex.exp (-κ * hx_hat α)) +
        2 * k α * ∑ i : Fin n,
          if i = α ∨ i = γ then 0
          else k i * Complex.log (1 - Complex.exp (-κ * (hx_hat α - hx_hat i))) := by
  intro hx_hat κ
  rw [anRatPotential_secondPartial_diag hx α, anRatHessianShift_def]
  simp only [hα, ↓reduceIte]
  have hlog_xα : Complex.log (x α) =
      Complex.log (1 - Complex.exp (-κ * hx_hat α)) + Complex.log (x γ) := by
    rw [anRat_log_one_sub_exp_coord hk hK hx hα]; ring
  have hsum_k : (∑ i : Fin n, if i = α then (0 : ℂ) else k i) = anRatParamSum k - k α := by
    rw [sum_erase_eq_sub, anRatParamSum_def]
  have hsum_split : (∑ i : Fin n,
      if α < i then k α * k i * (2 * Complex.log (x α - x i) + 3)
      else if i < α then k i * k α * (2 * Complex.log (x i - x α) + 3) else 0) =
      2 * k α * k γ * (Complex.log (x γ) - κ * hx_hat α) +
        (if α < γ then 2 * Real.pi * Complex.I * k α * k γ else 0) +
        3 * k α * (anRatParamSum k - k α) +
        2 * Real.pi * Complex.I * k α * (∑ i : Fin n, if i < α ∧ i ≠ γ then k i else 0) +
        2 * k α * (∑ i : Fin n, if i = α ∨ i = γ then 0 else
          k i * Complex.log (1 - Complex.exp (-κ * (hx_hat α - hx_hat i)))) +
        2 * k α * (∑ i : Fin n, if i = α ∨ i = γ then 0 else k i) * Complex.log (x γ) -
        2 * k α * κ * ∑ i : Fin n, if i = α ∨ i = γ then 0 else k i * hx_hat i := by
    have hterm : ∀ i : Fin n,
        (if α < i then k α * k i * (2 * Complex.log (x α - x i) + 3)
          else if i < α then k i * k α * (2 * Complex.log (x i - x α) + 3) else 0) =
        (if i = γ then
            2 * k α * k γ * (Complex.log (x γ) - κ * hx_hat α) +
              (if α < γ then 2 * Real.pi * Complex.I * k α * k γ else 0)
          else 0) +
          3 * k α * (if i = α then 0 else k i) +
          2 * Real.pi * Complex.I * k α * (if i < α ∧ i ≠ γ then k i else 0) +
          2 * k α * (if i = α ∨ i = γ then 0
            else k i * Complex.log (1 - Complex.exp (-κ * (hx_hat α - hx_hat i)))) +
          2 * k α * Complex.log (x γ) * (if i = α ∨ i = γ then 0 else k i) -
          2 * k α * κ * (if i = α ∨ i = γ then 0 else k i * hx_hat i) := fun i ↦ by
      by_cases hiα : i = α
      · rw [hiα]; simp only [lt_self_iff_false, hα, true_or, false_and, ↓reduceIte]; ring
      · by_cases hiγ : i = γ
        · rw [hiγ, ← anRat_log_gamma_sub hk hK hα x]
          rcases lt_or_gt_of_ne hα with h1 | h2
          · simp only [h1, h1.not_gt, hα.symm, ne_eq, not_true_eq_false, and_false, or_true,
              ↓reduceIte]; rw [anRatDomain_log_sub_gamma hx hα]; ring
          · simp only [h2, h2.not_gt, hα.symm, ne_eq, not_true_eq_false, and_false, or_true,
              ↓reduceIte]; ring
        · have hlog_diff : Complex.log (x α - x i) =
              Complex.log (1 - Complex.exp (-κ * (hx_hat α - hx_hat i))) +
                Complex.log (x γ) - κ * hx_hat i := by
            rcases lt_or_gt_of_ne hiα with h1 | h2
            · rw [anRat_log_one_sub_exp_diff_gt hk hK hx h1 hα hiγ,
                anRat_log_gamma_sub hk hK hiγ x]; ring
            · rw [anRat_log_one_sub_exp_diff_lt hk hK hx h2 hα hiγ,
                anRat_log_gamma_sub hk hK hiγ x]; ring
          rcases lt_or_gt_of_ne hiα with h1 | h2
          · have hrev : Complex.log (x i - x α) =
                Complex.log (x α - x i) + Real.pi * Complex.I := by
              linear_combination -(anRatDomain_log_sub_rev hx h1 hiγ hα)
            simp only [h1, h1.not_gt, hiα, hiγ, or_self, ne_eq, not_false_eq_true, and_self,
              ↓reduceIte]
            rw [hrev, hlog_diff]; ring
          · simp only [h2, h2.not_gt, hiα, hiγ, or_self, false_and, ↓reduceIte]
            rw [hlog_diff]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, hsum_k]
    ring
  have hlog_xγ : Complex.log (x γ) = (∑ i : Fin n, k i * hx_hat i) / k γ := by
    rw [anRat_log_coord_gamma hk hK γ x, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum_split, hlog_xα, sum_erase2_eq_sub hα k,
    sum_erase2_eq_sub hα (fun i ↦ k i * hx_hat i), ← anRatParamSum_def k, hlog_xγ]
  dsimp only [κ]; field_simp [hk γ]; ring

/-- Second partial derivative of `anRatPotential` in the distinct-index case
$\alpha, \beta, \gamma$ pairwise distinct. -/
theorem anRatPotential_secondPartial_offdiag_ne {k : Fin n → ℂ} (hk : ∀ i, k i ≠ 0)
    (hK : anRatParamSum k + 1 ≠ 0) {γ α β : Fin n} (hα : α ≠ γ) (hβ : β ≠ γ) (hαβ : α ≠ β)
    {x : Fin n → ℂ} (hx : x ∈ anRatDomain γ) :
    let hx_hat := anRatTransform k γ x
    let κ := (anRatParamSum k + 1) / k γ
    secondPartial α β (anRatPotential k) x + anRatHessianShift k γ α β +
        (if β < α then 2 * Real.pi * Complex.I * k α * k β else 0) =
      -(2 * k α * k β / k γ) * ∑ i : Fin n, k i * hx_hat i -
        2 * k α * k β * Complex.log (1 - Complex.exp (-κ * (hx_hat α - hx_hat β))) +
        2 * k α * k β * (anRatParamSum k + 1) / k γ * hx_hat β := by
  intro hx_hat κ
  rw [anRatPotential_secondPartial_offdiag hx hαβ, anRatHessianShift_def]
  simp only [hα, hβ, hαβ, ↓reduceIte]
  have hlog_xγ : Complex.log (x γ) = (∑ i : Fin n, k i * hx_hat i) / k γ := by
    rw [anRat_log_coord_gamma hk hK γ x, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hlog_sub : Complex.log (x α - x β) =
      Complex.log (1 - Complex.exp (-κ * (hx_hat α - hx_hat β))) +
        Complex.log (x γ) - κ * hx_hat β := by
    rcases lt_or_gt_of_ne hαβ with h1 | h2
    · rw [anRat_log_one_sub_exp_diff_lt hk hK hx h1 hα hβ, anRat_log_gamma_sub hk hK hβ x]
      ring
    · rw [anRat_log_one_sub_exp_diff_gt hk hK hx h2 hα hβ, anRat_log_gamma_sub hk hK hβ x]
      ring
  rcases lt_or_gt_of_ne hαβ with h1 | h2
  · simp only [h1, h1.not_gt, ↓reduceIte]
    rw [hlog_sub, hlog_xγ]; dsimp only [κ]; field_simp [hk γ]; ring
  · have hrev : Complex.log (x β - x α) = Complex.log (x α - x β) + Real.pi * Complex.I := by
      linear_combination -(anRatDomain_log_sub_rev hx h2 hβ hα)
    simp only [h2, h2.not_gt, ↓reduceIte]
    rw [hrev, hlog_sub, hlog_xγ]; dsimp only [κ]; field_simp [hk γ]; ring

/-! ### Legendre-Transformed Prepotential $\widehat{F}$ and Target Domain -/

/-- The Legendre-transformed $A_n$ prepotential $\widehat{F}(\hat{x})$ (`\eqref{eqn: An rat LT}`).
-/
noncomputable def anRatLegendrePotential (k : Fin n → ℂ) (γ : Fin n) (hx : Fin n → ℂ) : ℂ :=
  let η := anRatMetric k
  let K := anRatParamSum k
  η γ γ / 6 * hx γ ^ 3 +
    hx γ ^ 2 * ∑ i : Fin n, (if i = γ then 0 else η i γ / 2 * hx i) +
    hx γ * ∑ i : Fin n, (if i = γ then 0 else η i i / 2 * hx i ^ 2) -
    ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
      (if i < j ∧ j < l then 2 * k i * k j * k l / k γ * hx i * hx j * hx l else 0) +
    ∑ i : Fin n, (if i = γ then 0 else
      (k i * (η i i - η γ γ) / (12 * k γ) - η i i ^ 2 / (24 * k i * k γ) + η i γ / 12) *
        hx i ^ 3) +
    ∑ i : Fin n, ∑ j : Fin n, (if i ≠ j ∧ i ≠ γ ∧ j ≠ γ then
      (k j * η i i + k i * η i j) / (4 * k γ) * hx i ^ 2 * hx j else 0) +
    ∑ i : Fin n, (if i = γ then 0 else
      8 * k γ ^ 2 * k i / (K + 1) ^ 2 *
        Complex.cothPotential ((K + 1) / (2 * k γ) * hx i)) +
    ∑ i : Fin n, ∑ j : Fin n, (if i < j ∧ i ≠ γ ∧ j ≠ γ then
      8 * k γ ^ 2 * k i * k j / (K + 1) ^ 2 *
        Complex.cothPotential ((K + 1) / (2 * k γ) * (hx i - hx j)) else 0)

/-- Definitional unfolding of `anRatLegendrePotential`. -/
theorem anRatLegendrePotential_def (k : Fin n → ℂ) (γ : Fin n) (hx : Fin n → ℂ) :
    anRatLegendrePotential k γ hx =
      let η := anRatMetric k
      let K := anRatParamSum k
      η γ γ / 6 * hx γ ^ 3 +
        hx γ ^ 2 * ∑ i : Fin n, (if i = γ then 0 else η i γ / 2 * hx i) +
        hx γ * ∑ i : Fin n, (if i = γ then 0 else η i i / 2 * hx i ^ 2) -
        ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
          (if i < j ∧ j < l then 2 * k i * k j * k l / k γ * hx i * hx j * hx l else 0) +
        ∑ i : Fin n, (if i = γ then 0 else
          (k i * (η i i - η γ γ) / (12 * k γ) - η i i ^ 2 / (24 * k i * k γ) + η i γ / 12) *
            hx i ^ 3) +
        ∑ i : Fin n, ∑ j : Fin n, (if i ≠ j ∧ i ≠ γ ∧ j ≠ γ then
          (k j * η i i + k i * η i j) / (4 * k γ) * hx i ^ 2 * hx j else 0) +
        ∑ i : Fin n, (if i = γ then 0 else
          8 * k γ ^ 2 * k i / (K + 1) ^ 2 *
            Complex.cothPotential ((K + 1) / (2 * k γ) * hx i)) +
        ∑ i : Fin n, ∑ j : Fin n, (if i < j ∧ i ≠ γ ∧ j ≠ γ then
          8 * k γ ^ 2 * k i * k j / (K + 1) ^ 2 *
            Complex.cothPotential ((K + 1) / (2 * k γ) * (hx i - hx j)) else 0) := by
  rfl

/-- Target regularity domain for `anRatLegendrePotential k γ`. -/
def anRatTargetDomain (k : Fin n → ℂ) (γ : Fin n) : Set (Fin n → ℂ) :=
  {hx | (∀ i : Fin n, i ≠ γ →
      1 - Complex.exp (-((anRatParamSum k + 1) / k γ) * hx i) ∈ Complex.slitPlane) ∧
    (∀ i j : Fin n, i < j → i ≠ γ → j ≠ γ →
      1 - Complex.exp (-((anRatParamSum k + 1) / k γ) * (hx i - hx j)) ∈ Complex.slitPlane)}

/-- Membership characterization of `anRatTargetDomain`. -/
theorem anRatTargetDomain_def (k : Fin n → ℂ) (γ : Fin n) (hx : Fin n → ℂ) :
    hx ∈ anRatTargetDomain k γ ↔
      (∀ i : Fin n, i ≠ γ →
        1 - Complex.exp (-((anRatParamSum k + 1) / k γ) * hx i) ∈ Complex.slitPlane) ∧
      (∀ i j : Fin n, i < j → i ≠ γ → j ≠ γ →
        1 - Complex.exp (-((anRatParamSum k + 1) / k γ) * (hx i - hx j)) ∈ Complex.slitPlane) := by
  rfl

/-- `anRatTargetDomain k γ` is open in `Fin n → ℂ`. -/
theorem isOpen_anRatTargetDomain (k : Fin n → ℂ) (γ : Fin n) :
    IsOpen (anRatTargetDomain k γ) := by
  let κ : ℂ := (anRatParamSum k + 1) / k γ
  have h1 : IsOpen {hx : Fin n → ℂ | ∀ i : Fin n, i ≠ γ →
      1 - Complex.exp (-κ * hx i) ∈ Complex.slitPlane} := by
    rw [show {hx : Fin n → ℂ | ∀ i : Fin n, i ≠ γ →
        1 - Complex.exp (-κ * hx i) ∈ Complex.slitPlane} =
        ⋂ i : Fin n, ⋂ (_ : i ≠ γ),
          {hx : Fin n → ℂ | 1 - Complex.exp (-κ * hx i) ∈ Complex.slitPlane} by ext; simp]
    refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun _ ↦ ?_
    exact Complex.isOpen_slitPlane.preimage (continuous_const.sub
      (Complex.continuous_exp.comp (continuous_const.mul (continuous_apply i))))
  have h2 : IsOpen {hx : Fin n → ℂ | ∀ i j : Fin n, i < j → i ≠ γ → j ≠ γ →
      1 - Complex.exp (-κ * (hx i - hx j)) ∈ Complex.slitPlane} := by
    rw [show {hx : Fin n → ℂ | ∀ i j : Fin n, i < j → i ≠ γ → j ≠ γ →
        1 - Complex.exp (-κ * (hx i - hx j)) ∈ Complex.slitPlane} =
        ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i < j), ⋂ (_ : i ≠ γ), ⋂ (_ : j ≠ γ),
          {hx : Fin n → ℂ | 1 - Complex.exp (-κ * (hx i - hx j)) ∈ Complex.slitPlane} by
      ext; simp]
    refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      isOpen_iInter_of_finite fun _ ↦ isOpen_iInter_of_finite fun _ ↦
        isOpen_iInter_of_finite fun _ ↦ ?_
    exact Complex.isOpen_slitPlane.preimage (continuous_const.sub
      (Complex.continuous_exp.comp (continuous_const.mul
        ((continuous_apply i).sub (continuous_apply j)))))
  rw [show anRatTargetDomain k γ =
      {hx : Fin n → ℂ | ∀ i : Fin n, i ≠ γ → 1 - Complex.exp (-κ * hx i) ∈ Complex.slitPlane} ∩
        {hx : Fin n → ℂ | ∀ i j : Fin n, i < j → i ≠ γ → j ≠ γ →
          1 - Complex.exp (-κ * (hx i - hx j)) ∈ Complex.slitPlane} from
      Set.ext fun hx ↦ by simp [anRatTargetDomain_def, κ]]
  exact h1.inter h2

/-- `anRatTransform k γ` maps `anRatDomain γ` into `anRatTargetDomain k γ`. -/
theorem anRatTransform_mapsTo {k : Fin n → ℂ} (hk : ∀ i, k i ≠ 0)
    (hK : anRatParamSum k + 1 ≠ 0) (γ : Fin n) :
    Set.MapsTo (anRatTransform k γ) (anRatDomain γ) (anRatTargetDomain k γ) := fun _ hx ↦ by
  refine (anRatTargetDomain_def k γ _).mpr ⟨fun i hi ↦ ?_, fun i j hij hi hj ↦ ?_⟩
  · rw [anRat_one_sub_exp_coord hk hK hx hi]; exact anRatDomain_slit_div_gamma hx i
  · rw [anRat_one_sub_exp_diff hk hK hx hi hj]
    exact anRatDomain_slit_sub_div_gamma_sub hx hij hi hj

/-! ### Piece-Wise Decomposition, Regularity, and Second Partials of $\widehat{F}$ -/

private noncomputable def anRatPolyCoeff5 (k : Fin n → ℂ) (γ i : Fin n) : ℂ :=
  k i * (anRatMetric k i i - anRatMetric k γ γ) / (12 * k γ) -
    anRatMetric k i i ^ 2 / (24 * k i * k γ) + anRatMetric k i γ / 12

private noncomputable def anRatPolyCoeff6 (k : Fin n → ℂ) (γ i j : Fin n) : ℂ :=
  (k j * anRatMetric k i i + k i * anRatMetric k i j) / (4 * k γ)

private noncomputable def anRatPoly1 (k : Fin n → ℂ) (γ : Fin n) (hx : Fin n → ℂ) : ℂ :=
  (anRatMetric k γ γ / 6) * (hx γ * hx γ * hx γ)

private noncomputable def anRatPoly2 (k : Fin n → ℂ) (γ : Fin n) (hx : Fin n → ℂ) : ℂ :=
  ∑ i : Fin n, if i ≠ γ then (anRatMetric k i γ / 2) * (hx γ * hx γ * hx i) else 0

private noncomputable def anRatPoly3 (k : Fin n → ℂ) (γ : Fin n) (hx : Fin n → ℂ) : ℂ :=
  ∑ i : Fin n, if i ≠ γ then (anRatMetric k i i / 2) * (hx i * hx i * hx γ) else 0

private noncomputable def anRatPoly4 (k : Fin n → ℂ) (γ : Fin n) (hx : Fin n → ℂ) : ℂ :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
    if i < j ∧ j < l then -(2 * k i * k j * k l / k γ) * (hx i * hx j * hx l) else 0

private noncomputable def anRatPoly5 (k : Fin n → ℂ) (γ : Fin n) (hx : Fin n → ℂ) : ℂ :=
  ∑ i : Fin n, if i ≠ γ then anRatPolyCoeff5 k γ i * (hx i * hx i * hx i) else 0

private noncomputable def anRatPoly6 (k : Fin n → ℂ) (γ : Fin n) (hx : Fin n → ℂ) : ℂ :=
  ∑ i : Fin n, ∑ j : Fin n,
    if i ≠ j ∧ i ≠ γ ∧ j ≠ γ then anRatPolyCoeff6 k γ i j * (hx i * hx i * hx j) else 0

private noncomputable def anRatScaledCoth (k : Fin n → ℂ) (γ : Fin n) (w : ℂ) : ℂ :=
  8 * Complex.cothPotential ((anRatParamSum k + 1) / k γ * w / 2)

private noncomputable def cothLin1 (i : Fin n) : (Fin n → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj i

private noncomputable def cothLin2 (i j : Fin n) : (Fin n → ℂ) →ₗ[ℂ] ℂ :=
  (LinearMap.proj i : (Fin n → ℂ) →ₗ[ℂ] ℂ) - (LinearMap.proj j : (Fin n → ℂ) →ₗ[ℂ] ℂ)

private noncomputable def anRatCoth1 (k : Fin n → ℂ) (γ : Fin n) (hx : Fin n → ℂ) : ℂ :=
  ∑ i : Fin n, if i ≠ γ then
    (k γ ^ 2 * k i / (anRatParamSum k + 1) ^ 2) * anRatScaledCoth k γ (cothLin1 i hx + 0)
  else 0

private noncomputable def anRatCoth2 (k : Fin n → ℂ) (γ : Fin n) (hx : Fin n → ℂ) : ℂ :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ i ≠ γ ∧ j ≠ γ then
    (k γ ^ 2 * k i * k j / (anRatParamSum k + 1) ^ 2) *
      anRatScaledCoth k γ (cothLin2 i j hx + 0) else 0

private lemma anRatLegendrePotential_eq_split (k : Fin n → ℂ) (γ : Fin n) :
    anRatLegendrePotential k γ = fun hx ↦
      ((anRatPoly1 k γ hx + anRatPoly2 k γ hx + anRatPoly3 k γ hx) +
        (anRatPoly4 k γ hx + anRatPoly5 k γ hx + anRatPoly6 k γ hx)) +
        (anRatCoth1 k γ hx + anRatCoth2 k γ hx) := by
  funext hx
  have h1 : anRatMetric k γ γ / 6 * hx γ ^ 3 = anRatPoly1 k γ hx := by rw [anRatPoly1]; ring
  have h2 : hx γ ^ 2 * ∑ i : Fin n, (if i = γ then 0 else anRatMetric k i γ / 2 * hx i) =
      anRatPoly2 k γ hx := by
    rw [anRatPoly2, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i = γ
    · simp only [hi, ne_eq, not_true_eq_false, ↓reduceIte, mul_zero]
    · simp only [hi, ne_eq, not_false_eq_true, ↓reduceIte]; ring
  have h3 : hx γ * ∑ i : Fin n, (if i = γ then 0 else anRatMetric k i i / 2 * hx i ^ 2) =
      anRatPoly3 k γ hx := by
    rw [anRatPoly3, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i = γ
    · simp only [hi, ne_eq, not_true_eq_false, ↓reduceIte, mul_zero]
    · simp only [hi, ne_eq, not_false_eq_true, ↓reduceIte]; ring
  have h4 : -(∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
        if i < j ∧ j < l then 2 * k i * k j * k l / k γ * hx i * hx j * hx l else 0) =
      anRatPoly4 k γ hx := by
    rw [anRatPoly4, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases h : i < j ∧ j < l
    · simp only [h.1, h.2, and_self, ↓reduceIte]; ring
    · simp only [h, ↓reduceIte, neg_zero]
  have h5 : (∑ i : Fin n, if i = γ then 0 else
        (k i * (anRatMetric k i i - anRatMetric k γ γ) / (12 * k γ) -
          anRatMetric k i i ^ 2 / (24 * k i * k γ) + anRatMetric k i γ / 12) * hx i ^ 3) =
      anRatPoly5 k γ hx :=
    Finset.sum_congr rfl fun i _ ↦ by
      by_cases hi : i = γ
      · simp only [hi, ne_eq, not_true_eq_false, ↓reduceIte]
      · simp only [hi, ne_eq, not_false_eq_true, ↓reduceIte, anRatPolyCoeff5]; ring
  have h6 : (∑ i : Fin n, ∑ j : Fin n, if i ≠ j ∧ i ≠ γ ∧ j ≠ γ then
        (k j * anRatMetric k i i + k i * anRatMetric k i j) / (4 * k γ) * hx i ^ 2 * hx j
        else 0) = anRatPoly6 k γ hx :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      by_cases h : i ≠ j ∧ i ≠ γ ∧ j ≠ γ
      · simp only [h.1, h.2.1, h.2.2, and_self, ne_eq, not_false_eq_true, ↓reduceIte,
          anRatPolyCoeff6]; ring
      · simp only [h, ↓reduceIte]
  have h7 : (∑ i : Fin n, if i = γ then 0 else
        8 * k γ ^ 2 * k i / (anRatParamSum k + 1) ^ 2 *
          Complex.cothPotential ((anRatParamSum k + 1) / (2 * k γ) * hx i)) =
      anRatCoth1 k γ hx :=
    Finset.sum_congr rfl fun i _ ↦ by
      by_cases hi : i = γ
      · simp only [hi, ne_eq, not_true_eq_false, ↓reduceIte]
      · simp only [hi, ne_eq, not_false_eq_true, ↓reduceIte, anRatScaledCoth, cothLin1,
          LinearMap.proj_apply, add_zero, show (anRatParamSum k + 1) / (2 * k γ) * hx i =
            (anRatParamSum k + 1) / k γ * hx i / 2 by ring]; ring
  have h8 : (∑ i : Fin n, ∑ j : Fin n, if i < j ∧ i ≠ γ ∧ j ≠ γ then
        8 * k γ ^ 2 * k i * k j / (anRatParamSum k + 1) ^ 2 *
          Complex.cothPotential ((anRatParamSum k + 1) / (2 * k γ) * (hx i - hx j)) else 0) =
      anRatCoth2 k γ hx := by
    rw [anRatCoth2]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : i < j ∧ i ≠ γ ∧ j ≠ γ
    · rw [ite_l h, ite_l h, anRatScaledCoth, cothLin2, LinearMap.sub_apply,
        LinearMap.proj_apply, LinearMap.proj_apply, add_zero,
        show (anRatParamSum k + 1) / (2 * k γ) * (hx i - hx j) =
          (anRatParamSum k + 1) / k γ * (hx i - hx j) / 2 by ring]; ring
    · rw [ite_r h, ite_r h]
  have hsub : ∀ a b c d e f g h : ℂ,
      a + b + c - d + e + f + g + h = ((a + b + c) + ((-d) + e + f)) + (g + h) :=
    fun _ _ _ _ _ _ _ _ ↦ by ring
  rw [anRatLegendrePotential_def]; dsimp only
  rw [hsub, h1, h2, h3, h4, h5, h6, h7, h8]

private lemma cubic_cd (i j l : Fin n) (hx : Fin n → ℂ) (m : ℕ∞ω) :
    ContDiffAt ℂ m (fun y : Fin n → ℂ ↦ y i * y j * y l) hx :=
  ((contDiffAt_apply ℂ _ i hx).mul (contDiffAt_apply ℂ _ j hx)).mul
    (contDiffAt_apply ℂ _ l hx)

private lemma cubic_ite_cd (P : Prop) [Decidable P] (c : ℂ) (i j l : Fin n) (hx : Fin n → ℂ)
    (m : ℕ∞ω) :
    ContDiffAt ℂ m (fun y : Fin n → ℂ ↦ if P then c * (y i * y j * y l) else 0) hx := by
  by_cases hP : P
  · exact ((contDiffAt_const (c := c)).mul (cubic_cd i j l hx m)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ ite_l hP)
  · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ ite_r hP)

private lemma secondPartial_cubic_ite (P : Prop) [Decidable P] (α β : Fin n) (c : ℂ)
    (i j l : Fin n) (hx : Fin n → ℂ) :
    secondPartial α β (fun y : Fin n → ℂ ↦ if P then c * (y i * y j * y l) else 0) hx =
      if P then c * secondPartial α β (fun y ↦ y i * y j * y l) hx else 0 := by
  by_cases hP : P
  · rw [ite_l hP, show (fun y : Fin n → ℂ ↦ if P then c * (y i * y j * y l) else 0) =
        fun y ↦ c * (y i * y j * y l) from funext fun _ ↦ ite_l hP, secondPartial_const_mul]
  · rw [ite_r hP, show (fun y : Fin n → ℂ ↦ if P then c * (y i * y j * y l) else 0) =
        fun _ ↦ (0 : ℂ) from funext fun _ ↦ ite_r hP, secondPartial_const]

private lemma secondPartial_cubic_sq (α β i j : Fin n) (hx : Fin n → ℂ) :
    secondPartial α β (fun y : Fin n → ℂ ↦ y i * y i * y j) hx =
      2 * (if i = α ∧ i = β then 1 else 0) * hx j +
        2 * ((if i = α ∧ j = β then 1 else 0) + (if i = β ∧ j = α then 1 else 0)) * hx i := by
  rw [secondPartial_cubic_term,
    show (if i = β ∧ i = α then (1 : ℂ) else 0) = if i = α ∧ i = β then 1 else 0 from
      if_congr and_comm rfl rfl]
  ring

private lemma anRatScaledCoth_contDiffAt {k : Fin n → ℂ} {γ : Fin n} {w : ℂ}
    (hw : 1 - Complex.exp (-((anRatParamSum k + 1) / k γ) * w) ∈ Complex.slitPlane)
    (m : ℕ∞ω) :
    ContDiffAt ℂ m (anRatScaledCoth k γ) w := by
  have hw2 : 1 - Complex.exp (-2 * ((anRatParamSum k + 1) / k γ * w / 2)) ∈
      Complex.slitPlane := by
    simpa [show -2 * ((anRatParamSum k + 1) / k γ * w / 2) =
      -((anRatParamSum k + 1) / k γ) * w by ring] using hw
  rw [show anRatScaledCoth k γ =
      fun z ↦ 8 * Complex.cothPotential ((anRatParamSum k + 1) / k γ * z / 2) from rfl]
  exact contDiffAt_const.mul ((Complex.contDiffAt_cothPotential hw2).comp w
    ((contDiffAt_const.mul contDiffAt_id).div_const 2))

private lemma coth1_term_cd {k : Fin n → ℂ} {γ : Fin n} {hx : Fin n → ℂ}
    (hhx : hx ∈ anRatTargetDomain k γ) (m : ℕ∞ω) (i : Fin n) :
    ContDiffAt ℂ m (fun y ↦ if i ≠ γ then
      (k γ ^ 2 * k i / (anRatParamSum k + 1) ^ 2) * anRatScaledCoth k γ (cothLin1 i y + 0)
      else 0) hx := by
  by_cases hi : i ≠ γ
  · have hw := ((anRatTargetDomain_def k γ hx).mp hhx).1 i hi
    exact ((contDiffAt_const (c := k γ ^ 2 * k i / (anRatParamSum k + 1) ^ 2)).mul
      (contDiffAt_comp_linear (cothLin1 i) 0
        (anRatScaledCoth_contDiffAt (by simpa [cothLin1] using hw) m))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ ite_l hi)
  · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ ite_r hi)

private lemma coth2_term_cd {k : Fin n → ℂ} {γ : Fin n} {hx : Fin n → ℂ}
    (hhx : hx ∈ anRatTargetDomain k γ) (m : ℕ∞ω) (i j : Fin n) :
    ContDiffAt ℂ m (fun y ↦ if i < j ∧ i ≠ γ ∧ j ≠ γ then
      (k γ ^ 2 * k i * k j / (anRatParamSum k + 1) ^ 2) *
        anRatScaledCoth k γ (cothLin2 i j y + 0) else 0) hx := by
  by_cases h : i < j ∧ i ≠ γ ∧ j ≠ γ
  · have hw := ((anRatTargetDomain_def k γ hx).mp hhx).2 i j h.1 h.2.1 h.2.2
    exact ((contDiffAt_const (c := k γ ^ 2 * k i * k j / (anRatParamSum k + 1) ^ 2)).mul
      (contDiffAt_comp_linear (cothLin2 i j) 0
        (anRatScaledCoth_contDiffAt (by simpa [cothLin2] using hw) m))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ ite_l h)
  · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ ite_r h)

private lemma contDiffAt_poly4 (k : Fin n → ℂ) (γ : Fin n) (hx : Fin n → ℂ) (m : ℕ∞ω) :
    ContDiffAt ℂ m (anRatPoly4 k γ) hx :=
  ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦ ContDiffAt.sum fun l _ ↦
    cubic_ite_cd (i < j ∧ j < l) _ i j l hx m

/-- `anRatLegendrePotential k γ` is $C^m$ (for any $m$) on `anRatTargetDomain k γ`. -/
theorem contDiffOn_anRatLegendrePotential (k : Fin n → ℂ) (γ : Fin n) {m : ℕ∞ω} :
    ContDiffOn ℂ m (anRatLegendrePotential k γ) (anRatTargetDomain k γ) := fun hx hhx ↦ by
  rw [anRatLegendrePotential_eq_split k γ]
  exact (((((contDiffAt_const.mul (cubic_cd γ γ γ hx m)).add
      (ContDiffAt.sum fun i _ ↦ cubic_ite_cd (i ≠ γ) _ γ γ i hx m)).add
      (ContDiffAt.sum fun i _ ↦ cubic_ite_cd (i ≠ γ) _ i i γ hx m)).add
      (((contDiffAt_poly4 k γ hx m).add
      (ContDiffAt.sum fun i _ ↦ cubic_ite_cd (i ≠ γ) _ i i i hx m)).add
      (ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦
        cubic_ite_cd (i ≠ j ∧ i ≠ γ ∧ j ≠ γ) _ i i j hx m))).add
      ((ContDiffAt.sum fun i _ ↦ coth1_term_cd hhx m i).add
      (ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦
        coth2_term_cd hhx m i j))).contDiffWithinAt

/-! ### Second Partials of Each Piece of $\widehat{F}$ -/

private lemma sum_ite_ne_zero (γ : Fin n) (f : Fin n → ℂ) (hf : ∀ i, i ≠ γ → f i = 0) :
    (∑ i : Fin n, if i ≠ γ then f i else 0) = 0 :=
  Finset.sum_eq_zero fun i _ ↦ by
    by_cases hi : i = γ
    · rw [ite_r (not_not.mpr hi)]
    · rw [ite_l hi, hf i hi]

private lemma sum_eq_of_single (a : Fin n) (f : Fin n → ℂ) (v : ℂ)
    (h0 : f a = v) (h1 : ∀ i, i ≠ a → f i = 0) :
    (∑ i : Fin n, f i) = v := by
  rw [← h0]
  exact Finset.sum_eq_single a (fun i _ hi ↦ h1 i hi)
    (fun ha ↦ False.elim (ha (Finset.mem_univ a)))

private lemma sum2_eq_of_single (a b : Fin n) (f : Fin n → Fin n → ℂ) (v : ℂ)
    (h0 : f a b = v) (h1 : ∀ i j, (i = a → j ≠ b) → f i j = 0) :
    (∑ i : Fin n, ∑ j : Fin n, f i j) = v := by
  refine sum_eq_of_single a _ v ?_ fun i hi ↦
    Finset.sum_eq_zero fun j _ ↦ h1 i j fun hia ↦ False.elim (hi hia)
  exact sum_eq_of_single b _ v h0 fun j hj ↦ h1 a j fun _ ↦ hj

private lemma ite_lt_split2 {α γ m : Fin n} (a : ℂ) :
    (if α < m ∧ m ≠ γ then a else 0) + (if m < α ∧ m ≠ γ then a else 0) =
      if m = α ∨ m = γ then 0 else a := by
  by_cases hmα : m = α
  · rw [hmα, ite_r (P := α < α ∧ α ≠ γ) fun x ↦ lt_irrefl _ x.1, ite_l (Or.inl rfl)]; ring
  · by_cases hmγ : m = γ
    · rw [ite_r (P := α < m ∧ m ≠ γ) fun x ↦ x.2 hmγ,
        ite_r (P := m < α ∧ m ≠ γ) fun x ↦ x.2 hmγ, ite_l (Or.inr hmγ)]; ring
    · rcases lt_or_gt_of_ne hmα with h | h
      · rw [ite_r (P := α < m ∧ m ≠ γ) fun x ↦ lt_asymm h x.1, ite_l ⟨h, hmγ⟩,
          ite_r (P := m = α ∨ m = γ) (Or.rec hmα hmγ)]; ring
      · rw [ite_l ⟨h, hmγ⟩, ite_r (P := m < α ∧ m ≠ γ) fun x ↦ lt_asymm h x.1,
          ite_r (P := m = α ∨ m = γ) (Or.rec hmα hmγ)]; ring

private lemma ite_lt_split3 {α β m : Fin n} (hαβ : α < β) (a : ℂ) :
    (if β < m then a else 0) + (if α < m ∧ m < β then a else 0) + (if m < α then a else 0) =
      if m = α ∨ m = β then 0 else a := by
  rcases lt_trichotomy m α with h1 | rfl | h1 <;> rcases lt_trichotomy m β with h2 | rfl | h2
  · rw [ite_r (lt_asymm h2), ite_r fun x ↦ lt_asymm h1 x.1, ite_l h1,
      ite_r (P := m = α ∨ m = β) (Or.rec (ne_of_lt h1) (ne_of_lt h2))]; ring
  · exact False.elim (lt_asymm hαβ h1)
  · exact False.elim (lt_asymm hαβ (h2.trans h1))
  · rw [ite_r (lt_asymm h2), ite_r fun x ↦ lt_irrefl _ x.1, ite_r (lt_irrefl _),
      ite_l (Or.inl rfl)]; ring
  · exact False.elim (ne_of_lt hαβ rfl)
  · exact False.elim (lt_asymm hαβ h2)
  · rw [ite_r (lt_asymm h2), ite_l ⟨h1, h2⟩, ite_r (lt_asymm h1),
      ite_r (P := m = α ∨ m = β) (Or.rec (ne_of_gt h1) (ne_of_lt h2))]; ring
  · rw [ite_r (lt_irrefl _), ite_r fun x ↦ lt_irrefl _ x.2, ite_r (lt_asymm h1),
      ite_l (Or.inr rfl)]; ring
  · rw [ite_l h2, ite_r fun x ↦ lt_asymm h2 x.2, ite_r (lt_asymm h1),
      ite_r (P := m = α ∨ m = β) (Or.rec (ne_of_gt h1) (ne_of_gt h2))]; ring

private lemma secondPartial_poly1 (k : Fin n → ℂ) (γ α β : Fin n) (hx : Fin n → ℂ) :
    secondPartial α β (anRatPoly1 k γ) hx =
      if α = γ ∧ β = γ then anRatMetric k γ γ * hx γ else 0 := by
  rw [show anRatPoly1 k γ = fun y ↦ (anRatMetric k γ γ / 6) * (y γ * y γ * y γ) from rfl,
    secondPartial_const_mul, secondPartial_cubic_sq]
  by_cases hα : α = γ <;> by_cases hβ : β = γ
  · rw [hα, hβ, ite_l (P := γ = γ ∧ γ = γ) ⟨rfl, rfl⟩, ite_l (P := γ = γ ∧ γ = γ) ⟨rfl, rfl⟩]
    ring
  · rw [hα, ite_r (P := γ = γ ∧ γ = β) (fun h ↦ hβ h.2.symm),
      ite_r (P := γ = β ∧ γ = γ) (fun h ↦ hβ h.1.symm),
      ite_r (P := γ = γ ∧ β = γ) (fun h ↦ hβ h.2)]; ring
  · rw [hβ, ite_r (P := γ = α ∧ γ = γ) (fun h ↦ hα h.1.symm),
      ite_r (P := γ = γ ∧ γ = α) (fun h ↦ hα h.2.symm),
      ite_r (P := α = γ ∧ γ = γ) (fun h ↦ hα h.1)]; ring
  · rw [ite_r (P := γ = α ∧ γ = β) (fun h ↦ hα h.1.symm),
      ite_r (P := γ = β ∧ γ = α) (fun h ↦ hβ h.1.symm),
      ite_r (P := α = γ ∧ β = γ) (fun h ↦ hα h.1)]; ring

private lemma secondPartial_poly2 (k : Fin n → ℂ) (γ α β : Fin n) (hx : Fin n → ℂ) :
    secondPartial α β (anRatPoly2 k γ) hx =
      if α = γ ∧ β = γ then ∑ i : Fin n, if i = γ then 0 else anRatMetric k i γ * hx i
      else if α = γ then anRatMetric k β γ * hx γ
      else if β = γ then anRatMetric k α γ * hx γ
      else 0 := by
  rw [show anRatPoly2 k γ = fun y ↦
      ∑ i : Fin n, if i ≠ γ then (anRatMetric k i γ / 2) * (y γ * y γ * y i) else 0 from rfl,
    secondPartial_sum Finset.univ (fun i y ↦
      if i ≠ γ then (anRatMetric k i γ / 2) * (y γ * y γ * y i) else 0)
      fun i _ ↦ cubic_ite_cd (i ≠ γ) _ γ γ i hx 2]
  simp_rw [secondPartial_cubic_ite, secondPartial_cubic_sq]
  by_cases hα : α = γ <;> by_cases hβ : β = γ
  · rw [hα, hβ, ite_l (P := γ = γ ∧ γ = γ) ⟨rfl, rfl⟩, ite_l (P := γ = γ ∧ γ = γ) ⟨rfl, rfl⟩]
    apply Finset.sum_congr rfl; intro i _
    by_cases hi : i = γ
    · rw [ite_r (not_not.mpr hi), ite_l hi]
    · rw [ite_l hi, ite_r hi,
        ite_r (P := γ = γ ∧ i = γ) fun h ↦ hi h.2]; ring
  · rw [hα, ite_r (P := γ = γ ∧ β = γ) fun h ↦ hβ h.2, ite_l (P := γ = γ) rfl]
    refine sum_eq_of_single β _ (anRatMetric k β γ * hx γ) ?_ fun i hi ↦ ?_
    · rw [ite_l hβ, ite_r (P := γ = γ ∧ γ = β) fun h ↦ hβ h.2.symm,
        ite_l (P := γ = γ ∧ β = β) ⟨rfl, rfl⟩,
        ite_r (P := γ = β ∧ β = γ) fun h ↦ hβ h.1.symm]; ring
    · by_cases hiγ : i = γ
      · rw [ite_r (not_not.mpr hiγ)]
      · rw [ite_l hiγ, ite_r (P := γ = γ ∧ γ = β) fun h ↦ hβ h.2.symm,
          ite_r (P := γ = γ ∧ i = β) fun h ↦ hi h.2,
          ite_r (P := γ = β ∧ i = γ) fun h ↦ hβ h.1.symm]; ring
  · rw [hβ, ite_r (P := α = γ ∧ γ = γ) fun h ↦ hα h.1, ite_r hα, ite_l (P := γ = γ) rfl]
    refine sum_eq_of_single α _ (anRatMetric k α γ * hx γ) ?_ fun i hi ↦ ?_
    · rw [ite_l hα, ite_r (P := γ = α ∧ γ = γ) fun h ↦ hα h.1.symm,
        ite_r (P := γ = α ∧ α = γ) fun h ↦ hα h.1.symm,
        ite_l (P := γ = γ ∧ α = α) ⟨rfl, rfl⟩]; ring
    · by_cases hiγ : i = γ
      · rw [ite_r (not_not.mpr hiγ)]
      · rw [ite_l hiγ, ite_r (P := γ = α ∧ γ = γ) fun h ↦ hα h.1.symm,
          ite_r (P := γ = α ∧ i = γ) fun h ↦ hα h.1.symm,
          ite_r (P := γ = γ ∧ i = α) fun h ↦ hi h.2]; ring
  · rw [ite_r (P := α = γ ∧ β = γ) fun h ↦ hα h.1, ite_r hα, ite_r hβ]
    exact sum_ite_ne_zero γ _ fun i hi ↦ by
      rw [ite_r (P := γ = α ∧ γ = β) fun h ↦ hα h.1.symm,
        ite_r (P := γ = α ∧ i = β) fun h ↦ hα h.1.symm,
        ite_r (P := γ = β ∧ i = α) fun h ↦ hβ h.1.symm]; ring

private lemma secondPartial_poly3 (k : Fin n → ℂ) (γ α β : Fin n) (hx : Fin n → ℂ) :
    secondPartial α β (anRatPoly3 k γ) hx =
      if α = γ ∧ β = γ then 0
      else if α = γ then anRatMetric k β β * hx β
      else if β = γ then anRatMetric k α α * hx α
      else if α = β then anRatMetric k α α * hx γ
      else 0 := by
  rw [show anRatPoly3 k γ = fun y ↦
      ∑ i : Fin n, if i ≠ γ then (anRatMetric k i i / 2) * (y i * y i * y γ) else 0 from rfl,
    secondPartial_sum Finset.univ (fun i y ↦
      if i ≠ γ then (anRatMetric k i i / 2) * (y i * y i * y γ) else 0)
      fun i _ ↦ cubic_ite_cd (i ≠ γ) _ i i γ hx 2]
  simp_rw [secondPartial_cubic_ite, secondPartial_cubic_sq]
  by_cases hα : α = γ <;> by_cases hβ : β = γ
  · rw [hα, hβ, ite_l (P := γ = γ ∧ γ = γ) ⟨rfl, rfl⟩]
    exact sum_ite_ne_zero γ _ fun i hi ↦ by
      rw [ite_r (P := i = γ ∧ i = γ) fun h ↦ hi h.1,
        ite_r (P := i = γ ∧ γ = γ) fun h ↦ hi h.1]; ring
  · rw [hα, ite_r (P := γ = γ ∧ β = γ) fun h ↦ hβ h.2, ite_l (P := γ = γ) rfl]
    refine sum_eq_of_single β _ (anRatMetric k β β * hx β) ?_ fun i hi ↦ ?_
    · rw [ite_l hβ, ite_r (P := β = γ ∧ β = β) fun h ↦ hβ h.1,
        ite_r (P := β = γ ∧ γ = β) fun h ↦ hβ h.1,
        ite_l (P := β = β ∧ γ = γ) ⟨rfl, rfl⟩]; ring
    · by_cases hiγ : i = γ
      · rw [ite_r (not_not.mpr hiγ)]
      · rw [ite_l hiγ, ite_r (P := i = γ ∧ i = β) fun h ↦ hiγ h.1,
          ite_r (P := i = γ ∧ γ = β) fun h ↦ hiγ h.1,
          ite_r (P := i = β ∧ γ = γ) fun h ↦ hi h.1]; ring
  · rw [hβ, ite_r (P := α = γ ∧ γ = γ) fun h ↦ hα h.1, ite_r hα, ite_l (P := γ = γ) rfl]
    refine sum_eq_of_single α _ (anRatMetric k α α * hx α) ?_ fun i hi ↦ ?_
    · rw [ite_l hα, ite_r (P := α = α ∧ α = γ) fun h ↦ hα h.2,
        ite_l (P := α = α ∧ γ = γ) ⟨rfl, rfl⟩,
        ite_r (P := α = γ ∧ γ = α) fun h ↦ hα h.1]; ring
    · by_cases hiγ : i = γ
      · rw [ite_r (not_not.mpr hiγ)]
      · rw [ite_l hiγ, ite_r (P := i = α ∧ i = γ) fun h ↦ hiγ h.2,
          ite_r (P := i = α ∧ γ = γ) fun h ↦ hi h.1,
          ite_r (P := i = γ ∧ γ = α) fun h ↦ hiγ h.1]; ring
  · rw [ite_r (P := α = γ ∧ β = γ) fun h ↦ hα h.1, ite_r hα, ite_r hβ]
    by_cases hαβ : α = β
    · rw [hαβ, ite_l rfl]
      refine sum_eq_of_single β _ (anRatMetric k β β * hx γ) ?_ fun i hi ↦ ?_
      · rw [ite_l hβ, ite_l (P := β = β ∧ β = β) ⟨rfl, rfl⟩,
          ite_r (P := β = β ∧ γ = β) fun h ↦ hβ h.2.symm]; ring
      · by_cases hiγ : i = γ
        · rw [ite_r (not_not.mpr hiγ)]
        · rw [ite_l hiγ, ite_r (P := i = β ∧ i = β) fun h ↦ hi h.1,
            ite_r (P := i = β ∧ γ = β) fun h ↦ hi h.1]; ring
    · rw [ite_r hαβ]
      exact sum_ite_ne_zero γ _ fun i hi ↦ by
        rw [ite_r (P := i = α ∧ i = β) (fun h ↦ hαβ (h.1.symm.trans h.2)),
          ite_r (P := i = α ∧ γ = β) (fun h ↦ hβ h.2.symm),
          ite_r (P := i = β ∧ γ = α) (fun h ↦ hα h.2.symm)]; ring

private lemma secondPartial_poly4_lt (k : Fin n → ℂ) (γ : Fin n) {α β : Fin n} (hαβ : α < β)
    (hx : Fin n → ℂ) :
    secondPartial α β (anRatPoly4 k γ) hx =
      -(2 * k α * k β / k γ) * ∑ m : Fin n, if m = α ∨ m = β then 0 else k m * hx m := by
  have hcd2 : ∀ i j : Fin n, ContDiffAt ℂ 2 (fun y : Fin n → ℂ ↦
      ∑ l : Fin n, if i < j ∧ j < l then -(2 * k i * k j * k l / k γ) * (y i * y j * y l)
      else 0) hx :=
    fun i j ↦ ContDiffAt.sum fun l _ ↦ cubic_ite_cd (i < j ∧ j < l) _ i j l hx 2
  have hcd1 : ∀ i : Fin n, ContDiffAt ℂ 2 (fun y : Fin n → ℂ ↦
      ∑ j : Fin n, ∑ l : Fin n,
        if i < j ∧ j < l then -(2 * k i * k j * k l / k γ) * (y i * y j * y l) else 0) hx :=
    fun i ↦ ContDiffAt.sum fun j _ ↦ hcd2 i j
  rw [show anRatPoly4 k γ = fun y ↦ ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
      if i < j ∧ j < l then -(2 * k i * k j * k l / k γ) * (y i * y j * y l) else 0 from rfl,
    secondPartial_sum Finset.univ _ fun i _ ↦ hcd1 i]
  simp_rw [secondPartial_sum Finset.univ _ fun j _ ↦ hcd2 _ j,
    secondPartial_sum Finset.univ _ fun l _ ↦ cubic_ite_cd _ _ _ _ l hx 2,
    secondPartial_cubic_ite, secondPartial_cubic_term]
  let c : ℂ := -(2 * k α * k β / k γ)
  have hterm : ∀ i j l : Fin n,
      (if i < j ∧ j < l then -(2 * k i * k j * k l / k γ) *
          (((if i = β ∧ j = α then 1 else 0) + (if i = α ∧ j = β then 1 else 0)) * hx l +
           ((if i = β ∧ l = α then 1 else 0) + (if i = α ∧ l = β then 1 else 0)) * hx j +
           ((if j = β ∧ l = α then 1 else 0) + (if j = α ∧ l = β then 1 else 0)) * hx i)
        else 0) =
      (if i = α ∧ j = β then (if β < l then c * (k l * hx l) else 0) else 0) +
      (if i = α ∧ l = β then (if α < j ∧ j < β then c * (k j * hx j) else 0) else 0) +
      (if j = α ∧ l = β then (if i < α then c * (k i * hx i) else 0) else 0) := fun i j l ↦ by
    by_cases hijl : i < j ∧ j < l
    · rw [ite_l hijl,
        ite_r (P := i = β ∧ j = α) (fun h ↦ lt_asymm hijl.1 (h.2.symm ▸ h.1.symm ▸ hαβ)),
        ite_r (P := i = β ∧ l = α)
          (fun h ↦ lt_asymm (hijl.1.trans hijl.2) (h.2.symm ▸ h.1.symm ▸ hαβ)),
        ite_r (P := j = β ∧ l = α) (fun h ↦ lt_asymm hijl.2 (h.2.symm ▸ h.1.symm ▸ hαβ))]
      by_cases h1 : i = α ∧ j = β
      · rw [h1.1, h1.2] at hijl ⊢
        simp only [true_and, and_false, hijl.2, (ne_of_lt hijl.2).symm,
          (ne_of_lt hαβ).symm, ↓reduceIte]; dsimp only [c]; ring
      · rw [ite_r h1]
        by_cases h2 : i = α ∧ l = β
        · rw [h2.1] at hijl h1 ⊢; rw [h2.2] at hijl ⊢
          simp only [true_and, false_and, and_false, hijl, ne_of_lt hijl.2,
            (ne_of_lt hijl.1).symm, ↓reduceIte]; dsimp only [c]; ring
        · rw [ite_r h2]
          by_cases h3 : j = α ∧ l = β
          · rw [h3.1] at hijl h1 ⊢; rw [h3.2] at hijl h2 ⊢
            simp only [true_and, false_and, hijl.1, ne_of_lt hijl.1,
              ne_of_lt hαβ, ↓reduceIte]; dsimp only [c]; ring
          · rw [ite_r h3, ite_r h1, ite_r h2, ite_r h3]; ring
    · rw [ite_r hijl]
      have h0 : ∀ {P Q : Prop} [Decidable P] [Decidable Q] (x : ℂ),
          (P → Q → i < j ∧ j < l) →
          (if P then (if Q then x else 0) else 0) = 0 := fun {P Q} _ _ x hPQ ↦ by
        split_ifs with hP hQ
        · exact False.elim (hijl (hPQ hP hQ))
        · rfl
        · rfl
      rw [h0 (P := i = α ∧ j = β) (Q := β < l) _
          fun h1 h2 ↦ ⟨h1.1.symm ▸ h1.2.symm ▸ hαβ, h1.2.symm ▸ h2⟩,
        h0 (P := i = α ∧ l = β) (Q := α < j ∧ j < β) _
          fun h1 h2 ↦ ⟨h1.1.symm ▸ h2.1, h1.2.symm ▸ h2.2⟩,
        h0 (P := j = α ∧ l = β) (Q := i < α) _
          fun h1 h2 ↦ ⟨h1.1.symm ▸ h2, h1.1.symm ▸ h1.2.symm ▸ hαβ⟩]; ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have hs1 : (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
      if i = α ∧ j = β then (if β < l then c * (k l * hx l) else 0) else 0) =
      ∑ m : Fin n, if β < m then c * (k m * hx m) else 0 := by
    refine sum2_eq_of_single α β _ _ ?_ fun i j h ↦ Finset.sum_eq_zero fun l _ ↦
      ite_r fun hij ↦ h hij.1 hij.2
    exact Finset.sum_congr rfl fun l _ ↦ ite_l ⟨rfl, rfl⟩
  have hs2 : (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
      if i = α ∧ l = β then (if α < j ∧ j < β then c * (k j * hx j) else 0) else 0) =
      ∑ m : Fin n, if α < m ∧ m < β then c * (k m * hx m) else 0 := by
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun j l ↦ if _ = α ∧ l = β then (if α < j ∧ j < β then c * (k j * hx j) else 0)
        else 0)]
    refine sum2_eq_of_single α β _ _ ?_ fun i l h ↦ Finset.sum_eq_zero fun j _ ↦
      ite_r fun hil ↦ h hil.1 hil.2
    exact Finset.sum_congr rfl fun j _ ↦ ite_l ⟨rfl, rfl⟩
  have hs3 : (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
      if j = α ∧ l = β then (if i < α then c * (k i * hx i) else 0) else 0) =
      ∑ m : Fin n, if m < α then c * (k m * hx m) else 0 := by
    rw [Finset.sum_comm]; simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun i l ↦ if _ = α ∧ l = β then (if i < α then c * (k i * hx i) else 0) else 0)]
    refine sum2_eq_of_single α β _ _ ?_ fun j l h ↦ Finset.sum_eq_zero fun i _ ↦
      ite_r fun hjl ↦ h hjl.1 hjl.2
    exact Finset.sum_congr rfl fun i _ ↦ ite_l ⟨rfl, rfl⟩
  rw [hs1, hs2, hs3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [ite_lt_split3 hαβ, mul_ite, mul_zero]

private lemma secondPartial_poly4 (k : Fin n → ℂ) (γ α β : Fin n) (hx : Fin n → ℂ) :
    secondPartial α β (anRatPoly4 k γ) hx =
      if α = β then 0
      else -(2 * k α * k β / k γ) * ∑ m : Fin n, if m = α ∨ m = β then 0 else k m * hx m := by
  by_cases hαβ : α = β
  · rw [ite_l hαβ, ← hαβ]
    have hcd2 : ∀ i j : Fin n, ContDiffAt ℂ 2 (fun y : Fin n → ℂ ↦
        ∑ l : Fin n, if i < j ∧ j < l then -(2 * k i * k j * k l / k γ) * (y i * y j * y l)
        else 0) hx :=
      fun i j ↦ ContDiffAt.sum fun l _ ↦ cubic_ite_cd (i < j ∧ j < l) _ i j l hx 2
    have hcd1 : ∀ i : Fin n, ContDiffAt ℂ 2 (fun y : Fin n → ℂ ↦
        ∑ j : Fin n, ∑ l : Fin n,
          if i < j ∧ j < l then -(2 * k i * k j * k l / k γ) * (y i * y j * y l) else 0) hx :=
      fun i ↦ ContDiffAt.sum fun j _ ↦ hcd2 i j
    rw [show anRatPoly4 k γ = fun y ↦ ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
        if i < j ∧ j < l then -(2 * k i * k j * k l / k γ) * (y i * y j * y l) else 0 from rfl,
      secondPartial_sum Finset.univ _ fun i _ ↦ hcd1 i]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [secondPartial_sum Finset.univ _ fun j _ ↦ hcd2 i j]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [secondPartial_sum Finset.univ _ fun l _ ↦ cubic_ite_cd (i < j ∧ j < l) _ i j l hx 2]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [secondPartial_cubic_ite, secondPartial_cubic_term]
    by_cases hijl : i < j ∧ j < l
    · have h1 := ne_of_lt hijl.1
      have h2 := ne_of_lt hijl.2
      have h3 := ne_of_lt (hijl.1.trans hijl.2)
      rw [ite_l hijl,
        ite_r (P := i = α ∧ j = α) (fun h ↦ h1 (h.1.trans h.2.symm)),
        ite_r (P := i = α ∧ l = α) (fun h ↦ h3 (h.1.trans h.2.symm)),
        ite_r (P := j = α ∧ l = α) (fun h ↦ h2 (h.1.trans h.2.symm))]; ring
    · rw [ite_r hijl]
  · rw [ite_r hαβ]
    rcases lt_or_gt_of_ne hαβ with hlt | hgt
    · exact secondPartial_poly4_lt k γ hlt hx
    · rw [secondPartial_comm (contDiffAt_poly4 k γ hx 2) α β, secondPartial_poly4_lt k γ hgt hx]
      simp_rw [or_comm]; ring

private lemma secondPartial_poly5 (k : Fin n → ℂ) (γ α β : Fin n) (hx : Fin n → ℂ) :
    secondPartial α β (anRatPoly5 k γ) hx =
      if α = β ∧ α ≠ γ then 6 * anRatPolyCoeff5 k γ α * hx α else 0 := by
  rw [show anRatPoly5 k γ = fun y ↦
      ∑ i : Fin n, if i ≠ γ then anRatPolyCoeff5 k γ i * (y i * y i * y i) else 0 from rfl,
    secondPartial_sum Finset.univ (fun i y ↦
      if i ≠ γ then anRatPolyCoeff5 k γ i * (y i * y i * y i) else 0)
      fun i _ ↦ cubic_ite_cd (i ≠ γ) _ i i i hx 2]
  simp_rw [secondPartial_cubic_ite, secondPartial_cubic_sq]
  rcases eq_or_ne α β with rfl | hαβ
  · by_cases hαγ : α = γ
    · rw [ite_r (P := α = α ∧ α ≠ γ) fun h ↦ h.2 hαγ]
      exact Finset.sum_eq_zero fun i _ ↦ by by_cases hi : i = γ <;> simp [hi, hαγ]
    · rw [ite_l (P := α = α ∧ α ≠ γ) ⟨rfl, hαγ⟩]
      refine sum_eq_of_single α _ (6 * anRatPolyCoeff5 k γ α * hx α) ?_ fun i hi ↦ ?_
      · simp [hαγ]; ring
      · by_cases hiγ : i = γ <;> simp [hiγ, hi]
  · rw [ite_r (P := α = β ∧ α ≠ γ) fun h ↦ hαβ h.1]
    exact Finset.sum_eq_zero fun i _ ↦ by
      by_cases hiγ : i = γ <;> by_cases hiα : i = α <;> simp [hiγ, hiα, hαβ]

private lemma secondPartial_poly6 (k : Fin n → ℂ) (γ α β : Fin n) (hx : Fin n → ℂ) :
    secondPartial α β (anRatPoly6 k γ) hx =
      if α = γ ∨ β = γ then 0
      else if α = β then
        ∑ j : Fin n, if j = α ∨ j = γ then 0 else 2 * anRatPolyCoeff6 k γ α j * hx j
      else
        2 * anRatPolyCoeff6 k γ α β * hx α + 2 * anRatPolyCoeff6 k γ β α * hx β := by
  have hcd1 : ∀ i : Fin n, ContDiffAt ℂ 2 (fun y : Fin n → ℂ ↦
      ∑ j : Fin n, if i ≠ j ∧ i ≠ γ ∧ j ≠ γ then
        anRatPolyCoeff6 k γ i j * (y i * y i * y j) else 0) hx :=
    fun i ↦ ContDiffAt.sum fun j _ ↦ cubic_ite_cd (i ≠ j ∧ i ≠ γ ∧ j ≠ γ) _ i i j hx 2
  rw [show anRatPoly6 k γ = fun y ↦ ∑ i : Fin n, ∑ j : Fin n,
      if i ≠ j ∧ i ≠ γ ∧ j ≠ γ then anRatPolyCoeff6 k γ i j * (y i * y i * y j) else 0 from rfl,
    secondPartial_sum Finset.univ _ fun i _ ↦ hcd1 i]
  simp_rw [secondPartial_sum Finset.univ _ fun j _ ↦
      cubic_ite_cd (_ ≠ j ∧ _ ≠ γ ∧ j ≠ γ) _ _ _ j hx 2,
    secondPartial_cubic_ite, secondPartial_cubic_sq]
  by_cases hγ : α = γ ∨ β = γ
  · rw [ite_l hγ]
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      by_cases hij : i ≠ j ∧ i ≠ γ ∧ j ≠ γ
      · rw [ite_l hij,
          ite_r (P := i = α ∧ i = β) (fun h ↦ hγ.elim (fun ha ↦ hij.2.1 (h.1.trans ha))
            (fun hb ↦ hij.2.1 (h.2.trans hb))),
          ite_r (P := i = α ∧ j = β) (fun h ↦ hγ.elim (fun ha ↦ hij.2.1 (h.1.trans ha))
            (fun hb ↦ hij.2.2 (h.2.trans hb))),
          ite_r (P := i = β ∧ j = α) (fun h ↦ hγ.elim (fun ha ↦ hij.2.2 (h.2.trans ha))
            (fun hb ↦ hij.2.1 (h.1.trans hb)))]; ring
      · rw [ite_r hij]
  · have hα : α ≠ γ := fun h ↦ hγ (Or.inl h)
    have hβ : β ≠ γ := fun h ↦ hγ (Or.inr h)
    rw [ite_r hγ]
    by_cases hαβ : α = β
    · rw [hαβ, ite_l rfl]
      refine sum_eq_of_single β _ _ ?_ fun i hi ↦ ?_
      · apply Finset.sum_congr rfl; intro j _
        by_cases hj : j = β ∨ j = γ
        · rw [ite_l hj]
          by_cases hij : β ≠ j ∧ β ≠ γ ∧ j ≠ γ
          · exfalso; exact hj.elim (fun h ↦ hij.1 h.symm) hij.2.2
          · rw [ite_r hij]
        · rw [ite_r hj, ite_l ⟨fun h ↦ hj (Or.inl h.symm), hβ, fun h ↦ hj (Or.inr h)⟩,
            ite_r (P := β = β ∧ j = β) fun h ↦ hj (Or.inl h.2),
            ite_l (P := β = β ∧ β = β) ⟨rfl, rfl⟩]; ring
      · exact Finset.sum_eq_zero fun j _ ↦ by
          by_cases hij : i ≠ j ∧ i ≠ γ ∧ j ≠ γ
          · rw [ite_l hij, ite_r (P := i = β ∧ i = β) fun h ↦ hi h.1,
              ite_r (P := i = β ∧ j = β) fun h ↦ hi h.1]; ring
          · rw [ite_r hij]
    · rw [ite_r hαβ]
      have hsplit : ∀ i j : Fin n,
          (if i ≠ j ∧ i ≠ γ ∧ j ≠ γ then anRatPolyCoeff6 k γ i j *
              (2 * (if i = α ∧ i = β then 1 else 0) * hx j +
                2 * ((if i = α ∧ j = β then 1 else 0) +
                  (if i = β ∧ j = α then 1 else 0)) * hx i)
            else 0) =
          (if i = α ∧ j = β then 2 * anRatPolyCoeff6 k γ α β * hx α else 0) +
          (if i = β ∧ j = α then 2 * anRatPolyCoeff6 k γ β α * hx β else 0) := fun i j ↦ by
        by_cases h1 : i = α ∧ j = β
        · rw [h1.1, h1.2, ite_l ⟨hαβ, hα, hβ⟩,
            ite_r (P := α = α ∧ α = β) fun h ↦ hαβ h.2,
            ite_l (P := α = α ∧ β = β) ⟨rfl, rfl⟩,
            ite_r (P := α = β ∧ β = α) fun h ↦ hαβ h.1,
            ite_l (P := α = α ∧ β = β) ⟨rfl, rfl⟩,
            ite_r (P := α = β ∧ β = α) fun h ↦ hαβ h.1]; ring
        · by_cases h2 : i = β ∧ j = α
          · rw [h2.1, h2.2, ite_l ⟨Ne.symm hαβ, hβ, hα⟩,
              ite_r (P := β = α ∧ β = β) fun h ↦ hαβ h.1.symm,
              ite_r (P := β = α ∧ α = β) fun h ↦ hαβ h.2,
              ite_r (P := β = α ∧ α = β) fun h ↦ hαβ h.2,
              ite_l (P := β = β ∧ α = α) ⟨rfl, rfl⟩,
              ite_l (P := β = β ∧ α = α) ⟨rfl, rfl⟩]; ring
          · by_cases hij : i ≠ j ∧ i ≠ γ ∧ j ≠ γ
            · rw [ite_l hij, ite_r h1, ite_r h2,
                ite_r (P := i = α ∧ i = β) fun h ↦ hαβ (h.1.symm.trans h.2),
                ite_r (P := i = α ∧ j = β) h1, ite_r (P := i = β ∧ j = α) h2]; ring
            · rw [ite_r hij, ite_r h1, ite_r h2]; ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      rw [sum2_eq_of_single α β _ _ (ite_l (P := α = α ∧ β = β) ⟨rfl, rfl⟩) fun i j hij ↦
          ite_r (P := i = α ∧ j = β) fun h ↦ hij h.1 h.2,
        sum2_eq_of_single β α _ _ (ite_l (P := β = β ∧ α = α) ⟨rfl, rfl⟩) fun i j hij ↦
          ite_r (P := i = β ∧ j = α) fun h ↦ hij h.1 h.2]

private lemma secondPartial_anRatScaledCoth {k : Fin n → ℂ} {γ : Fin n}
    (L : (Fin n → ℂ) →ₗ[ℂ] ℂ) {hx : Fin n → ℂ}
    (hw : 1 - Complex.exp (-((anRatParamSum k + 1) / k γ) * L hx) ∈ Complex.slitPlane)
    (α β : Fin n) :
    let κ := (anRatParamSum k + 1) / k γ
    secondPartial α β (fun y ↦ anRatScaledCoth k γ (L y + 0)) hx =
      L (Pi.single α 1) * L (Pi.single β 1) *
        (κ ^ 3 * L hx + 2 * κ ^ 2 * Complex.log (1 - Complex.exp (-κ * L hx))) := by
  intro κ
  have hhw : 1 - Complex.exp (-((anRatParamSum k + 1) / k γ) * (L hx + 0)) ∈ Complex.slitPlane := by
    simpa using hw
  have hcd : ContDiffAt ℂ 2 (anRatScaledCoth k γ) (L hx + 0) :=
    anRatScaledCoth_contDiffAt hhw 2
  rw [secondPartial_comp_linear L 0 hcd α β,
    show anRatScaledCoth k γ = fun w ↦ 8 * Complex.cothPotential (κ * w / 2) from rfl,
    show L hx + 0 = L hx from add_zero _,
    (Complex.hasDerivAt_scaled_cothPotential_second hw).deriv]

private lemma secondPartial_coth1 {k : Fin n → ℂ} (hk : ∀ i, k i ≠ 0)
    (hK : anRatParamSum k + 1 ≠ 0) {γ : Fin n} {hx : Fin n → ℂ}
    (hhx : hx ∈ anRatTargetDomain k γ) (α β : Fin n) :
    let κ := (anRatParamSum k + 1) / k γ
    secondPartial α β (anRatCoth1 k γ) hx =
      if α = β ∧ α ≠ γ then
        k α * κ * hx α + 2 * k α * Complex.log (1 - Complex.exp (-κ * hx α))
      else 0 := by
  intro κ
  rw [show anRatCoth1 k γ = fun y ↦ ∑ i : Fin n, if i ≠ γ then
      (k γ ^ 2 * k i / (anRatParamSum k + 1) ^ 2) * anRatScaledCoth k γ (cothLin1 i y + 0)
      else 0 from rfl,
    secondPartial_sum Finset.univ _ fun i _ ↦ coth1_term_cd hhx 2 i]
  have hterm : ∀ i : Fin n,
      secondPartial α β (fun y ↦ if i ≠ γ then
        (k γ ^ 2 * k i / (anRatParamSum k + 1) ^ 2) * anRatScaledCoth k γ (cothLin1 i y + 0)
        else 0) hx =
      if i = α ∧ i = β ∧ i ≠ γ then
        k α * κ * hx α + 2 * k α * Complex.log (1 - Complex.exp (-κ * hx α)) else 0 := fun i ↦ by
    by_cases hi : i ≠ γ
    · have hw : 1 - Complex.exp (-((anRatParamSum k + 1) / k γ) * cothLin1 i hx) ∈
          Complex.slitPlane := by
        simpa [cothLin1] using ((anRatTargetDomain_def k γ hx).mp hhx).1 i hi
      rw [show (fun y ↦ if i ≠ γ then (k γ ^ 2 * k i / (anRatParamSum k + 1) ^ 2) *
          anRatScaledCoth k γ (cothLin1 i y + 0) else 0) = fun y ↦
          (k γ ^ 2 * k i / (anRatParamSum k + 1) ^ 2) * anRatScaledCoth k γ (cothLin1 i y + 0)
          from funext fun _ ↦ ite_l hi,
        secondPartial_const_mul, secondPartial_anRatScaledCoth (cothLin1 i) hw α β]
      simp only [cothLin1, LinearMap.proj_apply, Pi.single_apply]
      by_cases hiα : i = α <;> by_cases hiβ : i = β
      · rw [ite_l (P := i = α) hiα, ite_l (P := i = β) hiβ,
          ite_l (P := i = α ∧ i = β ∧ i ≠ γ) ⟨hiα, hiβ, hi⟩, hiα]
        dsimp only [κ]; field_simp [hk γ, hK]
      · rw [ite_r (P := i = β) hiβ, ite_r (P := i = α ∧ i = β ∧ i ≠ γ) fun h ↦ hiβ h.2.1]; ring
      · rw [ite_r (P := i = α) hiα, ite_r (P := i = α ∧ i = β ∧ i ≠ γ) fun h ↦ hiα h.1]; ring
      · rw [ite_r (P := i = α) hiα, ite_r (P := i = α ∧ i = β ∧ i ≠ γ) fun h ↦ hiα h.1]; ring
    · rw [show (fun y : Fin n → ℂ ↦ if i ≠ γ then (k γ ^ 2 * k i / (anRatParamSum k + 1) ^ 2) *
          anRatScaledCoth k γ (cothLin1 i y + 0) else 0) = fun _ ↦ (0 : ℂ) from
          funext fun _ ↦ ite_r hi,
        secondPartial_const, ite_r (P := i = α ∧ i = β ∧ i ≠ γ) fun h ↦ hi h.2.2]
  simp_rw [hterm]
  split_ifs with h
  · exact sum_eq_of_single α _ _ (ite_l (P := α = α ∧ α = β ∧ α ≠ γ) ⟨rfl, h.1, h.2⟩)
      fun i hi ↦ ite_r (P := i = α ∧ i = β ∧ i ≠ γ) fun ha ↦ hi ha.1
  · exact Finset.sum_eq_zero fun i _ ↦
      ite_r (P := i = α ∧ i = β ∧ i ≠ γ) fun ha ↦ h ⟨ha.1.symm.trans ha.2.1, ha.1 ▸ ha.2.2⟩

private lemma cothLin2_mul_offdiag {i j a b : Fin n} (hij : i < j) (hab : a < b)
    (h : ¬(i = a ∧ j = b)) :
    cothLin2 i j (Pi.single a 1) * cothLin2 i j (Pi.single b 1) = 0 := by
  simp only [cothLin2, LinearMap.sub_apply, LinearMap.proj_apply, Pi.single_apply]
  by_cases hia : i = a
  · rw [ite_l (P := i = a) hia, ite_r (P := j = a) (ne_of_lt (hia ▸ hij)).symm,
      ite_r (P := i = b) (ne_of_lt (hia ▸ hab)),
      ite_r (P := j = b) fun hjb ↦ h ⟨hia, hjb⟩]; ring
  · rw [ite_r (P := i = a) hia]
    by_cases hja : j = a
    · rw [ite_l (P := j = a) hja, ite_r (P := i = b) (ne_of_lt (hij.trans (hja ▸ hab))),
        ite_r (P := j = b) (ne_of_lt (hja ▸ hab))]; ring
    · rw [ite_r (P := j = a) hja]; ring

private lemma secondPartial_coth2 {k : Fin n → ℂ} (hk : ∀ i, k i ≠ 0)
    (hK : anRatParamSum k + 1 ≠ 0) {γ : Fin n} {hx : Fin n → ℂ}
    (hhx : hx ∈ anRatTargetDomain k γ) (α β : Fin n) :
    let κ := (anRatParamSum k + 1) / k γ
    let T : Fin n → Fin n → ℂ := fun i j ↦
      k i * k j * κ * (hx i - hx j) +
        2 * k i * k j * Complex.log (1 - Complex.exp (-κ * (hx i - hx j)))
    secondPartial α β (anRatCoth2 k γ) hx =
      if α = γ ∨ β = γ then 0
      else if α = β then
        (∑ j : Fin n, if α < j ∧ j ≠ γ then T α j else 0) +
          (∑ i : Fin n, if i < α ∧ i ≠ γ then T i α else 0)
      else if α < β then -T α β else -T β α := by
  intro κ T
  have hcd1 : ∀ i : Fin n, ContDiffAt ℂ 2 (fun y : Fin n → ℂ ↦
      ∑ j : Fin n, if i < j ∧ i ≠ γ ∧ j ≠ γ then
        (k γ ^ 2 * k i * k j / (anRatParamSum k + 1) ^ 2) *
          anRatScaledCoth k γ (cothLin2 i j y + 0) else 0) hx :=
    fun i ↦ ContDiffAt.sum fun j _ ↦ coth2_term_cd hhx 2 i j
  rw [show anRatCoth2 k γ = fun y ↦ ∑ i : Fin n, ∑ j : Fin n,
      if i < j ∧ i ≠ γ ∧ j ≠ γ then (k γ ^ 2 * k i * k j / (anRatParamSum k + 1) ^ 2) *
        anRatScaledCoth k γ (cothLin2 i j y + 0) else 0 from rfl,
    secondPartial_sum Finset.univ _ fun i _ ↦ hcd1 i]
  have hterm : ∀ i j : Fin n,
      secondPartial α β (fun y ↦ if i < j ∧ i ≠ γ ∧ j ≠ γ then
        (k γ ^ 2 * k i * k j / (anRatParamSum k + 1) ^ 2) *
          anRatScaledCoth k γ (cothLin2 i j y + 0) else 0) hx =
      if i < j ∧ i ≠ γ ∧ j ≠ γ then
        cothLin2 i j (Pi.single α 1) * cothLin2 i j (Pi.single β 1) * T i j else 0 := fun i j ↦ by
    by_cases h : i < j ∧ i ≠ γ ∧ j ≠ γ
    · have hw : 1 - Complex.exp (-((anRatParamSum k + 1) / k γ) * cothLin2 i j hx) ∈
          Complex.slitPlane := by
        simpa [cothLin2] using ((anRatTargetDomain_def k γ hx).mp hhx).2 i j h.1 h.2.1 h.2.2
      rw [ite_l h, show (fun y ↦ if i < j ∧ i ≠ γ ∧ j ≠ γ then
            (k γ ^ 2 * k i * k j / (anRatParamSum k + 1) ^ 2) *
              anRatScaledCoth k γ (cothLin2 i j y + 0) else 0) =
          fun y ↦ (k γ ^ 2 * k i * k j / (anRatParamSum k + 1) ^ 2) *
            anRatScaledCoth k γ (cothLin2 i j y + 0) from funext fun _ ↦ ite_l h,
        secondPartial_const_mul, secondPartial_anRatScaledCoth (cothLin2 i j) hw α β]
      dsimp only [T, κ, cothLin2, LinearMap.sub_apply, LinearMap.proj_apply]
      field_simp [hk γ, hK]
    · rw [ite_r h, show (fun y : Fin n → ℂ ↦ if i < j ∧ i ≠ γ ∧ j ≠ γ then
            (k γ ^ 2 * k i * k j / (anRatParamSum k + 1) ^ 2) *
              anRatScaledCoth k γ (cothLin2 i j y + 0) else 0) = fun _ ↦ (0 : ℂ) from
          funext fun _ ↦ ite_r h, secondPartial_const]
  simp_rw [secondPartial_sum Finset.univ _ fun j _ ↦ coth2_term_cd hhx 2 _ j, hterm]
  have hlin : ∀ i j a : Fin n, cothLin2 i j (Pi.single a 1) =
      (if a = i then (1 : ℂ) else 0) - (if a = j then 1 else 0) := fun i j a ↦ by
    simp [cothLin2, Pi.single_apply, eq_comm]
  split_ifs with hγ hαβ hlt
  · refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases h : i < j ∧ i ≠ γ ∧ j ≠ γ
    · rw [ite_l h, hlin, hlin]; rcases hγ with rfl | rfl <;> simp [h.2.1.symm, h.2.2.symm]
    · rw [ite_r h]
  · rw [← hαβ]
    have hαγ : α ≠ γ := fun h ↦ hγ (Or.inl h)
    have hsplit : ∀ i j : Fin n,
        (if i < j ∧ i ≠ γ ∧ j ≠ γ then
          cothLin2 i j (Pi.single α 1) * cothLin2 i j (Pi.single α 1) * T i j else 0) =
        (if i = α ∧ α < j ∧ j ≠ γ then T α j else 0) +
        (if j = α ∧ i < α ∧ i ≠ γ then T i α else 0) := fun i j ↦ by
      rw [hlin]
      by_cases hij : i < j ∧ i ≠ γ ∧ j ≠ γ
      · rw [ite_l hij]
        by_cases hi : i = α <;> by_cases hj : j = α
        · exact False.elim (lt_irrefl _ (hi ▸ hj ▸ hij.1))
        · rw [hi, ite_l (P := α = α) rfl, ite_r (P := α = j) (Ne.symm hj),
            ite_l (P := α = α ∧ α < j ∧ j ≠ γ) ⟨rfl, hi ▸ hij.1, hij.2.2⟩,
            ite_r (P := j = α ∧ α < α ∧ α ≠ γ) fun h ↦ hj h.1]; ring
        · rw [hj, ite_r (P := α = i) (Ne.symm hi), ite_l (P := α = α) rfl,
            ite_r (P := i = α ∧ α < α ∧ α ≠ γ) fun h ↦ hi h.1,
            ite_l (P := α = α ∧ i < α ∧ i ≠ γ) ⟨rfl, hj ▸ hij.1, hij.2.1⟩]; ring
        · rw [ite_r (P := α = i) (Ne.symm hi), ite_r (P := α = j) (Ne.symm hj),
            ite_r (P := i = α ∧ α < j ∧ j ≠ γ) fun h ↦ hi h.1,
            ite_r (P := j = α ∧ i < α ∧ i ≠ γ) fun h ↦ hj h.1]; ring
      · rw [ite_r hij,
          ite_r (P := i = α ∧ α < j ∧ j ≠ γ)
            (fun h ↦ hij ⟨h.1.symm ▸ h.2.1, h.1.symm ▸ hαγ, h.2.2⟩),
          ite_r (P := j = α ∧ i < α ∧ i ≠ γ)
            (fun h ↦ hij ⟨h.1.symm ▸ h.2.1, h.2.2, h.1.symm ▸ hαγ⟩)]; ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    · refine sum_eq_of_single α _ _ ?_ fun i hi ↦ Finset.sum_eq_zero fun j _ ↦
        ite_r (P := i = α ∧ α < j ∧ j ≠ γ) fun h ↦ hi h.1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : α < j ∧ j ≠ γ
      · rw [ite_l ⟨rfl, hj⟩, ite_l hj]
      · rw [ite_r fun h ↦ hj h.2, ite_r hj]
    · rw [Finset.sum_comm]
      refine sum_eq_of_single α _ _ ?_ fun j hj ↦ Finset.sum_eq_zero fun i _ ↦
        ite_r (P := j = α ∧ i < α ∧ i ≠ γ) fun h ↦ hj h.1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i < α ∧ i ≠ γ
      · rw [ite_l ⟨rfl, hi⟩, ite_l hi]
      · rw [ite_r fun h ↦ hi h.2, ite_r hi]
  · have hα : α ≠ γ := fun h ↦ hγ (Or.inl h)
    have hβ : β ≠ γ := fun h ↦ hγ (Or.inr h)
    refine sum2_eq_of_single α β _ (-T α β) ?_ fun i j hij ↦ ?_
    · rw [ite_l (P := α < β ∧ α ≠ γ ∧ β ≠ γ) ⟨hlt, hα, hβ⟩, hlin, hlin]
      simp [hαβ, Ne.symm hαβ]
    · by_cases h : i < j ∧ i ≠ γ ∧ j ≠ γ
      · rw [ite_l h, cothLin2_mul_offdiag h.1 hlt fun ha ↦ hij ha.1 ha.2]; ring
      · rw [ite_r h]
  · have hα : α ≠ γ := fun h ↦ hγ (Or.inl h)
    have hβ : β ≠ γ := fun h ↦ hγ (Or.inr h)
    have hgt : β < α := (lt_or_gt_of_ne hαβ).resolve_left hlt
    refine sum2_eq_of_single β α _ (-T β α) ?_ fun i j hij ↦ ?_
    · rw [ite_l (P := β < α ∧ β ≠ γ ∧ α ≠ γ) ⟨hgt, hβ, hα⟩, hlin, hlin]
      simp [hαβ, Ne.symm hαβ]
    · by_cases h : i < j ∧ i ≠ γ ∧ j ≠ γ
      · rw [ite_l h, mul_comm (cothLin2 i j (Pi.single α 1)),
          cothLin2_mul_offdiag h.1 hgt fun ha ↦ hij ha.1 ha.2]; ring
      · rw [ite_r h]

private lemma anRatLegendrePotential_secondPartial_split {k : Fin n → ℂ} {γ : Fin n}
    {hx : Fin n → ℂ} (hhx : hx ∈ anRatTargetDomain k γ) (α β : Fin n) :
    secondPartial α β (anRatLegendrePotential k γ) hx =
      ((secondPartial α β (anRatPoly1 k γ) hx + secondPartial α β (anRatPoly2 k γ) hx +
          secondPartial α β (anRatPoly3 k γ) hx) +
        (secondPartial α β (anRatPoly4 k γ) hx + secondPartial α β (anRatPoly5 k γ) hx +
          secondPartial α β (anRatPoly6 k γ) hx)) +
        (secondPartial α β (anRatCoth1 k γ) hx + secondPartial α β (anRatCoth2 k γ) hx) := by
  rw [anRatLegendrePotential_eq_split k γ]
  have h1 : ContDiffAt ℂ 2 (anRatPoly1 k γ) hx := contDiffAt_const.mul (cubic_cd γ γ γ hx 2)
  have h2 : ContDiffAt ℂ 2 (anRatPoly2 k γ) hx :=
    ContDiffAt.sum fun i _ ↦ cubic_ite_cd (i ≠ γ) _ γ γ i hx 2
  have h3 : ContDiffAt ℂ 2 (anRatPoly3 k γ) hx :=
    ContDiffAt.sum fun i _ ↦ cubic_ite_cd (i ≠ γ) _ i i γ hx 2
  have h4 := contDiffAt_poly4 k γ hx 2
  have h5 : ContDiffAt ℂ 2 (anRatPoly5 k γ) hx :=
    ContDiffAt.sum fun i _ ↦ cubic_ite_cd (i ≠ γ) _ i i i hx 2
  have h6 : ContDiffAt ℂ 2 (anRatPoly6 k γ) hx :=
    ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦
      cubic_ite_cd (i ≠ j ∧ i ≠ γ ∧ j ≠ γ) _ i i j hx 2
  have h7 : ContDiffAt ℂ 2 (anRatCoth1 k γ) hx := ContDiffAt.sum fun i _ ↦ coth1_term_cd hhx 2 i
  have h8 : ContDiffAt ℂ 2 (anRatCoth2 k γ) hx :=
    ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦ coth2_term_cd hhx 2 i j
  rw [secondPartial_add (((h1.add h2).add h3).add ((h4.add h5).add h6)) (h7.add h8),
    secondPartial_add ((h1.add h2).add h3) ((h4.add h5).add h6),
    secondPartial_add (h1.add h2) h3, secondPartial_add h1 h2,
    secondPartial_add (h4.add h5) h6, secondPartial_add h4 h5,
    secondPartial_add h7 h8]

/-! ### Theorem 2.3: Legendre Transform Identity and WDVV Invariance -/

private lemma anRatLegendrePotential_secondPartial_gamma_case {k : Fin n → ℂ} (hk : ∀ i, k i ≠ 0)
    (hK : anRatParamSum k + 1 ≠ 0) {γ : Fin n} {x : Fin n → ℂ} (hx : x ∈ anRatDomain γ)
    (β : Fin n) :
    secondPartial γ β (anRatLegendrePotential k γ) (anRatTransform k γ x) =
      secondPartial γ β (anRatPotential k) x + anRatHessianShift k γ γ β := by
  have hhx := anRatTransform_mapsTo hk hK γ hx
  rw [anRatPotential_secondPartial_gamma hk hK hx β,
    anRatLegendrePotential_secondPartial_split hhx γ β,
    secondPartial_poly1, secondPartial_poly2, secondPartial_poly3, secondPartial_poly4,
    secondPartial_poly5, secondPartial_poly6, secondPartial_coth1 hk hK hhx,
    secondPartial_coth2 hk hK hhx]
  by_cases hβ : β = γ
  · rw [hβ, ite_l ⟨rfl, rfl⟩, ite_l ⟨rfl, rfl⟩, ite_l ⟨rfl, rfl⟩, ite_l rfl,
      ite_r (fun h ↦ h.2 rfl), ite_l (Or.inl rfl), ite_r (fun h ↦ h.2 rfl),
      ite_l (Or.inl rfl)]
    have hsum : (∑ i : Fin n, if i = γ then 0 else anRatMetric k i γ * anRatTransform k γ x i) =
        -2 * k γ * ∑ i : Fin n, if i = γ then 0 else k i * anRatTransform k γ x i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i = γ
      · rw [ite_l hi, ite_l hi, mul_zero]
      · rw [ite_r hi, ite_r hi, anRatMetric_apply, ite_r hi]; ring
    rw [hsum, anRatMetric_apply, ite_l rfl]; ring
  · rw [ite_r (fun h ↦ hβ h.2), ite_r (fun h ↦ hβ h.2), ite_l rfl,
      ite_r (fun h ↦ hβ h.2), ite_l rfl, ite_r (Ne.symm hβ),
      ite_r (fun h ↦ h.2 rfl), ite_l (Or.inl rfl), ite_r (fun h ↦ h.2 rfl),
      ite_l (Or.inl rfl)]
    have hsplit : (∑ i : Fin n, if i = β then 0 else k i * anRatTransform k γ x i) =
        k γ * anRatTransform k γ x γ +
          ∑ m : Fin n, if m = γ ∨ m = β then 0 else k m * anRatTransform k γ x m := by
      have hsub : (∑ m : Fin n, if m = γ ∨ m = β then 0 else k m * anRatTransform k γ x m) =
          (∑ m : Fin n, if m = β then 0 else k m * anRatTransform k γ x m) -
            k γ * anRatTransform k γ x γ := by
        rw [sum_erase2_eq_sub (Ne.symm hβ) (fun m ↦ k m * anRatTransform k γ x m),
          sum_erase_eq_sub β (fun m ↦ k m * anRatTransform k γ x m)]; ring
      rw [hsub]; ring
    rw [hsplit, anRatMetric_apply, ite_r hβ, anRatMetric_apply, ite_l rfl]
    field_simp [hk γ]; ring

/-- Hessian identity for the type $A_n$ rational Legendre transform: on `anRatDomain γ`, the
second partial derivatives of `anRatLegendrePotential k γ` at `anRatTransform k γ x` match those
of `anRatPotential k` at `x` up to the constant Hessian shift `anRatHessianShift k γ`. -/
theorem anRatLegendrePotential_secondPartial_eq_anRatPotential {k : Fin n → ℂ} (hk : ∀ i, k i ≠ 0)
    (hK : anRatParamSum k + 1 ≠ 0) {γ : Fin n} {x : Fin n → ℂ} (hx : x ∈ anRatDomain γ)
    (α β : Fin n) :
    secondPartial α β (anRatLegendrePotential k γ) (anRatTransform k γ x) =
      secondPartial α β (anRatPotential k) x + anRatHessianShift k γ α β := by
  have hhx := anRatTransform_mapsTo hk hK γ hx
  by_cases hα : α = γ
  · rw [hα]; exact anRatLegendrePotential_secondPartial_gamma_case hk hK hx β
  · by_cases hβ : β = γ
    · rw [hβ, secondPartial_comm ((contDiffOn_anRatLegendrePotential k γ (m := 2)
          (anRatTransform k γ x) hhx).contDiffAt ((isOpen_anRatTargetDomain k γ).mem_nhds hhx))
          α γ,
        secondPartial_comm ((contDiffOn_anRatPotential k γ x hx).contDiffAt
          ((isOpen_anRatDomain γ).mem_nhds hx)) α γ,
        anRatHessianShift_symm k γ α γ]
      exact anRatLegendrePotential_secondPartial_gamma_case hk hK hx α
    · by_cases hαβ : α = β
      · rw [← hαβ]
        have hlem := anRatPotential_secondPartial_diag_ne hk hK hα hx
        dsimp only at hlem
        rw [show secondPartial α α (anRatPotential k) x + anRatHessianShift k γ α α =
            2 * Real.pi * Complex.I * k α * (∑ i : Fin n, if i < α ∧ i ≠ γ then k i else 0) +
              (2 * k α * (anRatParamSum k + 1) * anRatTransform k γ x γ +
                (2 * k α / k γ) * (k α - k γ) * (anRatParamSum k + 1) * anRatTransform k γ x α -
                (2 * k α ^ 2 / k γ) * ∑ i : Fin n, k i * anRatTransform k γ x i +
                2 * k α * Complex.log (1 - Complex.exp
                  (-((anRatParamSum k + 1) / k γ) * anRatTransform k γ x α)) +
                2 * k α * ∑ i : Fin n, if i = α ∨ i = γ then 0 else
                  k i * Complex.log (1 - Complex.exp
                    (-((anRatParamSum k + 1) / k γ) *
                      (anRatTransform k γ x α - anRatTransform k γ x i)))) from by
            linear_combination hlem]
        let hx_hat := anRatTransform k γ x
        let κ := (anRatParamSum k + 1) / k γ
        have hcoth2_comb :
            (∑ j : Fin n, if α < j ∧ j ≠ γ then k α * k j * κ * (hx_hat α - hx_hat j) +
              2 * k α * k j *
                Complex.log (1 - Complex.exp (-κ * (hx_hat α - hx_hat j))) else 0) +
            (∑ i : Fin n, if i < α ∧ i ≠ γ then k i * k α * κ * (hx_hat i - hx_hat α) +
              2 * k i * k α *
                Complex.log (1 - Complex.exp (-κ * (hx_hat i - hx_hat α))) else 0) =
            k α * κ * (anRatParamSum k - k α - k γ) * hx_hat α -
              k α * κ * ((∑ m : Fin n, k m * hx_hat m) - k α * hx_hat α - k γ * hx_hat γ) +
              2 * k α * (∑ m : Fin n, if m = α ∨ m = γ then 0 else
                k m * Complex.log (1 - Complex.exp (-κ * (hx_hat α - hx_hat m)))) +
              2 * Real.pi * Complex.I * k α *
                ∑ i : Fin n, if i < α ∧ i ≠ γ then k i else 0 := by
          have hflip : ∀ i : Fin n,
              (if i < α ∧ i ≠ γ then k i * k α * κ * (hx_hat i - hx_hat α) +
                2 * k i * k α *
                  Complex.log (1 - Complex.exp (-κ * (hx_hat i - hx_hat α))) else 0) =
              (if i < α ∧ i ≠ γ then k α * k i * κ * (hx_hat α - hx_hat i) +
                2 * k α * k i *
                  Complex.log (1 - Complex.exp (-κ * (hx_hat α - hx_hat i))) else 0) +
                2 * Real.pi * Complex.I * k α * (if i < α ∧ i ≠ γ then k i else 0) := fun i ↦ by
            by_cases hia : i < α ∧ i ≠ γ
            · rw [ite_l hia, ite_l hia, ite_l hia]
              have hfl := anRat_log_flip hk hK hx hia.1 hia.2 hα
              dsimp only at hfl; linear_combination 2 * k i * k α * hfl
            · rw [ite_r hia, ite_r hia, ite_r hia]; ring
          simp_rw [hflip, Finset.sum_add_distrib, ← Finset.mul_sum, ← add_assoc,
            ← Finset.sum_add_distrib]
          rw [Finset.sum_congr rfl fun m _ ↦ ite_lt_split2 _]
          have hsplit : (∑ m : Fin n, if m = α ∨ m = γ then 0 else
                k α * k m * κ * (hx_hat α - hx_hat m) +
                  2 * k α * k m * Complex.log (1 - Complex.exp (-κ * (hx_hat α - hx_hat m)))) =
              k α * κ * hx_hat α * (∑ m : Fin n, if m = α ∨ m = γ then 0 else k m) -
                k α * κ * (∑ m : Fin n, if m = α ∨ m = γ then 0 else k m * hx_hat m) +
                2 * k α * ∑ m : Fin n, if m = α ∨ m = γ then 0 else
                  k m * Complex.log (1 - Complex.exp (-κ * (hx_hat α - hx_hat m))) := by
            simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            by_cases hm : m = α ∨ m = γ
            · rw [ite_l hm, ite_l hm, ite_l hm, ite_l hm]; ring
            · rw [ite_r hm, ite_r hm, ite_r hm, ite_r hm]; ring
          rw [hsplit, sum_erase2_eq_sub hα k, sum_erase2_eq_sub hα (fun m ↦ k m * hx_hat m),
            ← anRatParamSum_def k]; ring
        have hpoly6_sum : (∑ j : Fin n, if j = α ∨ j = γ then 0 else
              2 * anRatPolyCoeff6 k γ α j * hx_hat j) =
            k α * (anRatParamSum k - 2 * k α + 1) / k γ *
              ((∑ m : Fin n, k m * hx_hat m) - k α * hx_hat α - k γ * hx_hat γ) := by
          rw [← sum_erase2_eq_sub hα (fun j ↦ k j * hx_hat j), Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : j = α ∨ j = γ
          · rw [ite_l hj, ite_l hj, mul_zero]
          · have hjα : α ≠ j := Ne.symm (fun h ↦ hj (Or.inl h))
            rw [ite_r hj, ite_r hj, anRatPolyCoeff6, anRatMetric_apply, ite_l rfl,
              anRatMetric_apply, ite_r hjα]
            field_simp [hk γ]; ring
        change secondPartial α α (anRatLegendrePotential k γ) hx_hat = _
        rw [anRatLegendrePotential_secondPartial_split hhx α α,
          secondPartial_poly1, ite_r (fun h ↦ hα h.1),
          secondPartial_poly2, ite_r (fun h ↦ hα h.1), ite_r hα, ite_r hα,
          secondPartial_poly3, ite_r (fun h ↦ hα h.1), ite_r hα, ite_r hα, ite_l rfl,
          secondPartial_poly4, ite_l rfl,
          secondPartial_poly5, ite_l ⟨rfl, hα⟩,
          secondPartial_poly6, ite_r (fun h ↦ h.elim hα hα), ite_l rfl,
          secondPartial_coth1 hk hK hhx, ite_l ⟨rfl, hα⟩,
          secondPartial_coth2 hk hK hhx, ite_r (fun h ↦ h.elim hα hα), ite_l rfl,
          hcoth2_comb, hpoly6_sum, anRatPolyCoeff5, anRatMetric_apply, ite_l rfl,
          anRatMetric_apply, ite_l rfl, anRatMetric_apply, ite_r hα]
        dsimp only [hx_hat, κ]; field_simp [hk α, hk γ, hK]; ring
      · have hlem := anRatPotential_secondPartial_offdiag_ne hk hK hα hβ hαβ hx
        dsimp only at hlem
        rw [show secondPartial α β (anRatPotential k) x + anRatHessianShift k γ α β =
            -(2 * k α * k β / k γ) * ∑ i : Fin n, k i * anRatTransform k γ x i -
              2 * k α * k β * Complex.log (1 - Complex.exp
                (-((anRatParamSum k + 1) / k γ) *
                  (anRatTransform k γ x α - anRatTransform k γ x β))) +
              2 * k α * k β * (anRatParamSum k + 1) / k γ * anRatTransform k γ x β -
              (if β < α then 2 * Real.pi * Complex.I * k α * k β else 0) from by
            linear_combination hlem]
        let hx_hat := anRatTransform k γ x
        let κ := (anRatParamSum k + 1) / k γ
        change secondPartial α β (anRatLegendrePotential k γ) hx_hat = _
        rw [anRatLegendrePotential_secondPartial_split hhx α β,
          secondPartial_poly1, ite_r (fun h ↦ hα h.1),
          secondPartial_poly2, ite_r (fun h ↦ hα h.1), ite_r hα, ite_r hβ,
          secondPartial_poly3, ite_r (fun h ↦ hα h.1), ite_r hα, ite_r hβ, ite_r hαβ,
          secondPartial_poly4, ite_r hαβ, sum_erase2_eq_sub hαβ (fun m ↦ k m * hx_hat m),
          secondPartial_poly5, ite_r (fun h ↦ hαβ h.1),
          secondPartial_poly6, ite_r (fun h ↦ h.elim hα hβ), ite_r hαβ,
          secondPartial_coth1 hk hK hhx, ite_r (fun h ↦ hαβ h.1),
          secondPartial_coth2 hk hK hhx, ite_r (fun h ↦ h.elim hα hβ), ite_r hαβ]
        rw [anRatPolyCoeff6, anRatPolyCoeff6, anRatMetric_apply, ite_l rfl,
          anRatMetric_apply, ite_r hαβ, anRatMetric_apply, ite_l rfl,
          anRatMetric_apply, ite_r (Ne.symm hαβ)]
        rcases lt_or_gt_of_ne hαβ with h1 | h2
        · rw [ite_l h1, ite_r (lt_asymm h1)]
          dsimp only [hx_hat, κ]; field_simp [hk γ]; ring
        · rw [ite_r (lt_asymm h2), ite_l h2]
          have hfl := anRat_log_flip hk hK hx h2 hβ hα
          dsimp only [hx_hat, κ] at hfl ⊢
          rw [eq_sub_of_add_eq hfl]
          field_simp [hk γ]; ring

/-- The dual prepotential `anRatLegendrePotential k γ` is the Legendre transform of
`anRatPotential k` under `anRatTransform k γ` modulo quadratic terms and coordinate shifts. -/
theorem isLegendreTransformModQuadOn_anRat {k : Fin n → ℂ} (hk : ∀ i, k i ≠ 0)
    (hK : anRatParamSum k + 1 ≠ 0) (γ : Fin n) :
    IsLegendreTransformModQuadOn γ (anRatMetric k) (anRatPotential k)
      (anRatLegendrePotential k γ) (anRatTransform k γ)
      (anRatDomain γ) (anRatTargetDomain k γ) := by
  refine (isLegendreTransformModQuadOn_def _ _ _ _ _ _ _).mpr
    ⟨isOpen_anRatDomain γ, isOpen_anRatTargetDomain k γ,
      contDiffOn_anRatPotential k γ, contDiffOn_anRatLegendrePotential k γ,
      isUnit_anRatMetric_det hk hK, anRatTransform_mapsTo hk hK γ,
      differentiableOn_anRatTransform k γ,
      fun _ hx ↦ isUnit_fderiv_anRatTransform_det hk hK hx,
      fun α ↦ anRatHessianShift k γ α γ, Matrix.of (anRatHessianShift k γ),
      fun _ hx α ↦ anRatMetric_mulVec_anRatTransform hk hK hx α,
      fun _ hx α β ↦ anRatLegendrePotential_secondPartial_eq_anRatPotential hk hK hx α β⟩

/-- WDVV invariance for the type $A_n$ rational Legendre transform: if `anRatPotential k`
satisfies the generalized WDVV equations on `anRatDomain γ`, then `anRatLegendrePotential k γ`
satisfies the generalized WDVV equations on `anRatTransform k γ '' anRatDomain γ`. -/
theorem satisfiesWDVVOn_anRatLegendrePotential_of_anRat {k : Fin n → ℂ} (hk : ∀ i, k i ≠ 0)
    (hK : anRatParamSum k + 1 ≠ 0) (γ : Fin n)
    (hWDVV : SatisfiesWDVVOn (anRatPotential k) (anRatMetric k) (anRatDomain γ)) :
    SatisfiesWDVVOn (anRatLegendrePotential k γ) (anRatMetric k)
      (anRatTransform k γ '' anRatDomain γ) :=
  satisfiesWDVVOn_of_isLegendreTransformModQuadOn (isLegendreTransformModQuadOn_anRat hk hK γ)
    (Set.surjOn_image _ _) hWDVV

end TypeARationalTransform

end Papers.arxiv_2407_20349
