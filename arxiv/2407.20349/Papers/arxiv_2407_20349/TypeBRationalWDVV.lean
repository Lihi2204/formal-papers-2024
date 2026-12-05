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

public import Papers.arxiv_2407_20349.TypeBRationalTransform

/-!
# Type $B_n$ Rational WDVV Equations

Unconditional verification of the generalized WDVV equations for the $B_n$-type rational
prepotential `bnRatPotential` (`\eqref{eqn: Bn rat sol}`) and its Legendre transform
`bnRatLegendrePotential` (`\eqref{eqn: Bn rat LT}`) in Section 3 of
Feigin--Kaminski--Strachan (`arXiv:2407.20349v1`):
* simplified third partial derivatives of `bnRatPotential` on `bnRatDomain γ`
  (`bnRatPotential_thirdPartial_distinct`, `bnRatPotential_thirdPartial_two_eq`,
  `bnRatPotential_thirdPartial_diag`);
* unconditional WDVV equations for `bnRatPotential` with respect to `bnRatMetric` on
  `bnRatDomain γ` (`satisfiesWDVVOn_bnRatPotential`);
* unconditional WDVV equations for `bnRatLegendrePotential` on
  `bnRatTransform k0 k γ '' bnRatDomain γ` (`satisfiesWDVVOn_bnRatLegendrePotential`).

## Main declarations

* `Papers.arxiv_2407_20349.bnRatPotential_thirdPartial_distinct`
* `Papers.arxiv_2407_20349.bnRatPotential_thirdPartial_two_eq`
* `Papers.arxiv_2407_20349.bnRatPotential_thirdPartial_diag`
* `Papers.arxiv_2407_20349.satisfiesWDVVOn_bnRatPotential`
* `Papers.arxiv_2407_20349.satisfiesWDVVOn_bnRatLegendrePotential`

## Source correspondence

Corresponds to `main.tex` Section 3:
`\eqref{eqn: Bn rat sol}`, `\eqref{eqn.Bnrat.invmet}`, and `\eqref{eqn: Bn rat LT}`
(lines 337--355, 491--503).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2407_20349

open Matrix Set

section BnRationalWDVV

variable {n : ℕ}

/-! ### Simplified Third Partial Derivatives of `bnRatPotential` -/

private lemma bnRatDomain_sq_sub_sq_ne_zero {γ : Fin n} {x : Fin n → ℂ}
    (hx : x ∈ bnRatDomain γ) {a b : Fin n} (hab : a ≠ b) :
    x a ^ 2 - x b ^ 2 ≠ 0 := by
  rw [show x a ^ 2 - x b ^ 2 = (x a + x b) * (x a - x b) by ring]
  exact mul_ne_zero (Complex.slitPlane_ne_zero (bnRatDomain_add_slit hx a b))
    (Complex.slitPlane_ne_zero (bnRatDomain_sub_slit hx hab))

private lemma bnRat_thirdPartial_comm_snd_thd (k0 : ℂ) (k : Fin n → ℂ) {γ : Fin n}
    {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ) (a b c : Fin n) :
    thirdPartial a b c (bnRatPotential k0 k) x =
      thirdPartial a c b (bnRatPotential k0 k) x :=
  thirdPartial_comm_snd_thd (contDiffOn_bnRatPotential (k0 := k0) (k := k) (γ := γ))
    (isOpen_bnRatDomain γ) hx a b c

private lemma bnRat_thirdPartial_comm_fst_thd (k0 : ℂ) (k : Fin n → ℂ) {γ : Fin n}
    {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ) (a b c : Fin n) :
    thirdPartial a b c (bnRatPotential k0 k) x =
      thirdPartial c b a (bnRatPotential k0 k) x :=
  thirdPartial_comm_fst_thd (contDiffOn_bnRatPotential (k0 := k0) (k := k) (γ := γ))
    (isOpen_bnRatDomain γ) hx a b c

/-- Third partial derivative of `bnRatPotential` vanishes whenever the three differentiation
indices are pairwise distinct. -/
theorem bnRatPotential_thirdPartial_distinct (k0 : ℂ) (k : Fin n → ℂ) {γ : Fin n}
    {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ) {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    thirdPartial a b c (bnRatPotential k0 k) x = 0 := by
  rw [bnRatPotential_thirdPartial_eq k0 k hx a b c]
  have h1 : (∑ i : Fin n, 2 * k i * (k0 + k i) *
      ((if a = i then 1 else 0) * (if b = i then 1 else 0) * (if c = i then 1 else 0) *
        (2 / x i))) = 0 := Finset.sum_eq_zero fun i _ ↦ by
    by_cases ha : a = i
    · by_cases hb : b = i
      · exact absurd (ha.trans hb.symm) hab
      · simp [ha, hb]
    · simp [ha]
  have h2 : (∑ i : Fin n, ∑ j : Fin n, if i < j then
      k i * k j *
        (((if a = i then 1 else 0) + (if a = j then 1 else 0)) *
          ((if b = i then 1 else 0) + (if b = j then 1 else 0)) *
          ((if c = i then 1 else 0) + (if c = j then 1 else 0)) * (2 / (x i + x j)) +
         ((if a = i then 1 else 0) - (if a = j then 1 else 0)) *
          ((if b = i then 1 else 0) - (if b = j then 1 else 0)) *
          ((if c = i then 1 else 0) - (if c = j then 1 else 0)) * (2 / (x i - x j)))
      else 0) = 0 := Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte]
      by_cases ha : a = i ∨ a = j
      · by_cases hb : b = i ∨ b = j
        · by_cases hc : c = i ∨ c = j
          · rcases ha with rfl | rfl <;> rcases hb with hbi | hbj <;>
              rcases hc with hci | hcj <;>
              first | exact absurd hbi.symm hab | exact absurd hbj.symm hab |
                      exact absurd hci.symm hac | exact absurd hcj.symm hac |
                      exact absurd (hbi.trans hci.symm) hbc |
                      exact absurd (hbj.trans hcj.symm) hbc
          · push Not at hc; simp [hc.1, hc.2]
        · push Not at hb; simp [hb.1, hb.2]
      · push Not at ha; simp [ha.1, ha.2]
    · simp [hij]
  rw [h1, h2, add_zero]

/-- Third partial derivative $\partial_a^2 \partial_c F(x)$ of `bnRatPotential` for $a \neq c$ on
`bnRatDomain γ`. -/
theorem bnRatPotential_thirdPartial_two_eq (k0 : ℂ) (k : Fin n → ℂ) {γ : Fin n}
    {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ) {a c : Fin n} (hac : a ≠ c) :
    thirdPartial a a c (bnRatPotential k0 k) x =
      -4 * k a * k c * x c / (x a ^ 2 - x c ^ 2) := by
  rw [bnRatPotential_thirdPartial_eq k0 k hx a a c]
  have h1 : (∑ i : Fin n, 2 * k i * (k0 + k i) *
      ((if a = i then 1 else 0) * (if a = i then 1 else 0) * (if c = i then 1 else 0) *
        (2 / x i))) = 0 := Finset.sum_eq_zero fun i _ ↦ by
    by_cases ha : a = i
    · by_cases hc : c = i
      · exact absurd (ha.trans hc.symm) hac
      · simp [ha, hc]
    · simp [ha]
  rw [h1, zero_add]
  have had : x a + x c ≠ 0 := Complex.slitPlane_ne_zero (bnRatDomain_add_slit hx a c)
  have hsb : x a - x c ≠ 0 := Complex.slitPlane_ne_zero (bnRatDomain_sub_slit hx hac)
  have hsq : x a ^ 2 - x c ^ 2 ≠ 0 := bnRatDomain_sq_sub_sq_ne_zero hx hac
  rcases lt_or_gt_of_ne hac with hlt | hgt
  · have hterm : ∀ i j : Fin n,
        (if i < j then
          k i * k j *
            (((if a = i then 1 else 0) + (if a = j then 1 else 0)) *
              ((if a = i then 1 else 0) + (if a = j then 1 else 0)) *
              ((if c = i then 1 else 0) + (if c = j then 1 else 0)) * (2 / (x i + x j)) +
             ((if a = i then 1 else 0) - (if a = j then 1 else 0)) *
              ((if a = i then 1 else 0) - (if a = j then 1 else 0)) *
              ((if c = i then 1 else 0) - (if c = j then 1 else 0)) * (2 / (x i - x j)))
        else 0) =
        if i = a then if j = c then -4 * k a * k c * x c / (x a ^ 2 - x c ^ 2) else 0
        else 0 := fun i j ↦ by
      by_cases hi : i = a
      · rw [hi]
        by_cases hj : j = c
        · rw [hj]
          simp only [hlt, ↓reduceIte, hac, hac.symm]
          field_simp [had, hsb, hsq]
          ring
        · simp only [hj, ↓reduceIte]
          by_cases hij : a < j
          · simp only [hij, ↓reduceIte, Ne.symm hj, Ne.symm hac]
            ring
          · simp [hij]
      · simp only [hi, ↓reduceIte]
        by_cases hij : i < j
        · simp only [hij, ↓reduceIte]
          by_cases hja : j = a
          · rw [hja]
            have hci : c ≠ i := fun h ↦ by
              have hlt' : i < a := hja ▸ hij
              exact absurd (lt_trans hlt (h.symm ▸ hlt')) (lt_irrefl _)
            simp [hci, hac.symm, Ne.symm hi]
          · simp [Ne.symm hi, Ne.symm hja]
        · simp [hij]
    simp_rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm i j]
    simp
  · have had' : x c + x a ≠ 0 := Complex.slitPlane_ne_zero (bnRatDomain_add_slit hx c a)
    have hsb' : x c - x a ≠ 0 := Complex.slitPlane_ne_zero (bnRatDomain_sub_slit hx hac.symm)
    have hterm : ∀ i j : Fin n,
        (if i < j then
          k i * k j *
            (((if a = i then 1 else 0) + (if a = j then 1 else 0)) *
              ((if a = i then 1 else 0) + (if a = j then 1 else 0)) *
              ((if c = i then 1 else 0) + (if c = j then 1 else 0)) * (2 / (x i + x j)) +
             ((if a = i then 1 else 0) - (if a = j then 1 else 0)) *
              ((if a = i then 1 else 0) - (if a = j then 1 else 0)) *
              ((if c = i then 1 else 0) - (if c = j then 1 else 0)) * (2 / (x i - x j)))
        else 0) =
        if i = c then if j = a then -4 * k a * k c * x c / (x a ^ 2 - x c ^ 2) else 0
        else 0 := fun i j ↦ by
      by_cases hi : i = c
      · rw [hi]
        by_cases hj : j = a
        · rw [hj]
          simp only [hgt, ↓reduceIte, hac, hac.symm]
          field_simp [had', hsb', hsq]
          ring
        · simp only [hj, ↓reduceIte]
          by_cases hij : c < j
          · simp only [hij, ↓reduceIte, Ne.symm hj, hac]
            ring
          · simp [hij]
      · simp only [hi, ↓reduceIte]
        by_cases hij : i < j
        · simp only [hij, ↓reduceIte]
          by_cases hjc : j = c
          · rw [hjc]
            have hai : a ≠ i := fun h ↦ by
              have hlt' : i < c := hjc ▸ hij
              exact absurd (lt_trans hgt (h.symm ▸ hlt')) (lt_irrefl _)
            simp [hai, hac, Ne.symm hi]
          · simp [Ne.symm hi, Ne.symm hjc]
        · simp [hij]
    simp_rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm i j]
    simp

/-- Diagonal third partial derivative $\partial_a^3 F(x)$ of `bnRatPotential` on
`bnRatDomain γ`. -/
theorem bnRatPotential_thirdPartial_diag (k0 : ℂ) (k : Fin n → ℂ) {γ : Fin n}
    {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ) (a : Fin n) :
    thirdPartial a a a (bnRatPotential k0 k) x =
      4 * k a * (k0 + k a) / x a +
        ∑ q : Fin n, if q = a then 0 else 4 * k a * k q * x a / (x a ^ 2 - x q ^ 2) := by
  rw [bnRatPotential_thirdPartial_eq k0 k hx a a a]
  have h1 : (∑ i : Fin n, 2 * k i * (k0 + k i) *
      ((if a = i then 1 else 0) * (if a = i then 1 else 0) * (if a = i then 1 else 0) *
        (2 / x i))) = 4 * k a * (k0 + k a) / x a := by
    have hterm1 : ∀ i : Fin n,
        2 * k i * (k0 + k i) *
          ((if a = i then 1 else 0) * (if a = i then 1 else 0) * (if a = i then 1 else 0) *
            (2 / x i)) =
        if i = a then 4 * k a * (k0 + k a) / x a else 0 := fun i ↦ by
      by_cases hi : i = a
      · rw [hi]; simp; ring
      · simp [hi, Ne.symm hi]
    simp_rw [hterm1]
    simp
  have h2 : (∑ i : Fin n, ∑ j : Fin n, if i < j then
      k i * k j *
        (((if a = i then 1 else 0) + (if a = j then 1 else 0)) *
          ((if a = i then 1 else 0) + (if a = j then 1 else 0)) *
          ((if a = i then 1 else 0) + (if a = j then 1 else 0)) * (2 / (x i + x j)) +
         ((if a = i then 1 else 0) - (if a = j then 1 else 0)) *
          ((if a = i then 1 else 0) - (if a = j then 1 else 0)) *
          ((if a = i then 1 else 0) - (if a = j then 1 else 0)) * (2 / (x i - x j)))
      else 0) =
      ∑ q : Fin n, if q = a then 0 else 4 * k a * k q * x a / (x a ^ 2 - x q ^ 2) := by
    have hsplit : ∀ i j : Fin n,
        (if i < j then
          k i * k j *
            (((if a = i then 1 else 0) + (if a = j then 1 else 0)) *
              ((if a = i then 1 else 0) + (if a = j then 1 else 0)) *
              ((if a = i then 1 else 0) + (if a = j then 1 else 0)) * (2 / (x i + x j)) +
             ((if a = i then 1 else 0) - (if a = j then 1 else 0)) *
              ((if a = i then 1 else 0) - (if a = j then 1 else 0)) *
              ((if a = i then 1 else 0) - (if a = j then 1 else 0)) * (2 / (x i - x j)))
        else 0) =
        (if i = a then (if a < j then 4 * k a * k j * x a / (x a ^ 2 - x j ^ 2) else 0)
          else 0) +
        (if j = a then (if i < a then 4 * k a * k i * x a / (x a ^ 2 - x i ^ 2) else 0)
          else 0) := fun i j ↦ by
      by_cases hij : i < j
      · by_cases hi : i = a <;> by_cases hj : j = a
        · exact absurd (hi ▸ hj ▸ hij) (lt_irrefl _)
        · rw [hi]
          have hlt : a < j := hi ▸ hij
          have had := Complex.slitPlane_ne_zero (bnRatDomain_add_slit hx a j)
          have hsb := Complex.slitPlane_ne_zero (bnRatDomain_sub_slit hx hlt.ne)
          have hsq := bnRatDomain_sq_sub_sq_ne_zero hx hlt.ne
          simp only [hlt, hj, Ne.symm hj, ↓reduceIte, add_zero]
          field_simp [had, hsb, hsq]
          ring
        · rw [hj]
          have hlt : i < a := hj ▸ hij
          have had := Complex.slitPlane_ne_zero (bnRatDomain_add_slit hx i a)
          have hsb := Complex.slitPlane_ne_zero (bnRatDomain_sub_slit hx hlt.ne)
          have hsq := bnRatDomain_sq_sub_sq_ne_zero hx hlt.ne'
          simp only [hlt, hi, Ne.symm hi, ↓reduceIte, zero_add]
          field_simp [had, hsb, hsq]
          ring
        · simp [hij, hi, hj, Ne.symm hi, Ne.symm hj]
      · by_cases hi : i = a <;> by_cases hj : j = a
        · simp [hi, hj]
        · have hna : ¬a < j := hi ▸ hij
          simp [hi, hj, hna]
        · have hna : ¬i < a := hj ▸ hij
          simp [hi, hj, hna]
        · simp [hij, hi, hj]
    simp_rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hsplit i j,
      Finset.sum_add_distrib]
    have hl : (∑ i : Fin n, ∑ j : Fin n,
        if i = a then (if a < j then 4 * k a * k j * x a / (x a ^ 2 - x j ^ 2) else 0)
        else 0) =
        ∑ q : Fin n, if a < q then 4 * k a * k q * x a / (x a ^ 2 - x q ^ 2) else 0 := by
      simp
    have hr : (∑ i : Fin n, ∑ j : Fin n,
        if j = a then (if i < a then 4 * k a * k i * x a / (x a ^ 2 - x i ^ 2) else 0)
        else 0) =
        ∑ q : Fin n, if q < a then 4 * k a * k q * x a / (x a ^ 2 - x q ^ 2) else 0 := by
      rw [Finset.sum_comm]
      simp
    rw [hl, hr, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rcases lt_trichotomy q a with hlt | rfl | hgt
    · simp [hlt, hlt.ne, hlt.not_gt]
    · simp
    · simp [hgt, hgt.ne', hgt.not_gt]
  rw [h1, h2]

/-! ### Unconditional WDVV Equations for `bnRatPotential` and `bnRatLegendrePotential` -/

private noncomputable def bnRatWdvvSum (k0 : ℂ) (k : Fin n → ℂ) (x : Fin n → ℂ)
    (i j r s : Fin n) : ℂ :=
  ∑ m : Fin n, (1 / k m) *
    (thirdPartial i r m (bnRatPotential k0 k) x *
        thirdPartial j m s (bnRatPotential k0 k) x -
      thirdPartial j r m (bnRatPotential k0 k) x *
        thirdPartial i m s (bnRatPotential k0 k) x)

private lemma bnRat_FBF_antisymm_entry {k0 : ℂ} {k : Fin n → ℂ} (hk : ∀ i, k i ≠ 0)
    (hK : bnRatParamSum k0 k ≠ 0) (x : Fin n → ℂ) (i j r s : Fin n) :
    (thirdDerivMatrix (bnRatPotential k0 k) i x * (bnRatMetric k0 k)⁻¹ *
        thirdDerivMatrix (bnRatPotential k0 k) j x) r s -
      (thirdDerivMatrix (bnRatPotential k0 k) j x * (bnRatMetric k0 k)⁻¹ *
        thirdDerivMatrix (bnRatPotential k0 k) i x) r s =
      (1 / (4 * bnRatParamSum k0 k)) * bnRatWdvvSum k0 k x i j r s := by
  rw [bnRatMetric_inv_eq hk hK]
  have hprod : ∀ u v : Fin n,
      (thirdDerivMatrix (bnRatPotential k0 k) u x * bnRatInvMetric k0 k *
        thirdDerivMatrix (bnRatPotential k0 k) v x) r s =
      ∑ m : Fin n, (1 / (4 * k m * bnRatParamSum k0 k)) *
        (thirdPartial u r m (bnRatPotential k0 k) x *
          thirdPartial v m s (bnRatPotential k0 k) x) := fun u v ↦ by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Matrix.mul_apply]
    simp only [bnRatInvMetric_apply, thirdDerivMatrix_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  rw [hprod i j, hprod j i, ← Finset.sum_sub_distrib, bnRatWdvvSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hkm : k m ≠ 0 := hk m
  field_simp [hkm, hK]

private lemma bnRatWdvvSum_swap_ij (k0 : ℂ) (k : Fin n → ℂ) (x : Fin n → ℂ)
    (i j r s : Fin n) :
    bnRatWdvvSum k0 k x j i r s = -bnRatWdvvSum k0 k x i j r s := by
  simp only [bnRatWdvvSum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ by ring

private lemma bnRatWdvvSum_swap_rs (k0 : ℂ) (k : Fin n → ℂ) {γ : Fin n}
    {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ) (i j r s : Fin n) :
    bnRatWdvvSum k0 k x i j s r = -bnRatWdvvSum k0 k x i j r s := by
  simp only [bnRatWdvvSum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [bnRat_thirdPartial_comm_snd_thd k0 k hx i s m,
    bnRat_thirdPartial_comm_snd_thd k0 k hx j m r,
    bnRat_thirdPartial_comm_snd_thd k0 k hx j s m,
    bnRat_thirdPartial_comm_snd_thd k0 k hx i m r]
  ring

private lemma bnRatWdvvSum_diag_rs (k0 : ℂ) (k : Fin n → ℂ) {γ : Fin n}
    {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ) (i j r : Fin n) :
    bnRatWdvvSum k0 k x i j r r = 0 := by
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [bnRat_thirdPartial_comm_snd_thd k0 k hx i r m,
    bnRat_thirdPartial_comm_snd_thd k0 k hx j r m]
  ring

private lemma bnRatWdvvSum_disjoint (k0 : ℂ) (k : Fin n → ℂ) {γ : Fin n}
    {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ) {i j r s : Fin n}
    (hij : i ≠ j) (hrs : r ≠ s) (hri : r ≠ i) (hrj : r ≠ j)
    (hsi : s ≠ i) (hsj : s ≠ j) :
    bnRatWdvvSum k0 k x i j r s = 0 := by
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  have hp1 : thirdPartial i r m (bnRatPotential k0 k) x *
      thirdPartial j m s (bnRatPotential k0 k) x = 0 := by
    by_cases hmi : m = i
    · subst hmi
      rw [bnRatPotential_thirdPartial_distinct k0 k hx hij.symm hsj.symm hsi.symm, mul_zero]
    · by_cases hmr : m = r
      · subst hmr
        rw [bnRatPotential_thirdPartial_distinct k0 k hx hrj.symm hsj.symm hrs, mul_zero]
      · rw [bnRatPotential_thirdPartial_distinct k0 k hx hri.symm (Ne.symm hmi) (Ne.symm hmr),
          zero_mul]
  have hp2 : thirdPartial j r m (bnRatPotential k0 k) x *
      thirdPartial i m s (bnRatPotential k0 k) x = 0 := by
    by_cases hmj : m = j
    · subst hmj
      rw [bnRatPotential_thirdPartial_distinct k0 k hx hij hsi.symm hsj.symm, mul_zero]
    · by_cases hmr : m = r
      · subst hmr
        rw [bnRatPotential_thirdPartial_distinct k0 k hx hri.symm hsi.symm hrs, mul_zero]
      · rw [bnRatPotential_thirdPartial_distinct k0 k hx hrj.symm (Ne.symm hmj) (Ne.symm hmr),
          zero_mul]
  rw [hp1, hp2, sub_zero, mul_zero]

private lemma sum_split_two {i j : Fin n} (hij : i ≠ j) (f : Fin n → ℂ) :
    (∑ m : Fin n, f m) = f i + f j + ∑ m : Fin n, if m = i ∨ m = j then 0 else f m := by
  have h : ∀ m : Fin n, f m =
      (if m = i then f i else 0) + (if m = j then f j else 0) +
        if m = i ∨ m = j then 0 else f m := fun m ↦ by
    by_cases hmi : m = i
    · rw [hmi]; simp [hij]
    · by_cases hmj : m = j
      · rw [hmj]; simp [hij.symm]
      · simp [hmi, hmj]
  rw [Finset.sum_congr rfl fun m _ ↦ h m, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma sum_ne_split_one {i j : Fin n} (hij : i ≠ j) (g : Fin n → ℂ) :
    (∑ q : Fin n, if q = i then 0 else g q) =
      g j + ∑ q : Fin n, if q = i ∨ q = j then 0 else g q := by
  have h : ∀ q : Fin n, (if q = i then (0 : ℂ) else g q) =
      (if q = j then g j else 0) + (if q = i ∨ q = j then 0 else g q) := fun q ↦ by
    by_cases hqi : q = i
    · rw [hqi]; simp [hij]
    · by_cases hqj : q = j
      · rw [hqj]; simp [hij.symm]
      · simp [hqi, hqj]
  rw [Finset.sum_congr rfl fun q _ ↦ h q, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma bnRatWdvvSum_diag_pair {k0 : ℂ} {k : Fin n → ℂ} (hk : ∀ m, k m ≠ 0)
    {γ : Fin n} {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ) {i j : Fin n} (hij : i ≠ j) :
    bnRatWdvvSum k0 k x i j i j = 0 := by
  rw [bnRatWdvvSum, sum_split_two hij]
  have hmid : ∀ m : Fin n,
      (if m = i ∨ m = j then (0 : ℂ) else
        (1 / k m) * (thirdPartial i i m (bnRatPotential k0 k) x *
            thirdPartial j m j (bnRatPotential k0 k) x -
          thirdPartial j i m (bnRatPotential k0 k) x *
            thirdPartial i m j (bnRatPotential k0 k) x)) =
      if m = i ∨ m = j then 0 else
        (1 / k m) * (thirdPartial i i m (bnRatPotential k0 k) x *
          thirdPartial j j m (bnRatPotential k0 k) x) := fun m ↦ by
    by_cases hm : m = i ∨ m = j
    · simp [hm]
    · push Not at hm
      simp only [hm.1, hm.2, or_self, ↓reduceIte]
      rw [bnRatPotential_thirdPartial_distinct k0 k hx hij.symm hm.2.symm hm.1.symm, zero_mul,
        sub_zero, bnRat_thirdPartial_comm_snd_thd k0 k hx j m j]
  simp_rw [hmid]
  have hterm_i :
      (1 / k i) * (thirdPartial i i i (bnRatPotential k0 k) x *
          thirdPartial j i j (bnRatPotential k0 k) x -
        thirdPartial j i i (bnRatPotential k0 k) x *
          thirdPartial i i j (bnRatPotential k0 k) x) =
      (1 / k i) *
          ((4 * k i * (k0 + k i) / x i + 4 * k i * k j * x i / (x i ^ 2 - x j ^ 2)) *
            (-4 * k j * k i * x i / (x j ^ 2 - x i ^ 2)) -
            (-4 * k i * k j * x j / (x i ^ 2 - x j ^ 2)) ^ 2) +
        ∑ q : Fin n, if q = i ∨ q = j then 0 else
          (1 / k i) * (4 * k i * k q * x i / (x i ^ 2 - x q ^ 2)) *
            (-4 * k j * k i * x i / (x j ^ 2 - x i ^ 2)) := by
    rw [bnRat_thirdPartial_comm_snd_thd k0 k hx j i j,
      bnRat_thirdPartial_comm_fst_thd k0 k hx j i i,
      bnRatPotential_thirdPartial_diag k0 k hx i,
      bnRatPotential_thirdPartial_two_eq k0 k hx hij.symm,
      bnRatPotential_thirdPartial_two_eq k0 k hx hij,
      sum_ne_split_one hij]
    set S_i : ℂ := ∑ q : Fin n, if q = i ∨ q = j then 0 else
      4 * k i * k q * x i / (x i ^ 2 - x q ^ 2)
    have hmul :
        (1 / k i) * ((4 * k i * (k0 + k i) / x i +
            (4 * k i * k j * x i / (x i ^ 2 - x j ^ 2) + S_i)) *
            (-4 * k j * k i * x i / (x j ^ 2 - x i ^ 2)) -
            (-4 * k i * k j * x j / (x i ^ 2 - x j ^ 2)) *
              (-4 * k i * k j * x j / (x i ^ 2 - x j ^ 2))) =
        (1 / k i) *
            ((4 * k i * (k0 + k i) / x i + 4 * k i * k j * x i / (x i ^ 2 - x j ^ 2)) *
              (-4 * k j * k i * x i / (x j ^ 2 - x i ^ 2)) -
              (-4 * k i * k j * x j / (x i ^ 2 - x j ^ 2)) ^ 2) +
          S_i * ((1 / k i) * (-4 * k j * k i * x i / (x j ^ 2 - x i ^ 2))) := by
      ring
    rw [hmul]
    congr 1
    dsimp only [S_i]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hq : q = i ∨ q = j
    · simp [hq]
    · simp only [hq, ↓reduceIte]; ring
  have hterm_j :
      (1 / k j) * (thirdPartial i i j (bnRatPotential k0 k) x *
          thirdPartial j j j (bnRatPotential k0 k) x -
        thirdPartial j i j (bnRatPotential k0 k) x *
          thirdPartial i j j (bnRatPotential k0 k) x) =
      (1 / k j) *
          ((-4 * k i * k j * x j / (x i ^ 2 - x j ^ 2)) *
            (4 * k j * (k0 + k j) / x j + 4 * k j * k i * x j / (x j ^ 2 - x i ^ 2)) -
            (-4 * k j * k i * x i / (x j ^ 2 - x i ^ 2)) ^ 2) +
        ∑ q : Fin n, if q = i ∨ q = j then 0 else
          (1 / k j) * (-4 * k i * k j * x j / (x i ^ 2 - x j ^ 2)) *
            (4 * k j * k q * x j / (x j ^ 2 - x q ^ 2)) := by
    rw [bnRat_thirdPartial_comm_snd_thd k0 k hx j i j,
      bnRat_thirdPartial_comm_fst_thd k0 k hx i j j,
      bnRatPotential_thirdPartial_diag k0 k hx j,
      bnRatPotential_thirdPartial_two_eq k0 k hx hij,
      bnRatPotential_thirdPartial_two_eq k0 k hx hij.symm,
      sum_ne_split_one hij.symm]
    set S_j : ℂ := ∑ q : Fin n, if q = j ∨ q = i then 0 else
      4 * k j * k q * x j / (x j ^ 2 - x q ^ 2)
    have hmul :
        (1 / k j) * ((-4 * k i * k j * x j / (x i ^ 2 - x j ^ 2)) *
            (4 * k j * (k0 + k j) / x j +
              (4 * k j * k i * x j / (x j ^ 2 - x i ^ 2) + S_j)) -
            (-4 * k j * k i * x i / (x j ^ 2 - x i ^ 2)) *
              (-4 * k j * k i * x i / (x j ^ 2 - x i ^ 2))) =
        (1 / k j) *
            ((-4 * k i * k j * x j / (x i ^ 2 - x j ^ 2)) *
              (4 * k j * (k0 + k j) / x j + 4 * k j * k i * x j / (x j ^ 2 - x i ^ 2)) -
              (-4 * k j * k i * x i / (x j ^ 2 - x i ^ 2)) ^ 2) +
          S_j * ((1 / k j) * (-4 * k i * k j * x j / (x i ^ 2 - x j ^ 2))) := by
      ring
    rw [hmul]
    congr 1
    dsimp only [S_j]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hq : q = i ∨ q = j
    · rcases hq with rfl | rfl <;> simp
    · push Not at hq; simp only [hq.1, hq.2, or_self, ↓reduceIte]; ring
  have hconst :
      (1 / k i) *
          ((4 * k i * (k0 + k i) / x i + 4 * k i * k j * x i / (x i ^ 2 - x j ^ 2)) *
            (-4 * k j * k i * x i / (x j ^ 2 - x i ^ 2)) -
            (-4 * k i * k j * x j / (x i ^ 2 - x j ^ 2)) ^ 2) +
        (1 / k j) *
          ((-4 * k i * k j * x j / (x i ^ 2 - x j ^ 2)) *
            (4 * k j * (k0 + k j) / x j + 4 * k j * k i * x j / (x j ^ 2 - x i ^ 2)) -
            (-4 * k j * k i * x i / (x j ^ 2 - x i ^ 2)) ^ 2) = 0 := by
    set ki := k i
    set kj := k j
    set xi := x i
    set xj := x j
    set dij := xi ^ 2 - xj ^ 2
    set dji := xj ^ 2 - xi ^ 2
    have hki : ki ≠ 0 := hk i
    have hkj : kj ≠ 0 := hk j
    have hxi : xi ≠ 0 := Complex.slitPlane_ne_zero (bnRatDomain_slit hx i)
    have hxj : xj ≠ 0 := Complex.slitPlane_ne_zero (bnRatDomain_slit hx j)
    have hdij : dij ≠ 0 := bnRatDomain_sq_sub_sq_ne_zero hx hij
    have hdji : dji ≠ 0 := bnRatDomain_sq_sub_sq_ne_zero hx hij.symm
    field_simp [hki, hkj, hxi, hxj, hdij, hdji]
    dsimp only [dij, dji]
    ring
  have hqsum :
      (∑ q : Fin n, if q = i ∨ q = j then 0 else
          (1 / k i) * (4 * k i * k q * x i / (x i ^ 2 - x q ^ 2)) *
            (-4 * k j * k i * x i / (x j ^ 2 - x i ^ 2))) +
        (∑ q : Fin n, if q = i ∨ q = j then 0 else
          (1 / k j) * (-4 * k i * k j * x j / (x i ^ 2 - x j ^ 2)) *
            (4 * k j * k q * x j / (x j ^ 2 - x q ^ 2))) +
        (∑ q : Fin n, if q = i ∨ q = j then 0 else
          (1 / k q) * (thirdPartial i i q (bnRatPotential k0 k) x *
            thirdPartial j j q (bnRatPotential k0 k) x)) = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    by_cases hq : q = i ∨ q = j
    · simp [hq]
    · push Not at hq
      simp only [hq.1, hq.2, or_self, ↓reduceIte]
      rw [bnRatPotential_thirdPartial_two_eq k0 k hx (Ne.symm hq.1),
        bnRatPotential_thirdPartial_two_eq k0 k hx (Ne.symm hq.2)]
      set ki := k i
      set kj := k j
      set kq := k q
      set dij := x i ^ 2 - x j ^ 2
      set dji := x j ^ 2 - x i ^ 2
      set diq := x i ^ 2 - x q ^ 2
      set djq := x j ^ 2 - x q ^ 2
      have hki : ki ≠ 0 := hk i
      have hkj : kj ≠ 0 := hk j
      have hkq : kq ≠ 0 := hk q
      have hdij : dij ≠ 0 := bnRatDomain_sq_sub_sq_ne_zero hx hij
      have hdji : dji ≠ 0 := bnRatDomain_sq_sub_sq_ne_zero hx hij.symm
      have hdiq : diq ≠ 0 := bnRatDomain_sq_sub_sq_ne_zero hx (Ne.symm hq.1)
      have hdjq : djq ≠ 0 := bnRatDomain_sq_sub_sq_ne_zero hx (Ne.symm hq.2)
      field_simp [hki, hkj, hkq, hdij, hdji, hdiq, hdjq]
      dsimp only [dij, dji, diq, djq]
      ring
  rw [hterm_i, hterm_j]
  linear_combination hconst + hqsum

private lemma bnRatWdvvSum_one_shared {k0 : ℂ} {k : Fin n → ℂ} (hk : ∀ m, k m ≠ 0)
    {γ : Fin n} {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ) {i j s : Fin n}
    (hij : i ≠ j) (hsi : s ≠ i) (hsj : s ≠ j) :
    bnRatWdvvSum k0 k x i j i s = 0 := by
  have hterm : ∀ m : Fin n,
      (1 / k m) * (thirdPartial i i m (bnRatPotential k0 k) x *
          thirdPartial j m s (bnRatPotential k0 k) x -
        thirdPartial j i m (bnRatPotential k0 k) x *
          thirdPartial i m s (bnRatPotential k0 k) x) =
      (if m = i then
          -(1 / k i) * (thirdPartial i i j (bnRatPotential k0 k) x *
            thirdPartial i i s (bnRatPotential k0 k) x) else 0) +
        (if m = j then
          (1 / k j) * (thirdPartial i i j (bnRatPotential k0 k) x *
            thirdPartial j j s (bnRatPotential k0 k) x) else 0) +
        (if m = s then
          (1 / k s) * (thirdPartial i i s (bnRatPotential k0 k) x *
            thirdPartial s s j (bnRatPotential k0 k) x) else 0) := fun m ↦ by
    by_cases hmi : m = i
    · rw [hmi]
      simp only [hij, hsi.symm, ↓reduceIte, add_zero]
      rw [bnRatPotential_thirdPartial_distinct k0 k hx hij.symm hsj.symm hsi.symm,
        bnRat_thirdPartial_comm_fst_thd k0 k hx j i i, mul_zero, zero_sub]
      ring
    · by_cases hmj : m = j
      · rw [hmj]
        simp only [hij.symm, hsj.symm, ↓reduceIte, add_zero, zero_add]
        rw [bnRatPotential_thirdPartial_distinct k0 k hx hij hsi.symm hsj.symm, mul_zero,
          sub_zero]
      · by_cases hms : m = s
        · rw [hms]
          simp only [hsi, hsj, ↓reduceIte, zero_add]
          rw [bnRatPotential_thirdPartial_distinct k0 k hx hij.symm hsj.symm hsi.symm, zero_mul,
            sub_zero, bnRat_thirdPartial_comm_fst_thd k0 k hx j s s]
        · simp only [hmi, hmj, hms, ↓reduceIte, add_zero]
          rw [bnRatPotential_thirdPartial_distinct k0 k hx (Ne.symm hmj) hsj.symm hms,
            bnRatPotential_thirdPartial_distinct k0 k hx hij.symm (Ne.symm hmj) (Ne.symm hmi),
            mul_zero, zero_mul, sub_zero, mul_zero]
  rw [bnRatWdvvSum, Finset.sum_congr rfl fun m _ ↦ hterm m, Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [bnRatPotential_thirdPartial_two_eq k0 k hx hij,
    bnRatPotential_thirdPartial_two_eq k0 k hx hsi.symm,
    bnRatPotential_thirdPartial_two_eq k0 k hx hsj.symm,
    bnRatPotential_thirdPartial_two_eq k0 k hx hsj]
  set ki := k i
  set kj := k j
  set ks := k s
  set dij := x i ^ 2 - x j ^ 2
  set dis := x i ^ 2 - x s ^ 2
  set djs := x j ^ 2 - x s ^ 2
  set dsj := x s ^ 2 - x j ^ 2
  have hki : ki ≠ 0 := hk i
  have hkj : kj ≠ 0 := hk j
  have hks : ks ≠ 0 := hk s
  have hdij : dij ≠ 0 := bnRatDomain_sq_sub_sq_ne_zero hx hij
  have hdis : dis ≠ 0 := bnRatDomain_sq_sub_sq_ne_zero hx hsi.symm
  have hdjs : djs ≠ 0 := bnRatDomain_sq_sub_sq_ne_zero hx hsj.symm
  have hdsj : dsj ≠ 0 := bnRatDomain_sq_sub_sq_ne_zero hx hsj
  field_simp [hki, hkj, hks, hdij, hdis, hdjs, hdsj]
  dsimp only [dij, dis, djs, dsj]
  ring

private lemma bnRatWdvvSum_eq_zero {k0 : ℂ} {k : Fin n → ℂ} (hk : ∀ m, k m ≠ 0)
    {γ : Fin n} {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ) (i j r s : Fin n) :
    bnRatWdvvSum k0 k x i j r s = 0 := by
  by_cases hij : i = j
  · subst hij
    simp only [bnRatWdvvSum, sub_self, mul_zero, Finset.sum_const_zero]
  · by_cases hrs : r = s
    · subst hrs; exact bnRatWdvvSum_diag_rs k0 k hx i j r
    · by_cases hri : r = i
      · subst hri
        by_cases hsj : s = j
        · subst hsj; exact bnRatWdvvSum_diag_pair hk hx hij
        · exact bnRatWdvvSum_one_shared hk hx hij (Ne.symm hrs) hsj
      · by_cases hrj : r = j
        · subst hrj
          by_cases hsi : s = i
          · subst hsi
            rw [← neg_eq_zero, ← bnRatWdvvSum_swap_rs k0 k hx]
            exact bnRatWdvvSum_diag_pair hk hx hij
          · rw [← neg_eq_zero, ← bnRatWdvvSum_swap_ij]
            exact bnRatWdvvSum_one_shared hk hx (Ne.symm hij) (Ne.symm hrs) hsi
        · by_cases hsi : s = i
          · subst hsi
            rw [← neg_eq_zero, ← bnRatWdvvSum_swap_rs k0 k hx]
            exact bnRatWdvvSum_one_shared hk hx hij hri hrj
          · by_cases hsj : s = j
            · subst hsj
              rw [← neg_eq_zero, ← bnRatWdvvSum_swap_ij,
                ← neg_eq_zero, ← bnRatWdvvSum_swap_rs k0 k hx]
              exact bnRatWdvvSum_one_shared hk hx (Ne.symm hij) hrj hri
            · exact bnRatWdvvSum_disjoint k0 k hx hij hrs hri hrj hsi hsj

/-- Unconditional generalized WDVV equations for `bnRatPotential k0 k` with respect to
`bnRatMetric k0 k` on `bnRatDomain γ` (`\eqref{eqn: Bn rat sol}`). -/
theorem satisfiesWDVVOn_bnRatPotential {k0 : ℂ} {k : Fin n → ℂ}
    (hk : ∀ i, k i ≠ 0) (hK : bnRatParamSum k0 k ≠ 0) (γ : Fin n) :
    SatisfiesWDVVOn (bnRatPotential k0 k) (bnRatMetric k0 k) (bnRatDomain γ) := by
  rw [satisfiesWDVVOn_def]
  intro x hx
  rw [satisfiesWDVVAt_def]
  refine ⟨isUnit_bnRatMetric_det hk hK, fun i j ↦ ?_⟩
  rw [← sub_eq_zero]
  ext r s
  rw [Matrix.sub_apply, Matrix.zero_apply, bnRat_FBF_antisymm_entry hk hK x i j r s,
    bnRatWdvvSum_eq_zero hk hx i j r s, mul_zero]

/-- Unconditional generalized WDVV equations for the Legendre-transformed prepotential
`bnRatLegendrePotential k0 k γ` (`\eqref{eqn: Bn rat LT}`) on
`bnRatTransform k0 k γ '' bnRatDomain γ`. -/
theorem satisfiesWDVVOn_bnRatLegendrePotential {k0 : ℂ} {k : Fin n → ℂ}
    (hk : ∀ i, k i ≠ 0) (hK : bnRatParamSum k0 k ≠ 0) (γ : Fin n) :
    SatisfiesWDVVOn (bnRatLegendrePotential k0 k γ) (bnRatMetric k0 k)
      (bnRatTransform k0 k γ '' bnRatDomain γ) :=
  satisfiesWDVVOn_of_isLegendreTransformModQuadOn (isLegendreTransformModQuadOn_bnRat hk hK γ)
    (Set.surjOn_image _ _) (satisfiesWDVVOn_bnRatPotential hk hK γ)

end BnRationalWDVV

end Papers.arxiv_2407_20349
