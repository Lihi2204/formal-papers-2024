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

/-!
# Type $A_n$ Rational WDVV Equations for Arbitrary $\gamma$

Unconditional verification of the generalized WDVV equations for the type $A_n$ rational
prepotential `anRatPotential` (`\eqref{eqn: An rat sol}`) on `anRatDomain γ` and its Legendre
transform `anRatLegendrePotential` (`\eqref{eqn: An rat LT}`) on
`anRatTransform k γ '' anRatDomain γ` for arbitrary $\gamma \in \mathrm{Fin}\,n$ in Section 2 of
Feigin--Kaminski--Strachan (`arXiv:2407.20349v1`):
* simplified third partial derivatives of `anRatPotential` on `anRatDomain γ`
  (`anRatPotential_thirdPartial_distinct`, `anRatPotential_thirdPartial_two_eq`,
  `anRatPotential_thirdPartial_diag`) and row-sum identity `sum_anRatPotential_thirdPartial`;
* unconditional WDVV equations for `anRatPotential` with respect to `anRatMetric` on
  `anRatDomain γ` (`satisfiesWDVVOn_anRatPotential_all`);
* unconditional WDVV equations for `anRatLegendrePotential` on
  `anRatTransform k γ '' anRatDomain γ` (`satisfiesWDVVOn_anRatLegendrePotential_image`).

## Main declarations

* `Papers.arxiv_2407_20349.anRatPotential_thirdPartial_distinct`
* `Papers.arxiv_2407_20349.anRatPotential_thirdPartial_two_eq`
* `Papers.arxiv_2407_20349.anRatPotential_thirdPartial_diag`
* `Papers.arxiv_2407_20349.sum_anRatPotential_thirdPartial`
* `Papers.arxiv_2407_20349.satisfiesWDVVOn_anRatPotential_all`
* `Papers.arxiv_2407_20349.satisfiesWDVVOn_anRatLegendrePotential_image`

## Source correspondence

Corresponds to `main.tex` Section 2:
`\eqref{eqn: An rat sol}`, `\eqref{eqn.Anrat.invmetric}`, and Theorem 2.3
(`\label{thm: An rat LT}`, `\eqref{eqn: An rat LT}`, lines 163--188, 322--335).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2407_20349

open Matrix Set

section TypeARationalWDVV

variable {n : ℕ}

/-! ### Simplified Third Partial Derivatives and Row Sums of `anRatPotential` -/

private lemma anRatDomain_sub_ne_zero {γ : Fin n} {x : Fin n → ℂ} (hx : x ∈ anRatDomain γ)
    {a b : Fin n} (hab : a ≠ b) :
    x a - x b ≠ 0 := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact Complex.slitPlane_ne_zero (anRatDomain_slit_sub hx hlt)
  · intro h0
    have h0' : x b - x a = 0 := by linear_combination -h0
    exact Complex.slitPlane_ne_zero (anRatDomain_slit_sub hx hgt) h0'

private lemma anRat_thirdPartial_comm_snd_thd (k : Fin n → ℂ) {γ : Fin n}
    {x : Fin n → ℂ} (hx : x ∈ anRatDomain γ) (a b c : Fin n) :
    thirdPartial a b c (anRatPotential k) x =
      thirdPartial a c b (anRatPotential k) x :=
  thirdPartial_comm_snd_thd (contDiffOn_anRatPotential k γ)
    (isOpen_anRatDomain γ) hx a b c

private lemma anRat_thirdPartial_comm_fst_thd (k : Fin n → ℂ) {γ : Fin n}
    {x : Fin n → ℂ} (hx : x ∈ anRatDomain γ) (a b c : Fin n) :
    thirdPartial a b c (anRatPotential k) x =
      thirdPartial c b a (anRatPotential k) x :=
  thirdPartial_comm_fst_thd (contDiffOn_anRatPotential k γ)
    (isOpen_anRatDomain γ) hx a b c

/-- Third partial derivative of `anRatPotential` vanishes whenever the three differentiation
indices are pairwise distinct. -/
theorem anRatPotential_thirdPartial_distinct {k : Fin n → ℂ} {γ : Fin n}
    {x : Fin n → ℂ} (hx : x ∈ anRatDomain γ) {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    thirdPartial a b c (anRatPotential k) x = 0 := by
  rw [anRatPotential_thirdPartial_eq hx a b c]
  have h1 : (∑ i : Fin n, k i * (if i = a then 1 else 0) * (if i = b then 1 else 0) *
      (if i = c then 1 else 0) * (2 / x i)) = 0 := Finset.sum_eq_zero fun i _ ↦ by
    by_cases ha : i = a
    · rw [ha]; simp [hab]
    · simp [ha]
  have h2 : (∑ i : Fin n, ∑ j : Fin n,
      if i < j then
        k i * k j *
          ((if i = a then (1 : ℂ) else 0) - (if j = a then 1 else 0)) *
          ((if i = b then (1 : ℂ) else 0) - (if j = b then 1 else 0)) *
          ((if i = c then (1 : ℂ) else 0) - (if j = c then 1 else 0)) *
          (2 / (x i - x j))
      else 0) = 0 := Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte]
      by_cases ha : i = a ∨ j = a
      · by_cases hb : i = b ∨ j = b
        · by_cases hc : i = c ∨ j = c
          · rcases ha with rfl | rfl <;> rcases hb with hbi | hbj <;>
              rcases hc with hci | hcj <;>
              first | exact absurd hbi hab | exact absurd hbj hab |
                      exact absurd hci hac | exact absurd hcj hac |
                      exact absurd (hbi.symm.trans hci) hbc |
                      exact absurd (hbj.symm.trans hcj) hbc
          · push Not at hc; simp [hc.1, hc.2]
        · push Not at hb; simp [hb.1, hb.2]
      · push Not at ha; simp [ha.1, ha.2]
    · simp [hij]
  rw [h1, h2, add_zero]

/-- Third partial derivative $\partial_a^2 \partial_c F(x)$ of `anRatPotential` for $a \neq c$ on
`anRatDomain γ`. -/
theorem anRatPotential_thirdPartial_two_eq {k : Fin n → ℂ} {γ : Fin n}
    {x : Fin n → ℂ} (hx : x ∈ anRatDomain γ) {a c : Fin n} (hac : a ≠ c) :
    thirdPartial a a c (anRatPotential k) x = -2 * k a * k c / (x a - x c) := by
  rw [anRatPotential_thirdPartial_eq hx a a c]
  have h1 : (∑ i : Fin n, k i * (if i = a then 1 else 0) * (if i = a then 1 else 0) *
      (if i = c then 1 else 0) * (2 / x i)) = 0 := Finset.sum_eq_zero fun i _ ↦ by
    by_cases ha : i = a
    · rw [ha]; simp [hac]
    · simp [ha]
  rw [h1, zero_add]
  have hsub : x a - x c ≠ 0 := anRatDomain_sub_ne_zero hx hac
  rcases lt_or_gt_of_ne hac with hlt | hgt
  · have hterm : ∀ i j : Fin n,
        (if i < j then
          k i * k j *
            ((if i = a then (1 : ℂ) else 0) - (if j = a then 1 else 0)) *
            ((if i = a then (1 : ℂ) else 0) - (if j = a then 1 else 0)) *
            ((if i = c then (1 : ℂ) else 0) - (if j = c then 1 else 0)) *
            (2 / (x i - x j))
        else 0) =
        if i = a then if j = c then -2 * k a * k c / (x a - x c) else 0 else 0 := fun i j ↦ by
      by_cases hi : i = a
      · rw [hi]
        by_cases hj : j = c
        · rw [hj]
          simp only [hlt, ↓reduceIte, hac, hac.symm]
          ring
        · simp only [hj, ↓reduceIte]
          by_cases hij : a < j
          · simp [hij, hac]
          · simp [hij]
      · simp only [hi, ↓reduceIte]
        by_cases hij : i < j
        · simp only [hij, ↓reduceIte]
          by_cases hja : j = a
          · rw [hja]
            have hic : i ≠ c := fun h ↦ by
              have hlt' : i < a := hja ▸ hij
              exact absurd (lt_trans hlt (h ▸ hlt')) (lt_irrefl _)
            simp [hic, hac]
          · simp [hja]
        · simp [hij]
    simp_rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm i j]
    simp
  · have hsub' : x c - x a ≠ 0 := anRatDomain_sub_ne_zero hx hac.symm
    have hterm : ∀ i j : Fin n,
        (if i < j then
          k i * k j *
            ((if i = a then (1 : ℂ) else 0) - (if j = a then 1 else 0)) *
            ((if i = a then (1 : ℂ) else 0) - (if j = a then 1 else 0)) *
            ((if i = c then (1 : ℂ) else 0) - (if j = c then 1 else 0)) *
            (2 / (x i - x j))
        else 0) =
        if i = c then if j = a then -2 * k a * k c / (x a - x c) else 0 else 0 := fun i j ↦ by
      by_cases hi : i = c
      · rw [hi]
        by_cases hj : j = a
        · rw [hj]
          simp only [hgt, ↓reduceIte, hac, hac.symm]
          field_simp [hsub, hsub']
          ring
        · simp only [hj, ↓reduceIte]
          by_cases hij : c < j
          · simp [hij, hac.symm]
          · simp [hij]
      · simp only [hi, ↓reduceIte]
        by_cases hij : i < j
        · simp only [hij, ↓reduceIte]
          by_cases hjc : j = c
          · rw [hjc]
            have hia : i ≠ a := fun h ↦ by
              have hlt' : i < c := hjc ▸ hij
              exact absurd (lt_trans hgt (h ▸ hlt')) (lt_irrefl _)
            simp [hia, hac.symm]
          · simp [hjc]
        · simp [hij]
    simp_rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm i j]
    simp

/-- Diagonal third partial derivative $\partial_a^3 F(x)$ of `anRatPotential` on
`anRatDomain γ`. -/
theorem anRatPotential_thirdPartial_diag {k : Fin n → ℂ} {γ : Fin n}
    {x : Fin n → ℂ} (hx : x ∈ anRatDomain γ) (a : Fin n) :
    thirdPartial a a a (anRatPotential k) x =
      2 * k a / x a + ∑ q : Fin n, if q = a then 0 else 2 * k a * k q / (x a - x q) := by
  rw [anRatPotential_thirdPartial_eq hx a a a]
  have h1 : (∑ i : Fin n, k i * (if i = a then 1 else 0) * (if i = a then 1 else 0) *
      (if i = a then 1 else 0) * (2 / x i)) = 2 * k a / x a := by
    have hterm1 : ∀ i : Fin n,
        k i * (if i = a then 1 else 0) * (if i = a then 1 else 0) *
          (if i = a then 1 else 0) * (2 / x i) =
        if i = a then 2 * k a / x a else 0 := fun i ↦ by
      by_cases hi : i = a
      · rw [hi]; simp; ring
      · simp [hi]
    simp_rw [hterm1]
    simp
  have h2 : (∑ i : Fin n, ∑ j : Fin n,
      if i < j then
        k i * k j *
          ((if i = a then (1 : ℂ) else 0) - (if j = a then 1 else 0)) *
          ((if i = a then (1 : ℂ) else 0) - (if j = a then 1 else 0)) *
          ((if i = a then (1 : ℂ) else 0) - (if j = a then 1 else 0)) *
          (2 / (x i - x j))
      else 0) =
      ∑ q : Fin n, if q = a then 0 else 2 * k a * k q / (x a - x q) := by
    have hsplit : ∀ i j : Fin n,
        (if i < j then
          k i * k j *
            ((if i = a then (1 : ℂ) else 0) - (if j = a then 1 else 0)) *
            ((if i = a then (1 : ℂ) else 0) - (if j = a then 1 else 0)) *
            ((if i = a then (1 : ℂ) else 0) - (if j = a then 1 else 0)) *
            (2 / (x i - x j))
        else 0) =
        (if i = a then (if a < j then 2 * k a * k j / (x a - x j) else 0) else 0) +
        (if j = a then (if i < a then 2 * k a * k i / (x a - x i) else 0) else 0) :=
      fun i j ↦ by
        by_cases hij : i < j
        · by_cases hi : i = a <;> by_cases hj : j = a
          · exact absurd (hi ▸ hj ▸ hij) (lt_irrefl _)
          · rw [hi]
            have hlt : a < j := hi ▸ hij
            simp only [hlt, hj, ↓reduceIte, add_zero]
            ring
          · rw [hj]
            have hlt : i < a := hj ▸ hij
            have hsub1 : x i - x a ≠ 0 := anRatDomain_sub_ne_zero hx hlt.ne
            have hsub2 : x a - x i ≠ 0 := anRatDomain_sub_ne_zero hx hlt.ne'
            simp only [hlt, hi, ↓reduceIte, zero_add]
            field_simp [hsub1, hsub2]
            ring
          · simp [hij, hi, hj]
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
        if i = a then (if a < j then 2 * k a * k j / (x a - x j) else 0) else 0) =
        ∑ q : Fin n, if a < q then 2 * k a * k q / (x a - x q) else 0 := by
      simp
    have hr : (∑ i : Fin n, ∑ j : Fin n,
        if j = a then (if i < a then 2 * k a * k i / (x a - x i) else 0) else 0) =
        ∑ q : Fin n, if q < a then 2 * k a * k q / (x a - x q) else 0 := by
      rw [Finset.sum_comm]
      simp
    rw [hl, hr, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rcases lt_trichotomy q a with hlt | rfl | hgt
    · simp [hlt, hlt.ne, hlt.not_gt]
    · simp
    · simp [hgt, hgt.ne', hgt.not_gt]
  rw [h1, h2]

/-- Row-sum identity for third partial derivatives of `anRatPotential` on `anRatDomain γ`:
$\sum_{m=1}^n \partial_i \partial_r \partial_m F(x) = \delta_{ir} \frac{2 k_i}{x^i}$. -/
theorem sum_anRatPotential_thirdPartial {k : Fin n → ℂ} {γ : Fin n}
    {x : Fin n → ℂ} (hx : x ∈ anRatDomain γ) (i r : Fin n) :
    (∑ m : Fin n, thirdPartial i r m (anRatPotential k) x) =
      if i = r then 2 * k i / x i else 0 := by
  by_cases hir : i = r
  · rw [hir]
    simp only [↓reduceIte]
    have hsplit : ∀ m : Fin n, thirdPartial r r m (anRatPotential k) x =
        (if m = r then thirdPartial r r r (anRatPotential k) x else 0) +
          if m = r then 0 else -2 * k r * k m / (x r - x m) := fun m ↦ by
      by_cases hmr : m = r
      · rw [hmr]; simp
      · simp only [hmr, ↓reduceIte, zero_add]
        exact anRatPotential_thirdPartial_two_eq hx (Ne.symm hmr)
    rw [Finset.sum_congr rfl fun m _ ↦ hsplit m, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      anRatPotential_thirdPartial_diag hx r]
    rw [add_assoc]
    convert add_zero (2 * k r / x r)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hmr : m = r
    · simp [hmr]
    · simp only [hmr, ↓reduceIte]; ring
  · simp only [hir, ↓reduceIte]
    have hsplit : ∀ m : Fin n, thirdPartial i r m (anRatPotential k) x =
        (if m = i then thirdPartial i i r (anRatPotential k) x else 0) +
          (if m = r then thirdPartial r r i (anRatPotential k) x else 0) := fun m ↦ by
      by_cases hmi : m = i
      · rw [hmi]
        simp only [hir, ↓reduceIte, add_zero]
        exact anRat_thirdPartial_comm_snd_thd k hx i r i
      · by_cases hmr : m = r
        · rw [hmr]
          simp only [Ne.symm hir, ↓reduceIte, zero_add]
          exact anRat_thirdPartial_comm_fst_thd k hx i r r
        · simp only [hmi, hmr, ↓reduceIte, add_zero]
          exact anRatPotential_thirdPartial_distinct hx hir (Ne.symm hmi) (Ne.symm hmr)
    rw [Finset.sum_congr rfl fun m _ ↦ hsplit m, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      anRatPotential_thirdPartial_two_eq hx hir,
      anRatPotential_thirdPartial_two_eq hx (Ne.symm hir)]
    have hsub1 : x i - x r ≠ 0 := anRatDomain_sub_ne_zero hx hir
    have hsub2 : x r - x i ≠ 0 := anRatDomain_sub_ne_zero hx (Ne.symm hir)
    field_simp [hsub1, hsub2]
    ring

/-! ### Unconditional WDVV Equations for `anRatPotential` and `anRatLegendrePotential` -/

private noncomputable def anRatWdvvTerm (k : Fin n → ℂ) (x : Fin n → ℂ)
    (i j r s : Fin n) : ℂ :=
  (∑ m : Fin n, (1 / k m) *
      (thirdPartial i r m (anRatPotential k) x *
          thirdPartial j m s (anRatPotential k) x -
        thirdPartial j r m (anRatPotential k) x *
          thirdPartial i m s (anRatPotential k) x)) +
    ((if i = r ∧ j = s then 4 * k i * k j / (x i * x j) else 0) -
      (if j = r ∧ i = s then 4 * k j * k i / (x j * x i) else 0))

private lemma anRat_FBF_antisymm_entry {k : Fin n → ℂ} (hk : ∀ i, k i ≠ 0)
    (hK : anRatParamSum k + 1 ≠ 0) {γ : Fin n} {x : Fin n → ℂ} (hx : x ∈ anRatDomain γ)
    (i j r s : Fin n) :
    (thirdDerivMatrix (anRatPotential k) i x * (anRatMetric k)⁻¹ *
        thirdDerivMatrix (anRatPotential k) j x) r s -
      (thirdDerivMatrix (anRatPotential k) j x * (anRatMetric k)⁻¹ *
        thirdDerivMatrix (anRatPotential k) i x) r s =
      (1 / (2 * (anRatParamSum k + 1))) * anRatWdvvTerm k x i j r s := by
  rw [anRatMetric_inv_eq hk hK]
  have hinv_split : ∀ a b : Fin n, anRatInvMetric k a b =
      (if a = b then 1 / (2 * k a * (anRatParamSum k + 1)) else 0) +
        1 / (2 * (anRatParamSum k + 1)) := fun a b ↦ by
    rw [anRatInvMetric_apply]
    by_cases hab : a = b
    · rw [hab]; simp only [↓reduceIte]
      have hkb : k b ≠ 0 := hk b
      field_simp [hkb, hK]
      ring
    · simp [hab]
  have hcol_sum : ∀ v s' : Fin n,
      (∑ b : Fin n, thirdPartial v b s' (anRatPotential k) x) =
        if v = s' then 2 * k v / x v else 0 := fun v s' ↦ by
    have hsym : ∀ b : Fin n, thirdPartial v b s' (anRatPotential k) x =
        thirdPartial v s' b (anRatPotential k) x := fun b ↦
      anRat_thirdPartial_comm_snd_thd k hx v b s'
    simp_rw [hsym]
    exact sum_anRatPotential_thirdPartial hx v s'
  have hprod : ∀ u v : Fin n,
      (thirdDerivMatrix (anRatPotential k) u x * anRatInvMetric k *
        thirdDerivMatrix (anRatPotential k) v x) r s =
      (1 / (2 * (anRatParamSum k + 1))) *
        ((∑ m : Fin n, (1 / k m) *
            (thirdPartial u r m (anRatPotential k) x *
              thirdPartial v m s (anRatPotential k) x)) +
          if u = r ∧ v = s then 4 * k u * k v / (x u * x v) else 0) := fun u v ↦ by
    have hrow : ∀ b : Fin n,
        (thirdDerivMatrix (anRatPotential k) u x * anRatInvMetric k) r b =
        (1 / (2 * (anRatParamSum k + 1))) *
          ((1 / k b) * thirdPartial u r b (anRatPotential k) x +
            if u = r then 2 * k u / x u else 0) := fun b ↦ by
      rw [Matrix.mul_apply]
      have ht : ∀ a : Fin n,
          thirdDerivMatrix (anRatPotential k) u x r a * anRatInvMetric k a b =
          (if a = b then
              (1 / (2 * k b * (anRatParamSum k + 1))) *
                thirdPartial u r b (anRatPotential k) x else 0) +
            (1 / (2 * (anRatParamSum k + 1))) *
              thirdPartial u r a (anRatPotential k) x := fun a ↦ by
        rw [thirdDerivMatrix_apply, hinv_split a b]
        by_cases hab : a = b
        · rw [hab]; simp; ring
        · simp [hab]; ring
      rw [Finset.sum_congr rfl fun a _ ↦ ht a, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        ← Finset.mul_sum, sum_anRatPotential_thirdPartial hx u r]
      have hkb : k b ≠ 0 := hk b
      field_simp [hkb, hK]
    rw [Matrix.mul_apply]
    have hterm : ∀ b : Fin n,
        (thirdDerivMatrix (anRatPotential k) u x * anRatInvMetric k) r b *
          thirdDerivMatrix (anRatPotential k) v x b s =
        (1 / (2 * (anRatParamSum k + 1))) *
          ((1 / k b) * (thirdPartial u r b (anRatPotential k) x *
              thirdPartial v b s (anRatPotential k) x) +
            (if u = r then 2 * k u / x u else 0) *
              thirdPartial v b s (anRatPotential k) x) := fun b ↦ by
      rw [hrow b, thirdDerivMatrix_apply]
      ring
    rw [Finset.sum_congr rfl fun b _ ↦ hterm b, ← Finset.mul_sum,
      Finset.sum_add_distrib, ← Finset.mul_sum, hcol_sum v s]
    congr 1
    congr 1
    by_cases hur : u = r <;> by_cases hvs : v = s
    · simp only [hur, hvs, and_self, ↓reduceIte]; ring
    · simp [hur, hvs]
    · simp [hur, hvs]
    · simp [hur, hvs]
  rw [hprod i j, hprod j i, anRatWdvvTerm]
  have hsum_sub :
      (∑ m : Fin n, (1 / k m) *
          (thirdPartial i r m (anRatPotential k) x *
            thirdPartial j m s (anRatPotential k) x)) -
        (∑ m : Fin n, (1 / k m) *
          (thirdPartial j r m (anRatPotential k) x *
            thirdPartial i m s (anRatPotential k) x)) =
      ∑ m : Fin n, (1 / k m) *
        (thirdPartial i r m (anRatPotential k) x *
            thirdPartial j m s (anRatPotential k) x -
          thirdPartial j r m (anRatPotential k) x *
            thirdPartial i m s (anRatPotential k) x) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  linear_combination (1 / (2 * (anRatParamSum k + 1))) * hsum_sub

private lemma anRatWdvvTerm_swap_ij (k : Fin n → ℂ) (x : Fin n → ℂ)
    (i j r s : Fin n) :
    anRatWdvvTerm k x j i r s = -anRatWdvvTerm k x i j r s := by
  simp only [anRatWdvvTerm]
  have hs : (∑ m : Fin n, (1 / k m) *
      (thirdPartial j r m (anRatPotential k) x *
          thirdPartial i m s (anRatPotential k) x -
        thirdPartial i r m (anRatPotential k) x *
          thirdPartial j m s (anRatPotential k) x)) =
      -∑ m : Fin n, (1 / k m) *
        (thirdPartial i r m (anRatPotential k) x *
            thirdPartial j m s (anRatPotential k) x -
          thirdPartial j r m (anRatPotential k) x *
            thirdPartial i m s (anRatPotential k) x) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hs]
  ring

private lemma anRatWdvvTerm_swap_rs (k : Fin n → ℂ) {γ : Fin n}
    {x : Fin n → ℂ} (hx : x ∈ anRatDomain γ) (i j r s : Fin n) :
    anRatWdvvTerm k x i j s r = -anRatWdvvTerm k x i j r s := by
  simp only [anRatWdvvTerm]
  have hs : (∑ m : Fin n, (1 / k m) *
      (thirdPartial i s m (anRatPotential k) x *
          thirdPartial j m r (anRatPotential k) x -
        thirdPartial j s m (anRatPotential k) x *
          thirdPartial i m r (anRatPotential k) x)) =
      -∑ m : Fin n, (1 / k m) *
        (thirdPartial i r m (anRatPotential k) x *
            thirdPartial j m s (anRatPotential k) x -
          thirdPartial j r m (anRatPotential k) x *
            thirdPartial i m s (anRatPotential k) x) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [anRat_thirdPartial_comm_snd_thd k hx i s m,
      anRat_thirdPartial_comm_snd_thd k hx j m r,
      anRat_thirdPartial_comm_snd_thd k hx j s m,
      anRat_thirdPartial_comm_snd_thd k hx i m r]
    ring
  have hrk :
      ((if i = s ∧ j = r then 4 * k i * k j / (x i * x j) else 0) -
        (if j = s ∧ i = r then 4 * k j * k i / (x j * x i) else 0)) =
      -((if i = r ∧ j = s then 4 * k i * k j / (x i * x j) else 0) -
        (if j = r ∧ i = s then 4 * k j * k i / (x j * x i) else 0)) := by
    by_cases h1 : i = s ∧ j = r
    · rcases h1 with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      by_cases h2 : i = j
      · subst h2; simp
      · simp only [h2, Ne.symm h2, and_self, ↓reduceIte]
        rw [mul_comm (x j) (x i)]
        ring
    · by_cases h2 : j = s ∧ i = r
      · rcases h2 with ⟨rfl, rfl⟩
        have h1' : ¬(i = j ∧ j = i) := fun hc ↦ h1 ⟨hc.1, hc.2⟩
        have h1'' : ¬(j = i ∧ i = j) := fun hc ↦ h1 ⟨hc.2, hc.1⟩
        simp only [h1', h1'', ↓reduceIte, and_self]
        rw [mul_comm (x j) (x i)]
        ring
      · have h1' : ¬(j = r ∧ i = s) := fun hc ↦ h1 ⟨hc.2, hc.1⟩
        have h2' : ¬(i = r ∧ j = s) := fun hc ↦ h2 ⟨hc.2, hc.1⟩
        simp [h1, h2, h1', h2']
  rw [hs, hrk]
  ring

private lemma anRatWdvvTerm_diag_rs (k : Fin n → ℂ) {γ : Fin n}
    {x : Fin n → ℂ} (hx : x ∈ anRatDomain γ) {i j : Fin n} (hij : i ≠ j) (r : Fin n) :
    anRatWdvvTerm k x i j r r = 0 := by
  rw [anRatWdvvTerm]
  have hs : (∑ m : Fin n, (1 / k m) *
      (thirdPartial i r m (anRatPotential k) x *
          thirdPartial j m r (anRatPotential k) x -
        thirdPartial j r m (anRatPotential k) x *
          thirdPartial i m r (anRatPotential k) x)) = 0 :=
    Finset.sum_eq_zero fun m _ ↦ by
      rw [anRat_thirdPartial_comm_snd_thd k hx i r m,
        anRat_thirdPartial_comm_snd_thd k hx j r m]
      ring
  have hn1 : ¬(i = r ∧ j = r) := fun hc ↦ hij (hc.1.trans hc.2.symm)
  have hn2 : ¬(j = r ∧ i = r) := fun hc ↦ hij (hc.2.trans hc.1.symm)
  rw [hs]
  simp [hn1, hn2]

private lemma anRatWdvvTerm_disjoint (k : Fin n → ℂ) {γ : Fin n}
    {x : Fin n → ℂ} (hx : x ∈ anRatDomain γ) {i j r s : Fin n}
    (hij : i ≠ j) (hrs : r ≠ s) (hri : r ≠ i) (hrj : r ≠ j)
    (hsi : s ≠ i) (hsj : s ≠ j) :
    anRatWdvvTerm k x i j r s = 0 := by
  simp only [anRatWdvvTerm, hri.symm, hsj.symm, hrj.symm, hsi.symm, and_self, ↓reduceIte,
    sub_zero, add_zero]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  have hp1 : thirdPartial i r m (anRatPotential k) x *
      thirdPartial j m s (anRatPotential k) x = 0 := by
    by_cases hmi : m = i
    · subst hmi
      rw [anRatPotential_thirdPartial_distinct hx hij.symm hsj.symm hsi.symm, mul_zero]
    · by_cases hmr : m = r
      · subst hmr
        rw [anRatPotential_thirdPartial_distinct hx hrj.symm hsj.symm hrs, mul_zero]
      · rw [anRatPotential_thirdPartial_distinct hx hri.symm (Ne.symm hmi) (Ne.symm hmr),
          zero_mul]
  have hp2 : thirdPartial j r m (anRatPotential k) x *
      thirdPartial i m s (anRatPotential k) x = 0 := by
    by_cases hmj : m = j
    · subst hmj
      rw [anRatPotential_thirdPartial_distinct hx hij hsi.symm hsj.symm, mul_zero]
    · by_cases hmr : m = r
      · subst hmr
        rw [anRatPotential_thirdPartial_distinct hx hri.symm hsi.symm hrs, mul_zero]
      · rw [anRatPotential_thirdPartial_distinct hx hrj.symm (Ne.symm hmj) (Ne.symm hmr),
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

private lemma anRatWdvvTerm_diag_pair {k : Fin n → ℂ} (hk : ∀ m, k m ≠ 0)
    {γ : Fin n} {x : Fin n → ℂ} (hx : x ∈ anRatDomain γ) {i j : Fin n} (hij : i ≠ j) :
    anRatWdvvTerm k x i j i j = 0 := by
  rw [anRatWdvvTerm, sum_split_two hij]
  simp only [and_self, hij.symm, false_and, ↓reduceIte, sub_zero]
  have hmid : ∀ m : Fin n,
      (if m = i ∨ m = j then (0 : ℂ) else
        (1 / k m) * (thirdPartial i i m (anRatPotential k) x *
            thirdPartial j m j (anRatPotential k) x -
          thirdPartial j i m (anRatPotential k) x *
            thirdPartial i m j (anRatPotential k) x)) =
      if m = i ∨ m = j then 0 else
        (1 / k m) * (thirdPartial i i m (anRatPotential k) x *
          thirdPartial j j m (anRatPotential k) x) := fun m ↦ by
    by_cases hm : m = i ∨ m = j
    · simp [hm]
    · push Not at hm
      simp only [hm.1, hm.2, or_self, ↓reduceIte]
      rw [anRatPotential_thirdPartial_distinct hx hij.symm hm.2.symm hm.1.symm, zero_mul,
        sub_zero, anRat_thirdPartial_comm_snd_thd k hx j m j]
  simp_rw [hmid]
  have hterm_i :
      (1 / k i) * (thirdPartial i i i (anRatPotential k) x *
          thirdPartial j i j (anRatPotential k) x -
        thirdPartial j i i (anRatPotential k) x *
          thirdPartial i i j (anRatPotential k) x) =
      (1 / k i) *
          ((2 * k i / x i + 2 * k i * k j / (x i - x j)) *
            (-2 * k j * k i / (x j - x i)) -
            (-2 * k i * k j / (x i - x j)) ^ 2) +
        ∑ q : Fin n, if q = i ∨ q = j then 0 else
          (1 / k i) * (2 * k i * k q / (x i - x q)) *
            (-2 * k j * k i / (x j - x i)) := by
    rw [anRat_thirdPartial_comm_snd_thd k hx j i j,
      anRat_thirdPartial_comm_fst_thd k hx j i i,
      anRatPotential_thirdPartial_diag hx i,
      anRatPotential_thirdPartial_two_eq hx hij.symm,
      anRatPotential_thirdPartial_two_eq hx hij,
      sum_ne_split_one hij]
    set S_i : ℂ := ∑ q : Fin n, if q = i ∨ q = j then 0 else
      2 * k i * k q / (x i - x q)
    have hmul :
        (1 / k i) * ((2 * k i / x i +
            (2 * k i * k j / (x i - x j) + S_i)) *
            (-2 * k j * k i / (x j - x i)) -
            (-2 * k i * k j / (x i - x j)) *
              (-2 * k i * k j / (x i - x j))) =
        (1 / k i) *
            ((2 * k i / x i + 2 * k i * k j / (x i - x j)) *
              (-2 * k j * k i / (x j - x i)) -
              (-2 * k i * k j / (x i - x j)) ^ 2) +
          S_i * ((1 / k i) * (-2 * k j * k i / (x j - x i))) := by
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
      (1 / k j) * (thirdPartial i i j (anRatPotential k) x *
          thirdPartial j j j (anRatPotential k) x -
        thirdPartial j i j (anRatPotential k) x *
          thirdPartial i j j (anRatPotential k) x) =
      (1 / k j) *
          ((-2 * k i * k j / (x i - x j)) *
            (2 * k j / x j + 2 * k j * k i / (x j - x i)) -
            (-2 * k j * k i / (x j - x i)) ^ 2) +
        ∑ q : Fin n, if q = i ∨ q = j then 0 else
          (1 / k j) * (-2 * k i * k j / (x i - x j)) *
            (2 * k j * k q / (x j - x q)) := by
    rw [anRat_thirdPartial_comm_snd_thd k hx j i j,
      anRat_thirdPartial_comm_fst_thd k hx i j j,
      anRatPotential_thirdPartial_diag hx j,
      anRatPotential_thirdPartial_two_eq hx hij,
      anRatPotential_thirdPartial_two_eq hx hij.symm,
      sum_ne_split_one hij.symm]
    set S_j : ℂ := ∑ q : Fin n, if q = j ∨ q = i then 0 else
      2 * k j * k q / (x j - x q)
    have hmul :
        (1 / k j) * ((-2 * k i * k j / (x i - x j)) *
            (2 * k j / x j + (2 * k j * k i / (x j - x i) + S_j)) -
            (-2 * k j * k i / (x j - x i)) *
              (-2 * k j * k i / (x j - x i))) =
        (1 / k j) *
            ((-2 * k i * k j / (x i - x j)) *
              (2 * k j / x j + 2 * k j * k i / (x j - x i)) -
              (-2 * k j * k i / (x j - x i)) ^ 2) +
          S_j * ((1 / k j) * (-2 * k i * k j / (x i - x j))) := by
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
          ((2 * k i / x i + 2 * k i * k j / (x i - x j)) *
            (-2 * k j * k i / (x j - x i)) -
            (-2 * k i * k j / (x i - x j)) ^ 2) +
        (1 / k j) *
          ((-2 * k i * k j / (x i - x j)) *
            (2 * k j / x j + 2 * k j * k i / (x j - x i)) -
            (-2 * k j * k i / (x j - x i)) ^ 2) +
        4 * k i * k j / (x i * x j) = 0 := by
    set ki := k i
    set kj := k j
    set xi := x i
    set xj := x j
    set dij := xi - xj
    set dji := xj - xi
    have hki : ki ≠ 0 := hk i
    have hkj : kj ≠ 0 := hk j
    have hxi : xi ≠ 0 := Complex.slitPlane_ne_zero (anRatDomain_slit_coord hx i)
    have hxj : xj ≠ 0 := Complex.slitPlane_ne_zero (anRatDomain_slit_coord hx j)
    have hdij : dij ≠ 0 := anRatDomain_sub_ne_zero hx hij
    have hdji : dji ≠ 0 := anRatDomain_sub_ne_zero hx hij.symm
    field_simp [hki, hkj, hxi, hxj, hdij, hdji]
    dsimp only [dij, dji]
    ring
  have hqsum :
      (∑ q : Fin n, if q = i ∨ q = j then 0 else
          (1 / k i) * (2 * k i * k q / (x i - x q)) *
            (-2 * k j * k i / (x j - x i))) +
        (∑ q : Fin n, if q = i ∨ q = j then 0 else
          (1 / k j) * (-2 * k i * k j / (x i - x j)) *
            (2 * k j * k q / (x j - x q))) +
        (∑ q : Fin n, if q = i ∨ q = j then 0 else
          (1 / k q) * (thirdPartial i i q (anRatPotential k) x *
            thirdPartial j j q (anRatPotential k) x)) = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    by_cases hq : q = i ∨ q = j
    · simp [hq]
    · push Not at hq
      simp only [hq.1, hq.2, or_self, ↓reduceIte]
      rw [anRatPotential_thirdPartial_two_eq hx (Ne.symm hq.1),
        anRatPotential_thirdPartial_two_eq hx (Ne.symm hq.2)]
      set ki := k i
      set kj := k j
      set kq := k q
      set dij := x i - x j
      set dji := x j - x i
      set diq := x i - x q
      set djq := x j - x q
      have hki : ki ≠ 0 := hk i
      have hkj : kj ≠ 0 := hk j
      have hkq : kq ≠ 0 := hk q
      have hdij : dij ≠ 0 := anRatDomain_sub_ne_zero hx hij
      have hdji : dji ≠ 0 := anRatDomain_sub_ne_zero hx hij.symm
      have hdiq : diq ≠ 0 := anRatDomain_sub_ne_zero hx (Ne.symm hq.1)
      have hdjq : djq ≠ 0 := anRatDomain_sub_ne_zero hx (Ne.symm hq.2)
      field_simp [hki, hkj, hkq, hdij, hdji, hdiq, hdjq]
      dsimp only [dij, dji, diq, djq]
      ring
  rw [hterm_i, hterm_j]
  linear_combination hconst + hqsum

private lemma anRatWdvvTerm_one_shared {k : Fin n → ℂ} (hk : ∀ m, k m ≠ 0)
    {γ : Fin n} {x : Fin n → ℂ} (hx : x ∈ anRatDomain γ) {i j s : Fin n}
    (hij : i ≠ j) (hsi : s ≠ i) (hsj : s ≠ j) :
    anRatWdvvTerm k x i j i s = 0 := by
  simp only [anRatWdvvTerm, hsj.symm, hij.symm, and_false, false_and, ↓reduceIte,
    sub_zero, add_zero]
  have hterm : ∀ m : Fin n,
      (1 / k m) * (thirdPartial i i m (anRatPotential k) x *
          thirdPartial j m s (anRatPotential k) x -
        thirdPartial j i m (anRatPotential k) x *
          thirdPartial i m s (anRatPotential k) x) =
      (if m = i then
          -(1 / k i) * (thirdPartial i i j (anRatPotential k) x *
            thirdPartial i i s (anRatPotential k) x) else 0) +
        (if m = j then
          (1 / k j) * (thirdPartial i i j (anRatPotential k) x *
            thirdPartial j j s (anRatPotential k) x) else 0) +
        (if m = s then
          (1 / k s) * (thirdPartial i i s (anRatPotential k) x *
            thirdPartial s s j (anRatPotential k) x) else 0) := fun m ↦ by
    by_cases hmi : m = i
    · rw [hmi]
      simp only [hij, hsi.symm, ↓reduceIte, add_zero]
      rw [anRatPotential_thirdPartial_distinct hx hij.symm hsj.symm hsi.symm,
        anRat_thirdPartial_comm_fst_thd k hx j i i, mul_zero, zero_sub]
      ring
    · by_cases hmj : m = j
      · rw [hmj]
        simp only [hij.symm, hsj.symm, ↓reduceIte, add_zero, zero_add]
        rw [anRatPotential_thirdPartial_distinct hx hij hsi.symm hsj.symm, mul_zero,
          sub_zero]
      · by_cases hms : m = s
        · rw [hms]
          simp only [hsi, hsj, ↓reduceIte, zero_add]
          rw [anRatPotential_thirdPartial_distinct hx hij.symm hsj.symm hsi.symm, zero_mul,
            sub_zero, anRat_thirdPartial_comm_fst_thd k hx j s s]
        · simp only [hmi, hmj, hms, ↓reduceIte, add_zero]
          rw [anRatPotential_thirdPartial_distinct hx (Ne.symm hmj) hsj.symm hms,
            anRatPotential_thirdPartial_distinct hx hij.symm (Ne.symm hmj) (Ne.symm hmi),
            mul_zero, zero_mul, sub_zero, mul_zero]
  rw [Finset.sum_congr rfl fun m _ ↦ hterm m, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [anRatPotential_thirdPartial_two_eq hx hij,
    anRatPotential_thirdPartial_two_eq hx hsi.symm,
    anRatPotential_thirdPartial_two_eq hx hsj.symm,
    anRatPotential_thirdPartial_two_eq hx hsj]
  set ki := k i
  set kj := k j
  set ks := k s
  set dij := x i - x j
  set dis := x i - x s
  set djs := x j - x s
  set dsj := x s - x j
  have hki : ki ≠ 0 := hk i
  have hkj : kj ≠ 0 := hk j
  have hks : ks ≠ 0 := hk s
  have hdij : dij ≠ 0 := anRatDomain_sub_ne_zero hx hij
  have hdis : dis ≠ 0 := anRatDomain_sub_ne_zero hx hsi.symm
  have hdjs : djs ≠ 0 := anRatDomain_sub_ne_zero hx hsj.symm
  have hdsj : dsj ≠ 0 := anRatDomain_sub_ne_zero hx hsj
  field_simp [hki, hkj, hks, hdij, hdis, hdjs, hdsj]
  dsimp only [dij, dis, djs, dsj]
  ring

private lemma anRatWdvvTerm_eq_zero {k : Fin n → ℂ} (hk : ∀ m, k m ≠ 0)
    {γ : Fin n} {x : Fin n → ℂ} (hx : x ∈ anRatDomain γ) (i j r s : Fin n) :
    anRatWdvvTerm k x i j r s = 0 := by
  by_cases hij : i = j
  · subst hij
    simp only [anRatWdvvTerm, sub_self, mul_zero, Finset.sum_const_zero, add_zero]
  · by_cases hrs : r = s
    · subst hrs; exact anRatWdvvTerm_diag_rs k hx hij r
    · by_cases hri : r = i
      · subst hri
        by_cases hsj : s = j
        · subst hsj; exact anRatWdvvTerm_diag_pair hk hx hij
        · exact anRatWdvvTerm_one_shared hk hx hij (Ne.symm hrs) hsj
      · by_cases hrj : r = j
        · subst hrj
          by_cases hsi : s = i
          · subst hsi
            rw [← neg_eq_zero, ← anRatWdvvTerm_swap_rs k hx]
            exact anRatWdvvTerm_diag_pair hk hx hij
          · rw [← neg_eq_zero, ← anRatWdvvTerm_swap_ij]
            exact anRatWdvvTerm_one_shared hk hx (Ne.symm hij) (Ne.symm hrs) hsi
        · by_cases hsi : s = i
          · subst hsi
            rw [← neg_eq_zero, ← anRatWdvvTerm_swap_rs k hx]
            exact anRatWdvvTerm_one_shared hk hx hij hri hrj
          · by_cases hsj : s = j
            · subst hsj
              rw [← neg_eq_zero, ← anRatWdvvTerm_swap_ij,
                ← neg_eq_zero, ← anRatWdvvTerm_swap_rs k hx]
              exact anRatWdvvTerm_one_shared hk hx (Ne.symm hij) hrj hri
            · exact anRatWdvvTerm_disjoint k hx hij hrs hri hrj hsi hsj

/-- Unconditional generalized WDVV equations for `anRatPotential k` with respect to
`anRatMetric k` on `anRatDomain γ` for arbitrary $\gamma$ (`\eqref{eqn: An rat sol}`). -/
theorem satisfiesWDVVOn_anRatPotential_all {k : Fin n → ℂ}
    (hk : ∀ i, k i ≠ 0) (hK : anRatParamSum k + 1 ≠ 0) (γ : Fin n) :
    SatisfiesWDVVOn (anRatPotential k) (anRatMetric k) (anRatDomain γ) := by
  rw [satisfiesWDVVOn_def]
  intro x hx
  rw [satisfiesWDVVAt_def]
  refine ⟨isUnit_anRatMetric_det hk hK, fun i j ↦ ?_⟩
  rw [← sub_eq_zero]
  ext r s
  rw [Matrix.sub_apply, Matrix.zero_apply, anRat_FBF_antisymm_entry hk hK hx i j r s,
    anRatWdvvTerm_eq_zero hk hx i j r s, mul_zero]

/-- Unconditional generalized WDVV equations for the Legendre-transformed prepotential
`anRatLegendrePotential k γ` (`\eqref{eqn: An rat LT}`) on
`anRatTransform k γ '' anRatDomain γ` for arbitrary $\gamma$. -/
theorem satisfiesWDVVOn_anRatLegendrePotential_image {k : Fin n → ℂ}
    (hk : ∀ i, k i ≠ 0) (hK : anRatParamSum k + 1 ≠ 0) (γ : Fin n) :
    SatisfiesWDVVOn (anRatLegendrePotential k γ) (anRatMetric k)
      (anRatTransform k γ '' anRatDomain γ) :=
  satisfiesWDVVOn_of_isLegendreTransformModQuadOn (isLegendreTransformModQuadOn_anRat hk hK γ)
    (Set.surjOn_image _ _) (satisfiesWDVVOn_anRatPotential_all hk hK γ)

end TypeARationalWDVV

end Papers.arxiv_2407_20349
