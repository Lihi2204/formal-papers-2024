module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. M. Aldaz, A. Bravo, H. Render, "The
   apolar inner product and a Bombieri type inequality for polynomials", arXiv:2403.10584,
   https://arxiv.org/abs/2403.10584. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MvPolynomial.FischerInner.Basic
public import PaperLib.Analysis.MvPolynomial.FischerInner.Bombieri

import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Apolar Inner Product, Bombieri's Homogeneous Inequality, and Preliminary Identities

Foundational definitions and preliminary results for J. M. Aldaz, A. Bravo, and H. Render,
*The apolar inner product and a Bombieri type inequality for polynomials* (`arXiv:2403.10584v1`,
Section 2 and the opening example of Section 3), formalized on top of `MvPolynomial.fischerInner`
and `MvPolynomial.fischerNorm`.

## Main declarations

- `Papers.arxiv_2403_10584.apolarInner`, `Papers.arxiv_2403_10584.apolarNorm`,
  `Papers.arxiv_2403_10584.bombieriInner`: the apolar inner product (linear in the first
  argument and conjugate-linear in the second), the apolar norm, and Bombieri's normalized inner
  product.
- `Papers.arxiv_2403_10584.apolarInner_eq_diffOp`,
  `Papers.arxiv_2403_10584.apolarInner_eq_sum`,
  `Papers.arxiv_2403_10584.apolarInner_monomial`: differential-operator and monomial formulas.
- `Papers.arxiv_2403_10584.multiHomog_bombieri_ineq`,
  `Papers.arxiv_2403_10584.oneHomog_bombieri_ineq`: Bombieri's inequality for products of
  homogeneous polynomials and for one homogeneous and one arbitrary polynomial.
- `Papers.arxiv_2403_10584.counterexample_inhomogeneous_bombieri`: failure of constant-`1`
  supermultiplicativity for `(x - 1)(x + 1) = x ^ 2 - 1`.

## Source correspondence

- `main.tex`:
  - Equation (2) (`main.tex:133-137`): `apolarInner`, `apolarInner_eq_diffOp`,
    `apolarInner_eq_sum`, `apolarInner_monomial`, `apolarNorm`.
  - Bombieri inner product (`main.tex:144`): `bombieriInner`, `bombieriInner_monomial`.
  - Equation (1) (`main.tex:94-96`): `multiHomog_bombieri_ineq`.
  - One-homogeneous Bombieri inequality (`main.tex:153-164`): `oneHomog_bombieri_ineq`.
  - Section 3 counterexample (`main.tex:168-172`): `counterexample_inhomogeneous_bombieri`.
-/

public section

open MvPolynomial Finset

namespace Papers.arxiv_2403_10584

section ApolarCore

variable {σ : Type*}

/-- The apolar inner product `⟨P, Q⟩_a = ∑ α! c_α conj(d_α)` on `ℂ[z₁, ..., z_d]`, linear in
`P` and conjugate-linear in `Q`. Defined via `MvPolynomial.fischerInner Q P`. -/
noncomputable def apolarInner (P Q : MvPolynomial σ ℂ) : ℂ :=
  fischerInner Q P

/-- Definitional bridge expressing `apolarInner P Q` as `fischerInner Q P`. -/
theorem apolarInner_def (P Q : MvPolynomial σ ℂ) :
    apolarInner P Q = fischerInner Q P := by
  rw [apolarInner]

/-- The apolar norm `‖P‖_a = √⟨P, P⟩_a` on `ℂ[z₁, ..., z_d]`, equal to
`MvPolynomial.fischerNorm P`. -/
noncomputable def apolarNorm (P : MvPolynomial σ ℂ) : ℝ :=
  fischerNorm P

/-- Definitional bridge expressing `apolarNorm P` as `fischerNorm P`. -/
theorem apolarNorm_def (P : MvPolynomial σ ℂ) :
    apolarNorm P = fischerNorm P := by
  rw [apolarNorm]

/-- Bombieri's normalized inner product `⟨P, Q⟩_{b, m} = (m!)⁻¹ ⟨P, Q⟩_a` for homogeneous
polynomials of total degree `m`. -/
noncomputable def bombieriInner (m : ℕ) (P Q : MvPolynomial σ ℂ) : ℂ :=
  ((m.factorial : ℂ)⁻¹) * apolarInner P Q

/-- Definitional expansion of `bombieriInner`. -/
theorem bombieriInner_def (m : ℕ) (P Q : MvPolynomial σ ℂ) :
    bombieriInner m P Q = ((m.factorial : ℂ)⁻¹) * apolarInner P Q := by
  rw [bombieriInner]

/-- Differential-operator characterization `(Q*(D) P)(0) = ⟨P, Q⟩_a`. -/
theorem apolarInner_eq_diffOp (P Q : MvPolynomial σ ℂ) :
    constantCoeff (diffOp (map (starRingEnd ℂ) Q) P) = apolarInner P Q := by
  rw [constantCoeff_diffOp_eq_fischerBilin, ← fischerInner_eq_fischerBilin_map_conj,
    apolarInner_def]

/-- Coefficient expansion `⟨P, Q⟩_a = ∑_{α ∈ P.support} α! c_α conj(d_α)`. -/
theorem apolarInner_eq_sum (P Q : MvPolynomial σ ℂ) :
    apolarInner P Q =
      ∑ α ∈ P.support, (multiFactorial α : ℂ) * P.coeff α * star (Q.coeff α) := by
  classical
  rw [apolarInner_def, fischerInner_def]
  have hQ : Q.support ⊆ Q.support ∪ P.support := subset_union_left
  have hP : P.support ⊆ Q.support ∪ P.support := subset_union_right
  rw [sum_subset hQ (fun α _ hα ↦ by
      rw [notMem_support_iff.mp hα, star_zero, mul_zero, zero_mul]),
    sum_subset hP (fun α _ hα ↦ by
      rw [notMem_support_iff.mp hα, mul_zero, zero_mul])]
  refine sum_congr rfl fun α _ ↦ ?_
  ring

/-- `apolarInner` vanishes when its left argument is `0`. -/
@[simp, grind =] theorem apolarInner_zero_left (Q : MvPolynomial σ ℂ) :
    apolarInner 0 Q = 0 := by
  rw [apolarInner_def, fischerInner_zero_right]

/-- `apolarInner` vanishes when its right argument is `0`. -/
@[simp, grind =] theorem apolarInner_zero_right (P : MvPolynomial σ ℂ) :
    apolarInner P 0 = 0 := by
  rw [apolarInner_def, fischerInner_zero_left]

/-- Conjugate symmetry: `star ⟨Q, P⟩_a = ⟨P, Q⟩_a`. -/
theorem apolarInner_conj_symm (P Q : MvPolynomial σ ℂ) :
    star (apolarInner Q P) = apolarInner P Q := by
  rw [apolarInner_def, apolarInner_def, fischerInner_conj_symm]

/-- Additivity of `apolarInner` in its first argument. -/
theorem apolarInner_add_left (P₁ P₂ Q : MvPolynomial σ ℂ) :
    apolarInner (P₁ + P₂) Q = apolarInner P₁ Q + apolarInner P₂ Q := by
  rw [apolarInner_def, fischerInner_add_right, ← apolarInner_def, ← apolarInner_def]

/-- Additivity of `apolarInner` in its second argument. -/
theorem apolarInner_add_right (P Q₁ Q₂ : MvPolynomial σ ℂ) :
    apolarInner P (Q₁ + Q₂) = apolarInner P Q₁ + apolarInner P Q₂ := by
  rw [apolarInner_def, fischerInner_add_left, ← apolarInner_def, ← apolarInner_def]

/-- Homogeneity of `apolarInner` in its first argument: `⟨c • P, Q⟩_a = c * ⟨P, Q⟩_a`. -/
theorem apolarInner_smul_left (c : ℂ) (P Q : MvPolynomial σ ℂ) :
    apolarInner (c • P) Q = c * apolarInner P Q := by
  rw [apolarInner_def, fischerInner_smul_right, ← apolarInner_def]

/-- Conjugate-homogeneity of `apolarInner` in its second argument:
`⟨P, c • Q⟩_a = star c * ⟨P, Q⟩_a`. -/
theorem apolarInner_smul_right (c : ℂ) (P Q : MvPolynomial σ ℂ) :
    apolarInner P (c • Q) = star c * apolarInner P Q := by
  rw [apolarInner_def, fischerInner_smul_left, ← apolarInner_def]

/-- Monomial orthogonality and factorial evaluation for `apolarInner`. -/
@[simp, grind =] theorem apolarInner_monomial [DecidableEq σ] (α β : σ →₀ ℕ) (a b : ℂ) :
    apolarInner (monomial α a) (monomial β b) =
      if α = β then (multiFactorial α : ℂ) * a * star b else 0 := by
  rw [apolarInner_def, fischerInner_monomial]
  by_cases h : α = β
  · subst h
    simp only [↓reduceIte]
    ring
  · simp only [h, Ne.symm h, ↓reduceIte]

/-- Distinct homogeneous degrees are orthogonal under `apolarInner`. -/
theorem isHomogeneous_apolarInner_eq_zero_of_ne {P Q : MvPolynomial σ ℂ}
    {m n : ℕ} (hP : P.IsHomogeneous m) (hQ : Q.IsHomogeneous n) (hmn : m ≠ n) :
    apolarInner P Q = 0 := by
  rw [apolarInner_def]
  exact hQ.fischerInner_eq_zero_of_ne hP hmn.symm

/-- Bombieri inner product on a monomial `z^α`: `⟨z^α, z^α⟩_b = α! / |α|!`. -/
theorem bombieriInner_monomial (α : σ →₀ ℕ) :
    bombieriInner α.degree (monomial α (1 : ℂ)) (monomial α (1 : ℂ)) =
      (multiFactorial α : ℂ) / (α.degree.factorial : ℂ) := by
  classical
  rw [bombieriInner_def, apolarInner_monomial, ite_eq_left rfl, star_one, mul_one, mul_one,
    div_eq_inv_mul]

/-- Relation between `apolarInner P P` and `apolarNorm P ^ 2`. -/
theorem apolarInner_self_eq_apolarNorm_sq (P : MvPolynomial σ ℂ) :
    apolarInner P P = ((apolarNorm P ^ 2 : ℝ) : ℂ) := by
  rw [apolarInner_def, apolarNorm_def, fischerInner_self_eq_fischerNorm_sq]
  rfl

/-- `apolarNorm P ^ 2` equals the real part of `apolarInner P P`. -/
theorem apolarNorm_sq_eq_re_apolarInner (P : MvPolynomial σ ℂ) :
    apolarNorm P ^ 2 = (apolarInner P P).re := by
  rw [apolarNorm_def, apolarInner_def, fischerNorm_sq_eq_re_fischerInner]
  rfl

/-- `apolarNorm P = √(⟨P, P⟩_a.re)`. -/
theorem apolarNorm_eq_sqrt_apolarInner (P : MvPolynomial σ ℂ) :
    apolarNorm P = Real.sqrt (apolarInner P P).re := by
  rw [← apolarNorm_sq_eq_re_apolarInner, Real.sqrt_sq (apolarNorm_def P ▸ fischerNorm_nonneg P)]

/-- The apolar norm is nonnegative. -/
theorem apolarNorm_nonneg (P : MvPolynomial σ ℂ) : 0 ≤ apolarNorm P :=
  fischerNorm_nonneg P

/-- The apolar norm of `0` is `0`. -/
@[simp, grind =] theorem apolarNorm_zero : apolarNorm (0 : MvPolynomial σ ℂ) = 0 :=
  fischerNorm_zero

/-- Positive definiteness of `apolarNorm`. -/
@[simp, grind =] theorem apolarNorm_eq_zero_iff {P : MvPolynomial σ ℂ} :
    apolarNorm P = 0 ↔ P = 0 :=
  fischerNorm_eq_zero_iff

/-- Positive homogeneity of `apolarNorm`. -/
@[simp, grind =] theorem apolarNorm_smul (c : ℂ) (P : MvPolynomial σ ℂ) :
    apolarNorm (c • P) = ‖c‖ * apolarNorm P :=
  fischerNorm_smul c P

/-- Negation invariance of `apolarNorm`. -/
@[simp, grind =] theorem apolarNorm_neg (P : MvPolynomial σ ℂ) :
    apolarNorm (-P) = apolarNorm P :=
  fischerNorm_neg P

/-- Self Bombieri inner product equals squared `bombieriNorm`. -/
theorem bombieriInner_self_eq_bombieriNorm_sq (m : ℕ) (P : MvPolynomial σ ℂ) :
    bombieriInner m P P = ((bombieriNorm m P ^ 2 : ℝ) : ℂ) := by
  rw [bombieriInner_def, apolarInner_self_eq_apolarNorm_sq, bombieriNorm_def, apolarNorm_def,
    mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_natCast]

/-- Monomial norm formula `‖c z^α‖_a = ‖c‖ * √(α!)`. -/
@[simp, grind =] theorem apolarNorm_monomial (α : σ →₀ ℕ) (c : ℂ) :
    apolarNorm (monomial α c) = ‖c‖ * Real.sqrt (multiFactorial α) :=
  fischerNorm_monomial α c

end ApolarCore

section OrthogonalityAndHelpers

/-- Pythagorean identity for pairwise apolar-orthogonal finite sums. -/
theorem fischerNorm_sum_sq_of_orthogonal {σ ι : Type*} (s : Finset ι)
    (u : ι → MvPolynomial σ ℂ)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → fischerInner (u i) (u j) = 0) :
    fischerNorm (∑ i ∈ s, u i) ^ 2 = ∑ i ∈ s, fischerNorm (u i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, ← ih fun a ha b hb hab ↦
      horth a (mem_insert_of_mem ha) b (mem_insert_of_mem hb) hab]
    have hsq_eq (p : MvPolynomial σ ℂ) :
        ((fischerNorm p ^ 2 : ℝ) : ℂ) = fischerInner p p :=
      (fischerInner_self_eq_fischerNorm_sq p).symm
    apply Complex.ofReal_injective
    rw [Complex.ofReal_add, hsq_eq, hsq_eq, hsq_eq,
      fischerInner_add_left, fischerInner_add_right, fischerInner_add_right]
    have h1 : fischerInner (u i) (∑ j ∈ s, u j) = 0 := by
      have hsum : ∀ t : Finset ι, (∀ j ∈ t, fischerInner (u i) (u j) = 0) →
          fischerInner (u i) (∑ j ∈ t, u j) = 0 := by
        intro t ht
        induction t using Finset.induction_on with
        | empty => simp
        | @insert a t ha iht =>
          rw [sum_insert ha, fischerInner_add_right, ht a (mem_insert_self a t),
            iht fun b hb ↦ ht b (mem_insert_of_mem hb), add_zero]
      exact hsum s fun j hj ↦ horth i (mem_insert_self i s) j (mem_insert_of_mem hj)
        (fun h ↦ hi (h ▸ hj))
    have h2 : fischerInner (∑ j ∈ s, u j) (u i) = 0 := by
      rw [← fischerInner_conj_symm, h1, star_zero]
    rw [h1, h2]
    ring

/-- Pythagorean identity for the apolar norm squared over pairwise orthogonal terms. -/
theorem apolarNorm_sum_sq_of_orthogonal {σ ι : Type*} (s : Finset ι)
    (u : ι → MvPolynomial σ ℂ)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → apolarInner (u i) (u j) = 0) :
    apolarNorm (∑ i ∈ s, u i) ^ 2 = ∑ i ∈ s, apolarNorm (u i) ^ 2 := by
  simp only [apolarNorm_def]
  exact fischerNorm_sum_sq_of_orthogonal s u fun i hi j hj hij ↦ by
    simpa only [apolarInner_def] using horth j hj i hi hij.symm

/-- Decomposition of `‖P‖_a^2` as the sum of squared norms of its homogeneous components
up to any degree bound `k ≥ P.totalDegree`. -/
theorem apolarNorm_sq_eq_sum_homogeneousComponent {σ : Type*} {k : ℕ} {P : MvPolynomial σ ℂ}
    (hk : P.totalDegree ≤ k) :
    apolarNorm P ^ 2 = ∑ j ∈ range (k + 1), apolarNorm (homogeneousComponent j P) ^ 2 := by
  have hsum : P = ∑ j ∈ range (k + 1), homogeneousComponent j P := by
    calc P = ∑ j ∈ range (P.totalDegree + 1), homogeneousComponent j P :=
          (sum_homogeneousComponent P).symm
      _ = ∑ j ∈ range (k + 1), homogeneousComponent j P :=
          sum_subset (range_subset_range.mpr (Nat.succ_le_succ hk)) fun j hj hnot ↦
            homogeneousComponent_eq_zero j P (by
              have := mem_range.mp hj
              have : ¬ j < P.totalDegree + 1 := fun hlt ↦ hnot (mem_range.mpr hlt)
              omega)
  conv_lhs => rw [hsum]
  exact apolarNorm_sum_sq_of_orthogonal (range (k + 1)) (fun j ↦ homogeneousComponent j P)
    fun j₁ _ j₂ _ hne ↦ isHomogeneous_apolarInner_eq_zero_of_ne
      (homogeneousComponent_isHomogeneous j₁ P) (homogeneousComponent_isHomogeneous j₂ P) hne

private lemma mapDomain_apply_inj {α β : Type*} {f : α → β} (hf : Function.Injective f)
    (x : α →₀ ℕ) (a : α) : Finsupp.mapDomain f x (f a) = x a := by
  classical
  rw [Finsupp.mapDomain_apply, Finsupp.sum]
  simp only [Finsupp.single_apply, hf.eq_iff, Finset.sum_ite_eq']
  split_ifs with ha
  · rfl
  · exact (Finsupp.notMem_support_iff.mp ha).symm

private lemma multiFactorial_mapDomain {σ τ : Type*} (e : σ ≃ τ) (α : σ →₀ ℕ) :
    multiFactorial (Finsupp.mapDomain e α) = multiFactorial α := by
  classical
  rw [multiFactorial_def, multiFactorial_def, Finsupp.prod_mapDomain_index_inj e.injective]

/-- `fischerInner` is invariant under bijective renaming of variables. -/
theorem fischerInner_rename_equiv {σ τ : Type*} (e : σ ≃ τ)
    (p q : MvPolynomial σ ℂ) :
    fischerInner (rename e p) (rename e q) = fischerInner p q := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial α a =>
    induction q using MvPolynomial.induction_on' with
    | monomial β b =>
      rw [rename_monomial, rename_monomial, fischerInner_monomial, fischerInner_monomial,
        multiFactorial_mapDomain e α]
      have hinj : (Finsupp.mapDomain e α = Finsupp.mapDomain e β) ↔ (α = β) :=
        ⟨fun h ↦ Finsupp.mapDomain_injective e.injective h, congrArg _⟩
      simp [hinj]
    | add q₁ q₂ hq₁ hq₂ =>
      simp only [map_add, fischerInner_add_right, hq₁, hq₂]
  | add p₁ p₂ hp₁ hp₂ =>
    simp only [map_add, fischerInner_add_left, hp₁, hp₂]

/-- `fischerNorm` is invariant under bijective renaming of variables. -/
theorem fischerNorm_rename_equiv {σ τ : Type*} (e : σ ≃ τ) (p : MvPolynomial σ ℂ) :
    fischerNorm (rename e p) = fischerNorm p := by
  have hsq : fischerNorm (rename e p) ^ 2 = fischerNorm p ^ 2 := by
    rw [fischerNorm_sq_eq_re_fischerInner, fischerNorm_sq_eq_re_fischerInner,
      fischerInner_rename_equiv]
  exact (sq_eq_sq₀ (fischerNorm_nonneg _) (fischerNorm_nonneg _)).mp hsq

private lemma multiFactorial_sumElim {σ₁ σ₂ : Type*} (α : σ₁ →₀ ℕ) (β : σ₂ →₀ ℕ) :
    multiFactorial (Finsupp.mapDomain Sum.inl α + Finsupp.mapDomain Sum.inr β) =
      multiFactorial α * multiFactorial β := by
  classical
  let γ : σ₁ ⊕ σ₂ →₀ ℕ := Finsupp.mapDomain Sum.inl α + Finsupp.mapDomain Sum.inr β
  have hsupp : γ.support ⊆
      (Finsupp.mapDomain Sum.inl α).support ∪ (Finsupp.mapDomain Sum.inr β).support :=
    Finsupp.support_add
  have hdisj : Disjoint (Finsupp.mapDomain Sum.inl α).support
      (Finsupp.mapDomain Sum.inr β).support := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp (Finsupp.mapDomain_support hx1) with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp (Finsupp.mapDomain_support hx2) with ⟨b, _, h⟩
    exact Sum.inl_ne_inr h.symm
  have hγ_inl : ∀ a, γ (Sum.inl a) = α a := fun a ↦ by
    dsimp only [γ]
    have h0 : Finsupp.mapDomain (Sum.inr : σ₂ → σ₁ ⊕ σ₂) β (Sum.inl a) = 0 :=
      Finsupp.mapDomain_of_notMem_range β (Sum.inl a) (by rintro ⟨b, h⟩; exact Sum.inr_ne_inl h)
    rw [Finsupp.add_apply, mapDomain_apply_inj Sum.inl_injective, h0, add_zero]
  have hγ_inr : ∀ b, γ (Sum.inr b) = β b := fun b ↦ by
    dsimp only [γ]
    have h0 : Finsupp.mapDomain (Sum.inl : σ₁ → σ₁ ⊕ σ₂) α (Sum.inr b) = 0 :=
      Finsupp.mapDomain_of_notMem_range α (Sum.inr b) (by rintro ⟨a, h⟩; exact Sum.inl_ne_inr h)
    rw [Finsupp.add_apply, h0, mapDomain_apply_inj Sum.inr_injective, zero_add]
  have h_inl_eq : (Finsupp.mapDomain (Sum.inl : σ₁ → σ₁ ⊕ σ₂) α).support =
      α.support.image Sum.inl := by
    refine Subset.antisymm Finsupp.mapDomain_support fun x hx ↦ ?_
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    rw [Finsupp.mem_support_iff, mapDomain_apply_inj Sum.inl_injective]
    exact Finsupp.mem_support_iff.mp ha
  have h_inr_eq : (Finsupp.mapDomain (Sum.inr : σ₂ → σ₁ ⊕ σ₂) β).support =
      β.support.image Sum.inr := by
    refine Subset.antisymm Finsupp.mapDomain_support fun x hx ↦ ?_
    rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
    rw [Finsupp.mem_support_iff, mapDomain_apply_inj Sum.inr_injective]
    exact Finsupp.mem_support_iff.mp hb
  rw [multiFactorial_def,
    Finsupp.prod_of_support_subset γ hsupp _ (fun _ _ ↦ Nat.factorial_zero),
    prod_union hdisj, multiFactorial_def, multiFactorial_def]
  change (∏ x ∈ (Finsupp.mapDomain Sum.inl α).support, (γ x).factorial) *
      (∏ x ∈ (Finsupp.mapDomain Sum.inr β).support, (γ x).factorial) =
    (∏ a ∈ α.support, (α a).factorial) * ∏ b ∈ β.support, (β b).factorial
  congr 1
  · rw [h_inl_eq, prod_image fun a _ b _ h ↦ Sum.inl.inj h]
    exact prod_congr rfl fun a _ ↦ by rw [hγ_inl]
  · rw [h_inr_eq, prod_image fun a _ b _ h ↦ Sum.inr.inj h]
    exact prod_congr rfl fun b _ ↦ by rw [hγ_inr]

end OrthogonalityAndHelpers

section DisjointBlockAndDegree

/-- Product factorization of `fischerInner` over disjoint variable blocks `σ₁ ⊕ σ₂`. -/
theorem fischerInner_rename_sum_inl_mul_inr {σ₁ σ₂ : Type*}
    (A₁ A₂ : MvPolynomial σ₁ ℂ) (B₁ B₂ : MvPolynomial σ₂ ℂ) :
    fischerInner (rename Sum.inl A₁ * rename Sum.inr B₁)
        (rename Sum.inl A₂ * rename Sum.inr B₂) =
      fischerInner A₁ A₂ * fischerInner B₁ B₂ := by
  classical
  induction A₁ using MvPolynomial.induction_on' with
  | monomial α₁ a₁ =>
    induction A₂ using MvPolynomial.induction_on' with
    | monomial α₂ a₂ =>
      induction B₁ using MvPolynomial.induction_on' with
      | monomial β₁ b₁ =>
        induction B₂ using MvPolynomial.induction_on' with
        | monomial β₂ b₂ =>
          simp only [rename_monomial, monomial_mul_monomial, fischerInner_monomial]
          have hinj :
              (Finsupp.mapDomain Sum.inl α₁ + Finsupp.mapDomain Sum.inr β₁ =
                Finsupp.mapDomain Sum.inl α₂ + Finsupp.mapDomain Sum.inr β₂) ↔
              (α₁ = α₂ ∧ β₁ = β₂) := by
            constructor
            · intro h
              constructor
              · ext i
                have hi := DFunLike.congr_fun h (Sum.inl i)
                have h01 : Finsupp.mapDomain (Sum.inr : σ₂ → σ₁ ⊕ σ₂) β₁ (Sum.inl i) = 0 :=
                  Finsupp.mapDomain_of_notMem_range β₁ (Sum.inl i)
                    (by rintro ⟨b, hb⟩; exact Sum.inr_ne_inl hb)
                have h02 : Finsupp.mapDomain (Sum.inr : σ₂ → σ₁ ⊕ σ₂) β₂ (Sum.inl i) = 0 :=
                  Finsupp.mapDomain_of_notMem_range β₂ (Sum.inl i)
                    (by rintro ⟨b, hb⟩; exact Sum.inr_ne_inl hb)
                simp only [Finsupp.add_apply, mapDomain_apply_inj Sum.inl_injective,
                  h01, h02, add_zero] at hi
                exact hi
              · ext j
                have hj := DFunLike.congr_fun h (Sum.inr j)
                have h01 : Finsupp.mapDomain (Sum.inl : σ₁ → σ₁ ⊕ σ₂) α₁ (Sum.inr j) = 0 :=
                  Finsupp.mapDomain_of_notMem_range α₁ (Sum.inr j)
                    (by rintro ⟨a, ha⟩; exact Sum.inl_ne_inr ha)
                have h02 : Finsupp.mapDomain (Sum.inl : σ₁ → σ₁ ⊕ σ₂) α₂ (Sum.inr j) = 0 :=
                  Finsupp.mapDomain_of_notMem_range α₂ (Sum.inr j)
                    (by rintro ⟨a, ha⟩; exact Sum.inl_ne_inr ha)
                simp only [Finsupp.add_apply, mapDomain_apply_inj Sum.inr_injective,
                  h01, h02, zero_add] at hj
                exact hj
            · rintro ⟨rfl, rfl⟩; rfl
          by_cases h1 : α₁ = α₂ <;> by_cases h2 : β₁ = β₂
          · subst h1 h2
            rw [ite_eq_left (hinj.mpr ⟨rfl, rfl⟩), ite_eq_left rfl, ite_eq_left rfl,
              multiFactorial_sumElim]
            simp only [Nat.cast_mul, star_mul', RCLike.star_def]
            ring
          · have hne : Finsupp.mapDomain Sum.inl α₁ + Finsupp.mapDomain Sum.inr β₁ ≠
                Finsupp.mapDomain Sum.inl α₂ + Finsupp.mapDomain Sum.inr β₂ := fun h ↦
              h2 (hinj.mp h).2
            rw [ite_eq_right hne, ite_eq_right h2, mul_zero]
          · have hne : Finsupp.mapDomain Sum.inl α₁ + Finsupp.mapDomain Sum.inr β₁ ≠
                Finsupp.mapDomain Sum.inl α₂ + Finsupp.mapDomain Sum.inr β₂ := fun h ↦
              h1 (hinj.mp h).1
            rw [ite_eq_right hne, ite_eq_right h1, zero_mul]
          · have hne : Finsupp.mapDomain Sum.inl α₁ + Finsupp.mapDomain Sum.inr β₁ ≠
                Finsupp.mapDomain Sum.inl α₂ + Finsupp.mapDomain Sum.inr β₂ := fun h ↦
              h1 (hinj.mp h).1
            rw [ite_eq_right hne, ite_eq_right h1, zero_mul]
        | add B₂' B₂'' hB₂' hB₂'' =>
          simp only [map_add, mul_add, fischerInner_add_right, hB₂', hB₂'']
      | add B₁' B₁'' hB₁' hB₁'' =>
        simp only [map_add, mul_add, fischerInner_add_left, hB₁', hB₁'']
    | add A₂' A₂'' hA₂' hA₂'' =>
      simp only [map_add, add_mul, fischerInner_add_right, hA₂', hA₂'']
  | add A₁' A₁'' hA₁' hA₁'' =>
    simp only [map_add, add_mul, fischerInner_add_left, hA₁', hA₁'']

/-- Multiplicativity of `fischerNorm` over disjoint variable blocks `σ₁ ⊕ σ₂`. -/
theorem fischerNorm_rename_sum_inl_mul_inr {σ₁ σ₂ : Type*}
    (A : MvPolynomial σ₁ ℂ) (B : MvPolynomial σ₂ ℂ) :
    fischerNorm (rename Sum.inl A * rename Sum.inr B) = fischerNorm A * fischerNorm B := by
  have hsq : fischerNorm (rename Sum.inl A * rename Sum.inr B) ^ 2 =
      (fischerNorm A * fischerNorm B) ^ 2 := by
    have hA : fischerInner A A = ((fischerNorm A ^ 2 : ℝ) : ℂ) :=
      fischerInner_self_eq_fischerNorm_sq A
    have hB : fischerInner B B = ((fischerNorm B ^ 2 : ℝ) : ℂ) :=
      fischerInner_self_eq_fischerNorm_sq B
    rw [fischerNorm_sq_eq_re_fischerInner, fischerInner_rename_sum_inl_mul_inr, hA, hB,
      ← Complex.ofReal_mul]
    simp only [RCLike.re_to_complex, Complex.ofReal_re, mul_pow]
  exact (sq_eq_sq₀ (fischerNorm_nonneg _)
    (mul_nonneg (fischerNorm_nonneg A) (fischerNorm_nonneg B))).mp hsq

/-- Top homogeneous component of a nonzero polynomial is nonzero. -/
theorem homogeneousComponent_totalDegree_ne_zero {σ : Type*} {P : MvPolynomial σ ℂ}
    (hP : P ≠ 0) : homogeneousComponent P.totalDegree P ≠ 0 := by
  classical
  have hne : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP
  obtain ⟨α, hα, hmax⟩ := Finset.exists_mem_eq_sup P.support hne Finsupp.degree
  have hdeg : α.degree = P.totalDegree := hmax.symm
  intro h0
  have hc := congrArg (fun q : MvPolynomial σ ℂ ↦ q.coeff α) h0
  rw [coeff_homogeneousComponent, ite_eq_left hdeg, AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply] at hc
  exact mem_support_iff.mp hα hc

/-- Total degree of a product of nonzero polynomials over `ℂ` equals the sum of total degrees. -/
theorem totalDegree_mul_of_ne_zero {σ : Type*} {P Q : MvPolynomial σ ℂ}
    (hP : P ≠ 0) (hQ : Q ≠ 0) :
    (P * Q).totalDegree = P.totalDegree + Q.totalDegree := by
  classical
  apply le_antisymm (totalDegree_mul P Q)
  have hPt : homogeneousComponent P.totalDegree P ≠ 0 := homogeneousComponent_totalDegree_ne_zero hP
  have hQt : homogeneousComponent Q.totalDegree Q ≠ 0 := homogeneousComponent_totalDegree_ne_zero hQ
  have hPQ : homogeneousComponent P.totalDegree P * homogeneousComponent Q.totalDegree Q ≠ 0 :=
    mul_ne_zero hPt hQt
  obtain ⟨γ, hγ⟩ := MvPolynomial.support_nonempty.mpr hPQ
  have hγ_deg : γ.degree = P.totalDegree + Q.totalDegree := by
    rw [Finsupp.degree_eq_weight_one]
    exact ((homogeneousComponent_isHomogeneous P.totalDegree P).mul
      (homogeneousComponent_isHomogeneous Q.totalDegree Q)) (mem_support_iff.mp hγ)
  have hcoeff_top : (P * Q).coeff γ =
      (homogeneousComponent P.totalDegree P * homogeneousComponent Q.totalDegree Q).coeff γ := by
    rw [coeff_mul, coeff_mul]
    refine sum_congr rfl fun x hx ↦ ?_
    have hadd : x.1.degree + x.2.degree = P.totalDegree + Q.totalDegree := by
      rw [← map_add, Finset.mem_antidiagonal.mp hx, hγ_deg]
    by_cases hx1 : x.1.degree ≤ P.totalDegree
    · by_cases hx2 : x.2.degree ≤ Q.totalDegree
      · have hx1_eq : x.1.degree = P.totalDegree := by omega
        have hx2_eq : x.2.degree = Q.totalDegree := by omega
        rw [coeff_homogeneousComponent, ite_eq_left hx1_eq, coeff_homogeneousComponent,
          ite_eq_left hx2_eq]
      · have hq0 : Q.coeff x.2 = 0 :=
          coeff_eq_zero_of_totalDegree_lt (not_le.mp hx2)
        have hqt0 : (homogeneousComponent Q.totalDegree Q).coeff x.2 = 0 := by
          rw [coeff_homogeneousComponent, ite_eq_right (by omega)]
        rw [hq0, hqt0, mul_zero, mul_zero]
    · have hp0 : P.coeff x.1 = 0 :=
        coeff_eq_zero_of_totalDegree_lt (not_le.mp hx1)
      have hpt0 : (homogeneousComponent P.totalDegree P).coeff x.1 = 0 := by
        rw [coeff_homogeneousComponent, ite_eq_right (by omega)]
      rw [hp0, hpt0, zero_mul, zero_mul]
  have hγ_in : γ ∈ (P * Q).support := by
    rw [mem_support_iff, hcoeff_top]
    exact mem_support_iff.mp hγ
  rw [← hγ_deg]
  exact le_totalDegree hγ_in

/-- Homogeneity is preserved under any variable-renaming map `f : σ → τ`. -/
theorem isHomogeneous_rename {σ τ R : Type*} [CommSemiring R] (f : σ → τ) {n : ℕ}
    {p : MvPolynomial σ R} (hp : p.IsHomogeneous n) : (rename f p).IsHomogeneous n := by
  have heq : (rename f : MvPolynomial σ R →ₐ[R] MvPolynomial τ R) = aeval (fun i ↦ X (f i)) :=
    algHom_ext fun i ↦ by simp
  rw [heq, ← one_mul n]
  exact hp.aeval _ fun i ↦ isHomogeneous_X R (f i)

/-- Subtraction law for `apolarInner` in its first argument. -/
theorem apolarInner_sub_left {σ : Type*} (P₁ P₂ Q : MvPolynomial σ ℂ) :
    apolarInner (P₁ - P₂) Q = apolarInner P₁ Q - apolarInner P₂ Q := by
  rw [apolarInner_def, fischerInner_sub_right, ← apolarInner_def, ← apolarInner_def]

/-- Subtraction law for `apolarInner` in its second argument. -/
theorem apolarInner_sub_right {σ : Type*} (P Q₁ Q₂ : MvPolynomial σ ℂ) :
    apolarInner P (Q₁ - Q₂) = apolarInner P Q₁ - apolarInner P Q₂ := by
  rw [apolarInner_def, fischerInner_sub_left, ← apolarInner_def, ← apolarInner_def]

/-- Triangle inequality for `apolarNorm`. -/
theorem apolarNorm_add_le {σ : Type*} (P Q : MvPolynomial σ ℂ) :
    apolarNorm (P + Q) ≤ apolarNorm P + apolarNorm Q :=
  fischerNorm_add_le P Q

/-- `apolarNorm` is invariant under bijective variable renaming. -/
theorem apolarNorm_rename_equiv {σ τ : Type*} (e : σ ≃ τ) (P : MvPolynomial σ ℂ) :
    apolarNorm (rename e P) = apolarNorm P :=
  fischerNorm_rename_equiv e P

/-- Multiplicativity of `apolarNorm` over disjoint variable blocks `σ₁ ⊕ σ₂`. -/
theorem apolarNorm_rename_sum_inl_mul_inr {σ₁ σ₂ : Type*}
    (A : MvPolynomial σ₁ ℂ) (B : MvPolynomial σ₂ ℂ) :
    apolarNorm (rename Sum.inl A * rename Sum.inr B) = apolarNorm A * apolarNorm B :=
  fischerNorm_rename_sum_inl_mul_inr A B

end DisjointBlockAndDegree

section Section2AndCounterexample

/-- Bombieri's inequality when one polynomial `f` is homogeneous of degree `m` and `P` is
arbitrary: `‖P‖_a * ‖f‖_a ≤ ‖P * f‖_a`. -/
theorem oneHomog_bombieri_ineq {σ : Type*} (P f : MvPolynomial σ ℂ) {m : ℕ}
    (hf : f.IsHomogeneous m) :
    apolarNorm P * apolarNorm f ≤ apolarNorm (P * f) := by
  rw [apolarNorm_def, apolarNorm_def, apolarNorm_def, mul_comm P f, mul_comm (fischerNorm P)]
  exact mul_fischerNorm_le_fischerNorm_mul hf P

/-- Multilinear Bombieri inequality for `s` homogeneous polynomials `f^{(0)}, ..., f^{(s-1)}`:
`∏ i, ‖f^{(i)}‖_a ≤ ‖∏ i, f^{(i)}‖_a`. -/
theorem multiHomog_bombieri_ineq {σ : Type*} (s : ℕ) (f : Fin s → MvPolynomial σ ℂ)
    (n : Fin s → ℕ) (hf : ∀ i, (f i).IsHomogeneous (n i)) :
    ∏ i, apolarNorm (f i) ≤ apolarNorm (∏ i, f i) := by
  induction s with
  | zero =>
    simp only [univ_eq_empty, prod_empty, apolarNorm_def]
    have h1 : (1 : MvPolynomial σ ℂ) = monomial 0 1 := rfl
    rw [h1, fischerNorm_monomial]
    simp only [norm_one, multiFactorial_zero, Nat.cast_one, Real.sqrt_one, mul_one, le_refl]
  | succ s ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have hprod_hom : (∏ i : Fin s, f i.succ).IsHomogeneous (∑ i : Fin s, n i.succ) := by
      clear ih
      induction s with
      | zero => simp [isHomogeneous_one]
      | succ k ihk =>
        rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
        exact (hf _).mul (ihk (fun j ↦ f j.succ) (fun j ↦ n j.succ) (fun j ↦ hf _))
    have hstep := oneHomog_bombieri_ineq (f 0) (∏ i : Fin s, f i.succ) hprod_hom
    have hih := ih (fun i ↦ f i.succ) (fun i ↦ n i.succ) fun i ↦ hf i.succ
    calc apolarNorm (f 0) * ∏ i : Fin s, apolarNorm (f i.succ)
        ≤ apolarNorm (f 0) * apolarNorm (∏ i : Fin s, f i.succ) :=
          mul_le_mul_of_nonneg_left hih (apolarNorm_nonneg _)
      _ ≤ apolarNorm (f 0 * ∏ i : Fin s, f i.succ) := hstep

/-- Counterexample showing constant-`1` supermultiplicativity fails for inhomogeneous
polynomials: `(x - 1)(x + 1) = x^2 - 1` satisfies `‖x - 1‖_a^2 * ‖x + 1‖_a^2 = 4` and
`‖(x - 1)(x + 1)‖_a^2 = 3`. -/
theorem counterexample_inhomogeneous_bombieri :
    let P : MvPolynomial (Fin 1) ℂ := X 0 - 1
    let Q : MvPolynomial (Fin 1) ℂ := X 0 + 1
    apolarNorm P ^ 2 * apolarNorm Q ^ 2 = 4 ∧
      apolarNorm (P * Q) ^ 2 = 3 ∧
      apolarNorm (P * Q) < apolarNorm P * apolarNorm Q := by
  intro P Q
  have h01 : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 1 := fun h ↦ by
    simpa using DFunLike.congr_fun h 0
  have h02 : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 2 := fun h ↦ by
    simpa using DFunLike.congr_fun h 0
  have h1 : (1 : MvPolynomial (Fin 1) ℂ) = monomial 0 1 := rfl
  have hm1 : -(1 : MvPolynomial (Fin 1) ℂ) = monomial 0 (-1) := by
    rw [h1, map_neg]
  have hx : (X (0 : Fin 1) : MvPolynomial (Fin 1) ℂ) = monomial (Finsupp.single 0 1) 1 := rfl
  have hx2 : (X (0 : Fin 1) ^ 2 : MvPolynomial (Fin 1) ℂ) = monomial (Finsupp.single 0 2) 1 :=
    X_pow_eq_monomial
  have hP_sq : apolarNorm P ^ 2 = 2 := by
    rw [apolarNorm_sq_eq_re_apolarInner]
    dsimp only [P]
    rw [sub_eq_add_neg, hm1, hx, apolarInner_add_left, apolarInner_add_right, apolarInner_add_right]
    simp only [apolarInner_monomial, ↓reduceIte, ite_eq_right h01, ite_eq_right h01.symm,
      multiFactorial_single, Nat.factorial_one, Nat.cast_one, mul_one, star_one, add_zero,
      zero_add, multiFactorial_zero, star_neg, mul_neg, neg_neg, Complex.add_re,
      Complex.one_re]
    norm_num
  have hQ_sq : apolarNorm Q ^ 2 = 2 := by
    rw [apolarNorm_sq_eq_re_apolarInner]
    dsimp only [Q]
    rw [h1, hx, apolarInner_add_left, apolarInner_add_right, apolarInner_add_right]
    simp only [apolarInner_monomial, ↓reduceIte, ite_eq_right h01, ite_eq_right h01.symm,
      multiFactorial_single, Nat.factorial_one, Nat.cast_one, mul_one, star_one, add_zero,
      zero_add, multiFactorial_zero, Complex.add_re, Complex.one_re]
    norm_num
  have hPQ : P * Q = X 0 ^ 2 - 1 := by
    dsimp only [P, Q]; ring
  have hPQ_sq : apolarNorm (P * Q) ^ 2 = 3 := by
    rw [hPQ, apolarNorm_sq_eq_re_apolarInner, sub_eq_add_neg, hm1, hx2,
      apolarInner_add_left, apolarInner_add_right, apolarInner_add_right]
    simp only [apolarInner_monomial, ↓reduceIte, ite_eq_right h02, ite_eq_right h02.symm,
      multiFactorial_single, Nat.factorial_two, Nat.cast_ofNat, mul_one, star_one, add_zero,
      zero_add, multiFactorial_zero, Nat.cast_one, star_neg, mul_neg, neg_neg,
      Complex.add_re, Complex.one_re]
    norm_num
  refine ⟨by rw [hP_sq, hQ_sq]; norm_num, hPQ_sq, ?_⟩
  have hlt : apolarNorm (P * Q) ^ 2 < (apolarNorm P * apolarNorm Q) ^ 2 := by
    rw [mul_pow, hPQ_sq, hP_sq, hQ_sq]
    norm_num
  by_contra! hle
  have := pow_le_pow_left₀ (mul_nonneg (apolarNorm_nonneg P) (apolarNorm_nonneg Q)) hle 2
  linarith

end Section2AndCounterexample

end Papers.arxiv_2403_10584
