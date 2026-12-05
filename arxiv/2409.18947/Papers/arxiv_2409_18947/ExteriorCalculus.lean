module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrés Rubiano, Armando Reyes, "Smooth
   geometry of skew PBW extensions over commutative polynomial rings I", arXiv:2409.18947,
   https://arxiv.org/abs/2409.18947v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Noncommutative.TwistedExteriorSmoothness
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2409_18947.Defs

/-!
# Universal Lifting, Twisted Derivations, and Smoothness for Skew PBW Extensions

This module develops universal algebra-homomorphism and twisted-derivation lifting on
`SkewPBW.IsSkewPBWExtension` over polynomial base rings, together with PBW-basis
connectedness and the differential-smoothness bridge to `TwistedMultiDerivation` and
`IsDifferentiallySmooth`.

## Main declarations

- `Papers.arxiv_2409_18947.spbw_algHom_ext`,
  `Papers.arxiv_2409_18947.spbw_eq_of_twistedLeibniz`,
  `Papers.arxiv_2409_18947.spbw_twistedDeriv_intertwine`,
  `Papers.arxiv_2409_18947.spbw_twistedDeriv_comm`.
- `Papers.arxiv_2409_18947.spbwLiftAlgHom`,
  `Papers.arxiv_2409_18947.singleVarLiftAlgHom`,
  `Papers.arxiv_2409_18947.singleVarLiftAlgEquiv`,
  `Papers.arxiv_2409_18947.twoVarLiftAlgHom`,
  `Papers.arxiv_2409_18947.twoVarLiftAlgEquiv`.
- `Papers.arxiv_2409_18947.spbwTwistedDeriv`,
  `Papers.arxiv_2409_18947.singleVarTwistedDeriv`,
  `Papers.arxiv_2409_18947.twoVarTwistedDeriv`.

## Source correspondence

- `arXiv:2409.18947v1` (`main.tex`):
  - General twisted exterior calculus and Leibniz-compatibility lifting of `∂_t` and `∂_{x_i}`
    used across Sections 3–4.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_18947

open DifferentialCalculus SkewPBW

section PBWUniversal

private lemma finsupp_split_min_gen {M : Type*} [Monoid M] {n : ℕ} (y : Fin n → M)
    {α : Fin n →₀ ℕ} (hα : α ≠ 0) :
    let i₀ := α.support.min' (Finsupp.support_nonempty_iff.mpr hα)
    let α' := α - Finsupp.single i₀ 1
    α i₀ ≠ 0 ∧ Finsupp.single i₀ 1 + α' = α ∧ α'.degree + 1 = α.degree ∧
      (∀ m : Fin n, α' m ≠ 0 → i₀ ≤ m) ∧ monomial y α = y i₀ * monomial y α' := by
  have hne := Finsupp.support_nonempty_iff.mpr hα
  let i₀ := α.support.min' hne
  let α' := α - Finsupp.single i₀ 1
  have hi₀ : α i₀ ≠ 0 := Finsupp.mem_support_iff.mp (Finset.min'_mem _ hne)
  have hα_eq : Finsupp.single i₀ 1 + α' = α := by
    ext m; by_cases hm : m = i₀ <;> simp [α', hm]; omega
  have hdeg : α'.degree + 1 = α.degree := by
    have hs : (Finsupp.single i₀ 1).degree + α'.degree = α.degree := by rw [← map_add, hα_eq]
    simp only [Finsupp.degree_single] at hs; omega
  have hle : ∀ m : Fin n, α' m ≠ 0 → i₀ ≤ m := fun m hm ↦ by_contra fun hlt ↦
    hlt (Finset.min'_le _ m (Finsupp.mem_support_iff.mpr fun h0 ↦ by simp [α', h0] at hm))
  exact ⟨hi₀, hα_eq, hdeg, hle,
    by conv_lhs => rw [← hα_eq]; exact (mul_monomial_of_le y hle).symm⟩

private lemma finsupp_finset_sum_apply {α β κ : Type*} [AddCommMonoid β] (s : Finset κ)
    (f : κ → α →₀ β) (a : α) : (∑ c ∈ s, f c) a = ∑ c ∈ s, f c a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih => rw [Finset.sum_insert hc, Finset.sum_insert hc, Finsupp.add_apply, ih]

private lemma finsupp_exists_mem_support_of_sum {α β κ : Type*} [AddCommMonoid β]
    {s : Finset κ} {f : κ → α →₀ β} {a : α} (ha : a ∈ (∑ c ∈ s, f c).support) :
    ∃ c ∈ s, a ∈ (f c).support := by
  have hne : ∑ c ∈ s, f c a ≠ 0 := by
    rw [← finsupp_finset_sum_apply]; exact Finsupp.mem_support_iff.mp ha
  obtain ⟨c, hc, hca⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact ⟨c, hc, Finsupp.mem_support_iff.mpr hca⟩

private lemma algHom_monomial {k A B : Type*} [CommSemiring k] [Semiring A] [Algebra k A]
    [Semiring B] [Algebra k B] (f : A →ₐ[k] B) {n : ℕ} (x : Fin n → A) (α : Fin n →₀ ℕ) :
    f (monomial x α) = monomial (fun i ↦ f (x i)) α := by
  rw [monomial_def, monomial_def, map_list_prod]
  congr 1; rw [List.map_ofFn]
  exact List.ofFn_inj.mpr (funext fun i ↦ map_pow f (x i) (α i))

private lemma finsupp_degree_pos_of_ne_zero {n : ℕ} {α : Fin n →₀ ℕ} (hα : α ≠ 0) :
    0 < α.degree := by
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hα
  exact Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi)

private lemma eq_zero_of_degree_zero {n : ℕ} {α : Fin n →₀ ℕ} (h : α.degree = 0) : α = 0 := by
  by_contra h0; exact absurd h (finsupp_degree_pos_of_ne_zero h0).ne'

/-- Uniqueness of `k`-algebra homomorphisms out of a skew PBW extension `A` determined on the
base `ι` and generators `x`. -/
theorem spbw_algHom_ext {k R A B : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    [Ring A] [Algebra k A] [Semiring B] [Algebra k B]
    {ι : R →ₐ[k] A} {n : ℕ} {x : Fin n → A} (h : IsSkewPBWExtension ι.toRingHom n x)
    {f g : A →ₐ[k] B} (hι : ∀ r : R, f (ι r) = g (ι r))
    (hx : ∀ i : Fin n, f (x i) = g (x i)) : f = g := by
  ext a
  conv_lhs => rw [h.coords_spec a]
  conv_rhs => rw [h.coords_spec a]
  rw [map_finsuppSum, map_finsuppSum]
  refine Finsupp.sum_congr fun α _ ↦ ?_
  change f (ι (h.coords a α) * monomial x α) = g (ι (h.coords a α) * monomial x α)
  rw [map_mul, map_mul, hι, algHom_monomial, algHom_monomial, funext hx]

/-- Specialization of `spbw_algHom_ext` when the base ring is `Polynomial k`. -/
theorem spbw_poly_algHom_ext {k A B : Type*} [CommRing k] [Ring A] [Algebra k A]
    [Semiring B] [Algebra k B] {ι : Polynomial k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    (h : IsSkewPBWExtension ι.toRingHom n x) {f g : A →ₐ[k] B}
    (hX : f (ι Polynomial.X) = g (ι Polynomial.X))
    (hx : ∀ i : Fin n, f (x i) = g (x i)) : f = g :=
  spbw_algHom_ext h
    (fun r ↦ AlgHom.congr_fun (Polynomial.algHom_ext (f := f.comp ι) (g := g.comp ι) hX) r) hx

/-- Specialization of `spbw_algHom_ext` when the base ring is `MvPolynomial (Fin m) k`. -/
theorem spbw_mvPoly_algHom_ext {k A B : Type*} [CommRing k] [Ring A] [Algebra k A]
    [Semiring B] [Algebra k B] {m n : ℕ} {ι : MvPolynomial (Fin m) k →ₐ[k] A} {x : Fin n → A}
    (h : IsSkewPBWExtension ι.toRingHom n x) {f g : A →ₐ[k] B}
    (hX : ∀ j : Fin m, f (ι (MvPolynomial.X j)) = g (ι (MvPolynomial.X j)))
    (hx : ∀ i : Fin n, f (x i) = g (x i)) : f = g :=
  spbw_algHom_ext h
    (fun r ↦ AlgHom.congr_fun (MvPolynomial.algHom_ext (f := f.comp ι) (g := g.comp ι) hX) r) hx

private lemma twistedLeibniz_sub {k A B : Type*} [CommSemiring k] [Ring A] [Algebra k A]
    [Ring B] [Algebra k B] (γ θ : A →ₐ[k] B) {F₁ F₂ : A →ₗ[k] B}
    (hF₁ : ∀ a b : A, F₁ (a * b) = F₁ a * γ b + θ a * F₁ b)
    (hF₂ : ∀ a b : A, F₂ (a * b) = F₂ a * γ b + θ a * F₂ b) (a b : A) :
    (F₁ - F₂) (a * b) = (F₁ - F₂) a * γ b + θ a * (F₁ - F₂) b := by
  simp only [LinearMap.sub_apply, hF₁, hF₂, sub_mul, mul_sub]; abel

private lemma twistedLeibniz_one_eq_zero {k A B : Type*} [CommSemiring k] [Ring A]
    [Algebra k A] [Ring B] [Algebra k B] (γ θ : A →ₐ[k] B) (G : A →ₗ[k] B)
    (hG : ∀ a b : A, G (a * b) = G a * γ b + θ a * G b) : G 1 = 0 := by
  have h1 := hG 1 1
  rw [one_mul, map_one γ, map_one θ, mul_one, one_mul] at h1
  exact (add_left_cancel (by simpa using h1 : G 1 + 0 = G 1 + G 1)).symm

private lemma twistedLeibniz_pow_eq_zero {k A B : Type*} [CommSemiring k] [Ring A]
    [Algebra k A] [Ring B] [Algebra k B] (γ θ : A →ₐ[k] B) (G : A →ₗ[k] B)
    (hG : ∀ a b : A, G (a * b) = G a * γ b + θ a * G b) (hG1 : G 1 = 0)
    {a : A} (ha : G a = 0) (m : ℕ) : G (a ^ m) = 0 := by
  induction m with
  | zero => simpa [pow_zero] using hG1
  | succ m ih => rw [pow_succ, hG, ih, ha, zero_mul, mul_zero, add_zero]

/-- Uniqueness of `k`-linear maps out of a skew PBW extension `A` satisfying the same
`(γ, θ)`-twisted Leibniz rule and agreeing on `ι` and `x`. -/
theorem spbw_eq_of_twistedLeibniz {k R A B : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    {ι : R →ₐ[k] A} {n : ℕ} {x : Fin n → A} (h : IsSkewPBWExtension ι.toRingHom n x)
    (γ θ : A →ₐ[k] B) (F₁ F₂ : A →ₗ[k] B)
    (hF₁ : ∀ a b : A, F₁ (a * b) = F₁ a * γ b + θ a * F₁ b)
    (hF₂ : ∀ a b : A, F₂ (a * b) = F₂ a * γ b + θ a * F₂ b)
    (hι : ∀ r : R, F₁ (ι r) = F₂ (ι r))
    (hx : ∀ i : Fin n, F₁ (x i) = F₂ (x i)) : F₁ = F₂ := by
  let G : A →ₗ[k] B := F₁ - F₂
  have hG := twistedLeibniz_sub γ θ hF₁ hF₂
  have hG_ι : ∀ r : R, G (ι r) = 0 := fun r ↦ sub_eq_zero.mpr (hι r)
  have hG1 : G 1 = 0 := by simpa using hG_ι 1
  have hG_mon : ∀ α : Fin n →₀ ℕ, G (monomial x α) = 0 := fun α ↦ by
    rw [monomial_def]
    have hlist : ∀ l : List A, (∀ y ∈ l, G y = 0) → G l.prod = 0 := fun l hl ↦ by
      induction l with
      | nil => exact hG1
      | cons y l ih =>
        rw [List.prod_cons, hG, hl y List.mem_cons_self,
          ih fun z hz ↦ hl z (List.mem_cons_of_mem y hz), zero_mul, mul_zero, add_zero]
    refine hlist _ fun y hy ↦ ?_
    rcases List.mem_ofFn.mp hy with ⟨i, rfl⟩
    exact twistedLeibniz_pow_eq_zero γ θ G hG hG1 (sub_eq_zero.mpr (hx i)) (α i)
  ext a
  rw [← sub_eq_zero]; change G a = 0
  conv_lhs => rw [h.coords_spec a, Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  change G (ι (h.coords a α) * monomial x α) = 0
  rw [hG, hG_ι, hG_mon, zero_mul, mul_zero, add_zero]

/-- Specialization of `spbw_eq_of_twistedLeibniz` over `Polynomial k` checking only
`Polynomial.X` and `x`. -/
theorem spbw_poly_eq_of_twistedLeibniz {k A B : Type*} [CommRing k] [Ring A] [Algebra k A]
    [Ring B] [Algebra k B] {ι : Polynomial k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    (h : IsSkewPBWExtension ι.toRingHom n x) (γ θ : A →ₐ[k] B) (F₁ F₂ : A →ₗ[k] B)
    (hF₁ : ∀ a b : A, F₁ (a * b) = F₁ a * γ b + θ a * F₁ b)
    (hF₂ : ∀ a b : A, F₂ (a * b) = F₂ a * γ b + θ a * F₂ b)
    (hX : F₁ (ι Polynomial.X) = F₂ (ι Polynomial.X))
    (hx : ∀ i : Fin n, F₁ (x i) = F₂ (x i)) : F₁ = F₂ := by
  refine spbw_eq_of_twistedLeibniz h γ θ F₁ F₂ hF₁ hF₂ (fun r ↦ ?_) hx
  let G : A →ₗ[k] B := F₁ - F₂
  have hG := twistedLeibniz_sub γ θ hF₁ hF₂
  have hG1 := twistedLeibniz_one_eq_zero γ θ G hG
  rw [← sub_eq_zero]; change G (ι r) = 0
  induction r using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | monomial d c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.algebraMap_eq, map_mul,
      AlgHom.commutes, ← Algebra.smul_def, map_smul, map_pow,
      twistedLeibniz_pow_eq_zero γ θ G hG hG1 (sub_eq_zero.mpr hX) d, smul_zero]

/-- Specialization of `spbw_eq_of_twistedLeibniz` over `MvPolynomial (Fin m) k` checking only
`MvPolynomial.X j` and `x`. -/
theorem spbw_mvPoly_eq_of_twistedLeibniz {k A B : Type*} [CommRing k] [Ring A] [Algebra k A]
    [Ring B] [Algebra k B] {m n : ℕ} {ι : MvPolynomial (Fin m) k →ₐ[k] A} {x : Fin n → A}
    (h : IsSkewPBWExtension ι.toRingHom n x) (γ θ : A →ₐ[k] B) (F₁ F₂ : A →ₗ[k] B)
    (hF₁ : ∀ a b : A, F₁ (a * b) = F₁ a * γ b + θ a * F₁ b)
    (hF₂ : ∀ a b : A, F₂ (a * b) = F₂ a * γ b + θ a * F₂ b)
    (hX : ∀ j : Fin m, F₁ (ι (MvPolynomial.X j)) = F₂ (ι (MvPolynomial.X j)))
    (hx : ∀ i : Fin n, F₁ (x i) = F₂ (x i)) : F₁ = F₂ := by
  refine spbw_eq_of_twistedLeibniz h γ θ F₁ F₂ hF₁ hF₂ (fun r ↦ ?_) hx
  let G : A →ₗ[k] B := F₁ - F₂
  have hG := twistedLeibniz_sub γ θ hF₁ hF₂
  have hG1 := twistedLeibniz_one_eq_zero γ θ G hG
  rw [← sub_eq_zero]; change G (ι r) = 0
  induction r using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, ι.commutes, Algebra.algebraMap_eq_smul_one, map_smul,
      hG1, smul_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p j hp =>
    have hGj : G (ι (MvPolynomial.X j)) = 0 := sub_eq_zero.mpr (hX j)
    rw [map_mul, hG, hp, hGj, zero_mul, mul_zero, add_zero]

/-- Intertwining identity `D (γ a) = q • γ (D a)` deduced from generator checks via
`spbw_eq_of_twistedLeibniz`. -/
theorem spbw_twistedDeriv_intertwine {k R A : Type*} [CommRing k] [Ring R] [Algebra k R]
    [Ring A] [Algebra k A] {ι : R →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    (h : IsSkewPBWExtension ι.toRingHom n x) (ν γ : A →ₐ[k] A) (D : A →ₗ[k] A) (q : k)
    (hνγ : ∀ a : A, ν (γ a) = γ (ν a))
    (hD : ∀ a b : A, D (a * b) = D a * b + ν a * D b)
    (hι : ∀ r : R, D (γ (ι r)) = q • γ (D (ι r)))
    (hx : ∀ i : Fin n, D (γ (x i)) = q • γ (D (x i))) :
    ∀ a : A, D (γ a) = q • γ (D a) := by
  have heq : D.comp γ.toLinearMap = q • (γ.toLinearMap.comp D) :=
    spbw_eq_of_twistedLeibniz h γ (γ.comp ν) _ _
      (fun a b ↦ by simp [hD, hνγ])
      (fun a b ↦ by simp [hD, smul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm])
      hι hx
  exact LinearMap.congr_fun heq

private lemma twistedDeriv_comm_leibniz {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    (ν₁ ν₂ : A →ₐ[k] A) (D₁ D₂ : A →ₗ[k] A) (lam μ : k) (hlam : lam * μ = 1)
    (hν : ∀ a : A, ν₁ (ν₂ a) = ν₂ (ν₁ a))
    (hD₁ : ∀ a b : A, D₁ (a * b) = D₁ a * b + ν₁ a * D₁ b)
    (hD₂ : ∀ a b : A, D₂ (a * b) = D₂ a * b + ν₂ a * D₂ b)
    (hD₁ν₂ : ∀ a : A, D₁ (ν₂ a) = lam • ν₂ (D₁ a))
    (hD₂ν₁ : ∀ a : A, D₂ (ν₁ a) = μ • ν₁ (D₂ a)) :
    let F : A →ₗ[k] A := D₁.comp D₂ - lam • (D₂.comp D₁)
    ∀ a b : A, F (a * b) = F a * b + ν₁ (ν₂ a) * F b := fun a b ↦ by
  have h1 : D₁ (D₂ (a * b)) = D₁ (D₂ a) * b + ν₁ (D₂ a) * D₁ b +
      (lam • ν₂ (D₁ a)) * D₂ b + ν₁ (ν₂ a) * D₁ (D₂ b) := by
    rw [hD₂, map_add, hD₁, hD₁, hD₁ν₂]; abel
  have h2 : lam • D₂ (D₁ (a * b)) = (lam • D₂ (D₁ a)) * b + lam • (ν₂ (D₁ a) * D₂ b) +
      (lam * μ) • (ν₁ (D₂ a) * D₁ b) + ν₁ (ν₂ a) * (lam • D₂ (D₁ b)) := by
    rw [hD₁, map_add, hD₂, hD₂, hD₂ν₁, hν a]
    simp only [smul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]; abel
  change D₁ (D₂ (a * b)) - lam • D₂ (D₁ (a * b)) =
    (D₁ (D₂ a) - lam • D₂ (D₁ a)) * b + ν₁ (ν₂ a) * (D₁ (D₂ b) - lam • D₂ (D₁ b))
  rw [h1, h2, hlam, one_smul]
  simp only [Algebra.smul_mul_assoc, sub_mul, mul_sub]; abel

/-- Skew-commutativity `D₁ (D₂ a) = lam • D₂ (D₁ a)` deduced from generator checks via
`spbw_eq_of_twistedLeibniz`. -/
theorem spbw_twistedDeriv_comm {k R A : Type*} [CommRing k] [Ring R] [Algebra k R]
    [Ring A] [Algebra k A] {ι : R →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    (h : IsSkewPBWExtension ι.toRingHom n x) (ν₁ ν₂ : A →ₐ[k] A) (D₁ D₂ : A →ₗ[k] A)
    (lam μ : k) (hlam : lam * μ = 1) (hν : ∀ a : A, ν₁ (ν₂ a) = ν₂ (ν₁ a))
    (hD₁ : ∀ a b : A, D₁ (a * b) = D₁ a * b + ν₁ a * D₁ b)
    (hD₂ : ∀ a b : A, D₂ (a * b) = D₂ a * b + ν₂ a * D₂ b)
    (hD₁ν₂ : ∀ a : A, D₁ (ν₂ a) = lam • ν₂ (D₁ a))
    (hD₂ν₁ : ∀ a : A, D₂ (ν₁ a) = μ • ν₁ (D₂ a))
    (hι : ∀ r : R, D₁ (D₂ (ι r)) = lam • D₂ (D₁ (ι r)))
    (hx : ∀ i : Fin n, D₁ (D₂ (x i)) = lam • D₂ (D₁ (x i))) :
    ∀ a : A, D₁ (D₂ a) = lam • D₂ (D₁ a) := by
  have hF0 : D₁.comp D₂ - lam • (D₂.comp D₁) = 0 :=
    spbw_eq_of_twistedLeibniz h (AlgHom.id k A) (ν₁.comp ν₂) _ 0
      (twistedDeriv_comm_leibniz ν₁ ν₂ D₁ D₂ lam μ hlam hν hD₁ hD₂ hD₁ν₂ hD₂ν₁)
      (fun a b ↦ by simp) (fun r ↦ by simp [hι r]) (fun i ↦ by simp [hx i])
  exact fun a ↦ sub_eq_zero.mp (LinearMap.congr_fun hF0 a)

end PBWUniversal

section LiftAlgHom

private lemma spbw_var_mul_ι_monomial {R A : Type*} [Ring R] [Ring A] {ι : R →+* A}
    {n : ℕ} {x : Fin n → A} (h : IsSkewPBWExtension ι n x) (i : Fin n) (q : R)
    (β : Fin n →₀ ℕ) :
    x i * (ι q * monomial x β) =
      ι (h.sigma i q) * (x i * monomial x β) + ι (h.delta i q) * monomial x β := by
  rw [← mul_assoc, h.mul_ι_eq i q, add_mul, mul_assoc]

private lemma spbw_var_mul_lead {R A : Type*} [Ring R] [Ring A] {ι : R →+* A}
    {n : ℕ} {x : Fin n → A} (h : IsSkewPBWExtension ι n x) {i₀ i : Fin n}
    (hi₀_lt : i₀ < i) {α' α : Fin n →₀ ℕ} (hα_eq : Finsupp.single i₀ 1 + α' = α)
    (hi₀_le : ∀ m : Fin n, α' m ≠ 0 → i₀ ≤ m) (c : R) :
    x i₀ * (ι c * monomial x (α' + Finsupp.single i 1)) =
      ι (h.sigma i₀ c) * monomial x (α + Finsupp.single i 1) +
        ι (h.delta i₀ c) * monomial x (α' + Finsupp.single i 1) := by
  rw [← mul_assoc, h.mul_ι_eq i₀ c, add_mul, mul_assoc, mul_monomial_of_le x (fun m hm ↦ by
    rw [Finsupp.add_apply] at hm; rcases eq_or_ne m i with rfl | hmi
    · exact hi₀_lt.le
    · simp only [Finsupp.single_eq_of_ne hmi, add_zero] at hm; exact hi₀_le m hm),
    ← add_assoc, hα_eq]

private lemma spbw_var_mul_rem {R A : Type*} [Ring R] [Ring A] {ι : R →+* A}
    {n : ℕ} {x : Fin n → A} (h : IsSkewPBWExtension ι n x) (i₀ i : Fin n)
    {α' α : Fin n →₀ ℕ} (hmon_eq : monomial x α = x i₀ * monomial x α') :
    x i * monomial x α =
      ι (h.mulVarCoeff i₀ i) * (x i₀ * (x i * monomial x α')) +
        (ι (h.mulVarR0 i₀ i) * monomial x α' +
          ∑ l : Fin n, ι (h.mulVarRk i₀ i l) * (x l * monomial x α')) := by
  calc x i * monomial x α = (x i * x i₀) * monomial x α' := by rw [hmon_eq, mul_assoc]
    _ = _ := by
      rw [sub_eq_iff_eq_add'.mp (h.mul_var_eq i₀ i), add_mul, add_mul, Finset.sum_mul]
      simp only [mul_assoc]

private lemma spbw_var_mul_monomial_deg {R A : Type*} [Ring R] [Ring A] {ι : R →+* A}
    {n : ℕ} {x : Fin n → A} (h : IsSkewPBWExtension ι n x) :
    ∀ (d : ℕ) (α : Fin n →₀ ℕ), α.degree ≤ d → ∀ i : Fin n,
      ∃ (c : R) (rem : A),
        x i * monomial x α = ι c * monomial x (α + Finsupp.single i 1) + rem ∧
          ∀ γ ∈ (h.coords rem).support, γ.degree ≤ α.degree := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro α hαd i
    let S := Finset.univ.filter (fun m : Fin n ↦ m < i ∧ α m ≠ 0)
    by_cases hS : S.Nonempty
    · have hne : α.support.Nonempty :=
        let ⟨m, hm⟩ := hS; ⟨m, Finsupp.mem_support_iff.mpr (Finset.mem_filter.mp hm).2.2⟩
      obtain ⟨_, hα_eq, hdeg_α', hi₀_le, hmon_eq⟩ :=
        finsupp_split_min_gen x (Finsupp.support_nonempty_iff.mp hne)
      set i₀ := α.support.min' hne
      set α' := α - Finsupp.single i₀ 1
      have hi₀_lt : i₀ < i := let ⟨m, hm⟩ := hS
        (Finset.min'_le _ m (Finsupp.mem_support_iff.mpr (Finset.mem_filter.mp hm).2.2)).trans_lt
          (Finset.mem_filter.mp hm).2.1
      have hih : ∀ (l : Fin n) (β : Fin n →₀ ℕ), β.degree ≤ α'.degree →
          ∀ γ ∈ (h.coords (x l * monomial x β)).support, γ.degree ≤ β.degree + 1 := by
        intro l β hβ γ hγ
        obtain ⟨cβ, remβ, hcβ, hremβ⟩ := ih β.degree (by omega) β le_rfl l
        rw [hcβ, h.coords_add] at hγ
        rcases Finset.mem_union.mp (Finsupp.support_add hγ) with h1 | h2
        · rw [h.coords_ι_mul_monomial] at h1
          obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset h1); simp
        · exact (hremβ γ h2).trans (Nat.le_succ _)
      obtain ⟨c₁, rem₁, hc₁, hrem₁⟩ := ih α'.degree (by omega) α' le_rfl i
      have hrem₁_mul : ∀ γ ∈ (h.coords (x i₀ * rem₁)).support, γ.degree ≤ α.degree := by
        intro γ hγ
        have hsum : x i₀ * rem₁ =
            ∑ β ∈ (h.coords rem₁).support, x i₀ * (ι (h.coords rem₁ β) * monomial x β) := by
          conv_lhs => rw [h.coords_spec rem₁, Finsupp.mul_sum, Finsupp.sum]
        rw [hsum, h.coords_finset_sum] at hγ
        obtain ⟨β, hβ, hγβ⟩ := finsupp_exists_mem_support_of_sum hγ
        have hβd := hrem₁ β hβ
        rw [spbw_var_mul_ι_monomial h, h.coords_add] at hγβ
        rcases Finset.mem_union.mp (Finsupp.support_add hγβ) with h1 | h2
        · rw [h.coords_ι_mul] at h1
          exact (hih i₀ β hβd γ (Finsupp.support_smul h1)).trans (by omega)
        · rw [h.coords_ι_mul_monomial] at h2
          obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset h2); omega
      let rem := ι (h.mulVarCoeff i₀ i * h.delta i₀ c₁) * monomial x (α' + Finsupp.single i 1) +
        (ι (h.mulVarCoeff i₀ i) * (x i₀ * rem₁) + (ι (h.mulVarR0 i₀ i) * monomial x α' +
          ∑ l : Fin n, ι (h.mulVarRk i₀ i l) * (x l * monomial x α')))
      refine ⟨h.mulVarCoeff i₀ i * h.sigma i₀ c₁, rem, ?_, fun γ hγ ↦ ?_⟩
      · calc x i * monomial x α = _ := spbw_var_mul_rem h i₀ i hmon_eq
          _ = ι (h.mulVarCoeff i₀ i * h.sigma i₀ c₁) * monomial x (α + Finsupp.single i 1) +
                rem := by
              rw [hc₁, mul_add, spbw_var_mul_lead h hi₀_lt hα_eq hi₀_le c₁, mul_add, mul_add,
                ← mul_assoc, ← map_mul, ← mul_assoc, ← map_mul]
              dsimp only [rem]; abel
      · dsimp only [rem] at hγ
        rw [h.coords_add, h.coords_add, h.coords_add, h.coords_finset_sum] at hγ
        rcases Finset.mem_union.mp (Finsupp.support_add hγ) with hA | hBCD
        · rw [h.coords_ι_mul_monomial] at hA
          obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hA)
          simp only [map_add, Finsupp.degree_single]; omega
        · rcases Finset.mem_union.mp (Finsupp.support_add hBCD) with hB | hCD
          · rw [h.coords_ι_mul] at hB; exact hrem₁_mul γ (Finsupp.support_smul hB)
          · rcases Finset.mem_union.mp (Finsupp.support_add hCD) with hC | hD
            · rw [h.coords_ι_mul_monomial] at hC
              obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hC); omega
            · obtain ⟨l, _, hγl⟩ := finsupp_exists_mem_support_of_sum hD
              rw [h.coords_ι_mul] at hγl
              exact (hih l α' le_rfl γ (Finsupp.support_smul hγl)).trans (by omega)
    · refine ⟨1, 0, ?_, by simp⟩
      rw [map_one, one_mul, add_zero, mul_monomial_of_le x (fun m hm ↦ by_contra fun hlt ↦
        hS ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hlt, hm⟩⟩), add_comm]

private lemma spbw_deg_ι_mul_le {R A : Type*} [Ring R] [Ring A] {ι : R →+* A} {n : ℕ}
    {x : Fin n → A} (h : IsSkewPBWExtension ι n x) (r : R) (a : A) :
    h.deg (ι r * a) ≤ h.deg a := by
  rw [h.deg_def, h.deg_def, Finset.sup_le_iff, h.coords_ι_mul]
  exact fun γ hγ ↦ Finset.le_sup (Finsupp.support_smul hγ)

private lemma spbw_deg_finset_sum_le {R A κ : Type*} [Ring R] [Ring A] {ι : R →+* A} {n : ℕ}
    {x : Fin n → A} (h : IsSkewPBWExtension ι n x) (s : Finset κ) (f : κ → A) (m : ℕ)
    (hf : ∀ k ∈ s, h.deg (f k) ≤ m) : h.deg (∑ k ∈ s, f k) ≤ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact (h.deg_add_le _ _).trans (max_le (hf k (Finset.mem_insert_self k s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))

/-- Subadditivity of PBW total degree under multiplication: `h.deg (a * b) ≤ h.deg a + h.deg b`. -/
theorem spbw_coords_mul_deg_le {R A : Type*} [Ring R] [Ring A] {ι : R →+* A} {n : ℕ}
    {x : Fin n → A} (h : IsSkewPBWExtension ι n x) (a b : A) :
    h.deg (a * b) ≤ h.deg a + h.deg b := by
  have hvar_mon : ∀ (i : Fin n) (β : Fin n →₀ ℕ),
      h.deg (x i * monomial x β) ≤ β.degree + 1 := fun i β ↦ by
    obtain ⟨c, rem, hc, hrem⟩ := spbw_var_mul_monomial_deg h β.degree β le_rfl i
    rw [hc]
    refine (h.deg_add_le _ _).trans (max_le ?_ ?_)
    · rw [h.deg_def, h.coords_ι_mul_monomial, Finset.sup_le_iff]
      intro γ hγ
      obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hγ); simp
    · rw [h.deg_def, Finset.sup_le_iff]
      exact fun γ hγ ↦ (hrem γ hγ).trans (Nat.le_succ _)
  have hvar : ∀ (i : Fin n) (c : A), h.deg (x i * c) ≤ h.deg c + 1 := fun i c ↦ by
    have hsum : x i * c = ∑ β ∈ (h.coords c).support,
        (ι (h.sigma i (h.coords c β)) * (x i * monomial x β) +
          ι (h.delta i (h.coords c β)) * monomial x β) := by
      conv_lhs => rw [h.coords_spec c, Finsupp.mul_sum, Finsupp.sum]
      exact Finset.sum_congr rfl fun β _ ↦ spbw_var_mul_ι_monomial h i (h.coords c β) β
    rw [hsum]
    refine spbw_deg_finset_sum_le h _ _ _ fun β hβ ↦ (h.deg_add_le _ _).trans (max_le ?_ ?_)
    · exact (spbw_deg_ι_mul_le h _ _).trans
        ((hvar_mon i β).trans (Nat.add_le_add_right (by rw [h.deg_def]; exact Finset.le_sup hβ) 1))
    · rw [h.deg_def, h.coords_ι_mul_monomial, Finset.sup_le_iff]
      intro γ hγ
      have hγβ : γ = β := Finset.mem_singleton.mp (Finsupp.support_single_subset hγ)
      have hβc : β.degree ≤ h.deg c := by rw [h.deg_def]; exact Finset.le_sup hβ
      exact hγβ ▸ hβc.trans (Nat.le_succ _)
  have hmon : ∀ (d : ℕ) (α : Fin n →₀ ℕ), α.degree = d → ∀ c : A,
      h.deg (monomial x α * c) ≤ α.degree + h.deg c := by
    intro d
    induction d with
    | zero => intro α hα c; obtain rfl := eq_zero_of_degree_zero hα; simp
    | succ d ih =>
      intro α hα c
      have hne : α ≠ 0 := fun h0 ↦ by
        rw [h0, map_zero] at hα; exact absurd hα (Nat.succ_ne_zero _).symm
      obtain ⟨_, _, hdeg', _, hmon_eq⟩ := finsupp_split_min_gen x hne
      rw [hmon_eq, mul_assoc]
      exact (hvar _ _).trans (by have := ih _ (Nat.succ.inj (hdeg'.trans hα)) c; omega)
  have hsum_a : a * b =
      ∑ α ∈ (h.coords a).support, ι (h.coords a α) * (monomial x α * b) := by
    conv_lhs => rw [h.coords_spec a, Finsupp.sum_mul, Finsupp.sum]
    exact Finset.sum_congr rfl fun α _ ↦ mul_assoc _ _ _
  rw [hsum_a]
  refine spbw_deg_finset_sum_le h _ _ _ fun α hα ↦ (spbw_deg_ι_mul_le h _ _).trans ?_
  have hle : α.degree ≤ h.deg a := by rw [h.deg_def]; exact Finset.le_sup hα
  exact (hmon α.degree α rfl b).trans (Nat.add_le_add_right hle _)

private noncomputable def spbwLiftLinear {k R A B : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    [Ring A] [Algebra k A] [Ring B] [Algebra k B] {ι : R →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    (h : IsSkewPBWExtension ι.toRingHom n x) (φR : R →ₐ[k] B) (φx : Fin n → B) : A →ₗ[k] B where
  toFun a := (h.coords a).sum fun α r ↦ φR r * monomial φx α
  map_add' a b := by
    change (h.coords (a + b)).sum (fun α r ↦ φR r * monomial φx α) = _
    rw [h.coords_add, Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_mul])]
  map_smul' t a := by
    have ht : t • a = ι.toRingHom (algebraMap k R t) * a := by
      rw [Algebra.smul_def, ← ι.commutes t]; rfl
    change (h.coords (t • a)).sum (fun α r ↦ φR r * monomial φx α) =
      (RingHom.id k) t • (h.coords a).sum (fun α r ↦ φR r * monomial φx α)
    rw [ht, h.coords_ι_mul, Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.sum, Finsupp.sum,
      RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [smul_eq_mul, map_mul, φR.commutes, mul_assoc, ← Algebra.smul_def]

private lemma spbwLiftLinear_ι_mul {k R A B : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    [Ring A] [Algebra k A] [Ring B] [Algebra k B] {ι : R →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    (h : IsSkewPBWExtension ι.toRingHom n x) (φR : R →ₐ[k] B) (φx : Fin n → B)
    (r : R) (a : A) :
    spbwLiftLinear h φR φx (ι.toRingHom r * a) = φR r * spbwLiftLinear h φR φx a := by
  change (h.coords (ι.toRingHom r * a)).sum (fun α s ↦ φR s * monomial φx α) = _
  rw [h.coords_ι_mul, Finsupp.sum_smul_index' (fun _ ↦ by simp)]
  change (h.coords a).sum (fun α s ↦ φR (r * s) * monomial φx α) =
    φR r * (h.coords a).sum (fun α s ↦ φR s * monomial φx α)
  rw [Finsupp.mul_sum]
  exact Finsupp.sum_congr fun α _ ↦ by rw [map_mul, mul_assoc]

private lemma spbwLiftLinear_monomial {k R A B : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    [Ring A] [Algebra k A] [Ring B] [Algebra k B] {ι : R →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    (h : IsSkewPBWExtension ι.toRingHom n x) (φR : R →ₐ[k] B) (φx : Fin n → B)
    (α : Fin n →₀ ℕ) : spbwLiftLinear h φR φx (monomial x α) = monomial φx α := by
  change (h.coords (monomial x α)).sum (fun β r ↦ φR r * monomial φx β) = _
  rw [h.coords_monomial, Finsupp.sum_single_index (by simp), map_one, one_mul]

private lemma spbw_var_mul_monomial_lift {k R A B : Type*} [CommSemiring k] [Ring R]
    [Algebra k R] [Ring A] [Algebra k A] [Ring B] [Algebra k B] {ι : R →ₐ[k] A} {n : ℕ}
    {x : Fin n → A} (h : IsSkewPBWExtension ι.toRingHom n x) (φR : R →ₐ[k] B) (φx : Fin n → B)
    (hσδ : ∀ (i : Fin n) (r : R), φx i * φR r = φR (h.sigma i r) * φx i + φR (h.delta i r))
    (hxx : ∀ i j : Fin n, i < j →
      φx j * φx i = φR (h.mulVarCoeff i j) * (φx i * φx j) + φR (h.mulVarR0 i j) +
        ∑ l : Fin n, φR (h.mulVarRk i j l) * φx l) :
    ∀ (d : ℕ) (α : Fin n →₀ ℕ), α.degree ≤ d → ∀ i : Fin n,
      spbwLiftLinear h φR φx (x i * monomial x α) = φx i * monomial φx α := by
  classical
  let Φ := spbwLiftLinear h φR φx
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro α _ i
    let S := Finset.univ.filter (fun m : Fin n ↦ m < i ∧ α m ≠ 0)
    by_cases hS : S.Nonempty
    · have hne : α.support.Nonempty :=
        let ⟨m, hm⟩ := hS; ⟨m, Finsupp.mem_support_iff.mpr (Finset.mem_filter.mp hm).2.2⟩
      obtain ⟨_, hα_eq, hdeg_α', hi₀_le, hmon_eq⟩ :=
        finsupp_split_min_gen x (Finsupp.support_nonempty_iff.mp hne)
      have hmon_φ := (finsupp_split_min_gen φx (Finsupp.support_nonempty_iff.mp hne)).2.2.2.2
      set i₀ := α.support.min' hne
      set α' := α - Finsupp.single i₀ 1
      have hi₀_lt : i₀ < i := let ⟨m, hm⟩ := hS
        (Finset.min'_le _ m (Finsupp.mem_support_iff.mpr (Finset.mem_filter.mp hm).2.2)).trans_lt
          (Finset.mem_filter.mp hm).2.1
      obtain ⟨c₁, rem₁, hc₁, hrem₁⟩ :=
        spbw_var_mul_monomial_deg h α'.degree α' le_rfl i
      have hΦ_rem₁ : Φ (x i₀ * rem₁) = φx i₀ * Φ rem₁ := by
        have hsum : x i₀ * rem₁ = ∑ β ∈ (h.coords rem₁).support,
            x i₀ * (ι.toRingHom (h.coords rem₁ β) * monomial x β) := by
          conv_lhs => rw [h.coords_spec rem₁, Finsupp.mul_sum, Finsupp.sum]
        have hsum_rem : rem₁ =
            ∑ β ∈ (h.coords rem₁).support, ι.toRingHom (h.coords rem₁ β) * monomial x β := by
          conv_lhs => rw [h.coords_spec rem₁, Finsupp.sum]
        rw [hsum, map_sum]
        conv_rhs => rw [hsum_rem, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun β hβ ↦ ?_
        have hβd : β.degree ≤ α'.degree := hrem₁ β hβ
        rw [spbw_var_mul_ι_monomial h i₀ (h.coords rem₁ β) β, map_add,
          spbwLiftLinear_ι_mul h φR φx, spbwLiftLinear_ι_mul h φR φx,
          ih β.degree (by omega) β le_rfl i₀, spbwLiftLinear_monomial,
          spbwLiftLinear_ι_mul h φR φx, spbwLiftLinear_monomial, ← mul_assoc, ← mul_assoc,
          ← add_mul, ← hσδ, mul_assoc]
      have hmon_φ' : monomial φx (α + Finsupp.single i 1) =
          φx i₀ * monomial φx (α' + Finsupp.single i 1) := by
        rw [← hα_eq, add_assoc, mul_monomial_of_le φx (fun m hm ↦ by
          rw [Finsupp.add_apply] at hm; rcases eq_or_ne m i with rfl | hmi
          · exact hi₀_lt.le
          · simp only [Finsupp.single_eq_of_ne hmi, add_zero] at hm; exact hi₀_le m hm)]
      have hΦ_i0_i_α' : Φ (x i₀ * (x i * monomial x α')) = φx i₀ * (φx i * monomial φx α') := by
        calc Φ (x i₀ * (x i * monomial x α'))
            = Φ (x i₀ * (ι.toRingHom c₁ * monomial x (α' + Finsupp.single i 1))) +
                Φ (x i₀ * rem₁) := by
                rw [← map_add, ← mul_add, ← hc₁]
          _ = φR (h.sigma i₀ c₁) * (φx i₀ * monomial φx (α' + Finsupp.single i 1)) +
                φR (h.delta i₀ c₁) * monomial φx (α' + Finsupp.single i 1) + φx i₀ * Φ rem₁ := by
                rw [spbw_var_mul_lead h hi₀_lt hα_eq hi₀_le c₁, map_add,
                  spbwLiftLinear_ι_mul, spbwLiftLinear_ι_mul, spbwLiftLinear_monomial,
                  spbwLiftLinear_monomial, hmon_φ', hΦ_rem₁]
          _ = φx i₀ * (φR c₁ * monomial φx (α' + Finsupp.single i 1) + Φ rem₁) := by
                rw [← mul_assoc, ← add_mul, ← hσδ, mul_assoc, mul_add]
          _ = φx i₀ * (φx i * monomial φx α') := by
                rw [← ih α'.degree (by omega) α' le_rfl i, hc₁, map_add,
                  spbwLiftLinear_ι_mul, spbwLiftLinear_monomial]
      rw [spbw_var_mul_rem h i₀ i hmon_eq, map_add, map_add, map_sum,
        spbwLiftLinear_ι_mul, spbwLiftLinear_ι_mul, spbwLiftLinear_monomial, hΦ_i0_i_α']
      have hsum_rk : (∑ l : Fin n, Φ (ι.toRingHom (h.mulVarRk i₀ i l) * (x l * monomial x α'))) =
          ∑ l : Fin n, φR (h.mulVarRk i₀ i l) * (φx l * monomial φx α') :=
        Finset.sum_congr rfl fun l _ ↦ by
          rw [spbwLiftLinear_ι_mul, ih α'.degree (by omega) α' le_rfl l]
      rw [hsum_rk, hmon_φ]
      conv_rhs => rw [← mul_assoc, hxx i₀ i hi₀_lt]
      simp only [add_mul, Finset.sum_mul, mul_assoc, add_assoc]
    · have hle : ∀ m : Fin n, α m ≠ 0 → i ≤ m := fun m hm ↦ by_contra fun hlt ↦
        hS ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hlt, hm⟩⟩
      rw [mul_monomial_of_le x hle, mul_monomial_of_le φx hle]
      exact spbwLiftLinear_monomial h φR φx _

private lemma spbwLiftLinear_one {k R A B : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    [Ring A] [Algebra k A] [Ring B] [Algebra k B] {ι : R →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    (h : IsSkewPBWExtension ι.toRingHom n x) (φR : R →ₐ[k] B) (φx : Fin n → B) :
    spbwLiftLinear h φR φx 1 = 1 := by
  simpa using spbwLiftLinear_monomial h φR φx 0

/-- Universal lifting of a compatible pair `(φR, φx)` on the base ring and generators to a
`k`-algebra homomorphism `A →ₐ[k] B`. -/
noncomputable def spbwLiftAlgHom {k R A B : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    [Ring A] [Algebra k A] [Ring B] [Algebra k B] {ι : R →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    (h : IsSkewPBWExtension ι.toRingHom n x) (φR : R →ₐ[k] B) (φx : Fin n → B)
    (hσδ : ∀ (i : Fin n) (r : R), φx i * φR r = φR (h.sigma i r) * φx i + φR (h.delta i r))
    (hxx : ∀ i j : Fin n, i < j →
      φx j * φx i = φR (h.mulVarCoeff i j) * (φx i * φx j) + φR (h.mulVarR0 i j) +
        ∑ l : Fin n, φR (h.mulVarRk i j l) * φx l) : A →ₐ[k] B :=
  let Φ := spbwLiftLinear h φR φx
  have hΦ_var : ∀ (i : Fin n) (b : A), Φ (x i * b) = φx i * Φ b := fun i b ↦ by
    have hsum : x i * b = ∑ α ∈ (h.coords b).support,
        (ι.toRingHom (h.sigma i (h.coords b α)) * (x i * monomial x α) +
          ι.toRingHom (h.delta i (h.coords b α)) * monomial x α) := by
      conv_lhs => rw [h.coords_spec b, Finsupp.mul_sum, Finsupp.sum]
      exact Finset.sum_congr rfl fun α _ ↦ spbw_var_mul_ι_monomial h i (h.coords b α) α
    have hsum_b : b = ∑ α ∈ (h.coords b).support, ι.toRingHom (h.coords b α) * monomial x α := by
      conv_lhs => rw [h.coords_spec b, Finsupp.sum]
    rw [hsum, map_sum]
    conv_rhs => rw [hsum_b, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [map_add, spbwLiftLinear_ι_mul, spbwLiftLinear_ι_mul,
      spbw_var_mul_monomial_lift h φR φx hσδ hxx α.degree α le_rfl i,
      spbwLiftLinear_monomial, spbwLiftLinear_ι_mul, spbwLiftLinear_monomial,
      ← mul_assoc, ← mul_assoc, ← add_mul, ← hσδ, mul_assoc]
  have hΦ_mon : ∀ (d : ℕ) (α : Fin n →₀ ℕ), α.degree = d → ∀ b : A,
      Φ (monomial x α * b) = monomial φx α * Φ b := by
    intro d
    induction d with
    | zero => intro α hα b; obtain rfl := eq_zero_of_degree_zero hα; simp
    | succ d ih =>
      intro α hα b
      have hne : α ≠ 0 := fun h0 ↦ by simp [h0] at hα
      obtain ⟨_, _, hdeg', _, hmon_x⟩ := finsupp_split_min_gen x hne
      have hmon_φ := (finsupp_split_min_gen φx hne).2.2.2.2
      rw [hmon_x, hmon_φ, mul_assoc, mul_assoc, hΦ_var, ih _ (by omega) b]
  { toFun := Φ
    map_one' := spbwLiftLinear_one h φR φx
    map_mul' := fun a b ↦ by
      have hsum : a * b =
          ∑ α ∈ (h.coords a).support, ι.toRingHom (h.coords a α) * (monomial x α * b) := by
        conv_lhs => rw [h.coords_spec a, Finsupp.sum_mul, Finsupp.sum]
        exact Finset.sum_congr rfl fun α _ ↦ mul_assoc _ _ _
      have hsum_a : a = ∑ α ∈ (h.coords a).support, ι.toRingHom (h.coords a α) * monomial x α := by
        conv_lhs => rw [h.coords_spec a, Finsupp.sum]
      rw [hsum, map_sum]
      conv_rhs => rw [hsum_a, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [spbwLiftLinear_ι_mul, hΦ_mon α.degree α rfl b, spbwLiftLinear_ι_mul,
        spbwLiftLinear_monomial, mul_assoc]
    map_zero' := Φ.map_zero
    map_add' := Φ.map_add
    commutes' := fun c ↦ by
      rw [← ι.commutes c, show ι (algebraMap k R c) = ι.toRingHom (algebraMap k R c) * 1 from
        (mul_one _).symm, spbwLiftLinear_ι_mul, spbwLiftLinear_one h φR φx, mul_one, φR.commutes] }

@[simp]
theorem spbwLiftAlgHom_apply_ι {k R A B : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    [Ring A] [Algebra k A] [Ring B] [Algebra k B] {ι : R →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    (h : IsSkewPBWExtension ι.toRingHom n x) (φR : R →ₐ[k] B) (φx : Fin n → B) (hσδ) (hxx)
    (r : R) : spbwLiftAlgHom h φR φx hσδ hxx (ι r) = φR r := by
  dsimp only [spbwLiftAlgHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [show ι r = ι.toRingHom r * 1 from (mul_one _).symm, spbwLiftLinear_ι_mul,
    spbwLiftLinear_one h φR φx, mul_one]

@[simp]
theorem spbwLiftAlgHom_apply_var {k R A B : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    [Ring A] [Algebra k A] [Ring B] [Algebra k B] {ι : R →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    (h : IsSkewPBWExtension ι.toRingHom n x) (φR : R →ₐ[k] B) (φx : Fin n → B) (hσδ) (hxx)
    (i : Fin n) : spbwLiftAlgHom h φR φx hσδ hxx (x i) = φx i := by
  dsimp only [spbwLiftAlgHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [← monomial_single_one x i, spbwLiftLinear_monomial, monomial_single_one]

/-- Extension of the `(σ_i, δ_i)` relation from `Polynomial.X` to all `r : Polynomial k`. -/
theorem spbw_poly_sigmaDelta_of_X {k A B : Type*} [CommRing k] [Ring A] [Algebra k A]
    [Ring B] [Algebra k B] {ι : Polynomial k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    (h : IsSkewPBWExtension ι.toRingHom n x) (φR : Polynomial k →ₐ[k] B) (φx : Fin n → B)
    (hX : ∀ i : Fin n,
      φx i * φR Polynomial.X = φR (h.sigma i Polynomial.X) * φx i + φR (h.delta i Polynomial.X))
    (i : Fin n) (r : Polynomial k) :
    φx i * φR r = φR (h.sigma i r) * φx i + φR (h.delta i r) := by
  have hpow : ∀ m : ℕ, φx i * φR (Polynomial.X ^ m) =
      φR (h.sigma i (Polynomial.X ^ m)) * φx i + φR (h.delta i (Polynomial.X ^ m)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, map_mul φR, ← mul_assoc, ih, add_mul, mul_assoc, hX i, map_mul (h.sigma i),
        h.delta_mul i, map_mul φR, map_add φR, map_mul φR, map_mul φR, mul_add, mul_assoc,
        add_assoc]
  induction r using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, mul_add, add_mul] at hp hq ⊢; rw [hp, hq]; abel
  | monomial d c =>
    have hC_s : h.sigma i (Polynomial.C c) = Polynomial.C c := by
      rw [← h.sigmaAlgHom_apply i, ← Polynomial.algebraMap_eq, AlgHom.commutes]
    have hC_d : h.delta i (Polynomial.C c) = 0 := by
      rw [← h.sigmaDerivation_apply i, ← Polynomial.algebraMap_eq,
        Algebra.algebraMap_eq_smul_one, map_smul, (h.sigmaDerivation i).map_one, smul_zero]
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul φR]
    conv_lhs =>
      rw [← Polynomial.algebraMap_eq, φR.commutes, ← mul_assoc, ← Algebra.commutes, mul_assoc,
        hpow d]
    rw [map_mul (h.sigma i), hC_s, h.delta_mul i, hC_s, hC_d, zero_mul, add_zero, map_mul φR,
      map_mul φR, ← Polynomial.algebraMap_eq, φR.commutes, mul_add, mul_assoc]

/-- Extension of the `(σ_i, δ_i)` relation from `MvPolynomial.X j` to all
`r : MvPolynomial (Fin m) k`. -/
theorem spbw_mvPoly_sigmaDelta_of_X {k A B : Type*} [CommRing k] [Ring A] [Algebra k A]
    [Ring B] [Algebra k B] {m n : ℕ} {ι : MvPolynomial (Fin m) k →ₐ[k] A} {x : Fin n → A}
    (h : IsSkewPBWExtension ι.toRingHom n x) (φR : MvPolynomial (Fin m) k →ₐ[k] B)
    (φx : Fin n → B)
    (hX : ∀ (i : Fin n) (j : Fin m), φx i * φR (MvPolynomial.X j) =
      φR (h.sigma i (MvPolynomial.X j)) * φx i + φR (h.delta i (MvPolynomial.X j)))
    (i : Fin n) (r : MvPolynomial (Fin m) k) :
    φx i * φR r = φR (h.sigma i r) * φx i + φR (h.delta i r) := by
  induction r using MvPolynomial.induction_on with
  | C c =>
    have hC_s : h.sigma i (MvPolynomial.C c) = MvPolynomial.C c := by
      rw [← h.sigmaAlgHom_apply i, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    have hC_d : h.delta i (MvPolynomial.C c) = 0 := by
      rw [← h.sigmaDerivation_apply i, ← MvPolynomial.algebraMap_eq,
        Algebra.algebraMap_eq_smul_one, map_smul, (h.sigmaDerivation i).map_one, smul_zero]
    rw [hC_s, hC_d, map_zero, add_zero, ← MvPolynomial.algebraMap_eq, φR.commutes,
      Algebra.commutes]
  | add p q hp hq =>
    simp only [map_add, mul_add, add_mul] at hp hq ⊢; rw [hp, hq]; abel
  | mul_X p j hp =>
    rw [map_mul φR, ← mul_assoc, hp, add_mul, mul_assoc, hX i j, map_mul (h.sigma i),
      h.delta_mul i, map_mul φR, map_add φR, map_mul φR, map_mul φR, mul_add, mul_assoc, add_assoc]

private lemma coords_ι_add_sum_vars {R A : Type*} [Ring R] [Ring A] {ι : R →+* A} {n : ℕ}
    {x : Fin n → A} (h : IsSkewPBWExtension ι n x) (r0 : R) (rk : Fin n → R) :
    h.coords (ι r0 + ∑ l : Fin n, ι (rk l) * x l) =
      Finsupp.single 0 r0 + ∑ l : Fin n, Finsupp.single (Finsupp.single l 1) (rk l) := by
  rw [h.coords_add, h.coords_ι, h.coords_finset_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← monomial_single_one x l, h.coords_ι_mul_monomial]

/-- Uniqueness of the constant remainder `h.mulVarR0 i j` when `i ≤ j`. -/
theorem eq_mulVarR0_of_le {R A : Type*} [Ring R] [Ring A] {ι : R →+* A} {n : ℕ} {x : Fin n → A}
    (h : IsSkewPBWExtension ι n x) {i j : Fin n} (hij : i ≤ j) {d r0 : R} {rk : Fin n → R}
    (hrel : x j * x i - ι d * (x i * x j) = ι r0 + ∑ l : Fin n, ι (rk l) * x l) :
    r0 = h.mulVarR0 i j := by
  have hd := h.eq_mulVarCoeff_of_le hij hrel
  have heq : h.coords (ι r0 + ∑ l : Fin n, ι (rk l) * x l) 0 =
      h.coords (ι (h.mulVarR0 i j) + ∑ l : Fin n, ι (h.mulVarRk i j l) * x l) 0 := by
    rw [← hrel, hd, h.mul_var_eq i j]
  rw [coords_ι_add_sum_vars, coords_ι_add_sum_vars] at heq
  have hne : ∀ l : Fin n, (Finsupp.single l 1 : Fin n →₀ ℕ) ≠ 0 := fun l h0 ↦ by
    have hl := congrArg (fun f : Fin n →₀ ℕ ↦ f l) h0; simp at hl
  simpa [Finsupp.add_apply, finsupp_finset_sum_apply, hne] using heq

/-- Uniqueness of the linear coefficients `h.mulVarRk i j l` when `i ≤ j`. -/
theorem eq_mulVarRk_of_le {R A : Type*} [Ring R] [Ring A] {ι : R →+* A} {n : ℕ} {x : Fin n → A}
    (h : IsSkewPBWExtension ι n x) {i j : Fin n} (hij : i ≤ j) {d r0 : R} {rk : Fin n → R}
    (hrel : x j * x i - ι d * (x i * x j) = ι r0 + ∑ l : Fin n, ι (rk l) * x l) (l : Fin n) :
    rk l = h.mulVarRk i j l := by
  have hd := h.eq_mulVarCoeff_of_le hij hrel
  have heq : h.coords (ι r0 + ∑ m : Fin n, ι (rk m) * x m) (Finsupp.single l 1) =
      h.coords (ι (h.mulVarR0 i j) + ∑ m : Fin n, ι (h.mulVarRk i j m) * x m)
        (Finsupp.single l 1) := by
    rw [← hrel, hd, h.mul_var_eq i j]
  rw [coords_ι_add_sum_vars, coords_ι_add_sum_vars] at heq
  have hne : (0 : Fin n →₀ ℕ) ≠ Finsupp.single l 1 := fun h0 ↦ by
    have hl := congrArg (fun f : Fin n →₀ ℕ ↦ f l) h0; simp at hl
  have hsingle : ∀ m : Fin n,
      (Finsupp.single m 1 : Fin n →₀ ℕ) = Finsupp.single l 1 ↔ m = l := fun m ↦
    ⟨fun hm ↦ by by_contra hml; have := congrArg (fun f : Fin n →₀ ℕ ↦ f m) hm; simp [hml] at this,
     fun hm ↦ hm ▸ rfl⟩
  simpa [Finsupp.add_apply, finsupp_finset_sum_apply, hne, Finsupp.single_apply, hsingle] using heq

/-- Lift a commuting pair `y : Fin 2 → B` into a possibly noncommutative `k`-algebra `B` to a
`k`-algebra homomorphism `MvPolynomial (Fin 2) k →ₐ[k] B`. -/
noncomputable def mv2LiftAlgHom {k B : Type*} [CommSemiring k] [Semiring B] [Algebra k B]
    (y : Fin 2 → B) (hcomm : y 0 * y 1 = y 1 * y 0) : MvPolynomial (Fin 2) k →ₐ[k] B :=
  let φ : MvPolynomial (Fin 2) k → B := fun p ↦
    p.coeff.sum fun s c ↦ algebraMap k B c * (y 0 ^ s 0 * y 1 ^ s 1)
  have hφ_mon : ∀ (s : Fin 2 →₀ ℕ) (c : k),
      φ (MvPolynomial.monomial s c) = algebraMap k B c * (y 0 ^ s 0 * y 1 ^ s 1) := fun s c ↦ by
    dsimp only [φ]
    rw [show (MvPolynomial.monomial s c : MvPolynomial (Fin 2) k).coeff = Finsupp.single s c
      from rfl, Finsupp.sum_single_index (by simp)]
  have hφ_add : ∀ p q : MvPolynomial (Fin 2) k, φ (p + q) = φ p + φ q := fun p q ↦ by
    dsimp only [φ]
    rw [show (p + q).coeff = p.coeff + q.coeff from rfl,
      Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [map_add, add_mul])]
  have hφ_sum : ∀ (s : Finset (Fin 2 →₀ ℕ)) (f : (Fin 2 →₀ ℕ) → MvPolynomial (Fin 2) k),
      φ (∑ a ∈ s, f a) = ∑ a ∈ s, φ (f a) := fun s f ↦ by
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      dsimp only [φ]
      rw [show (0 : MvPolynomial (Fin 2) k).coeff = 0 from rfl, Finsupp.sum_zero_index]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hφ_add, ih]
  { toFun := φ
    map_one' := by rw [← MvPolynomial.C_1, MvPolynomial.C_apply, hφ_mon]; simp
    map_mul' := fun p q ↦ by
      have hp := MvPolynomial.as_sum p
      have hq := MvPolynomial.as_sum q
      conv_lhs => rw [hp, hq, Finset.sum_mul, hφ_sum]
      conv_rhs => rw [hp, hq, hφ_sum, hφ_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.mul_sum, hφ_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [MvPolynomial.monomial_mul_monomial, hφ_mon, hφ_mon, hφ_mon, map_mul, Finsupp.add_apply,
        Finsupp.add_apply, pow_add, pow_add]
      have h10 : y 1 ^ s 1 * y 0 ^ t 0 = y 0 ^ t 0 * y 1 ^ s 1 :=
        (Commute.pow_pow hcomm.symm _ _).eq
      calc algebraMap k B (p.coeff s) * algebraMap k B (q.coeff t) *
              (y 0 ^ s 0 * y 0 ^ t 0 * (y 1 ^ s 1 * y 1 ^ t 1))
          = algebraMap k B (p.coeff s) * (algebraMap k B (q.coeff t) *
              ((y 0 ^ s 0 * (y 0 ^ t 0 * y 1 ^ s 1)) * y 1 ^ t 1)) := by simp only [mul_assoc]
        _ = algebraMap k B (p.coeff s) * (algebraMap k B (q.coeff t) *
              (y 0 ^ s 0 * y 1 ^ s 1 * (y 0 ^ t 0 * y 1 ^ t 1))) := by
              rw [← h10]; simp only [mul_assoc]
        _ = algebraMap k B (p.coeff s) * (y 0 ^ s 0 * y 1 ^ s 1 *
              (algebraMap k B (q.coeff t) * (y 0 ^ t 0 * y 1 ^ t 1))) := by
              rw [← mul_assoc (algebraMap k B (q.coeff t)), Algebra.commutes (q.coeff t),
                mul_assoc]
        _ = _ := by simp only [mul_assoc]
    map_zero' := by
      dsimp only [φ]
      rw [show (0 : MvPolynomial (Fin 2) k).coeff = 0 from rfl, Finsupp.sum_zero_index]
    map_add' := hφ_add
    commutes' := fun c ↦ by rw [MvPolynomial.algebraMap_eq, MvPolynomial.C_apply, hφ_mon]; simp }

@[simp]
theorem mv2LiftAlgHom_X {k B : Type*} [CommSemiring k] [Semiring B] [Algebra k B]
    (y : Fin 2 → B) (hcomm : y 0 * y 1 = y 1 * y 0) (j : Fin 2) :
    mv2LiftAlgHom y hcomm (MvPolynomial.X j : MvPolynomial (Fin 2) k) = y j := by
  dsimp only [mv2LiftAlgHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [MvPolynomial.X, show (MvPolynomial.monomial (Finsupp.single j 1) (1 : k)).coeff =
      Finsupp.single (Finsupp.single j 1) 1 from rfl, Finsupp.sum_single_index (by simp),
    map_one, one_mul]
  fin_cases j <;> simp

section SingleVarLift

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
  {ι : Polynomial k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
  {h : IsSkewPBWExtension ι.toRingHom n x}
  {a : Fin n → kˣ} {b : Fin n → k} {p : Fin n → Polynomial k}
  {c : Fin n → Fin n → kˣ} {q0 : Fin n → Fin n → k} {qk : Fin n → Fin n → Fin n → k}

private lemma singleVar_mulVar_params (hs : IsSingleVarSkewPBW h a b p c q0 qk) {i j : Fin n}
    (hij : i < j) :
    h.mulVarCoeff i j = Polynomial.C (c i j : k) ∧
      h.mulVarR0 i j = Polynomial.C (q0 i j) ∧
      ∀ l : Fin n, h.mulVarRk i j l = Polynomial.C (qk i j l) := by
  have hCi : ∀ r : k, ι.toRingHom (Polynomial.C r) = algebraMap k A r := fun r ↦ by
    change ι (Polynomial.C r) = _; rw [← Polynomial.algebraMap_eq, ι.commutes]
  have hrel : x j * x i - ι.toRingHom (Polynomial.C (c i j : k)) * (x i * x j) =
      ι.toRingHom (Polynomial.C (q0 i j)) +
        ∑ l : Fin n, ι.toRingHom (Polynomial.C (qk i j l)) * x l := by
    simp only [hCi, hs.mul_var_lt hij, Algebra.smul_def]; abel
  exact ⟨hs.mulVarCoeff_lt hij, (eq_mulVarR0_of_le h hij.le hrel).symm,
    fun l ↦ (eq_mulVarRk_of_le h hij.le hrel l).symm⟩

/-- Universal `k`-algebra homomorphism out of a `IsSingleVarSkewPBW` extension `A`. -/
noncomputable def singleVarLiftAlgHom (hs : IsSingleVarSkewPBW h a b p c q0 qk)
    {B : Type*} [Ring B] [Algebra k B] (yt : B) (yx : Fin n → B)
    (hxt : ∀ i : Fin n,
      yx i * yt = (a i : k) • (yt * yx i) + b i • yx i + Polynomial.aeval yt (p i))
    (hxx : ∀ i j : Fin n, i < j →
      yx j * yx i = (c i j : k) • (yx i * yx j) + algebraMap k B (q0 i j) +
        ∑ l : Fin n, qk i j l • yx l) : A →ₐ[k] B :=
  let φR := Polynomial.aeval yt
  have hX : ∀ i : Fin n,
      yx i * φR Polynomial.X = φR (h.sigma i Polynomial.X) * yx i + φR (h.delta i Polynomial.X) :=
    fun i ↦ by
      rw [← h.sigmaAlgHom_apply i, hs.sigmaAlgHom_eq i, polyAffineEndo_X,
        ← h.sigmaDerivation_apply i, hs.sigmaDerivation_apply_eq i, polyDividedDiff_X]
      simpa [φR, Algebra.smul_def, add_mul, mul_assoc] using hxt i
  spbwLiftAlgHom h φR yx (spbw_poly_sigmaDelta_of_X h φR yx hX) fun i j hij ↦ by
    obtain ⟨hc, hr0, hrk⟩ := singleVar_mulVar_params hs hij
    rw [hc, hr0]; simp only [φR, Polynomial.aeval_C, hrk]
    simpa [Algebra.smul_def] using hxx i j hij

@[simp] theorem singleVarLiftAlgHom_apply_X (hs : IsSingleVarSkewPBW h a b p c q0 qk)
    {B : Type*} [Ring B] [Algebra k B] (yt : B) (yx : Fin n → B) (hxt) (hxx) :
    singleVarLiftAlgHom hs yt yx hxt hxx (ι Polynomial.X) = yt := by
  dsimp only [singleVarLiftAlgHom]; rw [spbwLiftAlgHom_apply_ι, Polynomial.aeval_X]

@[simp] theorem singleVarLiftAlgHom_apply_var (hs : IsSingleVarSkewPBW h a b p c q0 qk)
    {B : Type*} [Ring B] [Algebra k B] (yt : B) (yx : Fin n → B) (hxt) (hxx) (i : Fin n) :
    singleVarLiftAlgHom hs yt yx hxt hxx (x i) = yx i := by
  dsimp only [singleVarLiftAlgHom]; rw [spbwLiftAlgHom_apply_var]

/-- Universal `k`-algebra automorphism of a `IsSingleVarSkewPBW` extension `A`. -/
noncomputable def singleVarLiftAlgEquiv (hs : IsSingleVarSkewPBW h a b p c q0 qk)
    (yt : A) (yx : Fin n → A)
    (hxt : ∀ i : Fin n,
      yx i * yt = (a i : k) • (yt * yx i) + b i • yx i + Polynomial.aeval yt (p i))
    (hxx : ∀ i j : Fin n, i < j →
      yx j * yx i = (c i j : k) • (yx i * yx j) + algebraMap k A (q0 i j) +
        ∑ l : Fin n, qk i j l • yx l)
    (zt : A) (zx : Fin n → A)
    (hzt : ∀ i : Fin n,
      zx i * zt = (a i : k) • (zt * zx i) + b i • zx i + Polynomial.aeval zt (p i))
    (hzx : ∀ i j : Fin n, i < j →
      zx j * zx i = (c i j : k) • (zx i * zx j) + algebraMap k A (q0 i j) +
        ∑ l : Fin n, qk i j l • zx l)
    (hfg_X : singleVarLiftAlgHom hs yt yx hxt hxx zt = ι Polynomial.X)
    (hfg_x : ∀ i : Fin n, singleVarLiftAlgHom hs yt yx hxt hxx (zx i) = x i)
    (hgf_X : singleVarLiftAlgHom hs zt zx hzt hzx yt = ι Polynomial.X)
    (hgf_x : ∀ i : Fin n, singleVarLiftAlgHom hs zt zx hzt hzx (yx i) = x i) : A ≃ₐ[k] A :=
  AlgEquiv.ofAlgHom (singleVarLiftAlgHom hs yt yx hxt hxx)
    (singleVarLiftAlgHom hs zt zx hzt hzx)
    (spbw_poly_algHom_ext h (by simpa using hfg_X) (fun i ↦ by simpa using hfg_x i))
    (spbw_poly_algHom_ext h (by simpa using hgf_X) (fun i ↦ by simpa using hgf_x i))

@[simp] theorem singleVarLiftAlgEquiv_apply_X (hs : IsSingleVarSkewPBW h a b p c q0 qk)
    {yt : A} {yx : Fin n → A} {hxt hxx} {zt : A} {zx : Fin n → A} {hzt hzx}
    {hfg_X hfg_x hgf_X hgf_x} :
    singleVarLiftAlgEquiv hs yt yx hxt hxx zt zx hzt hzx hfg_X hfg_x hgf_X hgf_x
      (ι Polynomial.X) = yt := singleVarLiftAlgHom_apply_X hs yt yx hxt hxx

@[simp] theorem singleVarLiftAlgEquiv_apply_var (hs : IsSingleVarSkewPBW h a b p c q0 qk)
    {yt : A} {yx : Fin n → A} {hxt hxx} {zt : A} {zx : Fin n → A} {hzt hzx}
    {hfg_X hfg_x hgf_X hgf_x} (i : Fin n) :
    singleVarLiftAlgEquiv hs yt yx hxt hxx zt zx hzt hzx hfg_X hfg_x hgf_X hgf_x (x i) = yx i :=
  singleVarLiftAlgHom_apply_var hs yt yx hxt hxx i

@[simp] theorem singleVarLiftAlgEquiv_symm_apply_X (hs : IsSingleVarSkewPBW h a b p c q0 qk)
    {yt : A} {yx : Fin n → A} {hxt hxx} {zt : A} {zx : Fin n → A} {hzt hzx}
    {hfg_X hfg_x hgf_X hgf_x} :
    (singleVarLiftAlgEquiv hs yt yx hxt hxx zt zx hzt hzx hfg_X hfg_x hgf_X hgf_x).symm
      (ι Polynomial.X) = zt := singleVarLiftAlgHom_apply_X hs zt zx hzt hzx

@[simp] theorem singleVarLiftAlgEquiv_symm_apply_var (hs : IsSingleVarSkewPBW h a b p c q0 qk)
    {yt : A} {yx : Fin n → A} {hxt hxx} {zt : A} {zx : Fin n → A} {hzt hzx}
    {hfg_X hfg_x hgf_X hgf_x} (i : Fin n) :
    (singleVarLiftAlgEquiv hs yt yx hxt hxx zt zx hzt hzx hfg_X hfg_x hgf_X hgf_x).symm
      (x i) = zx i := singleVarLiftAlgHom_apply_var hs zt zx hzt hzx i

end SingleVarLift

section TwoVarLift

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
  {ι : MvPolynomial (Fin 2) k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
  {h : IsSkewPBWExtension ι.toRingHom n x}
  {a : Fin n → Fin 2 → kˣ} {b : Fin n → Fin 2 → k} {p : Fin n → k}
  {c : Fin n → Fin n → kˣ} {q0 : Fin n → Fin n → k} {qk : Fin n → Fin n → Fin n → k}

private lemma twoVar_mulVar_params (hs : IsTwoVarSkewPBW h a b p c q0 qk) {i j : Fin n}
    (hij : i < j) :
    h.mulVarCoeff i j = MvPolynomial.C (c i j : k) ∧
      h.mulVarR0 i j = MvPolynomial.C (q0 i j) ∧
      ∀ l : Fin n, h.mulVarRk i j l = MvPolynomial.C (qk i j l) := by
  have hCi : ∀ r : k, ι.toRingHom (MvPolynomial.C r) = algebraMap k A r := fun r ↦ by
    change ι (MvPolynomial.C r) = _; rw [← MvPolynomial.algebraMap_eq, ι.commutes]
  have hrel : x j * x i - ι.toRingHom (MvPolynomial.C (c i j : k)) * (x i * x j) =
      ι.toRingHom (MvPolynomial.C (q0 i j)) +
        ∑ l : Fin n, ι.toRingHom (MvPolynomial.C (qk i j l)) * x l := by
    simp only [hCi, hs.mul_var_lt hij, Algebra.smul_def]; abel
  exact ⟨hs.mulVarCoeff_lt hij, (eq_mulVarR0_of_le h hij.le hrel).symm,
    fun l ↦ (eq_mulVarRk_of_le h hij.le hrel l).symm⟩

/-- Universal `k`-algebra homomorphism out of a `IsTwoVarSkewPBW` extension `A`. -/
noncomputable def twoVarLiftAlgHom (hs : IsTwoVarSkewPBW h a b p c q0 qk)
    {B : Type*} [Ring B] [Algebra k B] (yt : Fin 2 → B) (htt : yt 0 * yt 1 = yt 1 * yt 0)
    (yx : Fin n → B)
    (hxt : ∀ (i : Fin n) (j : Fin 2),
      yx i * yt j = (a i j : k) • (yt j * yx i) + b i j • yx i + algebraMap k B (p i))
    (hxx : ∀ i j : Fin n, i < j →
      yx j * yx i = (c i j : k) • (yx i * yx j) + algebraMap k B (q0 i j) +
        ∑ l : Fin n, qk i j l • yx l) : A →ₐ[k] B :=
  let φR := mv2LiftAlgHom yt htt
  have hX : ∀ (i : Fin n) (j : Fin 2), yx i * φR (MvPolynomial.X j) =
      φR (h.sigma i (MvPolynomial.X j)) * yx i + φR (h.delta i (MvPolynomial.X j)) := fun i j ↦ by
    rw [← h.sigmaAlgHom_apply i, hs.sigmaAlgHom_X i j, ← h.sigmaDerivation_apply i,
      hs.sigmaDerivation_X i j, map_add, map_mul]
    simp only [φR, mv2LiftAlgHom_X, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    simpa [Algebra.smul_def, add_mul, mul_assoc] using hxt i j
  spbwLiftAlgHom h φR yx (spbw_mvPoly_sigmaDelta_of_X h φR yx hX) fun i j hij ↦ by
    obtain ⟨hc, hr0, hrk⟩ := twoVar_mulVar_params hs hij
    rw [hc, hr0]; simp only [φR, ← MvPolynomial.algebraMap_eq, φR.commutes, hrk]
    simpa [Algebra.smul_def] using hxx i j hij

@[simp] theorem twoVarLiftAlgHom_apply_X (hs : IsTwoVarSkewPBW h a b p c q0 qk)
    {B : Type*} [Ring B] [Algebra k B] (yt : Fin 2 → B) (htt : yt 0 * yt 1 = yt 1 * yt 0)
    (yx : Fin n → B) (hxt hxx) (j : Fin 2) :
    twoVarLiftAlgHom hs yt htt yx hxt hxx (ι (MvPolynomial.X j)) = yt j := by
  dsimp only [twoVarLiftAlgHom]; rw [spbwLiftAlgHom_apply_ι, mv2LiftAlgHom_X]

@[simp] theorem twoVarLiftAlgHom_apply_var (hs : IsTwoVarSkewPBW h a b p c q0 qk)
    {B : Type*} [Ring B] [Algebra k B] (yt : Fin 2 → B) (htt : yt 0 * yt 1 = yt 1 * yt 0)
    (yx : Fin n → B) (hxt hxx) (i : Fin n) :
    twoVarLiftAlgHom hs yt htt yx hxt hxx (x i) = yx i := by
  dsimp only [twoVarLiftAlgHom]; rw [spbwLiftAlgHom_apply_var]

/-- Universal `k`-algebra automorphism of a `IsTwoVarSkewPBW` extension `A`. -/
noncomputable def twoVarLiftAlgEquiv (hs : IsTwoVarSkewPBW h a b p c q0 qk)
    (yt : Fin 2 → A) (htt : yt 0 * yt 1 = yt 1 * yt 0) (yx : Fin n → A)
    (hxt : ∀ (i : Fin n) (j : Fin 2),
      yx i * yt j = (a i j : k) • (yt j * yx i) + b i j • yx i + algebraMap k A (p i))
    (hxx : ∀ i j : Fin n, i < j →
      yx j * yx i = (c i j : k) • (yx i * yx j) + algebraMap k A (q0 i j) +
        ∑ l : Fin n, qk i j l • yx l)
    (zt : Fin 2 → A) (hztt : zt 0 * zt 1 = zt 1 * zt 0) (zx : Fin n → A)
    (hzt : ∀ (i : Fin n) (j : Fin 2),
      zx i * zt j = (a i j : k) • (zt j * zx i) + b i j • zx i + algebraMap k A (p i))
    (hzx : ∀ i j : Fin n, i < j →
      zx j * zx i = (c i j : k) • (zx i * zx j) + algebraMap k A (q0 i j) +
        ∑ l : Fin n, qk i j l • zx l)
    (hfg_X : ∀ j : Fin 2,
      twoVarLiftAlgHom hs yt htt yx hxt hxx (zt j) = ι (MvPolynomial.X j))
    (hfg_x : ∀ i : Fin n, twoVarLiftAlgHom hs yt htt yx hxt hxx (zx i) = x i)
    (hgf_X : ∀ j : Fin 2,
      twoVarLiftAlgHom hs zt hztt zx hzt hzx (yt j) = ι (MvPolynomial.X j))
    (hgf_x : ∀ i : Fin n, twoVarLiftAlgHom hs zt hztt zx hzt hzx (yx i) = x i) : A ≃ₐ[k] A :=
  AlgEquiv.ofAlgHom (twoVarLiftAlgHom hs yt htt yx hxt hxx)
    (twoVarLiftAlgHom hs zt hztt zx hzt hzx)
    (spbw_mvPoly_algHom_ext h (fun j ↦ by simpa using hfg_X j) (fun i ↦ by simpa using hfg_x i))
    (spbw_mvPoly_algHom_ext h (fun j ↦ by simpa using hgf_X j) (fun i ↦ by simpa using hgf_x i))

@[simp] theorem twoVarLiftAlgEquiv_apply_X (hs : IsTwoVarSkewPBW h a b p c q0 qk)
    {yt : Fin 2 → A} {htt} {yx : Fin n → A} {hxt hxx}
    {zt : Fin 2 → A} {hztt} {zx : Fin n → A} {hzt hzx} {hfg_X hfg_x hgf_X hgf_x} (j : Fin 2) :
    twoVarLiftAlgEquiv hs yt htt yx hxt hxx zt hztt zx hzt hzx hfg_X hfg_x hgf_X hgf_x
      (ι (MvPolynomial.X j)) = yt j := twoVarLiftAlgHom_apply_X hs yt htt yx hxt hxx j

@[simp] theorem twoVarLiftAlgEquiv_apply_var (hs : IsTwoVarSkewPBW h a b p c q0 qk)
    {yt : Fin 2 → A} {htt} {yx : Fin n → A} {hxt hxx}
    {zt : Fin 2 → A} {hztt} {zx : Fin n → A} {hzt hzx} {hfg_X hfg_x hgf_X hgf_x} (i : Fin n) :
    twoVarLiftAlgEquiv hs yt htt yx hxt hxx zt hztt zx hzt hzx hfg_X hfg_x hgf_X hgf_x (x i) =
      yx i := twoVarLiftAlgHom_apply_var hs yt htt yx hxt hxx i

@[simp] theorem twoVarLiftAlgEquiv_symm_apply_X (hs : IsTwoVarSkewPBW h a b p c q0 qk)
    {yt : Fin 2 → A} {htt} {yx : Fin n → A} {hxt hxx}
    {zt : Fin 2 → A} {hztt} {zx : Fin n → A} {hzt hzx} {hfg_X hfg_x hgf_X hgf_x} (j : Fin 2) :
    (twoVarLiftAlgEquiv hs yt htt yx hxt hxx zt hztt zx hzt hzx hfg_X hfg_x hgf_X hgf_x).symm
      (ι (MvPolynomial.X j)) = zt j := twoVarLiftAlgHom_apply_X hs zt hztt zx hzt hzx j

@[simp] theorem twoVarLiftAlgEquiv_symm_apply_var (hs : IsTwoVarSkewPBW h a b p c q0 qk)
    {yt : Fin 2 → A} {htt} {yx : Fin n → A} {hxt hxx}
    {zt : Fin 2 → A} {hztt} {zx : Fin n → A} {hzt hzx} {hfg_X hfg_x hgf_X hgf_x} (i : Fin n) :
    (twoVarLiftAlgEquiv hs yt htt yx hxt hxx zt hztt zx hzt hzx hfg_X hfg_x hgf_X hgf_x).symm
      (x i) = zx i := twoVarLiftAlgHom_apply_var hs zt hztt zx hzt hzx i

end TwoVarLift

end LiftAlgHom

section TwistedDerivLift

private def upperTri {A : Type*} [Zero A] (u b d : A) : Matrix (Fin 2) (Fin 2) A :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then u else b) else (if j = 0 then 0 else d)

@[simp] private lemma upperTri_00 {A : Type*} [Zero A] (u b d : A) : upperTri u b d 0 0 = u := rfl
@[simp] private lemma upperTri_01 {A : Type*} [Zero A] (u b d : A) : upperTri u b d 0 1 = b := rfl
@[simp] private lemma upperTri_10 {A : Type*} [Zero A] (u b d : A) : upperTri u b d 1 0 = 0 := rfl
@[simp] private lemma upperTri_11 {A : Type*} [Zero A] (u b d : A) : upperTri u b d 1 1 = d := rfl

private lemma upperTri_add {A : Type*} [AddZeroClass A] (u₁ b₁ d₁ u₂ b₂ d₂ : A) :
    upperTri u₁ b₁ d₁ + upperTri u₂ b₂ d₂ = upperTri (u₁ + u₂) (b₁ + b₂) (d₁ + d₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma upperTri_mul {A : Type*} [NonUnitalNonAssocSemiring A] (u₁ b₁ d₁ u₂ b₂ d₂ : A) :
    upperTri u₁ b₁ d₁ * upperTri u₂ b₂ d₂ =
      upperTri (u₁ * u₂) (u₁ * b₂ + b₁ * d₂) (d₁ * d₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma upperTri_one {A : Type*} [MulZeroOneClass A] :
    (1 : Matrix (Fin 2) (Fin 2) A) = upperTri 1 0 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma upperTri_algebraMap {k A : Type*} [CommSemiring k] [Semiring A] [Algebra k A]
    (c : k) : algebraMap k (Matrix (Fin 2) (Fin 2) A) c =
      upperTri (algebraMap k A c) 0 (algebraMap k A c) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_matrix_apply]

private def mkUpperTriBaseAlgHom {k R A : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    [Ring A] [Algebra k A] (ι : R →ₐ[k] A) (ν : A →ₐ[k] A) (δR : R →ₗ[k] A)
    (hδ1 : δR 1 = 0) (hδ_mul : ∀ r s : R, δR (r * s) = δR r * ι s + ν (ι r) * δR s) :
    R →ₐ[k] Matrix (Fin 2) (Fin 2) A where
  toFun r := upperTri (ν (ι r)) (δR r) (ι r)
  map_one' := by simp [hδ1, upperTri_one]
  map_mul' r s := by
    rw [map_mul ι, map_mul ν, hδ_mul, upperTri_mul, add_comm (δR r * ι s)]
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_add' r s := by simp [upperTri_add]
  commutes' c := by
    have hδc : δR (algebraMap k R c) = 0 := by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, hδ1, smul_zero]
    rw [ι.commutes, ν.commutes, hδc, upperTri_algebraMap]

private noncomputable def spbwTwistedDeriv_aux {k R A : Type*} [CommSemiring k] [Ring R]
    [Algebra k R] [Ring A] [Algebra k A] {ι : R →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    (h : IsSkewPBWExtension ι.toRingHom n x) (ν : A →ₐ[k] A) (δR : R →ₗ[k] A)
    (hδ1 : δR 1 = 0) (hδ_mul : ∀ r s : R, δR (r * s) = δR r * ι s + ν (ι r) * δR s)
    (δx : Fin n → A)
    (hσδ_mat : ∀ (i : Fin n) (r : R),
      upperTri (ν (x i)) (δx i) (x i) * upperTri (ν (ι r)) (δR r) (ι r) =
        upperTri (ν (ι (h.sigma i r))) (δR (h.sigma i r)) (ι (h.sigma i r)) *
            upperTri (ν (x i)) (δx i) (x i) +
          upperTri (ν (ι (h.delta i r))) (δR (h.delta i r)) (ι (h.delta i r)))
    (hxx_mat : ∀ i j : Fin n, i < j →
      upperTri (ν (x j)) (δx j) (x j) * upperTri (ν (x i)) (δx i) (x i) =
        upperTri (ν (ι (h.mulVarCoeff i j))) (δR (h.mulVarCoeff i j)) (ι (h.mulVarCoeff i j)) *
            (upperTri (ν (x i)) (δx i) (x i) * upperTri (ν (x j)) (δx j) (x j)) +
          upperTri (ν (ι (h.mulVarR0 i j))) (δR (h.mulVarR0 i j)) (ι (h.mulVarR0 i j)) +
          ∑ l : Fin n,
            upperTri (ν (ι (h.mulVarRk i j l))) (δR (h.mulVarRk i j l)) (ι (h.mulVarRk i j l)) *
              upperTri (ν (x l)) (δx l) (x l)) :
    { Φ : A →ₐ[k] Matrix (Fin 2) (Fin 2) A //
      (∀ a : A, Φ a 1 0 = 0) ∧ (∀ a : A, Φ a 0 0 = ν a) ∧ (∀ a : A, Φ a 1 1 = a) ∧
      (∀ r : R, Φ (ι r) 0 1 = δR r) ∧ (∀ i : Fin n, Φ (x i) 0 1 = δx i) } :=
  let φR := mkUpperTriBaseAlgHom ι ν δR hδ1 hδ_mul
  let φx : Fin n → Matrix (Fin 2) (Fin 2) A := fun i ↦ upperTri (ν (x i)) (δx i) (x i)
  let Φ := spbwLiftAlgHom h φR φx hσδ_mat hxx_mat
  have hΦr : ∀ r : R, Φ (ι r) = φR r := spbwLiftAlgHom_apply_ι h φR φx hσδ_mat hxx_mat
  have hΦx : ∀ i : Fin n, Φ (x i) = φx i := spbwLiftAlgHom_apply_var h φR φx hσδ_mat hxx_mat
  have h10 : ∀ a : A, Φ a 1 0 = 0 := by
    have hpow : ∀ (i : Fin n) (m : ℕ), (Φ (x i) ^ m) 1 0 = 0 := fun i m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, ih, zero_mul, zero_add, hΦx]; simp [φx]
    have hmon : ∀ α : Fin n →₀ ℕ, Φ (monomial x α) 1 0 = 0 := fun α ↦ by
      rw [algHom_monomial, monomial_def]
      have hlist : ∀ l : List (Matrix (Fin 2) (Fin 2) A),
          (∀ M ∈ l, M 1 0 = 0) → l.prod 1 0 = 0 := fun l hl ↦ by
        induction l with
        | nil => simp
        | cons M l ih =>
          rw [List.prod_cons, Matrix.mul_apply, Fin.sum_univ_two,
            hl M List.mem_cons_self, ih fun N hN ↦ hl N (List.mem_cons_of_mem M hN)]
          simp
      refine hlist _ fun M hM ↦ ?_
      rcases List.mem_ofFn.mp hM with ⟨i, rfl⟩
      exact hpow i (α i)
    intro a
    conv_lhs =>
      rw [h.coords_spec a, Finsupp.sum, map_sum, Matrix.sum_apply]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two, hmon α, mul_zero, add_zero, hΦr]
    simp [φR, mkUpperTriBaseAlgHom]
  let p00 : A →ₐ[k] A :=
    { toFun := fun a ↦ Φ a 0 0
      map_one' := by simp
      map_mul' := fun a b ↦ by simp [map_mul, Matrix.mul_apply, Fin.sum_univ_two, h10 b]
      map_zero' := by simp
      map_add' := fun a b ↦ by simp
      commutes' := fun c ↦ by simp [AlgHom.commutes, Matrix.algebraMap_matrix_apply] }
  let p11 : A →ₐ[k] A :=
    { toFun := fun a ↦ Φ a 1 1
      map_one' := by simp
      map_mul' := fun a b ↦ by simp [map_mul, Matrix.mul_apply, Fin.sum_univ_two, h10 a]
      map_zero' := by simp
      map_add' := fun a b ↦ by simp
      commutes' := fun c ↦ by simp [AlgHom.commutes, Matrix.algebraMap_matrix_apply] }
  have hp00 : p00 = ν := spbw_algHom_ext h
    (fun r ↦ by simp [p00, hΦr, φR, mkUpperTriBaseAlgHom]) (fun i ↦ by simp [p00, hΦx, φx])
  have hp11 : p11 = AlgHom.id k A := spbw_algHom_ext h
    (fun r ↦ by simp [p11, hΦr, φR, mkUpperTriBaseAlgHom]) (fun i ↦ by simp [p11, hΦx, φx])
  ⟨Φ, h10, fun a ↦ AlgHom.congr_fun hp00 a, fun a ↦ AlgHom.congr_fun hp11 a,
    fun r ↦ by simp [hΦr, φR, mkUpperTriBaseAlgHom], fun i ↦ by simp [hΦx, φx]⟩

private lemma spbw_twistedDeriv_hσδ_mat {k R A : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    [Ring A] [Algebra k A] {ι : R →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    (h : IsSkewPBWExtension ι.toRingHom n x) (ν : A →ₐ[k] A) (δR : R →ₗ[k] A) (δx : Fin n → A)
    (hσδ : ∀ (i : Fin n) (r : R), ν (x i) * δR r + δx i * ι r =
      ν (ι (h.sigma i r)) * δx i + δR (h.sigma i r) * x i + δR (h.delta i r))
    (i : Fin n) (r : R) :
    upperTri (ν (x i)) (δx i) (x i) * upperTri (ν (ι r)) (δR r) (ι r) =
      upperTri (ν (ι (h.sigma i r))) (δR (h.sigma i r)) (ι (h.sigma i r)) *
          upperTri (ν (x i)) (δx i) (x i) +
        upperTri (ν (ι (h.delta i r))) (δR (h.delta i r)) (ι (h.delta i r)) := by
  rw [upperTri_mul, upperTri_mul, upperTri_add]; congr 1
  · simpa using congrArg ν (h.mul_ι_eq i r)
  · simpa [add_assoc] using hσδ i r
  · exact h.mul_ι_eq i r

private lemma spbw_twistedDeriv_hxx_mat {k R A : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    [Ring A] [Algebra k A] {ι : R →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    (h : IsSkewPBWExtension ι.toRingHom n x) (ν : A →ₐ[k] A) (δR : R →ₗ[k] A) (δx : Fin n → A)
    (hxx : ∀ i j : Fin n, i < j → ν (x j) * δx i + δx j * x i =
      ν (ι (h.mulVarCoeff i j)) * (ν (x i) * δx j + δx i * x j) +
        δR (h.mulVarCoeff i j) * (x i * x j) + δR (h.mulVarR0 i j) +
        ∑ l : Fin n, (ν (ι (h.mulVarRk i j l)) * δx l + δR (h.mulVarRk i j l) * x l))
    (i j : Fin n) (hij : i < j) :
    upperTri (ν (x j)) (δx j) (x j) * upperTri (ν (x i)) (δx i) (x i) =
      upperTri (ν (ι (h.mulVarCoeff i j))) (δR (h.mulVarCoeff i j)) (ι (h.mulVarCoeff i j)) *
          (upperTri (ν (x i)) (δx i) (x i) * upperTri (ν (x j)) (δx j) (x j)) +
        upperTri (ν (ι (h.mulVarR0 i j))) (δR (h.mulVarR0 i j)) (ι (h.mulVarR0 i j)) +
        ∑ l : Fin n,
          upperTri (ν (ι (h.mulVarRk i j l))) (δR (h.mulVarRk i j l)) (ι (h.mulVarRk i j l)) *
            upperTri (ν (x l)) (δx l) (x l) := by
  have hrel := sub_eq_iff_eq_add'.mp (h.mul_var_eq i j)
  have hνrel := congrArg ν hrel
  simp only [map_add, map_mul, map_sum] at hνrel
  ext a b; fin_cases a <;> fin_cases b
  · simpa [upperTri_mul, upperTri_add, Matrix.sum_apply, add_assoc] using hνrel
  · simpa [upperTri_mul, upperTri_add, Matrix.sum_apply, add_assoc] using hxx i j hij
  · simp [upperTri_mul, upperTri_add, Matrix.sum_apply]
  · simpa [upperTri_mul, upperTri_add, Matrix.sum_apply, add_assoc] using hrel

section GenericTwistedDeriv

variable {k R A : Type*} [CommSemiring k] [Ring R] [Algebra k R] [Ring A] [Algebra k A]
  {ι : R →ₐ[k] A} {n : ℕ} {x : Fin n → A}

/-- Construct a `ν`-twisted derivation `∂ : A →ₗ[k] A` on a skew PBW extension `A` from a
compatible `(δR, δx)` on the base ring `R` and generators `x`. -/
noncomputable def spbwTwistedDeriv (h : IsSkewPBWExtension ι.toRingHom n x)
    (ν : A →ₐ[k] A) (δR : R →ₗ[k] A) (hδ1 : δR 1 = 0)
    (hδ_mul : ∀ r s : R, δR (r * s) = δR r * ι s + ν (ι r) * δR s) (δx : Fin n → A)
    (hσδ : ∀ (i : Fin n) (r : R), ν (x i) * δR r + δx i * ι r =
      ν (ι (h.sigma i r)) * δx i + δR (h.sigma i r) * x i + δR (h.delta i r))
    (hxx : ∀ i j : Fin n, i < j → ν (x j) * δx i + δx j * x i =
      ν (ι (h.mulVarCoeff i j)) * (ν (x i) * δx j + δx i * x j) +
        δR (h.mulVarCoeff i j) * (x i * x j) + δR (h.mulVarR0 i j) +
        ∑ l : Fin n, (ν (ι (h.mulVarRk i j l)) * δx l + δR (h.mulVarRk i j l) * x l)) :
    A →ₗ[k] A :=
  (Matrix.entryLinearMap k A 0 1).comp
    (spbwTwistedDeriv_aux h ν δR hδ1 hδ_mul δx
      (spbw_twistedDeriv_hσδ_mat h ν δR δx hσδ)
      (spbw_twistedDeriv_hxx_mat h ν δR δx hxx)).1.toLinearMap

theorem spbwTwistedDeriv_leibniz (h : IsSkewPBWExtension ι.toRingHom n x) (ν : A →ₐ[k] A)
    (δR : R →ₗ[k] A) (hδ1 : δR 1 = 0)
    (hδ_mul : ∀ r s : R, δR (r * s) = δR r * ι s + ν (ι r) * δR s)
    (δx : Fin n → A) (hσδ) (hxx) (a b : A) :
    spbwTwistedDeriv h ν δR hδ1 hδ_mul δx hσδ hxx (a * b) =
      spbwTwistedDeriv h ν δR hδ1 hδ_mul δx hσδ hxx a * b +
        ν a * spbwTwistedDeriv h ν δR hδ1 hδ_mul δx hσδ hxx b := by
  let aux := spbwTwistedDeriv_aux h ν δR hδ1 hδ_mul δx
    (spbw_twistedDeriv_hσδ_mat h ν δR δx hσδ) (spbw_twistedDeriv_hxx_mat h ν δR δx hxx)
  change aux.1 (a * b) 0 1 = aux.1 a 0 1 * b + ν a * aux.1 b 0 1
  rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two, aux.2.2.1 a, aux.2.2.2.1 b, add_comm]

@[simp] theorem spbwTwistedDeriv_ι (h : IsSkewPBWExtension ι.toRingHom n x) (ν : A →ₐ[k] A)
    (δR : R →ₗ[k] A) (hδ1 : δR 1 = 0)
    (hδ_mul : ∀ r s : R, δR (r * s) = δR r * ι s + ν (ι r) * δR s)
    (δx : Fin n → A) (hσδ) (hxx) (r : R) :
    spbwTwistedDeriv h ν δR hδ1 hδ_mul δx hσδ hxx (ι r) = δR r :=
  (spbwTwistedDeriv_aux h ν δR hδ1 hδ_mul δx
    (spbw_twistedDeriv_hσδ_mat h ν δR δx hσδ)
    (spbw_twistedDeriv_hxx_mat h ν δR δx hxx)).2.2.2.2.1 r

@[simp] theorem spbwTwistedDeriv_var (h : IsSkewPBWExtension ι.toRingHom n x) (ν : A →ₐ[k] A)
    (δR : R →ₗ[k] A) (hδ1 : δR 1 = 0)
    (hδ_mul : ∀ r s : R, δR (r * s) = δR r * ι s + ν (ι r) * δR s)
    (δx : Fin n → A) (hσδ) (hxx) (i : Fin n) :
    spbwTwistedDeriv h ν δR hδ1 hδ_mul δx hσδ hxx (x i) = δx i :=
  (spbwTwistedDeriv_aux h ν δR hδ1 hδ_mul δx
    (spbw_twistedDeriv_hσδ_mat h ν δR δx hσδ)
    (spbw_twistedDeriv_hxx_mat h ν δR δx hxx)).2.2.2.2.2 i

end GenericTwistedDeriv

section SingleVarTwistedDeriv

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
  {ι : Polynomial k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
  {h : IsSkewPBWExtension ι.toRingHom n x} {a : Fin n → kˣ} {b : Fin n → k}
  {p : Fin n → Polynomial k} {c : Fin n → Fin n → kˣ} {q0 : Fin n → Fin n → k}
  {qk : Fin n → Fin n → Fin n → k}

private lemma singleVar_twistedDeriv_hσδ (hs : IsSingleVarSkewPBW h a b p c q0 qk)
    (ν : A →ₐ[k] A) (δR : Polynomial k →ₗ[k] A) (hδ1 : δR 1 = 0)
    (hδ_mul : ∀ r s : Polynomial k, δR (r * s) = δR r * ι s + ν (ι r) * δR s) (δx : Fin n → A)
    (hxt : ∀ i : Fin n, ν (x i) * δR Polynomial.X + δx i * ι Polynomial.X =
      (a i : k) • (ν (ι Polynomial.X) * δx i) + b i • δx i +
        (a i : k) • (δR Polynomial.X * x i) + δR (p i)) (i : Fin n) (r : Polynomial k) :
    ν (x i) * δR r + δx i * ι r =
      ν (ι (h.sigma i r)) * δx i + δR (h.sigma i r) * x i + δR (h.delta i r) := by
  let φR := mkUpperTriBaseAlgHom ι ν δR hδ1 hδ_mul
  let φx : Fin n → Matrix (Fin 2) (Fin 2) A := fun j ↦ upperTri (ν (x j)) (δx j) (x j)
  have hφR : ∀ s : Polynomial k, φR s = upperTri (ν (ι s)) (δR s) (ι s) := fun _ ↦ rfl
  have hC0 : ∀ t : k, δR (Polynomial.C t) = 0 := fun t ↦ by
    rw [← Polynomial.algebraMap_eq, Algebra.algebraMap_eq_smul_one, map_smul, hδ1, smul_zero]
  have hC : ∀ t : k, ι (Polynomial.C t) = algebraMap k A t := fun t ↦ by
    rw [← Polynomial.algebraMap_eq, ι.commutes]
  have hνC : ∀ t : k, ν (ι (Polynomial.C t)) = algebraMap k A t := fun t ↦ by rw [hC t, ν.commutes]
  have hX : ∀ j : Fin n,
      φx j * φR Polynomial.X = φR (h.sigma j Polynomial.X) * φx j + φR (h.delta j Polynomial.X) :=
    fun j ↦ by
      rw [← h.sigmaAlgHom_apply j, hs.sigmaAlgHom_eq j, polyAffineEndo_X,
        ← h.sigmaDerivation_apply j, hs.sigmaDerivation_apply_eq j, polyDividedDiff_X]
      have hδlin : δR (Polynomial.C (a j : k) * Polynomial.X + Polynomial.C (b j)) =
          (a j : k) • δR Polynomial.X := by
        rw [map_add, hC0 (b j), add_zero, ← Polynomial.smul_eq_C_mul, map_smul]
      simp only [φx, hφR, upperTri_mul, upperTri_add]; congr 1
      · simpa only [map_add, map_mul, hνC, ν.commutes, Algebra.smul_def, add_mul, mul_assoc,
          add_assoc] using congrArg ν (hs.x_mul_X j)
      · rw [map_add, map_mul, map_add, map_mul, hνC, hνC, hδlin, add_mul, Algebra.smul_def]
        simpa only [Algebra.smul_def, mul_assoc, add_assoc] using hxt j
      · simpa only [map_add, map_mul, hC, Algebra.smul_def, add_mul, mul_assoc, add_assoc] using
          hs.x_mul_X j
  have hm := congrArg (fun M : Matrix (Fin 2) (Fin 2) A ↦ M 0 1)
    (spbw_poly_sigmaDelta_of_X h φR φx hX i r)
  simpa [φx, hφR, upperTri_mul, upperTri_add, add_assoc] using hm

private lemma singleVar_twistedDeriv_hxx (hs : IsSingleVarSkewPBW h a b p c q0 qk)
    (ν : A →ₐ[k] A) (δR : Polynomial k →ₗ[k] A) (hδ1 : δR 1 = 0) (δx : Fin n → A)
    (hxx : ∀ i j : Fin n, i < j → ν (x j) * δx i + δx j * x i =
      (c i j : k) • (ν (x i) * δx j + δx i * x j) + ∑ l : Fin n, qk i j l • δx l)
    (i j : Fin n) (hij : i < j) :
    ν (x j) * δx i + δx j * x i =
      ν (ι (h.mulVarCoeff i j)) * (ν (x i) * δx j + δx i * x j) +
        δR (h.mulVarCoeff i j) * (x i * x j) + δR (h.mulVarR0 i j) +
        ∑ l : Fin n, (ν (ι (h.mulVarRk i j l)) * δx l + δR (h.mulVarRk i j l) * x l) := by
  have hC0 : ∀ t : k, δR (Polynomial.C t) = 0 := fun t ↦ by
    rw [← Polynomial.algebraMap_eq, Algebra.algebraMap_eq_smul_one, map_smul, hδ1, smul_zero]
  obtain ⟨hc, hr0, hrk⟩ := singleVar_mulVar_params hs hij
  rw [hc, hr0, hC0, hC0, zero_mul, add_zero, add_zero, ← Polynomial.algebraMap_eq, ι.commutes,
    ν.commutes, ← Algebra.smul_def]
  have hsum : (∑ l : Fin n, (ν (ι (h.mulVarRk i j l)) * δx l +
      δR (h.mulVarRk i j l) * x l)) = ∑ l : Fin n, qk i j l • δx l :=
    Finset.sum_congr rfl fun l _ ↦ by
      rw [hrk l, hC0, zero_mul, add_zero, ← Polynomial.algebraMap_eq, ι.commutes, ν.commutes,
        ← Algebra.smul_def]
  rw [hsum]; exact hxx i j hij

/-- Construct a `ν`-twisted derivation on a `IsSingleVarSkewPBW` extension checking `(x i, t)`
only at `Polynomial.X`. -/
noncomputable def singleVarTwistedDeriv (hs : IsSingleVarSkewPBW h a b p c q0 qk)
    (ν : A →ₐ[k] A) (δR : Polynomial k →ₗ[k] A) (hδ1 : δR 1 = 0)
    (hδ_mul : ∀ r s : Polynomial k, δR (r * s) = δR r * ι s + ν (ι r) * δR s) (δx : Fin n → A)
    (hxt : ∀ i : Fin n, ν (x i) * δR Polynomial.X + δx i * ι Polynomial.X =
      (a i : k) • (ν (ι Polynomial.X) * δx i) + b i • δx i +
        (a i : k) • (δR Polynomial.X * x i) + δR (p i))
    (hxx : ∀ i j : Fin n, i < j → ν (x j) * δx i + δx j * x i =
      (c i j : k) • (ν (x i) * δx j + δx i * x j) + ∑ l : Fin n, qk i j l • δx l) :
    A →ₗ[k] A :=
  spbwTwistedDeriv h ν δR hδ1 hδ_mul δx
    (singleVar_twistedDeriv_hσδ hs ν δR hδ1 hδ_mul δx hxt)
    (singleVar_twistedDeriv_hxx hs ν δR hδ1 δx hxx)

theorem singleVarTwistedDeriv_leibniz (hs : IsSingleVarSkewPBW h a b p c q0 qk)
    (ν : A →ₐ[k] A) (δR : Polynomial k →ₗ[k] A) (hδ1 : δR 1 = 0)
    (hδ_mul : ∀ r s : Polynomial k, δR (r * s) = δR r * ι s + ν (ι r) * δR s)
    (δx : Fin n → A) (hxt) (hxx) (u v : A) :
    singleVarTwistedDeriv hs ν δR hδ1 hδ_mul δx hxt hxx (u * v) =
      singleVarTwistedDeriv hs ν δR hδ1 hδ_mul δx hxt hxx u * v +
        ν u * singleVarTwistedDeriv hs ν δR hδ1 hδ_mul δx hxt hxx v :=
  spbwTwistedDeriv_leibniz h ν δR hδ1 hδ_mul δx
    (singleVar_twistedDeriv_hσδ hs ν δR hδ1 hδ_mul δx hxt)
    (singleVar_twistedDeriv_hxx hs ν δR hδ1 δx hxx) u v

@[simp] theorem singleVarTwistedDeriv_ι (hs : IsSingleVarSkewPBW h a b p c q0 qk)
    (ν : A →ₐ[k] A) (δR : Polynomial k →ₗ[k] A) (hδ1 : δR 1 = 0)
    (hδ_mul : ∀ r s : Polynomial k, δR (r * s) = δR r * ι s + ν (ι r) * δR s)
    (δx : Fin n → A) (hxt) (hxx) (r : Polynomial k) :
    singleVarTwistedDeriv hs ν δR hδ1 hδ_mul δx hxt hxx (ι r) = δR r :=
  spbwTwistedDeriv_ι h ν δR hδ1 hδ_mul δx
    (singleVar_twistedDeriv_hσδ hs ν δR hδ1 hδ_mul δx hxt)
    (singleVar_twistedDeriv_hxx hs ν δR hδ1 δx hxx) r

@[simp] theorem singleVarTwistedDeriv_var (hs : IsSingleVarSkewPBW h a b p c q0 qk)
    (ν : A →ₐ[k] A) (δR : Polynomial k →ₗ[k] A) (hδ1 : δR 1 = 0)
    (hδ_mul : ∀ r s : Polynomial k, δR (r * s) = δR r * ι s + ν (ι r) * δR s)
    (δx : Fin n → A) (hxt) (hxx) (i : Fin n) :
    singleVarTwistedDeriv hs ν δR hδ1 hδ_mul δx hxt hxx (x i) = δx i :=
  spbwTwistedDeriv_var h ν δR hδ1 hδ_mul δx
    (singleVar_twistedDeriv_hσδ hs ν δR hδ1 hδ_mul δx hxt)
    (singleVar_twistedDeriv_hxx hs ν δR hδ1 δx hxx) i

end SingleVarTwistedDeriv

section TwoVarTwistedDeriv

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
  {ι : MvPolynomial (Fin 2) k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
  {h : IsSkewPBWExtension ι.toRingHom n x} {a : Fin n → Fin 2 → kˣ} {b : Fin n → Fin 2 → k}
  {p : Fin n → k} {c : Fin n → Fin n → kˣ} {q0 : Fin n → Fin n → k}
  {qk : Fin n → Fin n → Fin n → k}

private lemma twoVar_twistedDeriv_hσδ (hs : IsTwoVarSkewPBW h a b p c q0 qk)
    (ν : A →ₐ[k] A) (δR : MvPolynomial (Fin 2) k →ₗ[k] A) (hδ1 : δR 1 = 0)
    (hδ_mul : ∀ r s : MvPolynomial (Fin 2) k, δR (r * s) = δR r * ι s + ν (ι r) * δR s)
    (δx : Fin n → A)
    (hxt : ∀ (i : Fin n) (j : Fin 2),
      ν (x i) * δR (MvPolynomial.X j) + δx i * ι (MvPolynomial.X j) =
        (a i j : k) • (ν (ι (MvPolynomial.X j)) * δx i) + b i j • δx i +
          (a i j : k) • (δR (MvPolynomial.X j) * x i))
    (i : Fin n) (r : MvPolynomial (Fin 2) k) :
    ν (x i) * δR r + δx i * ι r =
      ν (ι (h.sigma i r)) * δx i + δR (h.sigma i r) * x i + δR (h.delta i r) := by
  let φR := mkUpperTriBaseAlgHom ι ν δR hδ1 hδ_mul
  let φx : Fin n → Matrix (Fin 2) (Fin 2) A := fun l ↦ upperTri (ν (x l)) (δx l) (x l)
  have hφR : ∀ s : MvPolynomial (Fin 2) k, φR s = upperTri (ν (ι s)) (δR s) (ι s) := fun _ ↦ rfl
  have hC0 : ∀ t : k, δR (MvPolynomial.C t) = 0 := fun t ↦ by
    rw [← MvPolynomial.algebraMap_eq, Algebra.algebraMap_eq_smul_one, map_smul, hδ1, smul_zero]
  have hC : ∀ t : k, ι (MvPolynomial.C t) = algebraMap k A t := fun t ↦ by
    rw [← MvPolynomial.algebraMap_eq, ι.commutes]
  have hνC : ∀ t : k, ν (ι (MvPolynomial.C t)) = algebraMap k A t := fun t ↦ by
    rw [hC t, ν.commutes]
  have hX : ∀ (l : Fin n) (j : Fin 2), φx l * φR (MvPolynomial.X j) =
      φR (h.sigma l (MvPolynomial.X j)) * φx l + φR (h.delta l (MvPolynomial.X j)) := fun l j ↦ by
    rw [← h.sigmaAlgHom_apply l, hs.sigmaAlgHom_X l j, ← h.sigmaDerivation_apply l,
      hs.sigmaDerivation_X l j]
    have hδlin : δR (MvPolynomial.C (a l j : k) * MvPolynomial.X j + MvPolynomial.C (b l j)) =
        (a l j : k) • δR (MvPolynomial.X j) := by
      rw [map_add, hC0 (b l j), add_zero, MvPolynomial.C_mul', map_smul]
    simp only [φx, hφR, upperTri_mul, upperTri_add]; congr 1
    · simpa only [map_add, map_mul, hνC, ν.commutes, Algebra.smul_def, add_mul, mul_assoc,
        add_assoc] using congrArg ν (hs.x_mul_X l j)
    · rw [map_add, map_mul, map_add, map_mul, hνC, hνC, hδlin, hC0 (p l), add_zero, add_mul,
        Algebra.smul_def]
      simpa only [Algebra.smul_def, mul_assoc, add_assoc] using hxt l j
    · simpa only [map_add, map_mul, hC, Algebra.smul_def, add_mul, mul_assoc, add_assoc] using
        hs.x_mul_X l j
  have hm := congrArg (fun M : Matrix (Fin 2) (Fin 2) A ↦ M 0 1)
    (spbw_mvPoly_sigmaDelta_of_X h φR φx hX i r)
  simpa [φx, hφR, upperTri_mul, upperTri_add, add_assoc] using hm

private lemma twoVar_twistedDeriv_hxx (hs : IsTwoVarSkewPBW h a b p c q0 qk)
    (ν : A →ₐ[k] A) (δR : MvPolynomial (Fin 2) k →ₗ[k] A) (hδ1 : δR 1 = 0) (δx : Fin n → A)
    (hxx : ∀ i j : Fin n, i < j → ν (x j) * δx i + δx j * x i =
      (c i j : k) • (ν (x i) * δx j + δx i * x j) + ∑ l : Fin n, qk i j l • δx l)
    (i j : Fin n) (hij : i < j) :
    ν (x j) * δx i + δx j * x i =
      ν (ι (h.mulVarCoeff i j)) * (ν (x i) * δx j + δx i * x j) +
        δR (h.mulVarCoeff i j) * (x i * x j) + δR (h.mulVarR0 i j) +
        ∑ l : Fin n, (ν (ι (h.mulVarRk i j l)) * δx l + δR (h.mulVarRk i j l) * x l) := by
  have hC0 : ∀ t : k, δR (MvPolynomial.C t) = 0 := fun t ↦ by
    rw [← MvPolynomial.algebraMap_eq, Algebra.algebraMap_eq_smul_one, map_smul, hδ1, smul_zero]
  obtain ⟨hc, hr0, hrk⟩ := twoVar_mulVar_params hs hij
  rw [hc, hr0, hC0, hC0, zero_mul, add_zero, add_zero, ← MvPolynomial.algebraMap_eq, ι.commutes,
    ν.commutes, ← Algebra.smul_def]
  have hsum : (∑ l : Fin n, (ν (ι (h.mulVarRk i j l)) * δx l +
      δR (h.mulVarRk i j l) * x l)) = ∑ l : Fin n, qk i j l • δx l :=
    Finset.sum_congr rfl fun l _ ↦ by
      rw [hrk l, hC0, zero_mul, add_zero, ← MvPolynomial.algebraMap_eq, ι.commutes, ν.commutes,
        ← Algebra.smul_def]
  rw [hsum]; exact hxx i j hij

/-- Construct a `ν`-twisted derivation on a `IsTwoVarSkewPBW` extension checking `(x i, t j)`
only at `MvPolynomial.X j`. -/
noncomputable def twoVarTwistedDeriv (hs : IsTwoVarSkewPBW h a b p c q0 qk)
    (ν : A →ₐ[k] A) (δR : MvPolynomial (Fin 2) k →ₗ[k] A) (hδ1 : δR 1 = 0)
    (hδ_mul : ∀ r s : MvPolynomial (Fin 2) k, δR (r * s) = δR r * ι s + ν (ι r) * δR s)
    (δx : Fin n → A)
    (hxt : ∀ (i : Fin n) (j : Fin 2),
      ν (x i) * δR (MvPolynomial.X j) + δx i * ι (MvPolynomial.X j) =
        (a i j : k) • (ν (ι (MvPolynomial.X j)) * δx i) + b i j • δx i +
          (a i j : k) • (δR (MvPolynomial.X j) * x i))
    (hxx : ∀ i j : Fin n, i < j → ν (x j) * δx i + δx j * x i =
      (c i j : k) • (ν (x i) * δx j + δx i * x j) + ∑ l : Fin n, qk i j l • δx l) :
    A →ₗ[k] A :=
  spbwTwistedDeriv h ν δR hδ1 hδ_mul δx
    (twoVar_twistedDeriv_hσδ hs ν δR hδ1 hδ_mul δx hxt)
    (twoVar_twistedDeriv_hxx hs ν δR hδ1 δx hxx)

theorem twoVarTwistedDeriv_leibniz (hs : IsTwoVarSkewPBW h a b p c q0 qk)
    (ν : A →ₐ[k] A) (δR : MvPolynomial (Fin 2) k →ₗ[k] A) (hδ1 : δR 1 = 0)
    (hδ_mul : ∀ r s : MvPolynomial (Fin 2) k, δR (r * s) = δR r * ι s + ν (ι r) * δR s)
    (δx : Fin n → A) (hxt) (hxx) (u v : A) :
    twoVarTwistedDeriv hs ν δR hδ1 hδ_mul δx hxt hxx (u * v) =
      twoVarTwistedDeriv hs ν δR hδ1 hδ_mul δx hxt hxx u * v +
        ν u * twoVarTwistedDeriv hs ν δR hδ1 hδ_mul δx hxt hxx v :=
  spbwTwistedDeriv_leibniz h ν δR hδ1 hδ_mul δx
    (twoVar_twistedDeriv_hσδ hs ν δR hδ1 hδ_mul δx hxt)
    (twoVar_twistedDeriv_hxx hs ν δR hδ1 δx hxx) u v

@[simp] theorem twoVarTwistedDeriv_ι (hs : IsTwoVarSkewPBW h a b p c q0 qk)
    (ν : A →ₐ[k] A) (δR : MvPolynomial (Fin 2) k →ₗ[k] A) (hδ1 : δR 1 = 0)
    (hδ_mul : ∀ r s : MvPolynomial (Fin 2) k, δR (r * s) = δR r * ι s + ν (ι r) * δR s)
    (δx : Fin n → A) (hxt) (hxx) (r : MvPolynomial (Fin 2) k) :
    twoVarTwistedDeriv hs ν δR hδ1 hδ_mul δx hxt hxx (ι r) = δR r :=
  spbwTwistedDeriv_ι h ν δR hδ1 hδ_mul δx
    (twoVar_twistedDeriv_hσδ hs ν δR hδ1 hδ_mul δx hxt)
    (twoVar_twistedDeriv_hxx hs ν δR hδ1 δx hxx) r

@[simp] theorem twoVarTwistedDeriv_var (hs : IsTwoVarSkewPBW h a b p c q0 qk)
    (ν : A →ₐ[k] A) (δR : MvPolynomial (Fin 2) k →ₗ[k] A) (hδ1 : δR 1 = 0)
    (hδ_mul : ∀ r s : MvPolynomial (Fin 2) k, δR (r * s) = δR r * ι s + ν (ι r) * δR s)
    (δx : Fin n → A) (hxt) (hxx) (i : Fin n) :
    twoVarTwistedDeriv hs ν δR hδ1 hδ_mul δx hxt hxx (x i) = δx i :=
  spbwTwistedDeriv_var h ν δR hδ1 hδ_mul δx
    (twoVar_twistedDeriv_hσδ hs ν δR hδ1 hδ_mul δx hxt)
    (twoVar_twistedDeriv_hxx hs ν δR hδ1 δx hxx) i

end TwoVarTwistedDeriv

end TwistedDerivLift

end Papers.arxiv_2409_18947
