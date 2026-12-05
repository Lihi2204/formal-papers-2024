module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. Chapovskyi, O. Kozachok, A. Petravchuk,
   "Decomposition of matrices from $SL_ 2(K[x, y])$", arXiv:2412.03688 (v1),
   https://arxiv.org/abs/2412.03688. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (CC BY 4.0 Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_03688.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import PaperLib.RingTheory.UnimodularRow.RowCompletion
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import TauCeti.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.MvPolynomial.SeparateVariable

/-!
# Properties of Unimodular Rows and Quadratic Normal Forms over `K[x, y]`

This module formalizes Lemmas 2, 3, Corollary 1, and Lemmas 4, 5, and 6 of Section 2 of Chapovskyi,
Kozachok, and Petravchuk, *Decomposition of matrices from `SL_2(K[x, y])`* (`arXiv:2412.03688v1`).

## Main declarations

* `Papers.«arxiv-2412.03688».exists_eq_mul_of_relPrime_of_mul_add_mul_eq_zero`,
  `Papers.«arxiv-2412.03688».exists_gcd_syzygy_of_mul_add_mul_eq_zero`,
  `Papers.«arxiv-2412.03688».exists_factorization_of_mul_add_mul_eq_zero`: syzygy factorizations in
  unique factorization domains and `K[x, y]`.
* `Papers.«arxiv-2412.03688».not_isRelPrime_homogeneousComponent_of_isUnimodular`,
  `Papers.«arxiv-2412.03688».exists_dvd_homogeneousComponent_of_isUnimodular`,
  `Papers.«arxiv-2412.03688».one_le_totalDegree_of_isGCD_homogeneousComponent`: common divisors of
  top homogeneous components of nonconstant unimodular pairs.
* `Papers.«arxiv-2412.03688».exists_eq_mul_add_C_of_isUnimodular_of_totalDegree_eq_one`,
  `Papers.«arxiv-2412.03688».elementaryRowEquiv_one_zero_of_totalDegree_le_one`: division by a
  linear component and elementary reduction of degree-`≤ 1` unimodular rows.
* `Papers.«arxiv-2412.03688».exists_bivariateAffineAut_quadratic_normal_form`: affine canonical
  forms `x^2 + γ`, `x^2 + y`, and `x y + γ` of degree-`2` polynomials over algebraically closed
  fields of characteristic zero.
* `Papers.«arxiv-2412.03688».elementaryRowEquiv_X_sq_add_Y`,
  `Papers.«arxiv-2412.03688».exists_list_isSl2Elementary_X_sq_add_Y`,
  `Papers.«arxiv-2412.03688».elementaryRowEquiv_X_sq_add_C`: elementary reduction of
  `(x^2 + y, g)` and `(x^2 + γ, g)`.

## Source correspondence

* Lemma 2 (`\label{lem2}`, `main.tex`, lines 113–124):
  `exists_eq_mul_of_relPrime_of_mul_add_mul_eq_zero`,
  `exists_gcd_syzygy_of_mul_add_mul_eq_zero`,
  `exists_factorization_of_mul_add_mul_eq_zero`.
* Lemma 3 (`\label{lem3}`, lines 126–137):
  `not_isRelPrime_homogeneousComponent_of_isUnimodular`,
  `exists_dvd_homogeneousComponent_of_isUnimodular`,
  `one_le_totalDegree_of_isGCD_homogeneousComponent`.
* Corollary 1 (`\label{cor1}`, lines 138–144):
  `exists_eq_mul_add_C_of_isUnimodular_of_totalDegree_eq_one`,
  `elementaryRowEquiv_one_zero_of_totalDegree_le_one`.
* Lemma 4 (`\label{lem4}`, lines 148–159):
  `exists_bivariateAffineAut_quadratic_normal_form`.
* Lemma 5 (`\label{lem5}`, lines 161–174):
  `elementaryRowEquiv_X_sq_add_Y`, `exists_list_isSl2Elementary_X_sq_add_Y`.
* Lemma 6 (`\label{lem6}`, lines 176–192):
  `elementaryRowEquiv_X_sq_add_C`.
-/

public section

namespace Papers.arxiv_2412_03688

open Matrix Matrix.SpecialLinearGroup MvPolynomial

/-! ## Syzygy factorizations and top homogeneous components -/

section UFDSyzygy

variable {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]

/-- In a unique factorization domain `R`, if `h₁, h₂` are not both zero, `IsRelPrime h₁ h₂`, and
`P * h₁ + Q * h₂ = 0`, then `(P, Q) = (ψ * h₂, -ψ * h₁)` for some `ψ : R`. -/
theorem exists_eq_mul_of_relPrime_of_mul_add_mul_eq_zero {h₁ h₂ P Q : R}
    (hne : h₁ ≠ 0 ∨ h₂ ≠ 0) (hrel : IsRelPrime h₁ h₂) (h0 : P * h₁ + Q * h₂ = 0) :
    ∃ ψ : R, P = ψ * h₂ ∧ Q = -ψ * h₁ := by
  rcases eq_or_ne h₂ 0 with rfl | hh₂
  · have hh₁ : h₁ ≠ 0 := hne.resolve_right (not_not.mpr rfl)
    have hP : P = 0 := (mul_eq_zero.mp (by simpa using h0)).resolve_right hh₁
    obtain ⟨u, hu⟩ := hrel dvd_rfl (dvd_zero h₁)
    refine ⟨-Q * ((u⁻¹ : Rˣ) : R), by simp [hP], ?_⟩
    have hu_inv : ((u⁻¹ : Rˣ) : R) * h₁ = 1 := by rw [← hu, Units.inv_mul]
    linear_combination -Q * hu_inv
  · have hdvd : h₂ ∣ P * h₁ := ⟨-Q, by linear_combination h0⟩
    obtain ⟨ψ, hP⟩ := hrel.symm.dvd_of_dvd_mul_right hdvd
    refine ⟨ψ, by rw [hP, mul_comm], ?_⟩
    have hQ : Q + ψ * h₁ = 0 := (mul_eq_zero.mp (by
      calc (Q + ψ * h₁) * h₂ = P * h₁ + Q * h₂ := by rw [hP]; ring
        _ = 0 := h0)).resolve_right hh₂
    linear_combination hQ

/-- In a unique factorization domain `R`, if `f, g` are not both zero and `P * f + Q * g = 0`, then
extracting a greatest common divisor `φ` of `f` and `g` yields relatively prime `h₁, h₂` and `ψ`
with `f = φ * h₁`, `g = φ * h₂`, `P = ψ * h₂`, and `Q = -ψ * h₁`. -/
theorem exists_gcd_syzygy_of_mul_add_mul_eq_zero {f g P Q : R}
    (hfg : f ≠ 0 ∨ g ≠ 0) (h0 : P * f + Q * g = 0) :
    ∃ h₁ h₂ φ ψ : R,
      (∀ d, d ∣ f → d ∣ g → d ∣ φ) ∧
        f = φ * h₁ ∧ g = φ * h₂ ∧ IsRelPrime h₁ h₂ ∧ P = ψ * h₂ ∧ Q = -ψ * h₁ := by
  let _ : GCDMonoid R := UniqueFactorizationMonoid.toGCDMonoid R
  let φ : R := gcd f g
  have hφ0 : φ ≠ 0 := fun h ↦ by
    rcases (gcd_eq_zero_iff f g).mp h with ⟨hf0, hg0⟩
    exact hfg.elim (fun hf ↦ hf hf0) (fun hg ↦ hg hg0)
  obtain ⟨h₁, hf_eq⟩ := gcd_dvd_left f g
  obtain ⟨h₂, hg_eq⟩ := gcd_dvd_right f g
  have hh_ne : h₁ ≠ 0 ∨ h₂ ≠ 0 := by
    by_contra! hh
    rw [hh.1, mul_zero] at hf_eq
    rw [hh.2, mul_zero] at hg_eq
    exact hfg.elim (fun hf ↦ hf hf_eq) (fun hg ↦ hg hg_eq)
  have hrel : IsRelPrime h₁ h₂ := fun d hd₁ hd₂ ↦ by
    have hdφ : φ * d ∣ φ * 1 := by
      simpa only [mul_one] using
        dvd_gcd (hf_eq ▸ mul_dvd_mul_left φ hd₁) (hg_eq ▸ mul_dvd_mul_left φ hd₂)
    exact isUnit_iff_dvd_one.mpr ((mul_dvd_mul_iff_left hφ0).mp hdφ)
  have h0' : P * h₁ + Q * h₂ = 0 := by
    have hmul : φ * (P * h₁ + Q * h₂) = 0 := by
      calc φ * (P * h₁ + Q * h₂) = P * (φ * h₁) + Q * (φ * h₂) := by ring
        _ = P * f + Q * g := by rw [← hf_eq, ← hg_eq]
        _ = 0 := h0
    exact (mul_eq_zero.mp hmul).resolve_left hφ0
  obtain ⟨ψ, hP, hQ⟩ := exists_eq_mul_of_relPrime_of_mul_add_mul_eq_zero hh_ne hrel h0'
  exact ⟨h₁, h₂, φ, ψ, fun d hdf hdg ↦ dvd_gcd hdf hdg, hf_eq, hg_eq, hrel, hP, hQ⟩

end UFDSyzygy

section TopHomogeneousAndLinear

variable {K : Type*} [Field K]

/-- For nonconstant polynomials `f, g, P, Q ∈ K[x, y]` with `P * f + Q * g = 0`, there exist
nonzero `h₁, h₂, φ, ψ ∈ K[x, y]` with `IsRelPrime h₁ h₂`, `f = φ * h₁`, `g = φ * h₂`, `P = ψ * h₂`,
and `Q = -ψ * h₁`. -/
theorem exists_factorization_of_mul_add_mul_eq_zero {f g P Q : MvPolynomial (Fin 2) K}
    (hf : 1 ≤ f.totalDegree) (hg : 1 ≤ g.totalDegree)
    (hP : 1 ≤ P.totalDegree) (hQ : 1 ≤ Q.totalDegree)
    (h0 : P * f + Q * g = 0) :
    ∃ h₁ h₂ φ ψ : MvPolynomial (Fin 2) K,
      f = φ * h₁ ∧ g = φ * h₂ ∧ IsRelPrime h₁ h₂ ∧ P = ψ * h₂ ∧ Q = -ψ * h₁ ∧
        φ ≠ 0 ∧ ψ ≠ 0 ∧ h₁ ≠ 0 ∧ h₂ ≠ 0 := by
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg
  have hP0 : P ≠ 0 := by rintro rfl; simp at hP
  have hQ0 : Q ≠ 0 := by rintro rfl; simp at hQ
  obtain ⟨h₁, h₂, φ, ψ, -, hf_eq, hg_eq, hrel, hP_eq, hQ_eq⟩ :=
    exists_gcd_syzygy_of_mul_add_mul_eq_zero (Or.inl hf0) h0
  exact ⟨h₁, h₂, φ, ψ, hf_eq, hg_eq, hrel, hP_eq, hQ_eq,
    left_ne_zero_of_mul (hf_eq ▸ hf0), left_ne_zero_of_mul (hP_eq ▸ hP0),
    right_ne_zero_of_mul (hQ_eq ▸ hQ0), right_ne_zero_of_mul (hg_eq ▸ hg0)⟩

private lemma isUnit_of_ne_zero_of_totalDegree_eq_zero {σ : Type*}
    {p : MvPolynomial σ K} (hp0 : p ≠ 0) (hpdeg : p.totalDegree = 0) :
    IsUnit p := by
  have hpC : p = C (constantCoeff p) := totalDegree_eq_zero_iff_eq_C.mp hpdeg
  have hc0 : constantCoeff p ≠ 0 := fun hc ↦ hp0 (hpC.trans (by simp [hc]))
  exact hpC ▸ (Ne.isUnit hc0).map C

private lemma totalDegree_homogeneousComponent_le_self {σ : Type*} (i : ℕ)
    (p : MvPolynomial σ K) : (homogeneousComponent i p).totalDegree ≤ i := by
  rcases eq_or_ne (homogeneousComponent i p) 0 with h0 | hne
  · simp [h0]
  · exact le_of_eq ((homogeneousComponent_isHomogeneous i p).totalDegree hne)

private lemma homogeneousComponent_mul_totalDegree {σ : Type*}
    (p q : MvPolynomial σ K) :
    homogeneousComponent (p.totalDegree + q.totalDegree) (p * q) =
      homogeneousComponent p.totalDegree p * homogeneousComponent q.totalDegree q := by
  classical
  set m := p.totalDegree with hm_def
  set n := q.totalDegree
  conv_lhs => rw [← sum_homogeneousComponent p, ← hm_def]
  rw [Finset.sum_mul, map_sum, Finset.sum_eq_single m]
  · have hp_hom : (homogeneousComponent m p).IsHomogeneous m :=
      homogeneousComponent_isHomogeneous m p
    rw [mul_comm, hp_hom.homogeneousComponent_mul_right, ite_eq_left_iff.mpr fun h ↦
      absurd (Nat.le_add_right m n) h, Nat.add_sub_cancel_left, mul_comm]
  · intro i hi hne
    have hi_lt : i < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hne
    have hdeg_le : (homogeneousComponent i p * q).totalDegree ≤ i + n :=
      (totalDegree_mul _ _).trans
        (Nat.add_le_add_right (totalDegree_homogeneousComponent_le_self i p) _)
    exact homogeneousComponent_eq_zero _ _ (by omega)
  · exact fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hmem

private lemma totalDegree_lt_of_le_of_homogeneousComponent_eq_zero {σ : Type*}
    {p : MvPolynomial σ K} {m : ℕ} (hm : 1 ≤ m) (hle : p.totalDegree ≤ m)
    (hcomp : homogeneousComponent m p = 0) :
    p.totalDegree < m := by
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [totalDegree_zero]; omega
  · exact Nat.lt_of_le_of_ne hle fun heq ↦
      homogeneousComponent_totalDegree_ne_zero p hp0 (heq ▸ hcomp)

/-- If `(f, g)` is a unimodular row of nonconstant polynomials in `K[x, y]`, then the top
homogeneous components of `f` and `g` are not relatively prime. -/
theorem not_isRelPrime_homogeneousComponent_of_isUnimodular {f g : MvPolynomial (Fin 2) K}
    (huni : Module.IsUnimodular (MvPolynomial (Fin 2) K) ![f, g])
    (hf : 1 ≤ f.totalDegree) (hg : 1 ≤ g.totalDegree) :
    ¬ IsRelPrime (homogeneousComponent f.totalDegree f)
        (homogeneousComponent g.totalDegree g) := by
  intro hrel
  obtain ⟨P₀, Q₀, hPQ₀⟩ := isUnimodular_pair_iff.mp huni
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg
  set fn := homogeneousComponent f.totalDegree f
  set gl := homogeneousComponent g.totalDegree g
  have hfn0 : fn ≠ 0 := homogeneousComponent_totalDegree_ne_zero f hf0
  have hgl0 : gl ≠ 0 := homogeneousComponent_totalDegree_ne_zero g hg0
  have hgl_hom : gl.IsHomogeneous g.totalDegree := homogeneousComponent_isHomogeneous _ g
  suffices ∀ (s : ℕ) (P Q : MvPolynomial (Fin 2) K),
      P.totalDegree + Q.totalDegree ≤ s → P * f + Q * g = 1 → False from
    this (P₀.totalDegree + Q₀.totalDegree) P₀ Q₀ le_rfl hPQ₀
  intro s
  induction s using Nat.strongRecOn with
  | _ s ih =>
    intro P Q hs hPQ
    have hP0 : P ≠ 0 := by
      rintro rfl; rw [zero_mul, zero_add] at hPQ
      have hQg0 : Q * g ≠ 0 := hPQ ▸ one_ne_zero
      have hdeg := congrArg totalDegree hPQ
      rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hQg0) hg0, totalDegree_one] at hdeg
      omega
    have hQ0 : Q ≠ 0 := by
      rintro rfl; rw [zero_mul, add_zero] at hPQ
      have hPf0 : P * f ≠ 0 := hPQ ▸ one_ne_zero
      have hdeg := congrArg totalDegree hPQ
      rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hPf0) hf0, totalDegree_one] at hdeg
      omega
    set m := P.totalDegree
    set k := Q.totalDegree
    set Pm := homogeneousComponent m P
    set Qk := homogeneousComponent k Q
    have hPm0 : Pm ≠ 0 := homogeneousComponent_totalDegree_ne_zero P hP0
    have hQk0 : Qk ≠ 0 := homogeneousComponent_totalDegree_ne_zero Q hQ0
    have hcomp_one : ∀ d : ℕ, 0 < d →
        homogeneousComponent d (1 : MvPolynomial (Fin 2) K) = 0 := fun d hd ↦
      homogeneousComponent_eq_zero d 1 (by rw [totalDegree_one]; exact hd)
    have hmn_eq_kl : m + f.totalDegree = k + g.totalDegree := by
      rcases lt_trichotomy (m + f.totalDegree) (k + g.totalDegree) with hlt | heq | hgt
      · exfalso
        have hcomp := congrArg (homogeneousComponent (k + g.totalDegree)) hPQ
        rw [map_add, hcomp_one _ (by omega),
          homogeneousComponent_eq_zero _ _ ((totalDegree_mul P f).trans_lt hlt),
          zero_add, homogeneousComponent_mul_totalDegree Q g] at hcomp
        exact mul_ne_zero hQk0 hgl0 hcomp
      · exact heq
      · exfalso
        have hcomp := congrArg (homogeneousComponent (m + f.totalDegree)) hPQ
        rw [map_add, hcomp_one _ (by omega),
          homogeneousComponent_eq_zero _ _ ((totalDegree_mul Q g).trans_lt hgt),
          add_zero, homogeneousComponent_mul_totalDegree P f] at hcomp
        exact mul_ne_zero hPm0 hfn0 hcomp
    have htop : Pm * fn + Qk * gl = 0 := by
      have hcomp := congrArg (homogeneousComponent (m + f.totalDegree)) hPQ
      rw [map_add, hcomp_one _ (by omega), homogeneousComponent_mul_totalDegree P f] at hcomp
      rwa [hmn_eq_kl, homogeneousComponent_mul_totalDegree Q g] at hcomp
    obtain ⟨ψ, hPm_eq, hQk_eq⟩ :=
      exists_eq_mul_of_relPrime_of_mul_add_mul_eq_zero (Or.inl hfn0) hrel htop
    have hψ0 : ψ ≠ 0 := left_ne_zero_of_mul (hPm_eq ▸ hPm0)
    have hPm_hom : Pm.IsHomogeneous m := homogeneousComponent_isHomogeneous m P
    have hψ_hom : ψ.IsHomogeneous ψ.totalDegree :=
      (hPm_eq ▸ hPm_hom).of_mul_left hgl0
    have hm_deg : m = ψ.totalDegree + g.totalDegree := by
      have hd := congrArg totalDegree hPm_eq
      rwa [hPm_hom.totalDegree hPm0, totalDegree_mul_of_isDomain hψ0 hgl0,
        hgl_hom.totalDegree hgl0] at hd
    have hk_deg : k = ψ.totalDegree + f.totalDegree := by omega
    have hP'_lt : (P - ψ * g).totalDegree < m := by
      refine totalDegree_lt_of_le_of_homogeneousComponent_eq_zero (by omega)
        ((totalDegree_sub P (ψ * g)).trans (max_le le_rfl ((totalDegree_mul ψ g).trans (by omega))))
        ?_
      rw [map_sub, mul_comm ψ g, hψ_hom.homogeneousComponent_mul_right,
        ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
      have hsub : m - ψ.totalDegree = g.totalDegree := by omega
      rw [hsub, mul_comm gl ψ, ← hPm_eq, sub_self]
    have hQ'_lt : (Q + ψ * f).totalDegree < k := by
      refine totalDegree_lt_of_le_of_homogeneousComponent_eq_zero (by omega)
        ((totalDegree_add Q (ψ * f)).trans (max_le le_rfl ((totalDegree_mul ψ f).trans (by omega))))
        ?_
      rw [map_add, mul_comm ψ f, hψ_hom.homogeneousComponent_mul_right,
        ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
      have hsub : k - ψ.totalDegree = f.totalDegree := by omega
      change Qk + homogeneousComponent (k - ψ.totalDegree) f * ψ = 0
      rw [hsub, mul_comm fn ψ, hQk_eq, neg_mul, neg_add_cancel]
    exact ih ((P - ψ * g).totalDegree + (Q + ψ * f).totalDegree) (by omega)
      (P - ψ * g) (Q + ψ * f) le_rfl (by linear_combination hPQ)

/-- If `(f, g)` is a unimodular row of nonconstant polynomials in `K[x, y]`, then their top
homogeneous components share a common divisor of positive total degree. -/
theorem exists_dvd_homogeneousComponent_of_isUnimodular {f g : MvPolynomial (Fin 2) K}
    (huni : Module.IsUnimodular (MvPolynomial (Fin 2) K) ![f, g])
    (hf : 1 ≤ f.totalDegree) (hg : 1 ≤ g.totalDegree) :
    ∃ d : MvPolynomial (Fin 2) K,
      1 ≤ d.totalDegree ∧
        d ∣ homogeneousComponent f.totalDegree f ∧
        d ∣ homogeneousComponent g.totalDegree g := by
  have hnot := not_isRelPrime_homogeneousComponent_of_isUnimodular huni hf hg
  unfold IsRelPrime at hnot
  push Not at hnot
  obtain ⟨d, hdf, hdg, hnu⟩ := hnot
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero (homogeneousComponent_totalDegree_ne_zero f hf0) hdf
  refine ⟨d, ?_, hdf, hdg⟩
  by_contra! hd0_deg
  exact hnu (isUnit_of_ne_zero_of_totalDegree_eq_zero hd0 (Nat.lt_one_iff.mp hd0_deg))

/-- Any greatest common divisor `φ` of the top homogeneous components of a unimodular pair `(f, g)`
of nonconstant polynomials in `K[x, y]` has `1 ≤ φ.totalDegree`. -/
theorem one_le_totalDegree_of_isGCD_homogeneousComponent {f g φ : MvPolynomial (Fin 2) K}
    (huni : Module.IsUnimodular (MvPolynomial (Fin 2) K) ![f, g])
    (hf : 1 ≤ f.totalDegree) (hg : 1 ≤ g.totalDegree)
    (hφf : φ ∣ homogeneousComponent f.totalDegree f)
    (hφg : φ ∣ homogeneousComponent g.totalDegree g)
    (hmax : ∀ d,
      d ∣ homogeneousComponent f.totalDegree f →
      d ∣ homogeneousComponent g.totalDegree g → d ∣ φ) :
    1 ≤ φ.totalDegree := by
  obtain ⟨d, hd1, hdf, hdg⟩ := exists_dvd_homogeneousComponent_of_isUnimodular huni hf hg
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg
  have hprod0 :
      homogeneousComponent f.totalDegree f * homogeneousComponent g.totalDegree g ≠ 0 :=
    mul_ne_zero (homogeneousComponent_totalDegree_ne_zero f hf0)
      (homogeneousComponent_totalDegree_ne_zero g hg0)
  have hφ0 : φ ≠ 0 := left_ne_zero_of_mul (ne_zero_of_dvd_ne_zero hprod0 (mul_dvd_mul hφf hφg))
  obtain ⟨q, rfl⟩ := hmax d hdf hdg
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hφ0) (right_ne_zero_of_mul hφ0)]
  omega

/-- If `(f, g)` is a unimodular row in `K[x, y]` with `f.totalDegree = 1`, then `g = h * f + C c`
for some `h ∈ K[x, y]` and `c ∈ K` with `c ≠ 0`. -/
theorem exists_eq_mul_add_C_of_isUnimodular_of_totalDegree_eq_one
    {f g : MvPolynomial (Fin 2) K}
    (huni : Module.IsUnimodular (MvPolynomial (Fin 2) K) ![f, g])
    (hf : f.totalDegree = 1) :
    ∃ (h : MvPolynomial (Fin 2) K) (c : K), c ≠ 0 ∧ g = h * f + C c := by
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf
  have hf1_ne : homogeneousComponent 1 f ≠ 0 := by
    simpa [hf] using homogeneousComponent_totalDegree_ne_zero f hf0
  have hf1_hom : (homogeneousComponent 1 f).IsHomogeneous 1 :=
    homogeneousComponent_isHomogeneous 1 f
  suffices ∀ (l : ℕ) (g : MvPolynomial (Fin 2) K),
      g.totalDegree ≤ l →
      Module.IsUnimodular (MvPolynomial (Fin 2) K) ![f, g] →
      ∃ (h : MvPolynomial (Fin 2) K) (c : K), c ≠ 0 ∧ g = h * f + C c from
    this g.totalDegree g le_rfl huni
  intro l
  induction l using Nat.strongRecOn with
  | _ l ih =>
    intro g hgl huni_g
    rcases eq_or_ne g.totalDegree 0 with hg_zero | hg_pos
    · have hgC : g = C (constantCoeff g) := totalDegree_eq_zero_iff_eq_C.mp hg_zero
      refine ⟨0, constantCoeff g, fun hc0 ↦ ?_, by simp [← hgC]⟩
      have hg0 : g = 0 := hgC.trans (by simp [hc0])
      obtain ⟨P, Q, hPQ⟩ := isUnimodular_pair_iff.mp huni_g
      rw [hg0, mul_zero, add_zero] at hPQ
      have hPf0 : P * f ≠ 0 := hPQ ▸ one_ne_zero
      have hdeg := congrArg totalDegree hPQ
      rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hPf0) hf0, hf, totalDegree_one] at hdeg
      omega
    · have hg1 : 1 ≤ g.totalDegree := Nat.one_le_iff_ne_zero.mpr hg_pos
      obtain ⟨d, hd1, hdf, hdg⟩ :=
        exists_dvd_homogeneousComponent_of_isUnimodular huni_g (by omega) hg1
      rw [hf] at hdf
      obtain ⟨u, hfu⟩ := hdf
      have hd0 : d ≠ 0 := left_ne_zero_of_mul (hfu ▸ hf1_ne)
      have hu0 : u ≠ 0 := right_ne_zero_of_mul (hfu ▸ hf1_ne)
      have hu_deg : u.totalDegree = 0 := by
        have hdeg := congrArg totalDegree hfu
        rw [hf1_hom.totalDegree hf1_ne, totalDegree_mul_of_isDomain hd0 hu0] at hdeg
        omega
      obtain ⟨v, hv⟩ := isUnit_of_ne_zero_of_totalDegree_eq_zero hu0 hu_deg
      have hf1_dvd_d : homogeneousComponent 1 f ∣ d :=
        ⟨((v⁻¹ : (MvPolynomial (Fin 2) K)ˣ) : MvPolynomial (Fin 2) K), by
          rw [hfu, ← hv, mul_assoc, Units.mul_inv, mul_one]⟩
      obtain ⟨h₁, hh₁⟩ := hf1_dvd_d.trans hdg
      have hg0 : g ≠ 0 := by rintro rfl; simp at hg1
      have hgl_ne : homogeneousComponent g.totalDegree g ≠ 0 :=
        homogeneousComponent_totalDegree_ne_zero g hg0
      have hgl_hom : (homogeneousComponent g.totalDegree g).IsHomogeneous g.totalDegree :=
        homogeneousComponent_isHomogeneous g.totalDegree g
      have hh₁_eq : homogeneousComponent g.totalDegree g = h₁ * homogeneousComponent 1 f := by
        rw [hh₁, mul_comm]
      have hh₁0 : h₁ ≠ 0 := left_ne_zero_of_mul (hh₁_eq ▸ hgl_ne)
      have hh₁_hom : h₁.IsHomogeneous h₁.totalDegree :=
        (hh₁_eq ▸ hgl_hom).of_mul_left hf1_ne
      have hh₁_deg : g.totalDegree = h₁.totalDegree + 1 := by
        have hdeg := congrArg totalDegree hh₁_eq
        rwa [hgl_hom.totalDegree hgl_ne, totalDegree_mul_of_isDomain hh₁0 hf1_ne,
          hf1_hom.totalDegree hf1_ne] at hdeg
      set g' := g - h₁ * f
      have hg'_lt : g'.totalDegree < g.totalDegree := by
        refine totalDegree_lt_of_le_of_homogeneousComponent_eq_zero hg1
          ((totalDegree_sub g (h₁ * f)).trans
            (max_le le_rfl ((totalDegree_mul h₁ f).trans (by omega)))) ?_
        rw [map_sub, mul_comm h₁ f, hh₁_hom.homogeneousComponent_mul_right,
          ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
        have hsub : g.totalDegree - h₁.totalDegree = 1 := by omega
        rw [hsub, mul_comm _ h₁, ← hh₁_eq, sub_self]
      have huni_g' : Module.IsUnimodular (MvPolynomial (Fin 2) K) ![f, g'] := by
        have heq : (![f, g'] : Fin 2 → MvPolynomial (Fin 2) K) = ![f, g + (-h₁) * f] := by
          ext j; fin_cases j <;> simp [g', sub_eq_add_neg]
        rw [heq]
        exact (elementaryRowEquiv_pair_add_right f g (-h₁)).isUnimodular_iff.mp huni_g
      obtain ⟨h', c, hc0, hg'_eq⟩ :=
        ih g'.totalDegree (Nat.lt_of_lt_of_le hg'_lt hgl) g' le_rfl huni_g'
      exact ⟨h' + h₁, c, hc0, by linear_combination hg'_eq⟩

/-- Over `K[x, y]` for a field `K`, any unimodular row `![f, g]` with `f.totalDegree ≤ 1` is
elementarily row-equivalent to `![1, 0]`. -/
theorem elementaryRowEquiv_one_zero_of_totalDegree_le_one
    {f g : MvPolynomial (Fin 2) K}
    (huni : Module.IsUnimodular (MvPolynomial (Fin 2) K) ![f, g])
    (hf : f.totalDegree ≤ 1) :
    ElementaryRowEquiv (MvPolynomial (Fin 2) K) ![f, g] ![1, 0] := by
  rcases eq_or_ne f 0 with rfl | hf0
  · have hright : IsRightUnimodularRow (MvPolynomial (Fin 2) K) ![0, g] :=
      isRightUnimodularRow_iff_isUnimodular.mpr huni
    have hsingle := elementaryRowEquiv_single_of_eq_zero (0 : Fin 2) (k₀ := 0) hright rfl
    have heq : (Pi.single (0 : Fin 2) (1 : MvPolynomial (Fin 2) K)) = ![1, 0] := by
      ext j; fin_cases j <;> rfl
    rwa [heq] at hsingle
  · interval_cases hf_deg : f.totalDegree
    · have hfC : f = C (constantCoeff f) := totalDegree_eq_zero_iff_eq_C.mp hf_deg
      have hc0 : constantCoeff f ≠ 0 := fun hc ↦ hf0 (hfC.trans (by simp [hc]))
      exact elementaryRowEquiv_pair_one_zero_of_isUnit_left (hfC ▸ (Ne.isUnit hc0).map C)
    · obtain ⟨h, c, hc0, rfl⟩ :=
        exists_eq_mul_add_C_of_isUnimodular_of_totalDegree_eq_one huni hf_deg
      have hstep := elementaryRowEquiv_pair_add_right f (h * f + C c) (-h)
      have hrow :
          (![f, h * f + C c + -h * f] : Fin 2 → MvPolynomial (Fin 2) K) = ![f, C c] := by
        ext j; fin_cases j <;> simp
      rw [hrow] at hstep
      exact hstep.trans (elementaryRowEquiv_pair_one_zero_of_isUnit_right ((Ne.isUnit hc0).map C))

end TopHomogeneousAndLinear

/-! ## Quadratic normal forms under bivariate affine automorphisms -/

section QuadraticNormalForm

private noncomputable def quadForm {K : Type*} [CommRing K] (a b c d e k₀ : K) :
    MvPolynomial (Fin 2) K :=
  C a * X 0 ^ 2 + C b * X 0 * X 1 + C c * X 1 ^ 2 + C d * X 0 + C e * X 1 + C k₀

private lemma quadForm_eq_monomials {K : Type*} [CommRing K] (a b c d e k₀ : K) :
    quadForm a b c d e k₀ =
      monomial (Finsupp.single 0 2) a +
        monomial (Finsupp.single 0 1 + Finsupp.single 1 1) b +
        monomial (Finsupp.single 1 2) c +
        monomial (Finsupp.single 0 1) d +
        monomial (Finsupp.single 1 1) e +
        monomial 0 k₀ := by
  simp only [quadForm, monomial_eq, Finsupp.prod_zero_index, mul_one,
    Finsupp.prod_single_index, pow_zero, pow_one,
    Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
  ring

private lemma eq_quadForm_of_totalDegree_le_two {K : Type*} [CommRing K]
    {f : MvPolynomial (Fin 2) K} (hf : f.totalDegree ≤ 2) :
    ∃ a b c d e k₀ : K, f = quadForm a b c d e k₀ := by
  refine ⟨f.coeff (Finsupp.single 0 2), f.coeff (Finsupp.single 0 1 + Finsupp.single 1 1),
    f.coeff (Finsupp.single 1 2), f.coeff (Finsupp.single 0 1),
    f.coeff (Finsupp.single 1 1), f.coeff 0, ?_⟩
  ext s
  rw [quadForm_eq_monomials]
  simp only [AddMonoidAlgebra.coeff_add, coeff_monomial, Finsupp.ext_iff,
    Fin.forall_fin_two, Finsupp.add_apply, Finsupp.zero_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (one_ne_zero : (1 : Fin 2) ≠ 0),
    Finsupp.single_eq_of_ne (zero_ne_one : (0 : Fin 2) ≠ 1)]
  by_cases hs_le : s 0 + s 1 ≤ 2
  · have h0_le : s 0 ≤ 2 := by omega
    have h1_le : s 1 ≤ 2 := by omega
    interval_cases h0 : s 0 <;> interval_cases h1 : s 1 <;> try omega
    all_goals
      have hs_eq : s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) := by
        ext i; fin_cases i <;> simp
      rw [hs_eq, h0, h1]
      simp
  · have hcoeff_lhs : f.coeff s = 0 := by
      by_contra hne
      have hle := le_totalDegree (mem_support_iff.mpr hne)
      rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hle
      exact hs_le (hle.trans hf)
    rw [hcoeff_lhs]
    repeat (rw [ite_eq_right_iff.mpr fun h ↦ by omega])
    simp

private lemma bivariateAffineAut_quadForm {K : Type*} [CommRing K]
    (α₁ β₁ γ₁ α₂ β₂ γ₂ : K) (hdet : IsUnit (α₁ * β₂ - β₁ * α₂))
    (a b c d e k₀ : K) :
    bivariateAffineAut α₁ β₁ γ₁ α₂ β₂ γ₂ hdet (quadForm a b c d e k₀) =
      quadForm
        (a * α₁ ^ 2 + b * α₁ * α₂ + c * α₂ ^ 2)
        (2 * a * α₁ * β₁ + b * (α₁ * β₂ + β₁ * α₂) + 2 * c * α₂ * β₂)
        (a * β₁ ^ 2 + b * β₁ * β₂ + c * β₂ ^ 2)
        (2 * a * α₁ * γ₁ + b * (α₁ * γ₂ + γ₁ * α₂) + 2 * c * α₂ * γ₂ + d * α₁ + e * α₂)
        (2 * a * β₁ * γ₁ + b * (β₁ * γ₂ + γ₁ * β₂) + 2 * c * β₂ * γ₂ + d * β₁ + e * β₂)
        (a * γ₁ ^ 2 + b * γ₁ * γ₂ + c * γ₂ ^ 2 + d * γ₁ + e * γ₂ + k₀) := by
  simp only [quadForm, map_add, map_mul, map_pow, map_ofNat, bivariateAffineAut_C,
    bivariateAffineAut_X_zero, bivariateAffineAut_X_one]
  ring

/-- Over an algebraically closed field `K` of characteristic zero, every polynomial `f ∈ K[x, y]` of
total degree `2` is carried by a bivariate affine automorphism `θ` to one of the three canonical
forms `x^2 + γ`, `x^2 + y`, or `x y + γ` (`γ ∈ K`). -/
theorem exists_bivariateAffineAut_quadratic_normal_form
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {f : MvPolynomial (Fin 2) K} (hf : f.totalDegree = 2) :
    ∃ θ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K,
      IsBivariateAffineAut θ ∧
        ((∃ γ : K, θ f = X 0 ^ 2 + C γ) ∨
          θ f = X 0 ^ 2 + X 1 ∨
          ∃ γ : K, θ f = X 0 * X 1 + C γ) := by
  have h4 : (4 : K) ≠ 0 := by norm_num
  obtain ⟨a₀, b₀, c₀, d₀, e₀, k₀, hf_exp⟩ :=
    eq_quadForm_of_totalDegree_le_two (le_of_eq hf)
  have hquad_ne : ¬ (a₀ = 0 ∧ b₀ = 0 ∧ c₀ = 0) := by
    rintro ⟨rfl, rfl, rfl⟩
    have hle : f.totalDegree ≤ 1 := by
      rw [hf_exp]
      simp only [quadForm, map_zero, zero_mul, zero_add]
      refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
      refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;>
        exact (totalDegree_mul _ _).trans (by simp [totalDegree_X])
    omega
  by_cases hac : a₀ = 0 ∧ c₀ = 0
  · rcases hac with ⟨ha0, hc0⟩
    have hb0 : b₀ ≠ 0 := fun hb ↦ hquad_ne ⟨ha0, hb, hc0⟩
    have hdet : IsUnit (b₀⁻¹ * 1 - 0 * 0) := by simpa using (inv_ne_zero hb0).isUnit
    let θ := bivariateAffineAut b₀⁻¹ 0 (-b₀⁻¹ * e₀) 0 1 (-b₀⁻¹ * d₀) hdet
    refine ⟨θ, isBivariateAffineAut_bivariateAffineAut ..,
      Or.inr (Or.inr ⟨k₀ - b₀⁻¹ * d₀ * e₀, ?_⟩)⟩
    rw [hf_exp, ha0, hc0, bivariateAffineAut_quadForm]
    refine (?_ : _ = quadForm 0 1 0 0 0 (k₀ - b₀⁻¹ * d₀ * e₀)).trans (by simp [quadForm])
    congr 1 <;> field_simp <;> ring
  · have hex_a :
        ∃ (θ₁ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K) (a b c d e k₁ : K),
          IsBivariateAffineAut θ₁ ∧ a ≠ 0 ∧ θ₁ f = quadForm a b c d e k₁ := by
      by_cases ha0 : a₀ ≠ 0
      · exact ⟨AlgEquiv.refl, a₀, b₀, c₀, d₀, e₀, k₀, IsBivariateAffineAut.refl, ha0, hf_exp⟩
      · push Not at ha0
        have hc0 : c₀ ≠ 0 := fun hc ↦ hac ⟨ha0, hc⟩
        have hdet : IsUnit ((0 : K) * 0 - 1 * 1) := by norm_num
        let θ₁ := bivariateAffineAut (0 : K) 1 0 1 0 0 hdet
        refine ⟨θ₁, c₀, b₀, 0, e₀, d₀, k₀, isBivariateAffineAut_bivariateAffineAut .., hc0, ?_⟩
        rw [hf_exp, ha0, bivariateAffineAut_quadForm]
        congr 1 <;> ring
    obtain ⟨θ₁, a, b, c, d, e, k₁, hθ₁, ha, hf₁⟩ := hex_a
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq a⁻¹ zero_lt_two
    have hs0 : s ≠ 0 := fun h ↦ inv_ne_zero ha (by simpa [h] using hs.symm)
    have hdet₂ : IsUnit (s * 1 - (-(b / (2 * a))) * 0) := by simpa using hs0.isUnit
    let θ₂ := bivariateAffineAut s (-(b / (2 * a))) 0 0 1 0 hdet₂
    set μ : K := c - b ^ 2 / (4 * a)
    set d' : K := d * s
    set e' : K := e - d * b / (2 * a)
    have hf₂ : θ₂ (θ₁ f) = quadForm 1 0 μ d' e' k₁ := by
      rw [hf₁, bivariateAffineAut_quadForm]
      dsimp only [μ, d', e']
      congr 1
      · calc a * s ^ 2 + b * s * 0 + c * 0 ^ 2 = a * s ^ 2 := by ring
          _ = 1 := by rw [hs, mul_inv_cancel₀ ha]
      all_goals field_simp; ring
    by_cases hμ : μ = 0
    · have hdet₃ : IsUnit ((1 : K) * 1 - 0 * 0) := by norm_num
      let θ₃ := bivariateAffineAut (1 : K) 0 (-(d' / 2)) 0 1 0 hdet₃
      set γ₀ : K := k₁ - d' ^ 2 / 4
      have hf₃ : θ₃ (θ₂ (θ₁ f)) = quadForm 1 0 0 0 e' γ₀ := by
        rw [hf₂, hμ, bivariateAffineAut_quadForm]
        dsimp only [γ₀]
        congr 1 <;> field_simp <;> ring
      by_cases he' : e' = 0
      · refine ⟨(θ₁.trans θ₂).trans θ₃,
          (hθ₁.trans (isBivariateAffineAut_bivariateAffineAut ..)).trans
            (isBivariateAffineAut_bivariateAffineAut ..), Or.inl ⟨γ₀, ?_⟩⟩
        simp [AlgEquiv.trans_apply, hf₃, he', quadForm]
      · have hdet₄ : IsUnit ((1 : K) * (e')⁻¹ - 0 * 0) := by
          simpa using (inv_ne_zero he').isUnit
        let θ₄ := bivariateAffineAut (1 : K) 0 0 0 (e')⁻¹ (-(e')⁻¹ * γ₀) hdet₄
        refine ⟨((θ₁.trans θ₂).trans θ₃).trans θ₄,
          ((hθ₁.trans (isBivariateAffineAut_bivariateAffineAut ..)).trans
            (isBivariateAffineAut_bivariateAffineAut ..)).trans
            (isBivariateAffineAut_bivariateAffineAut ..), Or.inr (Or.inl ?_)⟩
        simp only [AlgEquiv.trans_apply]
        rw [hf₃, bivariateAffineAut_quadForm]
        refine (?_ : _ = quadForm (1 : K) 0 0 0 1 0).trans (by simp [quadForm])
        congr 1 <;> field_simp <;> ring
    · have hdet₃ : IsUnit ((1 : K) * 1 - 0 * 0) := by norm_num
      let θ₃ := bivariateAffineAut (1 : K) 0 (-(d' / 2)) 0 1 (-(e' / (2 * μ))) hdet₃
      set γ : K := k₁ - d' ^ 2 / 4 - e' ^ 2 / (4 * μ)
      have hf₃ : θ₃ (θ₂ (θ₁ f)) = quadForm 1 0 μ 0 0 γ := by
        rw [hf₂, bivariateAffineAut_quadForm]
        dsimp only [γ]
        congr 1 <;> field_simp <;> ring
      obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (-(4 * μ)⁻¹) zero_lt_two
      have ht0 : t ≠ 0 := fun h ↦
        neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero h4 hμ)) (by simpa [h] using ht.symm)
      have hdet₄ : IsUnit ((2 : K)⁻¹ * (-t) - (2 : K)⁻¹ * t) := by
        have hval : (2 : K)⁻¹ * (-t) - (2 : K)⁻¹ * t = -t := by field_simp; ring
        rw [hval]
        exact (neg_ne_zero.mpr ht0).isUnit
      let θ₄ := bivariateAffineAut (2 : K)⁻¹ (2 : K)⁻¹ 0 t (-t) 0 hdet₄
      refine ⟨((θ₁.trans θ₂).trans θ₃).trans θ₄,
        ((hθ₁.trans (isBivariateAffineAut_bivariateAffineAut ..)).trans
          (isBivariateAffineAut_bivariateAffineAut ..)).trans
          (isBivariateAffineAut_bivariateAffineAut ..), Or.inr (Or.inr ⟨γ, ?_⟩)⟩
      simp only [AlgEquiv.trans_apply]
      rw [hf₃, bivariateAffineAut_quadForm]
      have hμt2 : μ * t ^ 2 = -(4 : K)⁻¹ := by rw [ht]; field_simp
      refine (?_ : _ = quadForm 0 1 0 0 0 γ).trans (by simp [quadForm])
      congr 1
      · calc 1 * ((2 : K)⁻¹) ^ 2 + 0 * (2 : K)⁻¹ * t + μ * t ^ 2
            = ((2 : K)⁻¹) ^ 2 + μ * t ^ 2 := by ring
          _ = 0 := by rw [hμt2]; field_simp; norm_num
      · calc 2 * 1 * (2 : K)⁻¹ * (2 : K)⁻¹ + 0 * ((2 : K)⁻¹ * (-t) + (2 : K)⁻¹ * t) +
              2 * μ * t * (-t)
            = 2 * (2 : K)⁻¹ * (2 : K)⁻¹ - 2 * (μ * t ^ 2) := by ring
          _ = 1 := by rw [hμt2]; field_simp; norm_num
      · calc 1 * ((2 : K)⁻¹) ^ 2 + 0 * (2 : K)⁻¹ * (-t) + μ * (-t) ^ 2
            = ((2 : K)⁻¹) ^ 2 + μ * t ^ 2 := by ring
          _ = 0 := by rw [hμt2]; field_simp; norm_num
      all_goals ring

end QuadraticNormalForm

/-! ## Elementary reduction of `(x^2 + y, g)` and `(x^2 + γ, g)` -/

section QuadraticRowReduction

private lemma toMvPolynomial_one_aeval_zero_X {K : Type*} [CommSemiring K]
    {q : MvPolynomial (Fin 2) K} (hq : (0 : Fin 2) ∉ q.vars) :
    (aeval ![0, Polynomial.X] q).toMvPolynomial (1 : Fin 2) = q := by
  classical
  conv_lhs => rw [q.as_sum, map_sum, map_sum]
  conv_rhs => rw [q.as_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd0 : d 0 = 0 := mem_support_notMem_vars_zero hd hq
  have hd_eq : d = Finsupp.single 1 (d 1) := by ext i; fin_cases i <;> simp [hd0]
  rw [hd_eq]
  simp [monomial_eq, Finsupp.prod_single_index]

private lemma exists_X_zero_pow_mod_X_sq_add {K : Type*} [CommRing K]
    (r : Polynomial K) (j : ℕ) :
    ∃ (a b : Polynomial K) (h : MvPolynomial (Fin 2) K),
      (X 0 : MvPolynomial (Fin 2) K) ^ j =
        a.toMvPolynomial 1 + X 0 * b.toMvPolynomial 1 +
          h * (X 0 ^ 2 + r.toMvPolynomial 1) := by
  induction j with
  | zero => exact ⟨1, 0, 0, by simp⟩
  | succ j ih =>
    obtain ⟨a, b, h, hj⟩ := ih
    refine ⟨-(r * b), a, b.toMvPolynomial 1 + X 0 * h, ?_⟩
    rw [pow_succ', hj, map_neg, map_mul]
    ring

private lemma exists_elementaryRowEquiv_mod_X_sq_add {K : Type*} [CommRing K]
    (r : Polynomial K) (g : MvPolynomial (Fin 2) K) :
    ∃ g₀ g₁ : Polynomial K,
      ElementaryRowEquiv (MvPolynomial (Fin 2) K)
        ![X 0 ^ 2 + r.toMvPolynomial 1, g]
        ![X 0 ^ 2 + r.toMvPolynomial 1,
          g₀.toMvPolynomial 1 + X 0 * g₁.toMvPolynomial 1] := by
  obtain ⟨Q, hQ, hg_eq⟩ := exists_eq_sum_mul_X_pow g 0
  choose a b h hpow using fun j ↦ exists_X_zero_pow_mod_X_sq_add r j
  let q : ℕ → Polynomial K := fun j ↦ aeval ![0, Polynomial.X] (Q j)
  let N := g.degreeOf 0 + 1
  let g₀ := ∑ j ∈ Finset.range N, q j * a j
  let g₁ := ∑ j ∈ Finset.range N, q j * b j
  let H := ∑ j ∈ Finset.range N, (q j).toMvPolynomial 1 * h j
  have hdiv : g = g₀.toMvPolynomial 1 + X 0 * g₁.toMvPolynomial 1 +
      H * (X 0 ^ 2 + r.toMvPolynomial 1) := by
    rw [hg_eq, map_sum, map_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, map_mul, toMvPolynomial_one_aeval_zero_X (hQ j).1, hpow j]
    ring
  refine ⟨g₀, g₁, ?_⟩
  have hstep := elementaryRowEquiv_pair_add_right (X 0 ^ 2 + r.toMvPolynomial 1) g (-H)
  have hb : g + -H * (X 0 ^ 2 + r.toMvPolynomial 1) =
      g₀.toMvPolynomial 1 + X 0 * g₁.toMvPolynomial 1 := by
    linear_combination hdiv
  rwa [hb] at hstep

private lemma elementaryRowEquiv_X_sq_add_linear_right {K : Type*} [Field K]
    (f : MvPolynomial (Fin 2) K) (c₀ c₁ : K)
    (huni : Module.IsUnimodular (MvPolynomial (Fin 2) K)
      ![f, C c₀ + X 0 * C c₁]) :
    ElementaryRowEquiv (MvPolynomial (Fin 2) K)
      ![f, C c₀ + X 0 * C c₁] ![1, 0] := by
  set lin : MvPolynomial (Fin 2) K := C c₀ + X 0 * C c₁
  have hswap := elementaryRowEquiv_pair_swap_neg f lin
  have huni_swap : Module.IsUnimodular (MvPolynomial (Fin 2) K) ![-lin, f] :=
    hswap.isUnimodular_iff.mp huni
  have hdeg : (-lin).totalDegree ≤ 1 := by
    rw [totalDegree_neg]
    refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
    exact (totalDegree_mul _ _).trans (by simp [totalDegree_X])
  exact hswap.trans (elementaryRowEquiv_one_zero_of_totalDegree_le_one huni_swap hdeg)

/-- Over `K[x, y]` for any field `K`, every unimodular row `![X 0 ^ 2 + X 1, g]` is elementarily
row-equivalent to `![1, 0]`. -/
theorem elementaryRowEquiv_X_sq_add_Y {K : Type*} [Field K]
    {g : MvPolynomial (Fin 2) K}
    (huni : Module.IsUnimodular (MvPolynomial (Fin 2) K) ![X 0 ^ 2 + X 1, g]) :
    ElementaryRowEquiv (MvPolynomial (Fin 2) K) ![X 0 ^ 2 + X 1, g] ![1, 0] := by
  obtain ⟨g₀, g₁, hred⟩ := exists_elementaryRowEquiv_mod_X_sq_add Polynomial.X g
  rw [Polynomial.toMvPolynomial_X] at hred
  set f : MvPolynomial (Fin 2) K := X 0 ^ 2 + X 1
  set g' : MvPolynomial (Fin 2) K := g₀.toMvPolynomial 1 + X 0 * g₁.toMvPolynomial 1
  obtain ⟨P, Q, hPQ⟩ := isUnimodular_pair_iff.mp (hred.isUnimodular_iff.mp huni)
  let σ : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K :=
    aeval ![Polynomial.X, -Polynomial.X ^ 2]
  have hσf : σ f = 0 := by simp [σ, f]
  have hσg' : σ g' = g₀.comp (-Polynomial.X ^ 2) + Polynomial.X * g₁.comp (-Polynomial.X ^ 2) := by
    simp [σ, g', ← Polynomial.comp_eq_aeval]
  have hunit_poly :
      IsUnit (g₀.comp (-Polynomial.X ^ 2) + Polynomial.X * g₁.comp (-Polynomial.X ^ 2)) := by
    have heval := congrArg σ hPQ
    simp only [map_add, map_mul, map_one, hσf, mul_zero, zero_add, hσg'] at heval
    exact isUnit_iff_exists_inv'.mpr ⟨σ Q, heval⟩
  obtain ⟨c, hc_unit, hc_eq⟩ := Polynomial.isUnit_iff.mp hunit_poly
  have hnegX2_deg : (-Polynomial.X ^ 2 : Polynomial K).natDegree = 2 := by
    rw [Polynomial.natDegree_neg, Polynomial.natDegree_X_pow]
  have hg₁_zero : g₁ = 0 := by
    by_contra hg₁_ne
    have hcomp₁_ne : g₁.comp (-Polynomial.X ^ 2) ≠ 0 := fun h0 ↦ by
      rcases Polynomial.comp_eq_zero_iff.mp h0 with rfl | ⟨_, hdeg0⟩
      · exact hg₁_ne rfl
      · have hdeg := congrArg Polynomial.natDegree hdeg0
        rw [hnegX2_deg, Polynomial.natDegree_C] at hdeg
        omega
    have hB_deg :
        (Polynomial.X * g₁.comp (-Polynomial.X ^ 2)).natDegree = 2 * g₁.natDegree + 1 := by
      rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hcomp₁_ne, Polynomial.natDegree_X,
        Polynomial.natDegree_comp, hnegX2_deg, mul_comm, add_comm]
    have hA_deg : (g₀.comp (-Polynomial.X ^ 2)).natDegree = 2 * g₀.natDegree := by
      rw [Polynomial.natDegree_comp, hnegX2_deg, mul_comm]
    have hsum_deg_pos :
        1 ≤ (g₀.comp (-Polynomial.X ^ 2) +
          Polynomial.X * g₁.comp (-Polynomial.X ^ 2)).natDegree := by
      rcases lt_or_gt_of_ne (show 2 * g₀.natDegree ≠ 2 * g₁.natDegree + 1 by omega) with hlt | hgt
      · rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt (by omega), hB_deg]; omega
      · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), hA_deg]; omega
    rw [← hc_eq, Polynomial.natDegree_C] at hsum_deg_pos
    omega
  rw [hg₁_zero, Polynomial.zero_comp, mul_zero, add_zero] at hc_eq
  have hg₀_deg : g₀.natDegree = 0 := by
    have hdeg := congrArg Polynomial.natDegree hc_eq
    rw [Polynomial.natDegree_C, Polynomial.natDegree_comp, hnegX2_deg] at hdeg
    omega
  have hg₀_eq : g₀ = Polynomial.C c := by
    have hg₀C := Polynomial.eq_C_of_natDegree_eq_zero hg₀_deg
    rw [hg₀C] at hc_eq ⊢
    simpa using hc_eq.symm
  have hg'_eq : g' = C c := by simp [g', hg₀_eq, hg₁_zero]
  rw [hg'_eq] at hred
  exact hred.trans (elementaryRowEquiv_pair_one_zero_of_isUnit_right (hc_unit.map C))

/-- Explicit nonempty elementary-matrix list formulation of `elementaryRowEquiv_X_sq_add_Y`:
there exist elementary matrices `B₁, …, Bₖ ∈ SL(2, K[x, y])` (`k ≥ 1`) reducing
`![X 0 ^ 2 + X 1, g]` to `![1, 0]`. -/
theorem exists_list_isSl2Elementary_X_sq_add_Y {K : Type*} [Field K]
    {g : MvPolynomial (Fin 2) K}
    (huni : Module.IsUnimodular (MvPolynomial (Fin 2) K) ![X 0 ^ 2 + X 1, g]) :
    ∃ Bs : List (SpecialLinearGroup (Fin 2) (MvPolynomial (Fin 2) K)),
      Bs ≠ [] ∧ (∀ B ∈ Bs, IsSl2Elementary B) ∧
        (![X 0 ^ 2 + X 1, g] : Fin 2 → MvPolynomial (Fin 2) K) ᵥ*
          ((Bs.prod : SpecialLinearGroup (Fin 2) (MvPolynomial (Fin 2) K)) :
            Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K)) = ![1, 0] :=
  elementaryRowEquiv_fin_two_iff_exists_list.mp (elementaryRowEquiv_X_sq_add_Y huni)

/-- Over `K[x, y]` for an algebraically closed field `K` of characteristic zero, every unimodular
row `![X 0 ^ 2 + C γ, g]` is elementarily row-equivalent either to `![1, 0]` or, when `γ = 0`, to
`![X 0 ^ 2 + C γ, X 0 * ψ.toMvPolynomial 1 + C δ]` for some `δ ≠ 0` in `K` and `ψ : Polynomial K`
with `1 ≤ ψ.natDegree`. -/
theorem elementaryRowEquiv_X_sq_add_C {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {γ : K} {g : MvPolynomial (Fin 2) K}
    (huni : Module.IsUnimodular (MvPolynomial (Fin 2) K) ![X 0 ^ 2 + C γ, g]) :
    ElementaryRowEquiv (MvPolynomial (Fin 2) K) ![X 0 ^ 2 + C γ, g] ![1, 0] ∨
      ∃ (δ : K) (ψ : Polynomial K),
        γ = 0 ∧ δ ≠ 0 ∧ 1 ≤ ψ.natDegree ∧
          ElementaryRowEquiv (MvPolynomial (Fin 2) K)
            ![X 0 ^ 2 + C γ, g]
            ![X 0 ^ 2 + C γ, X 0 * ψ.toMvPolynomial 1 + C δ] := by
  obtain ⟨g₀, g₁, hred⟩ := exists_elementaryRowEquiv_mod_X_sq_add (Polynomial.C γ) g
  rw [Polynomial.toMvPolynomial_C] at hred
  set f : MvPolynomial (Fin 2) K := X 0 ^ 2 + C γ
  set g' : MvPolynomial (Fin 2) K := g₀.toMvPolynomial 1 + X 0 * g₁.toMvPolynomial 1
  have huni' : Module.IsUnimodular (MvPolynomial (Fin 2) K) ![f, g'] :=
    hred.isUnimodular_iff.mp huni
  obtain ⟨P, Q, hPQ⟩ := isUnimodular_pair_iff.mp huni'
  by_cases hγ : γ = 0
  · let τ₀ : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K := aeval ![0, Polynomial.X]
    have hτ₀f : τ₀ f = 0 := by simp [τ₀, f, hγ]
    have hτ₀g' : τ₀ g' = g₀ := by simp [τ₀, g']
    have hg₀_unit : IsUnit g₀ := by
      have heval := congrArg τ₀ hPQ
      simp only [map_add, map_mul, map_one, hτ₀f, mul_zero, zero_add, hτ₀g'] at heval
      exact isUnit_iff_exists_inv'.mpr ⟨τ₀ Q, heval⟩
    obtain ⟨δ, hδu, hδ_eq⟩ := Polynomial.isUnit_iff.mp hg₀_unit
    by_cases hdeg : 1 ≤ g₁.natDegree
    · refine Or.inr ⟨δ, g₁, hγ, hδu.ne_zero, hdeg, ?_⟩
      have hg'_form : g' = X 0 * g₁.toMvPolynomial 1 + C δ := by
        simp [g', ← hδ_eq, add_comm]
      rwa [hg'_form] at hred
    · push Not at hdeg
      set c₁ := g₁.coeff 0
      have hg₁_C : g₁ = Polynomial.C c₁ :=
        Polynomial.eq_C_of_natDegree_eq_zero (Nat.lt_one_iff.mp hdeg)
      have hg'_lin : g' = C δ + X 0 * C c₁ := by
        simp [g', ← hδ_eq, hg₁_C]
      rw [hg'_lin] at hred huni'
      exact Or.inl (hred.trans (elementaryRowEquiv_X_sq_add_linear_right f δ c₁ huni'))
  · obtain ⟨ω, hω⟩ := IsAlgClosed.exists_pow_nat_eq (-γ) zero_lt_two
    have hω0 : ω ≠ 0 := fun h ↦ hγ (neg_eq_zero.mp (by simpa [h] using hω.symm))
    have h2 : (2 : K) ≠ 0 := two_ne_zero
    let τ : K → MvPolynomial (Fin 2) K →ₐ[K] Polynomial K :=
      fun a ↦ aeval ![Polynomial.C a, Polynomial.X]
    have hτf : ∀ a : K, a ^ 2 = -γ → τ a f = 0 := fun a ha ↦ by
      have hsum : a ^ 2 + γ = 0 := by rw [ha]; ring
      simp only [τ, f, map_add, map_pow, aeval_X, aeval_C,
        Polynomial.algebraMap_eq, Matrix.cons_val_zero]
      rw [← Polynomial.C_pow, ← Polynomial.C_add, hsum, map_zero]
    have hu_pos : IsUnit (g₀ + Polynomial.C ω * g₁) := by
      have heval := congrArg (τ ω) hPQ
      have hτg' : τ ω g' = g₀ + Polynomial.C ω * g₁ := by simp [τ, g']
      simp only [map_add, map_mul, map_one, hτf ω hω, mul_zero, zero_add, hτg'] at heval
      exact isUnit_iff_exists_inv'.mpr ⟨τ ω Q, heval⟩
    have hu_neg : IsUnit (g₀ + Polynomial.C (-ω) * g₁) := by
      have heval := congrArg (τ (-ω)) hPQ
      have hτg' : τ (-ω) g' = g₀ + Polynomial.C (-ω) * g₁ := by simp [τ, g']
      have hω_neg : (-ω) ^ 2 = -γ := by rw [even_two.neg_pow, hω]
      simp only [map_add, map_mul, map_one, hτf (-ω) hω_neg, mul_zero, zero_add, hτg'] at heval
      exact isUnit_iff_exists_inv'.mpr ⟨τ (-ω) Q, heval⟩
    obtain ⟨c₁, -, hc₁⟩ := Polynomial.isUnit_iff.mp hu_pos
    obtain ⟨c₂, -, hc₂⟩ := Polynomial.isUnit_iff.mp hu_neg
    have hg₀_C : g₀ = Polynomial.C ((c₁ + c₂) * (2 : K)⁻¹) := by
      have h2C : (2 : Polynomial K) * Polynomial.C (2 : K)⁻¹ = 1 := by
        rw [← map_ofNat Polynomial.C 2, ← Polynomial.C_mul, mul_inv_cancel₀ h2, map_one]
      have hsum : (2 : Polynomial K) * g₀ = Polynomial.C c₁ + Polynomial.C c₂ := by
        simp only [Polynomial.C_neg] at hc₂
        linear_combination hc₁.symm + hc₂.symm
      rw [Polynomial.C_mul, Polynomial.C_add]
      linear_combination g₀ * h2C.symm + Polynomial.C (2 : K)⁻¹ * hsum
    have hg₁_C : g₁ = Polynomial.C ((c₁ - c₂) * (2 * ω)⁻¹) := by
      have h2ω : (2 * ω : K) ≠ 0 := mul_ne_zero h2 hω0
      have h2ωC : Polynomial.C (2 * ω) * Polynomial.C (2 * ω)⁻¹ = (1 : Polynomial K) := by
        rw [← Polynomial.C_mul, mul_inv_cancel₀ h2ω, map_one]
      have hdiff : Polynomial.C (2 * ω) * g₁ = Polynomial.C c₁ - Polynomial.C c₂ := by
        simp only [Polynomial.C_neg] at hc₂
        rw [Polynomial.C_mul, map_ofNat Polynomial.C 2]
        linear_combination hc₁.symm - hc₂.symm
      rw [Polynomial.C_mul, Polynomial.C_sub]
      linear_combination g₁ * h2ωC.symm + Polynomial.C (2 * ω)⁻¹ * hdiff
    set a₀ : K := (c₁ + c₂) * (2 : K)⁻¹
    set a₁ : K := (c₁ - c₂) * (2 * ω)⁻¹
    have hg'_lin : g' = C a₀ + X 0 * C a₁ := by
      simp [g', hg₀_C, hg₁_C, a₀, a₁]
    rw [hg'_lin] at hred huni'
    exact Or.inl (hred.trans (elementaryRowEquiv_X_sq_add_linear_right f a₀ a₁ huni'))

end QuadraticRowReduction

end Papers.arxiv_2412_03688
