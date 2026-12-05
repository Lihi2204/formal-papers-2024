module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toghrul Karimov, "Verification of Linear
   Dynamical Systems via O-Minimality of the Real Numbers", arXiv:2410.13053,
   https://arxiv.org/abs/2410.13053. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_13053.EffectiveQE

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Algebra.Polynomial.RealClosed.Sign

/-!
# Annihilating Polynomials and Rational Approximation of Real Algebraic Numbers

Given a parameter-free `langOR`-representation `RepresentsRealAlg φ a`, this module computably
extracts a nonzero integer polynomial `annihilatingPoly φ` vanishing at `a` (proving
`IsAlgebraic ℚ a`), computes a Cauchy magnitude bound `cauchyBound`, and computes an
arbitrary-precision rational approximation `approxRealAlg φ η` via bisection with `decideThR0`.

## Main definitions

* `Papers.arxiv_2410_13053.ip1ToIntPoly`: converts `IPoly 1` to `ℤ[X]`.
* `Papers.arxiv_2410_13053.annihilatingPoly`: computable nonzero annihilating integer
  polynomial for a represented real algebraic number.
* `Papers.arxiv_2410_13053.cauchyBound`: computable Cauchy bound on root magnitudes.
* `Papers.arxiv_2410_13053.approxRealAlg`: computable rational approximation to precision
  `η > 0`.

## Main results

* `Papers.arxiv_2410_13053.annihilatingPoly_ne_zero` and `annihilatingPoly_eval_eq_zero`.
* `Papers.arxiv_2410_13053.isAlgebraic_of_representsRealAlg`: every representable real number
  is algebraic over `ℚ`.
* `Papers.arxiv_2410_13053.abs_sub_approxRealAlg_lt`: `|a - approxRealAlg φ η| < η`.
-/

namespace Papers.arxiv_2410_13053

open FirstOrder FirstOrder.Language Polynomial

public section

/-- Computable test whether `p : IPoly 1` has all zero coefficients. -/
def ip1IsZero (p : IPoly 1) : Bool :=
  p.coeffs.all fun c ↦ decide (c.valZero = 0)

/-- Convert `p : IPoly 1` to a univariate integer polynomial `ℤ[X]`. -/
noncomputable def ip1ToIntPoly (p : IPoly 1) : Polynomial ℤ :=
  (upToPoly p).map (MvPolynomial.isEmptyRingEquiv ℤ (Fin 0)).toRingHom

/-- Coefficients of `ip1ToIntPoly p` match `(upCoeff p k).valZero`. -/
theorem coeff_ip1ToIntPoly (p : IPoly 1) (k : ℕ) :
    (ip1ToIntPoly p).coeff k = (upCoeff p k).valZero := by
  rw [ip1ToIntPoly, Polynomial.coeff_map, coeff_upToPoly, ipToMvPoly_zero_dim]
  simp

/-- Real evaluation of `ip1ToIntPoly p` matches `ipEvalR p`. -/
theorem eval_ip1ToIntPoly (p : IPoly 1) (a : ℝ) :
    Polynomial.aeval a (ip1ToIntPoly p) = ipEvalR p ![a] := by
  have h1 := eval_map_upToPoly p a Fin.elim0
  have hcons : Fin.cons a (Fin.elim0 : Fin 0 → ℝ) = ![a] := by
    ext i
    fin_cases i
    rfl
  rw [hcons] at h1
  rw [← h1, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, ip1ToIntPoly, Polynomial.map_map]
  congr 1
  congr 1
  ext x
  · simp
  · exact Fin.elim0 x

private theorem ip1IsZero_eq_true_iff (p : IPoly 1) :
    ip1IsZero p = true ↔ ip1ToIntPoly p = 0 := by
  simp only [ip1IsZero, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
    change (ip1ToIntPoly p).coeff k = 0
    rw [coeff_ip1ToIntPoly]
    by_cases hk : k < p.coeffs.length
    · rw [upCoeff_of_lt p hk]
      exact h _ (List.getElem_mem _)
    · rw [upCoeff_eq_zero_of_ge p (by rw [upLen_eq_length_coeffs]; omega)]
      have h0 : ipToMvPoly (ipZero 0) = MvPolynomial.C (ipZero 0).valZero :=
        ipToMvPoly_zero_dim (ipZero 0)
      rw [ipToMvPoly_zero] at h0
      exact MvPolynomial.C_injective (Fin 0) ℤ (by simpa using h0.symm)
  · intro h0 c hc
    obtain ⟨k, hkl, rfl⟩ := List.getElem_of_mem hc
    have hk : (ip1ToIntPoly p).coeff k = 0 := by simp [h0]
    rw [coeff_ip1ToIntPoly, upCoeff_of_lt p hkl] at hk
    exact hk

private theorem ip1ToIntPoly_mul (p q : IPoly 1) :
    ip1ToIntPoly (ipMul p q) = ip1ToIntPoly p * ip1ToIntPoly q := by
  rw [ip1ToIntPoly, upToPoly_mul, Polynomial.map_mul, ip1ToIntPoly, ip1ToIntPoly]

private theorem ip1ToIntPoly_one : ip1ToIntPoly (ipOne 1) = 1 := by
  rw [ip1ToIntPoly, upToPoly_one, Polynomial.map_one]

/-- Computable nonzero annihilating integer polynomial for a represented real algebraic number. -/
def annihilatingPoly (φ : langOR.Formula (Fin 1)) : IPoly 1 :=
  let ψ := elimQuantifiers φ
  let nonzeroPs := (collectPolysQF ψ).filter fun p ↦ !ip1IsZero p
  nonzeroPs.foldl ipMul (ipOne 1)

/-- `annihilatingPoly φ` is always a nonzero integer polynomial. -/
theorem annihilatingPoly_ne_zero (φ : langOR.Formula (Fin 1)) :
    ip1ToIntPoly (annihilatingPoly φ) ≠ 0 := by
  unfold annihilatingPoly
  have hfold : ∀ (l : List (IPoly 1)) (init : IPoly 1),
      ip1ToIntPoly init ≠ 0 →
      (∀ p ∈ l, ip1ToIntPoly p ≠ 0) →
      ip1ToIntPoly (l.foldl ipMul init) ≠ 0 := by
    intro l
    induction l with
    | nil => intro init h _; exact h
    | cons p ps ih =>
      intro init hinit hps
      simp only [List.foldl_cons]
      refine ih (ipMul init p) ?_ (fun q hq ↦ hps q (by simp [hq]))
      rw [ip1ToIntPoly_mul]
      exact mul_ne_zero hinit (hps p (by simp))
  refine hfold _ _ (by rw [ip1ToIntPoly_one]; exact one_ne_zero) ?_
  intro p hp
  simp only [List.mem_filter, Bool.not_eq_true'] at hp
  intro h0
  have ht := (ip1IsZero_eq_true_iff p).mpr h0
  rw [hp.2] at ht
  exact Bool.false_ne_true ht

/-- If `RepresentsRealAlg φ a`, then `a` is a root of `annihilatingPoly φ`. -/
theorem annihilatingPoly_eval_eq_zero {φ : langOR.Formula (Fin 1)} {a : ℝ}
    (hφ : RepresentsRealAlg φ a) :
    Polynomial.aeval a (ip1ToIntPoly (annihilatingPoly φ)) = 0 := by
  set ψ := elimQuantifiers φ
  have hψ_qf : ψ.IsQF := isQF_elimQuantifiers φ
  have hψ_rep : ∀ x : ℝ, RealizeOR ψ ![x] ↔ x = a := fun x ↦ by
    rw [realizeOR_elimQuantifiers, hφ ![x] ]
    rfl
  have hfactor : ∃ p ∈ (collectPolysQF ψ).filter (fun p ↦ !ip1IsZero p),
      ipEvalR p ![a] = 0 := by
    by_contra hnone
    push Not at hnone
    have hcont : ∀ p ∈ collectPolysQF ψ,
        ∃ δ > 0, ∀ x, |x - a| < δ →
          SignType.sign (ipEvalR p ![x]) = SignType.sign (ipEvalR p ![a]) := by
      intro p hp
      by_cases hz : ip1IsZero p = true
      · refine ⟨1, zero_lt_one, fun x _ ↦ ?_⟩
        have hp0 := (ip1IsZero_eq_true_iff p).mp hz
        simp [← eval_ip1ToIntPoly, hp0]
      · have hne : ipEvalR p ![a] ≠ 0 :=
          hnone p (List.mem_filter.mpr ⟨hp, by simp [Bool.eq_false_iff.mpr hz]⟩)
        have hpc : Continuous (fun x : ℝ ↦ ipEvalR p ![x]) := by
          have heq : (fun x : ℝ ↦ ipEvalR p ![x]) = fun x ↦
              ((ip1ToIntPoly p).map (Int.castRingHom ℝ)).eval x := by
            ext x
            rw [← eval_ip1ToIntPoly, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
            rfl
          rw [heq]
          exact Polynomial.continuous _
        have hopen : IsOpen {x : ℝ | ipEvalR p ![x] ≠ 0} :=
          isOpen_ne.preimage hpc
        obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hopen a hne
        refine ⟨δ, hδpos, fun x hx ↦ ?_⟩
        have hnz_seg : ∀ z ∈ Set.uIcc a x, ipEvalR p ![z] ≠ 0 := by
          intro z hz
          have hdist : dist z a < δ := by
            rw [Real.dist_eq]
            rcases le_total a x with hax | hxa
            · rw [Set.uIcc_of_le hax] at hz
              rw [abs_of_nonneg (sub_nonneg.mpr hz.1)]
              have : x - a < δ := lt_of_le_of_lt (le_abs_self _) hx
              linarith [hz.2]
            · rw [Set.uIcc_of_ge hxa] at hz
              rw [abs_of_nonpos (sub_nonpos.mpr hz.2)]
              have : a - x < δ :=
                lt_of_le_of_lt (le_abs_self (a - x)) (by simpa [abs_sub_comm] using hx)
              linarith [hz.1]
          exact hball hdist
        have heq_p : ∀ z, ipEvalR p ![z] = ((ip1ToIntPoly p).map (Int.castRingHom ℝ)).eval z := by
          intro z
          rw [← eval_ip1ToIntPoly, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
          rfl
        rw [heq_p x, heq_p a]
        rcases le_total a x with hax | hxa
        · rw [Set.uIcc_of_le hax] at hnz_seg
          exact (Polynomial.sign_eval_const _ hax fun z hz ↦ by
            rw [← heq_p z]; exact hnz_seg z hz).symm
        · rw [Set.uIcc_of_ge hxa] at hnz_seg
          exact Polynomial.sign_eval_const _ hxa fun z hz ↦ by
            rw [← heq_p z]; exact hnz_seg z hz
    have hdelta_gen : ∀ l : List (IPoly 1),
        (∀ p ∈ l, ∃ δ > 0, ∀ x, |x - a| < δ →
          SignType.sign (ipEvalR p ![x]) = SignType.sign (ipEvalR p ![a])) →
        ∃ δ > 0, ∀ p ∈ l, ∀ x, |x - a| < δ →
          SignType.sign (ipEvalR p ![x]) = SignType.sign (ipEvalR p ![a]) := by
      intro l
      induction l with
      | nil => intro _; exact ⟨1, zero_lt_one, by simp⟩
      | cons p ps ih =>
        intro hl
        obtain ⟨δ₁, hδ₁, hp₁⟩ := hl p (by simp)
        obtain ⟨δ₂, hδ₂, hps⟩ := ih fun q hq ↦ hl q (by simp [hq])
        refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun q hq x hx ↦ ?_⟩
        rcases List.mem_cons.mp hq with rfl | hqs
        · exact hp₁ x (lt_of_lt_of_le hx (min_le_left _ _))
        · exact hps q hqs x (lt_of_lt_of_le hx (min_le_right _ _))
    obtain ⟨δ, hδpos, hsame⟩ := hdelta_gen (collectPolysQF ψ) hcont
    set b := a + δ / 2
    have hba : |b - a| < δ := by
      have : b - a = δ / 2 := by ring
      rw [this, abs_of_pos (half_pos hδpos)]
      linarith
    have htrue_a : RealizeOR ψ ![a] := (hψ_rep a).mpr rfl
    have hev := evalQFOnSignMap_eq_true_iff hψ_qf (fun p ↦ SignType.sign (ipEvalR p ![a])) ![a]
      (fun _ _ ↦ rfl)
    have htrue_b : RealizeOR ψ ![b] :=
      (evalQFOnSignMap_eq_true_iff hψ_qf (fun p ↦ SignType.sign (ipEvalR p ![a])) ![b]
        (fun p hp ↦ (hsame p hp b hba).symm)).mp (hev.mpr htrue_a)
    have hba_eq : a + δ / 2 = a := (hψ_rep b).mp htrue_b
    linarith
  obtain ⟨p, hp_mem, hp_root⟩ := hfactor
  have hprod : ∀ (l : List (IPoly 1)) (init : IPoly 1),
      (Polynomial.aeval a (ip1ToIntPoly init) = 0 ∨
        ∃ q ∈ l, Polynomial.aeval a (ip1ToIntPoly q) = 0) →
      Polynomial.aeval a (ip1ToIntPoly (l.foldl ipMul init)) = 0 := by
    intro l
    induction l with
    | nil =>
      rintro init (h | ⟨_, h, _⟩)
      · exact h
      · simp at h
    | cons q qs ih =>
      intro init h
      simp only [List.foldl_cons]
      refine ih (ipMul init q) ?_
      rcases h with hinit | ⟨r, hr, hroot⟩
      · left; rw [ip1ToIntPoly_mul, map_mul, hinit, zero_mul]
      · rcases List.mem_cons.mp hr with rfl | hrs
        · left; rw [ip1ToIntPoly_mul, map_mul, hroot, mul_zero]
        · right; exact ⟨r, hrs, hroot⟩
  refine hprod _ (ipOne 1) (Or.inr ⟨p, hp_mem, ?_⟩)
  rw [eval_ip1ToIntPoly, hp_root]

/-- Every real number representable in `langOR` is algebraic over `ℚ`. -/
theorem isAlgebraic_of_representsRealAlg {φ : langOR.Formula (Fin 1)} {a : ℝ}
    (hφ : RepresentsRealAlg φ a) : IsAlgebraic ℚ a := by
  refine ⟨(ip1ToIntPoly (annihilatingPoly φ)).map (Int.castRingHom ℚ), ?_, ?_⟩
  · intro h0
    apply annihilatingPoly_ne_zero φ
    exact Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa using h0)
  · have h := annihilatingPoly_eval_eq_zero hφ
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hhom : (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ :=
      RingHom.ext_int _ _
    rw [hhom]
    simpa [Polynomial.aeval_def] using h

/-- Computable Cauchy bound `1 + ∑ |c_k|` on the magnitude of every real root of `p : IPoly 1`. -/
def cauchyBound (p : IPoly 1) : ℕ :=
  1 + p.coeffs.foldl (fun acc c ↦ acc + c.valZero.natAbs) 0

/-- Every real root of a nonzero `p : IPoly 1` has `|a| ≤ cauchyBound p`. -/
theorem abs_le_cauchyBound {p : IPoly 1} (hp : ip1ToIntPoly p ≠ 0) {a : ℝ}
    (hroot : Polynomial.aeval a (ip1ToIntPoly p) = 0) :
    |a| ≤ (cauchyBound p : ℝ) := by
  have hsum_eq : ∀ (l : List (IPoly 0)) (init : ℕ),
      l.foldl (fun acc c ↦ acc + c.valZero.natAbs) init =
        init + (l.map fun c ↦ c.valZero.natAbs).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons c cs ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      omega
  set q := ip1ToIntPoly p
  set d := q.natDegree
  have hlc_ne : q.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hlc_ge1 : (1 : ℝ) ≤ |(q.coeff d : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |q.coeff d| := Int.one_le_abs hlc_ne
    exact_mod_cast h1
  by_cases ha1 : |a| ≤ 1
  · have : (1 : ℝ) ≤ (cauchyBound p : ℝ) := by
      unfold cauchyBound
      push_cast
      linarith
    exact ha1.trans this
  · push Not at ha1
    have hd_pos : 1 ≤ d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
      rw [hqC, Polynomial.aeval_C] at hroot
      have : q.coeff 0 = 0 := Int.cast_eq_zero.mp hroot
      exact hlc_ne (by simpa [hd0] using this)
    have hsum_zero : (q.coeff d : ℝ) * a ^ d +
        ∑ k ∈ Finset.range d, (q.coeff k : ℝ) * a ^ k = 0 := by
      have hev := Polynomial.eval_eq_sum_range (p := q.map (Int.castRingHom ℝ)) (x := a)
      have hdeg_map : (q.map (Int.castRingHom ℝ)).natDegree = d := by
        rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
      rw [hdeg_map, Finset.sum_range_succ] at hev
      have hroot' : (q.map (Int.castRingHom ℝ)).eval a = 0 := by
        simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hroot
      rw [hroot'] at hev
      have hcongr : ∑ k ∈ Finset.range d, (q.map (Int.castRingHom ℝ)).coeff k * a ^ k =
          ∑ k ∈ Finset.range d, (q.coeff k : ℝ) * a ^ k := by
        refine Finset.sum_congr rfl fun k _ ↦ by simp
      rw [hcongr, Polynomial.coeff_map, eq_intCast] at hev
      linarith
    have hbound1 : |(q.coeff d : ℝ)| * |a| ^ d ≤
        (∑ k ∈ Finset.range d, |(q.coeff k : ℝ)|) * |a| ^ (d - 1) := by
      have heq : |(q.coeff d : ℝ)| * |a| ^ d =
          |∑ k ∈ Finset.range d, (q.coeff k : ℝ) * a ^ k| := by
        rw [← abs_pow, ← abs_mul, ← abs_neg]
        congr 1
        linarith
      rw [heq, Finset.sum_mul]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k hk ↦ ?_)
      rw [abs_mul, abs_pow]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hkd : k ≤ d - 1 := by
        have := Finset.mem_range.mp hk
        omega
      exact pow_le_pow_right₀ ha1.le hkd
    have hpow_pos : (0 : ℝ) < |a| ^ (d - 1) := pow_pos (by linarith) _
    have hpow_split : |a| ^ d = |a| * |a| ^ (d - 1) := by
      have hd1 : d = (d - 1) + 1 := by omega
      conv_lhs => rw [hd1, pow_succ']
    have ha_le_sum : |a| ≤ ∑ k ∈ Finset.range d, |(q.coeff k : ℝ)| := by
      have h2 : |a| * |a| ^ (d - 1) ≤ (∑ k ∈ Finset.range d, |(q.coeff k : ℝ)|) * |a| ^ (d - 1) :=
        calc |a| * |a| ^ (d - 1)
            = 1 * |a| ^ d := by rw [one_mul, hpow_split]
          _ ≤ |(q.coeff d : ℝ)| * |a| ^ d :=
            mul_le_mul_of_nonneg_right hlc_ge1 (pow_nonneg (abs_nonneg a) d)
          _ ≤ (∑ k ∈ Finset.range d, |(q.coeff k : ℝ)|) * |a| ^ (d - 1) := hbound1
      exact le_of_mul_le_mul_right h2 hpow_pos
    have hsum_le : ∑ k ∈ Finset.range d, |(q.coeff k : ℝ)| ≤ (cauchyBound p : ℝ) := by
      have hlen_le : d ≤ p.coeffs.length := by
        have h1 := natDegree_upToPoly_le p
        have h2 : q.natDegree ≤ (upToPoly p).natDegree := Polynomial.natDegree_map_le
        exact h2.trans (by simpa [upLen_eq_length_coeffs] using h1)
      have hsub : ∑ k ∈ Finset.range d, (q.coeff k).natAbs ≤
          (p.coeffs.map fun c ↦ c.valZero.natAbs).sum := by
        have hlist_sum : (p.coeffs.map fun c ↦ c.valZero.natAbs).sum =
            ∑ k ∈ Finset.range p.coeffs.length, (upCoeff p k).valZero.natAbs := by
          have haux : ∀ (l : List (IPoly 0)),
              (l.map fun c ↦ c.valZero.natAbs).sum =
                ∑ k ∈ Finset.range l.length, (l.getD k (ipZero 0)).valZero.natAbs := by
            intro l
            induction l with
            | nil => simp
            | cons c cs ih =>
              rw [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ', ih,
                add_comm]
              simp
          rw [haux p.coeffs]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkl : k < p.coeffs.length := Finset.mem_range.mp hk
          rw [upCoeff_of_lt p hkl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl,
            Option.getD_some]
        rw [hlist_sum]
        refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.range_mono hlen_le))
        refine le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
        rw [coeff_ip1ToIntPoly]
      have hcast : ∑ k ∈ Finset.range d, |(q.coeff k : ℝ)| =
          ((∑ k ∈ Finset.range d, (q.coeff k).natAbs : ℕ) : ℝ) := by
        push_cast
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Int.cast_abs, Int.abs_eq_natAbs]
        simp
      rw [hcast, cauchyBound, hsum_eq, zero_add]
      have hnat : ∑ k ∈ Finset.range d, (q.coeff k).natAbs ≤
          1 + (p.coeffs.map fun c ↦ c.valZero.natAbs).sum :=
        le_trans hsub (Nat.le_add_left _ _)
      exact_mod_cast hnat
    exact ha_le_sum.trans hsum_le

/-- Computable bisection step on `[lo, hi]` using `decideThR0`. -/
def bisectRealAlgAux (φ : langOR.Formula (Fin 1)) : ℕ → ℚ → ℚ → ℚ
  | 0, lo, hi => (lo + hi) / 2
  | steps + 1, lo, hi =>
    let mid := (lo + hi) / 2
    let test := formula0ToSentence (orExists0 (orAnd φ (orLeRat (Term.var (Sum.inl 0)) mid)))
    if decideThR0 test then
      bisectRealAlgAux φ steps lo mid
    else
      bisectRealAlgAux φ steps mid hi

/-- Number of bisection steps sufficient so `(2 * M) / 2 ^ steps < η`. -/
def bisectSteps (M : ℕ) (η : ℚ) : ℕ :=
  if η ≤ 0 then 0 else (2 * M * η.den) / η.num.toNat + 2

/-- Computable rational approximation of a represented real algebraic number to accuracy `η > 0`.
-/
def approxRealAlg (φ : langOR.Formula (Fin 1)) (η : ℚ) : ℚ :=
  let M := cauchyBound (annihilatingPoly φ)
  bisectRealAlgAux φ (bisectSteps M η) (-(M : ℚ)) (M : ℚ)

private theorem bisectRealAlgAux_spec {φ : langOR.Formula (Fin 1)} {a : ℝ}
    (hφ : RepresentsRealAlg φ a) :
    ∀ (steps : ℕ) (lo hi : ℚ), (lo : ℝ) ≤ a → a ≤ (hi : ℝ) →
      |a - (bisectRealAlgAux φ steps lo hi : ℝ)| ≤ ((hi - lo : ℚ) : ℝ) / 2 ^ (steps + 1)
  | 0, lo, hi, hlo, hhi => by
    simp only [bisectRealAlgAux, zero_add, pow_one, Rat.cast_div, Rat.cast_add, Rat.cast_ofNat,
      Rat.cast_sub]
    rw [abs_le]
    constructor <;> linarith
  | steps + 1, lo, hi, hlo, hhi => by
    simp only [bisectRealAlgAux]
    set mid : ℚ := (lo + hi) / 2
    set test := formula0ToSentence (orExists0 (orAnd φ (orLeRat (Term.var (Sum.inl 0)) mid)))
    have htest : decideThR0 test = true ↔ a ≤ (mid : ℝ) := by
      rw [decideThR0_eq_true_iff, realizeORSentence_formula0ToSentence, realizeOR_orExists0]
      constructor
      · rintro ⟨x, hx⟩
        simp only [realizeOR_orAnd, realizeOR_orLeRat, realizeTermOR_var, Sum.elim_inl,
          Fin.cons_zero] at hx
        have hcons : Fin.cons x (Fin.elim0 : Fin 0 → ℝ) = ![x] := by
          ext i; fin_cases i; rfl
        rw [hcons, hφ ![x] ] at hx
        have hxa : x = a := hx.1
        rw [← hxa]
        exact hx.2
      · intro hle
        refine ⟨a, ?_⟩
        have hcons : Fin.cons a (Fin.elim0 : Fin 0 → ℝ) = ![a] := by
          ext i; fin_cases i; rfl
        have h1 : RealizeOR φ (Fin.cons a Fin.elim0) := by
          rw [hcons, hφ ![a] ]
          rfl
        simp only [realizeOR_orAnd, realizeOR_orLeRat, realizeTermOR_var, Sum.elim_inl,
          Fin.cons_zero]
        exact ⟨h1, hle⟩
    split_ifs with hdec
    · have hle : a ≤ (mid : ℝ) := htest.mp hdec
      have ih := bisectRealAlgAux_spec hφ steps lo mid hlo hle
      have hlen : ((mid - lo : ℚ) : ℝ) / 2 ^ (steps + 1) =
          ((hi - lo : ℚ) : ℝ) / 2 ^ (steps + 2) := by
        simp only [mid, Rat.cast_sub, Rat.cast_div, Rat.cast_add, Rat.cast_ofNat, pow_succ]
        ring
      rwa [hlen] at ih
    · have hgt : (mid : ℝ) < a := not_le.mp (fun h ↦ hdec (htest.mpr h))
      have ih := bisectRealAlgAux_spec hφ steps mid hi hgt.le hhi
      have hlen : ((hi - mid : ℚ) : ℝ) / 2 ^ (steps + 1) =
          ((hi - lo : ℚ) : ℝ) / 2 ^ (steps + 2) := by
        simp only [mid, Rat.cast_sub, Rat.cast_div, Rat.cast_add, Rat.cast_ofNat, pow_succ]
        ring
      rwa [hlen] at ih

/-- Accuracy guarantee for `approxRealAlg`: if `RepresentsRealAlg φ a` and `0 < η`, then
`|a - approxRealAlg φ η| < η`. -/
theorem abs_sub_approxRealAlg_lt {φ : langOR.Formula (Fin 1)} {a : ℝ}
    (hφ : RepresentsRealAlg φ a) {η : ℚ} (hη : 0 < η) :
    |a - (approxRealAlg φ η : ℝ)| < (η : ℝ) := by
  set M := cauchyBound (annihilatingPoly φ)
  have habs : |a| ≤ (M : ℝ) :=
    abs_le_cauchyBound (annihilatingPoly_ne_zero φ) (annihilatingPoly_eval_eq_zero hφ)
  have hlo : ((-(M : ℚ) : ℚ) : ℝ) ≤ a := by
    simpa using (abs_le.mp habs).1
  have hhi : a ≤ ((M : ℚ) : ℝ) := by
    simpa using (abs_le.mp habs).2
  have hbis := bisectRealAlgAux_spec hφ (bisectSteps M η) (-(M : ℚ)) (M : ℚ) hlo hhi
  refine lt_of_le_of_lt hbis ?_
  have hnotle : ¬ (η ≤ 0) := not_le.mpr hη
  set s := bisectSteps M η
  have hnum_pos : (0 : ℤ) < η.num := Rat.num_pos.mpr hη
  have hnum_nat_pos : 0 < η.num.toNat := by omega
  have hsteps_ge : 2 * M * η.den < s * η.num.toNat := by
    have hs : s = (2 * M * η.den) / η.num.toNat + 2 := by simp [s, bisectSteps, hnotle]
    rw [hs]
    have hdm := Nat.div_add_mod (2 * M * η.den) η.num.toNat
    have hmod_lt := Nat.mod_lt (2 * M * η.den) hnum_nat_pos
    nlinarith
  have hpow_gt : (s : ℝ) < (2 : ℝ) ^ (s + 1) := by
    have hnat : s < 2 ^ (s + 1) := lt_trans (Nat.lt_succ_self s) (Nat.lt_two_pow_self)
    exact_mod_cast hnat
  have hpos_pow : (0 : ℝ) < (2 : ℝ) ^ (s + 1) := by positivity
  rw [div_lt_iff₀ hpos_pow]
  have hwidth : (((M : ℚ) - -(M : ℚ) : ℚ) : ℝ) = (2 * M : ℕ) := by
    push_cast
    ring
  rw [hwidth, Rat.cast_def]
  have hden_pos : (0 : ℝ) < (η.den : ℝ) := Nat.cast_pos.mpr η.pos
  have hnum_eq : (η.num : ℝ) = (η.num.toNat : ℝ) := by
    have : (η.num.toNat : ℤ) = η.num := Int.toNat_of_nonneg hnum_pos.le
    exact_mod_cast this.symm
  rw [hnum_eq, div_mul_eq_mul_div, lt_div_iff₀ hden_pos]
  have hsteps_real : ((2 * M : ℕ) : ℝ) * (η.den : ℝ) < (s : ℝ) * (η.num.toNat : ℝ) := by
    exact_mod_cast hsteps_ge
  have hnum_real_pos : (0 : ℝ) < (η.num.toNat : ℝ) := Nat.cast_pos.mpr hnum_nat_pos
  have hmul : (s : ℝ) * (η.num.toNat : ℝ) < (2 : ℝ) ^ (s + 1) * (η.num.toNat : ℝ) :=
    mul_lt_mul_of_pos_right hpow_gt hnum_real_pos
  linarith

end

end Papers.arxiv_2410_13053
