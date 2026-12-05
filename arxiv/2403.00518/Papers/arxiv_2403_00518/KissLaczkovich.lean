module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eszter Gselmann, Mehak Iqbal, "Quadratic
   functions as solutions of polynomial equations", arXiv:2403.00518 (v1),
   https://arxiv.org/abs/2403.00518v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Transcendence.DerivationExtension.Transcendence
public import Papers.arxiv_2403_00518.HigherDerivations

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-!
# Kiss–Laczkovich Characterization and Second-Order Derivation Criteria

Formalizes Djoković's iterated-difference characterization of generalized polynomials over
`ℚ`-vector spaces, vanishing of higher-order derivations on algebraic extensions and the exact
Remark 4 criterion, the Kiss–Laczkovich characterization theorem (Theorem 4), the cubic and
quartic characterizations of second-order derivations from Gselmann–Kiss–Vincze (Corollaries 2 and
4), and the Remark 7 cubic typo counterexample, all under standard Lean axioms.

## Source correspondence

Corresponds to `main.tex`:
- Remark 4 (`\label{pathologic}`, `main.tex:453–462`):
  `exists_isHigherDerivation_not_pred_iff_not_isAlgebraic_rat`.
- Theorem 4 (`\label{theorem_KisLac}`, `main.tex:490–498`):
  `isHigherDerivation_iff_isMulGenPolyAtMost`,
  `isHigherDerivation_iff_mem_pointwiseClosure_diffOpSet`, `kissLaczkovich_tfae`.
- Cited Corollaries 2 and 4 of Gselmann–Kiss–Vincze (`main.tex:1056`, `main.tex:1344–1368`):
  `isHigherDerivation_two_iff_cubic`, `isHigherDerivation_two_iff_quartic`,
  `cubic_typo_counterexample`.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2403_00518

/-! ### 4. Djoković's Difference Characterization of Generalized Polynomials -/

section Djokovic

variable {G S M : Type*}

private theorem iterDiffOp_diffOp_comm [AddCommSemigroup G] [AddCommGroup S] {m : ℕ} (a : G)
    (y : Fin m → G) (f : G → S) : diffOp a (iterDiffOp y f) = iterDiffOp y (diffOp a f) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    ext x
    change diffOp a (diffOp (y 0) (iterDiffOp (Fin.tail y) f)) x =
      diffOp (y 0) (iterDiffOp (Fin.tail y) (diffOp a f)) x
    rw [show ∀ u v (g : G → S), diffOp u (diffOp v g) = diffOp v (diffOp u g) from fun u v g ↦ by
      ext z; simp only [diffOp_apply, add_right_comm z u v]; abel, ih]

private theorem iterDiffOp_sub [Add G] [AddCommGroup S] {m : ℕ} (y : Fin m → G) (f g : G → S)
    (x : G) : iterDiffOp y (f - g) x = iterDiffOp y f x - iterDiffOp y g x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => simp only [iterDiffOp_succ, diffOp_apply, ih]; abel

private theorem iterDiffOp_comp_perm [AddCommMonoid G] [AddCommGroup S] {m : ℕ}
    (σ : Equiv.Perm (Fin m)) (y : Fin m → G) (f : G → S) (x : G) :
    iterDiffOp (y ∘ σ) f x = iterDiffOp y f x := by
  classical
  rw [iterDiffOp_eq_sum_powerset, iterDiffOp_eq_sum_powerset]
  refine Finset.sum_bij (fun s _ ↦ s.image σ)
    (fun _ _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ _))
    (fun s₁ _ s₂ _ heq ↦ Finset.ext fun i ↦ by
      simpa [Finset.mem_image, σ.injective.eq_iff] using Finset.ext_iff.mp heq (σ i))
    (fun t _ ↦ ⟨t.image σ.symm, Finset.mem_powerset.mpr (Finset.subset_univ _),
      Finset.ext fun j ↦ by simp [Finset.mem_image, eq_comm]⟩)
    (fun s _ ↦ by
      rw [Finset.card_image_of_injective s σ.injective,
        Finset.sum_image fun _ _ _ _ h ↦ σ.injective h]; rfl)

/-- **Djoković's difference characterization**: over a `ℚ`-vector space `S`, a function `p : G → S`
on an abelian group `G` is a generalized polynomial of degree at most `n` if and only if every
`(n + 1)`-fold iterated forward difference of `p` vanishes identically. -/
theorem isGenPolyAtMost_iff_iterDiffOp_eq_zero [AddCommGroup G] [AddCommGroup S] [Module ℚ S]
    {n : ℕ} {p : G → S} :
    IsGenPolyAtMost n p ↔ ∀ (y : Fin (n + 1) → G) (x : G), iterDiffOp y p x = 0 := by
  refine ⟨fun hp y x ↦ hp.iterDiffOp_eq_zero_of_gt (Nat.lt_succ_self n) y x, ?_⟩
  induction n generalizing p with
  | zero =>
    intro hp
    exact (isGenMonomial_zero_iff.mpr ⟨p 0, fun x ↦ by
      have h := hp (fun _ ↦ x) 0
      rw [iterDiffOp_succ, iterDiffOp_zero, diffOp_apply, zero_add] at h
      exact sub_eq_zero.mp h⟩).isGenPolyAtMost
  | succ m ih =>
    intro hp
    have hconst_x : ∀ (y : Fin (m + 1) → G) (x : G), iterDiffOp y p x = iterDiffOp y p 0 := by
      intro y x; have h := hp (Fin.cons x y) 0
      rw [iterDiffOp_succ, Fin.cons_zero, Fin.tail_cons, diffOp_apply, zero_add] at h
      exact sub_eq_zero.mp h
    have hmulti : IsMultiAdditive (m + 1) (fun y : Fin (m + 1) → G ↦ iterDiffOp y p 0) := by
      intro y i u v; dsimp only
      let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 i
      have hrew : ∀ w : G, iterDiffOp (Function.update y i w) p 0 =
          diffOp w (iterDiffOp (Fin.tail (y ∘ σ)) p) 0 := fun w ↦ by
        rw [← iterDiffOp_comp_perm σ (Function.update y i w) p 0, iterDiffOp_succ]
        have htail : Fin.tail (Function.update y i w ∘ σ) = Fin.tail (y ∘ σ) := by
          ext j; exact Function.update_of_ne (fun heq ↦
            Fin.succ_ne_zero j (σ.injective (by simpa [σ] using heq))) _ _
        rw [show (Function.update y i w ∘ σ) 0 = w from by simp [σ], htail]
      rw [hrew (u + v), hrew u, hrew v, show ∀ f : G → S, diffOp (u + v) f 0 =
          diffOp u f (0 + v) + diffOp v f 0 from fun f ↦ by
        simp only [diffOp_apply, add_comm u v, add_assoc]; abel]
      have hshift := hconst_x (Fin.cons u (Fin.tail (y ∘ σ))) (0 + v)
      rw [iterDiffOp_succ, iterDiffOp_succ, Fin.cons_zero, Fin.tail_cons] at hshift
      rw [hshift]
    let c : ℚ := (((m + 1).factorial : ℚ))⁻¹
    let A : (Fin (m + 1) → G) → S := fun y ↦ c • iterDiffOp y p 0
    have hSA : IsSymmetric (m + 1) A := fun σ y ↦ congrArg (c • ·) (iterDiffOp_comp_perm σ y p 0)
    have hMA : IsMultiAdditive (m + 1) A := fun y i u v ↦ by
      change c • iterDiffOp (Function.update y i (u + v)) p 0 =
        c • iterDiffOp (Function.update y i u) p 0 + c • iterDiffOp (Function.update y i v) p 0
      rw [show iterDiffOp (Function.update y i (u + v)) p 0 =
        iterDiffOp (Function.update y i u) p 0 + iterDiffOp (Function.update y i v) p 0 from
          hmulti y i u v, smul_add]
    have hq : IsGenPolyAtMost m (p - diag A) := ih fun y x ↦ by
      rw [iterDiffOp_sub, hconst_x y x, iterDiffOp_diag_eq_factorial_smul hSA hMA y x]
      have hfac : ((m + 1).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
      have hcancel : (m + 1).factorial • A y = iterDiffOp y p 0 := by
        simp only [A, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, c, mul_inv_cancel₀ hfac, one_smul]
      rw [hcancel, sub_self]
    rw [← sub_add_cancel p (diag A)]
    exact (hq.mono (Nat.le_succ m)).add (IsGenMonomial.isGenPolyAtMost ⟨A, hSA, hMA, rfl⟩)

theorem isGenPolyAtMost_succ_iff_diffOp [AddCommGroup G] [AddCommGroup S] [Module ℚ S]
    {n : ℕ} {p : G → S} :
    IsGenPolyAtMost (n + 1) p ↔ ∀ y : G, IsGenPolyAtMost n (diffOp y p) := by
  simp_rw [isGenPolyAtMost_iff_iterDiffOp_eq_zero]
  refine ⟨fun hp y z x ↦ ?_, fun hp y x ↦ ?_⟩
  · have h := hp (Fin.cons y z) x
    rwa [iterDiffOp_succ, Fin.cons_zero, Fin.tail_cons, iterDiffOp_diffOp_comm] at h
  · rw [iterDiffOp_succ, iterDiffOp_diffOp_comm]; exact hp (y 0) (Fin.tail y) x

theorem isMulGenPolyAtMost_iff_iterDiffOp_eq_zero [CommGroup M] [AddCommGroup S] [Module ℚ S]
    {n : ℕ} {p : M → S} :
    IsMulGenPolyAtMost n p ↔
      ∀ (y : Fin (n + 1) → Additive M) (x : Additive M),
        iterDiffOp y (p ∘ Additive.toMul) x = 0 :=
  isGenPolyAtMost_iff_iterDiffOp_eq_zero

theorem isMulGenPolyAtMost_zero_iff_const [CommGroup M] [AddCommGroup S] [Module ℚ S] {p : M → S} :
    IsMulGenPolyAtMost 0 p ↔ ∃ c : S, ∀ x : M, p x = c := by
  rw [isMulGenPolyAtMost_iff_iterDiffOp_eq_zero]
  refine ⟨fun hp ↦ ⟨p 1, fun x ↦ ?_⟩, fun ⟨c, hc⟩ y x ↦ by
    simp [iterDiffOp_succ, iterDiffOp_zero, diffOp_apply, Function.comp_apply, hc]⟩
  have h := hp (fun _ ↦ Additive.ofMul x) (Additive.ofMul 1)
  rw [iterDiffOp_succ, iterDiffOp_zero, diffOp_apply] at h
  simpa [Function.comp_apply, one_mul] using sub_eq_zero.mp h

theorem isMulGenPolyAtMost_succ_iff_mulDiff [CommGroup M] [AddCommGroup S] [Module ℚ S]
    {n : ℕ} {p : M → S} :
    IsMulGenPolyAtMost (n + 1) p ↔
      ∀ y : M, IsMulGenPolyAtMost n (fun x : M ↦ p (x * y) - p x) := by
  rw [isMulGenPolyAtMost_iff, isGenPolyAtMost_succ_iff_diffOp]
  exact ⟨fun h y ↦ h (Additive.ofMul y), fun h y ↦ h (Additive.toMul y)⟩

theorem IsMulGenPolyAtMost.const [CommGroup M] [AddCommGroup S] [Module ℚ S] (n : ℕ) (c : S) :
    IsMulGenPolyAtMost n (fun _ : M ↦ c) :=
  (isMulGenPolyAtMost_zero_iff_const.mpr ⟨c, fun _ ↦ rfl⟩).mono (Nat.zero_le n)

theorem IsMulGenPolyAtMost.add [CommGroup M] [AddCommMonoid S] {n : ℕ} {p q : M → S}
    (hp : IsMulGenPolyAtMost n p) (hq : IsMulGenPolyAtMost n q) :
    IsMulGenPolyAtMost n (p + q) := IsGenPolyAtMost.add hp hq

theorem IsMulGenPolyAtMost.smul {R : Type*} [Semiring R] [CommGroup M] [AddCommMonoid S]
    [Module R S] {n : ℕ} (c : R) {p : M → S} (hp : IsMulGenPolyAtMost n p) :
    IsMulGenPolyAtMost n (c • p) := by
  rcases hp with ⟨f, hf, hsum⟩
  refine ⟨fun k ↦ c • f k, fun k ↦ (hf k).smul c, ?_⟩
  rw [show (c • p) ∘ Additive.toMul = c • (p ∘ Additive.toMul) from rfl, hsum, Finset.smul_sum]

theorem IsMulGenPolyAtMost.sub [CommGroup M] [AddCommGroup S] {n : ℕ} {p q : M → S}
    (hp : IsMulGenPolyAtMost n p) (hq : IsMulGenPolyAtMost n q) :
    IsMulGenPolyAtMost n (p - q) := by
  rw [sub_eq_add_neg, show -q = (-1 : ℤ) • q from by rw [neg_one_zsmul]]
  exact hp.add (hq.smul (-1 : ℤ))

end Djokovic

/-! ### 5. Proof of Theorem 4 (`\label{theorem_KisLac}`, Kiss–Laczkovich Theorem 1.1) -/

section KissLaczkovich

variable {K : Type*} [Field K]

/-- `D ∈ 𝒟_n(F, K)` if and only if `D` is additive, `D 1 = 0`, and `x ↦ D x / x` is a
multiplicative generalized polynomial of degree at most `n` on `Fˣ`. -/
theorem isHigherDerivation_iff_isMulGenPolyAtMost [CharZero K] (F : Subfield K) {n : ℕ}
    {D : F → K} :
    IsHigherDerivation F n D ↔
      (∀ x y : F, D (x + y) = D x + D y) ∧ D 1 = 0 ∧
        IsMulGenPolyAtMost n (fun x : Fˣ ↦ D (x : F) / ((x : F) : K)) := by
  induction n generalizing D with
  | zero =>
    refine ⟨fun hD ↦ by rw [isHigherDerivation_zero_iff.mp hD]; exact ⟨fun _ _ ↦ by simp, rfl,
      by simpa using IsMulGenPolyAtMost.const (M := Fˣ) (S := K) 0 0⟩, fun ⟨hadd, h1, hg⟩ ↦ ?_⟩
    obtain ⟨c, hc⟩ := isMulGenPolyAtMost_zero_iff_const.mp hg
    have hc0 : c = 0 := by simpa [h1] using (hc 1).symm
    rw [isHigherDerivation_zero_iff]; ext x; change D x = 0
    by_cases hx : x = 0
    · subst hx; exact add_left_cancel (a := D 0) (by rw [← hadd 0 0, add_zero, add_zero])
    · exact (div_eq_zero_iff.mp (hc0 ▸ hc (Units.mk0 x hx))).resolve_right
        fun h0 ↦ hx (Subtype.ext h0)
  | succ m ih =>
    rw [isHigherDerivation_succ_iff_leibniz, isMulGenPolyAtMost_succ_iff_mulDiff]
    constructor
    · rintro ⟨hadd, hB⟩
      refine ⟨hadd, (isHigherDerivation_succ_iff_leibniz.mpr ⟨hadd, hB⟩).map_one, fun y ↦ ?_⟩
      have hyk : ((y : F) : K) ≠ 0 := fun h0 ↦ y.ne_zero (Subtype.ext h0)
      have hpoly := (ih.mp ((hB (y : F)).smul ((y : F) : K)⁻¹)).2.2
      rw [show (fun x : Fˣ ↦ D ((x * y : Fˣ) : F) / (((x * y : Fˣ) : F) : K) -
              D (x : F) / ((x : F) : K)) =
          (fun x : Fˣ ↦ ((((y : F) : K)⁻¹ • leibnizDefect F D (y : F)) (x : F)) / ((x : F) : K)) +
            (fun _ : Fˣ ↦ D (y : F) / ((y : F) : K)) from funext fun x ↦ by
        have hxk : ((x : F) : K) ≠ 0 := fun h0 ↦ x.ne_zero (Subtype.ext h0)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, leibnizDefect_apply, Units.val_mul,
          Subfield.coe_mul]; field_simp [hxk, hyk]; ring]
      exact hpoly.add (IsMulGenPolyAtMost.const m (D (y : F) / ((y : F) : K)))
    · rintro ⟨hadd, h1, hg⟩
      refine ⟨hadd, fun y ↦ ?_⟩
      have hD0 : D 0 = 0 := add_left_cancel (by rw [← hadd 0 0, add_zero, add_zero])
      by_cases hy : y = 0
      · subst hy; rw [show leibnizDefect F D 0 = 0 from by ext x; simp [hD0]]
        exact IsHigherDerivation.zero F m
      · let u : Fˣ := Units.mk0 y hy
        have hyk : (y : K) ≠ 0 := fun h0 ↦ hy (Subtype.ext h0)
        rw [ih]
        refine ⟨fun a b ↦ by simp only [leibnizDefect_apply, add_mul, hadd, Subfield.coe_add]; ring,
          by simp only [leibnizDefect_apply, one_mul, OneMemClass.coe_one, h1]; ring, ?_⟩
        rw [show (fun x : Fˣ ↦ leibnizDefect F D y (x : F) / ((x : F) : K)) =
            (y : K) • ((fun x : Fˣ ↦ D ((x * u : Fˣ) : F) / (((x * u : Fˣ) : F) : K) -
              D (x : F) / ((x : F) : K)) - (fun _ : Fˣ ↦ D y / (y : K))) from funext fun x ↦ by
          have hxk : ((x : F) : K) ≠ 0 := fun h0 ↦ x.ne_zero (Subtype.ext h0)
          simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, leibnizDefect_apply,
            Units.val_mul, Subfield.coe_mul, u, Units.val_mk0]; field_simp [hxk, hyk]; ring]
        exact ((hg u).sub (IsMulGenPolyAtMost.const m (D y / (y : K)))).smul (y : K)

private theorem isHigherDerivation_of_forall_finset {F : Subfield K} {n : ℕ} {D : F → K}
    (h : ∀ s : Finset F, ∃ E : F → K, IsHigherDerivation F n E ∧ ∀ x ∈ s, E x = D x) :
    IsHigherDerivation F n D := by
  classical
  induction n generalizing D with
  | zero =>
    rw [isHigherDerivation_zero_iff]; ext x; obtain ⟨E, hE, hEq⟩ := h {x}
    rw [← hEq x (Finset.mem_singleton_self x), isHigherDerivation_zero_iff.mp hE]
  | succ m ih =>
    rw [isHigherDerivation_succ_iff_leibniz]
    refine ⟨fun x y ↦ ?_, fun y ↦ ih fun s ↦ ?_⟩
    · obtain ⟨E, hE, hEq⟩ := h {x, y, x + y}
      rw [← hEq (x + y) (by simp), hE.map_add, hEq x (by simp), hEq y (by simp)]
    · obtain ⟨E, hE, hEq⟩ := h (insert y (s ∪ s.image (· * y)))
      refine ⟨leibnizDefect F E y, hE.leibnizDefect y, fun x hx ↦ ?_⟩
      simp only [leibnizDefect_apply,
        hEq (x * y) (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨x, hx, rfl⟩))),
        hEq y (Finset.mem_insert_self y _),
        hEq x (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx))]

private theorem eq_zero_of_isHigherDerivation_one_of_isAlgebraic [CharZero K]
    {E L : Subfield K} (hEL : E ≤ L) (halg : ∀ x : L, ∃ P : Polynomial E,
      P ≠ 0 ∧ Polynomial.eval₂ (Subfield.inclusion hEL) x P = 0)
    {f : L → K} (hf : IsHigherDerivation L 1 f) (hfE : ∀ c : E, f ⟨c.1, hEL c.2⟩ = 0) :
    f = 0 := by
  classical
  obtain ⟨d, hd⟩ := isHigherDerivation_one_iff_exists_derivation.mp hf
  have hdE (c : E) : d (Subfield.inclusion hEL c) = 0 := by rw [← hd]; exact hfE c
  have hderiv (P : Polynomial E) (x : L) :
      d (Polynomial.eval₂ (Subfield.inclusion hEL) x P) =
        ((Polynomial.eval₂ (Subfield.inclusion hEL) x P.derivative : L) : K) * d x := by
    refine Polynomial.induction_on' P (fun p q hp hq ↦ by
      simp only [Polynomial.eval₂_add, _root_.map_add, Subfield.coe_add, hp, hq]; ring) fun k c ↦ ?_
    simp only [Polynomial.eval₂_monomial, Polynomial.derivative_monomial]
    cases k with
    | zero => simpa using hdE c
    | succ k =>
      rw [Derivation.leibniz, hdE c, smul_zero, add_zero, Derivation.leibniz_pow]
      have hcast : ((Subfield.inclusion hEL (c * ((k + 1 : ℕ) : E)) : L) : K) =
          (c : K) * ((k + 1 : ℕ) : K) := by
        rw [map_mul, map_natCast, Subfield.coe_mul]
        change (c : K) * L.subtype ((k + 1 : ℕ) : L) = _; rw [map_natCast]
      simp only [Algebra.smul_def, Nat.add_sub_cancel, Subfield.coe_mul, SubmonoidClass.coe_pow,
        hcast]
      change (c : K) * (((k + 1 : ℕ) : K) * ((x : K) ^ k * d x)) = _; ring
  ext x; rw [hd x, Pi.zero_apply]
  have hex : ∃ n : ℕ, ∃ P : Polynomial E,
      P ≠ 0 ∧ P.natDegree = n ∧ Polynomial.eval₂ (Subfield.inclusion hEL) x P = 0 :=
    let ⟨P, hP0, hPx⟩ := halg x; ⟨P.natDegree, P, hP0, rfl, hPx⟩
  obtain ⟨P, hP0, hPdeg, hPx⟩ := Nat.find_spec hex
  have hdeg_ne : P.natDegree ≠ 0 := fun h0 ↦ by
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hP0 hPx
    rw [Polynomial.eval₂_C] at hPx
    have hc : P.coeff 0 = 0 := (Subfield.inclusion hEL).injective (by simpa using hPx)
    exact hP0 (by rw [hc, map_zero])
  have hP'x_ne : Polynomial.eval₂ (Subfield.inclusion hEL) x P.derivative ≠ 0 := fun h0 ↦
    Nat.find_min hex (hPdeg ▸ (Polynomial.natDegree_derivative_le P).trans_lt
      (Nat.sub_lt (Nat.pos_of_ne_zero hdeg_ne) one_pos))
      ⟨P.derivative, Polynomial.derivative_ne_zero.mpr hdeg_ne, rfl, h0⟩
  have h0 : ((Polynomial.eval₂ (Subfield.inclusion hEL) x P.derivative : L) : K) * d x = 0 := by
    rw [← hderiv P x, hPx, map_zero]
  exact (mul_eq_zero.mp h0).resolve_left fun h ↦ hP'x_ne (Subtype.ext h)

private theorem eq_zero_of_isHigherDerivation_of_isAlgebraic [CharZero K]
    {E L : Subfield K} (hEL : E ≤ L) (halg : ∀ x : L, ∃ P : Polynomial E,
      P ≠ 0 ∧ Polynomial.eval₂ (Subfield.inclusion hEL) x P = 0)
    {n : ℕ} {f : L → K} (hf : IsHigherDerivation L n f) (hfE : ∀ c : E, f ⟨c.1, hEL c.2⟩ = 0) :
    f = 0 := by
  induction n generalizing f with
  | zero => exact isHigherDerivation_zero_iff.mp hf
  | succ m ih =>
    have hmulE (c : E) (y : L) : f (y * ⟨c.1, hEL c.2⟩) = f y * (c : K) := by
      have hBc : leibnizDefect L f ⟨c.1, hEL c.2⟩ = 0 :=
        ih (hf.leibnizDefect ⟨c.1, hEL c.2⟩) fun a ↦ by
          have hmul : (⟨a.1, hEL a.2⟩ : L) * ⟨c.1, hEL c.2⟩ = ⟨(a * c).1, hEL (a * c).2⟩ := rfl
          simp only [leibnizDefect_apply, hmul, hfE (a * c), hfE c, hfE a]; ring
      have h0 := congr_fun hBc y
      simp only [leibnizDefect_apply, Pi.zero_apply, hfE c, mul_zero, sub_zero] at h0
      exact sub_eq_zero.mp h0
    have h1 : IsHigherDerivation L 1 f := isHigherDerivation_succ_iff_leibniz.mpr
      ⟨hf.map_add, fun y ↦ isHigherDerivation_zero_iff.mpr <| ih (hf.leibnizDefect y) fun a ↦ by
        simp only [leibnizDefect_apply, mul_comm (⟨a.1, hEL a.2⟩ : L) y, hmulE a y, hfE a]; ring⟩
    exact eq_zero_of_isHigherDerivation_one_of_isAlgebraic hEL halg h1 hfE

/-- Every higher-order derivation on a subfield `F` algebraic over `ℚ` vanishes identically. -/
theorem IsHigherDerivation.eq_zero_of_isAlgebraic_rat [CharZero K] {F : Subfield K}
    [Algebra.IsAlgebraic ℚ F] {n : ℕ} {f : F → K} (hf : IsHigherDerivation F n f) : f = 0 := by
  have hbot : (⊥ : Subfield K) ≤ F := bot_le
  refine eq_zero_of_isHigherDerivation_of_isAlgebraic hbot (fun x ↦ ?_) hf fun c ↦ ?_
  · obtain ⟨P, hP0, hPx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x
    let e : ℚ →+* (⊥ : Subfield K) := Rat.castHom (⊥ : Subfield K)
    refine ⟨P.map e, fun h0 ↦ hP0 (Polynomial.map_injective e e.injective (by simpa using h0)), ?_⟩
    rw [Polynomial.eval₂_map, show (Subfield.inclusion hbot).comp e = algebraMap ℚ F from
      RingHom.ext fun q ↦ by simp [e]]
    simpa [Polynomial.aeval_def] using hPx
  · obtain ⟨q, hq⟩ : (c : K) ∈ (Rat.castHom K).fieldRange := (bot_le : (⊥ : Subfield K) ≤ _) c.2
    rw [show (⟨c.1, hbot c.2⟩ : F) = (q : F) from Subtype.ext (by simpa using hq.symm)]
    exact hf.map_ratCast q

/-- For `n ≥ 1`, `𝒟_n(F, K) \ 𝒟_{n-1}(F, K)` is nonempty if and only if `F` is not algebraic over
`ℚ`. -/
theorem exists_isHigherDerivation_not_pred_iff_not_isAlgebraic_rat [CharZero K] (F : Subfield K)
    {n : ℕ} (hn : 1 ≤ n) :
    (∃ f : F → K, IsHigherDerivation F n f ∧ ¬ IsHigherDerivation F (n - 1) f) ↔
      ¬ Algebra.IsAlgebraic ℚ F := by
  refine ⟨fun ⟨f, hf, hnot⟩ halg ↦
    hnot (hf.eq_zero_of_isAlgebraic_rat ▸ IsHigherDerivation.zero F _), fun hnotalg ↦ ?_⟩
  obtain ⟨dF, hdF⟩ := PaperLib.Derivation.exists_ne_zero_iff_not_isAlgebraic_rat.mpr hnotalg
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F K
  obtain ⟨d, ⟨hd_ext, _⟩, _⟩ :=
    PaperLib.Subfield.existsUnique_zderivation_extending_self F hs dF (fun _ ↦ 0)
  have hnz : ∃ x : F, d (x : K) ≠ 0 := by
    by_contra! hall
    exact hdF (Derivation.ext fun x ↦ Subtype.ext (by simpa [hd_ext x] using hall x))
  let ds := List.replicate n d
  have hlen : ds.length = n := List.length_replicate
  have hne : ds ≠ [] := fun h ↦ by simp [h] at hlen; omega
  refine ⟨compDerivationsOn F ds, hlen ▸ compDerivationsOn_isHigherDerivation F hne, hlen ▸ ?_⟩
  exact compDerivationsOn_not_isHigherDerivation_pred F hne fun d' hd' ↦
    (List.mem_replicate.mp hd').2 ▸ hnz

private def subfieldToRatIF [CharZero K] (S : Subfield K) : IntermediateField ℚ K :=
  { S with algebraMap_mem' := fun q ↦ (by
      change (q : K) ∈ S; rw [Rat.cast_def]
      exact S.div_mem (intCast_mem S q.num) (natCast_mem S q.den)) }

private theorem compDerivations_nsmul (ds : List (Derivation ℤ K K)) (c : ℕ) (x : K) :
    compDerivations ds (c • x) = c • compDerivations ds x := by
  induction ds with
  | nil => simp [compDerivations_nil]
  | cons d rest ih => rw [compDerivations_cons, Function.comp_apply, ih, _root_.map_nsmul]; rfl

private theorem derivation_prod_pow {m : ℕ} (d : Derivation ℤ K K) (t : Fin m → K) (i : Fin m)
    (hdi : d (t i) = 1) (hdne : ∀ j : Fin m, j ≠ i → d (t j) = 0) (β : Fin m → ℕ) :
    d (∏ j : Fin m, t j ^ β j) =
      β i • ∏ j : Fin m, t j ^ (Function.update β i (β i - 1) j) := by
  classical
  have herase0 (s : Finset (Fin m)) (hs : s ⊆ Finset.univ.erase i) :
      d (∏ j ∈ s, t j ^ β j) = 0 := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s' has ih =>
      have ha : a ≠ i := (Finset.mem_erase.mp (hs (Finset.mem_insert_self a s'))).1
      rw [Finset.prod_insert has, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        ih ((Finset.subset_insert a s').trans hs), mul_zero, zero_add,
        Derivation.leibniz_pow, hdne a ha, smul_zero, smul_zero, mul_zero]
  rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ t j ^ β j) (Finset.mem_univ i),
    Derivation.leibniz, smul_eq_mul, smul_eq_mul, herase0 _ Finset.Subset.rfl, mul_zero, zero_add]
  have hprod_upd : ∏ j ∈ Finset.univ.erase i, t j ^ β j =
      ∏ j ∈ Finset.univ.erase i, t j ^ (Function.update β i (β i - 1) j) :=
    Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [← Finset.mul_prod_erase Finset.univ
      (fun j ↦ t j ^ (Function.update β i (β i - 1) j)) (Finset.mem_univ i),
    Function.update_self, ← hprod_upd]
  cases hβ : β i with
  | zero => simp
  | succ k => rw [Derivation.leibniz_pow, hdi, nsmul_eq_mul, nsmul_eq_mul, smul_eq_mul, mul_one,
      Nat.add_sub_cancel]; ring

private theorem compDerivations_replicate_prod_pow {m : ℕ} (d : Derivation ℤ K K) (t : Fin m → K)
    (i : Fin m) (hdi : d (t i) = 1) (hdne : ∀ j : Fin m, j ≠ i → d (t j) = 0) (r : ℕ)
    (β : Fin m → ℕ) :
    compDerivations (List.replicate r d) (∏ j : Fin m, t j ^ β j) =
      ((β i).descFactorial r) • ∏ j : Fin m, t j ^ (Function.update β i (β i - r) j) := by
  induction r with
  | zero => simp [Nat.descFactorial_zero]
  | succ r ih =>
    rw [List.replicate_succ, compDerivations_cons, Function.comp_apply, ih, _root_.map_nsmul,
      derivation_prod_pow d t i hdi hdne (Function.update β i (β i - r)), Function.update_self,
      Function.update_idem, Nat.sub_sub, ← mul_nsmul', mul_comm ((β i).descFactorial r) (β i - r),
      ← Nat.descFactorial_succ]

private def derivListOn {m : ℕ} (l : List (Fin m)) (d : Fin m → Derivation ℤ K K)
    (α : Fin m → ℕ) : List (Derivation ℤ K K) :=
  l.flatMap fun i ↦ List.replicate (α i) (d i)

private theorem derivListOn_length {m : ℕ} {l : List (Fin m)} (hl : l.Nodup)
    (d : Fin m → Derivation ℤ K K) (α : Fin m → ℕ) :
    (derivListOn l d α).length = ∑ i ∈ l.toFinset, α i := by
  induction l with
  | nil => simp [derivListOn]
  | cons a rest ih =>
    rw [List.nodup_cons] at hl
    simp only [derivListOn, List.flatMap_cons, List.length_append, List.length_replicate,
      List.toFinset_cons]
    rw [Finset.sum_insert (by simpa using hl.1)]; exact congrArg (α a + ·) (ih hl.2)

private theorem compDerivations_finRange_prod_pow {m : ℕ} (d : Fin m → Derivation ℤ K K)
    (t : Fin m → K) (hdt : ∀ i j : Fin m, d i (t j) = if i = j then 1 else 0) (α β : Fin m → ℕ) :
    compDerivations (derivListOn (List.finRange m) d α) (∏ j : Fin m, t j ^ β j) =
      (∏ i : Fin m, ((β i).descFactorial (α i) : K)) * ∏ j : Fin m, t j ^ (β j - α j) := by
  classical
  have hgen (l : List (Fin m)) (hl : l.Nodup) :
      compDerivations (derivListOn l d α) (∏ j : Fin m, t j ^ β j) =
        (∏ i ∈ l.toFinset, (β i).descFactorial (α i)) •
          ∏ j : Fin m, t j ^ (if j ∈ l then β j - α j else β j) := by
    induction l with
    | nil => simp [derivListOn, Finset.prod_empty]
    | cons a rest ih =>
      rw [List.nodup_cons] at hl
      rw [show derivListOn (a :: rest) d α = List.replicate (α a) (d a) ++ derivListOn rest d α
            from rfl, compDerivations_append, ih hl.2, compDerivations_nsmul,
        compDerivations_replicate_prod_pow (d a) t a (by simpa using hdt a a)
          (fun j hj ↦ by simpa [hj.symm] using hdt a j) (α a),
        ← mul_nsmul', List.toFinset_cons, Finset.prod_insert (by simpa using hl.1),
        show (if a ∈ rest then β a - α a else β a) = β a from by simp [hl.1],
        mul_comm (∏ x ∈ rest.toFinset, (β x).descFactorial (α x)) ((β a).descFactorial (α a))]
      congr 1; exact Finset.prod_congr rfl fun j _ ↦ by by_cases hja : j = a <;> simp [hja]
  rw [hgen _ (List.nodup_finRange m), nsmul_eq_mul, Nat.cast_prod,
    show (List.finRange m).toFinset = Finset.univ from Finset.ext fun _ ↦ by simp]
  congr 1; exact Finset.prod_congr rfl fun j _ ↦ by simp

private theorem exists_diffOpNoConst_agree_monomials [CharZero K] (F : Subfield K) {m : ℕ}
    (d : Fin m → Derivation ℤ K K) (t : Fin m → F)
    (hdt : ∀ i j : Fin m, d i (t j : K) = if i = j then 1 else 0)
    {D : F → K} (hD1 : D 1 = 0) (k : ℕ) :
    ∃ E ∈ diffOpNoConstSubmodule F k,
      ∀ β : Fin m → ℕ, ∑ i : Fin m, β i ≤ k →
        E (∏ i : Fin m, t i ^ β i) = D (∏ i : Fin m, t i ^ β i) := by
  classical
  have hzero_not_le {α β : Fin m → ℕ} (hnot : ¬ ∀ i : Fin m, α i ≤ β i) :
      compDerivations (derivListOn (List.finRange m) d α) (∏ j : Fin m, (t j : K) ^ β j) = 0 := by
    rw [compDerivations_finRange_prod_pow d (fun i ↦ (t i : K)) hdt α β]
    push Not at hnot; obtain ⟨i₀, hi₀⟩ := hnot
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀)
      (by simp [Nat.descFactorial_eq_zero_iff_lt.mpr hi₀]), zero_mul]
  induction k with
  | zero =>
    refine ⟨0, (diffOpNoConstSubmodule F 0).zero_mem, fun β hβ ↦ ?_⟩
    have hβ0 (i : Fin m) : β i = 0 := Nat.eq_zero_of_le_zero
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hβ)
    simp [hβ0, hD1]
  | succ k ih =>
    obtain ⟨Ek, hEk_mem, hEk_eq⟩ := ih
    let B := (Fintype.piFinset fun _ : Fin m ↦ Finset.range (k + 2)).filter
      fun α ↦ ∑ i : Fin m, α i = k + 1
    have hmemB (α : Fin m → ℕ) : α ∈ B ↔ ∑ i : Fin m, α i = k + 1 := by
      simp only [B, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
        and_iff_right_iff_imp]
      intro hsum i
      have hle := hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i); omega
    let fac (α : Fin m → ℕ) : K := ∏ i : Fin m, ((α i).factorial : K)
    have hfac_ne (α : Fin m → ℕ) : fac α ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (α i))
    let coeff (α : Fin m → ℕ) : K :=
      (fac α)⁻¹ * (D (∏ i : Fin m, t i ^ α i) - Ek (∏ i : Fin m, t i ^ α i))
    let E : F → K := Ek + ∑ α ∈ B, coeff α • compDerivationsOn F (derivListOn (List.finRange m) d α)
    have hE_mem : E ∈ diffOpNoConstSubmodule F (k + 1) := by
      refine (diffOpNoConstSubmodule F (k + 1)).add_mem
        (diffOpNoConstSubmodule_mono F (Nat.le_succ k) hEk_mem) (Submodule.sum_mem _ fun α hα ↦ ?_)
      have hlen : (derivListOn (List.finRange m) d α).length = k + 1 := by
        rw [derivListOn_length (List.nodup_finRange m),
          show (List.finRange m).toFinset = Finset.univ from Finset.ext fun _ ↦ by simp,
          (hmemB α).mp hα]
      exact diffOpNoConstSubmodule_smul_mem F (coeff α)
        (compDerivationsOn_mem_diffOpNoConstSubmodule F (by omega) (by omega))
    refine ⟨E, hE_mem, fun β hβ ↦ ?_⟩
    have hcoe : ((∏ i : Fin m, t i ^ β i : F) : K) = ∏ i : Fin m, (t i : K) ^ β i := by simp
    simp only [E, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      compDerivationsOn_apply, hcoe]
    rcases Nat.lt_or_eq_of_le hβ with hlt | heq
    · rw [Finset.sum_eq_zero fun α hα ↦ by
        rw [hzero_not_le fun hle ↦ by
          have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hle i
          rw [(hmemB α).mp hα] at hs; omega, mul_zero], add_zero, hEk_eq β (Nat.le_of_lt_succ hlt)]
    · rw [Finset.sum_eq_single β (fun α hα hne ↦ by
          rw [hzero_not_le fun hle ↦ hne <| funext fun i ↦ by
            by_contra hlt_i
            have hs := Finset.sum_lt_sum (fun j _ ↦ hle j)
              ⟨i, Finset.mem_univ i, Nat.lt_of_le_of_ne (hle i) hlt_i⟩
            rw [(hmemB α).mp hα, heq] at hs; omega, mul_zero])
        (fun hnot ↦ absurd ((hmemB β).mpr heq) hnot),
        compDerivations_finRange_prod_pow d (fun i ↦ (t i : K)) hdt β β]
      simp only [Nat.descFactorial_self, Nat.sub_self, pow_zero, Finset.prod_const_one, mul_one,
        coeff]
      have hf := hfac_ne β; change Ek _ + ((fac β)⁻¹ * (D _ - Ek _)) * fac β = _; field_simp [hf]
      ring

private theorem eq_zero_of_vanish_on_monomials [CharZero K] {m : ℕ} {L : Subfield K} (t : Fin m → L)
    (E_IF : IntermediateField ℚ K) (hEL : E_IF.toSubfield ≤ L)
    (hE_eq : E_IF = IntermediateField.adjoin ℚ (Set.range fun i : Fin m ↦ (t i : K)))
    (halg : ∀ x : L, ∃ P : Polynomial E_IF.toSubfield,
      P ≠ 0 ∧ Polynomial.eval₂ (Subfield.inclusion hEL) x P = 0)
    {n : ℕ} {g : L → K} (hg : IsHigherDerivation L n g)
    (hvan : ∀ β : Fin m → ℕ, ∑ i : Fin m, β i ≤ n → g (∏ i : Fin m, t i ^ β i) = 0) :
    g = 0 := by
  classical
  induction n generalizing g with
  | zero => exact isHigherDerivation_zero_iff.mp hg
  | succ k ih =>
    have hmul_t (i : Fin m) (x : L) : g (x * t i) = g x * (t i : K) := by
      have hti0 : g (t i) = 0 := by
        rw [← show (∏ j : Fin m, t j ^ Pi.single i (1 : ℕ) j) = t i from by
          rw [Finset.prod_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji])
            (fun h ↦ absurd (Finset.mem_univ i) h)]; simp]
        exact hvan (Pi.single i 1) (by simp)
      have hBi : leibnizDefect L g (t i) = 0 := ih (hg.leibnizDefect (t i)) fun β hβ ↦ by
        let β' := Function.update β i (β i + 1)
        have hprod' : (∏ j : Fin m, t j ^ β j) * t i = ∏ j : Fin m, t j ^ β' j := by
          rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ t j ^ β j) (Finset.mem_univ i),
            ← Finset.mul_prod_erase Finset.univ (fun j ↦ t j ^ β' j) (Finset.mem_univ i),
            mul_right_comm, ← pow_succ]
          exact congrArg₂ (· * ·) (by simp [β']) (Finset.prod_congr rfl fun j hj ↦ by
            simp [β', Function.update_of_ne (Finset.mem_erase.mp hj).1])
        have hsum' : ∑ j : Fin m, β' j ≤ k + 1 := by
          have hs : ∑ j : Fin m, β' j = (∑ j : Fin m, β j) + 1 := by
            rw [← Finset.add_sum_erase Finset.univ β' (Finset.mem_univ i),
              ← Finset.add_sum_erase Finset.univ β (Finset.mem_univ i),
              Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _]
            simp only [β', Function.update_self]; omega
          omega
        simp only [leibnizDefect_apply, hprod', hvan β' hsum',
          hvan β (hβ.trans (Nat.le_succ k)), hti0]; ring
      have h0 := congr_fun hBi x
      simp only [leibnizDefect_apply, Pi.zero_apply, hti0, mul_zero, sub_zero] at h0
      exact sub_eq_zero.mp h0
    let R_sub : Subfield K :=
      { carrier := {a : K | ∃ ha : a ∈ L, ∀ x : L, g (x * ⟨a, ha⟩) = g x * a}
        zero_mem' := ⟨L.zero_mem, fun x ↦ by
          change g (x * 0) = g x * 0; rw [mul_zero, hg.map_zero, mul_zero]⟩
        one_mem' := ⟨L.one_mem, fun x ↦ by change g (x * 1) = g x * 1; rw [mul_one, mul_one]⟩
        add_mem' := fun ⟨ha, hga⟩ ⟨hb, hgb⟩ ↦ ⟨L.add_mem ha hb, fun x ↦ by
          rw [show x * ⟨_, L.add_mem ha hb⟩ = x * ⟨_, ha⟩ + x * ⟨_, hb⟩ from
            Subtype.ext (mul_add x.1 _ _), hg.map_add, hga x, hgb x, mul_add]⟩
        neg_mem' := fun ⟨ha, hga⟩ ↦ ⟨L.neg_mem ha, fun x ↦ by
          rw [show x * ⟨_, L.neg_mem ha⟩ = -(x * ⟨_, ha⟩) from Subtype.ext (mul_neg x.1 _),
            hg.map_neg, hga x, mul_neg]⟩
        mul_mem' := fun ⟨ha, hga⟩ ⟨hb, hgb⟩ ↦ ⟨L.mul_mem ha hb, fun x ↦ by
          rw [show x * ⟨_, L.mul_mem ha hb⟩ = (x * ⟨_, ha⟩) * ⟨_, hb⟩ from
            Subtype.ext (mul_assoc x.1 _ _).symm, hgb (x * ⟨_, ha⟩), hga x, mul_assoc]⟩
        inv_mem' := fun {a} ⟨ha, hga⟩ ↦ ⟨L.inv_mem ha, fun x ↦ by
          by_cases ha0 : a = 0
          · subst ha0
            rw [show (⟨0⁻¹, L.inv_mem ha⟩ : L) = 0 from Subtype.ext inv_zero,
              mul_zero, hg.map_zero, inv_zero, mul_zero]
          · have h1 : g x = g (x * ⟨a⁻¹, L.inv_mem ha⟩) * a := by
              rw [← hga (x * ⟨a⁻¹, L.inv_mem ha⟩), show (x * ⟨a⁻¹, L.inv_mem ha⟩) * ⟨a, ha⟩ = x
                from Subtype.ext (by simp [mul_assoc, inv_mul_cancel₀ ha0])]
            rw [← mul_inv_cancel_right₀ ha0 (g (x * ⟨a⁻¹, L.inv_mem ha⟩)), ← h1]⟩ }
    have hE_le_R : E_IF ≤ subfieldToRatIF R_sub := by
      rw [hE_eq, IntermediateField.adjoin_le_iff]; rintro _ ⟨i, rfl⟩; exact ⟨(t i).2, hmul_t i⟩
    refine eq_zero_of_isHigherDerivation_of_isAlgebraic hEL halg hg fun c ↦ ?_
    obtain ⟨hcL, hgc⟩ := hE_le_R c.2
    have h1 := hgc 1
    rwa [show (1 : L) * ⟨c.1, hcL⟩ = ⟨c.1, hEL c.2⟩ from Subtype.ext (one_mul c.1),
      hg.map_one, zero_mul] at h1

/-- Every `D ∈ 𝒟_n(F, K)` lies in the pointwise closure of constant-free differential operators of
order at most `n` (and hence in `cl(𝒪_n(F, K))` with `D 1 = 0`). -/
theorem mem_pointwiseClosure_diffOpNoConstSet_of_isHigherDerivation [CharZero K] (F : Subfield K)
    {n : ℕ} {D : F → K} (hD : IsHigherDerivation F n D) :
    D ∈ pointwiseClosure (diffOpNoConstSet F n) := by
  classical
  rw [mem_pointwiseClosure_iff]; intro S
  let S' : Finset K := S.image fun x : F ↦ (x : K)
  let indepSet : Finset (Finset K) := S'.powerset.filter fun T ↦ AlgebraicIndepOn ℚ id (T : Set K)
  have hempty : (∅ : Finset K) ∈ indepSet := by
    simp only [indepSet, Finset.mem_filter, Finset.mem_powerset, Finset.empty_subset, true_and,
      Finset.coe_empty]; exact algebraicIndependent_empty
  obtain ⟨T, hT_mem, hT_max⟩ := Finset.exists_max_image indepSet Finset.card ⟨∅, hempty⟩
  have hT_sub : T ⊆ S' := Finset.mem_powerset.mp (Finset.mem_filter.mp hT_mem).1
  have hT_indep : AlgebraicIndepOn ℚ id (T : Set K) := (Finset.mem_filter.mp hT_mem).2
  let E_IF := IntermediateField.adjoin ℚ (T : Set K)
  let L_IF := IntermediateField.adjoin ℚ (S' : Set K)
  have hEL : E_IF.toSubfield ≤ L_IF.toSubfield := fun _ hx ↦
    (IntermediateField.adjoin_le_iff.mpr fun _ hx' ↦
      IntermediateField.subset_adjoin ℚ (S' : Set K) (hT_sub hx')) hx
  have hLF : L_IF.toSubfield ≤ F := fun _ hx ↦
    (show L_IF ≤ subfieldToRatIF F from IntermediateField.adjoin_le_iff.mpr fun _ hx' ↦
      let ⟨y, _, hy⟩ := Finset.mem_image.mp hx'; hy ▸ y.2) hx
  have halg_S' (s : K) (hs : s ∈ (S' : Set K)) : IsAlgebraic E_IF s := by
    by_cases hsT : s ∈ T
    · exact isAlgebraic_algebraMap (⟨s, IntermediateField.subset_adjoin ℚ (T : Set K) hsT⟩ : E_IF)
    · have hnot_indep : ¬ AlgebraicIndepOn ℚ id ((insert s T : Finset K) : Set K) := fun hind ↦ by
        have hle := hT_max (insert s T)
          (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hs hT_sub), hind⟩)
        rw [Finset.card_insert_of_notMem hsT] at hle; omega
      rw [Finset.coe_insert, AlgebraicIndepOn.insert_iff (by exact_mod_cast hsT)] at hnot_indep
      have hnot_tr : ¬ Transcendental (Algebra.adjoin ℚ (id '' (T : Set K))) s :=
        fun htr ↦ hnot_indep ⟨hT_indep, htr⟩
      rw [Set.image_id, Transcendental, not_not] at hnot_tr
      exact (IntermediateField.isAlgebraic_adjoin_iff (F := ℚ) (s := (T : Set K))).mpr hnot_tr
  let L_over_E := IntermediateField.adjoin E_IF (S' : Set K)
  have halg_over_E : Algebra.IsAlgebraic E_IF L_over_E :=
    IntermediateField.isAlgebraic_adjoin fun s hs ↦ (halg_S' s hs).isIntegral
  have hL_sub_over_E (x : L_IF.toSubfield) : (x : K) ∈ L_over_E :=
    (show L_IF ≤ L_over_E.restrictScalars ℚ from IntermediateField.adjoin_le_iff.mpr fun s hs ↦
      IntermediateField.subset_adjoin E_IF (S' : Set K) hs) x.2
  have halg (x : L_IF.toSubfield) : ∃ P : Polynomial E_IF.toSubfield,
      P ≠ 0 ∧ Polynomial.eval₂ (Subfield.inclusion hEL) x P = 0 := by
    obtain ⟨P, hP0, hPx⟩ := halg_over_E.isAlgebraic ⟨x.1, hL_sub_over_E x⟩
    let φ : E_IF →+* E_IF.toSubfield := RingHom.id _
    refine ⟨P.map φ, fun h0 ↦ hP0 (Polynomial.map_injective φ (fun _ _ h ↦ h) (by simpa using h0)),
      Subtype.ext ?_⟩
    rw [Polynomial.eval₂_map]
    have h1 := Polynomial.hom_eval₂ P ((Subfield.inclusion hEL).comp φ) L_IF.toSubfield.subtype x
    have h2 := Polynomial.hom_eval₂ P (algebraMap E_IF L_over_E) L_over_E.val.toRingHom
      ⟨x.1, hL_sub_over_E x⟩
    rw [show L_IF.toSubfield.subtype.comp ((Subfield.inclusion hEL).comp φ) = algebraMap E_IF K from
        RingHom.ext fun _ ↦ rfl] at h1
    rw [show L_over_E.val.toRingHom.comp (algebraMap E_IF L_over_E) = algebraMap E_IF K from
        RingHom.ext fun _ ↦ rfl] at h2
    change L_IF.toSubfield.subtype (Polynomial.eval₂ ((Subfield.inclusion hEL).comp φ) x P) = 0
    rw [h1]
    change Polynomial.eval₂ (algebraMap E_IF K)
      (L_over_E.val.toRingHom ⟨x.1, hL_sub_over_E x⟩) P = 0
    rw [← h2, ← Polynomial.aeval_def, hPx, map_zero]
  obtain ⟨B, hTB, hB⟩ := exists_isTranscendenceBasis_superset hT_indep
  let e : Fin T.card ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let tF : Fin T.card → F :=
    fun i ↦ ⟨(e i : K), hLF (hEL (IntermediateField.subset_adjoin ℚ _ (e i).2))⟩
  let tL : Fin T.card → L_IF.toSubfield :=
    fun i ↦ ⟨(e i : K), hEL (IntermediateField.subset_adjoin ℚ _ (e i).2)⟩
  let d : Fin T.card → Derivation ℤ K K := fun i ↦
    PaperLib.IsTranscendenceBasis.extendDerivation hB (0 : Derivation ℤ ℚ K)
      (fun b : B ↦ if (b : K) = (e i : K) then 1 else 0)
  have hdt (i j : Fin T.card) : d i (tF j : K) = if i = j then 1 else 0 := by
    have hval := PaperLib.IsTranscendenceBasis.extendDerivation_mem hB (0 : Derivation ℤ ℚ K)
      (fun b : B ↦ if (b : K) = (e i : K) then 1 else 0) ⟨(e j : K), hTB (e j).2⟩
    change d i (e j : K) = _; rw [hval, show ((e j : K) = (e i : K)) ↔ i = j from
      ⟨fun heq ↦ (e.injective (Subtype.ext heq)).symm, fun h ↦ h ▸ rfl⟩]; simp
  obtain ⟨E, hE_mem, hE_agree⟩ := exists_diffOpNoConst_agree_monomials F d tF hdt hD.map_one n
  let g : L_IF.toSubfield → K := fun x ↦ (D - E) ⟨x.1, hLF x.2⟩
  have hg_van (β : Fin T.card → ℕ) (hβ : ∑ i : Fin T.card, β i ≤ n) :
      g (∏ i : Fin T.card, tL i ^ β i) = 0 := by
    have hprod_eq : (⟨(∏ i : Fin T.card, tL i ^ β i).1, hLF (∏ i : Fin T.card, tL i ^ β i).2⟩ : F) =
        ∏ i : Fin T.card, tF i ^ β i := Subtype.ext (by simp [tL, tF])
    change (D - E) _ = 0; rw [hprod_eq, Pi.sub_apply, hE_agree β hβ, sub_self]
  have hE_eq : E_IF = IntermediateField.adjoin ℚ (Set.range fun i : Fin T.card ↦ (tL i : K)) :=
    congrArg (IntermediateField.adjoin ℚ) <| Set.ext fun x ↦
      ⟨fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp [tL]⟩, fun ⟨i, hi⟩ ↦ hi ▸ (e i).2⟩
  have hE_set : E ∈ diffOpNoConstSet F n := (mem_diffOpNoConstSet_iff F).mpr hE_mem
  have hg0 : g = 0 := eq_zero_of_vanish_on_monomials tL E_IF hEL hE_eq halg
    ((hD.sub ((mem_higherDerivations_iff F).mp
      (diffOpNoConstSet_subset_higherDerivations F n hE_set))).restrict hLF) hg_van
  refine ⟨E, hE_set, fun x hx ↦ ?_⟩
  have hxL : (x : K) ∈ L_IF.toSubfield :=
    IntermediateField.subset_adjoin ℚ (S' : Set K) (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
  exact (sub_eq_zero.mp (by simpa [g] using congr_fun hg0 ⟨x.1, hxL⟩)).symm

/-- `D ∈ 𝒟_n(F, K)` if and only if `D ∈ cl(𝒪_n(F, K))` and `D 1 = 0`. -/
theorem isHigherDerivation_iff_mem_pointwiseClosure_diffOpSet [CharZero K] (F : Subfield K) {n : ℕ}
    {D : F → K} :
    IsHigherDerivation F n D ↔ D ∈ pointwiseClosure (diffOpSet F n) ∧ D 1 = 0 := by
  rw [mem_pointwiseClosure_diffOpNoConstSet_iff]
  refine ⟨mem_pointwiseClosure_diffOpNoConstSet_of_isHigherDerivation F, fun hD ↦
    isHigherDerivation_of_forall_finset fun s ↦
      let ⟨E, hE, hEq⟩ := mem_pointwiseClosure_iff.mp hD s
      ⟨E, (mem_higherDerivations_iff F).mp (diffOpNoConstSet_subset_higherDerivations F n hE),
        hEq⟩⟩

/-- **Kiss–Laczkovich characterization of higher-order derivations**: for a subfield `F` of a
characteristic-zero field `K`, any `n : ℕ`, and any function `D : F → K`, the following four
statements are equivalent:
1. `D ∈ 𝒟_n(F, K)` (`IsHigherDerivation F n D`);
2. `D ∈ cl(𝒪_n(F, K))` and `D 1 = 0`;
3. `D ∈ cl(𝒪_n^{\mathrm{nc}}(F, K))` (pointwise closure of differential operators with `1 ≤ k ≤ n`);
4. `D` is additive, `D 1 = 0`, and `x ↦ D x / x` is a multiplicative generalized polynomial of
   degree at most `n` on `Fˣ`. -/
theorem kissLaczkovich_tfae [CharZero K] (F : Subfield K) (n : ℕ) (D : F → K) :
    List.TFAE
      [ IsHigherDerivation F n D,
        D ∈ pointwiseClosure (diffOpSet F n) ∧ D 1 = 0,
        D ∈ pointwiseClosure (diffOpNoConstSet F n),
        (∀ x y : F, D (x + y) = D x + D y) ∧ D 1 = 0 ∧
          IsMulGenPolyAtMost n (fun x : Fˣ ↦ D (x : F) / ((x : F) : K)) ] := by
  tfae_have 1 ↔ 2 := isHigherDerivation_iff_mem_pointwiseClosure_diffOpSet F
  tfae_have 2 ↔ 3 := mem_pointwiseClosure_diffOpNoConstSet_iff F
  tfae_have 1 ↔ 4 := isHigherDerivation_iff_isMulGenPolyAtMost F
  tfae_finish

/-! ### 6. Cubic and Quartic Characterizations of `𝒟_2(F, K)` (Gselmann–Kiss–Vincze) -/

private theorem isMultiAdditive_of_isSymmetric_zero {G S : Type*} [Add G] [Add S] {n : ℕ}
    {A : (Fin (n + 1) → G) → S} (hS : IsSymmetric (n + 1) A)
    (h0 : ∀ (x : Fin (n + 1) → G) (u v : G),
      A (Function.update x 0 (u + v)) = A (Function.update x 0 u) + A (Function.update x 0 v)) :
    IsMultiAdditive (n + 1) A := by
  intro x i u v
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i
  have hrew : ∀ w : G, Function.update x i w = (Function.update (x ∘ σ) 0 w) ∘ σ := fun w ↦ by
    ext j; by_cases hj : j = i
    · subst hj; simp [σ, Function.comp_apply]
    · have hne : σ j ≠ 0 := fun h ↦ hj (by simpa [σ] using congrArg σ h)
      simp [Function.update_of_ne hj, Function.update_of_ne hne, Function.comp_apply, σ]
  rw [hrew (u + v), hrew u, hrew v, hS σ, hS σ, hS σ]; exact h0 (x ∘ σ) u v

private def cubicSym (F : Subfield K) (a : F → K) (v : Fin 3 → F) : K :=
  a (v 0 * v 1 * v 2) -
    ((v 0 : K) * a (v 1 * v 2) + (v 1 : K) * a (v 0 * v 2) + (v 2 : K) * a (v 0 * v 1)) +
    ((v 0 : K) * (v 1 : K) * a (v 2) + (v 0 : K) * (v 2 : K) * a (v 1) +
      (v 1 : K) * (v 2 : K) * a (v 0))

private theorem cubicSym_isSymmetric (F : Subfield K) (a : F → K) :
    IsSymmetric 3 (cubicSym F a) := fun σ v ↦ by
  have heq : ∀ w : Fin 3 → F, cubicSym F a w =
      a (∏ i : Fin 3, w i) -
        ∑ i : Fin 3, (w i : K) * a (∏ j ∈ Finset.univ.erase i, w j) +
        ∑ i : Fin 3, (∏ j ∈ Finset.univ.erase i, (w j : K)) * a (w i) := fun w ↦ by
    have hprod2 : ∀ {i j : Fin 3}, i ≠ j → ∀ (g : Fin 3 → K),
        ∏ k ∈ ({i, j} : Finset (Fin 3)), g k = g i * g j := fun hij g ↦ by
      rw [Finset.prod_insert (by simp [hij]), Finset.prod_singleton]
    have hprod2F : ∀ {i j : Fin 3}, i ≠ j →
        ∏ k ∈ ({i, j} : Finset (Fin 3)), w k = w i * w j := fun hij ↦ by
      rw [Finset.prod_insert (by simp [hij]), Finset.prod_singleton]
    simp only [cubicSym, Fin.prod_univ_three, Fin.sum_univ_three,
      show (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} from by decide,
      show (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} from by decide,
      show (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} from by decide]
    rw [hprod2 (by decide), hprod2 (by decide), hprod2 (by decide),
      hprod2F (by decide), hprod2F (by decide), hprod2F (by decide)]
    ring
  rw [heq (v ∘ σ), heq v]
  simp only [Function.comp_apply, Equiv.prod_comp σ v]
  have h1 : (∑ i : Fin 3, (v (σ i) : K) * a (∏ j ∈ Finset.univ.erase i, v (σ j))) =
      ∑ i : Fin 3, (v i : K) * a (∏ j ∈ Finset.univ.erase i, v j) := by
    rw [← Equiv.sum_comp σ (fun i ↦ (v i : K) * a (∏ j ∈ Finset.univ.erase i, v j))]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg ((v (σ i) : K) * a ·) ?_
    refine Finset.prod_bij (fun j _ ↦ σ j)
      (fun j hj ↦ Finset.mem_erase.mpr
        ⟨fun h ↦ (Finset.mem_erase.mp hj).1 (σ.injective h), Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ σ.injective h)
      (fun k hk ↦ ⟨σ.symm k, Finset.mem_erase.mpr
        ⟨fun h ↦ (Finset.mem_erase.mp hk).1 (by rw [← h, σ.apply_symm_apply]),
          Finset.mem_univ _⟩, σ.apply_symm_apply k⟩)
      (fun _ _ ↦ rfl)
  have h2 : (∑ i : Fin 3, (∏ j ∈ Finset.univ.erase i, (v (σ j) : K)) * a (v (σ i))) =
      ∑ i : Fin 3, (∏ j ∈ Finset.univ.erase i, (v j : K)) * a (v i) := by
    rw [← Equiv.sum_comp σ (fun i ↦ (∏ j ∈ Finset.univ.erase i, (v j : K)) * a (v i))]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (· * a (v (σ i))) ?_
    refine Finset.prod_bij (fun j _ ↦ σ j)
      (fun j hj ↦ Finset.mem_erase.mpr
        ⟨fun h ↦ (Finset.mem_erase.mp hj).1 (σ.injective h), Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ σ.injective h)
      (fun k hk ↦ ⟨σ.symm k, Finset.mem_erase.mpr
        ⟨fun h ↦ (Finset.mem_erase.mp hk).1 (by rw [← h, σ.apply_symm_apply]),
          Finset.mem_univ _⟩, σ.apply_symm_apply k⟩)
      (fun _ _ ↦ rfl)
  rw [h1, h2]

private theorem cubicSym_isMultiAdditive (F : Subfield K) {a : F → K}
    (hadd : ∀ x y : F, a (x + y) = a x + a y) : IsMultiAdditive 3 (cubicSym F a) := by
  refine isMultiAdditive_of_isSymmetric_zero (cubicSym_isSymmetric F a) fun v u w ↦ ?_
  simp only [cubicSym, Function.update_self, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
    Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0), add_mul, mul_add, hadd, Subfield.coe_add]
  ring

private theorem diag_cubicSym (F : Subfield K) (a : F → K) (x : F) :
    diag (cubicSym F a) x = a (x ^ 3) - 3 * (x : K) * a (x ^ 2) + 3 * (x : K) ^ 2 * a x := by
  simp only [diag_apply, cubicSym]
  rw [show x * x * x = x ^ 3 from by ring, show x * x = x ^ 2 from (sq x).symm]
  ring

/-- Cubic characterization of `𝒟_2(F, K)` (Gselmann–Kiss–Vincze):
`a : F → K` is a second-order derivation if and only if `a` is additive and satisfies
`a (x ^ 3) - 3 * x * a (x ^ 2) + 3 * x ^ 2 * a x = 0` for all `x : F`. -/
theorem isHigherDerivation_two_iff_cubic [CharZero K] (F : Subfield K) {a : F → K} :
    IsHigherDerivation F 2 a ↔
      (∀ x y : F, a (x + y) = a x + a y) ∧
        ∀ x : F, a (x ^ 3) - 3 * (x : K) * a (x ^ 2) + 3 * (x : K) ^ 2 * a x = 0 := by
  constructor
  · intro ha; refine ⟨ha.map_add, fun x ↦ ?_⟩
    have h0 := congr_fun (isHigherDerivation_zero_iff.mp ((ha.leibnizDefect x).leibnizDefect x)) x
    simp only [Pi.zero_apply, leibnizDefect_apply] at h0
    rw [show x * x * x = x ^ 3 from by ring, show x * x = x ^ 2 from (sq x).symm,
      SubmonoidClass.coe_pow] at h0
    linear_combination h0
  · rintro ⟨hadd, hcub⟩
    have hinj : Function.Injective (fun s : K ↦ (3 : ℕ).factorial • s) := fun _ _ h ↦
      mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 3)) (by simpa using h)
    have hM0 : cubicSym F a = 0 :=
      eq_zero_of_diag_eq_zero (Or.inr hinj) (cubicSym_isSymmetric F a)
        (cubicSym_isMultiAdditive F hadd) (funext fun x ↦ by rw [diag_cubicSym]; exact hcub x)
    rw [isHigherDerivation_succ_iff_leibniz]
    refine ⟨hadd, fun z ↦ isHigherDerivation_succ_iff_leibniz.mpr
      ⟨fun x y ↦ by simp only [leibnizDefect_apply, add_mul, hadd, Subfield.coe_add]; ring,
        fun y ↦ isHigherDerivation_zero_iff.mpr <| funext fun x ↦ by
          have hcz := congr_fun hM0 ![x, y, z]
          simp only [Pi.zero_apply, cubicSym, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val] at hcz
          simp only [leibnizDefect_apply, Subfield.coe_mul, Pi.zero_apply]
          linear_combination hcz⟩⟩

theorem isHigherDerivation_two_of_cubic_eq [CharZero K] (F : Subfield K) {a : F → K}
    (hadd : ∀ x y : F, a (x + y) = a x + a y)
    (hcub : ∀ x : F, a (x ^ 3) - 3 * (x : K) * a (x ^ 2) + 3 * (x : K) ^ 2 * a x = 0) :
    IsHigherDerivation F 2 a :=
  (isHigherDerivation_two_iff_cubic F).mpr ⟨hadd, hcub⟩

private def quarticSym (F : Subfield K) (a : F → K) (v : Fin 4 → F) : K :=
  2 * (a (∏ i : Fin 4, v i) -
    ∑ s ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
      (∏ i ∈ s, (v i : K)) * a (∏ k ∈ Finset.univ \ s, v k) +
    2 * ∑ i : Fin 4, (∏ j ∈ Finset.univ.erase i, (v j : K)) * a (v i))

private theorem quarticSym_isSymmetric (F : Subfield K) (a : F → K) :
    IsSymmetric 4 (quarticSym F a) := fun σ v ↦ by
  simp only [quarticSym, Function.comp_apply, Equiv.prod_comp σ v]
  have h2 : (∑ s ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
      (∏ i ∈ s, (v (σ i) : K)) * a (∏ k ∈ Finset.univ \ s, v (σ k))) =
      ∑ s ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
        (∏ i ∈ s, (v i : K)) * a (∏ k ∈ Finset.univ \ s, v k) :=
    Finset.sum_bij (fun s _ ↦ s.map σ.toEmbedding)
      (fun s hs ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [Finset.card_map, (Finset.mem_powersetCard.mp hs).2]⟩)
      (fun _ _ _ _ h ↦ Finset.map_injective σ.toEmbedding h)
      (fun t ht ↦ ⟨t.map σ.symm.toEmbedding, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [Finset.card_map, (Finset.mem_powersetCard.mp ht).2]⟩, by ext x; simp⟩) (fun s _ ↦ by
        rw [Finset.prod_map, show Finset.univ \ s.map σ.toEmbedding = (Finset.univ \ s).map
          σ.toEmbedding from by ext x; simp, Finset.prod_map]; rfl)
  have h3 : (∑ i : Fin 4, (∏ j ∈ Finset.univ.erase i, (v (σ j) : K)) * a (v (σ i))) =
      ∑ i : Fin 4, (∏ j ∈ Finset.univ.erase i, (v j : K)) * a (v i) := by
    rw [← Equiv.sum_comp σ (fun i ↦ (∏ j ∈ Finset.univ.erase i, (v j : K)) * a (v i))]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (· * a (v (σ i))) ?_
    refine Finset.prod_bij (fun j _ ↦ σ j)
      (fun j hj ↦ Finset.mem_erase.mpr
        ⟨fun h ↦ (Finset.mem_erase.mp hj).1 (σ.injective h), Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ σ.injective h)
      (fun k hk ↦ ⟨σ.symm k, Finset.mem_erase.mpr
        ⟨fun h ↦ (Finset.mem_erase.mp hk).1 (by rw [← h, σ.apply_symm_apply]),
          Finset.mem_univ _⟩, σ.apply_symm_apply k⟩)
      (fun _ _ ↦ rfl)
  rw [h2, h3]

private theorem quarticSym_eval (F : Subfield K) (a : F → K) (v : Fin 4 → F) :
    quarticSym F a v = 2 * (a (v 0 * v 1 * v 2 * v 3) -
      ((v 0 : K) * (v 1 : K) * a (v 2 * v 3) + (v 0 : K) * (v 2 : K) * a (v 1 * v 3) +
        (v 0 : K) * (v 3 : K) * a (v 1 * v 2) + (v 1 : K) * (v 2 : K) * a (v 0 * v 3) +
        (v 1 : K) * (v 3 : K) * a (v 0 * v 2) + (v 2 : K) * (v 3 : K) * a (v 0 * v 1)) +
      2 * ((v 1 : K) * (v 2 : K) * (v 3 : K) * a (v 0) +
        (v 0 : K) * (v 2 : K) * (v 3 : K) * a (v 1) +
        (v 0 : K) * (v 1 : K) * (v 3 : K) * a (v 2) +
        (v 0 : K) * (v 1 : K) * (v 2 : K) * a (v 3))) := by
  have hp2 : (Finset.univ : Finset (Fin 4)).powersetCard 2 =
      {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} := by decide
  have hprod2 : ∀ {i j : Fin 4}, i ≠ j → ∀ (g : Fin 4 → K), ∏ k ∈ ({i, j} : Finset (Fin 4)), g k =
      g i * g j := fun hij g ↦ by rw [Finset.prod_insert (by simp [hij]), Finset.prod_singleton]
  have hprod2F : ∀ {i j : Fin 4}, i ≠ j → ∏ k ∈ ({i, j} : Finset (Fin 4)), v k =
      v i * v j := fun hij ↦ by rw [Finset.prod_insert (by simp [hij]), Finset.prod_singleton]
  have hprod3 : ∀ {i j k : Fin 4}, i ∉ ({j, k} : Finset (Fin 4)) → j ≠ k →
      ∏ l ∈ ({i, j, k} : Finset (Fin 4)), (v l : K) = (v i : K) * (v j : K) * (v k : K) :=
    fun hi hjk ↦ by rw [Finset.prod_insert hi, hprod2 hjk, mul_assoc]
  simp only [quarticSym, hp2, Fin.prod_univ_four, Fin.sum_univ_four]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    show (Finset.univ : Finset (Fin 4)) \ {0, 1} = {2, 3} from by decide,
    show (Finset.univ : Finset (Fin 4)) \ {0, 2} = {1, 3} from by decide,
    show (Finset.univ : Finset (Fin 4)) \ {0, 3} = {1, 2} from by decide,
    show (Finset.univ : Finset (Fin 4)) \ {1, 2} = {0, 3} from by decide,
    show (Finset.univ : Finset (Fin 4)) \ {1, 3} = {0, 2} from by decide,
    show (Finset.univ : Finset (Fin 4)) \ {2, 3} = {0, 1} from by decide,
    show (Finset.univ : Finset (Fin 4)).erase 0 = {1, 2, 3} from by decide,
    show (Finset.univ : Finset (Fin 4)).erase 1 = {0, 2, 3} from by decide,
    show (Finset.univ : Finset (Fin 4)).erase 2 = {0, 1, 3} from by decide,
    show (Finset.univ : Finset (Fin 4)).erase 3 = {0, 1, 2} from by decide,
    hprod2 (by decide), hprod2 (by decide), hprod2 (by decide), hprod2 (by decide),
    hprod2 (by decide), hprod2 (by decide), hprod2F (by decide), hprod2F (by decide),
    hprod2F (by decide), hprod2F (by decide), hprod2F (by decide), hprod2F (by decide),
    hprod3 (by decide) (by decide), hprod3 (by decide) (by decide),
    hprod3 (by decide) (by decide), hprod3 (by decide) (by decide)]
  ring

private theorem quarticSym_isMultiAdditive (F : Subfield K) {a : F → K}
    (hadd : ∀ x y : F, a (x + y) = a x + a y) : IsMultiAdditive 4 (quarticSym F a) := by
  refine isMultiAdditive_of_isSymmetric_zero (quarticSym_isSymmetric F a) fun v u w ↦ ?_
  rw [quarticSym_eval, quarticSym_eval, quarticSym_eval]
  simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0),
    Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0),
    Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0), add_mul, mul_add, hadd, Subfield.coe_add]
  ring

private theorem diag_quarticSym (F : Subfield K) (a : F → K) (x : F) :
    diag (quarticSym F a) x =
      2 * (a (x ^ 4) - 6 * (x : K) ^ 2 * a (x ^ 2) + 8 * (x : K) ^ 3 * a x) := by
  rw [diag_apply, quarticSym_eval]
  rw [show x * x * x * x = x ^ 4 from by ring, show x * x = x ^ 2 from (sq x).symm]
  ring

/-- Quartic characterization of `𝒟_2(F, K)` (Gselmann–Kiss–Vincze):
`a : F → K` is a second-order derivation if and only if `a` is additive and satisfies
`a (x ^ 4) - 6 * x ^ 2 * a (x ^ 2) + 8 * x ^ 3 * a x = 0` for all `x : F`. -/
theorem isHigherDerivation_two_iff_quartic [CharZero K] (F : Subfield K) {a : F → K} :
    IsHigherDerivation F 2 a ↔
      (∀ x y : F, a (x + y) = a x + a y) ∧
        ∀ x : F, a (x ^ 4) - 6 * (x : K) ^ 2 * a (x ^ 2) + 8 * (x : K) ^ 3 * a x = 0 := by
  constructor
  · intro ha; refine ⟨ha.map_add, fun x ↦ ?_⟩
    have hcub := ((isHigherDerivation_two_iff_cubic F).mp ha).2 x
    have h0 := congr_fun (isHigherDerivation_zero_iff.mp ((ha.leibnizDefect x).leibnizDefect x))
      (x ^ 2)
    simp only [Pi.zero_apply, leibnizDefect_apply, show x ^ 2 * x = x ^ 3 from by ring,
      show x ^ 3 * x = x ^ 4 from by ring, show x * x = x ^ 2 from (sq x).symm,
      SubmonoidClass.coe_pow] at h0
    linear_combination h0 + 2 * (x : K) * hcub
  · rintro ⟨hadd, hquart⟩
    have ha1 : a 1 = 0 := by
      have h1 := hquart 1; simp only [one_pow, OneMemClass.coe_one, mul_one] at h1
      exact (mul_eq_zero.mp (by linear_combination h1 : (3 : K) * a 1 = 0)).resolve_left
        (by norm_num)
    have hinj : Function.Injective (fun s : K ↦ (4 : ℕ).factorial • s) := fun _ _ h ↦
      mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 4)) (by simpa using h)
    have hM4 : quarticSym F a = 0 :=
      eq_zero_of_diag_eq_zero (Or.inr hinj) (quarticSym_isSymmetric F a)
        (quarticSym_isMultiAdditive F hadd) (funext fun x ↦ by
          change diag (quarticSym F a) x = 0; rw [diag_quarticSym, hquart x, mul_zero])
    refine isHigherDerivation_two_of_cubic_eq F hadd fun x ↦ ?_
    have hx := congr_fun hM4 ![x, x, x, 1]
    rw [Pi.zero_apply, quarticSym_eval] at hx
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one,
      OneMemClass.coe_one, ha1, mul_zero, add_zero] at hx
    rw [show x * x * x = x ^ 3 from by ring, show x * x = x ^ 2 from (sq x).symm] at hx
    linear_combination hx / 2

theorem isHigherDerivation_two_of_quartic_eq [CharZero K] (F : Subfield K) {a : F → K}
    (hadd : ∀ x y : F, a (x + y) = a x + a y)
    (hquart : ∀ x : F, a (x ^ 4) - 6 * (x : K) ^ 2 * a (x ^ 2) + 8 * (x : K) ^ 3 * a x = 0) :
    IsHigherDerivation F 2 a :=
  (isHigherDerivation_two_iff_quartic F).mpr ⟨hadd, hquart⟩

end KissLaczkovich

/-- Any nonzero derivation `d : Derivation ℤ ℂ ℂ` belongs to `𝒟_2(⊤, ℂ)` (and satisfies the true
cubic identity `d(x^3) - 3 x d(x^2) + 3 x^2 d(x) = 0`), yet violates the altered cubic identity
`d(x^3) - 6 x d(x^2) + 3 x^2 d(x) = 0`. -/
theorem cubic_typo_counterexample :
    ∃ (d : (⊤ : Subfield ℂ) → ℂ),
      IsHigherDerivation (⊤ : Subfield ℂ) 2 d ∧
        ∃ x : (⊤ : Subfield ℂ),
          d (x ^ 3) - 6 * (x : ℂ) * d (x ^ 2) + 3 * (x : ℂ) ^ 2 * d x ≠ 0 := by
  obtain ⟨d, hd⟩ := PaperLib.Complex.exists_ne_zero_derivation
  obtain ⟨x, hx⟩ := show ∃ x : ℂ, d x ≠ 0 by by_contra! hall; exact hd (Derivation.ext hall)
  have hx0 : x ≠ 0 := fun h0 ↦ hx (by rw [h0, map_zero])
  refine ⟨fun z ↦ d (z : ℂ),
    (restrict_derivation_isHigherDerivation_one (⊤ : Subfield ℂ) d).mono (by decide), ⟨x, trivial⟩,
    ?_⟩
  have h2 : d (x ^ 2) = 2 * x * d x := by rw [Derivation.leibniz_pow]; simp [smul_eq_mul]; ring
  have h3 : d (x ^ 3) = 3 * x ^ 2 * d x := by rw [Derivation.leibniz_pow]; simp [smul_eq_mul]; ring
  change d (x ^ 3) - 6 * x * d (x ^ 2) + 3 * x ^ 2 * d x ≠ 0
  rw [show d (x ^ 3) - 6 * x * d (x ^ 2) + 3 * x ^ 2 * d x = (-6 : ℂ) * x ^ 2 * d x by
    rw [h3, h2]; ring]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hx0)) hx

end Papers.arxiv_2403_00518
