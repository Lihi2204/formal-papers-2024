module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Liang, Jingyu Lu, Manolis C. Tsakiris,
   Lihong Zhi, "Unlabeled Sensing Using Rank-One Moment Matrix Completion", arXiv:2405.16407,
   https://arxiv.org/abs/2405.16407. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16407.SymmetricOrbits
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Separable

/-!
# Generic `n!`-Point Fibers of `δ` and `δ ∘ γ ∘ g` and Optimal Bound for `Q_n`

This file formalizes the generic covering-degree and fiber-cardinality statements of Section 2.2
(`\label{2.2}`, `\label{deta}`, and the final Remark `arxiv.tex:811-813`) of Hao Liang, Jingyu Lu,
Manolis C. Tsakiris, and Lihong Zhi, *Unlabeled Sensing Using Rank-One Moment Matrix Completion*
(`arXiv:2405.16407v1`), under standard Lean axioms:

1. **Generic covering degree `n!` of `δ` and `(δ ∘ γ ∘ g)` (`arxiv.tex:749, 773, 801, 811-813`)**:
   `delta_gamma_g_generic_fiber_card_eq_factorial` constructs a single nonzero polynomial
   `H_w ∈ K[A, w₁, ..., wₙ]` (defining a nonempty Zariski-dense principal open subset of
   `K^{m×n} × K^n`) over any algebraically closed characteristic-zero field `K` (`0 < n`,
   `n + 1 ≤ m`) such that at every `(A*, w*)` with `H_w(A*, w*) ≠ 0`:
   - the `δ`-fiber on `range fMap` and on `cl(range fMap)` is finite of exact cardinality `n!`;
   - the `n`-equation power-sum fiber `{x ∈ K^n : p₁(A* x) = w*₁, ..., pₙ(A* x) = w*ₙ}` and the
     `(δ ∘ γ ∘ g)`-fiber `(δ ∘ γ ∘ g)⁻¹(A*, w*)` are finite of exact cardinality `n!`.
2. **Optimality of Tsakiris's `n!` bound and uniqueness of the USP solution (`arxiv.tex:811-813`)**:
   `generic_usp_qn_card_eq_factorial_and_unique_usp` pulls back `H_w` along the algebraically
   independent map `(A, x) ↦ (A, p₁(Ax), ..., pₙ(Ax))` (`algebraicIndependent_A_and_psum`) and
   intersects with the `Q_{n+1}` uniqueness locus (`exists_open_locus_unique_recovery`) to obtain a
   nonzero polynomial `D_total ∈ K[A, x]` such that for every `(A*, ξ*)` with `D_total(A*, ξ*) ≠ 0`
   and every USP measurement vector `y*` (`IsUSPSolution A* y* ξ*`), the `n`-equation system `Q_n`
   has exact cardinality `n!`, while `ξ*` is the unique solution of USP (`IsUSPSolution A* y* x ↔
   x = ξ*`) and of `Q_{n+1}`.

## Main declarations

* `Papers.«arxiv-2405.16407».delta_gamma_g_generic_fiber_card_eq_factorial`: generic `n!`-point
  fibers of `δ`, `Q_n`, and `δ ∘ γ ∘ g` on a nonempty Zariski-dense principal open subset.
* `Papers.«arxiv-2405.16407».generic_usp_qn_card_eq_factorial_and_unique_usp`: generic optimality
  of the `n!` bound for `Q_n` together with uniqueness of the USP and `Q_{n+1}` solution.

## Source correspondence

* Section 2.2 (`\label{2.2}`, `\label{deta}`, and final Remark `arxiv.tex:811-813`) of
  `arxiv.tex` (`arXiv:2405.16407v1`).
-/

namespace Papers.arxiv_2405_16407

open MvPolynomial
open scoped Matrix

public section GenericFiber

private lemma finite_and_ncard_eq_of_bijOn {α β : Type*} {s : Set α} {t : Set β}
    {f : α → β} {k : ℕ} (hs_fin : s.Finite) (hs_card : s.ncard = k) (hbij : Set.BijOn f s t) :
    t.Finite ∧ t.ncard = k := by
  have hencard : t.encard = k := by
    rw [← Set.encard_congr hbij.equiv, ← hs_fin.cast_ncard_eq, hs_card]
  exact ⟨Set.finite_of_encard_eq_coe hencard,
    by rw [Set.ncard_def, hencard, ENat.toNat_natCast]⟩

private lemma principalOpen_nonempty_and_zariskiClosure_eq_univ {m n : ℕ} {K : Type*}
    [Field K] [Infinite K] {D : PolyRing m n K} (hD_ne : D ≠ 0) :
    ({p : Matrix (Fin m) (Fin n) K × (Fin n → K) |
      eval (varArrowEquiv m n K p) D ≠ 0}).Nonempty ∧
    zariskiClosure K (varArrowEquiv m n K ''
      {p : Matrix (Fin m) (Fin n) K × (Fin n → K) |
        eval (varArrowEquiv m n K p) D ≠ 0}) = Set.univ := by
  let U : Set (Matrix (Fin m) (Fin n) K × (Fin n → K)) :=
    {p | eval (varArrowEquiv m n K p) D ≠ 0}
  have hnot_all : ¬ ∀ pt : Var m n → K, eval pt D = 0 :=
    fun h ↦ hD_ne (MvPolynomial.funext h)
  push Not at hnot_all
  obtain ⟨pt₀, hpt₀⟩ := hnot_all
  refine ⟨⟨(varArrowEquiv m n K).symm pt₀, ?_⟩, ?_⟩
  · change eval (varArrowEquiv m n K ((varArrowEquiv m n K).symm pt₀)) D ≠ 0
    rwa [(varArrowEquiv m n K).apply_symm_apply]
  · ext pt
    simp only [Set.mem_univ, iff_true, mem_zariskiClosure_iff]
    intro Q hQ
    have hmul_zero : ∀ q : Var m n → K, eval q (Q * D) = 0 := by
      intro q
      rw [map_mul]
      by_cases hq : eval q D = 0
      · rw [hq, mul_zero]
      · have hmem : (varArrowEquiv m n K).symm q ∈ U := by
          change eval (varArrowEquiv m n K ((varArrowEquiv m n K).symm q)) D ≠ 0
          rwa [(varArrowEquiv m n K).apply_symm_apply]
        have hQq : eval q Q = 0 := by
          rw [← aeval_eq_eval, ← (varArrowEquiv m n K).apply_symm_apply q]
          exact hQ _ ⟨(varArrowEquiv m n K).symm q, hmem, rfl⟩
        rw [hQq, zero_mul]
    have hQ0 : Q = 0 := (mul_eq_zero.mp (MvPolynomial.funext hmul_zero)).resolve_right hD_ne
    simp [hQ0]

private noncomputable def psiHom {m n : ℕ} (K : Type*) [Field K] :
    PolyRing m n K →ₐ[K] fieldKAp m n K n where
  toFun P := ⟨algebraMap (PolyRing m n K) (FuncField m n K) (aeval (pFam m n K) P), by
    induction P using MvPolynomial.induction_on with
    | C c =>
      rw [aeval_C, ← IsScalarTower.algebraMap_apply K (PolyRing m n K) (FuncField m n K)]
      exact (fieldKAp m n K n).algebraMap_mem c
    | add u v hu hv =>
      rw [map_add, map_add]
      exact (fieldKAp m n K n).add_mem hu hv
    | mul_X u v hu =>
      rw [map_mul, map_mul]
      refine (fieldKAp m n K n).mul_mem hu ?_
      rcases v with ij | k
      · rw [aeval_X, pFam_inl]
        exact mem_fieldKAp_X_inl m n K n ij
      · rw [aeval_X, pFam_inr]
        exact mem_fieldKAp_axPowerSum m n K (Nat.succ_pos k.1) k.2⟩
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp
  commutes' c := by
    ext
    change algebraMap (PolyRing m n K) (FuncField m n K) (aeval (pFam m n K) (C c)) =
      algebraMap K (FuncField m n K) c
    rw [aeval_C, ← IsScalarTower.algebraMap_apply K (PolyRing m n K) (FuncField m n K)]

private noncomputable def psiRingHom {m n : ℕ} (K : Type*) [Field K] :
    PolyRing m n K →+* fieldKAp m n K n :=
  (psiHom K).toRingHom

private lemma psiRingHom_injective {m n : ℕ} (hnm : n ≤ m) (K : Type*) [Field K] [CharZero K] :
    Function.Injective (psiRingHom (m := m) (n := n) K) := by
  intro P Q hPQ
  have hval := congrArg Subtype.val hPQ
  have hfrac := IsFractionRing.injective (PolyRing m n K) (FuncField m n K) hval
  exact algebraicIndependent_A_and_psum hnm K hfrac

private lemma exists_mul_psiRingHom_eq {m n : ℕ} (K : Type*) [Field K]
    (z : fieldKAp m n K n) :
    ∃ num den : PolyRing m n K, den ≠ 0 ∧
      z * psiRingHom K den = psiRingHom K num := by
  let ι : PolyRing m n K →ₐ[K] FuncField m n K :=
    IsScalarTower.toAlgHom K (PolyRing m n K) (FuncField m n K)
  let S : Set (FuncField m n K) := Set.range fun v : Var m n ↦ ι (pFam m n K v)
  have hle : fieldKAp m n K n ≤ IntermediateField.adjoin K S := by
    rw [fieldKAp_def, IntermediateField.adjoin_le_iff]
    rintro y (⟨ij, rfl⟩ | ⟨k, hk1, hk2, rfl⟩)
    · refine IntermediateField.subset_adjoin K S ⟨.inl ij, ?_⟩
      change ι (pFam m n K (.inl ij)) = _
      rw [pFam_inl]
      rfl
    · refine IntermediateField.subset_adjoin K S ⟨.inr ⟨k - 1, by omega⟩, ?_⟩
      change ι (pFam m n K (.inr ⟨k - 1, by omega⟩)) = _
      rw [pFam_inr, show k - 1 + 1 = k by omega]
      rfl
  have hz_mem : z.1 ∈ IntermediateField.adjoin K S := hle z.2
  rw [IntermediateField.mem_adjoin_iff_div] at hz_mem
  obtain ⟨numL, hnumL, denL, hdenL, hdiv⟩ := hz_mem
  have hcomp : aeval (fun v : Var m n ↦ ι (pFam m n K v)) = ι.comp (aeval (pFam m n K)) := by
    apply MvPolynomial.algHom_ext
    intro v
    simp
  have hsub_range : Algebra.adjoin K S = (ι.comp (aeval (pFam m n K))).range := by
    rw [← hcomp, Algebra.adjoin_range_eq_range_aeval]
  rw [hsub_range] at hnumL hdenL
  obtain ⟨num, hnum⟩ := hnumL
  obtain ⟨den, hden⟩ := hdenL
  by_cases hden0 : denL = 0
  · refine ⟨0, 1, one_ne_zero, ?_⟩
    rw [hden0, div_zero] at hdiv
    ext
    simp [psiRingHom, hdiv]
  · have hden_ne : den ≠ 0 := by
      intro h0
      apply hden0
      rw [← hden, h0, map_zero]
    refine ⟨num, den, hden_ne, ?_⟩
    ext
    change z.1 * ι (aeval (pFam m n K) den) = ι (aeval (pFam m n K) num)
    have hnum' : ι (aeval (pFam m n K) num) = numL := hnum
    have hden' : ι (aeval (pFam m n K) den) = denL := hden
    rw [hnum', hden', hdiv, div_mul_cancel₀ _ hden0]

private lemma clear_poly_denom_abstract {R S : Type*} [CommRing R] [CommRing S] [NoZeroDivisors R]
    [Nontrivial R] (φ : R →+* S)
    (hclear : ∀ z : S, ∃ num den : R, den ≠ 0 ∧ z * φ den = φ num)
    (Q : Polynomial S) :
    ∃ (d : R) (Q_R : Polynomial R), d ≠ 0 ∧
      Polynomial.map φ Q_R = Polynomial.C (φ d) * Q := by
  classical
  choose num den hden_ne hrel using fun i : ℕ ↦ hclear (Q.coeff i)
  let s := Q.support
  let d : R := ∏ i ∈ s, den i
  have hd_ne : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hden_ne i
  let Q_R : Polynomial R :=
    ∑ i ∈ s, Polynomial.monomial i ((∏ j ∈ s.erase i, den j) * num i)
  refine ⟨d, Q_R, hd_ne, ?_⟩
  ext k
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
  change φ (Polynomial.lcoeff R k Q_R) = φ d * Q.coeff k
  dsimp only [Q_R]
  rw [map_sum, map_sum]
  by_cases hk : k ∈ s
  · rw [Finset.sum_eq_single k]
    · simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_eq_same,
        map_mul]
      have hd_split : d = (∏ j ∈ s.erase k, den j) * den k :=
        (Finset.prod_erase_mul s den hk).symm
      rw [hd_split, map_mul, mul_assoc, mul_comm (φ (den k)), hrel k]
    · intro i _ hik
      simp [Polynomial.coeff_monomial, hik]
    · intro hk_not
      exact absurd hk hk_not
  · have hQ0 : Q.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
    have hsum0 : ∑ i ∈ s,
        φ (Polynomial.lcoeff R k
          (Polynomial.monomial i ((∏ j ∈ s.erase i, den j) * num i))) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hik : i ≠ k := fun h ↦ hk (h ▸ hi)
      simp [Polynomial.coeff_monomial, hik]
    rw [hsum0, hQ0, mul_zero]

private lemma bezout_clear_denom_deriv {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (hφ : Function.Injective φ) {c d₁ d₂ : R} {P A₀ B₀ : Polynomial R} {m a b : Polynomial S}
    (hP : Polynomial.map φ P = Polynomial.C (φ c) * m)
    (hA : Polynomial.map φ A₀ = Polynomial.C (φ d₁) * a)
    (hB : Polynomial.map φ B₀ = Polynomial.C (φ d₂) * b)
    (hab : a * m + b * Polynomial.derivative m = 1) :
    (Polynomial.C d₂ * A₀) * P + (Polynomial.C d₁ * B₀) * Polynomial.derivative P =
      Polynomial.C (c * d₁ * d₂) := by
  apply Polynomial.map_injective φ hφ
  have hder : Polynomial.map φ (Polynomial.derivative P) =
      Polynomial.C (φ c) * Polynomial.derivative m := by
    rw [← Polynomial.derivative_map, hP, Polynomial.derivative_C_mul]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, map_mul, hP, hA, hB, hder]
  calc (Polynomial.C (φ d₂) * (Polynomial.C (φ d₁) * a)) * (Polynomial.C (φ c) * m) +
        (Polynomial.C (φ d₁) * (Polynomial.C (φ d₂) * b)) *
          (Polynomial.C (φ c) * Polynomial.derivative m)
    _ = (Polynomial.C (φ c) * Polynomial.C (φ d₁) * Polynomial.C (φ d₂)) *
          (a * m + b * Polynomial.derivative m) := by ring
    _ = Polynomial.C (φ c) * Polynomial.C (φ d₁) * Polynomial.C (φ d₂) := by rw [hab, mul_one]

private lemma bezout_clear_denom {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (hφ : Function.Injective φ) {c d₁ d₂ : R} {P Q A₀ B₀ : Polynomial R} {m a b : Polynomial S}
    (hP : Polynomial.map φ P = Polynomial.C (φ c) * m)
    (hA : Polynomial.map φ A₀ = Polynomial.C (φ d₁) * a)
    (hB : Polynomial.map φ B₀ = Polynomial.C (φ d₂) * b)
    (hab : a * m + b * Polynomial.map φ Q = 1) :
    (Polynomial.C d₂ * A₀) * P + (Polynomial.C (c * d₁) * B₀) * Q =
      Polynomial.C (c * d₁ * d₂) := by
  apply Polynomial.map_injective φ hφ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, map_mul, hP, hA, hB]
  calc (Polynomial.C (φ d₂) * (Polynomial.C (φ d₁) * a)) * (Polynomial.C (φ c) * m) +
        (Polynomial.C (φ c) * Polynomial.C (φ d₁) * (Polynomial.C (φ d₂) * b)) *
          Polynomial.map φ Q
    _ = (Polynomial.C (φ c) * Polynomial.C (φ d₁) * Polynomial.C (φ d₂)) *
          (a * m + b * Polynomial.map φ Q) := by ring
    _ = Polynomial.C (φ c) * Polynomial.C (φ d₁) * Polynomial.C (φ d₂) := by rw [hab, mul_one]

private lemma dvd_clear_denom {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (hφ : Function.Injective φ) {c d : R} {P Q₀ E : Polynomial R} {m q : Polynomial S}
    (hP : Polynomial.map φ P = Polynomial.C (φ c) * m)
    (hQ : Polynomial.map φ Q₀ = Polynomial.C (φ d) * q)
    (hE : Polynomial.map φ E = m * q) :
    Polynomial.C (c * d) * E = P * Q₀ := by
  apply Polynomial.map_injective φ hφ
  simp only [Polynomial.map_mul, Polynomial.map_C, map_mul, hP, hQ, hE]
  ring

private def snocCoord {m n : ℕ} {K : Type*} (pt : Var m n → K) (t : K) :
    (Fin m × Fin n) ⊕ Fin (n + 1) → K
  | .inl ij => pt (.inl ij)
  | .inr k => if h : k.1 < n then pt (.inr ⟨k.1, h⟩) else t

private noncomputable def toPolyT (m n : ℕ) (K : Type*) [CommRing K] :
    MvPolynomial ((Fin m × Fin n) ⊕ Fin (n + 1)) K →ₐ[K] Polynomial (PolyRing m n K) :=
  MvPolynomial.aeval fun s ↦
    match s with
    | .inl ij => Polynomial.C (X (.inl ij))
    | .inr k =>
      if h : k.1 < n then Polynomial.C (X (.inr ⟨k.1, h⟩))
      else Polynomial.X

private lemma eval_map_toPolyT {m n : ℕ} {K : Type*} [CommRing K]
    (pt : Var m n → K) (t : K) (Q : MvPolynomial ((Fin m × Fin n) ⊕ Fin (n + 1)) K) :
    (Polynomial.map (eval pt) (toPolyT m n K Q)).eval t = eval (snocCoord pt t) Q := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    rw [toPolyT, aeval_C, IsScalarTower.algebraMap_apply K (PolyRing m n K) _,
      Polynomial.algebraMap_eq, Polynomial.map_C, Polynomial.eval_C, eval_C]
    simp
  | add u v hu hv =>
    rw [map_add, Polynomial.map_add, Polynomial.eval_add, map_add, hu, hv]
  | mul_X u s hu =>
    rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, map_mul, hu]
    congr 1
    rw [toPolyT, aeval_X, eval_X]
    rcases s with ij | k
    · simp [snocCoord]
    · dsimp only [snocCoord]
      split_ifs with hk <;> simp

private lemma eval₂_psiRingHom_toPolyT {m n : ℕ} (K : Type*) [Field K]
    (Q : MvPolynomial ((Fin m × Fin n) ⊕ Fin (n + 1)) K) :
    (Polynomial.map (psiRingHom (m := m) (n := n) K) (toPolyT m n K Q)).eval₂
      (algebraMap (fieldKAp m n K n) (FuncField m n K))
      (algebraMap (PolyRing m n K) (FuncField m n K) (axPowerSum m n K (n + 1))) =
      algebraMap (PolyRing m n K) (FuncField m n K) (fSubstHom K Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    rw [toPolyT, aeval_C, IsScalarTower.algebraMap_apply K (PolyRing m n K) _,
      Polynomial.algebraMap_eq, Polynomial.map_C, Polynomial.eval₂_C, fSubstHom_def, aeval_C]
    change (psiHom K (algebraMap K (PolyRing m n K) c)).1 =
      algebraMap (PolyRing m n K) (FuncField m n K) (algebraMap K (PolyRing m n K) c)
    rw [(psiHom K).commutes c, ← IsScalarTower.algebraMap_apply K (PolyRing m n K) _]
    rfl
  | add u v hu hv =>
    rw [map_add, Polynomial.map_add, Polynomial.eval₂_add, map_add, map_add, hu, hv]
  | mul_X u s hu =>
    rw [map_mul, Polynomial.map_mul, Polynomial.eval₂_mul, map_mul, map_mul, hu]
    congr 1
    rw [toPolyT, aeval_X, fSubstHom_def, aeval_X]
    rcases s with ij | k
    · simp only [Polynomial.map_C, Polynomial.eval₂_C, pFamSucc_inl]
      change algebraMap (PolyRing m n K) (FuncField m n K) (aeval (pFam m n K) (X (.inl ij))) = _
      rw [aeval_X, pFam_inl]
    · rw [pFamSucc_inr]
      dsimp only
      split_ifs with hk
      · simp only [Polynomial.map_C, Polynomial.eval₂_C]
        change algebraMap (PolyRing m n K) (FuncField m n K)
          (aeval (pFam m n K) (X (.inr ⟨k.1, hk⟩))) = _
        rw [aeval_X, pFam_inr]
      · have hkn : k.1 = n := by omega
        simp [Polynomial.map_X, Polynomial.eval₂_X, hkn]

private lemma finrank_adjoin_axPowerSum_succ {m n : ℕ} (hn : 0 < n) (hmn : n + 1 ≤ m)
    (K : Type*) [Field K] [CharZero K] :
    Module.finrank (fieldKAp m n K n)
      (IntermediateField.adjoin (fieldKAp m n K n)
        ({algebraMap (PolyRing m n K) (FuncField m n K) (axPowerSum m n K (n + 1))} :
          Set (FuncField m n K))) = n.factorial := by
  let R₀ := PolyRing m n K
  let L := FuncField m n K
  let F := fieldKAp m n K n
  let θ : L := algebraMap R₀ L (axPowerSum m n K (n + 1))
  have hadj_eq : IntermediateField.adjoin F ({θ} : Set L) =
      IntermediateField.extendScalars (fieldKAp_mono m n K (Nat.le_succ n)) := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ rfl
      exact mem_fieldKAp_axPowerSum m n K (by omega) le_rfl
    · intro z hz
      change z ∈ fieldKAp m n K (n + 1) at hz
      have hsub : fieldKAp m n K (n + 1) ≤
          (IntermediateField.adjoin F ({θ} : Set L)).restrictScalars K := by
        rw [fieldKAp_def, IntermediateField.adjoin_le_iff]
        rintro y (⟨ij, rfl⟩ | ⟨k, hk1, hk2, rfl⟩)
        · exact (IntermediateField.adjoin F ({θ} : Set L)).algebraMap_mem
            ⟨algebraMap R₀ L (X (.inl ij)), mem_fieldKAp_X_inl m n K n ij⟩
        · rcases lt_or_eq_of_le hk2 with hlt | rfl
          · exact (IntermediateField.adjoin F ({θ} : Set L)).algebraMap_mem
              ⟨algebraMap R₀ L (axPowerSum m n K k),
                mem_fieldKAp_axPowerSum m n K hk1 (by omega)⟩
          · exact IntermediateField.subset_adjoin F ({θ} : Set L) rfl
      exact hsub hz
  rw [hadj_eq]
  exact finrank_fieldKAp_n_succ_eq_factorial hn hmn K

private noncomputable def birationalEqPoly {m n : ℕ} {K : Type*} [CommRing K]
    (H : MvPolynomial ((Fin m × Fin n) ⊕ Fin (n + 1)) K)
    (num : Fin n → MvPolynomial ((Fin m × Fin n) ⊕ Fin (n + 1)) K) (k : Fin (n + 1)) :
    MvPolynomial ((Fin m × Fin n) ⊕ Fin (n + 1)) K :=
  (∑ i : Fin m, (∑ j : Fin n, X (.inl (i, j)) * num j) ^ (k.1 + 1)) -
    H ^ (k.1 + 1) * X (.inr k)

private lemma fSubstHom_birationalEqPoly {m n : ℕ} {K : Type*} [CommRing K]
    {H : MvPolynomial ((Fin m × Fin n) ⊕ Fin (n + 1)) K}
    {num : Fin n → MvPolynomial ((Fin m × Fin n) ⊕ Fin (n + 1)) K}
    (hrel : ∀ j : Fin n, fSubstHom K H * X (.inr j) = fSubstHom K (num j))
    (k : Fin (n + 1)) :
    fSubstHom K (birationalEqPoly H num k) = 0 := by
  rw [birationalEqPoly]
  simp only [map_sub, map_sum, map_pow, map_mul]
  have h1 : ∀ i : Fin m,
      ∑ j : Fin n, fSubstHom K (X (.inl (i, j))) * fSubstHom K (num j) =
        fSubstHom K H * axEntry m n K i := by
    intro i
    rw [axEntry_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hx : fSubstHom K (X (.inl (i, j))) = X (.inl (i, j)) := by simp [fSubstHom_def]
    rw [hx, ← hrel j]
    ring
  simp_rw [h1, mul_pow, ← Finset.mul_sum, ← axPowerSum_def]
  have hzk : fSubstHom K (X (.inr k)) = axPowerSum m n K (k.1 + 1) := by simp [fSubstHom_def]
  rw [hzk, sub_self]

private noncomputable def liftPolyZ {m n : ℕ} {K : Type*} [CommRing K]
    (P : Polynomial (PolyRing m n K)) : MvPolynomial ((Fin m × Fin n) ⊕ Fin (n + 1)) K :=
  Polynomial.eval₂
    (MvPolynomial.rename (Sum.map id (Fin.castSucc (n := n)))).toRingHom
    (X (.inr (Fin.last n))) P

private lemma eval_liftPolyZ {m n : ℕ} {K : Type*} [CommRing K]
    (P : Polynomial (PolyRing m n K)) (pt : Var m n → K) (t : K) :
    eval (snocCoord pt t) (liftPolyZ P) = (Polynomial.map (eval pt) P).eval t := by
  rw [liftPolyZ, Polynomial.eval_map]
  induction P using Polynomial.induction_on' with
  | add u v hu hv =>
    rw [Polynomial.eval₂_add, Polynomial.eval₂_add, map_add, hu, hv]
  | monomial d r =>
    simp only [Polynomial.eval₂_monomial, map_mul, map_pow, eval_X]
    congr 1
    · have hcoord : (snocCoord pt t ∘ Sum.map id (Fin.castSucc (n := n))) = pt := by
        ext v
        rcases v with ij | k
        · rfl
        · simp [snocCoord, k.2]
      change eval (snocCoord pt t) (MvPolynomial.rename (Sum.map id Fin.castSucc) r) = eval pt r
      rw [← aeval_eq_eval, aeval_rename, hcoord, aeval_eq_eval]
    · simp [snocCoord]

private lemma algebraMap_fSubstHom_liftPolyZ {m n : ℕ} (K : Type*) [Field K]
    (q : Polynomial (PolyRing m n K)) :
    algebraMap (PolyRing m n K) (FuncField m n K) (fSubstHom K (liftPolyZ q)) =
      (Polynomial.map (psiRingHom (m := m) (n := n) K) q).eval₂
        (algebraMap (fieldKAp m n K n) (FuncField m n K))
        (algebraMap (PolyRing m n K) (FuncField m n K) (axPowerSum m n K (n + 1))) := by
  rw [liftPolyZ]
  induction q using Polynomial.induction_on' with
  | add u v hu hv =>
    rw [Polynomial.eval₂_add, Polynomial.map_add, Polynomial.eval₂_add, map_add, map_add, hu, hv]
  | monomial d r =>
    simp only [Polynomial.eval₂_monomial, map_mul, map_pow, Polynomial.map_monomial]
    congr 1
    · have hr : fSubstHom K (MvPolynomial.rename (Sum.map id (Fin.castSucc (n := n))) r) =
          aeval (pFam m n K) r := by
        induction r using MvPolynomial.induction_on with
        | C c => simp [fSubstHom_def]
        | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
        | mul_X u v hu =>
          rw [map_mul, map_mul, map_mul, hu]
          congr 1
          rw [rename_X, fSubstHom_def, aeval_X, aeval_X]
          rcases v with ij | k
          · simp [pFam_inl]
          · simp [pFam_inr]
      change algebraMap (PolyRing m n K) (FuncField m n K)
          (fSubstHom K (MvPolynomial.rename (Sum.map id (Fin.castSucc (n := n))) r)) =
        algebraMap (PolyRing m n K) (FuncField m n K) (aeval (pFam m n K) r)
      rw [hr]
    · congr 1
      rw [fSubstHom_def, aeval_X, pFamSucc_inr]
      simp

private lemma exists_abstract_eliminant_polys {R F L : Type*} [CommRing R] [NoZeroDivisors R]
    [Nontrivial R] [Field F] [CharZero F] [Field L] [Algebra F L]
    (φ : R →+* F) (hφ_inj : Function.Injective φ)
    (hclear : ∀ z : F, ∃ num den : R, den ≠ 0 ∧ z * φ den = φ num)
    {θ : L} (hθ : IsIntegral F θ) {d_deg : ℕ}
    (hdeg : Module.finrank F (IntermediateField.adjoin F ({θ} : Set L)) = d_deg)
    {H_R : Polynomial R}
    (hH_ne : (Polynomial.map φ H_R).eval₂ (algebraMap F L) θ ≠ 0)
    {ι : Type*} {E_R : ι → Polynomial R}
    (hE_zero : ∀ k : ι, (Polynomial.map φ (E_R k)).eval₂ (algebraMap F L) θ = 0) :
    ∃ (c₀ Δ_disc Δ_H : R) (d_E : ι → R)
      (P A_disc B_disc U_R V_R : Polynomial R) (Q_E : ι → Polynomial R),
      c₀ ≠ 0 ∧ Δ_disc ≠ 0 ∧ Δ_H ≠ 0 ∧ (∀ k, d_E k ≠ 0) ∧
      P.coeff d_deg = c₀ ∧
      (∀ d > d_deg, P.coeff d = 0) ∧
      (Polynomial.map φ P).eval₂ (algebraMap F L) θ = 0 ∧
      A_disc * P + B_disc * Polynomial.derivative P = Polynomial.C Δ_disc ∧
      U_R * P + V_R * H_R = Polynomial.C Δ_H ∧
      (∀ k : ι, Polynomial.C (c₀ * d_E k) * E_R k = P * Q_E k) := by
  classical
  let m_θ := minpoly F θ
  have hm_monic : m_θ.Monic := minpoly.monic hθ
  have hm_deg : m_θ.natDegree = d_deg := (IntermediateField.adjoin.finrank hθ).symm.trans hdeg
  have hm_irr : Irreducible m_θ := minpoly.irreducible hθ
  obtain ⟨a_F, b_F, hab_F⟩ := hm_irr.separable
  have hm_zero : m_θ.eval₂ (algebraMap F L) θ = 0 := by
    rw [← Polynomial.aeval_def]
    exact minpoly.aeval F θ
  have hm_not_dvd : ¬ m_θ ∣ Polynomial.map φ H_R := by
    rintro ⟨q, hq⟩
    apply hH_ne
    rw [hq, Polynomial.eval₂_mul, hm_zero, zero_mul]
  obtain ⟨u_F, v_F, huv_F⟩ := hm_irr.coprime_iff_not_dvd.mpr hm_not_dvd
  have hdvd : ∀ k : ι, m_θ ∣ Polynomial.map φ (E_R k) := fun k ↦ by
    refine minpoly.dvd F θ ?_
    rw [Polynomial.aeval_def, hE_zero k]
  choose q_F hq_F using hdvd
  obtain ⟨c₀, P, hc₀_ne, hP_map⟩ := clear_poly_denom_abstract φ hclear m_θ
  have hP_coeff_top : P.coeff d_deg = c₀ := by
    apply hφ_inj
    have hm_lead : m_θ.coeff d_deg = 1 := by
      rw [← hm_deg, ← Polynomial.leadingCoeff]
      exact hm_monic.leadingCoeff
    have hc := congrArg (fun q ↦ q.coeff d_deg) hP_map
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, hm_lead, mul_one] at hc
    exact hc
  have hP_coeff_gt : ∀ d > d_deg, P.coeff d = 0 := by
    intro d hd
    apply hφ_inj
    have hm0 : m_θ.coeff d = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (hm_deg ▸ hd)
    have hc := congrArg (fun q ↦ q.coeff d) hP_map
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, hm0, mul_zero, ← map_zero φ] at hc
    exact hc
  have hP_eval_zero : (Polynomial.map φ P).eval₂ (algebraMap F L) θ = 0 := by
    rw [hP_map, Polynomial.eval₂_mul, Polynomial.eval₂_C, hm_zero, mul_zero]
  obtain ⟨d_a, A_R, hd_a_ne, hA_map⟩ := clear_poly_denom_abstract φ hclear a_F
  obtain ⟨d_b, B_R, hd_b_ne, hB_map⟩ := clear_poly_denom_abstract φ hclear b_F
  obtain ⟨d_u, U_0, hd_u_ne, hU_map⟩ := clear_poly_denom_abstract φ hclear u_F
  obtain ⟨d_v, V_0, hd_v_ne, hV_map⟩ := clear_poly_denom_abstract φ hclear v_F
  choose d_E Q_E hd_E_ne hQ_E_map using fun k : ι ↦ clear_poly_denom_abstract φ hclear (q_F k)
  exact ⟨c₀, c₀ * d_a * d_b, c₀ * d_u * d_v, d_E, P,
    Polynomial.C d_b * A_R, Polynomial.C d_a * B_R,
    Polynomial.C d_v * U_0, Polynomial.C (c₀ * d_u) * V_0, Q_E,
    hc₀_ne, mul_ne_zero (mul_ne_zero hc₀_ne hd_a_ne) hd_b_ne,
    mul_ne_zero (mul_ne_zero hc₀_ne hd_u_ne) hd_v_ne, hd_E_ne,
    hP_coeff_top, hP_coeff_gt, hP_eval_zero,
    bezout_clear_denom_deriv φ hφ_inj hP_map hA_map hB_map hab_F,
    bezout_clear_denom φ hφ_inj hP_map hU_map hV_map huv_F,
    fun k ↦ dvd_clear_denom φ hφ_inj hP_map (hQ_E_map k) (hq_F k)⟩

private lemma exists_eliminant_polys {m n : ℕ} (hn : 0 < n) (hmn : n + 1 ≤ m)
    (K : Type*) [Field K] [CharZero K] :
    ∃ (H : MvPolynomial ((Fin m × Fin n) ⊕ Fin (n + 1)) K)
      (num : Fin n → MvPolynomial ((Fin m × Fin n) ⊕ Fin (n + 1)) K)
      (c₀ Δ_disc Δ_H : PolyRing m n K)
      (d_E : Fin (n + 1) → PolyRing m n K)
      (P A_disc B_disc U_R V_R : Polynomial (PolyRing m n K))
      (Q_E : Fin (n + 1) → Polynomial (PolyRing m n K)),
      c₀ ≠ 0 ∧ Δ_disc ≠ 0 ∧ Δ_H ≠ 0 ∧ (∀ k, d_E k ≠ 0) ∧
      P.coeff n.factorial = c₀ ∧
      (∀ d > n.factorial, P.coeff d = 0) ∧
      (∀ j : Fin n, fSubstHom K H * X (.inr j) = fSubstHom K (num j)) ∧
      fSubstHom K (liftPolyZ P) = 0 ∧
      A_disc * P + B_disc * Polynomial.derivative P = Polynomial.C Δ_disc ∧
      U_R * P + V_R * toPolyT m n K H = Polynomial.C Δ_H ∧
      (∀ k : Fin (n + 1),
        Polynomial.C (c₀ * d_E k) * toPolyT m n K (birationalEqPoly H num k) = P * Q_E k) := by
  have hnm : n ≤ m := by omega
  have _ : CharZero (fieldKAp m n K n) :=
    (RingHom.charZero_iff (algebraMap K (fieldKAp m n K n)).injective).mp ‹_›
  have _ : FiniteDimensional (fieldKAp m n K n) (FuncField m n K) :=
    finiteDimensional_fieldKAp_n hnm K
  have hθ_int : IsIntegral (fieldKAp m n K n)
      (algebraMap (PolyRing m n K) (FuncField m n K) (axPowerSum m n K (n + 1))) :=
    Algebra.IsIntegral.isIntegral _
  obtain ⟨H, num, hfH_ne, hrel, _, _, _⟩ := fMap_birational_open_locus hn hmn K
  have hH_eval_ne :
      (Polynomial.map (psiRingHom K) (toPolyT m n K H)).eval₂
        (algebraMap (fieldKAp m n K n) (FuncField m n K))
        (algebraMap (PolyRing m n K) (FuncField m n K) (axPowerSum m n K (n + 1))) ≠ 0 := by
    rw [eval₂_psiRingHom_toPolyT K H]
    intro h0
    exact hfH_ne (IsFractionRing.injective (PolyRing m n K) (FuncField m n K) (by rwa [map_zero]))
  have hE_eval_zero : ∀ k : Fin (n + 1),
      (Polynomial.map (psiRingHom K) (toPolyT m n K (birationalEqPoly H num k))).eval₂
        (algebraMap (fieldKAp m n K n) (FuncField m n K))
        (algebraMap (PolyRing m n K) (FuncField m n K) (axPowerSum m n K (n + 1))) = 0 := fun k ↦ by
    rw [eval₂_psiRingHom_toPolyT K, fSubstHom_birationalEqPoly hrel k, map_zero]
  obtain ⟨c₀, Δ_disc, Δ_H, d_E, P, A_disc, B_disc, U_R, V_R, Q_E,
    hc₀_ne, hΔ_disc_ne, hΔ_H_ne, hd_E_ne, hP_coeff_top, hP_coeff_gt, hP_eval_zero,
    hbezout_disc, hbezout_H, hdiv_E⟩ :=
    exists_abstract_eliminant_polys (psiRingHom K) (psiRingHom_injective hnm K)
      (exists_mul_psiRingHom_eq K) hθ_int (finrank_adjoin_axPowerSum_succ hn hmn K)
      hH_eval_ne hE_eval_zero
  have hPz_subst : fSubstHom K (liftPolyZ P) = 0 := by
    apply IsFractionRing.injective (PolyRing m n K) (FuncField m n K)
    rw [map_zero, algebraMap_fSubstHom_liftPolyZ K P, hP_eval_zero]
  exact ⟨H, num, c₀, Δ_disc, Δ_H, d_E, P, A_disc, B_disc, U_R, V_R, Q_E,
    hc₀_ne, hΔ_disc_ne, hΔ_H_ne, hd_E_ne, hP_coeff_top, hP_coeff_gt, hrel, hPz_subst,
    hbezout_disc, hbezout_H, hdiv_E⟩

private lemma exists_eliminant_and_bezout {m n : ℕ} (hn : 0 < n) (hmn : n + 1 ≤ m)
    (K : Type*) [Field K] [CharZero K] :
    ∃ (H : MvPolynomial ((Fin m × Fin n) ⊕ Fin (n + 1)) K)
      (num : Fin n → MvPolynomial ((Fin m × Fin n) ⊕ Fin (n + 1)) K)
      (P : Polynomial (PolyRing m n K))
      (P_z : MvPolynomial ((Fin m × Fin n) ⊕ Fin (n + 1)) K)
      (H_w : PolyRing m n K),
      H_w ≠ 0 ∧
      (∀ j : Fin n, fSubstHom K H * X (.inr j) = fSubstHom K (num j)) ∧
      fSubstHom K P_z = 0 ∧
      (∀ (pt : Var m n → K) (t : K),
        eval (snocCoord pt t) P_z = (Polynomial.map (eval pt) P).eval t) ∧
      ∀ (A : Matrix (Fin m) (Fin n) K) (w : Fin n → K),
        eval (varArrowEquiv m n K (A, w)) H_w ≠ 0 →
        let pt : Var m n → K := varArrowEquiv m n K (A, w)
        let P_pt : Polynomial K := Polynomial.map (eval pt) P
        P_pt.natDegree = n.factorial ∧ P_pt ≠ 0 ∧ P_pt.Separable ∧
        ∀ t : K, P_pt.eval t = 0 →
          eval (snocCoord pt t) H ≠ 0 ∧
          ∀ k : Fin (n + 1),
            ∑ i : Fin m,
              (A *ᵥ fun j ↦ eval (snocCoord pt t) (num j) / eval (snocCoord pt t) H) i ^
                (k.1 + 1) = snocCoord pt t (.inr k) := by
  obtain ⟨H, num, c₀, Δ_disc, Δ_H, d_E, P, A_disc, B_disc, U_R, V_R, Q_E,
    hc₀_ne, hΔ_disc_ne, hΔ_H_ne, hd_E_ne, hP_coeff_top, hP_coeff_gt, hrel, hPz_subst,
    hbezout_disc, hbezout_H, hdiv_E⟩ := exists_eliminant_polys hn hmn K
  let H_w : PolyRing m n K := c₀ * Δ_disc * Δ_H * ∏ k : Fin (n + 1), d_E k
  have hHw_ne : H_w ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hc₀_ne hΔ_disc_ne) hΔ_H_ne)
      (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hd_E_ne k)
  refine ⟨H, num, P, liftPolyZ P, H_w, hHw_ne, hrel, hPz_subst, eval_liftPolyZ P,
    fun A w hHw_pt ↦ ?_⟩
  let pt : Var m n → K := varArrowEquiv m n K (A, w)
  have hHw_pt' : eval pt H_w ≠ 0 := hHw_pt
  have hc₀_pt : eval pt c₀ ≠ 0 := fun h ↦ hHw_pt' (by simp [H_w, h])
  have hdisc_pt : eval pt Δ_disc ≠ 0 := fun h ↦ hHw_pt' (by simp [H_w, h])
  have hΔH_pt : eval pt Δ_H ≠ 0 := fun h ↦ hHw_pt' (by simp [H_w, h])
  have hdE_pt : ∀ k : Fin (n + 1), eval pt (d_E k) ≠ 0 := fun k hk ↦ hHw_pt' (by
    dsimp only [H_w]
    rw [map_mul, map_prod, Finset.prod_eq_zero (Finset.mem_univ k) hk, mul_zero])
  let P_pt : Polynomial K := Polynomial.map (eval pt) P
  have hP_pt_deg : P_pt.natDegree = n.factorial := by
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro d hd
      rw [Polynomial.coeff_map, hP_coeff_gt d hd, map_zero]
    · rw [Polynomial.coeff_map, hP_coeff_top]
      exact hc₀_pt
  have hP_pt_ne : P_pt ≠ 0 := by
    intro h0
    apply hc₀_pt
    rw [← hP_coeff_top, ← Polynomial.coeff_map (eval pt)]
    change P_pt.coeff n.factorial = 0
    rw [h0, Polynomial.coeff_zero]
  have hP_pt_sep : P_pt.Separable := by
    have hbez := congrArg (Polynomial.map (eval pt)) hbezout_disc
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
      ← Polynomial.derivative_map] at hbez
    refine ⟨Polynomial.C (eval pt Δ_disc)⁻¹ * Polynomial.map (eval pt) A_disc,
      Polynomial.C (eval pt Δ_disc)⁻¹ * Polynomial.map (eval pt) B_disc, ?_⟩
    calc (Polynomial.C (eval pt Δ_disc)⁻¹ * Polynomial.map (eval pt) A_disc) * P_pt +
          (Polynomial.C (eval pt Δ_disc)⁻¹ * Polynomial.map (eval pt) B_disc) *
            Polynomial.derivative P_pt
      _ = Polynomial.C (eval pt Δ_disc)⁻¹ *
            (Polynomial.map (eval pt) A_disc * P_pt +
              Polynomial.map (eval pt) B_disc * Polynomial.derivative P_pt) := by ring
      _ = Polynomial.C (eval pt Δ_disc)⁻¹ * Polynomial.C (eval pt Δ_disc) := by rw [hbez]
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hdisc_pt, map_one]
  refine ⟨hP_pt_deg, hP_pt_ne, hP_pt_sep, fun t ht_root ↦ ?_⟩
  have hH_ne : eval (snocCoord pt t) H ≠ 0 := by
    intro hH0
    have hbez := congrArg (fun q ↦ (Polynomial.map (eval pt) q).eval t) hbezout_H
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C] at hbez
    have hP0 : (Polynomial.map (eval pt) P).eval t = 0 := ht_root
    rw [hP0, eval_map_toPolyT pt t H, hH0, mul_zero, mul_zero, add_zero] at hbez
    exact hΔH_pt hbez.symm
  refine ⟨hH_ne, fun k ↦ ?_⟩
  have hdiv := congrArg (fun q ↦ (Polynomial.map (eval pt) q).eval t) (hdiv_E k)
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C] at hdiv
  have hP0 : (Polynomial.map (eval pt) P).eval t = 0 := ht_root
  rw [hP0, zero_mul, eval_map_toPolyT pt t (birationalEqPoly H num k)] at hdiv
  have hc_ne : eval pt (c₀ * d_E k) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero hc₀_pt (hdE_pt k)
  have heq0 : eval (snocCoord pt t) (birationalEqPoly H num k) = 0 :=
    (mul_eq_zero.mp hdiv).resolve_left hc_ne
  rw [birationalEqPoly] at heq0
  simp only [map_sub, map_sum, map_pow, map_mul, eval_X, sub_eq_zero] at heq0
  let v : Fin n → K := fun j ↦ eval (snocCoord pt t) (num j) / eval (snocCoord pt t) H
  have hnum_eq : ∀ i : Fin m,
      ∑ j : Fin n, snocCoord pt t (.inl (i, j)) * eval (snocCoord pt t) (num j) =
        eval (snocCoord pt t) H * (A *ᵥ v) i := by
    intro i
    have hterm : ∀ j : Fin n,
        snocCoord pt t (.inl (i, j)) * eval (snocCoord pt t) (num j) =
          eval (snocCoord pt t) H * (A i j * v j) := by
      intro j
      have hsnoc : snocCoord pt t (.inl (i, j)) = A i j := by simp [snocCoord, pt]
      have hv : eval (snocCoord pt t) H * v j = eval (snocCoord pt t) (num j) :=
        mul_div_cancel₀ _ hH_ne
      rw [hsnoc, ← mul_assoc, mul_comm (eval (snocCoord pt t) H) (A i j), mul_assoc, hv]
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
  simp_rw [hnum_eq, mul_pow, ← Finset.mul_sum] at heq0
  exact mul_left_cancel₀ (pow_ne_zero (k.1 + 1) hH_ne) heq0

/-- Over an algebraically closed characteristic-zero field `K` (`0 < n`, `n + 1 ≤ m`), there
exists a nonzero polynomial `H_w ∈ K[A, w₁, ..., wₙ]` (defining a nonempty Zariski-dense open
subset of `K^{m×n} × K^n`) such that for every `(A*, w*)` with `H_w(A*, w*) ≠ 0`:
1. the `δ`-fiber on `range fMap` and on `cl(range fMap)` is finite of exact cardinality `n!`;
2. the power-sum fiber `{x ∈ K^n : ∀ k : Fin n, p_{k+1}(A* x) = w* k}` and the
   `(δ ∘ γ ∘ g)`-fiber `{p : deltaMap (gammaMap hmn (gMap p)) = (A*, w*)}` are finite of exact
   cardinality `n!`. -/
theorem delta_gamma_g_generic_fiber_card_eq_factorial {m n : ℕ} (hn : 0 < n) (hmn : n + 1 ≤ m)
    (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    ∃ H_w : PolyRing m n K, H_w ≠ 0 ∧
      let U_w : Set (Matrix (Fin m) (Fin n) K × (Fin n → K)) :=
        {p | eval (varArrowEquiv m n K p) H_w ≠ 0}
      let fU : Matrix (Fin m) (Fin n) K × (Fin n → K) →
          Matrix (Fin m) (Fin n) K × (Fin (n + 1) → K) := fun p ↦ fMap p.1 p.2
      U_w.Nonempty ∧
      zariskiClosure K (varArrowEquiv m n K '' U_w) = Set.univ ∧
      ∀ (A : Matrix (Fin m) (Fin n) K) (w : Fin n → K),
        (A, w) ∈ U_w →
        ({q ∈ Set.range fU | deltaMap q = (A, w)}).Finite ∧
        ({q ∈ Set.range fU | deltaMap q = (A, w)}).ncard = n.factorial ∧
        ({q | succArrowEquiv m n K q ∈ zariskiClosure K (succArrowEquiv m n K '' Set.range fU) ∧
          deltaMap q = (A, w)}).Finite ∧
        ({q | succArrowEquiv m n K q ∈ zariskiClosure K (succArrowEquiv m n K '' Set.range fU) ∧
          deltaMap q = (A, w)}).ncard = n.factorial ∧
        ({x : Fin n → K | ∀ k : Fin n, ∑ i : Fin m, (A *ᵥ x) i ^ (k.1 + 1) = w k}).Finite ∧
        ({x : Fin n → K | ∀ k : Fin n, ∑ i : Fin m, (A *ᵥ x) i ^ (k.1 + 1) = w k}).ncard =
          n.factorial ∧
        ({p : Matrix (Fin m) (Fin n) K × (Fin n → K) |
          deltaMap (gammaMap hmn (gMap p)) = (A, w)}).Finite ∧
        ({p : Matrix (Fin m) (Fin n) K × (Fin n → K) |
          deltaMap (gammaMap hmn (gMap p)) = (A, w)}).ncard = n.factorial := by
  classical
  have _ : Infinite K := CharZero.infinite K
  obtain ⟨H, num, P, P_z, H_w, hHw_ne, hrel, hPz_subst, hPz_eval, hspec⟩ :=
    exists_eliminant_and_bezout hn hmn K
  refine ⟨H_w, hHw_ne, ?_⟩
  intro U_w fU
  obtain ⟨hUw_ne, hUw_dense⟩ := principalOpen_nonempty_and_zariskiClosure_eq_univ hHw_ne
  refine ⟨hUw_ne, hUw_dense, fun A w hAw ↦ ?_⟩
  let pt : Var m n → K := varArrowEquiv m n K (A, w)
  let P_pt : Polynomial K := Polynomial.map (eval pt) P
  obtain ⟨hP_pt_deg, hP_pt_ne, hP_pt_sep, hroot_spec⟩ := hspec A w hAw
  let R_set : Set K := P_pt.rootSet K
  have hR_fin : R_set.Finite := Set.toFinite R_set
  have hR_card : R_set.ncard = n.factorial := by
    rw [← Set.fintypeCard_eq_ncard R_set]
    have hsp : (P_pt.map (algebraMap K K)).Splits := by
      rw [Algebra.algebraMap_self, Polynomial.map_id]
      exact IsAlgClosed.splits P_pt
    exact (Polynomial.card_rootSet_eq_natDegree hP_pt_sep hsp).trans hP_pt_deg
  have hmem_R : ∀ t : K, t ∈ R_set ↔ P_pt.eval t = 0 := by
    intro t
    dsimp only [R_set]
    rw [Polynomial.mem_rootSet_of_ne hP_pt_ne, Polynomial.aeval_def,
      Polynomial.eval₂_eq_eval_map, Algebra.algebraMap_self, Polynomial.map_id]
  let xOf : K → Fin n → K := fun t j ↦
    eval (snocCoord pt t) (num j) / eval (snocCoord pt t) H
  have hH_t_ne : ∀ t ∈ R_set, eval (snocCoord pt t) H ≠ 0 :=
    fun t ht ↦ (hroot_spec t ((hmem_R t).mp ht)).1
  have hxOf_psum : ∀ t ∈ R_set, ∀ k : Fin (n + 1),
      ∑ i : Fin m, (A *ᵥ xOf t) i ^ (k.1 + 1) = snocCoord pt t (.inr k) :=
    fun t ht k ↦ (hroot_spec t ((hmem_R t).mp ht)).2 k
  have hxOf_w : ∀ t ∈ R_set, ∀ k : Fin n,
      ∑ i : Fin m, (A *ᵥ xOf t) i ^ (k.1 + 1) = w k := by
    intro t ht k
    simpa [snocCoord, pt, k.2] using hxOf_psum t ht (Fin.castSucc k)
  have hxOf_last : ∀ t ∈ R_set, ∑ i : Fin m, (A *ᵥ xOf t) i ^ (n + 1) = t := by
    intro t ht
    simpa [snocCoord] using hxOf_psum t ht (Fin.last n)
  let fibX : Set (Fin n → K) :=
    {x : Fin n → K | ∀ k : Fin n, ∑ i : Fin m, (A *ᵥ x) i ^ (k.1 + 1) = w k}
  have hbij_X : Set.BijOn xOf R_set fibX := by
    refine ⟨fun t ht ↦ hxOf_w t ht, ?_, ?_⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      rw [← hxOf_last t₁ ht₁, ← hxOf_last t₂ ht₂, heq]
    · intro x hx
      let t := ∑ i : Fin m, (A *ᵥ x) i ^ (n + 1)
      have hsnoc_eq : snocCoord pt t =
          Sum.elim (fun ij : Fin m × Fin n ↦ A ij.1 ij.2)
            (fun k : Fin (n + 1) ↦ ∑ i : Fin m, (A *ᵥ x) i ^ (k.1 + 1)) := by
        ext s
        rcases s with ij | k
        · simp [snocCoord, pt]
        · dsimp only [snocCoord, Sum.elim_inr]
          split_ifs with hk
          · simpa [pt] using (hx ⟨k.1, hk⟩).symm
          · have hkn : k.1 = n := by omega
            simp [t, hkn]
      have ht_R : t ∈ R_set := by
        rw [hmem_R, ← hPz_eval pt t, hsnoc_eq, ← eval_fSubstHom A x P_z, hPz_subst, map_zero]
      refine ⟨t, ht_R, funext fun j ↦ ?_⟩
      have hrel_x := congrArg (eval (Sum.elim (fun ij : Fin m × Fin n ↦ A ij.1 ij.2) x)) (hrel j)
      simp only [map_mul, eval_X, Sum.elim_inr] at hrel_x
      rw [eval_fSubstHom, eval_fSubstHom, ← hsnoc_eq] at hrel_x
      dsimp only [xOf]
      exact (div_eq_iff (hH_t_ne t ht_R)).mpr (by rw [mul_comm]; exact hrel_x.symm)
  obtain ⟨hfibX_fin, hfibX_card⟩ := finite_and_ncard_eq_of_bijOn hR_fin hR_card hbij_X
  let fibDGG : Set (Matrix (Fin m) (Fin n) K × (Fin n → K)) :=
    {p | deltaMap (gammaMap hmn (gMap p)) = (A, w)}
  have hbij_DGG : Set.BijOn (fun x : Fin n → K ↦ (A, x)) fibX fibDGG := by
    refine ⟨?_, fun x₁ _ x₂ _ h ↦ (Prod.mk.inj h).2, ?_⟩
    · intro x hx
      simp only [fibDGG, Set.mem_ofPred_eq, deltaMap_gammaMap_gMap]
      exact Prod.ext rfl (funext hx)
    · rintro ⟨A', x⟩ hp
      simp only [fibDGG, Set.mem_ofPred_eq, deltaMap_gammaMap_gMap] at hp
      obtain ⟨rfl, hw_eq⟩ := Prod.mk.inj hp
      exact ⟨x, fun k ↦ congrFun hw_eq k, rfl⟩
  obtain ⟨hfibDGG_fin, hfibDGG_card⟩ :=
    finite_and_ncard_eq_of_bijOn hfibX_fin hfibX_card hbij_DGG
  let qOf : K → Matrix (Fin m) (Fin n) K × (Fin (n + 1) → K) := fun t ↦
    (A, fun k ↦ if h : k.1 < n then w ⟨k.1, h⟩ else t)
  let fibDelta : Set (Matrix (Fin m) (Fin n) K × (Fin (n + 1) → K)) :=
    {q ∈ Set.range fU | deltaMap q = (A, w)}
  let fibDeltaCl : Set (Matrix (Fin m) (Fin n) K × (Fin (n + 1) → K)) :=
    {q | succArrowEquiv m n K q ∈ zariskiClosure K (succArrowEquiv m n K '' Set.range fU) ∧
      deltaMap q = (A, w)}
  have hqOf_mem_fU : ∀ t ∈ R_set, qOf t ∈ fibDelta := by
    intro t ht
    refine ⟨⟨(A, xOf t), ?_⟩, ?_⟩
    · dsimp only [fU, qOf]
      rw [fMap_apply]
      refine Prod.ext rfl (funext fun k ↦ ?_)
      dsimp only
      rw [hxOf_psum t ht k]
      dsimp only [snocCoord]
      split_ifs with hk
      · simp [pt]
      · rfl
    · rw [deltaMap_apply]
      refine Prod.ext rfl (funext fun k ↦ ?_)
      simp [qOf, k.2]
  have hfibDelta_sub : fibDelta ⊆ fibDeltaCl := by
    rintro q ⟨hq_range, hq_delta⟩
    exact ⟨(zariskiClosure K).le_closure _ ⟨q, hq_range, rfl⟩, hq_delta⟩
  have hfibCl_sub : ∀ q ∈ fibDeltaCl, ∃ t ∈ R_set, qOf t = q := by
    rintro ⟨A', z⟩ ⟨hq_cl, hq_delta⟩
    rw [deltaMap_apply] at hq_delta
    obtain ⟨hA', hw_eq⟩ := Prod.mk.inj hq_delta
    dsimp only at hA' hw_eq
    rw [hA'] at hq_cl ⊢
    have hz_first : ∀ k : Fin n, z (Fin.castSucc k) = w k := fun k ↦ congrFun hw_eq k
    let t := z (Fin.last n)
    have hq_eq : (A, z) = qOf t := by
      refine Prod.ext rfl (funext fun k ↦ ?_)
      dsimp only [qOf]
      split_ifs with hk
      · have hk' : Fin.castSucc ⟨k.1, hk⟩ = k := Fin.ext rfl
        rw [← hz_first ⟨k.1, hk⟩, hk']
      · have hklast : k = Fin.last n := Fin.ext (by simp; omega)
        rw [hklast]
    have hcoord : succArrowEquiv m n K (A, z) = snocCoord pt t := by
      rw [hq_eq]
      ext s
      rcases s with ij | k
      · simp [qOf, snocCoord, pt]
      · rw [succArrowEquiv_apply_inr]
        dsimp only [qOf, snocCoord]
        split_ifs with hk <;> simp [pt]
    have hPz_vanish : ∀ v ∈ succArrowEquiv m n K '' Set.range fU, aeval v P_z = 0 := by
      rintro _ ⟨_, ⟨⟨B, x⟩, rfl⟩, rfl⟩
      rw [aeval_eq_eval]
      have heq_coord : succArrowEquiv m n K (fU (B, x)) =
          Sum.elim (fun ij : Fin m × Fin n ↦ B ij.1 ij.2)
            (fun k : Fin (n + 1) ↦ ∑ i : Fin m, (B *ᵥ x) i ^ (k.1 + 1)) := by
        ext s; rcases s with _ | _ <;> simp [fU]
      rw [heq_coord, ← eval_fSubstHom B x P_z, hPz_subst, map_zero]
    have hev0 : aeval (succArrowEquiv m n K (A, z)) P_z = 0 :=
      mem_zariskiClosure_iff.mp hq_cl P_z hPz_vanish
    rw [aeval_eq_eval, hcoord, hPz_eval pt t] at hev0
    exact ⟨t, (hmem_R t).mpr hev0, hq_eq.symm⟩
  have hDelta_eq_Cl : fibDelta = fibDeltaCl := by
    refine le_antisymm hfibDelta_sub fun q hq ↦ ?_
    obtain ⟨t, ht, rfl⟩ := hfibCl_sub q hq
    exact hqOf_mem_fU t ht
  have hbij_Delta : Set.BijOn qOf R_set fibDelta := by
    refine ⟨hqOf_mem_fU, ?_, fun q hq ↦ hfibCl_sub q (hfibDelta_sub hq)⟩
    intro t₁ _ t₂ _ heq
    have hz := congrFun (congrArg Prod.snd heq) (Fin.last n)
    simpa [qOf] using hz
  obtain ⟨hfibDelta_fin, hfibDelta_card⟩ :=
    finite_and_ncard_eq_of_bijOn hR_fin hR_card hbij_Delta
  have hfibDeltaCl_fin : fibDeltaCl.Finite := hDelta_eq_Cl ▸ hfibDelta_fin
  have hfibDeltaCl_card : fibDeltaCl.ncard = n.factorial := hDelta_eq_Cl ▸ hfibDelta_card
  exact ⟨hfibDelta_fin, hfibDelta_card, hfibDeltaCl_fin, hfibDeltaCl_card,
    hfibX_fin, hfibX_card, hfibDGG_fin, hfibDGG_card⟩

/-- Optimality of Tsakiris's `n!` bound and unique USP solution:
for `0 < n` and `n + 1 ≤ m` over an algebraically closed characteristic-zero field `K`, there
exists a nonzero polynomial `D_total ∈ K[A, x]` (defining a nonempty Zariski-dense open subset of
`K^{m×n} × K^n`) such that for every `(A*, ξ*)` with `D_total(A*, ξ*) ≠ 0` and every USP sample
vector `y*` (`IsUSPSolution A* y* ξ*`):
1. the `n`-equation power-sum system `Q_n` (`IsPowerSumSolution A* y* n`) is finite of exact
   cardinality `n!`;
2. among those `n!` solutions of `Q_n`, `ξ*` is the unique solution of USP
   (`∀ x, IsUSPSolution A* y* x ↔ x = ξ*`) and of `Q_{n+1}` (`IsPowerSumSolution A* y* (n + 1)`). -/
theorem generic_usp_qn_card_eq_factorial_and_unique_usp {m n : ℕ} (hn : 0 < n) (hmn : n + 1 ≤ m)
    (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    ∃ D_total : PolyRing m n K, D_total ≠ 0 ∧
      let U : Set (Matrix (Fin m) (Fin n) K × (Fin n → K)) :=
        {p | eval (varArrowEquiv m n K p) D_total ≠ 0}
      U.Nonempty ∧
      zariskiClosure K (varArrowEquiv m n K '' U) = Set.univ ∧
      ∀ (A : Matrix (Fin m) (Fin n) K) (y : Fin m → K) (ξ : Fin n → K),
        IsUSPSolution A y ξ →
        (A, ξ) ∈ U →
        ({x : Fin n → K | IsPowerSumSolution A y n x}).Finite ∧
        ({x : Fin n → K | IsPowerSumSolution A y n x}).ncard = n.factorial ∧
        (∀ x : Fin n → K, IsUSPSolution A y x ↔ x = ξ) ∧
        (∀ x : Fin n → K, IsPowerSumSolution A y (n + 1) x ↔ x = ξ) := by
  have hnm : n ≤ m := by omega
  have _ : Infinite K := CharZero.infinite K
  obtain ⟨D, hD_ne, hD_uniq⟩ := exists_open_locus_unique_recovery hn hmn K
  obtain ⟨H_w, hHw_ne, _, _, hHw_fiber⟩ := delta_gamma_g_generic_fiber_card_eq_factorial hn hmn K
  let pullHw : PolyRing m n K := aeval (pFam m n K) H_w
  have hpull_ne : pullHw ≠ 0 := fun h0 ↦
    hHw_ne (algebraicIndependent_A_and_psum hnm K (h0.trans (map_zero _).symm))
  let D_total : PolyRing m n K := D * pullHw
  have hDtot_ne : D_total ≠ 0 := mul_ne_zero hD_ne hpull_ne
  refine ⟨D_total, hDtot_ne, ?_⟩
  intro U
  obtain ⟨hU_ne, hU_dense⟩ := principalOpen_nonempty_and_zariskiClosure_eq_univ hDtot_ne
  refine ⟨hU_ne, hU_dense, fun A y ξ husp hU_mem ↦ ?_⟩
  have hD_eval : eval (Sum.elim (fun p : Fin m × Fin n ↦ A p.1 p.2) ξ) D ≠ 0 := by
    intro h0
    apply hU_mem
    dsimp only [D_total]
    rw [map_mul]
    have hcoord : varArrowEquiv m n K (A, ξ) =
        Sum.elim (fun p : Fin m × Fin n ↦ A p.1 p.2) ξ := by
      ext s; rcases s with _ | _ <;> simp
    rw [hcoord, h0, zero_mul]
  have hpull_eval : eval (varArrowEquiv m n K (A, ξ)) pullHw ≠ 0 := by
    intro h0
    apply hU_mem
    dsimp only [D_total]
    rw [map_mul, h0, mul_zero]
  let w : Fin n → K := fun k ↦ ∑ i : Fin m, y i ^ (k.1 + 1)
  have hw_eq : w = fun k : Fin n ↦ ∑ i : Fin m, (A *ᵥ ξ) i ^ (k.1 + 1) := by
    ext k
    have hξ_sol := (isPowerSumSolution_iff A y n ξ).mp (isPowerSumSolution_of_isUSPSolution husp n)
    exact (hξ_sol (k.1 + 1) (Nat.succ_pos k.1) k.2).symm
  have hHw_eval : eval (varArrowEquiv m n K (A, w)) H_w ≠ 0 := by
    have hev_eq : eval (varArrowEquiv m n K (A, ξ)) pullHw =
        eval (varArrowEquiv m n K (A, w)) H_w := by
      rw [← aeval_eq_eval, ← aeval_eq_eval]
      refine (aeval_bind₁ (varArrowEquiv m n K (A, ξ)) (pFam m n K) H_w).trans ?_
      have hcoord : (fun v ↦ aeval (varArrowEquiv m n K (A, ξ)) (pFam m n K v)) =
          varArrowEquiv m n K (A, w) := by
        ext v
        rcases v with ij | k
        · rw [pFam_inl, aeval_X, varArrowEquiv_apply_inl, varArrowEquiv_apply_inl]
        · rw [pFam_inr, axPowerSum_def, varArrowEquiv_apply_inr, hw_eq]
          simp only [map_sum, map_pow]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 1
          rw [axEntry_def]
          simp [Matrix.mulVec, dotProduct]
      rw [hcoord]
    rwa [← hev_eq]
  obtain ⟨_, _, _, _, hfib_fin, hfib_card, _, _⟩ := hHw_fiber A w hHw_eval
  have hset_eq : {x : Fin n → K | IsPowerSumSolution A y n x} =
      {x : Fin n → K | ∀ k : Fin n, ∑ i : Fin m, (A *ᵥ x) i ^ (k.1 + 1) = w k} := by
    ext x
    simp only [Set.mem_ofPred_eq, isPowerSumSolution_iff, w]
    constructor
    · intro hx k
      exact hx (k.1 + 1) (Nat.succ_pos k.1) k.2
    · intro hx k hk1 hk2
      simpa [show k - 1 + 1 = k by omega] using hx ⟨k - 1, by omega⟩
  rw [hset_eq]
  have hQn1 := hD_uniq A y ξ husp hD_eval
  have husp_uniq : ∀ x : Fin n → K, IsUSPSolution A y x ↔ x = ξ := by
    intro x
    refine ⟨fun hx ↦ (hQn1 x).mp (isPowerSumSolution_of_isUSPSolution hx (n + 1)), ?_⟩
    rintro rfl
    exact husp
  exact ⟨hfib_fin, hfib_card, husp_uniq, hQn1⟩

end GenericFiber

end Papers.arxiv_2405_16407
