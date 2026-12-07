module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khoa D. Nguyen, Anwesh Ray, "Counting
   rational maps on $\mathbb{P}^1$ with prescribed local conditions", arXiv:2408.15648 (v5,
   arXiv:2408.15648v3), https://arxiv.org/abs/2408.15648,
   DOI: https://doi.org/10.1007/s40993-026-00703-8. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2408_15648.RationalMapModels
import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ProjectiveHypersurface.SchwartzZippel
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Variable Elimination and Finite-Field Common-Zero Bounds for Coprime Integer Polynomials

Formalizes Gauss-lemma variable elimination and prime-factor coefficient covers for integer
multivariate polynomials that are coprime over `ℚ`, and deduces the uniform codimension-`2` upper
bound `O(p^{m - 2})` on their common zeros in `𝔽_p^m` (`m ≥ 2`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_15648.isRelPrime_of_irreducible_of_totalDegree_lt`: if `f_ℚ` is irreducible,
  `g ≠ 0`, and `g.totalDegree < f.totalDegree`, then `f_ℚ` and `g_ℚ` are `IsRelPrime`.
* `Papers.arxiv_2408_15648.elim_var_zero_of_isRelPrime`: eliminates `X 0` from coprime integer
  polynomials `f, g ∈ ℤ[X_0, …, X_n]`, producing `A * f + B * g = rename Fin.succ H` (`H ≠ 0`) and
  a finite cover of common `X 0`-coefficient zeros by coprime pairs in `n` variables.
* `Papers.arxiv_2408_15648.card_common_zeros_of_isRelPrime`,
  `Papers.arxiv_2408_15648.fintypeCard_common_zeros_of_isRelPrime`,
  `Papers.arxiv_2408_15648.natCard_common_zeros_of_isRelPrime`: uniform `≤ C * p ^ (m - 2)` bound
  on common `𝔽_p`-zeros for `m ≥ 2` and all primes `p`.

## Source correspondence

* `arXiv:2408.15648v3`, Section 4.3 (`v5_Submitted.tex:843-859`):
  codimension-`2` bound `# {P ∈ 𝔽_p^{2d+2} : 𝔯(P) = 𝔰(P) = 0} ≤ γ₁ p^{2d}` for coprime polynomials.
-/

@[expose] public section

namespace Papers.arxiv_2408_15648

open scoped Polynomial nonZeroDivisors

/-! ### 1. Basic degree and denominator-clearing helpers -/

private lemma totalDegree_map_int_rat {σ : Type*} (p : MvPolynomial σ ℤ) :
    (p.map (Int.castRingHom ℚ)).totalDegree = p.totalDegree := by
  have hsupp : (p.map (Int.castRingHom ℚ)).support = p.support := by
    ext s
    simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
  simp only [MvPolynomial.totalDegree, hsupp]

/-- If `f ∈ ℤ[X_i]` is irreducible over `ℚ` and `g ∈ ℤ[X_i]` is nonzero of strictly smaller total
degree, then `f` and `g` are relatively prime in `ℚ[X_i]` (`v5_Submitted.tex:848-849`). -/
theorem isRelPrime_of_irreducible_of_totalDegree_lt {σ : Type*} {f g : MvPolynomial σ ℤ}
    (hf : Irreducible (f.map (Int.castRingHom ℚ))) (hg0 : g ≠ 0)
    (hdeg : g.totalDegree < f.totalDegree) :
    IsRelPrime (f.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ)) := by
  have hgQ0 : g.map (Int.castRingHom ℚ) ≠ 0 := by
    intro h0
    apply hg0
    exact MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
      (h0.trans (map_zero _).symm)
  intro d hdf hdg
  rcases hdf with ⟨q₁, hfq₁⟩
  rcases hf.isUnit_or_isUnit hfq₁ with hd | hq₁
  · exact hd
  · exfalso
    rcases hq₁ with ⟨u, rfl⟩
    have hfd : f.map (Int.castRingHom ℚ) ∣ d :=
      ⟨↑u⁻¹, by rw [hfq₁, mul_assoc]; simp⟩
    rcases hfd.trans hdg with ⟨q₂, hgq₂⟩
    have hq₂0 : q₂ ≠ 0 := fun h0 ↦ hgQ0 (by rw [hgq₂, h0, mul_zero])
    have hmul_deg := MvPolynomial.totalDegree_mul_of_isDomain hf.ne_zero hq₂0
    rw [← hgq₂, totalDegree_map_int_rat, totalDegree_map_int_rat] at hmul_deg
    omega

private lemma exists_int_mvPoly_eq_natCast_mul {σ : Type*} (P : MvPolynomial σ ℚ) :
    ∃ (M : ℕ) (P₀ : MvPolynomial σ ℤ),
      0 < M ∧ P₀.map (Int.castRingHom ℚ) = (M : MvPolynomial σ ℚ) * P := by
  classical
  let M : ℕ := ∏ s ∈ P.support, (P.coeff s).den
  have hM : 0 < M := Finset.prod_pos fun s _ ↦ (P.coeff s).den_pos
  let P₀ : MvPolynomial σ ℤ :=
    ∑ s ∈ P.support, MvPolynomial.monomial s ((P.coeff s).num * ((M / (P.coeff s).den : ℕ) : ℤ))
  refine ⟨M, P₀, hM, ?_⟩
  ext s
  rw [MvPolynomial.coeff_map, show (M : MvPolynomial σ ℚ) = MvPolynomial.C (M : ℚ) from
    (map_natCast MvPolynomial.C M).symm, MvPolynomial.coeff_C_mul]
  dsimp only [P₀]
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hs : s ∈ P.support
  · rw [Finset.sum_eq_single s (fun t _ hts ↦ by simp [hts])
      (fun hns ↦ absurd hs hns)]
    simp only [↓reduceIte, eq_intCast]
    have hdvd : (P.coeff s).den ∣ M := Finset.dvd_prod_of_mem _ hs
    have hM_eq : (M : ℚ) = ((P.coeff s).den : ℚ) * ((M / (P.coeff s).den : ℕ) : ℚ) := by
      exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
    have hden_ne : ((P.coeff s).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (P.coeff s).den_nz
    push_cast
    calc ((P.coeff s).num : ℚ) * ((M / (P.coeff s).den : ℕ) : ℚ)
        = (((P.coeff s).num : ℚ) / ((P.coeff s).den : ℚ)) *
            (((P.coeff s).den : ℚ) * ((M / (P.coeff s).den : ℕ) : ℚ)) := by
          field_simp [hden_ne]
      _ = P.coeff s * (M : ℚ) := by rw [Rat.num_div_den, ← hM_eq]
      _ = (M : ℚ) * P.coeff s := mul_comm _ _
  · rw [Finset.sum_eq_zero fun t ht ↦ by
      have hts : t ≠ s := fun h ↦ hs (h ▸ ht)
      simp [hts],
      MvPolynomial.notMem_support_iff.mp hs, mul_zero, map_zero]

private lemma finSuccEquiv_map_hom {A B : Type*} [CommSemiring A] [CommSemiring B] (n : ℕ)
    (φ : A →+* B) (f : MvPolynomial (Fin (n + 1)) A) :
    (MvPolynomial.finSuccEquiv A n f).map (MvPolynomial.map φ) =
      MvPolynomial.finSuccEquiv B n (f.map φ) := by
  ext i m
  rw [Polynomial.coeff_map, MvPolynomial.coeff_map, MvPolynomial.finSuccEquiv_coeff_coeff,
    MvPolynomial.finSuccEquiv_coeff_coeff, MvPolynomial.coeff_map]

private lemma finSuccEquiv_rename_succ {A : Type*} [CommSemiring A] (n : ℕ)
    (H : MvPolynomial (Fin n) A) :
    MvPolynomial.finSuccEquiv A n (MvPolynomial.rename Fin.succ H) = Polynomial.C H := by
  induction H using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.rename_C, MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C,
      RingHom.comp_apply]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, Polynomial.C_add]
  | mul_X p j hp =>
    rw [map_mul, MvPolynomial.rename_X, map_mul, hp, MvPolynomial.finSuccEquiv_X_succ,
      Polynomial.C_mul]

private lemma eq_rename_succ_of_natDegree_eq_zero {A : Type*} [CommSemiring A] {n : ℕ}
    {f : MvPolynomial (Fin (n + 1)) A}
    (hdeg : (MvPolynomial.finSuccEquiv A n f).natDegree = 0) :
    f = MvPolynomial.rename Fin.succ ((MvPolynomial.finSuccEquiv A n f).coeff 0) := by
  apply (MvPolynomial.finSuccEquiv A n).injective
  rw [finSuccEquiv_rename_succ]
  exact Polynomial.eq_C_of_natDegree_eq_zero hdeg

/-- Evaluates `f ∈ ℤ[X_0, …, X_n]` at `Fin.cons y Q` via `finSuccEquiv ℤ n f`. -/
theorem eval₂_cons_eq_eval_map_finSuccEquiv {K : Type*} [CommSemiring K] {n : ℕ}
    (φ : ℤ →+* K) (y : K) (Q : Fin n → K) (f : MvPolynomial (Fin (n + 1)) ℤ) :
    MvPolynomial.eval₂ φ (Fin.cons y Q) f =
      Polynomial.eval y ((MvPolynomial.finSuccEquiv ℤ n f).map (MvPolynomial.eval₂Hom φ Q)) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.eval₂_C, MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C,
      RingHom.comp_apply, Polynomial.map_C, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C,
      Polynomial.eval_C]
  | add p q hp hq =>
    rw [MvPolynomial.eval₂_add, hp, hq, map_add, Polynomial.map_add, Polynomial.eval_add]
  | mul_X p i hp =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, hp, map_mul, Polynomial.map_mul,
      Polynomial.eval_mul]
    congr 1
    refine Fin.cases ?_ ?_ i
    · rw [Fin.cons_zero, MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X, Polynomial.eval_X]
    · intro j
      rw [Fin.cons_succ, MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C, Polynomial.eval_C,
        MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]

/-! ### 2. Gauss-lemma variable elimination and prime-factor coefficient cover -/

private lemma exists_clear_denom_poly {R K : Type*} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (P : K[X]) :
    ∃ (S : R) (P₁ : R[X]),
      S ≠ 0 ∧ P₁.map (algebraMap R K) = Polynomial.C (algebraMap R K S) * P := by
  classical
  let s : ℕ → R⁰ := fun i ↦ (IsLocalization.sec R⁰ (P.coeff i)).2
  let S_sub : R⁰ := ∏ i ∈ Finset.range (P.natDegree + 1), s i
  let P₁ : R[X] := ∑ i ∈ Finset.range (P.natDegree + 1),
    Polynomial.C ((IsLocalization.sec R⁰ (P.coeff i)).1 *
      ↑(∏ j ∈ (Finset.range (P.natDegree + 1)).erase i, s j)) * Polynomial.X ^ i
  refine ⟨(S_sub : R), P₁, mem_nonZeroDivisors_iff_ne_zero.mp S_sub.2, ?_⟩
  ext k
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
  dsimp only [P₁]
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, map_sum]
  by_cases hk : k ∈ Finset.range (P.natDegree + 1)
  · rw [Finset.sum_eq_single k (fun i _ hik ↦ by simp [hik.symm])
      (fun hnk ↦ absurd hk hnk)]
    simp only [↓reduceIte, map_mul]
    have hS : (S_sub : R) = (s k : R) * ↑(∏ j ∈ (Finset.range (P.natDegree + 1)).erase k, s j) := by
      dsimp only [S_sub]
      exact_mod_cast (Finset.mul_prod_erase _ s hk).symm
    have hsec : algebraMap R K (IsLocalization.sec R⁰ (P.coeff k)).1 =
        algebraMap R K (s k : R) * P.coeff k := IsLocalization.sec_spec' (M := R⁰) (P.coeff k)
    rw [hsec, hS, map_mul]
    ring
  · rw [Finset.sum_eq_zero fun i hi ↦ by
      have hik : k ≠ i := fun h ↦ hk (h ▸ hi)
      simp [hik]]
    have hgt : P.natDegree < k := by
      rw [Finset.mem_range, not_lt] at hk
      omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero]

private lemma polynomial_dvd_of_dvd_coeffs {R : Type*} [CommSemiring R] {u : R} {F : R[X]}
    (h : ∀ k ≤ F.natDegree, u ∣ F.coeff k) : Polynomial.C u ∣ F := by
  classical
  have hsum : F =
      ∑ k ∈ Finset.range (F.natDegree + 1), Polynomial.C (F.coeff k) * Polynomial.X ^ k :=
    Polynomial.as_sum_range_C_mul_X_pow F
  rw [hsum]
  refine Finset.dvd_sum fun k hk ↦ ?_
  have hle : k ≤ F.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rcases h k hle with ⟨q, hq⟩
  refine ⟨Polynomial.C q * Polynomial.X ^ k, ?_⟩
  rw [hq, Polynomial.C_mul, mul_assoc]

/-- Variable elimination and common-coefficient cover for coprime integer polynomials
`f, g ∈ ℤ[X_0, …, X_n]`: either both are independent of `X 0` and remain coprime in `n` variables,
or eliminating `X 0` yields `A * f + B * g = rename Fin.succ H` (`H ≠ 0`) together with a finite
family of `ℚ`-coprime pairs `(u, w)` in `n` variables covering common zeros of all
`X 0`-coefficients away from a single positive integer `M_bad`. -/
theorem elim_var_zero_of_isRelPrime {n : ℕ} {f g : MvPolynomial (Fin (n + 1)) ℤ}
    (hcop : IsRelPrime (f.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ))) :
    (∃ f₀ g₀ : MvPolynomial (Fin n) ℤ,
      f = MvPolynomial.rename Fin.succ f₀ ∧
      g = MvPolynomial.rename Fin.succ g₀ ∧
      IsRelPrime (f₀.map (Int.castRingHom ℚ)) (g₀.map (Int.castRingHom ℚ))) ∨
    ((0 < (MvPolynomial.finSuccEquiv ℤ n f).natDegree ∨
        0 < (MvPolynomial.finSuccEquiv ℤ n g).natDegree) ∧
      (∃ (A B : MvPolynomial (Fin (n + 1)) ℤ) (H : MvPolynomial (Fin n) ℤ),
        H ≠ 0 ∧ A * f + B * g = MvPolynomial.rename Fin.succ H) ∧
      ∃ (M_bad : ℕ) (pairs : List (MvPolynomial (Fin n) ℤ × MvPolynomial (Fin n) ℤ)),
        0 < M_bad ∧
        (∀ uw ∈ pairs,
          IsRelPrime (uw.1.map (Int.castRingHom ℚ)) (uw.2.map (Int.castRingHom ℚ))) ∧
        ∀ {L : Type*} [CommRing L] [IsDomain L] (φ : ℤ →+* L) (Q : Fin n → L),
          φ M_bad ≠ 0 →
          (MvPolynomial.finSuccEquiv ℤ n f).map (MvPolynomial.eval₂Hom φ Q) = 0 →
          (MvPolynomial.finSuccEquiv ℤ n g).map (MvPolynomial.eval₂Hom φ Q) = 0 →
          ∃ uw ∈ pairs, MvPolynomial.eval₂ φ Q uw.1 = 0 ∧ MvPolynomial.eval₂ φ Q uw.2 = 0) := by
  classical
  let φℚ := Int.castRingHom ℚ
  let Fℤ := MvPolynomial.finSuccEquiv ℤ n f
  let Gℤ := MvPolynomial.finSuccEquiv ℤ n g
  let eℚ := MvPolynomial.finSuccEquiv ℚ n
  let F : (MvPolynomial (Fin n) ℚ)[X] := eℚ (f.map φℚ)
  let G : (MvPolynomial (Fin n) ℚ)[X] := eℚ (g.map φℚ)
  have hF_eq : F = Fℤ.map (MvPolynomial.map φℚ) := (finSuccEquiv_map_hom n φℚ f).symm
  have hG_eq : G = Gℤ.map (MvPolynomial.map φℚ) := (finSuccEquiv_map_hom n φℚ g).symm
  have hinj_mvℚ : Function.Injective (MvPolynomial.map φℚ :
      MvPolynomial (Fin n) ℤ →+* MvPolynomial (Fin n) ℚ) :=
    MvPolynomial.map_injective φℚ Int.cast_injective
  have hcop_FG : IsRelPrime F G := by
    intro d hdF hdG
    rcases hdF with ⟨q₁, hq₁⟩
    rcases hdG with ⟨q₂, hq₂⟩
    have hd_symm : IsUnit (eℚ.symm d) := by
      refine hcop ⟨eℚ.symm q₁, ?_⟩ ⟨eℚ.symm q₂, ?_⟩
      · rw [← map_mul]; exact eℚ.injective (by dsimp only [F, φℚ] at hq₁ ⊢; rw [hq₁]; simp)
      · rw [← map_mul]; exact eℚ.injective (by dsimp only [G, φℚ] at hq₂ ⊢; rw [hq₂]; simp)
    simpa using hd_symm.map eℚ.toRingEquiv.toRingHom
  by_cases hdeg0 : Fℤ.natDegree = 0 ∧ Gℤ.natDegree = 0
  · left
    refine ⟨Fℤ.coeff 0, Gℤ.coeff 0, eq_rename_succ_of_natDegree_eq_zero hdeg0.1,
      eq_rename_succ_of_natDegree_eq_zero hdeg0.2, ?_⟩
    have hFC : F = Polynomial.C ((Fℤ.coeff 0).map φℚ) := by
      rw [hF_eq]
      conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0.1]
      rw [Polynomial.map_C]
    have hGC : G = Polynomial.C ((Gℤ.coeff 0).map φℚ) := by
      rw [hG_eq]
      conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0.2]
      rw [Polynomial.map_C]
    intro d hdf₀ hdg₀
    rcases hdf₀ with ⟨qf, hqf⟩
    rcases hdg₀ with ⟨qg, hqg⟩
    have hdC : IsUnit (Polynomial.C d) := hcop_FG
      (hFC ▸ ⟨Polynomial.C qf, by rw [hqf, Polynomial.C_mul]⟩)
      (hGC ▸ ⟨Polynomial.C qg, by rw [hqg, Polynomial.C_mul]⟩)
    exact Polynomial.isUnit_C.mp hdC
  · right
    have hpos : 0 < Fℤ.natDegree ∨ 0 < Gℤ.natDegree := by omega
    refine ⟨hpos, ?_, ?_⟩
    · -- Part A: Bézout elimination in FractionRing (MvPolynomial (Fin n) ℚ)[X]
      let R := MvPolynomial (Fin n) ℚ
      let K := FractionRing R
      let ι := algebraMap R K
      have hinj_ι : Function.Injective ι := IsFractionRing.injective R K
      let _ : NormalizedGCDMonoid R := Classical.arbitrary (NormalizedGCDMonoid R)
      let F_K : K[X] := F.map ι
      let G_K : K[X] := G.map ι
      have hFG_ne : F ≠ 0 ∨ G ≠ 0 := by
        rcases hpos with h1 | h2
        · left
          rw [hF_eq, Polynomial.map_ne_zero_iff hinj_mvℚ]
          exact Polynomial.ne_zero_of_natDegree_gt h1
        · right
          rw [hG_eq, Polynomial.map_ne_zero_iff hinj_mvℚ]
          exact Polynomial.ne_zero_of_natDegree_gt h2
      have hFGK_ne : F_K ≠ 0 ∨ G_K ≠ 0 :=
        hFG_ne.imp (Polynomial.map_ne_zero_iff hinj_ι).mpr (Polynomial.map_ne_zero_iff hinj_ι).mpr
      let D_K : K[X] := EuclideanDomain.gcd F_K G_K
      have hDK_ne : D_K ≠ 0 := fun h0 ↦ by
        rcases EuclideanDomain.gcd_eq_zero_iff.mp h0 with ⟨hF0, hG0⟩
        rcases hFGK_ne with h1 | h2 <;> contradiction
      have hDK_unit : IsUnit D_K := by
        by_contra hnu
        obtain ⟨S, D₁, hS_ne, hD₁_eq⟩ := exists_clear_denom_poly (R := R) (K := K) D_K
        have hιS_ne : ι S ≠ 0 := fun h0 ↦ hS_ne (hinj_ι (h0.trans (map_zero ι).symm))
        have hD₁_ne : D₁ ≠ 0 := fun h0 ↦ by
          rw [h0, Polynomial.map_zero] at hD₁_eq
          exact mul_ne_zero (Polynomial.C_ne_zero.mpr hιS_ne) hDK_ne hD₁_eq.symm
        let D₀ : R[X] := D₁.primPart
        have hD₀_prim : D₀.IsPrimitive := Polynomial.isPrimitive_primPart D₁
        have hD₁_fac : D₁ = Polynomial.C D₁.content * D₀ := Polynomial.eq_C_content_mul_primPart D₁
        have hcont_ne : D₁.content ≠ 0 := fun h0 ↦ hD₁_ne (by rw [hD₁_fac, h0, map_zero, zero_mul])
        have hιcont_ne : ι D₁.content ≠ 0 :=
          fun h0 ↦ hcont_ne (hinj_ι (h0.trans (map_zero ι).symm))
        have hD₀_map : D₀.map ι = Polynomial.C ((ι D₁.content)⁻¹ * ι S) * D_K := by
          have hmap := congr_arg (Polynomial.map ι) hD₁_fac
          rw [hD₁_eq, Polynomial.map_mul, Polynomial.map_C] at hmap
          calc D₀.map ι
              = Polynomial.C (ι D₁.content)⁻¹ *
                  (Polynomial.C (ι D₁.content) * D₀.map ι) := by
                rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hιcont_ne, map_one, one_mul]
            _ = Polynomial.C (ι D₁.content)⁻¹ * (Polynomial.C (ι S) * D_K) := by rw [← hmap]
            _ = Polynomial.C ((ι D₁.content)⁻¹ * ι S) * D_K := by
                rw [← mul_assoc, Polynomial.C_mul]
        have hu_scalar : IsUnit (Polynomial.C ((ι D₁.content)⁻¹ * ι S) : K[X]) :=
          Polynomial.isUnit_C.mpr (IsUnit.mk0 _ (mul_ne_zero (inv_ne_zero hιcont_ne) hιS_ne))
        have hdvd_FK : D₀.map ι ∣ F_K := by
          rw [hD₀_map]
          exact hu_scalar.mul_left_dvd.mpr (EuclideanDomain.gcd_dvd_left F_K G_K)
        have hdvd_GK : D₀.map ι ∣ G_K := by
          rw [hD₀_map]
          exact hu_scalar.mul_left_dvd.mpr (EuclideanDomain.gcd_dvd_right F_K G_K)
        have hdvd_F : D₀ ∣ F := hD₀_prim.dvd_of_fraction_map_dvd_fraction_map hdvd_FK
        have hdvd_G : D₀ ∣ G := hD₀_prim.dvd_of_fraction_map_dvd_fraction_map hdvd_GK
        have hD₀_unit : IsUnit (D₀.map ι) := (hcop_FG hdvd_F hdvd_G).map (Polynomial.mapRingHom ι)
        rw [hD₀_map] at hD₀_unit
        rcases hu_scalar with ⟨u_sc, hu_sc⟩
        rw [← hu_sc] at hD₀_unit
        exact hnu ((IsUnit.mul_iff.mp hD₀_unit).2)
      rcases hDK_unit with ⟨uD, huD⟩
      have hbez_K : (↑uD⁻¹ * EuclideanDomain.gcdA F_K G_K) * F_K +
          (↑uD⁻¹ * EuclideanDomain.gcdB F_K G_K) * G_K = 1 := by
        have h := EuclideanDomain.gcd_eq_gcd_ab F_K G_K
        change D_K = _ at h
        rw [← huD] at h
        calc (↑uD⁻¹ * EuclideanDomain.gcdA F_K G_K) * F_K +
              (↑uD⁻¹ * EuclideanDomain.gcdB F_K G_K) * G_K
            = ↑uD⁻¹ *
                (F_K * EuclideanDomain.gcdA F_K G_K + G_K * EuclideanDomain.gcdB F_K G_K) := by
              ring
          _ = ↑uD⁻¹ * ↑uD := by rw [← h]
          _ = 1 := Units.inv_mul uD
      obtain ⟨S_U, U_R, hSU_ne, hUR_eq⟩ :=
        exists_clear_denom_poly (R := R) (K := K) (↑uD⁻¹ * EuclideanDomain.gcdA F_K G_K)
      obtain ⟨S_V, V_R, hSV_ne, hVR_eq⟩ :=
        exists_clear_denom_poly (R := R) (K := K) (↑uD⁻¹ * EuclideanDomain.gcdB F_K G_K)
      let H_R : R := S_U * S_V
      have hHR_ne : H_R ≠ 0 := mul_ne_zero hSU_ne hSV_ne
      have hbez_R : (Polynomial.C S_V * U_R) * F + (Polynomial.C S_U * V_R) * G =
          Polynomial.C H_R := by
        apply Polynomial.map_injective ι hinj_ι
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C]
        dsimp only [ι] at *
        rw [hUR_eq, hVR_eq]
        change (Polynomial.C (algebraMap R K S_V) *
              (Polynomial.C (algebraMap R K S_U) * (↑uD⁻¹ * EuclideanDomain.gcdA F_K G_K))) * F_K +
            (Polynomial.C (algebraMap R K S_U) *
              (Polynomial.C (algebraMap R K S_V) * (↑uD⁻¹ * EuclideanDomain.gcdB F_K G_K))) * G_K =
          Polynomial.C (algebraMap R K H_R)
        calc (Polynomial.C (algebraMap R K S_V) *
                (Polynomial.C (algebraMap R K S_U) *
                  (↑uD⁻¹ * EuclideanDomain.gcdA F_K G_K))) * F_K +
              (Polynomial.C (algebraMap R K S_U) *
                (Polynomial.C (algebraMap R K S_V) *
                  (↑uD⁻¹ * EuclideanDomain.gcdB F_K G_K))) * G_K
            = Polynomial.C (algebraMap R K S_U * algebraMap R K S_V) *
                ((↑uD⁻¹ * EuclideanDomain.gcdA F_K G_K) * F_K +
                  (↑uD⁻¹ * EuclideanDomain.gcdB F_K G_K) * G_K) := by
              rw [Polynomial.C_mul]; ring
          _ = Polynomial.C (algebraMap R K H_R) := by rw [hbez_K, mul_one, ← map_mul]
      let A_ℚ : MvPolynomial (Fin (n + 1)) ℚ := eℚ.symm (Polynomial.C S_V * U_R)
      let B_ℚ : MvPolynomial (Fin (n + 1)) ℚ := eℚ.symm (Polynomial.C S_U * V_R)
      have hbez_ℚ : A_ℚ * f.map φℚ + B_ℚ * g.map φℚ = MvPolynomial.rename Fin.succ H_R := by
        apply eℚ.injective
        rw [map_add, map_mul, map_mul, eℚ.apply_symm_apply, eℚ.apply_symm_apply,
          finSuccEquiv_rename_succ]
        exact hbez_R
      obtain ⟨M_A, A₀, hMA, hA₀⟩ := exists_int_mvPoly_eq_natCast_mul A_ℚ
      obtain ⟨M_B, B₀, hMB, hB₀⟩ := exists_int_mvPoly_eq_natCast_mul B_ℚ
      obtain ⟨M_H, H₀, hMH, hH₀⟩ := exists_int_mvPoly_eq_natCast_mul H_R
      let A : MvPolynomial (Fin (n + 1)) ℤ := ((M_B * M_H : ℕ) : MvPolynomial (Fin (n + 1)) ℤ) * A₀
      let B : MvPolynomial (Fin (n + 1)) ℤ := ((M_A * M_H : ℕ) : MvPolynomial (Fin (n + 1)) ℤ) * B₀
      let H : MvPolynomial (Fin n) ℤ := ((M_A * M_B : ℕ) : MvPolynomial (Fin n) ℤ) * H₀
      have hH_map : H.map φℚ = ((M_A * M_B * M_H : ℕ) : MvPolynomial (Fin n) ℚ) * H_R := by
        dsimp only [H, φℚ]
        rw [map_mul, map_natCast, hH₀]
        push_cast
        ring
      have hH_ne : H ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hH_map
        have hM_ne : ((M_A * M_B * M_H : ℕ) : MvPolynomial (Fin n) ℚ) ≠ 0 := by
          rw [← map_natCast MvPolynomial.C, ne_eq, MvPolynomial.C_eq_zero, Nat.cast_eq_zero]
          exact Nat.ne_of_gt (Nat.mul_pos (Nat.mul_pos hMA hMB) hMH)
        exact mul_ne_zero hM_ne hHR_ne hH_map.symm
      refine ⟨A, B, H, hH_ne, ?_⟩
      apply MvPolynomial.map_injective φℚ Int.cast_injective
      have hren_map : (MvPolynomial.rename Fin.succ H).map φℚ =
          MvPolynomial.rename Fin.succ (H.map φℚ) := MvPolynomial.map_rename φℚ Fin.succ H
      rw [map_add, map_mul, map_mul, hren_map, hH_map]
      dsimp only [A, B, φℚ] at hbez_ℚ ⊢
      rw [map_mul, map_mul, map_natCast, map_natCast, hA₀, hB₀]
      have hren_mul : MvPolynomial.rename Fin.succ
          (((M_A * M_B * M_H : ℕ) : MvPolynomial (Fin n) ℚ) * H_R) =
          ((M_A * M_B * M_H : ℕ) : MvPolynomial (Fin (n + 1)) ℚ) *
            MvPolynomial.rename Fin.succ H_R := by
        rw [map_mul, map_natCast]
      rw [hren_mul, ← hbez_ℚ]
      push_cast
      ring
    · -- Part B: Prime-factor cover of common zeros of all X 0-coefficients
      let R := MvPolynomial (Fin n) ℚ
      let coeffList : List (MvPolynomial (Fin n) ℤ) :=
        (List.range (Fℤ.natDegree + 1)).map (fun k ↦ Fℤ.coeff k) ++
          (List.range (Gℤ.natDegree + 1)).map (fun k ↦ Gℤ.coeff k)
      have hex_c₀ : ∃ c₀ ∈ coeffList, c₀ ≠ 0 := by
        rcases hpos with h1 | h2
        · refine ⟨Fℤ.leadingCoeff, List.mem_append_left _ ?_,
            Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_natDegree_gt h1)⟩
          exact List.mem_map.mpr ⟨Fℤ.natDegree, List.mem_range.mpr (Nat.lt_succ_self _), rfl⟩
        · refine ⟨Gℤ.leadingCoeff, List.mem_append_right _ ?_,
            Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_natDegree_gt h2)⟩
          exact List.mem_map.mpr ⟨Gℤ.natDegree, List.mem_range.mpr (Nat.lt_succ_self _), rfl⟩
      obtain ⟨c₀, hc₀_mem, hc₀_ne⟩ := hex_c₀
      have hc₀Q_ne : c₀.map φℚ ≠ 0 :=
        fun h0 ↦ hc₀_ne (hinj_mvℚ (h0.trans (map_zero _).symm))
      let facs : List R := (UniqueFactorizationMonoid.factors (c₀.map φℚ)).toList
      have hfacs_assoc : Associated facs.prod (c₀.map φℚ) := by
        rw [Multiset.prod_toList]
        exact UniqueFactorizationMonoid.factors_prod hc₀Q_ne
      rcases hfacs_assoc with ⟨u_assoc, hu_assoc⟩
      have hfacs_eq : facs.prod = c₀.map φℚ * ↑(u_assoc⁻¹) := by
        rw [← hu_assoc, mul_assoc, Units.mul_inv, mul_one]
      have hfacs_pair : ∀ q ∈ facs,
          ∃ (M_q : ℕ) (u w : MvPolynomial (Fin n) ℤ),
            0 < M_q ∧ w ∈ coeffList ∧ u.map φℚ = (M_q : R) * q ∧
            IsRelPrime (u.map φℚ) (w.map φℚ) := by
        intro q hq
        have hirr : Irreducible q :=
          UniqueFactorizationMonoid.irreducible_of_factor q (Multiset.mem_toList.mp hq)
        have hnot_all : ¬ ∀ w ∈ coeffList, q ∣ w.map φℚ := by
          intro hall
          have hdvd_F : Polynomial.C q ∣ F := by
            rw [hF_eq]
            refine polynomial_dvd_of_dvd_coeffs fun k hk ↦ ?_
            have hk_le : k ≤ Fℤ.natDegree :=
              le_trans hk Polynomial.natDegree_map_le
            rw [Polynomial.coeff_map]
            exact hall (Fℤ.coeff k) (List.mem_append_left _
              (List.mem_map.mpr ⟨k, List.mem_range.mpr (Nat.lt_succ_of_le hk_le), rfl⟩))
          have hdvd_G : Polynomial.C q ∣ G := by
            rw [hG_eq]
            refine polynomial_dvd_of_dvd_coeffs fun k hk ↦ ?_
            have hk_le : k ≤ Gℤ.natDegree :=
              le_trans hk Polynomial.natDegree_map_le
            rw [Polynomial.coeff_map]
            exact hall (Gℤ.coeff k) (List.mem_append_right _
              (List.mem_map.mpr ⟨k, List.mem_range.mpr (Nat.lt_succ_of_le hk_le), rfl⟩))
          exact hirr.not_isUnit (Polynomial.isUnit_C.mp (hcop_FG hdvd_F hdvd_G))
        push Not at hnot_all
        rcases hnot_all with ⟨w, hw_mem, hndvd⟩
        obtain ⟨M_q, u, hMq_pos, hu_eq⟩ := exists_int_mvPoly_eq_natCast_mul q
        refine ⟨M_q, u, w, hMq_pos, hw_mem, hu_eq, ?_⟩
        intro d hdu hdw
        have hMq_unit : IsUnit (M_q : R) := by
          rw [show (M_q : R) = MvPolynomial.C (M_q : ℚ) from (map_natCast MvPolynomial.C M_q).symm]
          exact (IsUnit.mk0 (M_q : ℚ) (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hMq_pos))).map
            MvPolynomial.C
        have hdq : d ∣ q := by
          dsimp only [φℚ] at hdu
          rw [hu_eq] at hdu
          exact (hMq_unit.dvd_mul_left).mp hdu
        rcases hdq with ⟨r, rfl⟩
        rcases hirr.isUnit_or_isUnit rfl with hd | hr
        · exact hd
        · exfalso
          rcases hr with ⟨ur, rfl⟩
          apply hndvd
          exact ( show d * ↑ur ∣ d from ⟨↑ur⁻¹, by simp [mul_assoc]⟩ ).trans hdw
      let buildPairs : ∀ l : List R, (∀ q ∈ l, q ∈ facs) →
          ∃ (M_l : ℕ) (ps : List (MvPolynomial (Fin n) ℤ × MvPolynomial (Fin n) ℤ)),
            0 < M_l ∧
            (∀ uw ∈ ps, uw.2 ∈ coeffList ∧ IsRelPrime (uw.1.map φℚ) (uw.2.map φℚ)) ∧
            (ps.map Prod.fst).prod.map φℚ = (M_l : R) * l.prod := by
        intro l
        induction l with
        | nil =>
          intro _
          refine ⟨1, [], Nat.zero_lt_one, by simp, ?_⟩
          simp
        | cons q qs ih =>
          intro hsub
          obtain ⟨M_q, u, w, hMq_pos, hw_mem, hu_eq, hrel⟩ :=
            hfacs_pair q (hsub q List.mem_cons_self)
          obtain ⟨M_qs, ps, hMqs_pos, hps_prop, hps_prod⟩ :=
            ih (fun x hx ↦ hsub x (List.mem_cons_of_mem q hx))
          refine ⟨M_q * M_qs, (u, w) :: ps, Nat.mul_pos hMq_pos hMqs_pos, ?_, ?_⟩
          · intro uw huw
            rcases List.mem_cons.mp huw with rfl | hmem
            · exact ⟨hw_mem, hrel⟩
            · exact hps_prop uw hmem
          · simp only [List.map_cons, List.prod_cons, map_mul, hu_eq, hps_prod, Nat.cast_mul]
            ring
      obtain ⟨M_all, pairs, _, hpairs_prop, hpairs_prod⟩ := buildPairs facs (fun _ h ↦ h)
      obtain ⟨M_V, V_ℤ, hMV_pos, hV_eq⟩ := exists_int_mvPoly_eq_natCast_mul (↑(u_assoc⁻¹) : R)
      have hmaster_ℤ :
          ((M_V : ℕ) : MvPolynomial (Fin n) ℤ) * (pairs.map Prod.fst).prod =
            ((M_all : ℕ) : MvPolynomial (Fin n) ℤ) * c₀ * V_ℤ := by
        apply hinj_mvℚ
        dsimp only [φℚ] at hpairs_prod hfacs_eq ⊢
        simp only [map_mul, map_natCast, hpairs_prod, hfacs_eq, hV_eq]
        ring
      refine ⟨M_V, pairs, hMV_pos, fun uw huw ↦ (hpairs_prop uw huw).2, ?_⟩
      intro L _ _ φ Q hφMV hF0 hG0
      have hcoeff_eval_zero : ∀ w ∈ coeffList, MvPolynomial.eval₂ φ Q w = 0 := by
        intro w hw
        rw [List.mem_append] at hw
        rcases hw with hwF | hwG
        · rcases List.mem_map.mp hwF with ⟨k, _, rfl⟩
          have hk := congr_arg (fun p : L[X] ↦ p.coeff k) hF0
          simpa [Polynomial.coeff_map] using hk
        · rcases List.mem_map.mp hwG with ⟨k, _, rfl⟩
          have hk := congr_arg (fun p : L[X] ↦ p.coeff k) hG0
          simpa [Polynomial.coeff_map] using hk
      have hc₀_eval : MvPolynomial.eval₂ φ Q c₀ = 0 :=
        hcoeff_eval_zero c₀ hc₀_mem
      have hprod_eval := congr_arg (MvPolynomial.eval₂Hom φ Q) hmaster_ℤ
      rw [map_mul, map_mul, map_mul, map_natCast, map_natCast, map_list_prod] at hprod_eval
      change (M_V : L) * ((pairs.map Prod.fst).map (MvPolynomial.eval₂Hom φ Q)).prod =
        (M_all : L) * MvPolynomial.eval₂ φ Q c₀ * MvPolynomial.eval₂ φ Q V_ℤ at hprod_eval
      rw [hc₀_eval, mul_zero, zero_mul] at hprod_eval
      have hlist_zero : ((pairs.map Prod.fst).map (MvPolynomial.eval₂Hom φ Q)).prod = 0 := by
        rw [map_natCast] at hφMV
        exact (mul_eq_zero.mp hprod_eval).resolve_left hφMV
      rcases List.mem_map.mp (List.prod_eq_zero_iff.mp hlist_zero) with ⟨a, ha_mem, hz0⟩
      rcases List.mem_map.mp ha_mem with ⟨uw, huw_mem, rfl⟩
      exact ⟨uw, huw_mem, hz0, hcoeff_eval_zero uw.2 (hpairs_prop uw huw_mem).1⟩

/-! ### 3. Codimension-`2` zero bound over `𝔽_p` (`v5_Submitted.tex:843-859`) -/

private lemma totalDegree_map_le {σ A B : Type*} [CommSemiring A] [CommSemiring B]
    (φ : A →+* B) (p : MvPolynomial σ A) :
    (p.map φ).totalDegree ≤ p.totalDegree := by
  classical
  refine Finset.sup_le fun s hs ↦ ?_
  have hs' : s ∈ p.support := by
    rw [MvPolynomial.mem_support_iff] at hs ⊢
    intro h0
    rw [MvPolynomial.coeff_map, h0, map_zero] at hs
    exact hs rfl
  exact Finset.le_sup (f := fun m : σ →₀ ℕ ↦ m.sum fun _ e ↦ e) hs'

private lemma exists_bound_no_common_zeros_fin_one {u w : MvPolynomial (Fin 1) ℤ}
    (hcop : IsRelPrime (u.map (Int.castRingHom ℚ)) (w.map (Int.castRingHom ℚ))) :
    ∃ N : ℕ, 0 < N ∧ ∀ (p : ℕ) [NeZero p], p.Prime → N < p →
      ∀ Q : Fin 1 → ZMod p, ¬ (MvPolynomial.aeval Q u = 0 ∧ MvPolynomial.aeval Q w = 0) := by
  rcases elim_var_zero_of_isRelPrime.{0} hcop with
    ⟨u₀, w₀, hu, hw, hcop₀⟩ | ⟨_, ⟨A, B, H, hH0, hbez⟩, _⟩
  · have hne : u₀ ≠ 0 ∨ w₀ ≠ 0 := by
      by_contra hboth
      push Not at hboth
      rcases hboth with ⟨rfl, rfl⟩
      rw [map_zero] at hcop₀
      exact not_isUnit_zero (hcop₀ (dvd_zero 0) (dvd_zero 0))
    rcases hne with hu0 | hw0
    · have hc0 : u₀.coeff 0 ≠ 0 := fun h0 ↦ hu0 (by rw [u₀.eq_C_of_isEmpty, h0, map_zero])
      refine ⟨(u₀.coeff 0).natAbs, Int.natAbs_pos.mpr hc0, fun p _ hp hgt Q ⟨hQu, _⟩ ↦ ?_⟩
      rw [hu, u₀.eq_C_of_isEmpty, MvPolynomial.rename_C, MvPolynomial.aeval_C] at hQu
      have hdiv : (p : ℤ) ∣ u₀.coeff 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hQu
      have hdvd_nat : p ∣ (u₀.coeff 0).natAbs := Int.natCast_dvd.mp hdiv
      have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hc0) hdvd_nat
      omega
    · have hc0 : w₀.coeff 0 ≠ 0 := fun h0 ↦ hw0 (by rw [w₀.eq_C_of_isEmpty, h0, map_zero])
      refine ⟨(w₀.coeff 0).natAbs, Int.natAbs_pos.mpr hc0, fun p _ hp hgt Q ⟨_, hQw⟩ ↦ ?_⟩
      rw [hw, w₀.eq_C_of_isEmpty, MvPolynomial.rename_C, MvPolynomial.aeval_C] at hQw
      have hdiv : (p : ℤ) ∣ w₀.coeff 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hQw
      have hdvd_nat : p ∣ (w₀.coeff 0).natAbs := Int.natCast_dvd.mp hdiv
      have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hc0) hdvd_nat
      omega
  · have hc0 : H.coeff 0 ≠ 0 := fun h0 ↦ hH0 (by rw [H.eq_C_of_isEmpty, h0, map_zero])
    refine ⟨(H.coeff 0).natAbs, Int.natAbs_pos.mpr hc0, fun p _ hp hgt Q ⟨hQu, hQw⟩ ↦ ?_⟩
    have hval := congr_arg (MvPolynomial.aeval Q) hbez
    rw [map_add, map_mul, map_mul, hQu, hQw, mul_zero, mul_zero, add_zero, H.eq_C_of_isEmpty,
      MvPolynomial.rename_C, MvPolynomial.aeval_C] at hval
    have hdiv : (p : ℤ) ∣ H.coeff 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hval.symm
    have hdvd_nat : p ∣ (H.coeff 0).natAbs := Int.natCast_dvd.mp hdiv
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hc0) hdvd_nat
    omega

private lemma card_zeros_zmod_le {n : ℕ} (hn : 1 ≤ n) {H : MvPolynomial (Fin n) ℤ} (hH : H ≠ 0) :
    ∃ C_H : ℕ, 0 < C_H ∧ ∀ (p : ℕ) [NeZero p], p.Prime →
      (Finset.univ.filter fun Q : Fin n → ZMod p ↦ MvPolynomial.aeval Q H = 0).card ≤
        C_H * p ^ (n - 1) := by
  obtain ⟨s₀, hs₀⟩ := MvPolynomial.support_nonempty.mpr hH
  have hc0 : H.coeff s₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hs₀
  let N₀ := (H.coeff s₀).natAbs
  have hN₀ : 0 < N₀ := Int.natAbs_pos.mpr hc0
  refine ⟨max N₀ (max 1 H.totalDegree), by positivity, fun p _ hp ↦ ?_⟩
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases hle : p ≤ N₀
  · calc (Finset.univ.filter fun Q : Fin n → ZMod p ↦ MvPolynomial.aeval Q H = 0).card
        ≤ (Finset.univ : Finset (Fin n → ZMod p)).card := Finset.card_le_univ _
      _ = p ^ n := by rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      _ = p * p ^ (n - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
      _ ≤ N₀ * p ^ (n - 1) := Nat.mul_le_mul_right _ hle
      _ ≤ max N₀ (max 1 H.totalDegree) * p ^ (n - 1) :=
          Nat.mul_le_mul_right _ (le_max_left _ _)
  · push Not at hle
    let H_p : MvPolynomial (Fin n) (ZMod p) := H.map (Int.castRingHom (ZMod p))
    have hHp_ne : H_p ≠ 0 := by
      intro h0
      have hcs := congr_arg (fun q : MvPolynomial (Fin n) (ZMod p) ↦ q.coeff s₀) h0
      rw [MvPolynomial.coeff_map] at hcs
      simp only [AddMonoidAlgebra.coeff_zero, eq_intCast] at hcs
      have hdiv : (p : ℤ) ∣ H.coeff s₀ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hcs
      have hdvd_nat : p ∣ N₀ := Int.natCast_dvd.mp hdiv
      have := Nat.le_of_dvd hN₀ hdvd_nat
      omega
    have hcard_eq :
        (Finset.univ.filter fun Q : Fin n → ZMod p ↦ MvPolynomial.aeval Q H = 0).card =
          Fintype.card {Q : Fin n → ZMod p // MvPolynomial.eval Q H_p = 0} := by
      have halg : algebraMap ℤ (ZMod p) = Int.castRingHom (ZMod p) :=
        RingHom.ext fun z ↦ by simp
      rw [Fintype.card_subtype]
      refine Finset.card_bij (fun Q _ ↦ Q) ?_ (fun _ _ _ _ h ↦ h) (fun Q hQ ↦ ⟨Q, ?_, rfl⟩)
      · intro Q hQ
        have h0 := (Finset.mem_filter.mp hQ).2
        rw [MvPolynomial.aeval_def, halg] at h0
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa [H_p, MvPolynomial.eval_map] using h0⟩
      · have h0 := (Finset.mem_filter.mp hQ).2
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [MvPolynomial.aeval_def, halg]
        simpa [H_p, MvPolynomial.eval_map] using h0
    rw [hcard_eq]
    calc Fintype.card {Q : Fin n → ZMod p // MvPolynomial.eval Q H_p = 0}
        ≤ H_p.totalDegree * (Fintype.card (ZMod p)) ^ (Fintype.card (Fin n) - 1) :=
          MvPolynomial.card_affineZero_le_totalDegree_mul_pow hHp_ne
      _ = H_p.totalDegree * p ^ (n - 1) := by rw [ZMod.card, Fintype.card_fin]
      _ ≤ H.totalDegree * p ^ (n - 1) :=
          Nat.mul_le_mul_right _ (totalDegree_map_le _ _)
      _ ≤ max N₀ (max 1 H.totalDegree) * p ^ (n - 1) :=
          Nat.mul_le_mul_right _ ((le_max_right _ _).trans (le_max_right _ _))

private lemma fiber_common_zeros_le {p : ℕ} [NeZero p] [Fact p.Prime] {n : ℕ}
    (f g : MvPolynomial (Fin (n + 1)) ℤ) (Q : Fin n → ZMod p)
    (hne : (MvPolynomial.finSuccEquiv ℤ n f).map
        (MvPolynomial.eval₂Hom (Int.castRingHom (ZMod p)) Q) ≠ 0 ∨
      (MvPolynomial.finSuccEquiv ℤ n g).map
        (MvPolynomial.eval₂Hom (Int.castRingHom (ZMod p)) Q) ≠ 0) :
    (Finset.univ.filter fun x₀ : ZMod p ↦
      MvPolynomial.aeval (Fin.cons x₀ Q) f = 0 ∧
        MvPolynomial.aeval (Fin.cons x₀ Q) g = 0).card ≤
      max (MvPolynomial.finSuccEquiv ℤ n f).natDegree
        (MvPolynomial.finSuccEquiv ℤ n g).natDegree := by
  let φp := Int.castRingHom (ZMod p)
  let fq := (MvPolynomial.finSuccEquiv ℤ n f).map (MvPolynomial.eval₂Hom φp Q)
  let gq := (MvPolynomial.finSuccEquiv ℤ n g).map (MvPolynomial.eval₂Hom φp Q)
  have halg : algebraMap ℤ (ZMod p) = φp := RingHom.ext fun z ↦ by simp [φp]
  rcases hne with hfq | hgq
  · calc (Finset.univ.filter fun x₀ : ZMod p ↦
          MvPolynomial.aeval (Fin.cons x₀ Q) f = 0 ∧
            MvPolynomial.aeval (Fin.cons x₀ Q) g = 0).card
        ≤ fq.roots.toFinset.card := by
          refine Finset.card_le_card fun x₀ hx₀ ↦ ?_
          have h0 := (Finset.mem_filter.mp hx₀).2.1
          rw [MvPolynomial.aeval_def, halg, eval₂_cons_eq_eval_map_finSuccEquiv] at h0
          exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hfq).mpr h0)
      _ ≤ Multiset.card fq.roots := Multiset.toFinset_card_le _
      _ ≤ fq.natDegree := Polynomial.card_roots' fq
      _ ≤ (MvPolynomial.finSuccEquiv ℤ n f).natDegree := Polynomial.natDegree_map_le
      _ ≤ max _ _ := le_max_left _ _
  · calc (Finset.univ.filter fun x₀ : ZMod p ↦
          MvPolynomial.aeval (Fin.cons x₀ Q) f = 0 ∧
            MvPolynomial.aeval (Fin.cons x₀ Q) g = 0).card
        ≤ gq.roots.toFinset.card := by
          refine Finset.card_le_card fun x₀ hx₀ ↦ ?_
          have h0 := (Finset.mem_filter.mp hx₀).2.2
          rw [MvPolynomial.aeval_def, halg, eval₂_cons_eq_eval_map_finSuccEquiv] at h0
          exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hgq).mpr h0)
      _ ≤ Multiset.card gq.roots := Multiset.toFinset_card_le _
      _ ≤ gq.natDegree := Polynomial.card_roots' gq
      _ ≤ (MvPolynomial.finSuccEquiv ℤ n g).natDegree := Polynomial.natDegree_map_le
      _ ≤ max _ _ := le_max_right _ _

/-- Uniform codimension-`2` upper bound on common `𝔽_p`-zeros (`Finset.card` form): for `m ≥ 2` and
any `f, g ∈ ℤ[X_0, …, X_{m-1}]` relatively prime in `ℚ[X_0, …, X_{m-1}]`, there exists `C > 0`
such that `# {P ∈ 𝔽_p^m : f(P) = g(P) = 0} ≤ C p^{m - 2}` for every prime `p`
(`v5_Submitted.tex:843-854`). -/
theorem card_common_zeros_of_isRelPrime {m : ℕ} (hm : 2 ≤ m) {f g : MvPolynomial (Fin m) ℤ}
    (hcop : IsRelPrime (f.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ))) :
    ∃ C : ℕ, 0 < C ∧ ∀ (p : ℕ) [NeZero p], p.Prime →
      (Finset.univ.filter fun P : Fin m → ZMod p ↦
        MvPolynomial.aeval P f = 0 ∧ MvPolynomial.aeval P g = 0).card ≤ C * p ^ (m - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  revert f g hcop
  induction k with
  | zero =>
    intro f g hcop
    -- Base case m = 2 + 0 = 2
    rcases elim_var_zero_of_isRelPrime.{0} hcop with
      ⟨f₀, g₀, hf, hg, hcop₀⟩ | ⟨_, ⟨A, B, H, hH0, hbez⟩, ⟨M_bad, pairs, hM_pos, hpairs, hcover⟩⟩
    · obtain ⟨N, hN_pos, hno⟩ := exists_bound_no_common_zeros_fin_one hcop₀
      refine ⟨N ^ 2, pow_pos hN_pos 2, fun p _ hp ↦ ?_⟩
      simp only [Nat.add_zero, Nat.sub_self, pow_zero, mul_one]
      by_cases hle : p ≤ N
      · calc (Finset.univ.filter fun P : Fin 2 → ZMod p ↦
              MvPolynomial.aeval P f = 0 ∧ MvPolynomial.aeval P g = 0).card
            ≤ (Finset.univ : Finset (Fin 2 → ZMod p)).card := Finset.card_le_univ _
          _ = p ^ 2 := by rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
          _ ≤ N ^ 2 := Nat.pow_le_pow_left hle 2
      · push Not at hle
        have hempty : (Finset.univ.filter fun P : Fin 2 → ZMod p ↦
            MvPolynomial.aeval P f = 0 ∧ MvPolynomial.aeval P g = 0).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro P _ ⟨hPf, hPg⟩
          rw [hf, MvPolynomial.aeval_rename] at hPf
          rw [hg, MvPolynomial.aeval_rename] at hPg
          exact hno p hp hle (P ∘ Fin.succ) ⟨hPf, hPg⟩
        rw [hempty]
        exact Nat.zero_le _
    · obtain ⟨C_H, hCH_pos, hH_bd⟩ := card_zeros_zmod_le (le_refl 1) hH0
      have hpairs_bd : ∀ uw ∈ pairs, ∃ N_uw : ℕ, 0 < N_uw ∧
          ∀ (p : ℕ) [NeZero p], p.Prime → N_uw < p → ∀ Q : Fin 1 → ZMod p,
            ¬ (MvPolynomial.aeval Q uw.1 = 0 ∧ MvPolynomial.aeval Q uw.2 = 0) :=
        fun uw huw ↦ exists_bound_no_common_zeros_fin_one (hpairs uw huw)
      choose N_fn hN_fn using fun uw : {x // x ∈ pairs} ↦ hpairs_bd uw.1 uw.2
      let N_pairs := Finset.univ.sup fun uw : {x // x ∈ pairs} ↦ N_fn uw
      let N_all := max M_bad N_pairs
      let D := max (MvPolynomial.finSuccEquiv ℤ 1 f).natDegree
        (MvPolynomial.finSuccEquiv ℤ 1 g).natDegree
      refine ⟨max 1 (max (N_all ^ 2) (C_H * D)), by positivity, fun p _ hp ↦ ?_⟩
      let _ : Fact p.Prime := ⟨hp⟩
      simp only [Nat.add_zero, Nat.sub_self, pow_zero, mul_one]
      by_cases hle : p ≤ N_all
      · calc (Finset.univ.filter fun P : Fin 2 → ZMod p ↦
              MvPolynomial.aeval P f = 0 ∧ MvPolynomial.aeval P g = 0).card
            ≤ (Finset.univ : Finset (Fin 2 → ZMod p)).card := Finset.card_le_univ _
          _ = p ^ 2 := by rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
          _ ≤ N_all ^ 2 := Nat.pow_le_pow_left hle 2
          _ ≤ max 1 (max (N_all ^ 2) (C_H * D)) :=
               (le_max_left _ _).trans (le_max_right _ _)
      · push Not at hle
        have hp_M : M_bad < p := lt_of_le_of_lt (le_max_left _ _) hle
        have hp_pairs : N_pairs < p := lt_of_le_of_lt (le_max_right _ _) hle
        have hM_ne : (Int.castRingHom (ZMod p)) M_bad ≠ 0 := by
          rw [map_natCast]
          intro h0
          have hle_p := Nat.le_of_dvd hM_pos ((ZMod.natCast_eq_zero_iff M_bad p).mp h0)
          omega
        let S_H := Finset.univ.filter fun Q : Fin 1 → ZMod p ↦ MvPolynomial.aeval Q H = 0
        have hpart : (Finset.univ.filter fun P : Fin 2 → ZMod p ↦
            MvPolynomial.aeval P f = 0 ∧ MvPolynomial.aeval P g = 0).card ≤
            ∑ Q ∈ S_H, (Finset.univ.filter fun x₀ : ZMod p ↦
              MvPolynomial.aeval (Fin.cons x₀ Q) f = 0 ∧
                MvPolynomial.aeval (Fin.cons x₀ Q) g = 0).card := by
          rw [Finset.card_eq_sum_card_fiberwise
            (f := fun P : Fin 2 → ZMod p ↦ Fin.tail P)
            (t := S_H)]
          · refine Finset.sum_le_sum fun Q _ ↦ ?_
            refine Finset.card_le_card_of_injOn (fun P ↦ P 0) (fun P hP ↦ ?_) ?_
            · rcases Finset.mem_filter.mp (Finset.mem_coe.mp hP) with ⟨hPf_mem, htail⟩
              rcases (Finset.mem_filter.mp hPf_mem).2 with ⟨hPf, hPg⟩
              rw [Finset.mem_coe, Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              rw [← htail, Fin.cons_self_tail]
              exact ⟨hPf, hPg⟩
            · intro P₁ hP₁ P₂ hP₂ ha
              change P₁ 0 = P₂ 0 at ha
              have ht1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hP₁)).2
              have ht2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hP₂)).2
              rw [← Fin.cons_self_tail P₁, ← Fin.cons_self_tail P₂, ha, ht1, ht2]
          · intro P hP
            rcases (Finset.mem_filter.mp hP).2 with ⟨hPf, hPg⟩
            rw [Finset.mem_coe]
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hval := congr_arg (MvPolynomial.aeval P) hbez
            rw [map_add, map_mul, map_mul, hPf, hPg, mul_zero, mul_zero, add_zero,
              MvPolynomial.aeval_rename] at hval
            exact hval.symm
        have hfib_le : ∀ Q ∈ S_H,
            (Finset.univ.filter fun x₀ : ZMod p ↦
              MvPolynomial.aeval (Fin.cons x₀ Q) f = 0 ∧
                MvPolynomial.aeval (Fin.cons x₀ Q) g = 0).card ≤ D := by
          intro Q _
          refine fiber_common_zeros_le f g Q ?_
          by_contra hboth0
          push Not at hboth0
          obtain ⟨uw, huw_mem, hu0, hw0⟩ :=
            hcover (Int.castRingHom (ZMod p)) Q hM_ne hboth0.1 hboth0.2
          let uw_sub : {x // x ∈ pairs} := ⟨uw, huw_mem⟩
          have hlt_uw : N_fn uw_sub < p :=
            lt_of_le_of_lt (Finset.le_sup (f := N_fn) (Finset.mem_univ uw_sub)) hp_pairs
          have halg : algebraMap ℤ (ZMod p) = Int.castRingHom (ZMod p) :=
            RingHom.ext fun z ↦ by simp
          have hu0' : MvPolynomial.aeval Q uw.1 = 0 := by
            rw [MvPolynomial.aeval_def, halg]; exact hu0
          have hw0' : MvPolynomial.aeval Q uw.2 = 0 := by
            rw [MvPolynomial.aeval_def, halg]; exact hw0
          exact (hN_fn uw_sub).2 p hp hlt_uw Q ⟨hu0', hw0'⟩
        calc (Finset.univ.filter fun P : Fin 2 → ZMod p ↦
              MvPolynomial.aeval P f = 0 ∧ MvPolynomial.aeval P g = 0).card
            ≤ ∑ _Q ∈ S_H, D := le_trans hpart (Finset.sum_le_sum hfib_le)
          _ = S_H.card * D := by simp
          _ ≤ (C_H * p ^ 0) * D := Nat.mul_le_mul_right D (hH_bd p hp)
          _ = C_H * D := by simp
          _ ≤ max 1 (max (N_all ^ 2) (C_H * D)) :=
              (le_max_right _ _).trans (le_max_right _ _)
  | succ k ih =>
    intro f g hcop
    -- Inductive step: n = 2 + k, m = 2 + (k + 1) = n + 1
    let n := 2 + k
    have hsub : 2 + (k + 1) - 2 = k + 1 := by omega
    rw [hsub]
    change ∃ C : ℕ, 0 < C ∧ ∀ (p : ℕ) [NeZero p], p.Prime →
      (Finset.univ.filter fun P : Fin (n + 1) → ZMod p ↦
        MvPolynomial.aeval P f = 0 ∧ MvPolynomial.aeval P g = 0).card ≤ C * p ^ (k + 1)
    have ih' : ∀ {u w : MvPolynomial (Fin n) ℤ},
        IsRelPrime (u.map (Int.castRingHom ℚ)) (w.map (Int.castRingHom ℚ)) →
        ∃ C : ℕ, 0 < C ∧ ∀ (p : ℕ) [NeZero p], p.Prime →
          (Finset.univ.filter fun Q : Fin n → ZMod p ↦
            MvPolynomial.aeval Q u = 0 ∧ MvPolynomial.aeval Q w = 0).card ≤ C * p ^ k := by
      intro u w huw
      have hsub₀ : 2 + k - 2 = k := by omega
      simpa only [hsub₀] using ih huw
    rcases elim_var_zero_of_isRelPrime.{0} hcop with
      ⟨f₀, g₀, hf, hg, hcop₀⟩ | ⟨_, ⟨A, B, H, hH0, hbez⟩, ⟨M_bad, pairs, hM_pos, hpairs, hcover⟩⟩
    · obtain ⟨C₀, hC₀_pos, hbd₀⟩ := ih' hcop₀
      refine ⟨C₀, hC₀_pos, fun p _ hp ↦ ?_⟩
      let S₀ := Finset.univ.filter fun Q : Fin n → ZMod p ↦
        MvPolynomial.aeval Q f₀ = 0 ∧ MvPolynomial.aeval Q g₀ = 0
      have hbij : (Finset.univ.filter fun P : Fin (n + 1) → ZMod p ↦
          MvPolynomial.aeval P f = 0 ∧ MvPolynomial.aeval P g = 0).card =
          p * S₀.card := by
        have hprod : ((Finset.univ : Finset (ZMod p)) ×ˢ S₀).card = p * S₀.card := by
          rw [Finset.card_product, Finset.card_univ, ZMod.card]
        rw [← hprod]
        refine Finset.card_bij (fun P _ ↦ (P 0, Fin.tail P)) ?_ ?_ ?_
        · intro P hP
          rcases (Finset.mem_filter.mp hP).2 with ⟨hPf, hPg⟩
          rw [hf, MvPolynomial.aeval_rename] at hPf
          rw [hg, MvPolynomial.aeval_rename] at hPg
          exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPf, hPg⟩⟩
        · intro P₁ _ P₂ _ heq
          rcases Prod.mk.injEq _ _ _ _ ▸ heq with ⟨h0, htail⟩
          rw [← Fin.cons_self_tail P₁, ← Fin.cons_self_tail P₂, h0, htail]
        · rintro ⟨x₀, Q⟩ hxQ
          rcases (Finset.mem_filter.mp (Finset.mem_product.mp hxQ).2).2 with ⟨hQf, hQg⟩
          refine ⟨Fin.cons x₀ Q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
          · rw [hf, MvPolynomial.aeval_rename]; exact hQf
          · rw [hg, MvPolynomial.aeval_rename]; exact hQg
          · simp
      rw [hbij]
      calc p * S₀.card ≤ p * (C₀ * p ^ k) := Nat.mul_le_mul_left p (hbd₀ p hp)
        _ = C₀ * p ^ (k + 1) := by ring
    · obtain ⟨C_H, hCH_pos, hH_bd⟩ := card_zeros_zmod_le (by omega : 1 ≤ n) hH0
      choose C_fn hC_fn using fun uw : {x // x ∈ pairs} ↦ ih' (hpairs uw.1 uw.2)
      let C_pairs := ∑ uw : {x // x ∈ pairs}, C_fn uw
      let D := max (MvPolynomial.finSuccEquiv ℤ n f).natDegree
        (MvPolynomial.finSuccEquiv ℤ n g).natDegree
      let C_tot := max 1 (max (M_bad ^ 2) (C_pairs + C_H * D))
      refine ⟨C_tot, by positivity, fun p _ hp ↦ ?_⟩
      let _ : Fact p.Prime := ⟨hp⟩
      by_cases hle : p ≤ M_bad
      · calc (Finset.univ.filter fun P : Fin (n + 1) → ZMod p ↦
              MvPolynomial.aeval P f = 0 ∧ MvPolynomial.aeval P g = 0).card
            ≤ (Finset.univ : Finset (Fin (n + 1) → ZMod p)).card := Finset.card_le_univ _
          _ = p ^ (n + 1) := by
              rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
          _ = p ^ 2 * p ^ (k + 1) := by dsimp only [n]; ring
          _ ≤ M_bad ^ 2 * p ^ (k + 1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hle 2)
          _ ≤ C_tot * p ^ (k + 1) :=
              Nat.mul_le_mul_right _ ((le_max_left _ _).trans (le_max_right _ _))
      · push Not at hle
        have hM_ne : (Int.castRingHom (ZMod p)) M_bad ≠ 0 := by
          rw [map_natCast]
          intro h0
          have hle_p := Nat.le_of_dvd hM_pos ((ZMod.natCast_eq_zero_iff M_bad p).mp h0)
          omega
        let φp := Int.castRingHom (ZMod p)
        let S_deg := Finset.univ.filter fun Q : Fin n → ZMod p ↦
          (MvPolynomial.finSuccEquiv ℤ n f).map (MvPolynomial.eval₂Hom φp Q) = 0 ∧
            (MvPolynomial.finSuccEquiv ℤ n g).map (MvPolynomial.eval₂Hom φp Q) = 0
        let S_nondeg := Finset.univ.filter fun Q : Fin n → ZMod p ↦
          MvPolynomial.aeval Q H = 0 ∧
            ¬ ((MvPolynomial.finSuccEquiv ℤ n f).map (MvPolynomial.eval₂Hom φp Q) = 0 ∧
              (MvPolynomial.finSuccEquiv ℤ n g).map (MvPolynomial.eval₂Hom φp Q) = 0)
        let fib := fun Q : Fin n → ZMod p ↦
          (Finset.univ.filter fun x₀ : ZMod p ↦
            MvPolynomial.aeval (Fin.cons x₀ Q) f = 0 ∧
              MvPolynomial.aeval (Fin.cons x₀ Q) g = 0).card
        have hpart : (Finset.univ.filter fun P : Fin (n + 1) → ZMod p ↦
            MvPolynomial.aeval P f = 0 ∧ MvPolynomial.aeval P g = 0).card ≤
            ∑ Q ∈ S_deg, fib Q + ∑ Q ∈ S_nondeg, fib Q := by
          rw [← Finset.sum_union (Finset.disjoint_left.mpr fun Q h1 h2 ↦
            (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2)]
          rw [Finset.card_eq_sum_card_fiberwise
            (f := fun P : Fin (n + 1) → ZMod p ↦ Fin.tail P)
            (t := S_deg ∪ S_nondeg)]
          · refine Finset.sum_le_sum fun Q _ ↦ ?_
            refine Finset.card_le_card_of_injOn (fun P ↦ P 0) (fun P hP ↦ ?_) ?_
            · rcases Finset.mem_filter.mp (Finset.mem_coe.mp hP) with ⟨hPf_mem, htail⟩
              rcases (Finset.mem_filter.mp hPf_mem).2 with ⟨hPf, hPg⟩
              rw [Finset.mem_coe, Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              rw [← htail, Fin.cons_self_tail]
              exact ⟨hPf, hPg⟩
            · intro P₁ hP₁ P₂ hP₂ ha
              change P₁ 0 = P₂ 0 at ha
              have ht1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hP₁)).2
              have ht2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hP₂)).2
              rw [← Fin.cons_self_tail P₁, ← Fin.cons_self_tail P₂, ha, ht1, ht2]
          · intro P hP
            rcases (Finset.mem_filter.mp hP).2 with ⟨hPf, hPg⟩
            rw [Finset.mem_coe, Finset.mem_union]
            by_cases hboth :
                (MvPolynomial.finSuccEquiv ℤ n f).map (MvPolynomial.eval₂Hom φp (Fin.tail P)) = 0 ∧
                (MvPolynomial.finSuccEquiv ℤ n g).map (MvPolynomial.eval₂Hom φp (Fin.tail P)) = 0
            · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hboth⟩)
            · refine Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hboth⟩)
              have hval := congr_arg (MvPolynomial.aeval P) hbez
              rw [map_add, map_mul, map_mul, hPf, hPg, mul_zero, mul_zero, add_zero,
                MvPolynomial.aeval_rename] at hval
              exact hval.symm
        have hdeg_card : S_deg.card ≤ C_pairs * p ^ k := by
          have hsub : S_deg ⊆ Finset.univ.biUnion fun uw : {x // x ∈ pairs} ↦
              Finset.univ.filter fun Q : Fin n → ZMod p ↦
                MvPolynomial.aeval Q uw.1.1 = 0 ∧ MvPolynomial.aeval Q uw.1.2 = 0 := by
            intro Q hQ
            rcases (Finset.mem_filter.mp hQ).2 with ⟨h1, h2⟩
            obtain ⟨uw, huw_mem, hu0, hw0⟩ := hcover φp Q hM_ne h1 h2
            have halg : algebraMap ℤ (ZMod p) = φp := RingHom.ext fun z ↦ by simp [φp]
            have hu0' : MvPolynomial.aeval Q uw.1 = 0 := by
              rw [MvPolynomial.aeval_def, halg]; exact hu0
            have hw0' : MvPolynomial.aeval Q uw.2 = 0 := by
              rw [MvPolynomial.aeval_def, halg]; exact hw0
            exact Finset.mem_biUnion.mpr ⟨⟨uw, huw_mem⟩, Finset.mem_univ _,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0', hw0'⟩⟩
          calc S_deg.card
              ≤ ∑ uw : {x // x ∈ pairs},
                  (Finset.univ.filter fun Q : Fin n → ZMod p ↦
                    MvPolynomial.aeval Q uw.1.1 = 0 ∧ MvPolynomial.aeval Q uw.1.2 = 0).card :=
                le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
            _ ≤ ∑ uw : {x // x ∈ pairs}, C_fn uw * p ^ k :=
                Finset.sum_le_sum fun uw _ ↦ (hC_fn uw).2 p hp
            _ = C_pairs * p ^ k := (Finset.sum_mul _ _ _).symm
        have hsum_deg : ∑ Q ∈ S_deg, fib Q ≤ C_pairs * p ^ (k + 1) := by
          calc ∑ Q ∈ S_deg, fib Q
              ≤ ∑ _Q ∈ S_deg, p := Finset.sum_le_sum fun Q _ ↦ by
                calc fib Q ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_le_univ _
                  _ = p := by rw [Finset.card_univ, ZMod.card]
            _ = S_deg.card * p := by simp
            _ ≤ (C_pairs * p ^ k) * p := Nat.mul_le_mul_right p hdeg_card
            _ = C_pairs * p ^ (k + 1) := by ring
        have hsum_nondeg : ∑ Q ∈ S_nondeg, fib Q ≤ (C_H * D) * p ^ (k + 1) := by
          have hfib_D : ∀ Q ∈ S_nondeg, fib Q ≤ D := by
            intro Q hQ
            have hnot := (Finset.mem_filter.mp hQ).2.2
            rw [not_and_or] at hnot
            exact fiber_common_zeros_le f g Q hnot
          have hSnondeg_card : S_nondeg.card ≤ C_H * p ^ (k + 1) := by
            have hn_sub : n - 1 = k + 1 := by dsimp only [n]; omega
            calc S_nondeg.card
                ≤ (Finset.univ.filter fun Q : Fin n → ZMod p ↦ MvPolynomial.aeval Q H = 0).card :=
                  Finset.card_le_card fun Q hQ ↦
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hQ).2.1⟩
              _ ≤ C_H * p ^ (n - 1) := hH_bd p hp
              _ = C_H * p ^ (k + 1) := by rw [hn_sub]
          calc ∑ Q ∈ S_nondeg, fib Q
              ≤ ∑ _Q ∈ S_nondeg, D := Finset.sum_le_sum hfib_D
            _ = S_nondeg.card * D := by simp
            _ ≤ (C_H * p ^ (k + 1)) * D := Nat.mul_le_mul_right D hSnondeg_card
            _ = (C_H * D) * p ^ (k + 1) := by ring
        calc (Finset.univ.filter fun P : Fin (n + 1) → ZMod p ↦
              MvPolynomial.aeval P f = 0 ∧ MvPolynomial.aeval P g = 0).card
            ≤ C_pairs * p ^ (k + 1) + (C_H * D) * p ^ (k + 1) :=
              le_trans hpart (Nat.add_le_add hsum_deg hsum_nondeg)
          _ = (C_pairs + C_H * D) * p ^ (k + 1) := (Nat.add_mul _ _ _).symm
          _ ≤ C_tot * p ^ (k + 1) :=
              Nat.mul_le_mul_right _ ((le_max_right _ _).trans (le_max_right _ _))

/-- Subtype `Fintype.card` version of `card_common_zeros_of_isRelPrime`
(`v5_Submitted.tex:843-854`). -/
theorem fintypeCard_common_zeros_of_isRelPrime {m : ℕ} (hm : 2 ≤ m)
    {f g : MvPolynomial (Fin m) ℤ}
    (hcop : IsRelPrime (f.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ))) :
    ∃ C : ℕ, 0 < C ∧ ∀ (p : ℕ) [NeZero p], p.Prime →
      Fintype.card {P : Fin m → ZMod p //
        MvPolynomial.aeval P f = 0 ∧ MvPolynomial.aeval P g = 0} ≤ C * p ^ (m - 2) := by
  obtain ⟨C, hC, hbd⟩ := card_common_zeros_of_isRelPrime hm hcop
  refine ⟨C, hC, fun p _ hp ↦ ?_⟩
  rw [Fintype.card_subtype]
  exact hbd p hp

/-- `Nat.card` version of `card_common_zeros_of_isRelPrime` (`v5_Submitted.tex:843-854`). -/
theorem natCard_common_zeros_of_isRelPrime {m : ℕ} (hm : 2 ≤ m)
    {f g : MvPolynomial (Fin m) ℤ}
    (hcop : IsRelPrime (f.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ))) :
    ∃ C : ℕ, 0 < C ∧ ∀ (p : ℕ) [NeZero p], p.Prime →
      Nat.card {P : Fin m → ZMod p |
        MvPolynomial.aeval P f = 0 ∧ MvPolynomial.aeval P g = 0} ≤ C * p ^ (m - 2) := by
  obtain ⟨C, hC, hbd⟩ := fintypeCard_common_zeros_of_isRelPrime hm hcop
  refine ⟨C, hC, fun p _ hp ↦ ?_⟩
  rw [Nat.card_eq_fintype_card]
  exact hbd p hp

end Papers.arxiv_2408_15648
