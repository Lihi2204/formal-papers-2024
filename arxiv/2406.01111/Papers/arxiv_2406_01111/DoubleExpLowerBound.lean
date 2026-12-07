module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Hilgart, "On split families of Thue
   equations with linear recurrence sequences as factors", arXiv:2406.01111,
   https://arxiv.org/abs/2406.01111. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_01111.OrderUnits

/-!
# Double-Exponential Lower Bound for Non-Trivial Solutions

This module formalizes the beginning of Section 3 and all of Section 3.1 of Tobias Hilgart,
*"On split families of Thue equations with linear recurrence sequences as factors"*
(`arXiv:2406.01111v1`):

1. **Classification of $|y| \le 1$ (`mem_trivialSolutions_of_abs_y_le_one`)**: for $n \ge N_0$
   where $G_0(n), \dots, G_{d-1}(n)$ are pairwise distinct ($d \ge 4$), every solution of
   $f_n(x, y) = \pm 1$ with $|y| \le 1$ belongs to `trivialSolutions`, so every non-trivial
   solution satisfies $|y| \ge 2$.
2. **Solution type $j$ and $\beta^{(i)} = x - \alpha^{(i)}(n) y$ (Eqs. (6)–(8))**: choosing $j$
   minimizing $|\beta^{(j)}|$, we obtain
   $|\beta^{(i)}| \ge \frac{1}{2}|y||\alpha^{(j)} - \alpha^{(i)}|$ for $i \ne j$,
   $|\beta^{(j)}| = O(|y|^{-1}\gamma_\epsilon(j)^{-n})$, and the repaired identity
   $\log|\beta^{(i)}| = \log|y| + \log|\eta_j^{(i)}| + O(\gamma_\epsilon(j)^{-n})$
   (see `README.md`, `## Formalization Notes`, for the dropped $y$ factor at
   `main.tex:395`).
3. **Unit lattice representation & Cramer's rule (Eqs. (9)–(11))**: expressing
   $\beta \in \mathcal{O}_n^\times$ in the subgroup
   $G_n = \langle -1, \eta_0^{(0)}, \dots, \eta_{d-2}^{(0)} \rangle$ of index $I_n$ and applying
   Cramer's rule to the $(d - 1) \times (d - 1)$ system indexed by $i \ne j$.
4. **Determinant asymptotics and double-exponential lower bound (Eqs. (15)–(16))**: analyzing
   Case $j \le d - 3$ (`eq:logyboundgoodj`, $\log|y| = \Omega(n^{-(d-4)}|\gamma / \delta_{d-1}|^n)$)
   and Case $j \in \{d - 2, d - 1\}$ (`eq:logyboundbadj`,
   $\log|y| = \Omega(n^{-(d-4)}(\gamma / \gamma_{d-3})^n)$).
-/

public section

open Filter Module NumberField NumberField.InfinitePlace NumberField.Units
open Polynomial TauCeti.GlobalNumberFields TauCeti.NumberField TauCeti.NumberField.Units
open scoped BigOperators NumberField

namespace Papers.arxiv_2406_01111

namespace SplitRecurrenceFamily

variable {d : ℕ} (F : SplitRecurrenceFamily d)

/-! ### Classification of Solutions with $|y| \le 1$ -/

/-- No $d \ge 4$ pairwise distinct integers can have product $\pm 2$, since $2$ has only the
four divisors $\{-2, -1, 1, 2\}$ whose product is $(-2)(-1)(1)(2) = 4 \ne \pm 2$. -/
private theorem prod_ne_pm_two_of_injective {d : ℕ} (hd : 4 ≤ d) {a : Fin d → ℤ}
    (ha : Function.Injective a) :
    |(∏ i : Fin d, a i)| ≠ 2 := by
  intro hprod
  have hmem_div : ∀ i : Fin d, a i ∈ ({-2, -1, 1, 2} : Finset ℤ) := by
    intro i
    have hdvd : a i ∣ ∏ k : Fin d, a k :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hdvd2 : a i ∣ (2 : ℤ) := by
      rcases abs_cases (∏ k : Fin d, a k) with ⟨h, _⟩ | ⟨h, _⟩
      · rw [← hprod, h]; exact hdvd
      · rw [← hprod, h]; exact dvd_neg.mpr hdvd
    have hle : |a i| ≤ 2 := by
      refine Int.le_of_dvd (by norm_num) ?_
      rcases abs_cases (a i) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      · exact hdvd2
      · exact neg_dvd.mpr hdvd2
    have hne0 : a i ≠ 0 := by
      intro h0; rw [h0] at hdvd2; norm_num at hdvd2
    rw [abs_le] at hle
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hsub : Finset.univ.image a ⊆ ({-2, -1, 1, 2} : Finset ℤ) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact hmem_div i
  have hcard_le : d ≤ 4 := by
    calc d = Fintype.card (Fin d) := (Fintype.card_fin d).symm
      _ = (Finset.univ.image a).card := (Finset.card_image_of_injective _ ha).symm
      _ ≤ ({-2, -1, 1, 2} : Finset ℤ).card := Finset.card_le_card hsub
      _ ≤ 4 := by decide
  have hd4 : d = 4 := by omega
  subst hd4
  have heq_set : Finset.univ.image a = ({-2, -1, 1, 2} : Finset ℤ) :=
    Finset.eq_of_subset_of_card_le hsub (by simp [Finset.card_image_of_injective _ ha])
  have hprod_eq : ∏ i : Fin 4, a i = ∏ x ∈ ({-2, -1, 1, 2} : Finset ℤ), x := by
    rw [← heq_set, Finset.prod_image (fun i _ j _ h ↦ ha h)]
  have hfour : (∏ x ∈ ({-2, -1, 1, 2} : Finset ℤ), x) = 4 := by decide
  rw [hprod_eq, hfour] at hprod
  norm_num at hprod

/-- For $n \ge \text{rootThreshold}$, every solution $(x, y)$ of $|f_n(x, y)| = 1$ with $|y| \le 1$
belongs to `trivialSolutions d F.G n`. -/
theorem mem_trivialSolutions_of_abs_y_le_one {n : ℕ} (hn : F.rootThreshold ≤ n)
    {x y : ℤ} (hsol : |thueSplitEval d F.G n x y| = 1) (hy : |y| ≤ 1) :
    (x, y) ∈ trivialSolutions d F.G n := by
  have hd := F.hd
  have hy_cases : y = 0 ∨ y = 1 ∨ y = -1 := by
    rw [abs_le] at hy; omega
  rcases hy_cases with rfl | rfl | rfl
  · rw [thueSplitEval_def] at hsol
    simp only [mul_zero, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      zero_pow (by omega : d ≠ 0), abs_pow] at hsol
    have hx1 : |x| = 1 := by
      rcases eq_or_ne |x| 0 with h0 | hne
      · rw [h0, zero_pow (by omega : d ≠ 0)] at hsol; norm_num at hsol
      · have hpos : 1 ≤ |x| := Int.one_le_abs (abs_ne_zero.mp hne)
        by_contra hne1
        have h2 : 2 ≤ |x| := lt_of_le_of_ne hpos (Ne.symm hne1)
        have hpow : (2 : ℤ) ^ d ≤ |x| ^ d := pow_le_pow_left₀ (by norm_num) h2 d
        have hd2 : (2 : ℤ) ^ 4 ≤ (2 : ℤ) ^ d := pow_le_pow_right₀ (by norm_num) hd
        omega
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hx1 with rfl | rfl
    · simp
    · simp
  · rw [thueSplitEval_def] at hsol
    simp only [mul_one, one_pow] at hsol
    set P : ℤ := ∏ i : Fin d, (x - F.G i n)
    have hP_cases : P = 0 ∨ P = 2 := by
      rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hsol with h1 | hm1 <;> omega
    rcases hP_cases with h0 | h2
    · obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp h0
      have hxi : x = F.G i n := sub_eq_zero.mp hi
      subst hxi
      exact Or.inr (Set.mem_iUnion.mpr ⟨i, Or.inl rfl⟩)
    · exfalso
      have hinj : Function.Injective (fun i : Fin d ↦ x - F.G i n) :=
        fun i j h ↦ (F.rootThreshold_spec hn).1 (sub_right_inj.mp h)
      have habs2 : |P| = 2 := by rw [h2]; norm_num
      exact prod_ne_pm_two_of_injective hd hinj habs2
  · rw [thueSplitEval_def] at hsol
    simp only [mul_neg_one, sub_neg_eq_add] at hsol
    set P : ℤ := ∏ i : Fin d, (x + F.G i n)
    have hneg1 : (-1 : ℤ) ^ d = 1 ∨ (-1 : ℤ) ^ d = -1 := neg_one_pow_eq_or ℤ d
    have hP_cases : P = 0 ∨ |P| = 2 := by
      rcases hneg1 with h1 | hm1
      · rw [h1] at hsol
        rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hsol with h | h
        · right; rw [show P = 2 by omega]; norm_num
        · left; omega
      · rw [hm1] at hsol
        rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hsol with h | h
        · left; omega
        · right; rw [show P = -2 by omega]; norm_num
    rcases hP_cases with h0 | habs2
    · obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp h0
      have hxi : x = -F.G i n := eq_neg_of_add_eq_zero_left hi
      subst hxi
      exact Or.inr (Set.mem_iUnion.mpr ⟨i, Or.inr rfl⟩)
    · exfalso
      have hinj : Function.Injective (fun i : Fin d ↦ x + F.G i n) :=
        fun i j h ↦ (F.rootThreshold_spec hn).1 (add_left_cancel h)
      exact prod_ne_pm_two_of_injective hd hinj habs2

/-- For $n \ge \text{rootThreshold}$, every non-trivial solution $(x, y)$ of $|f_n(x, y)| = 1$
satisfies $2 \le |y|$. -/
theorem two_le_abs_y_of_not_mem_trivialSolutions {n : ℕ} (hn : F.rootThreshold ≤ n)
    {x y : ℤ} (hsol : |thueSplitEval d F.G n x y| = 1)
    (hnt : (x, y) ∉ trivialSolutions d F.G n) :
    2 ≤ |y| := by
  by_contra hlt
  exact hnt (F.mem_trivialSolutions_of_abs_y_le_one hn hsol (by omega))

/-! ### Linear Forms $\beta^{(i)} = x - \alpha^{(i)} y$ and Solution Type $j$ -/

/-- The conjugate linear form $\beta^{(i)}(n, x, y) = x - \alpha^{(i)}(n) y \in \mathbb{R}$. -/
@[expose] noncomputable def betaConj (n : ℕ) (x y : ℤ) (i : Fin d) : ℝ :=
  (x : ℝ) - F.approxRoot n i * (y : ℝ)

theorem betaConj_def (n : ℕ) (x y : ℤ) (i : Fin d) :
    F.betaConj n x y i = (x : ℝ) - F.approxRoot n i * (y : ℝ) := rfl

/-- Product identity: $\prod_{i=0}^{d-1} \beta^{(i)}(n, x, y) = f_n(x, y)$ for
$n \ge \text{rootThreshold}$. -/
theorem prod_betaConj_eq {n : ℕ} (hn : F.rootThreshold ≤ n) (x y : ℤ) :
    ∏ i : Fin d, F.betaConj n x y i = (thueSplitEval d F.G n x y : ℝ) := by
  have hd := F.hd
  by_cases hy0 : y = 0
  · subst hy0
    simp [betaConj, thueSplitEval_def, zero_pow (by omega : d ≠ 0)]
  · have hyR : (y : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hy0
    have hpoly := F.thueSplitUnivar_map_eq_prod (RingHom.id ℝ) hn
    have hev := congrArg (fun p : ℝ[X] ↦ p.eval ((x : ℝ) / (y : ℝ))) hpoly
    simp only [Polynomial.eval_map, RingHom.id_comp, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, RingHom.id_apply] at hev
    have hmul : (y : ℝ) ^ d * ∏ i : Fin d, ((x : ℝ) / (y : ℝ) - F.approxRoot n i) =
        ∏ i : Fin d, F.betaConj n x y i := by
      have hpow_prod : (y : ℝ) ^ d = ∏ _i : Fin d, (y : ℝ) := by simp
      rw [hpow_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp [betaConj]
      field_simp [hyR]
    have hlhs : (y : ℝ) ^ d * ((thueSplitUnivar d F.G n).eval₂ (Int.castRingHom ℝ)
        ((x : ℝ) / (y : ℝ))) = (thueSplitEval d F.G n x y : ℝ) := by
      rw [thueSplitUnivar_def, thueSplitEval_def]
      have hprod_ev : (∏ i : Fin d, (X - C (F.G i n))).eval₂ (Int.castRingHom ℝ)
          ((x : ℝ) / (y : ℝ)) = ∏ i : Fin d, ((x : ℝ) / (y : ℝ) - (F.G i n : ℝ)) := by
        change Polynomial.eval₂RingHom (Int.castRingHom ℝ) ((x : ℝ) / (y : ℝ))
          (∏ i : Fin d, (X - C (F.G i n))) = _
        rw [map_prod]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        change (X - C (F.G i n)).eval₂ (Int.castRingHom ℝ) ((x : ℝ) / (y : ℝ)) = _
        rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
        simp
      rw [Polynomial.eval₂_sub, hprod_ev, Polynomial.eval₂_one, mul_sub, mul_one]
      push_cast
      congr 1
      have hpow_prod : (y : ℝ) ^ d = ∏ _i : Fin d, (y : ℝ) := by simp
      rw [hpow_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      field_simp [hyR]
    rw [← hmul, ← hev, hlhs]

/-- For a solution $(x, y, n)$ with $|f_n(x, y)| = 1$ and $n \ge \text{rootThreshold}$, every
$\beta^{(i)}(n, x, y)$ is nonzero. -/
theorem betaConj_ne_zero {n : ℕ} (hn : F.rootThreshold ≤ n)
    {x y : ℤ} (hsol : |thueSplitEval d F.G n x y| = 1) (i : Fin d) :
    F.betaConj n x y i ≠ 0 := by
  intro h0
  have hprod := F.prod_betaConj_eq hn x y
  have hzero : ∏ k : Fin d, F.betaConj n x y k = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) h0
  rw [hzero] at hprod
  have h1 : |(thueSplitEval d F.G n x y : ℝ)| = 1 := by exact_mod_cast hsol
  rw [← hprod, abs_zero] at h1
  norm_num at h1

/-- The algebraic integer $\beta = x - \alpha y \in \mathcal{O}_n = \mathbb{Z}[\alpha]$ inside
$K_n$, which is a unit of $\mathcal{O}_n^\times$ whenever $|f_n(x, y)| = 1$. -/
noncomputable def betaUnit {n : ℕ} (hn : F.rootThreshold ≤ n)
    {x y : ℤ} (hsol : |thueSplitEval d F.G n x y| = 1) :
    have : Fact (Irreducible (F.polyQ n)) := ⟨F.irreducible_polyQ hn⟩
    (𝓞 (F.FieldK n))ˣ := by
  have : Fact (Irreducible (F.polyQ n)) := ⟨F.irreducible_polyQ hn⟩
  have hfinK := (F.finrank_and_isTotallyReal_fieldK hn).1
  have htotK := (F.finrank_and_isTotallyReal_fieldK hn).2
  let βVal : F.FieldK n := (x : F.FieldK n) - F.alphaGen n * (y : F.FieldK n)
  have hβ_int : IsIntegral ℤ βVal :=
    (isIntegral_intCast x).sub ((F.isIntegral_alphaGen n).mul (isIntegral_intCast y))
  have hemb : ∀ i : Fin d, F.realEmbeddingK hn i βVal = F.betaConj n x y i := by
    intro i
    dsimp [βVal, betaConj]
    rw [alphaGen_def]
    simp only [map_sub, map_mul, map_intCast, F.realEmbeddingK_root hn]
  -- By the product of all `d` complex embeddings,
  -- `Algebra.norm ℚ βVal = thueSplitEval d F.G n x y = ±1`
  have hnorm_prod : Algebra.norm ℚ βVal = (thueSplitEval d F.G n x y : ℚ) := by
    apply RingHom.injective (algebraMap ℚ ℂ)
    rw [Algebra.norm_eq_prod_embeddings ℚ ℂ βVal]
    let eRingEmb : Fin d ≃ (F.FieldK n →+* ℂ) :=
      { toFun := fun i ↦ Complex.ofRealHom.comp (F.realEmbeddingK hn i)
        invFun := fun φ ↦ (F.equivPlaceK hn).symm (InfinitePlace.mk φ)
        left_inv := fun i ↦ Equiv.symm_apply_apply (F.equivPlaceK hn) i
        right_inv := fun φ ↦ by
          set p := (F.equivPlaceK hn).symm (InfinitePlace.mk φ)
          have hp : F.equivPlaceK hn p = InfinitePlace.mk φ := Equiv.apply_symm_apply _ _
          have hconj : ComplexEmbedding.conjugate
              (Complex.ofRealHom.comp (F.realEmbeddingK hn p)) =
              Complex.ofRealHom.comp (F.realEmbeddingK hn p) :=
            RingHom.ext fun z ↦ Complex.conj_ofReal (F.realEmbeddingK hn p z)
          rcases InfinitePlace.mk_eq_iff.mp hp with h | h
          · exact h
          · rwa [hconj] at h }
    let eEmb : Fin d ≃ (F.FieldK n →ₐ[ℚ] ℂ) :=
      eRingEmb.trans (RingHom.equivRatAlgHom (F.FieldK n) ℂ)
    have hprod_emb : (∏ σ : F.FieldK n →ₐ[ℚ] ℂ, σ βVal) =
        ∏ i : Fin d, Complex.ofRealHom (F.realEmbeddingK hn i βVal) := by
      refine Eq.trans ?_ (Fintype.prod_equiv eEmb
        (fun i ↦ Complex.ofRealHom (F.realEmbeddingK hn i βVal))
        (fun σ : F.FieldK n →ₐ[ℚ] ℂ ↦ σ βVal) (fun _ ↦ rfl)).symm
      congr 1
    refine hprod_emb.trans ?_
    change (∏ i : Fin d, Complex.ofRealHom (F.realEmbeddingK hn i βVal)) =
      algebraMap ℚ ℂ (thueSplitEval d F.G n x y : ℚ)
    simp only [hemb, Complex.ofRealHom_eq_coe, ← Complex.ofReal_prod,
      F.prod_betaConj_eq hn x y, Complex.ofReal_intCast, map_intCast]
  let βO : 𝓞 (F.FieldK n) := ⟨βVal, hβ_int⟩
  have hnorm_ring :
      NumberField.RingOfIntegers.norm ℚ βO = (thueSplitEval d F.G n x y : 𝓞 ℚ) := by
    ext
    rw [NumberField.RingOfIntegers.coe_norm]
    change Algebra.norm ℚ βVal = _
    rw [hnorm_prod]
    simp
  have hunitZ : IsUnit βO := by
    rw [← NumberField.RingOfIntegers.isUnit_norm ℚ (F := F.FieldK n), hnorm_ring]
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hsol with h1 | hm1
    · rw [h1, Int.cast_one]; exact isUnit_one
    · rw [hm1, Int.cast_neg, Int.cast_one]; exact isUnit_one.neg
  exact hunitZ.unit

@[simp]
theorem realEmbeddingK_betaUnit {n : ℕ} (hn : F.rootThreshold ≤ n)
    {x y : ℤ} (hsol : |thueSplitEval d F.G n x y| = 1) (i : Fin d) :
    have : Fact (Irreducible (F.polyQ n)) := ⟨F.irreducible_polyQ hn⟩
    F.realEmbeddingK hn i ((F.betaUnit hn hsol : (𝓞 (F.FieldK n))ˣ) : F.FieldK n) =
      F.betaConj n x y i := by
  have : Fact (Irreducible (F.polyQ n)) := ⟨F.irreducible_polyQ hn⟩
  change F.realEmbeddingK hn i ((x : F.FieldK n) - F.alphaGen n * (y : F.FieldK n)) =
    F.betaConj n x y i
  dsimp [betaConj]
  rw [alphaGen_def]
  simp only [map_sub, map_mul, map_intCast, F.realEmbeddingK_root hn]

/-- A solution $(x, y)$ has **type $j$** if $|\beta^{(j)}(n, x, y)|$ minimizes
$|\beta^{(i)}(n, x, y)|$ over all $i \in \text{Fin } d$. -/
@[expose] def IsSolutionType (n : ℕ) (x y : ℤ) (j : Fin d) : Prop :=
  ∀ i : Fin d, |F.betaConj n x y j| ≤ |F.betaConj n x y i|

/-- Every $(n, x, y)$ admits at least one solution type $j \in \text{Fin } d$. -/
theorem exists_solutionType (n : ℕ) (x y : ℤ) :
    ∃ j : Fin d, F.IsSolutionType n x y j := by
  have hfin_ne : (Finset.univ : Finset (Fin d)).Nonempty :=
    ⟨⟨0, by have := F.hd; omega⟩, Finset.mem_univ _⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ (fun i : Fin d ↦ |F.betaConj n x y i|)
    hfin_ne
  exact ⟨j, fun i ↦ hj i (Finset.mem_univ i)⟩

/-- **Equation (6) (`eq:betailowerbound`)**: if $(x, y)$ has type $j$, then for every $i \ne j$,
$2 |\beta^{(i)}(n, x, y)| \ge |y| |\alpha^{(j)}(n) - \alpha^{(i)}(n)|$. -/
theorem betaConj_lower_of_ne_type {n : ℕ} {x y : ℤ} {j : Fin d}
    (hj : F.IsSolutionType n x y j) (i : Fin d) :
    |(y : ℝ)| * |F.approxRoot n j - F.approxRoot n i| ≤ 2 * |F.betaConj n x y i| := by
  have hdiff : (y : ℝ) * (F.approxRoot n j - F.approxRoot n i) =
      F.betaConj n x y i - F.betaConj n x y j := by
    dsimp [betaConj]; ring
  rw [← abs_mul, hdiff]
  calc |F.betaConj n x y i - F.betaConj n x y j|
      ≤ |F.betaConj n x y i| + |F.betaConj n x y j| := abs_sub _ _
    _ ≤ |F.betaConj n x y i| + |F.betaConj n x y i| := by linarith [hj i]
    _ = 2 * |F.betaConj n x y i| := by ring

/-- For $j < d - 2$, $\gamma_\epsilon(j) \ge \gamma^2$. -/
theorem topRoot_sq_le_gammaEps_of_lt {j : Fin d} (hj : j.1 < d - 2) :
    F.topRoot ^ 2 ≤ F.gammaEps j := by
  have hd := F.hd
  rw [gammaEps_def, ite_eq_left hj]
  have h1 : 1 ≤ (F.γ j) ^ j.1 := by
    rcases eq_or_ne j.1 0 with h0 | h0
    · rw [h0, pow_zero]
    · exact one_le_pow₀ (F.one_le_γ_of_one_le (by omega))
  have h2 : 1 ≤ ∏ k ∈ Finset.univ.filter fun k : Fin d ↦ j.1 < k.1 ∧ k.1 < d - 2, F.γ k := by
    suffices hgen : ∀ s : Finset (Fin d),
        s ⊆ (Finset.univ.filter fun k : Fin d ↦ j.1 < k.1 ∧ k.1 < d - 2) →
        1 ≤ ∏ k ∈ s, F.γ k from hgen _ (Finset.Subset.refl _)
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hsub
      rw [Finset.prod_insert ha]
      have ha' := (Finset.mem_filter.mp (hsub (Finset.mem_insert_self a s))).2
      exact one_le_mul_of_one_le_of_one_le (F.one_le_γ_of_one_le (by omega))
        (ih (Finset.Subset.trans (Finset.subset_insert a s) hsub))
  calc F.topRoot ^ 2 = 1 * 1 * F.topRoot ^ 2 := by ring
    _ ≤ (F.γ j) ^ j.1 *
        (∏ k ∈ Finset.univ.filter fun k : Fin d ↦ j.1 < k.1 ∧ k.1 < d - 2, F.γ k) *
        F.topRoot ^ 2 := by
      gcongr

/-- For $j \in \{d - 2, d - 1\}$, $\gamma_\epsilon(j) \ge \gamma^2 |\delta_{d-1}| > \gamma$. -/
theorem topRoot_sq_mul_abs_δLast_le_gammaEps {j : Fin d} (hj : d - 2 ≤ j.1) :
    F.topRoot ^ 2 * |F.δLast| ≤ F.gammaEps j := by
  have hd := F.hd
  have htop := F.one_le_anteRoot_and_one_lt_topRoot.2
  rw [gammaEps_def, ite_eq_right (by omega)]
  have hd2 : 2 ≤ d - 2 := by omega
  have hpow : F.topRoot ^ 2 ≤ F.topRoot ^ (d - 2) :=
    pow_le_pow_right₀ htop.le hd2
  exact mul_le_mul_of_nonneg_right hpow (abs_nonneg _)

/-- For every $j \in \text{Fin } d$, $\gamma \le \gamma_\epsilon(j)$. -/
theorem topRoot_le_gammaEps (j : Fin d) : F.topRoot ≤ F.gammaEps j := by
  have htop_gt1 : 1 < F.topRoot := F.one_le_anteRoot_and_one_lt_topRoot.2
  by_cases hj : j.1 < d - 2
  · have h1 := F.topRoot_sq_le_gammaEps_of_lt hj
    have hsq : F.topRoot ≤ F.topRoot ^ 2 := by nlinarith
    exact hsq.trans h1
  · have h1 := F.topRoot_sq_mul_abs_δLast_le_gammaEps (j := j) (by omega)
    have h2 : F.topRoot ≤ F.topRoot * (F.topRoot * |F.δLast|) :=
      le_mul_of_one_le_right (zero_le_one.trans htop_gt1.le) F.one_lt_topRoot_mul_abs_δLast.le
    calc F.topRoot ≤ F.topRoot * (F.topRoot * |F.δLast|) := h2
      _ = F.topRoot ^ 2 * |F.δLast| := by ring
      _ ≤ F.gammaEps j := h1

/-- **Equation (7) (`eq:betajupperbound`)**: there exist constants $C_7 > 0$ and $N_7$ such that
for all $n \ge N_7$, every solution $(x, y)$ of $|f_n(x, y)| = 1$ of type $j$ with $y \ne 0$
satisfies $|\beta^{(j)}(n, x, y)| \le C_7 / (|y|^{d-1} \gamma_\epsilon(j)^n) \le
C_7 / (|y| \gamma_\epsilon(j)^n)$. -/
theorem betaConj_type_upper :
    ∃ C > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {x y : ℤ},
      |thueSplitEval d F.G n x y| = 1 → y ≠ 0 →
      ∀ {j : Fin d}, F.IsSolutionType n x y j →
        |F.betaConj n x y j| ≤ C / (|(y : ℝ)| * (F.gammaEps j) ^ n) := by
  have hd := F.hd
  have hpair : ∀ j i : Fin d, i ≠ j →
      ∃ c > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀,
        c * (if ({j.1, i.1} : Set ℕ) = {d - 2, d - 1} then |F.δLast|
          else max (F.γ j) (F.γ i)) ^ n ≤ |F.approxRoot n j - F.approxRoot n i| :=
    fun j i hij ↦ F.cor_rootbounds_sub hij.symm
  let cProd (j : Fin d) : ℝ := ∏ i ∈ Finset.univ.erase j,
    if h : i ≠ j then Classical.choose (hpair j i h) else 1
  have hcProd_pos : ∀ j : Fin d, 0 < cProd j := by
    intro j
    refine Finset.prod_pos fun i hi ↦ ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    rw [dite_eq_left_of_eq_true (eq_true hij)]
    exact (Classical.choose_spec (hpair j i hij)).1
  let nMax : ℕ := max F.rootThreshold
    (Finset.univ.sup fun j : Fin d ↦ Finset.univ.sup fun i : Fin d ↦
      if h : i ≠ j then Classical.choose (Classical.choose_spec (hpair j i h)).2 else 0)
  have hfin_ne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let cMin : ℝ := Finset.univ.inf' hfin_ne cProd
  have hcMin_pos : 0 < cMin := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hcProd_pos j
  refine ⟨(2 : ℝ) ^ (d - 1) / cMin, by positivity, nMax, fun n hn x y hsol hy0 j hj ↦ ?_⟩
  have hn_rt : F.rootThreshold ≤ n := le_trans (le_max_left _ _) hn
  have hy_pos : (0 : ℝ) < |(y : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hy0)
  have hy_ge1 : (1 : ℝ) ≤ |(y : ℝ)| := by exact_mod_cast Int.one_le_abs hy0
  have hγe_pos : 0 < F.gammaEps j := F.gammaEps_pos j
  have hprod1 : |F.betaConj n x y j| * ∏ i ∈ Finset.univ.erase j, |F.betaConj n x y i| = 1 := by
    rw [Finset.mul_prod_erase Finset.univ (fun i : Fin d ↦ |F.betaConj n x y i|)
        (Finset.mem_univ j), ← Finset.abs_prod, F.prod_betaConj_eq hn_rt x y]
    exact_mod_cast hsol
  have hprod_ge :
      (∏ i ∈ Finset.univ.erase j, |(y : ℝ)| * |F.approxRoot n j - F.approxRoot n i|) ≤
        (2 : ℝ) ^ (d - 1) * ∏ i ∈ Finset.univ.erase j, |F.betaConj n x y i| := by
    have hcard : (Finset.univ.erase j).card = d - 1 := by simp
    rw [← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ F.betaConj_lower_of_ne_type hj i
  have hbase_prod :
      cMin * (F.gammaEps j) ^ n ≤
        ∏ i ∈ Finset.univ.erase j, |F.approxRoot n j - F.approxRoot n i| := by
    have hbase_eq := F.prod_pairBase_eq_gammaEps j
    have h1 : cProd j * (F.gammaEps j) ^ n ≤
        ∏ i ∈ Finset.univ.erase j, |F.approxRoot n j - F.approxRoot n i| := by
      conv_lhs =>
        arg 2
        rw [← hbase_eq, ← Finset.prod_pow]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun i hi ↦ ?_) fun i hi ↦ ?_
      · have hij : i ≠ j := (Finset.mem_erase.mp hi).1
        rw [dite_eq_left_of_eq_true (eq_true hij)]
        have hc := (Classical.choose_spec (hpair j i hij)).1
        have hpb : 0 ≤ (if ({j.1, i.1} : Set ℕ) = {d - 2, d - 1} then |F.δLast|
            else max (F.γ j) (F.γ i)) := by
          split_ifs
          · exact abs_nonneg _
          · exact le_max_of_le_left (F.γ_nonneg j)
        exact mul_nonneg hc.le (pow_nonneg hpb n)
      · have hij : i ≠ j := (Finset.mem_erase.mp hi).1
        rw [dite_eq_left_of_eq_true (eq_true hij)]
        have hspec := (Classical.choose_spec (Classical.choose_spec (hpair j i hij)).2)
        have hni : Classical.choose (Classical.choose_spec (hpair j i hij)).2 ≤ n := by
          have h1 : (if h : i ≠ j then
              Classical.choose (Classical.choose_spec (hpair j i h)).2 else 0) ≤ nMax := by
            refine le_trans ?_ (le_max_right _ _)
            exact le_trans
              (Finset.le_sup (f := fun i : Fin d ↦
                if h : i ≠ j then Classical.choose (Classical.choose_spec (hpair j i h)).2 else 0)
                (Finset.mem_univ i))
              (Finset.le_sup (f := fun j : Fin d ↦ Finset.univ.sup fun i : Fin d ↦
                if h : i ≠ j then Classical.choose (Classical.choose_spec (hpair j i h)).2 else 0)
                (Finset.mem_univ j))
          rw [dite_eq_left_of_eq_true (eq_true hij)] at h1
          exact h1.trans hn
        exact hspec n hni
    have hc_le : cMin ≤ cProd j := Finset.inf'_le cProd (Finset.mem_univ j)
    exact (mul_le_mul_of_nonneg_right hc_le (pow_nonneg hγe_pos.le n)).trans h1
  have hfull_ge :
      |(y : ℝ)| * cMin * (F.gammaEps j) ^ n ≤
        (2 : ℝ) ^ (d - 1) * ∏ i ∈ Finset.univ.erase j, |F.betaConj n x y i| := by
    have hcard : (Finset.univ.erase j).card = d - 1 := by simp
    have hprod_y : (∏ i ∈ Finset.univ.erase j, |(y : ℝ)| * |F.approxRoot n j - F.approxRoot n i|) =
        |(y : ℝ)| ^ (d - 1) * ∏ i ∈ Finset.univ.erase j, |F.approxRoot n j - F.approxRoot n i| := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
    have hy_pow : |(y : ℝ)| ≤ |(y : ℝ)| ^ (d - 1) :=
      le_self_pow₀ hy_ge1 (by omega : d - 1 ≠ 0)
    calc |(y : ℝ)| * cMin * (F.gammaEps j) ^ n
        = |(y : ℝ)| * (cMin * (F.gammaEps j) ^ n) := by ring
      _ ≤ |(y : ℝ)| ^ (d - 1) *
            ∏ i ∈ Finset.univ.erase j, |F.approxRoot n j - F.approxRoot n i| :=
          mul_le_mul hy_pow hbase_prod (by positivity) (by positivity)
      _ = ∏ i ∈ Finset.univ.erase j, |(y : ℝ)| * |F.approxRoot n j - F.approxRoot n i| :=
          hprod_y.symm
      _ ≤ (2 : ℝ) ^ (d - 1) * ∏ i ∈ Finset.univ.erase j, |F.betaConj n x y i| := hprod_ge
  have hden_pos : 0 < |(y : ℝ)| * (F.gammaEps j) ^ n :=
    mul_pos hy_pos (pow_pos (F.gammaEps_pos j) n)
  rw [le_div_iff₀ hden_pos]
  have hmul_pos : 0 < |(y : ℝ)| * cMin * (F.gammaEps j) ^ n := by positivity
  calc |F.betaConj n x y j| * (|(y : ℝ)| * (F.gammaEps j) ^ n)
      = (|F.betaConj n x y j| * (|(y : ℝ)| * cMin * (F.gammaEps j) ^ n)) / cMin := by
        field_simp [hcMin_pos.ne']
    _ ≤ (|F.betaConj n x y j| *
          ((2 : ℝ) ^ (d - 1) * ∏ i ∈ Finset.univ.erase j, |F.betaConj n x y i|)) / cMin := by
        gcongr
    _ = ((2 : ℝ) ^ (d - 1) *
          (|F.betaConj n x y j| * ∏ i ∈ Finset.univ.erase j, |F.betaConj n x y i|)) / cMin := by
        ring
    _ = (2 : ℝ) ^ (d - 1) / cMin := by rw [hprod1, mul_one]

/-- **Equation (8) (`eq:betaibylogy`, repaired)**: for $i \ne j$,
$\log|\beta^{(i)}(n, x, y)| =
\log|y| + \log|\eta_j^{(i)}(n)| + O(\gamma_\epsilon(j)^{-n})$
(removing the spurious $|y|^{-1}$ in `main.tex:400` caused by omitting $y$ at `main.tex:395`). -/
theorem log_abs_betaConj_approx :
    ∃ C > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {x y : ℤ},
      |thueSplitEval d F.G n x y| = 1 → 2 ≤ |y| →
      ∀ {j : Fin d}, F.IsSolutionType n x y j →
        ∀ i : Fin d, i ≠ j →
          |Real.log |F.betaConj n x y i| - (Real.log |(y : ℝ)| + Real.log |F.eta n i j|)| ≤
            C / (F.gammaEps j) ^ n := by
  obtain ⟨C₇, hC₇, n₇, hn₇⟩ := F.betaConj_type_upper
  choose cDiag hcDiag nDiag hnDiag using F.eta_diag_isBigO
  have hfin_ne : (Finset.univ : Finset (Fin d)).Nonempty :=
    ⟨⟨0, by have := F.hd; omega⟩, Finset.mem_univ _⟩
  let CdiagMax : ℝ := Finset.univ.sup' hfin_ne cDiag
  have hCdiagMax_pos : 0 < CdiagMax := by
    obtain ⟨j, hj⟩ := hfin_ne
    exact lt_of_lt_of_le (hcDiag j) (Finset.le_sup' cDiag hj)
  let Ndiag : ℕ := Finset.univ.sup nDiag
  let K : ℝ := (4 / 3 : ℝ) * (C₇ + CdiagMax)
  have hK_pos : 0 < K := by positivity
  -- Choose `N₁` so that `K / (gammaEps j)^n ≤ 1 / 2` for all `j` and `n ≥ N₁`
  have hex_N₁ : ∀ j : Fin d, ∃ n₁ : ℕ, ∀ n ≥ n₁,
      K / (F.gammaEps j) ^ n ≤ 1 / 2 := by
    intro j
    have hγ_gt1 : 1 < F.gammaEps j := F.one_lt_gammaEps j
    have hγ_pos : 0 < F.gammaEps j := F.gammaEps_pos j
    obtain ⟨n₁, hn₁⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (2 * K) by positivity)
      ((inv_lt_one₀ hγ_pos).mpr hγ_gt1)
    refine ⟨n₁, fun n hn ↦ ?_⟩
    have hp : ((F.gammaEps j)⁻¹) ^ n ≤ 1 / (2 * K) :=
      (pow_le_pow_of_le_one (inv_nonneg.mpr hγ_pos.le)
        ((inv_lt_one₀ hγ_pos).mpr hγ_gt1).le hn).trans hn₁.le
    rw [inv_pow] at hp
    have hK_le : 2 * K ≤ (F.gammaEps j) ^ n := by
      have h1 := one_div_le_one_div_of_le (by positivity) hp
      simp only [one_div, inv_inv] at h1
      exact h1
    rw [div_le_div_iff₀ (by positivity) zero_lt_two]
    linarith
  choose n₁ hn₁ using hex_N₁
  let N₁ : ℕ := Finset.univ.sup n₁
  refine ⟨2 * K, by positivity, max (max F.rootThreshold n₇) (max Ndiag N₁),
    fun n hn x y hsol hy2 j hj i hij ↦ ?_⟩
  have hn_rt : F.rootThreshold ≤ n := le_trans (le_max_left _ _) (le_of_max_le_left hn)
  have hn_n₇ : n₇ ≤ n := le_trans (le_max_right _ _) (le_of_max_le_left hn)
  have hn_Nd : Ndiag ≤ n := le_trans (le_max_left _ _) (le_of_max_le_right hn)
  have hn_N₁ : N₁ ≤ n := le_trans (le_max_right _ _) (le_of_max_le_right hn)
  have hy0 : y ≠ 0 := by
    intro h0; subst h0; simp at hy2
  have hy_ge2 : (2 : ℝ) ≤ |(y : ℝ)| := by exact_mod_cast hy2
  have hy_pos : (0 : ℝ) < |(y : ℝ)| := by linarith
  have hγe_pos : 0 < F.gammaEps j := F.gammaEps_pos j
  have hβj : |F.betaConj n x y j| ≤ C₇ / (|(y : ℝ)| * (F.gammaEps j) ^ n) :=
    hn₇ n hn_n₇ hsol hy0 hj
  have hηjj : |F.eta n j j| ≤ CdiagMax * ((F.gammaEps j)⁻¹) ^ n := by
    have h1 := hnDiag j n ((Finset.le_sup (Finset.mem_univ j)).trans hn_Nd)
    dsimp only at h1
    have hc_le : cDiag j ≤ CdiagMax := Finset.le_sup' cDiag (Finset.mem_univ j)
    exact h1.trans (mul_le_mul_of_nonneg_right hc_le (by positivity))
  -- Identity: `β^{(i)} = -η_j^{(i)} * y * (1 - (β^{(j)} + η_j^{(j)} * y) / (η_j^{(i)} * y))`
  have hG_ne : F.G i n ≠ F.G j n := fun h ↦ hij ((F.rootThreshold_spec hn_rt).1 h)
  have hG1 : (1 : ℝ) ≤ |(F.G i n : ℝ) - (F.G j n : ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hG_ne)
  have hηij_ge : (3 / 4 : ℝ) ≤ |F.eta n i j| := by
    have hi := F.abs_approxRoot_sub_G_le hn_rt i
    have heq : F.eta n i j =
        ((F.G i n : ℝ) - (F.G j n : ℝ)) + (F.approxRoot n i - (F.G i n : ℝ)) := by
      rw [eta_def]; ring
    rw [heq]
    have htri := abs_sub_abs_le_abs_sub ((F.G i n : ℝ) - (F.G j n : ℝ))
      (-((F.approxRoot n i - (F.G i n : ℝ))))
    rw [sub_neg_eq_add, abs_neg] at htri
    linarith
  have hηij_ne : F.eta n i j ≠ 0 := F.eta_ne_zero hn_rt i j
  have hyR_ne : (y : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hy0
  let δ : ℝ := -(F.betaConj n x y j + F.eta n j j * (y : ℝ)) / (F.eta n i j * (y : ℝ))
  have hβi_fac : F.betaConj n x y i = (-F.eta n i j * (y : ℝ)) * (1 + δ) := by
    dsimp [δ, betaConj]
    field_simp [hηij_ne, hyR_ne]
    rw [eta_def, eta_def]
    ring
  have hden_pos : 0 < |(y : ℝ)| * (F.gammaEps j) ^ n :=
    mul_pos hy_pos (pow_pos hγe_pos n)
  have hδ_le : |δ| ≤ K / (F.gammaEps j) ^ n := by
    have h1 : |F.betaConj n x y j| / (|F.eta n i j| * |(y : ℝ)|) ≤
        ((4 / 3 : ℝ) * C₇) / (F.gammaEps j) ^ n := by
      have hnum : |F.betaConj n x y j| ≤ C₇ / (F.gammaEps j) ^ n := by
        calc |F.betaConj n x y j| ≤ C₇ / (|(y : ℝ)| * (F.gammaEps j) ^ n) := hβj
          _ ≤ C₇ / (1 * (F.gammaEps j) ^ n) := by gcongr; linarith
          _ = C₇ / (F.gammaEps j) ^ n := by ring
      have hden_ge : (3 / 4 : ℝ) ≤ |F.eta n i j| * |(y : ℝ)| := by nlinarith
      calc |F.betaConj n x y j| / (|F.eta n i j| * |(y : ℝ)|)
          ≤ (C₇ / (F.gammaEps j) ^ n) / (3 / 4 : ℝ) := by gcongr
        _ = ((4 / 3 : ℝ) * C₇) / (F.gammaEps j) ^ n := by ring
    have h2 : |F.eta n j j * (y : ℝ)| / (|F.eta n i j| * |(y : ℝ)|) ≤
        ((4 / 3 : ℝ) * CdiagMax) / (F.gammaEps j) ^ n := by
      rw [inv_pow] at hηjj
      rw [abs_mul, mul_div_mul_right _ _ hy_pos.ne']
      calc |F.eta n j j| / |F.eta n i j|
          ≤ (CdiagMax * ((F.gammaEps j) ^ n)⁻¹) / (3 / 4 : ℝ) := by gcongr
        _ = ((4 / 3 : ℝ) * CdiagMax) / (F.gammaEps j) ^ n := by ring
    dsimp [δ, K]
    rw [abs_div, abs_neg, abs_mul]
    calc |F.betaConj n x y j + F.eta n j j * (y : ℝ)| / (|F.eta n i j| * |(y : ℝ)|)
        ≤ (|F.betaConj n x y j| + |F.eta n j j * (y : ℝ)|) / (|F.eta n i j| * |(y : ℝ)|) := by
          gcongr; exact abs_add_le _ _
      _ = |F.betaConj n x y j| / (|F.eta n i j| * |(y : ℝ)|) +
            |F.eta n j j * (y : ℝ)| / (|F.eta n i j| * |(y : ℝ)|) := add_div _ _ _
      _ ≤ ((4 / 3 : ℝ) * C₇) / (F.gammaEps j) ^ n +
            ((4 / 3 : ℝ) * CdiagMax) / (F.gammaEps j) ^ n := add_le_add h1 h2
      _ = (4 / 3 : ℝ) * (C₇ + CdiagMax) / (F.gammaEps j) ^ n := by ring
  have hδ_half : |δ| ≤ 1 / 2 := by
    have h1 : K / (F.gammaEps j) ^ n ≤ 1 / 2 := by
      simpa using hn₁ j n ((Finset.le_sup (Finset.mem_univ j)).trans hn_N₁)
    exact hδ_le.trans h1
  have hlog_δ : |Real.log (|1 + δ|)| ≤ 2 * |δ| := by
    have hlo : 1 / 2 ≤ 1 + δ := by linarith [(abs_le.mp hδ_half).1]
    have hhi : 1 + δ ≤ 3 / 2 := by linarith [(abs_le.mp hδ_half).2]
    have h1δ_pos : 0 < 1 + δ := by linarith
    rw [abs_of_pos h1δ_pos, abs_le]
    refine ⟨?_, ?_⟩
    · have h1 := Real.one_sub_inv_le_log_of_pos h1δ_pos
      have h2 : -2 * |δ| ≤ 1 - (1 + δ)⁻¹ := by
        have hinv : (1 + δ)⁻¹ ≤ 1 + 2 * |δ| := by
          rw [inv_le_iff_one_le_mul₀ h1δ_pos]
          rcases le_total 0 δ with hp | hn_δ
          · rw [abs_of_nonneg hp]; nlinarith
          · rw [abs_of_nonpos hn_δ]; nlinarith
        linarith
      linarith
    · have h1 := Real.log_le_sub_one_of_pos h1δ_pos
      have h2 : δ ≤ 2 * |δ| := by linarith [le_abs_self δ, abs_nonneg δ]
      linarith
  have hlog_eq : Real.log |F.betaConj n x y i| - (Real.log |(y : ℝ)| + Real.log |F.eta n i j|) =
      Real.log (|1 + δ|) := by
    rw [hβi_fac, abs_mul, abs_mul, abs_neg]
    have h1δ_ne : |1 + δ| ≠ 0 := by
      have : 1 / 2 ≤ 1 + δ := by linarith [(abs_le.mp hδ_half).1]
      exact abs_ne_zero.mpr (by linarith)
    rw [Real.log_mul (mul_ne_zero (abs_ne_zero.mpr hηij_ne) hy_pos.ne') h1δ_ne,
      Real.log_mul (abs_ne_zero.mpr hηij_ne) hy_pos.ne']
    ring
  rw [hlog_eq]
  calc |Real.log (|1 + δ|)| ≤ 2 * |δ| := hlog_δ
    _ ≤ 2 * (K / (F.gammaEps j) ^ n) := mul_le_mul_of_nonneg_left hδ_le zero_le_two
    _ = (2 * K) / (F.gammaEps j) ^ n := by ring

/-! ### Unit Lattice Representation (Eq. (9)) and Cramer's Rule (Eqs. (10)–(11)) -/

/-- Every solution unit $\beta = x - \alpha y$ lies in `orderUnitsSubgroup (F.orderAlpha hn)`. -/
theorem betaUnit_mem_orderUnitsSubgroup {n : ℕ} (hn : F.rootThreshold ≤ n)
    {x y : ℤ} (hsol : |thueSplitEval d F.G n x y| = 1) :
    have : Fact (Irreducible (F.polyQ n)) := ⟨F.irreducible_polyQ hn⟩
    F.betaUnit hn hsol ∈ orderUnitsSubgroup (F.orderAlpha hn) := by
  have : Fact (Irreducible (F.polyQ n)) := ⟨F.irreducible_polyQ hn⟩
  have hd := F.hd
  refine ⟨?_, ?_⟩
  · rw [NumberFieldOrder.mem_toRingOfIntegers, orderAlpha_def]
    change (x : F.FieldK n) - F.alphaGen n * (y : F.FieldK n) ∈ Algebra.adjoin ℤ {F.alphaGen n}
    exact Subalgebra.sub_mem (Algebra.adjoin ℤ _) (Subalgebra.intCast_mem _ x)
      (Subalgebra.mul_mem _ (Algebra.subset_adjoin (Set.mem_singleton _))
        (Subalgebra.intCast_mem _ y))
  · -- Express `β⁻¹` in `ℤ[α]` by homogenizing `thueSplitUnivar / (X - C α)` at `(x, y)`
    let O := (F.orderAlpha hn).toSubalgebra
    let α : F.FieldK n := F.alphaGen n
    have hα_mem : α ∈ O := Algebra.subset_adjoin (Set.mem_singleton _)
    let P : (F.FieldK n)[X] := (thueSplitUnivar d F.G n).map (Int.castRingHom (F.FieldK n))
    have hP_root : P.IsRoot α := by
      rw [Polynomial.IsRoot, Polynomial.eval_map]
      have hev : Polynomial.eval₂ (algebraMap ℚ (F.FieldK n)) α
          ((thueSplitUnivar d F.G n).map (Int.castRingHom ℚ)) = 0 :=
        AdjoinRoot.eval₂_root (F.polyQ n)
      rwa [Polynomial.eval₂_map] at hev
    let Q : (F.FieldK n)[X] := P /ₘ (X - C α)
    have hPQ : (X - C α) * Q = P := Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hP_root
    have hQ_deg : Q.natDegree = d - 1 := by
      have hP_deg : P.natDegree = d := by
        rw [(thueSplitUnivar_monic (by omega) F.G n).natDegree_map, natDegree_thueSplitUnivar]
      have hQ_ne : Q ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hPQ
        have : P.Monic := (thueSplitUnivar_monic (by omega) F.G n).map _
        exact this.ne_zero hPQ.symm
      have hdeg := congrArg Polynomial.natDegree hPQ
      rw [Polynomial.natDegree_mul (monic_X_sub_C α).ne_zero hQ_ne,
        Polynomial.natDegree_X_sub_C, hP_deg] at hdeg
      omega
    have hQ_coeff_mem : ∀ m : ℕ, Q.coeff m ∈ O := by
      -- Induct downward on `k = d - 1 - m` using
      -- `P.coeff (m + 1) = Q.coeff m - α * Q.coeff (m + 1)`
      suffices hdown : ∀ k : ℕ, ∀ m : ℕ, d - 1 - m = k → Q.coeff m ∈ O from
        fun m ↦ hdown (d - 1 - m) m rfl
      intro k
      induction k with
      | zero =>
        intro m hm
        rcases lt_or_ge (d - 1) m with hgt | hle
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
          exact O.zero_mem
        · have hm_eq : m = d - 1 := by omega
          subst hm_eq
          have hP_lead : P.coeff d = 1 := by
            have hmonic : P.Monic := (thueSplitUnivar_monic (by omega) F.G n).map _
            have hdeg : P.natDegree = d := by
              rw [(thueSplitUnivar_monic (by omega) F.G n).natDegree_map, natDegree_thueSplitUnivar]
            calc P.coeff d = P.coeff P.natDegree := by rw [hdeg]
              _ = 1 := hmonic.leadingCoeff
          have hL : ((X - C α) * Q).coeff ((d - 1) + 1) = P.coeff d := by
            have hd_eq : d - 1 + 1 = d := by omega
            rw [hd_eq]
            exact congrArg (fun p : (F.FieldK n)[X] ↦ p.coeff d) hPQ
          have hQ_hi : Q.coeff ((d - 1) + 1) = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (show Q.natDegree < (d - 1) + 1 by omega)
          rw [Polynomial.coeff_X_sub_C_mul, hQ_hi, mul_zero, sub_zero, hP_lead] at hL
          rw [hL]
          exact O.one_mem
      | succ k ih =>
        intro m hm
        have hm_lt : m < d - 1 := by omega
        have hP_mem : P.coeff (m + 1) ∈ O := by
          simp only [P, Polynomial.coeff_map, Int.coe_castRingHom]
          exact Subalgebra.intCast_mem _ _
        have hcoeff := congrArg (fun p : (F.FieldK n)[X] ↦ p.coeff (m + 1)) hPQ
        rw [Polynomial.coeff_X_sub_C_mul] at hcoeff
        have ih_m1 : Q.coeff (m + 1) ∈ O := ih (m + 1) (by omega)
        have heq : Q.coeff m = P.coeff (m + 1) + α * Q.coeff (m + 1) :=
          sub_eq_iff_eq_add.mp hcoeff
        rw [heq]
        exact O.add_mem hP_mem (O.mul_mem hα_mem ih_m1)
    let invCand : F.FieldK n :=
      (thueSplitEval d F.G n x y : F.FieldK n) *
        ∑ m ∈ Finset.range d, Q.coeff m * (x : F.FieldK n) ^ m * (y : F.FieldK n) ^ (d - 1 - m)
    have hinvCand_mem : invCand ∈ O := by
      refine Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) ?_
      refine Subalgebra.sum_mem _ fun m _ ↦ ?_
      exact Subalgebra.mul_mem _
        (Subalgebra.mul_mem _ (hQ_coeff_mem m)
          (Subalgebra.pow_mem _ (Subalgebra.intCast_mem _ x) m))
        (Subalgebra.pow_mem _ (Subalgebra.intCast_mem _ y) _)
    -- Check `((x : F.FieldK n) - α * y) * invCand = 1`
    have hhom_id : ((x : F.FieldK n) - α * (y : F.FieldK n)) *
        (∑ m ∈ Finset.range d, Q.coeff m * (x : F.FieldK n) ^ m * (y : F.FieldK n) ^ (d - 1 - m)) =
        (thueSplitEval d F.G n x y : F.FieldK n) := by
      have hexp : ((x : F.FieldK n) - α * (y : F.FieldK n)) *
          (∑ m ∈ Finset.range d,
            Q.coeff m * (x : F.FieldK n) ^ m * (y : F.FieldK n) ^ (d - 1 - m)) =
          ∑ m ∈ Finset.range (d + 1),
            P.coeff m * (x : F.FieldK n) ^ m * (y : F.FieldK n) ^ (d - m) := by
        rw [Finset.mul_sum]
        have hsplit : ∀ m ∈ Finset.range d,
            ((x : F.FieldK n) - α * (y : F.FieldK n)) *
              (Q.coeff m * (x : F.FieldK n) ^ m * (y : F.FieldK n) ^ (d - 1 - m)) =
            Q.coeff m * (x : F.FieldK n) ^ (m + 1) * (y : F.FieldK n) ^ (d - (m + 1)) -
            α * Q.coeff m * (x : F.FieldK n) ^ m * (y : F.FieldK n) ^ (d - m) := by
          intro m hm
          have hm' := Finset.mem_range.mp hm
          have hy_eq : (y : F.FieldK n) * (y : F.FieldK n) ^ (d - 1 - m) =
              (y : F.FieldK n) ^ (d - m) := by
            rw [← pow_succ', show d - 1 - m + 1 = d - m by omega]
          calc ((x : F.FieldK n) - α * (y : F.FieldK n)) *
                (Q.coeff m * (x : F.FieldK n) ^ m * (y : F.FieldK n) ^ (d - 1 - m))
              = Q.coeff m * ((x : F.FieldK n) * (x : F.FieldK n) ^ m) *
                  (y : F.FieldK n) ^ (d - 1 - m) -
                α * Q.coeff m * (x : F.FieldK n) ^ m *
                  ((y : F.FieldK n) * (y : F.FieldK n) ^ (d - 1 - m)) := by ring
            _ = Q.coeff m * (x : F.FieldK n) ^ (m + 1) * (y : F.FieldK n) ^ (d - (m + 1)) -
                α * Q.coeff m * (x : F.FieldK n) ^ m * (y : F.FieldK n) ^ (d - m) := by
                rw [← pow_succ', hy_eq, show d - 1 - m = d - (m + 1) by omega]
        rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib]
        have hP_d : P.coeff d = Q.coeff (d - 1) := by
          have h0 : ((X - C α) * Q).coeff ((d - 1) + 1) = P.coeff d := by
            rw [show (d - 1) + 1 = d by omega]
            exact congrArg (fun p : (F.FieldK n)[X] ↦ p.coeff d) hPQ
          have hQ_d : Q.coeff ((d - 1) + 1) = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (show Q.natDegree < (d - 1) + 1 by omega)
          rw [Polynomial.coeff_X_sub_C_mul, hQ_d, mul_zero, sub_zero] at h0
          exact h0.symm
        have hP_0 : P.coeff 0 = -α * Q.coeff 0 := by
          have h0 := congrArg (fun p : (F.FieldK n)[X] ↦ p.coeff 0) hPQ
          rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero,
            Polynomial.coeff_C_mul, zero_sub, ← neg_mul] at h0
          exact h0.symm
        have hP_succ : ∀ m ∈ Finset.range (d - 1),
            P.coeff (m + 1) = Q.coeff m - α * Q.coeff (m + 1) := by
          intro m _
          have h0 := congrArg (fun p : (F.FieldK n)[X] ↦ p.coeff (m + 1)) hPQ
          rw [Polynomial.coeff_X_sub_C_mul] at h0
          exact h0.symm
        have hd_sub : d - 1 + 1 = d := by omega
        rw [Finset.sum_range_succ' (fun m ↦ P.coeff m * (x : F.FieldK n) ^ m *
          (y : F.FieldK n) ^ (d - m)) d]
        have hP_split : ∑ k ∈ Finset.range d,
            P.coeff (k + 1) * (x : F.FieldK n) ^ (k + 1) * (y : F.FieldK n) ^ (d - (k + 1)) =
            (∑ k ∈ Finset.range (d - 1),
              P.coeff (k + 1) * (x : F.FieldK n) ^ (k + 1) * (y : F.FieldK n) ^ (d - (k + 1))) +
            P.coeff d * (x : F.FieldK n) ^ d * (y : F.FieldK n) ^ 0 := by
          have h1 := Finset.sum_range_succ (fun k ↦
            P.coeff (k + 1) * (x : F.FieldK n) ^ (k + 1) * (y : F.FieldK n) ^ (d - (k + 1))) (d - 1)
          rw [hd_sub, Nat.sub_self] at h1
          exact h1
        rw [hP_split]
        have hQ_split1 : ∑ m ∈ Finset.range d,
            Q.coeff m * (x : F.FieldK n) ^ (m + 1) * (y : F.FieldK n) ^ (d - (m + 1)) =
            (∑ m ∈ Finset.range (d - 1),
              Q.coeff m * (x : F.FieldK n) ^ (m + 1) * (y : F.FieldK n) ^ (d - (m + 1))) +
            Q.coeff (d - 1) * (x : F.FieldK n) ^ d * (y : F.FieldK n) ^ 0 := by
          have h1 := Finset.sum_range_succ (fun m ↦
            Q.coeff m * (x : F.FieldK n) ^ (m + 1) * (y : F.FieldK n) ^ (d - (m + 1))) (d - 1)
          rw [hd_sub, Nat.sub_self] at h1
          exact h1
        have hQ_split2 : ∑ m ∈ Finset.range d,
            α * Q.coeff m * (x : F.FieldK n) ^ m * (y : F.FieldK n) ^ (d - m) =
            (∑ m ∈ Finset.range (d - 1),
              α * Q.coeff (m + 1) * (x : F.FieldK n) ^ (m + 1) *
                (y : F.FieldK n) ^ (d - (m + 1))) +
            α * Q.coeff 0 * (x : F.FieldK n) ^ 0 * (y : F.FieldK n) ^ d := by
          have h2 := Finset.sum_range_succ' (fun m ↦
            α * Q.coeff m * (x : F.FieldK n) ^ m * (y : F.FieldK n) ^ (d - m)) (d - 1)
          rw [hd_sub, Nat.sub_zero] at h2
          exact h2
        have hmid : ∑ m ∈ Finset.range (d - 1),
            P.coeff (m + 1) * (x : F.FieldK n) ^ (m + 1) * (y : F.FieldK n) ^ (d - (m + 1)) =
            ∑ m ∈ Finset.range (d - 1),
              (Q.coeff m * (x : F.FieldK n) ^ (m + 1) * (y : F.FieldK n) ^ (d - (m + 1)) -
               α * Q.coeff (m + 1) * (x : F.FieldK n) ^ (m + 1) *
                 (y : F.FieldK n) ^ (d - (m + 1))) := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [hP_succ m hm]; ring
        rw [hQ_split1, hQ_split2, hmid, Finset.sum_sub_distrib, hP_0, hP_d, Nat.sub_zero]
        ring
      have hP_hom : ∑ m ∈ Finset.range (d + 1),
          P.coeff m * (x : F.FieldK n) ^ m * (y : F.FieldK n) ^ (d - m) =
          (thueSplitEval d F.G n x y : F.FieldK n) := by
        by_cases hy0 : y = 0
        · subst hy0
          rw [Finset.sum_range_succ]
          have hzero : ∑ m ∈ Finset.range d,
              P.coeff m * (x : F.FieldK n) ^ m * ((0 : ℤ) : F.FieldK n) ^ (d - m) = 0 := by
            refine Finset.sum_eq_zero fun m hm ↦ ?_
            have hm' := Finset.mem_range.mp hm
            simp [zero_pow (by omega : d - m ≠ 0)]
          have hP_lead : P.coeff d = 1 := by
            have hmonic : P.Monic := (thueSplitUnivar_monic (by omega) F.G n).map _
            have hdeg : P.natDegree = d := by
              rw [(thueSplitUnivar_monic (by omega) F.G n).natDegree_map, natDegree_thueSplitUnivar]
            calc P.coeff d = P.coeff P.natDegree := by rw [hdeg]
              _ = 1 := hmonic.leadingCoeff
          rw [hzero, zero_add, hP_lead, thueSplitEval_def]
          simp [zero_pow (by omega : d ≠ 0)]
        · have hy_ne : (y : F.FieldK n) ≠ 0 := Int.cast_ne_zero.mpr hy0
          have hsum_eval : ∑ m ∈ Finset.range (d + 1),
              P.coeff m * (x : F.FieldK n) ^ m * (y : F.FieldK n) ^ (d - m) =
              (y : F.FieldK n) ^ d * P.eval ((x : F.FieldK n) / (y : F.FieldK n)) := by
            have hP_deg : P.natDegree = d := by
              rw [(thueSplitUnivar_monic (by omega) F.G n).natDegree_map, natDegree_thueSplitUnivar]
            rw [Polynomial.eval_eq_sum_range, hP_deg, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            have hm' := Finset.mem_range_succ_iff.mp hm
            have hy_pow : (y : F.FieldK n) ^ d =
                (y : F.FieldK n) ^ (d - m) * (y : F.FieldK n) ^ m := by
              rw [← pow_add, Nat.sub_add_cancel hm']
            rw [div_pow, hy_pow]
            field_simp [hy_ne]
          rw [hsum_eval]
          dsimp [P]
          rw [thueSplitUnivar_def, thueSplitEval_def]
          have heval_prod : ∀ s : Finset (Fin d),
              Polynomial.eval₂ (Int.castRingHom (F.FieldK n)) ((x : F.FieldK n) / (y : F.FieldK n))
                (∏ i ∈ s, (X - C (F.G i n))) =
              ∏ i ∈ s, ((x : F.FieldK n) / (y : F.FieldK n) - (F.G i n : F.FieldK n)) := by
            intro s
            change Polynomial.eval₂RingHom (Int.castRingHom (F.FieldK n))
              ((x : F.FieldK n) / (y : F.FieldK n)) (∏ i ∈ s, (X - C (F.G i n))) = _
            rw [map_prod]
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            change (X - C (F.G i n)).eval₂ (Int.castRingHom (F.FieldK n))
              ((x : F.FieldK n) / (y : F.FieldK n)) = _
            rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
            simp
          rw [Polynomial.eval_map, Polynomial.eval₂_sub, heval_prod, Polynomial.eval₂_one,
            mul_sub, mul_one]
          push_cast
          congr 1
          have hpow_prod : (y : F.FieldK n) ^ d = ∏ _i : Fin d, (y : F.FieldK n) := by simp
          rw [hpow_prod, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          field_simp [hy_ne]
      exact hexp.trans hP_hom
    have hsq1 : ((thueSplitEval d F.G n x y : F.FieldK n)) ^ 2 = 1 := by
      rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hsol with h1 | hm1
      · rw [h1]; norm_num
      · rw [hm1]; norm_num
    have hunit_eq : (((F.betaUnit hn hsol)⁻¹ : (𝓞 (F.FieldK n))ˣ) : F.FieldK n) = invCand := by
      have hmul1 : ((x : F.FieldK n) - α * (y : F.FieldK n)) * invCand = 1 := by
        dsimp [invCand]
        calc ((x : F.FieldK n) - α * (y : F.FieldK n)) *
              ((thueSplitEval d F.G n x y : F.FieldK n) *
                ∑ m ∈ Finset.range d,
                  Q.coeff m * (x : F.FieldK n) ^ m * (y : F.FieldK n) ^ (d - 1 - m))
            = (thueSplitEval d F.G n x y : F.FieldK n) *
                (((x : F.FieldK n) - α * (y : F.FieldK n)) *
                  ∑ m ∈ Finset.range d,
                    Q.coeff m * (x : F.FieldK n) ^ m * (y : F.FieldK n) ^ (d - 1 - m)) := by ring
          _ = ((thueSplitEval d F.G n x y : F.FieldK n)) ^ 2 := by rw [hhom_id, sq]
          _ = 1 := hsq1
      have hval_β : ((F.betaUnit hn hsol : (𝓞 (F.FieldK n))ˣ) : F.FieldK n) =
          (x : F.FieldK n) - α * (y : F.FieldK n) := rfl
      have hmul2 : ((x : F.FieldK n) - α * (y : F.FieldK n)) *
          (((F.betaUnit hn hsol)⁻¹ : (𝓞 (F.FieldK n))ˣ) : F.FieldK n) = 1 := by
        rw [← hval_β]
        have h1 := congrArg (fun u : (𝓞 (F.FieldK n))ˣ ↦ ((u : 𝓞 (F.FieldK n)) : F.FieldK n))
          (mul_inv_cancel (F.betaUnit hn hsol))
        simp only [Units.val_mul, Units.val_one] at h1
        exact h1
      exact mul_left_cancel₀ (sub_ne_zero.mpr (by
        intro heq; rw [heq, sub_self, zero_mul] at hmul1; exact zero_ne_one hmul1))
        (hmul2.trans hmul1.symm)
    rw [NumberFieldOrder.mem_toRingOfIntegers]
    convert hinvCand_mem using 1

/-- **Equation (9) (`eq:betaibyetas`)**: for $n \ge \text{rootThreshold}$ where $R_{G_n} > 0$ and
any solution $(x, y)$ with $|f_n(x, y)| = 1$, there exist integers $b_0, \dots, b_{d-2}$ such that
for the index $I_n = [\mathcal{O}_n^\times : G_n] > 0$,
$\log|\beta^{(i)}(n, x, y)| = \sum_{c=0}^{d-2} \frac{b_c}{I_n} \log|\eta_c^{(i)}(n)|$ for all
$i \in \text{Fin } d$. -/
theorem exists_unit_exponents {n : ℕ} (hn : F.rootThreshold ≤ n)
    {x y : ℤ} (hsol : |thueSplitEval d F.G n x y| = 1)
    (hreg_pos :
      have : Fact (Irreducible (F.polyQ n)) := ⟨F.irreducible_polyQ hn⟩
      have hr : rank (F.FieldK n) = d - 1 := by
        have hfin := (F.finrank_and_isTotallyReal_fieldK hn).1
        have htot := (F.finrank_and_isTotallyReal_fieldK hn).2
        unfold rank
        rw [card_infinitePlace_of_isTotallyReal (F.FieldK n), hfin]
      0 < regOfFamily fun c : Fin (rank (F.FieldK n)) ↦ F.etaUnit hn ⟨c.1, by omega⟩) :
    have : Fact (Irreducible (F.polyQ n)) := ⟨F.irreducible_polyQ hn⟩
    have hr : rank (F.FieldK n) = d - 1 := by
      have hfin := (F.finrank_and_isTotallyReal_fieldK hn).1
      have htot := (F.finrank_and_isTotallyReal_fieldK hn).2
      unfold rank
      rw [card_infinitePlace_of_isTotallyReal (F.FieldK n), hfin]
    let u : Fin (rank (F.FieldK n)) → (𝓞 (F.FieldK n))ˣ := fun c ↦
      F.etaUnit hn ⟨c.1, by omega⟩
    let idx : ℕ := (Subgroup.closure (Set.range u) ⊔ torsion (F.FieldK n)).relIndex
      (orderUnitsSubgroup (F.orderAlpha hn) ⊔ torsion (F.FieldK n))
    0 < idx ∧ ∃ b : Fin (d - 1) → ℤ, ∀ i : Fin d,
      Real.log |F.betaConj n x y i| =
        ∑ c : Fin (d - 1), ((b c : ℝ) / (idx : ℝ)) * Real.log |F.eta n i ⟨c.1, by omega⟩| := by
  have : Fact (Irreducible (F.polyQ n)) := ⟨F.irreducible_polyQ hn⟩
  have hd := F.hd
  have hfinK := (F.finrank_and_isTotallyReal_fieldK hn).1
  have htotK := (F.finrank_and_isTotallyReal_fieldK hn).2
  have hr : rank (F.FieldK n) = d - 1 := by
    unfold rank
    rw [card_infinitePlace_of_isTotallyReal (F.FieldK n), hfinK]
  let u : Fin (rank (F.FieldK n)) → (𝓞 (F.FieldK n))ˣ := fun c ↦
    F.etaUnit hn ⟨c.1, by omega⟩
  let H : Subgroup (𝓞 (F.FieldK n))ˣ :=
    orderUnitsSubgroup (F.orderAlpha hn) ⊔ torsion (F.FieldK n)
  let Gsub : Subgroup (𝓞 (F.FieldK n))ˣ :=
    Subgroup.closure (Set.range u) ⊔ torsion (F.FieldK n)
  let idx : ℕ := Gsub.relIndex H
  have hrel := regOfFamily_eq_relIndex_mul_orderRegulator (F.orderAlpha hn)
    (fun c ↦ F.etaUnit_mem_orderUnitsSubgroup hn ⟨c.1, by omega⟩)
  have hidx_ne_zero : idx ≠ 0 := by
    intro h0
    have h0' : (idx : ℝ) = 0 := Nat.cast_eq_zero.mpr h0
    change regOfFamily u = (idx : ℝ) * orderRegulator (F.orderAlpha hn) at hrel
    rw [h0', zero_mul] at hrel
    exact (ne_of_gt hreg_pos) hrel
  have hidx_pos : 0 < idx := Nat.pos_of_ne_zero hidx_ne_zero
  have : Gsub.IsFiniteRelIndex H := ⟨hidx_ne_zero⟩
  refine ⟨hidx_pos, ?_⟩
  let β := F.betaUnit hn hsol
  have hβ_mem_H : β ∈ H := Subgroup.mem_sup_left (F.betaUnit_mem_orderUnitsSubgroup hn hsol)
  have hpow_mem : β ^ idx ∈ Gsub := Gsub.pow_relIndex_mem hβ_mem_H
  -- Every element of `Subgroup.closure (Set.range u) ⊔ torsion K` is `ζ * ∏ c, u c ^ e c`
  have hclosure_form : ∀ g ∈ Subgroup.closure (Set.range u),
      ∃ e : Fin (rank (F.FieldK n)) → ℤ, g = ∏ c, u c ^ e c := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with ⟨c, rfl⟩
      classical
      refine ⟨Pi.single c 1, ?_⟩
      simp [Pi.single_apply]
    | one => exact ⟨0, by simp⟩
    | mul x y _ _ ihx ihy =>
      rcases ihx with ⟨ex, rfl⟩
      rcases ihy with ⟨ey, rfl⟩
      refine ⟨ex + ey, ?_⟩
      simp [zpow_add, Finset.prod_mul_distrib]
    | inv x _ ihx =>
      rcases ihx with ⟨ex, rfl⟩
      refine ⟨-ex, ?_⟩
      simp [zpow_neg, Finset.prod_inv_distrib]
  rw [Subgroup.mem_sup] at hpow_mem
  rcases hpow_mem with ⟨g, hg, ζ, hζ, hβ_eq⟩
  obtain ⟨e, rfl⟩ := hclosure_form g hg
  let b : Fin (d - 1) → ℤ := fun c ↦ e ⟨c.1, by omega⟩
  refine ⟨b, fun i ↦ ?_⟩
  have hemb_eq := congrArg (fun w : (𝓞 (F.FieldK n))ˣ ↦
    Real.log |(F.equivPlaceK hn i) (w : F.FieldK n)|) hβ_eq.symm
  have hplace_β : (F.equivPlaceK hn i) ((β : (𝓞 (F.FieldK n))ˣ) : F.FieldK n) =
      |F.betaConj n x y i| := by
    have hplace : F.equivPlaceK hn i =
        InfinitePlace.mk (Complex.ofRealHom.comp (F.realEmbeddingK hn i)) := rfl
    rw [hplace, InfinitePlace.apply]
    simp only [β, RingHom.comp_apply, Complex.ofRealHom_eq_coe,
      F.realEmbeddingK_betaUnit hn hsol i, Complex.norm_real, Real.norm_eq_abs]
  have hplace_ζ : (F.equivPlaceK hn i) ((ζ : (𝓞 (F.FieldK n))ˣ) : F.FieldK n) = 1 := by
    rw [torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one] at hζ
    obtain ⟨m, hm_pos, hm_pow⟩ := hζ
    have hpow1 : ((F.equivPlaceK hn i) ((ζ : (𝓞 (F.FieldK n))ˣ) : F.FieldK n)) ^ m = 1 := by
      rw [← map_pow]
      have hcoe : (((ζ : (𝓞 (F.FieldK n))ˣ) : F.FieldK n)) ^ m =
          (((ζ ^ m : (𝓞 (F.FieldK n))ˣ) : F.FieldK n)) := by
        simp
      rw [hcoe, hm_pow, Units.val_one, map_one, map_one]
    exact (pow_eq_one_iff_of_nonneg (AbsoluteValue.nonneg _ _) hm_pos.ne').mp hpow1
  have hplace_pow : (F.equivPlaceK hn i) ((β ^ idx : (𝓞 (F.FieldK n))ˣ) : F.FieldK n) =
      |F.betaConj n x y i| ^ idx := by
    simp only [Units.coe_pow, map_pow, hplace_β]
  have hplace_prod : (F.equivPlaceK hn i)
      (((∏ c, u c ^ e c) * ζ : (𝓞 (F.FieldK n))ˣ) : F.FieldK n) =
      ∏ c : Fin (rank (F.FieldK n)), |F.eta n i ⟨c.1, by omega⟩| ^ e c := by
    simp only [Units.coe_mul, map_mul, hplace_ζ, mul_one]
    have hprod_eval : ∀ s : Finset (Fin (rank (F.FieldK n))),
        (F.equivPlaceK hn i) (((∏ c ∈ s, u c ^ e c : (𝓞 (F.FieldK n))ˣ) : F.FieldK n)) =
        ∏ c ∈ s, |F.eta n i ⟨c.1, by omega⟩| ^ e c := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        simp only [Units.coe_mul, map_mul, ih, Units.coe_zpow, map_zpow₀]
        rw [F.equivPlaceK_apply_etaUnit]
    exact hprod_eval Finset.univ
  have hprod_nonneg : 0 ≤ ∏ c : Fin (rank (F.FieldK n)), |F.eta n i ⟨c.1, by omega⟩| ^ e c :=
    Finset.prod_nonneg fun c _ ↦ by positivity
  rw [hplace_pow, hplace_prod, abs_pow, abs_abs, Real.log_pow,
    abs_of_nonneg hprod_nonneg] at hemb_eq
  have hlog_prod : Real.log (∏ c : Fin (rank (F.FieldK n)), |F.eta n i ⟨c.1, by omega⟩| ^ e c) =
      ∑ c : Fin (rank (F.FieldK n)), (e c : ℝ) * Real.log |F.eta n i ⟨c.1, by omega⟩| := by
    rw [Real.log_prod]
    · refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Real.log_zpow]
    · intro c _
      exact zpow_ne_zero _ (abs_ne_zero.mpr (F.eta_ne_zero hn i ⟨c.1, by omega⟩))
  rw [hlog_prod, mul_comm] at hemb_eq
  have hidx_ne : (idx : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hidx_pos.ne'
  rw [← eq_div_iff_mul_eq hidx_ne, Finset.sum_div] at hemb_eq
  rw [hemb_eq]
  refine Finset.sum_bij (fun c _ ↦ ⟨c.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun a b _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun c _ ↦ ⟨⟨c.1, by omega⟩, Finset.mem_univ _, rfl⟩)
    (fun c _ ↦ by dsimp [b]; ring)

/-- Column sum identity: for every $c \in \text{Fin } d$ and $n \ge \text{rootThreshold}$,
$\sum_{i=0}^{d-1} \log|\eta_c^{(i)}(n)| = 0$. -/
theorem sum_log_abs_eta_col_eq_zero {n : ℕ} (hn : F.rootThreshold ≤ n) (c : Fin d) :
    ∑ i : Fin d, Real.log |F.eta n i c| = 0 := by
  have hd := F.hd
  have hpoly := F.thueSplitUnivar_map_eq_prod (RingHom.id ℝ) hn
  simp only [RingHom.id_comp, RingHom.id_apply] at hpoly
  have hev := congrArg (fun p : ℝ[X] ↦ p.eval (F.G c n : ℝ)) hpoly
  have hlhs : ((thueSplitUnivar d F.G n).map (Int.castRingHom ℝ)).eval (F.G c n : ℝ) = -1 := by
    rw [Polynomial.eval_map]
    change Polynomial.eval₂ (Int.castRingHom ℝ) ((Int.castRingHom ℝ) (F.G c n))
      (thueSplitUnivar d F.G n) = -1
    rw [Polynomial.eval₂_hom, eval_thueSplitUnivar_G d F.G n c]
    norm_num
  have hrhs : (∏ i : Fin d, (X - C (F.approxRoot n i))).eval (F.G c n : ℝ) =
      (-1 : ℝ) ^ d * ∏ i : Fin d, F.eta n i c := by
    rw [Polynomial.eval_prod]
    have hfac : ∀ i : Fin d,
        (X - C (F.approxRoot n i)).eval (F.G c n : ℝ) = (-1 : ℝ) * F.eta n i c := by
      intro i
      rw [eta_def]
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      ring
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hlhs, hrhs] at hev
  have habs_prod : ∏ i : Fin d, |F.eta n i c| = 1 := by
    have h1 := congrArg abs hev
    rw [abs_neg, abs_one, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      Finset.abs_prod] at h1
    exact h1.symm
  have hne : ∀ i ∈ (Finset.univ : Finset (Fin d)), |F.eta n i c| ≠ 0 :=
    fun i _ ↦ abs_ne_zero.mpr (F.eta_ne_zero hn i c)
  rw [← Real.log_prod hne, habs_prod, Real.log_one]

/-- Helper embedding `Fin (d - 1) ↪ Fin d` skipping index `j`. -/
@[expose] def skipIdx (j : Fin d) (r : Fin (d - 1)) : Fin d :=
  ((j.cast (by have := F.hd; omega : d = (d - 1) + 1)).succAbove r).cast
    (by have := F.hd; omega : (d - 1) + 1 = d)

theorem skipIdx_def (j : Fin d) (r : Fin (d - 1)) :
    F.skipIdx j r =
      ((j.cast (by have := F.hd; omega : d = (d - 1) + 1)).succAbove r).cast
        (by have := F.hd; omega : (d - 1) + 1 = d) := rfl

theorem skipIdx_injective (j : Fin d) : Function.Injective (F.skipIdx j) := by
  intro a b h
  dsimp [skipIdx] at h
  have h1 : (j.cast (by have := F.hd; omega : d = (d - 1) + 1)).succAbove a =
      (j.cast (by have := F.hd; omega : d = (d - 1) + 1)).succAbove b :=
    Fin.ext (congrArg (fun x : Fin d ↦ x.1) h)
  exact Fin.succAbove_right_injective h1

theorem skipIdx_ne (j : Fin d) (r : Fin (d - 1)) : F.skipIdx j r ≠ j := by
  intro h
  dsimp [skipIdx] at h
  have h1 : (j.cast (by have := F.hd; omega : d = (d - 1) + 1)).succAbove r =
      j.cast (by have := F.hd; omega : d = (d - 1) + 1) :=
    Fin.ext (congrArg (fun x : Fin d ↦ x.1) h)
  exact Fin.succAbove_ne _ r h1

theorem exists_skipIdx_eq {j i : Fin d} (hij : i ≠ j) :
    ∃ r : Fin (d - 1), F.skipIdx j r = i := by
  have hcast : i.cast (by have := F.hd; omega : d = (d - 1) + 1) ≠
      j.cast (by have := F.hd; omega : d = (d - 1) + 1) := by
    intro h; exact hij (Fin.ext (congrArg (fun x : Fin ((d - 1) + 1) ↦ x.1) h))
  obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hcast
  refine ⟨r, ?_⟩
  dsimp [skipIdx]
  exact Fin.ext (congrArg (fun x : Fin ((d - 1) + 1) ↦ x.1) hr)

/-- The $(d - 1) \times (d - 1)$ matrix
$M_j(n) = (\log|\eta_c^{(i)}(n)|)_{i \ne j,\, 0 \le c < d-1}$. -/
@[expose] noncomputable def typeSubmatrix (n : ℕ) (j : Fin d) :
    Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ :=
  Matrix.of fun r c ↦ Real.log |F.eta n (F.skipIdx j r) ⟨c.1, by have := F.hd; omega⟩|

theorem typeSubmatrix_def (n : ℕ) (j : Fin d) :
    F.typeSubmatrix n j =
      Matrix.of fun r c ↦ Real.log |F.eta n (F.skipIdx j r) ⟨c.1, by have := F.hd; omega⟩| := rfl

/-- For every $j \in \text{Fin } d$ and $n \ge \text{rootThreshold}$,
$|\det M_j(n)| = |\det B_{d-1}(n)|$. -/
theorem abs_det_typeSubmatrix_eq {n : ℕ} (hn : F.rootThreshold ≤ n) (j : Fin d) :
    |(F.typeSubmatrix n j).det| = |(F.etaLogSubmatrix n (d - 1) (by omega)).det| := by
  have hd := F.hd
  by_cases hj : j.1 = d - 1
  · have hj_eq : j = ⟨d - 1, by omega⟩ := Fin.ext hj
    rw [hj_eq]
    congr 2
    ext r c
    have hr_lt : r.1 < d - 1 := r.2
    simp only [typeSubmatrix, etaLogSubmatrix_def, Matrix.of_apply]
    congr 3
    ext
    simp [skipIdx, Fin.succAbove, Fin.lt_def, hr_lt]
  · -- Replace the last row `rLast = ⟨d - 2, _⟩` (where `F.skipIdx j rLast = ⟨d - 1, _⟩`) by
    -- adding all earlier rows `r ≠ rLast`, turning it into `-row j` via
    -- `sum_log_abs_eta_col_eq_zero`
    let rLast : Fin (d - 1) := ⟨d - 2, by omega⟩
    have hj_lt : j.1 < d - 1 := by
      have hj2 := j.2
      omega
    have hj_last : F.skipIdx j rLast = ⟨d - 1, by omega⟩ := by
      have hle : j.cast (by omega : d = (d - 1) + 1) ≤ rLast.castSucc := by
        simp only [Fin.le_def, Fin.val_castSucc, Fin.val_cast, rLast]
        omega
      ext
      rw [skipIdx, Fin.val_cast, Fin.succAbove_of_le_castSucc _ _ hle, Fin.val_succ]
      dsimp [rLast]
      omega
    let M := F.typeSubmatrix n j
    let sumOther : Fin (d - 1) → ℝ := fun c ↦ ∑ r ∈ Finset.univ.erase rLast, M r c
    let M' : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ := M.updateRow rLast (M rLast + sumOther)
    have hdet_eq1 : M'.det = M.det := by
      let ind : Fin (d - 1) → ℝ := fun r ↦ if r ∈ Finset.univ.erase rLast then 1 else 0
      have hsum_fn : sumOther = ∑ r : Fin (d - 1), ind r • M r := by
        ext c
        dsimp [sumOther, ind]
        rw [Finset.sum_apply]
        simp only [Pi.smul_apply, smul_eq_mul, ite_mul, one_mul, zero_mul]
        rw [Finset.sum_ite_mem Finset.univ (Finset.univ.erase rLast) (fun x ↦ M x c),
          Finset.univ_inter]
      dsimp [M']
      rw [hsum_fn, Matrix.det_updateRow_add, Matrix.det_updateRow_sum]
      have hlin : ∑ r : Fin (d - 1), ind r * (M.updateRow rLast (M r)).det = 0 := by
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        dsimp [ind]
        split_ifs with hr
        · rw [one_mul]
          have hne_r : r ≠ rLast := (Finset.mem_erase.mp hr).1
          exact Matrix.det_zero_of_row_eq hne_r
            (by simp [Matrix.updateRow_self, Matrix.updateRow_ne hne_r])
        · simp
      simp [ind]
    have hrow_last : M' rLast = fun c ↦ -Real.log |F.eta n j ⟨c.1, by omega⟩| := by
      ext c
      simp only [M', Matrix.updateRow_self, Pi.add_apply, sumOther, M, typeSubmatrix,
        Matrix.of_apply]
      have hsum_all : ∑ i : Fin d, Real.log |F.eta n i ⟨c.1, by omega⟩| = 0 :=
        F.sum_log_abs_eta_col_eq_zero hn ⟨c.1, by omega⟩
      have hsplit1 := Finset.add_sum_erase Finset.univ
        (fun i : Fin d ↦ Real.log |F.eta n i ⟨c.1, by omega⟩|) (Finset.mem_univ j)
      have hbij : ∑ r : Fin (d - 1), Real.log |F.eta n (F.skipIdx j r) ⟨c.1, by omega⟩| =
          ∑ i ∈ Finset.univ.erase j, Real.log |F.eta n i ⟨c.1, by omega⟩| := by
        refine Finset.sum_bij (fun r _ ↦ F.skipIdx j r)
          (fun r _ ↦ Finset.mem_erase.mpr ⟨F.skipIdx_ne j r, Finset.mem_univ _⟩)
          (fun a b _ _ h ↦ F.skipIdx_injective j h)
          (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
        obtain ⟨r, rfl⟩ := F.exists_skipIdx_eq (Finset.mem_erase.mp hi).1
        exact ⟨r, Finset.mem_univ r, rfl⟩
      have hsplit2 := Finset.add_sum_erase Finset.univ
        (fun r : Fin (d - 1) ↦ Real.log |F.eta n (F.skipIdx j r) ⟨c.1, by omega⟩|)
        (Finset.mem_univ rLast)
      simp only [hj_last] at hsplit2 ⊢
      linarith
    -- Now `M'` is `-B_{d-1}(n)` up to permuting row `rLast` to row `j`
    let σ : Equiv.Perm (Fin (d - 1)) :=
      { toFun := fun r ↦ if r.1 = j.1 then rLast
          else if r.1 < j.1 then ⟨r.1, r.2⟩
          else ⟨r.1 - 1, by have := r.2; omega⟩
        invFun := fun r ↦ if hr_eq : r = rLast then ⟨j.1, hj_lt⟩
          else if r.1 < j.1 then ⟨r.1, r.2⟩
          else ⟨r.1 + 1, by
            have hr := r.2
            have hne : r.1 ≠ d - 2 := fun h ↦ hr_eq (Fin.ext h)
            omega⟩
        left_inv := fun r ↦ by
          have hr := r.2
          dsimp only [rLast]
          split_ifs <;> simp only [Fin.ext_iff] at * <;> omega
        right_inv := fun r ↦ by
          have hr := r.2
          dsimp only
          by_cases hr_eq : r = rLast
          · rw [dite_eq_left_of_eq_true (eq_true hr_eq), hr_eq]
            dsimp only [rLast]
            simp
          · rw [dite_eq_right_of_eq_false (eq_false hr_eq)]
            have hne : r.1 ≠ d - 2 := fun h ↦ hr_eq (Fin.ext h)
            dsimp only [rLast]
            split_ifs <;> simp only [Fin.ext_iff] at * <;> omega }
    let B := F.etaLogSubmatrix n (d - 1) (by omega)
    have hM'_perm : M'.submatrix σ id = B.updateRow ⟨j.1, by omega⟩ (-B ⟨j.1, by omega⟩) := by
      ext r c
      simp only [Matrix.submatrix_apply, id_eq, Matrix.updateRow_apply, Pi.neg_apply, B,
        etaLogSubmatrix_def, Matrix.of_apply]
      by_cases hrj : r = ⟨j.1, by omega⟩
      · subst hrj
        have hσ : σ ⟨j.1, by omega⟩ = rLast := by simp [σ]
        rw [hσ, hrow_last]
        simp
      · have hr_ne_val : r.1 ≠ j.1 := Fin.val_ne_of_ne hrj
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrj]
        have hσ_ne : σ r ≠ rLast := by
          intro h
          have := congrArg σ.symm h
          rw [Equiv.symm_apply_apply] at this
          have hv := congrArg Fin.val this
          simp [σ] at hv
          omega
        have hr2 := r.2
        simp only [M', Matrix.updateRow_ne hσ_ne, M, typeSubmatrix, Matrix.of_apply]
        refine congrArg (fun a : Fin d ↦ Real.log |F.eta n a ⟨c.1, by omega⟩|) ?_
        ext
        change ((skipIdx F j (σ r)).1) = r.1
        dsimp only [skipIdx, σ, rLast, Fin.succAbove, Fin.castSucc, Fin.castAdd, Fin.castLE,
          Fin.succ]
        simp only [Equiv.coe_fn_mk, Fin.val_cast, Fin.lt_def]
        split_ifs <;> dsimp only at * <;> omega
    have hdet_perm : (M'.submatrix σ id).det = (Equiv.Perm.sign σ : ℝ) * M'.det :=
      Matrix.det_permute σ M'
    have hdet_neg : (B.updateRow ⟨j.1, by omega⟩ (-B ⟨j.1, by omega⟩)).det = -B.det := by
      have hneg_row : -B ⟨j.1, by omega⟩ = (-1 : ℝ) • B ⟨j.1, by omega⟩ := by ext c; simp
      rw [hneg_row, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
      ring
    rw [hM'_perm, hdet_neg] at hdet_perm
    have habs_perm := congrArg abs hdet_perm
    rw [abs_neg, abs_mul, ← Int.cast_abs, Equiv.Perm.sign_abs, Int.cast_one, one_mul,
      hdet_eq1] at habs_perm
    exact habs_perm.symm

/-- Repaired algebraic identity for `main.tex:395`:
$\beta^{(i)} = -\eta_j^{(i)} y + \beta^{(j)} + \eta_j^{(j)} y$ (where `main.tex:395` omits
the factor $y$ on $\eta_j^{(j)}$). -/
theorem betaConj_eq_neg_eta_mul_add (n : ℕ) (x y : ℤ) (i j : Fin d) :
    -F.eta n i j * (y : ℝ) + F.betaConj n x y j + F.eta n j j * (y : ℝ) =
      F.betaConj n x y i := by
  simp only [eta_def, betaConj_def]
  ring

end SplitRecurrenceFamily

/-- **Sharpness witness (`main.tex:395`)**: omitting the factor $y$ on $\eta_j^{(j)}$ falsifies the
equality $|\beta^{(i)}| = |-\eta_j^{(i)} y + \beta^{(j)} + \eta_j^{(j)}|$ (and its logarithm)
whenever $y \ne 1$, witnessed here on `exampleSplitRecurrenceFamily` at $x = 0, y = 2$. -/
theorem errata_missing_y_betaConj_counterexample :
    let F := exampleSplitRecurrenceFamily
    let n := F.rootThreshold
    let i : Fin 4 := ⟨1, by decide⟩
    let j : Fin 4 := ⟨0, by decide⟩
    |F.betaConj n 0 2 i| ≠
      |-F.eta n i j * (2 : ℝ) + F.betaConj n 0 2 j + F.eta n j j| ∧
    Real.log |F.betaConj n 0 2 i| ≠
      Real.log |-F.eta n i j * (2 : ℝ) + F.betaConj n 0 2 j + F.eta n j j| := by
  dsimp only
  let F := exampleSplitRecurrenceFamily
  let n := F.rootThreshold
  let i : Fin 4 := ⟨1, by decide⟩
  let j : Fin 4 := ⟨0, by decide⟩
  have hG0 : F.G j n = 0 := rfl
  have hG1 : F.G i n = 3 ^ n := rfl
  have hβi : F.betaConj n 0 2 i = -2 * F.approxRoot n i := by
    rw [SplitRecurrenceFamily.betaConj_def]
    push_cast
    ring
  have hβj : F.betaConj n 0 2 j = -2 * F.approxRoot n j := by
    rw [SplitRecurrenceFamily.betaConj_def]
    push_cast
    ring
  have hηij : F.eta n i j = F.approxRoot n i := by
    rw [SplitRecurrenceFamily.eta_def, hG0]
    push_cast
    ring
  have hηjj : F.eta n j j = F.approxRoot n j := by
    rw [SplitRecurrenceFamily.eta_def, hG0]
    push_cast
    ring
  have hrhs_eq :
      -F.eta n i j * (2 : ℝ) + F.betaConj n 0 2 j + F.eta n j j =
        -(2 * F.approxRoot n i + F.approxRoot n j) := by
    rw [hηij, hβj, hηjj]; ring
  have hαi_ge : (3 / 4 : ℝ) ≤ F.approxRoot n i := by
    have hsub := F.abs_approxRoot_sub_G_le (le_refl n) i
    have hG1_R : (1 : ℝ) ≤ (F.G i n : ℝ) := by
      rw [hG1]; push_cast; exact one_le_pow₀ (by norm_num)
    have hlo := (abs_le.mp hsub).1
    linarith
  have hαj_le : |F.approxRoot n j| ≤ 1 / 4 := by
    have hsub := F.abs_approxRoot_sub_G_le (le_refl n) j
    rwa [hG0, Int.cast_zero, sub_zero] at hsub
  have hαj_bounds := abs_le.mp hαj_le
  have hlhs_pos : 0 < 2 * F.approxRoot n i := by linarith
  have hrhs_pos : 0 < 2 * F.approxRoot n i + F.approxRoot n j := by linarith
  have habs_lhs : |F.betaConj n 0 2 i| = 2 * F.approxRoot n i := by
    rw [hβi, show -2 * F.approxRoot n i = -(2 * F.approxRoot n i) by ring, abs_neg,
      abs_of_pos hlhs_pos]
  have habs_rhs :
      |-F.eta n i j * (2 : ℝ) + F.betaConj n 0 2 j + F.eta n j j| =
        2 * F.approxRoot n i + F.approxRoot n j := by
    rw [hrhs_eq, abs_neg, abs_of_pos hrhs_pos]
  have hαj_ne : F.approxRoot n j ≠ 0 := by
    rw [← hηjj]; exact F.eta_ne_zero (le_refl n) j j
  have hne : |F.betaConj n 0 2 i| ≠
      |-F.eta n i j * (2 : ℝ) + F.betaConj n 0 2 j + F.eta n j j| := by
    rw [habs_lhs, habs_rhs]
    intro heq
    exact hαj_ne (by linarith)
  refine ⟨hne, fun hlog ↦ hne ?_⟩
  have hpos1 : 0 < |F.betaConj n 0 2 i| := habs_lhs ▸ hlhs_pos
  have hpos2 : 0 < |-F.eta n i j * (2 : ℝ) + F.betaConj n 0 2 j + F.eta n j j| :=
    habs_rhs ▸ hrhs_pos
  exact Real.log_injOn_pos hpos1 hpos2 hlog

end Papers.arxiv_2406_01111
