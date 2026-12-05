module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ariel Edery, "Two types of series
   expansions valid at strong coupling", arXiv:2406.01454 (v1),
   https://arxiv.org/abs/2406.01454, DOI: https://doi.org/10.1007/JHEP09(2024)063. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_01454.HypergeometricGenerating
public import Papers.arxiv_2406_01454.SecondSeriesConvergence
public import Papers.arxiv_2406_01454.SecondSeriesLowOrder

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Fifth-Order Analytical Contribution to the Second (Strong-Coupling) Series

Formalization of Appendix A of Ariel Edery, *Two types of series expansions valid at strong
coupling* (`arXiv:2406.01454v1`), proven under standard Lean axioms:

1. Binomial even-power decomposition of `Q̂^5 Z[J]|_{J=0}` into `Â^5`, `10 Â^3 B̂^2`, and
   `5 Â B̂^4` (`opQ_five_generatingFunctional_zero_decomp`).
2. A one-step `Â`-peeling recursion on dimensionless quartic moment profiles, reducing iterated
   diagonal derivative sums over `Fin (N - 1)` to finite profile recurrences.
3. Exact closed-form evaluations of `Â^5 Z[J]|_{J=0}` for `N ≥ 1`
   (`opA_five_generatingFunctional_zero`), `Â^3 B̂^2 Z[J]|_{J=0}` for `N ≥ 2`
   (`opA_cube_opB_sq_generatingFunctional_zero`), and `Â B̂^4 Z[J]|_{J=0}` for `N ≥ 3`
   (`opA_opB_four_generatingFunctional_zero`), together with a concrete `N = 2` counterexample
   (`a1b4_N2_counterexample`) showing that the printed `(N - 3)` factors do not vanish at `N = 2`.
4. Exact closed-form evaluation and strict negativity of the fifth-order strong-coupling series
   term `secondSeriesTerm N m ω ħ ε lam 5` including the `1 / 5! = 1 / 120` prefactor
   (`secondSeriesTerm_five`, `secondSeriesTerm_five_neg`), together with a concrete `N = 3`
   counterexample (`kl_missing_factorial_counterexample`) documenting the omitted `1 / 5!` factor
   in the final display of Appendix A.
-/

public section

namespace Papers.arxiv_2406_01454

open MeasureTheory

/-! ### 1. Higher Moment Ratios and Fifth-Order Operator Decomposition -/

/-- Fourth dimensionless quartic moment ratio `Γ(9/4) / (4 Γ(5/4))`. -/
theorem quarticMomentRatio_four :
    quarticMomentRatio 4 = Real.Gamma (9 / 4) / (4 * Real.Gamma (5 / 4)) := by
  rw [quarticMomentRatio_eq_div]
  norm_num

/-- Fifth dimensionless quartic moment ratio `Γ(11/4) / (4 Γ(5/4))`. -/
theorem quarticMomentRatio_five :
    quarticMomentRatio 5 = Real.Gamma (11 / 4) / (4 * Real.Gamma (5 / 4)) := by
  rw [quarticMomentRatio_eq_div]
  norm_num

/-- Decomposition of `Q̂^5 Z[J]|_{J=0}` into `Â^5`, `10 Â^3 B̂^2`, and `5 Â B̂^4`. -/
theorem opQ_five_generatingFunctional_zero_decomp (N : ℕ) {m ω ħ ε α : ℝ} (hα : 0 < α) :
    (opQ N m ω ħ ε)^[5] (generatingFunctional N α) 0 =
      -(m ^ 5 / (2 ^ 5 * ε ^ 5 * ħ ^ 5)) *
        ((opA N ω ε)^[5] (generatingFunctional N α) 0 +
          10 * (opA N ω ε)^[3] ((opB N)^[2] (generatingFunctional N α)) 0 +
          5 * (opA N ω ε) ((opB N)^[4] (generatingFunctional N α)) 0) := by
  rw [opQ_iter_generatingFunctional_zero_eq_sum_even N hα 5]
  simp only [Nat.reduceDiv, Nat.reduceAdd, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, mul_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
    Function.iterate_zero, id_eq, one_mul,
    show 5 - 2 * 1 = 3 by norm_num, show (5 : ℕ).choose (2 * 1) = 10 by decide,
    show 5 - 2 * 2 = 1 by norm_num, show (5 : ℕ).choose (2 * 2) = 5 by decide,
    show 2 * 1 = 2 by norm_num, show 2 * 2 = 4 by norm_num,
    Function.iterate_one, Nat.cast_ofNat]
  rw [div_pow, mul_pow, mul_pow]
  ring

/-! ### 2. One-Step `Â`-Peeling Recursion on Quartic Moment Profiles -/

private noncomputable def momentWeight {M : ℕ} (c : Fin M → ℕ) : ℝ :=
  ∏ i : Fin M, quarticMomentRatio (c i)

private noncomputable def iterMomentSum {M : ℕ} : ℕ → (Fin M → ℕ) → ℝ
  | 0, c => momentWeight c
  | p + 1, c => ∑ a : Fin M, iterMomentSum p (Function.update c a (c a + 1))

private lemma tuple_sum_eq_iterMomentSum {M : ℕ} (p : ℕ) (c : Fin M → ℕ) :
    (∑ f : Fin p → Fin M,
      momentWeight (fun k ↦ (Finset.univ.filter fun r : Fin p ↦ f r = k).card + c k)) =
    iterMomentSum p c := by
  induction p generalizing c with
  | zero =>
    rw [Fintype.sum_unique, iterMomentSum]
    congr 1; ext k
    have h0 : (Finset.univ.filter fun r : Fin 0 ↦ (default : Fin 0 → Fin M) r = k) = ∅ := by
      ext r; exact Fin.elim0 r
    rw [h0, Finset.card_empty, zero_add]
  | succ p ih =>
    rw [iterMomentSum, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (p + 1) ↦ Fin M)),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← ih (Function.update c a (c a + 1))]
    refine Finset.sum_congr rfl fun f' _ ↦ ?_
    congr 1; ext k
    rw [Fin.consEquiv_apply, Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero]
    simp_rw [Fin.cons_succ, ← Finset.card_filter]
    by_cases hak : a = k
    · subst hak; simp only [↓reduceIte, Function.update_self]; omega
    · simp only [hak, ↓reduceIte, zero_add, Function.update_of_ne (Ne.symm hak)]

private noncomputable def profileIterA (M : ℕ) : ∀ (_p q : ℕ), (Fin q → ℕ) → ℝ
  | 0, q, v => ∏ j : Fin q, quarticMomentRatio (v j)
  | p + 1, q, v =>
      (∑ j : Fin q, profileIterA M p q (Function.update v j (v j + 1))) +
        ((M - q : ℕ) : ℝ) * profileIterA M p (q + 1) (Fin.snoc v 1)

private def Represents {M q : ℕ} (c : Fin M → ℕ) (emb : Fin q → Fin M) (v : Fin q → ℕ) : Prop :=
  Function.Injective emb ∧ (∀ j : Fin q, c (emb j) = v j) ∧
    ∀ i : Fin M, (∀ j : Fin q, emb j ≠ i) → c i = 0

private lemma represents_update_mem {M q : ℕ} {c : Fin M → ℕ} {emb : Fin q → Fin M}
    {v : Fin q → ℕ} (hrep : Represents c emb v) (j : Fin q) :
    Represents (Function.update c (emb j) (c (emb j) + 1)) emb
      (Function.update v j (v j + 1)) := by
  rcases hrep with ⟨hinj, hval, hzero⟩
  refine ⟨hinj, fun j' ↦ ?_, fun i hi ↦ ?_⟩
  · by_cases hjj : j' = j
    · subst hjj; simp [hval j']
    · simp [Function.update_of_ne (fun h ↦ hjj (hinj h)), Function.update_of_ne hjj, hval j']
  · rw [Function.update_of_ne (Ne.symm (hi j))]; exact hzero i hi

private lemma represents_update_compl {M q : ℕ} {c : Fin M → ℕ} {emb : Fin q → Fin M}
    {v : Fin q → ℕ} (hrep : Represents c emb v) {a : Fin M} (ha : ∀ j : Fin q, emb j ≠ a) :
    Represents (Function.update c a (c a + 1)) (Fin.snoc emb a) (Fin.snoc v 1) := by
  rcases hrep with ⟨hinj, hval, hzero⟩
  refine ⟨?_, ?_, ?_⟩
  · intro j₁ j₂
    refine Fin.lastCases ?_ (fun i₁ ↦ ?_) j₁ <;> refine Fin.lastCases ?_ (fun i₂ ↦ ?_) j₂ <;>
      intro h12
    · rfl
    · simp only [Fin.snoc_last, Fin.snoc_castSucc] at h12; exact absurd h12.symm (ha i₂)
    · simp only [Fin.snoc_castSucc, Fin.snoc_last] at h12; exact absurd h12 (ha i₁)
    · simp only [Fin.snoc_castSucc] at h12; exact congrArg Fin.castSucc (hinj h12)
  · intro j
    refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
    · simp [Fin.snoc_last, hzero a ha]
    · simp [Fin.snoc_castSucc, Function.update_of_ne (ha j₀), hval j₀]
  · intro i hi
    rw [Function.update_of_ne (fun h ↦ hi (Fin.last q) (by simp [h]))]
    exact hzero i fun j₀ ↦ by simpa [Fin.snoc_castSucc] using hi (Fin.castSucc j₀)

private lemma iterMomentSum_eq_profileIterA {M : ℕ} (p : ℕ) {q : ℕ} {c : Fin M → ℕ}
    {emb : Fin q → Fin M} {v : Fin q → ℕ} (hrep : Represents c emb v) :
    iterMomentSum p c = profileIterA M p q v := by
  classical
  induction p generalizing q c emb v with
  | zero =>
    rcases hrep with ⟨hinj, hval, hzero⟩
    rw [iterMomentSum, profileIterA, momentWeight]
    let S : Finset (Fin M) := Finset.univ.image emb
    have hsub : ∏ i : Fin M, quarticMomentRatio (c i) = ∏ i ∈ S, quarticMomentRatio (c i) := by
      refine (Finset.prod_subset (Finset.subset_univ S) fun i _ hiS ↦ ?_).symm
      rw [hzero i (fun j h ↦ hiS (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, h⟩)),
        quarticMomentRatio_zero]
    rw [hsub, Finset.prod_image (fun _ _ _ _ h ↦ hinj h)]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [hval j]
  | succ p ih =>
    rw [iterMomentSum, profileIterA]
    let S : Finset (Fin M) := Finset.univ.image emb
    rw [← Finset.sum_add_sum_compl S]
    congr 1
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ hrep.1 h)]
      exact Finset.sum_congr rfl fun j _ ↦ ih (represents_update_mem hrep j)
    · have hconst : ∀ a ∈ Sᶜ, iterMomentSum p (Function.update c a (c a + 1)) =
          profileIterA M p (q + 1) (Fin.snoc v 1) := fun a haS ↦ by
        rw [Finset.mem_compl, Finset.mem_image] at haS; push Not at haS
        exact ih (represents_update_compl hrep fun j ↦ haS j (Finset.mem_univ j))
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, Finset.card_compl,
        Fintype.card_fin, Finset.card_image_of_injective _ hrep.1, Finset.card_univ,
        Fintype.card_fin]

private def bondLeft {N : ℕ} (j : Fin (N - 2)) : Fin (N - 1) := ⟨j.val, by omega⟩

private def bondRight {N : ℕ} (j : Fin (N - 2)) : Fin (N - 1) := ⟨j.val + 1, by omega⟩

private def bondTupleExp (N p q : ℕ) (f : Fin p → Fin (N - 1)) (g : Fin q → Fin (N - 2))
    (k : Fin (N - 1)) : ℕ :=
  2 * (Finset.univ.filter fun r : Fin p ↦ f r = k).card +
    (Finset.univ.filter fun s : Fin q ↦ bondRight (g s) = k).card +
    (Finset.univ.filter fun s : Fin q ↦ bondLeft (g s) = k).card

private lemma sum_bondTupleExp (N p q : ℕ) (f : Fin p → Fin (N - 1)) (g : Fin q → Fin (N - 2)) :
    ∑ k : Fin (N - 1), bondTupleExp N p q f g k = 2 * p + 2 * q := by
  simp_rw [bondTupleExp, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hfib : ∀ {ι : Type} [Fintype ι] (φ : ι → Fin (N - 1)),
      ∑ k : Fin (N - 1), (Finset.univ.filter fun r : ι ↦ φ r = k).card = Fintype.card ι :=
    fun φ ↦ by
      simpa [Finset.card_univ] using
        (Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ) (f := φ)
          (fun _ _ ↦ Finset.mem_univ _)).symm
  rw [hfib f, hfib (fun s ↦ bondRight (g s)), hfib (fun s ↦ bondLeft (g s)),
    Fintype.card_fin, Fintype.card_fin]
  omega

private lemma prod_pow_bondTupleExp (N p q : ℕ) (f : Fin p → Fin (N - 1))
    (g : Fin q → Fin (N - 2)) (x : Fin (N - 1) → ℝ) :
    ∏ k : Fin (N - 1), (x k) ^ (bondTupleExp N p q f g k) =
      (∏ r : Fin p, (x (f r)) ^ 2) *
        (∏ s : Fin q, x ⟨(g s).val + 1, by omega⟩ * x ⟨(g s).val, by omega⟩) := by
  simp_rw [bondTupleExp, pow_add, Finset.prod_mul_distrib]
  have hfib : ∀ {ι : Type} [Fintype ι] (φ : ι → Fin (N - 1)) (u : Fin (N - 1) → ℝ),
      ∏ k : Fin (N - 1), (u k) ^ (Finset.univ.filter fun r : ι ↦ φ r = k).card =
        ∏ r : ι, u (φ r) := fun φ u ↦ by
    have h1 : ∏ r, u (φ r) = ∏ k, ∏ _r ∈ Finset.univ.filter (fun r ↦ φ r = k), u k := by
      simpa using (Finset.prod_fiberwise_of_maps_to' (s := Finset.univ) (t := Finset.univ)
        (g := φ) (fun _ _ ↦ Finset.mem_univ _) u).symm
    rw [h1]; exact Finset.prod_congr rfl fun k _ ↦ by rw [Finset.prod_const]
  have hf := hfib f (fun k ↦ (x k) ^ 2); simp_rw [← pow_mul] at hf
  rw [hf, hfib (fun s ↦ bondRight (g s)) x, hfib (fun s ↦ bondLeft (g s)) x, mul_assoc]
  rfl

private lemma integrable_monomial_exp {M : ℕ} {α : ℝ} (hα : 0 < α) (e : Fin M → ℕ) :
    Integrable (fun x : Fin M → ℝ ↦
      (∏ i : Fin M, (x i) ^ (e i)) * Real.exp (-α * ∑ i : Fin M, (x i) ^ 4)) := by
  have hfun : (fun x : Fin M → ℝ ↦
      (∏ i : Fin M, (x i) ^ (e i)) * Real.exp (-α * ∑ i : Fin M, (x i) ^ 4)) =
      fun x : Fin M → ℝ ↦ ∏ i : Fin M, ((x i) ^ (e i) * Real.exp (-α * (x i) ^ 4)) := by
    ext x; rw [Finset.mul_sum, Real.exp_sum, Finset.prod_mul_distrib]
  rw [hfun, MeasureTheory.volume_pi]
  exact Integrable.fintype_prod (μ := fun _ : Fin M ↦ (volume : Measure ℝ)) fun i ↦ by
    have hi := integrable_pow_mul_exp_neg_quartic_add_linear hα 0 (e i)
    simp only [zero_mul, add_zero] at hi
    exact hi

private lemma opA_iter_opB_iter_eq_bondTuple_sum (N : ℕ) {ω ε α : ℝ} (hα : 0 < α) (p q : ℕ) :
    ((opA N ω ε)^[p] ((opB N)^[q] (generatingFunctional N α))) 0 =
      (2 + ω ^ 2 * ε ^ 2) ^ p * (-2 : ℝ) ^ q *
        generatingFunctional N α 0 * α ^ (-(((p + q : ℕ) : ℝ) / 2)) *
        ∑ f : Fin p → Fin (N - 1), ∑ g : Fin q → Fin (N - 2),
          ∏ k : Fin (N - 1),
            (if Even (bondTupleExp N p q f g k) then
              quarticMomentRatio (bondTupleExp N p q f g k / 2) else 0) := by
  classical
  rw [opA_iter_opB_iter_generatingFunctional_zero_eq_integral N hα p q]
  have hexp : ∀ x : Fin (N - 1) → ℝ,
      (∑ i : Fin (N - 1), (x i) ^ 2) ^ p *
        (∑ i : Fin (N - 2), x ⟨i.val + 1, by omega⟩ * x ⟨i.val, by omega⟩) ^ q *
        Real.exp (-α * ∑ i : Fin (N - 1), (x i) ^ 4) =
      ∑ f : Fin p → Fin (N - 1), ∑ g : Fin q → Fin (N - 2),
        (∏ k : Fin (N - 1), (x k) ^ (bondTupleExp N p q f g k)) *
          Real.exp (-α * ∑ k : Fin (N - 1), (x k) ^ 4) := fun x ↦ by
    rw [Finset.sum_pow', Fintype.piFinset_univ, Finset.sum_pow', Fintype.piFinset_univ,
      Finset.sum_mul]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun g _ ↦ by
      rw [prod_pow_bondTupleExp]
  simp_rw [hexp]
  rw [integral_finsetSum _ fun f _ ↦
      integrable_finsetSum _ fun g _ ↦ integrable_monomial_exp hα _]
  have hinner : ∀ f : Fin p → Fin (N - 1),
      ∫ x : Fin (N - 1) → ℝ, ∑ g : Fin q → Fin (N - 2),
          (∏ k : Fin (N - 1), (x k) ^ (bondTupleExp N p q f g k)) *
            Real.exp (-α * ∑ k : Fin (N - 1), (x k) ^ 4) =
      ∑ g : Fin q → Fin (N - 2),
        generatingFunctional N α 0 * α ^ (-(((p + q : ℕ) : ℝ) / 2)) *
          ∏ k : Fin (N - 1),
            (if Even (bondTupleExp N p q f g k) then
              quarticMomentRatio (bondTupleExp N p q f g k / 2) else 0) := fun f ↦ by
    rw [integral_finsetSum _ fun g _ ↦ integrable_monomial_exp hα _]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [monomial_expectation_eq_prod hα (bondTupleExp N p q f g)]
    by_cases he : ∀ k : Fin (N - 1), Even (bondTupleExp N p q f g k)
    · have hhalf : 2 * ∑ k : Fin (N - 1), (bondTupleExp N p q f g k / 2) = 2 * p + 2 * q := by
        rw [Finset.mul_sum, ← sum_bondTupleExp N p q f g]
        exact Finset.sum_congr rfl fun k _ ↦ by rcases he k with ⟨m, hm⟩; omega
      have hsum_c : ∑ k : Fin (N - 1), (bondTupleExp N p q f g k / 2) = p + q := by omega
      have hsub := monomial_even_expectation_eq_generatingFunctional (N := N) hα
        (fun k ↦ bondTupleExp N p q f g k / 2)
      rw [monomial_expectation_eq_prod hα] at hsub
      have heq1 : (∏ i : Fin (N - 1),
          if Even (bondTupleExp N p q f g i) then
            quarticMoment α (bondTupleExp N p q f g i / 2) else 0) =
          ∏ i : Fin (N - 1),
            if Even (2 * (bondTupleExp N p q f g i / 2)) then
              quarticMoment α (2 * (bondTupleExp N p q f g i / 2) / 2) else 0 :=
        Finset.prod_congr rfl fun k _ ↦ by
          rcases he k with ⟨m, hm⟩; rw [hm, show 2 * ((m + m) / 2) = m + m by omega]
      have heq2 : (∏ i : Fin (N - 1),
          if Even (bondTupleExp N p q f g i) then
            quarticMomentRatio (bondTupleExp N p q f g i / 2) else 0) =
          ∏ i : Fin (N - 1), quarticMomentRatio (bondTupleExp N p q f g i / 2) :=
        Finset.prod_congr rfl fun k _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd (he k) h
      rw [heq1, hsub, hsum_c, heq2]
    · push Not at he; rcases he with ⟨k₀, hk₀⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ k₀) (ite_eq_right (Nat.not_even_iff_odd.mpr hk₀)),
        Finset.prod_eq_zero (Finset.mem_univ k₀) (ite_eq_right (Nat.not_even_iff_odd.mpr hk₀)),
        mul_zero]
  simp_rw [hinner, ← Finset.mul_sum]; ring

private lemma bondTupleExp_split_zero (N p q : ℕ) (f : Fin p → Fin (N - 1))
    (g : Fin q → Fin (N - 2)) (k : Fin (N - 1)) :
    bondTupleExp N p q f g k =
      2 * (Finset.univ.filter fun r : Fin p ↦ f r = k).card +
        bondTupleExp N 0 q default g k := by
  simp only [bondTupleExp]
  have h0 : (Finset.univ.filter fun r : Fin 0 ↦
      (default : Fin 0 → Fin (N - 1)) r = k) = ∅ := by ext r; exact Fin.elim0 r
  rw [h0, Finset.card_empty, mul_zero, zero_add, add_assoc]

private lemma tuple_sum_opA_opB_eq_sum_even_bonds (N p q : ℕ) :
    (∑ f : Fin p → Fin (N - 1), ∑ g : Fin q → Fin (N - 2),
      ∏ k : Fin (N - 1),
        (if Even (bondTupleExp N p q f g k) then
          quarticMomentRatio (bondTupleExp N p q f g k / 2) else 0)) =
    ∑ g : Fin q → Fin (N - 2),
      if ∀ k : Fin (N - 1), Even (bondTupleExp N 0 q default g k) then
        iterMomentSum p (fun k ↦ bondTupleExp N 0 q default g k / 2) else 0 := by
  classical
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  split_ifs with he
  · rw [← tuple_sum_eq_iterMomentSum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [momentWeight]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [bondTupleExp_split_zero]
    rcases he k with ⟨m, hm⟩
    have hev : Even (2 * (Finset.univ.filter fun r : Fin p ↦ f r = k).card +
        bondTupleExp N 0 q default g k) := by
      rw [hm]; exact ⟨(Finset.univ.filter fun r : Fin p ↦ f r = k).card + m, by omega⟩
    split_ifs; congr 1; omega
  · push Not at he; rcases he with ⟨k₀, hk₀⟩
    refine Finset.sum_eq_zero fun f _ ↦ Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
    split_ifs with hev
    · exfalso; apply Nat.not_even_iff_odd.mpr hk₀; rw [bondTupleExp_split_zero] at hev
      rcases hev with ⟨m, hm⟩
      exact ⟨m - (Finset.univ.filter fun r : Fin p ↦ f r = k₀).card, by omega⟩
    · rfl

/-! ### 3. Profile Recurrence Evaluations and Falling-Factorial Casts -/

private lemma rpow_neg_five_halves_div {ħ ε lam : ℝ}
    (hħ : 0 < ħ) (hε : 0 < ε) (hlam : 0 < lam) :
    (lam * ε / ħ) ^ (-(((5 : ℕ) : ℝ) / 2)) = 1 / (lam * ε / ħ) ^ (5 / 2 : ℝ) := by
  have hα : 0 < lam * ε / ħ := by positivity
  rw [show -(((5 : ℕ) : ℝ) / 2) = -(5 / 2 : ℝ) by norm_num, Real.rpow_neg hα.le, one_div]

private lemma falling_cast_from_one (N : ℕ) (hN : 1 ≤ N) :
    ((N - 1 - 0 : ℕ) : ℝ) = (N : ℝ) - 1 ∧
    ((N - 1 - 0 : ℕ) : ℝ) * ((N - 1 - 1 : ℕ) : ℝ) = ((N : ℝ) - 2) * ((N : ℝ) - 1) ∧
    ((N - 1 - 0 : ℕ) : ℝ) * ((N - 1 - 1 : ℕ) : ℝ) * ((N - 1 - 2 : ℕ) : ℝ) =
      ((N : ℝ) - 3) * ((N : ℝ) - 2) * ((N : ℝ) - 1) ∧
    ((N - 1 - 0 : ℕ) : ℝ) * ((N - 1 - 1 : ℕ) : ℝ) * ((N - 1 - 2 : ℕ) : ℝ) *
        ((N - 1 - 3 : ℕ) : ℝ) =
      ((N : ℝ) - 4) * ((N : ℝ) - 3) * ((N : ℝ) - 2) * ((N : ℝ) - 1) ∧
    ((N - 1 - 0 : ℕ) : ℝ) * ((N - 1 - 1 : ℕ) : ℝ) * ((N - 1 - 2 : ℕ) : ℝ) *
        ((N - 1 - 3 : ℕ) : ℝ) * ((N - 1 - 4 : ℕ) : ℝ) =
      ((N : ℝ) - 5) * ((N : ℝ) - 4) * ((N : ℝ) - 3) * ((N : ℝ) - 2) * ((N : ℝ) - 1) := by
  rcases le_or_gt 5 N with h5 | hlt
  · rw [Nat.sub_zero, Nat.cast_sub hN,
      show N - 1 - 1 = N - 2 by omega, Nat.cast_sub (by omega : 2 ≤ N),
      show N - 1 - 2 = N - 3 by omega, Nat.cast_sub (by omega : 3 ≤ N),
      show N - 1 - 3 = N - 4 by omega, Nat.cast_sub (by omega : 4 ≤ N),
      show N - 1 - 4 = N - 5 by omega, Nat.cast_sub h5]
    exact ⟨by push_cast; ring, by push_cast; ring, by push_cast; ring,
      by push_cast; ring, by push_cast; ring⟩
  · interval_cases N <;> norm_num

private lemma falling_cast_from_two (N : ℕ) (hN : 2 ≤ N) :
    ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 ∧
    ((N - 2 : ℕ) : ℝ) * ((N - 1 - 2 : ℕ) : ℝ) = ((N : ℝ) - 3) * ((N : ℝ) - 2) ∧
    ((N - 2 : ℕ) : ℝ) * ((N - 1 - 2 : ℕ) : ℝ) * ((N - 1 - 3 : ℕ) : ℝ) =
      ((N : ℝ) - 4) * ((N : ℝ) - 3) * ((N : ℝ) - 2) ∧
    ((N - 2 : ℕ) : ℝ) * ((N - 1 - 2 : ℕ) : ℝ) * ((N - 1 - 3 : ℕ) : ℝ) *
        ((N - 1 - 4 : ℕ) : ℝ) =
      ((N : ℝ) - 5) * ((N : ℝ) - 4) * ((N : ℝ) - 3) * ((N : ℝ) - 2) := by
  rcases le_or_gt 5 N with h5 | hlt
  · rw [Nat.cast_sub hN,
      show N - 1 - 2 = N - 3 by omega, Nat.cast_sub (by omega : 3 ≤ N),
      show N - 1 - 3 = N - 4 by omega, Nat.cast_sub (by omega : 4 ≤ N),
      show N - 1 - 4 = N - 5 by omega, Nat.cast_sub h5]
    exact ⟨by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring⟩
  · interval_cases N <;> norm_num

private lemma profileIterA_zero_1 (M a : ℕ) :
    profileIterA M 0 1 ![a] = quarticMomentRatio a := by simp [profileIterA]

private lemma profileIterA_zero_2 (M a b : ℕ) :
    profileIterA M 0 2 ![a, b] = quarticMomentRatio a * quarticMomentRatio b := by
  simp [profileIterA, Fin.prod_univ_two]

private lemma profileIterA_zero_3 (M a b c : ℕ) :
    profileIterA M 0 3 ![a, b, c] =
      quarticMomentRatio a * quarticMomentRatio b * quarticMomentRatio c := by
  rw [profileIterA, Fin.prod_univ_three]; simp [mul_assoc]

private lemma profileIterA_zero_4 (M a b c d : ℕ) :
    profileIterA M 0 4 ![a, b, c, d] =
      quarticMomentRatio a * quarticMomentRatio b *
        quarticMomentRatio c * quarticMomentRatio d := by
  rw [profileIterA, Fin.prod_univ_four]; simp [mul_assoc]

private lemma profileIterA_zero_5 (M a b c d e : ℕ) :
    profileIterA M 0 5 ![a, b, c, d, e] =
      quarticMomentRatio a * quarticMomentRatio b * quarticMomentRatio c *
        quarticMomentRatio d * quarticMomentRatio e := by
  rw [profileIterA, Fin.prod_univ_five]; simp [mul_assoc]

private lemma profileIterA_step_1 (M p a : ℕ) :
    profileIterA M (p + 1) 1 ![a] =
      profileIterA M p 1 ![a + 1] + ((M - 1 : ℕ) : ℝ) * profileIterA M p 2 ![a, 1] := by
  rw [profileIterA, Fin.sum_univ_one]
  change profileIterA M p 1 (Function.update ![a] 0 (a + 1)) +
      ((M - 1 : ℕ) : ℝ) * profileIterA M p 2 (Fin.snoc ![a] 1) = _
  rw [show Function.update ![a] 0 (a + 1) = ![a + 1] by ext i; fin_cases i; rfl,
    show Fin.snoc ![a] 1 = ![a, 1] by ext i; fin_cases i <;> rfl]

private lemma profileIterA_step_2 (M p a b : ℕ) :
    profileIterA M (p + 1) 2 ![a, b] =
      profileIterA M p 2 ![a + 1, b] + profileIterA M p 2 ![a, b + 1] +
        ((M - 2 : ℕ) : ℝ) * profileIterA M p 3 ![a, b, 1] := by
  rw [profileIterA, Fin.sum_univ_two]
  change profileIterA M p 2 (Function.update ![a, b] 0 (a + 1)) +
      profileIterA M p 2 (Function.update ![a, b] 1 (b + 1)) +
      ((M - 2 : ℕ) : ℝ) * profileIterA M p 3 (Fin.snoc ![a, b] 1) = _
  rw [show Function.update ![a, b] 0 (a + 1) = ![a + 1, b] by ext i; fin_cases i <;> rfl,
    show Function.update ![a, b] 1 (b + 1) = ![a, b + 1] by ext i; fin_cases i <;> rfl,
    show Fin.snoc ![a, b] 1 = ![a, b, 1] by ext i; fin_cases i <;> rfl]

private lemma profileIterA_step_3 (M p a b c : ℕ) :
    profileIterA M (p + 1) 3 ![a, b, c] =
      profileIterA M p 3 ![a + 1, b, c] + profileIterA M p 3 ![a, b + 1, c] +
        profileIterA M p 3 ![a, b, c + 1] +
        ((M - 3 : ℕ) : ℝ) * profileIterA M p 4 ![a, b, c, 1] := by
  rw [profileIterA, Fin.sum_univ_three]
  change profileIterA M p 3 (Function.update ![a, b, c] 0 (a + 1)) +
      profileIterA M p 3 (Function.update ![a, b, c] 1 (b + 1)) +
      profileIterA M p 3 (Function.update ![a, b, c] 2 (c + 1)) +
      ((M - 3 : ℕ) : ℝ) * profileIterA M p 4 (Fin.snoc ![a, b, c] 1) = _
  rw [show Function.update ![a, b, c] 0 (a + 1) = ![a + 1, b, c] by ext i; fin_cases i <;> rfl,
    show Function.update ![a, b, c] 1 (b + 1) = ![a, b + 1, c] by ext i; fin_cases i <;> rfl,
    show Function.update ![a, b, c] 2 (c + 1) = ![a, b, c + 1] by ext i; fin_cases i <;> rfl,
    show Fin.snoc ![a, b, c] 1 = ![a, b, c, 1] by ext i; fin_cases i <;> rfl]

private lemma profileIterA_step_4 (M p a b c d : ℕ) :
    profileIterA M (p + 1) 4 ![a, b, c, d] =
      profileIterA M p 4 ![a + 1, b, c, d] + profileIterA M p 4 ![a, b + 1, c, d] +
        profileIterA M p 4 ![a, b, c + 1, d] + profileIterA M p 4 ![a, b, c, d + 1] +
        ((M - 4 : ℕ) : ℝ) * profileIterA M p 5 ![a, b, c, d, 1] := by
  rw [profileIterA, Fin.sum_univ_four]
  change profileIterA M p 4 (Function.update ![a, b, c, d] 0 (a + 1)) +
      profileIterA M p 4 (Function.update ![a, b, c, d] 1 (b + 1)) +
      profileIterA M p 4 (Function.update ![a, b, c, d] 2 (c + 1)) +
      profileIterA M p 4 (Function.update ![a, b, c, d] 3 (d + 1)) +
      ((M - 4 : ℕ) : ℝ) * profileIterA M p 5 (Fin.snoc ![a, b, c, d] 1) = _
  rw [show Function.update ![a, b, c, d] 0 (a + 1) = ![a + 1, b, c, d] by
        ext i; fin_cases i <;> rfl,
    show Function.update ![a, b, c, d] 1 (b + 1) = ![a, b + 1, c, d] by
        ext i; fin_cases i <;> rfl,
    show Function.update ![a, b, c, d] 2 (c + 1) = ![a, b, c + 1, d] by
        ext i; fin_cases i <;> rfl,
    show Function.update ![a, b, c, d] 3 (d + 1) = ![a, b, c, d + 1] by
        ext i; fin_cases i <;> rfl,
    show Fin.snoc ![a, b, c, d] 1 = ![a, b, c, d, 1] by ext i; fin_cases i <;> rfl]

private lemma profileIterA_three_pair_one_one (M : ℕ) :
    profileIterA M 3 2 ![1, 1] =
      ((M - 2 : ℕ) : ℝ) * ((M - 3 : ℕ) : ℝ) * ((M - 4 : ℕ) : ℝ) * (quarticMomentRatio 1) ^ 5 +
      9 * ((M - 2 : ℕ) : ℝ) * ((M - 3 : ℕ) : ℝ) *
        quarticMomentRatio 2 * (quarticMomentRatio 1) ^ 3 +
      7 * ((M - 2 : ℕ) : ℝ) * quarticMomentRatio 3 * (quarticMomentRatio 1) ^ 2 +
      2 * quarticMomentRatio 4 * quarticMomentRatio 1 +
      12 * ((M - 2 : ℕ) : ℝ) * (quarticMomentRatio 2) ^ 2 * quarticMomentRatio 1 +
      6 * quarticMomentRatio 3 * quarticMomentRatio 2 := by
  simp only [profileIterA_step_2, profileIterA_step_3, profileIterA_step_4,
    profileIterA_zero_2, profileIterA_zero_3, profileIterA_zero_4, profileIterA_zero_5]
  ring

private lemma profileIterA_five_empty (M : ℕ) :
    profileIterA M 5 0 Fin.elim0 =
      ((M - 0 : ℕ) : ℝ) * ((M - 1 : ℕ) : ℝ) * ((M - 2 : ℕ) : ℝ) *
        ((M - 3 : ℕ) : ℝ) * ((M - 4 : ℕ) : ℝ) * (quarticMomentRatio 1) ^ 5 +
      10 * (((M - 0 : ℕ) : ℝ) * ((M - 1 : ℕ) : ℝ) * ((M - 2 : ℕ) : ℝ) * ((M - 3 : ℕ) : ℝ)) *
        quarticMomentRatio 2 * (quarticMomentRatio 1) ^ 3 +
      10 * (((M - 0 : ℕ) : ℝ) * ((M - 1 : ℕ) : ℝ) * ((M - 2 : ℕ) : ℝ)) *
        quarticMomentRatio 3 * (quarticMomentRatio 1) ^ 2 +
      5 * (((M - 0 : ℕ) : ℝ) * ((M - 1 : ℕ) : ℝ)) *
        quarticMomentRatio 4 * quarticMomentRatio 1 +
      15 * (((M - 0 : ℕ) : ℝ) * ((M - 1 : ℕ) : ℝ) * ((M - 2 : ℕ) : ℝ)) *
        (quarticMomentRatio 2) ^ 2 * quarticMomentRatio 1 +
      10 * (((M - 0 : ℕ) : ℝ) * ((M - 1 : ℕ) : ℝ)) *
        quarticMomentRatio 3 * quarticMomentRatio 2 +
      ((M - 0 : ℕ) : ℝ) * quarticMomentRatio 5 := by
  have h0 : Fin.snoc (Fin.elim0 : Fin 0 → ℕ) 1 = ![1] := by ext i; fin_cases i; rfl
  rw [profileIterA, Fin.sum_univ_zero, zero_add, h0, profileIterA_step_1,
    profileIterA_three_pair_one_one]
  simp only [profileIterA_step_1, profileIterA_step_2, profileIterA_step_3,
    profileIterA_zero_1, profileIterA_zero_2, profileIterA_zero_3, profileIterA_zero_4]
  ring

/-! ### 4. Exact Evaluations of `Â^5 Z[0]` and `Â^3 B̂^2 Z[0]` -/

/-- Exact closed-form evaluation of `Â^5 Z[J]|_{J=0}` for `N ≥ 1`. -/
theorem opA_five_generatingFunctional_zero (N : ℕ) (hN : 1 ≤ N) {ω ħ ε lam : ℝ}
    (hħ : 0 < ħ) (hε : 0 < ε) (hlam : 0 < lam) :
    (opA N ω ε)^[5] (generatingFunctional N (lam * ε / ħ)) 0 =
      (2 + ω ^ 2 * ε ^ 2) ^ 5 *
        (generatingFunctional N (lam * ε / ħ) 0 / (lam * ε / ħ) ^ (5 / 2 : ℝ)) *
        (((N : ℝ) - 5) * ((N : ℝ) - 4) * ((N : ℝ) - 3) * ((N : ℝ) - 2) * ((N : ℝ) - 1) *
            Real.Gamma (3 / 4) ^ 5 / (1024 * Real.Gamma (5 / 4) ^ 5) +
          5 * ((N : ℝ) - 4) * ((N : ℝ) - 3) * ((N : ℝ) - 2) * ((N : ℝ) - 1) *
            Real.Gamma (3 / 4) ^ 3 / (128 * Real.Gamma (5 / 4) ^ 3) +
          5 * ((N : ℝ) - 3) * ((N : ℝ) - 2) * ((N : ℝ) - 1) *
            Real.Gamma (7 / 4) * Real.Gamma (3 / 4) ^ 2 / (32 * Real.Gamma (5 / 4) ^ 3) +
          5 * ((N : ℝ) - 2) * ((N : ℝ) - 1) *
            Real.Gamma (9 / 4) * Real.Gamma (3 / 4) / (16 * Real.Gamma (5 / 4) ^ 2) +
          15 * ((N : ℝ) - 3) * ((N : ℝ) - 2) * ((N : ℝ) - 1) *
            Real.Gamma (3 / 4) / (64 * Real.Gamma (5 / 4)) +
          5 * ((N : ℝ) - 2) * ((N : ℝ) - 1) *
            Real.Gamma (7 / 4) / (8 * Real.Gamma (5 / 4)) +
          ((N : ℝ) - 1) * Real.Gamma (11 / 4) / (4 * Real.Gamma (5 / 4))) := by
  have hα : 0 < lam * ε / ħ := by positivity
  have hbase := opA_iter_opB_iter_eq_bondTuple_sum N hα 5 0 (ω := ω) (ε := ε)
  simp only [Function.iterate_zero, id_eq, pow_zero, mul_one, add_zero] at hbase
  rw [hbase, tuple_sum_opA_opB_eq_sum_even_bonds N 5 0, Fintype.sum_unique]
  have hzero_exp : ∀ k : Fin (N - 1),
      bondTupleExp N 0 0 default (default : Fin 0 → Fin (N - 2)) k = 0 := fun k ↦ by
    have h1 : (Finset.univ.filter fun r : Fin 0 ↦
        (default : Fin 0 → Fin (N - 1)) r = k) = ∅ := by ext r; exact Fin.elim0 r
    have h2 : (Finset.univ.filter fun s : Fin 0 ↦
        bondRight ((default : Fin 0 → Fin (N - 2)) s) = k) = ∅ := by ext s; exact Fin.elim0 s
    have h3 : (Finset.univ.filter fun s : Fin 0 ↦
        bondLeft ((default : Fin 0 → Fin (N - 2)) s) = k) = ∅ := by ext s; exact Fin.elim0 s
    rw [bondTupleExp, h1, h2, h3, Finset.card_empty, mul_zero, add_zero, add_zero]
  simp_rw [hzero_exp]
  have hev : ∀ _k : Fin (N - 1), Even 0 := fun _ ↦ Even.zero
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hev h]
  have hrep : Represents (fun _ : Fin (N - 1) ↦ (0 : ℕ) / 2) Fin.elim0 Fin.elim0 :=
    ⟨fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j, fun _ _ ↦ rfl⟩
  rw [iterMomentSum_eq_profileIterA 5 hrep, profileIterA_five_empty,
    rpow_neg_five_halves_div hħ hε hlam, quarticMomentRatio_one, quarticMomentRatio_two,
    quarticMomentRatio_three, quarticMomentRatio_four, quarticMomentRatio_five]
  rcases falling_cast_from_one N hN with ⟨hc1, hc2, hc3, hc4, hc5⟩
  rw [hc5, hc4, hc3, hc2, hc1]
  have hg54 : Real.Gamma (5 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  field_simp; ring

private def bondMult {K q : ℕ} (g : Fin q → Fin K) (e : Fin K) : ℕ :=
  (Finset.univ.filter fun s : Fin q ↦ g s = e).card

private lemma bondTupleExp_zero_eq_bondMult (N q : ℕ) (g : Fin q → Fin (N - 2))
    (k : Fin (N - 1)) :
    bondTupleExp N 0 q default g k =
      (if hkR : 0 < k.val then bondMult g ⟨k.val - 1, by omega⟩ else 0) +
        (if hkL : k.val < N - 2 then bondMult g ⟨k.val, hkL⟩ else 0) := by
  have h0 : (Finset.univ.filter fun r : Fin 0 ↦
      (default : Fin 0 → Fin (N - 1)) r = k) = ∅ := by ext r; exact Fin.elim0 r
  rw [bondTupleExp, h0, Finset.card_empty, mul_zero, zero_add]
  congr 1
  · split_ifs with hkR
    · rw [bondMult]
      exact congrArg Finset.card (Finset.ext fun s ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, bondRight, Fin.ext_iff]; omega)
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro s _ hs; have hv := congrArg Fin.val hs; dsimp [bondRight] at hv; omega
  · split_ifs with hkL
    · rw [bondMult]
      exact congrArg Finset.card (Finset.ext fun s ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, bondLeft, Fin.ext_iff])
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro s _ hs; have hv := congrArg Fin.val hs; have hlt := (g s).isLt
      dsimp [bondLeft] at hv; omega

private lemma even_bondTupleExp_iff_even_bondMult (N q : ℕ) (g : Fin q → Fin (N - 2)) :
    (∀ k : Fin (N - 1), Even (bondTupleExp N 0 q default g k)) ↔
      ∀ e : Fin (N - 2), Even (bondMult g e) := by
  refine ⟨fun hk ↦ ?_, fun he k ↦ ?_⟩
  · have hstrong : ∀ n : ℕ, ∀ hn : n < N - 2, Even (bondMult g ⟨n, hn⟩) := fun n ↦ by
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro hn; have hk_n := hk ⟨n, by omega⟩; rw [bondTupleExp_zero_eq_bondMult] at hk_n
        rcases Nat.eq_zero_or_pos n with rfl | hpos
        · simp only [lt_self_iff_false, ↓reduceDIte, hn, zero_add] at hk_n; exact hk_n
        · simp only [hpos, ↓reduceDIte, hn] at hk_n
          rcases hk_n with ⟨m₁, hm₁⟩
          rcases ih (n - 1) (by omega) (by omega) with ⟨m₂, hm₂⟩
          exact ⟨m₁ - m₂, by omega⟩
    exact fun e ↦ hstrong e.val e.isLt
  · rw [bondTupleExp_zero_eq_bondMult]
    exact Even.add (by split_ifs <;> [exact he _; exact Even.zero])
      (by split_ifs <;> [exact he _; exact Even.zero])

/-- Exact closed-form evaluation of `Â^3 B̂^2 Z[J]|_{J=0}` for `N ≥ 2`. -/
theorem opA_cube_opB_sq_generatingFunctional_zero (N : ℕ) (hN : 2 ≤ N) {ω ħ ε lam : ℝ}
    (hħ : 0 < ħ) (hε : 0 < ε) (hlam : 0 < lam) :
    (opA N ω ε)^[3] ((opB N)^[2] (generatingFunctional N (lam * ε / ħ))) 0 =
      4 * (2 + ω ^ 2 * ε ^ 2) ^ 3 *
        (generatingFunctional N (lam * ε / ħ) 0 / (lam * ε / ħ) ^ (5 / 2 : ℝ)) *
        (((N : ℝ) - 5) * ((N : ℝ) - 4) * ((N : ℝ) - 3) * ((N : ℝ) - 2) *
            Real.Gamma (3 / 4) ^ 5 / (1024 * Real.Gamma (5 / 4) ^ 5) +
          9 * ((N : ℝ) - 4) * ((N : ℝ) - 3) * ((N : ℝ) - 2) *
            Real.Gamma (3 / 4) ^ 3 / (256 * Real.Gamma (5 / 4) ^ 3) +
          7 * ((N : ℝ) - 3) * ((N : ℝ) - 2) *
            Real.Gamma (7 / 4) * Real.Gamma (3 / 4) ^ 2 / (64 * Real.Gamma (5 / 4) ^ 3) +
          ((N : ℝ) - 2) *
            Real.Gamma (9 / 4) * Real.Gamma (3 / 4) / (8 * Real.Gamma (5 / 4) ^ 2) +
          3 * ((N : ℝ) - 3) * ((N : ℝ) - 2) *
            Real.Gamma (3 / 4) / (16 * Real.Gamma (5 / 4)) +
          3 * ((N : ℝ) - 2) *
            Real.Gamma (7 / 4) / (8 * Real.Gamma (5 / 4))) := by
  have hα : 0 < lam * ε / ħ := by positivity
  rw [opA_iter_opB_iter_eq_bondTuple_sum N hα 3 2, tuple_sum_opA_opB_eq_sum_even_bonds N 3 2]
  have hg_eval : ∀ g : Fin 2 → Fin (N - 2),
      (if ∀ k : Fin (N - 1), Even (bondTupleExp N 0 2 default g k) then
        iterMomentSum 3 (fun k ↦ bondTupleExp N 0 2 default g k / 2) else 0) =
      if g 0 = g 1 then profileIterA (N - 1) 3 2 ![1, 1] else 0 := fun g ↦ by
    by_cases hg01 : g 0 = g 1
    · have hte : ∀ k : Fin (N - 1), bondTupleExp N 0 2 default g k =
          (if bondRight (g 0) = k then 2 else 0) + (if bondLeft (g 0) = k then 2 else 0) :=
        fun k ↦ by
          have h0 : (Finset.univ.filter fun r : Fin 0 ↦
              (default : Fin 0 → Fin (N - 1)) r = k) = ∅ := by ext r; exact Fin.elim0 r
          rw [bondTupleExp, h0, Finset.card_empty, mul_zero, zero_add,
            Finset.card_filter, Fin.sum_univ_two, Finset.card_filter, Fin.sum_univ_two, ← hg01]
          split_ifs <;> norm_num
      have hev : ∀ k : Fin (N - 1), Even (bondTupleExp N 0 2 default g k) := fun k ↦ by
        rw [hte k]; split_ifs <;> decide
      have hne : bondRight (g 0) ≠ bondLeft (g 0) := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp [bondLeft, bondRight] at hv; omega
      have hrep : Represents (fun k ↦ bondTupleExp N 0 2 default g k / 2)
          ![bondLeft (g 0), bondRight (g 0)] ![1, 1] :=
        ⟨fun j₁ j₂ h12 ↦ by
          fin_cases j₁ <;> fin_cases j₂ <;> first | rfl | exact absurd h12 hne |
            exact absurd h12 hne.symm,
         fun j ↦ by
          fin_cases j
          · change bondTupleExp N 0 2 default g (bondLeft (g 0)) / 2 = 1; simp [hte, hne]
          · change bondTupleExp N 0 2 default g (bondRight (g 0)) / 2 = 1; simp [hte, hne.symm],
         fun i hi ↦ by
          have hi0 : bondLeft (g 0) ≠ i := hi 0
          have hi1 : bondRight (g 0) ≠ i := hi 1
          simp [hte, hi0, hi1]⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hev h, ite_eq_left_iff.mpr fun h ↦ absurd hg01 h,
        iterMomentSum_eq_profileIterA 3 hrep]
    · have hnot : ¬ ∀ k : Fin (N - 1), Even (bondTupleExp N 0 2 default g k) := fun hall ↦ by
        have h0 := (even_bondTupleExp_iff_even_bondMult N 2 g).mp hall (g 0)
        rw [bondMult, Finset.card_filter, Fin.sum_univ_two,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
          ite_eq_right_iff.mpr fun h ↦ absurd h.symm hg01] at h0
        rcases h0 with ⟨m, hm⟩; omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, ite_eq_right_iff.mpr fun h ↦ absurd h hg01]
  simp_rw [hg_eval]
  have hdiag : (∑ g : Fin 2 → Fin (N - 2),
      if g 0 = g 1 then profileIterA (N - 1) 3 2 ![1, 1] else 0) =
      ((N - 2 : ℕ) : ℝ) * profileIterA (N - 1) 3 2 ![1, 1] := by
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin 2 ↦ Fin (N - 2))), Fintype.sum_prod_type]
    have hrow : ∀ e : Fin (N - 2),
        (∑ f' : Fin 1 → Fin (N - 2),
           if Fin.consEquiv (fun _ : Fin 2 ↦ Fin (N - 2)) (e, f') 0 =
              Fin.consEquiv (fun _ : Fin 2 ↦ Fin (N - 2)) (e, f') 1 then
            profileIterA (N - 1) 3 2 ![1, 1] else 0) =
        profileIterA (N - 1) 3 2 ![1, 1] := fun e ↦ by
      rw [Finset.sum_eq_single (fun _ ↦ e)]
      · simp
      · intro f' _ hf'
        simp [show e ≠ f' 0 from fun h ↦ hf' (funext fun r ↦ by fin_cases r; exact h.symm)]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hdiag, profileIterA_three_pair_one_one, show (3 + 2 : ℕ) = 5 by norm_num,
    rpow_neg_five_halves_div hħ hε hlam, quarticMomentRatio_one, quarticMomentRatio_two,
    quarticMomentRatio_three, quarticMomentRatio_four]
  rcases falling_cast_from_two N hN with ⟨hc1, hc2, hc3, hc4⟩
  set r1 : ℝ := Real.Gamma (3 / 4) / (4 * Real.Gamma (5 / 4))
  set r3 : ℝ := Real.Gamma (7 / 4) / (4 * Real.Gamma (5 / 4))
  set r4 : ℝ := Real.Gamma (9 / 4) / (4 * Real.Gamma (5 / 4))
  have hexpand : ((N - 2 : ℕ) : ℝ) *
      (((N - 1 - 2 : ℕ) : ℝ) * ((N - 1 - 3 : ℕ) : ℝ) * ((N - 1 - 4 : ℕ) : ℝ) * r1 ^ 5 +
        9 * ((N - 1 - 2 : ℕ) : ℝ) * ((N - 1 - 3 : ℕ) : ℝ) * (1 / 4) * r1 ^ 3 +
        7 * ((N - 1 - 2 : ℕ) : ℝ) * r3 * r1 ^ 2 + 2 * r4 * r1 +
        12 * ((N - 1 - 2 : ℕ) : ℝ) * (1 / 4) ^ 2 * r1 + 6 * r3 * (1 / 4)) =
      (((N - 2 : ℕ) : ℝ) * ((N - 1 - 2 : ℕ) : ℝ) * ((N - 1 - 3 : ℕ) : ℝ) *
          ((N - 1 - 4 : ℕ) : ℝ)) * r1 ^ 5 +
        9 * (((N - 2 : ℕ) : ℝ) * ((N - 1 - 2 : ℕ) : ℝ) * ((N - 1 - 3 : ℕ) : ℝ)) *
          (1 / 4) * r1 ^ 3 +
        7 * (((N - 2 : ℕ) : ℝ) * ((N - 1 - 2 : ℕ) : ℝ)) * r3 * r1 ^ 2 +
        2 * ((N - 2 : ℕ) : ℝ) * r4 * r1 +
        12 * (((N - 2 : ℕ) : ℝ) * ((N - 1 - 2 : ℕ) : ℝ)) * (1 / 4) ^ 2 * r1 +
        6 * ((N - 2 : ℕ) : ℝ) * r3 * (1 / 4) := by ring
  rw [hexpand, hc4, hc3, hc2, hc1]
  dsimp only [r1, r3, r4]
  have hg54 : Real.Gamma (5 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  field_simp; ring

/-! ### 5. Exact Evaluation of `Â B̂^4 Z[0]` and `N = 2` Counterexample -/

private lemma even_bondMult_fin4_iff {K : ℕ} (g : Fin 4 → Fin K) :
    (∀ e : Fin K, Even (bondMult g e)) ↔
      ((g 0 = g 1 ∧ g 0 = g 2 ∧ g 0 = g 3) ∨
       (g 0 = g 1 ∧ g 2 = g 3 ∧ g 0 ≠ g 2) ∨
       (g 0 = g 2 ∧ g 1 = g 3 ∧ g 0 ≠ g 1) ∨
       (g 0 = g 3 ∧ g 1 = g 2 ∧ g 0 ≠ g 1)) := by
  have hbm : ∀ e : Fin K, bondMult g e =
      (if g 0 = e then 1 else 0) + (if g 1 = e then 1 else 0) +
        (if g 2 = e then 1 else 0) + (if g 3 = e then 1 else 0) := fun e ↦ by
    rw [bondMult, Finset.card_filter, Fin.sum_univ_four]
  refine ⟨fun he ↦ ?_, fun h e ↦ ?_⟩
  · have h0 := he (g 0); have h1 := he (g 1); have h2 := he (g 2)
    rw [hbm] at h0 h1 h2
    by_cases h01 : g 0 = g 1 <;> by_cases h02 : g 0 = g 2 <;> by_cases h03 : g 0 = g 3
    · exact Or.inl ⟨h01, h02, h03⟩
    · simp only [↓reduceIte, h01.symm, h02.symm, Ne.symm h03] at h0; rcases h0 with ⟨m, hm⟩; omega
    · simp only [↓reduceIte, h01.symm, Ne.symm h02, h03.symm] at h0; rcases h0 with ⟨m, hm⟩; omega
    · by_cases h23 : g 2 = g 3
      · exact Or.inr (Or.inl ⟨h01, h23, h02⟩)
      · simp only [h02, show g 1 ≠ g 2 from fun h ↦ h02 (h01.trans h), ↓reduceIte,
          Ne.symm h23] at h2
        rcases h2 with ⟨m, hm⟩; omega
    · simp only [↓reduceIte, Ne.symm h01, h02.symm, h03.symm] at h0; rcases h0 with ⟨m, hm⟩; omega
    · by_cases h13 : g 1 = g 3
      · exact Or.inr (Or.inr (Or.inl ⟨h02, h13, h01⟩))
      · simp only [h01, ↓reduceIte, show g 2 ≠ g 1 from fun h ↦ h01 (h02.trans h),
          Ne.symm h13] at h1
        rcases h1 with ⟨m, hm⟩; omega
    · by_cases h12 : g 1 = g 2
      · exact Or.inr (Or.inr (Or.inr ⟨h03, h12, h01⟩))
      · simp only [h01, ↓reduceIte, Ne.symm h12,
          show g 3 ≠ g 1 from fun h ↦ h01 (h03.trans h)] at h1
        rcases h1 with ⟨m, hm⟩; omega
    · simp only [↓reduceIte, Ne.symm h01, Ne.symm h02, Ne.symm h03] at h0
      rcases h0 with ⟨m, hm⟩; omega
  · rw [hbm]
    rcases h with ⟨h01, h02, h03⟩ | ⟨h01, h23, _⟩ | ⟨h02, h13, _⟩ | ⟨h03, h12, _⟩
    · rw [← h01, ← h02, ← h03]; split_ifs <;> decide
    · rw [← h01, ← h23]; split_ifs <;> decide
    · rw [← h02, ← h13]; split_ifs <;> decide
    · rw [← h03, ← h12]; split_ifs <;> decide

private def twoBondHalfExp (N : ℕ) (e₁ e₂ : Fin (N - 2)) (k : Fin (N - 1)) : ℕ :=
  (if bondRight e₁ = k then 1 else 0) + (if bondLeft e₁ = k then 1 else 0) +
    (if bondRight e₂ = k then 1 else 0) + (if bondLeft e₂ = k then 1 else 0)

private noncomputable def twoBondVal (N : ℕ) (e₁ e₂ : Fin (N - 2)) : ℝ :=
  iterMomentSum 1 (twoBondHalfExp N e₁ e₂)

private lemma twoBondHalfExp_symm (N : ℕ) (e₁ e₂ : Fin (N - 2)) :
    twoBondHalfExp N e₁ e₂ = twoBondHalfExp N e₂ e₁ := by
  ext k; simp only [twoBondHalfExp]; omega

private lemma bondTupleExp_fin4_pair_div_two (N : ℕ) (g : Fin 4 → Fin (N - 2))
    (e₁ e₂ : Fin (N - 2))
    (h : (g 0 = e₁ ∧ g 1 = e₁ ∧ g 2 = e₂ ∧ g 3 = e₂) ∨
         (g 0 = e₁ ∧ g 2 = e₁ ∧ g 1 = e₂ ∧ g 3 = e₂) ∨
         (g 0 = e₁ ∧ g 3 = e₁ ∧ g 1 = e₂ ∧ g 2 = e₂)) :
    (fun k : Fin (N - 1) ↦ bondTupleExp N 0 4 default g k / 2) = twoBondHalfExp N e₁ e₂ := by
  ext k
  have h0 : (Finset.univ.filter fun r : Fin 0 ↦
      (default : Fin 0 → Fin (N - 1)) r = k) = ∅ := by ext r; exact Fin.elim0 r
  rw [bondTupleExp, h0, Finset.card_empty, mul_zero, zero_add,
    Finset.card_filter, Fin.sum_univ_four, Finset.card_filter, Fin.sum_univ_four, twoBondHalfExp]
  rcases h with ⟨h0', h1', h2', h3'⟩ | ⟨h0', h2', h1', h3'⟩ | ⟨h0', h3', h1', h2'⟩ <;>
    (rw [h0', h1', h2', h3']; split_ifs <;> omega)

private lemma twoBondVal_diag (N : ℕ) (e : Fin (N - 2)) :
    twoBondVal N e e = profileIterA (N - 1) 1 2 ![2, 2] := by
  have hRL : bondRight e ≠ bondLeft e := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [bondLeft, bondRight] at hv; omega
  have hrep : Represents (twoBondHalfExp N e e) ![bondLeft e, bondRight e] ![2, 2] :=
    ⟨fun j₁ j₂ h ↦ by
      fin_cases j₁ <;> fin_cases j₂ <;>
        first | rfl | exact absurd h hRL | exact absurd h hRL.symm,
     fun j ↦ by
      fin_cases j
      · change twoBondHalfExp N e e (bondLeft e) = 2; simp [twoBondHalfExp, hRL]
      · change twoBondHalfExp N e e (bondRight e) = 2; simp [twoBondHalfExp, hRL.symm],
     fun i hi ↦ by
      have hi0 : bondLeft e ≠ i := hi 0
      have hi1 : bondRight e ≠ i := hi 1
      simp [twoBondHalfExp, hi0, hi1]⟩
  exact iterMomentSum_eq_profileIterA 1 hrep

private lemma twoBondVal_adj_lt (N : ℕ) {e₁ e₂ : Fin (N - 2)} (hadj : e₁.val + 1 = e₂.val) :
    twoBondVal N e₁ e₂ = profileIterA (N - 1) 1 3 ![1, 2, 1] := by
  have hmid : bondRight e₁ = bondLeft e₂ := Fin.ext hadj
  have h01 : bondLeft e₁ ≠ bondRight e₁ := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [bondLeft, bondRight] at hv; omega
  have h02 : bondLeft e₁ ≠ bondRight e₂ := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [bondLeft, bondRight] at hv; omega
  have h12 : bondRight e₁ ≠ bondRight e₂ := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [bondRight] at hv; omega
  have hrep : Represents (twoBondHalfExp N e₁ e₂)
      ![bondLeft e₁, bondRight e₁, bondRight e₂] ![1, 2, 1] := by
    refine ⟨fun j₁ j₂ h ↦ ?_, fun j ↦ ?_, fun i hi ↦ ?_⟩
    · fin_cases j₁ <;> fin_cases j₂ <;>
        first | rfl | exact absurd h h01 | exact absurd h h01.symm |
          exact absurd h h02 | exact absurd h h02.symm |
          exact absurd h h12 | exact absurd h h12.symm
    · fin_cases j
      · change twoBondHalfExp N e₁ e₂ (bondLeft e₁) = 1
        rw [twoBondHalfExp, ← hmid]; simp [h01.symm, h02.symm]
      · change twoBondHalfExp N e₁ e₂ (bondRight e₁) = 2
        rw [twoBondHalfExp, ← hmid]; simp [h01, h12.symm]
      · change twoBondHalfExp N e₁ e₂ (bondRight e₂) = 1
        rw [twoBondHalfExp, ← hmid]; simp [h02, h12]
    · have hi0 : bondLeft e₁ ≠ i := hi 0
      have hi1 : bondRight e₁ ≠ i := hi 1
      have hi2 : bondRight e₂ ≠ i := hi 2
      rw [twoBondHalfExp, ← hmid]; simp [hi0, hi1, hi2]
  exact iterMomentSum_eq_profileIterA 1 hrep

private lemma twoBondVal_nonadj (N : ℕ) {e₁ e₂ : Fin (N - 2)}
    (hne : e₁ ≠ e₂) (h12 : e₁.val + 1 ≠ e₂.val) (h21 : e₂.val + 1 ≠ e₁.val) :
    twoBondVal N e₁ e₂ = profileIterA (N - 1) 1 4 ![1, 1, 1, 1] := by
  have hv_ne : e₁.val ≠ e₂.val := fun h ↦ hne (Fin.ext h)
  have hL1R1 : bondLeft e₁ ≠ bondRight e₁ := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [bondLeft, bondRight] at hv; omega
  have hL1L2 : bondLeft e₁ ≠ bondLeft e₂ := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [bondLeft] at hv; omega
  have hL1R2 : bondLeft e₁ ≠ bondRight e₂ := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [bondLeft, bondRight] at hv; omega
  have hR1L2 : bondRight e₁ ≠ bondLeft e₂ := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [bondLeft, bondRight] at hv; omega
  have hR1R2 : bondRight e₁ ≠ bondRight e₂ := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [bondRight] at hv; omega
  have hL2R2 : bondLeft e₂ ≠ bondRight e₂ := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [bondLeft, bondRight] at hv; omega
  have hrep : Represents (twoBondHalfExp N e₁ e₂)
      ![bondLeft e₁, bondRight e₁, bondLeft e₂, bondRight e₂] ![1, 1, 1, 1] := by
    refine ⟨fun j₁ j₂ h ↦ ?_, fun j ↦ ?_, fun i hi ↦ ?_⟩
    · fin_cases j₁ <;> fin_cases j₂ <;>
        first | rfl | exact absurd h hL1R1 | exact absurd h hL1R1.symm |
          exact absurd h hL1L2 | exact absurd h hL1L2.symm |
          exact absurd h hL1R2 | exact absurd h hL1R2.symm |
          exact absurd h hR1L2 | exact absurd h hR1L2.symm |
          exact absurd h hR1R2 | exact absurd h hR1R2.symm |
          exact absurd h hL2R2 | exact absurd h hL2R2.symm
    · fin_cases j
      · change twoBondHalfExp N e₁ e₂ (bondLeft e₁) = 1
        simp [twoBondHalfExp, hL1R1.symm, hL1L2.symm, hL1R2.symm]
      · change twoBondHalfExp N e₁ e₂ (bondRight e₁) = 1
        simp [twoBondHalfExp, hL1R1, hR1L2.symm, hR1R2.symm]
      · change twoBondHalfExp N e₁ e₂ (bondLeft e₂) = 1
        simp [twoBondHalfExp, hL1L2, hR1L2, hL2R2.symm]
      · change twoBondHalfExp N e₁ e₂ (bondRight e₂) = 1
        simp [twoBondHalfExp, hL1R2, hR1R2, hL2R2]
    · have hi0 : bondLeft e₁ ≠ i := hi 0
      have hi1 : bondRight e₁ ≠ i := hi 1
      have hi2 : bondLeft e₂ ≠ i := hi 2
      have hi3 : bondRight e₂ ≠ i := hi 3
      simp [twoBondHalfExp, hi0, hi1, hi2, hi3]
  exact iterMomentSum_eq_profileIterA 1 hrep

private lemma card_adj_lt (K : ℕ) :
    ((Finset.univ : Finset (Fin K × Fin K)).filter (fun p ↦ p.1.val + 1 = p.2.val)).card =
      K - 1 := by
  rw [← Fintype.card_fin (K - 1), ← Finset.card_univ]
  refine (Finset.card_bij (fun (i : Fin (K - 1)) _ ↦
      ((⟨i.val, by omega⟩ : Fin K), (⟨i.val + 1, by omega⟩ : Fin K)))
    (fun _ _ ↦ by simp)
    (fun _ _ _ _ h ↦ Fin.ext (congrArg (fun p : Fin K × Fin K ↦ p.1.val) h))
    (fun p hp ↦ ?_)).symm
  rw [Finset.mem_filter] at hp; have hp2 := p.2.isLt
  refine ⟨⟨p.1.val, by omega⟩, Finset.mem_univ _, ?_⟩
  ext <;> dsimp; omega

private lemma card_adj_gt (K : ℕ) :
    ((Finset.univ : Finset (Fin K × Fin K)).filter (fun p ↦ p.2.val + 1 = p.1.val)).card =
      K - 1 := by
  rw [← Fintype.card_fin (K - 1), ← Finset.card_univ]
  refine (Finset.card_bij (fun (i : Fin (K - 1)) _ ↦
      ((⟨i.val + 1, by omega⟩ : Fin K), (⟨i.val, by omega⟩ : Fin K)))
    (fun _ _ ↦ by simp)
    (fun _ _ _ _ h ↦ Fin.ext (congrArg (fun p : Fin K × Fin K ↦ p.2.val) h))
    (fun p hp ↦ ?_)).symm
  rw [Finset.mem_filter] at hp; have hp1 := p.1.isLt
  refine ⟨⟨p.2.val, by omega⟩, Finset.mem_univ _, ?_⟩
  ext <;> dsimp; omega

private lemma sum_offdiag_twoBondVal (N : ℕ) (hN : 3 ≤ N) :
    (∑ p ∈ (Finset.univ : Finset (Fin (N - 2) × Fin (N - 2))).filter (fun p ↦ p.1 ≠ p.2),
      twoBondVal N p.1 p.2) =
    2 * ((N - 3 : ℕ) : ℝ) * profileIterA (N - 1) 1 3 ![1, 2, 1] +
      (((N - 4) * (N - 3) : ℕ) : ℝ) * profileIterA (N - 1) 1 4 ![1, 1, 1, 1] := by
  classical
  set K := N - 2
  let D : Finset (Fin K × Fin K) := Finset.univ.filter (fun p ↦ p.1 ≠ p.2)
  let A₁ : Finset (Fin K × Fin K) := Finset.univ.filter (fun p ↦ p.1.val + 1 = p.2.val)
  let A₂ : Finset (Fin K × Fin K) := Finset.univ.filter (fun p ↦ p.2.val + 1 = p.1.val)
  let A : Finset (Fin K × Fin K) := A₁ ∪ A₂
  have hdisj : Disjoint A₁ A₂ := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
    rw [Finset.mem_filter] at hp1 hp2; omega
  have hsub : A ⊆ D := fun p hp ↦ by
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, fun heq ↦ ?_⟩
    have hv := congrArg Fin.val heq; rcases hp with ⟨_, h1⟩ | ⟨_, h2⟩ <;> omega
  have hcardA : A.card = 2 * (K - 1) := by
    rw [Finset.card_union_of_disjoint hdisj, card_adj_lt K, card_adj_gt K]; omega
  have hcardD : D.card = K * (K - 1) := by
    let Diag : Finset (Fin K × Fin K) := Finset.univ.filter (fun p ↦ p.1 = p.2)
    have hcompl : Dᶜ = Diag := by ext p; simp [D, Diag]
    have hdiag_eq : Diag = Finset.univ.image (fun e : Fin K ↦ (e, e)) :=
      Finset.ext fun ⟨a, b⟩ ↦ by
        simp only [Diag, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Prod.mk.injEq]
        exact ⟨fun h ↦ ⟨a, rfl, h⟩, fun ⟨_, ha, hb⟩ ↦ ha.symm.trans hb⟩
    have hdiag_card : Diag.card = K := by
      rw [hdiag_eq, Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h),
        Finset.card_univ, Fintype.card_fin]
    have htot : D.card + Dᶜ.card = K * K := by
      rw [Finset.card_add_card_compl, Fintype.card_prod, Fintype.card_fin]
    rw [hcompl, hdiag_card] at htot
    rcases K with _ | m
    · omega
    · simp only [Nat.add_sub_cancel] at *
      calc D.card = (m + 1) * (m + 1) - (m + 1) := by omega
        _ = (m + 1) * m := by rw [Nat.mul_succ, Nat.add_sub_cancel]
  have hsplit : ∑ p ∈ D, twoBondVal N p.1 p.2 =
      (∑ p ∈ A, twoBondVal N p.1 p.2) + ∑ p ∈ D \ A, twoBondVal N p.1 p.2 := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
  have hsumA : ∑ p ∈ A, twoBondVal N p.1 p.2 =
      2 * ((K - 1 : ℕ) : ℝ) * profileIterA (N - 1) 1 3 ![1, 2, 1] := by
    have hA_val : ∀ p ∈ A, twoBondVal N p.1 p.2 = profileIterA (N - 1) 1 3 ![1, 2, 1] := by
      intro p hp
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hp
      rcases hp with ⟨_, h1⟩ | ⟨_, h2⟩
      · exact twoBondVal_adj_lt N h1
      · rw [twoBondVal, twoBondHalfExp_symm, ← twoBondVal]; exact twoBondVal_adj_lt N h2
    rw [Finset.sum_congr rfl hA_val, Finset.sum_const, hcardA, nsmul_eq_mul]
    push_cast; ring
  have hsumNA : ∑ p ∈ D \ A, twoBondVal N p.1 p.2 =
      (((K - 2) * (K - 1) : ℕ) : ℝ) * profileIterA (N - 1) 1 4 ![1, 1, 1, 1] := by
    have hNA_val : ∀ p ∈ D \ A, twoBondVal N p.1 p.2 =
        profileIterA (N - 1) 1 4 ![1, 1, 1, 1] := by
      intro p hp
      rw [Finset.mem_sdiff, Finset.mem_filter] at hp
      have hnotA := hp.2; rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hnotA
      push Not at hnotA
      exact twoBondVal_nonadj N hp.1.2 (hnotA.1 (Finset.mem_univ p))
        (hnotA.2 (Finset.mem_univ p))
    have hcardDA : (D \ A).card = D.card - A.card := by
      have hu : A.card + (D \ A).card = D.card := by
        rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset hsub]
      omega
    rw [Finset.sum_congr rfl hNA_val, Finset.sum_const, hcardDA, hcardD, hcardA,
      ← Nat.sub_mul, nsmul_eq_mul]
  change (∑ p ∈ D, twoBondVal N p.1 p.2) = _
  rw [hsplit, hsumA, hsumNA, show K - 1 = N - 3 by omega, show K - 2 = N - 4 by omega]

private lemma falling_cast_from_three (N : ℕ) (hN : 3 ≤ N) :
    ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 ∧
    ((N - 3 : ℕ) : ℝ) = (N : ℝ) - 3 ∧
    ((N - 2 : ℕ) : ℝ) * ((N - 1 - 2 : ℕ) : ℝ) = ((N : ℝ) - 3) * ((N : ℝ) - 2) ∧
    ((N - 3 : ℕ) : ℝ) * ((N - 1 - 3 : ℕ) : ℝ) = ((N : ℝ) - 4) * ((N : ℝ) - 3) ∧
    (((N - 4) * (N - 3) : ℕ) : ℝ) = ((N : ℝ) - 4) * ((N : ℝ) - 3) ∧
    (((N - 4) * (N - 3) : ℕ) : ℝ) * ((N - 1 - 4 : ℕ) : ℝ) =
      ((N : ℝ) - 5) * ((N : ℝ) - 4) * ((N : ℝ) - 3) := by
  rcases le_or_gt 5 N with h5 | hlt
  · rw [Nat.cast_mul,
      show N - 1 - 2 = N - 3 by omega,
      show N - 1 - 3 = N - 4 by omega,
      show N - 1 - 4 = N - 5 by omega,
      Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_sub hN,
      Nat.cast_sub (by omega : 4 ≤ N), Nat.cast_sub h5]
    exact ⟨by push_cast; ring, by push_cast; ring, by push_cast; ring,
      by push_cast; ring, by push_cast; ring, by push_cast; ring⟩
  · interval_cases N <;> norm_num

/-- Exact closed-form evaluation of `Â B̂^4 Z[J]|_{J=0}` for `N ≥ 3`. -/
theorem opA_opB_four_generatingFunctional_zero (N : ℕ) (hN : 3 ≤ N) {ω ħ ε lam : ℝ}
    (hħ : 0 < ħ) (hε : 0 < ε) (hlam : 0 < lam) :
    (opA N ω ε) ((opB N)^[4] (generatingFunctional N (lam * ε / ħ))) 0 =
      16 * (2 + ω ^ 2 * ε ^ 2) *
        (generatingFunctional N (lam * ε / ħ) 0 / (lam * ε / ħ) ^ (5 / 2 : ℝ)) *
        (3 * ((N : ℝ) - 5) * ((N : ℝ) - 4) * ((N : ℝ) - 3) *
            Real.Gamma (3 / 4) ^ 5 / (1024 * Real.Gamma (5 / 4) ^ 5) +
          9 * ((N : ℝ) - 4) * ((N : ℝ) - 3) *
            Real.Gamma (3 / 4) ^ 3 / (128 * Real.Gamma (5 / 4) ^ 3) +
          3 * ((N : ℝ) - 3) *
            Real.Gamma (7 / 4) * Real.Gamma (3 / 4) ^ 2 / (32 * Real.Gamma (5 / 4) ^ 3) +
          3 * ((N : ℝ) - 3) *
            Real.Gamma (3 / 4) / (16 * Real.Gamma (5 / 4)) +
          ((N : ℝ) - 3) * ((N : ℝ) - 2) *
            Real.Gamma (3 / 4) / (64 * Real.Gamma (5 / 4)) +
          ((N : ℝ) - 2) *
            Real.Gamma (7 / 4) / (8 * Real.Gamma (5 / 4))) := by
  classical
  have hα : 0 < lam * ε / ħ := by positivity
  have hbase := opA_iter_opB_iter_eq_bondTuple_sum N hα 1 4 (ω := ω) (ε := ε)
  simp only [Function.iterate_one, pow_one] at hbase
  rw [hbase, tuple_sum_opA_opB_eq_sum_even_bonds N 1 4]
  have hg_split : ∀ g : Fin 4 → Fin (N - 2),
      (if ∀ k : Fin (N - 1), Even (bondTupleExp N 0 4 default g k) then
        iterMomentSum 1 (fun k ↦ bondTupleExp N 0 4 default g k / 2) else 0) =
      (if g 0 = g 1 ∧ g 0 = g 2 ∧ g 0 = g 3 then twoBondVal N (g 0) (g 0) else 0) +
      (if g 0 = g 1 ∧ g 2 = g 3 ∧ g 0 ≠ g 2 then twoBondVal N (g 0) (g 2) else 0) +
      (if g 0 = g 2 ∧ g 1 = g 3 ∧ g 0 ≠ g 1 then twoBondVal N (g 0) (g 1) else 0) +
      (if g 0 = g 3 ∧ g 1 = g 2 ∧ g 0 ≠ g 1 then twoBondVal N (g 0) (g 1) else 0) := fun g ↦ by
    have hev_iff := (even_bondTupleExp_iff_even_bondMult N 4 g).trans (even_bondMult_fin4_iff g)
    by_cases h0 : g 0 = g 1 ∧ g 0 = g 2 ∧ g 0 = g 3
    · have h1 : ¬(g 0 = g 1 ∧ g 2 = g 3 ∧ g 0 ≠ g 2) := fun h ↦ h.2.2 h0.2.1
      have h2 : ¬(g 0 = g 2 ∧ g 1 = g 3 ∧ g 0 ≠ g 1) := fun h ↦ h.2.2 h0.1
      have h3 : ¬(g 0 = g 3 ∧ g 1 = g 2 ∧ g 0 ≠ g 1) := fun h ↦ h.2.2 h0.1
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (hev_iff.mpr (Or.inl h0)) h,
        ite_eq_left_iff.mpr fun h ↦ absurd h0 h,
        ite_eq_right_iff.mpr fun h ↦ absurd h h1,
        ite_eq_right_iff.mpr fun h ↦ absurd h h2,
        ite_eq_right_iff.mpr fun h ↦ absurd h h3,
        bondTupleExp_fin4_pair_div_two N g (g 0) (g 0)
          (Or.inl ⟨rfl, h0.1.symm, h0.2.1.symm, h0.2.2.symm⟩),
        twoBondVal, add_zero, add_zero, add_zero]
    · by_cases h1 : g 0 = g 1 ∧ g 2 = g 3 ∧ g 0 ≠ g 2
      · have h2 : ¬(g 0 = g 2 ∧ g 1 = g 3 ∧ g 0 ≠ g 1) := fun h ↦ h.2.2 h1.1
        have h3 : ¬(g 0 = g 3 ∧ g 1 = g 2 ∧ g 0 ≠ g 1) := fun h ↦ h.2.2 h1.1
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (hev_iff.mpr (Or.inr (Or.inl h1))) h,
          ite_eq_right_iff.mpr fun h ↦ absurd h h0,
          ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
          ite_eq_right_iff.mpr fun h ↦ absurd h h2,
          ite_eq_right_iff.mpr fun h ↦ absurd h h3,
          bondTupleExp_fin4_pair_div_two N g (g 0) (g 2)
            (Or.inl ⟨rfl, h1.1.symm, rfl, h1.2.1.symm⟩),
          twoBondVal, zero_add, add_zero, add_zero]
      · by_cases h2 : g 0 = g 2 ∧ g 1 = g 3 ∧ g 0 ≠ g 1
        · have h3 : ¬(g 0 = g 3 ∧ g 1 = g 2 ∧ g 0 ≠ g 1) := fun h ↦
            h2.2.2 (h2.1.trans h.2.1.symm)
          rw [ite_eq_left_iff.mpr fun h ↦ absurd (hev_iff.mpr (Or.inr (Or.inr (Or.inl h2)))) h,
            ite_eq_right_iff.mpr fun h ↦ absurd h h0,
            ite_eq_right_iff.mpr fun h ↦ absurd h h1,
            ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
            ite_eq_right_iff.mpr fun h ↦ absurd h h3,
            bondTupleExp_fin4_pair_div_two N g (g 0) (g 1)
              (Or.inr (Or.inl ⟨rfl, h2.1.symm, rfl, h2.2.1.symm⟩)),
            twoBondVal, zero_add, zero_add, add_zero]
        · by_cases h3 : g 0 = g 3 ∧ g 1 = g 2 ∧ g 0 ≠ g 1
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hev_iff.mpr (Or.inr (Or.inr (Or.inr h3)))) h,
              ite_eq_right_iff.mpr fun h ↦ absurd h h0,
              ite_eq_right_iff.mpr fun h ↦ absurd h h1,
              ite_eq_right_iff.mpr fun h ↦ absurd h h2,
              ite_eq_left_iff.mpr fun h ↦ absurd h3 h,
              bondTupleExp_fin4_pair_div_two N g (g 0) (g 1)
                (Or.inr (Or.inr ⟨rfl, h3.1.symm, rfl, h3.2.1.symm⟩)),
              twoBondVal, zero_add, zero_add, zero_add]
          · have hnot : ¬ ∀ k : Fin (N - 1), Even (bondTupleExp N 0 4 default g k) :=
              fun hall ↦ by
              rcases hev_iff.mp hall with c0 | c1 | c2 | c3
              · exact h0 c0
              · exact h1 c1
              · exact h2 c2
              · exact h3 c3
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
              ite_eq_right_iff.mpr fun h ↦ absurd h h0,
              ite_eq_right_iff.mpr fun h ↦ absurd h h1,
              ite_eq_right_iff.mpr fun h ↦ absurd h h2,
              ite_eq_right_iff.mpr fun h ↦ absurd h h3,
              add_zero, add_zero, add_zero]
  simp_rw [hg_split, Finset.sum_add_distrib]
  let D : Finset (Fin (N - 2) × Fin (N - 2)) := Finset.univ.filter (fun p ↦ p.1 ≠ p.2)
  have hs0 : (∑ g : Fin 4 → Fin (N - 2),
      if g 0 = g 1 ∧ g 0 = g 2 ∧ g 0 = g 3 then twoBondVal N (g 0) (g 0) else 0) =
      ((N - 2 : ℕ) : ℝ) * profileIterA (N - 1) 1 2 ![2, 2] := by
    rw [← Finset.sum_filter]
    have hbij : (∑ g ∈ Finset.univ.filter
        (fun g : Fin 4 → Fin (N - 2) ↦ g 0 = g 1 ∧ g 0 = g 2 ∧ g 0 = g 3),
        twoBondVal N (g 0) (g 0)) = ∑ e : Fin (N - 2), twoBondVal N e e := by
      refine (Finset.sum_bij (fun (e : Fin (N - 2)) _ ↦ ![e, e, e, e]) (fun _ _ ↦ by simp)
        (fun _ _ _ _ h ↦ by simpa using congrFun h 0) (fun g hg ↦ ?_) (fun _ _ ↦ rfl)).symm
      rw [Finset.mem_filter] at hg
      refine ⟨g 0, Finset.mem_univ _, ?_⟩
      funext s; fin_cases s <;> [rfl; exact hg.2.1; exact hg.2.2.1; exact hg.2.2.2]
    rw [hbij]
    simp_rw [twoBondVal_diag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hs1 : (∑ g : Fin 4 → Fin (N - 2),
      if g 0 = g 1 ∧ g 2 = g 3 ∧ g 0 ≠ g 2 then twoBondVal N (g 0) (g 2) else 0) =
      ∑ p ∈ D, twoBondVal N p.1 p.2 := by
    rw [← Finset.sum_filter]
    refine (Finset.sum_bij (fun p _ ↦ ![p.1, p.1, p.2, p.2])
      (fun p hp ↦ by rw [Finset.mem_filter] at hp ⊢; exact ⟨Finset.mem_univ _, rfl, rfl, hp.2⟩)
      (fun _ _ _ _ h ↦ Prod.ext (by simpa using congrFun h 0) (by simpa using congrFun h 2))
      (fun g hg ↦ ?_) (fun _ _ ↦ rfl)).symm
    rw [Finset.mem_filter] at hg
    refine ⟨(g 0, g 2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg.2.2.2⟩, ?_⟩
    funext s; fin_cases s <;> [rfl; exact hg.2.1; rfl; exact hg.2.2.1]
  have hs2 : (∑ g : Fin 4 → Fin (N - 2),
      if g 0 = g 2 ∧ g 1 = g 3 ∧ g 0 ≠ g 1 then twoBondVal N (g 0) (g 1) else 0) =
      ∑ p ∈ D, twoBondVal N p.1 p.2 := by
    rw [← Finset.sum_filter]
    refine (Finset.sum_bij (fun p _ ↦ ![p.1, p.2, p.1, p.2])
      (fun p hp ↦ by rw [Finset.mem_filter] at hp ⊢; exact ⟨Finset.mem_univ _, rfl, rfl, hp.2⟩)
      (fun _ _ _ _ h ↦ Prod.ext (by simpa using congrFun h 0) (by simpa using congrFun h 1))
      (fun g hg ↦ ?_) (fun _ _ ↦ rfl)).symm
    rw [Finset.mem_filter] at hg
    refine ⟨(g 0, g 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg.2.2.2⟩, ?_⟩
    funext s; fin_cases s <;> [rfl; rfl; exact hg.2.1; exact hg.2.2.1]
  have hs3 : (∑ g : Fin 4 → Fin (N - 2),
      if g 0 = g 3 ∧ g 1 = g 2 ∧ g 0 ≠ g 1 then twoBondVal N (g 0) (g 1) else 0) =
      ∑ p ∈ D, twoBondVal N p.1 p.2 := by
    rw [← Finset.sum_filter]
    refine (Finset.sum_bij (fun p _ ↦ ![p.1, p.2, p.2, p.1])
      (fun p hp ↦ by rw [Finset.mem_filter] at hp ⊢; exact ⟨Finset.mem_univ _, rfl, rfl, hp.2⟩)
      (fun _ _ _ _ h ↦ Prod.ext (by simpa using congrFun h 0) (by simpa using congrFun h 1))
      (fun g hg ↦ ?_) (fun _ _ ↦ rfl)).symm
    rw [Finset.mem_filter] at hg
    refine ⟨(g 0, g 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg.2.2.2⟩, ?_⟩
    funext s; fin_cases s <;> [rfl; rfl; exact hg.2.2.1; exact hg.2.1]
  rw [hs0, hs1, hs2, hs3, sum_offdiag_twoBondVal N hN]
  simp only [profileIterA_step_2, profileIterA_step_3, profileIterA_step_4,
    profileIterA_zero_2, profileIterA_zero_3, profileIterA_zero_4, profileIterA_zero_5,
    Nat.reduceAdd, rpow_neg_five_halves_div hħ hε hlam,
    quarticMomentRatio_one, quarticMomentRatio_two, quarticMomentRatio_three]
  rcases falling_cast_from_three N hN with ⟨hc2, hc3, hc32, hc43, hc43', hc543⟩
  set r1 : ℝ := Real.Gamma (3 / 4) / (4 * Real.Gamma (5 / 4))
  set r3 : ℝ := Real.Gamma (7 / 4) / (4 * Real.Gamma (5 / 4))
  have hexpand :
      ((N - 2 : ℕ) : ℝ) * (r3 * (1 / 4) + (1 / 4) * r3 +
          ((N - 1 - 2 : ℕ) : ℝ) * ((1 / 4) * (1 / 4) * r1)) +
        (2 * ((N - 3 : ℕ) : ℝ) *
            ((1 / 4) * (1 / 4) * r1 + r1 * r3 * r1 + r1 * (1 / 4) * (1 / 4) +
              ((N - 1 - 3 : ℕ) : ℝ) * (r1 * (1 / 4) * r1 * r1)) +
          (((N - 4) * (N - 3) : ℕ) : ℝ) *
            ((1 / 4) * r1 * r1 * r1 + r1 * (1 / 4) * r1 * r1 +
              r1 * r1 * (1 / 4) * r1 + r1 * r1 * r1 * (1 / 4) +
              ((N - 1 - 4 : ℕ) : ℝ) * (r1 * r1 * r1 * r1 * r1))) +
        (2 * ((N - 3 : ℕ) : ℝ) *
            ((1 / 4) * (1 / 4) * r1 + r1 * r3 * r1 + r1 * (1 / 4) * (1 / 4) +
              ((N - 1 - 3 : ℕ) : ℝ) * (r1 * (1 / 4) * r1 * r1)) +
          (((N - 4) * (N - 3) : ℕ) : ℝ) *
            ((1 / 4) * r1 * r1 * r1 + r1 * (1 / 4) * r1 * r1 +
              r1 * r1 * (1 / 4) * r1 + r1 * r1 * r1 * (1 / 4) +
              ((N - 1 - 4 : ℕ) : ℝ) * (r1 * r1 * r1 * r1 * r1))) +
        (2 * ((N - 3 : ℕ) : ℝ) *
            ((1 / 4) * (1 / 4) * r1 + r1 * r3 * r1 + r1 * (1 / 4) * (1 / 4) +
              ((N - 1 - 3 : ℕ) : ℝ) * (r1 * (1 / 4) * r1 * r1)) +
          (((N - 4) * (N - 3) : ℕ) : ℝ) *
            ((1 / 4) * r1 * r1 * r1 + r1 * (1 / 4) * r1 * r1 +
              r1 * r1 * (1 / 4) * r1 + r1 * r1 * r1 * (1 / 4) +
              ((N - 1 - 4 : ℕ) : ℝ) * (r1 * r1 * r1 * r1 * r1))) =
      3 * ((((N - 4) * (N - 3) : ℕ) : ℝ) * ((N - 1 - 4 : ℕ) : ℝ)) * r1 ^ 5 +
        (6 * (((N - 3 : ℕ) : ℝ) * ((N - 1 - 3 : ℕ) : ℝ)) * (1 / 4) +
          3 * (((N - 4) * (N - 3) : ℕ) : ℝ)) * r1 ^ 3 +
        6 * ((N - 3 : ℕ) : ℝ) * r3 * r1 ^ 2 + (3 / 4) * ((N - 3 : ℕ) : ℝ) * r1 +
        (1 / 16) * (((N - 2 : ℕ) : ℝ) * ((N - 1 - 2 : ℕ) : ℝ)) * r1 +
        (1 / 2) * ((N - 2 : ℕ) : ℝ) * r3 := by ring
  rw [hexpand, hc543, hc43, hc43', hc32, hc3, hc2]
  dsimp only [r1, r3]
  have hg54 : Real.Gamma (5 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  field_simp; ring

/-- Concrete counterexample at `N = 2` (with `ω = 1`, `ε = 1`, `ħ = 1`, `lam = 1`) showing that
`(opA 2 1 1) ((opB 2)^[4] (generatingFunctional 2 1)) 0 = 0`, whereas the printed Appendix A
formula for `Â B̂^4` evaluated at `N = 2` is strictly negative (hence nonzero) because its
`(N - 3)` factors do not vanish at `N = 2`. -/
theorem a1b4_N2_counterexample :
    (opA 2 1 1) ((opB 2)^[4] (generatingFunctional 2 1)) 0 = 0 ∧
    16 * (2 + (1 : ℝ) ^ 2 * 1 ^ 2) *
        (generatingFunctional 2 (1 * 1 / 1) 0 / (1 * 1 / (1 : ℝ)) ^ (5 / 2 : ℝ)) *
        (3 * ((2 : ℝ) - 5) * ((2 : ℝ) - 4) * ((2 : ℝ) - 3) *
            Real.Gamma (3 / 4) ^ 5 / (1024 * Real.Gamma (5 / 4) ^ 5) +
          9 * ((2 : ℝ) - 4) * ((2 : ℝ) - 3) *
            Real.Gamma (3 / 4) ^ 3 / (128 * Real.Gamma (5 / 4) ^ 3) +
          3 * ((2 : ℝ) - 3) *
            Real.Gamma (7 / 4) * Real.Gamma (3 / 4) ^ 2 / (32 * Real.Gamma (5 / 4) ^ 3) +
          3 * ((2 : ℝ) - 3) * Real.Gamma (3 / 4) / (16 * Real.Gamma (5 / 4)) +
          ((2 : ℝ) - 3) * ((2 : ℝ) - 2) * Real.Gamma (3 / 4) / (64 * Real.Gamma (5 / 4)) +
          ((2 : ℝ) - 2) * Real.Gamma (7 / 4) / (8 * Real.Gamma (5 / 4))) < 0 ∧
    (opA 2 1 1) ((opB 2)^[4] (generatingFunctional 2 1)) 0 ≠
      16 * (2 + (1 : ℝ) ^ 2 * 1 ^ 2) *
        (generatingFunctional 2 (1 * 1 / 1) 0 / (1 * 1 / (1 : ℝ)) ^ (5 / 2 : ℝ)) *
        (3 * ((2 : ℝ) - 5) * ((2 : ℝ) - 4) * ((2 : ℝ) - 3) *
            Real.Gamma (3 / 4) ^ 5 / (1024 * Real.Gamma (5 / 4) ^ 5) +
          9 * ((2 : ℝ) - 4) * ((2 : ℝ) - 3) *
            Real.Gamma (3 / 4) ^ 3 / (128 * Real.Gamma (5 / 4) ^ 3) +
          3 * ((2 : ℝ) - 3) *
            Real.Gamma (7 / 4) * Real.Gamma (3 / 4) ^ 2 / (32 * Real.Gamma (5 / 4) ^ 3) +
          3 * ((2 : ℝ) - 3) * Real.Gamma (3 / 4) / (16 * Real.Gamma (5 / 4)) +
          ((2 : ℝ) - 3) * ((2 : ℝ) - 2) * Real.Gamma (3 / 4) / (64 * Real.Gamma (5 / 4)) +
          ((2 : ℝ) - 2) * Real.Gamma (7 / 4) / (8 * Real.Gamma (5 / 4))) := by
  have h0 : (opA 2 1 1) ((opB 2)^[4] (generatingFunctional 2 1)) 0 = 0 := by
    have hstep := opA_iter_opB_iter_generatingFunctional_zero_eq_tuple_sum 2
      (by norm_num : (0 : ℝ) < 1) 1 4 (ω := 1) (ε := 1)
    simp only [Function.iterate_one] at hstep; rw [hstep]
    have huniv : (Finset.univ : Finset (Fin 4 → Fin (2 - 2))) = ∅ :=
      Finset.univ_eq_empty_iff.mpr ⟨fun g ↦ Fin.elim0 (g 0)⟩
    simp only [huniv, Finset.sum_empty, Finset.sum_const_zero, mul_zero]
  set rhs : ℝ := 16 * (2 + (1 : ℝ) ^ 2 * 1 ^ 2) *
    (generatingFunctional 2 (1 * 1 / 1) 0 / (1 * 1 / (1 : ℝ)) ^ (5 / 2 : ℝ)) *
    (3 * ((2 : ℝ) - 5) * ((2 : ℝ) - 4) * ((2 : ℝ) - 3) *
        Real.Gamma (3 / 4) ^ 5 / (1024 * Real.Gamma (5 / 4) ^ 5) +
      9 * ((2 : ℝ) - 4) * ((2 : ℝ) - 3) *
        Real.Gamma (3 / 4) ^ 3 / (128 * Real.Gamma (5 / 4) ^ 3) +
      3 * ((2 : ℝ) - 3) *
        Real.Gamma (7 / 4) * Real.Gamma (3 / 4) ^ 2 / (32 * Real.Gamma (5 / 4) ^ 3) +
      3 * ((2 : ℝ) - 3) * Real.Gamma (3 / 4) / (16 * Real.Gamma (5 / 4)) +
      ((2 : ℝ) - 3) * ((2 : ℝ) - 2) * Real.Gamma (3 / 4) / (64 * Real.Gamma (5 / 4)) +
      ((2 : ℝ) - 2) * Real.Gamma (7 / 4) / (8 * Real.Gamma (5 / 4)))
  have hneg : rhs < 0 := by
    dsimp only [rhs]
    have hg74 : Real.Gamma (7 / 4) = (3 / 4 : ℝ) * Real.Gamma (3 / 4) := by
      have h := Real.Gamma_add_one (s := (3 / 4 : ℝ)) (by norm_num)
      rw [show (3 / 4 : ℝ) + 1 = 7 / 4 by norm_num] at h; exact h
    have hg34_pos : 0 < Real.Gamma (3 / 4) := Real.Gamma_pos_of_pos (by norm_num)
    have hg54_pos : 0 < Real.Gamma (5 / 4) := Real.Gamma_pos_of_pos (by norm_num)
    have hZ_pos : 0 < generatingFunctional 2 (1 * 1 / 1) 0 :=
      generatingFunctional_zero_pos 2 (by norm_num)
    set x : ℝ := Real.Gamma (3 / 4) / Real.Gamma (5 / 4)
    have hx_pos : 0 < x := div_pos hg34_pos hg54_pos
    have hg54_ne : Real.Gamma (5 / 4) ≠ 0 := hg54_pos.ne'
    have hbr : 3 * ((2 : ℝ) - 5) * ((2 : ℝ) - 4) * ((2 : ℝ) - 3) *
          Real.Gamma (3 / 4) ^ 5 / (1024 * Real.Gamma (5 / 4) ^ 5) +
        9 * ((2 : ℝ) - 4) * ((2 : ℝ) - 3) *
          Real.Gamma (3 / 4) ^ 3 / (128 * Real.Gamma (5 / 4) ^ 3) +
        3 * ((2 : ℝ) - 3) *
          Real.Gamma (7 / 4) * Real.Gamma (3 / 4) ^ 2 / (32 * Real.Gamma (5 / 4) ^ 3) +
        3 * ((2 : ℝ) - 3) * Real.Gamma (3 / 4) / (16 * Real.Gamma (5 / 4)) +
        ((2 : ℝ) - 3) * ((2 : ℝ) - 2) * Real.Gamma (3 / 4) / (64 * Real.Gamma (5 / 4)) +
        ((2 : ℝ) - 2) * Real.Gamma (7 / 4) / (8 * Real.Gamma (5 / 4)) =
        -(3 / 512 : ℝ) * x * (3 * (x ^ 2 - 2) ^ 2 + 20) := by
      dsimp only [x]; rw [hg74]; field_simp; ring
    rw [show (1 * 1 / (1 : ℝ)) ^ (5 / 2 : ℝ) = 1 by norm_num, div_one, hbr]
    have hpos_quad : 0 < 3 * (x ^ 2 - 2) ^ 2 + 20 := by positivity
    have hpref_pos : 0 < 16 * (2 + (1 : ℝ) ^ 2 * 1 ^ 2) *
        generatingFunctional 2 (1 * 1 / 1) 0 := by positivity
    nlinarith [mul_pos hpref_pos (mul_pos hx_pos hpos_quad)]
  exact ⟨h0, hneg, by linarith⟩

/-! ### 6. Exact Fifth-Order Series Term and Missing `1 / 5!` Counterexample -/

/-- Exact closed-form evaluation of the fifth-order strong-coupling series term
`secondSeriesTerm N m ω ħ ε lam 5` for `N ≥ 3`, including the `1 / 5! = 1 / 120` factor from
`C (Q̂^5 / 5!) Z[J]|_{J=0}`. -/
theorem secondSeriesTerm_five (N : ℕ) (hN : 3 ≤ N) {m ω ħ ε lam : ℝ}
    (hħ : 0 < ħ) (hε : 0 < ε) (hlam : 0 < lam) :
    secondSeriesTerm N m ω ħ ε lam 5 =
      -(1 / 120 : ℝ) * pathPrefactor N m ħ ε * (m ^ 5 / (2 ^ 5 * ε ^ 5 * ħ ^ 5)) *
        (generatingFunctional N (lam * ε / ħ) 0 / (lam * ε / ħ) ^ (5 / 2 : ℝ)) *
        ((2 + ω ^ 2 * ε ^ 2) ^ 5 *
            (((N : ℝ) - 5) * ((N : ℝ) - 4) * ((N : ℝ) - 3) * ((N : ℝ) - 2) * ((N : ℝ) - 1) *
                Real.Gamma (3 / 4) ^ 5 / (1024 * Real.Gamma (5 / 4) ^ 5) +
              5 * ((N : ℝ) - 4) * ((N : ℝ) - 3) * ((N : ℝ) - 2) * ((N : ℝ) - 1) *
                Real.Gamma (3 / 4) ^ 3 / (128 * Real.Gamma (5 / 4) ^ 3) +
              5 * ((N : ℝ) - 3) * ((N : ℝ) - 2) * ((N : ℝ) - 1) *
                Real.Gamma (7 / 4) * Real.Gamma (3 / 4) ^ 2 / (32 * Real.Gamma (5 / 4) ^ 3) +
              5 * ((N : ℝ) - 2) * ((N : ℝ) - 1) *
                Real.Gamma (9 / 4) * Real.Gamma (3 / 4) / (16 * Real.Gamma (5 / 4) ^ 2) +
              15 * ((N : ℝ) - 3) * ((N : ℝ) - 2) * ((N : ℝ) - 1) *
                Real.Gamma (3 / 4) / (64 * Real.Gamma (5 / 4)) +
              5 * ((N : ℝ) - 2) * ((N : ℝ) - 1) *
                Real.Gamma (7 / 4) / (8 * Real.Gamma (5 / 4)) +
              ((N : ℝ) - 1) * Real.Gamma (11 / 4) / (4 * Real.Gamma (5 / 4))) +
          40 * (2 + ω ^ 2 * ε ^ 2) ^ 3 *
            (((N : ℝ) - 5) * ((N : ℝ) - 4) * ((N : ℝ) - 3) * ((N : ℝ) - 2) *
                Real.Gamma (3 / 4) ^ 5 / (1024 * Real.Gamma (5 / 4) ^ 5) +
              9 * ((N : ℝ) - 4) * ((N : ℝ) - 3) * ((N : ℝ) - 2) *
                Real.Gamma (3 / 4) ^ 3 / (256 * Real.Gamma (5 / 4) ^ 3) +
              7 * ((N : ℝ) - 3) * ((N : ℝ) - 2) *
                Real.Gamma (7 / 4) * Real.Gamma (3 / 4) ^ 2 / (64 * Real.Gamma (5 / 4) ^ 3) +
              ((N : ℝ) - 2) *
                Real.Gamma (9 / 4) * Real.Gamma (3 / 4) / (8 * Real.Gamma (5 / 4) ^ 2) +
              3 * ((N : ℝ) - 3) * ((N : ℝ) - 2) *
                Real.Gamma (3 / 4) / (16 * Real.Gamma (5 / 4)) +
              3 * ((N : ℝ) - 2) * Real.Gamma (7 / 4) / (8 * Real.Gamma (5 / 4))) +
          80 * (2 + ω ^ 2 * ε ^ 2) *
            (3 * ((N : ℝ) - 5) * ((N : ℝ) - 4) * ((N : ℝ) - 3) *
                Real.Gamma (3 / 4) ^ 5 / (1024 * Real.Gamma (5 / 4) ^ 5) +
              9 * ((N : ℝ) - 4) * ((N : ℝ) - 3) *
                Real.Gamma (3 / 4) ^ 3 / (128 * Real.Gamma (5 / 4) ^ 3) +
              3 * ((N : ℝ) - 3) *
                Real.Gamma (7 / 4) * Real.Gamma (3 / 4) ^ 2 / (32 * Real.Gamma (5 / 4) ^ 3) +
              3 * ((N : ℝ) - 3) * Real.Gamma (3 / 4) / (16 * Real.Gamma (5 / 4)) +
              ((N : ℝ) - 3) * ((N : ℝ) - 2) * Real.Gamma (3 / 4) / (64 * Real.Gamma (5 / 4)) +
              ((N : ℝ) - 2) * Real.Gamma (7 / 4) / (8 * Real.Gamma (5 / 4)))) := by
  have hα : 0 < lam * ε / ħ := by positivity
  rw [secondSeriesTerm_def, show ((5 : ℕ).factorial : ℝ)⁻¹ = (1 / 120 : ℝ) by norm_num,
    opQ_five_generatingFunctional_zero_decomp N hα,
    opA_five_generatingFunctional_zero N (by omega) hħ hε hlam,
    opA_cube_opB_sq_generatingFunctional_zero N (by omega) hħ hε hlam,
    opA_opB_four_generatingFunctional_zero N hN hħ hε hlam]
  ring

/-- Strict negativity of `secondSeriesTerm N m ω ħ ε lam 5` for `N ≥ 2` and positive physical
parameters `m, ħ, ε, lam > 0`. -/
theorem secondSeriesTerm_five_neg (N : ℕ) (hN : 2 ≤ N) {m ω ħ ε lam : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hε : 0 < ε) (hlam : 0 < lam) :
    secondSeriesTerm N m ω ħ ε lam 5 < 0 := by
  rcases secondSeriesTerm_eq_alternating_inv_sqrt_pow N hN hm hħ hε hlam 5 with ⟨hb_pos, halt⟩
  have hC_pos : 0 < pathPrefactor N m ħ ε := by
    rw [pathPrefactor_def]; exact Real.rpow_pos_of_pos (by positivity) _
  have hZ_pos : 0 < generatingFunctional N (lam * ε / ħ) 0 :=
    generatingFunctional_zero_pos N (by positivity)
  have hlam_pos : 0 < lam ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos hlam _
  rw [halt, show ((5 : ℕ) : ℝ) / 2 = (5 : ℝ) / 2 by norm_num, show (-1 : ℝ) ^ 5 = -1 by norm_num]
  have hquot : 0 < secondSeriesCoeff N m ω ħ ε 5 / lam ^ ((5 : ℝ) / 2) := div_pos hb_pos hlam_pos
  have hprod : 0 < pathPrefactor N m ħ ε * generatingFunctional N (lam * ε / ħ) 0 *
      (secondSeriesCoeff N m ω ħ ε 5 / lam ^ ((5 : ℝ) / 2)) :=
    mul_pos (mul_pos hC_pos hZ_pos) hquot
  linarith [show pathPrefactor N m ħ ε * generatingFunctional N (lam * ε / ħ) 0 *
        (-1 * secondSeriesCoeff N m ω ħ ε 5 / lam ^ ((5 : ℝ) / 2)) =
      -(pathPrefactor N m ħ ε * generatingFunctional N (lam * ε / ħ) 0 *
        (secondSeriesCoeff N m ω ħ ε 5 / lam ^ ((5 : ℝ) / 2))) by ring]

/-- Concrete counterexample at `N = 3`, `m = 1`, `ω = 1`, `ħ = 1`, `ε = 1`, `lam = 1` proving that
`secondSeriesTerm 3 1 1 1 1 1 5` is strictly negative and differs from the final display of
Appendix A by a factor of `120 = 5!`, because that display omits the `1 / 5!` factor from
`C (Q̂^5 / 5!) Z[J]|_{J=0}`. -/
theorem kl_missing_factorial_counterexample :
    secondSeriesTerm 3 1 1 1 1 1 5 < 0 ∧
    -((1 : ℝ) / (2 * Real.pi * 1 * 1)) ^ ((3 : ℝ) / 2) *
        ((1 : ℝ) ^ 5 / (2 ^ 5 * 1 ^ 5 * 1 ^ 5)) *
        (generatingFunctional 3 (1 * 1 / 1) 0 / (1 * 1 / (1 : ℝ)) ^ (5 / 2 : ℝ)) *
        ((2 + (1 : ℝ) ^ 2 * 1 ^ 2) ^ 5 *
            (((3 : ℝ) - 5) * ((3 : ℝ) - 4) * ((3 : ℝ) - 3) * ((3 : ℝ) - 2) * ((3 : ℝ) - 1) *
                Real.Gamma (3 / 4) ^ 5 / (1024 * Real.Gamma (5 / 4) ^ 5) +
              5 * ((3 : ℝ) - 4) * ((3 : ℝ) - 3) * ((3 : ℝ) - 2) * ((3 : ℝ) - 1) *
                Real.Gamma (3 / 4) ^ 3 / (128 * Real.Gamma (5 / 4) ^ 3) +
              5 * ((3 : ℝ) - 3) * ((3 : ℝ) - 2) * ((3 : ℝ) - 1) *
                Real.Gamma (7 / 4) * Real.Gamma (3 / 4) ^ 2 / (32 * Real.Gamma (5 / 4) ^ 3) +
              5 * ((3 : ℝ) - 2) * ((3 : ℝ) - 1) *
                Real.Gamma (9 / 4) * Real.Gamma (3 / 4) / (16 * Real.Gamma (5 / 4) ^ 2) +
              15 * ((3 : ℝ) - 3) * ((3 : ℝ) - 2) * ((3 : ℝ) - 1) *
                Real.Gamma (3 / 4) / (64 * Real.Gamma (5 / 4)) +
              5 * ((3 : ℝ) - 2) * ((3 : ℝ) - 1) *
                Real.Gamma (7 / 4) / (8 * Real.Gamma (5 / 4)) +
              ((3 : ℝ) - 1) * Real.Gamma (11 / 4) / (4 * Real.Gamma (5 / 4))) +
          40 * (2 + (1 : ℝ) ^ 2 * 1 ^ 2) ^ 3 *
            (((3 : ℝ) - 5) * ((3 : ℝ) - 4) * ((3 : ℝ) - 3) * ((3 : ℝ) - 2) *
                Real.Gamma (3 / 4) ^ 5 / (1024 * Real.Gamma (5 / 4) ^ 5) +
              9 * ((3 : ℝ) - 4) * ((3 : ℝ) - 3) * ((3 : ℝ) - 2) *
                Real.Gamma (3 / 4) ^ 3 / (256 * Real.Gamma (5 / 4) ^ 3) +
              7 * ((3 : ℝ) - 3) * ((3 : ℝ) - 2) *
                Real.Gamma (7 / 4) * Real.Gamma (3 / 4) ^ 2 / (64 * Real.Gamma (5 / 4) ^ 3) +
              ((3 : ℝ) - 2) *
                Real.Gamma (9 / 4) * Real.Gamma (3 / 4) / (8 * Real.Gamma (5 / 4) ^ 2) +
              3 * ((3 : ℝ) - 3) * ((3 : ℝ) - 2) *
                Real.Gamma (3 / 4) / (16 * Real.Gamma (5 / 4)) +
              3 * ((3 : ℝ) - 2) * Real.Gamma (7 / 4) / (8 * Real.Gamma (5 / 4))) +
          80 * (2 + (1 : ℝ) ^ 2 * 1 ^ 2) *
            (3 * ((3 : ℝ) - 5) * ((3 : ℝ) - 4) * ((3 : ℝ) - 3) *
                Real.Gamma (3 / 4) ^ 5 / (1024 * Real.Gamma (5 / 4) ^ 5) +
              9 * ((3 : ℝ) - 4) * ((3 : ℝ) - 3) *
                Real.Gamma (3 / 4) ^ 3 / (128 * Real.Gamma (5 / 4) ^ 3) +
              3 * ((3 : ℝ) - 3) *
                Real.Gamma (7 / 4) * Real.Gamma (3 / 4) ^ 2 / (32 * Real.Gamma (5 / 4) ^ 3) +
              3 * ((3 : ℝ) - 3) * Real.Gamma (3 / 4) / (16 * Real.Gamma (5 / 4)) +
              ((3 : ℝ) - 3) * ((3 : ℝ) - 2) * Real.Gamma (3 / 4) / (64 * Real.Gamma (5 / 4)) +
              ((3 : ℝ) - 2) * Real.Gamma (7 / 4) / (8 * Real.Gamma (5 / 4)))) =
      120 * secondSeriesTerm 3 1 1 1 1 1 5 ∧
    secondSeriesTerm 3 1 1 1 1 1 5 ≠
      -((1 : ℝ) / (2 * Real.pi * 1 * 1)) ^ ((3 : ℝ) / 2) *
        ((1 : ℝ) ^ 5 / (2 ^ 5 * 1 ^ 5 * 1 ^ 5)) *
        (generatingFunctional 3 (1 * 1 / 1) 0 / (1 * 1 / (1 : ℝ)) ^ (5 / 2 : ℝ)) *
        ((2 + (1 : ℝ) ^ 2 * 1 ^ 2) ^ 5 *
            (((3 : ℝ) - 5) * ((3 : ℝ) - 4) * ((3 : ℝ) - 3) * ((3 : ℝ) - 2) * ((3 : ℝ) - 1) *
                Real.Gamma (3 / 4) ^ 5 / (1024 * Real.Gamma (5 / 4) ^ 5) +
              5 * ((3 : ℝ) - 4) * ((3 : ℝ) - 3) * ((3 : ℝ) - 2) * ((3 : ℝ) - 1) *
                Real.Gamma (3 / 4) ^ 3 / (128 * Real.Gamma (5 / 4) ^ 3) +
              5 * ((3 : ℝ) - 3) * ((3 : ℝ) - 2) * ((3 : ℝ) - 1) *
                Real.Gamma (7 / 4) * Real.Gamma (3 / 4) ^ 2 / (32 * Real.Gamma (5 / 4) ^ 3) +
              5 * ((3 : ℝ) - 2) * ((3 : ℝ) - 1) *
                Real.Gamma (9 / 4) * Real.Gamma (3 / 4) / (16 * Real.Gamma (5 / 4) ^ 2) +
              15 * ((3 : ℝ) - 3) * ((3 : ℝ) - 2) * ((3 : ℝ) - 1) *
                Real.Gamma (3 / 4) / (64 * Real.Gamma (5 / 4)) +
              5 * ((3 : ℝ) - 2) * ((3 : ℝ) - 1) *
                Real.Gamma (7 / 4) / (8 * Real.Gamma (5 / 4)) +
              ((3 : ℝ) - 1) * Real.Gamma (11 / 4) / (4 * Real.Gamma (5 / 4))) +
          40 * (2 + (1 : ℝ) ^ 2 * 1 ^ 2) ^ 3 *
            (((3 : ℝ) - 5) * ((3 : ℝ) - 4) * ((3 : ℝ) - 3) * ((3 : ℝ) - 2) *
                Real.Gamma (3 / 4) ^ 5 / (1024 * Real.Gamma (5 / 4) ^ 5) +
              9 * ((3 : ℝ) - 4) * ((3 : ℝ) - 3) * ((3 : ℝ) - 2) *
                Real.Gamma (3 / 4) ^ 3 / (256 * Real.Gamma (5 / 4) ^ 3) +
              7 * ((3 : ℝ) - 3) * ((3 : ℝ) - 2) *
                Real.Gamma (7 / 4) * Real.Gamma (3 / 4) ^ 2 / (64 * Real.Gamma (5 / 4) ^ 3) +
              ((3 : ℝ) - 2) *
                Real.Gamma (9 / 4) * Real.Gamma (3 / 4) / (8 * Real.Gamma (5 / 4) ^ 2) +
              3 * ((3 : ℝ) - 3) * ((3 : ℝ) - 2) *
                Real.Gamma (3 / 4) / (16 * Real.Gamma (5 / 4)) +
              3 * ((3 : ℝ) - 2) * Real.Gamma (7 / 4) / (8 * Real.Gamma (5 / 4))) +
          80 * (2 + (1 : ℝ) ^ 2 * 1 ^ 2) *
            (3 * ((3 : ℝ) - 5) * ((3 : ℝ) - 4) * ((3 : ℝ) - 3) *
                Real.Gamma (3 / 4) ^ 5 / (1024 * Real.Gamma (5 / 4) ^ 5) +
              9 * ((3 : ℝ) - 4) * ((3 : ℝ) - 3) *
                Real.Gamma (3 / 4) ^ 3 / (128 * Real.Gamma (5 / 4) ^ 3) +
              3 * ((3 : ℝ) - 3) *
                Real.Gamma (7 / 4) * Real.Gamma (3 / 4) ^ 2 / (32 * Real.Gamma (5 / 4) ^ 3) +
              3 * ((3 : ℝ) - 3) * Real.Gamma (3 / 4) / (16 * Real.Gamma (5 / 4)) +
              ((3 : ℝ) - 3) * ((3 : ℝ) - 2) * Real.Gamma (3 / 4) / (64 * Real.Gamma (5 / 4)) +
              ((3 : ℝ) - 2) * Real.Gamma (7 / 4) / (8 * Real.Gamma (5 / 4)))) := by
  have hneg : secondSeriesTerm 3 1 1 1 1 1 5 < 0 :=
    secondSeriesTerm_five_neg 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have h5 := secondSeriesTerm_five 3 (by norm_num) (m := 1) (ω := 1) (ħ := 1) (ε := 1) (lam := 1)
    (by norm_num) (by norm_num) (by norm_num)
  rw [pathPrefactor_def, show ((3 : ℕ) : ℝ) = 3 by norm_num] at h5
  refine ⟨hneg, ?_, ?_⟩
  · linear_combination -120 * h5
  · intro heq
    have h120 : secondSeriesTerm 3 1 1 1 1 1 5 = 120 * secondSeriesTerm 3 1 1 1 1 1 5 := by
      linear_combination heq - 120 * h5
    linarith

end Papers.arxiv_2406_01454
