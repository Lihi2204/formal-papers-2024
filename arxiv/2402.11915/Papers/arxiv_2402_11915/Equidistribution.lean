module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashish Dwivedi, Zeyu Guo, Ben Lee Volk,
   "Optimal Pseudorandom Generators for Low-Degree Polynomials Over Moderately Large Fields",
   arXiv:2402.11915, https://arxiv.org/abs/2402.11915. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Cslib.Probability.StatisticalDistance
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2402_11915.Defs

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2402_11915.BertinianAllChar
import Papers.arxiv_2402_11915.FiberCount
import Papers.arxiv_2402_11915.HSG
import Papers.arxiv_2402_11915.HypothesisH
import Papers.arxiv_2402_11915.Indecomposable
import Papers.arxiv_2402_11915.PlaneCurveBound

/-!
# Equidistribution of Indecomposable Polynomials (`arXiv:2402.11915` §2, `lem:equidistributed`)

This module proves Lemma 2.4 (`lem:equidistributed`, `main.tex:244-246`): for any indecomposable
polynomial $f \in \mathbb{F}_q[x_1, \dots, x_n]$ of total degree $d$ over a finite field
$\mathbb{F}_q$ (in arbitrary characteristic), the output distribution
$f(\mathbf{U}_{\mathbb{F}_q^n})$
is $(C d^2 / \sqrt{q})$-close in statistical distance to $\mathbf{U}_{\mathbb{F}_q}$ for an
absolute constant $C > 0$ (explicitly $C = 100$).

## Main results

* `dist_pmf_le_one`, `dist_map_le`, `dist_prod_map_le`: statistical-distance inequalities for
  finite `PMF`s (also used in `MainTheorems.lean`).
* `schwartz_zippel_fraction`: elementary Schwartz–Zippel vanishing fraction bound over any finite
  field.
* `lem_equidistributed_explicit`, `lem_equidistributed`: Lemma 2.4 (`lem:equidistributed`).
-/

public section

namespace Papers.arxiv_2402_11915

open scoped Cslib.Probability.PMF

/-! ### 1. Statistical Distance Lemmas for Finite `PMF`s -/

/-- The sum of `(μ a).toReal` over a finite type is `1`. -/
lemma sum_pmf_toReal {α : Type*} [Fintype α] (μ : PMF α) :
    ∑ a : α, (μ a).toReal = 1 := by
  have htsum : ∑' a : α, μ a = 1 := μ.tsum_coe
  rw [tsum_fintype] at htsum
  have hne : ∀ a ∈ (Finset.univ : Finset α), μ a ≠ ⊤ := fun a _ ↦ PMF.apply_ne_top μ a
  rw [← ENNReal.toReal_sum hne, htsum, ENNReal.toReal_one]

/-- Statistical distance between any two `PMF`s on a finite type is at most `1`. -/
theorem dist_pmf_le_one {α : Type*} [Fintype α] (μ ν : PMF α) : dist μ ν ≤ 1 := by
  rw [Cslib.Probability.PMF.dist_eq]
  have hle : ∑ a : α, |(μ a).toReal - (ν a).toReal| ≤
      ∑ a : α, ((μ a).toReal + (ν a).toReal) := by
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have hμ : 0 ≤ (μ a).toReal := ENNReal.toReal_nonneg
    have hν : 0 ≤ (ν a).toReal := ENNReal.toReal_nonneg
    rw [abs_le]
    constructor <;> linarith
  rw [Finset.sum_add_distrib, sum_pmf_toReal, sum_pmf_toReal] at hle
  linarith

/-- Explicit real-valued probability of a fiber under `PMF.map` on a uniform distribution. -/
theorem map_uniformOfFintype_apply_toReal {α β : Type*} [Fintype α] [Nonempty α] [DecidableEq β]
    (g : α → β) (b : β) :
    (((Cslib.Probability.PMF.uniformOfFintype α).map g) b).toReal =
      ((Finset.univ.filter fun a : α ↦ g a = b).card : ℝ) / (Fintype.card α : ℝ) := by
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun a _ ↦ by
      split_ifs
      · exact PMF.apply_ne_top _ a
      · exact ENNReal.zero_ne_top]
  trans (∑ a : α, if g a = b then (1 : ℝ) / (Fintype.card α : ℝ) else 0)
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases h : g a = b
    · subst h
      simp only [↓reduceIte, Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, one_div]
    · simp [h, Ne.symm h]
  · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      mul_one_div]

/-- Exact real-valued point probability of `uniformOfFintype`. -/
lemma uniformOfFintype_apply_toReal {α : Type*} [Fintype α] [Nonempty α] (a : α) :
    ((Cslib.Probability.PMF.uniformOfFintype α) a).toReal = 1 / (Fintype.card α : ℝ) := by
  rw [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    one_div]

/-- One-sided positive-part identity for statistical distance to the uniform distribution:
`dist μ U_α = ∑ a, max 0 (1 / |α| - μ(a))`. -/
theorem dist_uniform_eq_sum_posPart {α : Type*} [Fintype α] [Nonempty α] (μ : PMF α) :
    dist μ (Cslib.Probability.PMF.uniformOfFintype α) =
      ∑ a : α, max 0 (1 / (Fintype.card α : ℝ) - (μ a).toReal) := by
  rw [Cslib.Probability.PMF.dist_eq]
  have hpt : ∀ a : α,
      |(μ a).toReal - ((Cslib.Probability.PMF.uniformOfFintype α) a).toReal| =
        2 * max 0 (1 / (Fintype.card α : ℝ) - (μ a).toReal) -
          (1 / (Fintype.card α : ℝ) - (μ a).toReal) := fun a ↦ by
    rw [uniformOfFintype_apply_toReal, abs_sub_comm]
    rcases le_total (1 / (Fintype.card α : ℝ) - (μ a).toReal) 0 with h | h
    · rw [abs_of_nonpos h, max_eq_left h]; ring
    · rw [abs_of_nonneg h, max_eq_right h]; ring
  simp_rw [hpt]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one_div,
    div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), sum_pmf_toReal, sub_self, sub_zero]
  ring

/-- Data-processing inequality for statistical distance: mapping both distributions through `g`
does not increase `dist`. -/
theorem dist_map_le {α β : Type*} [Fintype α] [Fintype β] (μ ν : PMF α) (g : α → β) :
    dist (μ.map g) (ν.map g) ≤ dist μ ν := by
  classical
  rw [Cslib.Probability.PMF.dist_eq, Cslib.Probability.PMF.dist_eq]
  have hmap_toReal : ∀ (ρ : PMF α) (b : β),
      ((ρ.map g) b).toReal = ∑ a ∈ Finset.univ.filter (fun x ↦ g x = b), (ρ a).toReal := by
    intro ρ b
    rw [PMF.map_apply, tsum_fintype]
    have hne : ∀ a ∈ (Finset.univ : Finset α), (if b = g a then ρ a else 0) ≠ ⊤ := fun a _ ↦ by
      split_ifs
      · exact PMF.apply_ne_top ρ a
      · exact ENNReal.zero_ne_top
    rw [ENNReal.toReal_sum hne]
    have hterm : ∀ a : α, (if b = g a then ρ a else 0).toReal =
        if g a = b then (ρ a).toReal else 0 := fun a ↦ by
      by_cases h : g a = b
      · simp [h]
      · simp [h, Ne.symm h]
    simp_rw [hterm]
    rw [← Finset.sum_filter]
  have hsum_le : ∑ b : β, |((μ.map g) b).toReal - ((ν.map g) b).toReal| ≤
      ∑ a : α, |(μ a).toReal - (ν a).toReal| := by
    calc ∑ b : β, |((μ.map g) b).toReal - ((ν.map g) b).toReal|
        = ∑ b : β, |∑ a ∈ Finset.univ.filter (fun x ↦ g x = b), ((μ a).toReal - (ν a).toReal)| :=
          Finset.sum_congr rfl fun b _ ↦ by
            rw [hmap_toReal μ b, hmap_toReal ν b, Finset.sum_sub_distrib]
      _ ≤ ∑ b : β, ∑ a ∈ Finset.univ.filter (fun x ↦ g x = b), |(μ a).toReal - (ν a).toReal| :=
          Finset.sum_le_sum fun b _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a : α, |(μ a).toReal - (ν a).toReal| :=
          Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  linarith

/-- Convexity of statistical distance over a product seed space `α × β`. -/
theorem dist_prod_map_le {α β γ : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    [Fintype γ] (F : α → β → γ) (ν : PMF γ) :
    dist ((Cslib.Probability.PMF.uniformOfFintype (α × β)).map (fun p ↦ F p.1 p.2)) ν ≤
      (1 / (Fintype.card α : ℝ)) *
        ∑ a : α, dist ((Cslib.Probability.PMF.uniformOfFintype β).map (F a)) ν := by
  classical
  rw [Cslib.Probability.PMF.dist_eq]
  have hcardA_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcardB_pos : (0 : ℝ) < (Fintype.card β : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have havg : ∀ c : γ,
      (((Cslib.Probability.PMF.uniformOfFintype (α × β)).map (fun p ↦ F p.1 p.2)) c).toReal =
        (1 / (Fintype.card α : ℝ)) *
          ∑ a : α, (((Cslib.Probability.PMF.uniformOfFintype β).map (F a)) c).toReal := by
    intro c
    rw [map_uniformOfFintype_apply_toReal]
    simp_rw [map_uniformOfFintype_apply_toReal]
    rw [← Finset.sum_div, Fintype.card_prod, Nat.cast_mul]
    have hcard_eq : (Finset.univ.filter fun p : α × β ↦ F p.1 p.2 = c).card =
        ∑ a : α, (Finset.univ.filter fun b : β ↦ F a b = c).card := by
      have h1 := Finset.card_eq_sum_card_fiberwise
        (f := Prod.fst) (s := Finset.univ.filter fun p : α × β ↦ F p.1 p.2 = c)
        (t := (Finset.univ : Finset α)) (fun _ _ ↦ Finset.mem_univ _)
      rw [h1]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hp1, hpa⟩
        have hpc : F p.1 p.2 = c := (Finset.mem_filter.mp hp1).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpa ▸ hpc⟩
      · intro p₁ hp₁ p₂ hp₂ h2
        exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) h2
      · intro b hb
        exact ⟨(a, b), Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩, rfl⟩, rfl⟩
    rw [hcard_eq, Nat.cast_sum]
    field_simp [hcardA_pos.ne', hcardB_pos.ne']
  have hsum_le : ∑ c : γ,
      |(((Cslib.Probability.PMF.uniformOfFintype (α × β)).map (fun p ↦ F p.1 p.2)) c).toReal -
          (ν c).toReal| ≤
      (1 / (Fintype.card α : ℝ)) *
        ∑ a : α, ∑ c : γ,
          |(((Cslib.Probability.PMF.uniformOfFintype β).map (F a)) c).toReal - (ν c).toReal| := by
    calc ∑ c : γ,
          |(((Cslib.Probability.PMF.uniformOfFintype (α × β)).map (fun p ↦ F p.1 p.2)) c).toReal -
              (ν c).toReal|
        = ∑ c : γ,
            |(1 / (Fintype.card α : ℝ)) *
              ∑ a : α, ((((Cslib.Probability.PMF.uniformOfFintype β).map (F a)) c).toReal -
                (ν c).toReal)| := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [havg c, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            mul_sub, ← mul_assoc, one_div_mul_cancel hcardA_pos.ne', one_mul]
      _ ≤ ∑ c : γ,
            (1 / (Fintype.card α : ℝ)) *
              ∑ a : α, |(((Cslib.Probability.PMF.uniformOfFintype β).map (F a)) c).toReal -
                (ν c).toReal| := by
          refine Finset.sum_le_sum fun c _ ↦ ?_
          rw [abs_mul, abs_of_pos (one_div_pos.mpr hcardA_pos)]
          exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ = (1 / (Fintype.card α : ℝ)) *
            ∑ a : α, ∑ c : γ,
              |(((Cslib.Probability.PMF.uniformOfFintype β).map (F a)) c).toReal -
                (ν c).toReal| := by
          rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [Cslib.Probability.PMF.dist_eq]
  rw [← Finset.sum_div]
  linarith

/-- Mapping a uniform distribution through a bijection preserves the pushforward distribution. -/
theorem map_uniformOfFintype_comp_equiv {α β γ : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (e : α ≃ β) (g : β → γ) :
    (Cslib.Probability.PMF.uniformOfFintype α).map (fun a ↦ g (e a)) =
      (Cslib.Probability.PMF.uniformOfFintype β).map g := by
  classical
  ext c
  rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
  have hcard : Fintype.card α = Fintype.card β := Fintype.card_congr e
  refine Fintype.sum_equiv e _ _ fun a ↦ ?_
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, hcard]

/-! ### 2. Schwartz–Zippel Vanishing Fraction Bound -/

/-- Schwartz–Zippel lemma: over any finite field $\mathbb{F}_q$, a nonzero $n$-variate polynomial
$P \in \mathbb{F}_q[x_1, \dots, x_n]$ vanishes on at most a $\deg(P) / q$ fraction of
$\mathbb{F}_q^n$. -/
theorem schwartz_zippel_fraction {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    ∀ {n : ℕ} {P : MvPolynomial (Fin n) F}, P ≠ 0 →
      ((Finset.univ.filter fun x : Fin n → F ↦ MvPolynomial.eval x P = 0).card : ℝ) /
        (Fintype.card (Fin n → F) : ℝ) ≤
        (P.totalDegree : ℝ) / (Fintype.card F : ℝ)
  | 0, P, hP => by
    classical
    have hconst : P = MvPolynomial.C (P.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (by
        refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m _ ↦ ?_)
        have hm : m = 0 := Finsupp.ext fun i ↦ Fin.elim0 i
        rw [hm]; simp)
    have hc_ne : P.coeff 0 ≠ 0 := MvPolynomial.C_ne_zero.mp (hconst ▸ hP)
    have hempty : (Finset.univ.filter fun x : Fin 0 → F ↦ MvPolynomial.eval x P = 0) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rw [hconst, MvPolynomial.eval_C]
      exact hc_ne
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity
  | n + 1, P, hP => by
    classical
    let Q : Polynomial (MvPolynomial (Fin n) F) := MvPolynomial.finSuccEquiv F n P
    have hQ_ne : Q ≠ 0 := fun h0 ↦ hP ((MvPolynomial.finSuccEquiv F n).injective
      (h0.trans (map_zero _).symm))
    let k : ℕ := Q.natDegree
    let L : MvPolynomial (Fin n) F := Q.leadingCoeff
    have hL_ne : L ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
    have hL_deg : L.totalDegree + k ≤ P.totalDegree :=
      MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le P k hL_ne
    have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hqn_pos : (0 : ℝ) < (Fintype.card (Fin n → F) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    -- Split `Fin (n + 1) → F` via `Fin.consEquiv` into `(x₀ : F, x' : Fin n → F)`.
    let badL : Finset (Fin n → F) := Finset.univ.filter fun x' ↦ MvPolynomial.eval x' L = 0
    have hcard_split :
        (Finset.univ.filter fun x : Fin (n + 1) → F ↦ MvPolynomial.eval x P = 0).card ≤
          badL.card * Fintype.card F + (Fintype.card (Fin n → F) - badL.card) * k := by
      have hbij :
          (Finset.univ.filter fun x : Fin (n + 1) → F ↦ MvPolynomial.eval x P = 0).card =
            (Finset.univ.filter fun p : F × (Fin n → F) ↦
              MvPolynomial.eval (Fin.cons p.1 p.2) P = 0).card := by
        refine Finset.card_bij (fun x _ ↦ (x 0, Fin.tail x)) ?_ ?_ ?_
        · intro x hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa [Fin.cons_self_tail] using (Finset.mem_filter.mp hx).2⟩
        · intro x₁ _ x₂ _ h
          have h0 : x₁ 0 = x₂ 0 := congr_arg Prod.fst h
          have ht : Fin.tail x₁ = Fin.tail x₂ := congr_arg Prod.snd h
          rw [← Fin.cons_self_tail x₁, ← Fin.cons_self_tail x₂, h0, ht]
        · intro p hp
          refine ⟨Fin.cons p.1 p.2, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, ?_⟩
          simp
      rw [hbij]
      have hfib := Finset.card_eq_sum_card_fiberwise
        (f := Prod.snd)
        (s := Finset.univ.filter fun p : F × (Fin n → F) ↦
          MvPolynomial.eval (Fin.cons p.1 p.2) P = 0)
        (t := (Finset.univ : Finset (Fin n → F))) (fun _ _ ↦ Finset.mem_univ _)
      rw [hfib, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x' ↦ x' ∈ badL)]
      have h1 : ∑ x' ∈ Finset.univ.filter (fun x' ↦ x' ∈ badL),
          ((Finset.univ.filter fun p : F × (Fin n → F) ↦
              MvPolynomial.eval (Fin.cons p.1 p.2) P = 0).filter
            fun p ↦ p.2 = x').card ≤ badL.card * Fintype.card F := by
        calc ∑ x' ∈ Finset.univ.filter (fun x' ↦ x' ∈ badL),
              ((Finset.univ.filter fun p : F × (Fin n → F) ↦
                  MvPolynomial.eval (Fin.cons p.1 p.2) P = 0).filter
                fun p ↦ p.2 = x').card
            ≤ ∑ _x' ∈ Finset.univ.filter (fun x' ↦ x' ∈ badL), Fintype.card F := by
              refine Finset.sum_le_sum fun x' _ ↦ ?_
              refine Finset.card_le_card_of_injOn Prod.fst (fun _ _ ↦ Finset.mem_univ _) ?_
              intro p₁ hp₁ p₂ hp₂ hfst
              exact Prod.ext hfst
                ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)
          _ = badL.card * Fintype.card F := by
              rw [Finset.sum_const, smul_eq_mul, Finset.filter_mem_eq_inter, Finset.univ_inter]
      have h2 : ∑ x' ∈ Finset.univ.filter (fun x' ↦ x' ∉ badL),
          ((Finset.univ.filter fun p : F × (Fin n → F) ↦
              MvPolynomial.eval (Fin.cons p.1 p.2) P = 0).filter
            fun p ↦ p.2 = x').card ≤ (Fintype.card (Fin n → F) - badL.card) * k := by
        have hcard_c : (Finset.univ.filter fun x' : Fin n → F ↦ x' ∉ badL).card =
            Fintype.card (Fin n → F) - badL.card := by
          have htot := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin n → F))) (p := fun x' ↦ x' ∈ badL)
          rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_univ] at htot
          omega
        rw [← hcard_c, ← smul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun x' hx' ↦ ?_
        have hLx'_ne : MvPolynomial.eval x' L ≠ 0 := by
          have := (Finset.mem_filter.mp hx').2
          simpa [badL] using this
        let Qx' : Polynomial F := Q.map (MvPolynomial.eval x')
        have hQx'_ne : Qx' ≠ 0 := by
          intro h0
          have hc := congr_arg (fun r : Polynomial F ↦ r.coeff k) h0
          rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hc
          exact hLx'_ne hc
        have hQx'_deg : Qx'.natDegree ≤ k := Polynomial.natDegree_map_le
        calc ((Finset.univ.filter fun p : F × (Fin n → F) ↦
                MvPolynomial.eval (Fin.cons p.1 p.2) P = 0).filter fun p ↦ p.2 = x').card
            ≤ Qx'.roots.toFinset.card := by
              refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
              · intro p hp
                rcases Finset.mem_filter.mp hp with ⟨hp1, hpx⟩
                have hp0 : MvPolynomial.eval (Fin.cons p.1 p.2) P = 0 :=
                  (Finset.mem_filter.mp hp1).2
                rw [hpx] at hp0
                rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQx'_ne,
                  Polynomial.IsRoot.def]
                rw [MvPolynomial.eval_eq_eval_mv_eval'] at hp0
                exact hp0
              · intro p₁ hp₁ p₂ hp₂ hfst
                exact Prod.ext hfst
                  ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)
          _ ≤ Qx'.roots.card := Multiset.toFinset_card_le _
          _ ≤ Qx'.natDegree := Polynomial.card_roots' _
          _ ≤ k := hQx'_deg
      omega
    have hIH : (badL.card : ℝ) / (Fintype.card (Fin n → F) : ℝ) ≤
        (L.totalDegree : ℝ) / (Fintype.card F : ℝ) := schwartz_zippel_fraction hL_ne
    have hcard_prod : (Fintype.card (Fin (n + 1) → F) : ℝ) =
        (Fintype.card (Fin n → F) : ℝ) * (Fintype.card F : ℝ) := by
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_succ]
      push_cast; ring
    have hcard_leR : ((Finset.univ.filter fun x : Fin (n + 1) → F ↦
        MvPolynomial.eval x P = 0).card : ℝ) ≤
        (badL.card : ℝ) * (Fintype.card F : ℝ) +
          (Fintype.card (Fin n → F) : ℝ) * (k : ℝ) := by
      have h1 : (Finset.univ.filter fun x : Fin (n + 1) → F ↦ MvPolynomial.eval x P = 0).card ≤
          badL.card * Fintype.card F + Fintype.card (Fin n → F) * k :=
        hcard_split.trans (Nat.add_le_add_left (Nat.mul_le_mul_right k (Nat.sub_le _ _)) _)
      exact_mod_cast h1
    rw [hcard_prod]
    calc ((Finset.univ.filter fun x : Fin (n + 1) → F ↦ MvPolynomial.eval x P = 0).card : ℝ) /
          ((Fintype.card (Fin n → F) : ℝ) * (Fintype.card F : ℝ))
        ≤ ((badL.card : ℝ) * (Fintype.card F : ℝ) + (Fintype.card (Fin n → F) : ℝ) * (k : ℝ)) /
            ((Fintype.card (Fin n → F) : ℝ) * (Fintype.card F : ℝ)) := by
          gcongr
      _ = (badL.card : ℝ) / (Fintype.card (Fin n → F) : ℝ) + (k : ℝ) / (Fintype.card F : ℝ) := by
          field_simp [hq_pos.ne', hqn_pos.ne']
      _ ≤ (L.totalDegree : ℝ) / (Fintype.card F : ℝ) + (k : ℝ) / (Fintype.card F : ℝ) := by
          linarith
      _ = ((L.totalDegree + k : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
          push_cast; ring
      _ ≤ (P.totalDegree : ℝ) / (Fintype.card F : ℝ) := by
          gcongr

/-! ### 3. Bivariate Equidistribution (`n = 2`) -/

/-- Bivariate equidistribution (`n = 2`) with explicit constant `10`: over any finite field
$\mathbb{F}_q$ (in arbitrary characteristic), an indecomposable $f \in \mathbb{F}_q[x, y]$ of total
degree $d$ satisfies $\mathrm{dist}(f(\mathbf{U}_{\mathbb{F}_q^2}), \mathbf{U}_{\mathbb{F}_q})
\le 10 d^2 / \sqrt{q}$. -/
private lemma lem_equidistributed_fin2 {Fq : Type*} [Field Fq] [Fintype Fq]
    (f : MvPolynomial (Fin 2) Fq) (hf : IsIndecomposable f) :
    dist ((Cslib.Probability.PMF.uniformOfFintype (Fin 2 → Fq)).map
        (fun x ↦ MvPolynomial.eval x f))
      (Cslib.Probability.PMF.uniformOfFintype Fq) ≤
      10 * (f.totalDegree : ℝ) ^ 2 / Real.sqrt (Fintype.card Fq : ℝ) := by
  classical
  set d := f.totalDegree
  have hd1 : 1 ≤ d := hf.1
  have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  set q : ℕ := Fintype.card Fq
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hq_pos
  have hsqrt_sq : Real.sqrt (q : ℝ) ^ 2 = (q : ℝ) := Real.sq_sqrt hq_pos.le
  -- Trivial regime: if `√q ≤ 10 * d^2`, then `dist ≤ 1 ≤ 10 * d^2 / √q`.
  by_cases hsmall : Real.sqrt (q : ℝ) ≤ 10 * (d : ℝ) ^ 2
  · calc dist ((Cslib.Probability.PMF.uniformOfFintype (Fin 2 → Fq)).map
            (fun x ↦ MvPolynomial.eval x f))
          (Cslib.Probability.PMF.uniformOfFintype Fq)
        ≤ 1 := dist_pmf_le_one _ _
      _ ≤ 10 * (d : ℝ) ^ 2 / Real.sqrt (q : ℝ) := (one_le_div hsqrt_pos).mpr hsmall
  push Not at hsmall
  -- Large-field regime: `10 * d^2 < √q`, so `100 * d^4 < q`.
  let K := AlgebraicClosure Fq
  let ι : Fq →+* K := algebraMap Fq K
  let fK : MvPolynomial (Fin 2) K := MvPolynomial.map ι f
  have hfK_ind : IsIndecomposable fK := lem_base_change hf
  have hfK_deg : fK.totalDegree = d := by
    have hsupp : fK.support = f.support := by
      ext m; simp [fK, MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
    unfold MvPolynomial.totalDegree; rw [hsupp]; rfl
  let S_bad : Finset Fq := Finset.univ.filter fun b ↦ ¬ Irreducible (fK - MvPolynomial.C (ι b))
  have hS_bad_card : S_bad.card ≤ 3 * d ^ 4 := by
    have h1 := card_reducible_fibers_le hfK_deg hfK_ind (S_bad.image ι) (fun b' hb' ↦ by
      rcases Finset.mem_image.mp hb' with ⟨b, hb, rfl⟩
      exact (Finset.mem_filter.mp hb).2)
    rwa [Finset.card_image_of_injective S_bad ι.injective] at h1
  rw [dist_uniform_eq_sum_posPart,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : Fq ↦ b ∈ S_bad)]
  have hbad_sum : ∑ b ∈ Finset.univ.filter (fun b : Fq ↦ b ∈ S_bad),
      max 0 (1 / (q : ℝ) -
        (((Cslib.Probability.PMF.uniformOfFintype (Fin 2 → Fq)).map
          (fun x ↦ MvPolynomial.eval x f)) b).toReal) ≤ 3 * (d : ℝ) ^ 4 / (q : ℝ) := by
    calc ∑ b ∈ Finset.univ.filter (fun b : Fq ↦ b ∈ S_bad),
          max 0 (1 / (q : ℝ) -
            (((Cslib.Probability.PMF.uniformOfFintype (Fin 2 → Fq)).map
              (fun x ↦ MvPolynomial.eval x f)) b).toReal)
        ≤ ∑ _b ∈ Finset.univ.filter (fun b : Fq ↦ b ∈ S_bad), (1 / (q : ℝ)) := by
          refine Finset.sum_le_sum fun b _ ↦ max_le (by positivity) ?_
          have hnn : 0 ≤ (((Cslib.Probability.PMF.uniformOfFintype (Fin 2 → Fq)).map
              (fun x ↦ MvPolynomial.eval x f)) b).toReal := ENNReal.toReal_nonneg
          linarith
      _ = (S_bad.card : ℝ) / (q : ℝ) := by
          rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
            mul_one_div]
      _ ≤ 3 * (d : ℝ) ^ 4 / (q : ℝ) := by
          have : (S_bad.card : ℝ) ≤ 3 * (d : ℝ) ^ 4 := by exact_mod_cast hS_bad_card
          gcongr
  have hgood_sum : ∑ b ∈ Finset.univ.filter (fun b : Fq ↦ b ∉ S_bad),
      max 0 (1 / (q : ℝ) -
        (((Cslib.Probability.PMF.uniformOfFintype (Fin 2 → Fq)).map
          (fun x ↦ MvPolynomial.eval x f)) b).toReal) ≤
        ((d : ℝ) ^ 2 * Real.sqrt (q : ℝ) + 6 * (d : ℝ) ^ 3) / (q : ℝ) := by
    calc ∑ b ∈ Finset.univ.filter (fun b : Fq ↦ b ∉ S_bad),
          max 0 (1 / (q : ℝ) -
            (((Cslib.Probability.PMF.uniformOfFintype (Fin 2 → Fq)).map
              (fun x ↦ MvPolynomial.eval x f)) b).toReal)
        ≤ ∑ _b ∈ Finset.univ.filter (fun b : Fq ↦ b ∉ S_bad),
            (((d : ℝ) ^ 2 * Real.sqrt (q : ℝ) + 6 * (d : ℝ) ^ 3) / (q : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun b hb ↦ ?_
          have hirr_b : Irreducible ((f - MvPolynomial.C b).map ι) := by
            have hnb : b ∉ S_bad := (Finset.mem_filter.mp hb).2
            rw [map_sub, MvPolynomial.map_C]
            simpa [S_bad, fK] using hnb
          have hdeg_b : (f - MvPolynomial.C b).totalDegree = d := by
            rw [sub_eq_add_neg, MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt]
            rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_C]; exact hd1
          have hweil := card_affine_plane_curve_sub_le hd1 hdeg_b hirr_b
          rw [map_uniformOfFintype_apply_toReal]
          have hcard_fin2 : (Fintype.card (Fin 2 → Fq) : ℝ) = (q : ℝ) ^ 2 := by
            rw [Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
          have hcard_fib : (Finset.univ.filter fun x : Fin 2 →
            Fq ↦ MvPolynomial.eval x f = b).card =
              (Finset.univ.filter fun p : Fq × Fq ↦
                MvPolynomial.eval ![p.1, p.2] (f - MvPolynomial.C b) = 0).card := by
            refine Finset.card_bij (fun x _ ↦ (x 0, x 1)) ?_ ?_ ?_
            · intro x hx
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              have hxe : ![x 0, x 1] = x := by ext i; fin_cases i <;> rfl
              rw [hxe, map_sub, MvPolynomial.eval_C, (Finset.mem_filter.mp hx).2, sub_self]
            · intro x₁ _ x₂ _ h
              ext i; fin_cases i
              · exact congr_arg Prod.fst h
              · exact congr_arg Prod.snd h
            · intro p hp
              refine ⟨![p.1, p.2], Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
              have h0 := (Finset.mem_filter.mp hp).2
              rw [map_sub, MvPolynomial.eval_C] at h0
              exact sub_eq_zero.mp h0
          rw [hcard_fin2, hcard_fib]
          have hdd : ((d - 1 : ℕ) : ℝ) * ((d - 2 : ℕ) : ℝ) ≤ (d : ℝ) ^ 2 := by
            have h1 : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d 1
            have h2 : ((d - 2 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d 2
            have h1n : (0 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
            have h2n : (0 : ℝ) ≤ ((d - 2 : ℕ) : ℝ) := Nat.cast_nonneg _
            nlinarith
          have hsub_le : (q : ℝ) - ((Finset.univ.filter fun p : Fq × Fq ↦
              MvPolynomial.eval ![p.1, p.2] (f - MvPolynomial.C b) = 0).card : ℝ) ≤
              (d : ℝ) ^ 2 * Real.sqrt (q : ℝ) + 6 * (d : ℝ) ^ 3 := by
            have hneg := neg_le_of_abs_le hweil
            nlinarith
          refine max_le (by positivity) ?_
          have hdiff : 1 / (q : ℝ) -
              ((Finset.univ.filter fun p : Fq × Fq ↦
                MvPolynomial.eval ![p.1, p.2] (f - MvPolynomial.C b) = 0).card : ℝ) / (q : ℝ) ^ 2 =
              ((q : ℝ) - ((Finset.univ.filter fun p : Fq × Fq ↦
                MvPolynomial.eval ![p.1, p.2] (f - MvPolynomial.C b) =
                  0).card : ℝ)) / (q : ℝ) ^ 2 := by
            field_simp [hq_pos.ne']
          rw [hdiff]
          gcongr
      _ ≤ (q : ℝ) * (((d : ℝ) ^ 2 * Real.sqrt (q : ℝ) + 6 * (d : ℝ) ^ 3) / (q : ℝ) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcle : ((Finset.univ.filter fun b : Fq ↦ b ∉ S_bad).card : ℝ) ≤ (q : ℝ) := by
            exact_mod_cast Finset.card_le_univ _
          gcongr
      _ = ((d : ℝ) ^ 2 * Real.sqrt (q : ℝ) + 6 * (d : ℝ) ^ 3) / (q : ℝ) := by
          field_simp [hq_pos.ne']
  have h100 : 100 * (d : ℝ) ^ 4 < (q : ℝ) := by nlinarith
  have hd_le_d2 : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  have hd3_le : (d : ℝ) ^ 3 ≤ (d : ℝ) ^ 4 := by nlinarith
  have hd2_sqrt_pos : (0 : ℝ) < (d : ℝ) ^ 2 * Real.sqrt (q : ℝ) := by positivity
  have hterm1 : 3 * (d : ℝ) ^ 4 / (q : ℝ) ≤ (d : ℝ) ^ 2 / Real.sqrt (q : ℝ) := by
    rw [div_le_div_iff₀ hq_pos hsqrt_pos]
    nlinarith [mul_lt_mul_of_pos_right hsmall hd2_sqrt_pos]
  have hterm2 : 6 * (d : ℝ) ^ 3 / (q : ℝ) ≤ (d : ℝ) ^ 2 / Real.sqrt (q : ℝ) := by
    rw [div_le_div_iff₀ hq_pos hsqrt_pos]
    nlinarith [mul_lt_mul_of_pos_right hsmall hd2_sqrt_pos]
  have hterm0 : (d : ℝ) ^ 2 * Real.sqrt (q : ℝ) / (q : ℝ) = (d : ℝ) ^ 2 / Real.sqrt (q : ℝ) := by
    calc (d : ℝ) ^ 2 * Real.sqrt (q : ℝ) / (q : ℝ)
        = (d : ℝ) ^ 2 * Real.sqrt (q : ℝ) / (Real.sqrt (q : ℝ) ^ 2) := by rw [hsqrt_sq]
      _ = (d : ℝ) ^ 2 / Real.sqrt (q : ℝ) := by field_simp [hsqrt_pos.ne']
  have hsplit : ((d : ℝ) ^ 2 * Real.sqrt (q : ℝ) + 6 * (d : ℝ) ^ 3) / (q : ℝ) =
      (d : ℝ) ^ 2 * Real.sqrt (q : ℝ) / (q : ℝ) + 6 * (d : ℝ) ^ 3 / (q : ℝ) := add_div _ _ _
  have hpos_d2 : (0 : ℝ) ≤ (d : ℝ) ^ 2 / Real.sqrt (q : ℝ) := by positivity
  have h10 : 10 * (d : ℝ) ^ 2 / Real.sqrt (q : ℝ) = 10 * ((d : ℝ) ^ 2 / Real.sqrt (q : ℝ)) := by
    ring
  change (∑ b ∈ Finset.univ.filter (fun b : Fq ↦ b ∈ S_bad), max 0 (1 / (q : ℝ) - _)) +
    (∑ b ∈ Finset.univ.filter (fun b : Fq ↦ b ∉ S_bad), max 0 (1 / (q : ℝ) - _)) ≤ _
  linarith

/-! ### 4. Helper Lemmas for General Dimension (`n = 1` and `n ≥ 3`) -/

/-- Every indecomposable multivariate polynomial over a finite field has a nonzero partial
derivative (in arbitrary characteristic: in characteristic `p`, Frobenius is surjective on a
finite field so vanishing gradient implies `f = h ^ p`, contradicting indecomposability). -/
private lemma exists_pderiv_ne_zero_of_isIndecomposable_finite {Fq : Type*} [Field Fq] [Finite Fq]
    {n : ℕ} {f : MvPolynomial (Fin n) Fq} (hf : IsIndecomposable f) :
    ∃ k : Fin n, MvPolynomial.pderiv k f ≠ 0 := by
  classical
  have : Fintype Fq := Fintype.ofFinite Fq
  by_contra hall
  push Not at hall
  let p := ringChar Fq
  have hp : CharP Fq p := ringChar.charP Fq
  obtain ⟨r, hprime, _⟩ := FiniteField.card Fq p
  have : Fact p.Prime := ⟨hprime⟩
  have hdvd : ∀ m ∈ f.support, ∀ j : Fin n, p ∣ m j := fun m hm j ↦ by
    by_cases hmj : m j = 0
    · rw [hmj]; exact dvd_zero p
    · have hc := congr_arg
        (fun q : MvPolynomial (Fin n) Fq ↦ q.coeff (m - Finsupp.single j 1)) (hall j)
      rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_pderiv,
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hmj))] at hc
      have hm_sub : (((m - Finsupp.single j 1 : Fin n →₀ ℕ) j : ℕ) : Fq) + 1 = (m j : Fq) := by
        have hnat : (m - Finsupp.single j 1 : Fin n →₀ ℕ) j + 1 = m j := by
          rw [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        simpa [Nat.cast_add, Nat.cast_one] using congr_arg (Nat.cast (R := Fq)) hnat
      rw [hm_sub] at hc
      have hcast : (m j : Fq) = 0 :=
        (mul_eq_zero.mp hc).resolve_left (MvPolynomial.mem_support_iff.mp hm)
      exact (CharP.cast_eq_zero_iff Fq p (m j)).mp hcast
  -- Frobenius `x ↦ x ^ p` is injective on field `Fq`, hence surjective on finite `Fq`.
  have hfrob_surj : Function.Surjective (frobenius Fq p) :=
    Finite.surjective_of_injective (frobenius Fq p).injective
  choose rootp hrootp using hfrob_surj
  let h : MvPolynomial (Fin n) Fq :=
    ∑ m ∈ f.support, MvPolynomial.monomial
      (m.mapRange (fun e ↦ e / p) (Nat.zero_div p)) (rootp (f.coeff m))
  have hhp : h ^ p = f := by
    have : ExpChar Fq p := ExpChar.prime hprime
    have : ExpChar (MvPolynomial (Fin n) Fq) p :=
      expChar_of_injective_ringHom MvPolynomial.C.injective p
    have hsum_pow : h ^ p = ∑ m ∈ f.support,
        (MvPolynomial.monomial (m.mapRange (fun e ↦ e / p) (Nat.zero_div p))
          (rootp (f.coeff m))) ^ p := by
      change frobenius (MvPolynomial (Fin n) Fq) p h =
        ∑ m ∈ f.support, frobenius (MvPolynomial (Fin n) Fq) p _
      exact map_sum (frobenius (MvPolynomial (Fin n) Fq) p) _ f.support
    rw [hsum_pow]
    conv_rhs => rw [f.as_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [MvPolynomial.monomial_pow]
    have hrt : (rootp (f.coeff m)) ^ p = f.coeff m := hrootp (f.coeff m)
    rw [hrt]
    refine congr_arg (fun e ↦ MvPolynomial.monomial e (f.coeff m)) (Finsupp.ext fun j ↦ ?_)
    rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.mapRange_apply]
    exact Nat.mul_div_cancel' (hdvd m hm j)
  exact hf.2 ⟨h, Polynomial.X ^ p, by rw [Polynomial.natDegree_X_pow]; exact hprime.two_le, by
    rw [map_pow, Polynomial.aeval_X, hhp]⟩

/-- General `n`-variable translation automorphism `X_i ↦ X_i + x₀ i`. -/
private noncomputable def translateAutN {K : Type*} [CommRing K] {n : ℕ} (x₀ : Fin n → K) :
    MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial (Fin n) K :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun i ↦ MvPolynomial.X i + MvPolynomial.C (x₀ i))
    (MvPolynomial.aeval fun i ↦ MvPolynomial.X i - MvPolynomial.C (x₀ i))
    (by apply MvPolynomial.algHom_ext; intro i; simp [map_sub])
    (by apply MvPolynomial.algHom_ext; intro i; simp [map_add])

private lemma eval_translateAutN {K : Type*} [CommRing K] {n : ℕ} (x₀ x : Fin n → K)
    (f : MvPolynomial (Fin n) K) :
    MvPolynomial.eval x (translateAutN x₀ f) = MvPolynomial.eval (fun i ↦ x i + x₀ i) f := by
  induction f using MvPolynomial.induction_on with
  | C r =>
    have hC : translateAutN x₀ (MvPolynomial.C r) = MvPolynomial.C r := by
      simpa [MvPolynomial.algebraMap_eq] using AlgEquiv.commutes (translateAutN x₀) r
    rw [hC, MvPolynomial.eval_C, MvPolynomial.eval_C]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, map_mul, hp, show translateAutN x₀ (MvPolynomial.X j) =
        MvPolynomial.X j + MvPolynomial.C (x₀ j) from by simp [translateAutN]]
    simp

private lemma totalDegree_translateAutN {K : Type*} [CommRing K] {n : ℕ} (x₀ : Fin n → K)
    (f : MvPolynomial (Fin n) K) : (translateAutN x₀ f).totalDegree = f.totalDegree := by
  have hle : ∀ (y₀ : Fin n → K) (g : MvPolynomial (Fin n) K),
      (translateAutN y₀ g).totalDegree ≤ g.totalDegree := fun y₀ g ↦ by
    change (MvPolynomial.aeval (fun i ↦ MvPolynomial.X i + MvPolynomial.C (y₀ i)) g).totalDegree ≤ _
    conv_lhs => rw [g.as_sum, map_sum]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm ↦ ?_)
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    have hprod_le : (m.prod fun i k ↦ (MvPolynomial.X i + MvPolynomial.C (y₀ i)) ^ k).totalDegree ≤
        ∑ i ∈ m.support, ((MvPolynomial.X i + MvPolynomial.C (y₀ i)) ^ m i).totalDegree :=
      MvPolynomial.totalDegree_finsetProd m.support
        (fun i ↦ (MvPolynomial.X i + MvPolynomial.C (y₀ i)) ^ m i)
    refine hprod_le.trans ?_
    have h1 : ∑ i ∈ m.support, ((MvPolynomial.X i + MvPolynomial.C (y₀ i)) ^ m i).totalDegree ≤
        ∑ i ∈ m.support, m i * 1 := by
      refine Finset.sum_le_sum fun i _ ↦ (MvPolynomial.totalDegree_pow _ _).trans
        (Nat.mul_le_mul_left _ ((MvPolynomial.totalDegree_add _ _).trans ?_))
      rw [MvPolynomial.totalDegree_C]
      exact max_le (by
        rw [MvPolynomial.X]
        exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)) (Nat.zero_le 1)
    exact h1.trans ((by simp [Finsupp.sum] : ∑ i ∈ m.support, m i * 1 = m.sum fun _ e ↦ e).le.trans
      (Finset.le_sup (f := fun s : Fin n →₀ ℕ ↦ s.sum fun _ e ↦ e) hm))
  refine le_antisymm (hle x₀ f) ?_
  have hinv : translateAutN (-x₀) (translateAutN x₀ f) = f := by
    have : translateAutN (-x₀) = (translateAutN x₀).symm := by
      apply AlgEquiv.ext; intro p
      change MvPolynomial.aeval _ p = MvPolynomial.aeval _ p
      congr 1; ext i; simp [sub_eq_add_neg]
    rw [this, AlgEquiv.symm_apply_apply]
  conv_lhs => rw [← hinv]
  exact hle (-x₀) _

private lemma eval_zero_pderiv_translateAutN {K : Type*} [CommRing K] {n : ℕ} (x₀ : Fin n → K)
    (k : Fin n) (f : MvPolynomial (Fin n) K) :
    MvPolynomial.eval 0 (MvPolynomial.pderiv k (translateAutN x₀ f)) =
      MvPolynomial.eval x₀ (MvPolynomial.pderiv k f) := by
  have hpderiv : MvPolynomial.pderiv k (translateAutN x₀ f) =
      translateAutN x₀ (MvPolynomial.pderiv k f) := by
    induction f using MvPolynomial.induction_on with
    | C r =>
      have hC : translateAutN x₀ (MvPolynomial.C r) = MvPolynomial.C r := by
        simpa [MvPolynomial.algebraMap_eq] using AlgEquiv.commutes (translateAutN x₀) r
      rw [hC, MvPolynomial.pderiv_C, map_zero]
    | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
    | mul_X p j hp =>
      rw [map_mul, Derivation.leibniz, hp, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
      congr 1
      · rw [show translateAutN x₀ (MvPolynomial.X j) =
            MvPolynomial.X j + MvPolynomial.C (x₀ j) from by simp [translateAutN],
          map_add, MvPolynomial.pderiv_C, add_zero, MvPolynomial.pderiv_X]
        by_cases hkj : j = k
        · subst hkj; simp
        · simp [Pi.single_eq_of_ne hkj]
  rw [hpderiv, eval_translateAutN]
  have h0x : (fun i ↦ (0 : Fin n → K) i + x₀ i) = x₀ := funext fun i ↦ zero_add (x₀ i)
  rw [h0x]

private lemma finLastEquiv_C' {K : Type*} [CommRing K] {n : ℕ} (c : K) :
    finLastEquiv K n (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
  have hcomm := AlgEquiv.commutes (finLastEquiv K n) c
  rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin n) K)
    (Polynomial (MvPolynomial (Fin n) K))] at hcomm
  simpa only [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq] using hcomm

private lemma evalZeroY_C' {K : Type*} [CommRing K] {n : ℕ} (c : K) :
    evalZeroY (MvPolynomial.C c : MvPolynomial (Fin (n + 1)) K) = Polynomial.C c := by
  rw [evalZeroY_eq_map_finLastEquiv, finLastEquiv_C', Polynomial.map_C, MvPolynomial.eval_C]

private lemma evalZeroY_add' {K : Type*} [CommRing K] {n : ℕ}
    (p q : MvPolynomial (Fin (n + 1)) K) : evalZeroY (p + q) = evalZeroY p + evalZeroY q := by
  simp only [evalZeroY_eq_map_finLastEquiv, map_add, Polynomial.map_add]

private lemma evalZeroY_mul' {K : Type*} [CommRing K] {n : ℕ}
    (p q : MvPolynomial (Fin (n + 1)) K) : evalZeroY (p * q) = evalZeroY p * evalZeroY q := by
  simp only [evalZeroY_eq_map_finLastEquiv, map_mul, Polynomial.map_mul]

private lemma evalZeroY_X_last' {K : Type*} [CommRing K] {n : ℕ} :
    evalZeroY (MvPolynomial.X (Fin.last n) : MvPolynomial (Fin (n + 1)) K) = Polynomial.X := by
  simp [evalZeroY_eq_map_finLastEquiv]

private lemma evalZeroY_X_castSucc' {K : Type*} [CommRing K] {n : ℕ} (i : Fin n) :
    evalZeroY (MvPolynomial.X i.castSucc : MvPolynomial (Fin (n + 1)) K) = 0 := by
  simp [evalZeroY_eq_map_finLastEquiv]

/-- The `y^1`-coefficient of `evalZeroY (shearAut a g)` is the directional derivative
`∑ i, a i * (∂g/∂x_i)(0) + (∂g/∂y)(0)`. -/
private lemma coeff_one_evalZeroY_shearAutN {K : Type*} [CommRing K] {m : ℕ}
    (a : Fin m → K) (g : MvPolynomial (Fin (m + 1)) K) :
    (evalZeroY (shearAut a g)).coeff 1 =
      ∑ i : Fin m, a i * MvPolynomial.eval 0 (MvPolynomial.pderiv i.castSucc g) +
        MvPolynomial.eval 0 (MvPolynomial.pderiv (Fin.last m) g) := by
  classical
  have hev0 : ∀ p : MvPolynomial (Fin (m + 1)) K, (evalZeroY (shearAut a p)).coeff 0 =
      MvPolynomial.eval 0 p := fun p ↦ by
    have h1 := eval_evalZeroY (shearAut a p) 0
    rw [← Polynomial.coeff_zero_eq_eval_zero, eval_shearAut] at h1
    have hv : Fin.snoc (fun i : Fin m ↦ (0 : Fin m → K) i + a i * 0) 0 =
        (0 : Fin (m + 1) → K) := by
      ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp
    rw [h1, hv]
  induction g using MvPolynomial.induction_on with
  | C r =>
    have h1 : evalZeroY (shearAut a (MvPolynomial.C r)) = Polynomial.C r := by
      have hsh : shearAut a (MvPolynomial.C r) = MvPolynomial.C r := by
        simpa [MvPolynomial.algebraMap_eq] using AlgEquiv.commutes (shearAut a) r
      rw [hsh, evalZeroY_C']
    rw [h1, Polynomial.coeff_C, ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero)]
    simp
  | add p q hp hq =>
    rw [map_add, evalZeroY_add', Polynomial.coeff_add, hp, hq]
    simp only [map_add, mul_add, Finset.sum_add_distrib]
    ring
  | mul_X p j hp =>
    rw [map_mul, evalZeroY_mul']
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, MvPolynomial.eval_X,
      Pi.zero_apply, MvPolynomial.pderiv_X]
    refine Fin.lastCases ?_ (fun i₀ ↦ ?_) j
    · rw [shearAut_X_last, evalZeroY_X_last', Polynomial.coeff_mul_X, hev0]
      simp [Pi.single_eq_same]
    · have hX : evalZeroY (shearAut a (MvPolynomial.X i₀.castSucc :
          MvPolynomial (Fin (m + 1)) K)) = Polynomial.C (a i₀) * Polynomial.X := by
        rw [shearAut_X_castSucc, evalZeroY_add', evalZeroY_mul', evalZeroY_X_castSucc', zero_add,
          evalZeroY_X_last', evalZeroY_C']
      rw [hX, show evalZeroY (shearAut a p) * (Polynomial.C (a i₀) * Polynomial.X) =
          Polynomial.C (a i₀) * (evalZeroY (shearAut a p) * Polynomial.X) by ring,
        Polynomial.coeff_C_mul, Polynomial.coeff_mul_X, hev0]
      rw [Finset.sum_eq_single i₀]
      · simp [Pi.single_eq_same, Pi.single_eq_of_ne]
      · intro i _ hne
        have : i.castSucc ≠ i₀.castSucc := fun h ↦ hne (Fin.castSucc_injective m h)
        simp [Pi.single_eq_of_ne this.symm]
      · intro h; exact absurd (Finset.mem_univ i₀) h

/-- All-characteristic Hypothesis (H) for `subTransc g` when `g ∈ Fq[x, y]` is monic in `y` of
degree `d = g.totalDegree ≥
  1` and `(evalZeroY g).derivative ≠ 0` (no characteristic restriction!). -/
private lemma satisfiesHypH_subTransc_of_deriv_ne_zero {Fq : Type*} [Field Fq] {m d : ℕ}
    {g : MvPolynomial (Fin (m + 1)) Fq} (hd1 : 1 ≤ d) (hdeg : g.totalDegree = d)
    (hmon : (finLastEquiv Fq m g).Monic) (hdegy : MvPolynomial.degreeOf (Fin.last m) g = d)
    (hder : (evalZeroY g).derivative ≠ 0) :
    SatisfiesHypH (subTransc g) := by
  classical
  let L := AlgebraicClosure (RatFunc Fq)
  let ιL : Fq →+* L := toRatFuncAlgClosure Fq
  let t : L := algebraMap (RatFunc Fq) L RatFunc.X
  have hfinLast_map : ∀ p : MvPolynomial (Fin (m + 1)) Fq,
      finLastEquiv L m (MvPolynomial.map ιL p) =
        (finLastEquiv Fq m p).map (MvPolynomial.map ιL) := fun p ↦ by
    induction p using MvPolynomial.induction_on with
    | C r =>
      rw [MvPolynomial.map_C, finLastEquiv_C', finLastEquiv_C', Polynomial.map_C,
        MvPolynomial.map_C]
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, Polynomial.map_add]
    | mul_X a j ha =>
      rw [map_mul, MvPolynomial.map_X, map_mul, ha, map_mul, Polynomial.map_mul]
      congr 1
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · rw [finLastEquiv_X_last, finLastEquiv_X_last, Polynomial.map_X]
      · rw [finLastEquiv_X_castSucc, finLastEquiv_X_castSucc, Polynomial.map_C, MvPolynomial.map_X]
  have hsub_deg : (subTransc g).totalDegree = d := by
    have hmap_deg : (MvPolynomial.map ιL g).totalDegree = d := by
      have hsupp : (MvPolynomial.map ιL g).support = g.support := by
        ext s; simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
      unfold MvPolynomial.totalDegree; rw [hsupp]; exact hdeg
    rw [subTransc_eq_map_sub_C, sub_eq_add_neg,
      MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt]
    · exact hmap_deg
    · rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_C, hmap_deg]; exact hd1
  have hfin_sub : finLastEquiv L m (subTransc g) =
      (finLastEquiv Fq m g).map (MvPolynomial.map ιL) - Polynomial.C (MvPolynomial.C t) := by
    rw [subTransc_eq_map_sub_C, map_sub, hfinLast_map, finLastEquiv_C']
  have hfin_map_mon : ((finLastEquiv Fq m g).map (MvPolynomial.map ιL)).Monic := hmon.map _
  have hfin_map_deg : ((finLastEquiv Fq m g).map (MvPolynomial.map ιL)).natDegree = d := by
    rw [hmon.natDegree_map, natDegree_finLastEquiv, hdegy]
  have hsub_mon : (finLastEquiv L m (subTransc g)).Monic := by
    rw [hfin_sub]
    refine Polynomial.Monic.sub_of_left hfin_map_mon ?_
    calc (Polynomial.C (MvPolynomial.C t) : Polynomial (MvPolynomial (Fin m) L)).degree
        ≤ 0 := Polynomial.degree_C_le
      _ < (d : WithBot ℕ) := by exact_mod_cast hd1
      _ = ((finLastEquiv Fq m g).map (MvPolynomial.map ιL)).degree := by
          rw [Polynomial.degree_eq_natDegree hfin_map_mon.ne_zero, hfin_map_deg]
  have hsub_degy : MvPolynomial.degreeOf (Fin.last m) (subTransc g) = d := by
    rw [← natDegree_finLastEquiv, hfin_sub, Polynomial.natDegree_sub_C, hfin_map_deg]
  -- Now prove `evalZeroY (subTransc g)` is separable: any common root with its derivative would
  -- be algebraic over `Fq`, making `t` algebraic over `Fq`!
  have hev_sub : evalZeroY (subTransc g) = (evalZeroY g).map ιL - Polynomial.C t := by
    rw [evalZeroY_eq_map_finLastEquiv, evalZeroY_eq_map_finLastEquiv, hfin_sub, Polynomial.map_sub,
      Polynomial.map_map, Polynomial.map_C]
    have hcomp : (MvPolynomial.eval (0 : Fin m → L)).comp (MvPolynomial.map ιL) =
        ιL.comp (MvPolynomial.eval (0 : Fin m → Fq)) := by
      apply MvPolynomial.ringHom_ext <;> simp
    rw [hcomp, ← Polynomial.map_map, MvPolynomial.eval_C]
  have hsep : (evalZeroY (subTransc g)).Separable := by
    rw [Polynomial.Separable]
    by_contra hnc
    -- Since `L` is algebraically closed, non-coprime polynomials share a root `r ∈ L`!
    let P := evalZeroY (subTransc g)
    let G := EuclideanDomain.gcd P P.derivative
    have hG_nu : ¬ IsUnit G := fun hu ↦ hnc (by
      rw [EuclideanDomain.gcd_isUnit_iff] at hu
      exact hu)
    have hP_mon : P.Monic := hsub_mon.map _
    have hG_ne : G ≠ 0 := fun h0 ↦ hP_mon.ne_zero (by
      have hdiv : G ∣ P := EuclideanDomain.gcd_dvd_left P P.derivative
      rw [h0, zero_dvd_iff] at hdiv; exact hdiv)
    have hG_deg : G.degree ≠ 0 := fun h0 ↦ hG_nu (Polynomial.isUnit_iff_degree_eq_zero.mpr h0)
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root G hG_deg
    have hr_P : P.eval r = 0 := by
      obtain ⟨u, hu⟩ := EuclideanDomain.gcd_dvd_left P P.derivative
      rw [hu, Polynomial.eval_mul, show G.eval r = 0 from hr, zero_mul]
    have hr_dP : P.derivative.eval r = 0 := by
      obtain ⟨u, hu⟩ := EuclideanDomain.gcd_dvd_right P P.derivative
      rw [hu, Polynomial.eval_mul, show G.eval r = 0 from hr, zero_mul]
    have hdP_eq : P.derivative = (evalZeroY g).derivative.map ιL := by
      dsimp [P]; rw [hev_sub, Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero,
        Polynomial.derivative_map]
    rw [hdP_eq] at hr_dP
    -- `r` is algebraic over `Fq` (root of `(evalZeroY g).derivative ≠ 0`), hence `t` is too!
    have hιL_eq : algebraMap Fq L = ιL := by
      apply RingHom.ext; intro c
      exact IsScalarTower.algebraMap_apply Fq (RatFunc Fq) L c
    have hr_int : IsIntegral Fq r :=
      IsAlgebraic.isIntegral ⟨(evalZeroY g).derivative, hder, by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hιL_eq]; exact hr_dP⟩
    have ht_eq : t = Polynomial.aeval r (evalZeroY g) := by
      dsimp [P] at hr_P
      rw [hev_sub, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero] at hr_P
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hιL_eq, hr_P]
    have ht_int : IsIntegral Fq t := by
      rw [ht_eq, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
      exact IsIntegral.sum _ fun i _ ↦ isIntegral_algebraMap.mul (hr_int.pow i)
    obtain ⟨q₀, hq₀_ne, hq₀_root⟩ := ht_int.isAlgebraic
    have hq₀0 : algebraMap (Polynomial Fq) (RatFunc Fq) q₀ = 0 := by
      apply (algebraMap (RatFunc Fq) L).injective
      rw [map_zero]
      have hX_eq : ∀ q : Polynomial Fq, Polynomial.aeval (RatFunc.X : RatFunc Fq) q =
          algebraMap (Polynomial Fq) (RatFunc Fq) q := fun q ↦ by
        induction q using Polynomial.induction_on' with
        | add a b ha hb => rw [map_add, map_add, ha, hb]
        | monomial k c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
            Polynomial.aeval_C, Polynomial.aeval_X, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
            RatFunc.algebraMap_eq_C]
      rw [← hX_eq q₀]
      change (IsScalarTower.toAlgHom Fq (RatFunc Fq) L)
        (Polynomial.aeval (RatFunc.X : RatFunc Fq) q₀) = 0
      rw [← Polynomial.aeval_algHom_apply]
      exact hq₀_root
    exact hq₀_ne (RatFunc.algebraMap_injective Fq (hq₀0.trans (map_zero _).symm))
  refine ⟨by rw [hsub_deg]; exact hd1, hsub_mon, by rw [hsub_degy, hsub_deg], ?_⟩
  exact ((Polynomial.isUnit_resultant_iff_isCoprime (hsub_mon.map _)).mpr hsep).ne_zero

/-- Average bivariate equidistribution over plane-restriction vectors `b : Fin k_n → Fq` for a
pre-sheared polynomial `g0` whose monic scaling satisfies Hypothesis (H). -/
private lemma avg_restrictLine_dist_le {Fq : Type*} [Field Fq] [Fintype Fq] {k_n d : ℕ}
    (hd1 : 1 ≤ d) (g0 : MvPolynomial (Fin (k_n + 1)) Fq) (c : Fq) (hc_ne : c ≠ 0)
    (hgt_deg : (MvPolynomial.C c⁻¹ * g0).totalDegree = d)
    (hgt_ind : IsIndecomposable (MvPolynomial.C c⁻¹ * g0))
    (hgt_H : SatisfiesHypH (subTransc (MvPolynomial.C c⁻¹ * g0))) :
    (1 / (Fintype.card (Fin k_n → Fq) : ℝ)) *
      ∑ b : Fin k_n → Fq,
        dist ((Cslib.Probability.PMF.uniformOfFintype (Fin 2 → Fq)).map
            (fun uv ↦ MvPolynomial.eval uv (restrictLine b g0)))
          (Cslib.Probability.PMF.uniformOfFintype Fq) ≤
      (d : ℝ) ^ 4 / (Fintype.card Fq : ℝ) +
        10 * (d : ℝ) ^ 2 / Real.sqrt (Fintype.card Fq : ℝ) := by
  classical
  set q : ℕ := Fintype.card Fq
  set Ca : ℝ := (Fintype.card (Fin k_n → Fq) : ℝ)
  have hcard_a : (0 : ℝ) < Ca := Nat.cast_pos.mpr Fintype.card_pos
  let gtilde : MvPolynomial (Fin (k_n + 1)) Fq := MvPolynomial.C c⁻¹ * g0
  have hgt_irr : Irreducible (subTransc gtilde) :=
    irreducible_subTransc_of_isIndecomposable hgt_ind
  let ιL : Fq →+* AlgebraicClosure (RatFunc Fq) := toRatFuncAlgClosure Fq
  have hsub_deg : (subTransc gtilde).totalDegree = d := by
    have hmap_deg : (MvPolynomial.map ιL gtilde).totalDegree = d := by
      have hsupp : (MvPolynomial.map ιL gtilde).support = gtilde.support := by
        ext s; simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
      unfold MvPolynomial.totalDegree; rw [hsupp]; exact hgt_deg
    rw [subTransc_eq_map_sub_C, sub_eq_add_neg,
      MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt]
    · exact hmap_deg
    · rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_C, hmap_deg]; exact hd1
  obtain ⟨Q, hQ_ne, hQ_deg, hQ_cov⟩ := exists_poly_cover_bad_all_char hgt_irr hsub_deg hgt_H
  have hQ_deg_d4 : Q.totalDegree ≤ d ^ 4 := by
    refine hQ_deg.trans ?_
    have h1 : d * (d + 1) / 2 ≤ d * d := by
      have : d * (d + 1) ≤ 2 * (d * d) := by nlinarith
      omega
    have h2 : d * (d - 1) ≤ d * d := Nat.mul_le_mul_left d (Nat.sub_le d 1)
    calc (d * (d + 1) / 2) * (d * (d - 1)) ≤ (d * d) * (d * d) := Nat.mul_le_mul h1 h2
      _ = d ^ 4 := by ring
  have hιL_eq : algebraMap Fq (AlgebraicClosure (RatFunc Fq)) = ιL := by
    apply RingHom.ext; intro r
    exact IsScalarTower.algebraMap_apply Fq (RatFunc Fq) (AlgebraicClosure (RatFunc Fq)) r
  have hgrid_hsg : IsPolyHSG k_n (d ^ 4) ((d ^ 4 : ℝ) / (q : ℝ)) (id : (Fin k_n → Fq) → _) :=
    (isPolyHSG_iff_card_filter k_n (d ^ 4) ((d ^ 4 : ℝ) / (q : ℝ)) id).mpr
      fun P hP hPdeg ↦ (schwartz_zippel_fraction hP).trans (by
        have : (P.totalDegree : ℝ) ≤ ((d ^ 4 : ℕ) : ℝ) := by exact_mod_cast hPdeg
        push_cast at this ⊢; gcongr)
  have hgrid_ext := fact_extension (K := AlgebraicClosure (RatFunc Fq)) hgrid_hsg
  let badB : Finset (Fin k_n → Fq) :=
    Finset.univ.filter fun b ↦ MvPolynomial.eval (fun j ↦ ιL (b j)) Q = 0
  have hbadB_frac : (badB.card : ℝ) / Ca ≤ (d : ℝ) ^ 4 / (q : ℝ) := by
    have h1 := hgrid_ext.card_filter_div_le hQ_ne hQ_deg_d4
    simpa [badB, hιL_eq, Ca] using h1
  let DB : (Fin k_n → Fq) → ℝ := fun b ↦
    dist ((Cslib.Probability.PMF.uniformOfFintype (Fin 2 → Fq)).map
      (fun uv ↦ MvPolynomial.eval uv (restrictLine b g0)))
      (Cslib.Probability.PMF.uniformOfFintype Fq)
  change (1 / Ca) * ∑ b : Fin k_n → Fq, DB b ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : Fin k_n → Fq ↦ b ∈ badB)]
  have hb1 : ∑ b ∈ Finset.univ.filter (fun b : Fin k_n → Fq ↦ b ∈ badB), DB b ≤
      (badB.card : ℝ) :=
    (Finset.sum_le_sum fun _ _ ↦ dist_pmf_le_one _ _).trans (by
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one])
  have hle_b : ∀ b ∈ Finset.univ.filter (fun b : Fin k_n → Fq ↦ b ∉ badB),
      DB b ≤ 10 * (d : ℝ) ^ 2 / Real.sqrt (q : ℝ) := by
    intro b hb
    have hQb_ne : MvPolynomial.eval (fun j ↦ ιL (b j)) Q ≠ 0 := by
      have := (Finset.mem_filter.mp hb).2; simpa [badB] using this
    have hnot_bad : ¬ IsBertinianBad (subTransc gtilde) (fun j ↦ ιL (b j)) :=
      fun hbad ↦ hQb_ne (hQ_cov (fun j ↦ ιL (b j)) hbad)
    have hgood : Irreducible (restrictLine (fun j ↦ ιL (b j)) (subTransc gtilde)) := by
      rw [isBertinianBad_iff, not_not, isBertinianGood_iff_of_irreducible hgt_irr] at hnot_bad
      exact hnot_bad
    have hcomm_sub : restrictLine (fun j ↦ ιL (b j)) (subTransc gtilde) =
        subTransc (restrictLine b gtilde) := by
      have hmap_rl : ∀ p : MvPolynomial (Fin (k_n + 1)) Fq,
          restrictLine (fun j ↦ ιL (b j)) (MvPolynomial.map ιL p) =
            MvPolynomial.map ιL (restrictLine b p) := fun p ↦ by
        induction p using MvPolynomial.induction_on with
        | C r =>
          have h1 : restrictLine b (MvPolynomial.C r) = MvPolynomial.C r := by
            rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
          have h2 : restrictLine (fun j ↦ ιL (b j)) (MvPolynomial.C (ιL r)) =
              MvPolynomial.C (ιL r) := by
            rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
          rw [MvPolynomial.map_C, h1, h2, MvPolynomial.map_C]
        | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add, hp₁, hp₂, map_add, map_add]
        | mul_X p₁ j hp₁ =>
          rw [map_mul, MvPolynomial.map_X, map_mul, hp₁, map_mul, map_mul]
          congr 1
          refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · rw [restrictLine_X_last, restrictLine_X_last, MvPolynomial.map_X]
          · rw [restrictLine_X_castSucc, restrictLine_X_castSucc, map_mul,
              MvPolynomial.map_C, MvPolynomial.map_X]
      rw [subTransc_eq_map_sub_C, subTransc_eq_map_sub_C, map_sub, hmap_rl]
      congr 1
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
    rw [hcomm_sub] at hgood
    let Fb : MvPolynomial (Fin 2) Fq := restrictLine b g0
    have hFb_eq : Fb = MvPolynomial.C c * restrictLine b gtilde := by
      dsimp [Fb, gtilde]
      rw [map_mul, show restrictLine b (MvPolynomial.C c⁻¹) = MvPolynomial.C c⁻¹ from by
            rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq],
        ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc_ne, map_one, one_mul]
    have hrl_deg : (restrictLine b gtilde).totalDegree = d := by
      have hH_rl := (satisfiesHypH_restrictLine hgt_H (fun j ↦ ιL (b j))).2
      rw [hcomm_sub, hsub_deg] at hH_rl
      have hmap_deg : (MvPolynomial.map ιL (restrictLine b gtilde)).totalDegree =
          (restrictLine b gtilde).totalDegree := by
        have hsupp : (MvPolynomial.map ιL (restrictLine b gtilde)).support =
            (restrictLine b gtilde).support := by
          ext s; simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
        unfold MvPolynomial.totalDegree; rw [hsupp]
      have hge : 1 ≤ (restrictLine b gtilde).totalDegree := by
        by_contra h0
        have hd0 : (restrictLine b gtilde).totalDegree = 0 := by omega
        have hsub0 : (subTransc (restrictLine b gtilde)).totalDegree ≤ 0 := by
          rw [subTransc_eq_map_sub_C]
          exact (MvPolynomial.totalDegree_sub_C_le _ _).trans (by rw [hmap_deg, hd0])
        omega
      have hsub_rl_deg : (subTransc (restrictLine b gtilde)).totalDegree =
          (restrictLine b gtilde).totalDegree := by
        rw [subTransc_eq_map_sub_C, sub_eq_add_neg,
      MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt]
        · exact hmap_deg
        · rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_C, hmap_deg]; exact hge
      omega
    have hrl_ind_K : IsIndecomposable
        (MvPolynomial.map (algebraMap Fq (AlgebraicClosure Fq))
          (restrictLine b gtilde)) := (lem_indec2irred (by omega)).mpr hgood
    have hrl_ind : IsIndecomposable (restrictLine b gtilde) := by
      refine ⟨by omega, ?_⟩
      rintro ⟨h', g', hg', heq⟩
      apply hrl_ind_K.2
      refine ⟨MvPolynomial.map (algebraMap Fq (AlgebraicClosure Fq)) h',
        g'.map (algebraMap Fq (AlgebraicClosure Fq)),
        by rwa [Polynomial.natDegree_map_eq_of_injective (algebraMap Fq _).injective], ?_⟩
      rw [heq, Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map,
        Polynomial.hom_eval₂]
      congr 1; apply RingHom.ext; intro r; simp
    have hFb_deg : Fb.totalDegree = d := by
      have hsupp : Fb.support = (restrictLine b gtilde).support := by
        ext s; simp [hFb_eq, MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul, hc_ne]
      unfold MvPolynomial.totalDegree; rw [hsupp]; exact hrl_deg
    have hFb_ind : IsIndecomposable Fb := by
      refine ⟨by omega, ?_⟩
      rintro ⟨h', g', hg', heq⟩
      apply hrl_ind.2
      refine ⟨h', Polynomial.C c⁻¹ * g',
        by rwa [Polynomial.natDegree_C_mul (inv_ne_zero hc_ne)], ?_⟩
      rw [show Polynomial.aeval h' (Polynomial.C c⁻¹ * g') = MvPolynomial.C c⁻¹ * Fb from by
            rw [map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, ← heq],
        hFb_eq, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc_ne, map_one, one_mul]
    simpa [DB, Fb, hFb_deg] using lem_equidistributed_fin2 Fb hFb_ind
  have hb2 : ∑ b ∈ Finset.univ.filter (fun b : Fin k_n → Fq ↦ b ∉ badB), DB b ≤
      Ca * (10 * (d : ℝ) ^ 2 / Real.sqrt (q : ℝ)) := by
    refine (Finset.sum_le_sum hle_b).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcle : ((Finset.univ.filter fun b : Fin k_n → Fq ↦ b ∉ badB).card : ℝ) ≤ Ca := by
      dsimp only [Ca]; exact_mod_cast Finset.card_le_univ _
    gcongr
  have hstep := mul_le_mul_of_nonneg_left (add_le_add hb1 hb2) (show 0 ≤ 1 / Ca by positivity)
  have hcomb : (1 / Ca) * ((badB.card : ℝ) + Ca * (10 * (d : ℝ) ^ 2 / Real.sqrt (q : ℝ))) =
      (badB.card : ℝ) / Ca + 10 * (d : ℝ) ^ 2 / Real.sqrt (q : ℝ) := by
    field_simp [hcard_a.ne']
  linarith

/-- For an indecomposable polynomial `f` with nonzero gradient at `x₀`, there exists a nonzero
polynomial `P_a` of degree `≤ d + 1` whose non-vanishing at `a` yields a monic scaling of
`shearAut a (translateAutN x₀ f)` satisfying Hypothesis (H). -/
private lemma exists_good_shear_poly {Fq : Type*} [Field Fq] {k_n : ℕ}
    (f : MvPolynomial (Fin (k_n + 1)) Fq) (hf : IsIndecomposable f)
    (x₀ : Fin (k_n + 1) → Fq) (k₀ : Fin (k_n + 1))
    (hx₀ : MvPolynomial.eval x₀ (MvPolynomial.pderiv k₀ f) ≠ 0) :
    ∃ P_a : MvPolynomial (Fin k_n) Fq,
      P_a ≠ 0 ∧ P_a.totalDegree ≤ f.totalDegree + 1 ∧
      ∀ a : Fin k_n → Fq, MvPolynomial.eval a P_a ≠ 0 →
        ∃ c : Fq, c ≠ 0 ∧
          let gtilde : MvPolynomial (Fin (k_n + 1)) Fq :=
            MvPolynomial.C c⁻¹ * shearAut a (translateAutN x₀ f)
          gtilde.totalDegree = f.totalDegree ∧
          IsIndecomposable gtilde ∧ SatisfiesHypH (subTransc gtilde) := by
  set d := f.totalDegree; have hd1 : 1 ≤ d := hf.1
  let f₀ : MvPolynomial (Fin (k_n + 1)) Fq := translateAutN x₀ f
  have hf₀_deg : f₀.totalDegree = d := totalDegree_translateAutN x₀ f
  have hf₀_ne : f₀ ≠ 0 := fun h0 ↦ by simp [h0] at hf₀_deg; omega
  have hf₀_ind : IsIndecomposable f₀ :=
    ⟨by omega, (isDecomposable_algEquiv_iff (translateAutN x₀) f).not.mpr hf.2⟩
  have hf₀_grad : MvPolynomial.eval 0 (MvPolynomial.pderiv k₀ f₀) ≠ 0 := by
    rw [eval_zero_pderiv_translateAutN]; exact hx₀
  obtain ⟨B, hB_ne, hB_deg, hB⟩ := lem_hypH_1 hf₀_ne hf₀_deg
  let B₁ : MvPolynomial (Fin k_n) Fq :=
    ∑ i : Fin k_n, MvPolynomial.C (MvPolynomial.eval 0 (MvPolynomial.pderiv i.castSucc f₀)) *
      MvPolynomial.X i +
    MvPolynomial.C (MvPolynomial.eval 0 (MvPolynomial.pderiv (Fin.last k_n) f₀))
  have hB₁_eval : ∀ a : Fin k_n → Fq, MvPolynomial.eval a B₁ =
      (evalZeroY (shearAut a f₀)).coeff 1 := fun a ↦ by
    rw [coeff_one_evalZeroY_shearAutN]; simp [B₁, mul_comm]
  have hB₁_ne : B₁ ≠ 0 := by
    intro h0; revert hf₀_grad
    refine Fin.lastCases ?_ (fun i₀ ↦ ?_) k₀
    · intro hlast
      have hc := congr_arg (fun r : MvPolynomial (Fin k_n) Fq ↦ r.coeff 0) h0
      rw [AddMonoidAlgebra.coeff_zero] at hc; dsimp [B₁] at hc
      rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_C,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hc
      have hsum0 : ∑ i : Fin k_n,
          (MvPolynomial.C (MvPolynomial.eval 0 (MvPolynomial.pderiv i.castSucc f₀)) *
            MvPolynomial.X i).coeff 0 = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
            ite_eq_right_iff.mpr fun h ↦ absurd h (Finsupp.single_ne_zero.mpr one_ne_zero),
            mul_zero]
      rw [hsum0, zero_add] at hc; exact hlast hc
    · intro hi₀
      have hc := congr_arg
        (fun r : MvPolynomial (Fin k_n) Fq ↦ r.coeff (Finsupp.single i₀ 1)) h0
      rw [AddMonoidAlgebra.coeff_zero] at hc; dsimp [B₁] at hc
      rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_C,
        ite_eq_right_iff.mpr (fun h ↦ absurd h.symm (Finsupp.single_ne_zero.mpr one_ne_zero)),
        add_zero, Finset.sum_eq_single i₀] at hc
      · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one] at hc
        exact hi₀ hc
      · intro i _ hne
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
          ite_eq_right_iff.mpr fun h ↦ absurd ((Finsupp.single_left_inj one_ne_zero).mp h) hne,
          mul_zero]
      · intro h'; exact absurd (Finset.mem_univ i₀) h'
  have hB₁_deg : B₁.totalDegree ≤ 1 := by
    dsimp [B₁]
    refine (MvPolynomial.totalDegree_add _ _).trans
      (max_le ?_ (by rw [MvPolynomial.totalDegree_C]; omega))
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ ?_)
    exact (MvPolynomial.totalDegree_mul _ _).trans (by
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
  refine ⟨B * B₁, mul_ne_zero hB_ne hB₁_ne,
    (MvPolynomial.totalDegree_mul _ _).trans (by omega), fun a ha ↦ ?_⟩
  rw [map_mul, mul_ne_zero_iff] at ha; obtain ⟨hdegy, hcoeff⟩ := hB a ha.1
  set c : Fq := MvPolynomial.eval a B
  let gtilde : MvPolynomial (Fin (k_n + 1)) Fq := MvPolynomial.C c⁻¹ * shearAut a f₀
  have hgt_deg : gtilde.totalDegree = d := by
    have hsupp : gtilde.support = (shearAut a f₀).support := by
      ext s; simp [gtilde, MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul, inv_ne_zero ha.1]
    unfold MvPolynomial.totalDegree; rw [hsupp]; exact (totalDegree_shearAut a f₀).trans hf₀_deg
  have hgt_ind : IsIndecomposable gtilde := by
    refine ⟨by omega, ?_⟩
    rintro ⟨h', g', hg', heq⟩
    apply ((isDecomposable_algEquiv_iff (shearAut a) f₀).not.mpr hf₀_ind.2)
    refine ⟨h', Polynomial.C c * g', by rwa [Polynomial.natDegree_C_mul ha.1], ?_⟩
    rw [map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, ← heq]; dsimp [gtilde]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ ha.1, map_one, one_mul]
  have hfin_gt : finLastEquiv Fq k_n gtilde =
      Polynomial.C (MvPolynomial.C c⁻¹) * finLastEquiv Fq k_n (shearAut a f₀) := by
    dsimp [gtilde]; rw [map_mul, finLastEquiv_C']
  have hgt_degy : MvPolynomial.degreeOf (Fin.last k_n) gtilde = d := by
    rw [← natDegree_finLastEquiv, hfin_gt]
    refine le_antisymm
      ((Polynomial.natDegree_C_mul_le _ _).trans (by rw [natDegree_finLastEquiv, hdegy]))
      (Polynomial.le_natDegree_of_ne_zero ?_)
    rw [Polynomial.coeff_C_mul, hcoeff, ← map_mul, inv_mul_cancel₀ ha.1, map_one]; exact one_ne_zero
  have hgt_mon : (finLastEquiv Fq k_n gtilde).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_finLastEquiv, hgt_degy, hfin_gt,
      Polynomial.coeff_C_mul, hcoeff, ← map_mul, inv_mul_cancel₀ ha.1, map_one]
  have hgt_der : (evalZeroY gtilde).derivative ≠ 0 := by
    intro h0
    have hc0 := congr_arg (fun r : Polynomial Fq ↦ r.coeff 0) h0
    rw [Polynomial.coeff_derivative, Polynomial.coeff_zero, zero_add, Nat.cast_zero, zero_add,
      mul_one] at hc0
    have hev1 : (evalZeroY gtilde).coeff 1 = c⁻¹ * (evalZeroY (shearAut a f₀)).coeff 1 := by
      dsimp [gtilde]; rw [evalZeroY_mul', evalZeroY_C', Polynomial.coeff_C_mul]
    rw [hev1, ← hB₁_eval a] at hc0
    exact ha.2 ((mul_eq_zero.mp hc0).resolve_left (inv_ne_zero ha.1))
  exact ⟨c, ha.1, hgt_deg, hgt_ind,
    satisfiesHypH_subTransc_of_deriv_ne_zero hd1 hgt_deg hgt_mon hgt_degy hgt_der⟩

/-- Average bivariate equidistribution over `(a, b)` for a translated polynomial `f(· + x₀)`
with nonzero gradient at `x₀`. -/
private lemma avg_shear_restrictLine_dist_le {Fq : Type*} [Field Fq] [Fintype Fq] {k_n : ℕ}
    (f : MvPolynomial (Fin (k_n + 1)) Fq) (hf : IsIndecomposable f)
    (x₀ : Fin (k_n + 1) → Fq) (k₀ : Fin (k_n + 1))
    (hx₀ : MvPolynomial.eval x₀ (MvPolynomial.pderiv k₀ f) ≠ 0) :
    (1 / ((Fintype.card (Fin k_n → Fq) : ℝ) * (Fintype.card (Fin k_n → Fq) : ℝ))) *
      ∑ a : Fin k_n → Fq, ∑ b : Fin k_n → Fq,
        dist ((Cslib.Probability.PMF.uniformOfFintype (Fin 2 → Fq)).map
            (fun uv ↦ MvPolynomial.eval (fun j : Fin (k_n + 1) ↦
              x₀ j + Fin.lastCases (uv 1) (fun i ↦ b i * uv 0 + a i * uv 1) j) f))
          (Cslib.Probability.PMF.uniformOfFintype Fq) ≤
      ((f.totalDegree + 1 : ℕ) : ℝ) / (Fintype.card Fq : ℝ) +
        (f.totalDegree : ℝ) ^ 4 / (Fintype.card Fq : ℝ) +
          10 * (f.totalDegree : ℝ) ^ 2 / Real.sqrt (Fintype.card Fq : ℝ) := by
  classical
  set d := f.totalDegree; set q : ℕ := Fintype.card Fq
  set Ca : ℝ := (Fintype.card (Fin k_n → Fq) : ℝ)
  have hcard_a : (0 : ℝ) < Ca := Nat.cast_pos.mpr Fintype.card_pos
  let Dab : (Fin k_n → Fq) → (Fin k_n → Fq) → ℝ := fun a b ↦
    dist ((Cslib.Probability.PMF.uniformOfFintype (Fin 2 → Fq)).map
        (fun uv ↦ MvPolynomial.eval (fun j : Fin (k_n + 1) ↦
          x₀ j + Fin.lastCases (uv 1) (fun i ↦ b i * uv 0 + a i * uv 1) j) f))
      (Cslib.Probability.PMF.uniformOfFintype Fq)
  change (1 / (Ca * Ca)) * ∑ a : Fin k_n → Fq, ∑ b : Fin k_n → Fq, Dab a b ≤ _
  obtain ⟨P_a, hPa_ne, hPa_deg, hPa⟩ := exists_good_shear_poly f hf x₀ k₀ hx₀
  let badA : Finset (Fin k_n → Fq) := Finset.univ.filter fun a ↦ MvPolynomial.eval a P_a = 0
  have hbadA_frac : (badA.card : ℝ) / Ca ≤ ((d + 1 : ℕ) : ℝ) / (q : ℝ) :=
    (schwartz_zippel_fraction hPa_ne).trans (by gcongr)
  have hgood_a_avg : ∀ a : Fin k_n → Fq, a ∉ badA →
      (1 / Ca) * ∑ b : Fin k_n → Fq, Dab a b ≤
        ((d : ℝ) ^ 4) / (q : ℝ) + 10 * (d : ℝ) ^ 2 / Real.sqrt (q : ℝ) := by
    intro a ha_not_bad
    have hPa_nz : MvPolynomial.eval a P_a ≠ 0 := by simpa [badA] using ha_not_bad
    obtain ⟨c, hc_ne, hgt_deg, hgt_ind, hgt_H⟩ := hPa a hPa_nz
    have hD_eq : ∀ b : Fin k_n → Fq,
        Dab a b = dist ((Cslib.Probability.PMF.uniformOfFintype (Fin 2 → Fq)).map
          (fun uv ↦ MvPolynomial.eval uv (restrictLine b (shearAut a (translateAutN x₀ f)))))
          (Cslib.Probability.PMF.uniformOfFintype Fq) := fun b ↦ by
      dsimp only [Dab]; congr 2; funext uv
      have huv : ![uv 0, uv 1] = uv := by ext i; fin_cases i <;> rfl
      rw [← huv, eval_restrictLine, eval_shearAut, eval_translateAutN]
      exact congr_arg (fun v ↦ MvPolynomial.eval v f) (funext fun j ↦ by
        refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [add_comm])
    simp_rw [hD_eq]
    exact avg_restrictLine_dist_le hf.1 (shearAut a (translateAutN x₀ f)) c hc_ne
      hgt_deg hgt_ind hgt_H
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin k_n → Fq ↦ a ∈ badA)]
  have hinner_le : ∀ a : Fin k_n → Fq, ∑ b : Fin k_n → Fq, Dab a b ≤ Ca := fun a ↦
    (Finset.sum_le_sum fun _ _ ↦ dist_pmf_le_one _ _).trans (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one])
  have ha1 : ∑ a ∈ Finset.univ.filter (fun a : Fin k_n → Fq ↦ a ∈ badA),
      ∑ b : Fin k_n → Fq, Dab a b ≤ (badA.card : ℝ) * Ca :=
    (Finset.sum_le_sum fun a _ ↦ hinner_le a).trans (by
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul])
  have hgood_a_sum : ∀ a ∈ Finset.univ.filter (fun a : Fin k_n → Fq ↦ a ∉ badA),
      ∑ b : Fin k_n → Fq, Dab a b ≤
        Ca * (((d : ℝ) ^ 4) / (q : ℝ) + 10 * (d : ℝ) ^ 2 / Real.sqrt (q : ℝ)) := fun a ha ↦ by
    have hmul := mul_le_mul_of_nonneg_left (hgood_a_avg a (Finset.mem_filter.mp ha).2) hcard_a.le
    rwa [← mul_assoc, mul_one_div_cancel hcard_a.ne', one_mul] at hmul
  have ha2 : ∑ a ∈ Finset.univ.filter (fun a : Fin k_n → Fq ↦ a ∉ badA),
      ∑ b : Fin k_n → Fq, Dab a b ≤
      Ca * (Ca * (((d : ℝ) ^ 4) / (q : ℝ) + 10 * (d : ℝ) ^ 2 / Real.sqrt (q : ℝ))) := by
    refine (Finset.sum_le_sum hgood_a_sum).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcle : ((Finset.univ.filter fun a : Fin k_n → Fq ↦ a ∉ badA).card : ℝ) ≤ Ca := by
      dsimp only [Ca]; exact_mod_cast Finset.card_le_univ _
    gcongr
  have hstepA := mul_le_mul_of_nonneg_left (add_le_add ha1 ha2)
    (show 0 ≤ 1 / (Ca * Ca) by positivity)
  have hcombA : (1 / (Ca * Ca)) * ((badA.card : ℝ) * Ca +
      Ca * (Ca * (((d : ℝ) ^ 4) / (q : ℝ) + 10 * (d : ℝ) ^ 2 / Real.sqrt (q : ℝ)))) =
      (badA.card : ℝ) / Ca + ((d : ℝ) ^ 4) / (q : ℝ) +
        10 * (d : ℝ) ^ 2 / Real.sqrt (q : ℝ) := by field_simp [hcard_a.ne']; ring
  linarith

/-! ### 5. Main Equidistribution Theorem (`lem:equidistributed`, `main.tex:244-246`) -/

/-- Explicit-constant form of Lemma 2.4 (`lem:equidistributed`, `main.tex:244-246`) with `C = 100`,
valid in arbitrary characteristic and for every dimension `n`. -/
theorem lem_equidistributed_explicit {Fq : Type*} [Field Fq] [Fintype Fq] {n : ℕ}
    (f : MvPolynomial (Fin n) Fq) (hf : IsIndecomposable f) :
    dist ((Cslib.Probability.PMF.uniformOfFintype (Fin n → Fq)).map
        (fun x ↦ MvPolynomial.eval x f))
      (Cslib.Probability.PMF.uniformOfFintype Fq) ≤
      100 * (f.totalDegree : ℝ) ^ 2 / Real.sqrt (Fintype.card Fq : ℝ) := by
  classical
  set q : ℕ := Fintype.card Fq
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hq_pos
  have hsqrt_sq : Real.sqrt (q : ℝ) ^ 2 = (q : ℝ) := Real.sq_sqrt hq_pos.le
  -- Handle `n = 0`, `n = 1`, `n = 2`, and `n = m + 3`.
  match n with
  | 0 =>
    have h0 : f.totalDegree = 0 := by
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m _ ↦ ?_)
      have hm : m = 0 := Finsupp.ext fun i ↦ Fin.elim0 i
      rw [hm]; simp
    have := hf.1; omega
  | 1 =>
    -- Every indecomposable univariate polynomial has degree `1`, hence defines a bijection on `Fq`.
    let p : Polynomial Fq := MvPolynomial.aeval (fun _ : Fin 1 ↦ (Polynomial.X : Polynomial Fq)) f
    have hp_aeval_all : ∀ f' : MvPolynomial (Fin 1) Fq,
        Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 1) Fq)
          (MvPolynomial.aeval (fun _ : Fin 1 ↦ (Polynomial.X : Polynomial Fq)) f') = f' :=
      fun f' ↦ by
      induction f' using MvPolynomial.induction_on with
      | C r => simp
      | add a b ha hb => rw [map_add, map_add, ha, hb]
      | mul_X a j ha => fin_cases j; rw [map_mul, map_mul, ha]; simp
    have hp_aeval : Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 1) Fq) p = f :=
      hp_aeval_all f
    have hp_deg1 : p.natDegree = 1 := by
      have hlt2 : p.natDegree < 2 := by
        by_contra hge2; exact hf.2 ⟨MvPolynomial.X 0, p, by omega, hp_aeval.symm⟩
      have hpos : 1 ≤ p.natDegree := by
        by_contra h0
        have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
        have hfC : f = MvPolynomial.C (p.coeff 0) := by
          conv_lhs => rw [← hp_aeval, hpC]
          rw [Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
        have := hf.1; rw [hfC, MvPolynomial.totalDegree_C] at this; omega
      omega
    have hp_lin : p = Polynomial.C (p.coeff 1) * Polynomial.X + Polynomial.C (p.coeff 0) := by
      ext k; rcases k with _ | _ | k
      · simp
      · simp
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
    have hc1_ne : p.coeff 1 ≠ 0 := by
      intro h0
      have := Polynomial.leadingCoeff_ne_zero.mpr (show p ≠ 0 from fun hp0 ↦ by
        rw [hp0, Polynomial.natDegree_zero] at hp_deg1; omega)
      rw [Polynomial.leadingCoeff, hp_deg1] at this; exact this h0
    have hf_eval : ∀ x : Fin 1 → Fq, MvPolynomial.eval x f = p.coeff 1 * x 0 + p.coeff 0 :=
      fun x ↦ by rw [← hp_aeval, hp_lin]; simp
    let e : (Fin 1 → Fq) ≃ Fq :=
      { toFun := fun x ↦ p.coeff 1 * x 0 + p.coeff 0
        invFun := fun y _ ↦ (p.coeff 1)⁻¹ * (y - p.coeff 0)
        left_inv := fun x ↦ by ext i; fin_cases i; simp [← mul_assoc, inv_mul_cancel₀ hc1_ne]
        right_inv := fun y ↦ by simp [← mul_assoc, mul_inv_cancel₀ hc1_ne] }
    have hmap_eq : (Cslib.Probability.PMF.uniformOfFintype (Fin 1 → Fq)).map
        (fun x ↦ MvPolynomial.eval x f) = Cslib.Probability.PMF.uniformOfFintype Fq := by
      rw [show (fun x : Fin 1 → Fq ↦ MvPolynomial.eval x f) = fun x ↦ id (e x) from
        funext hf_eval, map_uniformOfFintype_comp_equiv e id, PMF.map_id]
    rw [hmap_eq, dist_self]; positivity
  | 2 =>
    calc dist ((Cslib.Probability.PMF.uniformOfFintype (Fin 2 → Fq)).map
            (fun x ↦ MvPolynomial.eval x f))
          (Cslib.Probability.PMF.uniformOfFintype Fq)
        ≤ 10 * (f.totalDegree : ℝ) ^ 2 / Real.sqrt (q : ℝ) := lem_equidistributed_fin2 f hf
      _ ≤ 100 * (f.totalDegree : ℝ) ^ 2 / Real.sqrt (q : ℝ) := by
          have : (0 : ℝ) ≤ (f.totalDegree : ℝ) ^ 2 / Real.sqrt (q : ℝ) := by positivity
          rw [mul_div_assoc, mul_div_assoc]; linarith
  | m + 3 =>
    set d := f.totalDegree; have hd1 : 1 ≤ d := hf.1
    have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    -- General dimension `n = (m + 2) + 1 ≥ 3`: all-characteristic random plane slicing.
    by_cases hsmall : Real.sqrt (q : ℝ) ≤ 100 * (d : ℝ) ^ 2
    · calc dist ((Cslib.Probability.PMF.uniformOfFintype (Fin (m + 3) → Fq)).map
              (fun x ↦ MvPolynomial.eval x f))
            (Cslib.Probability.PMF.uniformOfFintype Fq)
          ≤ 1 := dist_pmf_le_one _ _
        _ ≤ 100 * (d : ℝ) ^ 2 / Real.sqrt (q : ℝ) := (one_le_div hsqrt_pos).mpr hsmall
    push Not at hsmall
    let k_n := m + 2
    let α := (Fin (k_n + 1) → Fq) × (Fin k_n → Fq) × (Fin k_n → Fq)
    let sliceEval : α → (Fin 2 → Fq) → Fq := fun ⟨x₀, a, b⟩ uv ↦
      MvPolynomial.eval (fun j : Fin (k_n + 1) ↦
        x₀ j + Fin.lastCases (uv 1) (fun i ↦ b i * uv 0 + a i * uv 1) j) f
    -- The marginal over `(α, uv)` has the EXACT same distribution as `f(U_{Fq^{k_n+1}})`!
    have hmarg : (Cslib.Probability.PMF.uniformOfFintype (α × (Fin 2 → Fq))).map
        (fun p ↦ sliceEval p.1 p.2) =
        (Cslib.Probability.PMF.uniformOfFintype (Fin (k_n + 1) → Fq)).map
          (fun x ↦ MvPolynomial.eval x f) := by
      let swapE : α × (Fin 2 → Fq) ≃
          ((Fin k_n → Fq) × (Fin k_n → Fq) × (Fin 2 → Fq)) × (Fin (k_n + 1) → Fq) :=
        { toFun := fun ⟨⟨x₀, a, b⟩, uv⟩ ↦ ⟨⟨a, b, uv⟩, fun j ↦
            x₀ j + Fin.lastCases (uv 1) (fun i ↦ b i * uv 0 + a i * uv 1) j⟩
          invFun := fun ⟨⟨a, b, uv⟩, x⟩ ↦ ⟨⟨fun j ↦
            x j - Fin.lastCases (uv 1) (fun i ↦ b i * uv 0 + a i * uv 1) j, a, b⟩, uv⟩
          left_inv := fun ⟨⟨x₀, a, b⟩, uv⟩ ↦
            Prod.ext (Prod.ext (funext fun j ↦ by ring) rfl) rfl
          right_inv := fun ⟨⟨a, b, uv⟩, x⟩ ↦
            Prod.ext rfl (funext fun j ↦ by ring) }
      have h1 : (fun p : α × (Fin 2 → Fq) ↦ sliceEval p.1 p.2) =
          fun p ↦ MvPolynomial.eval (swapE p).2 f := rfl
      rw [h1, map_uniformOfFintype_comp_equiv swapE (fun q ↦ MvPolynomial.eval q.2 f)]
      ext c
      rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype, Fintype.sum_prod_type]
      simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs
      · set M_c : ℕ := Fintype.card (Fin k_n → Fq) *
            (Fintype.card (Fin k_n → Fq) * Fintype.card (Fin 2 → Fq))
        have hM_cast : ((Fintype.card (Fin k_n → Fq) : ENNReal) *
            ((Fintype.card (Fin k_n → Fq) : ENNReal) *
              (Fintype.card (Fin 2 → Fq) : ENNReal))) = (M_c : ENNReal) := by
          simp [M_c]
        have hM_ne0 : (M_c : ENNReal) ≠ 0 := by
          exact Nat.cast_ne_zero.mpr (by positivity)
        rw [hM_cast, ENNReal.mul_inv (Or.inl hM_ne0) (Or.inl (ENNReal.natCast_ne_top _)),
          ← mul_assoc, ENNReal.mul_inv_cancel hM_ne0 (ENNReal.natCast_ne_top _), one_mul]
        exact (Cslib.Probability.PMF.uniformOfFintype_apply x).symm
      · simp
    -- Pick a nonzero partial derivative `∂f/∂x_{k₀} ≠ 0` of degree `≤ d`.
    obtain ⟨k₀, hk₀⟩ := exists_pderiv_ne_zero_of_isIndecomposable_finite hf
    have hk₀_deg : (MvPolynomial.pderiv k₀ f).totalDegree ≤ d := by
      refine Finset.sup_le fun s hs ↦ ?_
      have hs_ne : (MvPolynomial.pderiv k₀ f).coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
      rw [MvPolynomial.coeff_pderiv] at hs_ne
      have hsupp : s + Finsupp.single k₀ 1 ∈ f.support :=
        MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hs_ne)
      have hle : (s + Finsupp.single k₀ 1).sum (fun _ e ↦ e) ≤ d :=
        Finset.le_sup (f := fun m : Fin (k_n + 1) →₀ ℕ ↦ m.sum fun _ e ↦ e) hsupp
      have hsum : (s + Finsupp.single k₀ 1).sum (fun _ e ↦ e) = s.sum (fun _ e ↦ e) + 1 := by
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_single_index rfl]
      omega
    -- Good `x₀`: `(∂f/∂x_{k₀})(x₀) ≠ 0`.
    let goodX0 : Finset (Fin (k_n + 1) → Fq) :=
      Finset.univ.filter fun x₀ ↦ MvPolynomial.eval x₀ (MvPolynomial.pderiv k₀ f) ≠ 0
    have hbadX0 : ((Finset.univ.filter fun x₀ : Fin (k_n + 1) → Fq ↦ x₀ ∉ goodX0).card : ℝ) /
        (Fintype.card (Fin (k_n + 1) → Fq) : ℝ) ≤ (d : ℝ) / (q : ℝ) := by
      have hEq : (Finset.univ.filter fun x₀ : Fin (k_n + 1) → Fq ↦ x₀ ∉ goodX0) =
          Finset.univ.filter fun x₀ ↦ MvPolynomial.eval x₀ (MvPolynomial.pderiv k₀ f) = 0 := by
        ext x₀; simp [goodX0]
      rw [hEq]
      exact (schwartz_zippel_fraction hk₀).trans (by gcongr)
    -- Average statistical distance over `p = (x₀, a, b) ∈ α` via `dist_prod_map_le`!
    rw [← hmarg]
    refine (dist_prod_map_le sliceEval (Cslib.Probability.PMF.uniformOfFintype Fq)).trans ?_
    let D : α → ℝ := fun p ↦
      dist ((Cslib.Probability.PMF.uniformOfFintype (Fin 2 → Fq)).map (sliceEval p))
        (Cslib.Probability.PMF.uniformOfFintype Fq)
    change (1 / (Fintype.card α : ℝ)) * ∑ p : α, D p ≤ _
    set Ca : ℝ := (Fintype.card (Fin k_n → Fq) : ℝ)
    set Cx : ℝ := (Fintype.card (Fin (k_n + 1) → Fq) : ℝ)
    have hcard_x0 : (0 : ℝ) < Cx := Nat.cast_pos.mpr Fintype.card_pos
    have hcard_a : (0 : ℝ) < Ca := Nat.cast_pos.mpr Fintype.card_pos
    have hcard_α : (Fintype.card α : ℝ) = Cx * (Ca * Ca) := by
      dsimp [α, Cx, Ca]; rw [Fintype.card_prod, Fintype.card_prod]; push_cast; ring
    have hsum_α : ∑ p : α, D p =
        ∑ x₀ : Fin (k_n + 1) → Fq, ∑ a : Fin k_n → Fq, ∑ b : Fin k_n → Fq, D (x₀, a, b) := by
      dsimp [α]; rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _
    rw [hcard_α, hsum_α, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x₀ : Fin (k_n + 1) → Fq ↦ x₀ ∈ goodX0)]
    have hx_good_pt : ∀ x₀ ∈ Finset.univ.filter (fun x₀ : Fin (k_n + 1) → Fq ↦ x₀ ∈ goodX0),
        ∑ a : Fin k_n → Fq, ∑ b : Fin k_n → Fq, D (x₀, a, b) ≤
          (Ca * Ca) * (((d + 1 : ℕ) : ℝ) / (q : ℝ) + ((d : ℝ) ^ 4) / (q : ℝ) +
            10 * (d : ℝ) ^ 2 / Real.sqrt (q : ℝ)) := by
      intro x₀ hx₀
      have hpos2 : (0 : ℝ) < Ca * Ca := mul_pos hcard_a hcard_a
      have havg := avg_shear_restrictLine_dist_le f hf x₀ k₀
        (Finset.mem_filter.mp (Finset.mem_filter.mp hx₀).2).2
      have hmul := mul_le_mul_of_nonneg_left havg hpos2.le
      rwa [← mul_assoc, mul_one_div_cancel hpos2.ne', one_mul] at hmul
    have hx_good : ∑ x₀ ∈ Finset.univ.filter (fun x₀ : Fin (k_n + 1) → Fq ↦ x₀ ∈ goodX0),
        ∑ a : Fin k_n → Fq, ∑ b : Fin k_n → Fq, D (x₀, a, b) ≤
        Cx * ((Ca * Ca) * (((d + 1 : ℕ) : ℝ) / (q : ℝ) + ((d : ℝ) ^ 4) / (q : ℝ) +
          10 * (d : ℝ) ^ 2 / Real.sqrt (q : ℝ))) := by
      refine (Finset.sum_le_sum hx_good_pt).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcle : ((Finset.univ.filter fun x₀ : Fin (k_n + 1) → Fq ↦ x₀ ∈ goodX0).card : ℝ) ≤
          Cx := by dsimp only [Cx]; exact_mod_cast Finset.card_le_univ _
      gcongr
    have hx_bad_pt : ∀ x₀ : Fin (k_n + 1) → Fq,
        ∑ a : Fin k_n → Fq, ∑ b : Fin k_n → Fq, D (x₀, a, b) ≤ Ca * Ca := fun x₀ ↦
      (Finset.sum_le_sum fun a _ ↦
        (Finset.sum_le_sum fun _ _ ↦ dist_pmf_le_one _ _).trans (by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one])).trans (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
    have hx_bad : ∑ x₀ ∈ Finset.univ.filter (fun x₀ : Fin (k_n + 1) → Fq ↦ x₀ ∉ goodX0),
        ∑ a : Fin k_n → Fq, ∑ b : Fin k_n → Fq, D (x₀, a, b) ≤
        ((Finset.univ.filter fun x₀ : Fin (k_n + 1) → Fq ↦ x₀ ∉ goodX0).card : ℝ) * (Ca * Ca) :=
      (Finset.sum_le_sum fun x₀ _ ↦ hx_bad_pt x₀).trans (by rw [Finset.sum_const, nsmul_eq_mul])
    have hstepX := mul_le_mul_of_nonneg_left (add_le_add hx_good hx_bad)
      (show 0 ≤ 1 / (Cx * (Ca * Ca)) by positivity)
    have hcombX : (1 / (Cx * (Ca * Ca))) * (Cx * ((Ca * Ca) * (((d + 1 : ℕ) : ℝ) / (q : ℝ) +
          ((d : ℝ) ^ 4) / (q : ℝ) + 10 * (d : ℝ) ^ 2 / Real.sqrt (q : ℝ))) +
          ((Finset.univ.filter fun x₀ : Fin (k_n + 1) → Fq ↦ x₀ ∉ goodX0).card : ℝ) * (Ca * Ca)) =
        ((d + 1 : ℕ) : ℝ) / (q : ℝ) + ((d : ℝ) ^ 4) / (q : ℝ) +
          10 * (d : ℝ) ^ 2 / Real.sqrt (q : ℝ) +
          ((Finset.univ.filter fun x₀ : Fin (k_n + 1) → Fq ↦ x₀ ∉ goodX0).card : ℝ) / Cx := by
      field_simp [hcard_x0.ne', hcard_a.ne']
    rw [hcombX] at hstepX
    -- Combine `(d + 1)/q + d^4/q + d/q ≤ 4 d^4 / q ≤ d^2 / √q`.
    have hd_le_d4 : (d : ℝ) ≤ (d : ℝ) ^ 4 := by
      exact_mod_cast Nat.le_self_pow (by decide : 4 ≠ 0) d
    have h3d4_le : ((d + 1 : ℕ) : ℝ) / (q : ℝ) + (d : ℝ) ^ 4 / (q : ℝ) + (d : ℝ) / (q : ℝ) ≤
        (d : ℝ) ^ 2 / Real.sqrt (q : ℝ) := by
      have hnum : ((d + 1 : ℕ) : ℝ) + (d : ℝ) ^ 4 + (d : ℝ) ≤ 4 * (d : ℝ) ^ 4 := by
        push_cast; nlinarith
      calc ((d + 1 : ℕ) : ℝ) / (q : ℝ) + (d : ℝ) ^ 4 / (q : ℝ) + (d : ℝ) / (q : ℝ)
          = (((d + 1 : ℕ) : ℝ) + (d : ℝ) ^ 4 + (d : ℝ)) / (q : ℝ) := by ring
        _ ≤ 4 * (d : ℝ) ^ 4 / (q : ℝ) := by gcongr
        _ ≤ (d : ℝ) ^ 2 / Real.sqrt (q : ℝ) := by
            rw [div_le_div_iff₀ hq_pos hsqrt_pos]
            have h4 : 4 * (d : ℝ) ^ 2 ≤ Real.sqrt (q : ℝ) := by linarith
            calc 4 * (d : ℝ) ^ 4 * Real.sqrt (q : ℝ)
                = ((d : ℝ) ^ 2 * Real.sqrt (q : ℝ)) * (4 * (d : ℝ) ^ 2) := by ring
              _ ≤ ((d : ℝ) ^ 2 * Real.sqrt (q : ℝ)) * Real.sqrt (q : ℝ) := by gcongr
              _ = (d : ℝ) ^ 2 * (q : ℝ) := by rw [mul_assoc, Real.mul_self_sqrt hq_pos.le]
    have h10 : 10 * (d : ℝ) ^ 2 / Real.sqrt (q : ℝ) + (d : ℝ) ^ 2 / Real.sqrt (q : ℝ) ≤
        100 * (d : ℝ) ^ 2 / Real.sqrt (q : ℝ) := by
      have hpos_d2 : (0 : ℝ) ≤ (d : ℝ) ^ 2 / Real.sqrt (q : ℝ) := by positivity
      rw [mul_div_assoc, mul_div_assoc]; linarith
    linarith

/-- Lemma 2.4 (`lem:equidistributed`, `main.tex:244-246`): there exists an absolute constant
$C > 0$ such that for any finite field $\mathbb{F}_q$ and any indecomposable polynomial
$f \in \mathbb{F}_q[x_1, \dots, x_n]$ of total degree $d$, the output distribution
$f(\mathbf{U}_{\mathbb{F}_q^n})$ is $(C d^2 / \sqrt{q})$-close to $\mathbf{U}_{\mathbb{F}_q}$. -/
theorem lem_equidistributed :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Fq : Type*} [Field Fq] [Fintype Fq] {n : ℕ} (f : MvPolynomial (Fin n) Fq),
        IsIndecomposable f →
        dist ((Cslib.Probability.PMF.uniformOfFintype (Fin n → Fq)).map
            (fun x ↦ MvPolynomial.eval x f))
          (Cslib.Probability.PMF.uniformOfFintype Fq) ≤
          C * (f.totalDegree : ℝ) ^ 2 / Real.sqrt (Fintype.card Fq : ℝ) :=
  ⟨100, by norm_num, fun f hf ↦ lem_equidistributed_explicit f hf⟩

end Papers.arxiv_2402_11915
