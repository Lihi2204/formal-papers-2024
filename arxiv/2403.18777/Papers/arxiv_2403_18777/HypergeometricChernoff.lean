module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Blais, Cameron Seth, "New Graph and
   Hypergraph Container Lemmas with Applications in Property Testing", arXiv:2403.18777,
   https://arxiv.org/abs/2403.18777. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.Hypergeometric.Basic
public import TauCeti.Probability.Distributions.Hypergeometric.Sampling
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hypergeometric Poisson-Binomial Representation and Chernoff Bound

This module proves the two probabilistic tools for the hypergeometric distribution used in
Section 4.5 of Eric Blais and Cameron Seth, *New Graph and Hypergraph Container Lemmas with
Applications in Property Testing* (`arXiv:2403.18777`), unconditionally under standard Lean axioms
on `TauCeti.Probability.hypergeometricMeasure`:

1. **Poisson-binomial representation of the hypergeometric law**: via Rolle's theorem applied to
   `x^(N - K) (x + 1)^K`, the probability-generating function of `hypergeometricMeasure N K n`
   factors as `∏ i : Fin n, ((1 - r i) + r i * w)` with `r i ∈ [0, 1]` and `∑ i, r i = n K / N`.
2. **Lemma `lem:chernoff` (`main.tex:1059-1067`)**: for `ϑ ≥ E[X] = n K / N`,
   `Pr[X ≥ ϑ] ≤ exp (-(ϑ - E[X])^2 / (ϑ + E[X]))`.
3. **Hypergeometric Median Theorem (Neumann 1970, Kaas–Buhrman 1980, `main.tex:1087`)**:
   `Pr[X ≥ ⌊n K / N⌋] ≥ 1 / 2`.

## Main results

* `Papers.arxiv_2403_18777.hypergeometric_poissonBinomial_repr`: exact factorization of the
  hypergeometric PGF into independent Bernoulli parameters `r : Fin n → [0, 1]`.
* `Papers.arxiv_2403_18777.hypergeometric_chernoff_upper` (`lem:chernoff`): hypergeometric
  upper-tail Chernoff bound on `TauCeti.Probability.hypergeometricMeasure`.
* `Papers.arxiv_2403_18777.hypergeometric_median_ge_half`: the hypergeometric distribution
  places probability at least `1 / 2` on `{k | ⌊n K / N⌋ ≤ k}`.
* `Papers.arxiv_2403_18777.powersetCard_inter_chernoff_upper`,
  `Papers.arxiv_2403_18777.powersetCard_inter_median_ge_half`: direct `Finset.powersetCard`
  counting corollaries for uniformly sampled subsets without replacement.

## References

* Eric Blais and Cameron Seth, *New Graph and Hypergraph Container Lemmas with Applications in
  Property Testing*, `arXiv:2403.18777`, 2024, Section 4.5.
* R. Kaas and J. M. Buhrman, *Mean, median and mode in binomial distributions*, Statistica
  Neerlandica 34(1), 1980, pp. 13–18.
* P. Neumann, *Über den Median der Binomial- und Poissonverteilung*, Wissenschaftliche
  Zeitschrift der Technischen Universität Dresden 19, 1970, pp. 29–33.
-/

public section

namespace Papers.arxiv_2403_18777

open Finset MeasureTheory ProbabilityTheory Polynomial TauCeti.Probability

/-! ### 1. Rolle's Theorem and Real-Rootedness of Hypergeometric Polynomials -/

section RealRootedness

/-- A nonzero real polynomial whose roots (counted with multiplicity) all lie in `[-1, 0]` and
whose root count equals its degree. -/
private def AllRootsInIcc (p : ℝ[X]) : Prop :=
  p ≠ 0 ∧ p.roots.card = p.natDegree ∧ ∀ r ∈ p.roots, r ∈ Set.Icc (-1 : ℝ) 0

private lemma multiset_sum_count_eq_card {α : Type*} [DecidableEq α] (s : Multiset α) :
    ∑ a ∈ s.toFinset, s.count a = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
      rw [Multiset.toFinset_cons, Multiset.card_cons]
      by_cases hx : x ∈ s.toFinset
      · rw [Finset.insert_eq_of_mem hx, ← ih, ← Finset.add_sum_erase _ _ hx,
          ← Finset.add_sum_erase _ _ hx]
        have h1 : Multiset.count x (x ::ₘ s) = Multiset.count x s + 1 :=
          Multiset.count_cons_self x s
        have h2 : ∑ a ∈ s.toFinset.erase x, Multiset.count a (x ::ₘ s) =
            ∑ a ∈ s.toFinset.erase x, Multiset.count a s :=
          Finset.sum_congr rfl fun a ha =>
            Multiset.count_cons_of_ne (Finset.ne_of_mem_erase ha) s
        rw [h1, h2]; omega
      · rw [Finset.sum_insert hx]
        have h1 : Multiset.count x (x ::ₘ s) = 1 := by
          rw [Multiset.count_cons_self,
            Multiset.count_eq_zero.mpr (fun h => hx (Multiset.mem_toFinset.mpr h))]
        have h2 : ∑ a ∈ s.toFinset, Multiset.count a (x ::ₘ s) =
            ∑ a ∈ s.toFinset, Multiset.count a s :=
          Finset.sum_congr rfl fun a ha =>
            Multiset.count_cons_of_ne (fun h => by subst h; exact hx ha) s
        rw [h1, h2, ih]; omega

private lemma list_prod_eq_fin_prod (l : List ℝ) :
    l.prod = ∏ i : Fin l.length, l[i.val] := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      rw [List.prod_cons, ih]
      symm
      exact Fin.prod_univ_succ (fun i : Fin (xs.length + 1) => (x :: xs)[i.val])

private lemma hasDerivAt_prod_linear :
    ∀ {n : ℕ} (r : Fin n → ℝ),
      HasDerivAt (fun w : ℝ => ∏ i : Fin n, ((1 - r i) + r i * w)) (∑ i : Fin n, r i) 1 := by
  intro n
  induction n with
  | zero =>
      intro r
      simpa using hasDerivAt_const (1 : ℝ) (1 : ℝ)
  | succ n ih =>
      intro r
      have hfun : (fun w : ℝ => ∏ i : Fin (n + 1), ((1 - r i) + r i * w)) =
          (fun w : ℝ => ((1 - r 0) + r 0 * w) *
            ∏ i : Fin n, ((1 - r i.succ) + r i.succ * w)) := by
        funext w; exact Fin.prod_univ_succ _
      rw [hfun, Fin.sum_univ_succ]
      have h0 : HasDerivAt (fun w : ℝ => (1 - r 0) + r 0 * w) (r 0) 1 := by
        simpa using ((hasDerivAt_id (1 : ℝ)).const_mul (r 0)).const_add (1 - r 0)
      have htail := ih (fun i => r i.succ)
      have hmul := h0.mul htail
      have hval0 : (1 - r 0) + r 0 * 1 = 1 := by ring
      have hval1 : (∏ i : Fin n, ((1 - r i.succ) + r i.succ * 1)) = 1 := by
        refine Finset.prod_eq_one fun i _ => by ring
      rw [hval0, hval1, mul_one, one_mul] at hmul
      exact hmul

private lemma le_rootMultiplicity_derivative (p : ℝ[X]) (a : ℝ) (hp' : p.derivative ≠ 0) :
    p.rootMultiplicity a - 1 ≤ p.derivative.rootMultiplicity a := by
  cases hm : p.rootMultiplicity a with
  | zero => exact Nat.zero_le _
  | succ k =>
      have hp0 : p ≠ 0 := by
        intro h; rw [h] at hp'; simp at hp'
      have hdvd : (X - C a) ^ (k + 1) ∣ p :=
        (Polynomial.le_rootMultiplicity_iff hp0).mp hm.ge
      rcases hdvd with ⟨q, hq⟩
      rw [Nat.add_sub_cancel, Polynomial.le_rootMultiplicity_iff hp']
      have hderiv : p.derivative =
          (X - C a) ^ k * (C ((k + 1 : ℕ) : ℝ) * q + (X - C a) * q.derivative) := by
        rw [hq, Polynomial.derivative_mul, Polynomial.derivative_pow,
          Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
          mul_one]
        simp only [Nat.add_sub_cancel, Polynomial.C_eq_natCast]
        ring
      exact ⟨C ((k + 1 : ℕ) : ℝ) * q + (X - C a) * q.derivative, hderiv⟩

/-- Rolle's theorem for polynomials: differentiating preserves `AllRootsInIcc` and drops the
degree by `1`. -/
private lemma allRootsInIcc_derivative {p : ℝ[X]} (hp : AllRootsInIcc p) (hdeg : 1 ≤ p.natDegree) :
    AllRootsInIcc p.derivative ∧ p.derivative.natDegree = p.natDegree - 1 := by
  classical
  rcases hp with ⟨hp0, hcard, hmem⟩
  have hdeg' : p.derivative.natDegree = p.natDegree - 1 := Polynomial.natDegree_derivative p
  have hp'0 : p.derivative ≠ 0 := by
    intro h0
    have hcoeff : p.derivative.coeff (p.natDegree - 1) =
        p.coeff p.natDegree * (p.natDegree : ℝ) := by
      have h := Polynomial.coeff_derivative p (p.natDegree - 1)
      have hadd : p.natDegree - 1 + 1 = p.natDegree := by omega
      have haddR : ((p.natDegree - 1 : ℕ) : ℝ) + 1 = (p.natDegree : ℝ) := by exact_mod_cast hadd
      rwa [hadd, haddR] at h
    rw [h0, Polynomial.coeff_zero] at hcoeff
    have hlc : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
    have hdn : (p.natDegree : ℝ) ≠ 0 := by exact_mod_cast (show p.natDegree ≠ 0 by omega)
    exact mul_ne_zero hlc hdn hcoeff.symm
  -- List distinct roots of `p` in strictly increasing order
  set S : Finset ℝ := p.roots.toFinset
  set L : List ℝ := S.sort (· ≤ ·)
  have hL_len : L.length = #S := Finset.length_sort (· ≤ ·)
  have hL_mem : ∀ x, x ∈ L ↔ x ∈ S := fun x => Finset.mem_sort (· ≤ ·)
  have hL_sorted : L.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hle : L[i]'hi ≤ L[j]'hj :=
      List.pairwise_iff_getElem.mp (Finset.pairwise_sort S (· ≤ ·)) i j hi hj hij
    have hne : L[i]'hi ≠ L[j]'hj :=
      List.pairwise_iff_getElem.mp (Finset.sort_nodup S (· ≤ ·)) i j hi hj hij
    exact lt_of_le_of_ne hle hne
  have hS_pos : 0 < #S := by
    have hne : p.roots ≠ 0 := by
      intro h0
      rw [h0, Multiset.card_zero] at hcard
      omega
    obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero hne
    exact Finset.card_pos.mpr ⟨r, Multiset.mem_toFinset.mpr hr⟩
  have hS_sum : ∑ a ∈ S, p.rootMultiplicity a = p.natDegree := by
    rw [← hcard]
    have hsum : ∑ a ∈ p.roots.toFinset, p.roots.count a = p.roots.card :=
      multiset_sum_count_eq_card p.roots
    simpa [S, Polynomial.count_roots] using hsum
  -- Apply Rolle's theorem between each consecutive pair `(L[i], L[i+1])`
  have hrolle : ∀ i : ℕ, (hi : i + 1 < L.length) →
      ∃ c ∈ Set.Ioo (L[i]'(by omega)) (L[i + 1]'hi), p.derivative.IsRoot c := by
    intro i hi
    have hlt : L[i]'(by omega) < L[i + 1]'hi :=
      List.pairwise_iff_getElem.mp hL_sorted i (i + 1) (by omega) hi (Nat.lt_succ_self i)
    have hli : p.eval (L[i]'(by omega)) = 0 := by
      have hmemL : L[i]'(by omega) ∈ S := (hL_mem _).mp (List.getElem_mem _)
      exact (Polynomial.mem_roots hp0).mp (Multiset.mem_toFinset.mp hmemL)
    have hli1 : p.eval (L[i + 1]'hi) = 0 := by
      have hmemL : L[i + 1]'hi ∈ S := (hL_mem _).mp (List.getElem_mem _)
      exact (Polynomial.mem_roots hp0).mp (Multiset.mem_toFinset.mp hmemL)
    obtain ⟨c, hc, hderiv0⟩ :=
      exists_deriv_eq_zero hlt p.continuous.continuousOn (hli.trans hli1.symm)
    refine ⟨c, hc, ?_⟩
    rw [Polynomial.IsRoot, ← (p.hasDerivAt c).deriv]
    exact hderiv0
  let cfn : ℕ → ℝ := fun i =>
    if hi : i + 1 < L.length then (hrolle i hi).choose else 0
  have hcfn_spec : ∀ i (hi : i + 1 < L.length),
      cfn i ∈ Set.Ioo (L[i]'(by omega)) (L[i + 1]'hi) ∧ p.derivative.IsRoot (cfn i) := by
    intro i hi
    simp only [cfn, hi, ↓reduceDIte]
    exact (hrolle i hi).choose_spec
  let T : Finset ℝ := (Finset.range (L.length - 1)).image cfn
  have hT_inj : Set.InjOn cfn ((Finset.range (L.length - 1)) : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.mem_coe, Finset.mem_range] at hi hj
    have hi' : i + 1 < L.length := by omega
    have hj' : j + 1 < L.length := by omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hc1 := (hcfn_spec i hi').1.2
      have hc2 := (hcfn_spec j hj').1.1
      have hle : L[i + 1]'hi' ≤ L[j]'(by omega) := by
        by_cases heq : i + 1 = j
        · subst heq; exact le_rfl
        · exact (List.pairwise_iff_getElem.mp hL_sorted (i + 1) j hi' (by omega) (by omega)).le
      linarith
    · have hc1 := (hcfn_spec j hj').1.2
      have hc2 := (hcfn_spec i hi').1.1
      have hle : L[j + 1]'hj' ≤ L[i]'(by omega) := by
        by_cases heq : j + 1 = i
        · subst heq; exact le_rfl
        · exact (List.pairwise_iff_getElem.mp hL_sorted (j + 1) i hj' (by omega) (by omega)).le
      linarith
  have hT_card : #T = #S - 1 := by
    rw [Finset.card_image_of_injOn hT_inj, Finset.card_range, hL_len]
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro a haS haT
    rcases Finset.mem_image.mp haT with ⟨i, hi, rfl⟩
    have hi' : i + 1 < L.length := by
      have := Finset.mem_range.mp hi; omega
    have hci := (hcfn_spec i hi').1
    obtain ⟨k, hk, hLk⟩ := List.getElem_of_mem ((hL_mem (cfn i)).mpr haS)
    have hlt_or : k ≤ i ∨ i + 1 ≤ k := by omega
    rcases hlt_or with hki | hik
    · have hle : L[k]'hk ≤ L[i]'(by omega) := by
        by_cases heq : k = i
        · subst heq; exact le_rfl
        · exact (List.pairwise_iff_getElem.mp hL_sorted k i hk (by omega) (by omega)).le
      linarith [hci.1, hLk]
    · have hle : L[i + 1]'hi' ≤ L[k]'hk := by
        by_cases heq : i + 1 = k
        · subst heq; exact le_rfl
        · exact (List.pairwise_iff_getElem.mp hL_sorted (i + 1) k hi' hk (by omega)).le
      linarith [hci.2, hLk]
  have hT_icc : ∀ c ∈ T, c ∈ Set.Icc (-1 : ℝ) 0 := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨i, hi, rfl⟩
    have hi' : i + 1 < L.length := by have := Finset.mem_range.mp hi; omega
    have hci := (hcfn_spec i hi').1
    have h1 := hmem (L[i]'(by omega))
      (Multiset.mem_toFinset.mp ((hL_mem _).mp (List.getElem_mem _)))
    have h2 := hmem (L[i + 1]'hi')
      (Multiset.mem_toFinset.mp ((hL_mem _).mp (List.getElem_mem _)))
    exact ⟨h1.1.trans hci.1.le, hci.2.le.trans h2.2⟩
  have hT_mult : ∀ c ∈ T, 1 ≤ p.derivative.rootMultiplicity c := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨i, hi, rfl⟩
    have hi' : i + 1 < L.length := by have := Finset.mem_range.mp hi; omega
    exact Nat.succ_le_of_lt ((Polynomial.rootMultiplicity_pos hp'0).mpr (hcfn_spec i hi').2)
  set R := S ∪ T
  have hR_sum_ge : p.derivative.natDegree ≤ ∑ r ∈ R, p.derivative.rootMultiplicity r := by
    rw [Finset.sum_union hdisj, hdeg']
    have h1 : p.natDegree - #S ≤ ∑ a ∈ S, p.derivative.rootMultiplicity a := by
      have hle : ∑ a ∈ S, (p.rootMultiplicity a - 1) ≤
          ∑ a ∈ S, p.derivative.rootMultiplicity a :=
        Finset.sum_le_sum fun a _ => le_rootMultiplicity_derivative p a hp'0
      have hge : ∀ a ∈ S, 1 ≤ p.rootMultiplicity a := fun a ha =>
        Nat.succ_le_of_lt ((Polynomial.rootMultiplicity_pos hp0).mpr
          ((Polynomial.mem_roots hp0).mp (Multiset.mem_toFinset.mp ha)))
      have hsub : (∑ a ∈ S, (p.rootMultiplicity a - 1)) + #S = ∑ a ∈ S, p.rootMultiplicity a := by
        have hcardS : #S = ∑ _a ∈ S, 1 := by simp
        rw [hcardS, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a ha => Nat.sub_add_cancel (hge a ha)
      omega
    have h2 : #S - 1 ≤ ∑ c ∈ T, p.derivative.rootMultiplicity c := by
      calc #S - 1 = #T := hT_card.symm
        _ = ∑ _c ∈ T, 1 := by simp
        _ ≤ ∑ c ∈ T, p.derivative.rootMultiplicity c := Finset.sum_le_sum hT_mult
    omega
  have hR_sum_le : ∑ r ∈ R, p.derivative.rootMultiplicity r ≤ p.derivative.roots.card := by
    have hsub : R ∩ p.derivative.roots.toFinset ⊆ p.derivative.roots.toFinset :=
      Finset.inter_subset_right
    have h1 : ∑ r ∈ R, p.derivative.rootMultiplicity r =
        ∑ r ∈ R ∩ p.derivative.roots.toFinset, p.derivative.roots.count r := by
      rw [← Finset.sum_subset Finset.inter_subset_left]
      · exact Finset.sum_congr rfl fun r _ => (Polynomial.count_roots p.derivative).symm
      · intro r hrR hrnot
        have : r ∉ p.derivative.roots := fun h =>
          hrnot (Finset.mem_inter.mpr ⟨hrR, Multiset.mem_toFinset.mpr h⟩)
        rw [← Polynomial.count_roots, Multiset.count_eq_zero.mpr this]
    rw [h1]
    calc ∑ r ∈ R ∩ p.derivative.roots.toFinset, p.derivative.roots.count r
        ≤ ∑ r ∈ p.derivative.roots.toFinset, p.derivative.roots.count r :=
          Finset.sum_le_sum_of_subset hsub
      _ = p.derivative.roots.card := multiset_sum_count_eq_card p.derivative.roots
  have hcard_le : p.derivative.roots.card ≤ p.derivative.natDegree :=
    Polynomial.card_roots' p.derivative
  have hcard_eq : p.derivative.roots.card = p.derivative.natDegree := by omega
  have hroots_sub : ∀ r ∈ p.derivative.roots, r ∈ Set.Icc (-1 : ℝ) 0 := by
    intro r hr
    by_cases hrR : r ∈ R
    · rcases Finset.mem_union.mp hrR with hrS | hrT
      · exact hmem r (Multiset.mem_toFinset.mp hrS)
      · exact hT_icc r hrT
    · exfalso
      have hr_pos : 1 ≤ p.derivative.roots.count r :=
        Nat.succ_le_of_lt (Multiset.count_pos.mpr hr)
      have hsum_ins :
          ∑ x ∈ insert r (R ∩ p.derivative.roots.toFinset), p.derivative.roots.count x ≤
            p.derivative.roots.card := by
        calc _ ≤ ∑ x ∈ p.derivative.roots.toFinset, p.derivative.roots.count x :=
              Finset.sum_le_sum_of_subset
                (Finset.insert_subset (Multiset.mem_toFinset.mpr hr) Finset.inter_subset_right)
          _ = p.derivative.roots.card := multiset_sum_count_eq_card p.derivative.roots
      have hrnot : r ∉ R ∩ p.derivative.roots.toFinset := fun h =>
        hrR (Finset.mem_inter.mp h).1
      rw [Finset.sum_insert hrnot] at hsum_ins
      have h1 : ∑ x ∈ R, p.derivative.rootMultiplicity x =
          ∑ x ∈ R ∩ p.derivative.roots.toFinset, p.derivative.roots.count x := by
        rw [← Finset.sum_subset Finset.inter_subset_left]
        · exact Finset.sum_congr rfl fun x _ => (Polynomial.count_roots p.derivative).symm
        · intro x hxR hxnot
          have : x ∉ p.derivative.roots := fun h =>
            hxnot (Finset.mem_inter.mpr ⟨hxR, Multiset.mem_toFinset.mpr h⟩)
          rw [← Polynomial.count_roots, Multiset.count_eq_zero.mpr this]
      omega
  exact ⟨⟨hp'0, hcard_eq, hroots_sub⟩, hdeg'⟩

private lemma allRootsInIcc_iterate_derivative {p : ℝ[X]} (hp : AllRootsInIcc p) :
    ∀ m : ℕ, m ≤ p.natDegree →
      AllRootsInIcc ((Polynomial.derivative^[m]) p) ∧
      ((Polynomial.derivative^[m]) p).natDegree = p.natDegree - m := by
  intro m
  induction m with
  | zero => intro _; exact ⟨hp, by simp⟩
  | succ m ih =>
      intro hm
      have ⟨h1, hd1⟩ := ih (by omega)
      have hd_pos : 1 ≤ ((Polynomial.derivative^[m]) p).natDegree := by omega
      rw [Function.iterate_succ_apply']
      have ⟨h2, hd2⟩ := allRootsInIcc_derivative h1 hd_pos
      exact ⟨h2, by omega⟩

private lemma leadingCoeff_derivative_of_pos (p : ℝ[X]) (hp : 1 ≤ p.natDegree) :
    p.derivative.leadingCoeff = (p.natDegree : ℝ) * p.leadingCoeff := by
  rw [Polynomial.leadingCoeff, Polynomial.natDegree_derivative, Polynomial.leadingCoeff]
  have h := Polynomial.coeff_derivative p (p.natDegree - 1)
  have hadd : p.natDegree - 1 + 1 = p.natDegree := by omega
  have haddR : ((p.natDegree - 1 : ℕ) : ℝ) + 1 = (p.natDegree : ℝ) := by exact_mod_cast hadd
  rw [hadd, haddR] at h
  rw [h, mul_comm]

private lemma leadingCoeff_iterate_derivative (p : ℝ[X]) :
    ∀ m : ℕ, m ≤ p.natDegree →
      ((Polynomial.derivative^[m]) p).leadingCoeff =
        (p.natDegree.descFactorial m : ℝ) * p.leadingCoeff := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have hdeg : ((Polynomial.derivative^[m]) p).natDegree = p.natDegree - m := by
        clear h1 ih
        induction m with
        | zero => simp
        | succ k ihk =>
            rw [Function.iterate_succ_apply', Polynomial.natDegree_derivative, ihk (by omega)]
            omega
      rw [Function.iterate_succ_apply', leadingCoeff_derivative_of_pos _ (by omega), hdeg, h1,
        Nat.descFactorial_succ, Nat.cast_mul]
      ring

/-- Leibniz's rule for iterated polynomial derivatives. -/
private lemma iterate_derivative_mul (f g : ℝ[X]) :
    ∀ m : ℕ,
      (Polynomial.derivative^[m]) (f * g) =
        ∑ j ∈ Finset.range (m + 1),
          (m.choose j : ℝ[X]) * ((Polynomial.derivative^[j]) f) *
            ((Polynomial.derivative^[m - j]) g) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Function.iterate_succ_apply', ih, map_sum]
      have hterm : ∀ j ∈ Finset.range (m + 1),
          Polynomial.derivative ((m.choose j : ℝ[X]) * ((Polynomial.derivative^[j]) f) *
            ((Polynomial.derivative^[m - j]) g)) =
          (m.choose j : ℝ[X]) * ((Polynomial.derivative^[j + 1]) f) *
            ((Polynomial.derivative^[m - j]) g) +
          (m.choose j : ℝ[X]) * ((Polynomial.derivative^[j]) f) *
            ((Polynomial.derivative^[m - j + 1]) g) := by
        intro j _
        rw [Polynomial.derivative_mul, Polynomial.derivative_mul,
          show Polynomial.derivative (m.choose j : ℝ[X]) = 0 by
            rw [← Polynomial.C_eq_natCast, Polynomial.derivative_C],
          zero_mul, zero_add, Function.iterate_succ_apply', Function.iterate_succ_apply']
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      -- Reindex first sum by `k = j + 1` and combine via Pascal's rule
      have hsum1 :
          ∑ j ∈ Finset.range (m + 1),
            (m.choose j : ℝ[X]) * ((Polynomial.derivative^[j + 1]) f) *
              ((Polynomial.derivative^[m - j]) g) =
          ∑ k ∈ Finset.range (m + 2),
            (if k = 0 then 0 else (m.choose (k - 1) : ℝ[X])) *
              ((Polynomial.derivative^[k]) f) * ((Polynomial.derivative^[m + 1 - k]) g) := by
        symm
        rw [Finset.sum_range_succ']
        simp only [ite_true, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        rw [show m + 1 - (j + 1) = m - j by omega]
      have hsum2 :
          ∑ j ∈ Finset.range (m + 1),
            (m.choose j : ℝ[X]) * ((Polynomial.derivative^[j]) f) *
              ((Polynomial.derivative^[m - j + 1]) g) =
          ∑ k ∈ Finset.range (m + 2),
            (if k = m + 1 then 0 else (m.choose k : ℝ[X])) *
              ((Polynomial.derivative^[k]) f) * ((Polynomial.derivative^[m + 1 - k]) g) := by
        symm
        rw [Finset.sum_range_succ]
        simp only [ite_true, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjlt : j < m + 1 := Finset.mem_range.mp hj
        have hne : j ≠ m + 1 := by omega
        simp only [hne, ↓reduceIte]
        rw [show m + 1 - j = m - j + 1 by omega]
      rw [hsum1, hsum2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hklt : k < m + 2 := Finset.mem_range.mp hk
      cases k with
      | zero => simp
      | succ k =>
          by_cases hkm : k = m
          · subst hkm; simp
          · have h1 : k + 1 ≠ 0 := Nat.succ_ne_zero k
            have h2 : k + 1 ≠ m + 1 := by omega
            simp only [h1, h2, Nat.add_sub_cancel, ↓reduceIte]
            rw [Nat.choose_succ_succ, Nat.cast_add]
            ring

private lemma iterate_derivative_X_add_C_pow (a : ℝ) (d : ℕ) :
    ∀ j : ℕ,
      (Polynomial.derivative^[j]) ((X + C a) ^ d) =
        (d.descFactorial j : ℝ[X]) * (X + C a) ^ (d - j) := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
      rw [Function.iterate_succ_apply', ih, Polynomial.derivative_mul,
        show Polynomial.derivative (d.descFactorial j : ℝ[X]) = 0 by
          rw [← Polynomial.C_eq_natCast, Polynomial.derivative_C],
        zero_mul, zero_add, Polynomial.derivative_pow, Polynomial.derivative_add,
        Polynomial.derivative_X, Polynomial.derivative_C, add_zero, mul_one,
        Nat.descFactorial_succ, Nat.cast_mul, show d - (j + 1) = d - j - 1 by omega,
        Polynomial.C_eq_natCast]
      ring

private lemma allRootsInIcc_X_pow_mul_X_add_one_pow (a b : ℕ) :
    AllRootsInIcc ((X : ℝ[X]) ^ a * (X + 1) ^ b) ∧
    ((X : ℝ[X]) ^ a * (X + 1) ^ b).natDegree = a + b ∧
    ((X : ℝ[X]) ^ a * (X + 1) ^ b).leadingCoeff = 1 := by
  have h1 : (X : ℝ[X]) ≠ 0 := Polynomial.X_ne_zero
  have h2 : (X + 1 : ℝ[X]) ≠ 0 := by
    intro h
    have := congrArg (Polynomial.eval 0) h
    simp at this
  have hp0 : (X : ℝ[X]) ^ a * (X + 1) ^ b ≠ 0 := mul_ne_zero (pow_ne_zero a h1) (pow_ne_zero b h2)
  have hmon1 : ((X : ℝ[X]) ^ a).Monic := Polynomial.monic_X_pow a
  have hmon2 : ((X + 1 : ℝ[X]) ^ b).Monic := (Polynomial.monic_X_add_C 1).pow b
  have hmon : ((X : ℝ[X]) ^ a * (X + 1) ^ b).Monic := hmon1.mul hmon2
  have hdeg : ((X : ℝ[X]) ^ a * (X + 1) ^ b).natDegree = a + b := by
    rw [Polynomial.natDegree_mul (pow_ne_zero a h1) (pow_ne_zero b h2),
      Polynomial.natDegree_X_pow, Polynomial.natDegree_pow,
      show (X + 1 : ℝ[X]) = X + C 1 by simp, Polynomial.natDegree_X_add_C, mul_one]
  have hroots : ((X : ℝ[X]) ^ a * (X + 1) ^ b).roots =
      Multiset.replicate a (0 : ℝ) + Multiset.replicate b (-1 : ℝ) := by
    rw [Polynomial.roots_mul hp0, Polynomial.roots_pow, Polynomial.roots_pow,
      Polynomial.roots_X,
      show (X + 1 : ℝ[X]) = X - C (-1) by simp [sub_eq_add_neg],
      Polynomial.roots_X_sub_C]
    simp [Multiset.nsmul_singleton]
  refine ⟨⟨hp0, ?_, ?_⟩, hdeg, hmon.leadingCoeff⟩
  · rw [hroots, Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate, hdeg]
  · intro r hr
    rw [hroots, Multiset.mem_add] at hr
    rcases hr with hr | hr
    · rw [Multiset.eq_of_mem_replicate hr]; norm_num
    · rw [Multiset.eq_of_mem_replicate hr]; norm_num

/-- **Poisson-Binomial representation of the hypergeometric law**: for any valid parameters
`K ≤ N`, `n ≤ N`, there exist independent Bernoulli success probabilities `r : Fin n → [0, 1]`
whose generating polynomial `∏ i, ((1 - r i) + r i * w)` equals the hypergeometric PGF, and
whose sum equals `(n * K : ℝ) / N` whenever `0 < N`. -/
theorem hypergeometric_poissonBinomial_repr {N K n : ℕ} (hK : K ≤ N) (hn : n ≤ N) :
    ∃ r : Fin n → ℝ,
      (∀ i, 0 ≤ r i ∧ r i ≤ 1) ∧
      (∀ w : ℝ,
        ∑ k ∈ Finset.range (n + 1),
          ((K.choose k : ℝ) * ((N - K).choose (n - k) : ℝ) / (N.choose n : ℝ)) * w ^ k =
          ∏ i : Fin n, ((1 - r i) + r i * w)) ∧
      (0 < N → ∑ i : Fin n, r i = (n * K : ℝ) / (N : ℝ)) := by
  set P : ℝ[X] := (X : ℝ[X]) ^ (N - K) * (X + 1) ^ K
  have ⟨hP_roots, hP_deg, hP_lc⟩ := allRootsInIcc_X_pow_mul_X_add_one_pow (N - K) K
  have hP_degN : P.natDegree = N := by rw [hP_deg]; omega
  set m := N - n
  set G : ℝ[X] := (Polynomial.derivative^[m]) P
  have ⟨hG_roots, hG_deg⟩ := allRootsInIcc_iterate_derivative hP_roots m (by omega)
  have hG_degn : G.natDegree = n := by rw [hG_deg, hP_degN]; omega
  have hG_lc : G.leadingCoeff = ((m.factorial * N.choose n : ℕ) : ℝ) := by
    rw [leadingCoeff_iterate_derivative P m (by omega), hP_degN, hP_lc, mul_one]
    have hnat : N.descFactorial m = m.factorial * N.choose n := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_symm hn]
    exact_mod_cast hnat
  -- Extract negated roots `r : Fin n → [0, 1]`
  set rlist : List ℝ := G.roots.toList
  have hlen : rlist.length = n := by
    rw [Multiset.length_toList, hG_roots.2.1, hG_degn]
  let r : Fin n → ℝ := fun i => -(rlist[i.val]'(by omega))
  have hr_bounds : ∀ i : Fin n, 0 ≤ r i ∧ r i ≤ 1 := by
    intro i
    have hmem : rlist[i.val]'(by omega) ∈ G.roots :=
      Multiset.mem_toList.mp (List.getElem_mem _)
    have hicc := hG_roots.2.2 _ hmem
    dsimp only [r]
    constructor <;> linarith [hicc.1, hicc.2]
  -- Evaluate `G.eval x` via factorization into linear factors
  have hG_fac : ∀ x : ℝ, G.eval x = G.leadingCoeff * ∏ i : Fin n, (x + r i) := by
    intro x
    have hpoly := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hG_roots.2.1
    have hev := congrArg (Polynomial.eval x) hpoly
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
      Multiset.map_map] at hev
    rw [← hev]
    congr 1
    have hms : (G.roots.map ((Polynomial.eval x) ∘ fun a => X - C a)).prod =
        (rlist.map fun a => x - a).prod := by
      have hcoef : G.roots = (rlist : Multiset ℝ) := (Multiset.coe_toList G.roots).symm
      rw [hcoef]
      simp [Multiset.prod_coe]
    rw [hms, list_prod_eq_fin_prod]
    have hlen2 : (rlist.map fun a => x - a).length = n := by simp [hlen]
    refine Finset.prod_bij (fun i _ => ⟨i.val, by omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i _ j _ hij; exact Fin.ext (Fin.mk.inj hij)
    · intro j _; exact ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro i _
      simp only [List.getElem_map, r]
      ring
  -- Evaluate `G.eval x` via Leibniz's rule
  have hG_leib : ∀ x : ℝ,
      G.eval x = (m.factorial : ℝ) *
        ∑ k ∈ Finset.range (n + 1),
          (K.choose k : ℝ) * ((N - K).choose (n - k) : ℝ) * x ^ (n - k) * (x + 1) ^ k := by
    intro x
    have hl := iterate_derivative_mul ((X : ℝ[X]) ^ (N - K)) ((X + 1 : ℝ[X]) ^ K) m
    have hev := congrArg (Polynomial.evalRingHom x) hl
    rw [map_sum] at hev
    simp only [Polynomial.coe_evalRingHom] at hev
    dsimp only [G, P]
    rw [hev]
    have hterm_j : ∀ j ∈ Finset.range (m + 1),
        Polynomial.eval x ((m.choose j : ℝ[X]) *
          ((Polynomial.derivative^[j]) ((X : ℝ[X]) ^ (N - K))) *
          ((Polynomial.derivative^[m - j]) ((X + 1 : ℝ[X]) ^ K))) =
        (m.factorial : ℝ) * (((N - K).choose j : ℝ) * (K.choose (m - j) : ℝ) *
          x ^ (N - K - j) * (x + 1) ^ (K - (m - j))) := by
      intro j hj
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hX : (Polynomial.derivative^[j]) ((X : ℝ[X]) ^ (N - K)) =
          ((N - K).descFactorial j : ℝ[X]) * (X : ℝ[X]) ^ (N - K - j) := by
        simpa using iterate_derivative_X_add_C_pow 0 (N - K) j
      have hX1 : (Polynomial.derivative^[m - j]) ((X + 1 : ℝ[X]) ^ K) =
          (K.descFactorial (m - j) : ℝ[X]) * (X + 1 : ℝ[X]) ^ (K - (m - j)) := by
        simpa using iterate_derivative_X_add_C_pow 1 K (m - j)
      rw [hX, hX1]
      simp only [Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_one]
      have hnat : m.choose j * (N - K).descFactorial j * K.descFactorial (m - j) =
          m.factorial * ((N - K).choose j * K.choose (m - j)) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
        have hcm := Nat.choose_mul_factorial_mul_factorial hjm
        calc m.choose j * (j.factorial * (N - K).choose j) *
              ((m - j).factorial * K.choose (m - j))
            = (m.choose j * j.factorial * (m - j).factorial) *
                ((N - K).choose j * K.choose (m - j)) := by ring
          _ = m.factorial * ((N - K).choose j * K.choose (m - j)) := by rw [hcm]
      have hreal : (m.choose j : ℝ) * ((N - K).descFactorial j : ℝ) *
          (K.descFactorial (m - j) : ℝ) =
          (m.factorial : ℝ) * (((N - K).choose j : ℝ) * (K.choose (m - j) : ℝ)) := by
        exact_mod_cast hnat
      calc (m.choose j : ℝ) * (((N - K).descFactorial j : ℝ) * x ^ (N - K - j)) *
            ((K.descFactorial (m - j) : ℝ) * (x + 1) ^ (K - (m - j)))
          = ((m.choose j : ℝ) * ((N - K).descFactorial j : ℝ) *
              (K.descFactorial (m - j) : ℝ)) * (x ^ (N - K - j) * (x + 1) ^ (K - (m - j))) := by
            ring
        _ = (m.factorial : ℝ) * (((N - K).choose j : ℝ) * (K.choose (m - j) : ℝ)) *
              (x ^ (N - K - j) * (x + 1) ^ (K - (m - j))) := by rw [hreal]
        _ = (m.factorial : ℝ) * (((N - K).choose j : ℝ) * (K.choose (m - j) : ℝ) *
              x ^ (N - K - j) * (x + 1) ^ (K - (m - j))) := by ring
    rw [Finset.sum_congr rfl hterm_j, ← Finset.mul_sum]
    congr 1
    -- Match nonzero terms by `j ↔ k = K - (m - j)`
    have hbij :
        ∑ j ∈ (Finset.range (m + 1)).filter (fun j => j ≤ N - K ∧ m - j ≤ K),
          ((N - K).choose j : ℝ) * (K.choose (m - j) : ℝ) *
            x ^ (N - K - j) * (x + 1) ^ (K - (m - j)) =
        ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k ≤ K ∧ n - k ≤ N - K),
          (K.choose k : ℝ) * ((N - K).choose (n - k) : ℝ) * x ^ (n - k) * (x + 1) ^ k := by
      refine Finset.sum_bij (fun j _ => K - (m - j)) ?_ ?_ ?_ ?_
      · intro j hj
        rcases Finset.mem_filter.mp hj with ⟨hjr, hj1, hj2⟩
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjr)
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, by omega, by omega⟩
      · intro j₁ hj₁ j₂ hj₂ heq
        rcases Finset.mem_filter.mp hj₁ with ⟨h1r, _, h12⟩
        rcases Finset.mem_filter.mp hj₂ with ⟨h2r, _, h22⟩
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp h1r)
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp h2r)
        omega
      · intro k hk
        rcases Finset.mem_filter.mp hk with ⟨hkr, hk1, hk2⟩
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkr)
        refine ⟨(N - K) - (n - k), ?_, by omega⟩
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, by omega, by omega⟩
      · intro j hj
        rcases Finset.mem_filter.mp hj with ⟨hjr, hj1, hj2⟩
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjr)
        set k := K - (m - j)
        have hnk : n - k = N - K - j := by omega
        have hch1 : K.choose (m - j) = K.choose k := by
          rw [← Nat.choose_symm hj2]
        have hch2 : (N - K).choose j = (N - K).choose (n - k) := by
          rw [hnk, ← Nat.choose_symm hj1]
        rw [hch1, hch2, hnk]
        ring
    have hL_filt :
        ∑ j ∈ Finset.range (m + 1),
          ((N - K).choose j : ℝ) * (K.choose (m - j) : ℝ) *
            x ^ (N - K - j) * (x + 1) ^ (K - (m - j)) =
        ∑ j ∈ (Finset.range (m + 1)).filter (fun j => j ≤ N - K ∧ m - j ≤ K),
          ((N - K).choose j : ℝ) * (K.choose (m - j) : ℝ) *
            x ^ (N - K - j) * (x + 1) ^ (K - (m - j)) := by
      symm
      refine Finset.sum_subset
        (Finset.filter_subset (fun j => j ≤ N - K ∧ m - j ≤ K) _) ?_
      intro j hj hnot
      rw [Finset.mem_filter] at hnot
      have hbad : N - K < j ∨ K < m - j := by
        by_contra h
        push Not at h
        exact hnot ⟨hj, h.1, h.2⟩
      rcases hbad with h1 | h2
      · simp [Nat.choose_eq_zero_of_lt h1]
      · simp [Nat.choose_eq_zero_of_lt h2]
    have hR_filt :
        ∑ k ∈ Finset.range (n + 1),
          (K.choose k : ℝ) * ((N - K).choose (n - k) : ℝ) * x ^ (n - k) * (x + 1) ^ k =
        ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k ≤ K ∧ n - k ≤ N - K),
          (K.choose k : ℝ) * ((N - K).choose (n - k) : ℝ) * x ^ (n - k) * (x + 1) ^ k := by
      symm
      refine Finset.sum_subset
        (Finset.filter_subset (fun k => k ≤ K ∧ n - k ≤ N - K) _) ?_
      intro k hk hnot
      rw [Finset.mem_filter] at hnot
      have hbad : K < k ∨ N - K < n - k := by
        by_contra h
        push Not at h
        exact hnot ⟨hk, h.1, h.2⟩
      rcases hbad with h1 | h2
      · simp [Nat.choose_eq_zero_of_lt h1]
      · simp [Nat.choose_eq_zero_of_lt h2]
    rw [hL_filt, hR_filt, hbij]
  -- Deduce the PGF identity for every `w : ℝ`
  have hpgf : ∀ w : ℝ,
      ∑ k ∈ Finset.range (n + 1),
        ((K.choose k : ℝ) * ((N - K).choose (n - k) : ℝ) / (N.choose n : ℝ)) * w ^ k =
        ∏ i : Fin n, ((1 - r i) + r i * w) := by
    intro w
    by_cases hw : w = 1
    · subst hw
      have hrhs : (∏ i : Fin n, ((1 - r i) + r i * 1)) = 1 := by
        simp [sub_add_cancel]
      rw [hrhs]
      have hvand : ∑ k ∈ Finset.range (n + 1), K.choose k * (N - K).choose (n - k) =
        N.choose n := by
        rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => K.choose i * (N - K).choose j) n,
          ← Nat.add_choose_eq, Nat.add_sub_of_le hK]
      have hch_pos : (0 : ℝ) < (N.choose n : ℝ) := by exact_mod_cast Nat.choose_pos hn
      calc ∑ k ∈ Finset.range (n + 1),
            ((K.choose k : ℝ) * ((N - K).choose (n - k) : ℝ) / (N.choose n : ℝ)) * 1 ^ k
          = (∑ k ∈ Finset.range (n + 1),
              (K.choose k : ℝ) * ((N - K).choose (n - k) : ℝ)) / (N.choose n : ℝ) := by
            simp [Finset.sum_div]
        _ = (N.choose n : ℝ) / (N.choose n : ℝ) := by
            congr 1; exact_mod_cast hvand
        _ = 1 := div_self hch_pos.ne'
    · have hwm1 : w - 1 ≠ 0 := sub_ne_zero.mpr hw
      set x : ℝ := 1 / (w - 1)
      have hx1 : x + 1 = w / (w - 1) := by
        dsimp only [x]; field_simp [hwm1]; ring
      have heq := (hG_leib x).symm.trans (hG_fac x)
      rw [hG_lc, Nat.cast_mul] at heq
      have hmf_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
      have hch_pos : (0 : ℝ) < (N.choose n : ℝ) := by exact_mod_cast Nat.choose_pos hn
      have hcancel :
          ∑ k ∈ Finset.range (n + 1),
            ((K.choose k : ℝ) * ((N - K).choose (n - k) : ℝ) / (N.choose n : ℝ)) *
              (x ^ (n - k) * (x + 1) ^ k) =
          ∏ i : Fin n, (x + r i) := by
        have h1 :
            ∑ k ∈ Finset.range (n + 1),
              (K.choose k : ℝ) * ((N - K).choose (n - k) : ℝ) * x ^ (n - k) * (x + 1) ^ k =
            (N.choose n : ℝ) * ∏ i : Fin n, (x + r i) :=
          mul_left_cancel₀ hmf_pos.ne' (heq.trans (by ring))
        calc ∑ k ∈ Finset.range (n + 1),
              ((K.choose k : ℝ) * ((N - K).choose (n - k) : ℝ) / (N.choose n : ℝ)) *
                (x ^ (n - k) * (x + 1) ^ k)
            = (∑ k ∈ Finset.range (n + 1),
                (K.choose k : ℝ) * ((N - K).choose (n - k) : ℝ) * x ^ (n - k) * (x + 1) ^ k) /
                (N.choose n : ℝ) := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun k _ => by ring
          _ = ((N.choose n : ℝ) * ∏ i : Fin n, (x + r i)) / (N.choose n : ℝ) := by rw [h1]
          _ = ∏ i : Fin n, (x + r i) := mul_div_cancel_left₀ _ hch_pos.ne'
      have hmul := congrArg (fun z => (w - 1) ^ n * z) hcancel
      rw [Finset.mul_sum] at hmul
      have hlhs :
          ∑ k ∈ Finset.range (n + 1),
            (w - 1) ^ n *
              (((K.choose k : ℝ) * ((N - K).choose (n - k) : ℝ) / (N.choose n : ℝ)) *
                (x ^ (n - k) * (x + 1) ^ k)) =
          ∑ k ∈ Finset.range (n + 1),
            ((K.choose k : ℝ) * ((N - K).choose (n - k) : ℝ) / (N.choose n : ℝ)) * w ^ k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hpow : (w - 1) ^ n * (x ^ (n - k) * (x + 1) ^ k) = w ^ k := by
          rw [hx1, div_pow, div_pow, one_pow]
          have hadd : (n - k) + k = n := Nat.sub_add_cancel hkn
          calc (w - 1) ^ n * (1 / (w - 1) ^ (n - k) * (w ^ k / (w - 1) ^ k))
              = (w - 1) ^ n / ((w - 1) ^ (n - k) * (w - 1) ^ k) * w ^ k := by ring
            _ = (w - 1) ^ n / (w - 1) ^ n * w ^ k := by rw [← pow_add, hadd]
            _ = w ^ k := by rw [div_self (pow_ne_zero n hwm1), one_mul]
        calc (w - 1) ^ n *
              (((K.choose k : ℝ) * ((N - K).choose (n - k) : ℝ) / (N.choose n : ℝ)) *
                (x ^ (n - k) * (x + 1) ^ k))
            = ((K.choose k : ℝ) * ((N - K).choose (n - k) : ℝ) / (N.choose n : ℝ)) *
                ((w - 1) ^ n * (x ^ (n - k) * (x + 1) ^ k)) := by ring
          _ = ((K.choose k : ℝ) * ((N - K).choose (n - k) : ℝ) / (N.choose n : ℝ)) * w ^ k := by
            rw [hpow]
      have hrhs : (w - 1) ^ n * ∏ i : Fin n, (x + r i) =
          ∏ i : Fin n, ((1 - r i) + r i * w) := by
        have hconst : (w - 1) ^ n = ∏ _i : Fin n, (w - 1) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [hconst, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        dsimp only [x]
        field_simp [hwm1]
        ring
      rw [hlhs, hrhs] at hmul
      exact hmul
  -- Deduce `∑ i, r i = n * K / N` for `0 < N` by comparing derivatives at `w = 1`
  have hsum : 0 < N → ∑ i : Fin n, r i = (n * K : ℝ) / (N : ℝ) := by
    intro hNpos
    have hderiv_lhs : HasDerivAt
        (fun w : ℝ => ∑ k ∈ Finset.range (n + 1),
          ((K.choose k : ℝ) * ((N - K).choose (n - k) : ℝ) / (N.choose n : ℝ)) * w ^ k)
        (∑ k ∈ Finset.range (n + 1),
          ((K.choose k : ℝ) * ((N - K).choose (n - k) : ℝ) / (N.choose n : ℝ)) *
            ((k : ℝ) * (1 : ℝ) ^ (k - 1))) 1 := by
      refine HasDerivAt.fun_sum fun k _ => ?_
      exact (hasDerivAt_pow k (1 : ℝ)).const_mul _
    have hderiv_rhs : HasDerivAt
        (fun w : ℝ => ∏ i : Fin n, ((1 - r i) + r i * w))
        (∑ i : Fin n, r i) 1 :=
      hasDerivAt_prod_linear r
    have hfun_eq : (fun w : ℝ => ∑ k ∈ Finset.range (n + 1),
          ((K.choose k : ℝ) * ((N - K).choose (n - k) : ℝ) / (N.choose n : ℝ)) * w ^ k) =
        (fun w : ℝ => ∏ i : Fin n, ((1 - r i) + r i * w)) := funext hpgf
    rw [hfun_eq] at hderiv_lhs
    have heq := hderiv_rhs.unique hderiv_lhs
    rw [heq]
    -- Compute `∑_{k=0}^n k * C(K, k) * C(N - K, n - k) / C(N, n) = n * K / N`
    cases n with
    | zero => simp
    | succ n' =>
        cases K with
        | zero =>
            simp only [Nat.cast_zero, mul_zero, zero_div]
            refine Finset.sum_eq_zero fun k _ => ?_
            cases k with
            | zero => simp
            | succ k' => simp
        | succ K' =>
            have hN_ge1 : 1 ≤ N := hNpos
            have hch_pos : (0 : ℝ) < (N.choose (n' + 1) : ℝ) := by exact_mod_cast Nat.choose_pos hn
            have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
            have hsum_nat :
                ∑ k ∈ Finset.range (n' + 2),
                  k * ((K' + 1).choose k * (N - (K' + 1)).choose (n' + 1 - k)) =
                (K' + 1) * (N - 1).choose n' := by
              rw [Finset.sum_range_succ']
              simp only [zero_mul, add_zero]
              have hterm : ∀ j ∈ Finset.range (n' + 1),
                  (j + 1) * ((K' + 1).choose (j + 1) * (N - (K' + 1)).choose (n' + 1 - (j + 1))) =
                  (K' + 1) * (K'.choose j * ((N - 1) - K').choose (n' - j)) := by
                intro j _
                have h1 : (j + 1) * (K' + 1).choose (j + 1) = (K' + 1) * K'.choose j := by
                  simpa [mul_comm] using (Nat.add_one_mul_choose_eq K' j).symm
                have h2 : N - (K' + 1) = (N - 1) - K' := by omega
                have h3 : n' + 1 - (j + 1) = n' - j := by omega
                rw [h2, h3, ← mul_assoc, h1, mul_assoc]
              rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
              congr 1
              rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                  (fun i j => K'.choose i * ((N - 1) - K').choose j) n',
                ← Nat.add_choose_eq, Nat.add_sub_of_le (by omega)]
            have habs : N * (N - 1).choose n' = (n' + 1) * N.choose (n' + 1) := by
              cases N with
              | zero => omega
              | succ N' =>
                  simpa [mul_comm] using Nat.add_one_mul_choose_eq N' n'
            have hreal :
                ∑ k ∈ Finset.range (n' + 2),
                  ((K' + 1).choose k : ℝ) * ((N - (K' + 1)).choose (n' + 1 - k) : ℝ) * (k : ℝ) =
                ((K' + 1 : ℕ) : ℝ) * ((N - 1).choose n' : ℝ) := by
              have hcast :
                  (∑ k ∈ Finset.range (n' + 2),
                    k * ((K' + 1).choose k * (N - (K' + 1)).choose (n' + 1 - k)) : ℕ) =
                  (K' + 1) * (N - 1).choose n' := hsum_nat
              have hr : ∑ k ∈ Finset.range (n' + 2),
                  (k : ℝ) * (((K' + 1).choose k : ℝ) * ((N - (K' + 1)).choose (n' + 1 - k) : ℝ)) =
                  ((K' + 1 : ℕ) : ℝ) * ((N - 1).choose n' : ℝ) := by
                exact_mod_cast hcast
              refine (Finset.sum_congr rfl fun k _ => by ring).trans hr
            have hsum_div :
                ∑ k ∈ Finset.range (n' + 2),
                  ((K' + 1).choose k : ℝ) * ((N - (K' + 1)).choose (n' + 1 - k) : ℝ) /
                    (N.choose (n' + 1) : ℝ) * ((k : ℝ) * 1 ^ (k - 1)) =
                (((K' + 1 : ℕ) : ℝ) * ((N - 1).choose n' : ℝ)) / (N.choose (n' + 1) : ℝ) := by
              rw [← hreal, Finset.sum_div]
              refine Finset.sum_congr rfl fun k _ => by rw [one_pow, mul_one]; ring
            rw [hsum_div, div_eq_div_iff hch_pos.ne' hN_pos.ne']
            have habs_r : (N : ℝ) * ((N - 1).choose n' : ℝ) =
                ((n' + 1 : ℕ) : ℝ) * (N.choose (n' + 1) : ℝ) := by exact_mod_cast habs
            calc ((K' + 1 : ℕ) : ℝ) * ((N - 1).choose n' : ℝ) * (N : ℝ)
                = ((K' + 1 : ℕ) : ℝ) * ((N : ℝ) * ((N - 1).choose n' : ℝ)) := by ring
              _ = ((K' + 1 : ℕ) : ℝ) * (((n' + 1 : ℕ) : ℝ) * (N.choose (n' + 1) : ℝ)) := by
                rw [habs_r]
              _ = ((n' + 1 : ℕ) : ℝ) * ((K' + 1 : ℕ) : ℝ) * (N.choose (n' + 1) : ℝ) := by ring
  exact ⟨r, hr_bounds, hpgf, hsum⟩

end RealRootedness

/-! ### 2. Hypergeometric Chernoff Upper-Tail Bound (`lem:chernoff`) -/

section HypergeometricChernoff

/-- Elementary inequality for Chernoff's bound: for all `δ ≥ 0`,
`δ^2 / (2 + δ) ≤ (1 + δ) ln(1 + δ) - δ`. -/
private lemma sq_div_two_add_le_mul_log_sub {δ : ℝ} (hδ : 0 ≤ δ) :
    δ ^ 2 / (2 + δ) ≤ (1 + δ) * Real.log (1 + δ) - δ := by
  let h : ℝ → ℝ := fun x => (1 + x) * Real.log (1 + x) - x - x ^ 2 / (2 + x)
  let h' : ℝ → ℝ := fun x => Real.log (1 + x) - (4 * x + x ^ 2) / (2 + x) ^ 2
  have hh'_deriv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt h (h' x) x := by
    intro x hx
    have hx1 : (0 : ℝ) < 1 + x := by linarith [Set.mem_Ici.mp hx]
    have hx2 : (2 + x : ℝ) ≠ 0 := by linarith [Set.mem_Ici.mp hx]
    have d1 : HasDerivAt (fun t => (1 + t) * Real.log (1 + t)) (Real.log (1 + x) + 1) x := by
      have ha : HasDerivAt (fun t : ℝ => 1 + t) 1 x := by
        simpa using (hasDerivAt_id x).const_add 1
      have hb : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + x)) x := by
        change HasDerivAt (Real.log ∘ fun t : ℝ => 1 + t) (1 / (1 + x)) x
        convert (Real.hasDerivAt_log hx1.ne').comp x ha using 1
        ring
      have hm := ha.mul hb
      convert hm using 1
      field_simp [hx1.ne']
    have d2 : HasDerivAt (fun t : ℝ => t ^ 2 / (2 + t)) ((4 * x + x ^ 2) / (2 + x) ^ 2) x := by
      have ha : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      have hb : HasDerivAt (fun t : ℝ => 2 + t) 1 x := by
        simpa using (hasDerivAt_id x).const_add 2
      have hq := ha.div hb hx2
      convert hq using 1
      ring
    have hall := (d1.sub (hasDerivAt_id x)).sub d2
    convert hall using 1
    · funext t; simp [h]
    · dsimp only [h']; ring
  have hh''_deriv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt h' ((4 * x + 6 * x ^ 2 + x ^ 3) / ((1 + x) * (2 + x) ^ 3)) x := by
    intro x hx
    have hx1 : (0 : ℝ) < 1 + x := by linarith [Set.mem_Ici.mp hx]
    have hx2 : (2 + x : ℝ) ≠ 0 := by linarith [Set.mem_Ici.mp hx]
    have d1 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + x)) x := by
      have ha : HasDerivAt (fun t : ℝ => 1 + t) 1 x := by
        simpa using (hasDerivAt_id x).const_add 1
      change HasDerivAt (Real.log ∘ fun t : ℝ => 1 + t) (1 / (1 + x)) x
      convert (Real.hasDerivAt_log hx1.ne').comp x ha using 1
      ring
    have d2 : HasDerivAt (fun t : ℝ => (4 * t + t ^ 2) / (2 + t) ^ 2)
        (8 / (2 + x) ^ 3) x := by
      have ha : HasDerivAt (fun t : ℝ => 4 * t + t ^ 2) (4 + 2 * x) x := by
        have h1 : HasDerivAt (fun t : ℝ => 4 * t) 4 x := by
          simpa using (hasDerivAt_id x).const_mul 4
        have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
          simpa using hasDerivAt_pow 2 x
        exact h1.add h2
      have hb : HasDerivAt (fun t : ℝ => (2 + t) ^ 2) (2 * (2 + x)) x := by
        have hc : HasDerivAt (fun t : ℝ => 2 + t) 1 x := by
          simpa using (hasDerivAt_id x).const_add 2
        change HasDerivAt ((fun y : ℝ => y ^ 2) ∘ fun t : ℝ => 2 + t) (2 * (2 + x)) x
        convert (hasDerivAt_pow 2 (2 + x)).comp x hc using 1
        ring
      have hq := ha.div hb (pow_ne_zero 2 hx2)
      convert hq using 1
      field_simp [hx2]
      ring
    have hsub := d1.sub d2
    convert hsub using 1
    field_simp [hx1.ne', hx2]; ring
  have hh'_mono : MonotoneOn h' (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun x hx => (hh''_deriv x hx).continuousAt.continuousWithinAt
    · intro x hx
      have hx0 : x ∈ Set.Ici (0 : ℝ) := interior_subset hx
      exact (hh''_deriv x hx0).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx0 : (0 : ℝ) ≤ x := Set.mem_Ici.mp (interior_subset hx)
      rw [(hh''_deriv x hx0).deriv]
      positivity
  have hh_mono : MonotoneOn h (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun x hx => (hh'_deriv x hx).continuousAt.continuousWithinAt
    · intro x hx
      have hx0 : x ∈ Set.Ici (0 : ℝ) := interior_subset hx
      exact (hh'_deriv x hx0).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx0 : (0 : ℝ) ≤ x := Set.mem_Ici.mp (interior_subset hx)
      rw [(hh'_deriv x hx0).deriv]
      have h0 : h' 0 ≤ h' x := hh'_mono (Set.mem_Ici.mpr le_rfl) hx0 hx0
      have hz : h' 0 = 0 := by simp [h']
      linarith
  have hge : h 0 ≤ h δ := hh_mono (Set.mem_Ici.mpr le_rfl) hδ hδ
  have hz : h 0 = 0 := by simp [h]
  rw [hz] at hge
  dsimp only [h] at hge
  linarith

/-- **Lemma `lem:chernoff` (`main.tex:1059-1067`)**: for `X ~ hypergeometricMeasure N K n`
(`K ≤ N`, `n ≤ N`, `0 < N`) with expectation `μ = n * K / N` and any `ϑ ≥ μ`,
`Pr[X ≥ ϑ] ≤ exp (- (ϑ - μ)^2 / (ϑ + μ))`. -/
theorem hypergeometric_chernoff_upper {N K n : ℕ} (hK : K ≤ N) (hn : n ≤ N) (hN : 0 < N)
    {ϑ : ℝ} (hϑ : (n * K : ℝ) / (N : ℝ) ≤ ϑ) :
    (hypergeometricMeasure N K n).real {k : ℕ | ϑ ≤ (k : ℝ)} ≤
      Real.exp (-((ϑ - (n * K : ℝ) / (N : ℝ)) ^ 2 / (ϑ + (n * K : ℝ) / (N : ℝ)))) := by
  let _ := isProbabilityMeasure_hypergeometricMeasure hK hn
  set μ : ℝ := (n * K : ℝ) / (N : ℝ)
  have hμ_nn : 0 ≤ μ := by positivity
  by_cases hϑ0 : ϑ = 0
  · subst hϑ0
    have hμ0 : μ = 0 := le_antisymm hϑ hμ_nn
    rw [hμ0]
    have hexp1 : Real.exp (-((0 - 0 : ℝ) ^ 2 / (0 + 0))) = 1 := by norm_num
    rw [hexp1, measureReal_def]
    have hle1 : hypergeometricMeasure N K n {k : ℕ | (0 : ℝ) ≤ (k : ℝ)} ≤ 1 := by
      calc _ ≤ hypergeometricMeasure N K n Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact hle1)
  have hϑ_pos : 0 < ϑ := lt_of_le_of_ne (hμ_nn.trans hϑ) (Ne.symm hϑ0)
  by_cases hμ0 : μ = 0
  · -- Either `n = 0` or `K = 0`, so `hypergeometricMeasure N K n = dirac 0`
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hmul0 : (n : ℝ) * (K : ℝ) = 0 := by
      have : ((n : ℝ) * (K : ℝ)) / (N : ℝ) = 0 := hμ0
      exact (div_eq_zero_iff.mp this).resolve_right hN_pos.ne'
    have hdirac : hypergeometricMeasure N K n = Measure.dirac 0 := by
      rcases mul_eq_zero.mp hmul0 with hn0 | hK0
      · have : n = 0 := by exact_mod_cast hn0
        subst this; exact hypergeometricMeasure_zero_sample hK
      · have : K = 0 := by exact_mod_cast hK0
        subst this
        exact hypergeometricMeasure_eq_dirac_of_support hK hn (by omega)
    rw [hdirac, measureReal_def, Measure.dirac_apply' _ (MeasurableSet.of_discrete)]
    have h0not : (0 : ℕ) ∉ {k : ℕ | ϑ ≤ (k : ℝ)} := by
      simp [hϑ_pos]
    simp only [Set.indicator_of_notMem h0not, ENNReal.toReal_zero]
    exact (Real.exp_pos _).le
  have hμ_pos : 0 < μ := lt_of_le_of_ne hμ_nn (Ne.symm hμ0)
  obtain ⟨r, hr_bounds, hpgf, hsum⟩ := hypergeometric_poissonBinomial_repr hK hn
  have hr_sum : ∑ i : Fin n, r i = μ := hsum hN
  -- Exponential Markov bound at `t = ln (ϑ / μ) ≥ 0`
  set t : ℝ := Real.log (ϑ / μ)
  have ht_nn : 0 ≤ t := Real.log_nonneg ((one_le_div hμ_pos).mpr hϑ)
  have het : Real.exp t = ϑ / μ := Real.exp_log (div_pos hϑ_pos hμ_pos)
  -- Express tail probability as a finite sum over `k ∈ Finset.range (n + 1)`
  have htail_eq :
      (hypergeometricMeasure N K n).real {k : ℕ | ϑ ≤ (k : ℝ)} =
        ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ => ϑ ≤ (k : ℝ)),
          (K.choose k : ℝ) * ((N - K).choose (n - k) : ℝ) / (N.choose n : ℝ) := by
    classical
    have hset : {k : ℕ | ϑ ≤ (k : ℝ)} ∩ ((Finset.range (n + 1) : Finset ℕ) : Set ℕ) =
        (((Finset.range (n + 1)).filter fun k : ℕ => ϑ ≤ (k : ℝ)) : Set ℕ) := by
      ext k; simp [and_comm]
    have hae : (hypergeometricMeasure N K n).real {k : ℕ | ϑ ≤ (k : ℝ)} =
        (hypergeometricMeasure N K n).real
          (((Finset.range (n + 1)).filter fun k : ℕ => ϑ ≤ (k : ℝ)) : Set ℕ) := by
      rw [← hset]
      apply measureReal_congr
      have hsupp : ∀ᵐ k ∂hypergeometricMeasure N K n, k ∈ Finset.range (n + 1) := by
        rw [ae_iff_of_countable]
        intro k hk
        rw [hypergeometricMeasure_singleton hK] at hk
        have := (hypergeometricWeight_ne_zero_iff N K n k).mp hk
        exact Finset.mem_range.mpr (by omega)
      filter_upwards [hsupp] with k hk
      exact ⟨fun h => ⟨h, hk⟩, fun h => h.1⟩
    rw [hae, ← sum_measureReal_singleton]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
    simp only [hypergeometricMeasure_real_singleton hK, hkn, ↓reduceIte]
  have hmarkov :
      Real.exp (t * ϑ) * (hypergeometricMeasure N K n).real {k : ℕ | ϑ ≤ (k : ℝ)} ≤
        ∑ k ∈ Finset.range (n + 1),
          ((K.choose k : ℝ) * ((N - K).choose (n - k) : ℝ) / (N.choose n : ℝ)) *
            (Real.exp t) ^ k := by
    classical
    rw [htail_eq, Finset.mul_sum]
    calc ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ => ϑ ≤ (k : ℝ)),
            Real.exp (t * ϑ) *
              ((K.choose k : ℝ) * ((N - K).choose (n - k) : ℝ) / (N.choose n : ℝ))
        ≤ ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ => ϑ ≤ (k : ℝ)),
            ((K.choose k : ℝ) * ((N - K).choose (n - k) : ℝ) / (N.choose n : ℝ)) *
              (Real.exp t) ^ k := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hϑk : ϑ ≤ (k : ℝ) := (Finset.mem_filter.mp hk).2
          have hpow : Real.exp (t * ϑ) ≤ (Real.exp t) ^ k := by
            rw [← Real.exp_nat_mul]
            exact Real.exp_le_exp.mpr (by nlinarith)
          have hwnn : 0 ≤ (K.choose k : ℝ) * ((N - K).choose (n - k) : ℝ) / (N.choose n : ℝ) := by
            positivity
          rw [mul_comm (Real.exp (t * ϑ))]
          exact mul_le_mul_of_nonneg_left hpow hwnn
      _ ≤ ∑ k ∈ Finset.range (n + 1),
            ((K.choose k : ℝ) * ((N - K).choose (n - k) : ℝ) / (N.choose n : ℝ)) *
              (Real.exp t) ^ k := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ => ?_
          positivity
  have hmgf_le :
      ∑ k ∈ Finset.range (n + 1),
        ((K.choose k : ℝ) * ((N - K).choose (n - k) : ℝ) / (N.choose n : ℝ)) *
          (Real.exp t) ^ k ≤
        Real.exp (μ * (Real.exp t - 1)) := by
    rw [hpgf (Real.exp t)]
    calc ∏ i : Fin n, ((1 - r i) + r i * Real.exp t)
        ≤ ∏ i : Fin n, Real.exp (r i * (Real.exp t - 1)) := by
          refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
          · have ⟨h0, h1⟩ := hr_bounds i
            exact add_nonneg (sub_nonneg.mpr h1) (mul_nonneg h0 (Real.exp_pos t).le)
          · have hrew : (1 - r i) + r i * Real.exp t = r i * (Real.exp t - 1) + 1 := by ring
            rw [hrew]
            exact Real.add_one_le_exp _
      _ = Real.exp (∑ i : Fin n, r i * (Real.exp t - 1)) := (Real.exp_sum _ _).symm
      _ = Real.exp (μ * (Real.exp t - 1)) := by rw [← Finset.sum_mul, hr_sum]
  have hprob_le :
      (hypergeometricMeasure N K n).real {k : ℕ | ϑ ≤ (k : ℝ)} ≤
        Real.exp (μ * (Real.exp t - 1) - t * ϑ) := by
    have h1 := hmarkov.trans hmgf_le
    rw [Real.exp_sub]
    rw [le_div_iff₀ (Real.exp_pos (t * ϑ)), mul_comm]
    exact h1
  refine hprob_le.trans (Real.exp_le_exp.mpr ?_)
  set δ : ℝ := (ϑ - μ) / μ
  have hδ_nn : 0 ≤ δ := div_nonneg (sub_nonneg.mpr hϑ) hμ_pos.le
  have h1δ : 1 + δ = ϑ / μ := by dsimp only [δ]; field_simp [hμ_pos.ne']; ring
  have h2δ : 2 + δ = (ϑ + μ) / μ := by dsimp only [δ]; field_simp [hμ_pos.ne']; ring
  have hineq := sq_div_two_add_le_mul_log_sub hδ_nn
  have hmul := mul_le_mul_of_nonneg_left hineq hμ_pos.le
  have hL : μ * (δ ^ 2 / (2 + δ)) = (ϑ - μ) ^ 2 / (ϑ + μ) := by
    rw [h2δ]; dsimp only [δ]
    have hsum_pos : 0 < ϑ + μ := by linarith
    field_simp [hμ_pos.ne', hsum_pos.ne']
  have hR : μ * ((1 + δ) * Real.log (1 + δ) - δ) = t * ϑ - μ * (Real.exp t - 1) := by
    rw [h1δ, het]; dsimp only [t, δ]
    have hm1 : μ * (ϑ / μ) = ϑ := mul_div_cancel₀ ϑ hμ_pos.ne'
    have hm2 : μ * ((ϑ - μ) / μ) = ϑ - μ := mul_div_cancel₀ (ϑ - μ) hμ_pos.ne'
    calc μ * (ϑ / μ * Real.log (ϑ / μ) - (ϑ - μ) / μ)
        = (μ * (ϑ / μ)) * Real.log (ϑ / μ) - μ * ((ϑ - μ) / μ) := by ring
      _ = ϑ * Real.log (ϑ / μ) - (ϑ - μ) := by rw [hm1, hm2]
      _ = Real.log (ϑ / μ) * ϑ - (μ * (ϑ / μ) - μ) := by rw [hm1]; ring
      _ = Real.log (ϑ / μ) * ϑ - μ * (ϑ / μ - 1) := by ring
  linarith

end HypergeometricChernoff


/-! ### 4. Direct `Finset.powersetCard` Counting Corollaries -/

section PowersetCardCorollaries

variable {α : Type*} [DecidableEq α]

/-- Direct finite-set counting form of `lem:chernoff` (`main.tex:1059-1067`): for a population `U`
of size `N > 0`, marked subset `A ⊆ U` of size `K`, sample size `n ≤ N`, and threshold
`ϑ ≥ n * K / N`, the fraction of `n`-subsets of `U` intersecting `A` in at least `ϑ` elements is
at most `exp (-(ϑ - μ)^2 / (ϑ + μ))`. -/
theorem powersetCard_inter_chernoff_upper (U A : Finset α) {n : ℕ}
    (hAU : A ⊆ U) (hn : n ≤ #U) (hU : 0 < #U) {ϑ : ℝ}
    (hϑ : ((n : ℝ) * (#A : ℝ)) / (#U : ℝ) ≤ ϑ) :
    (#((U.powersetCard n).filter fun S => ϑ ≤ (#(S ∩ A) : ℝ)) : ℝ) /
      ((#U).choose n : ℝ) ≤
      Real.exp (-((ϑ - ((n : ℝ) * (#A : ℝ)) / (#U : ℝ)) ^ 2 /
        (ϑ + ((n : ℝ) * (#A : ℝ)) / (#U : ℝ)))) := by
  classical
  have hK : #A ≤ #U := Finset.card_le_card hAU
  let _ : MeasurableSpace (Finset α) := ⊤
  have _ : MeasurableSingletonClass (Finset α) := ⟨fun _ => trivial⟩
  have hmap := Finset.map_card_inter_uniformOn_powersetCard U A n
  have hinter : U ∩ A = A := Finset.inter_eq_right.mpr hAU
  rw [hinter] at hmap
  have hmeas_eq :
      (hypergeometricMeasure #U #A n).real {k : ℕ | ϑ ≤ (k : ℝ)} =
        (#((U.powersetCard n).filter fun S => ϑ ≤ (#(S ∩ A) : ℝ)) : ℝ) /
          ((#U).choose n : ℝ) := by
    rw [← hmap, measureReal_def,
      Measure.map_apply_of_aemeasurable (Finset.aemeasurable_uniformOn_finset _ _)
        MeasurableSet.of_discrete]
    have hpre : ((U.powersetCard n : Set (Finset α)) ∩
        (fun u => #(u ∩ A)) ⁻¹' {k : ℕ | ϑ ≤ (k : ℝ)}) =
        (((U.powersetCard n).filter fun S => ϑ ≤ (#(S ∩ A) : ℝ)) : Set (Finset α)) := by
      ext S; simp
    rw [← uniformOn_inter_self (U.powersetCard n).finite_toSet, hpre,
      uniformOn_apply_finset, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
      Finset.card_powersetCard, ENNReal.toReal_div]
    norm_cast
  rw [← hmeas_eq]
  exact hypergeometric_chernoff_upper hK hn hU hϑ

end PowersetCardCorollaries

end Papers.arxiv_2403_18777
