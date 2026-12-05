module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Anindya De, Shivam Nadimpalli,
   Rocco A. Servedio, Erik Waingarten, "Lower Bounds for Convexity Testing", arXiv:2410.17958,
   https://arxiv.org/abs/2410.17958. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17958.Prelims
public import TauCeti.Analysis.Calculus.CoordinateDeriv

import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 6 (Part 2b): Multi-Index Taylor Remainder, Smooth Orthant Mollifier, and Clipping

This module formalizes Sections 6.1.2 and 6.1.3 (`sections/two-sided-nonadaptive.tex:60-127`) of
`arXiv:2410.17958`:

* **Multi-index notation & Fact 33 (`fact:taylor`, `two-sided-nonadaptive.tex:61-81`)**:
  `multiIndexOrder`, `multiIndexFactorial`, `multiIndexSupportCard`, `multiIndexPow`,
  `multiIndexDeriv`, `momentGadgetVec_moment_eq`, and `multivariate_taylor` (multivariate Taylor
  expansion on $\mathbb{R}^q$ with integral remainder over $\tau \in [0, 1]$).
* **Proposition 35 (`product-mollifier`, `two-sided-nonadaptive.tex:107-121`, [CDST15])**:
  `IsUnionOfOrthants`, `isUnionOfOrthants_decide_nonpos`, `mollifierDerivFactor`, and
  `product_mollifier` — smooth mollifier $\Psi_{\mathcal{O}} : \mathbb{R}^q \to [0, 1]$ for any
  union of orthants $\mathcal{O} \subseteq \mathbb{R}^q$ satisfying all four properties with
  $\mathfrak{f}(k) = k^{O(k)}$ independent of $q$ and $\mathcal{O}$.
* **Clipping (`two-sided-nonadaptive.tex:125`)**: `clipBall`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter Polynomial
open scoped ENNReal NNReal RealInnerProductSpace Topology Nat ContDiff

namespace Papers.arxiv_2410_17958

/-! ### Multi-index notation and Fact 33 (`fact:taylor`, `two-sided-nonadaptive.tex:61-81`) -/

/-- Total order $|J| = \sum_{i=1}^q J_i$ of a multi-index $J \in \mathbb{N}^q$
(`two-sided-nonadaptive.tex:61`). -/
@[expose]
def multiIndexOrder {q : ℕ} (J : Fin q → ℕ) : ℕ :=
  ∑ i : Fin q, J i

/-- Multi-index factorial $J! = \prod_{i=1}^q (J_i)!$ (`two-sided-nonadaptive.tex:61`). -/
@[expose]
def multiIndexFactorial {q : ℕ} (J : Fin q → ℕ) : ℕ :=
  ∏ i : Fin q, (J i)!

/-- Support cardinality $\# J = |\{i \in [q] : J_i \ne 0\}|$ (`two-sided-nonadaptive.tex:61`). -/
@[expose]
def multiIndexSupportCard {q : ℕ} (J : Fin q → ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin q ↦ J i ≠ 0).card

/-- Multi-index monomial $X^J = \prod_{i=1}^q X_i^{J_i}$ (`two-sided-nonadaptive.tex:62`). -/
@[expose]
def multiIndexPow {q : ℕ} (X : Euc q) (J : Fin q → ℕ) : ℝ :=
  ∏ i : Fin q, (X.ofLp i) ^ (J i)

theorem multiIndexPow_eq_prod {q : ℕ} (X : Euc q) (J : Fin q → ℕ) :
    multiIndexPow X J = ∏ i : Fin q, (X.ofLp i) ^ (J i) :=
  rfl

/-- Canonical coordinate word `[0, …, 0, 1, …, 1, …]` with `J i` copies of each coordinate `i`. -/
@[expose]
def multiIndexWord {q : ℕ} (J : Fin q → ℕ) : List (Fin q) :=
  (List.finRange q).flatMap fun i ↦ List.replicate (J i) i

/-- Multi-index partial derivative $f^{(J)}(X) = \frac{\partial^{|J|} f}{\partial x_1^{J_1} \cdots
\partial x_q^{J_q}}(X)$ (`two-sided-nonadaptive.tex:62-68`). -/
@[expose]
noncomputable def multiIndexDeriv {q : ℕ} (J : Fin q → ℕ) (f : Euc q → ℝ) (X : Euc q) : ℝ :=
  TauCeti.coordinateDeriv (multiIndexWord J) f X

/-- Histogram multi-index of a coordinate word `r : Fin m → Fin q`. -/
@[expose]
def wordHist {q m : ℕ} (r : Fin m → Fin q) (i : Fin q) : ℕ :=
  (List.ofFn r).count i

/-- Finite set of all multi-indices $J \in \mathbb{N}^q$ of exact total order $|J| = m$. -/
@[expose]
def multiIndexSet (q m : ℕ) : Finset (Fin q → ℕ) :=
  Finset.univ.image (wordHist (q := q) (m := m))

/-- Finite set of all multi-indices $J \in \mathbb{N}^q$ of total order $|J| \le k$. -/
@[expose]
def multiIndexLeSet (q k : ℕ) : Finset (Fin q → ℕ) :=
  (Finset.range (k + 1)).biUnion (multiIndexSet q)

/-- Moment-matching gadget vector $\Phi(u, a)_t = u \langle a, \mathcal{X}_t \rangle^2$
(`two-sided-nonadaptive.tex:362-363`). -/
@[expose]
noncomputable def momentGadgetVec {n q : ℕ} (X_mat : Fin q → Euc n) (a : Euc n) (u : ℝ) : Euc q :=
  WithLp.toLp 2 fun t : Fin q ↦ u * ⟪a, X_mat t⟫ ^ 2

theorem momentGadgetVec_ofLp {n q : ℕ} (X_mat : Fin q → Euc n) (a : Euc n) (u : ℝ) (t : Fin q) :
    (momentGadgetVec X_mat a u).ofLp t = u * ⟪a, X_mat t⟫ ^ 2 :=
  rfl

theorem momentGadgetVec_moment_eq {n q ℓ : ℕ} (X_mat : Fin q → Euc n) (a : Euc n)
    {ν₁ ν₂ : Measure ℝ} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hmom : ∀ k, 1 ≤ k → k ≤ ℓ → ∫ u, u ^ k ∂ν₁ = ∫ u, u ^ k ∂ν₂)
    {J : Fin q → ℕ} (hJ : multiIndexOrder J ≤ ℓ) :
    ∫ u, multiIndexPow (momentGadgetVec X_mat a u) J ∂ν₁ =
      ∫ u, multiIndexPow (momentGadgetVec X_mat a u) J ∂ν₂ := by
  have hfac : ∀ u : ℝ, multiIndexPow (momentGadgetVec X_mat a u) J =
      (∏ t : Fin q, (⟪a, X_mat t⟫ ^ 2) ^ (J t)) * u ^ (multiIndexOrder J) := fun u ↦ by
    simp only [multiIndexPow, momentGadgetVec, WithLp.ofLp_toLp, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, multiIndexOrder]
    ring
  simp_rw [hfac, integral_const_mul]
  rcases Nat.eq_zero_or_pos (multiIndexOrder J) with hk0 | hk_pos
  · simp [hk0]
  · rw [hmom (multiIndexOrder J) hk_pos hJ]

private theorem count_flatMap_replicate {α : Type*} [DecidableEq α] (J : α → ℕ) :
    ∀ (L : List α), L.Nodup → ∀ i : α,
      (L.flatMap fun j ↦ List.replicate (J j) j).count i = if i ∈ L then J i else 0
  | [], _, _ => by simp
  | a :: as, hnd, i => by
      obtain ⟨ha_not, hnd_as⟩ := List.nodup_cons.1 hnd
      rw [List.flatMap_cons, List.count_append, count_flatMap_replicate J as hnd_as i]
      by_cases hai : i = a
      · subst hai
        simp [ha_not]
      · simp [hai, List.count_replicate, Ne.symm hai]

theorem count_multiIndexWord {q : ℕ} (J : Fin q → ℕ) (i : Fin q) :
    (multiIndexWord J).count i = J i := by
  rw [multiIndexWord, count_flatMap_replicate J (List.finRange q) (List.nodup_finRange q) i]
  simp [List.mem_finRange i]

theorem length_multiIndexWord {q : ℕ} (J : Fin q → ℕ) :
    (multiIndexWord J).length = multiIndexOrder J := by
  rw [multiIndexWord, List.length_flatMap]
  simp [multiIndexOrder, Fin.sum_univ_def]

private theorem sum_count_eq_length {q : ℕ} :
    ∀ l : List (Fin q), ∑ i : Fin q, l.count i = l.length
  | [] => by simp
  | a :: as => by
      have ih := sum_count_eq_length as
      have hstep : ∀ i : Fin q, (a :: as).count i = as.count i + if i = a then 1 else 0 :=
        fun i ↦ by
          by_cases hia : i = a
          · subst hia; simp
          · have hne : a ≠ i := Ne.symm hia; simp [hia, hne]
      simp_rw [hstep, Finset.sum_add_distrib]
      simp [ih]

theorem multiIndexOrder_wordHist {q m : ℕ} (r : Fin m → Fin q) :
    multiIndexOrder (wordHist r) = m := by
  dsimp [multiIndexOrder, wordHist]
  rw [sum_count_eq_length, List.length_ofFn]

theorem mem_multiIndexSet_iff {q m : ℕ} {J : Fin q → ℕ} :
    J ∈ multiIndexSet q m ↔ multiIndexOrder J = m := by
  constructor
  · intro hJ
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.1 hJ
    exact multiIndexOrder_wordHist r
  · intro hJ
    have hlen : (multiIndexWord J).length = m := (length_multiIndexWord J).trans hJ
    let r : Fin m → Fin q := fun a ↦ (multiIndexWord J).get (Fin.cast hlen.symm a)
    have hofFn : List.ofFn r = multiIndexWord J := by
      apply List.ext_getElem (by simp [hlen])
      intro idx h1 h2
      simp [r]
    refine Finset.mem_image.2 ⟨r, Finset.mem_univ r, funext fun i ↦ ?_⟩
    rw [wordHist, hofFn, count_multiIndexWord]

theorem mem_multiIndexLeSet_iff {q k : ℕ} {J : Fin q → ℕ} :
    J ∈ multiIndexLeSet q k ↔ multiIndexOrder J ≤ k := by
  simp only [multiIndexLeSet, Finset.mem_biUnion, Finset.mem_range, mem_multiIndexSet_iff]
  exact ⟨fun ⟨m, hm, hJm⟩ ↦ by omega, fun hle ↦ ⟨multiIndexOrder J, by omega, rfl⟩⟩

theorem card_multiIndexSet_le {q m : ℕ} :
    (multiIndexSet q m).card ≤ q ^ m := by
  calc (multiIndexSet q m).card
      ≤ (Finset.univ : Finset (Fin m → Fin q)).card := Finset.card_image_le
    _ = q ^ m := by simp

theorem multiIndexFactorial_pos {q : ℕ} (J : Fin q → ℕ) :
    0 < multiIndexFactorial J :=
  Finset.prod_pos fun i _ ↦ Nat.factorial_pos (J i)

/-- Multinomial fiber-counting identity: for every multi-index $J \in \mathbb{N}^q$ with
$|J| = m$, the number of words $r : \mathrm{Fin}\, m \to \mathrm{Fin}\, q$ with histogram $J$,
multiplied by $J!$, equals $m!$. -/
private theorem card_wordHist_mul_multiIndexFactorial :
    ∀ (m : ℕ) {q : ℕ} (J : Fin q → ℕ), multiIndexOrder J = m →
      (Finset.univ.filter fun r : Fin m → Fin q ↦ wordHist r = J).card *
        multiIndexFactorial J = m !
  | 0, q, J, hJ => by
      have hall0 : ∀ i : Fin q, J i = 0 := fun i ↦
        (Finset.sum_eq_zero_iff.1 hJ) i (Finset.mem_univ i)
      have hfac1 : multiIndexFactorial J = 1 :=
        Finset.prod_eq_one fun i _ ↦ by simp [hall0 i]
      have hfilt : (Finset.univ.filter fun r : Fin 0 → Fin q ↦ wordHist r = J) = {Fin.elim0} := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun _ ↦ Subsingleton.elim r Fin.elim0,
          fun _ ↦ funext fun i ↦ by simp [wordHist, hall0 i]⟩
      rw [hfilt, Finset.card_singleton, hfac1, mul_one, Nat.factorial_zero]
  | m + 1, q, J, hJ => by
      classical
      let fib : Fin q → Finset (Fin (m + 1) → Fin q) := fun i₀ ↦
        Finset.univ.filter fun r ↦ wordHist r = J ∧ r 0 = i₀
      have hpart : (Finset.univ.filter fun r : Fin (m + 1) → Fin q ↦ wordHist r = J) =
          Finset.univ.biUnion fib := by
        ext r
        simp [fib]
      have hdisj : (Set.univ : Set (Fin q)).PairwiseDisjoint fib := fun i₁ _ i₂ _ hne ↦
        Finset.disjoint_left.2 fun r hr1 hr2 ↦
          hne ((Finset.mem_filter.1 hr1).2.2.symm.trans (Finset.mem_filter.1 hr2).2.2)
      rw [hpart, Finset.card_biUnion (fun i₁ _ i₂ _ hne ↦ hdisj trivial trivial hne),
        Finset.sum_mul]
      have hterm : ∀ i₀ : Fin q, (fib i₀).card * multiIndexFactorial J = J i₀ * m ! := fun i₀ ↦ by
        rcases Nat.eq_zero_or_pos (J i₀) with hJi0 | hJi_pos
        · have hemp : fib i₀ = ∅ := by
            ext r
            simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.notMem_empty, iff_false, not_and]
            intro hwr hr0
            have hcnt := congrFun hwr i₀
            rw [wordHist, List.ofFn_succ, hr0, List.count_cons_self, hJi0] at hcnt
            omega
          rw [hemp, Finset.card_empty, hJi0, zero_mul, zero_mul]
        · let J' : Fin q → ℕ := Function.update J i₀ (J i₀ - 1)
          have hJ'_ord : multiIndexOrder J' = m := by
            dsimp [multiIndexOrder]
            have h1 := Finset.add_sum_erase Finset.univ J' (Finset.mem_univ i₀)
            have h2 := Finset.add_sum_erase Finset.univ J (Finset.mem_univ i₀)
            have her : ∑ j ∈ Finset.univ.erase i₀, J' j = ∑ j ∈ Finset.univ.erase i₀, J j :=
              Finset.sum_congr rfl fun j hj ↦ by
                dsimp [J']
                exact Function.update_of_ne (Finset.mem_erase.1 hj).1 _ _
            have hself : J' i₀ = J i₀ - 1 := by dsimp [J']; exact Function.update_self i₀ _ J
            rw [hself, her] at h1
            change ∑ i, J i = m + 1 at hJ
            omega
          have hfac_split : multiIndexFactorial J = J i₀ * multiIndexFactorial J' := by
            dsimp [multiIndexFactorial]
            rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ (J j)!) (Finset.mem_univ i₀),
              ← Finset.mul_prod_erase Finset.univ (fun j ↦ (J' j)!) (Finset.mem_univ i₀)]
            have her : ∏ j ∈ Finset.univ.erase i₀, (J' j)! =
                ∏ j ∈ Finset.univ.erase i₀, (J j)! :=
              Finset.prod_congr rfl fun j hj ↦ by
                dsimp [J']
                rw [Function.update_of_ne (Finset.mem_erase.1 hj).1]
            have hi0_fac : (J i₀)! = J i₀ * (J' i₀)! := by
              dsimp [J']
              rw [Function.update_self]
              conv_lhs => rw [← Nat.sub_add_cancel hJi_pos, Nat.factorial_succ]
              rw [Nat.sub_add_cancel hJi_pos]
            rw [her, hi0_fac, mul_assoc]
          have hcard_bij : (fib i₀).card =
              (Finset.univ.filter fun r' : Fin m → Fin q ↦ wordHist r' = J').card := by
            refine Finset.card_bij (fun r _ ↦ Fin.tail r)
              (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ htail ↦ ?_) (fun r' hr' ↦ ?_)
            · obtain ⟨hwr, hr0⟩ := (Finset.mem_filter.1 hr).2
              refine Finset.mem_filter.2 ⟨Finset.mem_univ _, funext fun j ↦ ?_⟩
              have hj := congrFun hwr j
              rw [wordHist, List.ofFn_succ, hr0] at hj
              by_cases hji : j = i₀
              · subst hji
                rw [List.count_cons_self] at hj
                change (List.ofFn (Fin.tail r)).count j = Function.update J j (J j - 1) j
                have htail : Fin.tail r = fun i ↦ r i.succ := rfl
                rw [htail, Function.update_self, ← hj, Nat.add_sub_cancel]
              · have hne : i₀ ≠ j := Ne.symm hji
                rw [List.count_cons_of_ne hne] at hj
                change (List.ofFn (Fin.tail r)).count j = Function.update J i₀ (J i₀ - 1) j
                have htail : Fin.tail r = fun i ↦ r i.succ := rfl
                rwa [htail, Function.update_of_ne hji]
            · have hr10 := (Finset.mem_filter.1 hr₁).2.2
              have hr20 := (Finset.mem_filter.1 hr₂).2.2
              exact Fin.cons_self_tail r₁ ▸ Fin.cons_self_tail r₂ ▸ (hr10.trans hr20.symm) ▸
                htail ▸ rfl
            · have hwr' := (Finset.mem_filter.1 hr').2
              refine ⟨Fin.cons i₀ r', Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨?_, by simp⟩⟩,
                by simp⟩
              funext j
              rw [wordHist, List.ofFn_succ, Fin.cons_zero]
              simp only [Fin.cons_succ]
              by_cases hji : j = i₀
              · subst hji
                rw [List.count_cons_self]
                have h1 := congrFun hwr' j
                change (List.ofFn r').count j = Function.update J j (J j - 1) j at h1
                rw [Function.update_self] at h1
                rw [h1]
                exact Nat.sub_add_cancel hJi_pos
              · have hne : i₀ ≠ j := Ne.symm hji
                rw [List.count_cons_of_ne hne]
                have h1 := congrFun hwr' j
                change (List.ofFn r').count j = Function.update J i₀ (J i₀ - 1) j at h1
                rwa [Function.update_of_ne hji] at h1
          rw [hcard_bij, hfac_split, ← mul_assoc, mul_comm _ (J i₀), mul_assoc,
            card_wordHist_mul_multiIndexFactorial m J' hJ'_ord]
      simp_rw [hterm]
      rw [← Finset.sum_mul, show ∑ i₀ : Fin q, J i₀ = m + 1 from hJ, Nat.factorial_succ]

private theorem coordinateDeriv_eq_iteratedFDerivAlong {q : ℕ} (α : List (Fin q))
    (f : Euc q → ℝ) :
    TauCeti.coordinateDeriv α f =
      TauCeti.iteratedFDerivAlong ℝ (α.map fun i ↦ EuclideanSpace.single i (1 : ℝ)) f := by
  induction α with
  | nil =>
      rw [TauCeti.coordinateDeriv_nil, List.map_nil, TauCeti.iteratedFDerivAlong_nil]
  | cons j js ih =>
      funext x
      rw [TauCeti.coordinateDeriv_cons, List.map_cons, TauCeti.iteratedFDerivAlong_cons_apply, ih]

private theorem coordinateDeriv_ofFn_eq_multiIndexDeriv {q m : ℕ} (r : Fin m → Fin q)
    {f : Euc q → ℝ} (hf : ContDiff ℝ ∞ f) (x : Euc q) :
    TauCeti.coordinateDeriv (List.ofFn r) f x = multiIndexDeriv (wordHist r) f x := by
  have hperm : (List.ofFn r).Perm (multiIndexWord (wordHist r)) := by
    rw [List.perm_iff_count]
    intro i
    rw [count_multiIndexWord, wordHist]
  rw [multiIndexDeriv, coordinateDeriv_eq_iteratedFDerivAlong,
    coordinateDeriv_eq_iteratedFDerivAlong]
  exact congrFun
    ((hperm.map fun i : Fin q ↦ EuclideanSpace.single i (1 : ℝ)).iteratedFDerivAlong_eq
      hf (by simp)) x

private theorem prod_ofFn_eq_multiIndexPow {q m : ℕ} (r : Fin m → Fin q) (v : Euc q) :
    (∏ a : Fin m, v.ofLp (r a)) = multiIndexPow v (wordHist r) := by
  have hperm : (List.ofFn r).Perm (multiIndexWord (wordHist r)) :=
    List.perm_iff_count.2 fun i ↦ (count_multiIndexWord (wordHist r) i).symm
  have h1 : (∏ a : Fin m, v.ofLp (r a)) = ((List.ofFn r).map v.ofLp).prod := by
    rw [List.map_ofFn, List.prod_ofFn]; rfl
  have h2 : ∀ (J : Fin q → ℕ) (L : List (Fin q)),
      ((L.flatMap fun i ↦ List.replicate (J i) i).map v.ofLp).prod =
        (L.map fun i ↦ (v.ofLp i) ^ (J i)).prod := by
    intro J L
    induction L with
    | nil => simp
    | cons a as ih =>
        rw [List.flatMap_cons, List.map_append, List.prod_append, ih, List.map_replicate,
          List.prod_replicate, List.map_cons, List.prod_cons]
  rw [h1, (hperm.map v.ofLp).prod_eq, multiIndexWord, h2 (wordHist r) (List.finRange q),
    multiIndexPow, Fin.prod_univ_def]

/-- Directional derivative expansion along $g(\tau) = f(X + \tau \Delta)$. -/
private theorem iteratedDeriv_line_eq_sum_coordinateDeriv {q : ℕ} :
    ∀ (m : ℕ) {F : Euc q → ℝ}, ContDiff ℝ ∞ F → ∀ (X Δ : Euc q) (τ : ℝ),
      iteratedDeriv m (fun s : ℝ ↦ F (X + s • Δ)) τ =
        ∑ r : Fin m → Fin q,
          (∏ a : Fin m, Δ.ofLp (r a)) * TauCeti.coordinateDeriv (List.ofFn r) F (X + τ • Δ)
  | 0, F, _, X, Δ, τ => by
      simp [Subsingleton.elim _ (Fin.elim0 : Fin 0 → Fin q)]
  | m + 1, F, hF, X, Δ, τ => by
      have h1_step : ∀ {G : Euc q → ℝ}, ContDiff ℝ ∞ G → ∀ s : ℝ,
          HasDerivAt (fun u : ℝ ↦ G (X + u • Δ))
            (∑ i : Fin q, Δ.ofLp i * TauCeti.coordinateDeriv [i] G (X + s • Δ)) s := by
        intro G hG s
        have hline : HasDerivAt (fun u : ℝ ↦ X + u • Δ) Δ s := by
          simpa using ((hasDerivAt_id s).smul_const Δ).const_add X
        have hd := (hG.differentiable (by simp) (X + s • Δ)).hasFDerivAt.comp_hasDerivAt s hline
        refine hd.congr_deriv ?_
        have hΔ : Δ = ∑ i : Fin q, Δ.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
          simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
            ((EuclideanSpace.basisFun (Fin q) ℝ).sum_repr Δ).symm
        conv_lhs => arg 2; rw [hΔ]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_eq_mul, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
      have ih_fun : iteratedDeriv m (fun s : ℝ ↦ F (X + s • Δ)) =
          fun s : ℝ ↦ ∑ r' : Fin m → Fin q,
            (∏ b : Fin m, Δ.ofLp (r' b)) *
              TauCeti.coordinateDeriv (List.ofFn r') F (X + s • Δ) :=
        funext fun s ↦ iteratedDeriv_line_eq_sum_coordinateDeriv m hF X Δ s
      rw [iteratedDeriv_succ, ih_fun]
      have hd_sum : HasDerivAt
          (fun s : ℝ ↦ ∑ r' : Fin m → Fin q,
            (∏ b : Fin m, Δ.ofLp (r' b)) *
              TauCeti.coordinateDeriv (List.ofFn r') F (X + s • Δ))
          (∑ r' : Fin m → Fin q, (∏ b : Fin m, Δ.ofLp (r' b)) *
            ∑ i : Fin q, Δ.ofLp i *
              TauCeti.coordinateDeriv (i :: List.ofFn r') F (X + τ • Δ)) τ := by
        refine HasDerivAt.fun_sum fun r' _ ↦ ?_
        have hstep := (h1_step (hF.coordinateDeriv (List.ofFn r')) τ).const_mul
          (∏ b : Fin m, Δ.ofLp (r' b))
        refine hstep.congr_deriv ?_
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← TauCeti.coordinateDeriv_append, List.singleton_append]
      rw [hd_sum.deriv]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      let e : Fin q × (Fin m → Fin q) ≃ (Fin (m + 1) → Fin q) :=
        { toFun := fun p ↦ Fin.cons p.1 p.2
          invFun := fun r ↦ (r 0, Fin.tail r)
          left_inv := fun p ↦ Prod.ext (by simp) (by simp)
          right_inv := fun r ↦ Fin.cons_self_tail r }
      rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
        List.ofFn_succ]
      ring

private theorem sum_word_eq_sum_multiIndexSet {q m : ℕ} {f : Euc q → ℝ} (hf : ContDiff ℝ ∞ f)
    (Y Δ : Euc q) :
    (∑ r : Fin m → Fin q,
        (∏ a : Fin m, Δ.ofLp (r a)) * TauCeti.coordinateDeriv (List.ofFn r) f Y) / (m ! : ℝ) =
      ∑ J ∈ multiIndexSet q m,
        (multiIndexPow Δ J / (multiIndexFactorial J : ℝ)) * multiIndexDeriv J f Y := by
  have hterm : ∀ r : Fin m → Fin q,
      (∏ a : Fin m, Δ.ofLp (r a)) * TauCeti.coordinateDeriv (List.ofFn r) f Y =
        multiIndexPow Δ (wordHist r) * multiIndexDeriv (wordHist r) f Y := fun r ↦ by
    rw [prod_ofFn_eq_multiIndexPow, coordinateDeriv_ofFn_eq_multiIndexDeriv r hf]
  simp_rw [hterm]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := wordHist (q := q) (m := m))
    (t := multiIndexSet q m)
    (fun r _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ r)),
    Finset.sum_div]
  refine Finset.sum_congr rfl fun J hJ ↦ ?_
  have hJ_ord : multiIndexOrder J = m := mem_multiIndexSet_iff.1 hJ
  have hfib_const : ∑ r ∈ Finset.univ.filter (fun r : Fin m → Fin q ↦ wordHist r = J),
      multiIndexPow Δ (wordHist r) * multiIndexDeriv (wordHist r) f Y =
      ((Finset.univ.filter fun r : Fin m → Fin q ↦ wordHist r = J).card : ℝ) *
        (multiIndexPow Δ J * multiIndexDeriv J f Y) := by
    calc ∑ r ∈ Finset.univ.filter (fun r : Fin m → Fin q ↦ wordHist r = J),
          multiIndexPow Δ (wordHist r) * multiIndexDeriv (wordHist r) f Y
        = ∑ _r ∈ Finset.univ.filter (fun r : Fin m → Fin q ↦ wordHist r = J),
            multiIndexPow Δ J * multiIndexDeriv J f Y :=
          Finset.sum_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.1 hr).2]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [hfib_const]
  have hmult : ((Finset.univ.filter fun r : Fin m → Fin q ↦ wordHist r = J).card : ℝ) *
      (multiIndexFactorial J : ℝ) = (m ! : ℝ) := by
    exact_mod_cast card_wordHist_mul_multiIndexFactorial m J hJ_ord
  have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
  have hJ_ne : (multiIndexFactorial J : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (multiIndexFactorial_pos J).ne'
  field_simp
  rw [← hmult]
  ring

/-- **Fact 33 (`fact:taylor`, `two-sided-nonadaptive.tex:73-81`)**:
multivariate Taylor expansion on $\mathbb{R}^q$ with integral remainder over $\tau \sim
\mathrm{Unif}([0, 1])$. -/
theorem multivariate_taylor {q : ℕ} {f : Euc q → ℝ} (hf : ContDiff ℝ ∞ f)
    (k : ℕ) (X Δ : Euc q) :
    f (X + Δ) =
      (∑ J ∈ multiIndexLeSet q k,
        (multiIndexDeriv J f X / (multiIndexFactorial J : ℝ)) * multiIndexPow Δ J) +
      ((k + 1 : ℝ) * ∑ J ∈ multiIndexSet q (k + 1),
        (multiIndexPow Δ J / (multiIndexFactorial J : ℝ)) *
          ∫ τ in Icc (0 : ℝ) 1, (1 - τ) ^ k * multiIndexDeriv J f (X + τ • Δ)) := by
  let g : ℝ → ℝ := fun τ ↦ f (X + τ • Δ)
  have hg_smooth : ContDiff ℝ ∞ g :=
    hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have huIcc : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have h1d := taylor_integral_remainder (f := g) (x₀ := 0) (x := 1) (n := k)
    (hg_smooth.contDiffOn.of_le (by simp))
  rw [huIcc] at h1d
  have huniq : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hderiv_within : ∀ (m : ℕ) {τ : ℝ}, τ ∈ Icc (0 : ℝ) 1 →
      iteratedDerivWithin m g (Icc 0 1) τ = iteratedDeriv m g τ :=
    fun m _ hτ ↦ iteratedDerivWithin_eq_iteratedDeriv huniq
      (hg_smooth.contDiffAt.of_le (by simp)) hτ
  have hpoly_eq : taylorWithinEval g k (Icc 0 1) 0 1 =
      ∑ J ∈ multiIndexLeSet q k,
        (multiIndexDeriv J f X / (multiIndexFactorial J : ℝ)) * multiIndexPow Δ J := by
    rw [taylor_within_apply]
    have hdisj : ((Finset.range (k + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint (multiIndexSet q) :=
      fun m₁ _ m₂ _ hne ↦ Finset.disjoint_left.2 fun J h1 h2 ↦
        hne ((mem_multiIndexSet_iff.1 h1).symm.trans (mem_multiIndexSet_iff.1 h2))
    rw [multiIndexLeSet, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [sub_zero, one_pow, mul_one, smul_eq_mul,
      hderiv_within m (left_mem_Icc.2 zero_le_one),
      iteratedDeriv_line_eq_sum_coordinateDeriv m hf X Δ 0]
    simp only [zero_smul, add_zero]
    rw [inv_mul_eq_div, sum_word_eq_sum_multiIndexSet hf X Δ]
    exact Finset.sum_congr rfl fun J _ ↦ by ring
  have hrem_eq : (∫ τ in (0 : ℝ)..1,
        ((1 - τ) ^ k / (k ! : ℝ)) • iteratedDerivWithin (k + 1) g (Icc 0 1) τ) =
      (k + 1 : ℝ) * ∑ J ∈ multiIndexSet q (k + 1),
        (multiIndexPow Δ J / (multiIndexFactorial J : ℝ)) *
          ∫ τ in Icc (0 : ℝ) 1, (1 - τ) ^ k * multiIndexDeriv J f (X + τ • Δ) := by
    rw [intervalIntegral.integral_of_le zero_le_one,
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
    have hcongr : ∫ τ in Icc (0 : ℝ) 1,
          ((1 - τ) ^ k / (k ! : ℝ)) • iteratedDerivWithin (k + 1) g (Icc 0 1) τ =
        ∫ τ in Icc (0 : ℝ) 1,
          ∑ J ∈ multiIndexSet q (k + 1),
            ((k + 1 : ℝ) * (multiIndexPow Δ J / (multiIndexFactorial J : ℝ))) *
              ((1 - τ) ^ k * multiIndexDeriv J f (X + τ • Δ)) := by
      refine setIntegral_congr_fun measurableSet_Icc fun τ hτ ↦ ?_
      rw [smul_eq_mul, hderiv_within (k + 1) hτ,
        iteratedDeriv_line_eq_sum_coordinateDeriv (k + 1) hf X Δ τ]
      have hfac_succ : ((k + 1)! : ℝ) = (k + 1 : ℝ) * (k ! : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
      have hk1_ne : (k + 1 : ℝ) ≠ 0 := by positivity
      calc ((1 - τ) ^ k / (k ! : ℝ)) *
            ∑ r : Fin (k + 1) → Fin q,
              (∏ a : Fin (k + 1), Δ.ofLp (r a)) *
                TauCeti.coordinateDeriv (List.ofFn r) f (X + τ • Δ)
          = (k + 1 : ℝ) * (1 - τ) ^ k *
              ((∑ r : Fin (k + 1) → Fin q,
                  (∏ a : Fin (k + 1), Δ.ofLp (r a)) *
                    TauCeti.coordinateDeriv (List.ofFn r) f (X + τ • Δ)) / ((k + 1)! : ℝ)) := by
              rw [hfac_succ]; field_simp
        _ = (k + 1 : ℝ) * (1 - τ) ^ k *
              ∑ J ∈ multiIndexSet q (k + 1),
                (multiIndexPow Δ J / (multiIndexFactorial J : ℝ)) *
                  multiIndexDeriv J f (X + τ • Δ) := by
              rw [sum_word_eq_sum_multiIndexSet hf (X + τ • Δ) Δ]
        _ = _ := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun J _ ↦ by ring
    rw [hcongr, integral_finsetSum _ fun J _ ↦ by
      refine Continuous.integrableOn_Icc ?_
      have hcJ : Continuous (multiIndexDeriv J f) :=
        (hf.coordinateDeriv (multiIndexWord J)).continuous
      exact continuous_const.mul
        (((continuous_const.sub continuous_id).pow k).mul
          (hcJ.comp (continuous_const.add (continuous_id.smul continuous_const)))),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [integral_const_mul, ← mul_assoc]
  have hg1 : g 1 = f (X + Δ) := by simp [g]
  rw [hg1, hpoly_eq, hrem_eq] at h1d
  linarith

/-! ### Proposition 35 (`product-mollifier`, `two-sided-nonadaptive.tex:107-121`) -/

private noncomputable def gluePoly : ℕ → ℝ[X]
  | 0 => 1
  | m + 1 => X ^ 2 * (gluePoly m - Polynomial.derivative (gluePoly m))

private theorem iteratedDeriv_expNegInvGlue (m : ℕ) (x : ℝ) :
    iteratedDeriv m expNegInvGlue x = (gluePoly m).eval x⁻¹ * expNegInvGlue x := by
  have hiter : ∀ r : ℕ,
      (fun q : ℝ[X] ↦ X ^ 2 * (q - Polynomial.derivative q))^[r] 1 = gluePoly r := fun r ↦ by
    induction r with
    | zero => rfl
    | succ r ih => rw [Function.iterate_succ_apply', ih]; rfl
  suffices hall : ∀ (k : ℕ) (p : ℝ[X]) (y : ℝ),
      iteratedDeriv k (fun z ↦ p.eval z⁻¹ * expNegInvGlue z) y =
        ((fun q : ℝ[X] ↦ X ^ 2 * (q - Polynomial.derivative q))^[k] p).eval y⁻¹ *
          expNegInvGlue y by
    have h1 := hall m 1 x
    simp only [Polynomial.eval_one, one_mul, hiter m] at h1
    exact h1
  intro k
  induction k with
  | zero => intro p y; simp
  | succ k ih =>
      intro p y
      rw [iteratedDeriv_succ', Function.iterate_succ_apply]
      have hd : deriv (fun z ↦ p.eval z⁻¹ * expNegInvGlue z) =
          fun z ↦ (X ^ 2 * (p - Polynomial.derivative p)).eval z⁻¹ * expNegInvGlue z :=
        funext fun z ↦ (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul p z).deriv
      rw [hd, ih]

private theorem gluePoly_natDegree_le : ∀ m : ℕ, (gluePoly m).natDegree ≤ 2 * m
  | 0 => by simp [gluePoly]
  | m + 1 => by
      dsimp [gluePoly]
      have hm_deg := gluePoly_natDegree_le m
      have hderiv_le : (Polynomial.derivative (gluePoly m)).natDegree ≤ 2 * m :=
        (Polynomial.natDegree_derivative_le _).trans (by omega)
      have hsub : (gluePoly m - Polynomial.derivative (gluePoly m)).natDegree ≤ 2 * m :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le hm_deg hderiv_le)
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.natDegree_X_pow]
      omega

private theorem gluePoly_coeff_sum_le :
    ∀ m : ℕ, ∑ j ∈ Finset.range (2 * m + 1), |(gluePoly m).coeff j| ≤ (2 * m + 1 : ℝ) ^ m
  | 0 => by simp [gluePoly]
  | m + 1 => by
      set P := gluePoly m
      have hdegP : P.natDegree ≤ 2 * m := gluePoly_natDegree_le m
      have hP_zero : ∀ r : ℕ, 2 * m < r → P.coeff r = 0 := fun r hr ↦
        Polynomial.coeff_eq_zero_of_natDegree_lt (hdegP.trans_lt hr)
      have htri : ∑ j ∈ Finset.range (2 * (m + 1) + 1), |(gluePoly (m + 1)).coeff j| ≤
          (∑ j ∈ Finset.range (2 * (m + 1) + 1), |(X ^ 2 * P).coeff j|) +
            ∑ j ∈ Finset.range (2 * (m + 1) + 1), |(X ^ 2 * Polynomial.derivative P).coeff j| := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        dsimp [gluePoly, P]
        rw [mul_sub, Polynomial.coeff_sub]
        exact abs_sub _ _
      have hs1 : ∑ j ∈ Finset.range (2 * (m + 1) + 1), |(X ^ 2 * P).coeff j| =
          ∑ r ∈ Finset.range (2 * m + 1), |P.coeff r| := by
        rw [show 2 * (m + 1) + 1 = 2 + (2 * m + 1) by omega, Finset.sum_range_add,
          Finset.sum_range_succ, Finset.sum_range_one]
        have h01 : |(X ^ 2 * P).coeff 0| + |(X ^ 2 * P).coeff 1| = 0 := by
          have hc0 : (X ^ 2 * P).coeff 0 = 0 := by
            rw [sq, mul_assoc, Polynomial.coeff_X_mul_zero]
          have hc1 : (X ^ 2 * P).coeff 1 = 0 := by
            rw [sq, mul_assoc, show (1 : ℕ) = 0 + 1 from rfl, Polynomial.coeff_X_mul,
              Polynomial.coeff_X_mul_zero]
          simp [hc0, hc1]
        rw [h01, zero_add]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Nat.add_comm 2 r, Polynomial.coeff_X_pow_mul]
      have hs2 : ∑ j ∈ Finset.range (2 * (m + 1) + 1),
            |(X ^ 2 * Polynomial.derivative P).coeff j| ≤
          (2 * m : ℝ) * ∑ r ∈ Finset.range (2 * m + 1), |P.coeff r| := by
        rw [show 2 * (m + 1) + 1 = 2 + (2 * m + 1) by omega, Finset.sum_range_add,
          Finset.sum_range_succ, Finset.sum_range_one]
        have h01 : |(X ^ 2 * Polynomial.derivative P).coeff 0| +
            |(X ^ 2 * Polynomial.derivative P).coeff 1| = 0 := by
          have hc0 : (X ^ 2 * Polynomial.derivative P).coeff 0 = 0 := by
            rw [sq, mul_assoc, Polynomial.coeff_X_mul_zero]
          have hc1 : (X ^ 2 * Polynomial.derivative P).coeff 1 = 0 := by
            rw [sq, mul_assoc, show (1 : ℕ) = 0 + 1 from rfl, Polynomial.coeff_X_mul,
              Polynomial.coeff_X_mul_zero]
          simp [hc0, hc1]
        have hshift : ∑ x ∈ Finset.range (2 * m + 1),
            |(X ^ 2 * Polynomial.derivative P).coeff (2 + x)| =
            ∑ r ∈ Finset.range (2 * m + 1), |(Polynomial.derivative P).coeff r| :=
          Finset.sum_congr rfl fun r _ ↦ by rw [Nat.add_comm 2 r, Polynomial.coeff_X_pow_mul]
        rw [h01, zero_add, hshift]
        have hderiv_sum : ∑ r ∈ Finset.range (2 * m + 1), |(Polynomial.derivative P).coeff r| ≤
            ∑ k ∈ Finset.range (2 * m + 1), (2 * m : ℝ) * |P.coeff k| := by
          rw [Finset.sum_range_succ]
          have htop0 : (Polynomial.derivative P).coeff (2 * m) = 0 := by
            rw [Polynomial.coeff_derivative, hP_zero (2 * m + 1) (by omega), zero_mul]
          rw [htop0, abs_zero, add_zero]
          conv_rhs => rw [Finset.sum_range_succ']
          refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
          refine Finset.sum_le_sum fun r hr ↦ ?_
          have hr_lt : r < 2 * m := Finset.mem_range.1 hr
          rw [Polynomial.coeff_derivative, abs_mul,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ (r : ℝ) + 1), mul_comm]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : r + 1 ≤ 2 * m))
            (abs_nonneg (P.coeff (r + 1)))
        exact hderiv_sum.trans_eq (Finset.mul_sum _ _ _).symm
      have ih := gluePoly_coeff_sum_le m
      calc ∑ j ∈ Finset.range (2 * (m + 1) + 1), |(gluePoly (m + 1)).coeff j|
          ≤ (1 + (2 * m : ℝ)) * ∑ r ∈ Finset.range (2 * m + 1), |P.coeff r| := by linarith
        _ ≤ (2 * ↑(m + 1) + 1 : ℝ) * (2 * m + 1 : ℝ) ^ m := by
            refine mul_le_mul (by push_cast; linarith) ih
              (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
        _ ≤ (2 * ↑(m + 1) + 1 : ℝ) * (2 * ↑(m + 1) + 1 : ℝ) ^ m := by
            refine mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) m) (by positivity)
        _ = (2 * ↑(m + 1) + 1 : ℝ) ^ (m + 1) := (pow_succ' _ m).symm

private theorem abs_iteratedDeriv_expNegInvGlue_le (m : ℕ) (x : ℝ) :
    |iteratedDeriv m expNegInvGlue x| ≤ (2 * m + 1 : ℝ) ^ (3 * m) := by
  rw [iteratedDeriv_expNegInvGlue]
  rcases le_or_gt x 0 with hx | hx
  · rw [expNegInvGlue.zero_of_nonpos hx, mul_zero, abs_zero]
    positivity
  · set y : ℝ := x⁻¹
    have hy_pos : 0 < y := inv_pos.2 hx
    have hglue_eq : expNegInvGlue x = Real.exp (-y) := by
      simp [expNegInvGlue, not_le.2 hx, y]
    rw [hglue_eq, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hev_le : |(gluePoly m).eval y| * Real.exp (-y) ≤
        ((2 * m)! : ℝ) * ∑ j ∈ Finset.range (2 * m + 1), |(gluePoly m).coeff j| := by
      have hdeg := gluePoly_natDegree_le m
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
      calc |∑ j ∈ Finset.range (2 * m + 1), (gluePoly m).coeff j * y ^ j| * Real.exp (-y)
          ≤ (∑ j ∈ Finset.range (2 * m + 1), |(gluePoly m).coeff j| * y ^ j) * Real.exp (-y) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
            rw [abs_mul, abs_of_nonneg (pow_nonneg hy_pos.le j)]
        _ = ∑ j ∈ Finset.range (2 * m + 1),
              |(gluePoly m).coeff j| * (y ^ j * Real.exp (-y)) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ ∑ j ∈ Finset.range (2 * m + 1), |(gluePoly m).coeff j| * ((2 * m)! : ℝ) := by
            refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hj_le : j ≤ 2 * m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
            have hexp_j := Real.pow_div_factorial_le_exp y hy_pos.le j
            have h1 : y ^ j * Real.exp (-y) ≤ (j ! : ℝ) := by
              have h2 := mul_le_mul_of_nonneg_right
                ((div_le_iff₀ (Nat.cast_pos.2 (Nat.factorial_pos j))).1 hexp_j)
                (Real.exp_pos (-y)).le
              have h3 : Real.exp y * (j ! : ℝ) * Real.exp (-y) =
                  (j ! : ℝ) * (Real.exp y * Real.exp (-y)) := by ring
              rwa [h3, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h2
            exact h1.trans (by exact_mod_cast Nat.monotone_factorial hj_le)
        _ = ((2 * m)! : ℝ) * ∑ j ∈ Finset.range (2 * m + 1), |(gluePoly m).coeff j| := by
            rw [← Finset.sum_mul, mul_comm]
    have hfac_pow : ((2 * m)! : ℝ) ≤ (2 * m + 1 : ℝ) ^ (2 * m) := by
      have hnat : (2 * m)! ≤ (2 * m + 1) ^ (2 * m) :=
        (Nat.factorial_le_pow (2 * m)).trans (Nat.pow_le_pow_left (by omega) _)
      exact_mod_cast hnat
    calc |(gluePoly m).eval y| * Real.exp (-y)
        ≤ ((2 * m)! : ℝ) * ∑ j ∈ Finset.range (2 * m + 1), |(gluePoly m).coeff j| := hev_le
      _ ≤ (2 * m + 1 : ℝ) ^ (2 * m) * (2 * m + 1 : ℝ) ^ m :=
          mul_le_mul hfac_pow (gluePoly_coeff_sum_le m)
            (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
      _ = (2 * m + 1 : ℝ) ^ (3 * m) := by rw [← pow_add]; congr 1; omega

/-- Smooth compactly supported bump integrand $s \mapsto \psi_0(s) \psi_0(1 - s)$ on $[0, 1]$
used to build the one-dimensional smooth transition function `psi1`. -/
noncomputable def bumpIntegrand (s : ℝ) : ℝ :=
  expNegInvGlue s * expNegInvGlue (1 - s)

/-- Normalization constant $\int_0^1 \psi_0(s) \psi_0(1 - s)\,ds > 0$ for `psi1`. -/
noncomputable def bumpNormConst : ℝ :=
  ∫ s in (0 : ℝ)..1, bumpIntegrand s

private theorem bumpIntegrand_contDiff : ContDiff ℝ ∞ bumpIntegrand :=
  expNegInvGlue.contDiff.mul (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

private theorem bumpNormConst_pos : 0 < bumpNormConst := by
  dsimp [bumpNormConst]
  rw [intervalIntegral.integral_of_le zero_le_one, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hquarter : ∀ s ∈ Icc (1 / 4 : ℝ) (3 / 4), Real.exp (-8) ≤ bumpIntegrand s := fun s hs ↦ by
    dsimp [bumpIntegrand]
    have hs1 : 0 < s := by linarith [hs.1]
    have hs2 : 0 < 1 - s := by linarith [hs.2]
    simp only [expNegInvGlue, not_le.2 hs1, not_le.2 hs2, ↓reduceIte, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hi1 : s⁻¹ ≤ 4 := by
      rw [inv_le_comm₀ hs1 (by norm_num)]
      linarith [hs.1]
    have hi2 : (1 - s)⁻¹ ≤ 4 := by
      rw [inv_le_comm₀ hs2 (by norm_num)]
      linarith [hs.2]
    linarith
  have hsub_set : Icc (1 / 4 : ℝ) (3 / 4) ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc (by norm_num) (by norm_num)
  have hsub : ∫ _s in Icc (1 / 4 : ℝ) (3 / 4), Real.exp (-8) ≤
      ∫ s in Icc (0 : ℝ) 1, bumpIntegrand s :=
    (setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (bumpIntegrand_contDiff.continuous.integrableOn_Icc.mono_set hsub_set)
      measurableSet_Icc hquarter).trans
      (setIntegral_mono_set bumpIntegrand_contDiff.continuous.integrableOn_Icc
        (ae_of_all _ fun s ↦ mul_nonneg (expNegInvGlue.nonneg s) (expNegInvGlue.nonneg (1 - s)))
        (Eventually.of_forall hsub_set))
  rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (by norm_num), show (3 / 4 : ℝ) - 1 / 4 = 1 / 2 by norm_num] at hsub
  exact lt_of_lt_of_le (by positivity) hsub

/-- Smooth 1D cutoff $\psi_1 : \mathbb{R} \to [0, 1]$ vanishing on $(-\infty, 0]$, equal to $1$ on
$[1, \infty)$, with $|(\psi_1)^{(m)}(u)| \le M_1 \cdot (2m + 1)^{4m}$ for all $m \in \mathbb{N}$. -/
private noncomputable def psi1 (u : ℝ) : ℝ :=
  bumpNormConst⁻¹ * ∫ s in (0 : ℝ)..u, bumpIntegrand s

private theorem hasDerivAt_psi1 (u : ℝ) :
    HasDerivAt psi1 (bumpNormConst⁻¹ * bumpIntegrand u) u :=
  (intervalIntegral.integral_hasDerivAt_right
    (bumpIntegrand_contDiff.continuous.intervalIntegrable 0 u)
    (bumpIntegrand_contDiff.continuous.stronglyMeasurableAtFilter volume (𝓝 u))
    bumpIntegrand_contDiff.continuous.continuousAt).const_mul bumpNormConst⁻¹

private theorem psi1_contDiff : ContDiff ℝ ∞ psi1 := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun u ↦ (hasDerivAt_psi1 u).differentiableAt, ?_⟩
  have hderiv : deriv psi1 = fun u ↦ bumpNormConst⁻¹ * bumpIntegrand u :=
    funext fun u ↦ (hasDerivAt_psi1 u).deriv
  rw [hderiv]
  exact contDiff_const.mul bumpIntegrand_contDiff

private theorem psi1_eq_zero_of_nonpos {u : ℝ} (hu : u ≤ 0) : psi1 u = 0 := by
  dsimp [psi1]
  rw [intervalIntegral.integral_symm,
    intervalIntegral.integral_of_le hu,
    setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
      dsimp [bumpIntegrand]
      rw [expNegInvGlue.zero_of_nonpos hs.2, zero_mul],
    neg_zero, mul_zero]

private theorem psi1_eq_one_of_one_le {u : ℝ} (hu : 1 ≤ u) : psi1 u = 1 := by
  dsimp [psi1]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (bumpIntegrand_contDiff.continuous.intervalIntegrable 0 1)
    (bumpIntegrand_contDiff.continuous.intervalIntegrable 1 u)]
  have htail0 : ∫ s in (1 : ℝ)..u, bumpIntegrand s = 0 := by
    rw [intervalIntegral.integral_of_le hu]
    exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
      dsimp [bumpIntegrand]
      rw [expNegInvGlue.zero_of_nonpos (show 1 - s ≤ 0 by linarith [hs.1]), mul_zero]
  rw [htail0, add_zero]
  exact inv_mul_cancel₀ bumpNormConst_pos.ne'

private theorem psi1_range (u : ℝ) : 0 ≤ psi1 u ∧ psi1 u ≤ 1 := by
  rcases le_total u 0 with hu0 | hu0
  · rw [psi1_eq_zero_of_nonpos hu0]; exact ⟨le_rfl, zero_le_one⟩
  rcases le_total 1 u with hu1 | hu1
  · rw [psi1_eq_one_of_one_le hu1]; exact ⟨zero_le_one, le_rfl⟩
  dsimp [psi1]
  have h0_le : 0 ≤ ∫ s in (0 : ℝ)..u, bumpIntegrand s :=
    intervalIntegral.integral_nonneg hu0 fun s _ ↦
      mul_nonneg (expNegInvGlue.nonneg s) (expNegInvGlue.nonneg (1 - s))
  have h_le_Z : ∫ s in (0 : ℝ)..u, bumpIntegrand s ≤ bumpNormConst := by
    dsimp [bumpNormConst]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (bumpIntegrand_contDiff.continuous.intervalIntegrable 0 u)
      (bumpIntegrand_contDiff.continuous.intervalIntegrable u 1)]
    have hrem_nn : 0 ≤ ∫ s in u..1, bumpIntegrand s :=
      intervalIntegral.integral_nonneg hu1 fun s _ ↦
        mul_nonneg (expNegInvGlue.nonneg s) (expNegInvGlue.nonneg (1 - s))
    linarith
  exact ⟨mul_nonneg (inv_nonneg.2 bumpNormConst_pos.le) h0_le,
    (inv_mul_le_iff₀ bumpNormConst_pos).2 (by linarith)⟩

private theorem contDiff_iteratedDeriv_infty {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ∀ k : ℕ, ContDiff ℝ ∞ (iteratedDeriv k g)
  | 0 => hg
  | k + 1 => by
      rw [iteratedDeriv_succ]
      exact (contDiff_infty_iff_deriv.1 (contDiff_iteratedDeriv_infty hg k)).2

private theorem iteratedDeriv_reflect_glue :
    ∀ (k : ℕ) (u : ℝ),
      iteratedDeriv k (fun s : ℝ ↦ expNegInvGlue (1 - s)) u =
        (-1 : ℝ) ^ k * iteratedDeriv k expNegInvGlue (1 - u)
  | 0, u => by simp
  | k + 1, u => by
      have ih_fn : iteratedDeriv k (fun s : ℝ ↦ expNegInvGlue (1 - s)) =
          fun s : ℝ ↦ (-1 : ℝ) ^ k * iteratedDeriv k expNegInvGlue (1 - s) :=
        funext fun s ↦ iteratedDeriv_reflect_glue k s
      rw [iteratedDeriv_succ, ih_fn]
      have hd_inner : DifferentiableAt ℝ (iteratedDeriv k expNegInvGlue) (1 - u) :=
        (contDiff_iteratedDeriv_infty expNegInvGlue.contDiff k).differentiable (by simp) (1 - u)
      have hd := (hd_inner.hasDerivAt.comp u
        ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u))).const_mul ((-1 : ℝ) ^ k)
      have hd_eq : (fun s : ℝ ↦ (-1 : ℝ) ^ k * iteratedDeriv k expNegInvGlue (1 - s)) =
          fun y : ℝ ↦ (-1 : ℝ) ^ k * (iteratedDeriv k expNegInvGlue ∘ HSub.hSub 1) y := rfl
      rw [hd_eq, hd.deriv, ← iteratedDeriv_succ, pow_succ]
      ring

private theorem iteratedDeriv_succ_psi1 (r : ℕ) (u : ℝ) :
    iteratedDeriv (r + 1) psi1 u =
      bumpNormConst⁻¹ * ∑ i ∈ Finset.range (r + 1),
        (r.choose i : ℝ) * iteratedDeriv i expNegInvGlue u *
          iteratedDeriv (r - i) (fun s ↦ expNegInvGlue (1 - s)) u := by
  rw [iteratedDeriv_succ']
  have hderiv : deriv psi1 = fun s ↦ bumpNormConst⁻¹ * bumpIntegrand s :=
    funext fun s ↦ (hasDerivAt_psi1 s).deriv
  have hrefl_cd : ContDiff ℝ ∞ (fun s : ℝ ↦ expNegInvGlue (1 - s)) :=
    expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)
  have hle_top : (r : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.2 (le_top : (r : ℕ∞) ≤ ⊤)
  have hbi : bumpIntegrand = expNegInvGlue * fun s ↦ expNegInvGlue (1 - s) := rfl
  rw [hderiv, iteratedDeriv_const_mul _ (bumpIntegrand_contDiff.of_le hle_top).contDiffAt,
    hbi,
    iteratedDeriv_mul (expNegInvGlue.contDiff.of_le hle_top).contDiffAt
      (hrefl_cd.of_le hle_top).contDiffAt]

private theorem iteratedDeriv_psi1_eq_zero_of_nonpos (m : ℕ) {u : ℝ} (hu : u ≤ 0) :
    iteratedDeriv m psi1 u = 0 := by
  rcases m with _ | r
  · simpa using psi1_eq_zero_of_nonpos hu
  · rw [iteratedDeriv_succ_psi1]
    suffices h0 : ∑ i ∈ Finset.range (r + 1),
        (r.choose i : ℝ) * iteratedDeriv i expNegInvGlue u *
          iteratedDeriv (r - i) (fun s ↦ expNegInvGlue (1 - s)) u = 0 by
      simp [h0]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [iteratedDeriv_expNegInvGlue i u, expNegInvGlue.zero_of_nonpos hu]
    ring

private theorem iteratedDeriv_psi1_eq_zero_of_one_le {m : ℕ} (hm : 1 ≤ m) {u : ℝ} (hu : 1 ≤ u) :
    iteratedDeriv m psi1 u = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [iteratedDeriv_succ_psi1]
  suffices h0 : ∑ i ∈ Finset.range (r + 1),
      (r.choose i : ℝ) * iteratedDeriv i expNegInvGlue u *
        iteratedDeriv (r - i) (fun s ↦ expNegInvGlue (1 - s)) u = 0 by
    simp [h0]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [iteratedDeriv_reflect_glue, iteratedDeriv_expNegInvGlue (r - i) (1 - u),
    expNegInvGlue.zero_of_nonpos (by linarith : 1 - u ≤ 0)]
  ring

private theorem abs_iteratedDeriv_psi1_le (m : ℕ) (u : ℝ) :
    |iteratedDeriv m psi1 u| ≤ max 1 bumpNormConst⁻¹ * (2 * m + 1 : ℝ) ^ (4 * m) := by
  rcases m with _ | r
  · simp only [iteratedDeriv_zero, mul_zero, pow_zero, mul_one,
      abs_of_nonneg (psi1_range u).1]
    exact (psi1_range u).2.trans (le_max_left 1 _)
  · rw [iteratedDeriv_succ_psi1, abs_mul, abs_of_pos (inv_pos.2 bumpNormConst_pos)]
    set B : ℝ := (2 * ((r + 1 : ℕ) : ℝ) + 1) ^ (3 * (r + 1))
    have hbase_ge3 : (3 : ℝ) ≤ 2 * ((r + 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : 3 ≤ 2 * (r + 1) + 1)
    have hB_nn : 0 ≤ B := by dsimp [B]; positivity
    have hterm_le : ∀ i ∈ Finset.range (r + 1),
        |(r.choose i : ℝ) * iteratedDeriv i expNegInvGlue u *
          iteratedDeriv (r - i) (fun s ↦ expNegInvGlue (1 - s)) u| ≤
          (r.choose i : ℝ) * B := fun i hi ↦ by
      have hi_le : i ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rw [iteratedDeriv_reflect_glue, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
        one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hb1 := abs_iteratedDeriv_expNegInvGlue_le i u
      have hb2 := abs_iteratedDeriv_expNegInvGlue_le (r - i) (1 - u)
      have hprod :
          (2 * (i : ℝ) + 1) ^ (3 * i) * (2 * ((r - i : ℕ) : ℝ) + 1) ^ (3 * (r - i)) ≤ B := by
        calc (2 * (i : ℝ) + 1) ^ (3 * i) * (2 * ((r - i : ℕ) : ℝ) + 1) ^ (3 * (r - i))
            ≤ (2 * ((r + 1 : ℕ) : ℝ) + 1) ^ (3 * i) *
                (2 * ((r + 1 : ℕ) : ℝ) + 1) ^ (3 * (r - i)) := by
              refine mul_le_mul
                (pow_le_pow_left₀ (by positivity)
                  (by exact_mod_cast (by omega : 2 * i + 1 ≤ 2 * (r + 1) + 1)) _)
                (pow_le_pow_left₀ (by positivity)
                  (by exact_mod_cast (by omega : 2 * (r - i) + 1 ≤ 2 * (r + 1) + 1)) _)
                (by positivity) (by positivity)
          _ = (2 * ((r + 1 : ℕ) : ℝ) + 1) ^ (3 * r) := by
              rw [← pow_add]; congr 1; omega
          _ ≤ B := pow_le_pow_right₀ (by linarith [hbase_ge3]) (by omega)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul hb1 hb2 (abs_nonneg _) (by positivity)).trans hprod)
        (Nat.cast_nonneg _)
    have hsum_le : |∑ i ∈ Finset.range (r + 1),
          (r.choose i : ℝ) * iteratedDeriv i expNegInvGlue u *
            iteratedDeriv (r - i) (fun s ↦ expNegInvGlue (1 - s)) u| ≤
        (2 : ℝ) ^ r * B := by
      calc |∑ i ∈ Finset.range (r + 1), _|
          ≤ ∑ i ∈ Finset.range (r + 1),
              |(r.choose i : ℝ) * iteratedDeriv i expNegInvGlue u *
                iteratedDeriv (r - i) (fun s ↦ expNegInvGlue (1 - s)) u| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) * B := Finset.sum_le_sum hterm_le
        _ = (∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ)) * B := (Finset.sum_mul _ _ _).symm
        _ = (2 : ℝ) ^ r * B := by
            congr 1
            exact_mod_cast Nat.sum_range_choose r
    have h2r_le : (2 : ℝ) ^ r * B ≤ (2 * ((r + 1 : ℕ) : ℝ) + 1) ^ (4 * (r + 1)) := by
      calc (2 : ℝ) ^ r * (2 * ((r + 1 : ℕ) : ℝ) + 1) ^ (3 * (r + 1))
          ≤ (2 * ((r + 1 : ℕ) : ℝ) + 1) ^ (r + 1) *
              (2 * ((r + 1 : ℕ) : ℝ) + 1) ^ (3 * (r + 1)) := by
            refine mul_le_mul_of_nonneg_right ?_ hB_nn
            exact (pow_le_pow_left₀ two_pos.le (by linarith [hbase_ge3]) r).trans
              (pow_le_pow_right₀ (by linarith [hbase_ge3]) (Nat.le_succ r))
        _ = (2 * ((r + 1 : ℕ) : ℝ) + 1) ^ (4 * (r + 1)) := by
            rw [← pow_add]; congr 1; omega
    calc bumpNormConst⁻¹ * |∑ i ∈ Finset.range (r + 1), _|
        ≤ max 1 bumpNormConst⁻¹ * ((2 : ℝ) ^ r * B) :=
          mul_le_mul (le_max_right 1 _) hsum_le (abs_nonneg _) (by positivity)
      _ ≤ max 1 bumpNormConst⁻¹ * (2 * ((r + 1 : ℕ) : ℝ) + 1) ^ (4 * (r + 1)) :=
          mul_le_mul_of_nonneg_left h2r_le (by positivity)

private theorem contDiff_finset_prod {α ι : Type*} [NormedAddCommGroup α]
    [NormedSpace ℝ α] (s : Finset ι) {F : ι → α → ℝ} (hF : ∀ i ∈ s, ContDiff ℝ ∞ (F i)) :
    ContDiff ℝ ∞ (fun x ↦ ∏ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | @insert k s hk ih =>
      simp_rw [Finset.prod_insert hk]
      exact (hF k (Finset.mem_insert_self k s)).mul
        (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private theorem contDiff_eval_ofLp {q : ℕ} (i : Fin q) :
    ContDiff ℝ ∞ (fun Y : Euc q ↦ Y.ofLp i) := by
  have heq : (fun Y : Euc q ↦ Y.ofLp i) =
      fun Y : Euc q ↦ innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) Y := by
    funext Y
    simp [EuclideanSpace.inner_single_left]
  rw [heq]
  exact (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff

private theorem iteratedDeriv_comp_linear (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (a : ℝ) :
    ∀ (m : ℕ) (x : ℝ), iteratedDeriv m (fun t : ℝ ↦ g (a * t)) x = a ^ m * iteratedDeriv m g (a * x)
  | 0, x => by simp
  | m + 1, x => by
      have ih_fn : iteratedDeriv m (fun t : ℝ ↦ g (a * t)) =
          fun t : ℝ ↦ a ^ m * iteratedDeriv m g (a * t) :=
        funext fun t ↦ iteratedDeriv_comp_linear g hg a m t
      rw [iteratedDeriv_succ, ih_fn]
      have hd_in : DifferentiableAt ℝ (iteratedDeriv m g) (a * x) :=
        (contDiff_iteratedDeriv_infty hg m).differentiable (by simp) (a * x)
      have hd := (hd_in.hasDerivAt.comp x ((hasDerivAt_id x).const_mul a)).const_mul (a ^ m)
      have hd_eq : (fun t : ℝ ↦ a ^ m * iteratedDeriv m g (a * t)) =
          fun y : ℝ ↦ a ^ m * (iteratedDeriv m g ∘ HMul.hMul a) y := rfl
      rw [hd_eq, hd.deriv, ← iteratedDeriv_succ, pow_succ]
      ring

/-- Coordinate derivative of a separable product $\prod_{i=1}^q h_i(X_i)$ along a word $\alpha$. -/
private theorem coordinateDeriv_prod_separable {q : ℕ} (h : Fin q → ℝ → ℝ)
    (hh : ∀ i, ContDiff ℝ ∞ (h i)) :
    ∀ (α : List (Fin q)) (X : Euc q),
      TauCeti.coordinateDeriv α (fun Y : Euc q ↦ ∏ i : Fin q, h i (Y.ofLp i)) X =
        ∏ i : Fin q, iteratedDeriv (α.count i) (h i) (X.ofLp i)
  | [], X => by simp
  | j :: js, X => by
      have ih_fn : TauCeti.coordinateDeriv js (fun Y : Euc q ↦ ∏ i : Fin q, h i (Y.ofLp i)) =
          fun Y : Euc q ↦ ∏ i : Fin q, iteratedDeriv (js.count i) (h i) (Y.ofLp i) :=
        funext fun Y ↦ coordinateDeriv_prod_separable h hh js Y
      rw [TauCeti.coordinateDeriv_cons, ih_fn]
      let G : Euc q → ℝ := fun Y ↦ ∏ i : Fin q, iteratedDeriv (js.count i) (h i) (Y.ofLp i)
      have hG_smooth : ContDiff ℝ ∞ G :=
        contDiff_finset_prod Finset.univ fun i _ ↦
          (contDiff_iteratedDeriv_infty (hh i) (js.count i)).comp (contDiff_eval_ofLp i)
      have hline : HasDerivAt (fun t : ℝ ↦ X + t • EuclideanSpace.single j (1 : ℝ))
          (EuclideanSpace.single j (1 : ℝ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add
          X
      have hd_comp := (hG_smooth.differentiable (by simp)
        (X + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ))).hasFDerivAt.comp_hasDerivAt 0 hline
      simp only [zero_smul, add_zero] at hd_comp
      let C_rest : ℝ := ∏ i ∈ Finset.univ.erase j, iteratedDeriv (js.count i) (h i) (X.ofLp i)
      have hG_line : (fun t : ℝ ↦ G (X + t • EuclideanSpace.single j (1 : ℝ))) =
          fun t : ℝ ↦ iteratedDeriv (js.count j) (h j) (X.ofLp j + t) * C_rest := by
        funext t
        dsimp [G, C_rest]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        congr 1
        · simp
        · refine Finset.prod_congr rfl fun i hi ↦ ?_
          have hij : i ≠ j := (Finset.mem_erase.1 hi).1
          simp [hij]
      have hd_1d : HasDerivAt
          (fun t : ℝ ↦ iteratedDeriv (js.count j) (h j) (X.ofLp j + t) * C_rest)
          (iteratedDeriv (js.count j + 1) (h j) (X.ofLp j) * C_rest) 0 := by
        have hin := ((contDiff_iteratedDeriv_infty (hh j) (js.count j)).differentiable (by simp)
          (X.ofLp j + 0)).hasDerivAt.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (X.ofLp j))
        simp only [add_zero, mul_one, ← iteratedDeriv_succ] at hin
        simpa using hin.mul_const C_rest
      have hcomp_eq : G ∘ (fun t : ℝ ↦ X + t • EuclideanSpace.single j (1 : ℝ)) =
          fun t : ℝ ↦ G (X + t • EuclideanSpace.single j (1 : ℝ)) := rfl
      have heq_val : fderiv ℝ G X (EuclideanSpace.single j (1 : ℝ)) =
          iteratedDeriv (js.count j + 1) (h j) (X.ofLp j) * C_rest := by
        rw [← hd_comp.deriv, hcomp_eq, hG_line, hd_1d.deriv]
      change fderiv ℝ G X (EuclideanSpace.single j (1 : ℝ)) = _
      rw [heq_val, ← Finset.mul_prod_erase Finset.univ
        (fun i ↦ iteratedDeriv ((j :: js).count i) (h i) (X.ofLp i)) (Finset.mem_univ j)]
      congr 1
      · rw [List.count_cons_self]
      · refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hji : j ≠ i := Ne.symm (Finset.mem_erase.1 hi).1
        rw [List.count_cons_of_ne hji]

/-- Sign factor $+1$ (`true`) or $-1$ (`false`) of an orthant coordinate. -/
@[expose]
def orthantSign (b : Bool) : ℝ :=
  if b then 1 else -1

/-- Open orthant $\{X \in \mathbb{R}^q : \forall i, \sigma_{b_i} X_i > 0\}$ indexed by
$b \in \{0, 1\}^q$. -/
@[expose]
def openOrthant {q : ℕ} (b : Fin q → Bool) : Set (Euc q) :=
  {X : Euc q | ∀ i : Fin q, 0 < orthantSign (b i) * X.ofLp i}

/-- Coordinate sign pattern `i ↦ decide (0 < X_i)` of `X ∈ ℝ^q`. -/
@[expose]
noncomputable def signPattern {q : ℕ} (X : Euc q) (i : Fin q) : Bool :=
  decide (0 < X.ofLp i)

/-- A subset $\mathcal{O} \subseteq \mathbb{R}^q$ is a union of orthants if its intersection with
the complement of the coordinate hyperplanes $\{X : \forall i, X_i \ne 0\}$ is a union of open
orthants $\bigsqcup_{b \in S} \mathrm{openOrthant}(b) \subseteq \mathcal{O}$ (covering both open
orthant unions and half-closed query orthant unions $\{X : \mathrm{decideOut}(\mathbf{1}[X_t \le
0]) = \mathrm{true}\}$). -/
def IsUnionOfOrthants {q : ℕ} (O : Set (Euc q)) : Prop :=
  ∃ S : Finset (Fin q → Bool),
    (∀ b ∈ S, openOrthant b ⊆ O) ∧
    (∀ X ∈ O, (∀ i : Fin q, X.ofLp i ≠ 0) → signPattern X ∈ S)

theorem isUnionOfOrthants_decide_nonpos {q : ℕ} (decideOut : (Fin q → Bool) → Bool) :
    IsUnionOfOrthants {X : Euc q | decideOut (fun t ↦ decide (X.ofLp t ≤ 0)) = true} := by
  classical
  refine ⟨Finset.univ.filter (fun b : Fin q → Bool ↦ decideOut (fun t ↦ !b t) = true),
    fun b hb X hX ↦ ?_, fun X hX hne ↦ ?_⟩
  · have hdec : (fun t : Fin q ↦ decide (X.ofLp t ≤ 0)) = fun t ↦ !b t := by
      funext t
      have ht := hX t
      cases hbt : b t
      · simp only [orthantSign, hbt, Bool.false_eq_true, ↓reduceIte, neg_one_mul, neg_pos] at ht
        simp [ht.le]
      · simp only [orthantSign, hbt, ↓reduceIte, one_mul] at ht
        simp [not_le.2 ht]
    change decideOut (fun t ↦ decide (X.ofLp t ≤ 0)) = true
    rw [hdec]
    exact (Finset.mem_filter.1 hb).2
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have hdec : (fun t : Fin q ↦ !(signPattern X t)) = fun t ↦ decide (X.ofLp t ≤ 0) := by
      funext t
      dsimp [signPattern]
      rcases lt_or_gt_of_ne (hne t) with hlt | hgt
      · simp [hlt.le, not_lt.2 hlt.le]
      · simp [hgt, not_le.2 hgt]
    rw [hdec]
    exact hX

private theorem abs_orthantSign (b : Bool) : |orthantSign b| = 1 := by
  cases b <;> simp [orthantSign]

private theorem orthantSign_signPattern_mul {x : ℝ} (hx : x ≠ 0) :
    orthantSign (decide (0 < x)) * x = |x| := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · simp [orthantSign, not_lt.2 hlt.le, abs_of_neg hlt]
  · simp [orthantSign, hgt, abs_of_pos hgt]

private theorem orthantSign_ne_signPattern_neg {x : ℝ} (hx : x ≠ 0) {b : Bool}
    (hb : b ≠ decide (0 < x)) : orthantSign b * x < 0 := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have hdec : decide (0 < x) = false := decide_eq_false (not_lt.2 hlt.le)
    have hbt : b = true := by cases b <;> simp_all
    simp [orthantSign, hbt, hlt]
  · have hdec : decide (0 < x) = true := decide_eq_true hgt
    have hbf : b = false := by cases b <;> simp_all
    simp [orthantSign, hbf, hgt]

/-- Explicit $k^{O(k)}$ derivative bound factor $\mathfrak{f}(k) = (\max(1, Z^{-1}) (2k + 1)^4)^k$
for Proposition 35 (`product-mollifier`, `two-sided-nonadaptive.tex:115`). -/
@[expose]
noncomputable def mollifierDerivFactor (k : ℕ) : ℝ :=
  (max 1 bumpNormConst⁻¹ * (2 * k + 1 : ℝ) ^ 4) ^ k

theorem mollifierDerivFactor_pos (k : ℕ) : 0 < mollifierDerivFactor k := by
  dsimp [mollifierDerivFactor]; positivity

/-- **Proposition 35 (`product-mollifier`, `two-sided-nonadaptive.tex:107-121`,
[CDST15, Proposition 4.3])**:
for any union of orthants $\mathcal{O} \subseteq \mathbb{R}^q$ and any $\varepsilon > 0$, there
exists a smooth function $\Psi_{\mathcal{O}} : \mathbb{R}^q \to [0, 1]$ satisfying:
1. $\Psi_{\mathcal{O}}(X) = 0$ for all $X \notin \mathcal{O}$;
2. $\Psi_{\mathcal{O}}(X) = 1$ for all $X \in \mathcal{O}$ with $\min_i |X_i| \ge \varepsilon$;
3. $|\Psi_{\mathcal{O}}^{(J)}(X)| \le \mathfrak{f}(k) \cdot \varepsilon^{-k}$ whenever $|J| = k$,
   where $\mathfrak{f}(k) = (\max(1, Z^{-1}) (2k + 1)^4)^k = k^{O(k)}$ depends only on $k$;
4. $\Psi_{\mathcal{O}}^{(J)}(X) \ne 0$ only if $X \in \mathcal{O}$ and $|X_i| \le \varepsilon$
   for all $i$ with $J_i \ne 0$. -/
theorem product_mollifier {q : ℕ} {O : Set (Euc q)} (hO : IsUnionOfOrthants O)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Ψ : Euc q → ℝ,
      ContDiff ℝ ∞ Ψ ∧
      (∀ X : Euc q, 0 ≤ Ψ X ∧ Ψ X ≤ 1) ∧
      (∀ X ∉ O, Ψ X = 0) ∧
      (∀ X ∈ O, (∀ i : Fin q, ε ≤ |X.ofLp i|) → Ψ X = 1) ∧
      (∀ (k : ℕ) (J : Fin q → ℕ), multiIndexOrder J = k → ∀ X : Euc q,
        |multiIndexDeriv J Ψ X| ≤ mollifierDerivFactor k / ε ^ k) ∧
      (∀ (J : Fin q → ℕ) (X : Euc q), multiIndexDeriv J Ψ X ≠ 0 →
        X ∈ O ∧ ∀ i : Fin q, J i ≠ 0 → |X.ofLp i| ≤ ε) := by
  classical
  obtain ⟨S, hS_sub, hS_mem⟩ := hO
  let term : (Fin q → Bool) → Euc q → ℝ := fun b X ↦
    ∏ i : Fin q, psi1 ((orthantSign (b i) / ε) * X.ofLp i)
  let Ψ : Euc q → ℝ := fun X ↦ ∑ b ∈ S, term b X
  have hterm_smooth : ∀ b : Fin q → Bool, ContDiff ℝ ∞ (term b) := fun b ↦
    contDiff_finset_prod Finset.univ fun i _ ↦
      (psi1_contDiff.comp (contDiff_const.mul (contDiff_eval_ofLp i)))
  have hΨ_smooth : ContDiff ℝ ∞ Ψ :=
    ContDiff.sum fun b _ ↦ hterm_smooth b
  have hterm_deriv : ∀ (J : Fin q → ℕ) (b : Fin q → Bool) (X : Euc q),
      multiIndexDeriv J (term b) X =
        ∏ i : Fin q,
          (orthantSign (b i) / ε) ^ (J i) *
            iteratedDeriv (J i) psi1 ((orthantSign (b i) / ε) * X.ofLp i) := by
    intro J b X
    rw [multiIndexDeriv, coordinateDeriv_prod_separable
      (fun i t ↦ psi1 ((orthantSign (b i) / ε) * t))
      (fun i ↦ psi1_contDiff.comp (contDiff_const.mul contDiff_id))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [count_multiIndexWord, iteratedDeriv_comp_linear psi1 psi1_contDiff]
  have hΨ_deriv : ∀ (J : Fin q → ℕ) (X : Euc q),
      multiIndexDeriv J Ψ X = ∑ b ∈ S, multiIndexDeriv J (term b) X := by
    intro J X
    have heq : Ψ = ∑ b ∈ S, term b := funext fun Y ↦ (Finset.sum_apply Y S term).symm
    rw [multiIndexDeriv, heq,
      TauCeti.coordinateDeriv_sum (multiIndexWord J)
        (fun b _ ↦ (hterm_smooth b).of_le (by simp)),
      Finset.sum_apply]
    rfl
  have hterm_zero_of_coord_zero : ∀ (J : Fin q → ℕ) (b : Fin q → Bool) {X : Euc q} {i₀ : Fin q},
      X.ofLp i₀ = 0 → multiIndexDeriv J (term b) X = 0 := by
    intro J b X i₀ hi0
    rw [hterm_deriv]
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rw [hi0, mul_zero, iteratedDeriv_psi1_eq_zero_of_nonpos _ le_rfl, mul_zero]
  have hterm_zero_of_ne_sign : ∀ (J : Fin q → ℕ) {b : Fin q → Bool} {X : Euc q},
      (∀ i : Fin q, X.ofLp i ≠ 0) → b ≠ signPattern X →
        multiIndexDeriv J (term b) X = 0 := by
    intro J b X hne hb_ne
    have hex_i : ∃ i : Fin q, b i ≠ signPattern X i := by
      by_contra hall; push Not at hall; exact hb_ne (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex_i
    rw [hterm_deriv]
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    have hneg : (orthantSign (b i₀) / ε) * X.ofLp i₀ < 0 := by
      rw [div_mul_eq_mul_div]
      exact div_neg_of_neg_of_pos (orthantSign_ne_signPattern_neg (hne i₀) hi₀) hε
    rw [iteratedDeriv_psi1_eq_zero_of_nonpos _ hneg.le, mul_zero]
  refine ⟨Ψ, hΨ_smooth, ?_, ?_, ?_, ?_, ?_⟩
  · intro X
    by_cases hex0 : ∃ i : Fin q, X.ofLp i = 0
    · obtain ⟨i₀, hi₀⟩ := hex0
      have h0 : Ψ X = 0 := Finset.sum_eq_zero fun b _ ↦
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [hi₀, mul_zero,
          psi1_eq_zero_of_nonpos le_rfl])
      rw [h0]; exact ⟨le_rfl, zero_le_one⟩
    · push Not at hex0
      have hw0 : multiIndexWord (fun _ : Fin q ↦ 0) = [] := by simp [multiIndexWord]
      have hsingle : ∀ b ∈ S, b ≠ signPattern X → term b X = 0 := fun b _ hne_b ↦ by
        have h := hterm_zero_of_ne_sign (fun _ ↦ 0) hex0 hne_b
        rwa [multiIndexDeriv, hw0, TauCeti.coordinateDeriv_nil] at h
      by_cases hbS : signPattern X ∈ S
      · dsimp only [Ψ]
        rw [Finset.sum_eq_single (signPattern X) (fun b hb hne_b ↦ hsingle b hb hne_b)
          (fun hnot ↦ False.elim (hnot hbS))]
        have hprod_le1 : ∀ T : Finset (Fin q),
            ∏ i ∈ T, psi1 ((orthantSign (signPattern X i) / ε) * X.ofLp i) ≤ 1 := fun T ↦ by
          induction T using Finset.induction_on with
          | empty => simp
          | @insert k T hk ih =>
              rw [Finset.prod_insert hk]
              have hk_bd := psi1_range ((orthantSign (signPattern X k) / ε) * X.ofLp k)
              have hT_nn : 0 ≤ ∏ i ∈ T, psi1 ((orthantSign (signPattern X i) / ε) * X.ofLp i) :=
                Finset.prod_nonneg fun i _ ↦ (psi1_range _).1
              nlinarith [hk_bd.1, hk_bd.2]
        exact ⟨Finset.prod_nonneg fun i _ ↦ (psi1_range _).1, hprod_le1 Finset.univ⟩
      · have h0 : Ψ X = 0 := Finset.sum_eq_zero fun b hb ↦
          hsingle b hb (fun heq ↦ hbS (heq ▸ hb))
        rw [h0]; exact ⟨le_rfl, zero_le_one⟩
  · intro X hXO
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hnot_open : X ∉ openOrthant b := fun hmem ↦ hXO (hS_sub b hb hmem)
    simp only [openOrthant, Set.mem_ofPred_eq, not_forall, not_lt] at hnot_open
    obtain ⟨i₀, hi₀⟩ := hnot_open
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rw [div_mul_eq_mul_div]
    exact psi1_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hi₀ hε.le)
  · intro X hXO hmin
    have hne : ∀ i : Fin q, X.ofLp i ≠ 0 := fun i h0 ↦ by
      have := hmin i; rw [h0, abs_zero] at this; linarith
    have hbS : signPattern X ∈ S := hS_mem X hXO hne
    have hw0 : multiIndexWord (fun _ : Fin q ↦ 0) = [] := by simp [multiIndexWord]
    dsimp only [Ψ]
    rw [Finset.sum_eq_single (signPattern X)
      (fun b _ hne_b ↦ by
        have h := hterm_zero_of_ne_sign (fun _ ↦ 0) hne hne_b
        rwa [multiIndexDeriv, hw0, TauCeti.coordinateDeriv_nil] at h)
      (fun hnot ↦ False.elim (hnot hbS))]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    dsimp only [signPattern]
    rw [div_mul_eq_mul_div, orthantSign_signPattern_mul (hne i)]
    exact psi1_eq_one_of_one_le ((one_le_div hε).2 (hmin i))
  · intro k J hJk X
    rw [hΨ_deriv]
    by_cases hex0 : ∃ i : Fin q, X.ofLp i = 0
    · obtain ⟨i₀, hi₀⟩ := hex0
      rw [Finset.sum_eq_zero fun b _ ↦ hterm_zero_of_coord_zero J b hi₀, abs_zero]
      exact div_nonneg (mollifierDerivFactor_pos k).le (pow_nonneg hε.le k)
    · push Not at hex0
      by_cases hbS : signPattern X ∈ S
      · rw [Finset.sum_eq_single (signPattern X)
          (fun b _ hne_b ↦ hterm_zero_of_ne_sign J hex0 hne_b)
          (fun hnot ↦ False.elim (hnot hbS)), hterm_deriv, Finset.abs_prod]
        set M1 : ℝ := max 1 bumpNormConst⁻¹ * (2 * k + 1 : ℝ) ^ 4
        have hM1_ge1 : 1 ≤ M1 := by
          dsimp [M1]
          exact one_le_mul_of_one_le_of_one_le (le_max_left 1 _)
            (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]))
        have hfac_bound : ∀ i : Fin q,
            |(orthantSign (signPattern X i) / ε) ^ (J i) *
              iteratedDeriv (J i) psi1 ((orthantSign (signPattern X i) / ε) * X.ofLp i)| ≤
              (M1 / ε) ^ (J i) := fun i ↦ by
          rw [abs_mul, abs_pow, abs_div, abs_orthantSign, abs_of_pos hε]
          rcases Nat.eq_zero_or_pos (J i) with hJi0 | hJi_pos
          · rw [hJi0, pow_zero, pow_zero, one_mul, iteratedDeriv_zero,
              abs_of_nonneg (psi1_range _).1]
            exact (psi1_range _).2
          · have hJi_le_k : J i ≤ k := by
              rw [← hJk]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
            have hpsi_bd := abs_iteratedDeriv_psi1_le (J i)
              ((orthantSign (signPattern X i) / ε) * X.ofLp i)
            have hbase_le : max 1 bumpNormConst⁻¹ * (2 * J i + 1 : ℝ) ^ (4 * J i) ≤
                M1 ^ (J i) := by
              calc max 1 bumpNormConst⁻¹ * (2 * J i + 1 : ℝ) ^ (4 * J i)
                  ≤ (max 1 bumpNormConst⁻¹) ^ (J i) * ((2 * k + 1 : ℝ) ^ 4) ^ (J i) := by
                    refine mul_le_mul
                      (le_self_pow₀ (le_max_left 1 _) hJi_pos.ne') ?_
                      (by positivity) (by positivity)
                    rw [← pow_mul]
                    exact pow_le_pow_left₀ (by positivity)
                      (by exact_mod_cast (by omega : 2 * J i + 1 ≤ 2 * k + 1)) _
                _ = M1 ^ (J i) := by dsimp [M1]; rw [mul_pow]
            calc (1 / ε) ^ (J i) * |iteratedDeriv (J i) psi1 _|
                ≤ (1 / ε) ^ (J i) * (M1 ^ (J i)) :=
                  mul_le_mul_of_nonneg_left (hpsi_bd.trans hbase_le) (by positivity)
              _ = (M1 / ε) ^ (J i) := by rw [← mul_pow, one_div_mul_eq_div]
        calc ∏ i : Fin q, |(orthantSign (signPattern X i) / ε) ^ (J i) *
                iteratedDeriv (J i) psi1 ((orthantSign (signPattern X i) / ε) * X.ofLp i)|
            ≤ ∏ i : Fin q, (M1 / ε) ^ (J i) := by
              gcongr with i
              exact hfac_bound i
          _ = (M1 / ε) ^ (∑ i : Fin q, J i) := Finset.prod_pow_eq_pow_sum _ _ _
          _ = mollifierDerivFactor k / ε ^ k := by
              rw [show ∑ i : Fin q, J i = k from hJk, div_pow, mollifierDerivFactor]
      · rw [Finset.sum_eq_zero fun b hb ↦
          hterm_zero_of_ne_sign J hex0 (fun heq ↦ hbS (heq ▸ hb)), abs_zero]
        exact div_nonneg (mollifierDerivFactor_pos k).le (pow_nonneg hε.le k)
  · intro J X hne_deriv
    rw [hΨ_deriv] at hne_deriv
    have hne_coord : ∀ i : Fin q, X.ofLp i ≠ 0 := fun i hi0 ↦
      hne_deriv (Finset.sum_eq_zero fun b _ ↦ hterm_zero_of_coord_zero J b hi0)
    have hbS : signPattern X ∈ S := by
      by_contra hnot
      exact hne_deriv (Finset.sum_eq_zero fun b hb ↦
        hterm_zero_of_ne_sign J hne_coord (fun heq ↦ hnot (heq ▸ hb)))
    have hX_open : X ∈ openOrthant (signPattern X) := fun i ↦ by
      rw [signPattern, orthantSign_signPattern_mul (hne_coord i)]
      exact abs_pos.2 (hne_coord i)
    refine ⟨hS_sub (signPattern X) hbS hX_open, fun i hJi_ne ↦ ?_⟩
    by_contra! hgt_ε
    apply hne_deriv
    rw [Finset.sum_eq_single (signPattern X)
      (fun b _ hne_b ↦ hterm_zero_of_ne_sign J hne_coord hne_b)
      (fun hnot ↦ False.elim (hnot hbS)), hterm_deriv]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have hge1 : 1 ≤ (orthantSign (signPattern X i) / ε) * X.ofLp i := by
      rw [div_mul_eq_mul_div, signPattern, orthantSign_signPattern_mul (hne_coord i)]
      exact (one_le_div hε).2 hgt_ε.le
    rw [iteratedDeriv_psi1_eq_zero_of_one_le (Nat.pos_of_ne_zero hJi_ne) hge1, mul_zero]

/-! ### Section 6.1.3: Clipping (`two-sided-nonadaptive.tex:125`) -/

/-- Clipping indicator $\mathrm{clip}_C : \mathbb{R}^n \to \{0, 1\}$
(`two-sided-nonadaptive.tex:125`), returning `true` iff $\|x\| \le \sqrt{n} + C$. -/
@[expose]
noncomputable def clipBall {n : ℕ} (C : ℝ) (x : Euc n) : Bool :=
  decide (‖x‖ ≤ √(n : ℝ) + C)

theorem clipBall_eq_true_iff {n : ℕ} {C : ℝ} {x : Euc n} :
    clipBall C x = true ↔ ‖x‖ ≤ √(n : ℝ) + C :=
  decide_eq_true_iff

end Papers.arxiv_2410_17958
