module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evripidis Bampis, Bruno Escoffier, Michalis
   Xefteris, "Parsimonious Learning-Augmented Approximations for Dense Instances of
   $\mathcal{NP}$-hard Problems", arXiv:2402.02062, https://arxiv.org/abs/2402.02062. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_02062.GeneralPIP
import CslibFrontier.Probability.PMF.Event
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5 & Appendix B: `Max-k-SAT` and `Max-HYPERCUT(d)` (`arXiv:2402.02062`)

This module formalizes the `Max-k-SAT` application (`\label{applications}`, `main.tex:426-439`) and
the `Max-HYPERCUT(d)` application (`\label{appsec:app}`, `main.tex:708-711`) of `arXiv:2402.02062`,
together with shared combinatorial and multilinear polynomial helpers reused by
`Papers.arxiv_2402_02062.GraphApplications`:

## Main definitions

* `Papers.arxiv_2402_02062.clausePoly`, `Papers.arxiv_2402_02062.maxKSatPoly`,
  `Papers.arxiv_2402_02062.maxKSatPIP`, `Papers.arxiv_2402_02062.maxKSatVal`,
  `Papers.arxiv_2402_02062.maxKSatOpt`: `Max-k-SAT` arithmetization (`main.tex:429-431`).
* `Papers.arxiv_2402_02062.hyperedgePoly`, `Papers.arxiv_2402_02062.hyperedgeCut`,
  `Papers.arxiv_2402_02062.maxHypercutPoly`, `Papers.arxiv_2402_02062.maxHypercutPIP`,
  `Papers.arxiv_2402_02062.maxHypercutVal`, `Papers.arxiv_2402_02062.maxHypercutOpt`:
  `Max-HYPERCUT(d)` formulation on `TauCeti.UniformHypergraph d (Fin n)` (`main.tex:708-711`).

## Main results

* `Papers.arxiv_2402_02062.isSmooth_maxKSatPoly`, `Papers.arxiv_2402_02062.maxKSatOpt_ge`,
  `Papers.arxiv_2402_02062.laPtas_maxKSat_approx`: smoothness, averaging lower bound
  `(|OPT| ≥ (1 - 2^{-k})(m - k * 2^k * n^{k-1}))`, and multiplicative `\textsc{LA-PTAS}` guarantee
  for dense `Max-k-SAT`.
* `Papers.arxiv_2402_02062.isSmooth_maxHypercutPoly`,
  `Papers.arxiv_2402_02062.maxHypercutOpt_ge`,
  `Papers.arxiv_2402_02062.laPtas_maxHypercut_approx`: `2`-smoothness, random-cut lower bound
  `(|OPT| ≥ (1 - 2^{-(d-1)}) δ n^d)`, and multiplicative `\textsc{LA-PTAS}` guarantee for dense
  `Max-HYPERCUT(d)`.
-/

public section

namespace Papers.arxiv_2402_02062

open scoped BigOperators

/-! ### Shared Combinatorial and Multilinear Polynomial Helpers -/

/-- Binomial coefficient upper bound `m.choose r ≤ m ^ r`. -/
theorem choose_le_pow_self (m : ℕ) : ∀ r : ℕ, m.choose r ≤ m ^ r
  | 0 => by simp
  | r + 1 => by
      have h := Nat.choose_succ_right_eq m r
      have ih := choose_le_pow_self m r
      have h1 : m.choose (r + 1) ≤ m.choose (r + 1) * (r + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos r)
      have h2 : m.choose r * (m - r) ≤ m ^ r * m :=
        Nat.mul_le_mul ih (Nat.sub_le m r)
      rw [pow_succ]
      omega

/-- Counting `d`-element subsets of `Fin n` containing a fixed subset `S` of cardinality `r ≤ d`:
exact value `(n - r).choose (d - r)`. -/
theorem card_superset_powersetCard {n d : ℕ} (S : Finset (Fin n)) (hSd : S.card ≤ d) :
    (((Finset.univ : Finset (Fin n)).powersetCard d).filter fun e ↦ S ⊆ e).card =
      (n - S.card).choose (d - S.card) := by
  classical
  let base : Finset (Fin n) := Finset.univ \ S
  have hbase_card : base.card = n - S.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S), Finset.card_univ,
      Fintype.card_fin]
  have hbij : (((Finset.univ : Finset (Fin n)).powersetCard d).filter fun e ↦ S ⊆ e).card =
      (base.powersetCard (d - S.card)).card := by
    refine Finset.card_bij (fun e _ ↦ e \ S) ?_ ?_ ?_
    · intro e he
      rw [Finset.mem_filter, Finset.mem_powersetCard] at he
      rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro x hx
        rw [Finset.mem_sdiff] at hx ⊢
        exact ⟨Finset.mem_univ x, hx.2⟩
      · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr he.2, he.1.2]
    · intro e₁ he₁ e₂ he₂ heq
      have hS1 : S ⊆ e₁ := (Finset.mem_filter.mp he₁).2
      have hS2 : S ⊆ e₂ := (Finset.mem_filter.mp he₂).2
      rw [← Finset.sdiff_union_of_subset hS1, ← Finset.sdiff_union_of_subset hS2, heq]
    · intro t ht
      rw [Finset.mem_powersetCard] at ht
      have hdisj : Disjoint t S := by
        rw [Finset.disjoint_left]
        intro x hxt hxS
        exact (Finset.mem_sdiff.mp (ht.1 hxt)).2 hxS
      refine ⟨t ∪ S, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_right⟩
        rw [Finset.card_union_of_disjoint hdisj, ht.2]
        omega
      · exact Finset.union_sdiff_cancel_right hdisj
  rw [hbij, Finset.card_powersetCard, hbase_card]

/-- Counting Boolean vectors `a : Fin n → Bool` that are `false` on `P` and `true` on `N`
(for disjoint `P, N : Finset (Fin n)`): exact value `2 ^ (n - (P.card + N.card))`. -/
private theorem card_bool_agree_on {n : ℕ} {P N : Finset (Fin n)} (hdisj : Disjoint P N) :
    ((Finset.univ : Finset (Fin n → Bool)).filter fun a ↦
      (∀ i ∈ P, a i = false) ∧ (∀ j ∈ N, a j = true)).card =
      2 ^ (n - (P.card + N.card)) := by
  classical
  let U : Finset (Fin n) := P ∪ N
  have hU_card : U.card = P.card + N.card := Finset.card_union_of_disjoint hdisj
  let S : Finset (Fin n → Bool) := (Finset.univ : Finset (Fin n → Bool)).filter fun a ↦
    (∀ i ∈ P, a i = false) ∧ (∀ j ∈ N, a j = true)
  let R : Finset ({x : Fin n // x ∉ U} → Bool) := Finset.univ
  have hbij : S.card = R.card := by
    refine Finset.card_bij (fun a _ x ↦ a x.1) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a₁ ha₁ a₂ ha₂ heq
      have h1 := (Finset.mem_filter.mp ha₁).2
      have h2 := (Finset.mem_filter.mp ha₂).2
      funext i
      by_cases hiP : i ∈ P
      · rw [h1.1 i hiP, h2.1 i hiP]
      · by_cases hiN : i ∈ N
        · rw [h1.2 i hiN, h2.2 i hiN]
        · have hiU : i ∉ U := by simp [U, hiP, hiN]
          exact congrFun heq ⟨i, hiU⟩
    · intro f _
      let a : Fin n → Bool := fun i ↦
        if hiP : i ∈ P then false
        else if hiN : i ∈ N then true
        else f ⟨i, by simp [U, hiP, hiN]⟩
      refine ⟨a, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ a, fun i hiP ↦ ?_, fun j hjN ↦ ?_⟩
        · simp [a, hiP]
        · have hjP : j ∉ P := Finset.disjoint_right.mp hdisj hjN
          simp [a, hjP, hjN]
      · funext ⟨i, hiU⟩
        have hiP : i ∉ P := fun h ↦ hiU (Finset.mem_union_left N h)
        have hiN : i ∉ N := fun h ↦ hiU (Finset.mem_union_right P h)
        simp [a, hiP, hiN]
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
  have hcompl_card : Fintype.card {x : Fin n // x ∉ U} = n - U.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  rw [hcompl_card, hU_card]

/-- Monomial representation of a squarefree product `∏ i ∈ A, X i`. -/
private theorem prod_X_eq_monomial {n : ℕ} (A : Finset (Fin n)) :
    (∏ i ∈ A, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ)) =
      MvPolynomial.monomial (∑ i ∈ A, Finsupp.single i 1) 1 := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]

/-- Indicator exponent vector `∑ i ∈ A, single i 1` evaluates to `1` on `A` and `0` outside `A`. -/
private theorem sum_single_apply {n : ℕ} (A : Finset (Fin n)) (x : Fin n) :
    (∑ i ∈ A, Finsupp.single i (1 : ℕ)) x = if x ∈ A then 1 else 0 := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finsupp.add_apply, ih]
    by_cases hxa : x = a
    · subst hxa
      simp [ha]
    · simp [Finsupp.single_eq_of_ne hxa, hxa]

/-- Support of `∑ i ∈ A, single i 1` is `A`. -/
private theorem support_sum_single {n : ℕ} (A : Finset (Fin n)) :
    (∑ i ∈ A, Finsupp.single i (1 : ℕ)).support = A := by
  ext x
  rw [Finsupp.mem_support_iff, sum_single_apply]
  split_ifs with h <;> simp [h]

/-- Binomial expansion of `∏ i ∈ P, (1 - X i)` into signed squarefree monomials. -/
private theorem prod_one_sub_X_eq_sum {n : ℕ} (P : Finset (Fin n)) :
    (∏ i ∈ P, (1 - (MvPolynomial.X i : MvPolynomial (Fin n) ℝ))) =
      ∑ A ∈ P.powerset,
        MvPolynomial.monomial (∑ i ∈ A, Finsupp.single i 1) ((-1 : ℝ) ^ A.card) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, sub_mul, one_mul, Finset.mul_sum, Finset.powerset_insert,
      Finset.sum_union]
    · rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun A hA ↦ ?_
        have haA : a ∉ A := fun h ↦ ha (Finset.mem_powerset.mp hA h)
        rw [Finset.card_insert_of_notMem haA, Finset.sum_insert haA, MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial, one_mul, pow_succ', neg_one_mul,
          ← map_neg (MvPolynomial.monomial _)]
      · intro A hA B hB heq
        have haA : a ∉ A := fun h ↦ ha (Finset.mem_powerset.mp hA h)
        have haB : a ∉ B := fun h ↦ ha (Finset.mem_powerset.mp hB h)
        have h1 := congrArg (fun t : Finset (Fin n) ↦ t.erase a) heq
        rwa [Finset.erase_insert haA, Finset.erase_insert haB] at h1
    · rw [Finset.disjoint_left]
      intro t ht1 ht2
      rw [Finset.mem_image] at ht2
      obtain ⟨A, _, rfl⟩ := ht2
      exact ha (Finset.mem_powerset.mp ht1 (Finset.mem_insert_self a A))

/-- Total degree of a difference of polynomials is bounded by the max of their total degrees. -/
private theorem totalDegree_sub_le {n : ℕ} (p q : MvPolynomial (Fin n) ℝ) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ q]
  exact (MvPolynomial.totalDegree_add p ((-1 : ℝ) • q)).trans
    (max_le_max_left p.totalDegree (MvPolynomial.totalDegree_smul_le (-1 : ℝ) q))

/-- Total degree of `(∏ i ∈ P, (1 - X i)) * (∏ j ∈ N, X j)` is at most `P.card + N.card`. -/
private theorem totalDegree_prod_one_sub_X_mul_prod_X {n : ℕ} (P N : Finset (Fin n)) :
    ((∏ i ∈ P, (1 - (MvPolynomial.X i : MvPolynomial (Fin n) ℝ))) *
      ∏ j ∈ N, MvPolynomial.X j).totalDegree ≤ P.card + N.card := by
  have h1 : (∏ i ∈ P, (1 - (MvPolynomial.X i : MvPolynomial (Fin n) ℝ))).totalDegree ≤ P.card := by
    refine (MvPolynomial.totalDegree_finsetProd P _).trans ?_
    calc
      ∑ i ∈ P, (1 - (MvPolynomial.X i : MvPolynomial (Fin n) ℝ)).totalDegree
        ≤ ∑ _i ∈ P, 1 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          refine (totalDegree_sub_le _ _).trans (max_le ?_ ?_)
          · simp
          · rw [MvPolynomial.totalDegree_X]
      _ = P.card := by simp
  have h2 : (∏ j ∈ N, (MvPolynomial.X j : MvPolynomial (Fin n) ℝ)).totalDegree ≤ N.card := by
    refine (MvPolynomial.totalDegree_finsetProd N _).trans ?_
    simp [MvPolynomial.totalDegree_X]
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add h1 h2)

/-- Exact coefficient formula for `(∏ i ∈ P, (1 - X i)) * (∏ j ∈ N, X j)` when `P` and `N` are
disjoint: it is `(-1)^(m.support \ N).card` if `m` is squarefree with `N ⊆ m.support ⊆ P ∪ N`,
and `0` otherwise. -/
private theorem coeff_prod_one_sub_X_mul_prod_X {n : ℕ} {P N : Finset (Fin n)}
    (hdisj : Disjoint P N) (m : Fin n →₀ ℕ) :
    ((∏ i ∈ P, (1 - (MvPolynomial.X i : MvPolynomial (Fin n) ℝ))) *
      ∏ j ∈ N, MvPolynomial.X j).coeff m =
      if (∀ i : Fin n, m i ≤ 1) ∧ N ⊆ m.support ∧ m.support ⊆ P ∪ N then
        (-1 : ℝ) ^ (m.support \ N).card
      else 0 := by
  classical
  rw [prod_one_sub_X_eq_sum, prod_X_eq_monomial, Finset.sum_mul, MvPolynomial.coeff_sum]
  have hterm : ∀ A ∈ P.powerset,
      (MvPolynomial.monomial (∑ i ∈ A, Finsupp.single i 1) ((-1 : ℝ) ^ A.card) *
        MvPolynomial.monomial (∑ j ∈ N, Finsupp.single j 1) 1).coeff m =
      if (∑ i ∈ A ∪ N, Finsupp.single i 1) = m then (-1 : ℝ) ^ A.card else 0 := by
    intro A hA
    have hdisjAN : Disjoint A N := Disjoint.mono_left (Finset.mem_powerset.mp hA) hdisj
    rw [MvPolynomial.monomial_mul_monomial, mul_one, ← Finset.sum_union hdisjAN,
      MvPolynomial.coeff_monomial]
  rw [Finset.sum_congr rfl hterm]
  split_ifs with hcond
  · obtain ⟨hsq, hNm, hmPN⟩ := hcond
    let A₀ : Finset (Fin n) := m.support \ N
    have hA₀_sub : A₀ ⊆ P := by
      intro x hx
      rw [Finset.mem_sdiff] at hx
      rcases Finset.mem_union.mp (hmPN hx.1) with hP | hN
      · exact hP
      · exact absurd hN hx.2
    have hA₀_mem : A₀ ∈ P.powerset := Finset.mem_powerset.mpr hA₀_sub
    have hA₀_eq : (∑ i ∈ A₀ ∪ N, Finsupp.single i (1 : ℕ)) = m := by
      ext x
      rw [sum_single_apply, Finset.sdiff_union_of_subset hNm]
      by_cases hx : x ∈ m.support
      · have hpos : 1 ≤ m x := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hx)
        have hle := hsq x
        simp only [hx, ↓reduceIte]
        omega
      · simp only [hx, ↓reduceIte, Finsupp.notMem_support_iff.mp hx]
    rw [Finset.sum_eq_single A₀]
    · simp only [hA₀_eq, ↓reduceIte]
      rfl
    · intro A hA hAne
      have hneq : (∑ i ∈ A ∪ N, Finsupp.single i (1 : ℕ)) ≠ m := by
        intro heq
        apply hAne
        have hsupp : A ∪ N = m.support := by
          rw [← support_sum_single (A ∪ N), heq]
        have hdisjAN : Disjoint A N := Disjoint.mono_left (Finset.mem_powerset.mp hA) hdisj
        calc
          A = (A ∪ N) \ N := (Finset.union_sdiff_cancel_right hdisjAN).symm
          _ = A₀ := by rw [hsupp]
      simp [hneq]
    · intro hnot; exact absurd hA₀_mem hnot
  · refine Finset.sum_eq_zero fun A hA ↦ ?_
    split_ifs with heq
    · exfalso
      apply hcond
      have hsupp : m.support = A ∪ N := by rw [← heq, support_sum_single]
      refine ⟨fun i ↦ ?_, ?_, ?_⟩
      · rw [← heq, sum_single_apply]
        split_ifs <;> omega
      · rw [hsupp]; exact Finset.subset_union_right
      · rw [hsupp]
        exact Finset.union_subset_union_left (Finset.mem_powerset.mp hA)
    · rfl

/-! ### Application 1: `Max-k-SAT` (`main.tex:426-439`) -/

/-- Arithmetization polynomial of a single clause `c`:
`1 - (∏ i ∈ c.pos, (1 - X i)) * (∏ j ∈ c.neg, X j)` (`main.tex:429-431`). -/
noncomputable def clausePoly {n : ℕ} (c : BoolClause n) : MvPolynomial (Fin n) ℝ :=
  1 - (∏ i ∈ c.pos, (1 - MvPolynomial.X i)) * ∏ j ∈ c.neg, MvPolynomial.X j

/-- Evaluation of `clausePoly c` on a binary assignment `a` equals `1` if `c` is satisfied by `a`
and `0` otherwise (`main.tex:430-431`). -/
theorem eval_clausePoly {n : ℕ} (c : BoolClause n) (a : Fin n → Bool) [Decidable (c.satisfied a)] :
    MvPolynomial.eval (vecToReal a) (clausePoly c) =
      if c.satisfied a then 1 else 0 := by
  unfold clausePoly
  simp only [map_sub, map_one, map_mul, map_prod, MvPolynomial.eval_X, vecToReal_apply]
  by_cases hsat : c.satisfied a
  · simp only [hsat, ↓reduceIte]
    rcases hsat with ⟨i, hi, hai⟩ | ⟨j, hj, haj⟩
    · have h0 : (∏ x ∈ c.pos, (1 - boolToReal (a x))) = 0 :=
        Finset.prod_eq_zero hi (by simp [hai])
      rw [h0, zero_mul, sub_zero]
    · have h0 : (∏ y ∈ c.neg, boolToReal (a y)) = 0 :=
        Finset.prod_eq_zero hj (by simp [haj])
      rw [h0, mul_zero, sub_zero]
  · simp only [hsat, ↓reduceIte]
    have hpos : ∀ i ∈ c.pos, 1 - boolToReal (a i) = 1 := fun i hi ↦ by
      have hai : a i = false := by
        cases h : a i
        · rfl
        · exact absurd (Or.inl ⟨i, hi, h⟩) hsat
      simp [hai]
    have hneg : ∀ j ∈ c.neg, boolToReal (a j) = 1 := fun j hj ↦ by
      have haj : a j = true := by
        cases h : a j
        · exact absurd (Or.inr ⟨j, hj, h⟩) hsat
        · rfl
      simp [haj]
    rw [Finset.prod_eq_one hpos, Finset.prod_eq_one hneg]
    norm_num

/-- Objective polynomial of a `Max-k-SAT` formula `F` (`main.tex:429-431`). -/
noncomputable def maxKSatPoly {k n : ℕ} (F : KSatFormula k n) : MvPolynomial (Fin n) ℝ :=
  ∑ c ∈ F.clauses, clausePoly c

/-- Unconstrained PIP representation of `Max-k-SAT`. -/
noncomputable def maxKSatPIP {k n : ℕ} (F : KSatFormula k n) : PolynomialIntegerProgram n 0 where
  obj := maxKSatPoly F
  constr := Fin.elim0
  lower := Fin.elim0
  upper := Fin.elim0

/-- Number of clauses of `F` satisfied by truth assignment `a`. -/
noncomputable def maxKSatVal {k n : ℕ} (F : KSatFormula k n) (a : Fin n → Bool) : ℝ := by
  classical
  exact ((F.clauses.filter fun c ↦ c.satisfied a).card : ℝ)

/-- Optimal `Max-k-SAT` value `|OPT|` of formula `F`. -/
noncomputable def maxKSatOpt {k n : ℕ} (F : KSatFormula k n) : ℝ :=
  (maxKSatPIP F).optValue

/-- `maxKSatOpt F` equals `(maxKSatPIP F).optValue`. -/
theorem maxKSatOpt_eq {k n : ℕ} (F : KSatFormula k n) :
    maxKSatOpt F = (maxKSatPIP F).optValue := by
  rfl

/-- Every binary vector is feasible for the unconstrained `maxKSatPIP F`. -/
theorem isFeasibleSol_maxKSatPIP {k n : ℕ} (F : KSatFormula k n) (a : Fin n → Bool) :
    (maxKSatPIP F).IsFeasibleSol a :=
  (PolynomialIntegerProgram.isFeasibleSol_iff _ _).mpr fun j ↦ Fin.elim0 j

/-- `maxKSatPIP F` is always feasible (unconstrained). -/
theorem isFeasible_maxKSatPIP {k n : ℕ} (F : KSatFormula k n) : (maxKSatPIP F).IsFeasible :=
  (PolynomialIntegerProgram.isFeasible_iff _).mpr ⟨fun _ ↦ false, isFeasibleSol_maxKSatPIP F _⟩

/-- `maxKSatPIP F` evaluates to `maxKSatVal F a` on every binary assignment `a`. -/
theorem evalObj_maxKSatPIP {k n : ℕ} (F : KSatFormula k n) (a : Fin n → Bool) :
    (maxKSatPIP F).evalObj a = maxKSatVal F a := by
  classical
  rw [PolynomialIntegerProgram.evalObj_eq, maxKSatPIP, maxKSatPoly, map_sum]
  simp_rw [eval_clausePoly]
  rw [maxKSatVal, Finset.sum_boole]

/-- Counting clauses of size at most `k` whose variable set contains `S` (of size `r ≤ k`):
at most `(k + 1) * 2 ^ k * n ^ (k - r)` when `n ≥ 1`. -/
private theorem card_clauses_superset_le {k n : ℕ} (hn : 1 ≤ n)
    (C : Finset (BoolClause n)) (hsize : ∀ c ∈ C, c.size ≤ k) (S : Finset (Fin n))
    (hSk : S.card ≤ k) :
    (C.filter fun c ↦ S ⊆ c.vars).card ≤ (k + 1) * 2 ^ k * n ^ (k - S.card) := by
  classical
  let CS := C.filter fun c ↦ S ⊆ c.vars
  let fiber (V : Finset (Fin n)) : Finset (BoolClause n) := CS.filter fun c ↦ c.vars = V
  have hfiber_le : ∀ V : Finset (Fin n), (fiber V).card ≤ 2 ^ V.card := by
    intro V
    have hinj : Set.InjOn (fun c : BoolClause n ↦ c.pos) (fiber V : Set (BoolClause n)) := by
      intro c₁ hc₁ c₂ hc₂ heq
      dsimp only at heq
      have hv1 : c₁.vars = V := (Finset.mem_filter.mp hc₁).2
      have hv2 : c₂.vars = V := (Finset.mem_filter.mp hc₂).2
      have hneg : c₁.neg = c₂.neg := by
        calc
          c₁.neg = (c₁.pos ∪ c₁.neg) \ c₁.pos :=
            (Finset.union_sdiff_cancel_left c₁.disjoint).symm
          _ = V \ c₁.pos := by rw [← BoolClause.vars_eq, hv1]
          _ = V \ c₂.pos := by rw [heq]
          _ = (c₂.pos ∪ c₂.neg) \ c₂.pos := by rw [← BoolClause.vars_eq, hv2]
          _ = c₂.neg := Finset.union_sdiff_cancel_left c₂.disjoint
      exact BoolClause.ext heq hneg
    have hsub : (fiber V).image (fun c ↦ c.pos) ⊆ V.powerset := by
      intro p hp
      rw [Finset.mem_image] at hp
      obtain ⟨c, hc, rfl⟩ := hp
      rw [Finset.mem_powerset, ← (Finset.mem_filter.mp hc).2]
      exact Finset.subset_union_left
    calc
      (fiber V).card
        = ((fiber V).image fun c ↦ c.pos).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ V.powerset.card := Finset.card_le_card hsub
      _ = 2 ^ V.card := Finset.card_powerset V
  let Vs : Finset (Finset (Fin n)) :=
    (Finset.Icc S.card k).biUnion fun j ↦
      ((Finset.univ : Finset (Fin n)).powersetCard j).filter fun V ↦ S ⊆ V
  have hmaps : ∀ c ∈ CS, c.vars ∈ Vs := by
    intro c hc
    have hcC : c ∈ C := (Finset.mem_filter.mp hc).1
    have hSc : S ⊆ c.vars := (Finset.mem_filter.mp hc).2
    rw [Finset.mem_biUnion]
    refine ⟨c.size, Finset.mem_Icc.mpr ⟨?_, hsize c hcC⟩, ?_⟩
    · rw [← c.card_vars]
      exact Finset.card_le_card hSc
    · rw [Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨Finset.subset_univ _, c.card_vars⟩, hSc⟩
  have hpart : CS.card = ∑ V ∈ Vs, (fiber V).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext c
      simp only [Finset.mem_biUnion, fiber, Finset.mem_filter]
      exact ⟨fun hc ↦ ⟨c.vars, hmaps c hc, hc, rfl⟩, fun ⟨_, _, hc, _⟩ ↦ hc⟩
    · intro V₁ _ V₂ _ hne
      change Disjoint (fiber V₁) (fiber V₂)
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      exact hne ((Finset.mem_filter.mp hc1).2.symm.trans (Finset.mem_filter.mp hc2).2)
  have hVs_card : Vs.card ≤ (k + 1) * n ^ (k - S.card) := by
    calc
      Vs.card ≤ ∑ j ∈ Finset.Icc S.card k,
          (((Finset.univ : Finset (Fin n)).powersetCard j).filter fun V ↦ S ⊆ V).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ Finset.Icc S.card k, n ^ (k - S.card) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj_bounds := Finset.mem_Icc.mp hj
        rw [card_superset_powersetCard S hj_bounds.1]
        calc
          (n - S.card).choose (j - S.card)
            ≤ (n - S.card) ^ (j - S.card) := choose_le_pow_self _ _
          _ ≤ n ^ (j - S.card) := Nat.pow_le_pow_left (Nat.sub_le n S.card) _
          _ ≤ n ^ (k - S.card) := Nat.pow_le_pow_right hn (by omega)
      _ = (Finset.Icc S.card k).card * n ^ (k - S.card) := by simp
      _ ≤ (k + 1) * n ^ (k - S.card) := by
        rw [Nat.card_Icc]
        exact Nat.mul_le_mul_right _ (by omega)
  calc
    CS.card = ∑ V ∈ Vs, (fiber V).card := hpart
    _ ≤ ∑ _V ∈ Vs, 2 ^ k := by
      refine Finset.sum_le_sum fun V hV ↦ (hfiber_le V).trans ?_
      rw [Finset.mem_biUnion] at hV
      obtain ⟨j, hj, hVj⟩ := hV
      have hcardV : V.card = j := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hVj).1).2
      rw [hcardV]
      exact Nat.pow_le_pow_right (by norm_num) (Finset.mem_Icc.mp hj).2
    _ = Vs.card * 2 ^ k := by simp
    _ ≤ ((k + 1) * n ^ (k - S.card)) * 2 ^ k := Nat.mul_le_mul_right _ hVs_card
    _ = (k + 1) * 2 ^ k * n ^ (k - S.card) := by ring

/-- Smoothness of `Max-k-SAT` (`main.tex:429-431`): for `n ≥ 1`, `maxKSatPoly F` is
`((k + 1) * 2 ^ k)`-smooth of degree `k` (a constant depending only on `k`). -/
theorem isSmooth_maxKSatPoly {k n : ℕ} (hn : 1 ≤ n) (F : KSatFormula k n) :
    IsSmooth (((k : ℝ) + 1) * (2 : ℝ) ^ k) k (maxKSatPoly F) := by
  classical
  rw [isSmooth_iff]
  have hdeg_c : ∀ c ∈ F.clauses, (clausePoly c).totalDegree ≤ k := fun c hc ↦ by
    unfold clausePoly
    refine (totalDegree_sub_le _ _).trans (max_le (by simp) ?_)
    exact (totalDegree_prod_one_sub_X_mul_prod_X c.pos c.neg).trans (F.size_le c hc)
  refine ⟨MvPolynomial.totalDegree_finsetSum_le hdeg_c, fun m ↦ ?_⟩
  rw [maxKSatPoly, MvPolynomial.coeff_sum]
  by_cases hdeg : monomialDeg m ≤ k
  · by_cases hsq : ∀ i : Fin n, m i ≤ 1
    · have hcard_eq : m.support.card = monomialDeg m := by
        simp only [monomialDeg_eq, Finsupp.sum]
        calc
          m.support.card = ∑ _i ∈ m.support, 1 := by simp
          _ = ∑ i ∈ m.support, m i := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hpos : 1 ≤ m i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
            have hle := hsq i
            omega
      have hterm_le : ∀ c ∈ F.clauses,
          |(clausePoly c).coeff m| ≤ if m.support ⊆ c.vars then (1 : ℝ) else 0 := by
        intro c _
        unfold clausePoly
        rw [sub_eq_add_neg, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, coeff_prod_one_sub_X_mul_prod_X c.disjoint]
        rcases eq_or_ne m 0 with rfl | hm0
        · have h1 : (1 : MvPolynomial (Fin n) ℝ).coeff 0 = 1 := by
            rw [show (1 : MvPolynomial (Fin n) ℝ) = MvPolynomial.C 1 from rfl, MvPolynomial.coeff_C]
            simp
          rw [h1]
          simp only [Finsupp.support_zero, Finset.empty_subset, ↓reduceIte]
          split_ifs with hcond
          · have hcard0 : ((∅ : Finset (Fin n)) \ c.neg).card = 0 := by simp
            rw [hcard0, pow_zero]
            norm_num
          · norm_num
        · have h1 : (1 : MvPolynomial (Fin n) ℝ).coeff m = 0 := by
            rw [show (1 : MvPolynomial (Fin n) ℝ) = MvPolynomial.C 1 from rfl, MvPolynomial.coeff_C]
            simp [hm0.symm]
          rw [h1, zero_add, abs_neg]
          split_ifs with hcond hsub
          · rw [abs_pow, abs_neg, abs_one, one_pow]
          · exact absurd hcond.2.2 hsub
          · norm_num
          · norm_num
      have hcount := card_clauses_superset_le hn F.clauses F.size_le m.support
        (hcard_eq.le.trans hdeg)
      rw [hcard_eq] at hcount
      calc
        |∑ c ∈ F.clauses, (clausePoly c).coeff m|
          ≤ ∑ c ∈ F.clauses, |(clausePoly c).coeff m| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ c ∈ F.clauses, (if m.support ⊆ c.vars then (1 : ℝ) else 0) :=
            Finset.sum_le_sum hterm_le
        _ = ((F.clauses.filter fun c ↦ m.support ⊆ c.vars).card : ℝ) := by rw [Finset.sum_boole]
        _ ≤ (((k + 1) * 2 ^ k * n ^ (k - monomialDeg m) : ℕ) : ℝ) := Nat.cast_le.mpr hcount
        _ = (((k : ℝ) + 1) * (2 : ℝ) ^ k) * (n : ℝ) ^ (k - monomialDeg m) := by push_cast; ring
    · have hzero : ∀ c ∈ F.clauses, (clausePoly c).coeff m = 0 := fun c _ ↦ by
        have hm0 : m ≠ 0 := by
          intro h; subst h; exact hsq fun _ ↦ by simp
        unfold clausePoly
        rw [sub_eq_add_neg, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, coeff_prod_one_sub_X_mul_prod_X c.disjoint]
        have h1 : (1 : MvPolynomial (Fin n) ℝ).coeff m = 0 := by
          rw [show (1 : MvPolynomial (Fin n) ℝ) = MvPolynomial.C 1 from rfl, MvPolynomial.coeff_C]
          simp [hm0.symm]
        have hnot : ¬((∀ i : Fin n, m i ≤ 1) ∧ c.neg ⊆ m.support ∧ m.support ⊆ c.pos ∪ c.neg) :=
          fun h ↦ hsq h.1
        simp [h1, hnot]
      rw [Finset.sum_eq_zero hzero, abs_zero]
      positivity
  · have hzero : ∀ c ∈ F.clauses, (clausePoly c).coeff m = 0 := fun c hc ↦ by
      by_contra hne
      exact hdeg ((MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)).trans
        (hdeg_c c hc))
    rw [Finset.sum_eq_zero hzero, abs_zero]
    positivity

/-- `maxKSatPIP F` is a `((k + 1) * 2^k)`-smooth degree-`k` PIP (`n ≥ 1`). -/
theorem isSmoothPIP_maxKSatPIP {k n : ℕ} (hn : 1 ≤ n) (F : KSatFormula k n) :
    IsSmoothPIP (((k : ℝ) + 1) * (2 : ℝ) ^ k) k (maxKSatPIP F) :=
  (isSmoothPIP_iff _ _ _).mpr ⟨isSmooth_maxKSatPoly hn F, fun j ↦ Fin.elim0 j⟩

/-- Random-assignment lower bound for `Max-k-SAT` (`main.tex:433-436`):
`|OPT| ≥ (1 - 2^{-k}) * (|F.clauses| - k * 2^k * n^{k-1})` for `k ≥ 1, n ≥ 1`. -/
theorem maxKSatOpt_ge {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (F : KSatFormula k n) :
    (1 - (2 : ℝ) ^ (-(k : ℤ))) *
      ((F.clauses.card : ℝ) - (k : ℝ) * (2 : ℝ) ^ k * (n : ℝ) ^ (k - 1)) ≤ maxKSatOpt F := by
  classical
  let Fk : Finset (BoolClause n) := F.clauses.filter fun c ↦ c.size = k
  let Fsmall : Finset (BoolClause n) := F.clauses.filter fun c ↦ c.size ≤ k - 1
  have hsmall_card : Fsmall.card ≤ k * 2 ^ k * n ^ (k - 1) := by
    have h0 := card_clauses_superset_le (k := k - 1) hn Fsmall
      (fun c hc ↦ (Finset.mem_filter.mp hc).2) ∅ (by simp)
    have hfilt : Fsmall.filter (fun c ↦ (∅ : Finset (Fin n)) ⊆ c.vars) = Fsmall := by
      ext c; simp
    rw [hfilt, Finset.card_empty, Nat.sub_zero] at h0
    have hsub1 : k - 1 + 1 = k := by omega
    rw [hsub1] at h0
    have hpow : 2 ^ (k - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc
      Fsmall.card ≤ k * 2 ^ (k - 1) * n ^ (k - 1) := h0
      _ ≤ k * 2 ^ k * n ^ (k - 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left k hpow)
  have hFk_card : F.clauses.card ≤ Fk.card + Fsmall.card := by
    have hsub : F.clauses ⊆ Fk ∪ Fsmall := by
      intro c hc
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      have hle := F.size_le c hc
      by_cases heq : c.size = k
      · exact Or.inl ⟨hc, heq⟩
      · exact Or.inr ⟨hc, by omega⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le Fk Fsmall)
  have hsum_le : ∑ a : Fin n → Bool, maxKSatVal F a ≤ (2 : ℝ) ^ n * maxKSatOpt F := by
    calc
      ∑ a : Fin n → Bool, maxKSatVal F a
        ≤ ∑ _a : Fin n → Bool, maxKSatOpt F := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          rw [← evalObj_maxKSatPIP]
          exact (maxKSatPIP F).evalObj_le_optValue (isFeasibleSol_maxKSatPIP F a)
      _ = ((Fintype.card (Fin n → Bool) : ℕ) : ℝ) * maxKSatOpt F := by simp
      _ = (2 : ℝ) ^ n * maxKSatOpt F := by
          rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
          push_cast
          rfl
  have hsum_ge : (2 : ℝ) ^ n * ((1 - (2 : ℝ) ^ (-(k : ℤ))) * (Fk.card : ℝ)) ≤
      ∑ a : Fin n → Bool, maxKSatVal F a := by
    have hrew : ∑ a : Fin n → Bool, maxKSatVal F a =
        ∑ c ∈ F.clauses, ((Finset.univ.filter fun a : Fin n → Bool ↦ c.satisfied a).card : ℝ) := by
      simp_rw [maxKSatVal, ← Finset.sum_boole]
      rw [Finset.sum_comm]
    rw [hrew]
    have hsub_sum : ∑ c ∈ Fk,
          ((Finset.univ.filter fun a : Fin n → Bool ↦ c.satisfied a).card : ℝ) ≤
        ∑ c ∈ F.clauses,
          ((Finset.univ.filter fun a : Fin n → Bool ↦ c.satisfied a).card : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ Nat.cast_nonneg _
    refine le_trans ?_ hsub_sum
    have heach : ∀ c ∈ Fk,
        ((Finset.univ.filter fun a : Fin n → Bool ↦ c.satisfied a).card : ℝ) =
          (2 : ℝ) ^ n * (1 - (2 : ℝ) ^ (-(k : ℤ))) := by
      intro c hc
      have hsize : c.pos.card + c.neg.card = k := (Finset.mem_filter.mp hc).2
      have hkn : k ≤ n := by
        calc
          k = c.vars.card := by rw [c.card_vars, BoolClause.size_eq, hsize]
          _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
          _ = n := by simp
      let unsat := (Finset.univ : Finset (Fin n → Bool)).filter fun a ↦
        (∀ i ∈ c.pos, a i = false) ∧ (∀ j ∈ c.neg, a j = true)
      have hcompl : (Finset.univ.filter fun a : Fin n → Bool ↦ c.satisfied a) =
          Finset.univ \ unsat := by
        ext a
        rw [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, BoolClause.satisfied_iff]
        constructor
        · rintro (⟨i, hi, hai⟩ | ⟨j, hj, haj⟩) h
          · exact absurd (h.1 i hi) (by simp [hai])
          · exact absurd (h.2 j hj) (by simp [haj])
        · intro h
          by_contra hno
          apply h
          refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
          · cases hai : a i
            · rfl
            · exact absurd (Or.inl ⟨i, hi, hai⟩) hno
          · cases haj : a j
            · exact absurd (Or.inr ⟨j, hj, haj⟩) hno
            · rfl
      have hcard_unsat : unsat.card = 2 ^ (n - k) := by
        rw [← hsize]
        exact card_bool_agree_on c.disjoint
      have hcard_sat : (Finset.univ.filter fun a : Fin n → Bool ↦ c.satisfied a).card =
          2 ^ n - 2 ^ (n - k) := by
        rw [hcompl, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hcard_unsat]
      have hle_pow : 2 ^ (n - k) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le n k)
      rw [hcard_sat, Nat.cast_sub hle_pow]
      push_cast
      rw [zpow_neg, zpow_natCast, mul_sub, mul_one, pow_sub₀ (2 : ℝ) (by norm_num) hkn]
    rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul]
    ring_nf
    exact le_rfl
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h1 : (1 - (2 : ℝ) ^ (-(k : ℤ))) * (Fk.card : ℝ) ≤ maxKSatOpt F := by nlinarith
  have hcoeff_nn : 0 ≤ 1 - (2 : ℝ) ^ (-(k : ℤ)) := by
    rw [zpow_neg, zpow_natCast]
    linarith [inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k))]
  have hcard_lb :
      (F.clauses.card : ℝ) - (k : ℝ) * (2 : ℝ) ^ k * (n : ℝ) ^ (k - 1) ≤ (Fk.card : ℝ) := by
    have h1' : (F.clauses.card : ℝ) ≤ (Fk.card : ℝ) + (Fsmall.card : ℝ) := by
      exact_mod_cast hFk_card
    have h2' : (Fsmall.card : ℝ) ≤ (k : ℝ) * (2 : ℝ) ^ k * (n : ℝ) ^ (k - 1) := by
      exact_mod_cast hsmall_card
    linarith
  exact (mul_le_mul_of_nonneg_left hcard_lb hcoeff_nn).trans h1

/-- Multiplicative `\textsc{LA-PTAS}` guarantee for dense `Max-k-SAT` (`main.tex:433-437`):
when `F` is `δ`-dense (`|F.clauses| ≥ δ n^k`, `δ > 0`, `k ≥ 1`) and `n` satisfies
`2 k 2^k ≤ δ n`, calling `\textsc{LA-PTAS}` with `ε_pip = (1/4) δ ε` achieves
`maxKSatVal F z ≥ |OPT| * (1 - ε - 16 e k (k - 1) (k + 1) 2^k * error / (δ * s))`
with probability at least `1 / 2`. -/
theorem laPtas_maxKSat_approx {k n s f T : ℕ} [NeZero n] (hk : 1 ≤ k) (hn : 2 ≤ n) (hf : 1 ≤ f)
    (hs1 : 1 ≤ s) (F : KSatFormula k n) {δ ε β : ℝ} (hδ_dense : IsDenseKSat F δ) (hδ : 0 < δ)
    (hε : 0 < ε) (hn_dense : 2 * (k : ℝ) * (2 : ℝ) ^ k ≤ δ * (n : ℝ))
    (a aHat : Fin n → Bool) (ha_opt : maxKSatVal F a = maxKSatOpt F)
    (hβ1 : 1 ≤ β) (hβc : 2 * (((k : ℝ) + 1) * (2 : ℝ) ^ k) * Real.exp 1 ≤ β)
    (hf_bound : 2 * ((0 : ℝ) + 1) * ((n : ℝ) + 4) * (n : ℝ) ^ k ≤ (n : ℝ) ^ (f + 1))
    (hs : 6 * ((f : ℝ) + 1) * (k : ℝ) * β * Real.log n /
      min (laPtasEps (((k : ℝ) + 1) * (2 : ℝ) ^ k) (δ * ε / 4) k)
          (laPtasEps (((k : ℝ) + 1) * (2 : ℝ) ^ k) (δ * ε / 4) k ^ 2) ≤ (s : ℝ))
    (hT : 4 * (((k : ℝ) + 1) * (2 : ℝ) ^ k) * Real.exp 1 * (n : ℝ) ^ k / (2 : ℝ) ^ T ≤
      (δ * ε / 4) * (n : ℝ) ^ k / 4)
    (hn_round : (2 * (((k : ℝ) + 1) * (2 : ℝ) ^ k) * Real.exp 1 * Real.sqrt f) * (k : ℝ) *
      (n : ℝ) ^ ((k : ℝ) - 1 / 2) * Real.sqrt (Real.log n) ≤ (δ * ε / 4) * (n : ℝ) ^ k / 4) :
    let c : ℝ := ((k : ℝ) + 1) * (2 : ℝ) ^ k
    (1 : ℝ) / 2 ≤
      ((laPtasPMF (s := s) (maxKSatPIP F) c (laPtasEps c (δ * ε / 4) k) k T f aHat).toOuterMeasure
        {q | (1 - ε - 16 * c * Real.exp 1 * (k : ℝ) * ((k : ℝ) - 1) *
                (predictionError q.1 a aHat / (δ * (s : ℝ)))) * maxKSatOpt F ≤
              maxKSatVal F q.2}).toReal := by
  set c : ℝ := ((k : ℝ) + 1) * (2 : ℝ) ^ k
  have hc : 0 ≤ c := by positivity
  have hε_pip : 0 < δ * ε / 4 := by positivity
  have hbase := laPtas_approx hn hf hs1 hc hβ1 hβc hε_pip (maxKSatPIP F)
    (isSmoothPIP_maxKSatPIP (by omega) F) a aHat (isFeasibleSol_maxKSatPIP F a)
    (by rw [evalObj_maxKSatPIP]; exact ha_opt) (by simpa using hf_bound) hs hT hn_round
  have hopt_lb : δ * (n : ℝ) ^ k / 4 ≤ (maxKSatPIP F).optValue := by
    have h1 := maxKSatOpt_ge hk (by omega) F
    have hdense : δ * (n : ℝ) ^ k ≤ (F.clauses.card : ℝ) := (isDenseKSat_iff F δ).mp hδ_dense
    have h2k : (1 : ℝ) / 2 ≤ 1 - (2 : ℝ) ^ (-(k : ℤ)) := by
      rw [zpow_neg, zpow_natCast]
      have : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
        have : 2 ≤ 2 ^ k := ((le_refl 2).trans_eq (pow_one 2).symm).trans
          (Nat.pow_le_pow_right (by norm_num) hk)
        exact_mod_cast this
      linarith [inv_anti₀ zero_lt_two this]
    have hnk : (n : ℝ) ^ k = (n : ℝ) * (n : ℝ) ^ (k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hk]
    have hsmall : (k : ℝ) * (2 : ℝ) ^ k * (n : ℝ) ^ (k - 1) ≤ δ * (n : ℝ) ^ k / 2 := by
      rw [hnk]
      have hnn : 0 ≤ (n : ℝ) ^ (k - 1) := by positivity
      nlinarith
    have hdiff : δ * (n : ℝ) ^ k / 2 ≤
        (F.clauses.card : ℝ) - (k : ℝ) * (2 : ℝ) ^ k * (n : ℝ) ^ (k - 1) := by linarith
    have hprod : δ * (n : ℝ) ^ k / 4 ≤
        (1 - (2 : ℝ) ^ (-(k : ℤ))) *
          ((F.clauses.card : ℝ) - (k : ℝ) * (2 : ℝ) ^ k * (n : ℝ) ^ (k - 1)) := by
      nlinarith [show 0 ≤ δ * (n : ℝ) ^ k / 2 by positivity]
    exact hprod.trans h1
  refine hbase.trans (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono fun q hq ↦ ?_))
  have hq1 := hq.1
  rw [evalObj_maxKSatPIP] at hq1
  change (maxKSatPIP F).optValue - _ ≤ maxKSatVal F q.2 at hq1
  change (1 - ε - 16 * c * Real.exp 1 * (k : ℝ) * ((k : ℝ) - 1) *
    (predictionError q.1 a aHat / (δ * (s : ℝ)))) * (maxKSatPIP F).optValue ≤ maxKSatVal F q.2
  have herr_nn : 0 ≤ predictionError q.1 a aHat := predictionError_nonneg q.1 a aHat
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) := by
    have : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    nlinarith
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
  have hcoeff_nn : 0 ≤ ε + 16 * c * Real.exp 1 * (k : ℝ) * ((k : ℝ) - 1) *
      (predictionError q.1 a aHat / (δ * (s : ℝ))) := by
    have h1 : 0 ≤ 16 * c * Real.exp 1 * ((k : ℝ) * ((k : ℝ) - 1)) *
        (predictionError q.1 a aHat / (δ * (s : ℝ))) := by positivity
    linarith
  have hloss : (δ * ε / 4 + 4 * c * Real.exp 1 * (k : ℝ) * ((k : ℝ) - 1) *
      (predictionError q.1 a aHat / (s : ℝ))) * (n : ℝ) ^ k =
      (ε + 16 * c * Real.exp 1 * (k : ℝ) * ((k : ℝ) - 1) *
        (predictionError q.1 a aHat / (δ * (s : ℝ)))) * (δ * (n : ℝ) ^ k / 4) := by
    field_simp
    ring
  have hle := mul_le_mul_of_nonneg_left hopt_lb hcoeff_nn
  linarith

/-! ### Application 3: `Max-HYPERCUT(d)` (`main.tex:708-711`) -/

/-- Cut indicator polynomial of a hyperedge `e`:
`1 - ∏ i ∈ e, X i - ∏ i ∈ e, (1 - X i)` (`main.tex:710`). -/
noncomputable def hyperedgePoly {n : ℕ} (e : Finset (Fin n)) : MvPolynomial (Fin n) ℝ :=
  1 - (∏ i ∈ e, MvPolynomial.X i) - ∏ i ∈ e, (1 - MvPolynomial.X i)

/-- Whether binary cut `a : Fin n → Bool` cuts hyperedge `e` (at least one vertex on each side). -/
@[expose] def hyperedgeCut {n : ℕ} (e : Finset (Fin n)) (a : Fin n → Bool) : Prop :=
  (∃ i ∈ e, a i = true) ∧ (∃ j ∈ e, a j = false)

/-- `hyperedgePoly e` evaluates to `1` if `e` is cut by `a` and `0` otherwise (`main.tex:710`). -/
theorem eval_hyperedgePoly {n : ℕ} {e : Finset (Fin n)} (he : e.Nonempty) (a : Fin n → Bool)
    [Decidable (hyperedgeCut e a)] :
    MvPolynomial.eval (vecToReal a) (hyperedgePoly e) = if hyperedgeCut e a then 1 else 0 := by
  unfold hyperedgePoly
  simp only [map_sub, map_one, map_prod, MvPolynomial.eval_X, vecToReal_apply]
  split_ifs with hcut
  · rcases hcut with ⟨⟨i, hi, hai⟩, ⟨j, hj, haj⟩⟩
    have h1 : (∏ x ∈ e, boolToReal (a x)) = 0 := Finset.prod_eq_zero hj (by simp [haj])
    have h2 : (∏ x ∈ e, (1 - boolToReal (a x))) = 0 := Finset.prod_eq_zero hi (by simp [hai])
    rw [h1, h2]
    ring
  · unfold hyperedgeCut at hcut
    by_cases htrue : ∃ i ∈ e, a i = true
    · have hfalse : ∀ j ∈ e, a j ≠ false := fun j hj hfj ↦ hcut ⟨htrue, ⟨j, hj, hfj⟩⟩
      have hall : ∀ x ∈ e, a x = true := fun x hx ↦ by
        cases h : a x
        · exact absurd h (hfalse x hx)
        · rfl
      obtain ⟨i, hi⟩ := he
      have h1 : (∏ x ∈ e, boolToReal (a x)) = 1 :=
        Finset.prod_eq_one fun x hx ↦ by simp [hall x hx]
      have h2 : (∏ x ∈ e, (1 - boolToReal (a x))) = 0 :=
        Finset.prod_eq_zero hi (by simp [hall i hi])
      rw [h1, h2]
      ring
    · push Not at htrue
      have hall : ∀ x ∈ e, a x = false := fun x hx ↦ by
        cases h : a x
        · rfl
        · exact absurd h (htrue x hx)
      obtain ⟨i, hi⟩ := he
      have h1 : (∏ x ∈ e, boolToReal (a x)) = 0 := Finset.prod_eq_zero hi (by simp [hall i hi])
      have h2 : (∏ x ∈ e, (1 - boolToReal (a x))) = 1 :=
        Finset.prod_eq_one fun x hx ↦ by simp [hall x hx]
      rw [h1, h2]
      ring

/-- Objective polynomial of `Max-HYPERCUT(d)` on a `d`-uniform hypergraph `H` (`main.tex:710`). -/
noncomputable def maxHypercutPoly {d n : ℕ} (H : TauCeti.UniformHypergraph d (Fin n)) :
    MvPolynomial (Fin n) ℝ :=
  ∑ e ∈ H.edges, hyperedgePoly e

/-- Unconstrained PIP representation of `Max-HYPERCUT(d)`. -/
noncomputable def maxHypercutPIP {d n : ℕ} (H : TauCeti.UniformHypergraph d (Fin n)) :
    PolynomialIntegerProgram n 0 where
  obj := maxHypercutPoly H
  constr := Fin.elim0
  lower := Fin.elim0
  upper := Fin.elim0

/-- Number of hyperedges of `H` cut by `a : Fin n → Bool`. -/
noncomputable def maxHypercutVal {d n : ℕ} (H : TauCeti.UniformHypergraph d (Fin n))
    (a : Fin n → Bool) : ℝ := by
  classical
  exact ((H.edges.filter fun e ↦ hyperedgeCut e a).card : ℝ)

/-- Optimal `Max-HYPERCUT(d)` value of `H`. -/
noncomputable def maxHypercutOpt {d n : ℕ} (H : TauCeti.UniformHypergraph d (Fin n)) : ℝ :=
  (maxHypercutPIP H).optValue

/-- `maxHypercutOpt H` equals `(maxHypercutPIP H).optValue`. -/
theorem maxHypercutOpt_eq {d n : ℕ} (H : TauCeti.UniformHypergraph d (Fin n)) :
    maxHypercutOpt H = (maxHypercutPIP H).optValue := by
  rfl

/-- Every binary vector is feasible for the unconstrained `maxHypercutPIP H`. -/
theorem isFeasibleSol_maxHypercutPIP {d n : ℕ} (H : TauCeti.UniformHypergraph d (Fin n))
    (a : Fin n → Bool) :
    (maxHypercutPIP H).IsFeasibleSol a :=
  (PolynomialIntegerProgram.isFeasibleSol_iff _ _).mpr fun j ↦ Fin.elim0 j

/-- `maxHypercutPIP H` is always feasible. -/
theorem isFeasible_maxHypercutPIP {d n : ℕ} (H : TauCeti.UniformHypergraph d (Fin n)) :
    (maxHypercutPIP H).IsFeasible :=
  (PolynomialIntegerProgram.isFeasible_iff _).mpr ⟨fun _ ↦ false, isFeasibleSol_maxHypercutPIP H _⟩

/-- `maxHypercutPIP H` agrees with `maxHypercutVal H` on every binary cut (`d ≥ 1`). -/
theorem evalObj_maxHypercutPIP {d n : ℕ} (hd : 1 ≤ d) (H : TauCeti.UniformHypergraph d (Fin n))
    (a : Fin n → Bool) :
    (maxHypercutPIP H).evalObj a = maxHypercutVal H a := by
  classical
  rw [PolynomialIntegerProgram.evalObj_eq, maxHypercutPIP, maxHypercutPoly, map_sum, maxHypercutVal,
    ← Finset.sum_boole]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hne : e.Nonempty := Finset.card_pos.mp (by rw [H.edge_card e he]; omega)
  exact eval_hyperedgePoly hne a

/-- Smoothness of `Max-HYPERCUT(d)` (`main.tex:710`): for `d ≥ 1`, `maxHypercutPoly H` is
`2`-smooth of degree `d`. -/
theorem isSmooth_maxHypercutPoly {d n : ℕ} (hd : 1 ≤ d) (H : TauCeti.UniformHypergraph d (Fin n)) :
    IsSmooth 2 d (maxHypercutPoly H) := by
  classical
  rw [isSmooth_iff]
  have hdeg_e : ∀ e ∈ H.edges, (hyperedgePoly e).totalDegree ≤ d := fun e he ↦ by
    unfold hyperedgePoly
    refine (totalDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_sub_le _ _).trans (max_le (by simp) ?_)
      have h := totalDegree_prod_one_sub_X_mul_prod_X (∅ : Finset (Fin n)) e
      simp only [Finset.prod_empty, one_mul, Finset.card_empty, zero_add] at h
      exact h.trans (H.edge_card e he).le
    · have h := totalDegree_prod_one_sub_X_mul_prod_X e (∅ : Finset (Fin n))
      simp only [Finset.prod_empty, mul_one, Finset.card_empty, add_zero] at h
      exact h.trans (H.edge_card e he).le
  refine ⟨MvPolynomial.totalDegree_finsetSum_le hdeg_e, fun m ↦ ?_⟩
  rw [maxHypercutPoly, MvPolynomial.coeff_sum]
  rcases eq_or_ne m 0 with rfl | hm0
  · have hzero : ∀ e ∈ H.edges, (hyperedgePoly e).coeff 0 = 0 := fun e he ↦ by
      unfold hyperedgePoly
      rw [sub_eq_add_neg, sub_eq_add_neg, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_neg,
        Finsupp.neg_apply, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply]
      have h1 : (1 : MvPolynomial (Fin n) ℝ).coeff 0 = 1 := by
        rw [show (1 : MvPolynomial (Fin n) ℝ) = MvPolynomial.C 1 from rfl, MvPolynomial.coeff_C]
        simp
      have hprod1 : (∏ i ∈ e, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ)).coeff 0 = 0 := by
        have hc := coeff_prod_one_sub_X_mul_prod_X (Finset.disjoint_empty_left e) 0
        simp only [Finset.prod_empty, one_mul, Finset.empty_union, Finsupp.support_zero] at hc
        rw [hc]
        have hne : ¬e ⊆ ∅ := fun h ↦ by
          have := Finset.card_le_card h
          rw [H.edge_card e he, Finset.card_empty] at this
          omega
        simp [hne]
      have hprod2 : (∏ i ∈ e, (1 - (MvPolynomial.X i : MvPolynomial (Fin n) ℝ))).coeff 0 = 1 := by
        have hc := coeff_prod_one_sub_X_mul_prod_X (Finset.disjoint_empty_right e) 0
        simp only [Finset.prod_empty, mul_one, Finset.union_empty, Finsupp.support_zero,
          Finset.empty_subset, Finset.empty_sdiff, Finset.card_empty, pow_zero] at hc
        rw [hc]
        simp
      rw [h1, hprod1, hprod2]
      norm_num
    rw [Finset.sum_eq_zero hzero, abs_zero]
    positivity
  · by_cases hdeg : monomialDeg m ≤ d
    · by_cases hsq : ∀ i : Fin n, m i ≤ 1
      · have hcard_eq : m.support.card = monomialDeg m := by
          simp only [monomialDeg_eq, Finsupp.sum]
          calc
            m.support.card = ∑ _i ∈ m.support, 1 := by simp
            _ = ∑ i ∈ m.support, m i := Finset.sum_congr rfl fun i hi ↦ by
              have hpos : 1 ≤ m i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
              have hle := hsq i
              omega
        have hterm_le : ∀ e ∈ H.edges,
            |(hyperedgePoly e).coeff m| ≤ if m.support ⊆ e then (2 : ℝ) else 0 := by
          intro e _
          unfold hyperedgePoly
          rw [sub_eq_add_neg, sub_eq_add_neg, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
            AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_neg,
            Finsupp.neg_apply, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply]
          have h1 : (1 : MvPolynomial (Fin n) ℝ).coeff m = 0 := by
            rw [show (1 : MvPolynomial (Fin n) ℝ) = MvPolynomial.C 1 from rfl, MvPolynomial.coeff_C]
            simp [hm0.symm]
          have hc1 := coeff_prod_one_sub_X_mul_prod_X (Finset.disjoint_empty_left e) m
          have hc2 := coeff_prod_one_sub_X_mul_prod_X (Finset.disjoint_empty_right e) m
          simp only [Finset.prod_empty, one_mul, mul_one, Finset.empty_union,
            Finset.union_empty, Finset.empty_subset, true_and] at hc1 hc2
          rw [h1, zero_add, hc1, hc2]
          by_cases hsub : m.support ⊆ e
          · simp only [hsub, hsq, implies_true, and_true, true_and, ↓reduceIte]
            have ha1 : |-(if e ⊆ m.support
                then (-1 : ℝ) ^ (m.support \ e).card else 0)| ≤ 1 := by
              rw [abs_neg]
              split_ifs
              · rw [abs_pow, abs_neg, abs_one, one_pow]
              · norm_num
            have ha2 : |-((-1 : ℝ) ^ (m.support \ ∅).card)| ≤ 1 := by
              rw [abs_neg, abs_pow, abs_neg, abs_one, one_pow]
            exact (abs_add_le _ _).trans (by linarith)
          · simp only [hsub, and_false, ↓reduceIte, neg_zero, add_zero, abs_zero, le_rfl]
        have hcount : (H.edges.filter fun e ↦ m.support ⊆ e).card ≤ n ^ (d - monomialDeg m) := by
          have hsub : H.edges.filter (fun e ↦ m.support ⊆ e) ⊆
              ((Finset.univ : Finset (Fin n)).powersetCard d).filter (fun e ↦ m.support ⊆ e) :=
            Finset.filter_subset_filter _ H.edges_subset_powersetCard
          calc
            (H.edges.filter fun e ↦ m.support ⊆ e).card
              ≤ (((Finset.univ : Finset (Fin n)).powersetCard d).filter
                  fun e ↦ m.support ⊆ e).card := Finset.card_le_card hsub
            _ = (n - m.support.card).choose (d - m.support.card) :=
                card_superset_powersetCard m.support (hcard_eq.le.trans hdeg)
            _ ≤ (n - m.support.card) ^ (d - m.support.card) := choose_le_pow_self _ _
            _ ≤ n ^ (d - m.support.card) := Nat.pow_le_pow_left (Nat.sub_le n _) _
            _ = n ^ (d - monomialDeg m) := by rw [hcard_eq]
        calc
          |∑ e ∈ H.edges, (hyperedgePoly e).coeff m|
            ≤ ∑ e ∈ H.edges, |(hyperedgePoly e).coeff m| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ e ∈ H.edges, (if m.support ⊆ e then (2 : ℝ) else 0) := Finset.sum_le_sum hterm_le
          _ = 2 * ((H.edges.filter fun e ↦ m.support ⊆ e).card : ℝ) := by
              rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
                mul_comm]
          _ ≤ 2 * (n : ℝ) ^ (d - monomialDeg m) := by
              have hcast : ((H.edges.filter fun e ↦ m.support ⊆ e).card : ℝ) ≤
                  (n : ℝ) ^ (d - monomialDeg m) := by exact_mod_cast hcount
              linarith
      · have hzero : ∀ e ∈ H.edges, (hyperedgePoly e).coeff m = 0 := fun e _ ↦ by
          unfold hyperedgePoly
          rw [sub_eq_add_neg, sub_eq_add_neg, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
            AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_neg,
            Finsupp.neg_apply, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply]
          have h1 : (1 : MvPolynomial (Fin n) ℝ).coeff m = 0 := by
            rw [show (1 : MvPolynomial (Fin n) ℝ) = MvPolynomial.C 1 from rfl, MvPolynomial.coeff_C]
            simp [hm0.symm]
          have hc1 := coeff_prod_one_sub_X_mul_prod_X (Finset.disjoint_empty_left e) m
          have hc2 := coeff_prod_one_sub_X_mul_prod_X (Finset.disjoint_empty_right e) m
          simp only [Finset.prod_empty, one_mul, mul_one, hsq, false_and, ↓reduceIte] at hc1 hc2
          simp [h1, hc1, hc2]
        rw [Finset.sum_eq_zero hzero, abs_zero]
        positivity
    · have hzero : ∀ e ∈ H.edges, (hyperedgePoly e).coeff m = 0 := fun e he ↦ by
        by_contra hne
        exact hdeg ((MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)).trans
          (hdeg_e e he))
      rw [Finset.sum_eq_zero hzero, abs_zero]
      positivity

/-- Random-cut averaging lower bound for `Max-HYPERCUT(d)` (`main.tex:709-711`):
for `d ≥ 2` and a `δ`-dense `d`-uniform hypergraph `H`,
`maxHypercutOpt H ≥ (1 - 2^{-(d - 1)}) * δ * n^d`. -/
theorem maxHypercutOpt_ge {d n : ℕ} (hd : 2 ≤ d) (H : TauCeti.UniformHypergraph d (Fin n))
    {δ : ℝ} (hδ : IsDenseHypergraph H δ) :
    (1 - (2 : ℝ) ^ (-((d - 1 : ℕ) : ℤ))) * δ * (n : ℝ) ^ d ≤ maxHypercutOpt H := by
  classical
  have hsum_le : ∑ a : Fin n → Bool, maxHypercutVal H a ≤ (2 : ℝ) ^ n * maxHypercutOpt H := by
    calc
      ∑ a : Fin n → Bool, maxHypercutVal H a
        ≤ ∑ _a : Fin n → Bool, maxHypercutOpt H := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          rw [← evalObj_maxHypercutPIP (by omega)]
          exact (maxHypercutPIP H).evalObj_le_optValue (isFeasibleSol_maxHypercutPIP H a)
      _ = (2 : ℝ) ^ n * maxHypercutOpt H := by simp [Fintype.card_bool, Fintype.card_fin]
  have hsum_ge : (2 : ℝ) ^ n * ((1 - (2 : ℝ) ^ (-((d - 1 : ℕ) : ℤ))) * (H.edges.card : ℝ)) =
      ∑ a : Fin n → Bool, maxHypercutVal H a := by
    have hrew : ∑ a : Fin n → Bool, maxHypercutVal H a =
        ∑ e ∈ H.edges, ((Finset.univ.filter fun a : Fin n → Bool ↦ hyperedgeCut e a).card : ℝ) := by
      simp_rw [maxHypercutVal, ← Finset.sum_boole]
      rw [Finset.sum_comm]
    rw [hrew]
    have heach : ∀ e ∈ H.edges,
        ((Finset.univ.filter fun a : Fin n → Bool ↦ hyperedgeCut e a).card : ℝ) =
          (2 : ℝ) ^ n * (1 - (2 : ℝ) ^ (-((d - 1 : ℕ) : ℤ))) := by
      intro e he
      have hcard_e : e.card = d := H.edge_card e he
      have hdn : d ≤ n := by
        calc
          d = e.card := hcard_e.symm
          _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ e
          _ = n := by simp
      let allF := (Finset.univ : Finset (Fin n → Bool)).filter fun a ↦
        (∀ i ∈ e, a i = false) ∧ (∀ j ∈ (∅ : Finset (Fin n)), a j = true)
      let allT := (Finset.univ : Finset (Fin n → Bool)).filter fun a ↦
        (∀ i ∈ (∅ : Finset (Fin n)), a i = false) ∧ (∀ j ∈ e, a j = true)
      have hdisj_FT : Disjoint allF allT := by
        rw [Finset.disjoint_left]
        intro a haF haT
        have hne : e.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨i, hi⟩ := hne
        have h1 := (Finset.mem_filter.mp haF).2.1 i hi
        have h2 := (Finset.mem_filter.mp haT).2.2 i hi
        rw [h1] at h2
        exact Bool.false_ne_true h2
      have hcompl : (Finset.univ.filter fun a : Fin n → Bool ↦ hyperedgeCut e a) =
          Finset.univ \ (allF ∪ allT) := by
        ext a
        rw [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter,
          Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
          and_true, hyperedgeCut]
        constructor
        · rintro ⟨⟨i, hi, hai⟩, ⟨j, hj, haj⟩⟩ (hF | hT)
          · exact absurd (hF i hi) (by simp [hai])
          · exact absurd (hT j hj) (by simp [haj])
        · intro h
          have hnotF : ¬∀ i ∈ e, a i = false := fun hF ↦ h (Or.inl hF)
          have hnotT : ¬∀ j ∈ e, a j = true := fun hT ↦ h (Or.inr hT)
          push Not at hnotF hnotT
          obtain ⟨i, hi, hai⟩ := hnotF
          obtain ⟨j, hj, haj⟩ := hnotT
          refine ⟨⟨i, hi, ?_⟩, ⟨j, hj, ?_⟩⟩
          · cases hx : a i
            · exact absurd hx hai
            · rfl
          · cases hx : a j
            · rfl
            · exact absurd hx haj
      have hcF : allF.card = 2 ^ (n - d) := by
        dsimp only [allF]
        rw [card_bool_agree_on (Finset.disjoint_empty_right e), Finset.card_empty, add_zero,
          hcard_e]
      have hcT : allT.card = 2 ^ (n - d) := by
        dsimp only [allT]
        rw [card_bool_agree_on (Finset.disjoint_empty_left e), Finset.card_empty, zero_add, hcard_e]
      have hcard_u : (allF ∪ allT).card = 2 * 2 ^ (n - d) := by
        rw [Finset.card_union_of_disjoint hdisj_FT, hcF, hcT, two_mul]
      have hcard_cut : (Finset.univ.filter fun a : Fin n → Bool ↦ hyperedgeCut e a).card =
          2 ^ n - 2 * 2 ^ (n - d) := by
        rw [hcompl, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hcard_u]
      have h2pow : 2 * 2 ^ (n - d) = 2 ^ (n - (d - 1)) := by
        rw [← pow_succ', show n - d + 1 = n - (d - 1) by omega]
      have hle_pow : 2 * 2 ^ (n - d) ≤ 2 ^ n := by
        rw [h2pow]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [hcard_cut, h2pow, Nat.cast_sub (by rwa [← h2pow])]
      push_cast
      rw [zpow_neg, zpow_natCast, mul_sub, mul_one,
        pow_sub₀ (2 : ℝ) (by norm_num) (by omega : d - 1 ≤ n)]
    rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul]
    ring
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h1 : (1 - (2 : ℝ) ^ (-((d - 1 : ℕ) : ℤ))) * (H.edges.card : ℝ) ≤ maxHypercutOpt H := by
    nlinarith
  have hcoeff_nn : 0 ≤ 1 - (2 : ℝ) ^ (-((d - 1 : ℕ) : ℤ)) := by
    rw [zpow_neg, zpow_natCast]
    linarith [inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := d - 1))]
  have hdense : δ * (n : ℝ) ^ d ≤ (H.edges.card : ℝ) := (isDenseHypergraph_iff H δ).mp hδ
  calc
    (1 - (2 : ℝ) ^ (-((d - 1 : ℕ) : ℤ))) * δ * (n : ℝ) ^ d
      = (1 - (2 : ℝ) ^ (-((d - 1 : ℕ) : ℤ))) * (δ * (n : ℝ) ^ d) := by ring
    _ ≤ (1 - (2 : ℝ) ^ (-((d - 1 : ℕ) : ℤ))) * (H.edges.card : ℝ) :=
        mul_le_mul_of_nonneg_left hdense hcoeff_nn
    _ ≤ maxHypercutOpt H := h1

/-- Multiplicative `\textsc{LA-PTAS}` guarantee for `δ`-dense `Max-HYPERCUT(d)` (`d ≥ 2`,
`main.tex:708-711`): achieves
`maxHypercutVal H z ≥ |OPT| * (1 - ε - 16 e d (d - 1) * error / (δ * s))`
with probability at least `1 / 2`. -/
theorem laPtas_maxHypercut_approx {d n s f T : ℕ} [NeZero n] (hd : 2 ≤ d) (hn : 2 ≤ n)
    (hf : 1 ≤ f) (hs1 : 1 ≤ s) (H : TauCeti.UniformHypergraph d (Fin n)) {δ ε β : ℝ}
    (hδ_dense : IsDenseHypergraph H δ) (hδ : 0 < δ) (hε : 0 < ε)
    (a aHat : Fin n → Bool) (ha_opt : maxHypercutVal H a = maxHypercutOpt H)
    (hβ1 : 1 ≤ β) (hβc : 4 * Real.exp 1 ≤ β)
    (hf_bound : 2 * ((0 : ℝ) + 1) * ((n : ℝ) + 4) * (n : ℝ) ^ d ≤ (n : ℝ) ^ (f + 1))
    (hs : 6 * ((f : ℝ) + 1) * (d : ℝ) * β * Real.log n /
      min (laPtasEps 2 (δ * ε / 2) d) (laPtasEps 2 (δ * ε / 2) d ^ 2) ≤ (s : ℝ))
    (hT : 8 * Real.exp 1 * (n : ℝ) ^ d / (2 : ℝ) ^ T ≤ (δ * ε / 2) * (n : ℝ) ^ d / 4)
    (hn_round : (4 * Real.exp 1 * Real.sqrt f) * (d : ℝ) * (n : ℝ) ^ ((d : ℝ) - 1 / 2) *
      Real.sqrt (Real.log n) ≤ (δ * ε / 2) * (n : ℝ) ^ d / 4) :
    (1 : ℝ) / 2 ≤
      ((laPtasPMF (s := s) (maxHypercutPIP H) 2 (laPtasEps 2 (δ * ε / 2) d) d T f
        aHat).toOuterMeasure
        {q | (1 - ε - 16 * Real.exp 1 * (d : ℝ) * ((d : ℝ) - 1) *
                (predictionError q.1 a aHat / (δ * (s : ℝ)))) * maxHypercutOpt H ≤
              maxHypercutVal H q.2}).toReal := by
  have hε_pip : 0 < δ * ε / 2 := by positivity
  have hT' :
      4 * (2 : ℝ) * Real.exp 1 * (n : ℝ) ^ d / (2 : ℝ) ^ T ≤ (δ * ε / 2) * (n : ℝ) ^ d / 4 := by
    linarith
  have hround' : (2 * (2 : ℝ) * Real.exp 1 * Real.sqrt f) * (d : ℝ) * (n : ℝ) ^ ((d : ℝ) - 1 / 2) *
      Real.sqrt (Real.log n) ≤ (δ * ε / 2) * (n : ℝ) ^ d / 4 := by linarith
  have hβc' : 2 * (2 : ℝ) * Real.exp 1 ≤ β := by linarith
  have hbase := laPtas_approx hn hf hs1 (by norm_num) hβ1 hβc' hε_pip (maxHypercutPIP H)
    ((isSmoothPIP_iff 2 d (maxHypercutPIP H)).mpr
      ⟨isSmooth_maxHypercutPoly (by omega) H, fun j ↦ Fin.elim0 j⟩) a aHat
    (isFeasibleSol_maxHypercutPIP H a) (by rw [evalObj_maxHypercutPIP (by omega)]; exact ha_opt)
    (by simpa using hf_bound) hs hT' hround'
  have hopt_lb : δ * (n : ℝ) ^ d / 2 ≤ (maxHypercutPIP H).optValue := by
    have h1 := maxHypercutOpt_ge hd H hδ_dense
    have h2 : (1 : ℝ) / 2 ≤ 1 - (2 : ℝ) ^ (-((d - 1 : ℕ) : ℤ)) := by
      rw [zpow_neg, zpow_natCast]
      have : (2 : ℝ) ≤ (2 : ℝ) ^ (d - 1) := by
        have : 2 ≤ 2 ^ (d - 1) := ((le_refl 2).trans_eq (pow_one 2).symm).trans
          (Nat.pow_le_pow_right (by norm_num) (by omega))
        exact_mod_cast this
      linarith [inv_anti₀ zero_lt_two this]
    have hprod : δ * (n : ℝ) ^ d / 2 ≤ (1 - (2 : ℝ) ^ (-((d - 1 : ℕ) : ℤ))) * δ * (n : ℝ) ^ d := by
      nlinarith [show 0 ≤ δ * (n : ℝ) ^ d by positivity]
    exact hprod.trans h1
  refine hbase.trans (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono fun q hq ↦ ?_))
  have hq1 := hq.1
  rw [evalObj_maxHypercutPIP (by omega)] at hq1
  change (maxHypercutPIP H).optValue - _ ≤ maxHypercutVal H q.2 at hq1
  change (1 - ε - 16 * Real.exp 1 * (d : ℝ) * ((d : ℝ) - 1) *
    (predictionError q.1 a aHat / (δ * (s : ℝ)))) * (maxHypercutPIP H).optValue ≤
      maxHypercutVal H q.2
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
  have herr_nn : 0 ≤ predictionError q.1 a aHat := predictionError_nonneg q.1 a aHat
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) * ((d : ℝ) - 1) := by
    have : (2 : ℝ) ≤ d := Nat.cast_le.mpr hd
    nlinarith
  have hcoeff_nn : 0 ≤ ε + 16 * Real.exp 1 * (d : ℝ) * ((d : ℝ) - 1) *
      (predictionError q.1 a aHat / (δ * (s : ℝ))) := by
    have : 0 ≤ 16 * Real.exp 1 * ((d : ℝ) * ((d : ℝ) - 1)) *
        (predictionError q.1 a aHat / (δ * (s : ℝ))) := by positivity
    linarith
  have hloss : (δ * ε / 2 + 4 * 2 * Real.exp 1 * (d : ℝ) * ((d : ℝ) - 1) *
      (predictionError q.1 a aHat / (s : ℝ))) * (n : ℝ) ^ d =
      (ε + 16 * Real.exp 1 * (d : ℝ) * ((d : ℝ) - 1) *
        (predictionError q.1 a aHat / (δ * (s : ℝ)))) * (δ * (n : ℝ) ^ d / 2) := by
    field_simp
    ring
  have hle := mul_le_mul_of_nonneg_left hopt_lb hcoeff_nn
  linarith

end Papers.arxiv_2402_02062
