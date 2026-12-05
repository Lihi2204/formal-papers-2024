module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arseny Mingajev, "On the polynomial
   equation $P(Q(x_1,\ldots,x_m))=Q(P(x_1),\ldots,P(x_m))$", arXiv:2412.10465,
   https://arxiv.org/abs/2412.10465v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_10465.Defs
public import Papers.arxiv_2412_10465.Homogeneous
public import Papers.arxiv_2412_10465.TwoVariable
public import Mathlib.Algebra.MvPolynomial.Equiv
public import TauCeti.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Inductive Step and Main Classification Theorem (Section 3)

This module formalizes the remaining Section 3 arguments of the paper and completes the proof of
Theorem 1.2 for an arbitrary number of variables $\nu \ge 2$ under standard Lean axioms.
Specifically, it wraps the general-dimension leading-coefficient nonconstancy lemma
(`lemma_3_2`), establishes Equation (3.1) for monic $P$ when $\deg_{x_\nu} Q \ge 1$
(`eq_three_one`), proves the repaired inductive characterization (`lemma_3_3_repaired`) for the
equation $Q(x_1, \ldots, x_k)^n = Q(P(x_1), \ldots, P(x_k))$ with $P(0) = 0$, completes
Theorem 1.2 for all $\nu \ge 2$ (`main_theorem`), and verifies non-vacuity on an explicit
non-monic, non-vanishing-at-$0$ solution in three variables (`main_theorem_nonvacuity`).

## Main declarations

* `Papers.arxiv_2412_10465.lemma_3_2`: under the hypotheses of Theorem 1.2 for $\nu = m + 1$,
  for every coordinate $i$, the leading coefficient of `MvPolynomial.finSuccEquiv' ℂ i Q` is
  nonconstant (total degree at least $1$).
* `Papers.arxiv_2412_10465.eq_three_one`: Equation (3.1) for monic $P$ and
  $1 \le \deg_{x_\nu} Q$, proving
  $Q_m(x_1, \ldots, x_{\nu - 1})^n = Q_m(P(x_1), \ldots, P(x_{\nu - 1}))$.
* `Papers.arxiv_2412_10465.lemma_3_3_repaired`: repaired Lemma 3.3, showing that if
  $Q \in \mathbb{C}[x_1, \ldots, x_k]$ ($k \ge 1$) is nonconstant, $P(0) = 0$, $n = \deg P > 1$,
  and $Q(x_1, \ldots, x_k)^n = Q(P(x_1), \ldots, P(x_k))$, then $P$ is affinely conjugate via
  some $e \in \mathrm{Aff}(\mathbb{C})$ to $x^n$ and $Q(e^{-1}(x_1), \ldots, e^{-1}(x_k))$ is a
  nonzero monomial $c x^\alpha$ with $c^{n - 1} = 1$.
* `Papers.arxiv_2412_10465.main_theorem`: Theorem 1.2 for arbitrary $\nu \ge 2$: every
  nondegenerate pair $(P, Q) \in \mathscr{S}_\nu$ with $\deg P > 1$ is simultaneously affinely
  conjugate to $(x^n, c x^\alpha)$ with $\alpha \neq 0$ and $c^{n - 1} = 1$.
* `Papers.arxiv_2412_10465.main_theorem_nonvacuity`: explicit non-monic, $P(0) \neq 0$
  three-variable witness satisfying all hypotheses of `main_theorem`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2412.10465v1`):

* Section 3, Lemma 3.2 (`\label{lemma: 3.2}`, lines 423–429):
  `lemma_3_2`.
* Section 3, equation `\eqref{3.1}` (lines 431–455):
  `eq_three_one`.
* Section 3, Lemma 3.3 (`\label{lemma: 3.3}`, lines 457–482):
  `lemma_3_3_repaired`.
* Section 1, Theorem 1.2 (`\label{th: main}`, lines 222–230) and Section 3 (line 484):
  `main_theorem`.

## Formalization Notes

1. **Equation (3.1) typo and $\deg_{x_\nu} Q = 0$ edge case**: In
   `main.tex` (line 451), the right-hand side of `\eqref{3.1}`
   is misprinted as $Q_m(P(x_1, \ldots, x_{\nu - 1}))$ instead of
   $Q_m(P(x_1), \ldots, P(x_{\nu - 1}))$; `eq_three_one` states the intended multivariate
   substitution `MvPolynomial.bind₁ (fun j ↦ Polynomial.aeval (MvPolynomial.X j) P) Q_lead`.
   Furthermore, lines 448–452 implicitly assume $m = \deg_{x_\nu} Q \ge 1$ (if $m = 0$, the
   equation relates the constant term $Q_0$ rather than a positive-degree leading coefficient,
   matching the $\nu - 1$ case). `eq_three_one` makes $1 \le \deg_{x_\nu} Q$ explicit, and
   `main_theorem` handles $\deg_{x_\nu} Q = 0$ by reducing directly to the inductive hypothesis
   in $\nu - 1$ variables.
2. **Lemma 3.3 statement repair**: In `main.tex` (lines 457–459),
   Lemma 3.3 concludes that `(P, Q)` are affinely conjugate to monomials, which does not apply
   verbatim via `conjMvPoly` because `\eqref{3.1}` has $Q^n$ on the left rather than $P(Q)$
   (translating or scaling $Q$ changes $Q^n$ differently from $P(Q)$). `lemma_3_3_repaired` gives
   the sharp conclusion needed for Theorem 1.2: $P$ is conjugate via $e$ to $x^n$ while the
   coordinate substitution $Q(e^{-1}(x_1), \ldots, e^{-1}(x_k))$ (rather than `conjMvPoly e Q`)
   is $c x^\alpha$ with $c^{n - 1} = 1$. In the $c = 0$ case at lines 481–482, the proof of
   `lemma_3_3_repaired` proceeds directly by factoring `Qpoly = F.map C * Qtilde` where
   $F \in \mathbb{C}[x]$ is monic and `Qtilde` has no constant complex roots, proving
   `F ^ n ∣ F.comp P` in $\mathbb{C}[x]$, and concluding by degree comparison.
-/

public section

namespace Papers.arxiv_2412_10465

/-! ### Leading-Coefficient Nonconstancy and Equation (3.1) -/

/-- Lemma 3.2: under the hypotheses of Theorem 1.2 for $\nu = m + 1 \ge 2$, the leading
coefficient of `Q` viewed as a polynomial in any coordinate `x_i` is nonconstant. -/
theorem lemma_3_2 {m : ℕ} (hm : 1 ≤ m) {P : Polynomial ℂ}
    {Q : MvPolynomial (Fin (m + 1)) ℂ} (hPQ : (P, Q) ∈ commPairSet (m + 1))
    (hdeg : 1 < P.natDegree) (hnondeg : NotUnivariate Q) (i : Fin (m + 1)) :
    1 ≤ (MvPolynomial.finSuccEquiv' ℂ i Q).leadingCoeff.totalDegree :=
  leadCoeff_finSuccEquiv'_not_const hm hPQ hdeg hnondeg i

/-- Equation (3.1): when `P` is monic of degree `n ≥ 1`, `(P, Q)` satisfies `polyCommEq`, and
`1 ≤ deg_{x_last} Q`, the leading coefficient `Q_lead` in `x_last` satisfies
`Q_lead ^ n = Q_lead(P(x_0), ..., P(x_{m - 1}))`. -/
theorem eq_three_one {m : ℕ} {P : Polynomial ℂ} (hmon : P.Monic) (hP : 1 ≤ P.natDegree)
    {Q : MvPolynomial (Fin (m + 1)) ℂ} (hcomm : polyCommEq P Q)
    (hm : 1 ≤ (MvPolynomial.finSuccEquiv' ℂ (Fin.last m) Q).natDegree) :
    let Q_lead := (MvPolynomial.finSuccEquiv' ℂ (Fin.last m) Q).leadingCoeff
    Q_lead ^ P.natDegree =
      MvPolynomial.bind₁ (fun j ↦ Polynomial.aeval (MvPolynomial.X j) P) Q_lead := by
  have h := leadingCoeff_finSuccEquiv'_pow_eq_bind₁ hP hcomm (Fin.last m) hm
  simpa [hmon.leadingCoeff] using h

/-! ### Helper Lemmas for Lemma 3.3 -/

private lemma aeval_eq_eval' {σ R : Type*} [CommSemiring R] (f : σ → R)
    (p : MvPolynomial σ R) :
    MvPolynomial.aeval f p = MvPolynomial.eval f p := by
  rw [← MvPolynomial.coe_aeval_eq_eval]
  rfl

private lemma finsupp_finset_sum_apply {α ι : Type*} (s : Finset ι) (f : ι → α →₀ ℕ) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Finsupp.add_apply, ih]

private lemma aeval_X_eq_map_C' {σ : Type*} (P : Polynomial ℂ) :
    Polynomial.aeval (Polynomial.X : Polynomial (MvPolynomial σ ℂ)) P =
      P.map MvPolynomial.C := by
  have h :
      (Polynomial.aeval (Polynomial.X : Polynomial (MvPolynomial σ ℂ))).toRingHom =
        Polynomial.mapRingHom (MvPolynomial.C : ℂ →+* MvPolynomial σ ℂ) :=
    Polynomial.ringHom_ext (fun c ↦ by simp [Polynomial.algebraMap_apply]) (by simp)
  exact RingHom.congr_fun h P

private lemma finSuccEquiv'_bind₁_aeval {m : ℕ} (P : Polynomial ℂ)
    (Q : MvPolynomial (Fin (m + 1)) ℂ) (i : Fin (m + 1)) :
    MvPolynomial.finSuccEquiv' ℂ i
        (MvPolynomial.bind₁ (fun j ↦ Polynomial.aeval (MvPolynomial.X j) P) Q) =
      ((MvPolynomial.finSuccEquiv' ℂ i Q).map
        (MvPolynomial.bind₁
          (fun j ↦ Polynomial.aeval (MvPolynomial.X j) P)).toRingHom).comp
        (P.map MvPolynomial.C) := by
  let e := MvPolynomial.finSuccEquiv' ℂ i
  let φ : Fin (m + 1) → MvPolynomial (Fin (m + 1)) ℂ :=
    fun j ↦ Polynomial.aeval (MvPolynomial.X j) P
  let ψ : MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ :=
    MvPolynomial.bind₁ (fun j ↦ Polynomial.aeval (MvPolynomial.X j) P)
  have hhom :
      (e.toAlgHom.toRingHom.comp (MvPolynomial.bind₁ φ).toRingHom).comp
          e.symm.toAlgHom.toRingHom =
        (Polynomial.compRingHom (P.map MvPolynomial.C)).comp
          (Polynomial.mapRingHom ψ.toRingHom) := by
    apply Polynomial.ringHom_ext
    · intro g
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.coe_mapRingHom, Polynomial.coe_compRingHom, Polynomial.map_C,
        Polynomial.C_comp]
      change e (MvPolynomial.bind₁ φ (e.symm (Polynomial.C g))) = Polynomial.C (ψ g)
      rw [MvPolynomial.finSuccEquiv'_symm_C, MvPolynomial.bind₁_rename]
      have halg :
          e.toAlgHom.comp (MvPolynomial.bind₁ (φ ∘ i.succAbove)) =
            Polynomial.CAlgHom.comp ψ := by
        apply MvPolynomial.algHom_ext
        intro j
        simp only [AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply,
          MvPolynomial.bind₁_X_right, ψ, φ]
        rw [← Polynomial.aeval_algHom_apply, MvPolynomial.finSuccEquiv'_X_succAbove]
        change Polynomial.aeval (Polynomial.CAlgHom (R := ℂ) (MvPolynomial.X j)) P =
          Polynomial.CAlgHom (Polynomial.aeval (MvPolynomial.X j) P)
        exact Polynomial.aeval_algHom_apply
          (Polynomial.CAlgHom (R := ℂ) (A := MvPolynomial (Fin m) ℂ)) (MvPolynomial.X j) P
      exact AlgHom.congr_fun halg g
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.coe_mapRingHom, Polynomial.coe_compRingHom, Polynomial.map_X,
        Polynomial.X_comp]
      change e (MvPolynomial.bind₁ φ (e.symm Polynomial.X)) = P.map MvPolynomial.C
      rw [MvPolynomial.finSuccEquiv'_symm_X, MvPolynomial.bind₁_X_right]
      dsimp [φ]
      rw [← Polynomial.aeval_algHom_apply, MvPolynomial.finSuccEquiv'_X_self, aeval_X_eq_map_C']
  have hrhs := RingHom.congr_fun hhom (e Q)
  change e (MvPolynomial.bind₁ φ (e.symm (e Q))) =
    ((e Q).map ψ.toRingHom).comp (P.map MvPolynomial.C) at hrhs
  rwa [AlgEquiv.symm_apply_apply] at hrhs

private lemma bind₁_aeval_injective {k : ℕ} {P : Polynomial ℂ} (hdeg : 1 < P.natDegree) :
    Function.Injective
      (MvPolynomial.bind₁
        (fun j : Fin k ↦ Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin k) ℂ) P)) := by
  intro g₁ g₂ h
  apply MvPolynomial.funext
  intro x
  have hsurj : ∀ z : ℂ, ∃ w : ℂ, P.eval w = z := by
    intro z
    have hpos : 0 < (P - Polynomial.C z).degree := by
      rw [Polynomial.degree_sub_C (Polynomial.natDegree_pos_iff_degree_pos.mp (by omega))]
      exact Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)
    obtain ⟨w, hw⟩ := Complex.exists_root hpos
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero] at hw
    exact ⟨w, hw⟩
  choose y hy using hsurj
  have hev := congrArg (MvPolynomial.eval fun i ↦ y (x i)) h
  have heval_bind : ∀ g : MvPolynomial (Fin k) ℂ,
      MvPolynomial.eval (fun i ↦ y (x i))
          (MvPolynomial.bind₁ (fun j ↦ Polynomial.aeval (MvPolynomial.X j) P) g) =
        MvPolynomial.eval x g := by
    intro g
    rw [← aeval_eq_eval', MvPolynomial.aeval_bind₁, ← aeval_eq_eval']
    refine congrArg (fun f ↦ MvPolynomial.aeval f g) (funext fun i ↦ ?_)
    rw [← Polynomial.aeval_algHom_apply]
    simp [hy (x i)]
  rw [heval_bind g₁, heval_bind g₂] at hev
  exact hev

private lemma totalDegree_C_mul_eq' {σ : Type*} {c : ℂ} (hc : c ≠ 0)
    (R : MvPolynomial σ ℂ) : (MvPolynomial.C c * R).totalDegree = R.totalDegree := by
  apply le_antisymm
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
  · have hmul : MvPolynomial.C c⁻¹ * (MvPolynomial.C c * R) = R := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
    conv_lhs => rw [← hmul]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]

private lemma aeval_X_support_subset {k : ℕ} (i : Fin k) (f : Polynomial ℂ)
    {γ : Fin k →₀ ℕ}
    (hγ : γ ∈ (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin k) ℂ) f).support) :
    ∃ d ≤ f.natDegree, γ = Finsupp.single i d := by
  rw [Polynomial.aeval_eq_sum_range] at hγ
  obtain ⟨d, hd, hγd⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hγ)
  rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_X_pow_eq_monomial] at hγd
  have hmem := Finset.mem_singleton.mp
    (Finset.mem_of_subset MvPolynomial.support_monomial_subset hγd)
  exact ⟨d, Nat.lt_succ_iff.mp (Finset.mem_range.mp hd), hmem⟩

private lemma coeff_aeval_X_single {k : ℕ} (i : Fin k) (f : Polynomial ℂ) (d : ℕ) :
    (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin k) ℂ) f).coeff
        (Finsupp.single i d) = f.coeff d := by
  rw [Polynomial.aeval_eq_sum_range, MvPolynomial.coeff_sum]
  by_cases hd : d < f.natDegree + 1
  · rw [Finset.sum_eq_single d]
    · rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_X_pow_eq_monomial,
        MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr fun nh ↦ absurd rfl nh]
    · intro m _ hm
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_X_pow_eq_monomial,
        MvPolynomial.coeff_monomial]
      exact ite_eq_right_iff.mpr fun h ↦ absurd (Finsupp.single_injective i h) hm
    · intro hnot
      exact absurd (Finset.mem_range.mpr hd) hnot
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Finset.sum_eq_zero]
    intro m hm
    have hm_lt : m < f.natDegree + 1 := Finset.mem_range.mp hm
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_X_pow_eq_monomial,
      MvPolynomial.coeff_monomial]
    exact ite_eq_right_iff.mpr fun h ↦
      absurd (Finsupp.single_injective i h) (by omega)

private lemma prod_aeval_X_support_bound {k : ℕ} {P : Polynomial ℂ}
    (s : Finset (Fin k)) (β : Fin k →₀ ℕ) {γ : Fin k →₀ ℕ}
    (hγ : γ ∈ (∏ i ∈ s, Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin k) ℂ)
      (P ^ β i)).support) :
    (∀ j ∉ s, γ j = 0) ∧ (∀ j ∈ s, γ j ≤ P.natDegree * β j) := by
  classical
  induction s using Finset.induction_on generalizing γ with
  | empty =>
    simp only [Finset.prod_empty, MvPolynomial.support_one, Finset.mem_singleton] at hγ
    subst hγ
    simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi] at hγ
    obtain ⟨γ₁, hγ₁, γ₂, hγ₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hγ)
    obtain ⟨d, hd, rfl⟩ := aeval_X_support_subset i (P ^ β i) hγ₁
    have hd_le : d ≤ P.natDegree * β i := by
      rwa [Polynomial.natDegree_pow, mul_comm] at hd
    obtain ⟨hnot, hmem⟩ := ih hγ₂
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · have hji : j ≠ i := fun heq ↦ hj (heq ▸ Finset.mem_insert_self i s)
      have hjs : j ∉ s := fun hmem' ↦ hj (Finset.mem_insert_of_mem hmem')
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hji, hnot j hjs, zero_add]
    · rcases Finset.mem_insert.mp hj with rfl | hjs
      · rw [Finsupp.add_apply, Finsupp.single_eq_same, hnot j hi, add_zero]
        exact hd_le
      · have hji : j ≠ i := fun heq ↦ hi (heq ▸ hjs)
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hji, zero_add]
        exact hmem j hjs

private lemma prod_aeval_X_coeff_top {k : ℕ} {P : Polynomial ℂ}
    (s : Finset (Fin k)) (β : Fin k →₀ ℕ) :
    (∏ i ∈ s, Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin k) ℂ)
        (P ^ β i)).coeff (∑ i ∈ s, Finsupp.single i (P.natDegree * β i)) =
      ∏ i ∈ s, P.leadingCoeff ^ β i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi,
      MvPolynomial.coeff_mul]
    let x₀ : (Fin k →₀ ℕ) × (Fin k →₀ ℕ) :=
      (Finsupp.single i (P.natDegree * β i), ∑ j ∈ s, Finsupp.single j (P.natDegree * β j))
    rw [Finset.sum_eq_single x₀]
    · rw [coeff_aeval_X_single, mul_comm (P.natDegree) (β i), ← Polynomial.natDegree_pow,
        Polynomial.coeff_natDegree, Polynomial.leadingCoeff_pow, ih]
    · intro x hx hxne
      have hadd := Finset.mem_antidiagonal.mp hx
      by_cases hx1 : x.1 ∈ (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin k) ℂ)
          (P ^ β i)).support
      · by_cases hx2 : x.2 ∈ (∏ j ∈ s,
            Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin k) ℂ) (P ^ β j)).support
        · obtain ⟨d, _, hx1_eq⟩ := aeval_X_support_subset i (P ^ β i) hx1
          obtain ⟨hnot, _⟩ := prod_aeval_X_support_bound s β hx2
          have hi_val := congrArg (fun f : Fin k →₀ ℕ ↦ f i) hadd
          have hsum_i : (∑ j ∈ s, Finsupp.single j (P.natDegree * β j)) i = 0 := by
            rw [finsupp_finset_sum_apply]
            exact Finset.sum_eq_zero fun j hj ↦
              Finsupp.single_eq_of_ne (fun heq ↦ hi (heq ▸ hj))
          rw [Finsupp.add_apply, hx1_eq, Finsupp.single_eq_same, hnot i hi, add_zero,
            Finsupp.add_apply, Finsupp.single_eq_same, hsum_i, add_zero] at hi_val
          have hx1_top : x.1 = Finsupp.single i (P.natDegree * β i) := by rw [hx1_eq, hi_val]
          have hx2_top : x.2 = ∑ j ∈ s, Finsupp.single j (P.natDegree * β j) := by
            rw [hx1_top] at hadd
            exact add_left_cancel hadd
          exact absurd (Prod.ext hx1_top hx2_top) hxne
        · rw [MvPolynomial.notMem_support_iff.mp hx2, mul_zero]
      · rw [MvPolynomial.notMem_support_iff.mp hx1, zero_mul]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr (by simp [x₀])) hnot

private lemma natDegree_mul_totalDegree_le_bind₁ {k : ℕ} {P : Polynomial ℂ}
    (hdeg : 1 < P.natDegree) (g : MvPolynomial (Fin k) ℂ) :
    P.natDegree * g.totalDegree ≤
      (MvPolynomial.bind₁ (fun j ↦ Polynomial.aeval (MvPolynomial.X j) P) g).totalDegree := by
  by_cases hg : g.totalDegree = 0
  · rw [hg, mul_zero]
    exact Nat.zero_le _
  have hg0 : g ≠ 0 := by
    intro h
    rw [h, MvPolynomial.totalDegree_zero] at hg
    exact hg rfl
  have hP0 : P ≠ 0 := by rintro rfl; simp at hdeg
  have hsupp_ne : g.support.Nonempty := MvPolynomial.support_nonempty.mpr hg0
  obtain ⟨α, hα_supp, hα_max⟩ := Finset.exists_mem_eq_sup _ hsupp_ne Finsupp.degree
  have hα_deg : α.degree = g.totalDegree := by
    rw [MvPolynomial.totalDegree_eq, ← hα_max]
    refine Finset.sup_congr rfl fun β _ ↦ ?_
    rw [Finsupp.degree_eq_sum, Finsupp.card_toMultiset, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    rfl
  set ψ : MvPolynomial (Fin k) ℂ →ₐ[ℂ] MvPolynomial (Fin k) ℂ :=
    MvPolynomial.bind₁ (fun j ↦ Polynomial.aeval (MvPolynomial.X j) P)
  have htop_coeff : (ψ g).coeff (P.natDegree • α) =
      g.coeff α * P.leadingCoeff ^ α.degree := by
    conv_lhs => rw [g.as_sum, map_sum, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single α]
    · rw [MvPolynomial.bind₁_monomial, MvPolynomial.coeff_C_mul]
      have hpow : (∏ i ∈ α.support, (Polynomial.aeval
            (MvPolynomial.X i : MvPolynomial (Fin k) ℂ) P) ^ α i) =
          ∏ i : Fin k, Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin k) ℂ)
            (P ^ α i) := by
        rw [Finset.prod_subset (Finset.subset_univ α.support)]
        · exact Finset.prod_congr rfl fun i _ ↦ (map_pow _ P (α i)).symm
        · intro i _ hi
          simp [Finsupp.notMem_support_iff.mp hi]
      have hsmul : (∑ i : Fin k, Finsupp.single i (P.natDegree * α i)) = P.natDegree • α := by
        ext j
        rw [finsupp_finset_sum_apply]
        rw [Finset.sum_eq_single j]
        · rw [Finsupp.single_eq_same, Finsupp.smul_apply, smul_eq_mul]
        · intro i _ hi
          exact Finsupp.single_eq_of_ne hi.symm
        · intro hj
          exact absurd (Finset.mem_univ j) hj
      rw [hpow, ← hsmul, prod_aeval_X_coeff_top Finset.univ α, Finsupp.degree_eq_sum,
        Finset.prod_pow_eq_pow_sum]
    · intro β hβ hβα
      rw [MvPolynomial.bind₁_monomial, MvPolynomial.coeff_C_mul]
      have hpow : (∏ i ∈ β.support, (Polynomial.aeval
            (MvPolynomial.X i : MvPolynomial (Fin k) ℂ) P) ^ β i) =
          ∏ i : Fin k, Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin k) ℂ)
            (P ^ β i) := by
        rw [Finset.prod_subset (Finset.subset_univ β.support)]
        · exact Finset.prod_congr rfl fun i _ ↦ (map_pow _ P (β i)).symm
        · intro i _ hi
          simp [Finsupp.notMem_support_iff.mp hi]
      rw [hpow]
      by_cases hmem : P.natDegree • α ∈
          (∏ i : Fin k, Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin k) ℂ)
            (P ^ β i)).support
      · exfalso
        have hbd := (prod_aeval_X_support_bound Finset.univ β hmem).2
        have hle : ∀ i : Fin k, α i ≤ β i := by
          intro i
          have hi := hbd i (Finset.mem_univ i)
          rw [Finsupp.smul_apply, smul_eq_mul] at hi
          exact Nat.le_of_mul_le_mul_left hi (by omega)
        have hdeg_le : β.degree ≤ α.degree := by
          rw [← hα_max]
          exact Finset.le_sup hβ
        have hsum_eq : ∑ i : Fin k, α i = ∑ i : Fin k, β i := by
          apply le_antisymm
          · exact Finset.sum_le_sum fun i _ ↦ hle i
          · simpa only [Finsupp.degree_eq_sum] using hdeg_le
        have heq_coord : ∀ i ∈ Finset.univ, α i = β i :=
          (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hle i)).mp hsum_eq
        exact hβα (Finsupp.ext fun i ↦ (heq_coord i (Finset.mem_univ i)).symm)
      · rw [MvPolynomial.notMem_support_iff.mp hmem, mul_zero]
    · intro hnot
      exact absurd hα_supp hnot
  have hcoeff_ne : (ψ g).coeff (P.natDegree • α) ≠ 0 := by
    rw [htop_coeff]
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hα_supp)
      (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hP0))
  have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hcoeff_ne)
  have hdeg_smul : (P.natDegree • α).sum (fun _ e ↦ e) = P.natDegree * g.totalDegree := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simp only [Finsupp.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← Finsupp.degree_eq_sum,
      hα_deg]
  rwa [hdeg_smul] at hle

private lemma coeff_finset_sum' {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (d : ℕ) :
    (∑ k ∈ s, f k).coeff d = ∑ k ∈ s, (f k).coeff d :=
  map_sum (Polynomial.lcoeff R d) f s

private def PolyHasMinDeg {R : Type*} [Semiring R] (f : Polynomial R) (m : ℕ) : Prop :=
  ∀ j ∈ f.support, m ≤ j

private lemma polyHasMinDeg_iff_coeff_zero {R : Type*} [Semiring R] (f : Polynomial R)
    (m : ℕ) : PolyHasMinDeg f m ↔ ∀ j < m, f.coeff j = 0 := by
  refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
  · by_contra hc
    have := h j (Polynomial.mem_support_iff.mpr hc)
    omega
  · by_contra hlt
    exact Polynomial.mem_support_iff.mp hj (h j (by omega))

private lemma polyHasMinDeg_zero {R : Type*} [Semiring R] (m : ℕ) :
    PolyHasMinDeg (0 : Polynomial R) m := by
  intro j hj
  simp at hj

private lemma polyHasMinDeg_add {R : Type*} [Semiring R] {f g : Polynomial R} {m : ℕ}
    (hf : PolyHasMinDeg f m) (hg : PolyHasMinDeg g m) : PolyHasMinDeg (f + g) m := by
  rw [polyHasMinDeg_iff_coeff_zero] at hf hg ⊢
  intro j hj
  rw [Polynomial.coeff_add, hf j hj, hg j hj, add_zero]

private lemma polyHasMinDeg_sum {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (m : ℕ) (hf : ∀ i ∈ s, PolyHasMinDeg (f i) m) :
    PolyHasMinDeg (∑ i ∈ s, f i) m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyHasMinDeg_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact polyHasMinDeg_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma polyHasMinDeg_C_mul {R : Type*} [Semiring R] {f : Polynomial R} {m : ℕ}
    (c : R) (hf : PolyHasMinDeg f m) : PolyHasMinDeg (Polynomial.C c * f) m := by
  rw [polyHasMinDeg_iff_coeff_zero] at hf ⊢
  intro j hj
  rw [Polynomial.coeff_C_mul, hf j hj, mul_zero]

private lemma polyHasMinDeg_mul {R : Type*} [Semiring R] {f g : Polynomial R} {m₁ m₂ : ℕ}
    (hf : PolyHasMinDeg f m₁) (hg : PolyHasMinDeg g m₂) : PolyHasMinDeg (f * g) (m₁ + m₂) := by
  rw [polyHasMinDeg_iff_coeff_zero] at hf hg ⊢
  intro j hj
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hxsum := Finset.mem_antidiagonal.mp hx
  by_cases h1 : x.1 < m₁
  · rw [hf x.1 h1, zero_mul]
  · have h2 : x.2 < m₂ := by omega
    rw [hg x.2 h2, mul_zero]

private lemma polyHasMinDeg_pow {R : Type*} [Semiring R] {f : Polynomial R} {m : ℕ}
    (hf : PolyHasMinDeg f m) (k : ℕ) : PolyHasMinDeg (f ^ k) (k * m) := by
  induction k with
  | zero =>
    intro j hj
    rw [pow_zero, Polynomial.mem_support_iff, Polynomial.coeff_one] at hj
    split_ifs at hj with h0
    · omega
    · exact absurd rfl hj
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact polyHasMinDeg_mul ih hf

private lemma coeff_pow_mul_minDeg {R : Type*} [Semiring R] {f : Polynomial R} {r : ℕ}
    (hf : PolyHasMinDeg f r) (k : ℕ) :
    (f ^ k).coeff (k * r) = (f.coeff r) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Nat.succ_mul, Polynomial.coeff_mul]
    rw [Finset.sum_eq_single (k * r, r)]
    · rw [ih]
    · intro x hx hxne
      have hxsum := Finset.mem_antidiagonal.mp hx
      have h1 := (polyHasMinDeg_iff_coeff_zero _ _).mp (polyHasMinDeg_pow hf k)
      have h2 := (polyHasMinDeg_iff_coeff_zero _ _).mp hf
      by_cases hx1 : x.1 < k * r
      · rw [h1 x.1 hx1, zero_mul]
      · by_cases hx2 : x.2 < r
        · rw [h2 x.2 hx2, mul_zero]
        · have hx1_eq : x.1 = k * r := by omega
          have hx2_eq : x.2 = r := by omega
          exact absurd (Prod.ext hx1_eq hx2_eq) hxne
    · intro hnot
      exact False.elim (hnot (Finset.mem_antidiagonal.mpr rfl))

private lemma factor_monic_poly_roots {k : ℕ} (R : Polynomial (MvPolynomial (Fin k) ℂ))
    (hR : R ≠ 0) :
    ∃ (F : Polynomial ℂ) (Qtilde : Polynomial (MvPolynomial (Fin k) ℂ)),
      F.Monic ∧ (∀ r : ℂ, Qtilde.eval (MvPolynomial.C r) ≠ 0) ∧
        R = F.map MvPolynomial.C * Qtilde := by
  classical
  induction hdeg : R.natDegree using Nat.strong_induction_on generalizing R with
  | ind d ih =>
    by_cases hroot : ∀ r : ℂ, R.eval (MvPolynomial.C r) ≠ 0
    · refine ⟨1, R, Polynomial.monic_one, hroot, ?_⟩
      simp
    · push Not at hroot
      obtain ⟨r, hr⟩ := hroot
      have hdvd : (Polynomial.X - Polynomial.C (MvPolynomial.C r)) ∣ R :=
        Polynomial.dvd_iff_isRoot.mpr hr
      obtain ⟨R₁, hR₁⟩ := hdvd
      have hR₁_ne : R₁ ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hR₁
        exact hR hR₁
      have hlin_monic :
          (Polynomial.X - Polynomial.C (MvPolynomial.C r : MvPolynomial (Fin k) ℂ)).Monic :=
        Polynomial.monic_X_sub_C _
      have hdeg_R : R.natDegree = 1 + R₁.natDegree := by
        rw [hR₁, hlin_monic.natDegree_mul' hR₁_ne, Polynomial.natDegree_X_sub_C]
      have hR₁_lt : R₁.natDegree < d := by omega
      obtain ⟨F₁, Qtilde, hF₁_monic, hQtilde_nz, hR₁_eq⟩ := ih R₁.natDegree hR₁_lt R₁ hR₁_ne rfl
      refine ⟨(Polynomial.X - Polynomial.C r) * F₁, Qtilde,
        (Polynomial.monic_X_sub_C r).mul hF₁_monic, hQtilde_nz, ?_⟩
      rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        mul_assoc, ← hR₁_eq, ← hR₁]

private lemma prod_rootMultiplicity_eq_self_of_monic {F : Polynomial ℂ} (hF : F.Monic) :
    (∏ r ∈ F.roots.toFinset, (Polynomial.X - Polynomial.C r) ^ F.rootMultiplicity r) = F := by
  classical
  have hcard : F.roots.card = F.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hprod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hF hcard
  conv_rhs => rw [← hprod, Finset.prod_multiset_map_count]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [Polynomial.count_roots]

private lemma exists_conjPoly_X_pow_of_pow_eq_bind₁ {k : ℕ} (hk : 1 ≤ k)
    {Q : MvPolynomial (Fin k) ℂ} (hQ : 1 ≤ Q.totalDegree) {P : Polynomial ℂ}
    (hP0 : P.eval 0 = 0) (hdeg : 1 < P.natDegree)
    (heq : Q ^ P.natDegree =
      MvPolynomial.bind₁ (fun i ↦ Polynomial.aeval (MvPolynomial.X i) P) Q) :
    ∃ e : ℂ ≃ᵃ[ℂ] ℂ, conjPoly e P = Polynomial.X ^ P.natDegree := by
  classical
  induction k, hk using Nat.le_induction with
  | base =>
    let e₁ := MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)
    let H : Polynomial ℂ := e₁ Q
    have hH_deg : 1 ≤ H.natDegree := by
      rwa [natDegree_uniqueAlgEquiv_finOne]
    have hbind_eq :
        e₁ (MvPolynomial.bind₁ (fun i : Fin 1 ↦ Polynomial.aeval (MvPolynomial.X i) P) Q) =
          H.comp P := by
      have hfn :
          (fun i : Fin 1 ↦ Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin 1) ℂ) P) =
            fun _ ↦ Polynomial.aeval (MvPolynomial.X 0) P :=
        funext fun i ↦ by rw [Subsingleton.elim i 0]
      rw [hfn]
      have hhom :
          e₁.toAlgHom.comp
              (MvPolynomial.bind₁ (fun _ : Fin 1 ↦ Polynomial.aeval (MvPolynomial.X 0) P)) =
            (Polynomial.aeval P).comp e₁.toAlgHom := by
        apply MvPolynomial.algHom_ext
        intro j
        rw [Subsingleton.elim j 0]
        simp only [AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply,
          MvPolynomial.bind₁_X_right]
        rw [← Polynomial.aeval_algHom_apply]
        have heX : e₁ (MvPolynomial.X 0) = Polynomial.X := by
          simp [e₁, MvPolynomial.uniqueAlgEquiv_apply]
        rw [heX, Polynomial.aeval_X_left_apply, Polynomial.aeval_X]
      simpa [H, Polynomial.aeval_def, Polynomial.comp] using AlgHom.congr_fun hhom Q
    have hHeq : Polynomial.C (1 : ℂ) * H ^ P.natDegree = Polynomial.C (1 : ℂ) * H.comp P := by
      rw [Polynomial.C_1, one_mul, one_mul]
      have h := congrArg e₁ heq
      rw [map_pow, hbind_eq] at h
      exact h
    obtain ⟨r₀, _, hP_eq⟩ := eq_unique_root_and_pow_of_pow_eq_C_mul_comp hH_deg hdeg
      one_ne_zero one_ne_zero hHeq
    exact exists_conjPoly_X_pow_of_eq_C_mul_X_sub_pow_add hdeg hP_eq
  | succ k hk ih =>
    have hP_ne : P ≠ 0 := by rintro rfl; simp at hdeg
    set n : ℕ := P.natDegree
    have hQ_ne : Q ≠ 0 := by rintro rfl; simp at hQ
    let Qpoly : Polynomial (MvPolynomial (Fin k) ℂ) :=
      MvPolynomial.finSuccEquiv' ℂ (Fin.last k) Q
    have hQpoly_ne : Qpoly ≠ 0 := fun h0 ↦
      hQ_ne ((MvPolynomial.finSuccEquiv' ℂ (Fin.last k)).injective (by simpa [Qpoly] using h0))
    let ψ : MvPolynomial (Fin k) ℂ →ₐ[ℂ] MvPolynomial (Fin k) ℂ :=
      MvPolynomial.bind₁ (fun j ↦ Polynomial.aeval (MvPolynomial.X j) P)
    have hψ_inj : Function.Injective ψ := bind₁_aeval_injective hdeg
    have heq_poly : Qpoly ^ n = (Qpoly.map ψ.toRingHom).comp (P.map MvPolynomial.C) := by
      have h1 := congrArg (MvPolynomial.finSuccEquiv' ℂ (Fin.last k)) heq
      rw [map_pow, finSuccEquiv'_bind₁_aeval] at h1
      exact h1
    let Q₀ : MvPolynomial (Fin k) ℂ := Qpoly.eval 0
    have hQ₀_coeff : Q₀ = Qpoly.coeff 0 := (Polynomial.coeff_zero_eq_eval_zero Qpoly).symm
    have heq_Q₀ : Q₀ ^ n = ψ Q₀ := by
      have hev := congrArg (fun f : Polynomial (MvPolynomial (Fin k) ℂ) ↦ f.eval 0) heq_poly
      have hP_ev0 : (P.map MvPolynomial.C).eval (0 : MvPolynomial (Fin k) ℂ) = 0 := by
        rw [← @MvPolynomial.C_0 ℂ (Fin k), Polynomial.eval_map_apply, hP0, map_zero]
      simp only [Polynomial.eval_pow, Polynomial.eval_comp, hP_ev0,
        ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at hev
      simpa [Q₀, hQ₀_coeff] using hev
    by_cases hQ₀_deg : 1 ≤ Q₀.totalDegree
    · exact ih hQ₀_deg heq_Q₀
    · have hQ₀_deg0 : Q₀.totalDegree = 0 := by omega
      by_cases hQ₀_ne : Q₀ ≠ 0
      · -- Case 2: Q₀ = MvPolynomial.C c with c ≠ 0
        let c : ℂ := Q₀.coeff 0
        have hQ₀_C : Q₀ = MvPolynomial.C c :=
          MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hQ₀_deg0
        have hc0 : c ≠ 0 := by
          intro hc
          apply hQ₀_ne
          rw [hQ₀_C, hc, MvPolynomial.C_0]
        have hQpoly_deg_pos : 1 ≤ Qpoly.natDegree := by
          by_contra h0
          have hdeg0 : Qpoly.natDegree = 0 := by omega
          have hQpoly_eq : Qpoly = Polynomial.C Q₀ := by
            rw [hQ₀_coeff]
            exact Polynomial.eq_C_of_natDegree_eq_zero hdeg0
          have hQ_eq : Q = MvPolynomial.C c :=
            (MvPolynomial.finSuccEquiv' ℂ (Fin.last k)).injective (by
              change Qpoly = MvPolynomial.finSuccEquiv' ℂ (Fin.last k) (MvPolynomial.C c)
              rw [hQpoly_eq, hQ₀_C, MvPolynomial.finSuccEquiv'_C])
          rw [hQ_eq, MvPolynomial.totalDegree_C] at hQ
          omega
        let Rtail : Polynomial (MvPolynomial (Fin k) ℂ) := Qpoly - Polynomial.C Q₀
        have hRtail_ne : Rtail ≠ 0 := by
          intro h0
          have hQpoly_eq : Qpoly = Polynomial.C Q₀ := sub_eq_zero.mp h0
          have hdeg0 := congrArg Polynomial.natDegree hQpoly_eq
          rw [Polynomial.natDegree_C] at hdeg0
          omega
        have hRtail_supp : Rtail.support.Nonempty := Polynomial.support_nonempty.mpr hRtail_ne
        let r : ℕ := Rtail.support.min' hRtail_supp
        have hr_mem : r ∈ Rtail.support := Finset.min'_mem Rtail.support hRtail_supp
        have hr_pos : 1 ≤ r := by
          by_contra hlt
          have hr0 : r = 0 := by omega
          have hc0' : Rtail.coeff 0 = 0 := by
            rw [Polynomial.coeff_sub, Polynomial.coeff_C_zero, ← hQ₀_coeff, sub_self]
          exact Polynomial.mem_support_iff.mp (hr0 ▸ hr_mem) hc0'
        have hRtail_min : PolyHasMinDeg Rtail r := fun j hj ↦ Finset.min'_le _ j hj
        let q₁ : MvPolynomial (Fin k) ℂ := Qpoly.coeff r
        have hq₁_eq : Rtail.coeff r = q₁ := by
          rw [Polynomial.coeff_sub, Polynomial.coeff_C, ite_eq_right_iff.mpr (by omega), sub_zero]
        have hq₁_ne : q₁ ≠ 0 := by
          rw [← hq₁_eq]
          exact Polynomial.mem_support_iff.mp hr_mem
        have hP_supp : P.support.Nonempty := Polynomial.support_nonempty.mpr hP_ne
        let t : ℕ := P.support.min' hP_supp
        have ht_mem : t ∈ P.support := Finset.min'_mem P.support hP_supp
        have ht_pos : 1 ≤ t := by
          by_contra hlt
          have ht0 : t = 0 := by omega
          have hP_c0 : P.coeff 0 = 0 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
          exact Polynomial.mem_support_iff.mp (ht0 ▸ ht_mem) hP_c0
        have hP_min : PolyHasMinDeg P t := fun j hj ↦ Finset.min'_le _ j hj
        let P_C : Polynomial (MvPolynomial (Fin k) ℂ) := P.map MvPolynomial.C
        have hPC_min : PolyHasMinDeg P_C t := by
          intro j hj
          rw [Polynomial.mem_support_iff, Polynomial.coeff_map] at hj
          have hne : P.coeff j ≠ 0 := fun h0 ↦ hj (by rw [h0, map_zero])
          exact hP_min j (Polynomial.mem_support_iff.mpr hne)
        have hQpoly_split : Qpoly = Polynomial.C Q₀ + Rtail := (add_sub_cancel _ _).symm
        have hlhs_coeff_lt : ∀ j, 1 ≤ j → j < r → (Qpoly ^ n).coeff j = 0 := by
          intro j hj1 hjr
          rw [hQpoly_split, add_comm (Polynomial.C Q₀) Rtail, add_pow, coeff_finset_sum']
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          by_cases hi0 : i = 0
          · subst hi0
            simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
              mul_one]
            rw [← Polynomial.C_pow, Polynomial.coeff_C, ite_eq_right_iff.mpr (by omega)]
          · have hi_ge : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi0
            have hmin_term : PolyHasMinDeg
                (Rtail ^ i * Polynomial.C Q₀ ^ (n - i) *
                  (n.choose i : Polynomial (MvPolynomial (Fin k) ℂ))) (i * r) := by
              rw [mul_assoc, mul_comm (Rtail ^ i),
                show (n.choose i : Polynomial (MvPolynomial (Fin k) ℂ)) =
                  Polynomial.C (n.choose i : MvPolynomial (Fin k) ℂ) from by simp,
                ← Polynomial.C_pow, ← Polynomial.C_mul]
              exact polyHasMinDeg_C_mul _ (polyHasMinDeg_pow hRtail_min i)
            have hj_lt : j < i * r := lt_of_lt_of_le hjr (Nat.le_mul_of_pos_left r hi_ge)
            exact (polyHasMinDeg_iff_coeff_zero _ _).mp hmin_term j hj_lt
        have hlhs_coeff_r : (Qpoly ^ n).coeff r =
            MvPolynomial.C ((n : ℂ) * c ^ (n - 1)) * q₁ := by
          rw [hQpoly_split, add_comm (Polynomial.C Q₀) Rtail, add_pow, coeff_finset_sum']
          rw [Finset.sum_eq_single 1]
          · simp only [pow_one, Nat.choose_one_right]
            have hcast : ((n : ℕ) : Polynomial (MvPolynomial (Fin k) ℂ)) =
                Polynomial.C (MvPolynomial.C (n : ℂ)) := by simp
            rw [mul_assoc, mul_comm Rtail, hcast, ← Polynomial.C_pow, ← Polynomial.C_mul,
              Polynomial.coeff_C_mul, hq₁_eq, hQ₀_C, ← MvPolynomial.C_pow, ← MvPolynomial.C_mul,
              mul_comm (c ^ (n - 1)) (n : ℂ)]
          · intro i hi hi1
            by_cases hi0 : i = 0
            · subst hi0
              simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
                mul_one]
              rw [← Polynomial.C_pow, Polynomial.coeff_C, ite_eq_right_iff.mpr (by omega)]
            · have hi_ge : 2 ≤ i := by omega
              have hmin_term : PolyHasMinDeg
                  (Rtail ^ i * Polynomial.C Q₀ ^ (n - i) *
                    (n.choose i : Polynomial (MvPolynomial (Fin k) ℂ))) (i * r) := by
                rw [mul_assoc, mul_comm (Rtail ^ i),
                  show (n.choose i : Polynomial (MvPolynomial (Fin k) ℂ)) =
                    Polynomial.C (n.choose i : MvPolynomial (Fin k) ℂ) from by simp,
                  ← Polynomial.C_pow, ← Polynomial.C_mul]
                exact polyHasMinDeg_C_mul _ (polyHasMinDeg_pow hRtail_min i)
              have hr_lt : r < i * r := by nlinarith
              exact (polyHasMinDeg_iff_coeff_zero _ _).mp hmin_term r hr_lt
          · intro hnot
            exact absurd (Finset.mem_range.mpr (by omega)) hnot
        have hrhs_expand : (Qpoly.map ψ.toRingHom).comp P_C =
            Polynomial.C (ψ Q₀) +
              ∑ m ∈ Rtail.support, Polynomial.C (ψ (Rtail.coeff m)) * P_C ^ m := by
          have hQmap : Qpoly.map ψ.toRingHom =
              Polynomial.C (ψ Q₀) +
                ∑ m ∈ Rtail.support, Polynomial.C (ψ (Rtail.coeff m)) * Polynomial.X ^ m := by
            conv_lhs =>
              rw [hQpoly_split, Polynomial.map_add, Polynomial.map_C, Rtail.as_sum_support,
                Polynomial.map_sum]
            congr 1
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [Polynomial.map_monomial, Polynomial.C_mul_X_pow_eq_monomial]
            rfl
          rw [hQmap, Polynomial.add_comp, Polynomial.C_comp]
          congr 1
          simp only [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
            Polynomial.pow_comp, Polynomial.X_comp]
        have hrhs_coeff_lt : ∀ j, 1 ≤ j → j < r * t →
            ((Qpoly.map ψ.toRingHom).comp P_C).coeff j = 0 := by
          intro j hj1 hjrt
          rw [hrhs_expand, Polynomial.coeff_add, Polynomial.coeff_C,
            ite_eq_right_iff.mpr (by omega), zero_add, coeff_finset_sum']
          refine Finset.sum_eq_zero fun m hm ↦ ?_
          have hrm : r ≤ m := hRtail_min m hm
          have hj_lt : j < m * t := lt_of_lt_of_le hjrt (Nat.mul_le_mul_right t hrm)
          have hmin := polyHasMinDeg_C_mul (ψ (Rtail.coeff m)) (polyHasMinDeg_pow hPC_min m)
          exact (polyHasMinDeg_iff_coeff_zero _ _).mp hmin j hj_lt
        have hrhs_coeff_rt : ((Qpoly.map ψ.toRingHom).comp P_C).coeff (r * t) =
            MvPolynomial.C (P.coeff t ^ r) * ψ q₁ := by
          rw [hrhs_expand, Polynomial.coeff_add, Polynomial.coeff_C,
            ite_eq_right_iff.mpr (fun h ↦ by nlinarith), zero_add, coeff_finset_sum',
            Finset.sum_eq_single r]
          · rw [Polynomial.coeff_C_mul, coeff_pow_mul_minDeg hPC_min r, Polynomial.coeff_map,
              ← MvPolynomial.C_pow, hq₁_eq, mul_comm]
          · intro m hm hmr
            have hrm : r + 1 ≤ m := Nat.lt_of_le_of_ne (hRtail_min m hm) hmr.symm
            have hlt : r * t < m * t := by nlinarith
            have hmin := polyHasMinDeg_C_mul (ψ (Rtail.coeff m)) (polyHasMinDeg_pow hPC_min m)
            exact (polyHasMinDeg_iff_coeff_zero _ _).mp hmin (r * t) hlt
          · intro hnot
            exact absurd hr_mem hnot
        have hlhs_r_ne : (Qpoly ^ n).coeff r ≠ 0 := by
          rw [hlhs_coeff_r]
          have hc_ne : (n : ℂ) * c ^ (n - 1) ≠ 0 :=
            mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hc0)
          exact mul_ne_zero (MvPolynomial.C_ne_zero.mpr hc_ne) hq₁_ne
        have hrhs_rt_ne : ((Qpoly.map ψ.toRingHom).comp P_C).coeff (r * t) ≠ 0 := by
          rw [hrhs_coeff_rt]
          have hPt_ne : P.coeff t ≠ 0 := Polynomial.mem_support_iff.mp ht_mem
          have hψq_ne : ψ q₁ ≠ 0 := fun h0 ↦ hq₁_ne (hψ_inj (by simpa using h0))
          exact mul_ne_zero (MvPolynomial.C_ne_zero.mpr (pow_ne_zero _ hPt_ne)) hψq_ne
        have hrt_eq_r : r * t = r := by
          by_contra hne
          have hgt : r < r * t := lt_of_le_of_ne (Nat.le_mul_of_pos_right r ht_pos) (Ne.symm hne)
          have h0 := congrArg (fun f : Polynomial (MvPolynomial (Fin k) ℂ) ↦ f.coeff r) heq_poly
          rw [hrhs_coeff_lt r hr_pos hgt] at h0
          exact hlhs_r_ne h0
        have ht1 : t = 1 := by nlinarith
        have hq₁_rel : MvPolynomial.C ((n : ℂ) * c ^ (n - 1)) * q₁ =
            MvPolynomial.C (P.coeff 1 ^ r) * ψ q₁ := by
          have h0 := congrArg (fun f : Polynomial (MvPolynomial (Fin k) ℂ) ↦ f.coeff r) heq_poly
          rw [hlhs_coeff_r] at h0
          have hrhs_r := hrhs_coeff_rt
          rw [hrt_eq_r, ht1] at hrhs_r
          exact h0.trans hrhs_r
        have hdeg_q₁_eq : q₁.totalDegree = (ψ q₁).totalDegree := by
          have hc_ne : (n : ℂ) * c ^ (n - 1) ≠ 0 :=
            mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hc0)
          have hP1_ne : P.coeff 1 ^ r ≠ 0 := by
            apply pow_ne_zero
            rw [← ht1]
            exact Polynomial.mem_support_iff.mp ht_mem
          have htd := congrArg MvPolynomial.totalDegree hq₁_rel
          rwa [totalDegree_C_mul_eq' hc_ne, totalDegree_C_mul_eq' hP1_ne] at htd
        have hq₁_deg0 : q₁.totalDegree = 0 := by
          have hle := natDegree_mul_totalDegree_le_bind₁ hdeg q₁
          change n * q₁.totalDegree ≤ (ψ q₁).totalDegree at hle
          rw [← hdeg_q₁_eq] at hle
          nlinarith
        let b : ℂ := q₁.coeff 0
        have hq₁_C : q₁ = MvPolynomial.C b :=
          MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hq₁_deg0
        have hb0 : b ≠ 0 := by
          intro hb
          apply hq₁_ne
          rw [hq₁_C, hb, MvPolynomial.C_0]
        let H : Polynomial ℂ := Qpoly.map MvPolynomial.constantCoeff
        have hconst_ψ : MvPolynomial.constantCoeff.comp ψ.toRingHom =
            (MvPolynomial.constantCoeff : MvPolynomial (Fin k) ℂ →+* ℂ) := by
          apply MvPolynomial.ringHom_ext
          · intro a
            simp
          · intro j
            simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ψ,
              MvPolynomial.bind₁_X_right, MvPolynomial.constantCoeff_X]
            rw [← MvPolynomial.eval_zero, ← aeval_eq_eval', ← Polynomial.aeval_algHom_apply]
            simp [hP0]
        have hH_eq : H ^ n = H.comp P := by
          have hmap := congrArg (Polynomial.map MvPolynomial.constantCoeff) heq_poly
          rw [Polynomial.map_pow, Polynomial.map_comp, Polynomial.map_map,
            Polynomial.map_map, hconst_ψ] at hmap
          have hC_const :
              (MvPolynomial.constantCoeff : MvPolynomial (Fin k) ℂ →+* ℂ).comp
                  MvPolynomial.C = RingHom.id ℂ := by
            ext x; simp
          rw [hC_const, Polynomial.map_id] at hmap
          exact hmap
        have hH_deg : 1 ≤ H.natDegree := by
          refine le_trans hr_pos (Polynomial.le_natDegree_of_ne_zero ?_)
          rw [Polynomial.coeff_map]
          change MvPolynomial.constantCoeff q₁ ≠ 0
          rw [hq₁_C, MvPolynomial.constantCoeff_C]
          exact hb0
        have hHeq' : Polynomial.C (1 : ℂ) * H ^ P.natDegree =
            Polynomial.C (1 : ℂ) * H.comp P := by
          rw [Polynomial.C_1, one_mul, one_mul]
          exact hH_eq
        obtain ⟨r₀, _, hP_eq⟩ := eq_unique_root_and_pow_of_pow_eq_C_mul_comp hH_deg hdeg
          one_ne_zero one_ne_zero hHeq'
        exact exists_conjPoly_X_pow_of_eq_C_mul_X_sub_pow_add hdeg hP_eq
      · -- Case 3: Q₀ = 0
        have hQ₀_zero : Q₀ = 0 := not_ne_iff.mp hQ₀_ne
        obtain ⟨F, Qtilde, hF_monic, hQtilde_nz, hQpoly_fac⟩ :=
          factor_monic_poly_roots Qpoly hQpoly_ne
        have hF_ne : F ≠ 0 := hF_monic.ne_zero
        have hF_eval0 : F.eval 0 = 0 := by
          have hev := congrArg (fun f : Polynomial (MvPolynomial (Fin k) ℂ) ↦ f.eval 0) hQpoly_fac
          change Q₀ = (F.map MvPolynomial.C * Qtilde).eval 0 at hev
          rw [hQ₀_zero, Polynomial.eval_mul, ← @MvPolynomial.C_0 ℂ (Fin k),
            Polynomial.eval_map_apply] at hev
          have hev' : MvPolynomial.C (F.eval 0) * Qtilde.eval (MvPolynomial.C 0) = 0 := by
            rw [← hev, MvPolynomial.C_0]
          rcases mul_eq_zero.mp hev' with hFC | hQ0'
          · exact MvPolynomial.C_injective _ _ (hFC.trans MvPolynomial.C_0.symm)
          · exact absurd hQ0' (hQtilde_nz 0)
        have hF_deg_pos : 1 ≤ F.natDegree := by
          by_contra h0
          have hdeg0 : F.natDegree = 0 := by omega
          have hF1 : F = 1 := Polynomial.eq_one_of_monic_natDegree_zero hF_monic hdeg0
          rw [hF1, Polynomial.eval_one] at hF_eval0
          exact one_ne_zero hF_eval0
        let Qtilde_comp : Polynomial (MvPolynomial (Fin k) ℂ) :=
          (Qtilde.map ψ.toRingHom).comp (P.map MvPolynomial.C)
        have hQtilde_comp_nz : ∀ r : ℂ, Qtilde_comp.eval (MvPolynomial.C r) ≠ 0 := by
          intro r h0
          have hval : Qtilde_comp.eval (MvPolynomial.C r) =
              ψ (Qtilde.eval (MvPolynomial.C (P.eval r))) := by
            dsimp [Qtilde_comp]
            rw [Polynomial.eval_comp, Polynomial.eval_map_apply]
            have hψ_C : MvPolynomial.C (P.eval r) = ψ.toRingHom (MvPolynomial.C (P.eval r)) := by
              simp [ψ]
            change Polynomial.eval (MvPolynomial.C (P.eval r)) (Qtilde.map ψ.toRingHom) = _
            conv_lhs => rw [hψ_C, Polynomial.eval_map_apply]
            rfl
          rw [hval] at h0
          exact hQtilde_nz (P.eval r) (hψ_inj (by simpa using h0))
        have hfac_eq : (F ^ n).map MvPolynomial.C * Qtilde ^ n =
            (F.comp P).map MvPolynomial.C * Qtilde_comp := by
          have hL : Qpoly ^ n = (F ^ n).map MvPolynomial.C * Qtilde ^ n := by
            rw [hQpoly_fac, mul_pow, Polynomial.map_pow]
          have hR : (Qpoly.map ψ.toRingHom).comp (P.map MvPolynomial.C) =
              (F.comp P).map MvPolynomial.C * Qtilde_comp := by
            rw [hQpoly_fac, Polynomial.map_mul, Polynomial.mul_comp, Polynomial.map_map]
            have hψC : ψ.toRingHom.comp MvPolynomial.C = MvPolynomial.C := by
              ext x; simp [ψ]
            rw [hψC, ← Polynomial.map_comp]
          rw [← hL, ← hR, heq_poly]
        have hdvd_root : ∀ r ∈ F.roots.toFinset,
            (Polynomial.X - Polynomial.C r) ^ (n * F.rootMultiplicity r) ∣ F.comp P := by
          intro r _
          let pr : Polynomial ℂ := Polynomial.X - Polynomial.C r
          let m : ℕ := F.rootMultiplicity r
          let s : ℕ := (F.comp P).rootMultiplicity r
          have hFP_ne : F.comp P ≠ 0 := fun h0 ↦ by
            have hd := congrArg Polynomial.natDegree h0
            rw [Polynomial.natDegree_comp, Polynomial.natDegree_zero] at hd
            nlinarith
          have h_nm_le_s : n * m ≤ s := by
            by_contra hlt
            have hs_lt : s < n * m := by omega
            obtain ⟨G, hG⟩ := Polynomial.pow_rootMultiplicity_dvd F r
            obtain ⟨K, hK⟩ := Polynomial.pow_rootMultiplicity_dvd (F.comp P) r
            have hK_not_dvd : ¬ pr ∣ K := by
              intro hdiv
              have hs_dvd : pr ^ (s + 1) ∣ F.comp P := by
                rw [hK, pow_succ]
                exact mul_dvd_mul_left (pr ^ s) hdiv
              exact (Polynomial.rootMultiplicity_le_iff hFP_ne r s).mp le_rfl hs_dvd
            have hK_eval : K.eval r ≠ 0 :=
              fun h0 ↦ hK_not_dvd (Polynomial.dvd_iff_isRoot.mpr h0)
            let prC : Polynomial (MvPolynomial (Fin k) ℂ) := pr.map MvPolynomial.C
            have hprC_ne : prC ≠ 0 := by
              intro h0
              have := congrArg (Polynomial.map MvPolynomial.constantCoeff) h0
              rw [Polynomial.map_map] at this
              have hC_const :
                  (MvPolynomial.constantCoeff : MvPolynomial (Fin k) ℂ →+* ℂ).comp
                      MvPolynomial.C = RingHom.id ℂ := by ext x; simp
              rw [hC_const, Polynomial.map_id, Polynomial.map_zero] at this
              exact Polynomial.X_sub_C_ne_zero r this
            have hpow_eq : prC ^ (n * m) * (Polynomial.map MvPolynomial.C G ^ n * Qtilde ^ n) =
                prC ^ s * (K.map MvPolynomial.C * Qtilde_comp) := by
              have hFn : F ^ n = pr ^ (n * m) * G ^ n := by
                conv_lhs => rw [hG, mul_pow, ← pow_mul, mul_comm m n]
              have hFP : F.comp P = pr ^ s * K := hK
              rw [hFn, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow, mul_assoc]
                at hfac_eq
              rw [hFP, Polynomial.map_mul, Polynomial.map_pow, mul_assoc] at hfac_eq
              exact hfac_eq
            have hsplit : n * m = s + (n * m - s) := by omega
            rw [hsplit, pow_add, mul_assoc] at hpow_eq
            have hcancel := mul_left_cancel₀ (pow_ne_zero s hprC_ne) hpow_eq
            have hev := congrArg
              (fun p : Polynomial (MvPolynomial (Fin k) ℂ) ↦ p.eval (MvPolynomial.C r))
              hcancel
            have hprC_ev : prC.eval (MvPolynomial.C r) = 0 := by
              simp [prC, pr]
            rw [Polynomial.eval_mul, Polynomial.eval_pow, hprC_ev, zero_pow (by omega),
              zero_mul, Polynomial.eval_mul, Polynomial.eval_map_apply] at hev
            rcases mul_eq_zero.mp hev.symm with hKC | hQtC
            · exact hK_eval (MvPolynomial.C_injective _ _ (hKC.trans MvPolynomial.C_0.symm))
            · exact hQtilde_comp_nz r hQtC
          exact dvd_trans (pow_dvd_pow pr h_nm_le_s)
            (Polynomial.pow_rootMultiplicity_dvd (F.comp P) r)
        have hFn_dvd : F ^ n ∣ F.comp P := by
          have hpair : (F.roots.toFinset : Set ℂ).Pairwise
              (fun r₁ r₂ ↦
                IsCoprime ((Polynomial.X - Polynomial.C r₁) ^ (n * F.rootMultiplicity r₁))
                  ((Polynomial.X - Polynomial.C r₂) ^ (n * F.rootMultiplicity r₂))) := by
            intro r₁ _ r₂ _ hne
            have hcop := Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
              (sub_ne_zero.mpr hne))
            exact hcop.pow
          have hprod_dvd := Finset.prod_dvd_of_coprime hpair hdvd_root
          have hprod_eq :
              (∏ r ∈ F.roots.toFinset,
                  (Polynomial.X - Polynomial.C r) ^ (n * F.rootMultiplicity r)) = F ^ n := by
            calc
              (∏ r ∈ F.roots.toFinset,
                  (Polynomial.X - Polynomial.C r) ^ (n * F.rootMultiplicity r))
                  = ∏ r ∈ F.roots.toFinset,
                      ((Polynomial.X - Polynomial.C r) ^ F.rootMultiplicity r) ^ n := by
                    refine Finset.prod_congr rfl fun r _ ↦ ?_
                    rw [mul_comm, pow_mul]
              _ = (∏ r ∈ F.roots.toFinset,
                    (Polynomial.X - Polynomial.C r) ^ F.rootMultiplicity r) ^ n := by
                    rw [Finset.prod_pow]
              _ = F ^ n := by rw [prod_rootMultiplicity_eq_self_of_monic hF_monic]
          rwa [hprod_eq] at hprod_dvd
        obtain ⟨W, hW⟩ := hFn_dvd
        have hW_ne : W ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hW
          have hd := congrArg Polynomial.natDegree hW
          rw [Polynomial.natDegree_comp, Polynomial.natDegree_zero] at hd
          nlinarith
        have hW_deg0 : W.natDegree = 0 := by
          have hd := congrArg Polynomial.natDegree hW
          rw [Polynomial.natDegree_comp, Polynomial.natDegree_mul (pow_ne_zero n hF_ne) hW_ne,
            Polynomial.natDegree_pow, mul_comm F.natDegree n] at hd
          dsimp [n] at hd
          omega
        let c' : ℂ := W.coeff 0
        have hW_eq : W = Polynomial.C c' := Polynomial.eq_C_of_natDegree_eq_zero hW_deg0
        have hc'_ne : c' ≠ 0 := by
          intro h0
          apply hW_ne
          rw [hW_eq, h0, Polynomial.C_0]
        have hFeq : Polynomial.C (1 : ℂ) * F ^ P.natDegree =
            Polynomial.C c'⁻¹ * F.comp P := by
          rw [hW, hW_eq, mul_comm (F ^ n) (Polynomial.C c'), ← mul_assoc, ← Polynomial.C_mul,
            inv_mul_cancel₀ hc'_ne, Polynomial.C_1, one_mul]
        obtain ⟨r₀, _, hP_eq⟩ := eq_unique_root_and_pow_of_pow_eq_C_mul_comp hF_deg_pos hdeg
          one_ne_zero (inv_ne_zero hc'_ne) hFeq
        exact exists_conjPoly_X_pow_of_eq_C_mul_X_sub_pow_add hdeg hP_eq

/-- Repaired Lemma 3.3: if `k ≥ 1`, `Q ∈ ℂ[x_1, ..., x_k]` has `1 ≤ Q.totalDegree`,
`P.eval 0 = 0`, `1 < P.natDegree`, and `Q ^ P.natDegree = Q(P(x_1), ..., P(x_k))`, then there
exist an affine bijection `e : ℂ ≃ᵃ[ℂ] ℂ`, a constant `c : ℂ`, and a nonzero multi-index
`α : Fin k →₀ ℕ` with `c ^ (P.natDegree - 1) = 1`, `conjPoly e P = X ^ P.natDegree`, and
`Q(e⁻¹(x_1), ..., e⁻¹(x_k)) = c * x ^ α`. -/
theorem lemma_3_3_repaired {k : ℕ} (hk : 1 ≤ k) {Q : MvPolynomial (Fin k) ℂ}
    (hQ : 1 ≤ Q.totalDegree) {P : Polynomial ℂ} (hP0 : P.eval 0 = 0) (hdeg : 1 < P.natDegree)
    (heq : Q ^ P.natDegree =
      MvPolynomial.bind₁ (fun i ↦ Polynomial.aeval (MvPolynomial.X i) P) Q) :
    ∃ (e : ℂ ≃ᵃ[ℂ] ℂ) (c : ℂ) (α : Fin k →₀ ℕ),
      α ≠ 0 ∧ c ^ (P.natDegree - 1) = 1 ∧
      conjPoly e P = Polynomial.X ^ P.natDegree ∧
      MvPolynomial.bind₁ (fun i ↦ Polynomial.aeval (MvPolynomial.X i) (affToPoly e.symm)) Q =
        MvPolynomial.C c * MvPolynomial.monomial α 1 := by
  obtain ⟨e, he⟩ := exists_conjPoly_X_pow_of_pow_eq_bind₁ hk hQ hP0 hdeg heq
  let Q' : MvPolynomial (Fin k) ℂ :=
    MvPolynomial.bind₁ (fun i ↦ Polynomial.aeval (MvPolynomial.X i) (affToPoly e.symm)) Q
  have hQ'_deg : 1 ≤ Q'.totalDegree := by
    by_contra hlt
    have h0 : Q'.totalDegree = 0 := by omega
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
    have hconj_deg : (conjMvPoly e Q).totalDegree = 0 := by
      rw [conjMvPoly_def]
      change (Polynomial.aeval Q' (affToPoly e)).totalDegree = 0
      rw [hC, ← MvPolynomial.algebraMap_eq, Polynomial.aeval_algebraMap_apply,
        MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C]
    rw [totalDegree_conjMvPoly] at hconj_deg
    omega
  have hbind_eq : MvPolynomial.bind₁ (fun i ↦ MvPolynomial.X i ^ P.natDegree) Q' =
      Q' ^ P.natDegree := by
    apply MvPolynomial.funext
    intro x
    let y : Fin k → ℂ := fun i ↦ e.symm (x i)
    have heval_Q' : ∀ z : Fin k → ℂ,
        MvPolynomial.eval z Q' = MvPolynomial.eval (fun i ↦ e.symm (z i)) Q := by
      intro z
      dsimp [Q']
      rw [← aeval_eq_eval', ← aeval_eq_eval', MvPolynomial.aeval_bind₁]
      refine congrArg (fun f ↦ MvPolynomial.aeval f Q) (funext fun i ↦ ?_)
      rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X,
        Polynomial.coe_aeval_eq_eval, eval_affToPoly]
    have hPe : ∀ w : ℂ, e.symm (w ^ P.natDegree) = P.eval (e.symm w) := by
      intro w
      have h := congrArg (fun f : Polynomial ℂ ↦ f.eval w) he
      rw [eval_conjPoly, Polynomial.eval_pow, Polynomial.eval_X] at h
      exact (AffineEquiv.symm_apply_eq e).mpr h.symm
    have hL : MvPolynomial.eval x
          (MvPolynomial.bind₁ (fun i ↦ MvPolynomial.X i ^ P.natDegree) Q') =
        MvPolynomial.eval (fun i ↦ P.eval (y i)) Q := by
      rw [← aeval_eq_eval', MvPolynomial.aeval_bind₁, aeval_eq_eval']
      have hfun :
          (fun i ↦ MvPolynomial.aeval x
            ((MvPolynomial.X i : MvPolynomial (Fin k) ℂ) ^ P.natDegree)) =
          fun i ↦ (x i) ^ P.natDegree := funext fun i ↦ by simp
      rw [hfun, heval_Q']
      refine congrArg (fun f ↦ MvPolynomial.eval f Q) (funext fun i ↦ ?_)
      exact hPe (x i)
    have hR : MvPolynomial.eval x (Q' ^ P.natDegree) = (MvPolynomial.eval y Q) ^ P.natDegree := by
      rw [map_pow, heval_Q']
    have hev_heq := congrArg (MvPolynomial.eval y) heq
    have heval_bind :
        MvPolynomial.eval y
            (MvPolynomial.bind₁ (fun i ↦ Polynomial.aeval (MvPolynomial.X i) P) Q) =
          MvPolynomial.eval (fun i ↦ P.eval (y i)) Q := by
      rw [← aeval_eq_eval', MvPolynomial.aeval_bind₁, aeval_eq_eval']
      refine congrArg (fun f ↦ MvPolynomial.eval f Q) (funext fun i ↦ ?_)
      rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X, Polynomial.coe_aeval_eq_eval]
    rw [map_pow, heval_bind] at hev_heq
    rw [hL, hR, hev_heq]
  obtain ⟨c, α, hα, hc, hQ'_eq⟩ := eq_C_mul_monomial_of_bind_pow_eq_pow hdeg hQ'_deg hbind_eq
  exact ⟨e, c, α, hα, hc, he, hQ'_eq⟩

/-! ### Main Theorem (Theorem 1.2) and Non-Vacuity -/

private lemma conjMvPoly_rename_castSucc {m : ℕ} (e : ℂ ≃ᵃ[ℂ] ℂ)
    (R : MvPolynomial (Fin m) ℂ) :
    conjMvPoly e (MvPolynomial.rename Fin.castSucc R) =
      MvPolynomial.rename Fin.castSucc (conjMvPoly e R) := by
  apply MvPolynomial.funext
  intro x
  rw [eval_conjMvPoly, MvPolynomial.eval_rename, MvPolynomial.eval_rename, eval_conjMvPoly]
  rfl

/-- Theorem 1.2: for every $\nu \ge 2$ and every nondegenerate commuting pair
$(P, Q) \in \mathscr{S}_\nu$ with $\deg P > 1$, there exist an affine bijection
$e \in \mathrm{Aff}(\mathbb{C})$, a constant $c \in \mathbb{C}$, and a nonzero multi-index
$\alpha \in \mathbb{N}^\nu$ such that $c^{n - 1} = 1$, $C_e(P)(x) = x^n$, and
$C_e(Q)(x) = c x^\alpha$. -/
theorem main_theorem {ν : ℕ} (hν : 2 ≤ ν) {P : Polynomial ℂ} {Q : MvPolynomial (Fin ν) ℂ}
    (hPQ : (P, Q) ∈ commPairSet ν) (hdeg : 1 < P.natDegree) (hnondeg : NotUnivariate Q) :
    ∃ (e : ℂ ≃ᵃ[ℂ] ℂ) (c : ℂ) (α : Fin ν →₀ ℕ),
      α ≠ 0 ∧ c ^ (P.natDegree - 1) = 1 ∧
      conjPoly e P = Polynomial.X ^ P.natDegree ∧
      conjMvPoly e Q = MvPolynomial.C c * MvPolynomial.monomial α 1 := by
  induction ν, hν using Nat.le_induction with
  | base => exact main_theorem_two hPQ hdeg hnondeg
  | succ m hm ih =>
    let Qpoly := MvPolynomial.finSuccEquiv' ℂ (Fin.last m) Q
    have finish_from_conj :
        ∀ (e : ℂ ≃ᵃ[ℂ] ℂ), conjPoly e P = Polynomial.X ^ P.natDegree →
          ∃ (e' : ℂ ≃ᵃ[ℂ] ℂ) (c : ℂ) (α : Fin (m + 1) →₀ ℕ),
            α ≠ 0 ∧ c ^ (P.natDegree - 1) = 1 ∧
            conjPoly e' P = Polynomial.X ^ P.natDegree ∧
            conjMvPoly e' Q = MvPolynomial.C c * MvPolynomial.monomial α 1 := by
      intro e he
      have hconj : (conjPoly e P, conjMvPoly e Q) ∈ commPairSet (m + 1) :=
        (mem_commPairSet_conj_iff e P Q).mpr hPQ
      rw [he, mem_commPairSet_iff, polyCommEq_def] at hconj
      rcases hconj with ⟨_, hQ'_deg, hcomm⟩
      simp only [map_pow, Polynomial.aeval_X] at hcomm
      obtain ⟨c, α, hα, hc, hQ'⟩ := eq_C_mul_monomial_of_bind_pow_eq_pow hdeg hQ'_deg hcomm.symm
      exact ⟨e, c, α, hα, hc, he, hQ'⟩
    by_cases hQpoly_deg : Qpoly.natDegree = 0
    · let Q₀ : MvPolynomial (Fin m) ℂ := Qpoly.coeff 0
      have hQ_eq : Q = MvPolynomial.rename Fin.castSucc Q₀ := by
        apply (MvPolynomial.finSuccEquiv' ℂ (Fin.last m)).injective
        change Qpoly = MvPolynomial.finSuccEquiv' ℂ (Fin.last m)
          (MvPolynomial.rename Fin.castSucc Q₀)
        have hsucc : (Fin.last m).succAbove = Fin.castSucc := by
          ext i; simp [Fin.succAbove_last]
        rw [← hsucc, MvPolynomial.finSuccEquiv'_rename_succAbove]
        exact Polynomial.eq_C_of_natDegree_eq_zero hQpoly_deg
      have hPQ_parts := mem_commPairSet_iff.mp hPQ
      have hQ₀_deg : 1 ≤ Q₀.totalDegree := by
        have hle := MvPolynomial.totalDegree_rename_le Fin.castSucc Q₀
        rw [← hQ_eq] at hle
        exact le_trans hPQ_parts.2.1 hle
      have hcomm₀ : polyCommEq P Q₀ := by
        rw [polyCommEq_iff_eval]
        intro x
        let x' : Fin (m + 1) → ℂ := Fin.snoc x 0
        have hev := eval_eq_of_polyCommEq hPQ_parts.2.2 x'
        have hx' : x' ∘ Fin.castSucc = x := by
          ext i; simp [x']
        have hL : MvPolynomial.eval x' Q = MvPolynomial.eval x Q₀ := by
          rw [hQ_eq, MvPolynomial.eval_rename, hx']
        have hR : MvPolynomial.eval (fun i ↦ P.eval (x' i)) Q =
            MvPolynomial.eval (fun j ↦ P.eval (x j)) Q₀ := by
          rw [hQ_eq, MvPolynomial.eval_rename]
          refine congrArg (fun g ↦ MvPolynomial.eval g Q₀) (funext fun i ↦ ?_)
          simp [x']
        rwa [hL, hR] at hev
      have hPQ₀ : (P, Q₀) ∈ commPairSet m :=
        mem_commPairSet_iff.mpr ⟨hPQ_parts.1, hQ₀_deg, hcomm₀⟩
      have hnondeg₀ : NotUnivariate Q₀ := by
        rw [notUnivariate_def] at hnondeg ⊢
        intro i ⟨f, hf⟩
        refine hnondeg i.castSucc ⟨f, ?_⟩
        rw [hQ_eq, hf, ← Polynomial.aeval_algHom_apply]
        simp
      obtain ⟨e, _, _, _, _, he, _⟩ := ih hPQ₀ hnondeg₀
      exact finish_from_conj e he
    · have hQpoly_pos : 1 ≤ Qpoly.natDegree := Nat.one_le_iff_ne_zero.mpr hQpoly_deg
      obtain ⟨e₀, hP₁_0, hP₁_mon⟩ := exists_conjPoly_eval_zero_and_monic hdeg
      let P₁ := conjPoly e₀ P
      let Q₁ := conjMvPoly e₀ Q
      have hdeg₁ : 1 < P₁.natDegree := by rwa [natDegree_conjPoly]
      have hP₁Q₁ : (P₁, Q₁) ∈ commPairSet (m + 1) :=
        (mem_commPairSet_conj_iff e₀ P Q).mpr hPQ
      have hnondeg₁ : NotUnivariate Q₁ := (notUnivariate_conjMvPoly_iff e₀ Q).mpr hnondeg
      have hQ₁_natDeg : 1 ≤ (MvPolynomial.finSuccEquiv' ℂ (Fin.last m) Q₁).natDegree := by
        by_contra hlt
        have h0 : (MvPolynomial.finSuccEquiv' ℂ (Fin.last m) Q₁).natDegree = 0 := by omega
        let R₀ := (MvPolynomial.finSuccEquiv' ℂ (Fin.last m) Q₁).coeff 0
        have hQ₁_ren : Q₁ = MvPolynomial.rename Fin.castSucc R₀ := by
          apply (MvPolynomial.finSuccEquiv' ℂ (Fin.last m)).injective
          have hsucc : (Fin.last m).succAbove = Fin.castSucc := by
            ext i; simp [Fin.succAbove_last]
          rw [← hsucc, MvPolynomial.finSuccEquiv'_rename_succAbove]
          exact Polynomial.eq_C_of_natDegree_eq_zero h0
        have hQ_ren : Q = MvPolynomial.rename Fin.castSucc (conjMvPoly e₀.symm R₀) := by
          rw [← conjMvPoly_symm_apply e₀ Q]
          change conjMvPoly e₀.symm Q₁ = _
          rw [hQ₁_ren, conjMvPoly_rename_castSucc]
        have hQpoly_C : Qpoly = Polynomial.C (conjMvPoly e₀.symm R₀) := by
          dsimp [Qpoly]
          have hsucc : (Fin.last m).succAbove = Fin.castSucc := by
            ext i; simp [Fin.succAbove_last]
          rw [hQ_ren, ← hsucc, MvPolynomial.finSuccEquiv'_rename_succAbove]
        have hd0 := congrArg Polynomial.natDegree hQpoly_C
        rw [Polynomial.natDegree_C] at hd0
        omega
      have hQ₁_lead_deg :
          1 ≤ (MvPolynomial.finSuccEquiv' ℂ (Fin.last m) Q₁).leadingCoeff.totalDegree :=
        lemma_3_2 (by omega : 1 ≤ m) hP₁Q₁ hdeg₁ hnondeg₁ (Fin.last m)
      have h31 := eq_three_one hP₁_mon (by omega : 1 ≤ P₁.natDegree)
        (mem_commPairSet_iff.mp hP₁Q₁).2.2 hQ₁_natDeg
      obtain ⟨e₁, _, _, _, _, he₁, _⟩ := lemma_3_3_repaired (by omega : 1 ≤ m) hQ₁_lead_deg
        hP₁_0 hdeg₁ h31
      have he : conjPoly (e₁ * e₀) P = Polynomial.X ^ P.natDegree := by
        rw [conjPoly_mul]
        change conjPoly e₁ P₁ = Polynomial.X ^ P.natDegree
        rw [he₁, natDegree_conjPoly]
      exact finish_from_conj (e₁ * e₀) he

/-- Non-vacuity of `main_theorem`: an explicit non-monic, non-vanishing-at-$0$ commuting pair
$(P, Q) \in \mathscr{S}_3$ satisfying all hypotheses of `main_theorem`, together with the
resulting monomial conjugation conclusion from `main_theorem`. -/
theorem main_theorem_nonvacuity :
    ∃ (P : Polynomial ℂ) (Q : MvPolynomial (Fin 3) ℂ),
      (P, Q) ∈ commPairSet 3 ∧ 1 < P.natDegree ∧ NotUnivariate Q ∧
      P.eval 0 ≠ 0 ∧ ¬ P.Monic ∧
      ∃ (e : ℂ ≃ᵃ[ℂ] ℂ) (c : ℂ) (α : Fin 3 →₀ ℕ),
        α ≠ 0 ∧ c ^ (P.natDegree - 1) = 1 ∧
        conjPoly e P = Polynomial.X ^ P.natDegree ∧
        conjMvPoly e Q = MvPolynomial.C c * MvPolynomial.monomial α 1 := by
  let e₀ : ℂ ≃ᵃ[ℂ] ℂ := mkAff 2 1 two_ne_zero
  let P₀ : Polynomial ℂ := Polynomial.X ^ 2
  let Q₀ : MvPolynomial (Fin 3) ℂ :=
    MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 * MvPolynomial.X 2
  let P : Polynomial ℂ := conjPoly e₀ P₀
  let Q : MvPolynomial (Fin 3) ℂ := conjMvPoly e₀ Q₀
  let α₀ : Fin 3 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 1 + Finsupp.single 2 1
  have hα₀ : α₀ ≠ 0 := by
    intro h0
    have h1 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) h0
    simp [α₀] at h1
  have hQ₀_mon : Q₀ = MvPolynomial.C 1 * MvPolynomial.monomial α₀ 1 := by
    rw [MvPolynomial.C_1, one_mul]
    dsimp [Q₀]
    rw [← pow_one (MvPolynomial.X (1 : Fin 3)), ← pow_one (MvPolynomial.X (2 : Fin 3)),
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul, one_mul]
  have hP₀Q₀ : (P₀, Q₀) ∈ commPairSet 3 := by
    rw [hQ₀_mon]
    exact (monomial_mem_commPairSet_iff (n := 2) (by omega) one_ne_zero hα₀).mpr (by norm_num)
  have hPQ : (P, Q) ∈ commPairSet 3 := (mem_commPairSet_conj_iff e₀ P₀ Q₀).mpr hP₀Q₀
  have hdeg : 1 < P.natDegree := by
    dsimp [P, P₀]
    rw [natDegree_conjPoly, Polynomial.natDegree_X_pow]
    omega
  have hnondeg₀ : NotUnivariate Q₀ := by
    rw [notUnivariate_def]
    intro i ⟨f, hf⟩
    have hcontra : ∀ j : Fin 3, j ≠ i → False := by
      intro j hji
      let x : Fin 3 → ℂ := fun k ↦ if k = j then 0 else 1
      let y : Fin 3 → ℂ := fun _ ↦ 1
      have hxy : x i = y i := by simp [x, y, hji.symm]
      have hfx : MvPolynomial.eval x Q₀ = 0 := by
        dsimp [Q₀]
        fin_cases j <;> simp [x]
      have hfy : MvPolynomial.eval y Q₀ = 1 := by
        dsimp [Q₀]
        simp [y]
      have hxeq : MvPolynomial.eval x Q₀ = f.eval (x i) := by
        rw [hf, ← aeval_eq_eval', ← Polynomial.aeval_algHom_apply]
        simp
      have hyeq : MvPolynomial.eval y Q₀ = f.eval (y i) := by
        rw [hf, ← aeval_eq_eval', ← Polynomial.aeval_algHom_apply]
        simp
      rw [hfx, hxy, ← hyeq, hfy] at hxeq
      exact zero_ne_one hxeq
    fin_cases i
    · exact hcontra 1 (by decide)
    · exact hcontra 0 (by decide)
    · exact hcontra 0 (by decide)
  have hnondeg : NotUnivariate Q := (notUnivariate_conjMvPoly_iff e₀ Q₀).mpr hnondeg₀
  have hP_eval0 : P.eval 0 ≠ 0 := by
    dsimp [P, P₀, e₀]
    rw [eval_conjPoly, mkAff_symm_apply, mkAff_apply]
    simp only [Polynomial.eval_pow, Polynomial.eval_X]
    norm_num
  have hP_not_monic : ¬ P.Monic := by
    have hP_eq : P = Polynomial.C (2⁻¹ : ℂ) * Polynomial.X ^ 2 - Polynomial.X +
        Polynomial.C ((3 : ℂ) / 2) := by
      apply Polynomial.funext
      intro z
      dsimp [P, P₀, e₀]
      rw [eval_conjPoly, mkAff_symm_apply, mkAff_apply]
      simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_add,
        Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
      ring
    intro hmon
    have h2 : P.natDegree = 2 := by
      dsimp [P, P₀]
      rw [natDegree_conjPoly, Polynomial.natDegree_X_pow]
    have hlc := hmon.leadingCoeff
    rw [Polynomial.leadingCoeff, h2, hP_eq] at hlc
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C] at hlc
    norm_num at hlc
  exact ⟨P, Q, hPQ, hdeg, hnondeg, hP_eval0, hP_not_monic,
    main_theorem (by omega : 2 ≤ 3) hPQ hdeg hnondeg⟩

end Papers.arxiv_2412_10465
