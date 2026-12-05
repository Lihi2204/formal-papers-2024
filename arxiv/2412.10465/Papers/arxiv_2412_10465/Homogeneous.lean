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

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Homogeneous and Monomial Solutions to $Q(x_1^n, \ldots, x_\nu^n) = Q(x_1, \ldots, x_\nu)^n$

This module formalizes the characterization of complex polynomial solutions to the monomial
functional equation $Q(x_1^n, \ldots, x_\nu^n) = Q(x_1, \ldots, x_\nu)^n$ for $n > 1$,
covering the univariate base case, the two-variable homogeneous case, the general multivariate
homogeneity criterion, and the inductive classification of nonconstant multivariate solutions.

## Main declarations

* `Papers.arxiv_2412_10465.eq_C_mul_X_pow_of_comp_X_pow`: any complex polynomial $Q$ satisfying
  $Q(x^n) = Q(x)^n$ for $n > 1$ has the form $c x^p$ with $c^{n - 1} = 1$ when $Q \neq 0$.
* `Papers.arxiv_2412_10465.bivariate_isHomogeneous_eq_sum`: expansion of a homogeneous bivariate
  polynomial $H(x_0, x_1)$ of degree $p$ via its dehomogenization $H(x, 1)$.
* `Papers.arxiv_2412_10465.eq_C_mul_X_pow_mul_X_pow_of_isHomogeneous`: any nonzero homogeneous
  bivariate polynomial $H$ of degree $p$ satisfying $H(x_0^n, x_1^n) = H(x_0, x_1)^n$ with
  $n > 1$ has the form $c x_0^q x_1^{p - q}$ with $q \le p$ and $c^{n - 1} = 1$.
* `Papers.arxiv_2412_10465.homogeneousComponent_bind_X_pow`: action of substituting
  $x_i \mapsto x_i^n$ on the homogeneous components of a multivariate polynomial.
* `Papers.arxiv_2412_10465.eq_C_of_coeff_zero_ne_zero`: any complex polynomial $Q$ in $\nu$
  variables with nonzero constant term satisfying
  $Q(x_1^n, \ldots, x_\nu^n) = Q(x_1, \ldots, x_\nu)^n$ for $n > 1$ is constant.
* `Papers.arxiv_2412_10465.isHomogeneous_of_bind_pow_eq_pow`: any nonzero complex polynomial $Q$
  in $\nu$ variables satisfying $Q(x_1^n, \ldots, x_\nu^n) = Q(x_1, \ldots, x_\nu)^n$ for $n > 1$
  is homogeneous of degree $\deg Q$.
* `Papers.arxiv_2412_10465.eq_C_mul_monomial_of_bind_pow_eq_pow`: any nonconstant complex
  polynomial $Q$ in $\nu$ variables satisfying
  $Q(x_1^n, \ldots, x_\nu^n) = Q(x_1, \ldots, x_\nu)^n$ for $n > 1$ is a monomial $c x^\alpha$
  with $\alpha \neq 0$ and $c^{n - 1} = 1$.

## Source correspondence

Compiled source `main.tex` (`arXiv:2412.10465v1`):

* Section 2, equation `\eqref{main1}` and lines 345–354:
  `eq_C_mul_X_pow_of_comp_X_pow`.
* Section 2, Corollary 2.3:
  `bivariate_isHomogeneous_eq_sum`, `eq_C_mul_X_pow_mul_X_pow_of_isHomogeneous`.
* Section 2, Lemma 2.4:
  `eq_C_of_coeff_zero_ne_zero`.
* Section 2, Lemma 2.5:
  `isHomogeneous_of_bind_pow_eq_pow`.
* Section 3, Lemma 3.1:
  `eq_C_mul_monomial_of_bind_pow_eq_pow`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_10465

/-! ### Univariate Monomial Equation -/

private lemma nonzero_roots_pow_mem {n : ℕ} (hn : 0 < n) {Q : Polynomial ℂ} (hQ0 : Q ≠ 0)
    (hQ : Q.comp (Polynomial.X ^ n) = Q ^ n) {r : ℂ} (hr : r ∈ Q.roots.toFinset.erase 0) :
    r ^ n ∈ Q.roots.toFinset.erase 0 := by
  rw [Finset.mem_erase, Multiset.mem_toFinset, Polynomial.mem_roots hQ0,
    Polynomial.IsRoot.def] at hr ⊢
  refine ⟨pow_ne_zero n hr.1, ?_⟩
  have hcomp : Q.eval (r ^ n) = (Q.comp (Polynomial.X ^ n)).eval r := by
    simp [Polynomial.eval_comp]
  rw [hcomp, hQ, Polynomial.eval_pow, hr.2, zero_pow hn.ne']

private lemma exists_pow_eq_in_nonzero_roots {n : ℕ} (hn : 0 < n) {Q : Polynomial ℂ} (hQ0 : Q ≠ 0)
    (hQ : Q.comp (Polynomial.X ^ n) = Q ^ n) {r : ℂ} (hr : r ∈ Q.roots.toFinset.erase 0) :
    ∃ s ∈ Q.roots.toFinset.erase 0, s ^ n = r := by
  rw [Finset.mem_erase, Multiset.mem_toFinset, Polynomial.mem_roots hQ0,
    Polynomial.IsRoot.def] at hr
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq r hn
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hs
    exact hr.1 hs.symm
  have hQs : Q.eval s = 0 := by
    apply eq_zero_of_pow_eq_zero (n := n)
    have hcomp : (Q ^ n).eval s = Q.eval (s ^ n) := by
      rw [← hQ]
      simp [Polynomial.eval_comp]
    rw [← Polynomial.eval_pow, hcomp, hs, hr.2]
  refine ⟨s, ?_, hs⟩
  rw [Finset.mem_erase, Multiset.mem_toFinset, Polynomial.mem_roots hQ0, Polynomial.IsRoot.def]
  exact ⟨hs0, hQs⟩

private lemma eq_C_mul_X_pow_of_nonzero_roots_empty {Q : Polynomial ℂ}
    (hempty : Q.roots.toFinset.erase 0 = ∅) :
    Q = Polynomial.C (Q.coeff Q.natDegree) * Polynomial.X ^ Q.natDegree := by
  have hall0 : ∀ a ∈ Q.roots, a = 0 := by
    intro a ha
    by_contra ha0
    have hmem : a ∈ Q.roots.toFinset.erase 0 :=
      Finset.mem_erase.mpr ⟨ha0, Multiset.mem_toFinset.mpr ha⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty a hmem
  have hrep : Q.roots = Multiset.replicate Q.roots.card 0 :=
    Multiset.eq_replicate.mpr ⟨rfl, hall0⟩
  have hcard : Q.roots.card = Q.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hprod := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  rw [hrep, hcard, Multiset.map_replicate, Polynomial.C_0, sub_zero,
    Multiset.prod_replicate, Polynomial.leadingCoeff] at hprod
  exact hprod.symm

/-- If `n > 1` and a complex univariate polynomial `Q` satisfies `Q(X ^ n) = Q ^ n`, then `Q` is a
monomial `C (Q.coeff Q.natDegree) * X ^ Q.natDegree`, and if `Q ≠ 0` its leading coefficient
satisfies `c ^ (n - 1) = 1`. -/
theorem eq_C_mul_X_pow_of_comp_X_pow {n : ℕ} (hn : 1 < n) {Q : Polynomial ℂ}
    (hQ : Q.comp (Polynomial.X ^ n) = Q ^ n) :
    Q = Polynomial.C (Q.coeff Q.natDegree) * Polynomial.X ^ Q.natDegree ∧
      (Q ≠ 0 → (Q.coeff Q.natDegree) ^ (n - 1) = 1) := by
  by_cases hQ0 : Q = 0
  · subst hQ0
    simp
  have hn0 : 0 < n := by lia
  let S : Finset ℂ := Q.roots.toFinset.erase 0
  let ψ : S → S := fun x ↦ ⟨x.1 ^ n, nonzero_roots_pow_mem hn0 hQ0 hQ x.2⟩
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨r, hr⟩
    obtain ⟨s, hs, hsn⟩ := exists_pow_eq_in_nonzero_roots hn0 hQ0 hQ hr
    exact ⟨⟨s, hs⟩, Subtype.ext hsn⟩
  have hψ_inj : Function.Injective ψ := Finite.injective_iff_surjective.mpr hψ_surj
  have hS_empty : S = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro r hr
    have hr0 : r ≠ 0 := (Finset.mem_erase.mp hr).1
    let f : Polynomial ℂ := Polynomial.X ^ n - Polynomial.C r
    have hf0 : f ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hn0 r
    have hf_sep : f.Separable :=
      Polynomial.separable_X_pow_sub_C r (Nat.cast_ne_zero.mpr hn0.ne') hr0
    have hf_card : f.roots.toFinset.card = n := by
      rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hf_sep),
        IsAlgClosed.card_roots_eq_natDegree, Polynomial.natDegree_X_pow_sub_C]
    have hgt1 : 1 < f.roots.toFinset.card := hf_card ▸ hn
    obtain ⟨s₁, hs₁, s₂, hs₂, hne⟩ := Finset.one_lt_card.mp hgt1
    have hmemS : ∀ s ∈ f.roots.toFinset, s ∈ S ∧ s ^ n = r := by
      intro s hs
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hf0, Polynomial.IsRoot.def] at hs
      have hsn : s ^ n = r := sub_eq_zero.mp (by simpa [f] using hs)
      have hs0 : s ≠ 0 := by
        rintro rfl
        rw [zero_pow hn0.ne'] at hsn
        exact hr0 hsn.symm
      have hQs : Q.eval s = 0 := by
        apply eq_zero_of_pow_eq_zero (n := n)
        have hcomp : (Q ^ n).eval s = Q.eval (s ^ n) := by
          rw [← hQ]
          simp [Polynomial.eval_comp]
        rw [← Polynomial.eval_pow, hcomp, hsn]
        exact (Polynomial.mem_roots hQ0).mp (Multiset.mem_toFinset.mp (Finset.mem_erase.mp hr).2)
      exact ⟨Finset.mem_erase.mpr ⟨hs0, Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hQ0).mpr hQs)⟩, hsn⟩
    have h1 := hmemS s₁ hs₁
    have h2 := hmemS s₂ hs₂
    have heq_sub : ψ ⟨s₁, h1.1⟩ = ψ ⟨s₂, h2.1⟩ := Subtype.ext (h1.2.trans h2.2.symm)
    exact hne (congrArg Subtype.val (hψ_inj heq_sub))
  have hQ_mon : Q = Polynomial.C (Q.coeff Q.natDegree) * Polynomial.X ^ Q.natDegree :=
    eq_C_mul_X_pow_of_nonzero_roots_empty hS_empty
  refine ⟨hQ_mon, fun _ ↦ ?_⟩
  set c : ℂ := Q.coeff Q.natDegree
  set d : ℕ := Q.natDegree
  have hc0 : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0
  have hcomp_eq : (Polynomial.C c * Polynomial.X ^ d).comp (Polynomial.X ^ n) =
      (Polynomial.C c * Polynomial.X ^ d) ^ n := by
    simpa [← hQ_mon] using hQ
  have hcoeff := congrArg (fun P : Polynomial ℂ ↦ P.coeff (n * d)) hcomp_eq
  have hlhs :
      ((Polynomial.C c * Polynomial.X ^ d).comp (Polynomial.X ^ n)).coeff (n * d) = c := by
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      ← pow_mul, Polynomial.coeff_C_mul_X_pow]
    exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hrhs : ((Polynomial.C c * Polynomial.X ^ d) ^ n).coeff (n * d) = c ^ n := by
    rw [mul_pow, ← Polynomial.C_pow, ← pow_mul, mul_comm d n, Polynomial.coeff_C_mul_X_pow]
    exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  rw [hlhs, hrhs] at hcoeff
  have hpow : c * 1 = c * c ^ (n - 1) := by
    calc c * 1 = c := mul_one c
      _ = c ^ n := hcoeff
      _ = c ^ (1 + (n - 1)) := by congr 1; lia
      _ = c * c ^ (n - 1) := by rw [pow_add, pow_one]
  exact (mul_left_cancel₀ hc0 hpow).symm

/-! ### Bivariate Homogeneous Case (Corollary 2.3) -/

private lemma fin2_degree_eq (d : Fin 2 →₀ ℕ) : d.degree = d 0 + d 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]

private lemma fin2_eq_single_add_single {p : ℕ} {d : Fin 2 →₀ ℕ} (hd : d 0 + d 1 = p) :
    d = Finsupp.single 0 (d 0) + Finsupp.single 1 (p - d 0) := by
  ext i
  fin_cases i <;> simp [← hd]

private lemma coeff_aeval_bivariate_of_isHomogeneous {p : ℕ} {H : MvPolynomial (Fin 2) ℂ}
    (hH : H.IsHomogeneous p) {j : ℕ} :
    (MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℂ)] H).coeff j =
      H.coeff (Finsupp.single 0 j + Finsupp.single 1 (p - j)) := by
  have hcoeff_sum : ∀ (s : Finset (Fin 2 →₀ ℕ)) (g : (Fin 2 →₀ ℕ) → Polynomial ℂ),
      (∑ d ∈ s, g d).coeff j = ∑ d ∈ s, (g d).coeff j := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha _ => simp [Finset.sum_insert ha]
  conv_lhs => rw [H.as_sum, map_sum, hcoeff_sum]
  let α : Fin 2 →₀ ℕ := Finsupp.single 0 j + Finsupp.single 1 (p - j)
  have hterm : ∀ d ∈ H.support,
      (MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℂ)]
        (MvPolynomial.monomial d (H.coeff d))).coeff j =
      if d = α then H.coeff d else 0 := by
    intro d hd
    have hdeg : d 0 + d 1 = p := by
      rw [← fin2_degree_eq, Finsupp.degree_eq_weight_one]
      exact hH (MvPolynomial.mem_support_iff.mp hd)
    rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one,
      Polynomial.coeff_C_mul_X_pow]
    by_cases h0 : d 0 = j
    · have hda : d = α := by
        rw [fin2_eq_single_add_single hdeg, h0]
      rw [h0, hda]
      simp only [↓reduceIte]
    · have hda : d ≠ α := by
        intro h
        apply h0
        simpa [α] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
      have h0' : j ≠ d 0 := Ne.symm h0
      simp only [h0', hda, ↓reduceIte]
  rw [Finset.sum_congr rfl hterm]
  by_cases hmem : α ∈ H.support
  · rw [Finset.sum_eq_single α]
    · rw [ite_eq_left_iff.mpr fun nh ↦ absurd rfl nh]
    · intro d _ hd
      simp [hd]
    · intro h
      exact absurd hmem h
  · rw [Finset.sum_eq_zero, MvPolynomial.notMem_support_iff.mp hmem]
    intro d hd
    have hne : d ≠ α := fun h ↦ hmem (h ▸ hd)
    simp [hne]

/-- A homogeneous bivariate polynomial `H` of degree `p` expands as
`∑ j ∈ range (p + 1), C ((aeval ![X, 1] H).coeff j) * X 0 ^ j * X 1 ^ (p - j)`. -/
theorem bivariate_isHomogeneous_eq_sum {p : ℕ} {H : MvPolynomial (Fin 2) ℂ}
    (hH : H.IsHomogeneous p) :
    H = ∑ j ∈ Finset.range (p + 1),
      MvPolynomial.C ((MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℂ)] H).coeff j) *
        MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ (p - j) := by
  ext d
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ j ∈ Finset.range (p + 1),
      (MvPolynomial.C ((MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℂ)] H).coeff j) *
        (MvPolynomial.X (0 : Fin 2)) ^ j * (MvPolynomial.X (1 : Fin 2)) ^ (p - j)).coeff d =
      if Finsupp.single 0 j + Finsupp.single 1 (p - j) = d then
        (MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℂ)] H).coeff j
      else 0 := by
    intro j _
    rw [mul_assoc, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.coeff_monomial]
  rw [Finset.sum_congr rfl hterm]
  by_cases hdeg : d 0 + d 1 = p
  · have hd0 : d 0 ∈ Finset.range (p + 1) := Finset.mem_range.mpr (by lia)
    rw [Finset.sum_eq_single (d 0)]
    · rw [ite_eq_left_iff.mpr (fun nh ↦ absurd (fin2_eq_single_add_single hdeg).symm nh),
        coeff_aeval_bivariate_of_isHomogeneous hH, ← fin2_eq_single_add_single hdeg]
    · intro j _ hj
      refine ite_eq_right_iff.mpr fun h ↦ ?_
      exfalso
      apply hj
      simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
    · intro h
      exact absurd hd0 h
  · rw [hH.coeff_eq_zero (by rw [fin2_degree_eq]; exact hdeg), Finset.sum_eq_zero]
    intro j hj
    have hjp : j ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    refine ite_eq_right_iff.mpr fun h ↦ ?_
    exfalso
    apply hdeg
    have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
    have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h
    rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide),
      add_zero] at h0
    rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide),
      zero_add] at h1
    lia

/-- If `n > 1` and a nonzero homogeneous bivariate polynomial `H` of degree `p` satisfies
`H(x_0 ^ n, x_1 ^ n) = H(x_0, x_1) ^ n`, then `H = C c * X 0 ^ q * X 1 ^ (p - q)` for some
`q ≤ p` and `c ^ (n - 1) = 1`. -/
theorem eq_C_mul_X_pow_mul_X_pow_of_isHomogeneous {n p : ℕ} (hn : 1 < n)
    {H : MvPolynomial (Fin 2) ℂ} (hH : H.IsHomogeneous p) (hH0 : H ≠ 0)
    (heq : MvPolynomial.bind₁ (fun i ↦ MvPolynomial.X i ^ n) H = H ^ n) :
    ∃ (c : ℂ) (q : ℕ), q ≤ p ∧ c ^ (n - 1) = 1 ∧
      H = MvPolynomial.C c * MvPolynomial.X 0 ^ q * MvPolynomial.X 1 ^ (p - q) := by
  let ev : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] Polynomial ℂ :=
    MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℂ)]
  let f : Polynomial ℂ := ev H
  have hcomp_hom :
      (Polynomial.aeval (Polynomial.X ^ n)).comp ev =
        ev.comp (MvPolynomial.bind₁ (fun i ↦ MvPolynomial.X i ^ n)) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [ev]
  have hf_eq : f.comp (Polynomial.X ^ n) = f ^ n := by
    have h1 : (ev H).comp (Polynomial.X ^ n) =
        ev ((MvPolynomial.bind₁ fun i ↦ MvPolynomial.X i ^ n) H) :=
      AlgHom.congr_fun hcomp_hom H
    change f.comp (Polynomial.X ^ n) =
      ev ((MvPolynomial.bind₁ fun i ↦ MvPolynomial.X i ^ n) H) at h1
    rw [h1, heq, map_pow]
  have hf0 : f ≠ 0 := by
    intro hf0
    apply hH0
    rw [bivariate_isHomogeneous_eq_sum hH]
    apply Finset.sum_eq_zero
    intro j _
    change MvPolynomial.C (f.coeff j) * MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ (p - j) = 0
    simp [hf0]
  obtain ⟨hf_mon, hlead⟩ := eq_C_mul_X_pow_of_comp_X_pow hn hf_eq
  set q : ℕ := f.natDegree
  set c : ℂ := f.coeff q
  have hc_pow : c ^ (n - 1) = 1 := hlead hf0
  have hqp : q ≤ p := by
    by_contra hlt
    apply hH0
    rw [bivariate_isHomogeneous_eq_sum hH]
    apply Finset.sum_eq_zero
    intro j hj
    have hjq : j ≠ q := by
      have := Finset.mem_range.mp hj
      lia
    have hcj : f.coeff j = 0 := by
      rw [hf_mon, Polynomial.coeff_C_mul_X_pow]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hjq
    change MvPolynomial.C (f.coeff j) * MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ (p - j) = 0
    simp [hcj]
  refine ⟨c, q, hqp, hc_pow, ?_⟩
  rw [bivariate_isHomogeneous_eq_sum hH, Finset.sum_eq_single q]
  · intro j _ hj
    have hcj : f.coeff j = 0 := by
      rw [hf_mon, Polynomial.coeff_C_mul_X_pow]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hj
    change MvPolynomial.C (f.coeff j) * MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ (p - j) = 0
    simp [hcj]
  · intro hq_not_mem
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hqp)) hq_not_mem

/-! ### Homogeneous Component Decomposition (Lemmas 2.4 and 2.5) -/

/-- Substituting `X i ^ n` into a multivariate polynomial sends the `m`-th homogeneous component
to the `(n * m)`-th homogeneous component, so the `k`-th component vanishes unless `n ∣ k`. -/
theorem homogeneousComponent_bind_X_pow {σ R : Type*} [CommSemiring R] {n : ℕ} (hn : 0 < n)
    (k : ℕ) (Q : MvPolynomial σ R) :
    MvPolynomial.homogeneousComponent k (MvPolynomial.bind₁ (fun i ↦ MvPolynomial.X i ^ n) Q) =
      if n ∣ k then
        MvPolynomial.bind₁ (fun i ↦ MvPolynomial.X i ^ n)
          (MvPolynomial.homogeneousComponent (k / n) Q)
      else 0 := by
  induction Q using MvPolynomial.induction_on' with
  | monomial d c =>
    have hbind : MvPolynomial.bind₁ (fun i ↦ MvPolynomial.X i ^ n) (MvPolynomial.monomial d c) =
        MvPolynomial.monomial (n • d) c := by
      rw [MvPolynomial.bind₁_monomial, MvPolynomial.monomial_eq, Finsupp.prod]
      congr 1
      have hsupp : (n • d).support = d.support :=
        Finsupp.support_smul_eq hn.ne'
      rw [hsupp]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Finsupp.smul_apply, smul_eq_mul, pow_mul]
    have hdeg_smul : (n • d).degree = n * d.degree := by
      simp [Finsupp.degree_apply, Finsupp.support_smul_eq hn.ne', Finset.mul_sum]
    have hhom_nd : (MvPolynomial.monomial (n • d) c).IsHomogeneous (n * d.degree) :=
      MvPolynomial.isHomogeneous_monomial c hdeg_smul
    rw [hbind, MvPolynomial.homogeneousComponent_of_mem hhom_nd]
    by_cases hdvd : n ∣ k
    · rw [ite_eq_left_iff.mpr (fun nh ↦ absurd hdvd nh), MvPolynomial.homogeneousComponent_of_mem
        (MvPolynomial.isHomogeneous_monomial c rfl)]
      by_cases hdiv : k / n = d.degree
      · have hk : k = n * d.degree := by
          obtain ⟨m, rfl⟩ := hdvd
          rw [Nat.mul_div_cancel_left _ hn] at hdiv
          rw [hdiv]
        rw [ite_eq_left_iff.mpr (fun nh ↦ absurd hk nh),
          ite_eq_left_iff.mpr (fun nh ↦ absurd hdiv nh), hbind]
      · have hk : k ≠ n * d.degree := by
          intro h
          apply hdiv
          rw [h, Nat.mul_div_cancel_left _ hn]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hdiv), map_zero]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdvd),
        ite_eq_right_iff.mpr (fun h ↦ absurd ⟨d.degree, h⟩ hdvd)]
  | add P₁ P₂ h₁ h₂ =>
    simp only [map_add, h₁, h₂]
    split_ifs <;> simp

private def HasMinDegree {σ R : Type*} [CommSemiring R] (P : MvPolynomial σ R) (m : ℕ) : Prop :=
  ∀ d ∈ P.support, m ≤ d.degree

private lemma hasMinDegree_zero {σ R : Type*} [CommSemiring R] (m : ℕ) :
    HasMinDegree (0 : MvPolynomial σ R) m := by
  intro d hd
  simp at hd

private lemma hasMinDegree_add {σ R : Type*} [CommSemiring R] {P Q : MvPolynomial σ R} {m : ℕ}
    (hP : HasMinDegree P m) (hQ : HasMinDegree Q m) : HasMinDegree (P + Q) m := by
  classical
  intro d hd
  rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h | h
  · exact hP d h
  · exact hQ d h

private lemma hasMinDegree_sum {σ R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → MvPolynomial σ R) (m : ℕ) (hf : ∀ i ∈ s, HasMinDegree (f i) m) :
    HasMinDegree (∑ i ∈ s, f i) m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hasMinDegree_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hasMinDegree_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasMinDegree_mul {σ R : Type*} [CommSemiring R] {P Q : MvPolynomial σ R}
    {m₁ m₂ : ℕ} (hP : HasMinDegree P m₁) (hQ : HasMinDegree Q m₂) :
    HasMinDegree (P * Q) (m₁ + m₂) := by
  classical
  intro d hd
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul P Q hd)
  rw [map_add Finsupp.degree]
  exact Nat.add_le_add (hP a ha) (hQ b hb)

private lemma hasMinDegree_pow {σ R : Type*} [CommSemiring R] {P : MvPolynomial σ R} {m : ℕ}
    (hP : HasMinDegree P m) (k : ℕ) : HasMinDegree (P ^ k) (k * m) := by
  induction k with
  | zero =>
    intro d hd
    simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact hasMinDegree_mul ih hP

private lemma hasMinDegree_mul_natCast {σ R : Type*} [CommSemiring R] {P : MvPolynomial σ R}
    {m : ℕ} (hP : HasMinDegree P m) (c : ℕ) :
    HasMinDegree (P * (c : MvPolynomial σ R)) m := by
  intro d hd
  apply hP d
  rw [MvPolynomial.mem_support_iff, mul_comm, ← MvPolynomial.C_eq_natCast,
    MvPolynomial.coeff_C_mul] at hd
  rw [MvPolynomial.mem_support_iff]
  intro h0
  simp [h0] at hd

private lemma hasMinDegree_of_isHomogeneous {σ R : Type*} [CommSemiring R] {P : MvPolynomial σ R}
    {m : ℕ} (hP : P.IsHomogeneous m) : HasMinDegree P m := by
  intro d hd
  have hdeg : (Finsupp.weight 1) d = m := hP (MvPolynomial.mem_support_iff.mp hd)
  rw [Finsupp.degree_eq_weight_one]
  exact le_of_eq hdeg.symm

private lemma hasMinDegree_of_homogeneousComponent_eq_zero {σ R : Type*} [CommSemiring R]
    {P : MvPolynomial σ R} {m : ℕ} (h : ∀ j < m, MvPolynomial.homogeneousComponent j P = 0) :
    HasMinDegree P m := by
  intro d hd
  by_contra hlt
  have hlt' : d.degree < m := Nat.lt_of_not_ge hlt
  have hc := congrArg (fun F : MvPolynomial σ R ↦ F.coeff d) (h d.degree hlt')
  rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left_iff.mpr (fun nh ↦ absurd rfl nh),
    AddMonoidAlgebra.coeff_zero] at hc
  exact MvPolynomial.mem_support_iff.mp hd hc

private lemma homogeneousComponent_eq_zero_of_hasMinDegree {σ R : Type*} [CommSemiring R]
    {P : MvPolynomial σ R} {m k : ℕ} (hP : HasMinDegree P m) (hk : k < m) :
    MvPolynomial.homogeneousComponent k P = 0 := by
  apply MvPolynomial.homogeneousComponent_eq_zero'
  intro d hd
  have := hP d hd
  lia

private lemma homogeneousComponent_pow_eq_nsmul {σ R : Type*} [CommSemiring R] {n d₀ s : ℕ}
    (hn : 1 ≤ n) (hs : 1 ≤ s) {Q : MvPolynomial σ R}
    (h_below : ∀ j < d₀, MvPolynomial.homogeneousComponent j Q = 0)
    (h_mid : ∀ i ∈ Finset.Ioo 0 s, MvPolynomial.homogeneousComponent (d₀ + i) Q = 0) :
    MvPolynomial.homogeneousComponent (n * d₀ + s) (Q ^ n) =
      (n : R) • (MvPolynomial.homogeneousComponent d₀ Q ^ (n - 1) *
        MvPolynomial.homogeneousComponent (d₀ + s) Q) := by
  let N : ℕ := max Q.totalDegree (d₀ + s)
  let H₀ := MvPolynomial.homogeneousComponent d₀ Q
  let H₁ := MvPolynomial.homogeneousComponent (d₀ + s) Q
  let Rtail := ∑ j ∈ Finset.Ico (d₀ + s + 1) (N + 1), MvPolynomial.homogeneousComponent j Q
  have hQ_decomp : Q = H₀ + H₁ + Rtail := by
    have hsum : ∑ j ∈ Finset.range (N + 1), MvPolynomial.homogeneousComponent j Q = Q := by
      have hsplit : Finset.range (N + 1) =
          Finset.range (Q.totalDegree + 1) ∪ Finset.Ico (Q.totalDegree + 1) (N + 1) := by
        ext j
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        lia
      rw [hsplit, Finset.sum_union, MvPolynomial.sum_homogeneousComponent, Finset.sum_eq_zero,
        add_zero]
      · intro j hj
        exact MvPolynomial.homogeneousComponent_eq_zero j Q (Finset.mem_Ico.mp hj).1
      · rw [Finset.disjoint_left]
        intro j hj1 hj2
        have := Finset.mem_range.mp hj1
        have := (Finset.mem_Ico.mp hj2).1
        lia
    rw [← hsum]
    have hpart : Finset.range (N + 1) =
        (Finset.range d₀ ∪ ({d₀} ∪ (Finset.Ioo d₀ (d₀ + s) ∪
          ({d₀ + s} ∪ Finset.Ico (d₀ + s + 1) (N + 1))))) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ioo,
        Finset.mem_Ico]
      lia
    rw [hpart, Finset.sum_union, Finset.sum_union, Finset.sum_union, Finset.sum_union]
    · have h1 : ∑ j ∈ Finset.range d₀, MvPolynomial.homogeneousComponent j Q = 0 :=
        Finset.sum_eq_zero fun j hj ↦ h_below j (Finset.mem_range.mp hj)
      have h2 : ∑ j ∈ Finset.Ioo d₀ (d₀ + s), MvPolynomial.homogeneousComponent j Q = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        obtain ⟨hgt, hlt⟩ := Finset.mem_Ioo.mp hj
        have hsub : d₀ + (j - d₀) = j := by lia
        rw [← hsub]
        exact h_mid (j - d₀) (Finset.mem_Ioo.mpr ⟨by lia, by lia⟩)
      simp [H₀, H₁, Rtail, h1, h2, add_assoc]
    · rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [Finset.mem_singleton] at hj1; simp only [Finset.mem_Ico] at hj2; lia
    · rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [Finset.mem_Ioo] at hj1
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico] at hj2; lia
    · rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [Finset.mem_singleton] at hj1
      simp only [Finset.mem_union, Finset.mem_Ioo, Finset.mem_singleton, Finset.mem_Ico] at hj2
      lia
    · rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [Finset.mem_range] at hj1
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ioo, Finset.mem_Ico] at hj2
      lia
  have hH0_min : HasMinDegree H₀ d₀ :=
    hasMinDegree_of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous d₀ Q)
  have hH1_min : HasMinDegree H₁ d₀ := by
    intro d hd
    have hdeg : (Finsupp.weight 1) d = d₀ + s :=
      (MvPolynomial.homogeneousComponent_isHomogeneous (d₀ + s) Q)
        (MvPolynomial.mem_support_iff.mp hd)
    rw [Finsupp.degree_eq_weight_one]
    change d₀ ≤ (Finsupp.weight 1) d
    lia
  have hRtail_min : HasMinDegree Rtail (d₀ + s + 1) := by
    apply hasMinDegree_sum
    intro j hj
    have hjge := (Finset.mem_Ico.mp hj).1
    intro d hd
    have hdeg : (Finsupp.weight 1) d = j :=
      (MvPolynomial.homogeneousComponent_isHomogeneous j Q)
        (MvPolynomial.mem_support_iff.mp hd)
    rw [Finsupp.degree_eq_weight_one]
    change d₀ + s + 1 ≤ (Finsupp.weight 1) d
    lia
  have hpow1 : Q ^ n = ((H₀ + H₁) + Rtail) ^ n := by rw [hQ_decomp]
  rw [hpow1, add_pow, map_sum, Finset.sum_eq_single n]
  · simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
    rw [add_pow, map_sum, Finset.sum_eq_single (n - 1)]
    · have hn1 : n - (n - 1) = 1 := by lia
      have hchoose : n.choose (n - 1) = n := by
        rw [← Nat.choose_symm (by lia : n - 1 ≤ n), hn1, Nat.choose_one_right]
      simp only [hn1, pow_one, hchoose]
      have hhom_mem : (n : MvPolynomial σ R) * (H₀ ^ (n - 1) * H₁) ∈
          MvPolynomial.homogeneousSubmodule σ R (n * d₀ + s) := by
        rw [MvPolynomial.mem_homogeneousSubmodule, ← MvPolynomial.C_eq_natCast]
        have hhom_prod : (H₀ ^ (n - 1) * H₁).IsHomogeneous (d₀ * (n - 1) + (d₀ + s)) :=
          ((MvPolynomial.homogeneousComponent_isHomogeneous d₀ Q).pow (n - 1)).mul
            (MvPolynomial.homogeneousComponent_isHomogeneous (d₀ + s) Q)
        have hdeg_eq : d₀ * (n - 1) + (d₀ + s) = n * d₀ + s := by
          calc d₀ * (n - 1) + (d₀ + s) = d₀ * (n - 1 + 1) + s := by ring
            _ = d₀ * n + s := by rw [Nat.sub_add_cancel hn]
            _ = n * d₀ + s := by rw [mul_comm]
        rw [hdeg_eq] at hhom_prod
        exact hhom_prod.C_mul (n : R)
      rw [mul_comm _ (n : MvPolynomial σ R), MvPolynomial.homogeneousComponent_of_mem hhom_mem,
        ite_eq_left_iff.mpr (fun nh ↦ absurd rfl nh), ← MvPolynomial.C_eq_natCast,
        ← MvPolynomial.smul_eq_C_mul]
    · intro k hk hkne
      have hkl : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hhom_term :
          (H₀ ^ k * H₁ ^ (n - k) * (n.choose k : MvPolynomial σ R)).IsHomogeneous
            (d₀ * k + (d₀ + s) * (n - k)) := by
        rw [mul_comm _ (n.choose k : MvPolynomial σ R), ← MvPolynomial.C_eq_natCast]
        exact (((MvPolynomial.homogeneousComponent_isHomogeneous d₀ Q).pow k).mul
          ((MvPolynomial.homogeneousComponent_isHomogeneous (d₀ + s) Q).pow (n - k))).C_mul _
      rw [MvPolynomial.homogeneousComponent_of_mem hhom_term]
      refine ite_eq_right_iff.mpr fun heq_deg ↦ ?_
      have hnk1 : n - k = 1 := by
        have hlin : d₀ * k + d₀ * (n - k) + s * (n - k) = n * d₀ + s := by linarith
        have hd0_cancel : d₀ * k + d₀ * (n - k) = n * d₀ := by
          calc d₀ * k + d₀ * (n - k) = d₀ * (k + (n - k)) := by ring
            _ = d₀ * n := by congr 1; lia
            _ = n * d₀ := mul_comm d₀ n
        have hs_eq : s * (n - k) = s * 1 := by linarith
        exact Nat.eq_of_mul_eq_mul_left hs hs_eq
      lia
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by lia)) hnot
  · intro k hk hkne
    have hkl : k < n := by
      have := Finset.mem_range.mp hk
      lia
    apply homogeneousComponent_eq_zero_of_hasMinDegree
    · apply hasMinDegree_mul_natCast
      exact hasMinDegree_mul (hasMinDegree_pow (hasMinDegree_add hH0_min hH1_min) k)
        (hasMinDegree_pow hRtail_min (n - k))
    · have hnk1 : 1 ≤ n - k := by lia
      have hkn : k + (n - k) = n := by lia
      have hs1 : s * 1 ≤ s * (n - k) := Nat.mul_le_mul_left s hnk1
      nlinarith
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot

/-- If `n > 1` and a complex multivariate polynomial `Q` has nonzero constant term and satisfies
`Q(x_1^n, ..., x_ν^n) = Q(x_1, ..., x_ν)^n`, then `Q` is constant. -/
theorem eq_C_of_coeff_zero_ne_zero {ν n : ℕ} (hn : 1 < n) {Q : MvPolynomial (Fin ν) ℂ}
    (h0 : Q.coeff 0 ≠ 0)
    (heq : MvPolynomial.bind₁ (fun i ↦ MvPolynomial.X i ^ n) Q = Q ^ n) :
    Q = MvPolynomial.C (Q.coeff 0) := by
  have hn0 : 0 < n := by lia
  have hcomp_zero : ∀ s : ℕ, 1 ≤ s → MvPolynomial.homogeneousComponent s Q = 0 := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro hs
      have hpow := homogeneousComponent_pow_eq_nsmul (n := n) (d₀ := 0) (s := s) (Q := Q)
        (by lia) hs (fun j hj ↦ absurd hj (Nat.not_lt_zero j))
        (fun i hi ↦ by
          rw [zero_add]
          exact ih i (Finset.mem_Ioo.mp hi).2 (by have := (Finset.mem_Ioo.mp hi).1; lia))
      rw [mul_zero, zero_add] at hpow
      have hbind := congrArg (MvPolynomial.homogeneousComponent s) heq
      rw [homogeneousComponent_bind_X_pow hn0 s Q, hpow] at hbind
      have hlhs : (if n ∣ s then MvPolynomial.bind₁ (fun i ↦ MvPolynomial.X i ^ n)
          (MvPolynomial.homogeneousComponent (s / n) Q) else 0) = 0 := by
        split_ifs with hdvd
        · have hdiv_lt : s / n < s := Nat.div_lt_self hs hn
          have hdiv_ge : 1 ≤ s / n := Nat.div_pos (Nat.le_of_dvd hs hdvd) hn0
          rw [ih (s / n) hdiv_lt hdiv_ge, map_zero]
        · rfl
      rw [hlhs, MvPolynomial.homogeneousComponent_zero, MvPolynomial.smul_eq_C_mul,
        ← MvPolynomial.C_pow, ← mul_assoc, ← MvPolynomial.C_mul, eq_comm, mul_eq_zero] at hbind
      rcases hbind with hc | hcomp
      · exfalso
        have hcn : (n : ℂ) * Q.coeff 0 ^ (n - 1) ≠ 0 :=
          mul_ne_zero (Nat.cast_ne_zero.mpr hn0.ne') (pow_ne_zero _ h0)
        exact hcn ((MvPolynomial.C_inj ℂ _ _).mp (hc.trans MvPolynomial.C_0.symm))
      · exact hcomp
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent Q]
  rw [Finset.sum_eq_single 0]
  · exact MvPolynomial.homogeneousComponent_zero Q
  · intro i _ hi
    exact hcomp_zero i (Nat.one_le_iff_ne_zero.mpr hi)
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) hnot

/-- If `n > 1` and a nonzero complex multivariate polynomial `Q` satisfies
`Q(x_1^n, ..., x_ν^n) = Q(x_1, ..., x_ν)^n`, then `Q` is homogeneous of degree `Q.totalDegree`. -/
theorem isHomogeneous_of_bind_pow_eq_pow {ν n : ℕ} (hn : 1 < n) {Q : MvPolynomial (Fin ν) ℂ}
    (hQ : Q ≠ 0)
    (heq : MvPolynomial.bind₁ (fun i ↦ MvPolynomial.X i ^ n) Q = Q ^ n) :
    Q.IsHomogeneous Q.totalDegree := by
  have hn0 : 0 < n := by lia
  have hsupp_ne : Q.support.Nonempty := MvPolynomial.support_nonempty.mpr hQ
  let D : Finset ℕ := Q.support.image Finsupp.degree
  have hD_ne : D.Nonempty := hsupp_ne.image Finsupp.degree
  let d₀ : ℕ := D.min' hD_ne
  have hd₀_mem : d₀ ∈ D := Finset.min'_mem D hD_ne
  obtain ⟨α₀, hα₀_supp, hα₀_deg⟩ := Finset.mem_image.mp hd₀_mem
  have h_below : ∀ j < d₀, MvPolynomial.homogeneousComponent j Q = 0 := by
    intro j hj
    apply MvPolynomial.homogeneousComponent_eq_zero'
    intro d hd
    have hd_ge : d₀ ≤ d.degree := Finset.min'_le D d.degree (Finset.mem_image_of_mem _ hd)
    lia
  let H₀ := MvPolynomial.homogeneousComponent d₀ Q
  have hH₀_ne : H₀ ≠ 0 := by
    intro h0
    have hc := congrArg (fun F : MvPolynomial (Fin ν) ℂ ↦ F.coeff α₀) h0
    rw [MvPolynomial.coeff_homogeneousComponent,
      ite_eq_left_iff.mpr (fun nh ↦ absurd hα₀_deg nh), AddMonoidAlgebra.coeff_zero] at hc
    exact MvPolynomial.mem_support_iff.mp hα₀_supp hc
  have hcomp_above : ∀ s : ℕ, 1 ≤ s → MvPolynomial.homogeneousComponent (d₀ + s) Q = 0 := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro hs
      have hpow := homogeneousComponent_pow_eq_nsmul (n := n) (d₀ := d₀) (s := s) (Q := Q)
        (by lia) hs h_below
        (fun i hi ↦ ih i (Finset.mem_Ioo.mp hi).2 (by have := (Finset.mem_Ioo.mp hi).1; lia))
      have hbind := congrArg (MvPolynomial.homogeneousComponent (n * d₀ + s)) heq
      rw [homogeneousComponent_bind_X_pow hn0 (n * d₀ + s) Q, hpow] at hbind
      have hlhs : (if n ∣ n * d₀ + s then MvPolynomial.bind₁ (fun i ↦ MvPolynomial.X i ^ n)
          (MvPolynomial.homogeneousComponent ((n * d₀ + s) / n) Q) else 0) = 0 := by
        split_ifs with hdvd
        · have hdvd_s : n ∣ s := (Nat.dvd_add_right ⟨d₀, rfl⟩).mp hdvd
          have hdiv_eq : (n * d₀ + s) / n = d₀ + s / n := Nat.mul_add_div hn0 d₀ s
          have hdiv_lt : s / n < s := Nat.div_lt_self hs hn
          have hdiv_ge : 1 ≤ s / n := Nat.div_pos (Nat.le_of_dvd hs hdvd_s) hn0
          rw [hdiv_eq, ih (s / n) hdiv_lt hdiv_ge, map_zero]
        · rfl
      rw [hlhs, MvPolynomial.smul_eq_C_mul, eq_comm, mul_eq_zero, mul_eq_zero] at hbind
      rcases hbind with hcn | hH₀_pow | hcomp
      · exfalso
        exact (Nat.cast_ne_zero.mpr hn0.ne')
          ((MvPolynomial.C_inj ℂ _ _).mp (hcn.trans MvPolynomial.C_0.symm))
      · exact absurd hH₀_pow (pow_ne_zero _ hH₀_ne)
      · exact hcomp
  have hQ_eq : Q = H₀ := by
    rw [← MvPolynomial.sum_homogeneousComponent Q, Finset.sum_eq_single d₀]
    · intro j _ hj
      by_cases hlt : j < d₀
      · exact h_below j hlt
      · have hsub : d₀ + (j - d₀) = j := by lia
        rw [← hsub]
        exact hcomp_above (j - d₀) (by lia)
    · intro hd₀_not_mem
      exfalso
      apply hd₀_not_mem
      rw [Finset.mem_range, Nat.lt_succ_iff, ← hα₀_deg]
      exact Finset.le_sup hα₀_supp
  have hQ_hom_d₀ : Q.IsHomogeneous d₀ := by
    rw [hQ_eq]
    exact MvPolynomial.homogeneousComponent_isHomogeneous d₀ Q
  rwa [hQ_hom_d₀.totalDegree hQ]

/-! ### Multivariate Monomial Classification (Lemma 3.1) -/

private noncomputable def evalLastOne {ν : ℕ} :
    MvPolynomial (Fin (ν + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin ν) ℂ :=
  MvPolynomial.aeval (Fin.lastCases (1 : MvPolynomial (Fin ν) ℂ) MvPolynomial.X)

private noncomputable def restrictFinsupp {ν : ℕ} (α : Fin (ν + 1) →₀ ℕ) : Fin ν →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i ↦ α i.castSucc)

@[simp]
private lemma restrictFinsupp_apply {ν : ℕ} (α : Fin (ν + 1) →₀ ℕ) (i : Fin ν) :
    restrictFinsupp α i = α i.castSucc := by
  simp [restrictFinsupp]

private noncomputable def extendFinsupp {ν : ℕ} (p : ℕ) (β : Fin ν →₀ ℕ) : Fin (ν + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.lastCases (p - β.degree) fun i ↦ β i)

@[simp]
private lemma extendFinsupp_castSucc {ν : ℕ} (p : ℕ) (β : Fin ν →₀ ℕ) (i : Fin ν) :
    extendFinsupp p β i.castSucc = β i := by
  simp [extendFinsupp]

@[simp]
private lemma extendFinsupp_last {ν : ℕ} (p : ℕ) (β : Fin ν →₀ ℕ) :
    extendFinsupp p β (Fin.last ν) = p - β.degree := by
  simp [extendFinsupp]

private lemma restrictFinsupp_degree_le {ν : ℕ} (α : Fin (ν + 1) →₀ ℕ) :
    (restrictFinsupp α).degree + α (Fin.last ν) = α.degree := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fin.sum_univ_castSucc]
  simp

private lemma extendFinsupp_restrictFinsupp {ν p : ℕ} {α : Fin (ν + 1) →₀ ℕ}
    (hα : α.degree = p) : extendFinsupp p (restrictFinsupp α) = α := by
  have hsum := restrictFinsupp_degree_le α
  ext j
  refine Fin.lastCases ?_ ?_ j
  · simp only [extendFinsupp_last]
    lia
  · intro i
    simp

private lemma restrictFinsupp_extendFinsupp {ν p : ℕ} (β : Fin ν →₀ ℕ) :
    restrictFinsupp (extendFinsupp p β) = β := by
  ext i
  simp

private lemma evalLastOne_monomial {ν : ℕ} (α : Fin (ν + 1) →₀ ℕ) (c : ℂ) :
    evalLastOne (MvPolynomial.monomial α c) = MvPolynomial.monomial (restrictFinsupp α) c := by
  rw [evalLastOne, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
    MvPolynomial.monomial_eq, Finsupp.prod_of_support_subset _ (Finset.subset_univ _),
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _), Fin.prod_univ_castSucc]
  · simp
  · intro _ _; simp
  · intro _ _; simp

private noncomputable def homogenizeLast {ν : ℕ} (p : ℕ) (P : MvPolynomial (Fin ν) ℂ) :
    MvPolynomial (Fin (ν + 1)) ℂ :=
  ∑ β ∈ P.support with β.degree ≤ p, MvPolynomial.monomial (extendFinsupp p β) (P.coeff β)

private lemma extendFinsupp_degree {ν p : ℕ} {β : Fin ν →₀ ℕ} (hβ : β.degree ≤ p) :
    (extendFinsupp p β).degree = p := by
  have hsum := restrictFinsupp_degree_le (extendFinsupp p β)
  rw [restrictFinsupp_extendFinsupp, extendFinsupp_last] at hsum
  lia

private lemma coeff_evalLastOne_of_isHomogeneous {ν p : ℕ}
    {H : MvPolynomial (Fin (ν + 1)) ℂ} (hH : H.IsHomogeneous p) {β : Fin ν →₀ ℕ} :
    (evalLastOne H).coeff β = H.coeff (extendFinsupp p β) := by
  conv_lhs => rw [H.as_sum, map_sum, MvPolynomial.coeff_sum]
  have hterm : ∀ γ ∈ H.support,
      (evalLastOne (MvPolynomial.monomial γ (H.coeff γ))).coeff β =
      if γ = extendFinsupp p β then H.coeff γ else 0 := by
    intro γ hγ
    have hγ_deg : γ.degree = p := by
      rw [Finsupp.degree_eq_weight_one]
      exact hH (MvPolynomial.mem_support_iff.mp hγ)
    rw [evalLastOne_monomial, MvPolynomial.coeff_monomial]
    by_cases hres : restrictFinsupp γ = β
    · have hγ_eq : γ = extendFinsupp p β := by
        rw [← extendFinsupp_restrictFinsupp hγ_deg, hres]
      rw [hres, hγ_eq]
      simp only [↓reduceIte]
    · have hγ_ne : γ ≠ extendFinsupp p β := by
        intro h
        apply hres
        rw [h, restrictFinsupp_extendFinsupp]
      simp [hres, hγ_ne]
  rw [Finset.sum_congr rfl hterm]
  by_cases hmem : extendFinsupp p β ∈ H.support
  · rw [Finset.sum_eq_single (extendFinsupp p β)]
    · simp
    · intro γ _ hγ
      simp [hγ]
    · intro h
      exact absurd hmem h
  · rw [Finset.sum_eq_zero, MvPolynomial.notMem_support_iff.mp hmem]
    intro γ hγ
    have hne : γ ≠ extendFinsupp p β := fun h ↦ hmem (h ▸ hγ)
    simp [hne]

private lemma homogenizeLast_evalLastOne_of_isHomogeneous {ν p : ℕ}
    {H : MvPolynomial (Fin (ν + 1)) ℂ} (hH : H.IsHomogeneous p) :
    homogenizeLast p (evalLastOne H) = H := by
  ext α
  rw [homogenizeLast, MvPolynomial.coeff_sum]
  have hterm : ∀ β ∈ (evalLastOne H).support.filter (fun β ↦ β.degree ≤ p),
      (MvPolynomial.monomial (extendFinsupp p β) ((evalLastOne H).coeff β)).coeff α =
      if extendFinsupp p β = α then (evalLastOne H).coeff β else 0 := by
    intro β _
    rw [MvPolynomial.coeff_monomial]
  rw [Finset.sum_congr rfl hterm]
  by_cases hα_deg : α.degree = p
  · let β₀ : Fin ν →₀ ℕ := restrictFinsupp α
    have hβ₀_deg : β₀.degree ≤ p := by
      have := restrictFinsupp_degree_le α
      lia
    have hext_β₀ : extendFinsupp p β₀ = α := extendFinsupp_restrictFinsupp hα_deg
    by_cases hmem : β₀ ∈ (evalLastOne H).support
    · have hmem_filt : β₀ ∈ (evalLastOne H).support.filter (fun β ↦ β.degree ≤ p) :=
        Finset.mem_filter.mpr ⟨hmem, hβ₀_deg⟩
      rw [Finset.sum_eq_single β₀]
      · rw [ite_eq_left_iff.mpr (fun nh ↦ absurd hext_β₀ nh),
          coeff_evalLastOne_of_isHomogeneous hH, hext_β₀]
      · intro β _ hβ
        refine ite_eq_right_iff.mpr fun h ↦ ?_
        exfalso
        apply hβ
        have := congrArg restrictFinsupp h
        simpa [β₀, restrictFinsupp_extendFinsupp] using this
      · intro h
        exact absurd hmem_filt h
    · rw [Finset.sum_eq_zero]
      · have hc0 : (evalLastOne H).coeff β₀ = 0 := MvPolynomial.notMem_support_iff.mp hmem
        rw [coeff_evalLastOne_of_isHomogeneous hH, hext_β₀] at hc0
        exact hc0.symm
      · intro β hβ
        refine ite_eq_right_iff.mpr fun h ↦ ?_
        exfalso
        apply hmem
        have hβ_eq : β = β₀ := by
          have := congrArg restrictFinsupp h
          simpa [β₀, restrictFinsupp_extendFinsupp] using this
        rw [← hβ_eq]
        exact (Finset.mem_filter.mp hβ).1
  · rw [hH.coeff_eq_zero hα_deg, Finset.sum_eq_zero]
    intro β hβ
    have hβ_deg : β.degree ≤ p := (Finset.mem_filter.mp hβ).2
    refine ite_eq_right_iff.mpr fun h ↦ ?_
    exfalso
    apply hα_deg
    rw [← h, extendFinsupp_degree hβ_deg]

/-- If `n > 1` and a nonconstant complex multivariate polynomial `Q` in `ν` variables satisfies
`Q(x_1^n, ..., x_ν^n) = Q(x_1, ..., x_ν)^n`, then `Q = C c * monomial α 1` for some nonzero
exponent vector `α` and `c ^ (n - 1) = 1`. -/
theorem eq_C_mul_monomial_of_bind_pow_eq_pow {ν n : ℕ} (hn : 1 < n) {Q : MvPolynomial (Fin ν) ℂ}
    (hQ : 1 ≤ Q.totalDegree)
    (heq : MvPolynomial.bind₁ (fun i ↦ MvPolynomial.X i ^ n) Q = Q ^ n) :
    ∃ (c : ℂ) (α : Fin ν →₀ ℕ), α ≠ 0 ∧ c ^ (n - 1) = 1 ∧
      Q = MvPolynomial.C c * MvPolynomial.monomial α 1 := by
  induction ν with
  | zero =>
    exfalso
    have h0 : Q.totalDegree = 0 := by
      apply Nat.eq_zero_of_le_zero
      apply Finset.sup_le
      intro d _
      rw [Subsingleton.elim d 0]
      simp
    lia
  | succ ν ih =>
    have hQ0 : Q ≠ 0 := by
      rintro rfl
      simp at hQ
    have hQp : Q.IsHomogeneous Q.totalDegree := isHomogeneous_of_bind_pow_eq_pow hn hQ0 heq
    set p : ℕ := Q.totalDegree
    set Q₁ : MvPolynomial (Fin ν) ℂ := evalLastOne Q
    have heq₁ : MvPolynomial.bind₁ (fun i ↦ MvPolynomial.X i ^ n) Q₁ = Q₁ ^ n := by
      have hcomm :
          (MvPolynomial.bind₁ (fun i : Fin ν ↦ MvPolynomial.X i ^ n)).comp
              (evalLastOne (ν := ν)) =
            (evalLastOne (ν := ν)).comp
              (MvPolynomial.bind₁ (fun i : Fin (ν + 1) ↦ MvPolynomial.X i ^ n)) := by
        apply MvPolynomial.algHom_ext
        intro j
        refine Fin.lastCases ?_ ?_ j <;> simp [evalLastOne]
      have h1 := AlgHom.congr_fun hcomm Q
      simpa [Q₁, heq] using h1
    have hQ_rec : homogenizeLast p Q₁ = Q :=
      homogenizeLast_evalLastOne_of_isHomogeneous hQp
    by_cases hQ₁_deg : 1 ≤ Q₁.totalDegree
    · obtain ⟨c, β, hβ0, hc_pow, hQ₁_mon⟩ := ih hQ₁_deg heq₁
      have hc0 : c ≠ 0 := by
        rintro rfl
        rw [zero_pow (by lia)] at hc_pow
        exact zero_ne_one hc_pow
      have hQ₁_eq : Q₁ = MvPolynomial.monomial β c := by
        rw [hQ₁_mon, MvPolynomial.C_mul_monomial, mul_one]
      have hβ_deg : β.degree ≤ p := by
        have hmem : β ∈ Q₁.support := by
          rw [hQ₁_eq]
          exact MvPolynomial.mem_support_iff.mpr (by simp [hc0])
        have hle : β.degree ≤ Q₁.totalDegree := Finset.le_sup hmem
        have htot : Q₁.totalDegree ≤ p := by
          apply Finset.sup_le
          intro δ hδ
          change δ ∈ (evalLastOne Q).support at hδ
          rw [Q.as_sum, map_sum] at hδ
          obtain ⟨α, hα_supp, hδ_supp⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hδ)
          rw [evalLastOne_monomial] at hδ_supp
          have hδα : δ = restrictFinsupp α :=
            Finset.mem_singleton.mp
              (Finset.mem_of_subset MvPolynomial.support_monomial_subset hδ_supp)
          have hα_deg : α.degree = p := by
            rw [Finsupp.degree_eq_weight_one]
            exact hQp (MvPolynomial.mem_support_iff.mp hα_supp)
          have hdeg_le := restrictFinsupp_degree_le α
          change δ.degree ≤ p
          lia
        lia
      let α : Fin (ν + 1) →₀ ℕ := extendFinsupp p β
      refine ⟨c, α, ?_, hc_pow, ?_⟩
      · intro hα0
        apply hβ0
        have h := congrArg restrictFinsupp hα0
        rw [restrictFinsupp_extendFinsupp] at h
        have hr0 : restrictFinsupp (0 : Fin (ν + 1) →₀ ℕ) = 0 := by ext i; simp
        exact h.trans hr0
      · rw [← hQ_rec, hQ₁_eq, homogenizeLast]
        have hsupp : (MvPolynomial.monomial β c).support = {β} := by
          rw [MvPolynomial.support_monomial]
          exact ite_eq_right_iff.mpr fun h ↦ absurd (by simpa using h) hc0
        rw [hsupp, Finset.filter_singleton, ite_eq_left_iff.mpr (fun nh ↦ absurd hβ_deg nh),
          Finset.sum_singleton, MvPolynomial.coeff_monomial,
          ite_eq_left_iff.mpr (fun nh ↦ absurd rfl nh), MvPolynomial.C_mul_monomial, mul_one]
    · have hQ₁_deg0 : Q₁.totalDegree = 0 := by lia
      have hQ₁_C : Q₁ = MvPolynomial.C (Q₁.coeff 0) :=
        MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hQ₁_deg0
      set c : ℂ := Q₁.coeff 0
      have hc0 : c ≠ 0 := by
        intro hc
        apply hQ0
        rw [← hQ_rec, hQ₁_C, hc, map_zero, homogenizeLast]
        simp
      have hc_pow : c ^ (n - 1) = 1 := by
        have hC := heq₁
        rw [hQ₁_C, MvPolynomial.bind₁_C_right, ← MvPolynomial.C_pow] at hC
        have hceq : c = c ^ n := (MvPolynomial.C_inj ℂ _ _).mp hC
        have hpow : c * 1 = c * c ^ (n - 1) := by
          calc c * 1 = c := mul_one c
            _ = c ^ n := hceq
            _ = c ^ (1 + (n - 1)) := by congr 1; lia
            _ = c * c ^ (n - 1) := by rw [pow_add, pow_one]
        exact (mul_left_cancel₀ hc0 hpow).symm
      let α : Fin (ν + 1) →₀ ℕ := extendFinsupp p 0
      refine ⟨c, α, ?_, hc_pow, ?_⟩
      · intro hα0
        have hlast := congrArg (fun f : Fin (ν + 1) →₀ ℕ ↦ f (Fin.last ν)) hα0
        simp [α] at hlast
        lia
      · rw [← hQ_rec, hQ₁_C, ← MvPolynomial.monomial_zero', homogenizeLast]
        have hsupp : (MvPolynomial.monomial (0 : Fin ν →₀ ℕ) c).support = {0} := by
          rw [MvPolynomial.support_monomial]
          exact ite_eq_right_iff.mpr fun h ↦ absurd (by simpa using h) hc0
        rw [hsupp, Finset.filter_singleton, ite_eq_left_iff.mpr (fun nh ↦ absurd (by simp) nh),
          Finset.sum_singleton, MvPolynomial.coeff_monomial,
          ite_eq_left_iff.mpr (fun nh ↦ absurd rfl nh), MvPolynomial.C_mul_monomial, mul_one]

end Papers.arxiv_2412_10465
