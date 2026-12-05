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

public import Papers.arxiv_2402_11915.Defs

import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lecerf's Hypothesis (H) and Derandomized Preprocessing (`arXiv:2402.11915` §3)

This module formalizes Section 3 (`sec:H`, `main.tex:293-377`) of `arXiv:2402.11915`:

* `lem_hypH_1_counterexample`: counterexample showing that the literal "degree at most $d$"
  phrasing in Lemma 3.3 (`lem:hypH-1`, `main.tex:318-320`) fails when $\deg(f) < d$.
* `lem_hypH_1` (`lem:hypH-1`, sharp version for `f.totalDegree = d`): existence of a nonzero
  degree-$\le d$ polynomial $B \in \mathbb{F}[\mathbf{x}]$ such that whenever
  $B(\mathbf{a}) \neq 0$, $s_{\mathbf{a}}(f)$ has $y$-degree $d$ and invertible leading
  $y$-coefficient $B(\mathbf{a})$.
* `lem_hypH_2` (`lem:hypH-2`, `main.tex:335-363`): if $f$ satisfies Item 1 of Hypothesis (H) and
  $\mathrm{char}(\mathbb{F}) = 0$ or $> d$, then $f + c t$ satisfies Hypothesis (H) over
  $\mathbb{F}(t)$ (and over $\overline{\mathbb{F}(t)}$) for any $c \in \mathbb{F}^\times$.
* `cor_goods` (`cor:goods`, `main.tex:365-374`): existence of a nonzero degree-$\le d$ polynomial
  $B \in \mathbb{F}[\mathbf{x}]$ such that $B(\mathbf{a}) \neq 0$ implies $s_{\mathbf{a}}(f) - t =
  c \cdot g$ with $c \in \mathbb{F}^\times$ and $g$ satisfying Hypothesis (H).
-/

public section

namespace Papers.arxiv_2402_11915

/-! ### 1. Lemma 3.3 (`lem:hypH-1`): Counterexample for `< d` and Sharp Repair for `= d` -/

/-- Counterexample to the literal "degree at most $d$" hypothesis in Lemma 3.3
(`lem:hypH-1`, `main.tex:318-320`): for $f = 1 \in \mathbb{Q}[x, y]$ and $d = 1$ (so $f \neq 0$
and $\deg(f) = 0 \le 1$), no nonzero polynomial $B \in \mathbb{Q}[x]$ satisfies that
$B(a) \neq 0 \implies \deg_y(s_a(f)) = 1$. -/
theorem lem_hypH_1_counterexample :
    (1 : MvPolynomial (Fin 2) ℚ) ≠ 0 ∧
      (1 : MvPolynomial (Fin 2) ℚ).totalDegree ≤ 1 ∧
      ¬ ∃ B : MvPolynomial (Fin 1) ℚ, B ≠ 0 ∧ B.totalDegree ≤ 1 ∧
        ∀ a : Fin 1 → ℚ, MvPolynomial.eval a B ≠ 0 →
          MvPolynomial.degreeOf (Fin.last 1) (shearAut a (1 : MvPolynomial (Fin 2) ℚ)) = 1 := by
  refine ⟨one_ne_zero, by simp, ?_⟩
  rintro ⟨B, hBne, _, hB⟩
  -- Since `ℚ` is infinite, a nonzero 1-variable polynomial `B` has a non-root `a : Fin 1 → ℚ`.
  let p : Polynomial ℚ := MvPolynomial.aeval (fun _ : Fin 1 ↦ Polynomial.X) B
  have hp_ne : p ≠ 0 := by
    intro hp0
    apply hBne
    ext m
    have hcoeff : p.coeff (m 0) = B.coeff m := by
      have hp_sum : p = ∑ s ∈ B.support, Polynomial.monomial (s 0) (B.coeff s) := by
        conv_lhs => rw [show p = MvPolynomial.aeval (fun _ : Fin 1 ↦ Polynomial.X) B from rfl,
          B.as_sum, map_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq,
          Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
          Fin.prod_univ_one, Polynomial.C_mul_X_pow_eq_monomial]
      have hsum_coeff : p.coeff (m 0) =
          ∑ s ∈ B.support, (Polynomial.monomial (s 0) (B.coeff s)).coeff (m 0) := by
        rw [hp_sum]
        exact map_sum (Polynomial.lcoeff ℚ (m 0)) _ _
      rw [hsum_coeff]
      by_cases hmem : m ∈ B.support
      · rw [Finset.sum_eq_single m]
        · simp
        · intro s _ hsm
          rw [Polynomial.coeff_monomial]
          exact Finsupp.single_eq_of_ne fun h0 ↦
            hsm (Finsupp.ext fun i ↦ by fin_cases i; exact h0.symm)
        · intro h; exact absurd hmem h
      · rw [MvPolynomial.notMem_support_iff.mp hmem]
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        rw [Polynomial.coeff_monomial]
        exact Finsupp.single_eq_of_ne fun h0 ↦
          hmem ((Finsupp.ext fun i ↦ by fin_cases i; exact h0.symm : s = m) ▸ hs)
    rw [← hcoeff, hp0, Polynomial.coeff_zero]
    rfl
  obtain ⟨r, hr⟩ : ∃ r : ℚ, p.eval r ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hp_ne (Polynomial.funext fun x ↦ by simp [hall x])
  have hev : MvPolynomial.eval (fun _ : Fin 1 ↦ r) B ≠ 0 := by
    intro h0
    apply hr
    have hcomp : Polynomial.eval r p = MvPolynomial.eval (fun _ : Fin 1 ↦ r) B := by
      change Polynomial.aeval r (MvPolynomial.aeval (fun _ : Fin 1 ↦ Polynomial.X) B) =
        MvPolynomial.aeval (fun _ : Fin 1 ↦ r) B
      rw [← AlgHom.comp_apply]
      congr 1
      ext i
      simp
    rw [hcomp, h0]
  have hdeg := hB (fun _ ↦ r) hev
  simp at hdeg

private lemma coeff_mul_add_of_natDegree_le {R : Type*} [Semiring R] {p q : Polynomial R}
    {a b : ℕ} (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ b) :
    (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (a, b)]
  · intro x hx hne
    rw [Finset.mem_antidiagonal] at hx
    by_cases h1 : a < x.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt h1), zero_mul]
    · have h2 : b < x.2 := by
        by_contra hle
        exact hne (Prod.ext (by omega) (by omega))
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hq.trans_lt h2), mul_zero]
  · intro h; simp at h

private lemma coeff_finLastEquiv_shearAut_monomial {R : Type*} [CommRing R] {n : ℕ}
    (a : Fin n → R) (m : Fin (n + 1) →₀ ℕ) (c : R) (d : ℕ) (hm : m.degree ≤ d) :
    (finLastEquiv R n (shearAut a (MvPolynomial.monomial m c))).coeff d =
      if m.degree = d then
        MvPolynomial.C (c * ∏ i : Fin n, a i ^ m i.castSucc)
      else 0 := by
  have hmon : MvPolynomial.monomial m c =
      MvPolynomial.C c * (∏ i : Fin n, MvPolynomial.X i.castSucc ^ m i.castSucc) *
        MvPolynomial.X (Fin.last n) ^ m (Fin.last n) := by
    rw [MvPolynomial.monomial_eq, mul_assoc]
    congr 1
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      Fin.prod_univ_castSucc]
  have hdeg_eq : m.degree = (∑ i : Fin n, m i.castSucc) + m (Fin.last n) := by
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_castSucc]
  have hSC : ∀ r : R, shearAut a (MvPolynomial.C r) = MvPolynomial.C r := fun r ↦ by
    simpa [MvPolynomial.algebraMap_eq] using AlgEquiv.commutes (shearAut a) r
  have hC : ∀ r : R, finLastEquiv R n (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) :=
    fun r ↦ by simpa [MvPolynomial.algebraMap_eq] using AlgEquiv.commutes (finLastEquiv R n) r
  rw [hmon, map_mul, map_mul]
  simp only [hSC, shearAut_X_castSucc, shearAut_X_last, map_mul, map_prod, map_pow, map_add,
    finLastEquiv_X_castSucc, finLastEquiv_X_last, hC]
  set P : Polynomial (MvPolynomial (Fin n) R) :=
    ∏ i : Fin n, (Polynomial.C (MvPolynomial.X i) +
      Polynomial.C (MvPolynomial.C (a i)) * Polynomial.X) ^ m i.castSucc
  have hlin_deg : ∀ i : Fin n,
      (Polynomial.C (MvPolynomial.X i) +
        Polynomial.C (MvPolynomial.C (a i)) * Polynomial.X :
        Polynomial (MvPolynomial (Fin n) R)).natDegree ≤ 1 := fun i ↦
    (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
  have hP_deg : P.natDegree ≤ ∑ i : Fin n, m i.castSucc := by
    refine (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    exact Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left _ (hlin_deg i))
  have hP_top : P.coeff (∑ i : Fin n, m i.castSucc) =
      ∏ i : Fin n, MvPolynomial.C (a i) ^ m i.castSucc := by
    have hprod_top : ∀ (s : Finset (Fin n)),
        (∏ i ∈ s, (Polynomial.C (MvPolynomial.X i) +
          Polynomial.C (MvPolynomial.C (a i)) * Polynomial.X :
          Polynomial (MvPolynomial (Fin n) R)) ^ m i.castSucc).coeff
          (∑ i ∈ s, m i.castSucc) =
        ∏ i ∈ s, MvPolynomial.C (a i) ^ m i.castSucc := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj ih =>
        rw [Finset.prod_insert hj, Finset.sum_insert hj, Finset.prod_insert hj]
        have h1 : ((Polynomial.C (MvPolynomial.X j) +
            Polynomial.C (MvPolynomial.C (a j)) * Polynomial.X :
            Polynomial (MvPolynomial (Fin n) R)) ^ m j.castSucc).natDegree ≤ m j.castSucc :=
          Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left _ (hlin_deg j))
        have h2 : (∏ i ∈ s, (Polynomial.C (MvPolynomial.X i) +
            Polynomial.C (MvPolynomial.C (a i)) * Polynomial.X :
            Polynomial (MvPolynomial (Fin n) R)) ^ m i.castSucc).natDegree ≤
            ∑ i ∈ s, m i.castSucc :=
          (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ ↦
            Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left _ (hlin_deg i)))
        rw [coeff_mul_add_of_natDegree_le h1 h2, ih]
        congr 1
        have hpow_top : ∀ k : ℕ,
            ((Polynomial.C (MvPolynomial.X j) +
              Polynomial.C (MvPolynomial.C (a j)) * Polynomial.X :
              Polynomial (MvPolynomial (Fin n) R)) ^ k).coeff k =
            MvPolynomial.C (a j) ^ k := by
          intro k
          induction k with
          | zero => simp
          | succ k ihk =>
            rw [pow_succ, pow_succ]
            have hlt1 : ((Polynomial.C (MvPolynomial.X j) +
                Polynomial.C (MvPolynomial.C (a j)) * Polynomial.X :
                Polynomial (MvPolynomial (Fin n) R)) ^ k).natDegree ≤ k :=
              Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left _ (hlin_deg j))
            rw [coeff_mul_add_of_natDegree_le hlt1 (hlin_deg j), ihk]
            simp
        exact hpow_top (m j.castSucc)
    exact hprod_top Finset.univ
  have hCprod : (∏ i : Fin n, (MvPolynomial.C (a i) : MvPolynomial (Fin n) R) ^ m i.castSucc) =
      MvPolynomial.C (∏ i : Fin n, a i ^ m i.castSucc) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_pow]
  split_ifs with hmd
  · have hsum_eq : d = (∑ i : Fin n, m i.castSucc) + m (Fin.last n) := by omega
    rw [mul_assoc, Polynomial.coeff_C_mul, hsum_eq, Polynomial.coeff_mul_X_pow, hP_top]
  · have hlt : (∑ i : Fin n, m i.castSucc) + m (Fin.last n) < d := by omega
    rw [mul_assoc, Polynomial.coeff_C_mul]
    have hdeg_tot : (P * Polynomial.X ^ m (Fin.last n)).natDegree < d := by
      refine (Polynomial.natDegree_mul_le).trans_lt ?_
      have hx : (Polynomial.X ^ m (Fin.last n) :
          Polynomial (MvPolynomial (Fin n) R)).natDegree ≤ m (Fin.last n) :=
        Polynomial.natDegree_X_pow_le _
      omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_tot, mul_zero]

/-- Lemma 3.3 (`lem:hypH-1`, `main.tex:318-333`, sharp statement for exact degree
`f.totalDegree = d`): for any nonzero polynomial $f \in \mathbb{F}[\mathbf{x}, y]$ of total
degree $d$, there exists a nonzero polynomial $B \in \mathbb{F}[\mathbf{x}]$ of total degree at
most $d$ such that for every $\mathbf{a} \in \mathbb{F}^n$ with $B(\mathbf{a}) \neq 0$,
$\deg_y(s_{\mathbf{a}}(f)) = d$ and the coefficient of $y^d$ in $s_{\mathbf{a}}(f)$ is the
nonzero constant $B(\mathbf{a}) \in \mathbb{F}^\times$. -/
theorem lem_hypH_1 {F : Type*} [Field F] {n d : ℕ} {f : MvPolynomial (Fin (n + 1)) F}
    (hf : f ≠ 0) (hdeg : f.totalDegree = d) :
    ∃ B : MvPolynomial (Fin n) F, B ≠ 0 ∧ B.totalDegree ≤ d ∧
      ∀ a : Fin n → F, MvPolynomial.eval a B ≠ 0 →
        MvPolynomial.degreeOf (Fin.last n) (shearAut a f) = d ∧
          (finLastEquiv F n (shearAut a f)).coeff d = MvPolynomial.C (MvPolynomial.eval a B) := by
  classical
  let fd : MvPolynomial (Fin (n + 1)) F := MvPolynomial.homogeneousComponent d f
  let B : MvPolynomial (Fin n) F :=
    MvPolynomial.aeval (Fin.snoc (fun i : Fin n ↦ MvPolynomial.X i)
      (1 : MvPolynomial (Fin n) F)) fd
  have hB_eq : B = ∑ m ∈ f.support with m.degree = d,
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i : Fin n ↦ m i.castSucc)
        (f.coeff m) := by
    simp only [B, fd, MvPolynomial.homogeneousComponent_apply, map_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      Fin.prod_univ_castSucc, Fin.snoc_last, one_pow, mul_one]
    simp only [Fin.snoc_castSucc]
    rw [MvPolynomial.monomial_eq]
    congr 1
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp
  have hB_ne : B ≠ 0 := by
    -- Pick a monomial `m₀ ∈ f.support` attaining `m₀.degree = d`.
    have hsup_nonempty : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf
    obtain ⟨m₀, hm₀_mem, hm₀_deg⟩ : ∃ m₀ ∈ f.support, m₀.degree = d := by
      have h := Finset.exists_mem_eq_sup f.support hsup_nonempty
        (fun m : Fin (n + 1) →₀ ℕ ↦ m.sum fun _ e ↦ e)
      obtain ⟨m₀, hm₀, heq⟩ := h
      refine ⟨m₀, hm₀, ?_⟩
      change m₀.sum (fun _ e ↦ e) = d
      rw [← hdeg, MvPolynomial.totalDegree, heq]
    intro hB0
    let α₀ : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i : Fin n ↦ m₀ i.castSucc
    have hcoeff0 : B.coeff α₀ = 0 := by simp [hB0]
    rw [hB_eq, MvPolynomial.coeff_sum] at hcoeff0
    have hsingle : (∑ m ∈ f.support with m.degree = d,
        (MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm fun i : Fin n ↦ m i.castSucc) (f.coeff m)).coeff α₀) =
        f.coeff m₀ := by
      rw [Finset.sum_eq_single m₀]
      · simp [α₀]
      · intro m hm hne
        rw [Finset.mem_filter] at hm
        rw [MvPolynomial.coeff_monomial]
        refine ite_eq_right_iff.mpr fun heq ↦ False.elim ?_
        apply hne
        ext j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · have h1 : m.degree = (∑ i : Fin n, m i.castSucc) + m (Fin.last n) := by
            rw [Finsupp.degree_eq_sum, Fin.sum_univ_castSucc]
          have h2 : m₀.degree = (∑ i : Fin n, m₀ i.castSucc) + m₀ (Fin.last n) := by
            rw [Finsupp.degree_eq_sum, Fin.sum_univ_castSucc]
          have hsum_eq : (∑ i : Fin n, m i.castSucc) = ∑ i : Fin n, m₀ i.castSucc := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have := congr_arg (fun g : Fin n →₀ ℕ ↦ g i) heq
            simpa [α₀] using this
          omega
        · have := congr_arg (fun g : Fin n →₀ ℕ ↦ g i) heq
          simpa [α₀] using this
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨hm₀_mem, hm₀_deg⟩) hnot
    rw [hsingle] at hcoeff0
    exact MvPolynomial.mem_support_iff.mp hm₀_mem hcoeff0
  have hB_deg : B.totalDegree ≤ d := by
    rw [hB_eq]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm ↦ ?_)
    rw [Finset.mem_filter] at hm
    refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    have hdeg_m : m.degree = (∑ i : Fin n, m i.castSucc) + m (Fin.last n) := by
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_castSucc]
    have hsum : (Finsupp.equivFunOnFinite.symm fun i : Fin n ↦ m i.castSucc).sum (fun _ e ↦ e) =
        ∑ i : Fin n, m i.castSucc := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      simp
    change (Finsupp.equivFunOnFinite.symm fun i : Fin n ↦ m i.castSucc).sum (fun _ e ↦ e) ≤ d
    rw [hsum]
    omega
  refine ⟨B, hB_ne, hB_deg, fun a ha ↦ ?_⟩
  have hcoeff_d : (finLastEquiv F n (shearAut a f)).coeff d =
      MvPolynomial.C (MvPolynomial.eval a B) := by
    have hf_sum : f = ∑ m ∈ f.support, MvPolynomial.monomial m (f.coeff m) := f.as_sum
    have hlhs : (finLastEquiv F n (shearAut a f)).coeff d =
        ∑ m ∈ f.support,
          (finLastEquiv F n (shearAut a (MvPolynomial.monomial m (f.coeff m)))).coeff d := by
      conv_lhs => rw [hf_sum, map_sum, map_sum]
      exact map_sum (Polynomial.lcoeff (MvPolynomial (Fin n) F) d) _ _
    rw [hlhs]
    have hterm : ∀ m ∈ f.support,
        (finLastEquiv F n (shearAut a (MvPolynomial.monomial m (f.coeff m)))).coeff d =
          if m.degree = d then
            MvPolynomial.C (f.coeff m * ∏ i : Fin n, a i ^ m i.castSucc)
          else 0 := by
      intro m hm
      have hm_le : m.degree ≤ d := by
        rw [← hdeg]
        exact Finset.le_sup (f := fun s : Fin (n + 1) →₀ ℕ ↦ s.sum fun _ e ↦ e) hm
      exact coeff_finLastEquiv_shearAut_monomial a m (f.coeff m) d hm_le
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← map_sum]
    congr 1
    rw [hB_eq, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [MvPolynomial.eval_monomial]
    congr 1
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
    simp
  refine ⟨?_, hcoeff_d⟩
  rw [← natDegree_finLastEquiv]
  apply le_antisymm
  · by_cases h0 : finLastEquiv F n (shearAut a f) = 0
    · simp [h0]
    · have hle := totalDegree_coeff_finLastEquiv_add_le (shearAut a f)
        (finLastEquiv F n (shearAut a f)).natDegree (Polynomial.leadingCoeff_ne_zero.mpr h0)
      rw [totalDegree_shearAut, hdeg] at hle
      omega
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [hcoeff_d]
    exact MvPolynomial.C_ne_zero.mpr ha

/-! ### 2. Lemma 3.4 (`lem:hypH-2`) and Corollary 3.5 (`cor:goods`) -/

private lemma resultant_add_C_mul_X_deriv_ne_zero {F : Type*} [Field F]
    {p : Polynomial F} (hp_monic : p.Monic) (hd : 1 ≤ p.natDegree)
    (hchar : (p.natDegree : F) ≠ 0) {c : F} (hc : c ≠ 0) :
    Polynomial.resultant
      (p.map (algebraMap F (RatFunc F)) +
        Polynomial.C (algebraMap F (RatFunc F) c * RatFunc.X))
      (Polynomial.derivative (p.map (algebraMap F (RatFunc F)) +
        Polynomial.C (algebraMap F (RatFunc F) c * RatFunc.X))) ≠ 0 := by
  set d := p.natDegree
  have hderiv_add :
      Polynomial.derivative (p.map (algebraMap F (RatFunc F)) +
        Polynomial.C (algebraMap F (RatFunc F) c * RatFunc.X)) =
      p.derivative.map (algebraMap F (RatFunc F)) := by
    rw [Polynomial.derivative_add, Polynomial.derivative_C, add_zero, Polynomial.derivative_map]
  rw [hderiv_add]
  -- Lift into `(AlgebraicClosure F)[t][y]` where `p'` splits completely into linear factors.
  let K := AlgebraicClosure F
  let ι : F →+* K := algebraMap F K
  let pK : Polynomial K := p.map ι
  have hpK_monic : pK.Monic := hp_monic.map ι
  have hpK_deg : pK.natDegree = d := hp_monic.natDegree_map ι
  have hpK'_deg : pK.derivative.natDegree = d - 1 := by
    have hcoeff : pK.derivative.coeff (d - 1) = (d : K) := by
      rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hd]
      have hlc : pK.coeff d = 1 := by rw [← hpK_deg]; exact hpK_monic.leadingCoeff
      rw [hlc, one_mul, ← Nat.cast_add_one, Nat.sub_add_cancel hd]
    have hne : (d : K) ≠ 0 := by
      intro h0
      have : ι (d : F) = 0 := by simpa [ι] using h0
      exact hchar (ι.injective (by simpa using this))
    refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by rwa [hcoeff]))
    exact (Polynomial.natDegree_derivative_le pK).trans (by rw [hpK_deg])
  have hpK'_lc : pK.derivative.leadingCoeff = (d : K) := by
    rw [Polynomial.leadingCoeff, hpK'_deg, Polynomial.coeff_derivative, Nat.sub_add_cancel hd]
    have hlc : pK.coeff d = 1 := by rw [← hpK_deg]; exact hpK_monic.leadingCoeff
    rw [hlc, one_mul, ← Nat.cast_add_one, Nat.sub_add_cancel hd]
  -- Embed `F[t]` into `RatFunc F` and into `K[t]`
  let p_t : Polynomial (Polynomial F) :=
    p.map Polynomial.C + Polynomial.C (Polynomial.C c * Polynomial.X)
  let dp_t : Polynomial (Polynomial F) := p.derivative.map Polynomial.C
  have hmap_p : p_t.map (algebraMap (Polynomial F) (RatFunc F)) =
      p.map (algebraMap F (RatFunc F)) +
        Polynomial.C (algebraMap F (RatFunc F) c * RatFunc.X) := by
    simp only [p_t, Polynomial.map_add, Polynomial.map_map, map_mul]
    congr 1
    ext r
    simp [RatFunc.algebraMap_C]
  have hmap_dp : dp_t.map (algebraMap (Polynomial F) (RatFunc F)) =
      p.derivative.map (algebraMap F (RatFunc F)) := by
    simp only [dp_t, Polynomial.map_map]
    have hc : (algebraMap (Polynomial F) (RatFunc F)).comp Polynomial.C =
        algebraMap F (RatFunc F) := by
      ext r; simp
    rw [hc]
  have hdeg_p_rat : (p.map (algebraMap F (RatFunc F)) +
      Polynomial.C (algebraMap F (RatFunc F) c * RatFunc.X)).natDegree = d := by
    rw [Polynomial.natDegree_add_C, hp_monic.natDegree_map]
  have hdeg_p_t : p_t.natDegree = d := by
    rw [Polynomial.natDegree_add_C, hp_monic.natDegree_map]
  have hdp_deg : p.derivative.natDegree = d - 1 := by
    have hcoeff : p.derivative.coeff (d - 1) = (d : F) := by
      rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hd,
        show p.coeff d = 1 from hp_monic.leadingCoeff, one_mul, ← Nat.cast_add_one,
        Nat.sub_add_cancel hd]
    exact le_antisymm (Polynomial.natDegree_derivative_le p)
      (Polynomial.le_natDegree_of_ne_zero (by rwa [hcoeff]))
  have hdeg_dp_rat : (p.derivative.map (algebraMap F (RatFunc F))).natDegree = d - 1 := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap F (RatFunc F)).injective, hdp_deg]
  have hdeg_dp_t : dp_t.natDegree = d - 1 := by
    rw [Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective, hdp_deg]
  have hres_eq :
      Polynomial.resultant
        (p.map (algebraMap F (RatFunc F)) +
          Polynomial.C (algebraMap F (RatFunc F) c * RatFunc.X))
        (p.derivative.map (algebraMap F (RatFunc F))) =
      algebraMap (Polynomial F) (RatFunc F) (Polynomial.resultant p_t dp_t) := by
    have h1 := Polynomial.resultant_map_map p_t dp_t d (d - 1)
      (algebraMap (Polynomial F) (RatFunc F))
    rw [hmap_p, hmap_dp] at h1
    change Polynomial.resultant _ _
        (p.map (algebraMap F (RatFunc F)) +
          Polynomial.C (algebraMap F (RatFunc F) c * RatFunc.X)).natDegree
        (p.derivative.map (algebraMap F (RatFunc F))).natDegree =
      algebraMap (Polynomial F) (RatFunc F)
        (Polynomial.resultant p_t dp_t p_t.natDegree dp_t.natDegree)
    rw [hdeg_p_rat, hdeg_dp_rat, hdeg_p_t, hdeg_dp_t, h1]
  rw [hres_eq]
  intro hzero
  have hres_t_zero : Polynomial.resultant p_t dp_t = 0 :=
    (IsFractionRing.injective (Polynomial F) (RatFunc F)) (by simpa using hzero)
  -- Map `Polynomial.resultant p_t dp_t = 0` from `F[t]` to `K[t]`.
  let φ : Polynomial F →+* Polynomial K := Polynomial.mapRingHom ι
  have hres_K_zero : Polynomial.resultant (p_t.map φ) (dp_t.map φ) d (d - 1) = 0 := by
    rw [Polynomial.resultant_map_map]
    have hres_d : Polynomial.resultant p_t dp_t d (d - 1) = 0 := by
      rw [← hdeg_dp_t, ← hdeg_p_t]
      exact hres_t_zero
    rw [hres_d, map_zero]
  -- Now factor `pK.derivative` over `K` into `d - 1` linear factors!
  have hsplits : pK.derivative.Splits := IsAlgClosed.splits pK.derivative
  have hfac := hsplits.eq_prod_roots
  have hcard_roots : pK.derivative.roots.card = d - 1 := by
    rw [Polynomial.splits_iff_card_roots.mp hsplits, hpK'_deg]
  -- Express `p_t.map φ` and `dp_t.map φ` cleanly in `K[t][y]`.
  set P : Polynomial (Polynomial K) :=
    pK.map Polynomial.C + Polynomial.C (Polynomial.C (ι c) * Polynomial.X)
  have hP_eq : p_t.map φ = P := by
    simp only [p_t, P, pK, φ, Polynomial.map_add, Polynomial.map_map, Polynomial.map_C]
    congr 1
    · congr 1; ext r; simp
    · simp
  have hDP_eq : dp_t.map φ = pK.derivative.map Polynomial.C := by
    simp only [dp_t, pK, φ, Polynomial.map_map, Polynomial.derivative_map]
    congr 1; ext r; simp
  rw [hP_eq, hDP_eq] at hres_K_zero
  -- Evaluate `resultant P (pK.derivative.map C) d (d - 1)` using `hfac`.
  have hP_deg : P.natDegree ≤ d := by
    rw [Polynomial.natDegree_add_C, hpK_monic.natDegree_map, hpK_deg]
  have hDP_fac : pK.derivative.map Polynomial.C =
      Polynomial.C (Polynomial.C (d : K)) *
        (pK.derivative.roots.map fun β ↦ Polynomial.X - Polynomial.C (Polynomial.C β)).prod := by
    conv_lhs => rw [hfac, hpK'_lc]
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod, Multiset.map_map]
    congr 2
    exact Multiset.map_congr rfl fun β _ ↦ by simp
  rw [hDP_fac, Polynomial.resultant_C_mul_right] at hres_K_zero
  -- Compute resultant against a multiset product of linear factors.
  have hres_multiset : ∀ (s : Multiset K),
      Polynomial.resultant P (s.map fun β ↦ Polynomial.X - Polynomial.C (Polynomial.C β)).prod
        d s.card =
      ((-1 : Polynomial K) ^ (d * s.card)) *
        (s.map fun β ↦ Polynomial.eval (Polynomial.C β) P).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, mul_zero, pow_zero,
        one_mul, Polynomial.resultant_zero_right_deg, Polynomial.coeff_one, ↓reduceIte, one_pow]
    | cons β s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Multiset.map_cons,
        Multiset.prod_cons]
      have hdeg_s : (s.map fun γ ↦ (Polynomial.X - Polynomial.C (Polynomial.C γ) :
          Polynomial (Polynomial K))).prod.natDegree = s.card := by
        have hmon : ∀ q ∈ s.map fun γ ↦ (Polynomial.X - Polynomial.C (Polynomial.C γ) :
            Polynomial (Polynomial K)), q.Monic := by
          intro q hq
          obtain ⟨γ, _, rfl⟩ := Multiset.mem_map.mp hq
          exact Polynomial.monic_X_sub_C _
        rw [Polynomial.natDegree_multiset_prod_of_monic _ hmon]
        simp
      have hdeg_lin : (Polynomial.X - Polynomial.C (Polynomial.C β) :
          Polynomial (Polynomial K)).natDegree = 1 := Polynomial.natDegree_X_sub_C _
      have hcomm : Polynomial.resultant P
          ((Polynomial.X - Polynomial.C (Polynomial.C β)) *
            (s.map fun γ ↦ Polynomial.X - Polynomial.C (Polynomial.C γ)).prod)
          d (s.card + 1) =
          Polynomial.resultant P (Polynomial.X - Polynomial.C (Polynomial.C β)) d 1 *
          Polynomial.resultant P
            (s.map fun γ ↦ Polynomial.X - Polynomial.C (Polynomial.C γ)).prod d s.card := by
        rw [add_comm s.card 1, ← hdeg_lin, ← hdeg_s]
        rw [Polynomial.resultant_comm, Polynomial.resultant_mul_left _ _ _ _ hP_deg,
          Polynomial.resultant_comm (Polynomial.X - Polynomial.C (Polynomial.C β)),
          Polynomial.resultant_comm (s.map _).prod]
        have hsign : ((-1 : Polynomial K) ^ (d * (1 + s.card)) *
            ((-1 : Polynomial K) ^ (1 * d) * (-1 : Polynomial K) ^ (s.card * d))) = 1 := by
          rw [← pow_add, ← pow_add]
          have heven : Even (d * (1 + s.card) + (1 * d + s.card * d)) := by
            refine ⟨d * (1 + s.card), ?_⟩
            ring
          exact heven.neg_one_pow
        rw [hdeg_lin, hdeg_s]
        calc (-1 : Polynomial K) ^ (d * (1 + s.card)) *
              ((-1 : Polynomial K) ^ (1 * d) *
                Polynomial.resultant P (Polynomial.X - Polynomial.C (Polynomial.C β)) d 1 *
                ((-1 : Polynomial K) ^ (s.card * d) *
                  Polynomial.resultant P (s.map _).prod d s.card))
            = ((-1 : Polynomial K) ^ (d * (1 + s.card)) *
                ((-1 : Polynomial K) ^ (1 * d) * (-1 : Polynomial K) ^ (s.card * d))) *
                (Polynomial.resultant P (Polynomial.X - Polynomial.C (Polynomial.C β)) d 1 *
                  Polynomial.resultant P (s.map _).prod d s.card) := by ring
          _ = Polynomial.resultant P (Polynomial.X - Polynomial.C (Polynomial.C β)) d 1 *
                Polynomial.resultant P (s.map _).prod d s.card := by rw [hsign, one_mul]
      rw [hcomm, Polynomial.resultant_X_sub_C_right P d (Polynomial.C β) hP_deg, ih]
      have hexp : d * (s.card + 1) = d + d * s.card := by ring
      rw [hexp, pow_add]
      ring
  rw [← hcard_roots, hres_multiset] at hres_K_zero
  -- Every factor `eval (C β) P = C (pK.eval β) + C (ι c) * X` is nonzero in `K[t]`!
  have hd_K_ne : (d : K) ≠ 0 := by
    intro h0
    have : ι (d : F) = 0 := by simpa [ι] using h0
    exact hchar (ι.injective (by simpa using this))
  have hc_K_ne : ι c ≠ 0 := map_ne_zero_iff ι ι.injective |>.mpr hc
  have hprod_ne :
      (pK.derivative.roots.map fun β ↦ Polynomial.eval (Polynomial.C β) P).prod ≠ 0 := by
    intro hzero_prod
    rw [Multiset.prod_eq_zero_iff] at hzero_prod
    obtain ⟨β, _, hβ⟩ := Multiset.mem_map.mp hzero_prod
    have hev : Polynomial.eval (Polynomial.C β) P =
        Polynomial.C (pK.eval β) + Polynomial.C (ι c) * Polynomial.X := by
      simp [P, Polynomial.eval_map]
    rw [hev] at hβ
    have hcoeff1 := congr_arg (fun q : Polynomial K ↦ q.coeff 1) hβ
    simp only [Polynomial.coeff_add, Polynomial.coeff_C, Nat.one_ne_zero, ↓reduceIte, zero_add,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, mul_one, Polynomial.coeff_zero] at hcoeff1
    exact hc_K_ne hcoeff1
  have hpow_d_ne : (Polynomial.C (d : K)) ^ d ≠ 0 :=
    pow_ne_zero d (Polynomial.C_ne_zero.mpr hd_K_ne)
  have hpow_neg_ne : (-1 : Polynomial K) ^ (d * pK.derivative.roots.card) ≠ 0 :=
    pow_ne_zero _ (by simp)
  exact mul_ne_zero hpow_d_ne (mul_ne_zero hpow_neg_ne hprod_ne) hres_K_zero

private lemma totalDegree_map_eq_of_injective {K L σ : Type*} [CommSemiring K] [CommSemiring L]
    {ι : K →+* L} (hι : Function.Injective ι) (f : MvPolynomial σ K) :
    (MvPolynomial.map ι f).totalDegree = f.totalDegree := by
  classical
  apply le_antisymm
  · rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun s hs ↦ ?_
    have hne : f.coeff s ≠ 0 := by
      intro hz
      have h0 : (MvPolynomial.map ι f).coeff s = 0 := by
        rw [MvPolynomial.coeff_map, hz, map_zero]
      exact (MvPolynomial.mem_support_iff.mp hs) h0
    exact MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
  · rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun s hs ↦ ?_
    have hne : (MvPolynomial.map ι f).coeff s ≠ 0 := by
      rw [MvPolynomial.coeff_map]
      exact fun hz ↦ (MvPolynomial.mem_support_iff.mp hs) (hι (by simpa using hz))
    exact MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)

private lemma finLastEquiv_C {K : Type*} [CommSemiring K] (n : ℕ) (r : K) :
    finLastEquiv K n (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := by
  have hcomm := AlgEquiv.commutes (finLastEquiv K n) r
  rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin n) K)
    (Polynomial (MvPolynomial (Fin n) K))] at hcomm
  simpa only [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq] using hcomm

private lemma finLastEquiv_map {K L : Type*} [CommSemiring K] [CommSemiring L] {n : ℕ}
    (ι : K →+* L) (p : MvPolynomial (Fin (n + 1)) K) :
    finLastEquiv L n (MvPolynomial.map ι p) =
      (finLastEquiv K n p).map (MvPolynomial.map ι) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [MvPolynomial.map_C, finLastEquiv_C, finLastEquiv_C, Polynomial.map_C, MvPolynomial.map_C]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, map_add, Polynomial.map_add]
  | mul_X p j hp =>
    rw [map_mul, MvPolynomial.map_X, map_mul, hp, map_mul, Polynomial.map_mul]
    congr 1
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [finLastEquiv_X_last, finLastEquiv_X_last, Polynomial.map_X]
    · rw [finLastEquiv_X_castSucc, finLastEquiv_X_castSucc, Polynomial.map_C, MvPolynomial.map_X]

/-- Lemma 3.4 (`lem:hypH-2`, `main.tex:335-363`): if $f \in \mathbb{F}[\mathbf{x}, y]$ has degree
$d \ge 1$, satisfies Item 1 of Hypothesis (H), $\mathrm{char}(\mathbb{F}) = 0$ or $> d$, and
$c \in \mathbb{F}^\times$, then $f + c t$ is a degree-$d$ polynomial over $\mathbb{F}(t)$
satisfying Hypothesis (H). -/
theorem lem_hypH_2 {F : Type*} [Field F] {n d : ℕ} {f : MvPolynomial (Fin (n + 1)) F}
    (hd : 1 ≤ d) (hdeg : f.totalDegree = d)
    (hmonic : (finLastEquiv F n f).Monic)
    (hdegy : MvPolynomial.degreeOf (Fin.last n) f = d)
    (hchar : ringChar F = 0 ∨ d < ringChar F)
    {c : F} (hc : c ≠ 0) :
    let ft : MvPolynomial (Fin (n + 1)) (RatFunc F) :=
      MvPolynomial.map (algebraMap F (RatFunc F)) f +
        MvPolynomial.C (algebraMap F (RatFunc F) c * RatFunc.X)
    ft.totalDegree = d ∧ SatisfiesHypH ft := by
  intro ft
  have hchar_ne : (d : F) ≠ 0 := by
    intro h0
    have hdvd : ringChar F ∣ d := (ringChar.spec F d).mp h0
    rcases hchar with h0' | hlt
    · rw [h0', zero_dvd_iff] at hdvd; omega
    · have := Nat.le_of_dvd (by omega) hdvd; omega
  have hmap_deg : (MvPolynomial.map (algebraMap F (RatFunc F)) f).totalDegree = d := by
    rw [totalDegree_map_eq_of_injective (algebraMap F (RatFunc F)).injective f, hdeg]
  have hft_finLast : finLastEquiv (RatFunc F) n ft =
      (finLastEquiv F n f).map (MvPolynomial.map (algebraMap F (RatFunc F))) +
        Polynomial.C (MvPolynomial.C (algebraMap F (RatFunc F) c * RatFunc.X)) := by
    rw [show ft = MvPolynomial.map (algebraMap F (RatFunc F)) f +
      MvPolynomial.C (algebraMap F (RatFunc F) c * RatFunc.X) from rfl,
      map_add, finLastEquiv_map, finLastEquiv_C]
  have hft_monic : (finLastEquiv (RatFunc F) n ft).Monic := by
    rw [hft_finLast]
    have hm : ((finLastEquiv F n f).map (MvPolynomial.map (algebraMap F (RatFunc F)))).Monic :=
      hmonic.map _
    have hdeg_pos : 0 < ((finLastEquiv F n f).map
        (MvPolynomial.map (algebraMap F (RatFunc F)))).natDegree := by
      rw [hmonic.natDegree_map, natDegree_finLastEquiv, hdegy]
      omega
    exact hm.add_of_left (Polynomial.degree_C_le.trans_lt (by
      rw [Polynomial.degree_eq_natDegree hm.ne_zero]
      exact_mod_cast hdeg_pos))
  have hft_degy : MvPolynomial.degreeOf (Fin.last n) ft = d := by
    rw [← natDegree_finLastEquiv, hft_finLast, Polynomial.natDegree_add_C, hmonic.natDegree_map,
      natDegree_finLastEquiv, hdegy]
  have hft_deg : ft.totalDegree = d := by
    apply le_antisymm
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le hmap_deg.le ?_)
      rw [MvPolynomial.totalDegree_C]
      exact Nat.zero_le _
    · rw [← hft_degy]
      exact MvPolynomial.degreeOf_le_totalDegree ft (Fin.last n)
  have heval0 : evalZeroY ft =
      (evalZeroY f).map (algebraMap F (RatFunc F)) +
        Polynomial.C (algebraMap F (RatFunc F) c * RatFunc.X) := by
    simp only [evalZeroY_eq_map_finLastEquiv, hft_finLast, Polynomial.map_add, Polynomial.map_map,
      Polynomial.map_C, MvPolynomial.eval_C]
    congr 1
    congr 1
    apply MvPolynomial.ringHom_ext <;> simp
  have heval0_monic : (evalZeroY f).Monic := hmonic.map _
  have heval0_deg : (evalZeroY f).natDegree = d := by
    rw [evalZeroY_eq_map_finLastEquiv, hmonic.natDegree_map, natDegree_finLastEquiv, hdegy]
  refine ⟨hft_deg, ⟨by omega, hft_monic, by rw [hft_degy, hft_deg], ?_⟩⟩
  rw [heval0]
  exact resultant_add_C_mul_X_deriv_ne_zero heval0_monic (by omega) (by rwa [heval0_deg]) hc

/-- Base-change of Hypothesis (H) along any field embedding `ι : K →+* L`. -/
theorem SatisfiesHypH.map {K L : Type*} [Field K] [Field L] {n : ℕ}
    {f : MvPolynomial (Fin (n + 1)) K} (hH : SatisfiesHypH f) (ι : K →+* L) :
    SatisfiesHypH (MvPolynomial.map ι f) := by
  have hfinLast : finLastEquiv L n (MvPolynomial.map ι f) =
      (finLastEquiv K n f).map (MvPolynomial.map ι) := finLastEquiv_map ι f
  have hdeg : (MvPolynomial.map ι f).totalDegree = f.totalDegree :=
    totalDegree_map_eq_of_injective ι.injective f
  have hdegy : MvPolynomial.degreeOf (Fin.last n) (MvPolynomial.map ι f) =
      MvPolynomial.degreeOf (Fin.last n) f := by
    rw [← natDegree_finLastEquiv, hfinLast, hH.monic_y.natDegree_map, natDegree_finLastEquiv]
  have hev0 : evalZeroY (MvPolynomial.map ι f) = (evalZeroY f).map ι := by
    simp only [evalZeroY_eq_map_finLastEquiv, hfinLast, Polynomial.map_map]
    congr 1
    apply MvPolynomial.ringHom_ext <;> simp
  refine ⟨by rw [hdeg]; exact hH.one_le_totalDegree,
    by rw [hfinLast]; exact hH.monic_y.map _,
    by rw [hdegy, hdeg, hH.degreeOf_y_eq_totalDegree], ?_⟩
  rw [hev0, Polynomial.derivative_map]
  have h1 : ((evalZeroY f).map ι).natDegree = (evalZeroY f).natDegree :=
    Polynomial.natDegree_map_eq_of_injective ι.injective _
  have h2 : ((evalZeroY f).derivative.map ι).natDegree = (evalZeroY f).derivative.natDegree :=
    Polynomial.natDegree_map_eq_of_injective ι.injective _
  change Polynomial.resultant ((evalZeroY f).map ι) ((evalZeroY f).derivative.map ι)
    ((evalZeroY f).map ι).natDegree ((evalZeroY f).derivative.map ι).natDegree ≠ 0
  rw [h1, h2, Polynomial.resultant_map_map]
  exact (map_ne_zero_iff ι ι.injective).mpr hH.resultant_ne_zero

/-- Corollary 3.5 (`cor:goods`, `main.tex:365-374`): if $f \in \mathbb{F}[\mathbf{x}, y]$ has
degree $d \ge 1$ and $\mathrm{char}(\mathbb{F}) = 0$ or $> d$, then there exists a nonzero
polynomial $B \in \mathbb{F}[\mathbf{x}]$ of degree at most $d$ such that for every
$\mathbf{a} \in \mathbb{F}^n$ with $B(\mathbf{a}) \neq 0$, $s_{\mathbf{a}}(f) - t = c \cdot g$
for some $c \in \mathbb{F}^\times$ and a degree-$d$ polynomial $g \in \mathbb{F}(t)[\mathbf{x}, y]$
satisfying Hypothesis (H). -/
theorem cor_goods {F : Type*} [Field F] {n d : ℕ} {f : MvPolynomial (Fin (n + 1)) F}
    (hd : 1 ≤ d) (hdeg : f.totalDegree = d) (hchar : ringChar F = 0 ∨ d < ringChar F) :
    ∃ B : MvPolynomial (Fin n) F, B ≠ 0 ∧ B.totalDegree ≤ d ∧
      ∀ a : Fin n → F, MvPolynomial.eval a B ≠ 0 →
        ∃ (c : F) (g : MvPolynomial (Fin (n + 1)) (RatFunc F)),
          c ≠ 0 ∧ g.totalDegree = d ∧ SatisfiesHypH g ∧
          MvPolynomial.map (algebraMap F (RatFunc F)) (shearAut a f) -
              MvPolynomial.C RatFunc.X =
            MvPolynomial.C (algebraMap F (RatFunc F) c) * g := by
  have hf_ne : f ≠ 0 := by
    intro h0; simp [h0] at hdeg; omega
  obtain ⟨B, hBne, hBdeg, hB⟩ := lem_hypH_1 hf_ne hdeg
  refine ⟨B, hBne, hBdeg, fun a ha ↦ ?_⟩
  obtain ⟨hdegy, hcoeff⟩ := hB a ha
  set c : F := MvPolynomial.eval a B
  let gtilde : MvPolynomial (Fin (n + 1)) F := MvPolynomial.C c⁻¹ * shearAut a f
  have hgt_deg : gtilde.totalDegree = d := by
    apply le_antisymm
    · calc gtilde.totalDegree ≤ (MvPolynomial.C c⁻¹).totalDegree + (shearAut a f).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ = d := by rw [MvPolynomial.totalDegree_C, zero_add, totalDegree_shearAut, hdeg]
    · have hrec : shearAut a f = MvPolynomial.C c * gtilde := by
        simp only [gtilde, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul]
      calc d = (shearAut a f).totalDegree := by rw [totalDegree_shearAut, hdeg]
        _ ≤ (MvPolynomial.C c).totalDegree + gtilde.totalDegree := by
            rw [hrec]; exact MvPolynomial.totalDegree_mul _ _
        _ = gtilde.totalDegree := by rw [MvPolynomial.totalDegree_C, zero_add]
  have hgt_finLast : finLastEquiv F n gtilde =
      Polynomial.C (MvPolynomial.C c⁻¹) * finLastEquiv F n (shearAut a f) := by
    simp only [gtilde, map_mul, finLastEquiv_C]
  have hgt_degy : MvPolynomial.degreeOf (Fin.last n) gtilde = d := by
    rw [← natDegree_finLastEquiv, hgt_finLast]
    have hne_s : finLastEquiv F n (shearAut a f) ≠ 0 := by
      intro h0
      have h1 : (finLastEquiv F n (shearAut a f)).coeff d = 0 := by rw [h0]; simp
      rw [hcoeff] at h1
      exact ha (MvPolynomial.C_eq_zero.mp h1)
    have hnat : (Polynomial.C (MvPolynomial.C c⁻¹) *
        finLastEquiv F n (shearAut a f)).natDegree =
        (finLastEquiv F n (shearAut a f)).natDegree := by
      rw [Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr (MvPolynomial.C_ne_zero.mpr
        (inv_ne_zero ha))) hne_s, Polynomial.natDegree_C, zero_add]
    rw [hnat, natDegree_finLastEquiv, hdegy]
  have hgt_monic : (finLastEquiv F n gtilde).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_finLastEquiv, hgt_degy,
      hgt_finLast, Polynomial.coeff_C_mul, hcoeff, ← map_mul, inv_mul_cancel₀ ha, map_one]
  obtain ⟨hg_deg, hg_H⟩ := lem_hypH_2 hd hgt_deg hgt_monic hgt_degy hchar
    (neg_ne_zero.mpr (inv_ne_zero ha))
  refine ⟨c, _, ha, hg_deg, hg_H, ?_⟩
  rw [mul_add]
  have h1 : MvPolynomial.C (algebraMap F (RatFunc F) c) *
      MvPolynomial.map (algebraMap F (RatFunc F)) gtilde =
      MvPolynomial.map (algebraMap F (RatFunc F)) (shearAut a f) := by
    simp only [gtilde, map_mul, MvPolynomial.map_C]
    rw [← mul_assoc, ← map_mul, ← map_mul, mul_inv_cancel₀ ha, map_one, map_one, one_mul]
  have h2 : (MvPolynomial.C (algebraMap F (RatFunc F) c) : MvPolynomial (Fin (n + 1)) (RatFunc F)) *
      MvPolynomial.C (algebraMap F (RatFunc F) (-c⁻¹) * RatFunc.X) =
      -MvPolynomial.C RatFunc.X := by
    calc (MvPolynomial.C (algebraMap F (RatFunc F) c) : MvPolynomial (Fin (n + 1)) (RatFunc F)) *
          MvPolynomial.C (algebraMap F (RatFunc F) (-c⁻¹) * RatFunc.X)
        = MvPolynomial.C (algebraMap F (RatFunc F) (c * -c⁻¹) * RatFunc.X) := by
            rw [← map_mul, ← mul_assoc, ← map_mul]
      _ = MvPolynomial.C (-RatFunc.X) := by
            rw [mul_neg, mul_inv_cancel₀ ha, map_neg, map_one, neg_one_mul]
      _ = -MvPolynomial.C RatFunc.X := map_neg _ _
  rw [h1, h2, sub_eq_add_neg]

end Papers.arxiv_2402_11915
