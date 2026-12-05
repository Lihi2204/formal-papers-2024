module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Bernert, Tim Browning, Jared
   Duker Lichtman, Joni Teräväinen, "Bounds on the exceptional set in the $abc$ conjecture",
   arXiv:2410.12234, https://arxiv.org/abs/2410.12234. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Papers.arxiv_2410_12234.Defs

import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Anatomic Factorization, Dyadic Monomial Reduction, and Divisor Bounds

This module formalizes Section 2 (`\section{An anatomic reduction}`) and Proposition 1.1 of
Bernert, Browning, Lichtman, and Teräväinen (`arXiv:2410.12234`):

- Lemma 2.2: anatomic power factorization
  $n = n_0 \prod_{j=1}^d n_j^j$ with $d \ge 6$, pairwise coprime $n_1, \dots, n_d$,
  $n_0 \le n^{\varepsilon_0}$, and
  $n^{-\varepsilon_0} \prod_{j=1}^d n_j \le \mathrm{rad}(n) \le n^{\varepsilon_0}
  \prod_{j=1}^d n_j$.
- Proposition 2.1: reduction of $N_\lambda^*(X)$ to
  $B_d(a_0, b_0, c_0, \mathbf{A}, \mathbf{B}, \mathbf{C})$ over powers of two in $[1, X]$
  (incorporating the `README.md#formalization-notes` dyadic factor
  $2^{-(3d + 1 + \lambda)} X^\lambda$ and half-open
  dyadic intervals $[A_i, 2 A_i)$).
- Proposition 2.3: divisor-function bound
  $B_d \le C_\varepsilon X^\varepsilon \min(A B, A C, B C)$.
- Proposition 1.1: trivial bound
  $N_\lambda(X) \ll_{\lambda, \varepsilon} X^{2\lambda/3 + \varepsilon}$ for $\lambda > 0$.

## Main declarations

- `Papers.arxiv_2410_12234.anatomicDegree`,
  `Papers.arxiv_2410_12234.exists_anatomic_factorization`:
  Lemma 2.2.
- `Papers.arxiv_2410_12234.IsAdmissibleReductionParams`,
  `Papers.arxiv_2410_12234.exists_abcStarCount_le_monomialCount`:
  Proposition 2.1.
- `Papers.arxiv_2410_12234.monomialCount_le_min_prod`:
  Proposition 2.3.
- `Papers.arxiv_2410_12234.abcCount_trivial_bound`:
  Proposition 1.1.
-/

@[expose] public section

namespace Papers.arxiv_2410_12234

open UniqueFactorizationMonoid

/-! ### Lemma 2.2: Anatomic Factorization of Positive Integers -/

/-- Explicit degree $d(\varepsilon_0) = 6 \max(\lceil \varepsilon_0^{-2} \rceil_+, 1) \ge 6$ used
in Lemma 2.2. -/
noncomputable def anatomicDegree (ε₀ : ℝ) : ℕ :=
  6 * max ⌈ε₀⁻¹ ^ 2⌉₊ 1

/-- Definitional equality for `anatomicDegree`. -/
theorem anatomicDegree_def (ε₀ : ℝ) : anatomicDegree ε₀ = 6 * max ⌈ε₀⁻¹ ^ 2⌉₊ 1 :=
  rfl

/-- Lower bound `6 ≤ anatomicDegree ε₀`. -/
theorem six_le_anatomicDegree (ε₀ : ℝ) : 6 ≤ anatomicDegree ε₀ := by
  have : 1 ≤ max ⌈ε₀⁻¹ ^ 2⌉₊ 1 := le_max_right _ _
  rw [anatomicDegree_def]
  omega

private def exactPowPart (n j : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p ↦ n.factorization p = j), p

private lemma exactPowPart_pos (n j : ℕ) : 0 < exactPowPart n j :=
  Finset.prod_pos fun _ hp ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

private lemma prime_dvd_exactPowPart_iff {n j p : ℕ} (hp : p.Prime) :
    p ∣ exactPowPart n j ↔ p ∈ n.primeFactors ∧ n.factorization p = j := by
  rw [exactPowPart]
  constructor
  · intro hdvd
    rcases Prime.exists_mem_finset_dvd hp.prime hdvd with ⟨q, hq, hpq⟩
    have hq_prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    have heq : p = q := (Nat.dvd_prime hq_prime).mp hpq |>.resolve_left hp.ne_one
    subst heq
    exact Finset.mem_filter.mp hq
  · intro ⟨hmem, hfac⟩
    exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hmem, hfac⟩)

private lemma exactPowPart_coprime {n i j : ℕ} (hij : i ≠ j) :
    Nat.Coprime (exactPowPart n i) (exactPowPart n j) := by
  refine Nat.coprime_of_dvd' fun p hp hpi hpj ↦ ?_
  have hi := (prime_dvd_exactPowPart_iff hp).mp hpi
  have hj := (prime_dvd_exactPowPart_iff hp).mp hpj
  exact absurd (hi.2.symm.trans hj.2) hij

private lemma coprime_prod_right {a : ℕ} {ι : Type*} (s : Finset ι) {f : ι → ℕ}
    (h : ∀ i ∈ s, Nat.Coprime a (f i)) : Nat.Coprime a (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x s hxs ih =>
    rw [Finset.prod_insert hxs]
    exact (h x (Finset.mem_insert_self x s)).mul_right
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma prod_fin_eq_prod_Icc {M : Type*} [CommMonoid M] (d : ℕ) (g : ℕ → M) :
    (∏ i : Fin d, g (i.1 + 1)) = ∏ j ∈ Finset.Icc 1 d, g j := by
  refine Finset.prod_bij (fun (i : Fin d) _ ↦ i.1 + 1)
    (fun i _ ↦ Finset.mem_Icc.mpr ⟨by omega, i.2⟩)
    (fun i₁ _ i₂ _ h ↦ Fin.ext (by omega))
    (fun j hj ↦ ⟨⟨j - 1, by have := Finset.mem_Icc.mp hj; omega⟩, Finset.mem_univ _, by
      have := Finset.mem_Icc.mp hj; dsimp; omega⟩)
    (fun _ _ ↦ rfl)

private lemma biUnion_primeFactors_filter_eq {n M : ℕ} (hn : n ≠ 0)
    (hM : ∀ p ∈ n.primeFactors, n.factorization p ≤ M) :
    (Finset.Icc 1 M).biUnion
      (fun j ↦ n.primeFactors.filter (fun p ↦ n.factorization p = j)) = n.primeFactors := by
  classical
  ext p
  simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
  constructor
  · rintro ⟨_, _, hp, _⟩
    exact hp
  · intro hp
    have hpos : 1 ≤ n.factorization p :=
      Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hn
        (Nat.dvd_of_mem_primeFactors hp)
    exact ⟨n.factorization p, ⟨hpos, hM p hp⟩, hp, rfl⟩

private lemma prod_exactPowPart_pow_eq {n M : ℕ} (hn : n ≠ 0)
    (hM : ∀ p ∈ n.primeFactors, n.factorization p ≤ M) :
    ∏ j ∈ Finset.Icc 1 M, (exactPowPart n j) ^ j = n := by
  classical
  have h1 : ∏ j ∈ Finset.Icc 1 M, (exactPowPart n j) ^ j =
      ∏ j ∈ Finset.Icc 1 M,
        ∏ p ∈ n.primeFactors.filter (fun p ↦ n.factorization p = j), p ^ (n.factorization p) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [exactPowPart, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [(Finset.mem_filter.mp hp).2]
  rw [h1, ← Finset.prod_biUnion, biUnion_primeFactors_filter_eq hn hM]
  · exact (Nat.prod_primeFactors_pow_factorization hn).symm
  · intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun p hpi hpj ↦
      hij ((Finset.mem_filter.mp hpi).2.symm.trans (Finset.mem_filter.mp hpj).2)

private lemma prod_exactPowPart_eq_radical {n M : ℕ} (hn : n ≠ 0)
    (hM : ∀ p ∈ n.primeFactors, n.factorization p ≤ M) :
    ∏ j ∈ Finset.Icc 1 M, exactPowPart n j = radical n := by
  classical
  have h1 : ∏ j ∈ Finset.Icc 1 M, exactPowPart n j =
      ∏ j ∈ Finset.Icc 1 M,
        ∏ p ∈ n.primeFactors.filter (fun p ↦ n.factorization p = j), p := rfl
  rw [h1, ← Finset.prod_biUnion, biUnion_primeFactors_filter_eq hn hM,
    Nat.radical_eq_prod_primeFactors]
  intro i _ j _ hij
  exact Finset.disjoint_left.mpr fun p hpi hpj ↦
    hij ((Finset.mem_filter.mp hpi).2.symm.trans (Finset.mem_filter.mp hpj).2)

/-- **Lemma 2.2**: For any $\varepsilon_0 > 0$, with
$d = \mathrm{anatomicDegree}(\varepsilon_0) \ge 6$, every positive integer $n \ge 1$ admits a
factorization $n = n_0 \prod_{j=1}^d n_j^j$ with positive integers $n_0, n_1, \dots, n_d$ such
that $n_1, \dots, n_d$ are pairwise coprime, $n_0 \le n^{\varepsilon_0}$, and
$n^{-\varepsilon_0} \prod_{j=1}^d n_j \le \mathrm{rad}(n) \le \prod_{j=1}^d n_j \le
n^{\varepsilon_0} \prod_{j=1}^d n_j$. -/
theorem exists_anatomic_factorization {ε₀ : ℝ} (hε₀ : 0 < ε₀) {n : ℕ} (hn : 1 ≤ n) :
    let d := anatomicDegree ε₀
    ∃ (n₀ : ℕ) (n_vec : Fin d → ℕ),
      1 ≤ n₀ ∧ (∀ i : Fin d, 1 ≤ n_vec i) ∧
      Pairwise (fun i j : Fin d ↦ Nat.Coprime (n_vec i) (n_vec j)) ∧
      n = n₀ * ∏ i : Fin d, (n_vec i) ^ (i.1 + 1) ∧
      (n₀ : ℝ) ≤ (n : ℝ) ^ ε₀ ∧
      (n : ℝ) ^ (-ε₀) * (∏ i : Fin d, (n_vec i : ℝ)) ≤ ((radical n : ℕ) : ℝ) ∧
      ((radical n : ℕ) : ℝ) ≤ ∏ i : Fin d, (n_vec i : ℝ) ∧
      ((radical n : ℕ) : ℝ) ≤ (n : ℝ) ^ ε₀ * (∏ i : Fin d, (n_vec i : ℝ)) := by
  classical
  intro d
  have hd6 : 6 ≤ d := six_le_anatomicDegree ε₀
  have hn0 : n ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let k : ℕ := if 1 ≤ ε₀ then 1 else max ⌈ε₀⁻¹⌉₊ 1
  have hk_pos : 1 ≤ k := by
    dsimp [k]; split_ifs <;> [omega; exact le_max_right _ _]
  have hk_le_d : k ≤ d := by
    dsimp [k, d, anatomicDegree]
    split_ifs with h1
    · have : 1 ≤ max ⌈ε₀⁻¹ ^ 2⌉₊ 1 := le_max_right _ _
      omega
    · push Not at h1
      have hinv_gt1 : 1 < ε₀⁻¹ := one_lt_inv₀ hε₀ |>.mpr h1
      have hceil_le : ⌈ε₀⁻¹⌉₊ ≤ ⌈ε₀⁻¹ ^ 2⌉₊ := Nat.ceil_mono (by nlinarith)
      have hmax_le : max ⌈ε₀⁻¹⌉₊ 1 ≤ max ⌈ε₀⁻¹ ^ 2⌉₊ 1 := max_le_max hceil_le le_rfl
      omega
  have hk_div_d : (k : ℝ) / (d : ℝ) ≤ ε₀ := by
    have hd_r : (6 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd6
    by_cases h1 : 1 ≤ ε₀
    · have hk1 : k = 1 := by dsimp [k]; split_ifs; rfl
      rw [hk1, Nat.cast_one]
      exact (div_le_one_of_le₀ (by linarith) (by positivity)).trans h1
    · have hk_eq : k = ⌈ε₀⁻¹⌉₊ := by
        dsimp [k]
        split_ifs
        have hceil_ge1 : 1 ≤ ⌈ε₀⁻¹⌉₊ := Nat.one_le_ceil_iff.mpr (by positivity)
        exact max_eq_left hceil_ge1
      push Not at h1
      have hinv_gt1 : 1 < ε₀⁻¹ := one_lt_inv₀ hε₀ |>.mpr h1
      have hceil_le2 : (k : ℝ) ≤ 2 * ε₀⁻¹ := by
        rw [hk_eq]
        have := Nat.ceil_lt_add_one (by positivity : 0 ≤ ε₀⁻¹)
        linarith
      have hd_ge : 6 * (ε₀⁻¹ ^ 2) ≤ (d : ℝ) := by
        have h1' : ε₀⁻¹ ^ 2 ≤ (⌈ε₀⁻¹ ^ 2⌉₊ : ℝ) := Nat.le_ceil _
        have h2' : (⌈ε₀⁻¹ ^ 2⌉₊ : ℝ) ≤ ((max ⌈ε₀⁻¹ ^ 2⌉₊ 1 : ℕ) : ℝ) :=
          Nat.cast_le.mpr (le_max_left _ _)
        have h3' : (d : ℝ) = 6 * ((max ⌈ε₀⁻¹ ^ 2⌉₊ 1 : ℕ) : ℝ) := by
          dsimp [d, anatomicDegree]; push_cast; rfl
        linarith
      rw [div_le_iff₀ (by positivity)]
      have hmul1 : ε₀ * (6 * (ε₀⁻¹ ^ 2)) = 6 * ε₀⁻¹ := by field_simp [hε₀.ne']
      have hmul2 : 6 * ε₀⁻¹ ≤ ε₀ * (d : ℝ) := by
        rw [← hmul1]
        exact mul_le_mul_of_nonneg_left hd_ge hε₀.le
      linarith
  have hone_div_k_or_triv : 1 ≤ ε₀ ∨ (1 : ℝ) / (k : ℝ) ≤ ε₀ := by
    by_cases h1 : 1 ≤ ε₀
    · exact Or.inl h1
    · right
      have hk_ge : ε₀⁻¹ ≤ (k : ℝ) := by
        dsimp [k]
        split_ifs
        exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_left _ _))
      rw [div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hk_ge hε₀.le
      rwa [mul_inv_cancel₀ hε₀.ne'] at this
  let M : ℕ := max d n
  have hM_fac : ∀ p ∈ n.primeFactors, n.factorization p ≤ M := fun p hp ↦
    ((Nat.lt_pow_self (Nat.prime_of_mem_primeFactors hp).one_lt).le.trans
      (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p))).trans (le_max_right d n)
  let tailSet : Finset ℕ := Finset.Icc (d + 1) M
  let n₀ : ℕ := ∏ j ∈ tailSet, (exactPowPart n j) ^ (j % k)
  let n_vec : Fin d → ℕ := fun i ↦
    if i.1 + 1 = k then
      exactPowPart n (i.1 + 1) * ∏ j ∈ tailSet, (exactPowPart n j) ^ (j / k)
    else
      exactPowPart n (i.1 + 1)
  have hn₀_pos : 1 ≤ n₀ :=
    Finset.one_le_prod fun j _ ↦ Nat.one_le_pow _ _ (exactPowPart_pos n j)
  have hn_vec_pos : ∀ i : Fin d, 1 ≤ n_vec i := fun i ↦ by
    dsimp [n_vec]
    split_ifs
    · exact Nat.mul_pos (exactPowPart_pos n _)
        (Finset.one_le_prod fun j _ ↦ Nat.one_le_pow _ _ (exactPowPart_pos n j))
    · exact exactPowPart_pos n _
  have hcop_vec : Pairwise (fun i₁ i₂ : Fin d ↦ Nat.Coprime (n_vec i₁) (n_vec i₂)) := by
    intro i₁ i₂ hne
    have hidx_ne : i₁.1 + 1 ≠ i₂.1 + 1 := fun h ↦ hne (Fin.ext (by omega))
    have hcop_tail : ∀ r ≤ d,
        Nat.Coprime (exactPowPart n r) (∏ j ∈ tailSet, (exactPowPart n j) ^ (j / k)) :=
      fun r hr ↦ coprime_prod_right tailSet fun j hj ↦ by
        have := (Finset.mem_Icc.mp hj).1
        exact (exactPowPart_coprime (by omega)).pow_right _
    dsimp [n_vec]
    split_ifs with h1 h2 h2
    · exfalso; exact hidx_ne (h1.trans h2.symm)
    · exact (exactPowPart_coprime hidx_ne).mul_left (hcop_tail _ i₂.2).symm
    · exact (exactPowPart_coprime hidx_ne).mul_right (hcop_tail _ i₁.2)
    · exact exactPowPart_coprime hidx_ne
  let kFin : Fin d := ⟨k - 1, by omega⟩
  have hkFin_val : kFin.1 + 1 = k := by dsimp [kFin]; omega
  have hsplit_M : Finset.Icc 1 M = Finset.Icc 1 d ∪ tailSet := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union, tailSet]
    have : d ≤ M := le_max_left d n; omega
  have hdisj : Disjoint (Finset.Icc 1 d) tailSet :=
    Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
      have := (Finset.mem_Icc.mp hj1).2; have := (Finset.mem_Icc.mp hj2).1; omega
  have hfac_eq : n = n₀ * ∏ i : Fin d, (n_vec i) ^ (i.1 + 1) := by
    have hn_full := (prod_exactPowPart_pow_eq hn0 hM_fac).symm
    rw [hsplit_M, Finset.prod_union hdisj] at hn_full
    have hprod_fin : (∏ i : Fin d, (n_vec i) ^ (i.1 + 1)) =
        (∏ j ∈ Finset.Icc 1 d, (exactPowPart n j) ^ j) *
          ∏ j ∈ tailSet, (exactPowPart n j) ^ (k * (j / k)) := by
      have hfactor_i : ∀ i : Fin d, (n_vec i) ^ (i.1 + 1) =
          (exactPowPart n (i.1 + 1)) ^ (i.1 + 1) *
            (if i = kFin then ∏ j ∈ tailSet, (exactPowPart n j) ^ (k * (j / k)) else 1) := by
        intro i
        by_cases hik : i = kFin
        · subst hik
          simp only [n_vec, hkFin_val, ↓reduceIte, mul_pow, ← Finset.prod_pow]
          congr 1
          exact Finset.prod_congr rfl fun j _ ↦ by rw [← pow_mul, mul_comm]
        · have hval : i.1 + 1 ≠ k := fun h ↦ hik (Fin.ext (by dsimp [kFin]; omega))
          simp only [n_vec, hval, hik, ↓reduceIte, mul_one]
      rw [Finset.prod_congr rfl (fun i _ ↦ hfactor_i i), Finset.prod_mul_distrib]
      simp only [Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [prod_fin_eq_prod_Icc d (fun j ↦ (exactPowPart n j) ^ j)]
    rw [hprod_fin]
    have htail_comb : n₀ * ∏ j ∈ tailSet, (exactPowPart n j) ^ (k * (j / k)) =
        ∏ j ∈ tailSet, (exactPowPart n j) ^ j := by
      dsimp [n₀]
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ by rw [← pow_add, add_comm, Nat.div_add_mod]
    calc n = (∏ j ∈ Finset.Icc 1 d, exactPowPart n j ^ j) *
            ∏ j ∈ tailSet, exactPowPart n j ^ j := hn_full
      _ = (∏ j ∈ Finset.Icc 1 d, exactPowPart n j ^ j) *
            (n₀ * ∏ j ∈ tailSet, exactPowPart n j ^ (k * (j / k))) := by rw [htail_comb]
      _ = n₀ * ((∏ j ∈ Finset.Icc 1 d, exactPowPart n j ^ j) *
            ∏ j ∈ tailSet, exactPowPart n j ^ (k * (j / k))) := by ring
  have htail_pow_le_n : ∏ j ∈ tailSet, (exactPowPart n j) ^ j ≤ n := by
    have hsub : tailSet ⊆ Finset.Icc 1 M := fun j hj ↦
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega, (Finset.mem_Icc.mp hj).2⟩
    have hle := Finset.prod_le_prod_of_subset_of_one_le hsub
      (fun j _ _ ↦ Nat.one_le_pow j (exactPowPart n j) (exactPowPart_pos n j))
    exact hle.trans_eq (prod_exactPowPart_pow_eq hn0 hM_fac)
  have hn₀_le : (n₀ : ℝ) ≤ (n : ℝ) ^ ε₀ := by
    have hn₀_pow : n₀ ^ d ≤ n ^ k := by
      dsimp [n₀]
      rw [← Finset.prod_pow]
      have hstep : ∏ j ∈ tailSet, (exactPowPart n j ^ (j % k)) ^ d ≤
          ∏ j ∈ tailSet, (exactPowPart n j ^ j) ^ k := by
        refine Finset.prod_le_prod fun j hj ↦ ?_
        rw [← pow_mul, ← pow_mul]
        have hjd : d + 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hmod : j % k < k := Nat.mod_lt j hk_pos
        exact Nat.pow_le_pow_right (exactPowPart_pos n j) (by nlinarith)
      exact hstep.trans (by rw [Finset.prod_pow]; exact Nat.pow_le_pow_left htail_pow_le_n k)
    have hn₀_rpow_d : ((n₀ : ℝ) ^ (d : ℕ)) ≤ ((n : ℝ) ^ (k : ℕ)) := by exact_mod_cast hn₀_pow
    have hd_pos_r : (0 : ℝ) < d := by positivity
    calc (n₀ : ℝ)
        = (((n₀ : ℝ) ^ (d : ℕ)) ^ ((1 : ℝ) / (d : ℝ))) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
              mul_one_div_cancel hd_pos_r.ne', Real.rpow_one]
      _ ≤ (((n : ℝ) ^ (k : ℕ)) ^ ((1 : ℝ) / (d : ℝ))) :=
            Real.rpow_le_rpow (by positivity) hn₀_rpow_d (by positivity)
      _ = (n : ℝ) ^ ((k : ℝ) / (d : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div]
      _ ≤ (n : ℝ) ^ ε₀ := Real.rpow_le_rpow_of_exponent_le hn_ge1 hk_div_d
  have hrad_le_prod : ((radical n : ℕ) : ℝ) ≤ ∏ i : Fin d, (n_vec i : ℝ) := by
    have hrad_full := (prod_exactPowPart_eq_radical hn0 hM_fac).symm
    rw [hsplit_M, Finset.prod_union hdisj] at hrad_full
    have hprod_ge : (∏ j ∈ Finset.Icc 1 d, exactPowPart n j) *
        (∏ j ∈ tailSet, exactPowPart n j) ≤ ∏ i : Fin d, n_vec i := by
      have htail_le : ∏ j ∈ tailSet, exactPowPart n j ≤
          ∏ j ∈ tailSet, (exactPowPart n j) ^ (j / k) :=
        Finset.prod_le_prod fun j hj ↦ by
          have hjd : d + 1 ≤ j := (Finset.mem_Icc.mp hj).1
          have hdiv1 : 1 ≤ j / k := (Nat.le_div_iff_mul_le hk_pos).mpr (by omega)
          simpa using Nat.pow_le_pow_right (exactPowPart_pos n j) hdiv1
      have hprod_fin : (∏ i : Fin d, n_vec i) =
          (∏ j ∈ Finset.Icc 1 d, exactPowPart n j) *
            ∏ j ∈ tailSet, (exactPowPart n j) ^ (j / k) := by
        have hfactor_i : ∀ i : Fin d, n_vec i =
            exactPowPart n (i.1 + 1) *
              (if i = kFin then ∏ j ∈ tailSet, (exactPowPart n j) ^ (j / k) else 1) := by
          intro i
          by_cases hik : i = kFin
          · subst hik
            simp only [n_vec, hkFin_val, ↓reduceIte]
          · have hval : i.1 + 1 ≠ k := fun h ↦ hik (Fin.ext (by dsimp [kFin]; omega))
            simp only [n_vec, hval, hik, ↓reduceIte, mul_one]
        rw [Finset.prod_congr rfl (fun i _ ↦ hfactor_i i), Finset.prod_mul_distrib]
        simp only [Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [prod_fin_eq_prod_Icc d (fun j ↦ exactPowPart n j)]
      rw [hprod_fin]
      exact Nat.mul_le_mul_left _ htail_le
    rw [← Nat.cast_prod]
    exact_mod_cast hrad_full.le.trans hprod_ge
  have hrad_le_eps : ((radical n : ℕ) : ℝ) ≤ (n : ℝ) ^ ε₀ * (∏ i : Fin d, (n_vec i : ℝ)) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ε₀ := Real.one_le_rpow hn_ge1 hε₀.le
    calc ((radical n : ℕ) : ℝ) ≤ 1 * ∏ i : Fin d, (n_vec i : ℝ) := by simpa using hrad_le_prod
      _ ≤ (n : ℝ) ^ ε₀ * ∏ i : Fin d, (n_vec i : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
  have hrad_ge : (n : ℝ) ^ (-ε₀) * (∏ i : Fin d, (n_vec i : ℝ)) ≤ ((radical n : ℕ) : ℝ) := by
    have hnk_pow_le : (n_vec kFin) ^ k ≤ n := by
      have hdvd_prod : (n_vec kFin) ^ (kFin.1 + 1) ∣ ∏ i : Fin d, (n_vec i) ^ (i.1 + 1) :=
        Finset.dvd_prod_of_mem _ (Finset.mem_univ kFin)
      rw [hkFin_val] at hdvd_prod
      exact Nat.le_of_dvd hn (hfac_eq ▸ dvd_mul_of_dvd_right hdvd_prod n₀)
    have hnk_le_eps : (n_vec kFin : ℝ) ≤ (n : ℝ) ^ ε₀ := by
      rcases hone_div_k_or_triv with h1 | hk_inv
      · have hle_n : n_vec kFin ≤ n :=
          (Nat.le_self_pow (by omega : k ≠ 0) _).trans hnk_pow_le
        calc (n_vec kFin : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle_n
          _ = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (n : ℝ) ^ ε₀ := Real.rpow_le_rpow_of_exponent_le hn_ge1 h1
      · have hk_pos_r : (0 : ℝ) < k := by positivity
        have hpow_r : ((n_vec kFin : ℝ) ^ (k : ℕ)) ≤ (n : ℝ) := by exact_mod_cast hnk_pow_le
        calc (n_vec kFin : ℝ)
            = (((n_vec kFin : ℝ) ^ (k : ℕ)) ^ ((1 : ℝ) / (k : ℝ))) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
                  mul_one_div_cancel hk_pos_r.ne', Real.rpow_one]
          _ ≤ (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
                Real.rpow_le_rpow (by positivity) hpow_r (by positivity)
          _ ≤ (n : ℝ) ^ ε₀ := Real.rpow_le_rpow_of_exponent_le hn_ge1 hk_inv
    have herase_le_rad : (∏ i ∈ Finset.univ.erase kFin, n_vec i) ≤ radical n := by
      have heq_erase : ∏ i ∈ Finset.univ.erase kFin, n_vec i =
          ∏ i ∈ Finset.univ.erase kFin, exactPowPart n (i.1 + 1) :=
        Finset.prod_congr rfl fun i hi ↦ by
          have hne : i ≠ kFin := (Finset.mem_erase.mp hi).1
          have hval_ne : i.1 + 1 ≠ k := fun h ↦ hne (Fin.ext (by dsimp [kFin]; omega))
          simp only [n_vec, hval_ne, ↓reduceIte]
      rw [heq_erase, ← prod_exactPowPart_eq_radical hn0 hM_fac]
      let emb : Fin d ↪ ℕ := ⟨fun i ↦ i.1 + 1, fun i₁ i₂ h ↦ Fin.ext (by dsimp at h; omega)⟩
      have hmap_eq : ∏ i ∈ Finset.univ.erase kFin, exactPowPart n (i.1 + 1) =
          ∏ j ∈ (Finset.univ.erase kFin).map emb, exactPowPart n j :=
        (Finset.prod_map (Finset.univ.erase kFin) emb (fun j ↦ exactPowPart n j)).symm
      rw [hmap_eq]
      refine Finset.prod_le_prod_of_subset_of_one_le ?_ (fun j _ _ ↦ exactPowPart_pos n j)
      intro j hj
      rcases Finset.mem_map.mp hj with ⟨i, _, rfl⟩
      have hdM : d ≤ M := le_max_left d n
      have hi2 := i.2
      change i.1 + 1 ∈ Finset.Icc 1 M
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hprod_split : (∏ i : Fin d, (n_vec i : ℝ)) =
        (n_vec kFin : ℝ) * ∏ i ∈ Finset.univ.erase kFin, (n_vec i : ℝ) :=
      (Finset.mul_prod_erase Finset.univ (fun i : Fin d ↦ (n_vec i : ℝ))
        (Finset.mem_univ kFin)).symm
    have hprod_le : (∏ i : Fin d, (n_vec i : ℝ)) ≤ (n : ℝ) ^ ε₀ * ((radical n : ℕ) : ℝ) := by
      rw [hprod_split, ← Nat.cast_prod]
      exact mul_le_mul hnk_le_eps (by exact_mod_cast herase_le_rad) (by positivity) (by positivity)
    calc (n : ℝ) ^ (-ε₀) * (∏ i : Fin d, (n_vec i : ℝ))
        ≤ (n : ℝ) ^ (-ε₀) * ((n : ℝ) ^ ε₀ * ((radical n : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = ((n : ℝ) ^ (-ε₀) * (n : ℝ) ^ ε₀) * ((radical n : ℕ) : ℝ) := by ring
      _ = ((radical n : ℕ) : ℝ) := by
          rw [← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero, one_mul]
  exact ⟨n₀, n_vec, hn₀_pos, hn_vec_pos, hcop_vec, hfac_eq, hn₀_le, hrad_ge,
    hrad_le_prod, hrad_le_eps⟩

/-! ### Proposition 2.1: Reduction of $N_\lambda^*(X)$ to $B_d$ -/

/-- Admissibility predicate for the parameters $(a_0, b_0, c_0, \mathbf{A}, \mathbf{B}, \mathbf{C})$
in Proposition 2.1, incorporating the `README.md#formalization-notes`
dyadic factor
$2^{-(3d + 1 + \lambda)} X^\lambda$ on the lower bound for $\prod_{j=1}^d A_j B_j C_j$ and
half-open dyadic intervals $[A_i, 2 A_i)$. -/
structure IsAdmissibleReductionParams (d : ℕ) (lam ε₀ X : ℝ)
    (a₀ b₀ c₀ : ℕ) (A B C : Fin d → ℕ) : Prop where
  a₀_pos : 1 ≤ a₀
  b₀_pos : 1 ≤ b₀
  c₀_pos : 1 ≤ c₀
  a₀_le : (a₀ : ℝ) ≤ X ^ ε₀
  b₀_le : (b₀ : ℝ) ≤ X ^ ε₀
  c₀_le : (c₀ : ℝ) ≤ X ^ ε₀
  coprime_ab : Nat.Coprime a₀ b₀
  coprime_ac : Nat.Coprime a₀ c₀
  coprime_bc : Nat.Coprime b₀ c₀
  pow2_A : ∀ i, IsPowerOfTwo (A i)
  pow2_B : ∀ i, IsPowerOfTwo (B i)
  pow2_C : ∀ i, IsPowerOfTwo (C i)
  A_bounds : ∀ i, 1 ≤ A i ∧ (A i : ℝ) ≤ X
  B_bounds : ∀ i, 1 ≤ B i ∧ (B i : ℝ) ≤ X
  C_bounds : ∀ i, 1 ≤ C i ∧ (C i : ℝ) ≤ X
  prod_ABC_low : (2 : ℝ) ^ (-(3 * (d : ℝ) + 1 + lam)) * X ^ lam ≤
    ∏ i : Fin d, ((A i : ℝ) * B i * C i)
  prod_ABC_high : (∏ i : Fin d, ((A i : ℝ) * B i * C i)) ≤ X ^ (lam + 3 * ε₀ / 4)
  prod_A_pow : (∏ i : Fin d, (A i : ℝ) ^ (i.1 + 1)) ≤ X
  prod_B_pow : (∏ i : Fin d, (B i : ℝ) ^ (i.1 + 1)) ≤ X
  prod_C_pow_low : X ^ (1 - ε₀ / 2) ≤ ∏ i : Fin d, (C i : ℝ) ^ (i.1 + 1)
  prod_C_pow_high : (∏ i : Fin d, (C i : ℝ) ^ (i.1 + 1)) ≤ X

private lemma eventually_log_pow_le_rpow {k : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ∃ X₀ ≥ (2 : ℝ), ∀ X ≥ X₀, (Real.log X / Real.log 2 + 2) ^ k ≤ X ^ δ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hk : k = 0
  · subst hk
    refine ⟨2, le_rfl, fun X hX ↦ ?_⟩
    simp only [pow_zero]
    exact Real.one_le_rpow (by linarith) hδ.le
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    have htend := isLittleO_log_rpow_atTop (div_pos hδ hk_pos)
    rw [Asymptotics.isLittleO_iff] at htend
    have hev := htend (c := Real.log 2 / 2) (by positivity)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨X₁, hX₁⟩ := hev
    let X₀ : ℝ := max 2 (max X₁ ((4 : ℝ) ^ ((k : ℝ) / δ)))
    refine ⟨X₀, le_max_left _ _, fun X hX ↦ ?_⟩
    have hX_ge2 : 2 ≤ X := (le_max_left _ _).trans hX
    have hX_ge1 : 1 ≤ X := by linarith
    have hX_geX1 : X₁ ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
    have hX_ge4 : (4 : ℝ) ^ ((k : ℝ) / δ) ≤ X :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hX
    have hlog_bound := hX₁ X hX_geX1
    rw [Real.norm_of_nonneg (Real.log_nonneg hX_ge1),
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)] at hlog_bound
    have hterm1 : Real.log X / Real.log 2 ≤ (1 / 2) * X ^ (δ / k) := by
      rw [div_le_iff₀ hlog2]; linarith
    have hterm2 : (2 : ℝ) ≤ (1 / 2) * X ^ (δ / k) := by
      have h4 : (4 : ℝ) ≤ X ^ (δ / k) := by
        calc (4 : ℝ)
            = ((4 : ℝ) ^ ((k : ℝ) / δ)) ^ (δ / k) := by
                rw [← Real.rpow_mul (by norm_num),
                  show (k : ℝ) / δ * (δ / (k : ℝ)) = 1 by field_simp [hk_pos.ne', hδ.ne'],
                  Real.rpow_one]
          _ ≤ X ^ (δ / k) := Real.rpow_le_rpow (by positivity) hX_ge4 (by positivity)
      linarith
    have hbase : Real.log X / Real.log 2 + 2 ≤ X ^ (δ / k) := by linarith
    have hbase_nn : 0 ≤ Real.log X / Real.log 2 + 2 := by
      linarith [div_nonneg (Real.log_nonneg hX_ge1) hlog2.le]
    calc (Real.log X / Real.log 2 + 2) ^ k
        ≤ (X ^ (δ / k)) ^ k := pow_le_pow_left₀ hbase_nn hbase k
      _ = X ^ δ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            div_mul_cancel₀ _ hk_pos.ne']

/-- **Proposition 2.1**: For any $\varepsilon_0 > 0$, letting
$d = \mathrm{anatomicDegree}(\varepsilon_0 / 4) \ge 6$, there exist $X_0 \ge 2$ and $C > 0$
depending only on $\varepsilon_0$ such that for all $\lambda \ge 0$ and all $X \ge X_0$, either
$N_\lambda^*(X) = 0$ or there exist admissible parameters
$(a_0, b_0, c_0, \mathbf{A}, \mathbf{B}, \mathbf{C})$ satisfying
`IsAdmissibleReductionParams d lam ε₀ X a₀ b₀ c₀ A B C` with
$N_\lambda^*(X) \le C X^{\varepsilon_0} B_d(a_0, b_0, c_0, \mathbf{A}, \mathbf{B}, \mathbf{C})$. -/
theorem exists_abcStarCount_le_monomialCount {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    let d := anatomicDegree (ε₀ / 4)
    ∃ X₀ ≥ (2 : ℝ), ∃ C_red > (0 : ℝ), ∀ (lam X : ℝ), 0 ≤ lam → X₀ ≤ X →
      abcStarCount lam X = 0 ∨
      ∃ (a₀ b₀ c₀ : ℕ) (A B C : Fin d → ℕ),
        IsAdmissibleReductionParams d lam ε₀ X a₀ b₀ c₀ A B C ∧
        (abcStarCount lam X : ℝ) ≤ C_red * X ^ ε₀ * (monomialCount d a₀ b₀ c₀ A B C : ℝ) := by
  classical
  have hε4 : 0 < ε₀ / 4 := by positivity
  set d := anatomicDegree (ε₀ / 4)
  obtain ⟨X_log, hX_log2, hX_log⟩ := eventually_log_pow_le_rpow (k := 3 * d) hε4
  let K_c : ℝ := (2 : ℝ) ^ (d * (d + 1) + 1)
  let X_c : ℝ := K_c ^ (4 / ε₀)
  let X₀ : ℝ := max X_log X_c
  have hX₀_ge2 : 2 ≤ X₀ := hX_log2.trans (le_max_left _ _)
  refine ⟨X₀, hX₀_ge2, 1, zero_lt_one, fun lam X hlam hX ↦ ?_⟩
  by_cases hempty : abcStarCount lam X = 0
  · exact Or.inl hempty
  · right
    have hX_ge2 : 2 ≤ X := hX₀_ge2.trans hX
    have hX_ge1 : 1 ≤ X := by linarith
    have hX_pos : 0 < X := by positivity
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    let S₀ : Finset ℕ := Finset.Icc 1 ⌊X ^ (ε₀ / 4)⌋₊
    let E_exp : Finset ℕ := Finset.range (⌊Real.log X / Real.log 2⌋₊ + 1)
    let S_dyad : Finset ℕ := E_exp.image (fun k ↦ 2 ^ k)
    let ParamType := ℕ × ℕ × ℕ × (Fin d → ℕ) × (Fin d → ℕ) × (Fin d → ℕ)
    let allParams : Finset ParamType :=
      S₀ ×ˢ (S₀ ×ˢ (S₀ ×ˢ
        ((Fintype.piFinset fun _ : Fin d ↦ S_dyad) ×ˢ
          ((Fintype.piFinset fun _ : Fin d ↦ S_dyad) ×ˢ
            (Fintype.piFinset fun _ : Fin d ↦ S_dyad)))))
    let admParams : Finset ParamType := allParams.filter fun P ↦
      IsAdmissibleReductionParams d lam ε₀ X P.1 P.2.1 P.2.2.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2
    have hpointwise : ∀ t ∈ abcStarFinset lam X, ∃ P ∈ admParams,
        ∃ sol ∈ monomialFinset d P.1 P.2.1 P.2.2.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2,
          t = (P.1 * ∏ i : Fin d, (sol.1 i) ^ (i.1 + 1),
               P.2.1 * ∏ i : Fin d, (sol.2.1 i) ^ (i.1 + 1),
               P.2.2.1 * ∏ i : Fin d, (sol.2.2 i) ^ (i.1 + 1)) := by
      intro t ht
      rw [mem_abcStarFinset_iff, mem_abcTripleFinset_iff] at ht
      rcases ht with ⟨⟨ha1, haX, hb1, hbX, hc1, hcX, hadd, hgcd, hrad_lt⟩, hc_half, hrad_ge⟩
      set a := t.1; set b := t.2.1; set c := t.2.2
      obtain ⟨a₀, av, ha₀_pos, hav_pos, _, ha_eq, ha₀_le, ha_rad_ge, ha_rad_le, _⟩ :=
        exists_anatomic_factorization hε4 ha1
      obtain ⟨b₀, bv, hb₀_pos, hbv_pos, _, hb_eq, hb₀_le, hb_rad_ge, hb_rad_le, _⟩ :=
        exists_anatomic_factorization hε4 hb1
      obtain ⟨c₀, cv, hc₀_pos, hcv_pos, _, hc_eq, hc₀_le, hc_rad_ge, hc_rad_le, _⟩ :=
        exists_anatomic_factorization hε4 hc1
      have hcop_ab : Nat.Coprime a b := Nat.coprime_of_dvd' fun p _ hpa hpb ↦ by
        have hp_gcd : p ∣ Nat.gcd a (Nat.gcd b c) :=
          Nat.dvd_gcd hpa (Nat.dvd_gcd hpb (hadd ▸ dvd_add hpa hpb))
        rw [hgcd] at hp_gcd; exact Nat.dvd_one.mp hp_gcd ▸ dvd_rfl
      have hcop_ac : Nat.Coprime a c := Nat.coprime_of_dvd' fun p _ hpa hpc ↦ by
        have hp_gcd : p ∣ Nat.gcd a (Nat.gcd b c) :=
          Nat.dvd_gcd hpa (Nat.dvd_gcd ((Nat.dvd_add_right hpa).mp (hadd.symm ▸ hpc)) hpc)
        rw [hgcd] at hp_gcd; exact Nat.dvd_one.mp hp_gcd ▸ dvd_rfl
      have hcop_bc : Nat.Coprime b c := Nat.coprime_of_dvd' fun p _ hpb hpc ↦ by
        have hp_gcd : p ∣ Nat.gcd a (Nat.gcd b c) :=
          Nat.dvd_gcd ((Nat.dvd_add_left hpb).mp (hadd.symm ▸ hpc)) (Nat.dvd_gcd hpb hpc)
        rw [hgcd] at hp_gcd; exact Nat.dvd_one.mp hp_gcd ▸ dvd_rfl
      have hdvd_full : ∀ (n₀ : ℕ) (nv : Fin d → ℕ),
          (n₀ * ∏ i : Fin d, nv i) ∣ (n₀ * ∏ i : Fin d, (nv i) ^ (i.1 + 1)) :=
        fun n₀ nv ↦ mul_dvd_mul_left n₀
          (Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ dvd_pow_self (nv i) (by omega))
      have hcop_mon : Nat.gcd (a₀ * ∏ i : Fin d, av i)
          (Nat.gcd (b₀ * ∏ i : Fin d, bv i) (c₀ * ∏ i : Fin d, cv i)) = 1 :=
        Nat.eq_one_of_dvd_coprimes
          (hcop_ab.coprime_dvd_left (ha_eq ▸ hdvd_full a₀ av)
            |>.coprime_dvd_right (hb_eq ▸ hdvd_full b₀ bv))
          (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
      let A : Fin d → ℕ := fun i ↦ 2 ^ Nat.log 2 (av i)
      let B : Fin d → ℕ := fun i ↦ 2 ^ Nat.log 2 (bv i)
      let C : Fin d → ℕ := fun i ↦ 2 ^ Nat.log 2 (cv i)
      have hA_dyad := fun i ↦ mem_dyadicBox_two_pow_log (hav_pos i)
      have hB_dyad := fun i ↦ mem_dyadicBox_two_pow_log (hbv_pos i)
      have hC_dyad := fun i ↦ mem_dyadicBox_two_pow_log (hcv_pos i)
      have hprod_pow_le : ∀ {n n₀ : ℕ} {nv V : Fin d → ℕ}, 1 ≤ n₀ →
          n = n₀ * ∏ i : Fin d, (nv i) ^ (i.1 + 1) → (∀ i, V i ≤ nv i) →
          ∏ i : Fin d, (V i) ^ (i.1 + 1) ≤ n := by
        intro n n₀ nv V hn₀ hne hV
        exact (Finset.prod_le_prod fun i _ ↦ Nat.pow_le_pow_left (hV i) _).trans
          ((Nat.le_mul_of_pos_left _ hn₀).trans_eq hne.symm)
      have hprod_A_pow_nat := hprod_pow_le ha₀_pos ha_eq (fun i ↦ (hA_dyad i).2.2.2)
      have hprod_B_pow_nat := hprod_pow_le hb₀_pos hb_eq (fun i ↦ (hB_dyad i).2.2.2)
      have hprod_C_pow_nat := hprod_pow_le hc₀_pos hc_eq (fun i ↦ (hC_dyad i).2.2.2)
      have hcoord_le_X : ∀ {n : ℕ} {V : Fin d → ℕ}, (n : ℝ) ≤ X → (∀ i, 1 ≤ V i) →
          ∏ j : Fin d, (V j) ^ (j.1 + 1) ≤ n → ∀ i, (V i : ℝ) ≤ X := by
        intro n V hnX hV1 hprod i
        have h1 : V i ≤ (V i) ^ (i.1 + 1) := Nat.le_self_pow (by omega) _
        have h2 : (V i) ^ (i.1 + 1) ≤ ∏ j : Fin d, (V j) ^ (j.1 + 1) :=
          Nat.le_of_dvd (Finset.prod_pos fun j _ ↦ pow_pos (hV1 j) _)
            (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
        exact (by exact_mod_cast (h1.trans h2).trans hprod : (V i : ℝ) ≤ n).trans hnX
      have hA_le_X := hcoord_le_X haX (fun i ↦ (hA_dyad i).2.2.1) hprod_A_pow_nat
      have hB_le_X := hcoord_le_X hbX (fun i ↦ (hB_dyad i).2.2.1) hprod_B_pow_nat
      have hC_le_X := hcoord_le_X hcX (fun i ↦ (hC_dyad i).2.2.1) hprod_C_pow_nat
      have hrad_mul : radical (a * b * c) = radical a * radical b * radical c := by
        have hcop_rad : ∀ {x y : ℕ}, x ≠ 0 → y ≠ 0 → Nat.Coprime x y →
            radical (x * y) = radical x * radical y := by
          intro x y _ _ hxy
          rw [Nat.radical_eq_prod_primeFactors, Nat.radical_eq_prod_primeFactors,
            Nat.radical_eq_prod_primeFactors, hxy.primeFactors_mul,
            Finset.prod_union hxy.disjoint_primeFactors]
        rw [hcop_rad (by positivity) (by omega) (hcop_ac.mul_left hcop_bc),
          hcop_rad (by omega) (by omega) hcop_ab]
      have hprod_ABC_low : (2 : ℝ) ^ (-(3 * (d : ℝ) + 1 + lam)) * X ^ lam ≤
          ∏ i : Fin d, ((A i : ℝ) * B i * C i) := by
        have hprod_abc_v : (∏ i : Fin d, (av i : ℝ)) * (∏ i : Fin d, (bv i : ℝ)) *
            (∏ i : Fin d, (cv i : ℝ)) ≤
            (8 : ℝ) ^ d * ∏ i : Fin d, ((A i : ℝ) * B i * C i) := by
          have h1 : (∏ i : Fin d, (av i : ℝ)) * (∏ i : Fin d, (bv i : ℝ)) *
              (∏ i : Fin d, (cv i : ℝ)) = ∏ i : Fin d, ((av i : ℝ) * bv i * cv i) := by
            rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          have h2 : (∏ i : Fin d, (8 * ((A i : ℝ) * B i * C i))) =
              (8 : ℝ) ^ d * ∏ i : Fin d, ((A i : ℝ) * B i * C i) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [h1, ← h2]
          refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) ?_
          intro i _
          have hAi : (av i : ℝ) ≤ 2 * (A i : ℝ) := by
            exact_mod_cast (mem_dyadicBox_iff.mp (hA_dyad i).1).2.le
          have hBi : (bv i : ℝ) ≤ 2 * (B i : ℝ) := by
            exact_mod_cast (mem_dyadicBox_iff.mp (hB_dyad i).1).2.le
          have hCi : (cv i : ℝ) ≤ 2 * (C i : ℝ) := by
            exact_mod_cast (mem_dyadicBox_iff.mp (hC_dyad i).1).2.le
          calc (av i : ℝ) * bv i * cv i
              ≤ (2 * (A i : ℝ)) * (2 * (B i : ℝ)) * (2 * (C i : ℝ)) :=
                mul_le_mul (mul_le_mul hAi hBi (by positivity) (by positivity))
                  hCi (by positivity) (by positivity)
            _ = 8 * ((A i : ℝ) * B i * C i) := by ring
        have hrad_le_v : ((radical (a * b * c) : ℕ) : ℝ) ≤
            (∏ i : Fin d, (av i : ℝ)) * (∏ i : Fin d, (bv i : ℝ)) *
              (∏ i : Fin d, (cv i : ℝ)) := by
          rw [hrad_mul]; push_cast
          exact mul_le_mul (mul_le_mul ha_rad_le hb_rad_le (by positivity) (by positivity))
            hc_rad_le (by positivity) (by positivity)
        have hrad_low_X : (X / 2) ^ lam / 2 ≤ ((radical (a * b * c) : ℕ) : ℝ) :=
          (div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity) hc_half hlam)
            (by norm_num)).trans hrad_ge
        have h8 : (8 : ℝ) ^ d = (2 : ℝ) ^ (3 * (d : ℝ)) := by
          have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
          rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        have hexp_id : (2 : ℝ) ^ (-(3 * (d : ℝ) + 1 + lam)) * X ^ lam * (8 : ℝ) ^ d =
            (X / 2) ^ lam / 2 := by
          rw [h8, Real.div_rpow (by positivity) (by norm_num)]
          have hpow_comb : (2 : ℝ) ^ (-(3 * (d : ℝ) + 1 + lam)) * (2 : ℝ) ^ (3 * (d : ℝ)) =
              (2 : ℝ) ^ (-lam) / 2 := by
            rw [← Real.rpow_add (by norm_num),
              show -(3 * (d : ℝ) + 1 + lam) + 3 * (d : ℝ) = -lam + (-1 : ℝ) by ring,
              Real.rpow_add (by norm_num), Real.rpow_neg_one, div_eq_mul_inv]
          calc (2 : ℝ) ^ (-(3 * (d : ℝ) + 1 + lam)) * X ^ lam * (2 : ℝ) ^ (3 * (d : ℝ))
              = ((2 : ℝ) ^ (-(3 * (d : ℝ) + 1 + lam)) * (2 : ℝ) ^ (3 * (d : ℝ))) * X ^ lam := by
                  ring
            _ = ((2 : ℝ) ^ (-lam) / 2) * X ^ lam := by rw [hpow_comb]
            _ = X ^ lam / (2 : ℝ) ^ lam / 2 := by
                  rw [Real.rpow_neg (by norm_num)]
                  ring
        have hcomb : (2 : ℝ) ^ (-(3 * (d : ℝ) + 1 + lam)) * X ^ lam * (8 : ℝ) ^ d ≤
            (8 : ℝ) ^ d * ∏ i : Fin d, ((A i : ℝ) * B i * C i) :=
          hexp_id.le.trans (hrad_low_X.trans (hrad_le_v.trans hprod_abc_v))
        exact le_of_mul_le_mul_left (by linarith) (by positivity : (0 : ℝ) < (8 : ℝ) ^ d)
      have hprod_ABC_high : (∏ i : Fin d, ((A i : ℝ) * B i * C i)) ≤ X ^ (lam + 3 * ε₀ / 4) := by
        have hle_v : (∏ i : Fin d, ((A i : ℝ) * B i * C i)) ≤
            (∏ i : Fin d, (av i : ℝ)) * (∏ i : Fin d, (bv i : ℝ)) *
              (∏ i : Fin d, (cv i : ℝ)) := by
          rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) ?_
          intro i _
          have hAi : (A i : ℝ) ≤ av i := by exact_mod_cast (hA_dyad i).2.2.2
          have hBi : (B i : ℝ) ≤ bv i := by exact_mod_cast (hB_dyad i).2.2.2
          have hCi : (C i : ℝ) ≤ cv i := by exact_mod_cast (hC_dyad i).2.2.2
          exact mul_le_mul (mul_le_mul hAi hBi (by positivity) (by positivity))
            hCi (by positivity) (by positivity)
        have hv_rad : ∀ {n : ℕ} {nv : Fin d → ℕ}, 1 ≤ n → (n : ℝ) ≤ X →
            (n : ℝ) ^ (-(ε₀ / 4)) * (∏ i : Fin d, (nv i : ℝ)) ≤ ((radical n : ℕ) : ℝ) →
            (∏ i : Fin d, (nv i : ℝ)) ≤ X ^ (ε₀ / 4) * ((radical n : ℕ) : ℝ) := by
          intro n nv _ hnX hrg
          have hn_pos' : (0 : ℝ) < n := by positivity
          have h1 : (∏ i : Fin d, (nv i : ℝ)) ≤ (n : ℝ) ^ (ε₀ / 4) * ((radical n : ℕ) : ℝ) := by
            have := mul_le_mul_of_nonneg_left hrg (by positivity : 0 ≤ (n : ℝ) ^ (ε₀ / 4))
            rwa [← mul_assoc, ← Real.rpow_add hn_pos', add_neg_cancel,
              Real.rpow_zero, one_mul] at this
          exact h1.trans (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (by positivity) hnX hε4.le) (by positivity))
        have hrad_lt_X : ((radical (a * b * c) : ℕ) : ℝ) ≤ X ^ lam :=
          hrad_lt.le.trans (Real.rpow_le_rpow (by positivity) hcX hlam)
        calc (∏ i : Fin d, ((A i : ℝ) * B i * C i))
            ≤ (X ^ (ε₀ / 4) * ((radical a : ℕ) : ℝ)) *
                (X ^ (ε₀ / 4) * ((radical b : ℕ) : ℝ)) *
                (X ^ (ε₀ / 4) * ((radical c : ℕ) : ℝ)) :=
              hle_v.trans (mul_le_mul (mul_le_mul (hv_rad ha1 haX ha_rad_ge)
                (hv_rad hb1 hbX hb_rad_ge) (by positivity) (by positivity))
                (hv_rad hc1 hcX hc_rad_ge) (by positivity) (by positivity))
          _ = (X ^ (ε₀ / 4) * X ^ (ε₀ / 4) * X ^ (ε₀ / 4)) *
                ((radical (a * b * c) : ℕ) : ℝ) := by rw [hrad_mul]; push_cast; ring
          _ ≤ (X ^ (ε₀ / 4) * X ^ (ε₀ / 4) * X ^ (ε₀ / 4)) * X ^ lam :=
              mul_le_mul_of_nonneg_left hrad_lt_X (by positivity)
          _ = X ^ (lam + 3 * ε₀ / 4) := by
              rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]; ring_nf
      have hprod_C_pow_low : X ^ (1 - ε₀ / 2) ≤ ∏ i : Fin d, (C i : ℝ) ^ (i.1 + 1) := by
        have hcv_le_2C : ∏ i : Fin d, (cv i : ℝ) ^ (i.1 + 1) ≤
            (2 : ℝ) ^ (d * (d + 1)) * ∏ i : Fin d, (C i : ℝ) ^ (i.1 + 1) := by
          have hsum_le : ∑ i : Fin d, (i.1 + 1) ≤ d * (d + 1) :=
            (Finset.sum_le_sum fun i _ ↦ (by omega : i.1 + 1 ≤ d + 1)).trans_eq (by simp)
          calc ∏ i : Fin d, (cv i : ℝ) ^ (i.1 + 1)
              ≤ ∏ i : Fin d, (2 * (C i : ℝ)) ^ (i.1 + 1) := by
                refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) ?_
                intro i _
                exact pow_le_pow_left₀ (by positivity)
                  (by exact_mod_cast (mem_dyadicBox_iff.mp (hC_dyad i).1).2.le) _
            _ = (2 : ℝ) ^ (∑ i : Fin d, (i.1 + 1)) * ∏ i : Fin d, (C i : ℝ) ^ (i.1 + 1) := by
                rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
                exact Finset.prod_congr rfl fun i _ ↦ mul_pow _ _ _
            _ ≤ (2 : ℝ) ^ (d * (d + 1)) * ∏ i : Fin d, (C i : ℝ) ^ (i.1 + 1) :=
                mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hsum_le) (by positivity)
        have hc₀_le_X4 : (c₀ : ℝ) ≤ X ^ (ε₀ / 4) :=
          hc₀_le.trans (Real.rpow_le_rpow (by positivity) hcX hε4.le)
        have hc_eq_r : (c : ℝ) = (c₀ : ℝ) * ∏ i : Fin d, (cv i : ℝ) ^ (i.1 + 1) := by
          exact_mod_cast hc_eq
        have hK_c_le : K_c ≤ X ^ (ε₀ / 4) := by
          calc K_c = (K_c ^ (4 / ε₀)) ^ (ε₀ / 4) := by
                rw [← Real.rpow_mul (by positivity),
                  show 4 / ε₀ * (ε₀ / 4) = 1 by field_simp [hε₀.ne'], Real.rpow_one]
            _ ≤ X ^ (ε₀ / 4) :=
                Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hX) hε4.le
        have hX_le_prod2 : X ≤ X ^ (ε₀ / 2) * ∏ i : Fin d, (C i : ℝ) ^ (i.1 + 1) := by
          have hK_eq : K_c = 2 * (2 : ℝ) ^ (d * (d + 1)) := by dsimp [K_c]; rw [pow_succ']
          calc X ≤ 2 * (c : ℝ) := by linarith
            _ = 2 * ((c₀ : ℝ) * ∏ i : Fin d, (cv i : ℝ) ^ (i.1 + 1)) := by rw [hc_eq_r]
            _ ≤ 2 * (X ^ (ε₀ / 4) * ((2 : ℝ) ^ (d * (d + 1)) *
                  ∏ i : Fin d, (C i : ℝ) ^ (i.1 + 1))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul hc₀_le_X4 hcv_le_2C (by positivity) (by positivity)) (by norm_num)
            _ = K_c * X ^ (ε₀ / 4) * ∏ i : Fin d, (C i : ℝ) ^ (i.1 + 1) := by rw [hK_eq]; ring
            _ ≤ (X ^ (ε₀ / 4) * X ^ (ε₀ / 4)) * ∏ i : Fin d, (C i : ℝ) ^ (i.1 + 1) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hK_c_le (by positivity)) (by positivity)
            _ = X ^ (ε₀ / 2) * ∏ i : Fin d, (C i : ℝ) ^ (i.1 + 1) := by
                rw [← Real.rpow_add hX_pos]; ring_nf
        calc X ^ (1 - ε₀ / 2)
            = X ^ ((1 : ℝ) + -(ε₀ / 2)) := by ring_nf
          _ = X * X ^ (-(ε₀ / 2)) := by rw [Real.rpow_add hX_pos, Real.rpow_one]
          _ ≤ (X ^ (ε₀ / 2) * ∏ i : Fin d, (C i : ℝ) ^ (i.1 + 1)) * X ^ (-(ε₀ / 2)) :=
                mul_le_mul_of_nonneg_right hX_le_prod2 (by positivity)
          _ = (X ^ (ε₀ / 2) * X ^ (-(ε₀ / 2))) * ∏ i : Fin d, (C i : ℝ) ^ (i.1 + 1) := by ring
          _ = ∏ i : Fin d, (C i : ℝ) ^ (i.1 + 1) := by
                rw [← Real.rpow_add hX_pos, add_neg_cancel, Real.rpow_zero, one_mul]
      have ha₀_X4 : (a₀ : ℝ) ≤ X ^ (ε₀ / 4) :=
        ha₀_le.trans (Real.rpow_le_rpow (by positivity) haX hε4.le)
      have hb₀_X4 : (b₀ : ℝ) ≤ X ^ (ε₀ / 4) :=
        hb₀_le.trans (Real.rpow_le_rpow (by positivity) hbX hε4.le)
      have hc₀_X4 : (c₀ : ℝ) ≤ X ^ (ε₀ / 4) :=
        hc₀_le.trans (Real.rpow_le_rpow (by positivity) hcX hε4.le)
      have hX4_le_Xε : X ^ (ε₀ / 4) ≤ X ^ ε₀ :=
        Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
      have hmem_S₀ : ∀ {m : ℕ}, 1 ≤ m → (m : ℝ) ≤ X ^ (ε₀ / 4) → m ∈ S₀ := by
        intro m hm1 hm2
        exact Finset.mem_Icc.mpr ⟨hm1, Nat.le_floor hm2⟩
      have hmem_dyad : ∀ {n : ℕ}, ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ X →
          2 ^ Nat.log 2 n ∈ S_dyad := by
        intro n hpow_le
        refine Finset.mem_image.mpr ⟨Nat.log 2 n, Finset.mem_range.mpr ?_, rfl⟩
        push_cast at hpow_le
        have hlog_le : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log X := by
          have := Real.log_le_log (by positivity) hpow_le
          rwa [Real.log_pow] at this
        exact Nat.lt_succ_of_le (Nat.le_floor ((le_div_iff₀ hlog2).mpr hlog_le))
      let P_tup : ParamType := (a₀, b₀, c₀, A, B, C)
      have hP_all : P_tup ∈ allParams := by
        dsimp [P_tup, allParams]
        rw [Finset.mem_product, Finset.mem_product, Finset.mem_product, Finset.mem_product,
          Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset, Fintype.mem_piFinset]
        exact ⟨hmem_S₀ ha₀_pos ha₀_X4, hmem_S₀ hb₀_pos hb₀_X4, hmem_S₀ hc₀_pos hc₀_X4,
          fun i ↦ hmem_dyad (hA_le_X i), fun i ↦ hmem_dyad (hB_le_X i),
          fun i ↦ hmem_dyad (hC_le_X i)⟩
      have hP_adm_prop : IsAdmissibleReductionParams d lam ε₀ X a₀ b₀ c₀ A B C :=
        { a₀_pos := ha₀_pos, b₀_pos := hb₀_pos, c₀_pos := hc₀_pos
          a₀_le := ha₀_X4.trans hX4_le_Xε
          b₀_le := hb₀_X4.trans hX4_le_Xε
          c₀_le := hc₀_X4.trans hX4_le_Xε
          coprime_ab := hcop_ab.coprime_dvd_left ⟨_, ha_eq⟩ |>.coprime_dvd_right ⟨_, hb_eq⟩
          coprime_ac := hcop_ac.coprime_dvd_left ⟨_, ha_eq⟩ |>.coprime_dvd_right ⟨_, hc_eq⟩
          coprime_bc := hcop_bc.coprime_dvd_left ⟨_, hb_eq⟩ |>.coprime_dvd_right ⟨_, hc_eq⟩
          pow2_A := fun i ↦ (hA_dyad i).2.1
          pow2_B := fun i ↦ (hB_dyad i).2.1
          pow2_C := fun i ↦ (hC_dyad i).2.1
          A_bounds := fun i ↦ ⟨(hA_dyad i).2.2.1, hA_le_X i⟩
          B_bounds := fun i ↦ ⟨(hB_dyad i).2.2.1, hB_le_X i⟩
          C_bounds := fun i ↦ ⟨(hC_dyad i).2.2.1, hC_le_X i⟩
          prod_ABC_low := hprod_ABC_low
          prod_ABC_high := hprod_ABC_high
          prod_A_pow := (by exact_mod_cast hprod_A_pow_nat :
            (∏ i : Fin d, (A i : ℝ) ^ (i.1 + 1)) ≤ a).trans haX
          prod_B_pow := (by exact_mod_cast hprod_B_pow_nat :
            (∏ i : Fin d, (B i : ℝ) ^ (i.1 + 1)) ≤ b).trans hbX
          prod_C_pow_low := hprod_C_pow_low
          prod_C_pow_high := (by exact_mod_cast hprod_C_pow_nat :
            (∏ i : Fin d, (C i : ℝ) ^ (i.1 + 1)) ≤ c).trans hcX }
      have hsol_mem : (av, bv, cv) ∈ monomialFinset d a₀ b₀ c₀ A B C := by
        rw [mem_monomialFinset_iff]
        refine ⟨fun i ↦ (hA_dyad i).1, fun i ↦ (hB_dyad i).1, fun i ↦ (hC_dyad i).1, ?_, hcop_mon⟩
        rw [← ha_eq, ← hb_eq, ← hc_eq]; exact hadd
      refine ⟨P_tup, Finset.mem_filter.mpr ⟨hP_all, hP_adm_prop⟩, (av, bv, cv), hsol_mem, ?_⟩
      exact Prod.ext ha_eq (Prod.ext hb_eq hc_eq)
    let reconMap : ParamType → ((Fin d → ℕ) × (Fin d → ℕ) × (Fin d → ℕ)) → ℕ × ℕ × ℕ :=
      fun P sol ↦
        (P.1 * ∏ i : Fin d, (sol.1 i) ^ (i.1 + 1),
         P.2.1 * ∏ i : Fin d, (sol.2.1 i) ^ (i.1 + 1),
         P.2.2.1 * ∏ i : Fin d, (sol.2.2 i) ^ (i.1 + 1))
    have hsub_union : abcStarFinset lam X ⊆ admParams.biUnion (fun P ↦
        (monomialFinset d P.1 P.2.1 P.2.2.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2).image
          (reconMap P)) := fun t ht ↦ by
      obtain ⟨P, hP, sol, hsol, rfl⟩ := hpointwise t ht
      exact Finset.mem_biUnion.mpr ⟨P, hP, Finset.mem_image.mpr ⟨sol, hsol, rfl⟩⟩
    have hcard_le_sum : abcStarCount lam X ≤ ∑ P ∈ admParams,
        monomialCount d P.1 P.2.1 P.2.2.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2 := by
      rw [abcStarCount_def]
      exact ((Finset.card_le_card hsub_union).trans Finset.card_biUnion_le).trans
        (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le)
    have hadm_nonempty : admParams.Nonempty := by
      by_contra hno
      rw [Finset.not_nonempty_iff_eq_empty] at hno
      rw [hno, Finset.sum_empty, Nat.le_zero] at hcard_le_sum
      exact hempty hcard_le_sum
    obtain ⟨P_max, hP_max_mem, hP_max⟩ := admParams.exists_max_image
      (fun P ↦ monomialCount d P.1 P.2.1 P.2.2.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2) hadm_nonempty
    have hall_card : (admParams.card : ℝ) ≤ X ^ ε₀ := by
      have hadm_le : admParams.card ≤ allParams.card := Finset.card_filter_le _ _
      have hS₀_card : (S₀.card : ℝ) ≤ X ^ (ε₀ / 4) := by
        dsimp [S₀]; rw [Nat.card_Icc]
        have : ⌊X ^ (ε₀ / 4)⌋₊ + 1 - 1 = ⌊X ^ (ε₀ / 4)⌋₊ := by omega
        rw [this]; exact Nat.floor_le (by positivity)
      have hS_dyad_card : (S_dyad.card : ℝ) ≤ Real.log X / Real.log 2 + 2 := by
        have h1 : S_dyad.card ≤ E_exp.card := Finset.card_image_le
        have h2 : E_exp.card = ⌊Real.log X / Real.log 2⌋₊ + 1 := Finset.card_range _
        have h3 : (⌊Real.log X / Real.log 2⌋₊ : ℝ) ≤ Real.log X / Real.log 2 :=
          Nat.floor_le (div_nonneg (Real.log_nonneg hX_ge1) hlog2.le)
        have h1r : (S_dyad.card : ℝ) ≤ (E_exp.card : ℝ) := by exact_mod_cast h1
        rw [h2] at h1r; push_cast at h1r; linarith
      have hall_eq : allParams.card = S₀.card ^ 3 * S_dyad.card ^ (3 * d) := by
        change (S₀ ×ˢ (S₀ ×ˢ (S₀ ×ˢ
          ((Fintype.piFinset fun _ : Fin d ↦ S_dyad) ×ˢ
            ((Fintype.piFinset fun _ : Fin d ↦ S_dyad) ×ˢ
              (Fintype.piFinset fun _ : Fin d ↦ S_dyad)))))).card = _
        rw [Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_product,
          Finset.card_product, Fintype.card_piFinset]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        ring
      have hS₀_3 : ((S₀.card : ℝ) ^ (3 : ℕ)) ≤ X ^ (3 * ε₀ / 4) := by
        calc (S₀.card : ℝ) ^ (3 : ℕ)
            ≤ (X ^ (ε₀ / 4)) ^ (3 : ℕ) := pow_le_pow_left₀ (by positivity) hS₀_card 3
          _ = X ^ (3 * ε₀ / 4) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]
              congr 1; ring
      have hdyad_3d : ((S_dyad.card : ℝ) ^ (3 * d)) ≤ X ^ (ε₀ / 4) :=
        (pow_le_pow_left₀ (by positivity) hS_dyad_card (3 * d)).trans
          (hX_log X ((le_max_left _ _).trans hX))
      calc (admParams.card : ℝ) ≤ (allParams.card : ℝ) := by exact_mod_cast hadm_le
        _ = (S₀.card : ℝ) ^ (3 : ℕ) * (S_dyad.card : ℝ) ^ (3 * d) := by
            rw [hall_eq]; push_cast; rfl
        _ ≤ X ^ (3 * ε₀ / 4) * X ^ (ε₀ / 4) :=
            mul_le_mul hS₀_3 hdyad_3d (by positivity) (by positivity)
        _ = X ^ ε₀ := by
            rw [← Real.rpow_add hX_pos]
            congr 1; ring
    refine ⟨P_max.1, P_max.2.1, P_max.2.2.1, P_max.2.2.2.1, P_max.2.2.2.2.1, P_max.2.2.2.2.2,
      (Finset.mem_filter.mp hP_max_mem).2, ?_⟩
    have hsum_le_max : ∑ P ∈ admParams,
        monomialCount d P.1 P.2.1 P.2.2.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2 ≤
        admParams.card *
          monomialCount d P_max.1 P_max.2.1 P_max.2.2.1 P_max.2.2.2.1 P_max.2.2.2.2.1
            P_max.2.2.2.2.2 := by
      simpa using Finset.sum_le_card_nsmul admParams
        (fun P ↦ monomialCount d P.1 P.2.1 P.2.2.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2) _ hP_max
    have hcard_r : (abcStarCount lam X : ℝ) ≤ (admParams.card : ℝ) *
        (monomialCount d P_max.1 P_max.2.1 P_max.2.2.1 P_max.2.2.2.1 P_max.2.2.2.2.1
          P_max.2.2.2.2.2 : ℝ) := by
      exact_mod_cast hcard_le_sum.trans hsum_le_max
    rw [one_mul]
    exact hcard_r.trans (mul_le_mul_of_nonneg_right hall_card (by positivity))

/-! ### Proposition 2.3: Divisor-Function Bound on $B_d$ -/

private lemma card_monomial_fiber_le_divisors_pow (d v₀ : ℕ) (V : Fin d → ℕ) {M : ℕ}
    (hM : 1 ≤ M) :
    ((Fintype.piFinset fun i : Fin d ↦ dyadicBox (V i)).filter
      (fun v ↦ v₀ * ∏ i : Fin d, (v i) ^ (i.1 + 1) = M)).card ≤
      (M.divisors.card) ^ d := by
  classical
  have hsub : ((Fintype.piFinset fun i : Fin d ↦ dyadicBox (V i)).filter
      (fun v ↦ v₀ * ∏ i : Fin d, (v i) ^ (i.1 + 1) = M)) ⊆
      Fintype.piFinset (fun _ : Fin d ↦ M.divisors) := by
    intro v hv
    rw [Finset.mem_filter] at hv; rw [Fintype.mem_piFinset]
    intro i; rw [Nat.mem_divisors]
    refine ⟨?_, by omega⟩
    have hdvd1 : v i ∣ (v i) ^ (i.1 + 1) := dvd_pow_self (v i) (by omega)
    have hdvd2 : (v i) ^ (i.1 + 1) ∣ ∏ j : Fin d, (v j) ^ (j.1 + 1) :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    exact hdvd1.trans (hdvd2.trans ⟨v₀, by linarith [hv.2]⟩)
  calc ((Fintype.piFinset fun i : Fin d ↦ dyadicBox (V i)).filter
        (fun v ↦ v₀ * ∏ i : Fin d, (v i) ^ (i.1 + 1) = M)).card
      ≤ (Fintype.piFinset (fun _ : Fin d ↦ M.divisors)).card := Finset.card_le_card hsub
    _ = M.divisors.card ^ d := by
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Proposition 2.3**: For any $d \in \mathbb{N}$ and $\varepsilon > 0$,
there exists $C > 0$ depending only on $d$ and $\varepsilon$ such that for any positive integers
$a_0, b_0, c_0 \ge 1$ and dyadic parameters $\mathbf{A}, \mathbf{B}, \mathbf{C}$ with
$c_0 \le X$ and $\prod_{i=1}^d C_i^i \le X$ (where $X \ge 1$), writing $A = \prod_{i=1}^d A_i$,
$B = \prod_{i=1}^d B_i$, $C = \prod_{i=1}^d C_i$, we have
$B_d(a_0, b_0, c_0, \mathbf{A}, \mathbf{B}, \mathbf{C}) \le C X^\varepsilon \min(A B, A C, B C)$. -/
theorem monomialCount_le_min_prod (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C_const > (0 : ℝ), ∀ (X : ℝ) (a₀ b₀ c₀ : ℕ) (A B C : Fin d → ℕ),
      1 ≤ X → 1 ≤ a₀ → 1 ≤ b₀ → 1 ≤ c₀ → (c₀ : ℝ) ≤ X →
      (∏ i : Fin d, (C i : ℝ) ^ (i.1 + 1)) ≤ X →
      (monomialCount d a₀ b₀ c₀ A B C : ℝ) ≤
        C_const * X ^ ε *
          min ((∏ i : Fin d, (A i : ℝ)) * ∏ i : Fin d, (B i : ℝ))
            (min ((∏ i : Fin d, (A i : ℝ)) * ∏ i : Fin d, (C i : ℝ))
                 ((∏ i : Fin d, (B i : ℝ)) * ∏ i : Fin d, (C i : ℝ))) := by
  classical
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨1, zero_lt_one, fun X a₀ b₀ c₀ A B C hX _ _ _ _ _ ↦ ?_⟩
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, min_self]
    have hcard_le1 : monomialCount 0 a₀ b₀ c₀ A B C ≤ 1 :=
      Finset.card_le_one.mpr fun p₁ _ p₂ _ ↦ by ext i <;> exact Fin.elim0 i
    calc (monomialCount 0 a₀ b₀ c₀ A B C : ℝ) ≤ 1 := by exact_mod_cast hcard_le1
      _ = 1 * 1 := (mul_one 1).symm
      _ ≤ 1 * X ^ ε := mul_le_mul_of_nonneg_left (Real.one_le_rpow hX hε.le) zero_le_one
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    have hd_rpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
    let δ : ℝ := ε / (2 * d)
    have hδ : 0 < δ := div_pos hε (by positivity)
    let C_div : ℝ := Nat.divisorRpowBoundConst δ
    have hC_div_pos : 0 < C_div := Nat.divisorRpowBoundConst_pos hδ
    let K_M : ℝ := (2 : ℝ) ^ (d * (d + 1))
    let C_const : ℝ := (C_div ^ d) * (K_M ^ (ε / 2))
    have hC_const_pos : 0 < C_const := by positivity
    refine ⟨C_const, hC_const_pos, fun X a₀ b₀ c₀ A B C hX ha₀_pos hb₀_pos hc₀_pos hc₀_le hCp ↦ ?_⟩
    by_cases hzero : (∃ i, A i = 0) ∨ (∃ i, B i = 0) ∨ (∃ i, C i = 0)
    · have hempty : monomialFinset d a₀ b₀ c₀ A B C = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp; rw [mem_monomialFinset_iff] at hp
        rcases hzero with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩
        · have := hp.1 i; rw [hi, dyadicBox_def] at this; simp at this
        · have := hp.2.1 i; rw [hi, dyadicBox_def] at this; simp at this
        · have := hp.2.2.1 i; rw [hi, dyadicBox_def] at this; simp at this
      rw [monomialCount_def, hempty, Finset.card_empty, Nat.cast_zero]; positivity
    push Not at hzero
    rcases hzero with ⟨hA_ne0, hB_ne0, hC_ne0⟩
    have hM_bound : ∀ cv : Fin d → ℕ, (∀ i, cv i ∈ dyadicBox (C i)) →
        1 ≤ c₀ * ∏ i : Fin d, (cv i) ^ (i.1 + 1) ∧
          ((c₀ * ∏ i : Fin d, (cv i) ^ (i.1 + 1) : ℕ) : ℝ) ≤ K_M * X ^ 2 := by
      intro cv hcv
      have hcv_pos : ∀ i, 1 ≤ cv i := fun i ↦ by
        have := (mem_dyadicBox_iff.mp (hcv i)).1; have := hC_ne0 i; omega
      have h1 : 1 ≤ c₀ * ∏ i : Fin d, (cv i) ^ (i.1 + 1) :=
        Nat.mul_pos hc₀_pos (Finset.prod_pos fun i _ ↦ pow_pos (hcv_pos i) _)
      have hsum_le : ∑ i : Fin d, (i.1 + 1) ≤ d * (d + 1) :=
        (Finset.sum_le_sum fun i _ ↦ (by omega : i.1 + 1 ≤ d + 1)).trans_eq (by simp)
      have hprod_le : (∏ i : Fin d, (cv i : ℝ) ^ (i.1 + 1)) ≤ K_M * X := by
        calc ∏ i : Fin d, (cv i : ℝ) ^ (i.1 + 1)
            ≤ ∏ i : Fin d, (2 * (C i : ℝ)) ^ (i.1 + 1) := by
              refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) ?_
              intro i _
              exact pow_le_pow_left₀ (by positivity)
                (by exact_mod_cast (mem_dyadicBox_iff.mp (hcv i)).2.le) _
          _ = (2 : ℝ) ^ (∑ i : Fin d, (i.1 + 1)) * ∏ i : Fin d, (C i : ℝ) ^ (i.1 + 1) := by
              rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
              exact Finset.prod_congr rfl fun i _ ↦ mul_pow _ _ _
          _ ≤ K_M * X := mul_le_mul (pow_le_pow_right₀ (by norm_num) hsum_le)
              hCp (by positivity) (by positivity)
      refine ⟨h1, ?_⟩
      push_cast
      exact (mul_le_mul hc₀_le hprod_le (by positivity) (by positivity)).trans_eq (by ring)
    have hdiv_pow_bound : ∀ M : ℕ, (M : ℝ) ≤ K_M * X ^ 2 →
        ((M.divisors.card ^ d : ℕ) : ℝ) ≤ C_const * X ^ ε := by
      intro M hM_le
      have htau := Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hδ M
      have hM_rpow : (M : ℝ) ^ δ ≤ (K_M * X ^ 2) ^ δ :=
        Real.rpow_le_rpow (by positivity) hM_le hδ.le
      calc ((M.divisors.card ^ d : ℕ) : ℝ)
          = (M.divisors.card : ℝ) ^ d := by push_cast; rfl
        _ ≤ (C_div * (K_M * X ^ 2) ^ δ) ^ d :=
            pow_le_pow_left₀ (by positivity)
              (htau.trans (mul_le_mul_of_nonneg_left hM_rpow hC_div_pos.le)) d
        _ = C_div ^ d * (K_M * X ^ 2) ^ (ε / 2) := by
            rw [mul_pow, ← Real.rpow_natCast ((K_M * X ^ 2) ^ δ) d,
              ← Real.rpow_mul (by positivity)]
            congr 2; dsimp [δ]; field_simp [hd_rpos.ne']
        _ = C_const * X ^ ε := by
            rw [Real.mul_rpow (by positivity) (by positivity)]
            have hX2 : (X ^ (2 : ℕ)) ^ (ε / 2) = X ^ ε := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
              congr 1; ring
            rw [hX2]; dsimp [C_const]; ring
    let boxA := Fintype.piFinset fun i : Fin d ↦ dyadicBox (A i)
    let boxB := Fintype.piFinset fun i : Fin d ↦ dyadicBox (B i)
    let boxC := Fintype.piFinset fun i : Fin d ↦ dyadicBox (C i)
    have hcard_box : ∀ V : Fin d → ℕ,
        ((Fintype.piFinset fun i : Fin d ↦ dyadicBox (V i)).card : ℝ) = ∏ i : Fin d, (V i : ℝ) :=
      fun V ↦ by simp [Nat.cast_prod]
    -- Unified fiber projection helper over any two of the three vector coordinates.
    have hproj_bound : ∀ (proj : (Fin d → ℕ) × (Fin d → ℕ) × (Fin d → ℕ) →
          (Fin d → ℕ) × (Fin d → ℕ))
        (rem : (Fin d → ℕ) × (Fin d → ℕ) × (Fin d → ℕ) → (Fin d → ℕ))
        (B1 B2 Brem : Finset (Fin d → ℕ)) (v₀ : ℕ) (Vrem : Fin d → ℕ),
        Brem = (Fintype.piFinset fun i : Fin d ↦ dyadicBox (Vrem i)) →
        (∀ p ∈ monomialFinset d a₀ b₀ c₀ A B C, proj p ∈ B1 ×ˢ B2) →
        (∀ p₁ p₂ : (Fin d → ℕ) × (Fin d → ℕ) × (Fin d → ℕ),
          proj p₁ = proj p₂ → rem p₁ = rem p₂ → p₁ = p₂) →
        (∀ p ∈ monomialFinset d a₀ b₀ c₀ A B C,
          let M := v₀ * ∏ i : Fin d, (rem p i) ^ (i.1 + 1)
          1 ≤ M ∧ (M : ℝ) ≤ K_M * X ^ 2 ∧ rem p ∈ Brem ∧
          ∀ q ∈ monomialFinset d a₀ b₀ c₀ A B C, proj q = proj p →
            v₀ * ∏ i : Fin d, (rem q i) ^ (i.1 + 1) = M) →
        (monomialCount d a₀ b₀ c₀ A B C : ℝ) ≤
          C_const * X ^ ε * ((B1.card : ℝ) * (B2.card : ℝ)) := by
      intro proj rem B1 B2 Brem v₀ Vrem hBrem hmaps hinj hM_prop
      rw [monomialCount_def, Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
      have hfib_le : ∀ uv ∈ B1 ×ˢ B2,
          (((monomialFinset d a₀ b₀ c₀ A B C).filter (fun p ↦ proj p = uv)).card : ℝ) ≤
            C_const * X ^ ε := by
        intro uv _
        set fib := (monomialFinset d a₀ b₀ c₀ A B C).filter (fun p ↦ proj p = uv)
        by_cases hfib : fib.Nonempty
        · obtain ⟨p₀, hp₀⟩ := hfib
          have hp₀_m := (Finset.mem_filter.mp hp₀).1
          have hp₀_uv : proj p₀ = uv := (Finset.mem_filter.mp hp₀).2
          rcases hM_prop p₀ hp₀_m with ⟨hM1, hM2, _, hMeq⟩
          set M := v₀ * ∏ i : Fin d, (rem p₀ i) ^ (i.1 + 1)
          have hinj_rem : Set.InjOn rem fib := fun p₁ hp₁ p₂ hp₂ hr ↦
            hinj p₁ p₂ ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) hr
          have himg_sub : fib.image rem ⊆
              Brem.filter (fun rv ↦ v₀ * ∏ i : Fin d, (rv i) ^ (i.1 + 1) = M) := by
            intro rv hrv
            rcases Finset.mem_image.mp hrv with ⟨q, hq, rfl⟩
            have hq_m := (Finset.mem_filter.mp hq).1
            have hq_uv : proj q = uv := (Finset.mem_filter.mp hq).2
            exact Finset.mem_filter.mpr
              ⟨(hM_prop q hq_m).2.2.1, hMeq q hq_m (hq_uv.trans hp₀_uv.symm)⟩
          have hcf : fib.card ≤ M.divisors.card ^ d := by
            rw [← Finset.card_image_of_injOn hinj_rem]
            exact (Finset.card_le_card himg_sub).trans
              (hBrem ▸ card_monomial_fiber_le_divisors_pow d v₀ Vrem hM1)
          exact (by exact_mod_cast hcf : (fib.card : ℝ) ≤ (M.divisors.card ^ d : ℕ)).trans
            (hdiv_pow_bound M hM2)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hfib, Finset.card_empty, Nat.cast_zero]
          positivity
      calc ∑ uv ∈ B1 ×ˢ B2,
            (((monomialFinset d a₀ b₀ c₀ A B C).filter (fun p ↦ proj p = uv)).card : ℝ)
          ≤ ∑ _uv ∈ B1 ×ˢ B2, (C_const * X ^ ε) := Finset.sum_le_sum hfib_le
        _ = C_const * X ^ ε * ((B1.card : ℝ) * (B2.card : ℝ)) := by
            simp [Finset.card_product]; ring
    have hbound_AB := hproj_bound (fun p ↦ (p.1, p.2.1)) (fun p ↦ p.2.2) boxA boxB boxC c₀ C rfl
      (fun p hp ↦ by
        rw [mem_monomialFinset_iff] at hp
        exact Finset.mem_product.mpr
          ⟨Fintype.mem_piFinset.mpr hp.1, Fintype.mem_piFinset.mpr hp.2.1⟩)
      (fun p₁ p₂ hp hr ↦ Prod.ext (Prod.mk.inj hp).1 (Prod.ext (Prod.mk.inj hp).2 hr))
      (fun p hp ↦ by
        rw [mem_monomialFinset_iff] at hp
        have hMb := hM_bound p.2.2 hp.2.2.1
        refine ⟨hMb.1, hMb.2, Fintype.mem_piFinset.mpr hp.2.2.1, fun q hq hqp ↦ ?_⟩
        rw [mem_monomialFinset_iff] at hq
        rw [← hq.2.2.2.1, (Prod.mk.inj hqp).1, (Prod.mk.inj hqp).2, hp.2.2.2.1])
    have hbound_AC := hproj_bound (fun p ↦ (p.1, p.2.2)) (fun p ↦ p.2.1) boxA boxC boxB b₀ B rfl
      (fun p hp ↦ by
        rw [mem_monomialFinset_iff] at hp
        exact Finset.mem_product.mpr
          ⟨Fintype.mem_piFinset.mpr hp.1, Fintype.mem_piFinset.mpr hp.2.2.1⟩)
      (fun p₁ p₂ hp hr ↦ Prod.ext (Prod.mk.inj hp).1 (Prod.ext hr (Prod.mk.inj hp).2))
      (fun p hp ↦ by
        rw [mem_monomialFinset_iff] at hp
        have hMb := hM_bound p.2.2 hp.2.2.1
        have hbv_pos : ∀ i, 1 ≤ p.2.1 i := fun i ↦ by
          have := (mem_dyadicBox_iff.mp (hp.2.1 i)).1; have := hB_ne0 i; omega
        have hM1 : 1 ≤ b₀ * ∏ i : Fin d, (p.2.1 i) ^ (i.1 + 1) :=
          Nat.mul_pos hb₀_pos (Finset.prod_pos fun i _ ↦ pow_pos (hbv_pos i) _)
        have hM_le_c : b₀ * ∏ i : Fin d, (p.2.1 i) ^ (i.1 + 1) ≤
            c₀ * ∏ i : Fin d, (p.2.2 i) ^ (i.1 + 1) := by omega
        refine ⟨hM1, (Nat.cast_le.mpr hM_le_c).trans hMb.2,
          Fintype.mem_piFinset.mpr hp.2.1, fun q hq hqp ↦ ?_⟩
        rw [mem_monomialFinset_iff] at hq
        have heq_q := hq.2.2.2.1
        rw [(Prod.mk.inj hqp).1, (Prod.mk.inj hqp).2] at heq_q
        have heq_p := hp.2.2.2.1
        omega)
    have hbound_BC := hproj_bound (fun p ↦ (p.2.1, p.2.2)) (fun p ↦ p.1) boxB boxC boxA a₀ A rfl
      (fun p hp ↦ by
        rw [mem_monomialFinset_iff] at hp
        exact Finset.mem_product.mpr
          ⟨Fintype.mem_piFinset.mpr hp.2.1, Fintype.mem_piFinset.mpr hp.2.2.1⟩)
      (fun p₁ p₂ hp hr ↦ Prod.ext hr (Prod.ext (Prod.mk.inj hp).1 (Prod.mk.inj hp).2))
      (fun p hp ↦ by
        rw [mem_monomialFinset_iff] at hp
        have hMb := hM_bound p.2.2 hp.2.2.1
        have hav_pos : ∀ i, 1 ≤ p.1 i := fun i ↦ by
          have := (mem_dyadicBox_iff.mp (hp.1 i)).1; have := hA_ne0 i; omega
        have hM1 : 1 ≤ a₀ * ∏ i : Fin d, (p.1 i) ^ (i.1 + 1) :=
          Nat.mul_pos ha₀_pos (Finset.prod_pos fun i _ ↦ pow_pos (hav_pos i) _)
        have hM_le_c : a₀ * ∏ i : Fin d, (p.1 i) ^ (i.1 + 1) ≤
            c₀ * ∏ i : Fin d, (p.2.2 i) ^ (i.1 + 1) := by omega
        refine ⟨hM1, (Nat.cast_le.mpr hM_le_c).trans hMb.2,
          Fintype.mem_piFinset.mpr hp.1, fun q hq hqp ↦ ?_⟩
        rw [mem_monomialFinset_iff] at hq
        have heq_q := hq.2.2.2.1
        rw [(Prod.mk.inj hqp).1, (Prod.mk.inj hqp).2] at heq_q
        have heq_p := hp.2.2.2.1
        omega)
    rw [hcard_box A, hcard_box B] at hbound_AB
    rw [hcard_box A, hcard_box C] at hbound_AC
    rw [hcard_box B, hcard_box C] at hbound_BC
    rw [mul_min_of_nonneg _ _ (by positivity), mul_min_of_nonneg _ _ (by positivity)]
    exact le_min hbound_AB (le_min hbound_AC hbound_BC)

/-! ### Proposition 1.1: The Trivial Bound -/

/-- Crude polynomial bound `(abcCount lam X : ℝ) ≤ X ^ 3` for `1 ≤ X`. -/
theorem abcCount_le_cube {lam X : ℝ} (hX : 1 ≤ X) :
    (abcCount lam X : ℝ) ≤ X ^ (3 : ℕ) := by
  have hsub : abcTripleFinset lam X ⊆
      Finset.Icc 1 ⌊X⌋₊ ×ˢ (Finset.Icc 1 ⌊X⌋₊ ×ˢ Finset.Icc 1 ⌊X⌋₊) :=
    Finset.filter_subset _ _
  have hcard : abcCount lam X ≤ ⌊X⌋₊ ^ 3 := by
    rw [abcCount_def]
    calc (abcTripleFinset lam X).card
        ≤ (Finset.Icc 1 ⌊X⌋₊ ×ˢ (Finset.Icc 1 ⌊X⌋₊ ×ˢ Finset.Icc 1 ⌊X⌋₊)).card :=
          Finset.card_le_card hsub
      _ = ⌊X⌋₊ ^ 3 := by
          simp only [Finset.card_product, Nat.card_Icc]
          have : 1 ≤ ⌊X⌋₊ := (Nat.one_le_floor_iff _).mpr hX
          have heq : ⌊X⌋₊ + 1 - 1 = ⌊X⌋₊ := by omega
          rw [heq]; ring
  calc (abcCount lam X : ℝ) ≤ ((⌊X⌋₊ ^ 3 : ℕ) : ℝ) := by exact_mod_cast hcard
    _ = (⌊X⌋₊ : ℝ) ^ 3 := by push_cast; rfl
    _ ≤ X ^ 3 := pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity)) 3

/-- Crude polynomial bound `(abcStarCount lam Y : ℝ) ≤ Y ^ 3` for `1 ≤ Y`. -/
theorem abcStarCount_le_cube {lam Y : ℝ} (hY : 1 ≤ Y) :
    (abcStarCount lam Y : ℝ) ≤ Y ^ (3 : ℕ) := by
  have hle : abcStarCount lam Y ≤ abcCount lam Y := Finset.card_filter_le _ _
  exact (Nat.cast_le.mpr hle).trans (abcCount_le_cube hY)

/-- General dyadic assembly helper: if $N_\mu^*(Y) \le C_* Y^{\alpha \mu + \beta}$ for all
$0 \le \mu \le \lambda$ and $2 \le Y$ (with $\alpha \ge 0$ and $\alpha \mu + \beta \ge 0$), then
for any $\delta_{\mathrm{log}} > 0$,
$N_\lambda(X) \le C X^{\alpha \lambda + \beta + \delta_{\mathrm{log}}}$ for all $X \ge 1$. -/
theorem abcCount_le_of_abcStarCount_bound {lam α β δ_log C_star : ℝ}
    (hlam : 0 < lam) (hα : 0 ≤ α) (hβ : ∀ μ, 0 ≤ μ → μ ≤ lam → 0 ≤ α * μ + β)
    (hδ : 0 < δ_log) (hC_star : 0 < C_star)
    (hstar : ∀ μ Y, 0 ≤ μ → μ ≤ lam → 2 ≤ Y →
      (abcStarCount μ Y : ℝ) ≤ C_star * Y ^ (α * μ + β)) :
    ∃ C > (0 : ℝ), ∀ X : ℝ, 1 ≤ X →
      (abcCount lam X : ℝ) ≤ C * X ^ (α * lam + β + δ_log) := by
  obtain ⟨X_log, hX_log2, hX_log⟩ := eventually_log_pow_le_rpow (k := 2) hδ
  let K_lam : ℝ := max 1 (2 * lam)
  let C_final : ℝ := max (X_log ^ (3 : ℕ)) (K_lam * C_star)
  have hC_final_pos : 0 < C_final := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hexp_nn : 0 ≤ α * lam + β + δ_log := by linarith [hβ lam hlam.le le_rfl]
  refine ⟨C_final, hC_final_pos, fun X hX1 ↦ ?_⟩
  have hX_pos : 0 < X := by positivity
  by_cases hXX_log : X < X_log
  · calc (abcCount lam X : ℝ)
        ≤ X ^ (3 : ℕ) := abcCount_le_cube hX1
      _ ≤ X_log ^ (3 : ℕ) := pow_le_pow_left₀ (by positivity) hXX_log.le 3
      _ ≤ C_final * 1 := by linarith [le_max_left (X_log ^ (3 : ℕ)) (K_lam * C_star)]
      _ ≤ C_final * X ^ (α * lam + β + δ_log) :=
          mul_le_mul_of_nonneg_left (Real.one_le_rpow hX1 hexp_nn) hC_final_pos.le
  · push Not at hXX_log
    have hX2 : 2 ≤ X := hX_log2.trans hXX_log
    obtain ⟨N, Y, μ, hN_le, hY_bds, hμ_bds, hsum_le⟩ := abcCount_le_dyadic_sup hlam hX2
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hN_rpow : (N : ℝ) ≤ K_lam * X ^ δ_log := by
      have hdiv_nn : 0 ≤ Real.log X / Real.log 2 :=
        div_nonneg (Real.log_nonneg hX1) hlog2.le
      have h1 : 2 * lam * Real.log X / Real.log 2 + 2 ≤
          K_lam * (Real.log X / Real.log 2 + 2) := by
        have hK1 : 1 ≤ K_lam := le_max_left _ _
        have hK2 : 2 * lam ≤ K_lam := le_max_right _ _
        have hmul1 : 2 * lam * (Real.log X / Real.log 2) ≤ K_lam * (Real.log X / Real.log 2) :=
          mul_le_mul_of_nonneg_right hK2 hdiv_nn
        have hmul2 : (2 : ℝ) ≤ K_lam * 2 := by linarith
        linarith [show 2 * lam * Real.log X / Real.log 2 =
          2 * lam * (Real.log X / Real.log 2) by ring]
      calc (N : ℝ)
          ≤ (Real.log X / Real.log 2 + 2) * (K_lam * (Real.log X / Real.log 2 + 2)) :=
            hN_le.trans (mul_le_mul_of_nonneg_left h1 (by linarith))
        _ = K_lam * (Real.log X / Real.log 2 + 2) ^ 2 := by ring
        _ ≤ K_lam * X ^ δ_log := mul_le_mul_of_nonneg_left (hX_log X hXX_log) (by positivity)
    have hterm_le : ∀ i : Fin N,
        (abcStarCount (μ i) (Y i) : ℝ) ≤ C_star * X ^ (α * lam + β) := by
      intro i
      have h1 := hstar (μ i) (Y i) (hμ_bds i).1.le (hμ_bds i).2 (hY_bds i).1
      have hY1 : 1 ≤ Y i := by linarith [(hY_bds i).1]
      have hexp_le : α * (μ i) + β ≤ α * lam + β := by
        nlinarith [(hμ_bds i).2]
      have hpow1 := Real.rpow_le_rpow_of_exponent_le hY1 hexp_le
      have hpow2 := Real.rpow_le_rpow (by positivity) (hY_bds i).2 (hβ lam hlam.le le_rfl)
      exact h1.trans (mul_le_mul_of_nonneg_left (hpow1.trans hpow2) hC_star.le)
    calc (abcCount lam X : ℝ)
        ≤ ∑ i : Fin N, (abcStarCount (μ i) (Y i) : ℝ) := by exact_mod_cast hsum_le
      _ ≤ ∑ _i : Fin N, (C_star * X ^ (α * lam + β)) := Finset.sum_le_sum fun i _ ↦ hterm_le i
      _ = (N : ℝ) * (C_star * X ^ (α * lam + β)) := by simp
      _ ≤ (K_lam * X ^ δ_log) * (C_star * X ^ (α * lam + β)) :=
          mul_le_mul_of_nonneg_right hN_rpow (by positivity)
      _ = (K_lam * C_star) * X ^ (α * lam + β + δ_log) := by
          rw [show (K_lam * X ^ δ_log) * (C_star * X ^ (α * lam + β)) =
            (K_lam * C_star) * (X ^ (α * lam + β) * X ^ δ_log) by ring,
            ← Real.rpow_add hX_pos]
      _ ≤ C_final * X ^ (α * lam + β + δ_log) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- **Proposition 1.1**: For every $\lambda > 0$ and $\varepsilon > 0$,
there exists $C > 0$ such that $N_\lambda(X) \le C X^{2\lambda/3 + \varepsilon}$ for all
$X \ge 1$. -/
theorem abcCount_trivial_bound {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ X : ℝ, 1 ≤ X → (abcCount lam X : ℝ) ≤ C * X ^ (2 * lam / 3 + ε) := by
  let ε₀ : ℝ := min (1 / 2) (ε / 4)
  have hε₀ : 0 < ε₀ := lt_min (by norm_num) (by positivity)
  have hε₀_le1 : ε₀ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  set d := anatomicDegree (ε₀ / 4)
  obtain ⟨Y₀, hY₀_ge2, C_red, hC_red_pos, hred⟩ := exists_abcStarCount_le_monomialCount hε₀
  obtain ⟨C_triv, hC_triv_pos, htriv⟩ := monomialCount_le_min_prod d hε₀
  let C_star : ℝ := max (Y₀ ^ (3 : ℕ)) (C_red * C_triv)
  have hC_star_pos : 0 < C_star := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hstar_bound : ∀ (μ Y : ℝ), 0 ≤ μ → μ ≤ lam → 2 ≤ Y →
      (abcStarCount μ Y : ℝ) ≤ C_star * Y ^ (2 / 3 * μ + 5 * ε₀ / 2) := by
    intro μ Y hμ0 _ hY2
    have hY1 : 1 ≤ Y := by linarith
    have hY_pos : 0 < Y := by positivity
    by_cases hYY₀ : Y < Y₀
    · calc (abcStarCount μ Y : ℝ)
          ≤ Y₀ ^ (3 : ℕ) := (abcStarCount_le_cube hY1).trans
            (pow_le_pow_left₀ (by positivity) hYY₀.le 3)
        _ ≤ C_star * 1 := by linarith [le_max_left (Y₀ ^ (3 : ℕ)) (C_red * C_triv)]
        _ ≤ C_star * Y ^ (2 / 3 * μ + 5 * ε₀ / 2) :=
            mul_le_mul_of_nonneg_left (Real.one_le_rpow hY1 (by positivity)) hC_star_pos.le
    · push Not at hYY₀
      rcases hred μ Y hμ0 hYY₀ with hzero | ⟨a₀, b₀, c₀, A, B, C, hadm, hle_mon⟩
      · rw [hzero, Nat.cast_zero]; positivity
      · have hc₀_le_Y : (c₀ : ℝ) ≤ Y :=
          hadm.c₀_le.trans ((Real.rpow_le_rpow_of_exponent_le hY1 hε₀_le1).trans_eq
            (Real.rpow_one Y))
        have hmon := htriv Y a₀ b₀ c₀ A B C hY1 hadm.a₀_pos hadm.b₀_pos hadm.c₀_pos
          hc₀_le_Y hadm.prod_C_pow_high
        set PA : ℝ := ∏ i : Fin d, (A i : ℝ)
        set PB : ℝ := ∏ i : Fin d, (B i : ℝ)
        set PC : ℝ := ∏ i : Fin d, (C i : ℝ)
        set M_min : ℝ := min (PA * PB) (min (PA * PC) (PB * PC))
        have hPA_nn : 0 ≤ PA := Finset.prod_nonneg fun _ _ ↦ by positivity
        have hPB_nn : 0 ≤ PB := Finset.prod_nonneg fun _ _ ↦ by positivity
        have hPC_nn : 0 ≤ PC := Finset.prod_nonneg fun _ _ ↦ by positivity
        have hM_nn : 0 ≤ M_min := le_min (mul_nonneg hPA_nn hPB_nn)
          (le_min (mul_nonneg hPA_nn hPC_nn) (mul_nonneg hPB_nn hPC_nn))
        have hPABC_eq : PA * PB * PC = ∏ i : Fin d, ((A i : ℝ) * B i * C i) := by
          dsimp [PA, PB, PC]; rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        have hM_cube : M_min ^ (3 : ℕ) ≤ (PA * PB * PC) ^ (2 : ℕ) := by
          have h1 : M_min ≤ PA * PB := min_le_left _ _
          have h2 : M_min ≤ PA * PC := (min_le_right _ _).trans (min_le_left _ _)
          have h3 : M_min ≤ PB * PC := (min_le_right _ _).trans (min_le_right _ _)
          calc M_min ^ 3 = M_min * M_min * M_min := by ring
            _ ≤ (PA * PB) * (PA * PC) * (PB * PC) :=
                mul_le_mul (mul_le_mul h1 h2 hM_nn (mul_nonneg hPA_nn hPB_nn)) h3
                  hM_nn (by positivity)
            _ = (PA * PB * PC) ^ 2 := by ring
        have hM_le_Y : M_min ≤ Y ^ (2 / 3 * μ + ε₀ / 2) := by
          have hABC_sq : (PA * PB * PC) ^ (2 : ℕ) ≤ (Y ^ (μ + 3 * ε₀ / 4)) ^ (2 : ℕ) := by
            rw [hPABC_eq]
            exact pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ ↦ by positivity) hadm.prod_ABC_high 2
          have hcube_le := hM_cube.trans hABC_sq
          calc M_min = (M_min ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hM_nn]
                have : ((3 : ℕ) : ℝ) * (1 / 3) = 1 := by norm_num
                rw [this, Real.rpow_one]
            _ ≤ ((Y ^ (μ + 3 * ε₀ / 4)) ^ (2 : ℕ)) ^ ((1 : ℝ) / 3) :=
                Real.rpow_le_rpow (by positivity) hcube_le (by norm_num)
            _ = Y ^ (2 / 3 * μ + ε₀ / 2) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hY_pos.le, ← Real.rpow_mul hY_pos.le]
                ring_nf
        calc (abcStarCount μ Y : ℝ)
            ≤ C_red * Y ^ ε₀ * (C_triv * Y ^ ε₀ * M_min) :=
              hle_mon.trans (mul_le_mul_of_nonneg_left hmon (by positivity))
          _ ≤ C_red * Y ^ ε₀ * (C_triv * Y ^ ε₀ * Y ^ (2 / 3 * μ + ε₀ / 2)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hM_le_Y (by positivity)) (by positivity)
          _ = (C_red * C_triv) * (Y ^ ε₀ * Y ^ ε₀ * Y ^ (2 / 3 * μ + ε₀ / 2)) := by ring
          _ = (C_red * C_triv) * Y ^ (2 / 3 * μ + 5 * ε₀ / 2) := by
              rw [← Real.rpow_add hY_pos, ← Real.rpow_add hY_pos]; ring_nf
          _ ≤ C_star * Y ^ (2 / 3 * μ + 5 * ε₀ / 2) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hδ_pos : 0 < ε - 5 * ε₀ / 2 := by
    have : ε₀ ≤ ε / 4 := min_le_right _ _
    linarith
  obtain ⟨C, hC_pos, hC⟩ := abcCount_le_of_abcStarCount_bound hlam (by norm_num)
    (fun μ hμ0 _ ↦ by positivity) hδ_pos hC_star_pos hstar_bound
  refine ⟨C, hC_pos, fun X hX1 ↦ ?_⟩
  exact (hC X hX1).trans_eq (by congr 2; ring)

end Papers.arxiv_2410_12234
