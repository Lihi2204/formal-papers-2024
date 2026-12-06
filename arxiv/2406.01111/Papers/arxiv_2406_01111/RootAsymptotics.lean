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

public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.RingTheory.AdjoinRoot
public import Papers.arxiv_2406_01111.Defs

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.RealClosure.IVT

/-!
# Root Asymptotics, Unit Factors $\eta_j^{(i)}$, and the Number Field $K_n$

This module formalizes Section 2 (`lem:rootapprox`, `cor:rootbounds`, and Equations (3)–(5)) of
Hilgart (`arXiv:2406.01111v1`), together with the algebraic setup for the number field
$K_n = \mathbb{Q}(\alpha^{(1)})$:

1. **Error exponents and factor products**: `gammaEps`, `gammaEpsBase`, and `diffProd`, with
   exact growth rate $|D_i(n)| = \Theta(\gamma_\epsilon(i)^n)$.
2. **Root approximation (`lem:rootapprox`, Lemma 3)**: via the intermediate value theorem on
   $f_n(X, 1) = \prod_{k=0}^{d-1}(X - G_k(n)) - 1$, all $d$ roots
   $\alpha^{(0)}(n), \dots, \alpha^{(d-1)}(n)$ of $f_n(X, 1)$ are real, distinct for large $n$,
   and satisfy
   $$\alpha^{(i)}(n) = G_i(n)
     + \frac{1 + O(\gamma_\epsilon(i)^{-n})}{\prod_{k \ne i}(G_i(n) - G_k(n))}.$$
3. **Root separation bounds (`cor:rootbounds`, Corollary 4) & $\eta_j^{(i)}$ bounds
   (Eqs. (4)–(5))**: lower bounds on $|\alpha^{(i)}|$ and $|\alpha^{(i)} - \alpha^{(j)}|$, the unit
   identity $\prod_{j=0}^{d-1} \eta_j^{(i)} = 1$ for $\eta_j^{(i)} = \alpha^{(i)} - G_j(n)$, and
   the repaired asymptotic bounds of Equation (5).
4. **Irreducibility and total reality of $K_n = \mathbb{Q}(\alpha^{(0)})$**: Schur's
   irreducibility criterion for $\prod_{i=0}^{d-1}(X - G_i(n)) - 1$, construction of
   `SplitRecurrenceFamily.FieldK` via `AdjoinRoot`, its $d$ real embeddings sending the
   generator to $\alpha^{(i)}(n)$, and `NumberField.IsTotallyReal`.

## Main declarations

- `Papers.arxiv_2406_01111.SplitRecurrenceFamily.gammaEps`,
  `Papers.arxiv_2406_01111.SplitRecurrenceFamily.gammaEpsBase`,
  `Papers.arxiv_2406_01111.SplitRecurrenceFamily.diffProd`:
  error exponents and denominator products $\prod_{k \ne i}(G_i(n) - G_k(n))$.
- `Papers.arxiv_2406_01111.SplitRecurrenceFamily.approxRoot`,
  `Papers.arxiv_2406_01111.SplitRecurrenceFamily.lem_rootapprox`,
  `Papers.arxiv_2406_01111.SplitRecurrenceFamily.cor_rootbounds_abs`,
  `Papers.arxiv_2406_01111.SplitRecurrenceFamily.cor_rootbounds_sub`,
  `Papers.arxiv_2406_01111.SplitRecurrenceFamily.cor_rootbounds_sub_G`:
  real roots $\alpha^{(i)}(n)$ of $f_n(X, 1)$, Lemma 3, and Corollary 4.
- `Papers.arxiv_2406_01111.SplitRecurrenceFamily.eta`,
  `Papers.arxiv_2406_01111.SplitRecurrenceFamily.prod_eta_eq_one`,
  `Papers.arxiv_2406_01111.SplitRecurrenceFamily.eta_diag_isBigO`,
  `Papers.arxiv_2406_01111.SplitRecurrenceFamily.eta_offDiag_isBigTheta`:
  conjugate factors $\eta_j^{(i)}(n)$ and Equations (4)–(5).
- `Papers.arxiv_2406_01111.schur_irreducible_prod_sub_one`,
  `Papers.arxiv_2406_01111.SplitRecurrenceFamily.FieldK`,
  `Papers.arxiv_2406_01111.SplitRecurrenceFamily.realEmbeddingK`,
  `Papers.arxiv_2406_01111.SplitRecurrenceFamily.finrank_and_isTotallyReal_fieldK`:
  irreducibility of $f_n(X, 1)$ and the totally real degree-$d$ number field $K_n$.
- `Papers.arxiv_2406_01111.errata_lem_rootapprox_neg_deltaLast_counterexample`,
  `Papers.arxiv_2406_01111.errata_eq_etabounds_diag_counterexample`:
  standard-Lean-axioms counterexamples to `main.tex:196` and `main.tex:271`.

## Source correspondence

- `main.tex` (`\label{sec:lemmas}`, lines 189–276):
  Lemma 3 (`\label{lem:rootapprox}`), Equation (3) (`\label{eq:rootapprox_prod}`),
  Corollary 4 (`\label{cor:rootbounds}`), Equation (4) (`\label{eq:etamultiplyto1}`), and
  Equation (5) (`\label{eq:etabounds}`).

## Formalization Notes

See `README.md` (`## Formalization Notes`): `main.tex:196, 272` omit
$|\cdot|$ around $\delta_d$ (repaired in `gammaEps` / `eta_offDiag_isBigTheta`), and
`main.tex:267, 271` claim a uniform diagonal bound
$O((\gamma_2 \cdots \gamma_{d-2} \gamma^2)^{-n})$ that fails for $i \in \{d - 1, d\}$ when
$d = 4$ (repaired in `eta_diag_isBigO` via $\gamma_\epsilon(i)^{-n}$).
-/

@[expose] public section

namespace Papers.arxiv_2406_01111

open Polynomial

/-! ### Schur Irreducibility for Split-Minus-One Integer Polynomials -/

/-- **Schur's irreducibility criterion**: for $d \ge 2$ and pairwise distinct integers
$a_0, \dots, a_{d-1}$, the monic polynomial $\prod_{i=0}^{d-1} (X - a_i) - 1 \in \mathbb{Z}[X]$
is irreducible over $\mathbb{Z}$. -/
theorem schur_irreducible_prod_sub_one {d : ℕ} (hd : 2 ≤ d) {a : Fin d → ℤ}
    (ha : Function.Injective a) :
    Irreducible (thueSplitUnivar d (fun i _ ↦ a i) 0) := by
  set f : ℤ[X] := thueSplitUnivar d (fun i _ ↦ a i) 0
  have hf_monic : f.Monic := thueSplitUnivar_monic (by omega) _ 0
  have hf_deg : f.natDegree = d := natDegree_thueSplitUnivar d _ 0
  rw [irreducible_iff]
  refine ⟨?_, ?_⟩
  · intro hu
    have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro g h hgh
    have hg0 : g ≠ 0 := by rintro rfl; rw [zero_mul] at hgh; exact hf_monic.ne_zero hgh
    have hh0 : h ≠ 0 := by rintro rfl; rw [mul_zero] at hgh; exact hf_monic.ne_zero hgh
    have hdeg_sum : g.natDegree + h.natDegree = d := by
      rw [← Polynomial.natDegree_mul hg0 hh0, ← hgh, hf_deg]
    by_cases hgd : g.natDegree = 0
    · left
      have hlc_prod : g.leadingCoeff * h.leadingCoeff = 1 := by
        rw [← Polynomial.leadingCoeff_mul, ← hgh]
        exact hf_monic
      have hgu : IsUnit (g.coeff 0) := by
        rw [← hgd, ← Polynomial.leadingCoeff]
        exact IsUnit.of_mul_eq_one _ hlc_prod
      rw [Polynomial.eq_C_of_natDegree_eq_zero hgd]
      exact Polynomial.isUnit_C.mpr hgu
    · by_cases hhd : h.natDegree = 0
      · right
        have hlc_prod : g.leadingCoeff * h.leadingCoeff = 1 := by
          rw [← Polynomial.leadingCoeff_mul, ← hgh]
          exact hf_monic
        have hhu : IsUnit (h.coeff 0) := by
          rw [← hhd, ← Polynomial.leadingCoeff]
          exact IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact hlc_prod)
        rw [Polynomial.eq_C_of_natDegree_eq_zero hhd]
        exact Polynomial.isUnit_C.mpr hhu
      · exfalso
        have hroots : ∀ i : Fin d, (g + h).IsRoot (a i) := by
          intro i
          rw [Polynomial.IsRoot, Polynomial.eval_add]
          have heval : g.eval (a i) * h.eval (a i) = -1 := by
            rw [← Polynomial.eval_mul, ← hgh]
            exact eval_thueSplitUnivar_G d (fun j _ ↦ a j) 0 i
          have hgu : IsUnit (g.eval (a i)) :=
            IsUnit.of_mul_eq_one (-h.eval (a i)) (by linear_combination -heval)
          rcases Int.isUnit_iff.mp hgu with hg1 | hgm1
          · have hh1 : h.eval (a i) = -1 := by linear_combination heval - hg1 * h.eval (a i)
            linarith
          · have hh1 : h.eval (a i) = 1 := by linear_combination -heval + hgm1 * h.eval (a i)
            linarith
        have hsum0 : g + h = 0 := by
          by_contra hne
          have hcard : Fintype.card (Fin d) ≤ (g + h).roots.card := by
            have hsub : Finset.univ.image a ⊆ (g + h).roots.toFinset := by
              intro x hx
              rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
              exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hroots i))
            calc Fintype.card (Fin d) = (Finset.univ.image a).card :=
                  (Finset.card_image_of_injective _ ha).symm
              _ ≤ (g + h).roots.toFinset.card := Finset.card_le_card hsub
              _ ≤ (g + h).roots.card := Multiset.toFinset_card_le _
          have hle_deg : (g + h).roots.card ≤ (g + h).natDegree := Polynomial.card_roots' _
          have hdeg_lt : (g + h).natDegree < d := by
            calc (g + h).natDegree ≤ max g.natDegree h.natDegree := Polynomial.natDegree_add_le _ _
              _ < d := max_lt (by omega) (by omega)
          rw [Fintype.card_fin] at hcard
          omega
        have hh_eq : h = -g := eq_neg_of_add_eq_zero_right hsum0
        have hlc : g.leadingCoeff * h.leadingCoeff = 1 := by
          rw [← Polynomial.leadingCoeff_mul, ← hgh]
          exact hf_monic
        rw [hh_eq, Polynomial.leadingCoeff_neg, mul_neg] at hlc
        have hsq : 0 ≤ g.leadingCoeff ^ 2 := sq_nonneg _
        linarith

private theorem finset_one_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

namespace SplitRecurrenceFamily

variable {d : ℕ} (F : SplitRecurrenceFamily d)

/-! ### Error Exponents $\gamma_\epsilon(i)$ and Factor Products $D_i(n)$ -/

/-- The error-term exponential growth base $\gamma_\epsilon(i)$ from Lemma 3 (`lem:rootapprox`):
$\gamma_i^i (\prod_{k=i+1}^{d-3} \gamma_k) \gamma^2$ for $i < d - 2$, and
$\gamma^{d-2} |\delta_{d-1}|$ for $i \in \{d - 2, d - 1\}$. -/
noncomputable def gammaEps (i : Fin d) : ℝ :=
  if i.1 < d - 2 then
    (F.γ i) ^ i.1 *
      (∏ k ∈ Finset.univ.filter fun k : Fin d ↦ i.1 < k.1 ∧ k.1 < d - 2, F.γ k) *
      F.topRoot ^ 2
  else
    F.topRoot ^ (d - 2) * |F.δLast|

theorem gammaEps_def (i : Fin d) :
    F.gammaEps i =
      if i.1 < d - 2 then
        (F.γ i) ^ i.1 *
          (∏ k ∈ Finset.univ.filter fun k : Fin d ↦ i.1 < k.1 ∧ k.1 < d - 2, F.γ k) *
          F.topRoot ^ 2
      else
        F.topRoot ^ (d - 2) * |F.δLast| := rfl

/-- The uniform diagonal error base $\gamma_1 \cdots \gamma_{d-3} \gamma^2$ from Equation (5)
(`eq:etabounds`). -/
noncomputable def gammaEpsBase : ℝ :=
  (∏ k ∈ Finset.univ.filter fun k : Fin d ↦ 1 ≤ k.1 ∧ k.1 < d - 2, F.γ k) * F.topRoot ^ 2

/-- Every dominant root $\gamma_k$ with $k \ge 1$ satisfies $1 \le \gamma_k$. -/
theorem one_le_γ_of_one_le {k : Fin d} (hk : 1 ≤ k.1) : 1 ≤ F.γ k :=
  ((F.dominant k).abs_isBigTheta_and_one_le (F.γ_pos_of_one_le hk)).2

/-- Positivity of `gammaEps F i` for all $i$. -/
theorem gammaEps_pos (i : Fin d) : 0 < F.gammaEps i := by
  unfold gammaEps
  split_ifs with hi
  · have h1 : 0 < (F.γ i) ^ i.1 := by
      rcases eq_or_ne i.1 0 with h0 | h0
      · rw [h0, pow_zero]; exact zero_lt_one
      · exact pow_pos (F.γ_pos_of_one_le (by omega)) i.1
    have h2 : 0 < ∏ k ∈ Finset.univ.filter fun k : Fin d ↦ i.1 < k.1 ∧ k.1 < d - 2, F.γ k :=
      Finset.prod_pos fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact F.γ_pos_of_one_le (by omega)
    exact mul_pos (mul_pos h1 h2) (pow_pos F.topRoot_pos 2)
  · exact mul_pos (pow_pos F.topRoot_pos _) F.abs_δLast_pos

/-- Strict bound `F.topRoot < F.gammaEps i`. -/
theorem topRoot_lt_gammaEps (i : Fin d) : F.topRoot < F.gammaEps i := by
  have hd := F.hd
  have htop := F.one_le_anteRoot_and_one_lt_topRoot.2
  unfold gammaEps
  split_ifs with hi
  · have h1 : 1 ≤ (F.γ i) ^ i.1 := by
      rcases eq_or_ne i.1 0 with h0 | h0
      · rw [h0, pow_zero]
      · exact one_le_pow₀ (F.one_le_γ_of_one_le (by omega))
    have h2 : 1 ≤ ∏ k ∈ Finset.univ.filter fun k : Fin d ↦ i.1 < k.1 ∧ k.1 < d - 2, F.γ k :=
      finset_one_le_prod _ _ fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact F.one_le_γ_of_one_le (by omega)
    have hsq : F.topRoot < F.topRoot ^ 2 := by nlinarith
    calc F.topRoot < F.topRoot ^ 2 := hsq
      _ = 1 * 1 * F.topRoot ^ 2 := by ring
      _ ≤ (F.γ i) ^ i.1 *
          (∏ k ∈ Finset.univ.filter fun k : Fin d ↦ i.1 < k.1 ∧ k.1 < d - 2, F.γ k) *
          F.topRoot ^ 2 := by
        gcongr
  · have hd2 : d - 2 = (d - 3) + 1 := by omega
    rw [hd2, pow_succ, mul_assoc]
    have hpow : F.topRoot ≤ F.topRoot ^ (d - 3) := by
      have hd3 : 1 ≤ d - 3 := by omega
      calc F.topRoot = F.topRoot ^ 1 := (pow_one _).symm
        _ ≤ F.topRoot ^ (d - 3) := pow_le_pow_right₀ htop.le hd3
    calc F.topRoot ≤ F.topRoot ^ (d - 3) := hpow
      _ = F.topRoot ^ (d - 3) * 1 := (mul_one _).symm
      _ < F.topRoot ^ (d - 3) * (F.topRoot * |F.δLast|) :=
        mul_lt_mul_of_pos_left F.one_lt_topRoot_mul_abs_δLast (pow_pos F.topRoot_pos _)

/-- `1 < F.gammaEps i` for all $i$. -/
theorem one_lt_gammaEps (i : Fin d) : 1 < F.gammaEps i :=
  lt_trans F.one_le_anteRoot_and_one_lt_topRoot.2 (F.topRoot_lt_gammaEps i)

/-- The denominator product $D_i(n) = \prod_{k \ne i} (G_i(n) - G_k(n)) \in \mathbb{Z}$. -/
def diffProd (i : Fin d) (n : ℕ) : ℤ :=
  ∏ k ∈ Finset.univ.erase i, (F.G i n - F.G k n)

private theorem prod_isBigOmegaSeq {ι : Type*} (s : Finset ι) (f g : ι → ℕ → ℝ)
    (hg : ∀ k ∈ s, ∀ n, 0 ≤ g k n) (h : ∀ k ∈ s, IsBigOmegaSeq (f k) (g k)) :
    IsBigOmegaSeq (fun n ↦ ∏ k ∈ s, f k n) (fun n ↦ ∏ k ∈ s, g k n) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, 0, fun _ _ ↦ by simp⟩
  | @insert a s ha ih =>
    obtain ⟨c₁, hc₁, n₁, hn₁⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨c₂, hc₂, n₂, hn₂⟩ := ih
      (fun k hk ↦ hg k (Finset.mem_insert_of_mem hk))
      (fun k hk ↦ h k (Finset.mem_insert_of_mem hk))
    refine ⟨c₁ * c₂, mul_pos hc₁ hc₂, max n₁ n₂, fun n hn ↦ ?_⟩
    dsimp only
    rw [Finset.prod_insert ha, Finset.prod_insert ha, abs_mul]
    have h1 := hn₁ n (le_of_max_le_left hn)
    have h2 := hn₂ n (le_of_max_le_right hn)
    dsimp only at h1 h2
    calc c₁ * c₂ * (g a n * ∏ k ∈ s, g k n)
        = (c₁ * g a n) * (c₂ * ∏ k ∈ s, g k n) := by ring
      _ ≤ |f a n| * |∏ k ∈ s, f k n| :=
        mul_le_mul h1 h2 (mul_nonneg hc₂.le (Finset.prod_nonneg fun k hk ↦
          hg k (Finset.mem_insert_of_mem hk) n))
          ((mul_nonneg hc₁.le (hg a (Finset.mem_insert_self a s) n)).trans h1)

private theorem prod_isBigOSeq {ι : Type*} (s : Finset ι) (f g : ι → ℕ → ℝ)
    (hg : ∀ k ∈ s, ∀ n, 0 ≤ g k n) (h : ∀ k ∈ s, IsBigOSeq (f k) (g k)) :
    IsBigOSeq (fun n ↦ ∏ k ∈ s, f k n) (fun n ↦ ∏ k ∈ s, g k n) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, 0, fun _ _ ↦ by simp⟩
  | @insert a s ha ih =>
    obtain ⟨c₁, hc₁, n₁, hn₁⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨c₂, hc₂, n₂, hn₂⟩ := ih
      (fun k hk ↦ hg k (Finset.mem_insert_of_mem hk))
      (fun k hk ↦ h k (Finset.mem_insert_of_mem hk))
    refine ⟨c₁ * c₂, mul_pos hc₁ hc₂, max n₁ n₂, fun n hn ↦ ?_⟩
    dsimp only
    rw [Finset.prod_insert ha, Finset.prod_insert ha, abs_mul]
    have h1 := hn₁ n (le_of_max_le_left hn)
    have h2 := hn₂ n (le_of_max_le_right hn)
    dsimp only at h1 h2
    calc |f a n| * |∏ k ∈ s, f k n|
        ≤ (c₁ * g a n) * (c₂ * ∏ k ∈ s, g k n) :=
          mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hc₁.le (hg a (Finset.mem_insert_self a s) n))
      _ = c₁ * c₂ * (g a n * ∏ k ∈ s, g k n) := by ring

/-- The product of the pairwise root bases over $k \ne i$ equals `F.gammaEps i`. -/
theorem prod_pairBase_eq_gammaEps (i : Fin d) :
    (∏ k ∈ Finset.univ.erase i,
      if ({i.1, k.1} : Set ℕ) = {d - 2, d - 1} then |F.δLast| else max (F.γ i) (F.γ k)) =
      F.gammaEps i := by
  have hd := F.hd
  unfold gammaEps
  split_ifs with hi
  · have hno : ∀ k ∈ Finset.univ.erase i, ({i.1, k.1} : Set ℕ) ≠ {d - 2, d - 1} := by
      intro k _ hset
      have hmem : i.1 ∈ ({d - 2, d - 1} : Set ℕ) := by rw [← hset]; simp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      omega
    have hsimp : (∏ k ∈ Finset.univ.erase i,
        if ({i.1, k.1} : Set ℕ) = {d - 2, d - 1} then |F.δLast| else max (F.γ i) (F.γ k)) =
        ∏ k ∈ Finset.univ.erase i, max (F.γ i) (F.γ k) :=
      Finset.prod_congr rfl fun k hk ↦ ite_eq_right (hno k hk)
    rw [hsimp]
    let A := Finset.univ.filter fun k : Fin d ↦ k.1 < i.1
    let B := Finset.univ.filter fun k : Fin d ↦ i.1 < k.1 ∧ k.1 < d - 2
    let C := Finset.univ.filter fun k : Fin d ↦ d - 2 ≤ k.1
    have herase : Finset.univ.erase i = A ∪ B ∪ C := by
      ext k
      simp only [A, B, C, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_filter, true_and]
      constructor
      · intro hki
        have hne : k.1 ≠ i.1 := Fin.val_ne_of_ne hki
        omega
      · intro hk hki
        subst hki
        omega
    have hAB : Disjoint A B := Finset.disjoint_filter.mpr fun k _ h1 h2 ↦ by omega
    have hABC : Disjoint (A ∪ B) C := by
      rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_filter.mpr fun k _ h1 h2 ↦ by omega,
        Finset.disjoint_filter.mpr fun k _ h1 h2 ↦ by omega⟩
    rw [herase, Finset.prod_union hABC, Finset.prod_union hAB]
    have hA_prod : ∏ k ∈ A, max (F.γ i) (F.γ k) = (F.γ i) ^ i.1 := by
      have hA_eq : ∏ k ∈ A, max (F.γ i) (F.γ k) = ∏ _k ∈ A, F.γ i := by
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact max_eq_left (F.γ_monotone (Nat.le_of_lt hk))
      have hA_card : A.card = i.1 := by
        have himg : A.image Fin.val = Finset.range i.1 := by
          ext x
          simp only [A, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range]
          exact ⟨fun ⟨k, hk, hkx⟩ ↦ hkx ▸ hk, fun hx ↦ ⟨⟨x, by omega⟩, hx, rfl⟩⟩
        rw [← Finset.card_image_of_injective A Fin.val_injective, himg, Finset.card_range]
      rw [hA_eq, Finset.prod_const, hA_card]
    have hB_prod : ∏ k ∈ B, max (F.γ i) (F.γ k) = ∏ k ∈ B, F.γ k := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact max_eq_right (F.γ_monotone (Nat.le_of_lt hk.1))
    have hC_prod : ∏ k ∈ C, max (F.γ i) (F.γ k) = F.topRoot ^ 2 := by
      have hC_eq : ∏ k ∈ C, max (F.γ i) (F.γ k) = ∏ _k ∈ C, F.topRoot := by
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        have hik : F.γ i ≤ F.topRoot :=
          F.γ_monotone (Fin.mk_le_mk.mpr (by omega))
        have hkt : F.γ k = F.topRoot := by
          have hk_cases : k.1 = d - 2 ∨ k.1 = d - 1 := by omega
          rcases hk_cases with h2 | h1
          · rw [show k = ⟨d - 2, by omega⟩ from Fin.ext h2, F.γ_penult_eq_last, topRoot_def]
          · rw [show k = ⟨d - 1, by omega⟩ from Fin.ext h1, topRoot_def]
        rw [hkt, max_eq_right hik]
      have hC_card : C.card = 2 := by
        have hC_pair : C = {⟨d - 2, by omega⟩, ⟨d - 1, by omega⟩} := by
          ext k
          simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff]
          omega
        rw [hC_pair, Finset.card_pair (by
          intro h; have := congrArg Fin.val h; dsimp at this; omega)]
      rw [hC_eq, Finset.prod_const, hC_card]
    rw [hA_prod, hB_prod, hC_prod]
  · have hi_cases : i.1 = d - 2 ∨ i.1 = d - 1 := by omega
    let jOther : Fin d := if i.1 = d - 2 then ⟨d - 1, by omega⟩ else ⟨d - 2, by omega⟩
    have hj_ne : jOther ≠ i := by
      intro h
      have := congrArg Fin.val h
      dsimp [jOther] at this
      split_ifs at this <;> simp only at this <;> omega
    have hj_mem : jOther ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ _ hj_mem]
    have hj_pair : ({i.1, jOther.1} : Set ℕ) = {d - 2, d - 1} := by
      ext x
      simp only [jOther, Set.mem_insert_iff, Set.mem_singleton_iff]
      split_ifs with h
      · simp only [h]
      · simp only; omega
    rw [ite_eq_left hj_pair, mul_comm]
    congr 1
    let S := (Finset.univ.erase i).erase jOther
    have hS_eq : ∏ k ∈ S,
        (if ({i.1, k.1} : Set ℕ) = {d - 2, d - 1} then |F.δLast| else max (F.γ i) (F.γ k)) =
        ∏ _k ∈ S, F.topRoot := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      simp only [S, Finset.mem_erase, Finset.mem_univ, and_true] at hk
      have hk_lt : k.1 < d - 2 := by
        have h1 : k.1 ≠ jOther.1 := Fin.val_ne_of_ne hk.1
        have h2 : k.1 ≠ i.1 := Fin.val_ne_of_ne hk.2
        dsimp [jOther] at h1
        split_ifs at h1 <;> simp only at h1 <;> omega
      have hnp : ({i.1, k.1} : Set ℕ) ≠ {d - 2, d - 1} := by
        intro hset
        have hmem : k.1 ∈ ({d - 2, d - 1} : Set ℕ) := by rw [← hset]; simp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        omega
      rw [ite_eq_right hnp]
      have hit : F.γ i = F.topRoot := by
        rcases hi_cases with h2 | h1
        · rw [show i = ⟨d - 2, by omega⟩ from Fin.ext h2, F.γ_penult_eq_last, topRoot_def]
        · rw [show i = ⟨d - 1, by omega⟩ from Fin.ext h1, topRoot_def]
      have hkt : F.γ k ≤ F.topRoot :=
        F.γ_monotone (Fin.mk_le_mk.mpr (by omega))
      rw [hit, max_eq_left hkt]
    have hS_card : S.card = d - 2 := by
      have h1 : (Finset.univ.erase i).card = d - 1 := by simp
      have h2 : S.card = (Finset.univ.erase i).card - 1 := Finset.card_erase_of_mem hj_mem
      omega
    rw [hS_eq, Finset.prod_const, hS_card]

/-- Equation (2) product consequence: $|D_i(n)| = \Omega(\gamma_\epsilon(i)^n)$. -/
theorem abs_diffProd_isBigOmega (i : Fin d) :
    IsBigOmegaSeq (fun n ↦ (F.diffProd i n : ℝ)) (fun n ↦ (F.gammaEps i) ^ n) := by
  let b : Fin d → ℝ := fun k ↦
    if ({i.1, k.1} : Set ℕ) = {d - 2, d - 1} then |F.δLast| else max (F.γ i) (F.γ k)
  have hb_nonneg : ∀ k ∈ Finset.univ.erase i, ∀ n : ℕ, 0 ≤ (b k) ^ n := by
    intro k _ n
    dsimp [b]
    split_ifs
    · exact pow_nonneg (abs_nonneg _) n
    · exact pow_nonneg (le_max_of_le_left (F.γ_nonneg i)) n
  have hprod := prod_isBigOmegaSeq (Finset.univ.erase i)
    (fun k n ↦ (F.G i n : ℝ) - (F.G k n : ℝ)) (fun k n ↦ (b k) ^ n) hb_nonneg fun k hk ↦ by
      have hki : i ≠ k := (Finset.mem_erase.mp hk).1.symm
      have h := F.abs_G_sub_G_isBigOmega hki
      dsimp [b]
      split_ifs at h ⊢ <;> exact h
  have heq_f : (fun n ↦ (F.diffProd i n : ℝ)) =
      fun n ↦ ∏ k ∈ Finset.univ.erase i, ((F.G i n : ℝ) - (F.G k n : ℝ)) := by
    ext n; simp [diffProd]
  have heq_g : (fun n ↦ (F.gammaEps i) ^ n) =
      fun n ↦ ∏ k ∈ Finset.univ.erase i, (b k) ^ n := by
    ext n
    rw [← F.prod_pairBase_eq_gammaEps i, Finset.prod_pow]
  rw [heq_f, heq_g]
  exact hprod

/-- Upper bound $|G_i(n) - G_j(n)| = O(\text{pairBase}(i, j)^n)$. -/
theorem abs_G_sub_G_isBigO {i j : Fin d} (hij : i ≠ j) :
    IsBigOSeq (fun n ↦ (F.G i n : ℝ) - (F.G j n : ℝ))
      (fun n ↦ (if ({i.1, j.1} : Set ℕ) = {d - 2, d - 1} then |F.δLast|
        else max (F.γ i) (F.γ j)) ^ n) := by
  have hd := F.hd
  split_ifs with hpair
  · have hcases : (i.1 = d - 2 ∧ j.1 = d - 1) ∨ (i.1 = d - 1 ∧ j.1 = d - 2) := by
      have hi : i.1 ∈ ({d - 2, d - 1} : Set ℕ) := by rw [← hpair]; simp
      have hj : j.1 ∈ ({d - 2, d - 1} : Set ℕ) := by rw [← hpair]; simp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
      have hij' : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
      omega
    have hdiff_last : IsBigOSeq
        (fun n ↦ (F.G ⟨d - 1, by omega⟩ n : ℝ) - (F.G ⟨d - 2, by omega⟩ n : ℝ))
        (fun n ↦ |F.δLast| ^ n) := by
      obtain ⟨_, _, _, _, ⟨h0, _⟩ | ⟨_, hh0, ρ₁, hρ₁0, hρ₁δ, hrem₁⟩⟩ := F.twoTermLast
      · exact absurd h0 F.δLast_ne_zero
      obtain ⟨_, _, _, _, hpen_cases⟩ := F.twoTermPenult
      have hpen_rem : IsBigOSeq
          (fun n ↦ (F.G ⟨d - 2, by omega⟩ n : ℝ) - F.topCoeff * F.topRoot ^ n)
          (fun n ↦ |F.δLast| ^ n) := by
        rcases hpen_cases with ⟨_, _, n₀, hn₀⟩ | ⟨_, hhp0, ρ₂, hρ₂0, hρ₂δ, hrem₂⟩
        · refine ⟨1, zero_lt_one, n₀, fun n hn ↦ ?_⟩
          dsimp only
          have heq : (F.G ⟨d - 2, by omega⟩ n : ℝ) = F.topCoeff * F.topRoot ^ n := by
            simpa [topCoeff_def, topRoot_def, F.g_penult_eq_last, F.γ_penult_eq_last] using hn₀ n hn
          rw [heq, sub_self, abs_zero]
          exact mul_nonneg zero_le_one (pow_nonneg (abs_nonneg _) n)
        · have hsplit :
              (fun n ↦ (F.G ⟨d - 2, by omega⟩ n : ℝ) - F.topCoeff * F.topRoot ^ n) =
              fun n ↦ ((F.G ⟨d - 2, by omega⟩ n : ℝ) -
                F.g ⟨d - 2, by omega⟩ * F.γ ⟨d - 2, by omega⟩ ^ n - F.hPenult * F.δPenult ^ n) +
                F.hPenult * F.δPenult ^ n := by
            ext n
            simp only [topCoeff_def, topRoot_def, F.g_penult_eq_last, F.γ_penult_eq_last]
            ring
          rw [hsplit]
          refine IsBigOSeq.add ?_ ?_
          · obtain ⟨c, hc, n₁, hn₁⟩ := hrem₂
            exact ⟨c, hc, n₁, fun n hn ↦ (hn₁ n hn).trans
              (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ hρ₂0 (hρ₂δ.trans F.abs_δPenult_lt_abs_δLast).le n) hc.le)⟩
          · refine ⟨|F.hPenult|, abs_pos.mpr hhp0, 0, fun n _ ↦ ?_⟩
            dsimp only
            rw [abs_mul, abs_pow]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (abs_nonneg _) F.abs_δPenult_lt_abs_δLast.le n) (abs_nonneg _)
      have hdecomp :
          (fun n ↦ (F.G ⟨d - 1, by omega⟩ n : ℝ) - (F.G ⟨d - 2, by omega⟩ n : ℝ)) =
          fun n ↦ ((F.G ⟨d - 1, by omega⟩ n : ℝ) - F.topCoeff * F.topRoot ^ n -
            F.hLast * F.δLast ^ n) +
            (F.hLast * F.δLast ^ n +
              (-((F.G ⟨d - 2, by omega⟩ n : ℝ) - F.topCoeff * F.topRoot ^ n))) := by
        ext n; ring
      rw [hdecomp]
      refine IsBigOSeq.add ?_ (IsBigOSeq.add ?_ ?_)
      · obtain ⟨c, hc, n₁, hn₁⟩ := hrem₁
        refine ⟨c, hc, n₁, fun n hn ↦ ?_⟩
        dsimp only
        have h1 : |(F.G ⟨d - 1, by omega⟩ n : ℝ) - F.topCoeff * F.topRoot ^ n -
            F.hLast * F.δLast ^ n| ≤ c * ρ₁ ^ n := by
          simpa [topCoeff_def, topRoot_def] using hn₁ n hn
        exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ₁0 hρ₁δ.le n) hc.le)
      · refine ⟨|F.hLast|, abs_pos.mpr hh0, 0, fun n _ ↦ ?_⟩
        dsimp only
        rw [abs_mul, abs_pow]
      · obtain ⟨c, hc, n₁, hn₁⟩ := hpen_rem
        refine ⟨c, hc, n₁, fun n hn ↦ ?_⟩
        dsimp only
        rw [abs_neg]
        exact hn₁ n hn
    rcases hcases with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · rw [show i = ⟨d - 2, by omega⟩ from Fin.ext hi,
        show j = ⟨d - 1, by omega⟩ from Fin.ext hj]
      obtain ⟨c, hc, n₀, hn₀⟩ := hdiff_last
      refine ⟨c, hc, n₀, fun n hn ↦ ?_⟩
      dsimp only
      rw [abs_sub_comm]
      exact hn₀ n hn
    · rw [show i = ⟨d - 1, by omega⟩ from Fin.ext hi,
        show j = ⟨d - 2, by omega⟩ from Fin.ext hj]
      exact hdiff_last
  · have hGi : IsBigOSeq (fun n ↦ (F.G i n : ℝ)) (fun n ↦ (max (F.γ i) (F.γ j)) ^ n) := by
      by_cases hγ : F.γ i = 0
      · obtain ⟨_, ⟨_, _, n₀, hn₀⟩ | ⟨hpos, _⟩⟩ := F.dominant i
        · refine ⟨1, zero_lt_one, n₀, fun n hn ↦ ?_⟩
          dsimp only
          simp [hn₀ n hn, pow_nonneg (le_max_of_le_left (F.γ_nonneg i)) n]
        · exact absurd hγ hpos.ne'
      · have hpos : 0 < F.γ i := lt_of_le_of_ne (F.γ_nonneg i) (Ne.symm hγ)
        obtain ⟨c, hc, n₀, hn₀⟩ := ((F.dominant i).abs_isBigTheta_and_one_le hpos).1.1
        refine ⟨c, hc, n₀, fun n hn ↦ (hn₀ n hn).trans ?_⟩
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (F.γ_nonneg i) (le_max_left _ _) n) hc.le
    have hGj : IsBigOSeq (fun n ↦ -(F.G j n : ℝ)) (fun n ↦ (max (F.γ i) (F.γ j)) ^ n) := by
      by_cases hγ : F.γ j = 0
      · obtain ⟨_, ⟨_, _, n₀, hn₀⟩ | ⟨hpos, _⟩⟩ := F.dominant j
        · refine ⟨1, zero_lt_one, n₀, fun n hn ↦ ?_⟩
          dsimp only
          simp [hn₀ n hn, pow_nonneg (le_max_of_le_right (F.γ_nonneg j)) n]
        · exact absurd hγ hpos.ne'
      · have hpos : 0 < F.γ j := lt_of_le_of_ne (F.γ_nonneg j) (Ne.symm hγ)
        obtain ⟨c, hc, n₀, hn₀⟩ := ((F.dominant j).abs_isBigTheta_and_one_le hpos).1.1
        refine ⟨c, hc, n₀, fun n hn ↦ ?_⟩
        dsimp only
        rw [abs_neg]
        exact (hn₀ n hn).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (F.γ_nonneg j) (le_max_right _ _) n) hc.le)
    have hsub : (fun n ↦ (F.G i n : ℝ) - (F.G j n : ℝ)) =
        fun n ↦ (F.G i n : ℝ) + (-(F.G j n : ℝ)) := by
      ext n; ring
    rw [hsub]
    exact hGi.add hGj

/-- $|D_i(n)| = \Theta(\gamma_\epsilon(i)^n)$. -/
theorem abs_diffProd_isBigTheta (i : Fin d) :
    IsBigThetaSeq (fun n ↦ (F.diffProd i n : ℝ)) (fun n ↦ (F.gammaEps i) ^ n) := by
  refine ⟨?_, F.abs_diffProd_isBigOmega i⟩
  let b : Fin d → ℝ := fun k ↦
    if ({i.1, k.1} : Set ℕ) = {d - 2, d - 1} then |F.δLast| else max (F.γ i) (F.γ k)
  have hb_nonneg : ∀ k ∈ Finset.univ.erase i, ∀ n : ℕ, 0 ≤ (b k) ^ n := by
    intro k _ n
    dsimp [b]
    split_ifs
    · exact pow_nonneg (abs_nonneg _) n
    · exact pow_nonneg (le_max_of_le_left (F.γ_nonneg i)) n
  have hprod := prod_isBigOSeq (Finset.univ.erase i)
    (fun k n ↦ (F.G i n : ℝ) - (F.G k n : ℝ)) (fun k n ↦ (b k) ^ n) hb_nonneg fun k hk ↦ by
      have hki : i ≠ k := (Finset.mem_erase.mp hk).1.symm
      have h := F.abs_G_sub_G_isBigO hki
      dsimp [b]
      split_ifs at h ⊢ <;> exact h
  have heq_f : (fun n ↦ (F.diffProd i n : ℝ)) =
      fun n ↦ ∏ k ∈ Finset.univ.erase i, ((F.G i n : ℝ) - (F.G k n : ℝ)) := by
    ext n; simp [diffProd]
  have heq_g : (fun n ↦ (F.gammaEps i) ^ n) =
      fun n ↦ ∏ k ∈ Finset.univ.erase i, (b k) ^ n := by
    ext n
    rw [← F.prod_pairBase_eq_gammaEps i, Finset.prod_pow]
  rw [heq_f, heq_g]
  exact hprod

/-! ### Lemma 3 (`lem:rootapprox`): Real Roots and Asymptotic Expansions -/

/-- Auxiliary IVT witness: for each $i$, there exist $C > 0$ and $n_0$ such that for all
$n \ge n_0$, $D_i(n) \ne 0$ and $f_n(X, 1)$ has a real root $\alpha$ within
$C \gamma_\epsilon(i)^{-n} / |D_i(n)|$ of $G_i(n) + 1 / D_i(n)$, and within $1/4$ of $G_i(n)$. -/
theorem exists_real_root_near_G (i : Fin d) :
    ∃ C > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      F.diffProd i n ≠ 0 ∧
      ∃ α : ℝ,
        ((thueSplitUnivar d F.G n).map (Int.castRingHom ℝ)).IsRoot α ∧
        |α - ((F.G i n : ℝ) + 1 / (F.diffProd i n : ℝ))| ≤
          C * ((F.gammaEps i)⁻¹) ^ n / |(F.diffProd i n : ℝ)| ∧
        |α - (F.G i n : ℝ)| ≤ 1 / 4 := by
  obtain ⟨cD, hcD, nD, hnD⟩ := F.abs_diffProd_isBigOmega i
  obtain ⟨nInj, hnInj⟩ := F.eventually_injective_G
  have hγe_gt1 : 1 < F.gammaEps i := F.one_lt_gammaEps i
  have hγe_pos : 0 < F.gammaEps i := F.gammaEps_pos i
  have hγe_inv_lt1 : (F.gammaEps i)⁻¹ < 1 := (inv_lt_one₀ hγe_pos).mpr hγe_gt1
  have hγe_inv_le1 : (F.gammaEps i)⁻¹ ≤ 1 := hγe_inv_lt1.le
  let C : ℝ := 2 ^ (d + 2) / cD + 2
  have hC_pos : 0 < C := by positivity
  obtain ⟨n₁, hn₁⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (2 * (C + 1)) by positivity)
    hγe_inv_lt1
  obtain ⟨n₂, hn₂⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < cD / 8 by positivity)
    hγe_inv_lt1
  refine ⟨C, hC_pos, max (max nD nInj) (max n₁ n₂), fun n hn ↦ ?_⟩
  have hn_nD : nD ≤ n := le_trans (le_max_left _ _) (le_of_max_le_left hn)
  have hn_nInj : nInj ≤ n := le_trans (le_max_right _ _) (le_of_max_le_left hn)
  have hn_n1 : n₁ ≤ n := le_trans (le_max_left _ _) (le_of_max_le_right hn)
  have hn_n2 : n₂ ≤ n := le_trans (le_max_right _ _) (le_of_max_le_right hn)
  have hD_ge : cD * (F.gammaEps i) ^ n ≤ |(F.diffProd i n : ℝ)| := by
    have := hnD n hn_nD; simpa using this
  have hD_pos : 0 < |(F.diffProd i n : ℝ)| :=
    lt_of_lt_of_le (mul_pos hcD (pow_pos hγe_pos n)) hD_ge
  have hD_ne : F.diffProd i n ≠ 0 := by
    intro h0; simp [h0] at hD_pos
  have hD_ne_R : (F.diffProd i n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hD_ne
  refine ⟨hD_ne, ?_⟩
  let eps : ℝ := ((F.gammaEps i)⁻¹) ^ n
  have heps_pos : 0 < eps := pow_pos (inv_pos.mpr hγe_pos) n
  have heps_le1 : eps ≤ 1 / (2 * (C + 1)) :=
    (pow_le_pow_of_le_one (inv_nonneg.mpr hγe_pos.le) hγe_inv_le1 hn_n1).trans hn₁.le
  have heps_le2 : eps ≤ cD / 8 :=
    (pow_le_pow_of_le_one (inv_nonneg.mpr hγe_pos.le) hγe_inv_le1 hn_n2).trans hn₂.le
  have hCeps_le : C * eps ≤ 1 / 2 := by
    have h1 : C * eps ≤ (C + 1) * (1 / (2 * (C + 1))) :=
      mul_le_mul (by linarith) heps_le1 heps_pos.le (by positivity)
    have h2 : (C + 1) * (1 / (2 * (C + 1))) = 1 / 2 := by field_simp
    linarith
  have hD_ge_8 : 8 ≤ |(F.diffProd i n : ℝ)| := by
    have hinv : (cD / 8)⁻¹ ≤ (F.gammaEps i) ^ n := by
      have heps_eq : eps = ((F.gammaEps i) ^ n)⁻¹ := inv_pow _ _
      rw [heps_eq, ← one_div] at heps_le2
      rw [← one_div]
      simpa only [one_div_one_div] using one_div_le_one_div_of_le (by positivity) heps_le2
    calc (8 : ℝ) = cD * (cD / 8)⁻¹ := by field_simp
      _ ≤ cD * (F.gammaEps i) ^ n := mul_le_mul_of_nonneg_left hinv hcD.le
      _ ≤ |(F.diffProd i n : ℝ)| := hD_ge
  let ξ : ℝ → ℝ := fun u ↦ (F.G i n : ℝ) + (1 + u * eps) / (F.diffProd i n : ℝ)
  let P : ℝ[X] := (thueSplitUnivar d F.G n).map (Int.castRingHom ℝ)
  have hP_eval : ∀ u : ℝ, P.eval (ξ u) =
      (1 + u * eps) *
        (∏ k ∈ Finset.univ.erase i,
          (1 + (1 + u * eps) / (((F.G i n : ℝ) - (F.G k n : ℝ)) * (F.diffProd i n : ℝ)))) - 1 := by
    intro u
    have hmul_erase : (∏ k : Fin d, (ξ u - (F.G k n : ℝ))) =
        (ξ u - (F.G i n : ℝ)) * ∏ k ∈ Finset.univ.erase i, (ξ u - (F.G k n : ℝ)) :=
      (Finset.mul_prod_erase Finset.univ (fun k ↦ ξ u - (F.G k n : ℝ)) (Finset.mem_univ i)).symm
    have hP0 : P.eval (ξ u) = (∏ k : Fin d, (ξ u - (F.G k n : ℝ))) - 1 := by
      dsimp [P]
      rw [thueSplitUnivar_def, Polynomial.map_sub, Polynomial.map_prod, Polynomial.map_one]
      simp [Polynomial.eval_sub, Polynomial.eval_prod]
    rw [hP0, hmul_erase]
    have hξi : ξ u - (F.G i n : ℝ) = (1 + u * eps) / (F.diffProd i n : ℝ) := by
      dsimp [ξ]; ring
    have hD_cast : (F.diffProd i n : ℝ) =
        ∏ k ∈ Finset.univ.erase i, ((F.G i n : ℝ) - (F.G k n : ℝ)) := by
      simp [diffProd]
    have hk_ne : ∀ k ∈ Finset.univ.erase i, ((F.G i n : ℝ) - (F.G k n : ℝ)) ≠ 0 := by
      intro k hk
      have hki : F.G i n ≠ F.G k n := fun h ↦ (Finset.mem_erase.mp hk).1 ((hnInj n hn_nInj h).symm)
      exact sub_ne_zero.mpr (Int.cast_injective.ne hki)
    have hprod_factor : (∏ k ∈ Finset.univ.erase i, (ξ u - (F.G k n : ℝ))) =
        (F.diffProd i n : ℝ) *
          ∏ k ∈ Finset.univ.erase i,
            (1 + (1 + u * eps) / (((F.G i n : ℝ) - (F.G k n : ℝ)) * (F.diffProd i n : ℝ))) := by
      have hfactor : ∀ k ∈ Finset.univ.erase i,
          ξ u - (F.G k n : ℝ) = ((F.G i n : ℝ) - (F.G k n : ℝ)) *
            (1 + (1 + u * eps) / (((F.G i n : ℝ) - (F.G k n : ℝ)) * (F.diffProd i n : ℝ))) := by
        intro k hk
        have hkne := hk_ne k hk
        dsimp [ξ]
        field_simp [hkne, hD_ne_R]
        ring
      rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, ← hD_cast]
    rw [hξi, hprod_factor]
    congr 1
    field_simp
  have hprod_close : ∀ u : ℝ, |u| ≤ C →
      |∏ k ∈ Finset.univ.erase i,
        (1 + (1 + u * eps) / (((F.G i n : ℝ) - (F.G k n : ℝ)) * (F.diffProd i n : ℝ))) - 1| ≤
        (C / 2) * eps := by
    intro u hu
    have hu_eps : |u * eps| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos heps_pos]
      exact (mul_le_mul_of_nonneg_right hu heps_pos.le).trans hCeps_le
    have hnum_le : |1 + u * eps| ≤ 2 := by
      have htri : |1 + u * eps| ≤ |(1 : ℝ)| + |u * eps| := abs_add_le _ _
      rw [abs_one] at htri
      linarith
    let δ : Fin d → ℝ := fun k ↦
      (1 + u * eps) / (((F.G i n : ℝ) - (F.G k n : ℝ)) * (F.diffProd i n : ℝ))
    have hδ_le : ∀ k ∈ Finset.univ.erase i, |δ k| ≤ 2 / |(F.diffProd i n : ℝ)| := by
      intro k hk
      have hki : F.G i n ≠ F.G k n := fun h ↦ (Finset.mem_erase.mp hk).1 ((hnInj n hn_nInj h).symm)
      have hdiff1 : (1 : ℝ) ≤ |(F.G i n : ℝ) - (F.G k n : ℝ)| := by
        have hsub_ne : F.G i n - F.G k n ≠ 0 := sub_ne_zero.mpr hki
        exact_mod_cast Int.one_le_abs hsub_ne
      dsimp [δ]
      rw [abs_div, abs_mul]
      calc |1 + u * eps| / (|(F.G i n : ℝ) - (F.G k n : ℝ)| * |(F.diffProd i n : ℝ)|)
          ≤ 2 / (1 * |(F.diffProd i n : ℝ)|) := by gcongr
        _ = 2 / |(F.diffProd i n : ℝ)| := by ring
    have h2D_le1 : 2 / |(F.diffProd i n : ℝ)| ≤ 1 := by
      rw [div_le_one hD_pos]; linarith
    have hind : ∀ s : Finset (Fin d), s ⊆ Finset.univ.erase i →
        |∏ k ∈ s, (1 + δ k) - 1| ≤ ((2 : ℝ) ^ s.card - 1) * (2 / |(F.diffProd i n : ℝ)|) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s ha ih =>
        intro hs
        have ha_mem : a ∈ Finset.univ.erase i := hs (Finset.mem_insert_self a s)
        have hs' : s ⊆ Finset.univ.erase i := fun x hx ↦ hs (Finset.mem_insert_of_mem hx)
        have hih := ih hs'
        have hδa := hδ_le a ha_mem
        have hprod_le : |∏ k ∈ s, (1 + δ k)| ≤ (2 : ℝ) ^ s.card := by
          calc |∏ k ∈ s, (1 + δ k)| = ∏ k ∈ s, |1 + δ k| := Finset.abs_prod _ _
            _ ≤ ∏ _k ∈ s, (2 : ℝ) := by
              refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k hk ↦ ?_
              have hδk := (hδ_le k (hs' hk)).trans h2D_le1
              have htri : |1 + δ k| ≤ |(1 : ℝ)| + |δ k| := abs_add_le _ _
              rw [abs_one] at htri
              linarith
            _ = (2 : ℝ) ^ s.card := by simp
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
        have hid : (1 + δ a) * (∏ k ∈ s, (1 + δ k)) - 1 =
            (∏ k ∈ s, (1 + δ k) - 1) + δ a * (∏ k ∈ s, (1 + δ k)) := by ring
        rw [hid]
        calc |(∏ k ∈ s, (1 + δ k) - 1) + δ a * (∏ k ∈ s, (1 + δ k))|
            ≤ |∏ k ∈ s, (1 + δ k) - 1| + |δ a| * |∏ k ∈ s, (1 + δ k)| := by
              rw [← abs_mul]; exact abs_add_le _ _
          _ ≤ ((2 : ℝ) ^ s.card - 1) * (2 / |(F.diffProd i n : ℝ)|) +
              (2 / |(F.diffProd i n : ℝ)|) * (2 : ℝ) ^ s.card :=
            add_le_add hih (mul_le_mul hδa hprod_le (abs_nonneg _) (by positivity))
          _ = ((2 : ℝ) ^ (s.card + 1) - 1) * (2 / |(F.diffProd i n : ℝ)|) := by
            rw [pow_succ]; ring
    have hcard_le : (Finset.univ.erase i).card ≤ d := by simp
    have hinv_D : 1 / |(F.diffProd i n : ℝ)| ≤ (1 / cD) * eps := by
      have heps_eq : eps = ((F.gammaEps i) ^ n)⁻¹ := inv_pow _ _
      rw [div_le_iff₀ hD_pos, heps_eq]
      calc (1 : ℝ) = cD * cD⁻¹ := (mul_inv_cancel₀ hcD.ne').symm
        _ = (1 / cD * ((F.gammaEps i) ^ n)⁻¹) * (cD * (F.gammaEps i) ^ n) := by
            field_simp
        _ ≤ (1 / cD * ((F.gammaEps i) ^ n)⁻¹) * |(F.diffProd i n : ℝ)| :=
            mul_le_mul_of_nonneg_left hD_ge (by positivity)
    calc |∏ k ∈ Finset.univ.erase i, (1 + δ k) - 1|
        ≤ ((2 : ℝ) ^ (Finset.univ.erase i).card - 1) * (2 / |(F.diffProd i n : ℝ)|) :=
          hind _ (Finset.Subset.refl _)
      _ ≤ (2 : ℝ) ^ d * (2 / |(F.diffProd i n : ℝ)|) := by
          have hp : (2 : ℝ) ^ (Finset.univ.erase i).card - 1 ≤ (2 : ℝ) ^ d := by
            have : (2 : ℝ) ^ (Finset.univ.erase i).card ≤ (2 : ℝ) ^ d :=
              pow_le_pow_right₀ (by norm_num) hcard_le
            linarith
          exact mul_le_mul_of_nonneg_right hp (by positivity)
      _ = (2 : ℝ) ^ (d + 1) * (1 / |(F.diffProd i n : ℝ)|) := by rw [pow_succ]; ring
      _ ≤ (2 : ℝ) ^ (d + 1) * ((1 / cD) * eps) :=
          mul_le_mul_of_nonneg_left hinv_D (by positivity)
      _ = ((2 : ℝ) ^ (d + 1) / cD) * eps := by ring
      _ ≤ (C / 2) * eps := by
          have hC_half : (2 : ℝ) ^ (d + 1) / cD ≤ C / 2 := by
            have hp2 : (2 : ℝ) ^ (d + 2) = 2 * (2 : ℝ) ^ (d + 1) := by
              rw [show d + 2 = (d + 1) + 1 by omega, pow_succ]
              ring
            dsimp [C]
            rw [hp2, mul_div_assoc]
            linarith
          exact mul_le_mul_of_nonneg_right hC_half heps_pos.le
  have hP_pos : 0 < P.eval (ξ C) := by
    rw [hP_eval C]
    set prodC := ∏ k ∈ Finset.univ.erase i,
      (1 + (1 + C * eps) / (((F.G i n : ℝ) - (F.G k n : ℝ)) * (F.diffProd i n : ℝ)))
    have hprodC : |prodC - 1| ≤ (C / 2) * eps := hprod_close C (by rw [abs_of_pos hC_pos])
    have hprodC_ge : 1 - (C / 2) * eps ≤ prodC := by linarith [(abs_le.mp hprodC).1]
    have h1C_pos : 0 < 1 + C * eps := by positivity
    have hprod_ge : (1 + C * eps) * (1 - (C / 2) * eps) ≤ (1 + C * eps) * prodC :=
      mul_le_mul_of_nonneg_left hprodC_ge h1C_pos.le
    have hquad : 0 < (C / 2) * eps * (1 - C * eps) :=
      mul_pos (mul_pos (half_pos hC_pos) heps_pos) (by linarith)
    nlinarith
  have hP_neg : P.eval (ξ (-C)) < 0 := by
    rw [hP_eval (-C)]
    set prodM := ∏ k ∈ Finset.univ.erase i,
      (1 + (1 + (-C) * eps) / (((F.G i n : ℝ) - (F.G k n : ℝ)) * (F.diffProd i n : ℝ)))
    have hprodM : |prodM - 1| ≤ (C / 2) * eps :=
      hprod_close (-C) (by rw [abs_neg, abs_of_pos hC_pos])
    have hprodM_le : prodM ≤ 1 + (C / 2) * eps := by linarith [(abs_le.mp hprodM).2]
    have h1m_pos : 0 < 1 + (-C) * eps := by linarith
    have hprod_le : (1 + (-C) * eps) * prodM ≤ (1 + (-C) * eps) * (1 + (C / 2) * eps) :=
      mul_le_mul_of_nonneg_left hprodM_le h1m_pos.le
    have hsq_pos : 0 < (C * eps) ^ 2 := sq_pos_of_pos (mul_pos hC_pos heps_pos)
    have hhalf_pos : 0 < (C / 2) * eps := mul_pos (half_pos hC_pos) heps_pos
    nlinarith
  have hex_root : ∃ α ∈ Set.Icc (min (ξ (-C)) (ξ C)) (max (ξ (-C)) (ξ C)), P.eval α = 0 := by
    rcases le_total (ξ (-C)) (ξ C) with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
      exact Polynomial.intermediate_value_Icc P hle ⟨hP_neg.le, hP_pos.le⟩
    · rw [min_eq_right hle, max_eq_left hle]
      exact Polynomial.intermediate_value_Icc' P hle ⟨hP_neg.le, hP_pos.le⟩
  obtain ⟨α, hα_mem, hα_root⟩ := hex_root
  refine ⟨α, hα_root, ?_, ?_⟩
  · have hbound_ep : ∀ u : ℝ, |u| ≤ C →
        |ξ u - ((F.G i n : ℝ) + 1 / (F.diffProd i n : ℝ))| ≤
          C * eps / |(F.diffProd i n : ℝ)| := by
      intro u hu
      have hdiff : ξ u - ((F.G i n : ℝ) + 1 / (F.diffProd i n : ℝ)) =
          (u * eps) / (F.diffProd i n : ℝ) := by
        dsimp [ξ]; ring
      rw [hdiff, abs_div, abs_mul, abs_of_pos heps_pos]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu heps_pos.le) hD_pos.le
    have hL := hbound_ep (-C) (by rw [abs_neg, abs_of_pos hC_pos])
    have hR := hbound_ep C (by rw [abs_of_pos hC_pos])
    rw [abs_le] at hL hR ⊢
    rcases le_total (ξ (-C)) (ξ C) with hle | hle
    · rw [min_eq_left hle, max_eq_right hle] at hα_mem
      exact ⟨by linarith [hα_mem.1, hL.1], by linarith [hα_mem.2, hR.2]⟩
    · rw [min_eq_right hle, max_eq_left hle] at hα_mem
      exact ⟨by linarith [hα_mem.1, hR.1], by linarith [hα_mem.2, hL.2]⟩
  · have hbound_G : ∀ u : ℝ, |u| ≤ C → |ξ u - (F.G i n : ℝ)| ≤ 1 / 4 := by
      intro u hu
      have hdiff : ξ u - (F.G i n : ℝ) = (1 + u * eps) / (F.diffProd i n : ℝ) := by
        dsimp [ξ]; ring
      have hu_eps : |u * eps| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_pos heps_pos]
        exact (mul_le_mul_of_nonneg_right hu heps_pos.le).trans hCeps_le
      have hnum : |1 + u * eps| ≤ 2 := by
        have htri : |1 + u * eps| ≤ |(1 : ℝ)| + |u * eps| := abs_add_le _ _
        rw [abs_one] at htri
        linarith
      rw [hdiff, abs_div]
      calc |1 + u * eps| / |(F.diffProd i n : ℝ)| ≤ 2 / 8 := by gcongr
        _ = 1 / 4 := by norm_num
    have hL := hbound_G (-C) (by rw [abs_neg, abs_of_pos hC_pos])
    have hR := hbound_G C (by rw [abs_of_pos hC_pos])
    rw [abs_le] at hL hR ⊢
    rcases le_total (ξ (-C)) (ξ C) with hle | hle
    · rw [min_eq_left hle, max_eq_right hle] at hα_mem
      exact ⟨by linarith [hα_mem.1, hL.1], by linarith [hα_mem.2, hR.2]⟩
    · rw [min_eq_right hle, max_eq_left hle] at hα_mem
      exact ⟨by linarith [hα_mem.1, hR.1], by linarith [hα_mem.2, hL.2]⟩

/-- Uniform threshold $N_0$ beyond which every $G_i(n)$ is injective, every $D_i(n) \ne 0$, and
each $f_n(X, 1)$ has a unique real root $\alpha^{(i)}(n)$ within $1/4$ of $G_i(n)$. -/
noncomputable def rootThreshold : ℕ :=
  let h := fun i : Fin d ↦ F.exists_real_root_near_G i
  max (Classical.choose F.eventually_injective_G)
    (Finset.univ.sup fun i : Fin d ↦ Classical.choose (Classical.choose_spec (h i)).2)

theorem rootThreshold_spec {n : ℕ} (hn : F.rootThreshold ≤ n) :
    Function.Injective (fun i : Fin d ↦ F.G i n) ∧
    ∀ i : Fin d, F.diffProd i n ≠ 0 ∧
      ∃ α : ℝ,
        ((thueSplitUnivar d F.G n).map (Int.castRingHom ℝ)).IsRoot α ∧
        |α - ((F.G i n : ℝ) + 1 / (F.diffProd i n : ℝ))| ≤
          (Classical.choose (F.exists_real_root_near_G i)) *
            ((F.gammaEps i)⁻¹) ^ n / |(F.diffProd i n : ℝ)| ∧
        |α - (F.G i n : ℝ)| ≤ 1 / 4 := by
  refine ⟨Classical.choose_spec F.eventually_injective_G n (le_trans (le_max_left _ _) hn), ?_⟩
  intro i
  have hspec := (Classical.choose_spec (Classical.choose_spec (F.exists_real_root_near_G i)).2)
  have hle : Classical.choose (Classical.choose_spec (F.exists_real_root_near_G i)).2 ≤ n :=
    (Finset.le_sup (Finset.mem_univ i)).trans (le_trans (le_max_right _ _) hn)
  exact hspec n hle

/-- The $i$-th real root $\alpha^{(i)}(n)$ of $f_n(X, 1)$ (defined via IVT near $G_i(n)$ for
$n \ge \text{rootThreshold}$, and $0$ otherwise). -/
noncomputable def approxRoot (n : ℕ) (i : Fin d) : ℝ :=
  if hn : F.rootThreshold ≤ n then
    Classical.choose ((F.rootThreshold_spec hn).2 i).2
  else 0

/-- For $n \ge \text{rootThreshold}$, $\alpha^{(i)}(n)$ is a real root of $f_n(X, 1)$. -/
theorem isRoot_approxRoot {n : ℕ} (hn : F.rootThreshold ≤ n) (i : Fin d) :
    ((thueSplitUnivar d F.G n).map (Int.castRingHom ℝ)).IsRoot (F.approxRoot n i) := by
  simp only [approxRoot, dite_eq_left hn]
  exact (Classical.choose_spec ((F.rootThreshold_spec hn).2 i).2).1

/-- For $n \ge \text{rootThreshold}$, $|\alpha^{(i)}(n) - G_i(n)| \le 1/4$. -/
theorem abs_approxRoot_sub_G_le {n : ℕ} (hn : F.rootThreshold ≤ n) (i : Fin d) :
    |F.approxRoot n i - (F.G i n : ℝ)| ≤ 1 / 4 := by
  simp only [approxRoot, dite_eq_left hn]
  exact (Classical.choose_spec ((F.rootThreshold_spec hn).2 i).2).2.2

/-- **Lemma 3 (`lem:rootapprox`)**: for every $i \in \{0, \dots, d-1\}$,
$\alpha^{(i)}(n) = G_i(n) + \frac{1 + r_i(n)}{\prod_{k \ne i}(G_i(n) - G_k(n))}$ with
$r_i(n) = O(\gamma_\epsilon(i)^{-n})$. -/
theorem lem_rootapprox (i : Fin d) :
    ∃ r : ℕ → ℝ,
      IsBigOSeq r (fun n ↦ ((F.gammaEps i)⁻¹) ^ n) ∧
      ∀ n ≥ F.rootThreshold,
        F.approxRoot n i =
          (F.G i n : ℝ) + (1 + r n) / (F.diffProd i n : ℝ) := by
  let r : ℕ → ℝ := fun n ↦
    (F.approxRoot n i - ((F.G i n : ℝ) + 1 / (F.diffProd i n : ℝ))) * (F.diffProd i n : ℝ)
  let C := Classical.choose (F.exists_real_root_near_G i)
  have hC : 0 < C := (Classical.choose_spec (F.exists_real_root_near_G i)).1
  refine ⟨r, ⟨C, hC, F.rootThreshold, fun n hn ↦ ?_⟩, fun n hn ↦ ?_⟩
  · have hspec := Classical.choose_spec ((F.rootThreshold_spec hn).2 i).2
    have hD_ne : (F.diffProd i n : ℝ) ≠ 0 :=
      Int.cast_ne_zero.mpr ((F.rootThreshold_spec hn).2 i).1
    have hD_pos : 0 < |(F.diffProd i n : ℝ)| := abs_pos.mpr hD_ne
    have hbound : |F.approxRoot n i - ((F.G i n : ℝ) + 1 / (F.diffProd i n : ℝ))| ≤
        C * ((F.gammaEps i)⁻¹) ^ n / |(F.diffProd i n : ℝ)| := by
      have h2 := hspec.2.1
      rw [approxRoot, dite_eq_left hn]
      exact h2
    dsimp only [r]
    rw [le_div_iff₀ hD_pos] at hbound
    rw [abs_mul]
    exact hbound
  · have hD_ne : (F.diffProd i n : ℝ) ≠ 0 :=
      Int.cast_ne_zero.mpr ((F.rootThreshold_spec hn).2 i).1
    dsimp only [r]
    field_simp
    ring

/-- For $n \ge \text{rootThreshold}$, the $d$ real roots $\alpha^{(0)}(n), \dots, \alpha^{(d-1)}(n)$
are pairwise distinct. -/
theorem injective_approxRoot {n : ℕ} (hn : F.rootThreshold ≤ n) :
    Function.Injective (F.approxRoot n) := by
  intro i j hij
  by_contra hne
  have hG_ne : F.G i n ≠ F.G j n := fun h ↦ hne ((F.rootThreshold_spec hn).1 h)
  have hG_diff : (1 : ℝ) ≤ |(F.G i n : ℝ) - (F.G j n : ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hG_ne)
  have hi := F.abs_approxRoot_sub_G_le hn i
  have hj := F.abs_approxRoot_sub_G_le hn j
  have htri : |(F.G i n : ℝ) - (F.G j n : ℝ)| ≤
      |F.approxRoot n i - (F.G i n : ℝ)| + |F.approxRoot n j - (F.G j n : ℝ)| := by
    have heq : (F.G i n : ℝ) - (F.G j n : ℝ) =
        -(F.approxRoot n i - (F.G i n : ℝ)) + (F.approxRoot n j - (F.G j n : ℝ)) := by
      rw [hij]; ring
    rw [heq]
    calc |-(F.approxRoot n i - (F.G i n : ℝ)) + (F.approxRoot n j - (F.G j n : ℝ))|
        ≤ |-(F.approxRoot n i - (F.G i n : ℝ))| + |F.approxRoot n j - (F.G j n : ℝ)| :=
          abs_add_le _ _
      _ = |F.approxRoot n i - (F.G i n : ℝ)| + |F.approxRoot n j - (F.G j n : ℝ)| := by
          rw [abs_neg]
  linarith

/-- Factorization $f_n(X, 1) = \prod_{i=0}^{d-1} (X - \alpha^{(i)}(n))$ over any field $K$
of characteristic zero equipped with `ℝ →+* K` (in particular over `ℝ` and `ℂ`). -/
theorem thueSplitUnivar_map_eq_prod {K : Type*} [Field K] (φ : ℝ →+* K)
    {n : ℕ} (hn : F.rootThreshold ≤ n) :
    (thueSplitUnivar d F.G n).map (φ.comp (Int.castRingHom ℝ)) =
      ∏ i : Fin d, (X - C (φ (F.approxRoot n i))) := by
  have hd := F.hd
  set P : K[X] := (thueSplitUnivar d F.G n).map (φ.comp (Int.castRingHom ℝ))
  set Q : K[X] := ∏ i : Fin d, (X - C (φ (F.approxRoot n i)))
  have hP_monic : P.Monic := (thueSplitUnivar_monic (by omega) F.G n).map _
  have hQ_monic : Q.Monic := monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C _
  have hP_deg : P.natDegree = d := by
    rw [((thueSplitUnivar_monic (by omega) F.G n).natDegree_map _), natDegree_thueSplitUnivar]
  have hQ_deg : Q.natDegree = d := by
    rw [natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C _]
    simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_id]
  have hinj : Function.Injective (fun i : Fin d ↦ φ (F.approxRoot n i)) :=
    φ.injective.comp (F.injective_approxRoot hn)
  have hdvd : Q ∣ P := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro i _ j _ hij
      have hne : φ (F.approxRoot n i) ≠ φ (F.approxRoot n j) := hinj.ne hij
      refine ⟨C ((φ (F.approxRoot n j) - φ (F.approxRoot n i))⁻¹),
        -C ((φ (F.approxRoot n j) - φ (F.approxRoot n i))⁻¹), ?_⟩
      have h1 : C ((φ (F.approxRoot n j) - φ (F.approxRoot n i))⁻¹) *
            (X - C (φ (F.approxRoot n i))) +
          -C ((φ (F.approxRoot n j) - φ (F.approxRoot n i))⁻¹) *
            (X - C (φ (F.approxRoot n j))) =
          C ((φ (F.approxRoot n j) - φ (F.approxRoot n i))⁻¹ *
            (φ (F.approxRoot n j) - φ (F.approxRoot n i))) := by
        simp only [map_mul, map_sub]; ring
      rw [h1, inv_mul_cancel₀ (sub_ne_zero.mpr hne.symm), map_one]
    · intro i _
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
      have hr := F.isRoot_approxRoot hn i
      rw [Polynomial.IsRoot] at hr
      have hmap : P = ((thueSplitUnivar d F.G n).map (Int.castRingHom ℝ)).map φ := by
        simp [P, Polynomial.map_map]
      rw [hmap, Polynomial.eval_map, Polynomial.eval₂_hom, hr, map_zero]
  exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hQ_monic hP_monic hdvd (by omega)

/-! ### Corollary 4 (`cor:rootbounds`) & Unit Factors $\eta_j^{(i)}$ (Eqs. (4)–(5)) -/

/-- **Corollary 4 (`cor:rootbounds`), part 1 (sharpened when $\gamma_i > 0$)**:
$|\alpha^{(i)}(n)| = \Theta(\gamma_i^n)$ whenever $\gamma_i > 0$. -/
theorem cor_rootbounds_abs_isBigTheta {i : Fin d} (hγ : 0 < F.γ i) :
    IsBigThetaSeq (fun n ↦ F.approxRoot n i) (fun n ↦ (F.γ i) ^ n) := by
  have hG := ((F.dominant i).abs_isBigTheta_and_one_le hγ).1
  have h1_le : 1 ≤ F.γ i := ((F.dominant i).abs_isBigTheta_and_one_le hγ).2
  have hdiff_γ : IsBigOSeq (fun n ↦ F.approxRoot n i - (F.G i n : ℝ)) (fun n ↦ (F.γ i) ^ n) := by
    refine ⟨1 / 4, by norm_num, F.rootThreshold, fun n hn ↦ ?_⟩
    dsimp only
    have hp : (1 : ℝ) ≤ (F.γ i) ^ n := one_le_pow₀ h1_le
    have hle := F.abs_approxRoot_sub_G_le hn i
    nlinarith
  have heq : (fun n ↦ F.approxRoot n i) =
      fun n ↦ (F.G i n : ℝ) + (F.approxRoot n i - (F.G i n : ℝ)) := by
    ext n; ring
  refine ⟨?_, ?_⟩
  · rw [heq]; exact hG.1.add hdiff_γ
  · obtain ⟨c₁, hc₁, n₁, hn₁⟩ := hG.2
    refine ⟨3 * c₁ / 4, by positivity, max F.rootThreshold n₁, fun n hn ↦ ?_⟩
    dsimp only
    have hge := hn₁ n (le_of_max_le_right hn)
    dsimp only at hge
    have hGn_ne : F.G i n ≠ 0 := by
      intro h0
      rw [h0] at hge
      simp only [Int.cast_zero, abs_zero] at hge
      have hpos : 0 < c₁ * (F.γ i) ^ n := mul_pos hc₁ (pow_pos hγ n)
      linarith
    have hG1 : (1 : ℝ) ≤ |(F.G i n : ℝ)| := by exact_mod_cast Int.one_le_abs hGn_ne
    have hsub := F.abs_approxRoot_sub_G_le (le_of_max_le_left hn) i
    have htri : |(F.G i n : ℝ)| ≤ |F.approxRoot n i| + |F.approxRoot n i - (F.G i n : ℝ)| := by
      calc |(F.G i n : ℝ)|
          = |F.approxRoot n i - (F.approxRoot n i - (F.G i n : ℝ))| := by ring_nf
        _ ≤ |F.approxRoot n i| + |F.approxRoot n i - (F.G i n : ℝ)| := abs_sub _ _
    linarith

/-- **Corollary 4 (`cor:rootbounds`), part 1**: $|\alpha^{(i)}(n)| = \Omega(\gamma_i^n)$
unconditionally for all $i \in \mathrm{Fin}\ d$ (including $\gamma_0 = 0$). -/
theorem cor_rootbounds_abs (i : Fin d) :
    IsBigOmegaSeq (fun n ↦ F.approxRoot n i) (fun n ↦ (F.γ i) ^ n) := by
  by_cases hγ : 0 < F.γ i
  · exact (F.cor_rootbounds_abs_isBigTheta hγ).2
  · have hγ0 : F.γ i = 0 := le_antisymm (not_lt.mp hγ) (F.γ_nonneg i)
    refine ⟨1, zero_lt_one, 1, fun n hn ↦ ?_⟩
    dsimp only
    rw [hγ0, zero_pow (by omega), mul_zero]
    exact abs_nonneg _

/-- For $n \ge \text{rootThreshold}$ and $i \ne j$, $|\alpha^{(i)}(n) - \alpha^{(j)}(n)|$ lies
within $[1/2, 3/2]$ of $|G_i(n) - G_j(n)|$. -/
theorem half_abs_G_sub_le_abs_approxRoot_sub {n : ℕ} (hn : F.rootThreshold ≤ n)
    {i j : Fin d} (hij : i ≠ j) :
    (1 / 2 : ℝ) * |(F.G i n : ℝ) - (F.G j n : ℝ)| ≤ |F.approxRoot n i - F.approxRoot n j| ∧
    |F.approxRoot n i - F.approxRoot n j| ≤ (3 / 2 : ℝ) * |(F.G i n : ℝ) - (F.G j n : ℝ)| := by
  have hG_ne : F.G i n ≠ F.G j n := fun h ↦ hij ((F.rootThreshold_spec hn).1 h)
  have hG1 : (1 : ℝ) ≤ |(F.G i n : ℝ) - (F.G j n : ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hG_ne)
  have hi := F.abs_approxRoot_sub_G_le hn i
  have hj := F.abs_approxRoot_sub_G_le hn j
  have herr : |(F.approxRoot n i - F.approxRoot n j) - ((F.G i n : ℝ) - (F.G j n : ℝ))| ≤
      1 / 2 := by
    have heq : (F.approxRoot n i - F.approxRoot n j) - ((F.G i n : ℝ) - (F.G j n : ℝ)) =
        (F.approxRoot n i - (F.G i n : ℝ)) + (-(F.approxRoot n j - (F.G j n : ℝ))) := by ring
    rw [heq]
    calc |(F.approxRoot n i - (F.G i n : ℝ)) + (-(F.approxRoot n j - (F.G j n : ℝ)))|
        ≤ |F.approxRoot n i - (F.G i n : ℝ)| + |-(F.approxRoot n j - (F.G j n : ℝ))| :=
          abs_add_le _ _
      _ = |F.approxRoot n i - (F.G i n : ℝ)| + |F.approxRoot n j - (F.G j n : ℝ)| := by
          rw [abs_neg]
      _ ≤ 1 / 2 := by linarith
  have hlo : |(F.G i n : ℝ) - (F.G j n : ℝ)| - 1 / 2 ≤ |F.approxRoot n i - F.approxRoot n j| := by
    have h := abs_sub_abs_le_abs_sub ((F.G i n : ℝ) - (F.G j n : ℝ))
      (-((F.approxRoot n i - F.approxRoot n j) - ((F.G i n : ℝ) - (F.G j n : ℝ))))
    rw [sub_neg_eq_add, add_sub_cancel, abs_neg] at h
    linarith
  have hhi : |F.approxRoot n i - F.approxRoot n j| ≤ |(F.G i n : ℝ) - (F.G j n : ℝ)| + 1 / 2 := by
    have h := abs_add_le ((F.G i n : ℝ) - (F.G j n : ℝ))
      ((F.approxRoot n i - F.approxRoot n j) - ((F.G i n : ℝ) - (F.G j n : ℝ)))
    rw [add_sub_cancel] at h
    linarith
  exact ⟨by linarith, by linarith⟩

/-- **Corollary 4 (`cor:rootbounds`), part 2**: for $i \ne j$,
$|\alpha^{(i)}(n) - \alpha^{(j)}(n)| = \Omega(|\delta_{d-1}|^n)$ if $\{i, j\} = \{d-2, d-1\}$, and
$\Omega(\max\{\gamma_i, \gamma_j\}^n)$ otherwise. -/
theorem cor_rootbounds_sub {i j : Fin d} (hij : i ≠ j) :
    IsBigOmegaSeq (fun n ↦ F.approxRoot n i - F.approxRoot n j)
      (fun n ↦ (if ({i.1, j.1} : Set ℕ) = {d - 2, d - 1} then |F.δLast|
        else max (F.γ i) (F.γ j)) ^ n) := by
  have hG := F.abs_G_sub_G_isBigOmega hij
  split_ifs at hG ⊢ with hp
  · obtain ⟨c, hc, n₀, hn₀⟩ := hG
    refine ⟨c / 2, half_pos hc, max F.rootThreshold n₀, fun n hn ↦ ?_⟩
    dsimp only
    have h1 := hn₀ n (le_of_max_le_right hn)
    dsimp only at h1
    have h2 := (F.half_abs_G_sub_le_abs_approxRoot_sub (le_of_max_le_left hn) hij).1
    linarith
  · obtain ⟨c, hc, n₀, hn₀⟩ := hG
    refine ⟨c / 2, half_pos hc, max F.rootThreshold n₀, fun n hn ↦ ?_⟩
    dsimp only
    have h1 := hn₀ n (le_of_max_le_right hn)
    dsimp only at h1
    have h2 := (F.half_abs_G_sub_le_abs_approxRoot_sub (le_of_max_le_left hn) hij).1
    linarith

/-- **Corollary 4 (`cor:rootbounds`), part 2 with $G_j(n)$**: for $i \ne j$,
$|\alpha^{(i)}(n) - G_j(n)| = \Omega(|\delta_{d-1}|^n)$ if $\{i, j\} = \{d-2, d-1\}$, and
$\Omega(\max\{\gamma_i, \gamma_j\}^n)$ otherwise (replacing $\alpha^{(j)}$ with $G_j(n)$). -/
theorem cor_rootbounds_sub_G {i j : Fin d} (hij : i ≠ j) :
    IsBigOmegaSeq (fun n ↦ F.approxRoot n i - (F.G j n : ℝ))
      (fun n ↦ (if ({i.1, j.1} : Set ℕ) = {d - 2, d - 1} then |F.δLast|
        else max (F.γ i) (F.γ j)) ^ n) := by
  have hlo_bound : ∀ n ≥ F.rootThreshold,
      (3 / 4 : ℝ) * |(F.G i n : ℝ) - (F.G j n : ℝ)| ≤
        |F.approxRoot n i - (F.G j n : ℝ)| := by
    intro n hn
    have hG1 : (1 : ℝ) ≤ |(F.G i n : ℝ) - (F.G j n : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr fun h ↦ hij ((F.rootThreshold_spec hn).1 h))
    have hi := F.abs_approxRoot_sub_G_le hn i
    have hlo := abs_sub_abs_le_abs_sub ((F.G i n : ℝ) - (F.G j n : ℝ))
      (-((F.approxRoot n i - (F.G i n : ℝ))))
    rw [sub_neg_eq_add, abs_neg] at hlo
    have heq : F.approxRoot n i - (F.G j n : ℝ) =
        ((F.G i n : ℝ) - (F.G j n : ℝ)) + (F.approxRoot n i - (F.G i n : ℝ)) := by ring
    rw [heq]
    linarith
  have hG := F.abs_G_sub_G_isBigOmega hij
  split_ifs at hG ⊢ with hp <;>
  · obtain ⟨c, hc, n₀, hn₀⟩ := hG
    refine ⟨3 * c / 4, by positivity, max F.rootThreshold n₀, fun n hn ↦ ?_⟩
    dsimp only
    have h1 := hn₀ n (le_of_max_le_right hn)
    dsimp only at h1
    have h2 := hlo_bound n (le_of_max_le_left hn)
    linarith

/-- The conjugate factors $\eta_j^{(i)}(n) = \alpha^{(i)}(n) - G_j(n)$ (`main.tex:261`). -/
noncomputable def eta (n : ℕ) (i j : Fin d) : ℝ :=
  F.approxRoot n i - (F.G j n : ℝ)

theorem eta_def (n : ℕ) (i j : Fin d) :
    F.eta n i j = F.approxRoot n i - (F.G j n : ℝ) := rfl

/-- Equation (4) (`\label{eq:etamultiplyto1}`): $\prod_{j=0}^{d-1} \eta_j^{(i)}(n) = 1$ for
$n \ge \text{rootThreshold}$. -/
theorem prod_eta_eq_one {n : ℕ} (hn : F.rootThreshold ≤ n) (i : Fin d) :
    ∏ j : Fin d, F.eta n i j = 1 := by
  have hr := F.isRoot_approxRoot hn i
  rw [Polynomial.IsRoot] at hr
  have heval : ((thueSplitUnivar d F.G n).map (Int.castRingHom ℝ)).eval (F.approxRoot n i) =
      (∏ j : Fin d, F.eta n i j) - 1 := by
    dsimp [eta]
    rw [thueSplitUnivar_def, Polynomial.map_sub, Polynomial.map_prod, Polynomial.map_one]
    simp [Polynomial.eval_sub, Polynomial.eval_prod]
  linarith

/-- For $n \ge \text{rootThreshold}$, every $\eta_j^{(i)}(n)$ is nonzero. -/
theorem eta_ne_zero {n : ℕ} (hn : F.rootThreshold ≤ n) (i j : Fin d) :
    F.eta n i j ≠ 0 := by
  intro h0
  have hprod := F.prod_eta_eq_one hn i
  have hzero : ∏ k : Fin d, F.eta n i k = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) h0
  linarith

/-- Equation (4) in logarithmic form: $\sum_{j=0}^{d-1} \log|\eta_j^{(i)}(n)| = 0$. -/
theorem sum_log_abs_eta_eq_zero {n : ℕ} (hn : F.rootThreshold ≤ n) (i : Fin d) :
    ∑ j : Fin d, Real.log |F.eta n i j| = 0 := by
  have hne : ∀ j ∈ (Finset.univ : Finset (Fin d)), |F.eta n i j| ≠ 0 :=
    fun j _ ↦ abs_ne_zero.mpr (F.eta_ne_zero hn i j)
  rw [← Real.log_prod hne, ← Finset.abs_prod, F.prod_eta_eq_one hn i, abs_one, Real.log_one]

/-- Equation (5), diagonal case (`\label{eq:etabounds}`, repaired):
$|\eta_i^{(i)}(n)| = O(\gamma_\epsilon(i)^{-n})$ for every $i$. -/
theorem eta_diag_isBigO (i : Fin d) :
    IsBigOSeq (fun n ↦ F.eta n i i) (fun n ↦ ((F.gammaEps i)⁻¹) ^ n) := by
  obtain ⟨r, ⟨cr, hcr, nr, hnr⟩, happrox⟩ := F.lem_rootapprox i
  obtain ⟨cD, hcD, nD, hnD⟩ := F.abs_diffProd_isBigOmega i
  have hγe_gt1 : 1 < F.gammaEps i := F.one_lt_gammaEps i
  have hγe_pos : 0 < F.gammaEps i := F.gammaEps_pos i
  have hγe_inv_lt1 : (F.gammaEps i)⁻¹ < 1 := (inv_lt_one₀ hγe_pos).mpr hγe_gt1
  obtain ⟨n₁, hn₁⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / cr by positivity)
    hγe_inv_lt1
  refine ⟨2 / cD, by positivity, max (max F.rootThreshold nr) (max nD n₁), fun n hn ↦ ?_⟩
  dsimp only
  have hn_rt : F.rootThreshold ≤ n := le_trans (le_max_left _ _) (le_of_max_le_left hn)
  have hn_nr : nr ≤ n := le_trans (le_max_right _ _) (le_of_max_le_left hn)
  have hn_nD : nD ≤ n := le_trans (le_max_left _ _) (le_of_max_le_right hn)
  have hn_n1 : n₁ ≤ n := le_trans (le_max_right _ _) (le_of_max_le_right hn)
  have hr_le : |r n| ≤ cr * ((F.gammaEps i)⁻¹) ^ n := by
    have := hnr n hn_nr; simpa using this
  have hpow_le : ((F.gammaEps i)⁻¹) ^ n ≤ 1 / cr :=
    (pow_le_pow_of_le_one (inv_nonneg.mpr hγe_pos.le) hγe_inv_lt1.le hn_n1).trans hn₁.le
  have hr1 : |r n| ≤ 1 := by
    calc |r n| ≤ cr * ((F.gammaEps i)⁻¹) ^ n := hr_le
      _ ≤ cr * (1 / cr) := mul_le_mul_of_nonneg_left hpow_le hcr.le
      _ = 1 := mul_one_div_cancel hcr.ne'
  have hD_ge : cD * (F.gammaEps i) ^ n ≤ |(F.diffProd i n : ℝ)| := by
    have := hnD n hn_nD; simpa using this
  have hD_pos : 0 < |(F.diffProd i n : ℝ)| :=
    lt_of_lt_of_le (mul_pos hcD (pow_pos hγe_pos n)) hD_ge
  have heta_eq : F.eta n i i = (1 + r n) / (F.diffProd i n : ℝ) := by
    dsimp [eta]
    rw [happrox n hn_rt]
    ring
  rw [heta_eq, abs_div]
  have hnum : |1 + r n| ≤ 2 := by
    have htri : |1 + r n| ≤ |(1 : ℝ)| + |r n| := abs_add_le _ _
    rw [abs_one] at htri
    linarith
  calc |1 + r n| / |(F.diffProd i n : ℝ)|
      ≤ 2 / (cD * (F.gammaEps i) ^ n) := by gcongr
    _ = (2 / cD) * ((F.gammaEps i) ^ n)⁻¹ := by ring
    _ = (2 / cD) * ((F.gammaEps i)⁻¹) ^ n := by rw [inv_pow]

/-- Equation (5), off-diagonal case (`\label{eq:etabounds}`): for $i \ne j$,
$|\eta_j^{(i)}(n)| = \Theta(\text{pairBase}(i, j)^n)$. -/
theorem eta_offDiag_isBigTheta {i j : Fin d} (hij : i ≠ j) :
    IsBigThetaSeq (fun n ↦ F.eta n i j)
      (fun n ↦ (if ({i.1, j.1} : Set ℕ) = {d - 2, d - 1} then |F.δLast|
        else max (F.γ i) (F.γ j)) ^ n) := by
  refine ⟨?_, F.cor_rootbounds_sub_G hij⟩
  obtain ⟨c, hc, n₀, hn₀⟩ := F.abs_G_sub_G_isBigO hij
  refine ⟨5 * c / 4, by positivity, max F.rootThreshold n₀, fun n hn ↦ ?_⟩
  dsimp only
  have hn_rt : F.rootThreshold ≤ n := le_of_max_le_left hn
  have h1 := hn₀ n (le_of_max_le_right hn)
  dsimp only at h1
  have hG1 : (1 : ℝ) ≤ |(F.G i n : ℝ) - (F.G j n : ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr fun h ↦ hij ((F.rootThreshold_spec hn_rt).1 h))
  have hi := F.abs_approxRoot_sub_G_le hn_rt i
  have heq : F.eta n i j =
      ((F.G i n : ℝ) - (F.G j n : ℝ)) + (F.approxRoot n i - (F.G i n : ℝ)) := by
    dsimp [eta]; ring
  rw [heq]
  have hhi := abs_add_le ((F.G i n : ℝ) - (F.G j n : ℝ)) (F.approxRoot n i - (F.G i n : ℝ))
  linarith

/-! ### The Totally Real Number Field $K_n = \mathbb{Q}(\alpha^{(0)})$ -/

/-- The univariate polynomial $f_n(X, 1)$ viewed over $\mathbb{Q}[X]$. -/
noncomputable def polyQ (n : ℕ) : ℚ[X] :=
  (thueSplitUnivar d F.G n).map (Int.castRingHom ℚ)

theorem polyQ_def (n : ℕ) :
    F.polyQ n = (thueSplitUnivar d F.G n).map (Int.castRingHom ℚ) := rfl

/-- For $n \ge \text{rootThreshold}$, $f_n(X, 1)$ is irreducible over $\mathbb{Q}$. -/
theorem irreducible_polyQ {n : ℕ} (hn : F.rootThreshold ≤ n) :
    Irreducible (F.polyQ n) := by
  have hd := F.hd
  have hirrZ : Irreducible (thueSplitUnivar d F.G n) := by
    have heq : thueSplitUnivar d F.G n = thueSplitUnivar d (fun i _ ↦ F.G i n) 0 := rfl
    rw [heq]
    exact schur_irreducible_prod_sub_one (by omega) (F.rootThreshold_spec hn).1
  have hmonic : (thueSplitUnivar d F.G n).Monic := thueSplitUnivar_monic (by omega) F.G n
  exact (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map hmonic).mp hirrZ

/-- The number field $K_n = \mathbb{Q}[X] / (f_n(X, 1))$ generated by a root of $f_n(X, 1)$. -/
abbrev FieldK (n : ℕ) : Type :=
  AdjoinRoot (F.polyQ n)

/-- Real embedding $\sigma_i : K_n \hookrightarrow \mathbb{R}$ sending the canonical generator
`AdjoinRoot.root (F.polyQ n)` to $\alpha^{(i)}(n)$. -/
noncomputable def realEmbeddingK {n : ℕ} (hn : F.rootThreshold ≤ n) (i : Fin d) :
    F.FieldK n →+* ℝ :=
  AdjoinRoot.lift (algebraMap ℚ ℝ) (F.approxRoot n i) <| by
    have hr := F.isRoot_approxRoot hn i
    rw [Polynomial.IsRoot] at hr
    have hmap : (F.polyQ n).map (algebraMap ℚ ℝ) =
        (thueSplitUnivar d F.G n).map (Int.castRingHom ℝ) := by
      ext k
      simp [polyQ]
    rw [Polynomial.eval₂_eq_eval_map, hmap, hr]

@[simp]
theorem realEmbeddingK_root {n : ℕ} (hn : F.rootThreshold ≤ n) (i : Fin d) :
    F.realEmbeddingK hn i (AdjoinRoot.root (F.polyQ n)) = F.approxRoot n i :=
  AdjoinRoot.lift_root _

/-- For $n \ge \text{rootThreshold}$, $K_n$ has degree $d$ over $\mathbb{Q}$ and is totally real. -/
theorem finrank_and_isTotallyReal_fieldK {n : ℕ} (hn : F.rootThreshold ≤ n) :
    have : Fact (Irreducible (F.polyQ n)) := ⟨F.irreducible_polyQ hn⟩
    Module.finrank ℚ (F.FieldK n) = d ∧ NumberField.IsTotallyReal (F.FieldK n) := by
  have : Fact (Irreducible (F.polyQ n)) := ⟨F.irreducible_polyQ hn⟩
  have hmonicZ : (thueSplitUnivar d F.G n).Monic :=
    thueSplitUnivar_monic (by have := F.hd; omega) F.G n
  have hmonicQ : (F.polyQ n).Monic := hmonicZ.map (Int.castRingHom ℚ)
  have hfin : Module.finrank ℚ (F.FieldK n) = d := by
    rw [Module.finrank_eq_card_basis (AdjoinRoot.powerBasisAux' hmonicQ), Fintype.card_fin,
      polyQ, hmonicZ.natDegree_map, natDegree_thueSplitUnivar]
  refine ⟨hfin, ⟨fun w ↦ ?_⟩⟩
  rw [← NumberField.InfinitePlace.mk_embedding w, NumberField.InfinitePlace.isReal_mk_iff,
    NumberField.ComplexEmbedding.isReal_iff]
  set αC : ℂ := w.embedding (AdjoinRoot.root (F.polyQ n))
  have hcomp_q : w.embedding.comp (AdjoinRoot.of (F.polyQ n)) = algebraMap ℚ ℂ :=
    RingHom.ext fun q ↦ map_ratCast w.embedding q
  have hrootC : (∏ i : Fin d, (αC - ((F.approxRoot n i : ℝ) : ℂ))) = 0 := by
    have hev0 : (F.polyQ n).eval₂ (AdjoinRoot.of (F.polyQ n)) (AdjoinRoot.root (F.polyQ n)) = 0 :=
      AdjoinRoot.eval₂_root (F.polyQ n)
    have hmap_ev : (F.polyQ n).eval₂ (algebraMap ℚ ℂ) αC = 0 := by
      have h1 := congrArg w.embedding hev0
      rw [Polynomial.hom_eval₂, hcomp_q, map_zero] at h1
      exact h1
    have hpolyC : (F.polyQ n).map (algebraMap ℚ ℂ) =
        ∏ i : Fin d, (X - C ((F.approxRoot n i : ℝ) : ℂ)) := by
      have hmap_eq : (F.polyQ n).map (algebraMap ℚ ℂ) =
          (thueSplitUnivar d F.G n).map (Complex.ofRealHom.comp (Int.castRingHom ℝ)) := by
        ext k
        simp [polyQ]
      rw [hmap_eq, F.thueSplitUnivar_map_eq_prod Complex.ofRealHom hn]
      rfl
    have hev_prod : ((F.polyQ n).map (algebraMap ℚ ℂ)).eval αC = 0 := by
      rw [Polynomial.eval_map, hmap_ev]
    rw [hpolyC, Polynomial.eval_prod] at hev_prod
    simpa [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] using hev_prod
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hrootC
  have hα_real : star αC = αC := by
    rw [sub_eq_zero.mp hi]
    exact Complex.conj_ofReal _
  refine RingHom.ext fun x ↦ ?_
  induction x using AdjoinRoot.induction_on with
  | ih p =>
    change star (w.embedding (AdjoinRoot.mk (F.polyQ n) p)) =
      w.embedding (AdjoinRoot.mk (F.polyQ n) p)
    rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def, Polynomial.hom_eval₂,
      Polynomial.eval₂_eq_sum_range]
    simp only [RingHom.comp_apply, star_sum, star_mul, star_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change star (w.embedding (AdjoinRoot.root (F.polyQ n))) ^ k *
        star (w.embedding (AdjoinRoot.of (F.polyQ n) (p.coeff k))) =
      w.embedding (AdjoinRoot.of (F.polyQ n) (p.coeff k)) *
        w.embedding (AdjoinRoot.root (F.polyQ n)) ^ k
    have hq : w.embedding (AdjoinRoot.of (F.polyQ n) (p.coeff k)) =
        ((p.coeff k : ℝ) : ℂ) := RingHom.congr_fun hcomp_q (p.coeff k)
    rw [hq, Complex.star_def, Complex.conj_ofReal,
      show (starRingEnd ℂ) (w.embedding (AdjoinRoot.root (F.polyQ n))) =
        w.embedding (AdjoinRoot.root (F.polyQ n)) from hα_real, mul_comm]

end SplitRecurrenceFamily

/-! ### Sharpness Counterexamples (Lemma 3 / Eq. (5)) -/

/-- **Sharpness witness (`main.tex:196`, see `README.md`, `## Formalization Notes`)**:
omitting $|\cdot|$ around $\delta_d$ in Lemma 3's
$\gamma_\epsilon(i) = \gamma^{d-2} \delta_d$ falsifies the literal $O$-bound
(`main.tex:167`) on odd $n$ whenever $\delta_d < 0$. -/
theorem errata_lem_rootapprox_neg_deltaLast_sign {d : ℕ} (F : SplitRecurrenceFamily d)
    (hneg : F.δLast < 0) (r : ℕ → ℝ) :
    ¬ IsBigOSeq r (fun n ↦ (F.topRoot ^ (d - 2) * F.δLast)⁻¹ ^ n) := by
  intro ⟨c, hc, n₀, hn₀⟩
  let a : ℝ := (F.topRoot ^ (d - 2) * F.δLast)⁻¹
  have hγ_pos : 0 < F.topRoot := F.topRoot_pos
  have ha_neg : a < 0 := inv_lt_zero.mpr (mul_neg_of_pos_of_neg (pow_pos hγ_pos _) hneg)
  have ha_sq_pos : 0 < a ^ 2 := sq_pos_of_neg ha_neg
  have hpow_neg : a ^ (2 * n₀ + 1) < 0 := by
    rw [pow_add, pow_mul, pow_one]
    exact mul_neg_of_pos_of_neg (pow_pos ha_sq_pos n₀) ha_neg
  have hle := hn₀ (2 * n₀ + 1) (by omega)
  dsimp only at hle
  have hneg_rhs : c * a ^ (2 * n₀ + 1) < 0 := mul_neg_of_pos_of_neg hc hpow_neg
  linarith [abs_nonneg (r (2 * n₀ + 1))]

/-- Concrete instance of `errata_lem_rootapprox_neg_deltaLast_sign` on
`exampleSplitRecurrenceFamilyNeg` ($\delta_4 = -2 < 0$). -/
theorem errata_lem_rootapprox_neg_deltaLast_counterexample (r : ℕ → ℝ) :
    ¬ IsBigOSeq r (fun n ↦
      (exampleSplitRecurrenceFamilyNeg.topRoot ^ (4 - 2) *
        exampleSplitRecurrenceFamilyNeg.δLast)⁻¹ ^ n) :=
  errata_lem_rootapprox_neg_deltaLast_sign exampleSplitRecurrenceFamilyNeg (by
    change (-2 : ℝ) < 0; norm_num) r

/-- **Sharpness witness (`main.tex:267, 271`, Eq. (5), see `README.md`, `## Formalization Notes`)**:
for $d = 4$ and $i = 3$ ($i = d$ in 1-based indexing),
Condition (3) forces $\gamma^2 |\delta_4| < \gamma_2 \gamma^2$, so on
`exampleSplitRecurrenceFamily` ($200 < 300$) the diagonal bound
$|\eta_i^{(i)}| = O((\gamma_2 \cdots \gamma_{d-2} \gamma^2)^{-n})$ fails. -/
theorem errata_eq_etabounds_diag_counterexample :
    ¬ IsBigOSeq
        (fun n ↦ exampleSplitRecurrenceFamily.eta n ⟨3, by decide⟩ ⟨3, by decide⟩)
        (fun n ↦ exampleSplitRecurrenceFamily.gammaEpsBase⁻¹ ^ n) := by
  let F := exampleSplitRecurrenceFamily
  let i : Fin 4 := ⟨3, by decide⟩
  have hγe : F.gammaEps i = 200 := by
    unfold SplitRecurrenceFamily.gammaEps
    change (if (3 : ℕ) < 4 - 2 then _ else
      (![(0 : ℝ), 3, 10, 10] ⟨3, by decide⟩) ^ (4 - 2) * |(2 : ℝ)|) = 200
    norm_num
  have hbase : F.gammaEpsBase = 300 := by
    unfold SplitRecurrenceFamily.gammaEpsBase
    have hfilt : (Finset.univ.filter fun k : Fin 4 ↦ 1 ≤ k.1 ∧ k.1 < 4 - 2) =
        {⟨1, by decide⟩} := by decide
    rw [hfilt, Finset.prod_singleton]
    change (![(0 : ℝ), 3, 10, 10] ⟨1, by decide⟩) *
      (![(0 : ℝ), 3, 10, 10] ⟨3, by decide⟩) ^ 2 = 300
    norm_num
  intro ⟨C, hC, n₀, hn₀⟩
  obtain ⟨r, ⟨cr, hcr, nr, hnr⟩, happrox⟩ := F.lem_rootapprox i
  obtain ⟨⟨CD, hCD, nD, hnD⟩, _⟩ := F.abs_diffProd_isBigTheta i
  obtain ⟨n₁, hn₁⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < (1 / 2 : ℝ) / cr by positivity)
    (by rw [hγe]; norm_num : (F.gammaEps i)⁻¹ < 1)
  obtain ⟨n₂, hn₂⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (4 * C * CD + 1) by positivity)
    (by norm_num : (200 : ℝ) / 300 < 1)
  let n : ℕ := max (max (max F.rootThreshold nr) (max nD n₁)) (max n₀ n₂)
  have hn_rt : F.rootThreshold ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hn_nr : nr ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hn_nD : nD ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hn_n₁ : n₁ ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hn_n₀ : n₀ ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
  have hn_n₂ : n₂ ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
  have hr_le : |r n| ≤ 1 / 2 := by
    have h1 := hnr n hn_nr
    dsimp only at h1
    have hpow : (F.gammaEps i)⁻¹ ^ n ≤ (1 / 2 : ℝ) / cr :=
      (pow_le_pow_of_le_one (by rw [hγe]; positivity) (by rw [hγe]; norm_num) hn_n₁).trans hn₁.le
    calc |r n| ≤ cr * (F.gammaEps i)⁻¹ ^ n := h1
      _ ≤ cr * ((1 / 2 : ℝ) / cr) := mul_le_mul_of_nonneg_left hpow hcr.le
      _ = 1 / 2 := mul_div_cancel₀ _ hcr.ne'
  have hnum_ge : (1 / 2 : ℝ) ≤ |1 + r n| := by
    have hlo := (abs_le.mp hr_le).1
    have hpos : (1 / 2 : ℝ) ≤ 1 + r n := by linarith
    exact hpos.trans (le_abs_self _)
  have hD_le : |(F.diffProd i n : ℝ)| ≤ CD * 200 ^ n := by
    have h1 := hnD n hn_nD
    dsimp only at h1
    rwa [hγe] at h1
  have hD_pos : 0 < |(F.diffProd i n : ℝ)| := by
    refine abs_pos.mpr (Int.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun k hk ↦ ?_))
    exact sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hk).1 ((F.rootThreshold_spec hn_rt).1 h.symm)
  have heta_ge : 1 / (2 * CD * 200 ^ n) ≤ |F.eta n i i| := by
    have heq : F.eta n i i = (1 + r n) / (F.diffProd i n : ℝ) := by
      dsimp [SplitRecurrenceFamily.eta]
      rw [happrox n hn_rt]
      ring
    rw [heq, abs_div]
    calc 1 / (2 * CD * 200 ^ n) = (1 / 2 : ℝ) / (CD * 200 ^ n) := by ring
      _ ≤ |1 + r n| / |(F.diffProd i n : ℝ)| :=
        div_le_div₀ (by positivity) hnum_ge hD_pos hD_le
  have heta_le : |F.eta n i i| ≤ C * 300⁻¹ ^ n := by
    have h1 := hn₀ n hn_n₀
    dsimp only at h1
    rwa [hbase] at h1
  have hratio : ((200 : ℝ) / 300) ^ n < 1 / (4 * C * CD + 1) :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn_n₂).trans_lt hn₂
  have hcomb : 1 / (2 * CD * 200 ^ n) ≤ C * 300⁻¹ ^ n := heta_ge.trans heta_le
  have hmul : 1 ≤ (2 * C * CD) * ((200 : ℝ) / 300) ^ n := by
    have h200 : (0 : ℝ) < 200 ^ n := by positivity
    have h300 : (0 : ℝ) < 300 ^ n := by positivity
    rw [inv_pow, div_le_iff₀ (by positivity)] at hcomb
    rw [div_pow]
    have heq : (2 * C * CD) * (200 ^ n / 300 ^ n) = C * (300 ^ n)⁻¹ * (2 * CD * 200 ^ n) := by
      field_simp [h300.ne']
    linarith
  have hlt1 : (2 * C * CD) * ((200 : ℝ) / 300) ^ n < 1 := by
    have h1 : (2 * C * CD) * ((200 : ℝ) / 300) ^ n ≤
        (2 * C * CD) * (1 / (4 * C * CD + 1)) :=
      mul_le_mul_of_nonneg_left hratio.le (by positivity)
    have h2 : (2 * C * CD) * (1 / (4 * C * CD + 1)) < 1 := by
      rw [mul_one_div, div_lt_one (by positivity)]
      nlinarith
    exact h1.trans_lt h2
  linarith

end Papers.arxiv_2406_01111
