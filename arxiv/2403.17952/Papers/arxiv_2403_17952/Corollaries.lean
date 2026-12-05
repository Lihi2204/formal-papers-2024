module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ende Pan, Ce Xu, "Mneimneh-type Binomial
   Sums of Multiple Harmonic-type Sums", arXiv:2403.17952, https://arxiv.org/abs/2403.17952.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.NumberTheory.Harmonic.Defs
public import PaperLib.NumberTheory.MultipleZeta.MultipleHarmonic
public import Mathlib.NumberTheory.Harmonic.Defs
public import Papers.arxiv_2403_17952.Bell
public import Papers.arxiv_2403_17952.BinomialSums
public import Papers.arxiv_2403_17952.BinomialSumsHigher
public import Papers.arxiv_2403_17952.Defs
public import Papers.arxiv_2403_17952.Stirling

import Mathlib.Tactic.FinCases

/-!
# Corollaries, Examples, and Cubic Harmonic Binomial Sums (Section 3.3)

This module formalizes all results of Section 3.3 of Ende Pan and Ce Xu,
*Mneimneh-type Binomial Sums of Multiple Harmonic-type Sums* (`arXiv:2403.17952`):

- Corollary 3.6: specialization $m = 1$ of
  Theorem 1.2 for $\zeta_k^\star(\{1\}_{p-1}, 2; z)$;
- Corollary 3.7: specialization $p = 1$ of
  Theorem 1.2 for $\zeta_k^\star(m + 1; z)$;
- Example 3.8: four concrete Mneimneh-type binomial sum evaluations for $\bar{H}_k^{(2)}$,
  $H_k^{(3)}$, $\zeta_k^\star(1, 2)$, and $\zeta_k^\star(2, 1)$;
- Harmonic product identity $H_k H_k^{(2)} = \zeta_k^\star(1, 2) + \zeta_k^\star(2, 1) - H_k^{(3)}$
  and equation `\label{equ-harmonic-12}` for $\sum_{k=0}^n x^k y^{n-k}\binom{n}{k} H_k H_k^{(2)}$;
- Equations `\label{equ-harmonic-123}` for
  $\sum_{k=0}^n x^k y^{n-k}\binom{n}{k}(H_k^3 + 3 H_k H_k^{(2)} + 2 H_k^{(3)})$ and the cubic
  harmonic binomial sum $\sum_{k=0}^n x^k y^{n-k}\binom{n}{k} H_k^3$.

## Main declarations

- `Papers.arxiv_2403_17952.binomial_sum_mhtss_replicate_one_two_eq`
- `Papers.arxiv_2403_17952.binomial_sum_mhtss_singleton_succ_eq`
- `Papers.arxiv_2403_17952.binomial_sum_altGenHarmonic_two_eq`
- `Papers.arxiv_2403_17952.binomial_sum_genHarmonic_three_eq`
- `Papers.arxiv_2403_17952.binomial_sum_unsignedHarmonicStar_one_two_eq`
- `Papers.arxiv_2403_17952.binomial_sum_unsignedHarmonicStar_two_one_eq_cleared`
- `Papers.arxiv_2403_17952.binomial_sum_unsignedHarmonicStar_two_one_eq`
- `Papers.arxiv_2403_17952.harmonic_mul_genHarmonic_two_eq`
- `Papers.arxiv_2403_17952.binomial_sum_harmonic_mul_genHarmonic_two_eq`
- `Papers.arxiv_2403_17952.binomial_sum_bellHarmonic_three_eq`
- `Papers.arxiv_2403_17952.binomial_sum_harmonic_cube_eq`

## Source correspondence

- Corollary 3.6:
  `binomial_sum_mhtss_replicate_one_two_eq`
- Corollary 3.7:
  `binomial_sum_mhtss_singleton_succ_eq`
- Example 3.8: `binomial_sum_altGenHarmonic_two_eq`, `binomial_sum_genHarmonic_three_eq`,
  `binomial_sum_unsignedHarmonicStar_one_two_eq`,
  `binomial_sum_unsignedHarmonicStar_two_one_eq`,
  `binomial_sum_unsignedHarmonicStar_two_one_eq_cleared`
- Equation `(535)` and equation `\label{equ-harmonic-12}`:
  `harmonic_mul_genHarmonic_two_eq`, `binomial_sum_harmonic_mul_genHarmonic_two_eq`
- Equations `\label{equ-harmonic-123}`:
  `binomial_sum_bellHarmonic_three_eq`, `binomial_sum_harmonic_cube_eq`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_17952

open Finset

section Helpers

private lemma harmonic_eq_sum_Icc (n : ℕ) :
    (harmonic n : ℝ) = ∑ k ∈ Icc 1 n, (1 / (k : ℝ)) := by
  rw [← Harmonic.genHarmonic_one, show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num,
    Harmonic.genHarmonic_natCast]
  simp

private lemma sum_Icc_inv_eq_harmonic_sub {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (∑ k ∈ Icc a b, (1 / (k : ℝ))) = (harmonic b : ℝ) - (harmonic (a - 1) : ℝ) := by
  rw [harmonic_eq_sum_Icc, harmonic_eq_sum_Icc]
  have hunion : Icc 1 b = Icc 1 (a - 1) ∪ Icc a b := by
    ext k
    simp only [mem_Icc, mem_union]
    omega
  have hdisj : Disjoint (Icc 1 (a - 1)) (Icc a b) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [mem_Icc] at hk1 hk2
    omega
  rw [hunion, sum_union hdisj]
  ring

private lemma harmonic_pred_eq_sub {k : ℕ} (hk : 1 ≤ k) :
    (harmonic (k - 1) : ℝ) = (harmonic k : ℝ) - 1 / (k : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast,
    one_div]
  ring

private lemma sum_antitone_fin2 (n : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ u : {u : Fin 2 → Fin n // Antitone u}, f ((u.1 0 : ℕ) + 1) ((u.1 1 : ℕ) + 1)) =
      ∑ j ∈ Icc 1 n, ∑ l ∈ Icc 1 j, f j l := by
  let S := (Icc 1 n).sigma fun j ↦ Icc 1 j
  have hS : (∑ j ∈ Icc 1 n, ∑ l ∈ Icc 1 j, f j l) = ∑ q ∈ S, f q.1 q.2 := by
    dsimp only [S]
    rw [sum_sigma]
  rw [hS]
  refine sum_bij (fun u _ ↦ ⟨(u.1 0 : ℕ) + 1, (u.1 1 : ℕ) + 1⟩)
    (fun u _ ↦ by
      simp only [S, mem_sigma, mem_Icc]
      have h0 : (u.1 0 : ℕ) < n := (u.1 0).2
      have h1 : (u.1 1 : ℕ) ≤ (u.1 0 : ℕ) := u.2 (by decide : (0 : Fin 2) ≤ 1)
      omega)
    (fun u₁ _ u₂ _ h ↦ by
      simp only [Sigma.mk.injEq, heq_eq_eq] at h
      refine Subtype.ext (funext fun i ↦ Fin.ext ?_)
      fin_cases i
      · exact Nat.succ.inj h.1
      · exact Nat.succ.inj h.2)
    (fun q hq ↦ by
      simp only [S, mem_sigma, mem_Icc] at hq
      refine ⟨⟨![⟨q.1 - 1, by omega⟩, ⟨q.2 - 1, by omega⟩], fun a b hab ↦ ?_⟩, mem_univ _, ?_⟩
      · fin_cases a <;> fin_cases b
        · exact le_rfl
        · exact Fin.mk_le_mk.mpr (by omega)
        · exact absurd hab (by decide)
        · exact le_rfl
      · rcases q with ⟨j, l⟩
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Sigma.mk.injEq, heq_eq_eq]
        exact ⟨Nat.sub_add_cancel hq.1.1, Nat.sub_add_cancel hq.2.1⟩)
    fun _ _ ↦ rfl

private lemma sum_antitone_fin3 (n : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    (∑ u : {u : Fin 3 → Fin n // Antitone u},
        f ((u.1 0 : ℕ) + 1) ((u.1 1 : ℕ) + 1) ((u.1 2 : ℕ) + 1)) =
      ∑ j ∈ Icc 1 n, ∑ l ∈ Icc 1 j, ∑ h ∈ Icc 1 l, f j l h := by
  let S := ((Icc 1 n).sigma fun j ↦ Icc 1 j).sigma fun jl ↦ Icc 1 jl.2
  have hS : (∑ j ∈ Icc 1 n, ∑ l ∈ Icc 1 j, ∑ h ∈ Icc 1 l, f j l h) =
      ∑ q ∈ S, f q.1.1 q.1.2 q.2 := by
    dsimp only [S]
    rw [sum_sigma, sum_sigma]
  rw [hS]
  refine sum_bij (fun u _ ↦ ⟨⟨(u.1 0 : ℕ) + 1, (u.1 1 : ℕ) + 1⟩, (u.1 2 : ℕ) + 1⟩)
    (fun u _ ↦ by
      simp only [S, mem_sigma, mem_Icc]
      have h0 : (u.1 0 : ℕ) < n := (u.1 0).2
      have h10 : (u.1 1 : ℕ) ≤ (u.1 0 : ℕ) := u.2 (by decide : (0 : Fin 3) ≤ 1)
      have h21 : (u.1 2 : ℕ) ≤ (u.1 1 : ℕ) := u.2 (by decide : (1 : Fin 3) ≤ 2)
      omega)
    (fun u₁ _ u₂ _ h ↦ by
      simp only [Sigma.mk.injEq, heq_eq_eq] at h
      refine Subtype.ext (funext fun i ↦ Fin.ext ?_)
      fin_cases i
      · exact Nat.succ.inj h.1.1
      · exact Nat.succ.inj h.1.2
      · exact Nat.succ.inj h.2)
    (fun q hq ↦ by
      rcases q with ⟨⟨j, l⟩, h⟩
      simp only [S, mem_sigma, mem_Icc] at hq
      refine ⟨⟨![⟨j - 1, by omega⟩, ⟨l - 1, by omega⟩, ⟨h - 1, by omega⟩],
        fun a b hab ↦ ?_⟩, mem_univ _, ?_⟩
      · fin_cases a <;> fin_cases b
        · exact le_rfl
        · exact Fin.mk_le_mk.mpr (by omega)
        · exact Fin.mk_le_mk.mpr (by omega)
        · exact absurd hab (by decide)
        · exact le_rfl
        · exact Fin.mk_le_mk.mpr (by omega)
        · exact absurd hab (by decide)
        · exact absurd hab (by decide)
        · exact le_rfl
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Sigma.mk.injEq, heq_eq_eq]
        exact ⟨⟨Nat.sub_add_cancel hq.1.1.1, Nat.sub_add_cancel hq.1.2.1⟩,
          Nat.sub_add_cancel hq.2.1⟩)
    fun _ _ ↦ rfl

private lemma swap_Icc_Icc (n : ℕ) (g : ℕ → ℕ → ℝ) :
    (∑ a ∈ Icc 1 n, ∑ b ∈ Icc 1 a, g a b) = ∑ b ∈ Icc 1 n, ∑ a ∈ Icc b n, g a b := by
  let S := (Icc 1 n).sigma fun a ↦ Icc 1 a
  let T := (Icc 1 n).sigma fun b ↦ Icc b n
  have h1 : (∑ a ∈ Icc 1 n, ∑ b ∈ Icc 1 a, g a b) = ∑ q ∈ S, g q.1 q.2 := by
    dsimp only [S]; rw [sum_sigma]
  have h2 : (∑ b ∈ Icc 1 n, ∑ a ∈ Icc b n, g a b) = ∑ q ∈ T, g q.2 q.1 := by
    dsimp only [T]; rw [sum_sigma]
  rw [h1, h2]
  refine sum_bij (fun q _ ↦ ⟨q.2, q.1⟩)
    (fun q hq ↦ by simp only [S, T, mem_sigma, mem_Icc] at hq ⊢; omega)
    (fun q₁ _ q₂ _ h ↦ by
      rcases q₁ with ⟨a₁, b₁⟩; rcases q₂ with ⟨a₂, b₂⟩
      simp only [Sigma.mk.injEq, heq_eq_eq] at h
      rw [h.1, h.2])
    (fun r hr ↦ ⟨⟨r.2, r.1⟩, by simp only [S, T, mem_sigma, mem_Icc] at hr ⊢; omega, by simp⟩)
    fun _ _ ↦ rfl

end Helpers

section Corollaries36And37

/-- Mneimneh-type binomial sum evaluation for $\zeta_k^\star(\{1\}_{p-1}, 2; z)$: for all
$x, y, z \in \mathbb{R}$ with $x + y \ne 0$ and $y \ne 0$, $n \in \mathbb{N}_0$, and $1 \le p$,
$\sum_{k=0}^n x^k y^{n-k} \binom{n}{k} \zeta_k^\star(\{1\}_{p-1}, 2; z)
  = (-1)^{p-1} (x + y)^n \sum_{j=1}^n \sum_{l=1}^j \frac{1}{l} \left(\frac{y}{x+y}\right)^j
      \left(\left(1 + \frac{x z}{y}\right)^l - 1\right)
      \sum_{i=0}^{p-1} (-1)^i \frac{Y_i(n)}{i!} \frac{s(j, p - i)}{j!}$. -/
theorem binomial_sum_mhtss_replicate_one_two_eq (n : ℕ) {p : ℕ} (hp : 1 ≤ p)
    {x y : ℝ} (hxy : x + y ≠ 0) (hy : y ≠ 0) (z : ℝ) :
    (∑ k ∈ range (n + 1), x ^ k * y ^ (n - k) * (n.choose k : ℝ) *
        mhtss k (List.replicate (p - 1) 1 ++ [2]) z) =
      (-1 : ℝ) ^ (p - 1) * (x + y) ^ n *
        ∑ j ∈ Icc 1 n, ∑ l ∈ Icc 1 j,
          (1 / (l : ℝ)) * (y / (x + y)) ^ j * ((1 + x * z / y) ^ l - 1) *
            ∑ i ∈ range p, (-1 : ℝ) ^ i * (bellHarmonic i n / (i.factorial : ℝ)) *
              ((Nat.stirlingFirst j (p - i) : ℝ) / (j.factorial : ℝ)) := by
  have h := binomial_sum_mhtss_replicate_one_append_eq n hp (m := 1) le_rfl hxy hy z
  rw [h]
  have hsign : (-1 : ℝ) ^ (1 + p) = (-1 : ℝ) ^ (p - 1) := by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
    rw [Nat.add_sub_cancel, show 1 + (q + 1) = q + 2 by omega, pow_add]; simp
  rw [hsign]
  congr 1
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun l hl ↦ ?_
  have hl1 : 1 ≤ l := (mem_Icc.mp hl).1
  rw [sum_range_one]
  simp only [pow_zero, one_mul, bellHarmonic_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    Nat.sub_zero, stirlingFirst_one_right_of_pos hl1]
  have hfac : (l.factorial : ℝ) = (l : ℝ) * ((l - 1).factorial : ℝ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl1
    rw [Nat.add_sub_cancel, Nat.factorial_succ]; push_cast; ring
  have hne_l : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hne_fac : ((l - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hfac]
  field_simp [hne_l, hne_fac]
  congr 1
  exact sum_congr rfl fun _ _ ↦ by ring

/-- Mneimneh-type binomial sum evaluation for $\zeta_k^\star([m + 1]; z)$: for all
$x, y, z \in \mathbb{R}$ with $x + y \ne 0$ and $y \ne 0$, $n \in \mathbb{N}_0$, and $1 \le m$,
$\sum_{k=0}^n x^k y^{n-k} \binom{n}{k} \zeta_k^\star([m + 1]; z)
  = (-1)^{m-1} (x + y)^n \sum_{j=1}^n \sum_{l=1}^j \frac{1}{j} \left(\frac{y}{x+y}\right)^j
      \left(\left(1 + \frac{x z}{y}\right)^l - 1\right)
      \sum_{h=0}^{m-1} (-1)^h \frac{Y_h(j)}{h!} \frac{s(l, m - h)}{l!}$. -/
theorem binomial_sum_mhtss_singleton_succ_eq (n : ℕ) {m : ℕ} (hm : 1 ≤ m)
    {x y : ℝ} (hxy : x + y ≠ 0) (hy : y ≠ 0) (z : ℝ) :
    (∑ k ∈ range (n + 1), x ^ k * y ^ (n - k) * (n.choose k : ℝ) * mhtss k [m + 1] z) =
      (-1 : ℝ) ^ (m - 1) * (x + y) ^ n *
        ∑ j ∈ Icc 1 n, ∑ l ∈ Icc 1 j,
          (1 / (j : ℝ)) * (y / (x + y)) ^ j * ((1 + x * z / y) ^ l - 1) *
            ∑ h ∈ range m, (-1 : ℝ) ^ h * (bellHarmonic h j / (h.factorial : ℝ)) *
              ((Nat.stirlingFirst l (m - h) : ℝ) / (l.factorial : ℝ)) := by
  have h := binomial_sum_mhtss_replicate_one_append_eq n (p := 1) le_rfl hm hxy hy z
  simp only [Nat.sub_self, List.replicate_zero, List.nil_append] at h
  rw [h]
  have hsign : (-1 : ℝ) ^ (m + 1) = (-1 : ℝ) ^ (m - 1) := by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [Nat.add_sub_cancel, show q + 1 + 1 = q + 2 by omega, pow_add]; simp
  rw [hsign]
  congr 1
  refine sum_congr rfl fun j hj ↦ sum_congr rfl fun l _ ↦ ?_
  have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
  rw [sum_range_one]
  simp only [pow_zero, one_mul, bellHarmonic_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    Nat.sub_zero, stirlingFirst_one_right_of_pos hj1]
  have hfac : (j.factorial : ℝ) = (j : ℝ) * ((j - 1).factorial : ℝ) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hj1
    rw [Nat.add_sub_cancel, Nat.factorial_succ]; push_cast; ring
  have hne_j : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hne_fac : ((j - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hfac]
  field_simp [hne_j, hne_fac]
  congr 1
  exact sum_congr rfl fun _ _ ↦ by ring

end Corollaries36And37

section Example38

/-- Mneimneh-type binomial sum evaluation for alternating generalized harmonic numbers
$\bar{H}_k^{(2)}$: for all $x, y \in \mathbb{R}$ and $n \in \mathbb{N}_0$,
$\sum_{k=0}^n x^k y^{n-k} \binom{n}{k} \bar{H}_k^{(2)}
  = \sum_{j=1}^n \sum_{l=1}^j \frac{1}{j l} (x + y)^{n - j} y^{j - l}
      \bigl(y^l - (y - x)^l\bigr)$. -/
theorem binomial_sum_altGenHarmonic_two_eq (n : ℕ) (x y : ℝ) :
    (∑ k ∈ range (n + 1), x ^ k * y ^ (n - k) * (n.choose k : ℝ) * altGenHarmonic k 2) =
      ∑ j ∈ Icc 1 n, ∑ l ∈ Icc 1 j,
        (1 / ((j : ℝ) * (l : ℝ))) * (x + y) ^ (n - j) * y ^ (j - l) * (y ^ l - (y - x) ^ l) := by
  have h := binomial_sum_mhtss_replicate_one_append_eq_cleared n (p := 1) le_rfl 1 x y (-1)
  simp only [Nat.sub_self, List.replicate_zero, List.nil_append, Nat.reduceAdd] at h
  have hlhs : (∑ k ∈ range (n + 1), x ^ k * y ^ (n - k) * (n.choose k : ℝ) * altGenHarmonic k 2) =
      -(∑ k ∈ range (n + 1), x ^ k * y ^ (n - k) * (n.choose k : ℝ) * mhtss k [2] (-1)) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [altGenHarmonic_eq_neg_mhtss]; ring
  rw [hlhs, h, ← sum_neg_distrib]
  have h2 := sum_antitone_fin2 n (fun j l ↦
    (1 / ((j : ℝ) * (l : ℝ))) * (x + y) ^ (n - j) * y ^ (j - l) * (y ^ l - (y - x) ^ l))
  rw [← h2]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [Fin.prod_univ_two]
  have h0 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
  have h1 : (⟨1, by omega⟩ : Fin 2) = 1 := rfl
  simp only [Nat.reduceSub, h0, h1, Nat.cast_add, Nat.cast_one]
  have hsub : x * (-1 : ℝ) + y = y - x := by ring
  rw [hsub]
  ring

/-- Mneimneh-type binomial sum evaluation for generalized harmonic numbers $H_k^{(3)}$:
for all $x, y \in \mathbb{R}$ and $n \in \mathbb{N}_0$,
$\sum_{k=0}^n x^k y^{n-k} \binom{n}{k} H_k^{(3)}
  = \sum_{j=1}^n \sum_{l=1}^j \frac{1}{j l} (x + y)^{n - j} y^{j - l}
      \bigl((x + y)^l - y^l\bigr) (H_j - H_{l - 1})$. -/
theorem binomial_sum_genHarmonic_three_eq (n : ℕ) (x y : ℝ) :
    (∑ k ∈ range (n + 1), x ^ k * y ^ (n - k) * (n.choose k : ℝ) * Harmonic.genHarmonic k 3) =
      ∑ j ∈ Icc 1 n, ∑ l ∈ Icc 1 j,
        (1 / ((j : ℝ) * (l : ℝ))) * (x + y) ^ (n - j) * y ^ (j - l) *
          ((x + y) ^ l - y ^ l) * ((harmonic j : ℝ) - (harmonic (l - 1) : ℝ)) := by
  have h := binomial_sum_mhtss_replicate_one_append_eq_cleared n (p := 1) le_rfl 2 x y 1
  simp only [Nat.sub_self, List.replicate_zero, List.nil_append, Nat.reduceAdd, mhtss_one_right,
    unsignedHarmonicStar_singleton, Nat.cast_ofNat, mul_one] at h
  rw [h]
  have h3 := sum_antitone_fin3 n (fun j r l ↦
    (x + y) ^ (n - j) * y ^ (j - l) * ((x + y) ^ l - y ^ l) / ((j : ℝ) * (r : ℝ) * (l : ℝ)))
  have heq : (∑ u : {u : Fin 3 → Fin n // Antitone u},
        (x + y) ^ (n - ((u.1 ⟨0, by omega⟩ : ℕ) + 1)) *
          y ^ (((u.1 ⟨0, by omega⟩ : ℕ) + 1) - ((u.1 ⟨2, by omega⟩ : ℕ) + 1)) *
          ((x + y) ^ ((u.1 ⟨2, by omega⟩ : ℕ) + 1) - y ^ ((u.1 ⟨2, by omega⟩ : ℕ) + 1)) /
          ∏ i : Fin 3, (((u.1 i : ℕ) + 1 : ℝ))) =
      ∑ j ∈ Icc 1 n, ∑ r ∈ Icc 1 j, ∑ l ∈ Icc 1 r,
        (x + y) ^ (n - j) * y ^ (j - l) * ((x + y) ^ l - y ^ l) /
          ((j : ℝ) * (r : ℝ) * (l : ℝ)) := by
    rw [← h3]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [Fin.prod_univ_three]
    have h0 : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
    have h2 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
    simp only [h0, h2, Nat.cast_add, Nat.cast_one]
  rw [heq]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [swap_Icc_Icc j]
  refine sum_congr rfl fun l hl ↦ ?_
  have hl1 : 1 ≤ l := (mem_Icc.mp hl).1
  have hlj : l ≤ j := (mem_Icc.mp hl).2
  rw [← sum_Icc_inv_eq_harmonic_sub hl1 hlj, mul_sum]
  exact sum_congr rfl fun r _ ↦ by ring

/-- Mneimneh-type binomial sum evaluation for $\zeta_k^\star(1, 2)$:
for all $x, y \in \mathbb{R}$ and $n \in \mathbb{N}_0$,
$\sum_{k=0}^n x^k y^{n-k} \binom{n}{k} \zeta_k^\star(1, 2)
  = \sum_{j=1}^n \sum_{l=1}^j \frac{1}{j l} (x + y)^{n - j} y^{j - l}
      \bigl((x + y)^l - y^l\bigr) (H_n - H_{j - 1})$. -/
theorem binomial_sum_unsignedHarmonicStar_one_two_eq (n : ℕ) (x y : ℝ) :
    (∑ k ∈ range (n + 1), x ^ k * y ^ (n - k) * (n.choose k : ℝ) *
        MultipleZeta.unsignedHarmonicStar k [1, 2]) =
      ∑ j ∈ Icc 1 n, ∑ l ∈ Icc 1 j,
        (1 / ((j : ℝ) * (l : ℝ))) * (x + y) ^ (n - j) * y ^ (j - l) *
          ((x + y) ^ l - y ^ l) * ((harmonic n : ℝ) - (harmonic (j - 1) : ℝ)) := by
  have h := binomial_sum_mhtss_replicate_one_append_eq_cleared n (p := 2) (by decide) 1 x y 1
  simp only [Nat.reduceSub, List.replicate_one, List.cons_append, List.nil_append, Nat.reduceAdd,
    mhtss_one_right, mul_one] at h
  rw [h]
  have h3 := sum_antitone_fin3 n (fun r j l ↦
    (x + y) ^ (n - j) * y ^ (j - l) * ((x + y) ^ l - y ^ l) / ((r : ℝ) * (j : ℝ) * (l : ℝ)))
  have heq : (∑ u : {u : Fin 3 → Fin n // Antitone u},
        (x + y) ^ (n - ((u.1 ⟨1, by omega⟩ : ℕ) + 1)) *
          y ^ (((u.1 ⟨1, by omega⟩ : ℕ) + 1) - ((u.1 ⟨2, by omega⟩ : ℕ) + 1)) *
          ((x + y) ^ ((u.1 ⟨2, by omega⟩ : ℕ) + 1) - y ^ ((u.1 ⟨2, by omega⟩ : ℕ) + 1)) /
          ∏ i : Fin 3, (((u.1 i : ℕ) + 1 : ℝ))) =
      ∑ r ∈ Icc 1 n, ∑ j ∈ Icc 1 r, ∑ l ∈ Icc 1 j,
        (x + y) ^ (n - j) * y ^ (j - l) * ((x + y) ^ l - y ^ l) /
          ((r : ℝ) * (j : ℝ) * (l : ℝ)) := by
    rw [← h3]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [Fin.prod_univ_three]
    have h1 : (⟨1, by omega⟩ : Fin 3) = 1 := rfl
    have h2 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
    simp only [h1, h2, Nat.cast_add, Nat.cast_one]
  rw [heq, swap_Icc_Icc n (fun r j ↦ ∑ l ∈ Icc 1 j,
    (x + y) ^ (n - j) * y ^ (j - l) * ((x + y) ^ l - y ^ l) / ((r : ℝ) * (j : ℝ) * (l : ℝ)))]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
  have hjn : j ≤ n := (mem_Icc.mp hj).2
  rw [sum_comm]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [← sum_Icc_inv_eq_harmonic_sub hj1 hjn, mul_sum]
  exact sum_congr rfl fun r _ ↦ by ring

/-- Cleared-denominator polynomial form of the Mneimneh-type binomial sum for
$\zeta_k^\star(2, 1)$: for all $x, y \in \mathbb{R}$ and $n \in \mathbb{N}_0$,
$\sum_{k=0}^n x^k y^{n-k} \binom{n}{k} \zeta_k^\star(2, 1)
  = \sum_{j=1}^n \sum_{l=1}^j \sum_{h=1}^l \frac{1}{j l h}
      (x + y)^{n - j} y^{j - l} \bigl((x + y)^l - (x + y)^{l - h} y^h\bigr)$. -/
theorem binomial_sum_unsignedHarmonicStar_two_one_eq_cleared (n : ℕ) (x y : ℝ) :
    (∑ k ∈ range (n + 1), x ^ k * y ^ (n - k) * (n.choose k : ℝ) *
        MultipleZeta.unsignedHarmonicStar k [2, 1]) =
      ∑ j ∈ Icc 1 n, ∑ l ∈ Icc 1 j, ∑ h ∈ Icc 1 l,
        (1 / ((j : ℝ) * (l : ℝ) * (h : ℝ))) * (x + y) ^ (n - j) * y ^ (j - l) *
          ((x + y) ^ l - (x + y) ^ (l - h) * y ^ h) := by
  have h := binomial_sum_unsignedHarmonicStar_two_block_eq_cleared n (p := 1) le_rfl 0 (r := 2)
    (by decide) x y
  simp only [Nat.sub_self, List.replicate_zero, List.nil_append, Nat.reduceAdd, Nat.reduceSub,
    List.replicate_one, List.cons_append] at h
  rw [h]
  have h3 := sum_antitone_fin3 n (fun j l t ↦
    (1 / ((j : ℝ) * (l : ℝ) * (t : ℝ))) * (x + y) ^ (n - j) * y ^ (j - l) *
      ((x + y) ^ l - (x + y) ^ (l - t) * y ^ t))
  rw [← h3]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [Fin.prod_univ_three]
  have h0 : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
  have h1 : (⟨1, by omega⟩ : Fin 3) = 1 := rfl
  have h2 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
  simp only [h0, h1, h2, Nat.cast_add, Nat.cast_one]
  ring

/-- Mneimneh-type binomial sum evaluation for $\zeta_k^\star(2, 1)$: for all
$x, y \in \mathbb{R}$ with $x + y \ne 0$ and $n \in \mathbb{N}_0$,
$\sum_{k=0}^n x^k y^{n-k} \binom{n}{k} \zeta_k^\star(2, 1)
  = \sum_{j=1}^n \sum_{l=1}^j \sum_{h=1}^l \frac{1}{j l h}
      (x + y)^{n - j} y^{j - l} (x + y)^l \bigl(1 - (x + y)^{-h} y^h\bigr)$. -/
theorem binomial_sum_unsignedHarmonicStar_two_one_eq (n : ℕ) {x y : ℝ} (hxy : x + y ≠ 0) :
    (∑ k ∈ range (n + 1), x ^ k * y ^ (n - k) * (n.choose k : ℝ) *
        MultipleZeta.unsignedHarmonicStar k [2, 1]) =
      ∑ j ∈ Icc 1 n, ∑ l ∈ Icc 1 j, ∑ h ∈ Icc 1 l,
        (1 / ((j : ℝ) * (l : ℝ) * (h : ℝ))) * (x + y) ^ (n - j) * y ^ (j - l) * (x + y) ^ l *
          (1 - (x + y) ^ (-(h : ℤ)) * y ^ h) := by
  rw [binomial_sum_unsignedHarmonicStar_two_one_eq_cleared]
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun l _ ↦ sum_congr rfl fun h hh ↦ ?_
  have hhl : h ≤ l := (mem_Icc.mp hh).2
  have hpow : (x + y) ^ l * (1 - (x + y) ^ (-(h : ℤ)) * y ^ h) =
      (x + y) ^ l - (x + y) ^ (l - h) * y ^ h := by
    rw [mul_sub, mul_one]
    congr 1
    rw [← mul_assoc, ← zpow_natCast (x + y) l, ← zpow_add₀ hxy,
      show (l : ℤ) + -(h : ℤ) = ((l - h : ℕ) : ℤ) by omega, zpow_natCast]
  calc (1 / ((j : ℝ) * (l : ℝ) * (h : ℝ))) * (x + y) ^ (n - j) * y ^ (j - l) *
          ((x + y) ^ l - (x + y) ^ (l - h) * y ^ h)
      = (1 / ((j : ℝ) * (l : ℝ) * (h : ℝ))) * (x + y) ^ (n - j) * y ^ (j - l) *
          ((x + y) ^ l * (1 - (x + y) ^ (-(h : ℤ)) * y ^ h)) := by rw [hpow]
    _ = _ := by ring

end Example38

section HarmonicProductsAndCubes

/-- Stuffle product identity: for all $k \in \mathbb{N}_0$,
$H_k H_k^{(2)} = \zeta_k^\star(1, 2) + \zeta_k^\star(2, 1) - H_k^{(3)}$. -/
theorem harmonic_mul_genHarmonic_two_eq (k : ℕ) :
    (harmonic k : ℝ) * Harmonic.genHarmonic k 2 =
      MultipleZeta.unsignedHarmonicStar k [1, 2] + MultipleZeta.unsignedHarmonicStar k [2, 1] -
        Harmonic.genHarmonic k 3 := by
  induction k with
  | zero =>
    simp [MultipleZeta.unsignedHarmonicStar_zero_of_ne_nil (List.cons_ne_nil _ _)]
  | succ k ih =>
    have hH : (harmonic (k + 1) : ℝ) = (harmonic k : ℝ) + 1 / ((k + 1 : ℕ) : ℝ) := by
      rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, one_div]
    have hH2 : Harmonic.genHarmonic (k + 1) 2 =
        Harmonic.genHarmonic k 2 + 1 / ((k + 1 : ℕ) : ℝ) ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Harmonic.genHarmonic_natCast,
        Harmonic.genHarmonic_natCast, sum_Icc_succ_top (Nat.succ_pos k)]
    have hH3 : Harmonic.genHarmonic (k + 1) 3 =
        Harmonic.genHarmonic k 3 + 1 / ((k + 1 : ℕ) : ℝ) ^ 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Harmonic.genHarmonic_natCast,
        Harmonic.genHarmonic_natCast, sum_Icc_succ_top (Nat.succ_pos k)]
    have h12 : MultipleZeta.unsignedHarmonicStar (k + 1) [1, 2] =
        MultipleZeta.unsignedHarmonicStar k [1, 2] +
          (1 / ((k + 1 : ℕ) : ℝ)) * Harmonic.genHarmonic (k + 1) 2 := by
      rw [← mhtss_one_right, mhtss_succ, mhtss_one_right, mhtss_one_right,
        unsignedHarmonicStar_singleton, Nat.cast_ofNat, pow_one]
    have h21 : MultipleZeta.unsignedHarmonicStar (k + 1) [2, 1] =
        MultipleZeta.unsignedHarmonicStar k [2, 1] +
          (1 / ((k + 1 : ℕ) : ℝ) ^ 2) * (harmonic (k + 1) : ℝ) := by
      rw [← mhtss_one_right, mhtss_succ, mhtss_one_right, mhtss_one_right,
        unsignedHarmonicStar_singleton, Nat.cast_one, Harmonic.genHarmonic_one]
    rw [hH, hH2, hH3, h12, h21, hH, hH2]
    linear_combination ih

/-- Mneimneh-type binomial sum evaluation for the harmonic product $H_k H_k^{(2)}$: for all
$x, y \in \mathbb{R}$ with $x + y \ne 0$ and $n \in \mathbb{N}_0$,
$\sum_{k=0}^n x^k y^{n-k} \binom{n}{k} H_k H_k^{(2)}
  = \sum_{j=1}^n \sum_{l=1}^j \frac{1}{j l} (x + y)^{n - j} y^{j - l} \bigl((x + y)^l - y^l\bigr)
      \bigl(H_n - 2 H_j + H_l + \frac{1}{j} - \frac{1}{l}\bigr)
    + \sum_{j=1}^n \sum_{l=1}^j \frac{1}{j l} (x + y)^{n - j} y^{j - l} (x + y)^l
        \bigl(H_l - \sum_{h=1}^l \frac{(x + y)^{-h} y^h}{h}\bigr)$. -/
theorem binomial_sum_harmonic_mul_genHarmonic_two_eq (n : ℕ) {x y : ℝ} (hxy : x + y ≠ 0) :
    (∑ k ∈ range (n + 1), x ^ k * y ^ (n - k) * (n.choose k : ℝ) *
        ((harmonic k : ℝ) * Harmonic.genHarmonic k 2)) =
      (∑ j ∈ Icc 1 n, ∑ l ∈ Icc 1 j,
        (1 / ((j : ℝ) * (l : ℝ))) * (x + y) ^ (n - j) * y ^ (j - l) * ((x + y) ^ l - y ^ l) *
          ((harmonic n : ℝ) - 2 * (harmonic j : ℝ) + (harmonic l : ℝ) +
            1 / (j : ℝ) - 1 / (l : ℝ))) +
      ∑ j ∈ Icc 1 n, ∑ l ∈ Icc 1 j,
        (1 / ((j : ℝ) * (l : ℝ))) * (x + y) ^ (n - j) * y ^ (j - l) * (x + y) ^ l *
          ((harmonic l : ℝ) - ∑ h ∈ Icc 1 l, (x + y) ^ (-(h : ℤ)) * y ^ h / (h : ℝ)) := by
  have hsplit : (∑ k ∈ range (n + 1), x ^ k * y ^ (n - k) * (n.choose k : ℝ) *
        ((harmonic k : ℝ) * Harmonic.genHarmonic k 2)) =
      (∑ k ∈ range (n + 1), x ^ k * y ^ (n - k) * (n.choose k : ℝ) *
          MultipleZeta.unsignedHarmonicStar k [1, 2]) +
      (∑ k ∈ range (n + 1), x ^ k * y ^ (n - k) * (n.choose k : ℝ) *
          MultipleZeta.unsignedHarmonicStar k [2, 1]) -
      (∑ k ∈ range (n + 1), x ^ k * y ^ (n - k) * (n.choose k : ℝ) * Harmonic.genHarmonic k 3) := by
    rw [← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [harmonic_mul_genHarmonic_two_eq]; ring
  rw [hsplit, binomial_sum_unsignedHarmonicStar_one_two_eq,
    binomial_sum_unsignedHarmonicStar_two_one_eq n hxy, binomial_sum_genHarmonic_three_eq]
  have hdiff :
      (∑ j ∈ Icc 1 n, ∑ l ∈ Icc 1 j,
          (1 / ((j : ℝ) * (l : ℝ))) * (x + y) ^ (n - j) * y ^ (j - l) * ((x + y) ^ l - y ^ l) *
            ((harmonic n : ℝ) - (harmonic (j - 1) : ℝ))) -
      (∑ j ∈ Icc 1 n, ∑ l ∈ Icc 1 j,
          (1 / ((j : ℝ) * (l : ℝ))) * (x + y) ^ (n - j) * y ^ (j - l) * ((x + y) ^ l - y ^ l) *
            ((harmonic j : ℝ) - (harmonic (l - 1) : ℝ))) =
      ∑ j ∈ Icc 1 n, ∑ l ∈ Icc 1 j,
        (1 / ((j : ℝ) * (l : ℝ))) * (x + y) ^ (n - j) * y ^ (j - l) * ((x + y) ^ l - y ^ l) *
          ((harmonic n : ℝ) - 2 * (harmonic j : ℝ) + (harmonic l : ℝ) +
            1 / (j : ℝ) - 1 / (l : ℝ)) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun l hl ↦ ?_
    rw [harmonic_pred_eq_sub (mem_Icc.mp hj).1, harmonic_pred_eq_sub (mem_Icc.mp hl).1]
    ring
  have h21 :
      (∑ j ∈ Icc 1 n, ∑ l ∈ Icc 1 j, ∑ h ∈ Icc 1 l,
        (1 / ((j : ℝ) * (l : ℝ) * (h : ℝ))) * (x + y) ^ (n - j) * y ^ (j - l) * (x + y) ^ l *
          (1 - (x + y) ^ (-(h : ℤ)) * y ^ h)) =
      ∑ j ∈ Icc 1 n, ∑ l ∈ Icc 1 j,
        (1 / ((j : ℝ) * (l : ℝ))) * (x + y) ^ (n - j) * y ^ (j - l) * (x + y) ^ l *
          ((harmonic l : ℝ) - ∑ h ∈ Icc 1 l, (x + y) ^ (-(h : ℤ)) * y ^ h / (h : ℝ)) := by
    refine sum_congr rfl fun j _ ↦ sum_congr rfl fun l _ ↦ ?_
    rw [harmonic_eq_sum_Icc, ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun h _ ↦ by ring
  linarith [hdiff, h21]

/-- Mneimneh-type binomial sum evaluation for the cubic harmonic combination
$H_k^3 + 3 H_k H_k^{(2)} + 2 H_k^{(3)}$: for all $x, y \in \mathbb{R}$ with $x + y \ne 0$ and
$n \in \mathbb{N}_0$,
$\sum_{k=0}^n x^k y^{n-k} \binom{n}{k} \bigl(H_k^3 + 3 H_k H_k^{(2)} + 2 H_k^{(3)}\bigr)
  = 3 (x + y)^n \sum_{j=1}^n \frac{1}{j} \left(1 - \Big(\frac{y}{x+y}\Big)^j\right)
      \bigl(H_n^2 + H_n^{(2)} - 2 H_n H_{j-1} + H_{j-1}^2 - H_{j-1}^{(2)}\bigr)$. -/
theorem binomial_sum_bellHarmonic_three_eq (n : ℕ) {x y : ℝ} (hxy : x + y ≠ 0) :
    (∑ k ∈ range (n + 1), x ^ k * y ^ (n - k) * (n.choose k : ℝ) *
        ((harmonic k : ℝ) ^ 3 + 3 * (harmonic k : ℝ) * Harmonic.genHarmonic k 2 +
          2 * Harmonic.genHarmonic k 3)) =
      3 * (x + y) ^ n * ∑ j ∈ Icc 1 n, (1 / (j : ℝ)) * (1 - (y / (x + y)) ^ j) *
        ((harmonic n : ℝ) ^ 2 + Harmonic.genHarmonic n 2 -
          2 * (harmonic n : ℝ) * (harmonic (j - 1) : ℝ) +
          (harmonic (j - 1) : ℝ) ^ 2 - Harmonic.genHarmonic (j - 1) 2) := by
  have h := congrArg (6 * ·) (binomial_sum_mhtss_replicate_one_eq n (p := 3) (by decide) hxy 1)
  simp only [mhtss_one_right, mul_one, div_self hxy, one_pow, Nat.reduceSub,
    show (-1 : ℝ) ^ 2 = 1 by norm_num, one_mul] at h
  have hlhs : 6 * (∑ k ∈ range (n + 1), x ^ k * y ^ (n - k) * (n.choose k : ℝ) *
        MultipleZeta.unsignedHarmonicStar k (List.replicate 3 1)) =
      ∑ k ∈ range (n + 1), x ^ k * y ^ (n - k) * (n.choose k : ℝ) *
        ((harmonic k : ℝ) ^ 3 + 3 * (harmonic k : ℝ) * Harmonic.genHarmonic k 2 +
          2 * Harmonic.genHarmonic k 3) := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [unsignedHarmonicStar_replicate_one_eq_bellHarmonic_div_factorial k 3, bellHarmonic_three]
    norm_num [Nat.factorial]
    ring
  rw [← hlhs, h]
  have hrhs :
      6 * ((x + y) ^ n * ∑ j ∈ Icc 1 n, (1 - (y / (x + y)) ^ j) *
        ∑ i ∈ range 3, (-1 : ℝ) ^ i * (bellHarmonic i n / (i.factorial : ℝ)) *
          ((Nat.stirlingFirst j (3 - i) : ℝ) / (j.factorial : ℝ))) =
      3 * (x + y) ^ n * ∑ j ∈ Icc 1 n, (1 / (j : ℝ)) * (1 - (y / (x + y)) ^ j) *
        ((harmonic n : ℝ) ^ 2 + Harmonic.genHarmonic n 2 -
          2 * (harmonic n : ℝ) * (harmonic (j - 1) : ℝ) +
          (harmonic (j - 1) : ℝ) ^ 2 - Harmonic.genHarmonic (j - 1) 2) := by
    rw [← mul_assoc, mul_sum, mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
    rw [sum_range_succ, sum_range_succ, sum_range_one]
    simp only [Nat.reduceSub, Nat.sub_zero, pow_zero, pow_one, one_mul,
      show (-1 : ℝ) ^ 2 = 1 by norm_num, bellHarmonic_zero, bellHarmonic_one, bellHarmonic_two,
      stirlingFirst_one_right_of_pos hj1, stirlingFirst_two_right hj1,
      stirlingFirst_three_right hj1]
    have hfac : (j.factorial : ℝ) = (j : ℝ) * ((j - 1).factorial : ℝ) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj1
      rw [Nat.add_sub_cancel, Nat.factorial_succ]; push_cast; ring
    have hne_j : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hne_fac : ((j - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hfac]
    norm_num [Nat.factorial]
    field_simp [hne_j, hne_fac]
    ring
  exact hrhs

/-- Mneimneh-type binomial sum evaluation for cubic harmonic numbers $H_k^3$: for all
$x, y \in \mathbb{R}$ with $x + y \ne 0$ and $n \in \mathbb{N}_0$,
$\sum_{k=0}^n x^k y^{n-k} \binom{n}{k} H_k^3
  = 3 (x + y)^n \sum_{j=1}^n \frac{1}{j} \left(1 - \Big(\frac{y}{x+y}\Big)^j\right)
      \bigl(H_n^2 + H_n^{(2)} - 2 H_n H_{j-1} + H_{j-1}^2 - H_{j-1}^{(2)}\bigr)
    - \sum_{j=1}^n \sum_{l=1}^j \frac{1}{j l} (x + y)^{n - j} y^{j - l} \bigl((x + y)^l - y^l\bigr)
        \bigl(3 H_n - 4 H_j + H_l + \frac{3}{j} - \frac{1}{l}\bigr)
    - 3 \sum_{j=1}^n \sum_{l=1}^j \frac{1}{j l} (x + y)^{n - j} y^{j - l} (x + y)^l
        \bigl(H_l - \sum_{h=1}^l \frac{(x + y)^{-h} y^h}{h}\bigr)$. -/
theorem binomial_sum_harmonic_cube_eq (n : ℕ) {x y : ℝ} (hxy : x + y ≠ 0) :
    (∑ k ∈ range (n + 1), x ^ k * y ^ (n - k) * (n.choose k : ℝ) * (harmonic k : ℝ) ^ 3) =
      3 * (x + y) ^ n * ∑ j ∈ Icc 1 n, (1 / (j : ℝ)) * (1 - (y / (x + y)) ^ j) *
          ((harmonic n : ℝ) ^ 2 + Harmonic.genHarmonic n 2 -
            2 * (harmonic n : ℝ) * (harmonic (j - 1) : ℝ) +
            (harmonic (j - 1) : ℝ) ^ 2 - Harmonic.genHarmonic (j - 1) 2) -
        ∑ j ∈ Icc 1 n, ∑ l ∈ Icc 1 j,
          (1 / ((j : ℝ) * (l : ℝ))) * (x + y) ^ (n - j) * y ^ (j - l) * ((x + y) ^ l - y ^ l) *
            (3 * (harmonic n : ℝ) - 4 * (harmonic j : ℝ) + (harmonic l : ℝ) +
              3 / (j : ℝ) - 1 / (l : ℝ)) -
        3 * ∑ j ∈ Icc 1 n, ∑ l ∈ Icc 1 j,
          (1 / ((j : ℝ) * (l : ℝ))) * (x + y) ^ (n - j) * y ^ (j - l) * (x + y) ^ l *
            ((harmonic l : ℝ) - ∑ h ∈ Icc 1 l, (x + y) ^ (-(h : ℤ)) * y ^ h / (h : ℝ)) := by
  have h1 := binomial_sum_bellHarmonic_three_eq n hxy
  have h2 := binomial_sum_harmonic_mul_genHarmonic_two_eq n hxy
  have h3 := binomial_sum_genHarmonic_three_eq n x y
  have hsplit : (∑ k ∈ range (n + 1), x ^ k * y ^ (n - k) * (n.choose k : ℝ) *
        (harmonic k : ℝ) ^ 3) =
      (∑ k ∈ range (n + 1), x ^ k * y ^ (n - k) * (n.choose k : ℝ) *
          ((harmonic k : ℝ) ^ 3 + 3 * (harmonic k : ℝ) * Harmonic.genHarmonic k 2 +
            2 * Harmonic.genHarmonic k 3)) -
      3 * (∑ k ∈ range (n + 1), x ^ k * y ^ (n - k) * (n.choose k : ℝ) *
          ((harmonic k : ℝ) * Harmonic.genHarmonic k 2)) -
      2 * (∑ k ∈ range (n + 1), x ^ k * y ^ (n - k) * (n.choose k : ℝ) *
          Harmonic.genHarmonic k 3) := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring
  have hcomb :
      3 * (∑ j ∈ Icc 1 n, ∑ l ∈ Icc 1 j,
          (1 / ((j : ℝ) * (l : ℝ))) * (x + y) ^ (n - j) * y ^ (j - l) * ((x + y) ^ l - y ^ l) *
            ((harmonic n : ℝ) - 2 * (harmonic j : ℝ) + (harmonic l : ℝ) +
              1 / (j : ℝ) - 1 / (l : ℝ))) +
      2 * (∑ j ∈ Icc 1 n, ∑ l ∈ Icc 1 j,
          (1 / ((j : ℝ) * (l : ℝ))) * (x + y) ^ (n - j) * y ^ (j - l) * ((x + y) ^ l - y ^ l) *
            ((harmonic j : ℝ) - (harmonic (l - 1) : ℝ))) =
      ∑ j ∈ Icc 1 n, ∑ l ∈ Icc 1 j,
        (1 / ((j : ℝ) * (l : ℝ))) * (x + y) ^ (n - j) * y ^ (j - l) * ((x + y) ^ l - y ^ l) *
          (3 * (harmonic n : ℝ) - 4 * (harmonic j : ℝ) + (harmonic l : ℝ) +
            3 / (j : ℝ) - 1 / (l : ℝ)) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun l hl ↦ ?_
    rw [harmonic_pred_eq_sub (mem_Icc.mp hl).1]
    ring
  linarith [hsplit, h1, h2, h3, hcomb]

end HarmonicProductsAndCubes

end Papers.arxiv_2403_17952
