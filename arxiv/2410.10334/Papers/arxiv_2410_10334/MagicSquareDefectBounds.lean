module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Souvik Ray, "Component Spectrum of Large
   Sparse Uniformly Random Magical Squares", arXiv:2410.10334, https://arxiv.org/abs/2410.10334v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10334.MagicSquareDefectSum

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Defect-Core $O(1/n)$ Estimate for the Configuration Model of Magical Squares

Formalizes the $O(1/n)$ upper bound on the defect-core weight sum `defectWeightSum n r` from the
configuration-model expansion of `MagicSquare.magicSquareCount n r` ($H(n, r)$) backing Equation
`\label{asymp}` in Section 1 of Souvik Ray, *Component Spectrum of Large Sparse Uniformly Random
Magical Squares* (`arXiv:2410.10334v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `MagicSquare.sum_derangWeight_defect_le`:
  `∃ C > 0, ∀ n ≥ 1, defectWeightSum n r ≤ C / n` for `2 ≤ r`.

## Source correspondence

Source file: `main.tex` (`arXiv:2410.10334v1`, Section 1):

* Equation `\label{asymp}` (defect-core contribution):
  `MagicSquare.sum_derangWeight_defect_le`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Nat

namespace Papers.arxiv_2410_10334.MagicSquare

/-! ### Defect-Core $O(1/n)$ Estimate -/

section DefectBound

private lemma descFactorial_le_pow_real (a b : ℕ) : (a.descFactorial b : ℝ) ≤ (a : ℝ) ^ b := by
  exact_mod_cast Nat.descFactorial_le_pow a b

private lemma pow_div_factorial_le_exp (a : ℕ) : (a : ℝ) ^ a / (a ! : ℝ) ≤ Real.exp a := by
  have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg a) (a + 1)
  exact (Finset.single_le_sum (f := fun j ↦ (a : ℝ) ^ j / (j ! : ℝ))
    (fun j _ ↦ div_nonneg (pow_nonneg (Nat.cast_nonneg a) j) (Nat.cast_nonneg _))
    (Finset.mem_range.mpr (Nat.lt_succ_self a))).trans hsum

private lemma factorial_ge_div_exp (a : ℕ) : ((a : ℝ) / Real.exp 1) ^ a ≤ (a ! : ℝ) := by
  rw [div_pow, div_le_iff₀ (pow_pos (Real.exp_pos 1) a)]
  have hexp : Real.exp (a : ℝ) = (Real.exp 1) ^ a := by rw [← Real.exp_nat_mul, mul_one]
  calc (a : ℝ) ^ a = ((a : ℝ) ^ a / (a ! : ℝ)) * (a ! : ℝ) := by
        field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)]
    _ ≤ Real.exp a * (a ! : ℝ) := by gcongr; exact pow_div_factorial_le_exp a
    _ = (a ! : ℝ) * (Real.exp 1) ^ a := by rw [hexp, mul_comm]

private lemma choose_le_exp_div_pow (n k : ℕ) (hk : 1 ≤ k) :
    (n.choose k : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hfac_pos : (0 : ℝ) < k ! := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hchoose : (n.choose k : ℝ) = (n.descFactorial k : ℝ) / (k ! : ℝ) := by
    rw [eq_div_iff hfac_pos.ne']
    exact_mod_cast (mul_comm (n.choose k) (k !)).trans
      (Nat.descFactorial_eq_factorial_mul_choose n k).symm
  rw [hchoose]
  calc (n.descFactorial k : ℝ) / (k ! : ℝ)
      ≤ (n : ℝ) ^ k / ((k : ℝ) / Real.exp 1) ^ k :=
        div_le_div₀ (pow_nonneg (Nat.cast_nonneg n) k) (descFactorial_le_pow_real n k)
          (pow_pos (div_pos hk_pos (Real.exp_pos 1)) k) (factorial_ge_div_exp k)
    _ = (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
        rw [div_pow, div_pow, div_div_eq_mul_div, mul_pow, mul_comm ((n : ℝ) ^ k)]

private lemma factorial_ratio_le_exp_div {N K : ℕ} (hK : 1 ≤ K) (hKN : K ≤ N) :
    (((N - K)! : ℕ) : ℝ) / ((N ! : ℕ) : ℝ) ≤ (Real.exp 1 / (N : ℝ)) ^ K := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le hK hKN)
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hdesc_eq : ((N.descFactorial K : ℕ) : ℝ) = ((N ! : ℕ) : ℝ) / (((N - K)! : ℕ) : ℝ) := by
    have hnat := Nat.factorial_mul_descFactorial hKN
    have hne : (((N - K)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [eq_div_iff hne]; exact_mod_cast (mul_comm _ _).trans hnat
  have hdesc_ge : ((N : ℝ) / Real.exp 1) ^ K ≤ (N.descFactorial K : ℝ) := by
    have hchoose_ge : ((N : ℝ) / (K : ℝ)) ^ K * (K ! : ℝ) ≤ (N.descFactorial K : ℝ) := by
      have h1 : (N.descFactorial K : ℝ) = ∏ j ∈ Finset.range K, ((N - j : ℕ) : ℝ) := by
        exact_mod_cast Nat.descFactorial_eq_prod_range N K
      have h2 : (K ! : ℝ) = ∏ j ∈ Finset.range K, ((K - j : ℕ) : ℝ) := by
        rw [← Nat.descFactorial_self K]; exact_mod_cast Nat.descFactorial_eq_prod_range K K
      have hpow : ((N : ℝ) / (K : ℝ)) ^ K =
          ∏ _j ∈ Finset.range K, ((N : ℝ) / (K : ℝ)) := by
        rw [Finset.prod_const, Finset.card_range]
      rw [h1, h2, hpow, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j hj ↦ ?_
      have hjK : j < K := Finset.mem_range.mp hj
      rw [div_mul_eq_mul_div, div_le_iff₀ hK_pos]
      have hnat : N * (K - j) ≤ (N - j) * K := by zify [hjK.le, hjK.le.trans hKN]; nlinarith
      exact_mod_cast hnat
    calc ((N : ℝ) / Real.exp 1) ^ K
        = ((N : ℝ) / (K : ℝ)) ^ K * ((K : ℝ) / Real.exp 1) ^ K := by
          rw [← mul_pow]; congr 1; field_simp [hK_pos.ne']
      _ ≤ ((N : ℝ) / (K : ℝ)) ^ K * (K ! : ℝ) := by gcongr; exact factorial_ge_div_exp K
      _ ≤ (N.descFactorial K : ℝ) := hchoose_ge
  rw [← one_div_div (((N ! : ℕ) : ℝ)) (((N - K)! : ℕ) : ℝ), ← hdesc_eq,
    one_div_le (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hKN))
      (pow_pos (div_pos (Real.exp_pos 1) hN_pos) K), ← one_div_pow, one_div_div]
  exact hdesc_ge

private lemma factorial_div_sub_le_pow {r s : ℕ} (hs : s ≤ r) :
    ((r ! : ℕ) : ℝ) / (((r - s)! : ℕ) : ℝ) ≤ (r : ℝ) ^ s := by
  have hdesc : ((r.descFactorial s : ℕ) : ℝ) = ((r ! : ℕ) : ℝ) / (((r - s)! : ℕ) : ℝ) := by
    have hnat := Nat.factorial_mul_descFactorial hs
    have hne : (((r - s)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [eq_div_iff hne]; exact_mod_cast (mul_comm _ _).trans hnat
  rw [← hdesc]; exact descFactorial_le_pow_real r s

private lemma matRowSum_eq' {n : ℕ} (D : Matrix (Fin n) (Fin n) ℕ) (i : Fin n) :
    matRowSum D i = ∑ j : Fin n, D i j := by rfl

private lemma matColSum_eq' {n : ℕ} (D : Matrix (Fin n) (Fin n) ℕ) (j : Fin n) :
    matColSum D j = ∑ i : Fin n, D i j := by rfl

private lemma matTotalSum_zero (m r : ℕ) :
    matTotalSum (0 : DefectDerangMatrix m r).toMatrix = 0 := by
  rw [matTotalSum_eq_sum_rowSum]; simp [matRowSum_eq']

private lemma derangWeightRel_le {n r k : ℕ} (hr : 2 ≤ r) (hk : k < n)
    (E : DefectDerangMatrix (n - k) r) (hE : E ≠ 0) :
    derangWeightRel n r k E ≤
      (Real.exp 1 * (r : ℝ) ^ 2 / ((n * r - 2 * k : ℕ) : ℝ)) ^ matTotalSum E.toMatrix := by
  let K' := matTotalSum E.toMatrix; let N := n * r - 2 * k
  have hK'_pos : 1 ≤ K' := by
    by_contra h0; apply hE; ext i j
    rw [DefectDerangMatrix.toMatrix_zero, Matrix.zero_apply]
    have hrow : E.toMatrix i j ≤ matRowSum E.toMatrix i := by
      rw [matRowSum_eq']; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    have hle : E.toMatrix i j ≤ K' := by
      dsimp only [K']; rw [matTotalSum_eq_sum_rowSum]
      exact hrow.trans (Finset.single_le_sum (f := fun i' ↦ matRowSum E.toMatrix i')
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
    omega
  have hK'N : K' ≤ N := by
    have hmr : (n - k) * r ≤ n * r - 2 * k := by
      zify [hk.le, show 2 * k ≤ n * r by nlinarith]; nlinarith
    exact E.totalSum_le.trans hmr
  have h1 := factorial_ratio_le_exp_div hK'_pos hK'N
  have h2 : (∏ i : Fin (n - k), ((r ! : ℕ) : ℝ) / (((r - matRowSum E.toMatrix i)! : ℕ) : ℝ)) ≤
      (r : ℝ) ^ K' :=
    (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
      fun i _ ↦ factorial_div_sub_le_pow (E.rowSum_le i)).trans_eq
      (by rw [Finset.prod_pow_eq_pow_sum, ← matTotalSum_eq_sum_rowSum])
  have h3 : (∏ j : Fin (n - k), ((r ! : ℕ) : ℝ) / (((r - matColSum E.toMatrix j)! : ℕ) : ℝ)) ≤
      (r : ℝ) ^ K' :=
    (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
      fun j _ ↦ factorial_div_sub_le_pow (E.colSum_le j)).trans_eq
      (by rw [Finset.prod_pow_eq_pow_sum, ← matTotalSum_eq_sum_colSum])
  have h4 : (∏ i : Fin (n - k), ∏ j : Fin (n - k),
      ((numDerangements (E.toMatrix i j) : ℕ) : ℝ) / (((E.toMatrix i j)! : ℕ) : ℝ)) ≤ 1 := by
    refine Finset.prod_le_one₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity) fun i _ ↦ ?_
    refine Finset.prod_le_one₀ (fun _ _ ↦ by positivity) fun j _ ↦ ?_
    rw [div_le_one (Nat.cast_pos.mpr (Nat.factorial_pos _))]
    have hnat : numDerangements (E.toMatrix i j) ≤ (E.toMatrix i j)! := by
      have hsum := Nat.sum_choose_mul_numDerangements (E.toMatrix i j)
      simpa using (Finset.single_le_sum (f := fun p ↦ (E.toMatrix i j).choose p * numDerangements p)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self _))).trans hsum.le
    exact_mod_cast hnat
  rw [derangWeightRel_def]
  calc _ ≤ ((Real.exp 1 / (N : ℝ)) ^ K' * (r : ℝ) ^ K') * (r : ℝ) ^ K' * 1 := by
        refine mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ ↦ by positivity)
          (by positivity)) h3 (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity))
          h4 (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
          (by positivity)
    _ = (Real.exp 1 * (r : ℝ) ^ 2 / (N : ℝ)) ^ K' := by
        rw [mul_one, ← mul_pow, ← mul_pow]; congr 1; ring

private lemma card_tuple_sum_eq (e M : ℕ) :
    (Finset.univ.filter fun f : Fin e → Fin (M + 1) ↦ ∑ i : Fin e, (f i : ℕ) = M).card ≤
      2 ^ (M + e) := by
  induction e generalizing M with
  | zero =>
    refine (Finset.card_filter_le _ _).trans ?_
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero, add_zero]
    exact Nat.one_le_pow _ _ (by omega)
  | succ e ih =>
    let F := Finset.univ.filter fun f : Fin (e + 1) → Fin (M + 1) ↦
      ∑ i : Fin (e + 1), (f i : ℕ) = M
    have hfib : F.card = ∑ j : Fin (M + 1), (F.filter fun f ↦ f 0 = j).card := by
      rw [Finset.card_eq_sum_card_fiberwise (t := Finset.univ) (f := fun f ↦ f 0)
        (fun _ _ ↦ Finset.mem_univ _)]
    have hbound : ∀ f ∈ F, ∀ j : Fin (M + 1), f 0 = j → ∀ i : Fin e,
        (f i.succ : ℕ) ≤ M - (j : ℕ) := fun f hf j hj0 i ↦ by
      have hfsum : (j : ℕ) + ∑ k : Fin e, (f k.succ : ℕ) = M := by
        rw [← hj0, ← Fin.sum_univ_succ (f := fun k : Fin (e + 1) ↦ (f k : ℕ))]
        exact (Finset.mem_filter.mp hf).2
      have := Finset.single_le_sum (f := fun k : Fin e ↦ (f k.succ : ℕ))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega
    have hle_j : ∀ j : Fin (M + 1),
        (F.filter fun f ↦ f 0 = j).card ≤ 2 ^ (M - (j : ℕ) + e) := fun j ↦ by
      let Gj := Finset.univ.filter fun g : Fin e → Fin (M - (j : ℕ) + 1) ↦
        ∑ i : Fin e, (g i : ℕ) = M - (j : ℕ)
      have hinj : (F.filter fun f ↦ f 0 = j).card ≤ Gj.card := by
        refine Finset.card_le_card_of_injOn
          (fun f i ↦ ⟨min (f i.succ : ℕ) (M - (j : ℕ)), Nat.lt_succ_of_le (min_le_right _ _)⟩) ?_ ?_
        · intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfF, hf0⟩
          have hfsum : (j : ℕ) + ∑ i : Fin e, (f i.succ : ℕ) = M := by
            rw [← hf0, ← Fin.sum_univ_succ (f := fun i : Fin (e + 1) ↦ (f i : ℕ))]
            exact (Finset.mem_filter.mp hfF).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hcong : ∑ i : Fin e, min (f i.succ : ℕ) (M - (j : ℕ)) =
              ∑ i : Fin e, (f i.succ : ℕ) :=
            Finset.sum_congr rfl fun i _ ↦ min_eq_left (hbound f hfF j hf0 i)
          dsimp only; rw [hcong]; omega
        · intro f₁ hf₁ f₂ hf₂ heq
          rcases Finset.mem_filter.mp hf₁ with ⟨hf₁F, hf₁0⟩
          rcases Finset.mem_filter.mp hf₂ with ⟨hf₂F, hf₂0⟩
          ext i; refine Fin.cases (by rw [hf₁0, hf₂0]) (fun i' ↦ ?_) i
          have hv := congrArg (fun g ↦ (g i' : ℕ)) heq; dsimp only at hv
          rw [min_eq_left (hbound f₁ hf₁F j hf₁0 i'),
            min_eq_left (hbound f₂ hf₂F j hf₂0 i')] at hv; exact hv
      exact hinj.trans (ih (M - (j : ℕ)))
    have hsum2 : ∑ t ∈ Finset.range (M + 1), 2 ^ t ≤ 2 ^ (M + 1) := by
      clear hfib hle_j ih F hbound; induction M with
      | zero => simp
      | succ M ihM =>
        rw [Finset.sum_range_succ]; exact (Nat.add_le_add_right ihM _).trans_eq (by ring)
    calc F.card = ∑ j : Fin (M + 1), (F.filter fun f ↦ f 0 = j).card := hfib
      _ ≤ ∑ j : Fin (M + 1), 2 ^ (M - (j : ℕ) + e) := Finset.sum_le_sum fun j _ ↦ hle_j j
      _ = ∑ t ∈ Finset.range (M + 1), 2 ^ (M - t + e) :=
          Fin.sum_univ_eq_sum_range (fun t ↦ 2 ^ (M - t + e)) (M + 1)
      _ = ∑ t ∈ Finset.range (M + 1), 2 ^ (t + e) := by
          rw [← Finset.sum_range_reflect (fun t ↦ 2 ^ (t + e)) (M + 1)]
          exact Finset.sum_congr rfl fun t ht ↦ by
            have := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
            rw [show M + 1 - 1 - t = M - t by omega]
      _ = 2 ^ e * ∑ t ∈ Finset.range (M + 1), 2 ^ t := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by rw [pow_add, mul_comm]
      _ ≤ 2 ^ e * 2 ^ (M + 1) := Nat.mul_le_mul_left _ hsum2
      _ = 2 ^ (M + (e + 1)) := by rw [← pow_add]; congr 1; omega

private lemma defect_sum_sub_two_eq {m r K' : ℕ} (E : DefectDerangMatrix m r)
    {S : Finset (Fin m × Fin m)}
    (hsupp : (Finset.univ.filter fun p : Fin m × Fin m ↦ E.toMatrix p.1 p.2 ≠ 0) = S)
    (hsum : matTotalSum E.toMatrix = K') :
    ∑ p ∈ S, (E.toMatrix p.1 p.2 - 2) = K' - 2 * S.card := by
  have htot : ∑ p ∈ S, E.toMatrix p.1 p.2 = K' := by
    rw [← hsum, matTotalSum_eq_sum_rowSum]; simp_rw [matRowSum_eq']
    rw [← Fintype.sum_prod_type' (fun i j ↦ E.toMatrix i j)]
    exact Finset.sum_subset (Finset.subset_univ S) fun p _ hp ↦ by
      by_contra hnz; exact hp (hsupp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩)
  have hadd : ∑ p ∈ S, ((E.toMatrix p.1 p.2 - 2) + 2) = K' := by
    rw [← htot]; refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp' : p ∈ Finset.univ.filter fun q : Fin m × Fin m ↦ E.toMatrix q.1 q.2 ≠ 0 :=
      by rwa [← hsupp] at hp
    have hnz : E.toMatrix p.1 p.2 ≠ 0 := (Finset.mem_filter.mp hp').2
    have hne1 := E.entry_ne_one p.1 p.2; omega
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hadd; omega

private lemma card_defect_profile_le (m r K' u' v' e : ℕ) (h2e : 2 * e ≤ K') :
    (Finset.univ.filter fun E : DefectDerangMatrix m r ↦
      matTotalSum E.toMatrix = K' ∧
      (Finset.univ.filter fun i : Fin m ↦ 0 < matRowSum E.toMatrix i).card = u' ∧
      (Finset.univ.filter fun j : Fin m ↦ 0 < matColSum E.toMatrix j).card = v' ∧
      (Finset.univ.filter fun p : Fin m × Fin m ↦ E.toMatrix p.1 p.2 ≠ 0).card = e).card ≤
      m.choose u' * m.choose v' * (u' * v').choose e * 2 ^ K' := by
  classical
  let nzRows (E : DefectDerangMatrix m r) :=
    Finset.univ.filter fun i : Fin m ↦ 0 < matRowSum E.toMatrix i
  let nzCols (E : DefectDerangMatrix m r) :=
    Finset.univ.filter fun j : Fin m ↦ 0 < matColSum E.toMatrix j
  let nzSupp (E : DefectDerangMatrix m r) :=
    Finset.univ.filter fun p : Fin m × Fin m ↦ E.toMatrix p.1 p.2 ≠ 0
  let P := Finset.univ.filter fun E : DefectDerangMatrix m r ↦
    matTotalSum E.toMatrix = K' ∧ (nzRows E).card = u' ∧ (nzCols E).card = v' ∧
      (nzSupp E).card = e
  have hP_card : P.card ≤ ∑ U ∈ (Finset.univ : Finset (Fin m)).powersetCard u',
      ∑ V ∈ (Finset.univ : Finset (Fin m)).powersetCard v',
      ∑ S ∈ (U ×ˢ V).powersetCard e,
      (P.filter fun E ↦ nzRows E = U ∧ nzCols E = V ∧ nzSupp E = S).card := by
    have hsub : P ⊆ ((Finset.univ : Finset (Fin m)).powersetCard u').biUnion fun U ↦
        ((Finset.univ : Finset (Fin m)).powersetCard v').biUnion fun V ↦
        ((U ×ˢ V).powersetCard e).biUnion fun S ↦
        P.filter fun E ↦ nzRows E = U ∧ nzCols E = V ∧ nzSupp E = S := by
      intro E hE; have hE' := (Finset.mem_filter.mp hE).2
      refine Finset.mem_biUnion.mpr ⟨nzRows E, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        hE'.2.1⟩, Finset.mem_biUnion.mpr ⟨nzCols E, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, hE'.2.2.1⟩, Finset.mem_biUnion.mpr ⟨nzSupp E, ?_,
        Finset.mem_filter.mpr ⟨hE, rfl, rfl, rfl⟩⟩⟩⟩
      refine Finset.mem_powersetCard.mpr ⟨fun p hp ↦ ?_, hE'.2.2.2⟩
      have hnz : E.toMatrix p.1 p.2 ≠ 0 := (Finset.mem_filter.mp hp).2
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_lt_of_le (Nat.pos_of_ne_zero hnz) (Finset.single_le_sum
          (f := fun j : Fin m ↦ E.toMatrix p.1 j) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ p.2))⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Nat.pos_of_ne_zero hnz)
          (Finset.single_le_sum (f := fun i : Fin m ↦ E.toMatrix i p.2)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p.1))⟩⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun U _ ↦ Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun V _ ↦ Finset.card_biUnion_le)))
  have hcell : ∀ (U V : Finset (Fin m)) (S : Finset (Fin m × Fin m)),
      S ∈ (U ×ˢ V).powersetCard e →
      (P.filter fun E ↦ nzRows E = U ∧ nzCols E = V ∧ nzSupp E = S).card ≤ 2 ^ K' := by
    intro U V S hS; have hSe : S.card = e := (Finset.mem_powersetCard.mp hS).2
    let M := K' - 2 * e
    let iso : Fin e ≃ S := Fintype.equivOfCardEq (by simp [hSe])
    let T := Finset.univ.filter fun f : Fin e → Fin (M + 1) ↦ ∑ i : Fin e, (f i : ℕ) = M
    have hinj : (P.filter fun E ↦ nzRows E = U ∧ nzCols E = V ∧ nzSupp E = S).card ≤ T.card := by
      refine Finset.card_le_card_of_injOn
        (fun E i ↦ ⟨min (E.toMatrix (iso i).1.1 (iso i).1.2 - 2) M,
          Nat.lt_succ_of_le (min_le_right _ _)⟩) ?_ ?_
      · intro E hE; have hE' := Finset.mem_filter.mp hE
        have hsub := defect_sum_sub_two_eq E hE'.2.2.2 (Finset.mem_filter.mp hE'.1).2.1
        rw [hSe] at hsub
        have hsum_e : ∑ i : Fin e, (E.toMatrix (iso i).1.1 (iso i).1.2 - 2) = M := by
          dsimp only [M]; rw [← hsub]
          exact Finset.sum_bij (fun i _ ↦ (iso i).1) (fun i _ ↦ (iso i).2)
            (fun _ _ _ _ h ↦ iso.injective (Subtype.ext h))
            (fun p hp ↦ ⟨iso.symm ⟨p, hp⟩, Finset.mem_univ _, by simp⟩) (fun _ _ ↦ rfl)
        have hle_M : ∀ i : Fin e, E.toMatrix (iso i).1.1 (iso i).1.2 - 2 ≤ M := fun i ↦ by
          have := Finset.single_le_sum (f := fun i' : Fin e ↦
            E.toMatrix (iso i').1.1 (iso i').1.2 - 2) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hcong : ∑ i : Fin e, min (E.toMatrix (iso i).1.1 (iso i).1.2 - 2) M =
            ∑ i : Fin e, (E.toMatrix (iso i).1.1 (iso i).1.2 - 2) :=
          Finset.sum_congr rfl fun i _ ↦ min_eq_left (hle_M i)
        dsimp only; rw [hcong, hsum_e]
      · intro E₁ hE₁ E₂ hE₂ heq
        have hE₁' := Finset.mem_filter.mp hE₁; have hE₂' := Finset.mem_filter.mp hE₂
        have hsupp₁ : nzSupp E₁ = S := hE₁'.2.2.2; have hsupp₂ : nzSupp E₂ = S := hE₂'.2.2.2
        ext i j; by_cases hp : (i, j) ∈ S
        · let k := iso.symm ⟨(i, j), hp⟩
          have hk : (iso k).1 = (i, j) := congrArg Subtype.val (iso.apply_symm_apply ⟨(i, j), hp⟩)
          have hsub₁ := defect_sum_sub_two_eq E₁ hsupp₁ (Finset.mem_filter.mp hE₁'.1).2.1
          have hsub₂ := defect_sum_sub_two_eq E₂ hsupp₂ (Finset.mem_filter.mp hE₂'.1).2.1
          rw [hSe] at hsub₁ hsub₂
          have h1_le : E₁.toMatrix i j - 2 ≤ M :=
            (Finset.single_le_sum (f := fun p : Fin m × Fin m ↦ E₁.toMatrix p.1 p.2 - 2)
              (fun _ _ ↦ Nat.zero_le _) hp).trans_eq hsub₁
          have h2_le : E₂.toMatrix i j - 2 ≤ M :=
            (Finset.single_le_sum (f := fun p : Fin m × Fin m ↦ E₂.toMatrix p.1 p.2 - 2)
              (fun _ _ ↦ Nat.zero_le _) hp).trans_eq hsub₂
          have hge2 : ∀ E' : DefectDerangMatrix m r, nzSupp E' = S → 2 ≤ E'.toMatrix i j :=
            fun E' hs ↦ by
              have hnz : E'.toMatrix i j ≠ 0 :=
                (Finset.mem_filter.mp (hs.symm ▸ hp : (i, j) ∈ nzSupp E')).2
              have := E'.entry_ne_one i j; omega
          have h1_ge2 := hge2 E₁ hsupp₁; have h2_ge2 := hge2 E₂ hsupp₂
          have hv := congrArg (fun f ↦ (f k : ℕ)) heq; dsimp only at hv; rw [hk] at hv
          rw [min_eq_left h1_le, min_eq_left h2_le] at hv; omega
        · have h0 : ∀ E' : DefectDerangMatrix m r, nzSupp E' = S → E'.toMatrix i j = 0 :=
            fun E' hs ↦ by
              by_contra hnz; exact hp (hs ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩)
          rw [h0 E₁ hsupp₁, h0 E₂ hsupp₂]
    exact hinj.trans ((card_tuple_sum_eq e M).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  calc P.card
      ≤ ∑ U ∈ (Finset.univ : Finset (Fin m)).powersetCard u',
          ∑ V ∈ (Finset.univ : Finset (Fin m)).powersetCard v',
          ∑ S ∈ (U ×ˢ V).powersetCard e, 2 ^ K' :=
        hP_card.trans (Finset.sum_le_sum fun U _ ↦ Finset.sum_le_sum fun V _ ↦
          Finset.sum_le_sum fun S hS ↦ hcell U V S hS)
    _ = m.choose u' * m.choose v' * (u' * v').choose e * 2 ^ K' := by
        have hS_sum : ∀ U ∈ (Finset.univ : Finset (Fin m)).powersetCard u',
            ∀ V ∈ (Finset.univ : Finset (Fin m)).powersetCard v',
            ∑ S ∈ (U ×ˢ V).powersetCard e, 2 ^ K' = (u' * v').choose e * 2 ^ K' :=
          fun U hU V hV ↦ by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_product,
              (Finset.mem_powersetCard.mp hU).2, (Finset.mem_powersetCard.mp hV).2, smul_eq_mul]
        rw [Finset.sum_congr rfl fun U hU ↦ Finset.sum_congr rfl fun V hV ↦ hS_sum U hU V hV]
        simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]; ring

private lemma defect_nz_pos {m r : ℕ} {E : DefectDerangMatrix m r} (hE : E ≠ 0) :
    1 ≤ (Finset.univ.filter fun i : Fin m ↦ 0 < matRowSum E.toMatrix i).card ∧
      1 ≤ (Finset.univ.filter fun j : Fin m ↦ 0 < matColSum E.toMatrix j).card := by
  have hex : ∃ i j, E.toMatrix i j ≠ 0 := by
    by_contra h; push Not at h; exact hE (by ext i j; exact h i j)
  rcases hex with ⟨i, j, hij⟩
  refine ⟨Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩,
    Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩⟩
  · rw [matRowSum_eq']; exact lt_of_lt_of_le (Nat.pos_of_ne_zero hij)
      (Finset.single_le_sum (f := fun j' : Fin m ↦ E.toMatrix i j')
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
  · rw [matColSum_eq']; exact lt_of_lt_of_le (Nat.pos_of_ne_zero hij)
      (Finset.single_le_sum (f := fun i' : Fin m ↦ E.toMatrix i' j)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))

private lemma defect_core_sum_le {n r k : ℕ} (hr : 3 ≤ r) (hk : k < n)
    (hN_large : 2 * (16 * (Real.exp 1) ^ 3 * (r : ℝ) ^ 2) ^ 6 ≤ ((n * r - 2 * k : ℕ) : ℝ)) :
    (∑ E ∈ Finset.univ.filter (fun E : DefectDerangMatrix (n - k) r ↦ E ≠ 0),
        derangWeightRel n r k E) ≤
      (3 * (16 * (Real.exp 1) ^ 3 * (r : ℝ) ^ 2) ^ 5 +
        12 * (16 * (Real.exp 1) ^ 3 * (r : ℝ) ^ 2) ^ 11) / (n : ℝ) := by
  classical
  let m := n - k; let N := n * r - 2 * k; let B := 16 * (Real.exp 1) ^ 3 * (r : ℝ) ^ 2
  have hm_pos : 1 ≤ m := Nat.sub_pos_of_lt hk
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le k) hk)
  have hr2 : 2 ≤ r := by omega
  have h2k_le : 2 * k ≤ n * r := by nlinarith
  have hn_le_N : n ≤ N := by
    have h3n : 3 * n ≤ n * r := by nlinarith
    dsimp only [N]; omega
  have hm_le_N : m ≤ N := by
    have hmr : m * r ≤ N := by dsimp only [m, N]; zify [hk.le, h2k_le]; nlinarith
    exact (Nat.le_mul_of_pos_right m (by omega : 0 < r)).trans hmr
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le hm_pos hm_le_N)
  have hB1 : 1 ≤ B := by
    have h1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    have h3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
    have hpow : 1 ≤ (Real.exp 1) ^ 3 := one_le_pow₀ h1
    nlinarith
  have hterm_K : ∀ K' ∈ Finset.Icc 3 N,
      (Finset.univ.filter fun E : DefectDerangMatrix m r ↦ matTotalSum E.toMatrix = K').card *
        (Real.exp 1 * (r : ℝ) ^ 2 / (N : ℝ)) ^ K' ≤ B ^ K' / (N : ℝ) ^ max 1 (K' / 6) := by
    intro K' hK'; have hK'_ge3 : 3 ≤ K' := (Finset.mem_Icc.mp hK').1
    have hK'_leN : K' ≤ N := (Finset.mem_Icc.mp hK').2
    let nzRows (E : DefectDerangMatrix m r) :=
      Finset.univ.filter fun i : Fin m ↦ 0 < matRowSum E.toMatrix i
    let nzCols (E : DefectDerangMatrix m r) :=
      Finset.univ.filter fun j : Fin m ↦ 0 < matColSum E.toMatrix j
    let nzSupp (E : DefectDerangMatrix m r) :=
      Finset.univ.filter fun p : Fin m × Fin m ↦ E.toMatrix p.1 p.2 ≠ 0
    let Triples := ((Finset.Icc 1 K' ×ˢ Finset.Icc 1 K') ×ˢ Finset.Icc 1 K').filter
      fun t ↦ t.1.1 ≤ t.2 ∧ t.1.2 ≤ t.2 ∧ 2 * t.2 ≤ K' ∧ 6 * (t.1.1 + t.1.2) ≤ 5 * K'
    have hcover :
        Finset.univ.filter (fun E : DefectDerangMatrix m r ↦ matTotalSum E.toMatrix = K') ⊆
        Triples.biUnion fun t ↦ Finset.univ.filter fun E : DefectDerangMatrix m r ↦
          matTotalSum E.toMatrix = K' ∧ (nzRows E).card = t.1.1 ∧ (nzCols E).card = t.1.2 ∧
            (nzSupp E).card = t.2 := by
      intro E hE; have hEK : matTotalSum E.toMatrix = K' := (Finset.mem_filter.mp hE).2
      have hE0 : E ≠ 0 := fun h ↦ by subst h; have h0 := matTotalSum_zero m r; omega
      have ⟨hu_pos, hv_pos⟩ := defect_nz_pos hE0
      have hcomp := hEK ▸ defect_component_ineq E
      have h2e : 2 * (nzSupp E).card ≤ K' := by
        have hsum_le : ∑ p ∈ nzSupp E, E.toMatrix p.1 p.2 ≤ K' := by
          rw [← hEK, matTotalSum_eq_sum_rowSum]; simp_rw [matRowSum_eq']
          rw [← Fintype.sum_prod_type' (fun i j ↦ E.toMatrix i j)]
          exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        have h2s : 2 * (nzSupp E).card ≤ ∑ p ∈ nzSupp E, E.toMatrix p.1 p.2 :=
          (by rw [Finset.sum_const, smul_eq_mul, mul_comm] :
              2 * (nzSupp E).card = ∑ _ ∈ nzSupp E, 2).trans_le
            (Finset.sum_le_sum fun p hp ↦ by
              have hnz := (Finset.mem_filter.mp hp).2
              have hne1 := E.entry_ne_one p.1 p.2; omega)
        exact h2s.trans hsum_le
      have hnz_e : 1 ≤ (nzSupp E).card := Finset.card_pos.mpr <| by
        by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; apply hE0; ext i j
        rw [DefectDerangMatrix.toMatrix_zero, Matrix.zero_apply]
        by_contra hnz
        have hm : (i, j) ∈ nzSupp E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩
        rw [h] at hm; exact Finset.notMem_empty _ hm
      have hu_le_e : (nzRows E).card ≤ (nzSupp E).card := by
        refine Finset.card_le_card_of_surjOn Prod.fst fun i hi ↦ ?_
        have hi_pos : 0 < matRowSum E.toMatrix i := (Finset.mem_filter.mp hi).2
        rw [matRowSum_eq'] at hi_pos
        obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hi_pos)
        exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
      have hv_le_e : (nzCols E).card ≤ (nzSupp E).card := by
        refine Finset.card_le_card_of_surjOn Prod.snd fun j hj ↦ ?_
        have hj_pos : 0 < matColSum E.toMatrix j := (Finset.mem_filter.mp hj).2
        rw [matColSum_eq'] at hj_pos
        obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hj_pos)
        exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
      refine Finset.mem_biUnion.mpr ⟨(((nzRows E).card, (nzCols E).card), (nzSupp E).card), ?_,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEK, rfl, rfl, rfl⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hu_pos, by dsimp only; omega⟩,
          Finset.mem_Icc.mpr ⟨hv_pos, by dsimp only; omega⟩⟩,
        Finset.mem_Icc.mpr ⟨hnz_e, by dsimp only; omega⟩⟩, hu_le_e, hv_le_e, h2e, hcomp⟩
    have hcard_le : (Finset.univ.filter fun E : DefectDerangMatrix m r ↦
          matTotalSum E.toMatrix = K').card ≤
        ∑ t ∈ Triples, m.choose t.1.1 * m.choose t.1.2 * (t.1.1 * t.1.2).choose t.2 * 2 ^ K' :=
      (Finset.card_le_card hcover).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun t ht ↦
        card_defect_profile_le m r K' t.1.1 t.1.2 t.2 (Finset.mem_filter.mp ht).2.2.2.1))
    have hterm_t : ∀ t ∈ Triples,
        (m.choose t.1.1 : ℝ) * (m.choose t.1.2 : ℝ) * ((t.1.1 * t.1.2).choose t.2 : ℝ) *
          (2 : ℝ) ^ K' * (Real.exp 1 * (r : ℝ) ^ 2 / (N : ℝ)) ^ K' ≤
          (2 * (Real.exp 1) ^ 3 * (r : ℝ) ^ 2) ^ K' / (N : ℝ) ^ max 1 (K' / 6) := by
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨ht_mem, hu_e, hv_e, h2e, h6⟩
      have hprod := Finset.mem_product.mp ht_mem
      have hprod1 := Finset.mem_product.mp hprod.1
      have hu_pos : 1 ≤ t.1.1 := (Finset.mem_Icc.mp hprod1.1).1
      have hv_pos : 1 ≤ t.1.2 := (Finset.mem_Icc.mp hprod1.2).1
      have he_pos : 1 ≤ t.2 := (Finset.mem_Icc.mp hprod.2).1
      have hexp_pow : (Real.exp 1) ^ (t.1.1 + t.1.2 + t.2) ≤ (Real.exp 1) ^ (2 * K') :=
        pow_le_pow_right₀ (Real.one_le_exp (by norm_num)) (by omega)
      have hfrac_le : (m : ℝ) ^ (t.1.1 + t.1.2) * (t.1.1 : ℝ) ^ (t.2 - t.1.1) *
            (t.1.2 : ℝ) ^ (t.2 - t.1.2) / ((t.2 : ℝ) ^ t.2 * (N : ℝ) ^ K') ≤
          1 / (N : ℝ) ^ max 1 (K' / 6) := by
        let p := max (t.1.1 + t.1.2) t.2
        have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast (hm_pos.trans hm_le_N)
        have huv_pow : (t.1.1 : ℝ) ^ (t.2 - t.1.1) * (t.1.2 : ℝ) ^ (t.2 - t.1.2) /
            (t.2 : ℝ) ^ t.2 ≤ (N : ℝ) ^ (p - (t.1.1 + t.1.2)) := by
          rw [div_le_iff₀ (pow_pos (by exact_mod_cast he_pos) _)]
          calc (t.1.1 : ℝ) ^ (t.2 - t.1.1) * (t.1.2 : ℝ) ^ (t.2 - t.1.2)
              ≤ (t.2 : ℝ) ^ (t.2 - t.1.1) * (t.2 : ℝ) ^ (t.2 - t.1.2) := by gcongr
            _ = (t.2 : ℝ) ^ ((t.2 - t.1.1) + (t.2 - t.1.2)) := (pow_add _ _ _).symm
            _ ≤ (t.2 : ℝ) ^ (p - (t.1.1 + t.1.2) + t.2) :=
                pow_le_pow_right₀ (by exact_mod_cast he_pos) (by omega)
            _ ≤ (N : ℝ) ^ (p - (t.1.1 + t.1.2)) * (t.2 : ℝ) ^ t.2 := by
                rw [pow_add]; gcongr; exact_mod_cast (by omega : t.2 ≤ N)
        calc (m : ℝ) ^ (t.1.1 + t.1.2) * (t.1.1 : ℝ) ^ (t.2 - t.1.1) *
              (t.1.2 : ℝ) ^ (t.2 - t.1.2) / ((t.2 : ℝ) ^ t.2 * (N : ℝ) ^ K')
            = ((m : ℝ) ^ (t.1.1 + t.1.2) / (N : ℝ) ^ K') *
                ((t.1.1 : ℝ) ^ (t.2 - t.1.1) * (t.1.2 : ℝ) ^ (t.2 - t.1.2) / (t.2 : ℝ) ^ t.2) := by
              ring
          _ ≤ ((N : ℝ) ^ (t.1.1 + t.1.2) / (N : ℝ) ^ K') * (N : ℝ) ^ (p - (t.1.1 + t.1.2)) :=
              mul_le_mul (div_le_div_of_nonneg_right
                (pow_le_pow_left₀ (Nat.cast_nonneg m) (by exact_mod_cast hm_le_N) _)
                (by positivity)) huv_pow (by positivity) (by positivity)
          _ = 1 / (N : ℝ) ^ (K' - p) := by
              rw [div_mul_eq_mul_div, ← pow_add, show t.1.1 + t.1.2 + (p - (t.1.1 + t.1.2)) = p by
                omega, div_eq_div_iff (pow_pos hN_pos _).ne' (pow_pos hN_pos _).ne', one_mul,
                ← pow_add, show p + (K' - p) = K' by omega]
          _ ≤ 1 / (N : ℝ) ^ max 1 (K' / 6) := div_le_div_of_nonneg_left zero_le_one
                (pow_pos hN_pos _) (pow_le_pow_right₀ hN_ge1 (by omega))
      calc (m.choose t.1.1 : ℝ) * (m.choose t.1.2 : ℝ) * ((t.1.1 * t.1.2).choose t.2 : ℝ) *
            (2 : ℝ) ^ K' * (Real.exp 1 * (r : ℝ) ^ 2 / (N : ℝ)) ^ K'
          ≤ (Real.exp 1 * (m : ℝ) / (t.1.1 : ℝ)) ^ t.1.1 *
              (Real.exp 1 * (m : ℝ) / (t.1.2 : ℝ)) ^ t.1.2 *
              (Real.exp 1 * ((t.1.1 * t.1.2 : ℕ) : ℝ) / (t.2 : ℝ)) ^ t.2 *
              (2 : ℝ) ^ K' * (Real.exp 1 * (r : ℝ) ^ 2 / (N : ℝ)) ^ K' := by
            gcongr
            · exact choose_le_exp_div_pow m t.1.1 hu_pos
            · exact choose_le_exp_div_pow m t.1.2 hv_pos
            · exact choose_le_exp_div_pow _ t.2 he_pos
        _ = ((Real.exp 1) ^ (t.1.1 + t.1.2 + t.2) * (2 * Real.exp 1 * (r : ℝ) ^ 2) ^ K') *
              ((m : ℝ) ^ (t.1.1 + t.1.2) * (t.1.1 : ℝ) ^ (t.2 - t.1.1) *
                (t.1.2 : ℝ) ^ (t.2 - t.1.2) / ((t.2 : ℝ) ^ t.2 * (N : ℝ) ^ K')) := by
            rw [Nat.cast_mul, div_pow, div_pow, div_pow, div_pow, mul_pow, mul_pow, mul_pow,
              mul_pow, mul_pow, mul_pow,
              show (t.1.1 : ℝ) ^ t.2 = (t.1.1 : ℝ) ^ t.1.1 * (t.1.1 : ℝ) ^ (t.2 - t.1.1) by
                rw [← pow_add, Nat.add_sub_of_le hu_e],
              show (t.1.2 : ℝ) ^ t.2 = (t.1.2 : ℝ) ^ t.1.2 * (t.1.2 : ℝ) ^ (t.2 - t.1.2) by
                rw [← pow_add, Nat.add_sub_of_le hv_e],
              pow_add (Real.exp 1) (t.1.1 + t.1.2) t.2, pow_add (Real.exp 1) t.1.1 t.1.2,
              pow_add (m : ℝ) t.1.1 t.1.2]
            field_simp [pow_ne_zero t.1.1 (Nat.cast_ne_zero.mpr (by omega)),
              pow_ne_zero t.1.2 (Nat.cast_ne_zero.mpr (by omega)),
              pow_ne_zero t.2 (Nat.cast_ne_zero.mpr (by omega)), pow_ne_zero K' hN_pos.ne']
            ring
        _ ≤ ((Real.exp 1) ^ (2 * K') * (2 * Real.exp 1 * (r : ℝ) ^ 2) ^ K') *
              (1 / (N : ℝ) ^ max 1 (K' / 6)) := by
            gcongr
        _ = (2 * (Real.exp 1) ^ 3 * (r : ℝ) ^ 2) ^ K' / (N : ℝ) ^ max 1 (K' / 6) := by
            rw [pow_mul, ← mul_pow, mul_one_div]; congr 1; ring
    have hTri_card : Triples.card ≤ 8 ^ K' := by
      have hpow3 : K' ^ 3 ≤ 8 ^ K' := by
        clear hK' hK'_ge3 hK'_leN hterm_t hcard_le hcover
        induction K' with
        | zero => norm_num
        | succ a iha =>
          rcases a with _ | a
          · norm_num
          · calc (a + 1 + 1) ^ 3 ≤ (2 * (a + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
              _ = 8 * (a + 1) ^ 3 := by ring
              _ ≤ 8 * 8 ^ (a + 1) := Nat.mul_le_mul_left 8 iha
              _ = 8 ^ (a + 1 + 1) := by ring
      exact ((Finset.card_filter_le _ _).trans_eq (by simp [Finset.card_product]; ring)).trans
        hpow3
    calc ((Finset.univ.filter fun E : DefectDerangMatrix m r ↦
            matTotalSum E.toMatrix = K').card : ℝ) *
          (Real.exp 1 * (r : ℝ) ^ 2 / (N : ℝ)) ^ K'
        ≤ (∑ t ∈ Triples, (m.choose t.1.1 : ℝ) * (m.choose t.1.2 : ℝ) *
            ((t.1.1 * t.1.2).choose t.2 : ℝ) * (2 : ℝ) ^ K' *
            (Real.exp 1 * (r : ℝ) ^ 2 / (N : ℝ)) ^ K') := by
          rw [← Finset.sum_mul]; gcongr; exact_mod_cast hcard_le
      _ ≤ ∑ _ ∈ Triples, (2 * (Real.exp 1) ^ 3 * (r : ℝ) ^ 2) ^ K' / (N : ℝ) ^ max 1 (K' / 6) :=
          Finset.sum_le_sum hterm_t
      _ ≤ B ^ K' / (N : ℝ) ^ max 1 (K' / 6) := by
          have hTri_card' : (Triples.card : ℝ) ≤ (8 : ℝ) ^ K' := by exact_mod_cast hTri_card
          have hsc : (Triples.card : ℝ) * ((2 * (Real.exp 1) ^ 3 * (r : ℝ) ^ 2) ^ K' /
              (N : ℝ) ^ max 1 (K' / 6)) ≤ B ^ K' / (N : ℝ) ^ max 1 (K' / 6) :=
            (mul_le_mul_of_nonneg_right hTri_card' (by positivity)).trans_eq
              (by dsimp only [B]; rw [mul_div_assoc', ← mul_pow]; congr 1; ring)
          simpa only [Finset.sum_const, nsmul_eq_mul] using hsc
  have hsum_all :
      (∑ E ∈ Finset.univ.filter (fun E : DefectDerangMatrix m r ↦ E ≠ 0),
          derangWeightRel n r k E) ≤
        ∑ K' ∈ Finset.Icc 3 N, B ^ K' / (N : ℝ) ^ max 1 (K' / 6) := by
    have hsub : Finset.univ.filter (fun E : DefectDerangMatrix m r ↦ E ≠ 0) =
        (Finset.Icc 3 N).biUnion fun K' ↦
          Finset.univ.filter fun E : DefectDerangMatrix m r ↦ matTotalSum E.toMatrix = K' := by
      ext E
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc]
      constructor
      · intro hE; refine ⟨matTotalSum E.toMatrix, ⟨?_, ?_⟩, rfl⟩
        · have hcomp := defect_component_ineq E; have ⟨hu, hv⟩ := defect_nz_pos hE; omega
        · have hmr : m * r ≤ N := by dsimp only [m, N]; zify [hk.le, h2k_le]; nlinarith
          exact E.totalSum_le.trans hmr
      · rintro ⟨K', ⟨h3, _⟩, hEK⟩ h0; subst h0; have h0 := matTotalSum_zero m r; omega
    rw [hsub, Finset.sum_biUnion (fun a _ b _ hab ↦ Finset.disjoint_left.mpr fun E ha hb ↦
      hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2))]
    refine Finset.sum_le_sum fun K' hK' ↦ ?_
    have hle_K : ∑ E ∈ Finset.univ.filter (fun E : DefectDerangMatrix m r ↦
          matTotalSum E.toMatrix = K'), derangWeightRel n r k E ≤
        (Finset.univ.filter fun E : DefectDerangMatrix m r ↦
          matTotalSum E.toMatrix = K').card * (Real.exp 1 * (r : ℝ) ^ 2 / (N : ℝ)) ^ K' := by
      have h1 := Finset.sum_le_sum (s := Finset.univ.filter
          (fun E : DefectDerangMatrix m r ↦ matTotalSum E.toMatrix = K'))
        (f := derangWeightRel n r k)
        (g := fun _ ↦ (Real.exp 1 * (r : ℝ) ^ 2 / (N : ℝ)) ^ K') fun E hE ↦ by
        have hE0 : E ≠ 0 := fun h0 ↦ by
          subst h0; have h0 := matTotalSum_zero m r
          have h3 := (Finset.mem_Icc.mp hK').1; have hEK := (Finset.mem_filter.mp hE).2; omega
        rw [← (Finset.mem_filter.mp hE).2]; exact derangWeightRel_le hr2 hk E hE0
      simpa only [Finset.sum_const, nsmul_eq_mul] using h1
    exact hle_K.trans (hterm_K K' hK')
  have hsplit : (∑ K' ∈ Finset.Icc 3 N, B ^ K' / (N : ℝ) ^ max 1 (K' / 6)) ≤
      (∑ K' ∈ Finset.Icc 3 5, B ^ K' / (N : ℝ)) +
        ∑ K' ∈ Finset.Icc 6 N, B ^ K' / (N : ℝ) ^ (K' / 6) := by
    have hsub_Icc : Finset.Icc 3 N ⊆ Finset.Icc 3 5 ∪ Finset.Icc 6 N := fun x hx ↦ by
      rcases Finset.mem_Icc.mp hx with ⟨h3, hN⟩
      exact (le_or_gt x 5).elim (fun h5 ↦ Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨h3, h5⟩))
        fun _ ↦ Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, hN⟩)
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc (fun _ _ _ ↦ by positivity)).trans ?_
    rw [Finset.sum_union (Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega)]
    refine add_le_add (Finset.sum_le_sum fun K' hK' ↦ ?_) (Finset.sum_le_sum fun K' hK' ↦ ?_)
    · have h5 := (Finset.mem_Icc.mp hK').2; rw [show max 1 (K' / 6) = 1 by omega, pow_one]
    · have h6 := (Finset.mem_Icc.mp hK').1; rw [show max 1 (K' / 6) = K' / 6 by omega]
  have hlow : (∑ K' ∈ Finset.Icc 3 5, B ^ K' / (N : ℝ)) ≤ 3 * B ^ 5 / (n : ℝ) := by
    refine (Finset.sum_le_sum fun K' hK' ↦ div_le_div₀ (pow_nonneg (by positivity) 5)
      (pow_le_pow_right₀ hB1 (Finset.mem_Icc.mp hK').2) hn_pos
      (by exact_mod_cast hn_le_N)).trans_eq ?_
    rw [Finset.sum_const, Nat.card_Icc, show 5 + 1 - 3 = 3 by omega, nsmul_eq_mul]; ring
  have hhigh : (∑ K' ∈ Finset.Icc 6 N, B ^ K' / (N : ℝ) ^ (K' / 6)) ≤ 12 * B ^ 11 / (n : ℝ) := by
    let S_pair := Finset.range (N + 1) ×ˢ Finset.range 6
    let g : ℕ × ℕ → ℕ := fun p ↦ 6 * (p.1 + 1) + p.2
    have hinj_sum : (∑ K' ∈ Finset.Icc 6 N, B ^ K' / (N : ℝ) ^ (K' / 6)) ≤
        ∑ p ∈ S_pair, B ^ (g p) / (N : ℝ) ^ (g p / 6) := by
      have hsub : Finset.Icc 6 N ⊆ S_pair.image g := fun K' hK' ↦ by
        rcases Finset.mem_Icc.mp hK' with ⟨h6, hN⟩
        exact Finset.mem_image.mpr ⟨(K' / 6 - 1, K' % 6), Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (Nat.mod_lt _ (by omega))⟩,
          by dsimp only [g]; omega⟩
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)).trans_eq ?_
      refine Finset.sum_image fun p₁ hp₁ p₂ hp₂ heq ↦ ?_
      have h1 := Finset.mem_range.mp (Finset.mem_product.mp hp₁).2
      have h2 := Finset.mem_range.mp (Finset.mem_product.mp hp₂).2
      dsimp only [g] at heq; ext <;> omega
    have hterm_p : ∀ p ∈ S_pair,
        B ^ (g p) / (N : ℝ) ^ (g p / 6) ≤ (B ^ 11 / (n : ℝ)) * (1 / 2 : ℝ) ^ p.1 := fun p hp ↦ by
      have hp2 : p.2 ≤ 5 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hp).2)
      have hq : g p / 6 = p.1 + 1 := by dsimp only [g]; omega
      have hratio_le : B ^ 6 / (N : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hN_pos zero_lt_two]; linarith
      have hBp : B ^ p.2 ≤ B ^ 5 := pow_le_pow_right₀ hB1 hp2
      have hdivN : B ^ 6 / (N : ℝ) ≤ B ^ 6 / (n : ℝ) :=
        div_le_div_of_nonneg_left (pow_nonneg (by positivity) 6) hn_pos (by exact_mod_cast hn_le_N)
      calc B ^ (g p) / (N : ℝ) ^ (g p / 6)
          = B ^ p.2 * (B ^ 6 / (N : ℝ)) * (B ^ 6 / (N : ℝ)) ^ p.1 := by
            rw [hq, show g p = 6 * (p.1 + 1) + p.2 by rfl, pow_add, pow_mul, div_pow, pow_succ]
            ring
        _ ≤ B ^ 5 * (B ^ 6 / (n : ℝ)) * (1 / 2 : ℝ) ^ p.1 :=
            mul_le_mul (mul_le_mul hBp hdivN (by positivity) (by positivity))
              (pow_le_pow_left₀ (by positivity) hratio_le p.1) (by positivity) (by positivity)
        _ = (B ^ 11 / (n : ℝ)) * (1 / 2 : ℝ) ^ p.1 := by ring
    have hgeom : ∑ q ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ q ≤ 2 := by
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have hpow0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (N + 1) := by positivity
      have hdiv : ((1 / 2 : ℝ) ^ (N + 1) - 1) / (1 / 2 - 1) =
          2 * (1 - (1 / 2 : ℝ) ^ (N + 1)) := by ring
      linarith
    calc _ ≤ ∑ p ∈ S_pair, B ^ (g p) / (N : ℝ) ^ (g p / 6) := hinj_sum
      _ ≤ ∑ p ∈ S_pair, (B ^ 11 / (n : ℝ)) * (1 / 2 : ℝ) ^ p.1 := Finset.sum_le_sum hterm_p
      _ = 6 * (B ^ 11 / (n : ℝ)) * ∑ q ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ q := by
          rw [Finset.sum_product, Finset.sum_comm]
          simp_rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]; ring
      _ ≤ 12 * B ^ 11 / (n : ℝ) :=
          (mul_le_mul_of_nonneg_left hgeom (by positivity :
            0 ≤ 6 * (B ^ 11 / (n : ℝ)))).trans_eq (by ring)
  exact ((hsum_all.trans hsplit).trans (add_le_add hlow hhigh)).trans_eq (by dsimp only [B]; ring)

/-- **Defect-core $O(1/n)$ bound**: for `2 ≤ r`, there exists `C > 0` such that
`defectWeightSum n r ≤ C / n` for all `n ≥ 1`. -/
theorem sum_derangWeight_defect_le {r : ℕ} (hr : 2 ≤ r) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → defectWeightSum n r ≤ C / (n : ℝ) := by
  rcases eq_or_lt_of_le hr with rfl | hr3
  · refine ⟨1, one_pos, fun n _ ↦ ?_⟩
    rw [defectWeightSum_two]; exact div_nonneg zero_le_one (Nat.cast_nonneg n)
  let B := 16 * (Real.exp 1) ^ 3 * (r : ℝ) ^ 2
  let C_core := 3 * B ^ 5 + 12 * B ^ 11
  let C_tail := C_core * Real.exp (((r : ℝ) - 1) ^ 2)
  let M := Nat.ceil (2 * B ^ 6) + 1
  let C_fin := ∑ n' ∈ Finset.range M, (n' : ℝ) * defectWeightSum n' r
  refine ⟨max 1 (max C_tail C_fin), by positivity, fun n hn ↦ ?_⟩
  by_cases hnM : M ≤ n
  · have hr2 : 2 ≤ r := by omega
    have hcore : ∀ k ∈ Finset.range n,
        (∑ E ∈ Finset.univ.filter (fun E : DefectDerangMatrix (n - k) r ↦ E ≠ 0),
          derangWeightRel n r k E) ≤ C_core / (n : ℝ) := fun k hk ↦ by
      have hk_lt : k < n := Finset.mem_range.mp hk
      have hn_le_N : n ≤ n * r - 2 * k := by
        have : 3 * n ≤ n * r := by nlinarith
        omega
      have hM_le : 2 * B ^ 6 ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil (2 * B ^ 6) ≤ n by omega))
      exact defect_core_sum_le hr3 hk_lt (hM_le.trans (by exact_mod_cast hn_le_N))
    have hk_n_zero : (((r : ℝ) - 1) ^ 2 / 2) ^ n / (n ! : ℝ) *
        (((n.descFactorial n : ℝ) ^ 2 * (r : ℝ) ^ (2 * n)) /
          (((n * r).descFactorial (2 * n) : ℝ))) *
        ∑ E ∈ Finset.univ.filter (fun E : DefectDerangMatrix (n - n) r ↦ E ≠ 0),
          derangWeightRel n r n E = 0 := by
      have hemp : (Finset.univ.filter fun E : DefectDerangMatrix (n - n) r ↦ E ≠ 0) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun E hE ↦ (Finset.mem_filter.mp hE).2
          (by ext i; exact Fin.elim0 (Nat.sub_self n ▸ i))
      rw [hemp, Finset.sum_empty, mul_zero]
    have hterm_le : ∀ k ∈ Finset.range n,
        (((r : ℝ) - 1) ^ 2 / 2) ^ k / (k ! : ℝ) *
          (((n.descFactorial k : ℝ) ^ 2 * (r : ℝ) ^ (2 * k)) /
            (((n * r).descFactorial (2 * k) : ℝ))) *
          ∑ E ∈ Finset.univ.filter (fun E : DefectDerangMatrix (n - k) r ↦ E ≠ 0),
            derangWeightRel n r k E ≤
          (((r : ℝ) - 1) ^ 2) ^ k / (k ! : ℝ) * (C_core / (n : ℝ)) := fun k hk ↦ by
      have h1 : (((r : ℝ) - 1) ^ 2 / 2) ^ k / (k ! : ℝ) *
          (((n.descFactorial k : ℝ) ^ 2 * (r : ℝ) ^ (2 * k)) /
            (((n * r).descFactorial (2 * k) : ℝ))) ≤ (((r : ℝ) - 1) ^ 2) ^ k / (k ! : ℝ) := by
        have hle2 := descFactorial_ratio_le_two_pow hr2 (Finset.mem_range.mp hk).le
        calc (((r : ℝ) - 1) ^ 2 / 2) ^ k / (k ! : ℝ) *
              (((n.descFactorial k : ℝ) ^ 2 * (r : ℝ) ^ (2 * k)) /
                (((n * r).descFactorial (2 * k) : ℝ)))
            ≤ (((r : ℝ) - 1) ^ 2 / 2) ^ k / (k ! : ℝ) * (2 : ℝ) ^ k := by gcongr
          _ = (((r : ℝ) - 1) ^ 2) ^ k / (k ! : ℝ) := by
              rw [div_pow]; field_simp [pow_ne_zero k two_ne_zero]
      exact mul_le_mul h1 (hcore k hk) (Finset.sum_nonneg fun E _ ↦ derangWeightRel_nonneg _ _ _ E)
        (by positivity)
    rw [defectWeightSum_def, Finset.sum_range_succ, hk_n_zero, add_zero]
    have hsum_le : ∑ k ∈ Finset.range n, (((r : ℝ) - 1) ^ 2) ^ k / (k ! : ℝ) * (C_core / (n : ℝ)) ≤
        C_tail / (n : ℝ) := by
      rw [← Finset.sum_mul, mul_comm, show C_tail / (n : ℝ) =
        (C_core / (n : ℝ)) * Real.exp (((r : ℝ) - 1) ^ 2) by ring]
      exact mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (sq_nonneg _) n) (by positivity)
    exact (Finset.sum_le_sum hterm_le).trans (hsum_le.trans
      (div_le_div_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _))
        (Nat.cast_nonneg n)))
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hfin_le : (n : ℝ) * defectWeightSum n r ≤ C_fin :=
      Finset.single_le_sum (f := fun n' : ℕ ↦ (n' : ℝ) * defectWeightSum n' r)
        (fun n' _ ↦ mul_nonneg (Nat.cast_nonneg n') (defectWeightSum_nonneg n' r))
        (Finset.mem_range.mpr (by omega))
    exact (div_le_div_of_nonneg_right (hfin_le.trans (le_trans (le_max_right _ _)
      (le_max_right _ _))) hn_pos.le).trans_eq' (mul_div_cancel_left₀ _ hn_pos.ne')

end DefectBound

end Papers.arxiv_2410_10334.MagicSquare
