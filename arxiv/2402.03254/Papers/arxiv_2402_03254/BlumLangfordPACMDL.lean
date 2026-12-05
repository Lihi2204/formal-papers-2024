module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Sefidgaran, Abdellatif Zaidi, Piotr
   Krasnowski, "Minimum Description Length and Generalization Guarantees for Representation
   Learning", arXiv:2402.03254 (v1), https://arxiv.org/abs/2402.03254. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2402_03254.Defs

import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2402_03254.HypergeometricMoments

/-!
# Blum–Langford PAC-MDL Generalization Bounds

Formalization under standard Lean axioms of the PAC-MDL framework of Blum and Langford
(2003, Theorem 6 and Corollary 3) recalled in Appendix B.1 (`\label{sec:blum}` of
`main.tex`).

## Main declarations

* `Papers.arxiv_2402_03254.blumBucket`: the hypergeometric bucket probability
  $\mathrm{Bucket}(n, a, b) = \sum_{c \in [b, a + b]}
  \frac{\binom{n}{c}\binom{n}{a + b - c}}{\binom{2n}{a + b}}$.
* `Papers.arxiv_2402_03254.blumBMax`: the tail cutoff
  $b_{\max}(n, a / n, \delta) = \sup \{b \le n \mid \mathrm{Bucket}(n, a, b) \ge \delta\}$.
* `Papers.arxiv_2402_03254.blumTrainErrCount`,
  `Papers.arxiv_2402_03254.blumTestErrCount`,
  `Papers.arxiv_2402_03254.blumEmpRisk`,
  `Papers.arxiv_2402_03254.blumTestRisk`: training and proxy-test error counts and risks for a
  permutation-equivariant transductive decoder.
* `Papers.arxiv_2402_03254.blum_langford_pac_mdl`: Blum–Langford Theorem 6, holding for all
  sample sizes $n \ge 1$, countable description sets, sub-probability priors, and
  permutation-equivariant decoders.
* `Papers.arxiv_2402_03254.blum_langford_pac_mdl_realizable`: Blum–Langford Corollary 3 for
  the realizable case ($\hat{\mathcal{L}}(\sigma, S, S') = 0$).

## Source correspondence

* `\label{sec:blum}` (`main.tex`, lines 477–497):
  `blumBucket`, `blumBMax`, `blumTrainErrCount`, `blumTestErrCount`, `blumEmpRisk`,
  `blumTestRisk`, `blum_langford_pac_mdl`, `blum_langford_pac_mdl_realizable`.

## Formalization notes

None.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2402_03254

/-! ### 1. Hypergeometric Bucket Probability and `b_max` Cutoff -/

/-- Hypergeometric tail bucket sum
$\mathrm{Bucket}(n, a, b) = \sum_{c \in [b, a + b]}
\frac{\binom{n}{c}\binom{n}{a + b - c}}{\binom{2n}{a + b}}$. -/
def blumBucket (n a b : ℕ) : ℝ :=
  ∑ c ∈ Finset.Icc b (a + b),
    ((n.choose c * n.choose (a + b - c) : ℕ) : ℝ) / ((2 * n).choose (a + b) : ℝ)

/-- Unfolding identity for `blumBucket`. -/
theorem blumBucket_def (n a b : ℕ) :
    blumBucket n a b =
      ∑ c ∈ Finset.Icc b (a + b),
        ((n.choose c * n.choose (a + b - c) : ℕ) : ℝ) / ((2 * n).choose (a + b) : ℝ) := by
  rfl

/-- `blumBucket n a b` is always nonnegative. -/
theorem blumBucket_nonneg (n a b : ℕ) : 0 ≤ blumBucket n a b :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Whenever `n < b`, every binomial summand vanishes so `blumBucket n a b = 0`. -/
theorem blumBucket_eq_zero_of_lt {n a b : ℕ} (hb : n < b) : blumBucket n a b = 0 := by
  rw [blumBucket_def]
  refine Finset.sum_eq_zero fun c hc ↦ ?_
  have hnc : n < c := lt_of_lt_of_le hb (Finset.mem_Icc.mp hc).1
  simp [Nat.choose_eq_zero_of_lt hnc]

/-- For a fixed total error count `V`, `b ↦ blumBucket n (V - b) b` is antitone on `b ≤ V`. -/
theorem blumBucket_antitone_of_le {n V b₁ b₂ : ℕ} (h₁₂ : b₁ ≤ b₂) (h₂ : b₂ ≤ V) :
    blumBucket n (V - b₂) b₂ ≤ blumBucket n (V - b₁) b₁ := by
  rw [blumBucket_def, blumBucket_def, Nat.sub_add_cancel h₂,
    Nat.sub_add_cancel (h₁₂.trans h₂)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left h₁₂)
    fun _ _ _ ↦ by positivity

/-- At `b = 0` and `a ≤ 2 * n`, Vandermonde's identity gives `blumBucket n a 0 = 1`. -/
theorem blumBucket_zero_right {n a : ℕ} (ha : a ≤ 2 * n) : blumBucket n a 0 = 1 := by
  rw [blumBucket_def, add_zero, ← Finset.sum_div, ← Nat.cast_sum]
  have hvand : (∑ c ∈ Finset.Icc 0 a, n.choose c * n.choose (a - c)) = (2 * n).choose a := by
    rw [show Finset.Icc 0 a = Finset.range (a + 1) from by ext x; simp,
      ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y ↦ n.choose x * n.choose y),
      ← Nat.add_choose_eq, two_mul]
  have hpos : (0 : ℝ) < ((2 * n).choose a : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos ha)
  rw [hvand, div_self hpos.ne']

/-- In the realizable case (`a = 0`), `blumBucket n 0 b ≤ (2 : ℝ)⁻¹ ^ b`. -/
theorem blumBucket_zero_left_le_pow (n b : ℕ) :
    blumBucket n 0 b ≤ (2 : ℝ)⁻¹ ^ b := by
  rw [blumBucket_def, zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self,
    Nat.choose_zero_right, mul_one]
  rcases lt_or_ge n b with hlt | hle
  · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_div]
    positivity
  · have hnat : ∀ k : ℕ, k ≤ n → n.choose k * 2 ^ k ≤ (2 * n).choose k := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have ih' := ih (Nat.le_of_succ_le hk)
        have h1 : n.choose (k + 1) * (k + 1) = n.choose k * (n - k) :=
          Nat.choose_succ_right_eq n k
        have h2 : (2 * n).choose (k + 1) * (k + 1) = (2 * n).choose k * (2 * n - k) :=
          Nat.choose_succ_right_eq (2 * n) k
        have hstep : (n.choose (k + 1) * 2 ^ (k + 1)) * (k + 1) ≤
            (2 * n).choose (k + 1) * (k + 1) := by
          calc (n.choose (k + 1) * 2 ^ (k + 1)) * (k + 1)
              = (n.choose (k + 1) * (k + 1)) * 2 ^ (k + 1) := by ring
            _ = (n.choose k * 2 ^ k) * (2 * (n - k)) := by rw [h1, pow_succ]; ring
            _ ≤ (2 * n).choose k * (2 * n - k) := Nat.mul_le_mul ih' (by omega)
            _ = (2 * n).choose (k + 1) * (k + 1) := h2.symm
        exact Nat.le_of_mul_le_mul_right hstep (Nat.succ_pos k)
    have hden_pos : (0 : ℝ) < ((2 * n).choose b : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    rw [div_le_iff₀ hden_pos, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact_mod_cast hnat b hle

/-- Tail cutoff $b_{\max}(n, a / n, \delta) = \sup \{b \le n \mid \mathrm{Bucket}(n, a, b) \ge
\delta\}$. -/
def blumBMax (n a : ℕ) (δ : ℝ) : ℕ :=
  sSup {b : ℕ | b ≤ n ∧ δ ≤ blumBucket n a b}

/-- `blumBMax n a δ` is always at most `n`. -/
theorem blumBMax_le (n a : ℕ) (δ : ℝ) : blumBMax n a δ ≤ n := by
  rw [blumBMax]
  rcases Set.eq_empty_or_nonempty {b : ℕ | b ≤ n ∧ δ ≤ blumBucket n a b} with he | hne
  · rw [he, csSup_empty]; exact Nat.zero_le n
  · exact csSup_le hne fun _ hb ↦ hb.1

/-- For `b ≤ n`, `blumBMax n a δ < b` implies `blumBucket n a b < δ`. -/
theorem blumBucket_lt_of_blumBMax_lt {n a b : ℕ} {δ : ℝ} (hb : b ≤ n)
    (h : blumBMax n a δ < b) : blumBucket n a b < δ := by
  by_contra! hle
  have hmem : b ∈ {c : ℕ | c ≤ n ∧ δ ≤ blumBucket n a c} := ⟨hb, hle⟩
  have hbdd : BddAbove {c : ℕ | c ≤ n ∧ δ ≤ blumBucket n a c} := ⟨n, fun _ hc ↦ hc.1⟩
  exact absurd (le_csSup hbdd hmem) (not_le_of_gt h)

/-- When `0 < δ`, `blumBMax n a δ` agrees with the unbounded supremum
`sSup {b : ℕ | δ ≤ blumBucket n a b}`. -/
theorem blumBMax_eq_sSup_unbounded {n a : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    blumBMax n a δ = sSup {b : ℕ | δ ≤ blumBucket n a b} := by
  rw [blumBMax]
  congr 1
  ext b
  refine ⟨fun hb ↦ hb.2, fun hb ↦ ⟨?_, hb⟩⟩
  by_contra! hlt
  have hle : δ ≤ blumBucket n a b := hb
  linarith [blumBucket_eq_zero_of_lt (a := a) hlt]

/-! ### 2. Permutation-Equivariant Decoders and Error Counts -/

section Decoders
variable {X Desc : Type*} {n K : ℕ}

/-- Binary error indicator vector on `Fin (2 * n)` for decoder `dec` at string `σ` on concatenated
samples `concatVec s s'`. -/
private def blumErrVec (dec : (Fin (2 * n) → X) → Desc → (Fin (2 * n) → Fin K))
    (z2n : Fin (2 * n) → X × Fin K) (σ : Desc) : Fin (2 * n) → Bool :=
  fun k ↦ decide ((z2n k).2 ≠ dec (fun j ↦ (z2n j).1) σ k)

/-- Training error count $n \hat{\mathcal{L}}(\sigma, s, s')$ of decoder `dec` on `(s, s')`. -/
def blumTrainErrCount (dec : (Fin (2 * n) → X) → Desc → (Fin (2 * n) → Fin K))
    (s s' : Fin n → X × Fin K) (σ : Desc) : ℕ :=
  #{i : Fin n | (s i).2 ≠ dec (concatVec (fun j ↦ (s j).1) (fun j ↦ (s' j).1)) σ (idx₁ n i)}

/-- Proxy test error count $n \mathcal{L}(\sigma, s, s')$ of decoder `dec` on `(s, s')`. -/
def blumTestErrCount (dec : (Fin (2 * n) → X) → Desc → (Fin (2 * n) → Fin K))
    (s s' : Fin n → X × Fin K) (σ : Desc) : ℕ :=
  #{i : Fin n | (s' i).2 ≠ dec (concatVec (fun j ↦ (s j).1) (fun j ↦ (s' j).1)) σ (idx₂ n i)}

/-- Training empirical risk $\hat{\mathcal{L}}(\sigma, s, s') = \frac{1}{n} \sum_{i=1}^n
\mathbbm{1}\{y_i \neq \hat{y}_i\}$. -/
def blumEmpRisk (dec : (Fin (2 * n) → X) → Desc → (Fin (2 * n) → Fin K))
    (s s' : Fin n → X × Fin K) (σ : Desc) : ℝ :=
  (n : ℝ)⁻¹ * (blumTrainErrCount dec s s' σ : ℝ)

/-- Proxy test risk $\mathcal{L}(\sigma, s, s') = \frac{1}{n} \sum_{i=1}^n
\mathbbm{1}\{y'_i \neq \hat{y}'_i\}$. -/
def blumTestRisk (dec : (Fin (2 * n) → X) → Desc → (Fin (2 * n) → Fin K))
    (s s' : Fin n → X × Fin K) (σ : Desc) : ℝ :=
  (n : ℝ)⁻¹ * (blumTestErrCount dec s s' σ : ℝ)

theorem blumTrainErrCount_le (dec : (Fin (2 * n) → X) → Desc → (Fin (2 * n) → Fin K))
    (s s' : Fin n → X × Fin K) (σ : Desc) : blumTrainErrCount dec s s' σ ≤ n :=
  (Finset.card_filter_le Finset.univ _).trans_eq (Fintype.card_fin n)

theorem blumTestErrCount_le (dec : (Fin (2 * n) → X) → Desc → (Fin (2 * n) → Fin K))
    (s s' : Fin n → X × Fin K) (σ : Desc) : blumTestErrCount dec s s' σ ≤ n :=
  (Finset.card_filter_le Finset.univ _).trans_eq (Fintype.card_fin n)

theorem mul_blumTestRisk_eq (hn : 0 < n)
    (dec : (Fin (2 * n) → X) → Desc → (Fin (2 * n) → Fin K))
    (s s' : Fin n → X × Fin K) (σ : Desc) :
    (n : ℝ) * blumTestRisk dec s s' σ = (blumTestErrCount dec s s' σ : ℝ) := by
  rw [blumTestRisk, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]

private lemma blumTrainErrCount_eq_firstHalfTrueCount
    (dec : (Fin (2 * n) → X) → Desc → (Fin (2 * n) → Fin K))
    (s s' : Fin n → X × Fin K) (σ : Desc) :
    blumTrainErrCount dec s s' σ =
      firstHalfTrueCount n (blumErrVec dec (concatVec s s') σ) 1 := by
  rw [blumTrainErrCount, firstHalfTrueCount_def]
  congr 1; ext i
  have h1 : Fin.castLE (by omega) i = idx₁ n i :=
    Fin.ext (by rw [Fin.val_castLE, val_idx₁])
  have hx : (fun j : Fin (2 * n) ↦ (concatVec s s' j).1) =
      concatVec (fun j ↦ (s j).1) (fun j ↦ (s' j).1) := by
    ext k; rcases eq_idx₁_or_eq_idx₂ k with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> simp
  simp [blumErrVec, h1, hx]

private lemma blumTestErrCount_eq_secondHalfTrueCount
    (dec : (Fin (2 * n) → X) → Desc → (Fin (2 * n) → Fin K))
    (s s' : Fin n → X × Fin K) (σ : Desc) :
    blumTestErrCount dec s s' σ =
      secondHalfTrueCount n (blumErrVec dec (concatVec s s') σ) 1 := by
  rw [blumTestErrCount, secondHalfTrueCount_def]
  congr 1; ext i
  have h2 : (Fin.addNat i n).cast (Nat.two_mul n).symm = idx₂ n i :=
    Fin.ext (by simp [val_idx₂, Nat.add_comm])
  have hx : (fun j : Fin (2 * n) ↦ (concatVec s s' j).1) =
      concatVec (fun j ↦ (s j).1) (fun j ↦ (s' j).1) := by
    ext k; rcases eq_idx₁_or_eq_idx₂ k with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> simp
  simp [blumErrVec, h2, hx]

private lemma blumErrVec_permuteVec
    (dec : (Fin (2 * n) → X) → Desc → (Fin (2 * n) → Fin K))
    (hdec_equiv : ∀ (τ : Equiv.Perm (Fin (2 * n))) (x2n : Fin (2 * n) → X) (σ : Desc),
      dec (permuteVec τ x2n) σ = permuteVec τ (dec x2n σ))
    (τ : Equiv.Perm (Fin (2 * n))) (z2n : Fin (2 * n) → X × Fin K) (σ : Desc) :
    blumErrVec dec (permuteVec τ z2n) σ = permuteVec τ (blumErrVec dec z2n σ) := by
  ext k
  have hfx : (fun j : Fin (2 * n) ↦ (permuteVec τ z2n j).1) =
      permuteVec τ (fun j ↦ (z2n j).1) := by
    ext j; simp [permuteVec_apply]
  dsimp only [blumErrVec]
  rw [hfx, hdec_equiv τ]
  simp only [permuteVec_apply]
  rfl

end Decoders

/-! ### 3. Exact Hypergeometric Tail Permutation Average -/

private def firstHalfIdxSet (n : ℕ) : Finset (Fin (2 * n)) :=
  Finset.univ.map ⟨fun i : Fin n ↦ Fin.castLE (by omega) i,
    fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩

private lemma mem_firstHalfIdxSet_iff {n : ℕ} (k : Fin (2 * n)) :
    k ∈ firstHalfIdxSet n ↔ k.val < n := by
  simp only [firstHalfIdxSet, Finset.mem_map, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ i.isLt, fun hk ↦ ⟨⟨k.val, hk⟩, Fin.ext rfl⟩⟩

private lemma card_firstHalfIdxSet (n : ℕ) : #(firstHalfIdxSet n) = n := by
  simp [firstHalfIdxSet]

private lemma firstHalf_add_secondHalf_count (n : ℕ) (e : Fin (2 * n) → Bool)
    (π : Equiv.Perm (Fin (2 * n))) :
    firstHalfTrueCount n e π + secondHalfTrueCount n e π =
      #{k : Fin (2 * n) | e k = true} := by
  set E := Finset.univ.filter (fun k : Fin (2 * n) ↦ e k = true)
  set P := Finset.univ.filter (fun k : Fin (2 * n) ↦ e (π k) = true)
  have hP_card : #P = #E := by
    refine Finset.card_bij (fun k _ ↦ π k) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ π.injective h)
      (fun y hy ↦ ⟨π.symm y, ?_, π.apply_symm_apply y⟩)
    · simp only [P, E, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk
    · simp only [P, E, Finset.mem_filter, Finset.mem_univ, true_and, π.apply_symm_apply] at hy ⊢
      exact hy
  have h1 : firstHalfTrueCount n e π = #(P ∩ firstHalfIdxSet n) := by
    rw [firstHalfTrueCount_def]
    refine Finset.card_bij (fun i _ ↦ Fin.castLE (by omega) i) (fun i hi ↦ ?_)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)) (fun k hk ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [P, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_firstHalfIdxSet_iff]
      exact ⟨hi, i.isLt⟩
    · simp only [P, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_firstHalfIdxSet_iff] at hk
      exact ⟨⟨k.val, hk.2⟩, by simp [hk.1], Fin.ext rfl⟩
  have h2 : secondHalfTrueCount n e π = #(P \ firstHalfIdxSet n) := by
    rw [secondHalfTrueCount_def]
    refine Finset.card_bij (fun i _ ↦ (Fin.natAdd n i).cast (Nat.two_mul n).symm)
      (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun k hk ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [P, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_firstHalfIdxSet_iff, Fin.val_cast, Fin.val_natAdd]
      exact ⟨hi, by omega⟩
    · simp only [P, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_firstHalfIdxSet_iff] at hk
      refine ⟨⟨k.val - n, by omega⟩, ?_, Fin.ext (by simp; omega)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      convert hk.1; ext; simp; omega
  rw [h1, h2, Finset.card_inter_add_card_sdiff, hP_card]

private lemma firstHalf_eq_card_inter_map (n : ℕ) (e : Fin (2 * n) → Bool)
    (π : Equiv.Perm (Fin (2 * n))) :
    firstHalfTrueCount n e π =
      #((firstHalfIdxSet n).map π.toEmbedding ∩
        Finset.univ.filter (fun k : Fin (2 * n) ↦ e k = true)) := by
  rw [firstHalfTrueCount_def]
  refine Finset.card_bij (fun i _ ↦ π (Fin.castLE (by omega) i)) (fun i hi ↦ ?_)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val (π.injective h)))
    (fun y hy ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_inter, Finset.mem_map, Equiv.toEmbedding_apply, mem_firstHalfIdxSet_iff,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨Fin.castLE (by omega) i, i.isLt, rfl⟩, hi⟩
  · simp only [Finset.mem_inter, Finset.mem_map, Equiv.toEmbedding_apply, mem_firstHalfIdxSet_iff,
      Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨⟨x, hx, rfl⟩, hy_e⟩ := hy
    exact ⟨⟨x.val, hx⟩, by simpa [Fin.ext_iff] using hy_e, congrArg π (Fin.ext rfl)⟩

private def blumPermSplitEquiv {α : Type*} [Fintype α] [DecidableEq α] (L S : Finset α) :
    {π : Equiv.Perm α // L.map π.toEmbedding = S} ≃
      ({x // x ∈ L} ≃ {y // y ∈ S}) × ({x // x ∈ Lᶜ} ≃ {y // y ∈ Sᶜ}) where
  toFun := fun ⟨π, hπ⟩ ↦
    ({ toFun := fun ⟨x, hx⟩ ↦ ⟨π x, hπ ▸ Finset.mem_map_of_mem π.toEmbedding hx⟩
       invFun := fun ⟨y, hy⟩ ↦ ⟨π.symm y, by
         obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 (hπ.symm ▸ hy)
         simpa using hx⟩
       left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (π.symm_apply_apply x)
       right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (π.apply_symm_apply y) },
     { toFun := fun ⟨x, hx⟩ ↦ ⟨π x, by
         rw [Finset.mem_compl] at hx ⊢
         intro hmem
         obtain ⟨x', hx', hx'eq⟩ := Finset.mem_map.1 (hπ.symm ▸ hmem)
         exact hx (π.injective hx'eq ▸ hx')⟩
       invFun := fun ⟨y, hy⟩ ↦ ⟨π.symm y, by
         rw [Finset.mem_compl] at hy ⊢
         intro hmem
         exact hy (hπ ▸ Finset.mem_map.2 ⟨π.symm y, hmem, π.apply_symm_apply y⟩)⟩
       left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (π.symm_apply_apply x)
       right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (π.apply_symm_apply y) })
  invFun := fun ⟨e₁, e₂⟩ ↦
    ⟨{ toFun := fun x ↦ if hx : x ∈ L then (e₁ ⟨x, hx⟩).1 else (e₂ ⟨x, Finset.mem_compl.2 hx⟩).1
       invFun := fun y ↦ if hy : y ∈ S then (e₁.symm ⟨y, hy⟩).1
         else (e₂.symm ⟨y, Finset.mem_compl.2 hy⟩).1
       left_inv := fun x ↦ by
         by_cases hx : x ∈ L
         · have hy : (e₁ ⟨x, hx⟩).1 ∈ S := (e₁ ⟨x, hx⟩).2; simp [hx, hy]
         · have hy : (e₂ ⟨x, Finset.mem_compl.2 hx⟩).1 ∉ S :=
             Finset.mem_compl.1 (e₂ ⟨x, Finset.mem_compl.2 hx⟩).2
           simp [hx, hy]
       right_inv := fun y ↦ by
         by_cases hy : y ∈ S
         · have hx : (e₁.symm ⟨y, hy⟩).1 ∈ L := (e₁.symm ⟨y, hy⟩).2; simp [hy, hx]
         · have hx : (e₂.symm ⟨y, Finset.mem_compl.2 hy⟩).1 ∉ L :=
             Finset.mem_compl.1 (e₂.symm ⟨y, Finset.mem_compl.2 hy⟩).2
           simp [hy, hx] },
     by
       ext y
       simp only [Finset.mem_map, Equiv.toEmbedding_apply, Equiv.coe_fn_mk]
       constructor
       · rintro ⟨x, hx, rfl⟩; simp [hx]
       · intro hy
         refine ⟨(e₁.symm ⟨y, hy⟩).1, (e₁.symm ⟨y, hy⟩).2, ?_⟩
         have hx : (e₁.symm ⟨y, hy⟩).1 ∈ L := (e₁.symm ⟨y, hy⟩).2; simp [hx]⟩
  left_inv := fun ⟨_, _⟩ ↦ by ext x; by_cases hx : x ∈ L <;> simp
  right_inv := fun ⟨_, _⟩ ↦ by
    ext ⟨x, hx⟩
    · simp
    · simp [Finset.mem_compl.1 hx]

private lemma card_perm_map_eq_fact (n : ℕ) {S : Finset (Fin (2 * n))} (hS : #S = n) :
    #{π : Equiv.Perm (Fin (2 * n)) | (firstHalfIdxSet n).map π.toEmbedding = S} =
      n.factorial * n.factorial := by
  have hcardL : Fintype.card {x // x ∈ firstHalfIdxSet n} = n := by
    rw [Fintype.card_coe, card_firstHalfIdxSet]
  have hcardS : Fintype.card {y // y ∈ S} = n := by rw [Fintype.card_coe, hS]
  have hcardLc : Fintype.card {x // x ∈ (firstHalfIdxSet n)ᶜ} = n := by
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, card_firstHalfIdxSet]; omega
  have hcardSc : Fintype.card {y // y ∈ Sᶜ} = n := by
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hS]; omega
  have heq_sub :
      Fintype.card {π : Equiv.Perm (Fin (2 * n)) // (firstHalfIdxSet n).map π.toEmbedding = S} =
        n.factorial * n.factorial := by
    rw [Fintype.card_congr (blumPermSplitEquiv (firstHalfIdxSet n) S), Fintype.card_prod,
      Fintype.card_equiv (Fintype.equivOfCardEq (hcardL.trans hcardS.symm)),
      Fintype.card_equiv (Fintype.equivOfCardEq (hcardLc.trans hcardSc.symm)), hcardL, hcardLc]
  rw [← heq_sub]
  change (Finset.univ.filter
    (fun π : Equiv.Perm (Fin (2 * n)) ↦ (firstHalfIdxSet n).map π.toEmbedding = S)).card =
    Fintype.card {π : Equiv.Perm (Fin (2 * n)) // (firstHalfIdxSet n).map π.toEmbedding = S}
  rw [← Fintype.card_coe]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp)

private lemma card_powersetCard_inter_eq' {α : Type*} [Fintype α] [DecidableEq α]
    (E : Finset α) (n j : ℕ) (hj : j ≤ n) :
    #{S ∈ (Finset.univ : Finset α).powersetCard n | #(S ∩ E) = j} =
      E.card.choose j * (Fintype.card α - E.card).choose (n - j) := by
  have hc : (Eᶜ : Finset α).card = Fintype.card α - E.card := Finset.card_compl E
  rw [← hc, ← Finset.card_powersetCard j E, ← Finset.card_powersetCard (n - j) Eᶜ,
    ← Finset.card_product]
  refine Finset.card_bij (fun S _ ↦ (S ∩ E, S ∩ Eᶜ)) (fun S hS ↦ ?_) (fun S₁ _ S₂ _ h ↦ ?_)
    (fun p hp ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_powersetCard_univ] at hS
    simp only [Finset.mem_product, Finset.mem_powersetCard]
    refine ⟨⟨Finset.inter_subset_right, hS.2⟩, ⟨Finset.inter_subset_right, ?_⟩⟩
    have hadd := Finset.card_inter_add_card_sdiff S E
    rw [Finset.sdiff_eq_inter_compl] at hadd; omega
  · have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; dsimp at h1 h2
    calc S₁ = (S₁ ∩ E) ∪ (S₁ ∩ Eᶜ) := by simp
      _ = (S₂ ∩ E) ∪ (S₂ ∩ Eᶜ) := by rw [h1, h2]
      _ = S₂ := by simp
  · simp only [Finset.mem_product, Finset.mem_powersetCard] at hp
    have hdisj : Disjoint p.1 p.2 := Disjoint.mono hp.1.1 hp.2.1 disjoint_compl_right
    have hinter : (p.1 ∪ p.2) ∩ E = p.1 := by
      ext x; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨h12, hxE⟩ ↦ h12.elim id fun hx2 ↦
          False.elim ((Finset.mem_compl.1 (hp.2.1 hx2)) hxE),
        fun hx1 ↦ ⟨Or.inl hx1, hp.1.1 hx1⟩⟩
    have hinter_c : (p.1 ∪ p.2) ∩ Eᶜ = p.2 := by
      ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_compl]
      exact ⟨fun ⟨h12, hxEc⟩ ↦ h12.elim (fun hx1 ↦ False.elim (hxEc (hp.1.1 hx1))) id,
        fun hx2 ↦ ⟨Or.inr hx2, Finset.mem_compl.1 (hp.2.1 hx2)⟩⟩
    refine ⟨p.1 ∪ p.2, ?_, Prod.ext hinter hinter_c⟩
    simp only [Finset.mem_filter, Finset.mem_powersetCard_univ]
    rw [Finset.card_union_of_disjoint hdisj, hp.1.2, hp.2.2, Nat.add_sub_of_le hj, hinter,
      hp.1.2]
    exact ⟨rfl, rfl⟩

private lemma permAvg_secondHalf_ge_eq_blumBucket (n b₀ : ℕ) (e : Fin (2 * n) → Bool)
    (hb₀ : b₀ ≤ #{k : Fin (2 * n) | e k = true}) :
    (Fintype.card (Equiv.Perm (Fin (2 * n))) : ℝ)⁻¹ *
        ∑ π : Equiv.Perm (Fin (2 * n)),
          (if b₀ ≤ secondHalfTrueCount n e π then (1 : ℝ) else 0) =
      blumBucket n (#{k : Fin (2 * n) | e k = true} - b₀) b₀ := by
  set V := #{k : Fin (2 * n) | e k = true}
  set E := Finset.univ.filter (fun k : Fin (2 * n) ↦ e k = true)
  have hV_le : V ≤ 2 * n := by
    simpa [V, Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin (2 * n)))
      (fun k ↦ e k = true)
  have hsecond (π : Equiv.Perm (Fin (2 * n))) :
      secondHalfTrueCount n e π = V - firstHalfTrueCount n e π := by
    have h := firstHalf_add_secondHalf_count n e π; omega
  let F : ℕ → ℕ → ℝ := fun a _ ↦ if b₀ ≤ a then 1 else 0
  have hsum_hyper :
      (Fintype.card (Equiv.Perm (Fin (2 * n))) : ℝ)⁻¹ *
          ∑ π : Equiv.Perm (Fin (2 * n)), F (V - firstHalfTrueCount n e π)
            (firstHalfTrueCount n e π) =
        ∑ j ∈ Finset.Icc (V - n) (min n V),
          F (V - j) j * ((n.choose j * n.choose (V - j) : ℕ) : ℝ) / ((2 * n).choose V : ℝ) := by
    simp_rw [firstHalf_eq_card_inter_map]
    have hmaps : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin (2 * n)))),
        (firstHalfIdxSet n).map π.toEmbedding ∈
          (Finset.univ : Finset (Fin (2 * n))).powersetCard n := fun π _ ↦ by
      rw [Finset.mem_powersetCard_univ, Finset.card_map, card_firstHalfIdxSet]
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hstep1 : ∑ S ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard n,
        ∑ π ∈ Finset.univ.filter
            (fun π : Equiv.Perm (Fin (2 * n)) ↦ (firstHalfIdxSet n).map π.toEmbedding = S),
          F (V - #((firstHalfIdxSet n).map π.toEmbedding ∩ E))
            #((firstHalfIdxSet n).map π.toEmbedding ∩ E) =
        ((n.factorial * n.factorial : ℕ) : ℝ) *
          ∑ S ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard n,
            F (V - #(S ∩ E)) #(S ∩ E) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [Finset.mem_powersetCard_univ] at hS
      have hcongr : ∑ π ∈ Finset.univ.filter
            (fun π : Equiv.Perm (Fin (2 * n)) ↦ (firstHalfIdxSet n).map π.toEmbedding = S),
          F (V - #((firstHalfIdxSet n).map π.toEmbedding ∩ E))
            #((firstHalfIdxSet n).map π.toEmbedding ∩ E) =
          ∑ _π ∈ Finset.univ.filter
            (fun π : Equiv.Perm (Fin (2 * n)) ↦ (firstHalfIdxSet n).map π.toEmbedding = S),
          F (V - #(S ∩ E)) #(S ∩ E) :=
        Finset.sum_congr rfl fun π hπ ↦ by rw [(Finset.mem_filter.1 hπ).2]
      rw [hcongr, Finset.sum_const, card_perm_map_eq_fact n hS, nsmul_eq_mul]
    rw [hstep1]
    have hmaps_j : ∀ S ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard n,
        #(S ∩ E) ∈ Finset.Icc (V - n) (min n V) := fun S hS ↦ by
      rw [Finset.mem_powersetCard_univ] at hS; rw [Finset.mem_Icc, le_min_iff]
      have h1 : #(S ∩ E) ≤ #S := Finset.card_le_card Finset.inter_subset_left
      have h2 : #(S ∩ E) ≤ #E := Finset.card_le_card Finset.inter_subset_right
      have h3 : #(S ∪ E) ≤ 2 * n := by
        simpa [Fintype.card_fin] using Finset.card_le_univ (S ∪ E)
      have h4 := Finset.card_union_add_card_inter S E
      have hE_eq : #E = V := rfl
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_j, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_mem := Finset.mem_Icc.1 hj
    have hj_le_n : j ≤ n := le_trans hj_mem.2 (min_le_left n V)
    have hj_le_V : j ≤ V := le_trans hj_mem.2 (min_le_right n V)
    have hsub_n : V - j ≤ n := by omega
    have hsum_j : ∑ S ∈ ((Finset.univ : Finset (Fin (2 * n))).powersetCard n).filter
          (fun S ↦ #(S ∩ E) = j), F (V - #(S ∩ E)) #(S ∩ E) =
        ((V.choose j * (2 * n - V).choose (n - j) : ℕ) : ℝ) * F (V - j) j := by
      have hcongr : ∑ S ∈ ((Finset.univ : Finset (Fin (2 * n))).powersetCard n).filter
            (fun S ↦ #(S ∩ E) = j), F (V - #(S ∩ E)) #(S ∩ E) =
          ∑ _S ∈ ((Finset.univ : Finset (Fin (2 * n))).powersetCard n).filter
            (fun S ↦ #(S ∩ E) = j), F (V - j) j :=
        Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.1 hS).2]
      rw [hcongr, Finset.sum_const, card_powersetCard_inter_eq' E n j hj_le_n, Fintype.card_fin,
        nsmul_eq_mul]
    rw [hsum_j, Fintype.card_perm, Fintype.card_fin]
    have hcomb_nat : n.factorial * n.factorial * (V.choose j * (2 * n - V).choose (n - j)) *
        ((2 * n).choose V) =
        (2 * n).factorial * (n.choose j * n.choose (V - j)) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial hj_le_V
      have h2 := Nat.choose_mul_factorial_mul_factorial (show n - j ≤ 2 * n - V by omega)
      have h3 := Nat.choose_mul_factorial_mul_factorial hV_le
      have h4 := Nat.choose_mul_factorial_mul_factorial hj_le_n
      have h5 := Nat.choose_mul_factorial_mul_factorial hsub_n
      have heq_sub : 2 * n - V - (n - j) = n - (V - j) := by omega
      rw [heq_sub] at h2
      have hden_pos : 0 < j.factorial * (V - j).factorial * (n - j).factorial *
          (n - (V - j)).factorial := by positivity
      have hstep_nat : n.factorial * n.factorial * (V.choose j * (2 * n - V).choose (n - j)) *
          (2 * n).choose V * (j.factorial * (V - j).factorial * (n - j).factorial *
            (n - (V - j)).factorial) =
          (2 * n).factorial * (n.choose j * n.choose (V - j)) *
            (j.factorial * (V - j).factorial * (n - j).factorial * (n - (V - j)).factorial) := by
        calc n.factorial * n.factorial * (V.choose j * (2 * n - V).choose (n - j)) *
              (2 * n).choose V * (j.factorial * (V - j).factorial * (n - j).factorial *
                (n - (V - j)).factorial)
            = ((2 * n).choose V) *
                (V.choose j * j.factorial * (V - j).factorial) *
                ((2 * n - V).choose (n - j) * (n - j).factorial * (n - (V - j)).factorial) *
                (n.factorial * n.factorial) := by ring
          _ = ((2 * n).choose V * V.factorial * (2 * n - V).factorial) *
                (n.factorial * n.factorial) := by rw [h1, h2]
          _ = (2 * n).factorial *
                ((n.choose j * j.factorial * (n - j).factorial) *
                  (n.choose (V - j) * (V - j).factorial * (n - (V - j)).factorial)) := by
              rw [h3, h4, h5]
          _ = (2 * n).factorial * (n.choose j * n.choose (V - j)) *
                (j.factorial * (V - j).factorial * (n - j).factorial *
                  (n - (V - j)).factorial) := by ring
      exact Nat.eq_of_mul_eq_mul_right hden_pos hstep_nat
    have hcomb_real : ((n.factorial * n.factorial : ℕ) : ℝ) *
        ((V.choose j * (2 * n - V).choose (n - j) : ℕ) : ℝ) * (((2 * n).choose V : ℕ) : ℝ) =
        (((2 * n).factorial : ℕ) : ℝ) * ((n.choose j * n.choose (V - j) : ℕ) : ℝ) := by
      exact_mod_cast hcomb_nat
    have hfac_ne : (((2 * n).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hchoose_ne : (((2 * n).choose V : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.choose_pos hV_le).ne'
    field_simp [hfac_ne, hchoose_ne]
    linear_combination F (V - j) j * hcomb_real
  have hlhs_eq :
      (∑ π : Equiv.Perm (Fin (2 * n)), (if b₀ ≤ secondHalfTrueCount n e π then (1 : ℝ) else 0)) =
        ∑ π : Equiv.Perm (Fin (2 * n)),
          F (V - firstHalfTrueCount n e π) (firstHalfTrueCount n e π) :=
    Finset.sum_congr rfl fun π _ ↦ by dsimp only [F]; rw [hsecond π]
  rw [hlhs_eq, hsum_hyper, blumBucket_def, Nat.sub_add_cancel hb₀]
  let S₁ := (Finset.Icc (V - n) (min n V)).filter (fun j ↦ b₀ ≤ V - j)
  let S₂ := Finset.Icc (max b₀ (V - min n V)) (min n V)
  have hrhs1 : ∑ j ∈ Finset.Icc (V - n) (min n V),
        F (V - j) j * ((n.choose j * n.choose (V - j) : ℕ) : ℝ) / ((2 * n).choose V : ℝ) =
      ∑ j ∈ S₁, ((n.choose j * n.choose (V - j) : ℕ) : ℝ) / ((2 * n).choose V : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [F]; split_ifs <;> simp
  rw [hrhs1]
  have hbij : ∑ j ∈ S₁, ((n.choose j * n.choose (V - j) : ℕ) : ℝ) / ((2 * n).choose V : ℝ) =
      ∑ c ∈ S₂, ((n.choose c * n.choose (V - c) : ℕ) : ℝ) / ((2 * n).choose V : ℝ) := by
    refine Finset.sum_bij (fun j _ ↦ V - j) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
      (fun c hc ↦ ?_) (fun j hj ↦ ?_)
    · simp only [S₁, S₂, Finset.mem_filter, Finset.mem_Icc, le_min_iff, max_le_iff] at hj ⊢
      omega
    · simp only [S₁, Finset.mem_filter, Finset.mem_Icc, le_min_iff] at hj₁ hj₂; omega
    · simp only [S₁, S₂, Finset.mem_filter, Finset.mem_Icc, le_min_iff, max_le_iff] at hc ⊢
      exact ⟨V - c, ⟨⟨by omega, ⟨by omega, by omega⟩⟩, by omega⟩, by omega⟩
    · simp only [S₁, Finset.mem_filter, Finset.mem_Icc, le_min_iff] at hj
      rw [show V - (V - j) = j by omega, mul_comm (n.choose (V - j)) (n.choose j)]
  rw [hbij]
  refine Finset.sum_subset (fun c hc ↦ ?_) fun c hc hnot ↦ ?_
  · simp only [S₂, Finset.mem_Icc, max_le_iff, le_min_iff] at hc ⊢; omega
  · simp only [S₂, Finset.mem_Icc, max_le_iff, le_min_iff] at hc hnot
    rcases lt_or_ge n c with hnc | hcn
    · simp [Nat.choose_eq_zero_of_lt hnc]
    · have hlt : n < V - c := by
        rcases le_total n V with hnv | hvn
        · rw [min_eq_left hnv] at hnot
          by_contra! hle
          exact hnot ⟨⟨hc.1, by omega⟩, ⟨hcn, hc.2⟩⟩
        · rw [min_eq_right hvn, Nat.sub_self] at hnot
          exact False.elim (hnot ⟨⟨hc.1, Nat.zero_le c⟩, ⟨hcn, hc.2⟩⟩)
      simp [Nat.choose_eq_zero_of_lt hlt]

/-! ### 4. Blum–Langford PAC-MDL General and Realizable Theorems -/

private lemma measurable_blumCount {X Desc : Type*} [MeasurableSpace X] {n K : ℕ}
    (dec : (Fin (2 * n) → X) → Desc → (Fin (2 * n) → Fin K))
    (hdec_meas : ∀ σ, Measurable fun x2n ↦ dec x2n σ) (σ : Desc) :
    Measurable (fun z2n : Fin (2 * n) → X × Fin K ↦
      firstHalfTrueCount n (blumErrVec dec z2n σ) 1) ∧
    Measurable (fun z2n : Fin (2 * n) → X × Fin K ↦
      secondHalfTrueCount n (blumErrVec dec z2n σ) 1) := by
  have hm_err : Measurable (fun z2n : Fin (2 * n) → X × Fin K ↦ blumErrVec dec z2n σ) := by
    rw [measurable_pi_iff]
    intro k
    have h1 : Measurable fun z2n : Fin (2 * n) → X × Fin K ↦ (z2n k).2 :=
      measurable_snd.comp (measurable_pi_apply k)
    have h2 : Measurable fun z2n : Fin (2 * n) → X × Fin K ↦
        dec (fun j ↦ (z2n j).1) σ k :=
      (measurable_pi_apply k).comp ((hdec_meas σ).comp
        (measurable_pi_iff.mpr fun j ↦ measurable_fst.comp (measurable_pi_apply j)))
    exact (measurable_of_countable (fun p : Fin K × Fin K ↦ decide (p.1 ≠ p.2))).comp
      (h1.prodMk h2)
  exact ⟨(measurable_of_countable (fun e : Fin (2 * n) → Bool ↦
      firstHalfTrueCount n e 1)).comp hm_err,
    (measurable_of_countable (fun e : Fin (2 * n) → Bool ↦
      secondHalfTrueCount n e 1)).comp hm_err⟩

private lemma count_perm_real_le_blum_bad {X Desc : Type*} [MeasurableSpace X] {n K : ℕ}
    (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    (dec : (Fin (2 * n) → X) → Desc → (Fin (2 * n) → Fin K))
    (hdec_meas : ∀ σ, Measurable fun x2n ↦ dec x2n σ)
    (hdec_equiv : ∀ (τ : Equiv.Perm (Fin (2 * n))) (x2n : Fin (2 * n) → X) (σ : Desc),
      dec (permuteVec τ x2n) σ = permuteVec τ (dec x2n σ))
    (σ : Desc) (d : ℝ) (hd : 0 ≤ d) :
    ((sampleMeasure μ n).prod (sampleMeasure μ n)).real
      {ss' | blumBMax n (blumTrainErrCount dec ss'.1 ss'.2 σ) d <
        blumTestErrCount dec ss'.1 ss'.2 σ} ≤ d := by
  let P := (sampleMeasure μ n).prod (sampleMeasure μ n)
  let μ2n : Measure (Fin (2 * n) → X × Fin K) := Measure.pi fun _ : Fin (2 * n) ↦ μ
  let Bad2n : Set (Fin (2 * n) → X × Fin K) := {z2n |
    blumBMax n (firstHalfTrueCount n (blumErrVec dec z2n σ) 1) d <
      secondHalfTrueCount n (blumErrVec dec z2n σ) 1}
  have hm_cnt := measurable_blumCount dec hdec_meas σ
  have hm_B2n : MeasurableSet Bad2n := by
    have hB2n_eq : Bad2n = (fun z2n : Fin (2 * n) → X × Fin K ↦
        (firstHalfTrueCount n (blumErrVec dec z2n σ) 1,
          secondHalfTrueCount n (blumErrVec dec z2n σ) 1)) ⁻¹'
        {p : ℕ × ℕ | blumBMax n p.1 d < p.2} := rfl
    rw [hB2n_eq]
    exact MeasurableSet.of_discrete.preimage (hm_cnt.1.prodMk hm_cnt.2)
  have hpre : {ss' : (Fin n → X × Fin K) × (Fin n → X × Fin K) |
      blumBMax n (blumTrainErrCount dec ss'.1 ss'.2 σ) d <
        blumTestErrCount dec ss'.1 ss'.2 σ} =
      (fun ss' ↦ concatVec ss'.1 ss'.2) ⁻¹' Bad2n := by
    ext ss'
    simp only [mem_ofPred_eq, Set.mem_preimage, Bad2n,
      blumTrainErrCount_eq_firstHalfTrueCount, blumTestErrCount_eq_secondHalfTrueCount]
  have hmap_P : P.map (fun ss' ↦ concatVec ss'.1 ss'.2) = μ2n := by
    simpa [P, sampleMeasure_def] using map_concatVec_prod_pi μ (n := n)
  have hP_eq : P.real {ss' | blumBMax n (blumTrainErrCount dec ss'.1 ss'.2 σ) d <
      blumTestErrCount dec ss'.1 ss'.2 σ} = μ2n.real Bad2n := by
    rw [hpre, Measure.real, ← Measure.map_apply measurable_concatVec hm_B2n, hmap_P]; rfl
  rw [hP_eq]
  have hperm_eq : ∀ τ : Equiv.Perm (Fin (2 * n)),
      μ2n.real Bad2n = μ2n.real (permuteVec τ ⁻¹' Bad2n) := fun τ ↦ by
    rw [Measure.real, Measure.real, ← Measure.map_apply (measurable_permuteVec τ) hm_B2n,
      map_permuteVec_pi_const μ τ]
  let avgFn : (Fin (2 * n) → X × Fin K) → ℝ := fun z2n ↦
    (Fintype.card (Equiv.Perm (Fin (2 * n))) : ℝ)⁻¹ *
      ∑ τ : Equiv.Perm (Fin (2 * n)), (if permuteVec τ z2n ∈ Bad2n then (1 : ℝ) else 0)
  have havg_meas : Measurable avgFn := measurable_const.mul
    (Finset.measurable_sum _ fun τ _ ↦ Measurable.ite (hm_B2n.preimage (measurable_permuteVec τ))
      measurable_const measurable_const)
  have havg_int : Integrable avgFn μ2n := Integrable.of_bound havg_meas.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun z2n ↦ by
      have hnn : 0 ≤ avgFn z2n := by
        dsimp [avgFn]; positivity
      have hle : avgFn z2n ≤ 1 := by
        dsimp [avgFn]
        have hs : (∑ τ : Equiv.Perm (Fin (2 * n)),
            (if permuteVec τ z2n ∈ Bad2n then (1 : ℝ) else 0)) ≤
            ∑ _τ : Equiv.Perm (Fin (2 * n)), (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hs
        exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq
          (inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      rw [Real.norm_of_nonneg hnn]; exact hle)
  have hint_eq : μ2n.real Bad2n = ∫ z2n, avgFn z2n ∂μ2n := by
    have hterm : ∀ τ : Equiv.Perm (Fin (2 * n)),
        μ2n.real (permuteVec τ ⁻¹' Bad2n) =
          ∫ z2n, (if permuteVec τ z2n ∈ Bad2n then (1 : ℝ) else 0) ∂μ2n := fun τ ↦ by
      rw [← integral_indicator_one (hm_B2n.preimage (measurable_permuteVec τ))]
      exact integral_congr_ae (Filter.Eventually.of_forall fun z2n ↦ by
        by_cases h : permuteVec τ z2n ∈ Bad2n <;> simp [h])
    have hint_term : ∀ τ : Equiv.Perm (Fin (2 * n)),
        Integrable (fun z2n ↦ if permuteVec τ z2n ∈ Bad2n then (1 : ℝ) else 0) μ2n :=
      fun τ ↦ Integrable.of_bound ((Measurable.ite (hm_B2n.preimage (measurable_permuteVec τ))
        measurable_const measurable_const).aestronglyMeasurable) 1
        (Filter.Eventually.of_forall fun z2n ↦ by
          rw [Real.norm_eq_abs]; split_ifs <;> norm_num)
    calc μ2n.real Bad2n
        = (Fintype.card (Equiv.Perm (Fin (2 * n))) : ℝ)⁻¹ *
            ∑ τ : Equiv.Perm (Fin (2 * n)), μ2n.real Bad2n := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
                inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]
      _ = (Fintype.card (Equiv.Perm (Fin (2 * n))) : ℝ)⁻¹ *
            ∑ τ : Equiv.Perm (Fin (2 * n)), μ2n.real (permuteVec τ ⁻¹' Bad2n) := by
              congr 1; exact Finset.sum_congr rfl fun τ _ ↦ hperm_eq τ
      _ = (Fintype.card (Equiv.Perm (Fin (2 * n))) : ℝ)⁻¹ *
            ∫ z2n, ∑ τ : Equiv.Perm (Fin (2 * n)),
              (if permuteVec τ z2n ∈ Bad2n then (1 : ℝ) else 0) ∂μ2n := by
              simp_rw [hterm]
              rw [integral_finsetSum Finset.univ fun τ _ ↦ hint_term τ]
      _ = ∫ z2n, avgFn z2n ∂μ2n := by
              rw [← integral_const_mul]
  have hpt : ∀ z2n : Fin (2 * n) → X × Fin K, avgFn z2n ≤ d := fun z2n ↦ by
    let e := blumErrVec dec z2n σ
    let V := #{k : Fin (2 * n) | e k = true}
    have hV_le : V ≤ 2 * n :=
      (Finset.card_filter_le Finset.univ _).trans_eq (Fintype.card_fin (2 * n))
    have hrewrite : ∀ τ : Equiv.Perm (Fin (2 * n)),
        (permuteVec τ z2n ∈ Bad2n) ↔
          (blumBMax n (firstHalfTrueCount n e τ) d < secondHalfTrueCount n e τ) := fun τ ↦ by
      have hf1 : firstHalfTrueCount n (blumErrVec dec (permuteVec τ z2n) σ) 1 =
          firstHalfTrueCount n e τ := by
        rw [blumErrVec_permuteVec dec hdec_equiv τ z2n σ]
        simp [firstHalfTrueCount_def, permuteVec_apply, e]
      have hf2 : secondHalfTrueCount n (blumErrVec dec (permuteVec τ z2n) σ) 1 =
          secondHalfTrueCount n e τ := by
        rw [blumErrVec_permuteVec dec hdec_equiv τ z2n σ]
        simp [secondHalfTrueCount_def, permuteVec_apply, e]
      simp only [Bad2n, mem_ofPred_eq, hf1, hf2]
    let S_bad : Finset ℕ := (Finset.Icc 0 (min n V)).filter
      (fun b ↦ blumBucket n (V - b) b < d)
    rcases S_bad.eq_empty_or_nonempty with hemp | hne
    · have hzero : ∀ τ : Equiv.Perm (Fin (2 * n)), permuteVec τ z2n ∉ Bad2n := fun τ hτ ↦ by
        rw [hrewrite] at hτ
        have hadd := firstHalf_add_secondHalf_count n e τ
        have hb_le_n : secondHalfTrueCount n e τ ≤ n := by
          rw [secondHalfTrueCount_def]
          exact (Finset.card_filter_le Finset.univ _).trans_eq (Fintype.card_fin n)
        have hb_le_V : secondHalfTrueCount n e τ ≤ V := by omega
        have ha_eq : firstHalfTrueCount n e τ = V - secondHalfTrueCount n e τ := by omega
        rw [ha_eq] at hτ
        have hlt := blumBucket_lt_of_blumBMax_lt hb_le_n hτ
        have hmem : secondHalfTrueCount n e τ ∈ S_bad := by
          simp only [S_bad, Finset.mem_filter, Finset.mem_Icc, Nat.zero_le, le_min_iff, true_and]
          exact ⟨⟨hb_le_n, hb_le_V⟩, hlt⟩
        rw [hemp] at hmem; simp at hmem
      have hsum0 : ∑ τ : Equiv.Perm (Fin (2 * n)),
          (if permuteVec τ z2n ∈ Bad2n then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun τ _ ↦ by simp [hzero τ]
      dsimp [avgFn]; rw [hsum0, mul_zero]; exact hd
    · let b₀ := S_bad.min' hne
      have hb₀_mem : b₀ ∈ S_bad := Finset.min'_mem S_bad hne
      have hb₀_prop := Finset.mem_filter.mp hb₀_mem
      have hb₀_le_V : b₀ ≤ V := le_trans (Finset.mem_Icc.mp hb₀_prop.1).2 (min_le_right n V)
      have hb₀_lt : blumBucket n (V - b₀) b₀ < d := hb₀_prop.2
      have hperm_le : ∀ τ : Equiv.Perm (Fin (2 * n)),
          (if permuteVec τ z2n ∈ Bad2n then (1 : ℝ) else 0) ≤
            (if b₀ ≤ secondHalfTrueCount n e τ then (1 : ℝ) else 0) := fun τ ↦ by
        by_cases hτ : permuteVec τ z2n ∈ Bad2n
        · have hτ' := (hrewrite τ).mp hτ
          have hadd := firstHalf_add_secondHalf_count n e τ
          have hb_le_n : secondHalfTrueCount n e τ ≤ n := by
            rw [secondHalfTrueCount_def]
            exact (Finset.card_filter_le Finset.univ _).trans_eq (Fintype.card_fin n)
          have hb_le_V : secondHalfTrueCount n e τ ≤ V := by omega
          have ha_eq : firstHalfTrueCount n e τ = V - secondHalfTrueCount n e τ := by omega
          rw [ha_eq] at hτ'
          have hlt := blumBucket_lt_of_blumBMax_lt hb_le_n hτ'
          have hmem : secondHalfTrueCount n e τ ∈ S_bad := by
            simp only [S_bad, Finset.mem_filter, Finset.mem_Icc, Nat.zero_le, le_min_iff, true_and]
            exact ⟨⟨hb_le_n, hb_le_V⟩, hlt⟩
          have hle_b₀ : b₀ ≤ secondHalfTrueCount n e τ := Finset.min'_le S_bad _ hmem
          simp [hτ, hle_b₀]
        · simp only [hτ, ↓reduceIte]; split_ifs <;> norm_num
      have havg_le : avgFn z2n ≤ blumBucket n (V - b₀) b₀ := by
        dsimp [avgFn]
        rw [← permAvg_secondHalf_ge_eq_blumBucket n b₀ e hb₀_le_V]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun τ _ ↦ hperm_le τ) (by positivity)
      exact havg_le.trans hb₀_lt.le
  rw [hint_eq]
  exact (integral_mono havg_int (integrable_const d) hpt).trans_eq (by simp)

/-- **Blum–Langford PAC-MDL Bound** (`\citep[Theorem~6]{blum2003pac}`,
`\label{sec:blum}` in `main.tex`, lines 479–491):
for any probability distribution `μ`, countable description alphabet `Σ` with sub-probability prior
`q`, permutation-equivariant transductive decoder `dec`, sample size `n > 0`, and confidence
parameter `δ > 0`, with probability at least `1 - δ` over `(S, S') ~ μ^{⊗ n} × μ^{⊗ n}`, every
description `σ` satisfies `n * blumTestRisk dec S S' σ ≤ blumBMax n (blumTrainErrCount dec S S' σ)
(q σ * δ)`. -/
theorem blum_langford_pac_mdl {X Desc : Type*} [MeasurableSpace X] [Countable Desc] {n K : ℕ}
    (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    (q : Desc → ℝ) (hq_nn : ∀ σ, 0 ≤ q σ) (hq_sum : Summable q) (hq_le : ∑' σ, q σ ≤ 1)
    (dec : (Fin (2 * n) → X) → Desc → (Fin (2 * n) → Fin K))
    (hdec_meas : ∀ σ, Measurable fun x2n ↦ dec x2n σ)
    (hdec_equiv : ∀ (τ : Equiv.Perm (Fin (2 * n))) (x2n : Fin (2 * n) → X) (σ : Desc),
      dec (permuteVec τ x2n) σ = permuteVec τ (dec x2n σ))
    (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ ((sampleMeasure μ n).prod (sampleMeasure μ n)).real
      {ss' | ∀ σ : Desc, (n : ℝ) * blumTestRisk dec ss'.1 ss'.2 σ ≤
        (blumBMax n (blumTrainErrCount dec ss'.1 ss'.2 σ) (q σ * δ) : ℝ)} := by
  let P := (sampleMeasure μ n).prod (sampleMeasure μ n)
  rcases le_or_gt 1 δ with hδ1 | _
  · exact (sub_nonpos.mpr hδ1).trans measureReal_nonneg
  · let Bad : Desc → Set ((Fin n → X × Fin K) × (Fin n → X × Fin K)) := fun σ ↦
      {ss' | blumBMax n (blumTrainErrCount dec ss'.1 ss'.2 σ) (q σ * δ) <
        blumTestErrCount dec ss'.1 ss'.2 σ}
    have hBad_meas : ∀ σ : Desc, MeasurableSet (Bad σ) := fun σ ↦ by
      have hm_cnt := measurable_blumCount dec hdec_meas σ
      have h1 : (fun ss' : (Fin n → X × Fin K) × (Fin n → X × Fin K) ↦
            blumTrainErrCount dec ss'.1 ss'.2 σ) =
          (fun z2n ↦ firstHalfTrueCount n (blumErrVec dec z2n σ) 1) ∘
            (fun ss' ↦ concatVec ss'.1 ss'.2) :=
        funext fun ss' ↦ blumTrainErrCount_eq_firstHalfTrueCount dec ss'.1 ss'.2 σ
      have h2 : (fun ss' : (Fin n → X × Fin K) × (Fin n → X × Fin K) ↦
            blumTestErrCount dec ss'.1 ss'.2 σ) =
          (fun z2n ↦ secondHalfTrueCount n (blumErrVec dec z2n σ) 1) ∘
            (fun ss' ↦ concatVec ss'.1 ss'.2) :=
        funext fun ss' ↦ blumTestErrCount_eq_secondHalfTrueCount dec ss'.1 ss'.2 σ
      have hm_1 : Measurable fun ss' : (Fin n → X × Fin K) × (Fin n → X × Fin K) ↦
          blumTrainErrCount dec ss'.1 ss'.2 σ :=
        h1 ▸ hm_cnt.1.comp measurable_concatVec
      have hm_2 : Measurable fun ss' : (Fin n → X × Fin K) × (Fin n → X × Fin K) ↦
          blumTestErrCount dec ss'.1 ss'.2 σ :=
        h2 ▸ hm_cnt.2.comp measurable_concatVec
      have hBad_eq : Bad σ = (fun ss' : (Fin n → X × Fin K) × (Fin n → X × Fin K) ↦
          (blumTrainErrCount dec ss'.1 ss'.2 σ, blumTestErrCount dec ss'.1 ss'.2 σ)) ⁻¹'
          {p : ℕ × ℕ | blumBMax n p.1 (q σ * δ) < p.2} := rfl
      rw [hBad_eq]
      exact MeasurableSet.of_discrete.preimage (hm_1.prodMk hm_2)
    have hP_bad : ∀ σ : Desc, P (Bad σ) ≤ ENNReal.ofReal (q σ * δ) := fun σ ↦ by
      have hreal := count_perm_real_le_blum_bad μ dec hdec_meas hdec_equiv σ (q σ * δ)
        (mul_nonneg (hq_nn σ) hδ.le)
      rw [← ENNReal.ofReal_toReal (measure_ne_top P (Bad σ))]
      exact ENNReal.ofReal_le_ofReal hreal
    have hunion : P (⋃ σ : Desc, Bad σ) ≤ ENNReal.ofReal δ := by
      calc P (⋃ σ : Desc, Bad σ)
          ≤ ∑' σ : Desc, P (Bad σ) := measure_iUnion_le Bad
        _ ≤ ∑' σ : Desc, ENNReal.ofReal (q σ * δ) := tsum_le_tsum hP_bad
        _ = ENNReal.ofReal (∑' σ : Desc, q σ * δ) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun σ ↦ mul_nonneg (hq_nn σ) hδ.le)
              (hq_sum.mul_right δ)).symm
        _ = ENNReal.ofReal ((∑' σ : Desc, q σ) * δ) := by rw [tsum_mul_right]
        _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left hδ.le hq_le)
    have hP_union_real : P.real (⋃ σ : Desc, Bad σ) ≤ δ :=
      ENNReal.toReal_le_of_le_ofReal hδ.le hunion
    have hcompl : 1 - δ ≤ P.real (⋃ σ : Desc, Bad σ)ᶜ := by
      rw [probReal_compl_eq_one_sub (MeasurableSet.iUnion hBad_meas)]; linarith
    refine hcompl.trans (measureReal_mono fun ss' hss' ↦ ?_)
    intro σ
    rw [mem_compl_iff, mem_iUnion] at hss'
    push Not at hss'
    have hle : blumTestErrCount dec ss'.1 ss'.2 σ ≤
        blumBMax n (blumTrainErrCount dec ss'.1 ss'.2 σ) (q σ * δ) :=
      not_lt.mp (hss' σ)
    rw [mul_blumTestRisk_eq hn]
    exact_mod_cast hle

/-- **Blum–Langford Realizable PAC-MDL Bound** (`\citep[Corollary~3]{blum2003pac}`,
`\label{sec:blum}` in `main.tex`, lines 493–496):
in the realizable case ($\hat{\mathcal{L}}(\sigma, S, S') = 0$), under Kraft's inequality
$\sum_{\sigma} 2^{-|\sigma|} \le 1$, for every `n > 0` and `δ > 0`, with probability strictly
greater than `1 - δ`, every description `σ` satisfies either `0 < blumEmpRisk dec S S' σ` or
`blumTestRisk dec S S' σ ≤ (|σ| + log₂(1 / δ)) / n`. -/
theorem blum_langford_pac_mdl_realizable {X Desc : Type*} [MeasurableSpace X] [Countable Desc]
    {n K : ℕ} (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    (len : Desc → ℕ)
    (hkraft_sum : Summable (fun σ : Desc ↦ (2 : ℝ) ^ (-(len σ : ℝ))))
    (hkraft_le : ∑' σ : Desc, (2 : ℝ) ^ (-(len σ : ℝ)) ≤ 1)
    (dec : (Fin (2 * n) → X) → Desc → (Fin (2 * n) → Fin K))
    (hdec_meas : ∀ σ, Measurable fun x2n ↦ dec x2n σ)
    (hdec_equiv : ∀ (τ : Equiv.Perm (Fin (2 * n))) (x2n : Fin (2 * n) → X) (σ : Desc),
      dec (permuteVec τ x2n) σ = permuteVec τ (dec x2n σ))
    (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ < ((sampleMeasure μ n).prod (sampleMeasure μ n)).real
      {ss' | ∀ σ : Desc, 0 < blumEmpRisk dec ss'.1 ss'.2 σ ∨
        blumTestRisk dec ss'.1 ss'.2 σ ≤ ((len σ : ℝ) + Real.logb 2 (1 / δ)) / (n : ℝ)} := by
  let P := (sampleMeasure μ n).prod (sampleMeasure μ n)
  rcases lt_or_ge 1 δ with hδ_gt1 | hδ_le1
  · exact (sub_neg.mpr hδ_gt1).trans_le measureReal_nonneg
  · rcases isEmpty_or_nonempty Desc with hEmpty | ⟨⟨σ₀⟩⟩
    · have huniv : {ss' : (Fin n → X × Fin K) × (Fin n → X × Fin K) |
          ∀ σ : Desc, 0 < blumEmpRisk dec ss'.1 ss'.2 σ ∨
            blumTestRisk dec ss'.1 ss'.2 σ ≤ ((len σ : ℝ) + Real.logb 2 (1 / δ)) / (n : ℝ)} =
          Set.univ := by ext ss'; simp
      rw [huniv, probReal_univ]; linarith
    · let q : Desc → ℝ := fun σ ↦ (2 : ℝ) ^ (-(len σ : ℝ))
      have hq_pos : ∀ σ, 0 < q σ := fun σ ↦ Real.rpow_pos_of_pos two_pos _
      let Bad : Desc → Set ((Fin n → X × Fin K) × (Fin n → X × Fin K)) := fun σ ↦
        {ss' | blumTrainErrCount dec ss'.1 ss'.2 σ = 0 ∧
          (len σ : ℝ) + Real.logb 2 (1 / δ) < (blumTestErrCount dec ss'.1 ss'.2 σ : ℝ)}
      have hBad_meas : ∀ σ : Desc, MeasurableSet (Bad σ) := fun σ ↦ by
        have hm_cnt := measurable_blumCount dec hdec_meas σ
        have h1 : (fun ss' : (Fin n → X × Fin K) × (Fin n → X × Fin K) ↦
              blumTrainErrCount dec ss'.1 ss'.2 σ) =
            (fun z2n ↦ firstHalfTrueCount n (blumErrVec dec z2n σ) 1) ∘
              (fun ss' ↦ concatVec ss'.1 ss'.2) :=
          funext fun ss' ↦ blumTrainErrCount_eq_firstHalfTrueCount dec ss'.1 ss'.2 σ
        have h2 : (fun ss' : (Fin n → X × Fin K) × (Fin n → X × Fin K) ↦
              blumTestErrCount dec ss'.1 ss'.2 σ) =
            (fun z2n ↦ secondHalfTrueCount n (blumErrVec dec z2n σ) 1) ∘
              (fun ss' ↦ concatVec ss'.1 ss'.2) :=
          funext fun ss' ↦ blumTestErrCount_eq_secondHalfTrueCount dec ss'.1 ss'.2 σ
        have hm_1 : Measurable fun ss' : (Fin n → X × Fin K) × (Fin n → X × Fin K) ↦
            blumTrainErrCount dec ss'.1 ss'.2 σ :=
          h1 ▸ hm_cnt.1.comp measurable_concatVec
        have hm_2 : Measurable fun ss' : (Fin n → X × Fin K) × (Fin n → X × Fin K) ↦
            blumTestErrCount dec ss'.1 ss'.2 σ :=
          h2 ▸ hm_cnt.2.comp measurable_concatVec
        have hBad_eq : Bad σ = (fun ss' : (Fin n → X × Fin K) × (Fin n → X × Fin K) ↦
            (blumTrainErrCount dec ss'.1 ss'.2 σ, blumTestErrCount dec ss'.1 ss'.2 σ)) ⁻¹'
            {p : ℕ × ℕ | p.1 = 0 ∧ (len σ : ℝ) + Real.logb 2 (1 / δ) < (p.2 : ℝ)} := rfl
        rw [hBad_eq]
        exact MeasurableSet.of_discrete.preimage (hm_1.prodMk hm_2)
      let μ2n : Measure (Fin (2 * n) → X × Fin K) := Measure.pi fun _ : Fin (2 * n) ↦ μ
      have hP_strict : ∀ σ : Desc, P.real (Bad σ) < q σ * δ := fun σ ↦ by
        let bMin := Nat.floor ((len σ : ℝ) + Real.logb 2 (1 / δ)) + 1
        have hlog_nn : 0 ≤ Real.logb 2 (1 / δ) :=
          Real.logb_nonneg one_lt_two ((one_le_div hδ).mpr hδ_le1)
        have harg_nn : 0 ≤ (len σ : ℝ) + Real.logb 2 (1 / δ) :=
          add_nonneg (Nat.cast_nonneg _) hlog_nn
        have hbMin_gt : (len σ : ℝ) + Real.logb 2 (1 / δ) < (bMin : ℝ) := by
          simpa [bMin] using Nat.lt_floor_add_one ((len σ : ℝ) + Real.logb 2 (1 / δ))
        have hpow_lt : (2 : ℝ)⁻¹ ^ bMin < q σ * δ := by
          have htwo_pow : (2 : ℝ) ^ (-(bMin : ℝ)) < (2 : ℝ) ^ (-((len σ : ℝ) +
              Real.logb 2 (1 / δ))) :=
            Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
          have hrhs_eq : (2 : ℝ) ^ (-((len σ : ℝ) + Real.logb 2 (1 / δ))) = q σ * δ := by
            rw [neg_add, Real.rpow_add two_pos,
              Real.rpow_neg two_pos.le (Real.logb 2 (1 / δ)),
              Real.rpow_logb two_pos (by norm_num : (2 : ℝ) ≠ 1) (one_div_pos.mpr hδ),
              one_div, inv_inv]
          have hlhs_eq : (2 : ℝ)⁻¹ ^ bMin = (2 : ℝ) ^ (-(bMin : ℝ)) := by
            rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, inv_pow]
          exact hlhs_eq.symm ▸ hrhs_eq ▸ htwo_pow
        let Bad2n : Set (Fin (2 * n) → X × Fin K) := {z2n |
          firstHalfTrueCount n (blumErrVec dec z2n σ) 1 = 0 ∧
            (len σ : ℝ) + Real.logb 2 (1 / δ) <
              (secondHalfTrueCount n (blumErrVec dec z2n σ) 1 : ℝ)}
        have hm_cnt := measurable_blumCount dec hdec_meas σ
        have hm_B2n : MeasurableSet Bad2n := by
          have hB2n_eq : Bad2n = (fun z2n : Fin (2 * n) → X × Fin K ↦
              (firstHalfTrueCount n (blumErrVec dec z2n σ) 1,
                secondHalfTrueCount n (blumErrVec dec z2n σ) 1)) ⁻¹'
              {p : ℕ × ℕ | p.1 = 0 ∧ (len σ : ℝ) + Real.logb 2 (1 / δ) < (p.2 : ℝ)} := rfl
          rw [hB2n_eq]
          exact MeasurableSet.of_discrete.preimage (hm_cnt.1.prodMk hm_cnt.2)
        have hpre : Bad σ = (fun ss' ↦ concatVec ss'.1 ss'.2) ⁻¹' Bad2n := by
          ext ss'
          simp only [Bad, Bad2n, mem_ofPred_eq, Set.mem_preimage,
            blumTrainErrCount_eq_firstHalfTrueCount, blumTestErrCount_eq_secondHalfTrueCount]
        have hmap_P : P.map (fun ss' ↦ concatVec ss'.1 ss'.2) = μ2n := by
          simpa [P, sampleMeasure_def] using map_concatVec_prod_pi μ (n := n)
        have hP_eq : P.real (Bad σ) = μ2n.real Bad2n := by
          rw [hpre, Measure.real, ← Measure.map_apply measurable_concatVec hm_B2n, hmap_P]; rfl
        have hperm_eq : ∀ τ : Equiv.Perm (Fin (2 * n)),
            μ2n.real Bad2n = μ2n.real (permuteVec τ ⁻¹' Bad2n) := fun τ ↦ by
          rw [Measure.real, Measure.real, ← Measure.map_apply (measurable_permuteVec τ) hm_B2n,
            map_permuteVec_pi_const μ τ]
        let avgFn : (Fin (2 * n) → X × Fin K) → ℝ := fun z2n ↦
          (Fintype.card (Equiv.Perm (Fin (2 * n))) : ℝ)⁻¹ *
            ∑ τ : Equiv.Perm (Fin (2 * n)), (if permuteVec τ z2n ∈ Bad2n then (1 : ℝ) else 0)
        have havg_meas : Measurable avgFn := measurable_const.mul
          (Finset.measurable_sum _ fun τ _ ↦ Measurable.ite
            (hm_B2n.preimage (measurable_permuteVec τ)) measurable_const measurable_const)
        have havg_int : Integrable avgFn μ2n := Integrable.of_bound havg_meas.aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun z2n ↦ by
            have hnn : 0 ≤ avgFn z2n := by dsimp [avgFn]; positivity
            have hle : avgFn z2n ≤ 1 := by
              dsimp [avgFn]
              have hs : (∑ τ : Equiv.Perm (Fin (2 * n)),
                  (if permuteVec τ z2n ∈ Bad2n then (1 : ℝ) else 0)) ≤
                  ∑ _τ : Equiv.Perm (Fin (2 * n)), (1 : ℝ) :=
                Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hs
              exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq
                (inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
            rw [Real.norm_of_nonneg hnn]; exact hle)
        have hint_eq : μ2n.real Bad2n = ∫ z2n, avgFn z2n ∂μ2n := by
          have hterm : ∀ τ : Equiv.Perm (Fin (2 * n)),
              μ2n.real (permuteVec τ ⁻¹' Bad2n) =
                ∫ z2n, (if permuteVec τ z2n ∈ Bad2n then (1 : ℝ) else 0) ∂μ2n := fun τ ↦ by
            rw [← integral_indicator_one (hm_B2n.preimage (measurable_permuteVec τ))]
            exact integral_congr_ae (Filter.Eventually.of_forall fun z2n ↦ by
              by_cases h : permuteVec τ z2n ∈ Bad2n <;> simp [h])
          have hint_term : ∀ τ : Equiv.Perm (Fin (2 * n)),
              Integrable (fun z2n ↦ if permuteVec τ z2n ∈ Bad2n then (1 : ℝ) else 0) μ2n :=
            fun τ ↦ Integrable.of_bound ((Measurable.ite (hm_B2n.preimage (measurable_permuteVec τ))
              measurable_const measurable_const).aestronglyMeasurable) 1
              (Filter.Eventually.of_forall fun z2n ↦ by
                rw [Real.norm_eq_abs]; split_ifs <;> norm_num)
          calc μ2n.real Bad2n
              = (Fintype.card (Equiv.Perm (Fin (2 * n))) : ℝ)⁻¹ *
                  ∑ τ : Equiv.Perm (Fin (2 * n)), μ2n.real Bad2n := by
                    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
                      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]
            _ = (Fintype.card (Equiv.Perm (Fin (2 * n))) : ℝ)⁻¹ *
                  ∑ τ : Equiv.Perm (Fin (2 * n)), μ2n.real (permuteVec τ ⁻¹' Bad2n) := by
                    congr 1; exact Finset.sum_congr rfl fun τ _ ↦ hperm_eq τ
            _ = (Fintype.card (Equiv.Perm (Fin (2 * n))) : ℝ)⁻¹ *
                  ∫ z2n, ∑ τ : Equiv.Perm (Fin (2 * n)),
                    (if permuteVec τ z2n ∈ Bad2n then (1 : ℝ) else 0) ∂μ2n := by
                    simp_rw [hterm]
                    rw [integral_finsetSum Finset.univ fun τ _ ↦ hint_term τ]
            _ = ∫ z2n, avgFn z2n ∂μ2n := by
                    rw [← integral_const_mul]
        have hpt : ∀ z2n : Fin (2 * n) → X × Fin K, avgFn z2n ≤ (2 : ℝ)⁻¹ ^ bMin := fun z2n ↦ by
          let e := blumErrVec dec z2n σ
          let V := #{k : Fin (2 * n) | e k = true}
          have hrewrite : ∀ τ : Equiv.Perm (Fin (2 * n)),
              (permuteVec τ z2n ∈ Bad2n) ↔
                (firstHalfTrueCount n e τ = 0 ∧
                  (len σ : ℝ) + Real.logb 2 (1 / δ) < (secondHalfTrueCount n e τ : ℝ)) :=
            fun τ ↦ by
              have hf1 : firstHalfTrueCount n (blumErrVec dec (permuteVec τ z2n) σ) 1 =
                  firstHalfTrueCount n e τ := by
                rw [blumErrVec_permuteVec dec hdec_equiv τ z2n σ]
                simp [firstHalfTrueCount_def, permuteVec_apply, e]
              have hf2 : secondHalfTrueCount n (blumErrVec dec (permuteVec τ z2n) σ) 1 =
                  secondHalfTrueCount n e τ := by
                rw [blumErrVec_permuteVec dec hdec_equiv τ z2n σ]
                simp [secondHalfTrueCount_def, permuteVec_apply, e]
              simp only [Bad2n, mem_ofPred_eq, hf1, hf2]
          by_cases hV_ge : bMin ≤ V
          · have hperm_le : ∀ τ : Equiv.Perm (Fin (2 * n)),
                (if permuteVec τ z2n ∈ Bad2n then (1 : ℝ) else 0) ≤
                  (if V ≤ secondHalfTrueCount n e τ then (1 : ℝ) else 0) := fun τ ↦ by
              by_cases hτ : permuteVec τ z2n ∈ Bad2n
              · have hτ' := (hrewrite τ).mp hτ
                have hadd := firstHalf_add_secondHalf_count n e τ
                have hV_eq : secondHalfTrueCount n e τ = V := by omega
                simp [hτ, hV_eq]
              · simp only [hτ, ↓reduceIte]; split_ifs <;> norm_num
            have havg_le : avgFn z2n ≤ blumBucket n 0 V := by
              dsimp [avgFn]
              rw [← show blumBucket n (V - V) V = blumBucket n 0 V by simp,
                ← permAvg_secondHalf_ge_eq_blumBucket n V e le_rfl]
              exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun τ _ ↦ hperm_le τ)
                (by positivity)
            have hpow_mono : (2 : ℝ)⁻¹ ^ V ≤ (2 : ℝ)⁻¹ ^ bMin :=
              pow_le_pow_of_le_one (by positivity) (by norm_num) hV_ge
            exact havg_le.trans ((blumBucket_zero_left_le_pow n V).trans hpow_mono)
          · have hzero : ∀ τ : Equiv.Perm (Fin (2 * n)), permuteVec τ z2n ∉ Bad2n := fun τ hτ ↦ by
              rw [hrewrite] at hτ
              have hadd := firstHalf_add_secondHalf_count n e τ
              have hb_lt_nat : bMin ≤ secondHalfTrueCount n e τ := by
                have hlt : (len σ : ℝ) + Real.logb 2 (1 / δ) <
                    (secondHalfTrueCount n e τ : ℝ) := hτ.2
                exact Nat.add_one_le_iff.mpr ((Nat.floor_lt harg_nn).mpr hlt)
              omega
            have hsum0 : ∑ τ : Equiv.Perm (Fin (2 * n)),
                (if permuteVec τ z2n ∈ Bad2n then (1 : ℝ) else 0) = 0 :=
              Finset.sum_eq_zero fun τ _ ↦ by simp [hzero τ]
            dsimp [avgFn]; rw [hsum0, mul_zero]; positivity
        have hle_const : μ2n.real Bad2n ≤ (2 : ℝ)⁻¹ ^ bMin := by
          rw [hint_eq]; exact (integral_mono havg_int (integrable_const _) hpt).trans_eq (by simp)
        exact (hP_eq ▸ hle_const).trans_lt hpow_lt
      let g : Desc → ℝ := fun σ ↦ P.real (Bad σ)
      have hg_nn : ∀ σ, 0 ≤ g σ := fun _ ↦ measureReal_nonneg
      have hqδ_sum : Summable (fun σ ↦ q σ * δ) := hkraft_sum.mul_right δ
      have hg_sum : Summable g :=
        Summable.of_nonneg_of_le hg_nn (fun σ ↦ (hP_strict σ).le) hqδ_sum
      have hstrict_sum : ∑' σ : Desc, g σ < ∑' σ : Desc, q σ * δ := by
        have hdiff_pos : 0 < ∑' σ : Desc, (q σ * δ - g σ) := by
          have hsub_sum : Summable (fun σ ↦ q σ * δ - g σ) := hqδ_sum.sub hg_sum
          exact lt_of_lt_of_le (sub_pos.mpr (hP_strict σ₀))
            (Summable.le_tsum hsub_sum σ₀ fun σ _ ↦ sub_nonneg.mpr (hP_strict σ).le)
        rw [Summable.tsum_sub hqδ_sum hg_sum] at hdiff_pos
        linarith
      have htsum_rhs : ∑' σ : Desc, q σ * δ ≤ δ := by
        rw [tsum_mul_right]
        exact mul_le_of_le_one_left hδ.le hkraft_le
      have hP_lt_tsum : P.real (⋃ σ : Desc, Bad σ) ≤ ∑' σ : Desc, g σ := by
        have h1 : P (⋃ σ : Desc, Bad σ) ≤ ∑' σ : Desc, ENNReal.ofReal (g σ) := by
          refine (measure_iUnion_le Bad).trans (tsum_le_tsum fun σ ↦ ?_)
          dsimp only [g]
          rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top P (Bad σ))]
        rw [← ENNReal.ofReal_tsum_of_nonneg hg_nn hg_sum] at h1
        exact ENNReal.toReal_le_of_le_ofReal (tsum_nonneg hg_nn) h1
      have hP_union_lt : P.real (⋃ σ : Desc, Bad σ) < δ :=
        hP_lt_tsum.trans_lt (hstrict_sum.trans_le htsum_rhs)
      have hcompl_lt : 1 - δ < P.real (⋃ σ : Desc, Bad σ)ᶜ := by
        rw [probReal_compl_eq_one_sub (MeasurableSet.iUnion hBad_meas)]; linarith
      refine hcompl_lt.trans_le (measureReal_mono fun ss' hss' ↦ ?_)
      intro σ
      rw [mem_compl_iff, mem_iUnion] at hss'
      push Not at hss'
      rcases Nat.eq_zero_or_pos (blumTrainErrCount dec ss'.1 ss'.2 σ) with h0 | hpos
      · right
        have hle := not_lt.mp (fun hgt ↦ hss' σ ⟨h0, hgt⟩)
        rw [blumTestRisk, inv_mul_eq_div]
        exact div_le_div_of_nonneg_right hle (Nat.cast_nonneg n)
      · left
        rw [blumEmpRisk]
        exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hn)) (Nat.cast_pos.mpr hpos)

/-- Unconditional non-degenerate joint-hypothesis witness for both `blum_langford_pac_mdl` and
`blum_langford_pac_mdl_realizable`: for any `n ≥ 1`, there exist a feature space `Fin 2`,
countable description space `Fin 2`, probability measure `μ` on `Fin 2 × Fin 2`, code lengths
`len`, sub-probability prior `q`, and permutation-equivariant measurable decoder `dec` satisfying
all hypotheses and conclusions of both bounds for every `δ > 0`. -/
theorem exists_blum_langford_pac_mdl_witness {n : ℕ} (hn : 0 < n) :
    ∃ (μ : Measure (Fin 2 × Fin 2)) (_ : IsProbabilityMeasure μ)
      (len : Fin 2 → ℕ) (q : Fin 2 → ℝ)
      (dec : (Fin (2 * n) → Fin 2) → Fin 2 → (Fin (2 * n) → Fin 2)),
      (∀ σ, 0 ≤ q σ) ∧ Summable q ∧ ∑' σ, q σ ≤ 1 ∧
      Summable (fun σ ↦ (2 : ℝ) ^ (-(len σ : ℝ))) ∧
      ∑' σ, (2 : ℝ) ^ (-(len σ : ℝ)) ≤ 1 ∧
      (∀ σ, Measurable fun x2n ↦ dec x2n σ) ∧
      (∀ (τ : Equiv.Perm (Fin (2 * n))) (x2n : Fin (2 * n) → Fin 2) (σ : Fin 2),
        dec (permuteVec τ x2n) σ = permuteVec τ (dec x2n σ)) ∧
      (∀ {δ : ℝ}, 0 < δ →
        1 - δ ≤ ((sampleMeasure μ n).prod (sampleMeasure μ n)).real
          {ss' | ∀ σ : Fin 2, (n : ℝ) * blumTestRisk dec ss'.1 ss'.2 σ ≤
            (blumBMax n (blumTrainErrCount dec ss'.1 ss'.2 σ) (q σ * δ) : ℝ)} ∧
        1 - δ < ((sampleMeasure μ n).prod (sampleMeasure μ n)).real
          {ss' | ∀ σ : Fin 2, 0 < blumEmpRisk dec ss'.1 ss'.2 σ ∨
            blumTestRisk dec ss'.1 ss'.2 σ ≤
              ((len σ : ℝ) + Real.logb 2 (1 / δ)) / (n : ℝ)}) := by
  let μ : Measure (Fin 2 × Fin 2) :=
    (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2))).map (fun x ↦ (x, x))
  have hμ : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  let len : Fin 2 → ℕ := fun _ ↦ 1
  let q : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  let dec : (Fin (2 * n) → Fin 2) → Fin 2 → (Fin (2 * n) → Fin 2) :=
    fun x2n σ k ↦ if σ = 0 then x2n k else 1 - x2n k
  have hq_nn : ∀ σ, 0 ≤ q σ := fun _ ↦ by positivity
  have hq_sum : Summable q := hasSum_fintype q |>.summable
  have hq_le : ∑' σ, q σ ≤ 1 := by simp [q, tsum_fintype]
  have hkraft_sum : Summable (fun σ : Fin 2 ↦ (2 : ℝ) ^ (-(len σ : ℝ))) :=
    hasSum_fintype _ |>.summable
  have hkraft_le : ∑' σ : Fin 2, (2 : ℝ) ^ (-(len σ : ℝ)) ≤ 1 := by
    simp only [len, Nat.cast_one, tsum_fintype, Fin.sum_univ_two]
    norm_num [Real.rpow_neg_one]
  have hdec_meas : ∀ σ, Measurable fun x2n ↦ dec x2n σ := fun _ ↦ measurable_of_countable _
  have hdec_equiv : ∀ (τ : Equiv.Perm (Fin (2 * n))) (x2n : Fin (2 * n) → Fin 2) (σ : Fin 2),
      dec (permuteVec τ x2n) σ = permuteVec τ (dec x2n σ) := fun τ x2n σ ↦ by
    ext k; simp [dec]
  refine ⟨μ, hμ, len, q, dec, hq_nn, hq_sum, hq_le, hkraft_sum, hkraft_le, hdec_meas,
    hdec_equiv, fun {δ} hδ ↦ ⟨?_, ?_⟩⟩
  · exact blum_langford_pac_mdl μ q hq_nn hq_sum hq_le dec hdec_meas hdec_equiv hn hδ
  · exact blum_langford_pac_mdl_realizable μ len hkraft_sum hkraft_le dec hdec_meas
      hdec_equiv hn hδ

end Papers.arxiv_2402_03254

end
