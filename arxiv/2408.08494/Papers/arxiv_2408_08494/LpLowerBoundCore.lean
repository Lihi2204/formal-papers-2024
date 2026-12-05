module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Li, Honghao Lin, David P. Woodruff,
   "Optimal Sketching for Residual Error Estimation for Matrix and Vector Norms",
   arXiv:2408.08494, https://arxiv.org/abs/2408.08494. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Streaming.Basic
public import Papers.arxiv_2408_08494.GapInfinityOneWay
public import Papers.arxiv_2408_08494.GaussianMixtureTVD
public import Papers.arxiv_2408_08494.Preliminaries
public import TauCeti.Probability.Distributions.Gaussian.Affine

import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# `ℓ_p` Sparse Recovery Space Lower Bound & Smoothing Core (`arXiv:2408.08494`, §4.2)

Formalizes **Theorem 4.9** (`thm_lp_sparse_recovery_bit_lb`, `main.tex:765–771`) of
Li–Lin–Woodruff (`arXiv:2408.08494`) and the shared block-concatenation, Gaussian-smoothing,
row-orthonormalization, and measurability infrastructure used for **Lemma 4.10** and
**Theorem 4.11** in `LpLowerBound.lean`.

## Main definitions

- `Papers.arxiv_2408_08494.LpSparseRecoveryRel`: `(1 + c)`-`ℓ_p` sparse recovery relation.
- `Papers.arxiv_2408_08494.streamVec`, `Papers.arxiv_2408_08494.BoundedStream`: turnstile
  frequency vector and bounded-update stream predicate.

## Main results

- `Papers.arxiv_2408_08494.thm_lp_sparse_recovery_bit_lb` (Theorem 4.9)
-/

open Cslib Cslib.Communication Cslib.Streaming Cslib.Probability Cslib.Probability.PMF
open MeasureTheory ProbabilityTheory Real Matrix TauCeti.Probability
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

public section

namespace Papers.arxiv_2408_08494

/-! ### Core Sparse-Recovery & Turnstile-Stream Definitions -/

/-- `(1 + c)`-`ℓ_p` `k`-sparse recovery relation (`main.tex:740–783`):
`xhat` is `k`-sparse and satisfies `‖x - xhat‖_p^p ≤ (1 + c) ‖x_{-k}‖_p^p`. -/
@[expose] def LpSparseRecoveryRel (n k : ℕ) (p c : ℝ) (x xhat : Fin n → ℝ) : Prop :=
  IsKSparse k xhat ∧ lpNormPow p (x - xhat) ≤ (1 + c) * lpNormPow p (tailVec k x)

/-- Frequency vector accumulated by a turnstile update stream `s : List (Fin n × ℤ)`. -/
@[expose] def streamVec {n : ℕ} (s : List (Fin n × ℤ)) : Fin n → ℝ :=
  fun i ↦ (s.map fun u ↦ if u.1 = i then (u.2 : ℝ) else 0).sum

/-- Coordinatewise sum formula for `streamVec`. -/
theorem streamVec_apply {n : ℕ} (s : List (Fin n × ℤ)) (i : Fin n) :
    streamVec s i = (s.map fun u ↦ if u.1 = i then (u.2 : ℝ) else 0).sum := rfl

/-- Every update in the turnstile stream `s` has magnitude at most `M`. -/
@[expose] def BoundedStream {n : ℕ} (M : ℕ) (s : List (Fin n × ℤ)) : Prop :=
  ∀ u ∈ s, |u.2| ≤ (M : ℤ)

/-- Canonical `n`-item stream inserting the entries of an integer vector `v : Fin n → ℤ`. -/
private def vecToStream {n : ℕ} (v : Fin n → ℤ) : List (Fin n × ℤ) :=
  (List.finRange n).map fun i ↦ (i, v i)

private lemma vecToStream_length {n : ℕ} (v : Fin n → ℤ) :
    (vecToStream v).length = n := by
  simp [vecToStream]

private lemma streamVec_append {n : ℕ} (s₁ s₂ : List (Fin n × ℤ)) (i : Fin n) :
    streamVec (s₁ ++ s₂) i = streamVec s₁ i + streamVec s₂ i := by
  simp [streamVec, List.map_append, List.sum_append]

private lemma streamVec_vecToStream {n : ℕ} (v : Fin n → ℤ) (i : Fin n) :
    streamVec (vecToStream v) i = (v i : ℝ) := by
  unfold streamVec vecToStream
  rw [List.map_map]
  have hlist : ∀ l : List (Fin n), l.Nodup → i ∈ l →
      (l.map fun j : Fin n ↦ if j = i then (v j : ℝ) else 0).sum = (v i : ℝ) := by
    intro l hnd hi
    induction l with
    | nil => cases hi
    | cons a t ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.sum_cons]
      by_cases ha : a = i
      · subst ha
        have hzero : (t.map fun j : Fin n ↦ if j = a then (v j : ℝ) else 0).sum = 0 := by
          refine List.sum_eq_zero fun r hr ↦ ?_
          rw [List.mem_map] at hr; obtain ⟨j, hj, rfl⟩ := hr
          have hne : j ≠ a := fun h ↦ hnd.1 (h ▸ hj)
          simp [hne]
        simp [hzero]
      · simp only [ha, ↓reduceIte, zero_add]
        exact ih hnd.2 ((List.mem_cons.mp hi).resolve_left (Ne.symm ha))
  exact hlist (List.finRange n) (List.nodup_finRange n) (List.mem_finRange i)

private lemma boundedStream_vecToStream_sub {n M : ℕ} {a b : Fin n → ℤ}
    (ha : ∀ i, |a i| ≤ (M : ℤ)) (hb : ∀ i, |b i| ≤ (M : ℤ)) :
    BoundedStream M (vecToStream a ++ vecToStream (-b)) := by
  intro u hu
  rw [List.mem_append] at hu
  rcases hu with hu | hu
  · rw [vecToStream, List.mem_map] at hu; obtain ⟨i, _, rfl⟩ := hu; exact ha i
  · rw [vecToStream, List.mem_map] at hu; obtain ⟨i, _, rfl⟩ := hu
    simpa [Pi.neg_apply, abs_neg] using hb i

/-! ### Block Concatenation and Gap-Infinity Decoding from Sparse Recovery -/

/-- Concatenate `k` blocks of length `q` into a vector of length `n`, zero-padded past `k * q`. -/
def concatBlocks {n k q : ℕ} (a : Fin k → Fin q → ℤ) : Fin n → ℤ :=
  fun i ↦
    if h : i.val < k * q then
      if hq0 : 0 < q then
        a ⟨i.val / q, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩ ⟨i.val % q, Nat.mod_lt _ hq0⟩
      else 0
    else 0

private lemma concatBlocks_index_lt {n k q : ℕ} (hq : k * q ≤ n) (r : Fin k) (j : Fin q) :
    r.val * q + j.val < n := by
  have h1 : (r.val + 1) * q ≤ k * q := Nat.mul_le_mul_right q r.isLt
  have h2 : r.val * q + j.val < (r.val + 1) * q := by nlinarith [j.isLt]
  omega

private lemma concatBlocks_apply {n k q : ℕ} (hq : k * q ≤ n) (a : Fin k → Fin q → ℤ)
    (r : Fin k) (j : Fin q) :
    concatBlocks (n := n) a ⟨r.val * q + j.val, concatBlocks_index_lt hq r j⟩ = a r j := by
  have hq0 : 0 < q := Nat.pos_of_ne_zero fun h ↦ by have := j.isLt; omega
  have hlt : r.val * q + j.val < k * q := by
    have h1 : (r.val + 1) * q ≤ k * q := Nat.mul_le_mul_right q r.isLt
    nlinarith [j.isLt]
  unfold concatBlocks
  simp only [hlt, hq0, ↓reduceDIte]
  have hdiv : (r.val * q + j.val) / q = r.val := by
    rw [mul_comm, Nat.mul_add_div hq0, Nat.div_eq_of_lt j.isLt, add_zero]
  have hmod : (r.val * q + j.val) % q = j.val := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  congr 1 <;> exact Fin.ext (by assumption)

/-- Entrywise magnitude bound preserved by `concatBlocks`. -/
lemma concatBlocks_abs_le {n k q M : ℕ} (a : Fin k → Fin q → ℤ)
    (ha : ∀ r j, |a r j| ≤ (M : ℤ)) (i : Fin n) :
    |concatBlocks (n := n) a i| ≤ (M : ℤ) := by
  unfold concatBlocks
  split_ifs with h1 h2
  · exact ha _ _
  · simp
  · simp

/-- Decode `k` Gap-infinity decisions from a sparse-recovery estimate `xhat : Fin n → ℝ`. -/
noncomputable def decodeGapInfFromRecovery {n : ℕ} (k q s : ℕ) (hq : k * q ≤ n)
    (xhat : Fin n → ℝ) : Fin k → Bool := by
  classical
  exact fun r ↦ decide (∃ j : Fin q, (s : ℝ) / 2 ≤
    |xhat ⟨r.val * q + j.val, concatBlocks_index_lt hq r j⟩|)

/-- Under the unique-hard-coordinate promise across `k` blocks, at most `k` entries of the
concatenated difference vector exceed `1` in magnitude, so `‖x_{-k}‖_p^p ≤ n`. -/
lemma lpNormPow_tailVec_concatBlocks_le {n k q s : ℕ} {p : ℝ} (hp : 0 < p)
    (a b : Fin k → Fin q → ℤ)
    (hvalid : ∀ r : Fin k, GapInfinityZero (a r) (b r) ∨ GapInfinityOneUnique s (a r) (b r)) :
    lpNormPow p (tailVec k (fun i : Fin n ↦
      (concatBlocks (n := n) a i : ℝ) - (concatBlocks (n := n) b i : ℝ))) ≤ (n : ℝ) := by
  classical
  let x : Fin n → ℝ := fun i ↦ (concatBlocks (n := n) a i : ℝ) - (concatBlocks (n := n) b i : ℝ)
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ 1 < |x i|
  have hScard : S.card ≤ k := by
    by_cases hk0 : k = 0
    · have hSempty : S = ∅ := by
        ext i; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_lt]
        simp [x, concatBlocks, hk0]
      simp [hSempty]
    · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
      by_cases hq0 : q = 0
      · have hSempty : S = ∅ := by
          ext i; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_lt]
          simp [x, concatBlocks, hq0]
        simp [hSempty]
      · have hq_pos : 0 < q := Nat.pos_of_ne_zero hq0
        let blockOf : Fin n → Fin k := fun i ↦
          if h : i.val < k * q then ⟨i.val / q, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
          else ⟨0, hk_pos⟩
        have hcard_le : S.card ≤ (Finset.univ : Finset (Fin k)).card := by
          refine Finset.card_le_card_of_injOn blockOf (fun _ _ ↦ Finset.mem_univ _) ?_
          intro i₁ hi₁ i₂ hi₂ heq
          have hgt₁ : 1 < |x i₁| := (Finset.mem_filter.mp hi₁).2
          have hgt₂ : 1 < |x i₂| := (Finset.mem_filter.mp hi₂).2
          have hi₁_lt : i₁.val < k * q := by
            by_contra h; simp [x, concatBlocks, h] at hgt₁; linarith
          have hi₂_lt : i₂.val < k * q := by
            by_contra h; simp [x, concatBlocks, h] at hgt₂; linarith
          have hdiv : i₁.val / q = i₂.val / q := by
            have := congrArg Fin.val heq
            simp only [blockOf, hi₁_lt, hi₂_lt, ↓reduceDIte] at this; exact this
          let r : Fin k := ⟨i₁.val / q, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
          let j₁ : Fin q := ⟨i₁.val % q, Nat.mod_lt _ hq_pos⟩
          let j₂ : Fin q := ⟨i₂.val % q, Nat.mod_lt _ hq_pos⟩
          have hx₁ : |((a r j₁ - b r j₁ : ℤ) : ℝ)| = |x i₁| := by
            dsimp [x, concatBlocks]; simp [hi₁_lt, hq_pos, r, j₁]
          have hx₂ : |((a r j₂ - b r j₂ : ℤ) : ℝ)| = |x i₂| := by
            dsimp [x, concatBlocks]; simp [hi₂_lt, hq_pos, r, j₂, ← hdiv]
          have hj₁_gt : ¬ |a r j₁ - b r j₁| ≤ 1 := by
            intro hle; have hleR : |((a r j₁ - b r j₁ : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast hle
            linarith
          have hj₂_gt : ¬ |a r j₂ - b r j₂| ≤ 1 := by
            intro hle; have hleR : |((a r j₂ - b r j₂ : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast hle
            linarith
          rcases hvalid r with h0 | ⟨j₀, _, hother⟩
          · exact absurd (h0 j₁) hj₁_gt
          · have e1 : j₁ = j₀ := by_contra fun hne ↦ hj₁_gt (hother j₁ hne)
            have e2 : j₂ = j₀ := by_contra fun hne ↦ hj₂_gt (hother j₂ hne)
            have hmod : i₁.val % q = i₂.val % q := by
              have := congrArg Fin.val (e1.trans e2.symm); exact this
            exact Fin.ext (by
              have h1 := Nat.div_add_mod i₁.val q
              have h2 := Nat.div_add_mod i₂.val q
              rw [hdiv, hmod] at h1
              omega)
        simpa using hcard_le
  have hopt := lpNormPow_tailVec_le_of_isKSparse hp x (restrictFinset x S)
    (isKSparse_restrictFinset x hScard)
  rw [lpNormPow_sub_restrictFinset hp x S] at hopt
  refine hopt.trans ?_
  calc ∑ i ∈ Sᶜ, |x i| ^ p
      ≤ ∑ _i ∈ Sᶜ, (1 : ℝ) := Finset.sum_le_sum fun i hi ↦ by
        have hle1 : |x i| ≤ 1 := not_lt.mp (by simpa [S] using Finset.mem_compl.mp hi)
        calc |x i| ^ p ≤ (1 : ℝ) ^ p := Real.rpow_le_rpow (abs_nonneg _) hle1 hp.le
          _ = 1 := Real.one_rpow p
    _ = (Sᶜ.card : ℝ) := by simp
    _ ≤ (n : ℝ) := by
        exact_mod_cast (Finset.card_le_univ Sᶜ).trans (by simp)

/-- Deterministic reduction lemma: if `‖x - xhat‖_p^p ≤ B` with `4 * B ≤ k * (s / 4)^p` and
`s ≥ 4`, then `decodeGapInfFromRecovery` correctly decides at least `3 / 4` of the `k`
instances. -/
lemma multiGapInfinityUniqueRel_decode_of_lpNormPow_le {n k q s : ℕ}
    (hk : 1 ≤ k) (hs : 4 ≤ s) (hq : k * q ≤ n) {p B : ℝ} (hp : 0 < p)
    (hB_le : 4 * B ≤ (k : ℝ) * ((s : ℝ) / 4) ^ p)
    (a b : Fin k → Fin q → ℤ) (xhat : Fin n → ℝ)
    (hrec : lpNormPow p ((fun i : Fin n ↦
      (concatBlocks (n := n) a i : ℝ) - (concatBlocks (n := n) b i : ℝ)) - xhat) ≤ B) :
    MultiGapInfinityUniqueRel k q s (3 / 4) a b (decodeGapInfFromRecovery k q s hq xhat) := by
  classical
  intro hvalid
  let x : Fin n → ℝ := fun i ↦ (concatBlocks (n := n) a i : ℝ) - (concatBlocks (n := n) b i : ℝ)
  let z := decodeGapInfFromRecovery k q s hq xhat
  let Good := Finset.univ.filter fun r : Fin k ↦ GapInfinityUniqueRel s (a r) (b r) (z r)
  let Bad := Goodᶜ
  have hbad_coord : ∀ r ∈ Bad, ∃ j : Fin q,
      (s : ℝ) / 4 ≤ |x ⟨r.val * q + j.val, concatBlocks_index_lt hq r j⟩ -
        xhat ⟨r.val * q + j.val, concatBlocks_index_lt hq r j⟩| := by
    intro r hr
    have hnot : ¬ GapInfinityUniqueRel s (a r) (b r) (z r) := by
      simpa [Bad, Good] using hr
    rcases hvalid r with h0 | h1
    · have hz_true : z r = true := by
        by_contra hf; apply hnot
        refine ⟨fun _ ↦ Bool.eq_false_iff.mpr hf, fun ⟨j₀, hj₀, _⟩ ↦ ?_⟩
        have hle := h0 j₀; omega
      have hex : ∃ j : Fin q, (s : ℝ) / 2 ≤
          |xhat ⟨r.val * q + j.val, concatBlocks_index_lt hq r j⟩| := by
        simpa [z, decodeGapInfFromRecovery] using hz_true
      obtain ⟨j, hj⟩ := hex
      refine ⟨j, ?_⟩
      have hx_le : |x ⟨r.val * q + j.val, concatBlocks_index_lt hq r j⟩| ≤ 1 := by
        dsimp [x]; rw [concatBlocks_apply hq, concatBlocks_apply hq]
        have h1' : |a r j - b r j| ≤ 1 := h0 j
        exact_mod_cast h1'
      have htri : |xhat ⟨r.val * q + j.val, concatBlocks_index_lt hq r j⟩| -
          |x ⟨r.val * q + j.val, concatBlocks_index_lt hq r j⟩| ≤
          |x ⟨r.val * q + j.val, concatBlocks_index_lt hq r j⟩ -
            xhat ⟨r.val * q + j.val, concatBlocks_index_lt hq r j⟩| := by
        rw [abs_sub_comm (x _) (xhat _)]
        exact abs_sub_abs_le_abs_sub (xhat _) (x _)
      have hs4 : (4 : ℝ) ≤ s := by exact_mod_cast hs
      linarith
    · obtain ⟨j₀, hj₀, _⟩ := h1
      have hz_false : z r = false := by
        by_contra ht; apply hnot
        refine ⟨fun h0 ↦ ?_, fun _ ↦ Bool.eq_true_of_not_eq_false ht⟩
        have hle := h0 j₀; omega
      have hall : ∀ j : Fin q, |xhat ⟨r.val * q + j.val, concatBlocks_index_lt hq r j⟩| <
          (s : ℝ) / 2 := by
        intro j; by_contra hge; push Not at hge
        have : z r = true := by simpa [z, decodeGapInfFromRecovery] using ⟨j, hge⟩
        rw [hz_false] at this; cases this
      refine ⟨j₀, ?_⟩
      have hx_ge : (s : ℝ) ≤ |x ⟨r.val * q + j₀.val, concatBlocks_index_lt hq r j₀⟩| := by
        dsimp [x]; rw [concatBlocks_apply hq, concatBlocks_apply hq]
        exact_mod_cast hj₀
      have htri : |x ⟨r.val * q + j₀.val, concatBlocks_index_lt hq r j₀⟩| -
          |xhat ⟨r.val * q + j₀.val, concatBlocks_index_lt hq r j₀⟩| ≤
          |x ⟨r.val * q + j₀.val, concatBlocks_index_lt hq r j₀⟩ -
            xhat ⟨r.val * q + j₀.val, concatBlocks_index_lt hq r j₀⟩| :=
        abs_sub_abs_le_abs_sub _ _
      have hlt := hall j₀
      have hs4 : (4 : ℝ) ≤ s := by exact_mod_cast hs
      linarith
  have hbad_sum : (Bad.card : ℝ) * ((s : ℝ) / 4) ^ p ≤ lpNormPow p (x - xhat) := by
    by_cases hBempty : Bad = ∅
    · simp [hBempty, lpNormPow_nonneg]
    · have hq0 : 0 < q := by
        obtain ⟨r, hr⟩ := Finset.nonempty_iff_ne_empty.mpr hBempty
        obtain ⟨j, _⟩ := hbad_coord r hr
        exact Nat.pos_of_ne_zero fun h ↦ by have := j.isLt; omega
      let idxOf : Fin k → Fin n := fun r ↦
        if hr : r ∈ Bad then
          ⟨r.val * q + (hbad_coord r hr).choose.val,
            concatBlocks_index_lt hq r (hbad_coord r hr).choose⟩
        else ⟨0, Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.pos_of_ne_zero (by omega)) hq0) hq⟩
      have hinj : Set.InjOn idxOf Bad := by
        intro r₁ hr₁ r₂ hr₂ heq
        have hr₁' : r₁ ∈ Bad := hr₁
        have hr₂' : r₂ ∈ Bad := hr₂
        set j₁ := (hbad_coord r₁ hr₁').choose
        set j₂ := (hbad_coord r₂ hr₂').choose
        have hval : r₁.val * q + j₁.val = r₂.val * q + j₂.val := by
          have := congrArg Fin.val heq
          simpa [idxOf, hr₁', hr₂', j₁, j₂] using this
        have hdiv : (r₁.val * q + j₁.val) / q = (r₂.val * q + j₂.val) / q :=
          congrArg (· / q) hval
        rw [mul_comm r₁.val q, mul_comm r₂.val q, Nat.mul_add_div hq0, Nat.mul_add_div hq0,
          Nat.div_eq_of_lt j₁.isLt, Nat.div_eq_of_lt j₂.isLt, add_zero, add_zero] at hdiv
        exact Fin.ext hdiv
      calc (Bad.card : ℝ) * ((s : ℝ) / 4) ^ p
          = ∑ _r ∈ Bad, ((s : ℝ) / 4) ^ p := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ r ∈ Bad, |x (idxOf r) - xhat (idxOf r)| ^ p := Finset.sum_le_sum fun r hr ↦ by
            simp only [idxOf, hr, ↓reduceDIte]
            exact Real.rpow_le_rpow (by positivity) (hbad_coord r hr).choose_spec hp.le
        _ = ∑ i ∈ Bad.image idxOf, |(x - xhat) i| ^ p := by
            rw [Finset.sum_image (fun r₁ hr₁ r₂ hr₂ h ↦ hinj hr₁ hr₂ h)]; rfl
        _ ≤ ∑ i : Fin n, |(x - xhat) i| ^ p :=
            Finset.sum_le_univ_sum_of_nonneg fun i ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hpow_pos : 0 < ((s : ℝ) / 4) ^ p := by
    have hs4 : (4 : ℝ) ≤ s := by exact_mod_cast hs
    exact Real.rpow_pos_of_pos (by linarith) p
  have hbad_le : (Bad.card : ℝ) ≤ (k : ℝ) / 4 := by
    have hmul : (Bad.card : ℝ) * ((s : ℝ) / 4) ^ p ≤ ((k : ℝ) / 4) * ((s : ℝ) / 4) ^ p := by
      have h1 := hbad_sum.trans hrec; linarith
    exact le_of_mul_le_mul_right hmul hpow_pos
  have htot : (Good.card : ℝ) + (Bad.card : ℝ) = (k : ℝ) := by
    have h := Finset.card_add_card_compl Good
    rw [Fintype.card_fin] at h
    exact_mod_cast h
  have hcard_eq : (Finset.univ.filter fun r : Fin k ↦
      GapInfinityUniqueRel s (a r) (b r) (z r)).card = Good.card := rfl
  rw [hcard_eq]; linarith

/-! ### Theorem 4.9: Space-Bit Lower Bound for `ℓ_p` Sparse Recovery -/

/-- **Theorem 4.9 (`arXiv:2408.08494`, `main.tex:765–771`)**:
Any randomized one-pass turnstile streaming algorithm (`Cslib.Streaming.Randomized`) using at most
`b` bits of space on length-`n` prefixes (`μ.SpaceLE n b`) that solves `(1 + c)`-`ℓ_p` `k`-sparse
recovery (`p > 2`, `c ≥ 0`) with error at most `δ < 1 / 3` on bounded-update streams of length at
most `2 * n` (with update bound `M ≥ ⌈4 * (4 * (1 + c) * (n / k))^(1/p)⌉₊`) requires
`b ≥ ((1 - 3 * δ)³ / (12800 * log 2 * (4 * (1 + c))^(2/p))) * k^{2/p} n^{1 - 2/p}`. -/
theorem thm_lp_sparse_recovery_bit_lb {σ : Type*} {n k b M : ℕ} {p c δ : ℝ}
    (hp : 2 < p) (hc : 0 ≤ c) (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 3)
    (hk : 1 ≤ k) (hkn : 2 * k ≤ n)
    (hM : ⌈4 * (4 * (1 + c) * ((n : ℝ) / (k : ℝ))) ^ (1 / p)⌉₊ ≤ M)
    (μ : Cslib.Streaming.Randomized σ (Fin n × ℤ) (Fin n → ℝ))
    (hsol : μ.Solves δ (fun s xhat ↦
      BoundedStream M s → LpSparseRecoveryRel n k p c (streamVec s) xhat) (2 * n))
    (hspace : μ.SpaceLE n b) :
    ((1 - 3 * δ) ^ 3 / (12800 * Real.log 2 * (4 * (1 + c)) ^ (2 / p))) *
      ((k : ℝ) ^ (2 / p) * (n : ℝ) ^ (1 - 2 / p)) ≤ (b : ℝ) := by
  classical
  have : Nonempty σ := by
    obtain ⟨A₀, _⟩ := μ.support_nonempty
    exact ⟨A₀.init⟩
  have hp0 : 0 < p := by linarith
  let q : ℕ := n / k
  have hq2 : 2 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hq1 : 1 ≤ q := by omega
  have hq_le : k * q ≤ n := Nat.mul_div_le n k
  have hnkq : n ≤ 2 * (k * q) := by
    have hlt : n < k * (q + 1) := by
      have h1 := Nat.lt_div_mul_add (a := n) (b := k) (by omega)
      dsimp [q]; nlinarith
    nlinarith
  let S₀ : ℝ := 4 * (4 * (1 + c) * ((n : ℝ) / (k : ℝ))) ^ (1 / p)
  have hnk_ge2 : (2 : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hk)]; exact_mod_cast hkn
  have hinner_ge1 : (1 : ℝ) ≤ 4 * (1 + c) * ((n : ℝ) / (k : ℝ)) := by nlinarith
  have hS₀_ge4 : 4 ≤ S₀ := by
    have h1 : (1 : ℝ) ≤ (4 * (1 + c) * ((n : ℝ) / (k : ℝ))) ^ (1 / p) :=
      Real.one_le_rpow hinner_ge1 (by positivity)
    dsimp [S₀]; linarith
  let s : ℕ := ⌈S₀⌉₊
  have hs4 : 4 ≤ s := by
    have h : (4 : ℝ) ≤ (s : ℝ) := hS₀_ge4.trans (Nat.le_ceil S₀)
    exact_mod_cast h
  have hs2 : 2 ≤ s := by omega
  have hsM : s ≤ M := hM
  have hs_le : (s : ℝ) ≤ (5 / 4 : ℝ) * S₀ := by
    have hlt := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ S₀)
    linarith
  let toOneWay : Cslib.Streaming.Algorithm σ (Fin n × ℤ) (Fin n → ℝ) →
      OneWayProtocol b (Fin k → Fin q → ℤ) (Fin k → Fin q → ℤ) (Fin k → Bool) := fun A ↦
    if hA : A.SpaceLE n b then
      { msg := fun a ↦ hA.choose (A.state (vecToStream (concatBlocks (n := n) a)))
        dec := fun m bvec ↦
          decodeGapInfFromRecovery k q s hq_le
            (A.output (A.stateFrom (Function.invFunOn hA.choose (A.reachable n) m)
              (vecToStream (-concatBlocks (n := n) bvec)))) }
    else
      { msg := fun _ _ ↦ false, dec := fun _ _ _ ↦ false }
  have hrun_eq : ∀ (A : Cslib.Streaming.Algorithm σ (Fin n × ℤ) (Fin n → ℝ)), A.SpaceLE n b →
      ∀ a bvec, (toOneWay A).run a bvec =
        decodeGapInfFromRecovery k q s hq_le
          (A.run (vecToStream (concatBlocks (n := n) a) ++
            vecToStream (-concatBlocks (n := n) bvec))) := by
    intro A hA a bvec
    simp only [toOneWay, hA, ↓reduceDIte, OneWayProtocol.run_eq, Algorithm.run,
      Algorithm.state_append]
    have hmem : A.state (vecToStream (concatBlocks (n := n) a)) ∈ A.reachable n :=
      A.state_mem_reachable (by rw [vecToStream_length])
    have hinv : Function.invFunOn hA.choose (A.reachable n)
        (hA.choose (A.state (vecToStream (concatBlocks (n := n) a)))) =
        A.state (vecToStream (concatBlocks (n := n) a)) :=
      hA.choose_spec.leftInvOn_invFunOn hmem
    rw [hinv]
  let pOW : PublicCoinOneWay b (Fin k → Fin q → ℤ) (Fin k → Fin q → ℤ) (Fin k → Bool) :=
    μ.map toOneWay
  have hsol_pOW : pOW.Solves δ (MultiGapInfinityUniqueRel k q s (3 / 4))
      (multiBoxDomain k q s) (multiBoxDomain k q s) := by
    intro a ha bvec hb
    let st : List (Fin n × ℤ) :=
      vecToStream (concatBlocks (n := n) a) ++ vecToStream (-concatBlocks (n := n) bvec)
    have hlen : st.length ≤ 2 * n := by
      simp only [st, List.length_append, vecToStream_length]; omega
    have hbdd : BoundedStream M st := by
      refine boundedStream_vecToStream_sub
        (concatBlocks_abs_le a fun r j ↦ ?_) (concatBlocks_abs_le bvec fun r j ↦ ?_)
      · rcases ha r j with ⟨h0, hs'⟩; rw [abs_le]; constructor <;> omega
      · rcases hb r j with ⟨h0, hs'⟩; rw [abs_le]; constructor <;> omega
    have hvec : streamVec st =
        fun i : Fin n ↦
          (concatBlocks (n := n) a i : ℝ) - (concatBlocks (n := n) bvec i : ℝ) := by
      funext i
      rw [streamVec_append, streamVec_vecToStream, streamVec_vecToStream]
      simp [Pi.neg_apply, sub_eq_add_neg]
    refine le_trans ?_ (hsol st hlen)
    rw [PublicCoinOneWay.errorProb_eq]; unfold Cslib.Streaming.Randomized.errorProb
    rw [PMF.toOuterMeasure_map_apply]
    refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (by
        rw [← (μ.toOuterMeasure_apply_eq_one_iff Set.univ).2 (Set.subset_univ _)]
        exact μ.toOuterMeasure.mono (Set.subset_univ _)))
      (PMF.toOuterMeasure_mono μ fun A ⟨hAerr, hAsupp⟩ ↦ ?_)
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hAerr ⊢
    intro hgood; apply hAerr
    rw [hrun_eq A (hspace A hAsupp) a bvec]
    have hrec_raw := (hgood hbdd).2
    rw [hvec] at hrec_raw
    have h4B : 4 * ((1 + c) * (n : ℝ)) ≤ (k : ℝ) * ((s : ℝ) / 4) ^ p := by
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hs_ge : S₀ / 4 ≤ (s : ℝ) / 4 := by linarith [Nat.le_ceil S₀]
      have hpow : (S₀ / 4) ^ p ≤ ((s : ℝ) / 4) ^ p :=
        Real.rpow_le_rpow (by dsimp [S₀]; positivity) hs_ge hp0.le
      have hS₀_pow : (S₀ / 4) ^ p = 4 * (1 + c) * ((n : ℝ) / (k : ℝ)) := by
        dsimp [S₀]
        rw [mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0),
          ← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one]
      rw [hS₀_pow] at hpow
      have hmul := mul_le_mul_of_nonneg_left hpow hk_pos.le
      have hsimp : (k : ℝ) * (4 * (1 + c) * ((n : ℝ) / (k : ℝ))) = 4 * ((1 + c) * (n : ℝ)) := by
        field_simp [hk_pos.ne']
      linarith
    intro hvalid
    have htail := lpNormPow_tailVec_concatBlocks_le (n := n) hp0 a bvec hvalid
    have hrec_n : lpNormPow p ((fun i : Fin n ↦
        (concatBlocks (n := n) a i : ℝ) - (concatBlocks (n := n) bvec i : ℝ)) - A.run st) ≤
        (1 + c) * (n : ℝ) :=
      hrec_raw.trans (mul_le_mul_of_nonneg_left htail (by linarith))
    exact multiGapInfinityUniqueRel_decode_of_lpNormPow_le hk hs4 hq_le hp0 h4B a bvec
      (A.run st) hrec_n hvalid
  have hlb := cor_multi_gap_infinity_oneWay_lb (t := k) (n := q) (s := s) (b := b)
    hk hq1 hs2 (γ := 3 / 4) (δ := δ) (by norm_num) (by norm_num) hδ0 (by linarith) pOW hsol_pOW
  refine le_trans ?_ hlb
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hlog_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h4c_pos : (0 : ℝ) < 4 * (1 + c) := by linarith
  have heta : 2 * (1 - δ) * (3 / 4 : ℝ) - 1 = (1 - 3 * δ) / 2 := by ring
  rw [heta]
  have hs_sq_le : (s : ℝ) ^ 2 ≤
      25 * (4 * (1 + c)) ^ (2 / p) * ((n : ℝ) / (k : ℝ)) ^ (2 / p) := by
    have h1 : (s : ℝ) ≤ 5 * (4 * (1 + c) * ((n : ℝ) / (k : ℝ))) ^ (1 / p) := by
      dsimp [S₀] at hs_le; linarith
    calc (s : ℝ) ^ 2
        ≤ (5 * (4 * (1 + c) * ((n : ℝ) / (k : ℝ))) ^ (1 / p)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg s) h1 2
      _ = 25 * ((4 * (1 + c) * ((n : ℝ) / (k : ℝ))) ^ (1 / p)) ^ (2 : ℝ) := by
          rw [mul_pow, Real.rpow_two]; norm_num
      _ = 25 * (4 * (1 + c) * ((n : ℝ) / (k : ℝ))) ^ (2 / p) := by
          rw [← Real.rpow_mul (by positivity)]; congr 2; ring
      _ = 25 * (4 * (1 + c)) ^ (2 / p) * ((n : ℝ) / (k : ℝ)) ^ (2 / p) := by
          rw [Real.mul_rpow (by positivity) (by positivity), mul_assoc]
  have hkq_ge : (n : ℝ) / 2 ≤ ((k * q : ℕ) : ℝ) := by
    have : (n : ℝ) ≤ 2 * ((k * q : ℕ) : ℝ) := by exact_mod_cast hnkq
    linarith
  have hfrac_ge :
      (k : ℝ) ^ (2 / p) * (n : ℝ) ^ (1 - 2 / p) / (50 * (4 * (1 + c)) ^ (2 / p)) ≤
        ((k * q : ℕ) : ℝ) / (s : ℝ) ^ 2 := by
    have hdiv_rpow : ((n : ℝ) / (k : ℝ)) ^ (2 / p) = (n : ℝ) ^ (2 / p) / (k : ℝ) ^ (2 / p) :=
      Real.div_rpow hn_pos.le hk_pos.le (2 / p)
    have hnpow : (n : ℝ) ^ (1 - 2 / p) * (n : ℝ) ^ (2 / p) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos, sub_add_cancel, Real.rpow_one]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc (k : ℝ) ^ (2 / p) * (n : ℝ) ^ (1 - 2 / p) * (s : ℝ) ^ 2
        ≤ (k : ℝ) ^ (2 / p) * (n : ℝ) ^ (1 - 2 / p) *
            (25 * (4 * (1 + c)) ^ (2 / p) * ((n : ℝ) / (k : ℝ)) ^ (2 / p)) :=
          mul_le_mul_of_nonneg_left hs_sq_le (by positivity)
      _ = 25 * (4 * (1 + c)) ^ (2 / p) * (n : ℝ) := by
          rw [hdiv_rpow]
          have hk2p : (k : ℝ) ^ (2 / p) ≠ 0 := (Real.rpow_pos_of_pos hk_pos _).ne'
          calc (k : ℝ) ^ (2 / p) * (n : ℝ) ^ (1 - 2 / p) *
                (25 * (4 * (1 + c)) ^ (2 / p) * ((n : ℝ) ^ (2 / p) / (k : ℝ) ^ (2 / p)))
              = 25 * (4 * (1 + c)) ^ (2 / p) *
                  ((n : ℝ) ^ (1 - 2 / p) * (n : ℝ) ^ (2 / p)) *
                  ((k : ℝ) ^ (2 / p) / (k : ℝ) ^ (2 / p)) := by ring
            _ = 25 * (4 * (1 + c)) ^ (2 / p) * (n : ℝ) := by
                rw [hnpow, div_self hk2p, mul_one]
      _ ≤ ((k * q : ℕ) : ℝ) * (50 * (4 * (1 + c)) ^ (2 / p)) := by
          nlinarith [Real.rpow_pos_of_pos h4c_pos (2 / p)]
  have hpre_nn : 0 ≤ ((1 - 3 * δ) / 2) ^ 3 / (32 * Real.log 2) := by
    have : 0 ≤ (1 - 3 * δ) / 2 := by linarith
    positivity
  calc ((1 - 3 * δ) ^ 3 / (12800 * Real.log 2 * (4 * (1 + c)) ^ (2 / p))) *
        ((k : ℝ) ^ (2 / p) * (n : ℝ) ^ (1 - 2 / p))
      = (((1 - 3 * δ) / 2) ^ 3 / (32 * Real.log 2)) *
          ((k : ℝ) ^ (2 / p) * (n : ℝ) ^ (1 - 2 / p) / (50 * (4 * (1 + c)) ^ (2 / p))) := by
        have h4c2p : (4 * (1 + c)) ^ (2 / p) ≠ 0 := (Real.rpow_pos_of_pos h4c_pos _).ne'
        field_simp [hlog_pos.ne', h4c2p]; ring
    _ ≤ (((1 - 3 * δ) / 2) ^ 3 / (32 * Real.log 2)) * (((k * q : ℕ) : ℝ) / (s : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hfrac_ge hpre_nn

/-! ### Gaussian Smoothing, Orthonormalization & Measurability Helpers for Lemma 4.10 -/

/-- Minkowski triangle inequality for `lpNorm p` (`p ≥ 1`) via Mathlib's `PiLp`. -/
lemma lpNorm_add_le {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (x y : Fin n → ℝ) :
    lpNorm p (x + y) ≤ lpNorm p x + lpNorm p y := by
  let q : ℝ≥0∞ := ENNReal.ofReal p
  have : Fact (1 ≤ q) := ⟨by simpa [q] using ENNReal.ofReal_le_ofReal hp⟩
  have hq_toReal : q.toReal = p := ENNReal.toReal_ofReal (by linarith)
  have hq_pos : 0 < q.toReal := by linarith
  have hnorm : ∀ z : Fin n → ℝ, ‖WithLp.toLp q z‖ = lpNorm p z := fun z ↦ by
    rw [PiLp.norm_eq_sum hq_pos, hq_toReal]; rfl
  rw [← hnorm (x + y), ← hnorm x, ← hnorm y]
  exact norm_add_le (WithLp.toLp q x) (WithLp.toLp q y)

/-- Negation invariance of `lpNorm p`. -/
lemma lpNorm_neg {n : ℕ} (p : ℝ) (x : Fin n → ℝ) : lpNorm p (-x) = lpNorm p x := by
  simp [lpNorm_eq_rpow, lpNormPow_eq_sum]

/-- For `p ≥ 2`, `‖x‖_p ≤ ‖x‖_2`. -/
lemma lpNorm_le_euclideanNorm {n : ℕ} {p : ℝ} (hp : 2 ≤ p) (x : Fin n → ℝ) :
    lpNorm p x ≤ ‖WithLp.toLp 2 x‖ := by
  have hp0 : 0 < p := by linarith
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  by_cases hu : ‖u‖ = 0
  · have hx0 : x = 0 := by
      have : u = 0 := norm_eq_zero.mp hu
      funext i; exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) this
    simp [hx0, lpNorm_eq_rpow, lpNormPow_eq_sum, Real.zero_rpow hp0.ne',
      Real.zero_rpow (inv_ne_zero hp0.ne')]
  · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
    have hsum_sq : ∑ i : Fin n, |x i| ^ 2 = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [u]
    have hle1 : ∀ i : Fin n, |x i| / ‖u‖ ≤ 1 := fun i ↦ by
      rw [div_le_one hu_pos]
      have hsq : |x i| ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [← hsum_sq]
        exact Finset.single_le_sum (f := fun j : Fin n ↦ |x j| ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      nlinarith [abs_nonneg (x i)]
    have hpow_le : lpNormPow p x ≤ ‖u‖ ^ p := by
      have hdiv : lpNormPow p x / ‖u‖ ^ p ≤ 1 := by
        rw [lpNormPow_eq_sum, Finset.sum_div]
        calc ∑ i : Fin n, |x i| ^ p / ‖u‖ ^ p
            = ∑ i : Fin n, (|x i| / ‖u‖) ^ p :=
              Finset.sum_congr rfl fun i _ ↦ (Real.div_rpow (abs_nonneg _) hu_pos.le p).symm
          _ ≤ ∑ i : Fin n, (|x i| / ‖u‖) ^ (2 : ℝ) :=
              Finset.sum_le_sum fun i _ ↦ by
                by_cases hxi : x i = 0
                · simp [hxi, Real.zero_rpow hp0.ne']
                · exact Real.rpow_le_rpow_of_exponent_ge (by positivity) (hle1 i) hp
          _ = (∑ i : Fin n, |x i| ^ 2) / ‖u‖ ^ 2 := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun i _ ↦ by
                rw [Real.rpow_two, div_pow]
          _ = 1 := by rw [hsum_sq, div_self (pow_ne_zero 2 hu_pos.ne')]
      exact (div_le_one (Real.rpow_pos_of_pos hu_pos p)).mp hdiv
    calc lpNorm p x = (lpNormPow p x) ^ (1 / p) := rfl
      _ ≤ (‖u‖ ^ p) ^ (1 / p) := Real.rpow_le_rpow (lpNormPow_nonneg p x) hpow_le (by positivity)
      _ = ‖u‖ := by
          rw [← Real.rpow_mul hu_pos.le, mul_one_div_cancel hp0.ne', Real.rpow_one]

/-- Row orthonormalization: every `m × n` real matrix factors as `Φ = R * U` with `r ≤ m`,
`U * Uᵀ = 1`, and `|U i j| ≤ 1`. -/
lemma exists_orthonormal_factorization {m n : ℕ} (Φ : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (r : ℕ) (_ : r ≤ m) (R : Matrix (Fin m) (Fin r) ℝ) (U : Matrix (Fin r) (Fin n) ℝ),
      R * U = Φ ∧ U * Uᵀ = 1 ∧ ∀ a j, |U a j| ≤ 1 := by
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.range Φᵀ.toEuclideanLin
  let r : ℕ := Module.finrank ℝ V
  have hr : r ≤ m := by
    calc r = Module.finrank ℝ (LinearMap.range Φᵀ.toEuclideanLin) := rfl
      _ ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) := LinearMap.finrank_range_le _
      _ = m := by simp
  let b := stdOrthonormalBasis ℝ V
  let U : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a j ↦ (b a : EuclideanSpace ℝ (Fin n)) j
  have hmem : ∀ i : Fin m, WithLp.toLp 2 (Φ i) ∈ V := fun i ↦ by
    refine ⟨EuclideanSpace.single i (1 : ℝ), ?_⟩
    ext j
    change (Φᵀ *ᵥ (EuclideanSpace.single i (1 : ℝ)).ofLp) j = Φ i j
    have hsing : ∀ k : Fin m, (EuclideanSpace.single i (1 : ℝ)).ofLp k =
        if k = i then (1 : ℝ) else 0 := fun k ↦ by
      by_cases hki : k = i
      · subst hki; simp [EuclideanSpace.single, PiLp.single_eq_same]
      · simp [EuclideanSpace.single, hki]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hsing, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  let R : Matrix (Fin m) (Fin r) ℝ :=
    Matrix.of fun i a ↦ (b.repr ⟨WithLp.toLp 2 (Φ i), hmem i⟩) a
  have hRU : R * U = Φ := by
    ext i j
    have hrepr := b.sum_repr ⟨WithLp.toLp 2 (Φ i), hmem i⟩
    have hval := congrArg (fun v : V ↦ (v : EuclideanSpace ℝ (Fin n)) j) hrepr
    have hlhs : ((∑ a : Fin r, (b.repr ⟨WithLp.toLp 2 (Φ i), hmem i⟩) a • b a : V) :
        EuclideanSpace ℝ (Fin n)) j =
        ∑ a : Fin r, R i a * U a j := by
      rw [Submodule.coe_sum]
      change (∑ a : Fin r, ((b.repr ⟨WithLp.toLp 2 (Φ i), hmem i⟩) a • b a : V).val).ofLp j = _
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      rfl
    rw [Matrix.mul_apply, ← hlhs, hval]
  have hUUT : U * Uᵀ = 1 := by
    ext a₁ a₂
    have horth := orthonormal_iff_ite.mp b.orthonormal a₁ a₂
    rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct] at horth
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : ∑ j : Fin n, U a₁ j * Uᵀ j a₂ =
        dotProduct (b a₂ : EuclideanSpace ℝ (Fin n)).ofLp
          (star (b a₁ : EuclideanSpace ℝ (Fin n)).ofLp) := by
      simp only [dotProduct, Pi.star_apply, star_trivial, U, Matrix.of_apply,
        Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hsum, horth]
  have hUentry : ∀ a j, |U a j| ≤ 1 := fun a j ↦ by
    have hdiag : (U * Uᵀ) a a = 1 := by rw [hUUT, Matrix.one_apply_eq]
    have hsq : U a j ^ 2 ≤ 1 := by
      rw [← hdiag, Matrix.mul_apply]
      simpa [sq] using Finset.single_le_sum (f := fun j' : Fin n ↦ U a j' * U a j')
        (fun j' _ ↦ mul_self_nonneg _) (Finset.mem_univ j)
    nlinarith [sq_abs (U a j), abs_nonneg (U a j)]
  exact ⟨r, hr, R, U, hRU, hUUT, hUentry⟩

/-- Total variation distance between two shifted isotropic multivariate Gaussians with variance
`σ²` is at most `‖m₂ - m₁‖ / σ` whenever `‖m₂ - m₁‖ ≤ σ`. -/
lemma tvDistance_multivariateGaussian_shift_le {r : ℕ}
    (m₁ m₂ : EuclideanSpace ℝ (Fin r)) {σ : ℝ} (hσ : 0 < σ) (hdist : ‖m₂ - m₁‖ ≤ σ) :
    tvDistance (multivariateGaussian m₂ (σ ^ 2 • (1 : Matrix (Fin r) (Fin r) ℝ)))
      (multivariateGaussian m₁ (σ ^ 2 • (1 : Matrix (Fin r) (Fin r) ℝ))) ≤
      ‖m₂ - m₁‖ / σ := by
  have hunit : ∀ v : EuclideanSpace ℝ (Fin r), ‖v‖ ≤ 1 →
      tvDistance (multivariateGaussian v (1 : Matrix (Fin r) (Fin r) ℝ))
        (multivariateGaussian 0 (1 : Matrix (Fin r) (Fin r) ℝ)) ≤ ‖v‖ := by
    intro v hv
    let f := multivariateGaussianPDFReal v (1 : Matrix (Fin r) (Fin r) ℝ)
    let g := multivariateGaussianPDFReal 0 (1 : Matrix (Fin r) (Fin r) ℝ)
    have h1 : multivariateGaussian v (1 : Matrix (Fin r) (Fin r) ℝ) =
        volume.withDensity fun x ↦ ENNReal.ofReal (f x) := by
      rw [multivariateGaussian_eq_withDensity Matrix.PosDef.one v, multivariateGaussianPDF_def]
    have h0 : multivariateGaussian (0 : EuclideanSpace ℝ (Fin r))
        (1 : Matrix (Fin r) (Fin r) ℝ) =
        volume.withDensity fun x ↦ ENNReal.ofReal (g x) := by
      rw [multivariateGaussian_eq_withDensity Matrix.PosDef.one 0, multivariateGaussianPDF_def]
    have h2v : multivariateGaussian ((2 : ℝ) • v) (1 : Matrix (Fin r) (Fin r) ℝ) =
        volume.withDensity fun x ↦
          ENNReal.ofReal (multivariateGaussianPDFReal ((2 : ℝ) • v) 1 x) := by
      rw [multivariateGaussian_eq_withDensity Matrix.PosDef.one ((2 : ℝ) • v),
        multivariateGaussianPDF_def]
    have hratio : ∀ x : EuclideanSpace ℝ (Fin r),
        f x ^ 2 / g x = Real.exp (‖v‖ ^ 2) * multivariateGaussianPDFReal ((2 : ℝ) • v) 1 x := by
      intro x
      dsimp [f, g]
      rw [multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def,
        multivariateGaussianPDFReal_def]
      have hinv1 : (1 : Matrix (Fin r) (Fin r) ℝ)⁻¹ = 1 :=
        Matrix.inv_eq_right_inv (Matrix.mul_one 1)
      have hlin1 : ∀ z : EuclideanSpace ℝ (Fin r),
          (1 : Matrix (Fin r) (Fin r) ℝ).toEuclideanLin z = z := fun z ↦ by
        ext i; simp [Matrix.toEuclideanLin]
      simp only [Matrix.det_one, Real.one_rpow, mul_one, hinv1, hlin1, sub_zero,
        real_inner_self_eq_norm_sq]
      set C : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin r) : ℝ) / 2)
      have hC_pos : 0 < C := Real.rpow_pos_of_pos (by positivity) _
      have hexp_eq :
          2 * (-‖x - v‖ ^ 2 / 2) - (-‖x‖ ^ 2 / 2) =
            ‖v‖ ^ 2 + (-‖x - (2 : ℝ) • v‖ ^ 2 / 2) := by
        rw [norm_sub_sq_real x v, norm_sub_sq_real x ((2 : ℝ) • v), inner_smul_right,
          norm_smul, Real.norm_ofNat]
        ring
      have h1' : Real.exp (-‖x - v‖ ^ 2 / 2) ^ 2 / Real.exp (-‖x‖ ^ 2 / 2) =
          Real.exp (‖v‖ ^ 2) * Real.exp (-‖x - (2 : ℝ) • v‖ ^ 2 / 2) := by
        rw [← Real.exp_nat_mul, ← Real.exp_sub, Nat.cast_ofNat, hexp_eq, Real.exp_add]
      calc (C * Real.exp (-‖x - v‖ ^ 2 / 2)) ^ 2 / (C * Real.exp (-‖x‖ ^ 2 / 2))
          = C * (Real.exp (-‖x - v‖ ^ 2 / 2) ^ 2 / Real.exp (-‖x‖ ^ 2 / 2)) := by
            field_simp [hC_pos.ne', (Real.exp_pos _).ne']
        _ = C * (Real.exp (‖v‖ ^ 2) * Real.exp (-‖x - (2 : ℝ) • v‖ ^ 2 / 2)) := by rw [h1']
        _ = Real.exp (‖v‖ ^ 2) * (C * Real.exp (-‖x - (2 : ℝ) • v‖ ^ 2 / 2)) := by ring
    have hchi : ∫⁻ x, ENNReal.ofReal (f x ^ 2 / g x) ∂volume ≤
        ENNReal.ofReal (Real.exp (‖v‖ ^ 2)) := by
      have hint : ∫⁻ x, ENNReal.ofReal (multivariateGaussianPDFReal ((2 : ℝ) • v) 1 x) ∂volume =
          1 := by
        have htot := congrArg (fun η : Measure (EuclideanSpace ℝ (Fin r)) ↦ η Set.univ) h2v
        rw [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at htot
        exact htot.symm
      calc ∫⁻ x, ENNReal.ofReal (f x ^ 2 / g x) ∂volume
          = ∫⁻ x, ENNReal.ofReal (Real.exp (‖v‖ ^ 2)) *
              ENNReal.ofReal (multivariateGaussianPDFReal ((2 : ℝ) • v) 1 x) ∂volume := by
            refine lintegral_congr fun x ↦ ?_
            rw [hratio x, ENNReal.ofReal_mul (Real.exp_nonneg _)]
        _ = ENNReal.ofReal (Real.exp (‖v‖ ^ 2)) *
              ∫⁻ x, ENNReal.ofReal (multivariateGaussianPDFReal ((2 : ℝ) • v) 1 x) ∂volume :=
            lintegral_const_mul _ (by fun_prop)
        _ = ENNReal.ofReal (Real.exp (‖v‖ ^ 2)) := by rw [hint, mul_one]
        _ ≤ ENNReal.ofReal (Real.exp (‖v‖ ^ 2)) := le_rfl
    have htv := tvDistance_withDensity_le_half_sqrt
      (measurable_multivariateGaussianPDFReal v 1) (measurable_multivariateGaussianPDFReal 0 1)
      (multivariateGaussianPDFReal_nonneg v 1)
      (multivariateGaussianPDFReal_pos (by simp) 0) h1 h0
      (Real.one_le_exp (sq_nonneg _)) hchi
    refine htv.trans ?_
    have hsq1 : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
    have hexp_le : Real.exp (‖v‖ ^ 2) - 1 ≤ 4 * ‖v‖ ^ 2 := by
      have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
        (by linarith : (0 : ℝ) ≤ 1 - ‖v‖ ^ 2) (sq_nonneg ‖v‖) (by ring)
      simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at hconv
      nlinarith [Real.exp_one_lt_d9, sq_nonneg ‖v‖]
    calc (1 / 2 : ℝ) * Real.sqrt (Real.exp (‖v‖ ^ 2) - 1)
        ≤ (1 / 2 : ℝ) * Real.sqrt ((2 * ‖v‖) ^ 2) := by
          gcongr; linarith
      _ = ‖v‖ := by rw [Real.sqrt_sq (by positivity)]; ring
  let v : EuclideanSpace ℝ (Fin r) := σ⁻¹ • (m₂ - m₁)
  have hv : ‖v‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hσ), inv_mul_le_iff₀ hσ, mul_one]
    exact hdist
  have hmap2 : (multivariateGaussian v (1 : Matrix (Fin r) (Fin r) ℝ)).map
      (fun z ↦ m₁ + σ • z) = multivariateGaussian m₂ (σ ^ 2 • 1) := by
    rw [map_add_smul_multivariateGaussian v Matrix.PosSemidef.one m₁ σ]
    congr 1; simp [v, smul_smul, mul_inv_cancel₀ hσ.ne']
  have hmap1 : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin r))
      (1 : Matrix (Fin r) (Fin r) ℝ)).map (fun z ↦ m₁ + σ • z) =
      multivariateGaussian m₁ (σ ^ 2 • 1) := by
    rw [map_add_smul_multivariateGaussian 0 Matrix.PosSemidef.one m₁ σ]
    simp
  rw [← hmap2, ← hmap1]
  have hdp := tvDistance_map_le (μ := multivariateGaussian v 1)
    (ν := multivariateGaussian 0 1) (f := fun z ↦ m₁ + σ • z) (by fun_prop)
  refine hdp.trans ((hunit v hv).trans ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hσ), inv_mul_eq_div]

/-- Tail bound for the `ℓ_p` norm (`p ≥ 2`) of an isotropic Gaussian `N(0, σ² I_n)`. -/
lemma multivariateGaussian_lpNorm_tail_le {n : ℕ} {p σ τ : ℝ}
    (hp : 2 ≤ p) (hσ : 0 < σ) (hτ : 0 < τ) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
      (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))).real
      {w | τ < lpNorm p (fun i ↦ w i)} ≤ (n : ℝ) * σ ^ 2 / τ ^ 2 := by
  let γ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
    (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))
  have hsub : {w : EuclideanSpace ℝ (Fin n) | τ < lpNorm p (fun i ↦ w i)} ⊆
      {w : EuclideanSpace ℝ (Fin n) | τ ^ 2 ≤ ‖w‖ ^ 2} := fun w hw ↦ by
    have h1 : τ < ‖w‖ := lt_of_lt_of_le hw (lpNorm_le_euclideanNorm hp (fun i ↦ w i))
    change τ ^ 2 ≤ ‖w‖ ^ 2
    nlinarith [norm_nonneg w, hτ]
  have hγ_eq : γ = (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map
      (fun x ↦ σ • WithLp.toLp 2 x) := by
    have h1 := map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
      Matrix.PosSemidef.one 0 σ
    simp only [smul_zero, zero_add] at h1
    rw [show γ = (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1).map (fun z ↦ σ • z)
        by simpa using h1.symm,
      multivariateGaussian_one_eq_map_pi, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hint_pi : Integrable (fun x : Fin n → ℝ ↦ σ ^ 2 * ∑ i : Fin n, x i ^ 2)
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
    refine (integrable_finsetSum Finset.univ fun i _ ↦ ?_).const_mul (σ ^ 2)
    have h1d : Integrable (fun u : ℝ ↦ u ^ 2) (gaussianReal 0 1) := by
      have hmem := memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top
      simpa using hmem.integrable_sq
    exact (measurePreserving_eval
      (fun _ : Fin n ↦ gaussianReal 0 1) i).integrable_comp_of_integrable h1d
  have hint_γ : Integrable (fun w : EuclideanSpace ℝ (Fin n) ↦ ‖w‖ ^ 2) γ := by
    rw [hγ_eq, integrable_map_measure (by fun_prop) (by fun_prop)]
    refine hint_pi.congr (.of_forall fun x ↦ ?_)
    simp [mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  have heval : ∫ w, ‖w‖ ^ 2 ∂γ = (n : ℝ) * σ ^ 2 := by
    rw [hγ_eq, integral_map (by fun_prop) (by fun_prop)]
    have hrew : ∀ x : Fin n → ℝ, ‖σ • WithLp.toLp 2 x‖ ^ 2 = σ ^ 2 * ∑ i : Fin n, x i ^ 2 := by
      intro x; simp [norm_smul, abs_of_pos hσ, mul_pow, EuclideanSpace.norm_sq_eq]
    simp_rw [hrew, integral_const_mul]
    rw [integral_finsetSum Finset.univ fun i _ ↦ ?_]
    · have hcoord : ∀ i : Fin n,
          ∫ x : Fin n → ℝ, x i ^ 2 ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) = 1 := by
        intro i
        have hmp := (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i).map_eq
        have him := integral_map (μ := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
          (φ := Function.eval i) (f := fun u : ℝ ↦ u ^ 2)
          (measurable_pi_apply i).aemeasurable (by fun_prop)
        rw [hmp, integral_sq_gaussianReal] at him
        simpa using him.symm
      simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      ring
    · have h1d : Integrable (fun u : ℝ ↦ u ^ 2) (gaussianReal 0 1) := by
        have hmem := memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top
        simpa using hmem.integrable_sq
      exact (measurePreserving_eval
        (fun _ : Fin n ↦ gaussianReal 0 1) i).integrable_comp_of_integrable h1d
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := γ)
    (.of_forall fun w ↦ sq_nonneg ‖w‖) hint_γ (τ ^ 2)
  rw [heval] at hmarkov
  have hmono : γ.real {w | τ < lpNorm p (fun i ↦ w i)} ≤ γ.real {w | τ ^ 2 ≤ ‖w‖ ^ 2} :=
    measureReal_mono hsub
  rw [le_div_iff₀ (sq_pos_of_pos hτ)]
  nlinarith

/-- Measurability of the `k`-sparse tail residual `x ↦ ‖x_{-k}‖_p^p` (`p > 0`). -/
lemma measurable_lpNormPow_tailVec {n k : ℕ} {p : ℝ} (hp : 0 < p) :
    Measurable (fun x : Fin n → ℝ ↦ lpNormPow p (tailVec k x)) := by
  classical
  let F : Finset (Finset (Fin n)) := Finset.univ.filter fun S : Finset (Fin n) ↦ S.card ≤ k
  have hFne : F.Nonempty := ⟨∅, by simp [F]⟩
  have heq : (fun x : Fin n → ℝ ↦ lpNormPow p (tailVec k x)) =
      fun x ↦ F.inf' hFne fun S ↦ ∑ i ∈ Sᶜ, |x i| ^ p := by
    funext x; apply le_antisymm
    · rw [Finset.le_inf'_iff]; intro S hS
      have hScard : S.card ≤ k := (Finset.mem_filter.mp hS).2
      have h1 := lpNormPow_tailVec_le_of_isKSparse hp x (restrictFinset x S)
        (isKSparse_restrictFinset x hScard)
      rwa [lpNormPow_sub_restrictFinset hp x S] at h1
    · rw [lpNormPow_tailVec_eq_sum_compl hp k x]
      exact Finset.inf'_le (f := fun S : Finset (Fin n) ↦ ∑ i ∈ Sᶜ, |x i| ^ p)
        (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (topKSet_spec k x).1.le.trans (Nat.min_le_left k n)⟩)
  rw [heq]
  have hcont : Continuous (fun x : Fin n → ℝ ↦ F.inf' hFne fun S ↦ ∑ i ∈ Sᶜ, |x i| ^ p) := by
    refine Continuous.finset_inf'_apply hFne fun S _ ↦ continuous_finsetSum Sᶜ fun i _ ↦ ?_
    exact (continuous_abs.comp (continuous_apply i)).rpow_const fun _ ↦ Or.inr hp.le
  exact hcont.measurable

/-- Measurability of the set of `k`-sparse vectors in `ℝ^n`. -/
lemma measurableSet_isKSparse {n k : ℕ} :
    MeasurableSet {x : Fin n → ℝ | IsKSparse k x} := by
  classical
  have heq : {x : Fin n → ℝ | IsKSparse k x} =
      ⋃ S ∈ (Finset.univ.filter fun S : Finset (Fin n) ↦ S.card ≤ k),
        ⋂ i ∈ Sᶜ, {x : Fin n → ℝ | x i = 0} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, Set.mem_iInter, Finset.mem_compl]
    constructor
    · intro hx
      refine ⟨Finset.univ.filter fun i ↦ x i ≠ 0, hx, fun i hi ↦ ?_⟩
      by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    · rintro ⟨S, hS, hz⟩
      refine (Finset.card_le_card fun i hi ↦ ?_).trans hS
      by_contra hnot; exact (Finset.mem_filter.mp hi).2 (hz i hnot)
  rw [heq]
  refine Finset.measurableSet_biUnion _ fun S _ ↦ Finset.measurableSet_biInter _ fun i _ ↦ ?_
  exact (measurable_pi_apply i) (measurableSet_singleton 0)

/-- Pigeonhole on a probability space: every integrable function takes a value `≤` its
expectation. -/
lemma exists_le_integral_of_integrable {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Integrable f μ)
    {B : ℝ} (hB : ∫ x, f x ∂μ ≤ B) : ∃ x : α, f x ≤ B := by
  by_contra hall; push Not at hall
  let g : α → ℝ := fun x ↦ f x - B
  have hg : Integrable g μ := hf.sub (integrable_const B)
  have hpos : 0 < ∫ x, g x ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun x ↦ show 0 ≤ g x by dsimp [g]; linarith [hall x])
      hg]
    have hsupp : Function.support g = Set.univ := by
      ext x; simp [g, ne_of_gt (sub_pos.mpr (hall x))]
    rw [hsupp, measure_univ]; exact zero_lt_one
  change 0 < ∫ x, (f x - B) ∂μ at hpos
  rw [integral_sub hf (integrable_const B), integral_const] at hpos
  simp only [probReal_univ, one_smul] at hpos
  linarith

end Papers.arxiv_2408_08494
end
