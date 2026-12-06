module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco-Javier Soto, Ana I. Gómez,
   Domingo Gómez-Pérez, "Generating gaussian pseudorandom noise with binary sequences",
   arXiv:2404.02251 (v1), https://arxiv.org/abs/2404.02251. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2404_02251.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Moment and Product-Moment Bounds for Binary-Generated Gaussian Sequences

This module formalizes Theorems 1 and 2 of Soto--Gómez--Gómez-Pérez,
*Generating gaussian pseudorandom noise with binary sequences* (`arXiv:2404.02251v1`), Section 2:

1. **Theorem 1 (Eq. (2))** (`abs_moment_bound_of_binary`, `moment_bound_of_binary`): for any
   sequence $s : \mathbb{N} \to \{-1, 1\}$, positive integers $M, T \ge 1$ with $T + M \le N$,
   and $k \ge 0$,
   $$
     \left| \frac{1}{T} \sum_{i = 1}^T \left(\sum_{n = 1}^M s(i + n)\right)^k \right|
     \le \begin{cases}
           (M(k - 1))^{k/2} + \dfrac{M^k \max_{1 \le r \le k} \theta_r(s, N)}{T},
             & k \text{ even}, \\
           \dfrac{M^k \max_{1 \le r \le k} \theta_r(s, N)}{T}, & k \text{ odd}.
         \end{cases}
   $$
   As documented in `README.md#formalization-notes`, the informal statement omits the range bound
   $T + M \le N$; `bounds_moments_counterexample` proves that Eq. (2) fails for $T = 2N$, $M = 1$,
   $k = 1$ on $s \equiv 1$ of period $N$.
2. **Theorem 2 (Eq. (6))** (`blockGaussianSeq_product_moment_bound`): for the block-normalized
   sequence $S(i) = M^{-1/2} \sum_{n=1}^M s(n + iM)$ (Eq. (5)) with $M, T, k \ge 1$,
   $0 \le d_0 < \cdots < d_{k-1}$, and $M(T + d_j + 1) \le N$,
   $$
     \left| \frac{1}{T} \sum_{i = 1}^T \prod_{j = 0}^{k - 1} S(i + d_j) \right|
     \le (M^{k/2} \theta_k(s, N)) / T
     \le \mathbf{1}_{2 \mid k}(k - 1)^{k/2} + \frac{M^{k/2} \max_{1 \le r \le k} \theta_r(s, N)}{T}.
   $$
   As documented in `README.md#formalization-notes`, the informal statement omits $M \ge 1$ and
   $M(T + d_j + 1) \le N$; `block_gaussian_moments_counterexample` constructs an explicit
   counterexample with $N = M = 7$ and $T = 100$.

## Main declarations

- `Papers.arxiv_2404_02251.evenMomentBound`
- `Papers.arxiv_2404_02251.abs_moment_bound_of_binary`,
  `Papers.arxiv_2404_02251.moment_bound_of_binary`,
  `Papers.arxiv_2404_02251.bounds_moments_counterexample`
- `Papers.arxiv_2404_02251.blockGaussianSeq_product_moment_bound`,
  `Papers.arxiv_2404_02251.block_gaussian_moments_counterexample`

## Source correspondence

`arXiv:2404.02251v1`, Section 2:
- Theorem 1 (Eq. (2)):
  `abs_moment_bound_of_binary`, `moment_bound_of_binary`, `bounds_moments_counterexample`.
- Theorem 2 (Eq. (6)):
  `blockGaussianSeq_product_moment_bound`, `block_gaussian_moments_counterexample`.

## Formalization notes

See `README.md#formalization-notes` for the repaired range hypotheses in Theorem 1
($T + M \le N$ and $1 \le T$) and Theorem 2 ($1 \le M$ and $M(T + d_j + 1) \le N$).
-/

public section

namespace Papers.arxiv_2404_02251

open Finset

/-! ### 1. Even-Moment Combinatorial Bound (Theorem 1) -/

section Theorem1

/-- Even-moment pairing bound `(M * (k - 1)) ^ (k / 2)` when `k` is even (returning `1` at
`k = 0`) and `0` when `k` is odd. -/
@[expose] noncomputable def evenMomentBound (M k : ℕ) : ℝ :=
  if Even k then ((M : ℝ) * ((k : ℝ) - 1)) ^ (k / 2) else 0

/-- Defining equation for `evenMomentBound`. -/
theorem evenMomentBound_def (M k : ℕ) :
    evenMomentBound M k = if Even k then ((M : ℝ) * ((k : ℝ) - 1)) ^ (k / 2) else 0 :=
  rfl

@[simp]
theorem evenMomentBound_zero (M : ℕ) : evenMomentBound M 0 = 1 := by
  simp [evenMomentBound_def]

theorem evenMomentBound_of_odd {M k : ℕ} (hk : Odd k) : evenMomentBound M k = 0 := by
  simp [evenMomentBound_def, Nat.not_even_iff_odd.mpr hk]

theorem evenMomentBound_eq_rpow (M k : ℕ) :
    evenMomentBound M k =
      if Even k then ((M : ℝ) * ((k : ℝ) - 1)) ^ ((k : ℝ) / 2) else 0 := by
  rw [evenMomentBound_def]
  split_ifs with hev
  · rcases hev with ⟨m, rfl⟩
    have hpow : (((m + m : ℕ) : ℝ) / 2) = (m : ℝ) := by push_cast; ring
    have hdiv : (m + m) / 2 = m := by omega
    rw [hpow, hdiv, Real.rpow_natCast]
  · rfl

theorem evenMomentBound_nonneg (M k : ℕ) : 0 ≤ evenMomentBound M k := by
  rw [evenMomentBound_def]
  split_ifs with hev
  · rcases k with _ | _ | k
    · simp
    · exfalso; exact (Nat.not_even_iff_odd.mpr odd_one) hev
    · have hbase : 0 ≤ (M : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) := by
        have hk1 : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 2)
        exact mul_nonneg (Nat.cast_nonneg M) (sub_nonneg.mpr hk1)
      exact pow_nonneg hbase _
  · exact le_rfl

private def EvenFibers (M k : ℕ) : Type :=
  { d : Fin k → Fin M // ∀ x : Fin M, Even ((univ.filter fun i ↦ d i = x).card) }

private instance (M k : ℕ) : Fintype (EvenFibers M k) :=
  inferInstanceAs (Fintype
    { d : Fin k → Fin M // ∀ x : Fin M, Even ((univ.filter fun i ↦ d i = x).card) })

private lemma card_evenFibers_le (M m : ℕ) :
    Fintype.card (EvenFibers M (2 * m)) ≤ (M * (2 * m - 1)) ^ m := by
  induction m with
  | zero =>
    have hsub : Subsingleton (EvenFibers M 0) :=
      ⟨fun a b ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i)⟩
    simpa using Fintype.card_le_one_iff_subsingleton.mpr hsub
  | succ m ih =>
    let i₀ : Fin (2 * (m + 1)) := ⟨0, by omega⟩
    have hpair : ∀ d : EvenFibers M (2 * (m + 1)),
        ∃ j : Fin (2 * (m + 1)), j ≠ i₀ ∧ d.1 j = d.1 i₀ := fun d ↦ by
      set F := univ.filter fun j : Fin (2 * (m + 1)) ↦ d.1 j = d.1 i₀
      have hi₀ : i₀ ∈ F := mem_filter.mpr ⟨mem_univ _, rfl⟩
      have hpos : 0 < F.card := card_pos.mpr ⟨i₀, hi₀⟩
      have hev : Even F.card := d.2 (d.1 i₀)
      have hge2 : 2 ≤ F.card := by
        rcases hev with ⟨r, hr⟩
        omega
      have herase : 0 < (F.erase i₀).card := by
        rw [card_erase_of_mem hi₀]
        omega
      obtain ⟨j, hj⟩ := card_pos.mp herase
      rw [mem_erase, mem_filter] at hj
      exact ⟨j, hj.1, hj.2.2⟩
    let jOf : EvenFibers M (2 * (m + 1)) → Fin (2 * (m + 1)) := fun d ↦
      (univ.filter fun j : Fin (2 * (m + 1)) ↦ j ≠ i₀ ∧ d.1 j = d.1 i₀).min'
        (by obtain ⟨j, hj1, hj2⟩ := hpair d; exact ⟨j, mem_filter.mpr ⟨mem_univ _, hj1, hj2⟩⟩)
    have hjOf_spec : ∀ d, jOf d ≠ i₀ ∧ d.1 (jOf d) = d.1 i₀ := fun d ↦ by
      have hmem := min'_mem (univ.filter fun j : Fin (2 * (m + 1)) ↦ j ≠ i₀ ∧ d.1 j = d.1 i₀)
        (by obtain ⟨j, hj1, hj2⟩ := hpair d; exact ⟨j, mem_filter.mpr ⟨mem_univ _, hj1, hj2⟩⟩)
      exact (mem_filter.mp hmem).2
    let pOf : EvenFibers M (2 * (m + 1)) → Fin (2 * m + 1) := fun d ↦
      ⟨(jOf d).1 - 1, by
        have hj0 : 0 < (jOf d).1 := Nat.pos_of_ne_zero fun h0 ↦
          (hjOf_spec d).1 (Fin.ext h0)
        omega⟩
    have hpOf_succ : ∀ d, (pOf d).succ = jOf d := fun d ↦ by
      ext
      have hj0 : 0 < (jOf d).1 := Nat.pos_of_ne_zero fun h0 ↦ (hjOf_spec d).1 (Fin.ext h0)
      change (jOf d).1 - 1 + 1 = (jOf d).1
      omega
    let rem (p : Fin (2 * m + 1)) : Fin (2 * m) → Fin (2 * (m + 1)) := fun i ↦
      Fin.cast (by omega) (p.succAbove i).succ
    have hrem_inj : ∀ p, Function.Injective (rem p) := fun p a b hab ↦ by
      have hv : ((p.succAbove a).succ : ℕ) = ((p.succAbove b).succ : ℕ) := by
        simpa [rem] using congrArg Fin.val hab
      exact Fin.succAbove_right_injective (Fin.succ_injective _ (Fin.ext hv))
    have hrem_ne0 : ∀ p i, rem p i ≠ i₀ := fun p i h ↦ by
      have := congrArg Fin.val h
      simp [rem, i₀] at this
    have hrem_nep : ∀ d i, rem (pOf d) i ≠ jOf d := fun d i h ↦ by
      have h1 : (pOf d).succAbove i = pOf d := by
        have hv : ((pOf d).succAbove i).1 + 1 = (jOf d).1 := by
          simpa [rem] using congrArg Fin.val h
        have hv2 : ((pOf d).succAbove i).1 + 1 = (pOf d).succ.1 := by
          rw [hpOf_succ]
          exact hv
        exact Fin.ext (by simp [Fin.val_succ] at hv2; omega)
      exact Fin.succAbove_ne (pOf d) i h1
    have hev_rem : ∀ d : EvenFibers M (2 * (m + 1)), ∀ y : Fin M,
        Even ((univ.filter fun i : Fin (2 * m) ↦ d.1 (rem (pOf d) i) = y).card) := fun d y ↦ by
      set Sfull := univ.filter fun k : Fin (2 * (m + 1)) ↦ d.1 k = y
      set Srem := univ.filter fun i : Fin (2 * m) ↦ d.1 (rem (pOf d) i) = y
      have hcard_img : Srem.card = (Srem.image (rem (pOf d))).card :=
        (card_image_of_injective _ (hrem_inj (pOf d))).symm
      by_cases hy : y = d.1 i₀
      · subst hy
        have himg : Srem.image (rem (pOf d)) = Sfull \ {i₀, jOf d} := by
          ext k
          simp only [mem_image, mem_filter, mem_univ, true_and, mem_sdiff, mem_insert,
            mem_singleton, Srem, Sfull]
          constructor
          · rintro ⟨i, hi, rfl⟩
            exact ⟨hi, fun h ↦ by
              rcases h with h0 | hj
              · exact hrem_ne0 (pOf d) i h0
              · exact hrem_nep d i hj⟩
          · rintro ⟨hk, hne⟩
            have hne0 : k ≠ i₀ := fun h ↦ hne (Or.inl h)
            have hnej : k ≠ jOf d := fun h ↦ hne (Or.inr h)
            have hkpos : 0 < k.1 := Nat.pos_of_ne_zero fun h0 ↦ hne0 (Fin.ext h0)
            let q : Fin (2 * m + 1) := ⟨k.1 - 1, by omega⟩
            have hq_succ : Fin.cast (by omega : (2 * m + 1) + 1 = 2 * (m + 1)) q.succ = k := by
              ext; simp [q]; omega
            have hqp : q ≠ pOf d := fun h ↦ hnej <| by
              rw [← hq_succ, h, ← hpOf_succ]
              ext; simp
            obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hqp
            refine ⟨i, ?_, ?_⟩
            · have hrem_eq : rem (pOf d) i = k := by
                ext; simpa [rem, hi] using congrArg Fin.val hq_succ
              rwa [hrem_eq]
            · ext; simpa [rem, hi] using congrArg Fin.val hq_succ
        have hsub : {i₀, jOf d} ⊆ Sfull := by
          intro k hk
          simp only [mem_insert, mem_singleton] at hk
          rcases hk with rfl | rfl
          · exact mem_filter.mpr ⟨mem_univ _, rfl⟩
          · exact mem_filter.mpr ⟨mem_univ _, (hjOf_spec d).2⟩
        have hcard2 : ({i₀, jOf d} : Finset (Fin (2 * (m + 1)))).card = 2 :=
          card_pair (hjOf_spec d).1.symm
        have hdiff := card_sdiff_add_card_eq_card hsub
        rw [himg] at hcard_img
        rw [← hcard_img, hcard2] at hdiff
        have hev_full : Even Sfull.card := by simpa [Sfull] using d.2 (d.1 i₀)
        rcases hev_full with ⟨r, hr⟩
        have hsr : Srem.card = 2 * (r - 1) := by omega
        exact hsr ▸ ⟨r - 1, by ring⟩
      · have himg : Srem.image (rem (pOf d)) = Sfull := by
          ext k
          simp only [mem_image, mem_filter, mem_univ, true_and, Srem, Sfull]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact hi
          · intro hk
            have hne0 : k ≠ i₀ := fun h ↦ hy (by subst h; exact hk.symm)
            have hnej : k ≠ jOf d := fun h ↦
              hy (by subst h; exact ((hjOf_spec d).2.symm.trans hk).symm)
            have hkpos : 0 < k.1 := Nat.pos_of_ne_zero fun h0 ↦ hne0 (Fin.ext h0)
            let q : Fin (2 * m + 1) := ⟨k.1 - 1, by omega⟩
            have hq_succ : Fin.cast (by omega : (2 * m + 1) + 1 = 2 * (m + 1)) q.succ = k := by
              ext; simp [q]; omega
            have hqp : q ≠ pOf d := fun h ↦ hnej <| by
              rw [← hq_succ, h, ← hpOf_succ]
              ext; simp
            obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hqp
            refine ⟨i, ?_, ?_⟩
            · have hrem_eq : rem (pOf d) i = k := by
                ext; simpa [rem, hi] using congrArg Fin.val hq_succ
              rwa [hrem_eq]
            · ext; simpa [rem, hi] using congrArg Fin.val hq_succ
        rw [himg] at hcard_img
        rw [hcard_img]
        have hev := d.2 y
        simpa [Sfull] using hev
    let Φ : EvenFibers M (2 * (m + 1)) → Fin M × Fin (2 * m + 1) × EvenFibers M (2 * m) :=
      fun d ↦ (d.1 i₀, pOf d, ⟨fun i ↦ d.1 (rem (pOf d) i), hev_rem d⟩)
    have hΦ_inj : Function.Injective Φ := fun d₁ d₂ heq ↦ by
      have hx : d₁.1 i₀ = d₂.1 i₀ := congrArg Prod.fst heq
      have hp : pOf d₁ = pOf d₂ := congrArg (fun z ↦ z.2.1) heq
      have hj : jOf d₁ = jOf d₂ := by rw [← hpOf_succ d₁, ← hpOf_succ d₂, hp]
      have hdr : ∀ i : Fin (2 * m), d₁.1 (rem (pOf d₁) i) = d₂.1 (rem (pOf d₂) i) := fun i ↦
        congrFun (congrArg Subtype.val (congrArg (fun z ↦ z.2.2) heq)) i
      apply Subtype.ext
      funext k
      by_cases hk0 : k = i₀
      · subst hk0; exact hx
      · by_cases hkj : k = jOf d₁
        · subst hkj
          calc d₁.1 (jOf d₁) = d₁.1 i₀ := (hjOf_spec d₁).2
            _ = d₂.1 i₀ := hx
            _ = d₂.1 (jOf d₂) := (hjOf_spec d₂).2.symm
            _ = d₂.1 (jOf d₁) := by rw [hj]
        · have hkpos : 0 < k.1 := Nat.pos_of_ne_zero fun h0 ↦ hk0 (Fin.ext h0)
          let q : Fin (2 * m + 1) := ⟨k.1 - 1, by omega⟩
          have hq_succ : Fin.cast (by omega : (2 * m + 1) + 1 = 2 * (m + 1)) q.succ = k := by
            ext; simp [q]; omega
          have hqp : q ≠ pOf d₁ := fun h ↦ hkj <| by
            rw [← hq_succ, h, ← hpOf_succ]
            ext; simp
          obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hqp
          have hrem_eq : rem (pOf d₁) i = k := by
            ext; simpa [rem, hi] using congrArg Fin.val hq_succ
          rw [← hrem_eq, hdr i, hp]
    have hcard_le := Fintype.card_le_of_injective Φ hΦ_inj
    simp only [Fintype.card_prod, Fintype.card_fin] at hcard_le
    have hmul_le : M * ((2 * m + 1) * Fintype.card (EvenFibers M (2 * m))) ≤
        (M * (2 * (m + 1) - 1)) ^ (m + 1) := by
      have hpow_le : (M * (2 * m - 1)) ^ m ≤ (M * (2 * (m + 1) - 1)) ^ m :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_left M (by omega)) m
      calc M * ((2 * m + 1) * Fintype.card (EvenFibers M (2 * m)))
          ≤ M * ((2 * m + 1) * (M * (2 * m - 1)) ^ m) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ih)
        _ = (M * (2 * (m + 1) - 1)) * (M * (2 * m - 1)) ^ m := by
            rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]; ring
        _ ≤ (M * (2 * (m + 1) - 1)) * (M * (2 * (m + 1) - 1)) ^ m :=
            Nat.mul_le_mul_left _ hpow_le
        _ = (M * (2 * (m + 1) - 1)) ^ (m + 1) := by rw [pow_succ']
    exact hcard_le.trans hmul_le

private lemma binary_sq_eq_one {s : ℕ → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1) (i : ℕ) :
    s i ^ 2 = 1 := by
  rcases hs i with h | h <;> simp [h]

private lemma binary_pow_mod_two {s : ℕ → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1) (i e : ℕ) :
    s i ^ e = if Odd e then s i else 1 := by
  rcases Nat.even_or_odd e with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have he : ¬ Odd (r + r) := Nat.not_odd_iff_even.mpr ⟨r, rfl⟩
    rw [ite_eq_right he, show r + r = 2 * r by omega, pow_mul, binary_sq_eq_one hs i, one_pow]
  · have ho : Odd (2 * r + 1) := ⟨r, rfl⟩
    rw [ite_eq_left ho, pow_succ, pow_mul, binary_sq_eq_one hs i, one_pow, one_mul]

/-- **Moment bound for `±1` sequences (absolute-value form)**: for any binary sequence
`s : ℕ → {-1, 1}`, positive integers `1 ≤ M`, `1 ≤ T` with `T + M ≤ N`, and `k : ℕ`,
$$
  \left|\frac{1}{T} \sum_{i = 1}^T \left(\sum_{n = 1}^M s(i + n)\right)^k\right|
  \le \mathrm{evenMomentBound}\, M\, k + \frac{M^k \max_{1 \le r \le k} \theta_r(s, N)}{T}.
$$ -/
theorem abs_moment_bound_of_binary {s : ℕ → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1)
    {N M T k : ℕ} (hM : 1 ≤ M) (hT : 1 ≤ T) (hTMN : T + M ≤ N) :
    |(T : ℝ)⁻¹ * ∑ i ∈ Icc 1 T, (∑ n ∈ Icc 1 M, s (i + n)) ^ k| ≤
      evenMomentBound M k + (M : ℝ) ^ k * maxCombinedCorrelation s N k / T := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hM_nn : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  rcases eq_or_ne k 0 with rfl | hk0
  · have hsum1 : ∑ i ∈ Icc 1 T, (∑ n ∈ Icc 1 M, s (i + n)) ^ 0 = (T : ℝ) := by
      simp [Nat.card_Icc]
    rw [hsum1, inv_mul_cancel₀ hT_pos.ne', abs_one, evenMomentBound_zero,
      maxCombinedCorrelation_zero, mul_zero, zero_div, add_zero]
  · have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hshift : ∀ i : ℕ, (∑ n ∈ Icc 1 M, s (i + n)) = ∑ x : Fin M, s (i + (x.1 + 1)) :=
      fun i ↦ sum_bij (fun n hn ↦ ⟨n - 1, by simp only [mem_Icc] at hn; omega⟩)
        (fun _ _ ↦ mem_univ _)
        (fun a₁ ha₁ a₂ ha₂ h ↦ by
          simp only [mem_Icc] at ha₁ ha₂
          have hv := congrArg Fin.val h
          dsimp at hv
          omega)
        (fun x _ ↦ ⟨x.1 + 1, mem_coe.mpr (mem_Icc.mpr ⟨by omega, x.isLt⟩),
          Fin.ext (by simp)⟩)
        (fun n hn ↦ by simp only [mem_Icc] at hn; congr 1; dsimp; omega)
    have hpow_expand : (∑ i ∈ Icc 1 T, (∑ n ∈ Icc 1 M, s (i + n)) ^ k) =
        ∑ d : Fin k → Fin M, ∑ i ∈ Icc 1 T, ∏ j : Fin k, s (i + ((d j).1 + 1)) := by
      trans ∑ i ∈ Icc 1 T, ∑ d : Fin k → Fin M, ∏ j : Fin k, s (i + ((d j).1 + 1))
      · refine sum_congr rfl fun i _ ↦ ?_
        rw [hshift i, Finset.sum_pow', Fintype.piFinset_univ]
      · exact sum_comm
    let isEvenFiber : (Fin k → Fin M) → Prop := fun d ↦
      ∀ x : Fin M, Even ((univ.filter fun j : Fin k ↦ d j = x).card)
    classical
    have htri : |∑ i ∈ Icc 1 T, (∑ n ∈ Icc 1 M, s (i + n)) ^ k| ≤
        (∑ d ∈ univ.filter isEvenFiber, |∑ i ∈ Icc 1 T, ∏ j : Fin k, s (i + ((d j).1 + 1))|) +
        ∑ d ∈ univ.filter (fun d ↦ ¬ isEvenFiber d),
          |∑ i ∈ Icc 1 T, ∏ j : Fin k, s (i + ((d j).1 + 1))| := by
      rw [hpow_expand]
      refine (abs_sum_le_sum_abs _ _).trans_eq ?_
      exact (sum_filter_add_sum_filter_not univ isEvenFiber _).symm
    have hEvenPart :
        (∑ d ∈ univ.filter isEvenFiber, |∑ i ∈ Icc 1 T, ∏ j : Fin k, s (i + ((d j).1 + 1))|) ≤
          evenMomentBound M k * T := by
      have hterm : ∀ d : Fin k → Fin M,
          |∑ i ∈ Icc 1 T, ∏ j : Fin k, s (i + ((d j).1 + 1))| ≤ (T : ℝ) := fun d ↦ by
        calc |∑ i ∈ Icc 1 T, ∏ j : Fin k, s (i + ((d j).1 + 1))|
            ≤ ∑ i ∈ Icc 1 T, |∏ j : Fin k, s (i + ((d j).1 + 1))| := abs_sum_le_sum_abs _ _
          _ = ∑ _i ∈ Icc 1 T, (1 : ℝ) := sum_congr rfl fun i _ ↦ by
              rw [abs_prod]
              refine prod_eq_one fun j _ ↦ ?_
              rcases hs (i + ((d j).1 + 1)) with h | h <;> simp [h]
          _ = T := by simp [Nat.card_Icc]
      calc (∑ d ∈ univ.filter isEvenFiber, |∑ i ∈ Icc 1 T, ∏ j : Fin k, s (i + ((d j).1 + 1))|)
          ≤ ∑ _d ∈ univ.filter isEvenFiber, (T : ℝ) := sum_le_sum fun d _ ↦ hterm d
        _ = ((univ.filter isEvenFiber).card : ℝ) * T := by simp
        _ ≤ evenMomentBound M k * T := by
            refine mul_le_mul_of_nonneg_right ?_ hT_pos.le
            by_cases hev : Even k
            · rcases hev with ⟨m, rfl⟩
              have hm_pos : 1 ≤ m := by
                by_contra hm0
                have : m = 0 := by omega
                subst this
                exact hk0 rfl
              have hcard_eq : (univ.filter isEvenFiber).card =
                  Fintype.card (EvenFibers M (m + m)) := by
                rw [← Fintype.card_subtype isEvenFiber]
                exact Fintype.card_congr ⟨fun x ↦ ⟨x.1, x.2⟩, fun x ↦ ⟨x.1, x.2⟩,
                  fun _ ↦ rfl, fun _ ↦ rfl⟩
              have hsub_cast : ((2 * m - 1 : ℕ) : ℝ) = ((2 * m : ℕ) : ℝ) - 1 := by
                rw [Nat.cast_sub (by omega), Nat.cast_one]
              rw [hcard_eq, show m + m = 2 * m by omega, evenMomentBound_def,
                ite_eq_left (even_two_mul m), show 2 * m / 2 = m by omega, ← hsub_cast]
              exact_mod_cast card_evenFibers_le M m
            · have hempty : univ.filter isEvenFiber = ∅ := by
                rw [eq_empty_iff_forall_notMem]
                intro d hd
                have hsum : (∑ x : Fin M, (univ.filter fun j : Fin k ↦ d j = x).card) = k := by
                  rw [← card_biUnion]
                  · have hunion : univ.biUnion (fun x : Fin M ↦
                          univ.filter fun j : Fin k ↦ d j = x) =
                        (univ : Finset (Fin k)) := by
                      ext j; simp
                    rw [hunion, card_fin]
                  · intro x _ y _ hxy
                    rw [Function.onFun, disjoint_filter]
                    intro j _ h1 h2
                    exact hxy (h1.symm.trans h2)
                have hev_sum : Even k := by
                  rw [← hsum]
                  exact Finset.even_sum _ fun x _ ↦ (mem_filter.mp hd).2 x
                exact hev hev_sum
              rw [hempty, card_empty, Nat.cast_zero]
              exact evenMomentBound_nonneg M k
    have hOddPart :
        (∑ d ∈ univ.filter (fun d ↦ ¬ isEvenFiber d),
            |∑ i ∈ Icc 1 T, ∏ j : Fin k, s (i + ((d j).1 + 1))|) ≤
          (M : ℝ) ^ k * maxCombinedCorrelation s N k := by
      have hterm : ∀ d ∈ univ.filter (fun d ↦ ¬ isEvenFiber d),
          |∑ i ∈ Icc 1 T, ∏ j : Fin k, s (i + ((d j).1 + 1))| ≤
            maxCombinedCorrelation s N k := fun d hd ↦ by
        have hnot := (mem_filter.mp hd).2
        simp only [isEvenFiber, not_forall, Nat.not_even_iff_odd] at hnot
        set odds : Finset (Fin M) := univ.filter fun x : Fin M ↦
          Odd ((univ.filter fun j : Fin k ↦ d j = x).card)
        have hodds_ne : odds.Nonempty := by
          obtain ⟨x, hx⟩ := hnot
          exact ⟨x, mem_filter.mpr ⟨mem_univ x, hx⟩⟩
        set r := odds.card
        have hr1 : 1 ≤ r := card_pos.mpr hodds_ne
        have hrk : r ≤ k := by
          calc r = ∑ _x ∈ odds, 1 := by rw [sum_const, smul_eq_mul, mul_one]
            _ ≤ ∑ x ∈ odds, (univ.filter fun j : Fin k ↦ d j = x).card := sum_le_sum fun x hx ↦ by
                have hodd := (mem_filter.mp hx).2
                exact Odd.pos hodd
            _ ≤ ∑ x : Fin M, (univ.filter fun j : Fin k ↦ d j = x).card :=
                sum_le_sum_of_subset (subset_univ _)
            _ = k := by
                rw [← card_biUnion]
                · have hunion : univ.biUnion (fun x : Fin M ↦
                          univ.filter fun j : Fin k ↦ d j = x) =
                        (univ : Finset (Fin k)) := by
                      ext j; simp
                  rw [hunion, card_fin]
                · intro x _ y _ hxy
                  rw [Function.onFun, disjoint_filter]
                  intro j _ h1 h2
                  exact hxy (h1.symm.trans h2)
        let emb : Fin r ↪o Fin M := odds.orderEmbOfFin rfl
        let d' : Fin r → ℕ := fun m ↦ (emb m).1 + 1
        have hd'_mono : StrictMono d' := fun a b hab ↦
          Nat.succ_lt_succ (emb.strictMono hab)
        have hd'_leM : ∀ m : Fin r, d' m ≤ M := fun m ↦ (emb m).isLt
        have hd'_ltN : ∀ m : Fin r, d' m < N := fun m ↦
          lt_of_le_of_lt (hd'_leM m) (by omega)
        have hrange : ∀ i ∈ Icc 1 T, ∀ m : Fin r, 1 ≤ 1 * i + d' m ∧ 1 * i + d' m ≤ N :=
          fun i hi m ↦ by
            simp only [mem_Icc] at hi
            have hm := hd'_leM m
            omega
        have hprod_eq : ∀ i : ℕ,
            (∏ j : Fin k, s (i + ((d j).1 + 1))) = ∏ m : Fin r, s (1 * i + d' m) := fun i ↦ by
          have hfib : (∏ j : Fin k, s (i + ((d j).1 + 1))) =
              ∏ x : Fin M, s (i + (x.1 + 1)) ^ (univ.filter fun j : Fin k ↦ d j = x).card := by
            rw [← prod_fiberwise_of_maps_to (s := univ) (t := univ) (g := d) (fun _ _ ↦ mem_univ _)]
            refine prod_congr rfl fun x _ ↦ ?_
            rw [prod_congr rfl fun j hj ↦ by rw [(mem_filter.mp hj).2], prod_const]
          rw [hfib]
          have hpow_odds : (∏ x : Fin M, s (i + (x.1 + 1)) ^
                (univ.filter fun j : Fin k ↦ d j = x).card) =
              ∏ x ∈ odds, s (i + (x.1 + 1)) := by
            have h1 : ∀ x : Fin M,
                s (i + (x.1 + 1)) ^ (univ.filter fun j : Fin k ↦ d j = x).card =
                  if x ∈ odds then s (i + (x.1 + 1)) else 1 := fun x ↦ by
              rw [binary_pow_mod_two hs]
              simp [odds]
            simp_rw [h1, prod_ite_mem, univ_inter]
          rw [hpow_odds]
          have himg : univ.image emb = odds :=
            eq_of_subset_of_card_le (fun _ hm ↦ by
              obtain ⟨m, _, rfl⟩ := mem_image.mp hm; exact orderEmbOfFin_mem _ rfl m)
              (by rw [card_image_of_injective _ emb.injective, card_fin])
          refine (prod_bij (fun m _ ↦ emb m) (fun m _ ↦ orderEmbOfFin_mem _ rfl m)
            (fun _ _ _ _ h ↦ emb.injective h)
            (fun x hx ↦ by
              rw [← himg, mem_image] at hx
              obtain ⟨m, _, hm⟩ := hx
              exact ⟨m, mem_univ m, hm⟩)
            fun m _ ↦ by simp [d', one_mul]).symm
        simp_rw [hprod_eq]
        exact (abs_sum_prod_le_combinedCorrelation s le_rfl (by omega : T ≤ N) hd'_mono hd'_ltN
          hrange).trans (combinedCorrelation_le_maxCombinedCorrelation s N hr1 hrk)
      calc (∑ d ∈ univ.filter (fun d ↦ ¬ isEvenFiber d),
              |∑ i ∈ Icc 1 T, ∏ j : Fin k, s (i + ((d j).1 + 1))|)
          ≤ ∑ _d ∈ univ.filter (fun d ↦ ¬ isEvenFiber d), maxCombinedCorrelation s N k :=
            sum_le_sum hterm
        _ = ((univ.filter (fun d ↦ ¬ isEvenFiber d)).card : ℝ) * maxCombinedCorrelation s N k := by
            simp
        _ ≤ (M : ℝ) ^ k * maxCombinedCorrelation s N k := by
            refine mul_le_mul_of_nonneg_right ?_ (maxCombinedCorrelation_nonneg s N k)
            have hcard : (univ.filter (fun d : Fin k → Fin M ↦ ¬ isEvenFiber d)).card ≤ M ^ k := by
              calc _ ≤ (univ : Finset (Fin k → Fin M)).card := card_filter_le _ _
                _ = M ^ k := by simp
            exact_mod_cast hcard
    rw [abs_mul, abs_of_pos (inv_pos.mpr hT_pos)]
    calc (T : ℝ)⁻¹ * |∑ i ∈ Icc 1 T, (∑ n ∈ Icc 1 M, s (i + n)) ^ k|
        ≤ (T : ℝ)⁻¹ * (evenMomentBound M k * T + (M : ℝ) ^ k * maxCombinedCorrelation s N k) :=
          mul_le_mul_of_nonneg_left (htri.trans (add_le_add hEvenPart hOddPart))
            (inv_pos.mpr hT_pos).le
      _ = evenMomentBound M k + (M : ℝ) ^ k * maxCombinedCorrelation s N k / T := by
          field_simp [hT_pos.ne']

/-- **Moment bound for `±1` sequences**: upper bound on the empirical `k`-th moment of
length-`M` block sums over `1 ≤ i ≤ T` under `1 ≤ M`, `1 ≤ T`, and `T + M ≤ N`. -/
theorem moment_bound_of_binary {s : ℕ → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1)
    {N M T k : ℕ} (hM : 1 ≤ M) (hT : 1 ≤ T) (hTMN : T + M ≤ N) :
    (T : ℝ)⁻¹ * ∑ i ∈ Icc 1 T, (∑ n ∈ Icc 1 M, s (i + n)) ^ k ≤
      evenMomentBound M k + (M : ℝ) ^ k * maxCombinedCorrelation s N k / T :=
  (le_abs_self _).trans (abs_moment_bound_of_binary hs hM hT hTMN)

/-- **Counterexample showing necessity of `T + M ≤ N` in the binary moment bound**:
without an upper bound linking `T` and `M` to the period `N`, the moment inequality fails for
every `N ≥ 1` (take `s ≡ 1` of period `N`, `M = 1`, `k = 1`, and `T = 2 * N`, giving
`LHS = 1 > 1/2 = RHS`). -/
theorem bounds_moments_counterexample {N : ℕ} (hN : 1 ≤ N) :
    let s : ℕ → ℝ := fun _ ↦ 1
    let M := 1
    let T := 2 * N
    let k := 1
    (∀ i, s i = 1 ∨ s i = -1) ∧ (∀ i, s (i + N) = s i) ∧ M ≤ N ∧
      evenMomentBound M k + (M : ℝ) ^ k * maxCombinedCorrelation s N k / T <
        (T : ℝ)⁻¹ * ∑ i ∈ Icc 1 T, (∑ n ∈ Icc 1 M, s (i + n)) ^ k := by
  intro s M T k
  have hs : ∀ i, s i = 1 ∨ s i = -1 := fun _ ↦ Or.inl rfl
  have hper : ∀ i, s (i + N) = s i := fun _ ↦ rfl
  have hθ1 : combinedCorrelation s N 1 = (N : ℝ) := by
    refine le_antisymm ?_ ?_
    · refine combinedCorrelation_le (Nat.cast_nonneg N) fun L T' d _ hT'N _ _ _ ↦ ?_
      have hsum : (∑ i ∈ Icc 1 T', ∏ j : Fin 1, s (L * i + d j)) = (T' : ℝ) := by
        simp [s, Nat.card_Icc]
      rw [hsum, abs_of_nonneg (Nat.cast_nonneg T')]
      exact Nat.cast_le.mpr hT'N
    · have h1 := abs_sum_prod_le_combinedCorrelation s (N := N) (k := 1) (L := 1) (T := N)
        (d := fun _ ↦ 0) le_rfl le_rfl
        (fun a b hab ↦ False.elim (hab.ne (Subsingleton.elim a b)))
        (fun _ ↦ hN) (fun i hi _ ↦ by simp only [mem_Icc] at hi; omega)
      have hsum : (∑ i ∈ Icc 1 N, ∏ _j : Fin 1, s (1 * i + 0)) = (N : ℝ) := by
        simp [s, Nat.card_Icc]
      rw [hsum, abs_of_nonneg (Nat.cast_nonneg N)] at h1
      exact h1
  have hmax : maxCombinedCorrelation s N 1 = (N : ℝ) := by
    rw [maxCombinedCorrelation_eq_sup' s N le_rfl]
    simp [Icc_self, hθ1]
  have hLHS : (T : ℝ)⁻¹ * ∑ i ∈ Icc 1 T, (∑ n ∈ Icc 1 M, s (i + n)) ^ k = 1 := by
    have hsum : ∑ i ∈ Icc 1 (2 * N), (∑ _n ∈ Icc 1 1, (1 : ℝ)) ^ 1 = ((2 * N : ℕ) : ℝ) := by
      simp [Nat.card_Icc]
    dsimp only [T, M, k, s]
    rw [hsum, inv_mul_cancel₀ (by positivity)]
  have hRHS : evenMomentBound M k + (M : ℝ) ^ k * maxCombinedCorrelation s N k / T = 1 / 2 := by
    dsimp only [M, k, T]
    rw [evenMomentBound_of_odd odd_one, hmax, zero_add, Nat.cast_one, one_pow, one_mul,
      Nat.cast_mul, Nat.cast_ofNat]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hN0]
  refine ⟨hs, hper, hN, ?_⟩
  rw [hLHS, hRHS]
  norm_num

end Theorem1

/-! ### 2. Product-Moment Bounds for Block-Normalized Sequences (Theorem 2) -/

section Theorem2

/-- **Product-moment bound for block-normalized sequences**: for `blockGaussianSeq s M`, under
`1 ≤ M`, `1 ≤ T`, `1 ≤ k`, `StrictMono d`, and `∀ j, M * (T + d j + 1) ≤ N`, the empirical
product moment of order `k` satisfies the sharp bound
`≤ (M : ℝ) ^ ((k : ℝ) / 2) * combinedCorrelation s N k / T`, and hence also the pairing-plus-
correlation bound
`≤ (if Even k then ((k : ℝ) - 1) ^ ((k : ℝ) / 2) else 0) +
    (M : ℝ) ^ ((k : ℝ) / 2) * maxCombinedCorrelation s N k / T`. -/
theorem blockGaussianSeq_product_moment_bound (s : ℕ → ℝ) {N M T k : ℕ}
    (hM : 1 ≤ M) (hT : 1 ≤ T) (hk : 1 ≤ k) {d : Fin k → ℕ} (hd_mono : StrictMono d)
    (hMN : ∀ j : Fin k, M * (T + d j + 1) ≤ N) :
    |(T : ℝ)⁻¹ * ∑ i ∈ Icc 1 T, ∏ j : Fin k, blockGaussianSeq s M (i + d j)| ≤
      (M : ℝ) ^ ((k : ℝ) / 2) * combinedCorrelation s N k / T ∧
    |(T : ℝ)⁻¹ * ∑ i ∈ Icc 1 T, ∏ j : Fin k, blockGaussianSeq s M (i + d j)| ≤
      (if Even k then ((k : ℝ) - 1) ^ ((k : ℝ) / 2) else 0) +
        (M : ℝ) ^ ((k : ℝ) / 2) * maxCombinedCorrelation s N k / T := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsqrt_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM_pos
  have hj0 : Fin k := ⟨0, hk⟩
  have hTN : T ≤ N := by
    calc T ≤ 1 * (T + d hj0 + 1) := by omega
      _ ≤ M * (T + d hj0 + 1) := Nat.mul_le_mul_right _ hM
      _ ≤ N := hMN hj0
  have hshift : ∀ a : ℕ, (∑ n ∈ Icc 1 M, s (n + a * M)) = ∑ n : Fin M, s (a * M + (n.1 + 1)) :=
    fun a ↦ sum_bij (fun n hn ↦ ⟨n - 1, by simp only [mem_Icc] at hn; omega⟩)
      (fun _ _ ↦ mem_univ _)
      (fun a₁ ha₁ a₂ ha₂ h ↦ by
        simp only [mem_Icc] at ha₁ ha₂
        have hv := congrArg Fin.val h
        dsimp at hv
        omega)
      (fun x _ ↦ ⟨x.1 + 1, mem_coe.mpr (mem_Icc.mpr ⟨by omega, x.isLt⟩),
        Fin.ext (by simp)⟩)
      (fun n hn ↦ by simp only [mem_Icc] at hn; congr 1; dsimp; omega)
  have hprod_expand : ∀ i : ℕ, (∏ j : Fin k, blockGaussianSeq s M (i + d j)) =
      (Real.sqrt M)⁻¹ ^ k *
        ∑ n : Fin k → Fin M, ∏ j : Fin k, s (M * i + (M * d j + (n j).1 + 1)) := fun i ↦ by
    simp_rw [blockGaussianSeq_def, prod_mul_distrib, prod_const, card_fin, hshift]
    congr 1
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun n _ ↦ prod_congr rfl fun j _ ↦ ?_
    congr 1
    ring
  have hsum_expand : (∑ i ∈ Icc 1 T, ∏ j : Fin k, blockGaussianSeq s M (i + d j)) =
      (Real.sqrt M)⁻¹ ^ k * ∑ n : Fin k → Fin M,
        ∑ i ∈ Icc 1 T, ∏ j : Fin k, s (M * i + (M * d j + (n j).1 + 1)) := by
    simp_rw [hprod_expand, ← mul_sum]
    rw [sum_comm]
  have hterm_le : ∀ n : Fin k → Fin M,
      |∑ i ∈ Icc 1 T, ∏ j : Fin k, s (M * i + (M * d j + (n j).1 + 1))| ≤
        combinedCorrelation s N k := fun n ↦ by
    let c : Fin k → ℕ := fun j ↦ M * d j + (n j).1 + 1
    have hc_mono : StrictMono c := fun j₁ j₂ hj ↦ by
      have hd12 : d j₁ + 1 ≤ d j₂ := hd_mono hj
      have hn1 : (n j₁).1 + 1 ≤ M := (n j₁).isLt
      have h1 : M * d j₁ + (n j₁).1 + 1 ≤ M * d j₁ + M := by omega
      have h2 : M * d j₁ + M = M * (d j₁ + 1) := by ring
      have h3 : M * (d j₁ + 1) ≤ M * d j₂ := Nat.mul_le_mul_left M hd12
      dsimp [c]
      omega
    have hc_lt : ∀ j : Fin k, c j < N := fun j ↦ by
      have hnj : (n j).1 + 1 ≤ M := (n j).isLt
      have h1 : c j ≤ M * d j + M := by dsimp [c]; omega
      have h2 : 1 ≤ M * T := Nat.mul_pos hM hT
      have h3 : M * (T + d j + 1) = M * T + M * d j + M := by ring
      have := hMN j
      omega
    have hrange : ∀ i ∈ Icc 1 T, ∀ j : Fin k, 1 ≤ M * i + c j ∧ M * i + c j ≤ N :=
      fun i hi j ↦ by
        simp only [mem_Icc] at hi
        have hnj : (n j).1 + 1 ≤ M := (n j).isLt
        have h1 : M * i + c j ≤ M * T + M * d j + M := by
          have := Nat.mul_le_mul_left M hi.2
          dsimp [c]
          omega
        have h2 : M * T + M * d j + M = M * (T + d j + 1) := by ring
        exact ⟨by dsimp [c]; omega, (h1.trans_eq h2).trans (hMN j)⟩
    exact abs_sum_prod_le_combinedCorrelation s hM hTN hc_mono hc_lt hrange
  have hsqrt_pow : (Real.sqrt M)⁻¹ ^ k * (M : ℝ) ^ k = (M : ℝ) ^ ((k : ℝ) / 2) := by
    have hmul1 : (Real.sqrt M)⁻¹ * (M : ℝ) = Real.sqrt M := by
      calc (Real.sqrt M)⁻¹ * (M : ℝ)
          = (Real.sqrt M)⁻¹ * (Real.sqrt M * Real.sqrt M) := by
              congr 1
              exact (Real.mul_self_sqrt hM_pos.le).symm
        _ = Real.sqrt M := by
              rw [← mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', one_mul]
    rw [← mul_pow, hmul1, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le]
    congr 1; ring
  have hsharp : |(T : ℝ)⁻¹ * ∑ i ∈ Icc 1 T, ∏ j : Fin k, blockGaussianSeq s M (i + d j)| ≤
      (M : ℝ) ^ ((k : ℝ) / 2) * combinedCorrelation s N k / T := by
    rw [hsum_expand, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hT_pos),
      abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hsqrt_pos.le) k)]
    have hsum_le : |∑ n : Fin k → Fin M,
          ∑ i ∈ Icc 1 T, ∏ j : Fin k, s (M * i + (M * d j + (n j).1 + 1))| ≤
        (M : ℝ) ^ k * combinedCorrelation s N k := by
      calc |∑ n : Fin k → Fin M, _|
          ≤ ∑ n : Fin k → Fin M,
              |∑ i ∈ Icc 1 T, ∏ j : Fin k, s (M * i + (M * d j + (n j).1 + 1))| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n : Fin k → Fin M, combinedCorrelation s N k :=
            sum_le_sum fun n _ ↦ hterm_le n
        _ = (M : ℝ) ^ k * combinedCorrelation s N k := by simp
    calc (T : ℝ)⁻¹ * ((Real.sqrt M)⁻¹ ^ k * |∑ n : Fin k → Fin M, _|)
        ≤ (T : ℝ)⁻¹ * ((Real.sqrt M)⁻¹ ^ k * ((M : ℝ) ^ k * combinedCorrelation s N k)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsum_le (pow_nonneg (inv_nonneg.mpr hsqrt_pos.le) k))
            (inv_pos.mpr hT_pos).le
      _ = ((Real.sqrt M)⁻¹ ^ k * (M : ℝ) ^ k) * combinedCorrelation s N k / T := by ring
      _ = (M : ℝ) ^ ((k : ℝ) / 2) * combinedCorrelation s N k / T := by rw [hsqrt_pow]
  refine ⟨hsharp, hsharp.trans ?_⟩
  have hev_nn : 0 ≤ (if Even k then ((k : ℝ) - 1) ^ ((k : ℝ) / 2) else 0) := by
    split_ifs
    · have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hk)
      exact Real.rpow_nonneg hk1 _
    · exact le_rfl
  have hθ_le : combinedCorrelation s N k ≤ maxCombinedCorrelation s N k :=
    combinedCorrelation_le_maxCombinedCorrelation s N hk le_rfl
  have hdiv_le : (M : ℝ) ^ ((k : ℝ) / 2) * combinedCorrelation s N k / T ≤
      (M : ℝ) ^ ((k : ℝ) / 2) * maxCombinedCorrelation s N k / T :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hθ_le (Real.rpow_nonneg hM_pos.le _))
      hT_pos.le
  linarith

/-- **Counterexample showing necessity of `M * (T + d j + 1) ≤ N` in the block product-moment
bound**: for `s ≡ 1` of period `N = 7`, `M = 7`, `T = 100`, `k = 1`, and `d = ![0]`, the
empirical product moment exceeds the stated pairing-plus-correlation bound. -/
theorem block_gaussian_moments_counterexample :
    let s : ℕ → ℝ := fun _ ↦ 1
    let N := 7
    let M := 7
    let T := 100
    let k := 1
    let d : Fin k → ℕ := ![0]
    (∀ i, s i = 1 ∨ s i = -1) ∧ (∀ i, s (i + N) = s i) ∧ M ≤ T ∧ StrictMono d ∧
      (∀ j, d j < T - M) ∧
      ((if Even k then ((k : ℝ) - 1) ^ ((k : ℝ) / 2) else 0) +
          (M : ℝ) ^ ((k : ℝ) / 2) * maxCombinedCorrelation s N k / T <
        |(T : ℝ)⁻¹ * ∑ i ∈ Icc 1 T, ∏ j : Fin k, blockGaussianSeq s M (i + d j)|) := by
  intro s N M T k d
  have hθ1 : combinedCorrelation s N 1 = 7 := by
    refine le_antisymm ?_ ?_
    · refine combinedCorrelation_le (by norm_num) fun L T' d' _ hT'N _ _ _ ↦ ?_
      have hsum : (∑ i ∈ Icc 1 T', ∏ j : Fin 1, s (L * i + d' j)) = (T' : ℝ) := by
        simp [s, Nat.card_Icc]
      rw [hsum, abs_of_nonneg (Nat.cast_nonneg T')]
      exact_mod_cast hT'N
    · have h1 := abs_sum_prod_le_combinedCorrelation s (N := 7) (k := 1) (L := 1) (T := 7)
        (d := fun _ ↦ 0) le_rfl le_rfl
        (fun a b hab ↦ False.elim (hab.ne (Subsingleton.elim a b)))
        (fun _ ↦ by omega) (fun i hi _ ↦ by simp only [mem_Icc] at hi; omega)
      have hsum : (∑ i ∈ Icc 1 7, ∏ _j : Fin 1, s (1 * i + 0)) = 7 := by
        simp [s, Nat.card_Icc]
      rw [hsum, abs_of_nonneg (by norm_num)] at h1
      exact h1
  have hmax : maxCombinedCorrelation s N 1 = 7 := by
    rw [maxCombinedCorrelation_eq_sup' s N le_rfl]
    simp [Icc_self, hθ1]
  have hS : ∀ i : ℕ, blockGaussianSeq s M i = Real.sqrt 7 := fun i ↦ by
    rw [blockGaussianSeq_def]
    have hsum : (∑ n ∈ Icc 1 7, s (n + i * 7)) = 7 := by simp [s, Nat.card_Icc]
    have h7 : (7 : ℝ) = Real.sqrt 7 * Real.sqrt 7 := (Real.mul_self_sqrt (by norm_num)).symm
    dsimp only [M]
    rw [hsum, Nat.cast_ofNat]
    calc (Real.sqrt 7)⁻¹ * (7 : ℝ)
        = (Real.sqrt 7)⁻¹ * (Real.sqrt 7 * Real.sqrt 7) := by rw [← h7]
      _ = Real.sqrt 7 := by
          rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne', one_mul]
  have hLHS : |(T : ℝ)⁻¹ * ∑ i ∈ Icc 1 T, ∏ j : Fin k, blockGaussianSeq s M (i + d j)| =
      Real.sqrt 7 := by
    have hsum : (∑ i ∈ Icc 1 100, ∏ j : Fin 1, blockGaussianSeq s M (i + d j)) =
        100 * Real.sqrt 7 := by
      simp [hS, Nat.card_Icc]
    dsimp only [T, k]
    rw [hsum, Nat.cast_ofNat, ← mul_assoc, inv_mul_cancel₀ (by norm_num), one_mul,
      abs_of_nonneg (Real.sqrt_nonneg 7)]
  have hRHS : (if Even k then ((k : ℝ) - 1) ^ ((k : ℝ) / 2) else 0) +
      (M : ℝ) ^ ((k : ℝ) / 2) * maxCombinedCorrelation s N k / T = 7 * Real.sqrt 7 / 100 := by
    dsimp only [k, M, T]
    rw [ite_eq_right (Nat.not_even_iff_odd.mpr odd_one), zero_add, hmax, Nat.cast_one,
      ← Real.sqrt_eq_rpow]
    norm_num; ring
  refine ⟨fun _ ↦ Or.inl rfl, fun _ ↦ rfl, by decide, ?_, ?_, ?_⟩
  · intro a b hab
    have : a = b := Fin.ext (by omega)
    exact absurd this hab.ne
  · intro j; simp [d, M, T]
  · rw [hLHS, hRHS]
    nlinarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 7 by norm_num)]

end Theorem2

end Papers.arxiv_2404_02251
