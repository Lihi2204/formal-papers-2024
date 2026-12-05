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

public import Papers.arxiv_2408_08494.CountSketchPCP
public import CslibFrontier.Foundations.Data.Finset.Median
import Papers.arxiv_2408_08494.OSNAPMoments
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# Vector CountSketch, Top-`k` Support Analysis, and `ℓ_p` Sparse Recovery (`arXiv:2408.08494`, §4.1)

Formalizes the CountSketch vector-estimation guarantees and `ℓ_p` sparse recovery upper bound
from Section 4 of Li–Lin–Woodruff (`arXiv:2408.08494`):

## Main definitions

- `Papers.arxiv_2408_08494.CountSketchSeed`: finite seed type `Fin ℓ → Fin n → Fin b × Bool`
  encoding `ℓ` independent rows of hash functions `[n] → [b]` and signs `[n] → {±1}`.
- `Papers.arxiv_2408_08494.countSketchVecMatrix`: linear sketching matrix
  `Matrix (Fin (ℓ * b)) (Fin n) ℝ` storing all `ℓ * b` CountSketch buckets.
- `Papers.arxiv_2408_08494.countSketchVecEst`: median-of-rows coordinate estimator
  `x̂_i = median_t (s_t(i) * z_{h_t(i), t})`.
- `Papers.arxiv_2408_08494.countSketchSparseDecode`: top-`k` sparse recovery decoder outputting
  the `k`-sparse vector `x̂_J` from the linear sketch `S *ᵥ x`.

## Main results

- `Papers.arxiv_2408_08494.countSketch_small_buckets_counterexample`: Case-1 disproof of the
  literal bucket-unconstrained Lemma 4.1 (`main.tex:676`) at `n = 2, k = 2, b = 1, x = ![1, 1]`.
- `Papers.arxiv_2408_08494.countSketch_tail_guarantee`: repaired Lemma 4.1 (`8 * k ≤ b`,
  `ℓ ≥ 16 * log(n / δ)`).
- `Papers.arxiv_2408_08494.cor_countSketch_lp_error`: Corollary 4.2 (`lem:error`, `main.tex:680`).
- `Papers.arxiv_2408_08494.lem_S_J_ge_S_I_sub`: Lemma 4.3 (`main.tex:686–726`), proved via a
  sharp `O_p(ε)` Hölder bound `lem_S_J_ge_S_I_sub_sharp`.
- `Papers.arxiv_2408_08494.lem_residual_hat_x_J_approx`: `|‖x - x̂_J‖_p^p - ‖x_{-k}‖_p^p|` bound
  (`main.tex:730–731`).
- `Papers.arxiv_2408_08494.thm_lp_sparse_recovery_upper`: Theorem 4.5 (`main.tex:742–744`)
  together with an unconditional non-degenerate witness `thm_lp_sparse_recovery_upper_witness`.
-/

open scoped BigOperators Matrix

namespace Papers.arxiv_2408_08494

public section

/-! ### Vector CountSketch Definitions -/

/-- Seed space for an `ℓ`-row, `b`-bucket CountSketch on `ℝ^n`. -/
abbrev CountSketchSeed (ℓ b n : ℕ) : Type :=
  Fin ℓ → Fin n → Fin b × Bool

/-- Uniform probability over the finite CountSketch seed space. -/
@[expose] noncomputable def countSketchProb {ℓ b n : ℕ}
    (E : CountSketchSeed ℓ b n → Prop) : ℝ :=
  ((Fintype.card (CountSketchSeed ℓ b n) : ℝ))⁻¹ *
    ((@Finset.filter _ E (Classical.decPred E) Finset.univ).card : ℝ)

/-- Decidable-filter formula for `countSketchProb`. -/
theorem countSketchProb_eq {ℓ b n : ℕ}
    (E : CountSketchSeed ℓ b n → Prop) [DecidablePred E] :
    countSketchProb E =
      ((Fintype.card (CountSketchSeed ℓ b n) : ℝ))⁻¹ * ((Finset.univ.filter E).card : ℝ) := by
  unfold countSketchProb
  congr 3
  exact Finset.filter_congr_decidable _ _ _

/-- Single-row CountSketch bucket value `z_r = ∑_{h(j)=r} s(j) x_j`. -/
@[expose] noncomputable def countSketchRowBucket {b n : ℕ}
    (row : Fin n → Fin b × Bool) (x : Fin n → ℝ) (r : Fin b) : ℝ :=
  ∑ j : Fin n, if (row j).1 = r then csSign (row j).2 * x j else 0

/-- Bucket-sum formula for `countSketchRowBucket`. -/
theorem countSketchRowBucket_eq_sum {b n : ℕ}
    (row : Fin n → Fin b × Bool) (x : Fin n → ℝ) (r : Fin b) :
    countSketchRowBucket row x r =
      ∑ j : Fin n, if (row j).1 = r then csSign (row j).2 * x j else 0 := rfl

/-- Single-row CountSketch estimate `x̂_i^{(t)} = s_t(i) * z_{h_t(i), t}` for coordinate `i`. -/
@[expose] noncomputable def countSketchRowEst {b n : ℕ}
    (row : Fin n → Fin b × Bool) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  csSign (row i).2 * countSketchRowBucket row x (row i).1

/-- Sign-times-bucket formula for `countSketchRowEst`. -/
theorem countSketchRowEst_eq {b n : ℕ}
    (row : Fin n → Fin b × Bool) (x : Fin n → ℝ) (i : Fin n) :
    countSketchRowEst row x i = csSign (row i).2 * countSketchRowBucket row x (row i).1 := rfl

/-- Linear sketching matrix `S ∈ ℝ^{(ℓ * b) × n}` representing all `ℓ * b` CountSketch buckets. -/
@[expose] noncomputable def countSketchVecMatrix {ℓ b n : ℕ}
    (ω : CountSketchSeed ℓ b n) : Matrix (Fin (ℓ * b)) (Fin n) ℝ :=
  Matrix.of fun idx j ↦
    let tr := finProdFinEquiv.symm idx
    if (ω tr.1 j).1 = tr.2 then csSign (ω tr.1 j).2 else 0

/-- Decode coordinate estimates `x̂ : Fin n → ℝ` from a sketch vector `y : Fin (ℓ * b) → ℝ`. -/
@[expose] noncomputable def countSketchDecodeVec {ℓ b n : ℕ}
    (ω : CountSketchSeed ℓ b n) (y : Fin (ℓ * b) → ℝ) (i : Fin n) : ℝ :=
  Cslib.median fun t : Fin ℓ ↦ csSign (ω t i).2 * y (finProdFinEquiv (t, (ω t i).1))

/-- Coordinatewise median formula for `countSketchDecodeVec`. -/
theorem countSketchDecodeVec_apply {ℓ b n : ℕ}
    (ω : CountSketchSeed ℓ b n) (y : Fin (ℓ * b) → ℝ) (i : Fin n) :
    countSketchDecodeVec ω y i =
      Cslib.median fun t : Fin ℓ ↦ csSign (ω t i).2 * y (finProdFinEquiv (t, (ω t i).1)) := rfl

/-- Median-of-rows CountSketch estimate `x̂_i = median_t x̂_i^{(t)}`. -/
@[expose] noncomputable def countSketchVecEst {ℓ b n : ℕ}
    (ω : CountSketchSeed ℓ b n) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  Cslib.median fun t : Fin ℓ ↦ countSketchRowEst (ω t) x i

/-- Top-`k` sparse recovery decoder `y ↦ x̂_J` built from `countSketchDecodeVec`. -/
@[expose] noncomputable def countSketchSparseDecode {ℓ b n : ℕ} (k : ℕ)
    (ω : CountSketchSeed ℓ b n) (y : Fin (ℓ * b) → ℝ) : Fin n → ℝ :=
  let xhat := countSketchDecodeVec ω y
  restrictFinset xhat (topKSet k xhat)

/-- The matrix-vector product `countSketchVecMatrix ω *ᵥ x` computes the exact bucket values. -/
theorem countSketchVecMatrix_mulVec_apply {ℓ b n : ℕ} (ω : CountSketchSeed ℓ b n)
    (x : Fin n → ℝ) (t : Fin ℓ) (r : Fin b) :
    (countSketchVecMatrix ω *ᵥ x) (finProdFinEquiv (t, r)) = countSketchRowBucket (ω t) x r := by
  simp only [Matrix.mulVec, dotProduct, countSketchVecMatrix, Matrix.of_apply,
    finProdFinEquiv.symm_apply_apply, countSketchRowBucket]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

/-- Decoding from the linear sketch `countSketchVecMatrix ω *ᵥ x` equals `countSketchVecEst`. -/
theorem countSketchDecodeVec_mulVec {ℓ b n : ℕ} (ω : CountSketchSeed ℓ b n)
    (x : Fin n → ℝ) :
    countSketchDecodeVec ω (countSketchVecMatrix ω *ᵥ x) = countSketchVecEst ω x := by
  funext i
  simp only [countSketchDecodeVec, countSketchVecEst, countSketchRowEst,
    countSketchVecMatrix_mulVec_apply]

/-- `countSketchSparseDecode k ω y` is always `k`-sparse. -/
theorem isKSparse_countSketchSparseDecode {ℓ b n : ℕ} (k : ℕ)
    (ω : CountSketchSeed ℓ b n) (y : Fin (ℓ * b) → ℝ) :
    IsKSparse k (countSketchSparseDecode k ω y) :=
  isKSparse_restrictFinset _ ((topKSet_spec k _).1.le.trans (Nat.min_le_left k n))

/-! ### Case-1 Disproof of Literal Lemma 4.1 (`main.tex:676`) -/

private lemma two_mul_centralBinom_le_pow (m : ℕ) (hm : 1 ≤ m) :
    2 * Nat.choose (2 * m) m ≤ 2 ^ (2 * m) := by
  have h1 : Nat.choose (2 * m) m =
      Nat.choose (2 * m - 1) (m - 1) + Nat.choose (2 * m - 1) m := by
    have h := Nat.choose_succ_succ (2 * m - 1) (m - 1)
    have h2m : (2 * m - 1) + 1 = 2 * m := by omega
    have hm1 : (m - 1) + 1 = m := by omega
    simpa [Nat.succ_eq_add_one, h2m, hm1] using h
  have hle : Nat.choose (2 * m - 1) (m - 1) + Nat.choose (2 * m - 1) m ≤
      ∑ k ∈ Finset.range (2 * m), Nat.choose (2 * m - 1) k := by
    have hsub : ({m - 1, m} : Finset ℕ) ⊆ Finset.range (2 * m) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      simp only [Finset.mem_range]; omega
    have hne : m - 1 ≠ m := by omega
    calc Nat.choose (2 * m - 1) (m - 1) + Nat.choose (2 * m - 1) m
        = ∑ k ∈ ({m - 1, m} : Finset ℕ), Nat.choose (2 * m - 1) k := by
          rw [Finset.sum_pair hne]
      _ ≤ ∑ k ∈ Finset.range (2 * m), Nat.choose (2 * m - 1) k :=
          Finset.sum_le_sum_of_subset hsub
  have hsum : ∑ k ∈ Finset.range (2 * m), Nat.choose (2 * m - 1) k = 2 ^ (2 * m - 1) := by
    have h2m : 2 * m = (2 * m - 1) + 1 := by omega
    rw [h2m]; exact Nat.sum_range_choose (2 * m - 1)
  have hpow : 2 * 2 ^ (2 * m - 1) = 2 ^ (2 * m) := by
    have h2m : 2 * m = (2 * m - 1) + 1 := by omega
    conv_rhs => rw [h2m, pow_succ, mul_comm]
  omega

/-- **Case-1 counterexample to the literal bucket-unconstrained Lemma 4.1 (`main.tex:676`)**:
at `n = 2, k = 2, b = 1` and `x = ![1, 1]`, we have `‖x_{-2}‖_2 = 0` so the literal RHS
`‖x_{-k}‖_2 / √b = 0`. Yet for every number of repetitions `ℓ ≥ 1`, every CountSketch row collides
both coordinates into the unique bucket, so `x̂_0^{(t)} ∈ {0, 2}` and the probability that
`|x̂_0 - x_0| ≤ ‖x_{-2}‖_2 / √1` holds is at most `1 / 2 < 9 / 10`. Hence Lemma 4.1 requires a
bucket-count lower bound `b = Ω(k)` (e.g., `8 * k ≤ b`). -/
theorem countSketch_small_buckets_counterexample (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    let x : Fin 2 → ℝ := ![1, 1]
    lpNorm 2 (tailVec 2 x) / Real.sqrt (1 : ℕ) = 0 ∧
      countSketchProb (ℓ := ℓ) (b := 1) (n := 2)
        (fun ω ↦ ∀ i : Fin 2, |countSketchVecEst ω x i - x i| ≤
          lpNorm 2 (tailVec 2 x) / Real.sqrt (1 : ℕ)) ≤ 1 / 2 := by
  classical
  intro x
  have htail0 : lpNorm 2 (tailVec 2 x) / Real.sqrt (1 : ℕ) = 0 := by
    have hI : (topKSet 2 x).card = 2 := by
      have := (topKSet_spec 2 x).1
      simpa using this
    have hcompl : (topKSet 2 x)ᶜ = ∅ := by
      rw [Finset.compl_eq_empty_iff]
      exact Finset.eq_univ_of_card _ (by simpa using hI)
    have hpow0 : lpNormPow 2 (tailVec 2 x) = 0 := by
      rw [lpNormPow_tailVec_eq_sum_compl (by norm_num) 2 x, hcompl, Finset.sum_empty]
    simp [lpNorm_eq_rpow, hpow0]
  refine ⟨htail0, ?_⟩
  rw [htail0]
  -- Each row estimate of coordinate `0` is `1 + csSign (σ t 0) * csSign (σ t 1) ∈ {0, 2}`.
  have hrow_eq : ∀ (ω : CountSketchSeed ℓ 1 2) (t : Fin ℓ),
      countSketchRowEst (ω t) x 0 = if (ω t 0).2 = (ω t 1).2 then 2 else 0 := by
    intro ω t
    simp only [countSketchRowEst, countSketchRowBucket, Fin.sum_univ_two, x, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.eq_zero (ω t 0).1, Fin.eq_zero (ω t 1).1, ↓reduceIte, mul_one]
    cases (ω t 0).2 <;> cases (ω t 1).2 <;> simp [csSign_true, csSign_false] <;> norm_num
  -- If `#{t | (ω t 0).2 = (ω t 1).2} ≠ ℓ / 2` (or `ℓ` is odd), `|x̂_0 - 1| ≥ 1 > 0`.
  let Good : Finset (CountSketchSeed ℓ 1 2) :=
    Finset.univ.filter fun ω ↦ ∀ i : Fin 2, |countSketchVecEst ω x i - x i| ≤ 0
  let Bal : Finset (CountSketchSeed ℓ 1 2) :=
    Finset.univ.filter fun ω ↦
      2 * (Finset.univ.filter fun t : Fin ℓ ↦ (ω t 0).2 = (ω t 1).2).card = ℓ
  have hsub : Good ⊆ Bal := by
    intro ω hω
    have h0 := (Finset.mem_filter.mp hω).2 0
    have hx0 : x 0 = 1 := rfl
    rw [hx0] at h0
    have hmed1 : countSketchVecEst ω x 0 = 1 := by
      have : |countSketchVecEst ω x 0 - 1| = 0 := le_antisymm h0 (abs_nonneg _)
      linarith [abs_eq_zero.mp this]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    set c := (Finset.univ.filter fun t : Fin ℓ ↦ (ω t 0).2 = (ω t 1).2).card
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle0 : countSketchVecEst ω x 0 ≤ 0 := by
        refine Cslib.median_le ?_
        have hcomp : (Finset.univ.filter fun t : Fin ℓ ↦ countSketchRowEst (ω t) x 0 ≤ 0).card =
            ℓ - c := by
          have hflt : (Finset.univ.filter fun t : Fin ℓ ↦ countSketchRowEst (ω t) x 0 ≤ 0) =
              (Finset.univ.filter fun t : Fin ℓ ↦ (ω t 0).2 = (ω t 1).2)ᶜ := by
            ext t
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, hrow_eq]
            by_cases h : (ω t 0).2 = (ω t 1).2 <;> simp [h]
          rw [hflt, Finset.card_compl, Fintype.card_fin]
        rw [Fintype.card_fin, hcomp]
        have hc_le : c ≤ ℓ := by
          calc c ≤ (Finset.univ : Finset (Fin ℓ)).card := Finset.card_le_univ _
            _ = ℓ := Fintype.card_fin ℓ
        omega
      linarith
    · have hge2 : 2 ≤ countSketchVecEst ω x 0 := by
        refine Cslib.le_median ?_
        have hflt2 : (Finset.univ.filter fun t : Fin ℓ ↦ 2 ≤ countSketchRowEst (ω t) x 0) =
            (Finset.univ.filter fun t : Fin ℓ ↦ (ω t 0).2 = (ω t 1).2) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hrow_eq]
          by_cases h : (ω t 0).2 = (ω t 1).2 <;> simp [h]
        rw [Fintype.card_fin, hflt2]
        exact hgt
      linarith
  -- Count `Bal.card ≤ Fintype.card (CountSketchSeed ℓ 1 2) / 2`.
  have hcard_le : 2 * Bal.card ≤ Fintype.card (CountSketchSeed ℓ 1 2) := by
    let e : CountSketchSeed ℓ 1 2 ≃ (Fin ℓ → Bool) × (Fin ℓ → Bool) :=
      { toFun := fun ω ↦ (fun t ↦ (ω t 0).2, fun t ↦ decide ((ω t 0).2 = (ω t 1).2))
        invFun := fun p t i ↦ (0, if i = 0 then p.1 t else (if p.2 t then p.1 t else !p.1 t))
        left_inv := fun ω ↦ by
          funext t i
          fin_cases i
          · exact Prod.ext (Fin.eq_zero _).symm rfl
          · refine Prod.ext (Fin.eq_zero _).symm ?_
            dsimp only
            have h10 : (⟨1, by decide⟩ : Fin 2) ≠ 0 := by decide
            rw [ite_eq_right_of_eq_false _ _ (eq_false h10)]
            change (if decide ((ω t 0).2 = (ω t 1).2) = true then (ω t 0).2 else !(ω t 0).2) =
              (ω t 1).2
            cases h0 : (ω t 0).2 <;> cases h1 : (ω t 1).2 <;> simp
        right_inv := fun ⟨a, b⟩ ↦ by
          ext t
          · rfl
          · change decide (a t = if b t = true then a t else !a t) = b t
            cases a t <;> cases b t <;> rfl }
    let BalS : Finset (Fin ℓ → Bool) :=
      Finset.univ.filter fun g : Fin ℓ → Bool ↦ 2 * (Finset.univ.filter fun t ↦ g t = true).card = ℓ
    have hBal_eq : Bal.card = 2 ^ ℓ * BalS.card := by
      have h1 : Bal.card = ((Finset.univ : Finset (Fin ℓ → Bool)) ×ˢ BalS).card := by
        refine Finset.card_bij (fun ω _ ↦ e ω) (fun ω hω ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
          (fun p hp ↦ ⟨e.symm p, ?_, e.apply_symm_apply p⟩)
        · refine Finset.mem_product.mpr
            ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          simpa [e] using (Finset.mem_filter.mp hω).2
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hp2 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
          have hiff : ∀ t : Fin ℓ, ((e.symm p t 0).2 = (e.symm p t 1).2) ↔ p.2 t = true := by
            intro t; dsimp only [e]
            cases h1 : p.1 t <;> cases h2 : p.2 t <;> simp [h1, h2]
          simpa [hiff] using hp2
      rw [h1, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool]
    have hBalS_le : 2 * BalS.card ≤ 2 ^ ℓ := by
      have hgen : ∀ (n : ℕ), 1 ≤ n →
          2 * (Finset.univ.filter fun g : Fin n → Bool ↦
            2 * (Finset.univ.filter fun t ↦ g t = true).card = n).card ≤ 2 ^ n := by
        intro n hn
        rcases Nat.even_or_odd n with ⟨m, hnm⟩ | ⟨m, hnm⟩
        · have h2m : n = 2 * m := by omega
          subst h2m
          have hm : 1 ≤ m := by omega
          have hcard : (Finset.univ.filter fun g : Fin (2 * m) → Bool ↦
              2 * (Finset.univ.filter fun t ↦ g t = true).card = 2 * m).card =
              Nat.choose (2 * m) m := by
            have hbij : (Finset.univ.filter fun g : Fin (2 * m) → Bool ↦
                2 * (Finset.univ.filter fun t ↦ g t = true).card = 2 * m).card =
                (Finset.powersetCard m (Finset.univ : Finset (Fin (2 * m)))).card := by
              refine Finset.card_bij (fun g _ ↦ Finset.univ.filter fun t ↦ g t = true)
                (fun g hg ↦ ?_) (fun g₁ _ g₂ _ h ↦ ?_) (fun S hS ↦ ?_)
              · refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
                have := (Finset.mem_filter.mp hg).2
                omega
              · funext t
                have ht := Finset.ext_iff.mp h t
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
                cases hg1 : g₁ t <;> cases hg2 : g₂ t <;> simp_all
              · refine ⟨fun t ↦ decide (t ∈ S), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
                · have hc := (Finset.mem_powersetCard.mp hS).2
                  have heq : (Finset.univ.filter fun t ↦ decide (t ∈ S) = true) = S := by
                    ext t; simp
                  rw [heq, hc]
                · ext t; simp
            rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
          rw [hcard]
          exact two_mul_centralBinom_le_pow m hm
        · have hemp : (Finset.univ.filter fun g : Fin n → Bool ↦
              2 * (Finset.univ.filter fun t ↦ g t = true).card = n) = ∅ := by
            ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.notMem_empty, iff_false]
            omega
          rw [hemp, Finset.card_empty]; simp
      exact hgen ℓ hℓ
    have htot : Fintype.card (CountSketchSeed ℓ 1 2) = 2 ^ ℓ * 2 ^ ℓ := by
      rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool]
    rw [hBal_eq, htot]
    calc 2 * (2 ^ ℓ * BalS.card) = 2 ^ ℓ * (2 * BalS.card) := by ring
      _ ≤ 2 ^ ℓ * 2 ^ ℓ := Nat.mul_le_mul_left _ hBalS_le
  have hGood_le : 2 * Good.card ≤ Fintype.card (CountSketchSeed ℓ 1 2) :=
    (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)).trans hcard_le
  have hcard_pos : (0 : ℝ) < (Fintype.card (CountSketchSeed ℓ 1 2) : ℝ) := by
    have : 0 < Fintype.card (CountSketchSeed ℓ 1 2) := Fintype.card_pos
    exact_mod_cast this
  rw [countSketchProb_eq]
  change ((Fintype.card (CountSketchSeed ℓ 1 2) : ℝ))⁻¹ * (Good.card : ℝ) ≤ 1 / 2
  have hGood_r : 2 * (Good.card : ℝ) ≤ (Fintype.card (CountSketchSeed ℓ 1 2) : ℝ) := by
    exact_mod_cast hGood_le
  rw [inv_mul_le_iff₀ hcard_pos]
  linarith

/-! ### Repaired Lemma 4.1: Single-Row & Multi-Row CountSketch Guarantees -/

/-- Exact expectation of squared tail-collision noise in a single CountSketch row. -/
private lemma single_row_tail_noise_sq_avg {b n : ℕ} (hb : 1 ≤ b)
    (T : Finset (Fin n)) (x : Fin n → ℝ) (i : Fin n) (hi : i ∉ T) :
    ((b : ℝ) ^ n * (2 : ℝ) ^ n)⁻¹ *
      ∑ row : Fin n → Fin b × Bool,
        (∑ j ∈ T, if (row j).1 = (row i).1 then
          csSign (row i).2 * csSign (row j).2 * x j else 0) ^ 2 =
      (b : ℝ)⁻¹ * ∑ j ∈ T, x j ^ 2 := by
  have hb0 : 0 < b := hb
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb0
  let e : (Fin n → Fin b × Bool) ≃ (Fin n → Fin b) × (Fin n → Bool) :=
    { toFun := fun row ↦ (fun j ↦ (row j).1, fun j ↦ (row j).2)
      invFun := fun p j ↦ (p.1 j, p.2 j)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsplit : ∑ row : Fin n → Fin b × Bool,
        (∑ j ∈ T, if (row j).1 = (row i).1 then
          csSign (row i).2 * csSign (row j).2 * x j else 0) ^ 2 =
      ∑ h : Fin n → Fin b, ∑ σ : Fin n → Bool,
        (∑ j ∈ T, if h j = h i then csSign (σ i) * csSign (σ j) * x j else 0) ^ 2 := by
    rw [Fintype.sum_equiv e (fun row ↦ (∑ j ∈ T,
      if (row j).1 = (row i).1 then csSign (row i).2 * csSign (row j).2 * x j else 0) ^ 2)
      (fun p ↦ (∑ j ∈ T,
      if p.1 j = p.1 i then csSign (p.2 i) * csSign (p.2 j) * x j else 0) ^ 2) (fun _ ↦ rfl),
      Fintype.sum_prod_type]
  rw [hsplit]
  -- Inner sum over `σ : Fin n → Bool` kills cross-terms `j₁ ≠ j₂`.
  have hinner : ∀ h : Fin n → Fin b,
      ∑ σ : Fin n → Bool,
        (∑ j ∈ T, if h j = h i then csSign (σ i) * csSign (σ j) * x j else 0) ^ 2 =
      (2 : ℝ) ^ n * ∑ j ∈ T, if h j = h i then x j ^ 2 else 0 := by
    intro h
    have hexp : ∀ σ : Fin n → Bool,
        (∑ j ∈ T, if h j = h i then csSign (σ i) * csSign (σ j) * x j else 0) ^ 2 =
        ∑ j₁ ∈ T, ∑ j₂ ∈ T,
          (if h j₁ = h i ∧ h j₂ = h i then x j₁ * x j₂ else 0) *
            (csSign (σ j₁) * csSign (σ j₂)) := by
      intro σ
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
      have hsi : csSign (σ i) * csSign (σ i) = 1 := csSign_mul_self (σ i)
      by_cases h1 : h j₁ = h i <;> by_cases h2 : h j₂ = h i
      · simp only [h1, h2, and_self, ↓reduceIte]
        calc csSign (σ i) * csSign (σ j₁) * x j₁ * (csSign (σ i) * csSign (σ j₂) * x j₂)
            = (csSign (σ i) * csSign (σ i)) * (x j₁ * x j₂ * (csSign (σ j₁) * csSign (σ j₂))) := by
              ring
          _ = x j₁ * x j₂ * (csSign (σ j₁) * csSign (σ j₂)) := by rw [hsi, one_mul]
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hdiag : ∀ j₁ ∈ T, ∑ σ : Fin n → Bool, ∑ j₂ ∈ T,
          (if h j₁ = h i ∧ h j₂ = h i then x j₁ * x j₂ else 0) * (csSign (σ j₁) * csSign (σ j₂)) =
        (2 : ℝ) ^ n * (if h j₁ = h i then x j₁ ^ 2 else 0) := by
      intro j₁ hj₁
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single j₁]
      · simp_rw [← Finset.mul_sum]
        have hsq : ∀ σ : Fin n → Bool, csSign (σ j₁) * csSign (σ j₁) = 1 :=
          fun σ ↦ csSign_mul_self (σ j₁)
        simp_rw [hsq, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
        by_cases hh : h j₁ = h i <;> simp [hh, sq, mul_comm]
      · intro j₂ _ hne
        rw [← Finset.mul_sum]
        have hzero : ∑ σ : Fin n → Bool, csSign (σ j₁) * csSign (σ j₂) = 0 := by
          let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
            { toFun := fun σ t ↦ if t = j₁ then !σ t else σ t
              invFun := fun σ t ↦ if t = j₁ then !σ t else σ t
              left_inv := fun σ ↦ by funext t; by_cases ht : t = j₁ <;> simp [ht]
              right_inv := fun σ ↦ by funext t; by_cases ht : t = j₁ <;> simp [ht] }
          have hneg : ∑ σ : Fin n → Bool, csSign (σ j₁) * csSign (σ j₂) =
              -(∑ σ : Fin n → Bool, csSign (σ j₁) * csSign (σ j₂)) := by
            rw [← Finset.sum_neg_distrib]
            refine Fintype.sum_equiv flip _ _ fun σ ↦ ?_
            have hf1 : csSign (flip σ j₁) = -csSign (σ j₁) := by
              change csSign (if j₁ = j₁ then !σ j₁ else σ j₁) = -csSign (σ j₁)
              simp only [↓reduceIte]
              exact csSign_not (σ j₁)
            have hf2 : csSign (flip σ j₂) = csSign (σ j₂) := by
              change csSign (if j₂ = j₁ then !σ j₂ else σ j₂) = csSign (σ j₂)
              rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]
            rw [hf1, hf2]; ring
          linarith
        rw [hzero, mul_zero]
      · intro hnot; exact (hnot hj₁).elim
    rw [Finset.sum_congr rfl hdiag, ← Finset.mul_sum]
  simp_rw [hinner, ← Finset.mul_sum]
  -- Outer sum over `h : Fin n → Fin b`: for `j ∈ T`, `j ≠ i`, so `#{h | h j = h i} = b^(n-1)`.
  have houter : ∑ h : Fin n → Fin b, ∑ j ∈ T, (if h j = h i then x j ^ 2 else 0) =
      (b : ℝ) ^ n * ((b : ℝ)⁻¹ * ∑ j ∈ T, x j ^ 2) := by
    rw [Finset.sum_comm, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := fun heq ↦ hi (heq ▸ hj)
    have hcnt : ((Finset.univ.filter fun h : Fin n → Fin b ↦ h j = h i).card : ℝ) =
        (b : ℝ) ^ n * (b : ℝ)⁻¹ := by
      let eH : { h : Fin n → Fin b // h j = h i } ≃ ({ t : Fin n // t ≠ j } → Fin b) :=
        { toFun := fun h t ↦ h.1 t.1
          invFun := fun g ↦ ⟨fun t ↦ if ht : t = j then g ⟨i, hji.symm⟩ else g ⟨t, ht⟩, by
            simp [hji.symm]⟩
          left_inv := fun ⟨h, hh⟩ ↦ by
            apply Subtype.ext; funext t
            by_cases ht : t = j
            · subst ht; simpa using hh.symm
            · simp [ht]
          right_inv := fun g ↦ by funext ⟨t, ht⟩; simp [ht] }
      have hc := Fintype.card_congr eH
      rw [Fintype.card_fun, Fintype.card_fin] at hc
      have hflt : (Finset.univ.filter fun h : Fin n → Fin b ↦ h j = h i).card =
          Fintype.card { h : Fin n → Fin b // h j = h i } := (Fintype.card_subtype _).symm
      have hsub : Fintype.card { t : Fin n // t ≠ j } + 1 = n := by
        have h1 : Fintype.card { t : Fin n // t = j } = 1 := Fintype.card_unique
        have h2 : Fintype.card { t : Fin n // t ≠ j } =
            Fintype.card (Fin n) - Fintype.card { t : Fin n // t = j } :=
          Fintype.card_subtype_compl (p := fun t : Fin n ↦ t = j)
        rw [h1, Fintype.card_fin] at h2
        have hn : 1 ≤ n := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 i
        omega
      have hpow : (b : ℝ) ^ n = (b : ℝ) ^ Fintype.card { t : Fin n // t ≠ j } * (b : ℝ) := by
        rw [← pow_succ, hsub]
      rw [hflt, hc, Nat.cast_pow, hpow]
      field_simp [hb_pos.ne']
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcnt]
  rw [houter]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hbpow : (0 : ℝ) < (b : ℝ) ^ n := by positivity
  field_simp [hb_pos.ne', h2pos.ne', hbpow.ne']

/-- Single-row CountSketch failure probability bound: if `8 * k ≤ b` and `b ≥ 1`, then for every
coordinate `i : Fin n`, the fraction of single-row seeds with
`|countSketchRowEst row x i - x i| > √8 * ‖x_{-k}‖_2 / √b` is at most `1 / 4`. -/
theorem countSketch_single_row_fail_le {n k b : ℕ} (hb : 1 ≤ b) (hkb : 8 * k ≤ b)
    (x : Fin n → ℝ) (i : Fin n) :
    ((b : ℝ) ^ n * (2 : ℝ) ^ n)⁻¹ *
        ((@Finset.filter _ (fun row : Fin n → Fin b × Bool ↦
          Real.sqrt 8 * lpNorm 2 (tailVec k x) / Real.sqrt (b : ℝ) <
            |countSketchRowEst row x i - x i|)
          (Classical.decPred _) Finset.univ).card : ℝ) ≤ 1 / 4 := by
  classical
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hbpow : (0 : ℝ) < (b : ℝ) ^ n := by positivity
  let I := topKSet k x
  let T : Finset (Fin n) := Iᶜ.erase i
  have hiT : i ∉ T := Finset.notMem_erase i Iᶜ
  let Coll : Finset (Fin n → Fin b × Bool) :=
    Finset.univ.filter fun row ↦ ∃ j ∈ I, j ≠ i ∧ (row j).1 = (row i).1
  let Noise : Finset (Fin n → Fin b × Bool) :=
    Finset.univ.filter fun row ↦
      Real.sqrt 8 * lpNorm 2 (tailVec k x) / Real.sqrt (b : ℝ) <
        |∑ j ∈ T, if (row j).1 = (row i).1 then
          csSign (row i).2 * csSign (row j).2 * x j else 0|
  let Bad := Finset.univ.filter fun row : Fin n → Fin b × Bool ↦
    Real.sqrt 8 * lpNorm 2 (tailVec k x) / Real.sqrt (b : ℝ) <
      |countSketchRowEst row x i - x i|
  -- Show `Bad ⊆ Coll ∪ Noise`.
  have hsub : Bad ⊆ Coll ∪ Noise := by
    intro row hrow
    by_cases hc : row ∈ Coll
    · exact Finset.mem_union_left _ hc
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      have hnocoll : ∀ j ∈ I, j ≠ i → (row j).1 ≠ (row i).1 := by
        intro j hj hji heq
        exact hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, hj, hji, heq⟩⟩)
      have hdiff : countSketchRowEst row x i - x i =
          ∑ j ∈ T, if (row j).1 = (row i).1 then
            csSign (row i).2 * csSign (row j).2 * x j else 0 := by
        simp only [countSketchRowEst, countSketchRowBucket, Finset.mul_sum]
        have hi_term : ∑ j : Fin n,
              csSign (row i).2 * (if (row j).1 = (row i).1 then csSign (row j).2 * x j else 0) =
            x i + ∑ j ∈ Finset.univ.erase i,
              if (row j).1 = (row i).1 then csSign (row i).2 * csSign (row j).2 * x j else 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          congr 1
          · simp only [↓reduceIte]
            have hsq : csSign (row i).2 * csSign (row i).2 = 1 := csSign_mul_self (row i).2
            calc csSign (row i).2 * (csSign (row i).2 * x i)
                = (csSign (row i).2 * csSign (row i).2) * x i := by ring
              _ = x i := by rw [hsq, one_mul]
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            split_ifs <;> ring
        rw [hi_term, add_sub_cancel_left]
        refine (Finset.sum_subset (fun j hj ↦ Finset.mem_erase.mpr
            ⟨(Finset.mem_erase.mp hj).1, Finset.mem_univ j⟩) fun j hj hjT ↦ ?_).symm
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        have hjI : j ∈ I := by
          by_contra hnot
          exact hjT (Finset.mem_erase.mpr ⟨hji, Finset.mem_compl.mpr hnot⟩)
        simp [hnocoll j hjI hji]
      rw [← hdiff]
      exact (Finset.mem_filter.mp hrow).2
  -- Bound `Coll` via union bound over `j ∈ I \ {i}`: probability `≤ k / b ≤ 1 / 8`.
  have hColl : ((b : ℝ) ^ n * (2 : ℝ) ^ n)⁻¹ * (Coll.card : ℝ) ≤ 1 / 8 := by
    have hcard_coll : (Coll.card : ℝ) ≤ ∑ j ∈ I.erase i,
        ((Finset.univ.filter fun row : Fin n → Fin b × Bool ↦ (row j).1 = (row i).1).card : ℝ) := by
      have hnat : Coll.card ≤ ∑ j ∈ I.erase i,
          (Finset.univ.filter fun row : Fin n → Fin b × Bool ↦ (row j).1 = (row i).1).card := by
        have hbu : Coll ⊆ (I.erase i).biUnion fun j ↦
            Finset.univ.filter fun row : Fin n → Fin b × Bool ↦ (row j).1 = (row i).1 := by
          intro row hrow
          rcases (Finset.mem_filter.mp hrow).2 with ⟨j, hjI, hji, heq⟩
          exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, hjI⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩⟩
        exact (Finset.card_le_card hbu).trans Finset.card_biUnion_le
      exact_mod_cast hnat
    have hpair : ∀ j ∈ I.erase i,
        ((b : ℝ) ^ n * (2 : ℝ) ^ n)⁻¹ *
          ((Finset.univ.filter fun row : Fin n → Fin b × Bool ↦ (row j).1 = (row i).1).card : ℝ) =
        (b : ℝ)⁻¹ := by
      intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      let eP : { row : Fin n → Fin b × Bool // (row j).1 = (row i).1 } ≃
          ({ t : Fin n // t ≠ j } → Fin b) × (Fin n → Bool) :=
        { toFun := fun r ↦ (fun t ↦ (r.1 t.1).1, fun t ↦ (r.1 t).2)
          invFun := fun p ↦ ⟨fun t ↦ (if ht : t = j then p.1 ⟨i, hji.symm⟩ else p.1 ⟨t, ht⟩, p.2 t),
            by simp [hji.symm]⟩
          left_inv := fun ⟨r, hr⟩ ↦ by
            apply Subtype.ext; funext t
            by_cases ht : t = j
            · subst ht; exact Prod.ext (by simpa using hr.symm) rfl
            · simp [ht]
          right_inv := fun ⟨g, σ⟩ ↦ by
            ext t
            · simp [t.2]
            · rfl }
      have hc := Fintype.card_congr eP
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, Fintype.card_bool] at hc
      have hflt : (Finset.univ.filter fun row : Fin n → Fin b × Bool ↦ (row j).1 = (row i).1).card =
          Fintype.card { row : Fin n → Fin b × Bool // (row j).1 = (row i).1 } :=
        (Fintype.card_subtype _).symm
      have hsub_n : Fintype.card { t : Fin n // t ≠ j } + 1 = n := by
        have h1 : Fintype.card { t : Fin n // t = j } = 1 := Fintype.card_unique
        have h2 : Fintype.card { t : Fin n // t ≠ j } =
            Fintype.card (Fin n) - Fintype.card { t : Fin n // t = j } :=
          Fintype.card_subtype_compl (p := fun t : Fin n ↦ t = j)
        rw [h1, Fintype.card_fin] at h2
        have hn : 1 ≤ n := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 i
        omega
      have hpow : (b : ℝ) ^ n = (b : ℝ) ^ Fintype.card { t : Fin n // t ≠ j } * (b : ℝ) := by
        rw [← pow_succ, hsub_n]
      rw [hflt, hc, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, hpow]
      field_simp [hb_pos.ne', h2pos.ne']
    calc ((b : ℝ) ^ n * (2 : ℝ) ^ n)⁻¹ * (Coll.card : ℝ)
        ≤ ((b : ℝ) ^ n * (2 : ℝ) ^ n)⁻¹ * ∑ j ∈ I.erase i,
            ((Finset.univ.filter fun r : Fin n → Fin b × Bool ↦ (r j).1 = (r i).1).card : ℝ) :=
          mul_le_mul_of_nonneg_left hcard_coll (by positivity)
      _ = ∑ j ∈ I.erase i, ((b : ℝ) ^ n * (2 : ℝ) ^ n)⁻¹ *
            ((Finset.univ.filter fun r : Fin n → Fin b × Bool ↦ (r j).1 = (r i).1).card : ℝ) :=
          Finset.mul_sum _ _ _
      _ = ∑ _j ∈ I.erase i, (b : ℝ)⁻¹ := Finset.sum_congr rfl hpair
      _ = ((I.erase i).card : ℝ) * (b : ℝ)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k : ℝ) * (b : ℝ)⁻¹ := by
          have hkI : (I.erase i).card ≤ k :=
            (Finset.card_erase_le).trans ((topKSet_spec k x).1.le.trans (Nat.min_le_left k n))
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hkI) (by positivity)
      _ ≤ 1 / 8 := by
          rw [← div_eq_mul_inv, div_le_div_iff₀ hb_pos (by norm_num)]
          have : 8 * (k : ℝ) ≤ (b : ℝ) := by exact_mod_cast hkb
          linarith
  -- Bound `Noise` via Markov on squared tail noise: probability `≤ 1 / 8`.
  have hNoise : ((b : ℝ) ^ n * (2 : ℝ) ^ n)⁻¹ * (Noise.card : ℝ) ≤ 1 / 8 := by
    let R2 := lpNormPow 2 (tailVec k x)
    have hT_le : ∑ j ∈ T, x j ^ 2 ≤ R2 := by
      have hrw : R2 = ∑ j ∈ Iᶜ, x j ^ 2 := by
        dsimp [R2]
        rw [lpNormPow_tailVec_eq_sum_compl (by norm_num) k x]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
      rw [hrw]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Iᶜ) fun _ _ _ ↦ sq_nonneg _
    by_cases hR0 : R2 = 0
    · have hxT0 : ∀ j ∈ T, x j = 0 := by
        have hsum0 : ∑ j ∈ T, x j ^ 2 = 0 :=
          le_antisymm (hT_le.trans_eq hR0) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        intro j hj
        exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
          hsum0 j hj)
      have hemp : Noise = ∅ := by
        ext row
        simp only [Noise, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_lt]
        have hzero : ∑ j ∈ T, (if (row j).1 = (row i).1 then
            csSign (row i).2 * csSign (row j).2 * x j else 0) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by rw [hxT0 j hj, mul_zero, ite_self]
        rw [hzero, abs_zero]
        exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (lpNorm_nonneg _ _)) (Real.sqrt_nonneg _)
      rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero]; norm_num
    · have hRpos : 0 < R2 := lt_of_le_of_ne (lpNormPow_nonneg 2 _) (Ne.symm hR0)
      let thr : ℝ := Real.sqrt 8 * lpNorm 2 (tailVec k x) / Real.sqrt (b : ℝ)
      have hthr_sq : thr ^ 2 = 8 * R2 / (b : ℝ) := by
        have hlp2 : lpNorm 2 (tailVec k x) ^ 2 = R2 := by
          have h := lpNorm_rpow (p := 2) (by norm_num) (tailVec k x)
          rwa [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
        dsimp [thr]
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), hlp2, Real.sq_sqrt hb_pos.le]
      have hthr_pos : 0 < thr ^ 2 := by rw [hthr_sq]; positivity
      have hmarkov : thr ^ 2 * (((b : ℝ) ^ n * (2 : ℝ) ^ n)⁻¹ * (Noise.card : ℝ)) ≤
          ((b : ℝ) ^ n * (2 : ℝ) ^ n)⁻¹ *
            ∑ row : Fin n → Fin b × Bool,
              (∑ j ∈ T, if (row j).1 = (row i).1 then
                csSign (row i).2 * csSign (row j).2 * x j else 0) ^ 2 := by
        rw [show thr ^ 2 * (((b : ℝ) ^ n * (2 : ℝ) ^ n)⁻¹ * (Noise.card : ℝ)) =
            ((b : ℝ) ^ n * (2 : ℝ) ^ n)⁻¹ * ∑ _row ∈ Noise, thr ^ 2 by
          rw [Finset.sum_const, nsmul_eq_mul]; ring]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc ∑ _row ∈ Noise, thr ^ 2
            ≤ ∑ row ∈ Noise, (∑ j ∈ T, if (row j).1 = (row i).1 then
                csSign (row i).2 * csSign (row j).2 * x j else 0) ^ 2 := by
              refine Finset.sum_le_sum fun row hrow ↦ ?_
              have hgt := (Finset.mem_filter.mp hrow).2
              have hthr_nn : 0 ≤ thr := div_nonneg
                (mul_nonneg (Real.sqrt_nonneg _) (lpNorm_nonneg _ _)) (Real.sqrt_nonneg _)
              have hsq := pow_le_pow_left₀ hthr_nn hgt.le 2
              simpa [sq_abs] using hsq
          _ ≤ ∑ row : Fin n → Fin b × Bool, (∑ j ∈ T, if (row j).1 = (row i).1 then
                csSign (row i).2 * csSign (row j).2 * x j else 0) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
                sq_nonneg _
      rw [single_row_tail_noise_sq_avg hb T x i hiT] at hmarkov
      have hrhs : (b : ℝ)⁻¹ * ∑ j ∈ T, x j ^ 2 ≤ (b : ℝ)⁻¹ * R2 :=
        mul_le_mul_of_nonneg_left hT_le (by positivity)
      have hcomb := hmarkov.trans hrhs
      rw [hthr_sq] at hcomb
      have h8 : (8 * R2 / (b : ℝ)) * (((b : ℝ) ^ n * (2 : ℝ) ^ n)⁻¹ * (Noise.card : ℝ)) ≤
          (8 * R2 / (b : ℝ)) * (1 / 8) := by
        refine hcomb.trans_eq ?_
        field_simp [hb_pos.ne']
      exact le_of_mul_le_mul_left h8 (by positivity)
  have hcard_union : (Bad.card : ℝ) ≤ (Coll.card : ℝ) + (Noise.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le Coll Noise)
  calc ((b : ℝ) ^ n * (2 : ℝ) ^ n)⁻¹ * (Bad.card : ℝ)
      ≤ ((b : ℝ) ^ n * (2 : ℝ) ^ n)⁻¹ * ((Coll.card : ℝ) + (Noise.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hcard_union (by positivity)
    _ = ((b : ℝ) ^ n * (2 : ℝ) ^ n)⁻¹ * (Coll.card : ℝ) +
          ((b : ℝ) ^ n * (2 : ℝ) ^ n)⁻¹ * (Noise.card : ℝ) := mul_add _ _ _
    _ ≤ 1 / 8 + 1 / 8 := add_le_add hColl hNoise
    _ = 1 / 4 := by norm_num

/-- **Repaired Lemma 4.1 (`main.tex:675–678`)**: if `8 * k ≤ b` (`b ≥ 1`) and
`16 * log(n / δ) ≤ ℓ` (`ℓ ≥ 1`), then with probability at least `1 - δ` over the `ℓ`-row
CountSketch seed, every coordinate `i : Fin n` simultaneously satisfies
`|x̂_i - x_i| ≤ √8 * ‖x_{-k}‖_2 / √b`. (Setting `b = 8 * b₀` with `k ≤ b₀` yields the exact
unit-constant bound `|x̂_i - x_i| ≤ ‖x_{-k}‖_2 / √b₀`.) -/
theorem countSketch_tail_guarantee {n k b ℓ : ℕ} (hb : 1 ≤ b) (hkb : 8 * k ≤ b)
    {δ : ℝ} (hδ0 : 0 < δ)
    (hℓ_ge : 16 * Real.log ((n : ℝ) / δ) ≤ (ℓ : ℝ)) (x : Fin n → ℝ) :
    1 - δ ≤ countSketchProb (ℓ := ℓ) (b := b) (n := n)
      (fun ω ↦ ∀ i : Fin n,
        |countSketchVecEst ω x i - x i| ≤
          Real.sqrt 8 * lpNorm 2 (tailVec k x) / Real.sqrt (b : ℝ)) := by
  classical
  by_cases hn0 : n = 0
  · subst hn0
    have hcard : Fintype.card (CountSketchSeed ℓ b 0) = 1 := by
      simp [CountSketchSeed]
    have hflt : (Finset.univ.filter fun ω : CountSketchSeed ℓ b 0 ↦
        ∀ i : Fin 0, |countSketchVecEst ω x i - x i| ≤
          Real.sqrt 8 * lpNorm 2 (tailVec k x) / Real.sqrt (b : ℝ)).card = 1 := by
      have : (Finset.univ.filter fun ω : CountSketchSeed ℓ b 0 ↦
          ∀ i : Fin 0, |countSketchVecEst ω x i - x i| ≤
            Real.sqrt 8 * lpNorm 2 (tailVec k x) / Real.sqrt (b : ℝ)) = Finset.univ := by
        ext ω; simp
      rw [this, Finset.card_univ, hcard]
    rw [countSketchProb_eq]
    simp only [hcard, hflt]
    norm_num; linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  let thr : ℝ := Real.sqrt 8 * lpNorm 2 (tailVec k x) / Real.sqrt (b : ℝ)
  -- Per-coordinate failure bound `≤ Real.exp (-(ℓ : ℝ) / 16)` via `fin_chernoff_bounded_sum`.
  have hcoord : ∀ i : Fin n,
      countSketchProb (ℓ := ℓ) (b := b) (n := n)
        (fun ω ↦ thr < |countSketchVecEst ω x i - x i|) ≤ Real.exp (-(ℓ : ℝ) / 16) := by
    intro i
    let Ω₀ := Fin n → Fin b × Bool
    let p₀ : Ω₀ → ℝ := fun _ ↦ ((b : ℝ) ^ n * (2 : ℝ) ^ n)⁻¹
    have hp₀_nn : ∀ row, 0 ≤ p₀ row := fun _ ↦ by positivity
    have hp₀_sum : ∑ row : Ω₀, p₀ row = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_mul,
        Nat.cast_ofNat, mul_pow]
      exact mul_inv_cancel₀ (by positivity)
    let f : Fin ℓ → Ω₀ → ℝ := fun _ row ↦
      if thr < |countSketchRowEst row x i - x i| then 1 else 0
    have hf0 : ∀ t row, 0 ≤ f t row := fun _ _ ↦ by dsimp [f]; split_ifs <;> norm_num
    have hf1 : ∀ t row, f t row ≤ 1 := fun _ _ ↦ by dsimp [f]; split_ifs <;> norm_num
    have hμ : ∑ t : Fin ℓ, ∑ row : Ω₀, p₀ row * f t row ≤ (ℓ : ℝ) / 4 := by
      have h1 : ∀ t : Fin ℓ, ∑ row : Ω₀, p₀ row * f t row ≤ 1 / 4 := by
        intro t
        have hsum : ∑ row : Ω₀, p₀ row * f t row =
            ((b : ℝ) ^ n * (2 : ℝ) ^ n)⁻¹ *
              ((Finset.univ.filter fun r : Ω₀ ↦
                thr < |countSketchRowEst r x i - x i|).card : ℝ) := by
          have hpt : ∀ row : Ω₀, p₀ row * f t row =
              if thr < |countSketchRowEst row x i - x i| then p₀ row else 0 := fun row ↦ by
            dsimp [f]; split_ifs <;> ring
          simp_rw [hpt]
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        rw [hsum]
        exact countSketch_single_row_fail_le hb hkb x i
      calc ∑ t : Fin ℓ, ∑ row : Ω₀, p₀ row * f t row
          ≤ ∑ _t : Fin ℓ, (1 / 4 : ℝ) := Finset.sum_le_sum fun t _ ↦ h1 t
        _ = (ℓ : ℝ) / 4 := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]; ring
    have hch := fin_chernoff_bounded_sum (m := ℓ) (Ω := fun _ ↦ Ω₀)
      (fun _ ↦ p₀) (fun _ ↦ hp₀_nn) (fun _ ↦ hp₀_sum) f hf0 hf1 hμ
      (show (0 : ℝ) < 1 / 2 by norm_num) (t := (ℓ : ℝ) / 2)
    -- If median error exceeds `thr`, at least `ℓ / 2` rows exceed `thr`.
    have hsub : (Finset.univ.filter fun ω : CountSketchSeed ℓ b n ↦
          thr < |countSketchVecEst ω x i - x i|) ⊆
        (Finset.univ.filter fun ω : CountSketchSeed ℓ b n ↦
          (ℓ : ℝ) / 2 ≤ ∑ t : Fin ℓ, f t (ω t)) := by
      intro ω hω
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hgt := (Finset.mem_filter.mp hω).2
      have hbad_ge : ℓ ≤ 2 * (Finset.univ.filter fun t : Fin ℓ ↦
          thr < |countSketchRowEst (ω t) x i - x i|).card := by
        by_contra hlt; push Not at hlt
        have hgood_gt : Fintype.card (Fin ℓ) < 2 * (Finset.univ.filter fun t : Fin ℓ ↦
            |countSketchRowEst (ω t) x i - x i| ≤ thr).card := by
          have hcompl : (Finset.univ.filter fun t : Fin ℓ ↦
              |countSketchRowEst (ω t) x i - x i| ≤ thr) =
              (Finset.univ.filter fun t : Fin ℓ ↦
                thr < |countSketchRowEst (ω t) x i - x i|)ᶜ := by
            ext t; simp [not_lt]
          rw [hcompl, Finset.card_compl, Fintype.card_fin]
          have hle : (Finset.univ.filter fun t : Fin ℓ ↦
              thr < |countSketchRowEst (ω t) x i - x i|).card ≤ ℓ := by
            calc _ ≤ (Finset.univ : Finset (Fin ℓ)).card := Finset.card_le_univ _
              _ = ℓ := Fintype.card_fin ℓ
          omega
        have hle_med : |countSketchVecEst ω x i - x i| ≤ thr := Cslib.abs_median_sub_le hgood_gt
        linarith
      have hsum_eq : ∑ t : Fin ℓ, f t (ω t) =
          ((Finset.univ.filter fun t : Fin ℓ ↦
            thr < |countSketchRowEst (ω t) x i - x i|).card : ℝ) := by
        simp only [f, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsum_eq]
      have hbad_r : (ℓ : ℝ) ≤ 2 * ((Finset.univ.filter fun t : Fin ℓ ↦
          thr < |countSketchRowEst (ω t) x i - x i|).card : ℝ) := by exact_mod_cast hbad_ge
      linarith
    have hprod_eq : ∀ ω : CountSketchSeed ℓ b n,
        (∏ t : Fin ℓ, p₀ (ω t)) = ((Fintype.card (CountSketchSeed ℓ b n) : ℝ))⁻¹ := by
      intro ω
      simp only [p₀, CountSketchSeed, Finset.prod_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_mul,
        Nat.cast_ofNat, mul_pow, inv_pow, ← pow_mul]
    have hprob_le : countSketchProb (ℓ := ℓ) (b := b) (n := n)
          (fun ω ↦ thr < |countSketchVecEst ω x i - x i|) ≤
        ∑ ω ∈ (Finset.univ.filter fun ω : CountSketchSeed ℓ b n ↦
          (ℓ : ℝ) / 2 ≤ ∑ t : Fin ℓ, f t (ω t)), ∏ t : Fin ℓ, p₀ (ω t) := by
      simp_rw [hprod_eq, Finset.sum_const, nsmul_eq_mul, mul_comm _ (((Fintype.card _ : ℝ))⁻¹)]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
    refine hprob_le.trans (hch.trans ?_)
    refine Real.exp_le_exp.mpr ?_
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 7 / 4 := by
      have h1 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      have h2 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hℓ_nn : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
    nlinarith
  -- Union bound over all `i : Fin n`.
  have hcard_pos : (0 : ℝ) < (Fintype.card (CountSketchSeed ℓ b n) : ℝ) := by
    have : 0 < Fintype.card (CountSketchSeed ℓ b n) := by
      have : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
      exact Fintype.card_pos
    exact_mod_cast this
  let Good := Finset.univ.filter fun ω : CountSketchSeed ℓ b n ↦
    ∀ i : Fin n, |countSketchVecEst ω x i - x i| ≤ thr
  let Bad := Finset.univ.filter fun ω : CountSketchSeed ℓ b n ↦
    ∃ i : Fin n, thr < |countSketchVecEst ω x i - x i|
  have hGood_add_Bad : (Good.card : ℝ) + (Bad.card : ℝ) =
      (Fintype.card (CountSketchSeed ℓ b n) : ℝ) := by
    have hnat : Good.card + Bad.card = Fintype.card (CountSketchSeed ℓ b n) := by
      simp only [Good, Bad, Finset.card_filter, ← Finset.sum_add_distrib]
      have h1 : ∀ ω : CountSketchSeed ℓ b n,
          (if ∀ i : Fin n, |countSketchVecEst ω x i - x i| ≤ thr then 1 else 0) +
          (if ∃ i : Fin n, thr < |countSketchVecEst ω x i - x i| then 1 else 0) = 1 := fun ω ↦ by
        by_cases h : ∀ i : Fin n, |countSketchVecEst ω x i - x i| ≤ thr
        · have hne : ¬ ∃ i : Fin n, thr < |countSketchVecEst ω x i - x i| := by
            push Not; exact h
          simp [h, hne]
        · have hex : ∃ i : Fin n, thr < |countSketchVecEst ω x i - x i| := by
            push Not at h; exact h
          simp [h, hex]
      simp [h1]
    exact_mod_cast hnat
  have hBad_prob : ((Fintype.card (CountSketchSeed ℓ b n) : ℝ))⁻¹ * (Bad.card : ℝ) ≤ δ := by
    have hbu : Bad ⊆ Finset.univ.biUnion fun i : Fin n ↦
        Finset.univ.filter fun ω : CountSketchSeed ℓ b n ↦
          thr < |countSketchVecEst ω x i - x i| := by
      intro ω hω
      rcases (Finset.mem_filter.mp hω).2 with ⟨i, hi⟩
      exact Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    have hcard_le : (Bad.card : ℝ) ≤ ∑ i : Fin n,
        ((Finset.univ.filter fun ω : CountSketchSeed ℓ b n ↦
          thr < |countSketchVecEst ω x i - x i|).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hbu).trans Finset.card_biUnion_le
    calc ((Fintype.card (CountSketchSeed ℓ b n) : ℝ))⁻¹ * (Bad.card : ℝ)
        ≤ ((Fintype.card (CountSketchSeed ℓ b n) : ℝ))⁻¹ * ∑ i : Fin n,
            ((Finset.univ.filter fun ω : CountSketchSeed ℓ b n ↦
              thr < |countSketchVecEst ω x i - x i|).card : ℝ) :=
          mul_le_mul_of_nonneg_left hcard_le (by positivity)
      _ = ∑ i : Fin n, countSketchProb (ℓ := ℓ) (b := b) (n := n)
            (fun ω ↦ thr < |countSketchVecEst ω x i - x i|) := Finset.mul_sum _ _ _
      _ ≤ ∑ _i : Fin n, Real.exp (-(ℓ : ℝ) / 16) := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (n : ℝ) * Real.exp (-(ℓ : ℝ) / 16) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      _ ≤ (n : ℝ) * Real.exp (-Real.log ((n : ℝ) / δ)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hn_pos.le
          linarith
      _ = δ := by
          rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
          field_simp [hn_pos.ne']
  rw [countSketchProb_eq]
  change 1 - δ ≤ ((Fintype.card (CountSketchSeed ℓ b n) : ℝ))⁻¹ * (Good.card : ℝ)
  have hsum1 : ((Fintype.card (CountSketchSeed ℓ b n) : ℝ))⁻¹ * (Good.card : ℝ) +
      ((Fintype.card (CountSketchSeed ℓ b n) : ℝ))⁻¹ * (Bad.card : ℝ) = 1 := by
    rw [← mul_add, hGood_add_Bad, inv_mul_cancel₀ hcard_pos.ne']
  linarith

/-! ### Corollary 4.2: CountSketch Coordinate Error in `ℓ_p` (`main.tex:680–683`) -/

/-- Hölder's inequality for vectors: for `p > 2`, `‖x‖_2 ≤ n^(1/2 - 1/p) * ‖x‖_p`. -/
theorem lpNorm_two_le_rpow_mul_lpNorm {n : ℕ} {p : ℝ} (hp : 2 < p) (x : Fin n → ℝ) :
    lpNorm 2 x ≤ (n : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) * lpNorm p x := by
  have hp0 : 0 < p := by linarith
  have hholder := sum_sq_le_sum_rpow_mul_card hp (Finset.univ : Finset (Fin n)) x
  rw [Finset.card_univ, Fintype.card_fin] at hholder
  have hsq_eq : lpNormPow 2 x = ∑ i : Fin n, |x i| ^ (2 : ℝ) := rfl
  have hp_eq : lpNormPow p x = ∑ i : Fin n, |x i| ^ p := rfl
  rw [← hsq_eq, ← hp_eq] at hholder
  rw [lpNorm_eq_rpow, lpNorm_eq_rpow]
  calc (lpNormPow 2 x) ^ (1 / (2 : ℝ))
      ≤ ((lpNormPow p x) ^ (2 / p) * (n : ℝ) ^ (1 - 2 / p)) ^ (1 / (2 : ℝ)) :=
        Real.rpow_le_rpow (lpNormPow_nonneg 2 x) hholder (by norm_num)
    _ = ((lpNormPow p x) ^ (2 / p)) ^ (1 / (2 : ℝ)) *
          ((n : ℝ) ^ (1 - 2 / p)) ^ (1 / (2 : ℝ)) :=
        Real.mul_rpow (Real.rpow_nonneg (lpNormPow_nonneg p x) _)
          (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    _ = (lpNormPow p x) ^ (1 / p) * (n : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) := by
        rw [← Real.rpow_mul (lpNormPow_nonneg p x), ← Real.rpow_mul (Nat.cast_nonneg n)]
        congr 2
        · field_simp [hp0.ne']
        · field_simp [hp0.ne']
    _ = (n : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) * (lpNormPow p x) ^ (1 / p) := mul_comm _ _

/-- **Corollary 4.2** (`lem:error`, `main.tex:680–683`): for `p > 2`, `1 ≤ k`, `b ≥ 8 * k`,
`b ≥ 8 * c₁^2 * ε^{-2} * k^{2/p} * n^{1 - 2/p}`, and `ℓ ≥ 16 * log(n / δ)`, with probability at
least `1 - δ` every coordinate `i : Fin n` simultaneously satisfies
`|x̂_i - x_i| ≤ (ε / c₁) * ‖x_{-k}‖_p / k^{1/p}`. -/
theorem cor_countSketch_lp_error {n k b ℓ : ℕ} (hk : 1 ≤ k) (hb : 1 ≤ b) (hkb : 8 * k ≤ b)
    {p ε c₁ δ : ℝ} (hp : 2 < p) (hε0 : 0 < ε) (hc₁ : 0 < c₁) (hδ0 : 0 < δ)
    (hb_ge : 8 * c₁ ^ 2 * ε ^ (-2 : ℝ) * (k : ℝ) ^ (2 / p) * (n : ℝ) ^ (1 - 2 / p) ≤ (b : ℝ))
    (hℓ_ge : 16 * Real.log ((n : ℝ) / δ) ≤ (ℓ : ℝ)) (x : Fin n → ℝ) :
    1 - δ ≤ countSketchProb (ℓ := ℓ) (b := b) (n := n)
      (fun ω ↦ ∀ i : Fin n,
        |countSketchVecEst ω x i - x i| ≤
          ε * lpNorm p (tailVec k x) / (c₁ * (k : ℝ) ^ (1 / p))) := by
  classical
  have hp0 : 0 < p := by linarith
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hbase := countSketch_tail_guarantee hb hkb hδ0 hℓ_ge x
  -- Compare thresholds: `√8 * ‖x_{-k}‖_2 / √b ≤ ε * ‖x_{-k}‖_p / (c₁ * k^(1/p))`.
  have hthr : Real.sqrt 8 * lpNorm 2 (tailVec k x) / Real.sqrt (b : ℝ) ≤
      ε * lpNorm p (tailVec k x) / (c₁ * (k : ℝ) ^ (1 / p)) := by
    have h2p := lpNorm_two_le_rpow_mul_lpNorm hp (tailVec k x)
    have hfactor : Real.sqrt 8 * (n : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) / Real.sqrt (b : ℝ) ≤
        ε / (c₁ * (k : ℝ) ^ (1 / p)) := by
      have hden_pos : 0 < c₁ * (k : ℝ) ^ (1 / p) := mul_pos hc₁ (Real.rpow_pos_of_pos hk_pos _)
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hb_pos) hden_pos]
      have hlhs_nn : 0 ≤ Real.sqrt 8 * (n : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) *
          (c₁ * (k : ℝ) ^ (1 / p)) := by positivity
      have hrhs_nn : 0 ≤ ε * Real.sqrt (b : ℝ) := by positivity
      have hsq : (Real.sqrt 8 * (n : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) * (c₁ * (k : ℝ) ^ (1 / p))) ^ 2 ≤
          (ε * Real.sqrt (b : ℝ)) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
          Real.sq_sqrt hb_pos.le]
        have hn_sq : ((n : ℝ) ^ ((1 : ℝ) / 2 - 1 / p)) ^ 2 = (n : ℝ) ^ (1 - 2 / p) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
          congr 1; push_cast; ring
        have hk_sq : ((k : ℝ) ^ (1 / p)) ^ 2 = (k : ℝ) ^ (2 / p) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]
          congr 1; push_cast; ring
        rw [hn_sq, hk_sq]
        have hε_neg2 : ε ^ (-2 : ℝ) = (ε ^ 2)⁻¹ := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hε0.le,
            Real.rpow_natCast]
        rw [hε_neg2] at hb_ge
        have hmul := mul_le_mul_of_nonneg_left hb_ge (sq_nonneg ε)
        have hcancel : ε ^ 2 * (8 * c₁ ^ 2 * (ε ^ 2)⁻¹ * (k : ℝ) ^ (2 / p) *
            (n : ℝ) ^ (1 - 2 / p)) =
            8 * (n : ℝ) ^ (1 - 2 / p) * (c₁ ^ 2 * (k : ℝ) ^ (2 / p)) := by
          field_simp [hε0.ne']
        linarith
      nlinarith
    calc Real.sqrt 8 * lpNorm 2 (tailVec k x) / Real.sqrt (b : ℝ)
        ≤ Real.sqrt 8 * ((n : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) * lpNorm p (tailVec k x)) /
            Real.sqrt (b : ℝ) := by gcongr
      _ = (Real.sqrt 8 * (n : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) / Real.sqrt (b : ℝ)) *
            lpNorm p (tailVec k x) := by ring
      _ ≤ (ε / (c₁ * (k : ℝ) ^ (1 / p))) * lpNorm p (tailVec k x) :=
          mul_le_mul_of_nonneg_right hfactor (lpNorm_nonneg p _)
      _ = ε * lpNorm p (tailVec k x) / (c₁ * (k : ℝ) ^ (1 / p)) := by ring
  refine hbase.trans ?_
  rw [countSketchProb_eq, countSketchProb_eq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Nat.cast_le.mpr (Finset.card_le_card fun ω hω ↦ ?_)
  refine Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, fun i ↦ ((Finset.mem_filter.mp hω).2 i).trans hthr⟩

/-! ### Lemma 4.3: Top-`k` Support Approximation & `‖x - x̂_J‖_p^p` Error (`main.tex:686–732`) -/

private lemma rpow_sub_rpow_le {a b p : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (hp : 1 ≤ p) :
    a ^ p - b ^ p ≤ p * a ^ (p - 1) * (a - b) := by
  have ha : 0 ≤ a := hb.trans hba
  have hp0 : 0 < p := by linarith
  by_cases hEq : b = a
  · subst hEq; simp
  have hlt : b < a := lt_of_le_of_ne hba hEq
  by_cases hb0 : b = 0
  · subst hb0
    rw [Real.zero_rpow hp0.ne', sub_zero, sub_zero]
    have ha_pos : 0 < a := hlt
    have hsplit : a ^ (p - 1) * a = a ^ p := by
      conv_rhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add ha_pos, Real.rpow_one]
    calc a ^ p = 1 * (a ^ (p - 1) * a) := by rw [one_mul, hsplit]
      _ ≤ p * (a ^ (p - 1) * a) :=
        mul_le_mul_of_nonneg_right hp (mul_nonneg (Real.rpow_nonneg ha _) ha)
      _ = p * a ^ (p - 1) * a := by ring
  have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ p) (Set.Icc b a) := fun t ht ↦
    (Real.continuousAt_rpow_const t p (Or.inl (lt_of_lt_of_le hb_pos ht.1).ne')).continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ioo b a, HasDerivAt (fun s : ℝ ↦ s ^ p) (p * t ^ (p - 1)) t :=
    fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (hb_pos.trans ht.1).ne')
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ p)
    (fun t ↦ p * t ^ (p - 1)) hlt hcont hderiv
  have hcp : c ^ (p - 1) ≤ a ^ (p - 1) :=
    Real.rpow_le_rpow (hb_pos.trans hc.1).le hc.2.le (by linarith)
  have hdiv : (a ^ p - b ^ p) / (a - b) ≤ p * a ^ (p - 1) := by
    rw [← hslope]
    exact mul_le_mul_of_nonneg_left hcp hp0.le
  exact (div_le_iff₀ (sub_pos.mpr hlt)).mp hdiv

private lemma add_rpow_le_two_rpow_mul {u v q : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hq : 0 ≤ q) :
    (u + v) ^ q ≤ (2 : ℝ) ^ q * (u ^ q + v ^ q) := by
  have hmax : u + v ≤ 2 * max u v := by
    rcases le_total u v with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have hm_nn : 0 ≤ max u v := le_max_of_le_left hu
  calc (u + v) ^ q ≤ (2 * max u v) ^ q := Real.rpow_le_rpow (add_nonneg hu hv) hmax hq
    _ = (2 : ℝ) ^ q * (max u v) ^ q := Real.mul_rpow (by norm_num) hm_nn
    _ ≤ (2 : ℝ) ^ q * (u ^ q + v ^ q) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) q)
        rcases le_total u v with h | h
        · rw [max_eq_right h]; linarith [Real.rpow_nonneg hu q]
        · rw [max_eq_left h]; linarith [Real.rpow_nonneg hv q]

/-- Sharp `O_p(ε)` version of **Lemma 4.3** (`main.tex:686–726`): if `I` is a top-`k` set of `x`,
`J` is a top-`k` set of `x̂`, and `|x̂_i - x_i| ≤ ε * ‖x_{-k}‖_p / (c₁ * k^{1/p})` for all `i`,
then `S_I - S_J ≤ p * 2 ^ (p + 1) * (ε / c₁) * ‖x_{-k}‖_p^p`. -/
theorem lem_S_J_ge_S_I_sub_sharp {n k : ℕ} (hk : 1 ≤ k) {p ε c₁ : ℝ}
    (hp : 2 < p) (hε0 : 0 ≤ ε) (hc₁ : 0 < c₁) (hεc : 2 * ε ≤ c₁)
    {x xhat : Fin n → ℝ} {I J : Finset (Fin n)}
    (hI : IsTopKSet k x I) (hJ : IsTopKSet k xhat J)
    (herr : ∀ i : Fin n, |xhat i - x i| ≤ ε * lpNorm p (tailVec k x) / (c₁ * (k : ℝ) ^ (1 / p))) :
    ∑ i ∈ I, |x i| ^ p - ∑ j ∈ J, |x j| ^ p ≤
      p * (2 : ℝ) ^ (p + 1) * (ε / c₁) * lpNormPow p (tailVec k x) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let R := lpNormPow p (tailVec k x)
  let r := lpNorm p (tailVec k x)
  let Δ := ε * r / (c₁ * (k : ℝ) ^ (1 / p))
  have hΔ_nn : 0 ≤ Δ := div_nonneg (mul_nonneg hε0 (lpNorm_nonneg p _))
    (mul_nonneg hc₁.le (Real.rpow_nonneg hk_pos.le _))
  -- Split `I` and `J` along `I ∩ J` and biject `I \ J` with `J \ I`.
  have hcard : (I \ J).card = (J \ I).card := by
    have h1 := Finset.card_sdiff_add_card_inter I J
    have h2 := Finset.card_sdiff_add_card_inter J I
    rw [Finset.inter_comm] at h2
    have hIJ : I.card = J.card := hI.1.trans hJ.1.symm
    omega
  let e := Finset.equivOfCardEq hcard
  have hdiff_eq : ∑ i ∈ I, |x i| ^ p - ∑ j ∈ J, |x j| ^ p =
      ∑ i ∈ I \ J, (|x i| ^ p - |x (if hi : i ∈ I \ J then (e ⟨i, hi⟩).1 else i)| ^ p) := by
    have hI_split : ∑ i ∈ I, |x i| ^ p = ∑ i ∈ I ∩ J, |x i| ^ p + ∑ i ∈ I \ J, |x i| ^ p := by
      have : I = (I ∩ J) ∪ (I \ J) := by
        ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      conv_lhs => rw [this]
      rw [Finset.sum_union (Finset.disjoint_left.mpr fun z h1 h2 ↦
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)]
    have hJ_split : ∑ j ∈ J, |x j| ^ p = ∑ j ∈ I ∩ J, |x j| ^ p + ∑ j ∈ J \ I, |x j| ^ p := by
      have : J = (I ∩ J) ∪ (J \ I) := by
        ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      conv_lhs => rw [this]
      rw [Finset.sum_union (Finset.disjoint_left.mpr fun z h1 h2 ↦
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1)]
    have hbij : ∑ j ∈ J \ I, |x j| ^ p =
        ∑ i ∈ I \ J, |x (if hi : i ∈ I \ J then (e ⟨i, hi⟩).1 else i)| ^ p := by
      refine (Finset.sum_bij (fun i hi ↦ (e ⟨i, hi⟩).1) (fun i hi ↦ (e ⟨i, hi⟩).2)
        (fun i₁ hi₁ i₂ hi₂ h ↦ congrArg Subtype.val (e.injective (Subtype.ext h)))
        (fun j hj ↦ ⟨(e.symm ⟨j, hj⟩).1, (e.symm ⟨j, hj⟩).2, by simp⟩)
        fun i hi ↦ by simp [hi]).symm
    rw [hI_split, hJ_split, hbij, Finset.sum_sub_distrib]
    ring
  rw [hdiff_eq]
  -- Pointwise bound on each pair `(i, j = e(i))`: `|x j| ≤ |x i| ≤ |x j| + 2 Δ`.
  let b_of : Fin n → ℝ := fun i ↦ |x (if hi : i ∈ I \ J then (e ⟨i, hi⟩).1 else i)|
  have hpt : ∀ i ∈ I \ J, |x i| ^ p - (b_of i) ^ p ≤
      p * (2 : ℝ) ^ (p - 1) * ((b_of i) ^ (p - 1) * (2 * Δ) + (2 * Δ) ^ p) := by
    intro i hi
    have hiI : i ∈ I := (Finset.mem_sdiff.mp hi).1
    have hiJ : i ∉ J := (Finset.mem_sdiff.mp hi).2
    let j := (e ⟨i, hi⟩).1
    have hjJ : j ∈ J := (Finset.mem_sdiff.mp (e ⟨i, hi⟩).2).1
    have hjI : j ∉ I := (Finset.mem_sdiff.mp (e ⟨i, hi⟩).2).2
    have hb_eq : b_of i = |x j| := by simp only [b_of, hi, ↓reduceDIte, j]
    rw [hb_eq]
    have hle : |x j| ≤ |x i| := hI.2 i hiI j hjI
    have hgap : |x i| - |x j| ≤ 2 * Δ := by
      have h1 : |xhat i| ≤ |xhat j| := hJ.2 j hjJ i hiJ
      have h2 : |x i| - |xhat i| ≤ Δ := by
        have := abs_sub_abs_le_abs_sub (x i) (xhat i)
        have hsym : |x i - xhat i| = |xhat i - x i| := abs_sub_comm _ _
        linarith [herr i]
      have h3 : |xhat j| - |x j| ≤ Δ := by
        have := abs_sub_abs_le_abs_sub (xhat j) (x j)
        linarith [herr j]
      linarith
    have hmvt := rpow_sub_rpow_le (abs_nonneg (x j)) hle hp1.le
    have hax : |x i| ^ (p - 1) ≤ (|x j| + 2 * Δ) ^ (p - 1) :=
      Real.rpow_le_rpow (abs_nonneg _) (by linarith) (by linarith)
    have hadd := add_rpow_le_two_rpow_mul (q := p - 1) (abs_nonneg (x j))
      (by positivity : 0 ≤ 2 * Δ) (by linarith)
    have hpow2 : (2 * Δ) ^ (p - 1) * (2 * Δ) = (2 * Δ) ^ p := by
      by_cases h0 : 2 * Δ = 0
      · rw [h0, mul_zero, Real.zero_rpow hp0.ne']
      · have hpos : 0 < 2 * Δ := lt_of_le_of_ne (by positivity) (Ne.symm h0)
        conv_rhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]
    calc |x i| ^ p - |x j| ^ p
        ≤ p * |x i| ^ (p - 1) * (|x i| - |x j|) := hmvt
      _ ≤ p * (|x j| + 2 * Δ) ^ (p - 1) * (2 * Δ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hax hp0.le) hgap (sub_nonneg.mpr hle)
            (mul_nonneg hp0.le (Real.rpow_nonneg
              (add_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) hΔ_nn)) _))
      _ ≤ p * ((2 : ℝ) ^ (p - 1) * (|x j| ^ (p - 1) + (2 * Δ) ^ (p - 1))) * (2 * Δ) := by
          gcongr
      _ = p * (2 : ℝ) ^ (p - 1) * (|x j| ^ (p - 1) * (2 * Δ) + (2 * Δ) ^ (p - 1) * (2 * Δ)) := by
          ring
      _ = p * (2 : ℝ) ^ (p - 1) * (|x j| ^ (p - 1) * (2 * Δ) + (2 * Δ) ^ p) := by rw [hpow2]
  -- Sum over `I \ J` and apply Hölder with conjugate exponents `p / (p - 1)` and `p`.
  have hsum_b : ∑ i ∈ I \ J, (b_of i) ^ p ≤ R := by
    have hbij : ∑ i ∈ I \ J, (b_of i) ^ p = ∑ j ∈ J \ I, |x j| ^ p :=
      Finset.sum_bij (fun i hi ↦ (e ⟨i, hi⟩).1) (fun i hi ↦ (e ⟨i, hi⟩).2)
        (fun i₁ hi₁ i₂ hi₂ h ↦ congrArg Subtype.val (e.injective (Subtype.ext h)))
        (fun j hj ↦ ⟨(e.symm ⟨j, hj⟩).1, (e.symm ⟨j, hj⟩).2, by simp⟩)
        fun i hi ↦ by simp only [b_of, hi, ↓reduceDIte]
    rw [hbij]
    have hsubI : J \ I ⊆ Iᶜ := fun j hj ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp hj).2
    calc ∑ j ∈ J \ I, |x j| ^ p
        ≤ ∑ j ∈ Iᶜ, |x j| ^ p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubI fun _ _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      _ = R := by
          rw [← lpNormPow_sub_restrictFinset hp0 x I, lpNormPow_sub_restrict_eq_tailVec hp0 hI]
  have hcard_le_k : ((I \ J).card : ℝ) ≤ (k : ℝ) := by
    have : (I \ J).card ≤ k :=
      (Finset.card_le_card Finset.sdiff_subset).trans (hI.1.le.trans (Nat.min_le_left k n))
    exact_mod_cast this
  have hholder : ∑ i ∈ I \ J, (b_of i) ^ (p - 1) ≤ R ^ ((p - 1) / p) * (k : ℝ) ^ (1 / p) := by
    have hconj : Real.HolderConjugate (p / (p - 1)) p := by
      rw [Real.holderConjugate_iff]
      refine ⟨?_, ?_⟩
      · rw [one_lt_div (by linarith)]; linarith
      · have : p - 1 ≠ 0 := by linarith
        field_simp [hp0.ne', this]; ring
    have hh := Real.inner_le_Lp_mul_Lq_of_nonneg (s := I \ J)
      (f := fun i ↦ (b_of i) ^ (p - 1)) (g := fun _ ↦ (1 : ℝ)) hconj
      (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (fun _ _ ↦ by norm_num)
    have h1 : (∑ i ∈ I \ J, (b_of i) ^ (p - 1) * (1 : ℝ)) = ∑ i ∈ I \ J, (b_of i) ^ (p - 1) := by
      simp
    have h2 : (∑ i ∈ I \ J, ((b_of i) ^ (p - 1)) ^ (p / (p - 1))) = ∑ i ∈ I \ J, (b_of i) ^ p := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Real.rpow_mul (abs_nonneg _)]
      congr 1; field_simp [show p - 1 ≠ 0 by linarith]
    have h3 : (1 / (p / (p - 1)) : ℝ) = (p - 1) / p := by
      field_simp [hp0.ne', show p - 1 ≠ 0 by linarith]
    have h4 : (∑ _i ∈ I \ J, (1 : ℝ) ^ p) = ((I \ J).card : ℝ) := by simp
    rw [h1, h2, h3, h4] at hh
    refine hh.trans ?_
    exact mul_le_mul
      (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        hsum_b (by positivity))
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hcard_le_k (by positivity))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (lpNormPow_nonneg p _) _)
  have hterm1 : (∑ i ∈ I \ J, (b_of i) ^ (p - 1)) * (2 * Δ) ≤ (2 * ε / c₁) * R := by
    have hR_eq : R ^ ((p - 1) / p) * r = R := by
      dsimp only [r]; rw [lpNorm_eq_rpow]
      by_cases hR0 : R = 0
      · rw [hR0, Real.zero_rpow (by positivity), zero_mul]
      · have hRpos : 0 < R := lt_of_le_of_ne (lpNormPow_nonneg p _) (Ne.symm hR0)
        rw [← Real.rpow_add hRpos]
        have : (p - 1) / p + 1 / p = 1 := by field_simp [hp0.ne']; ring
        rw [this, Real.rpow_one]
    calc (∑ i ∈ I \ J, (b_of i) ^ (p - 1)) * (2 * Δ)
        ≤ (R ^ ((p - 1) / p) * (k : ℝ) ^ (1 / p)) * (2 * Δ) :=
          mul_le_mul_of_nonneg_right hholder (by positivity)
      _ = (2 * ε / c₁) * (R ^ ((p - 1) / p) * r) := by
          dsimp [Δ]; field_simp [hc₁.ne', (Real.rpow_pos_of_pos hk_pos _).ne']
      _ = (2 * ε / c₁) * R := by rw [hR_eq]
  have hterm2 : ((I \ J).card : ℝ) * (2 * Δ) ^ p ≤ (2 * ε / c₁) * R := by
    have hΔp : (2 * Δ) ^ p = (2 * ε / c₁) ^ p * R / (k : ℝ) := by
      have hrw : 2 * Δ = (2 * ε / c₁) * r / (k : ℝ) ^ (1 / p) := by dsimp [Δ]; ring
      rw [hrw, Real.div_rpow (mul_nonneg (by positivity) (lpNorm_nonneg p _))
          (Real.rpow_nonneg hk_pos.le _),
        Real.mul_rpow (by positivity) (lpNorm_nonneg p _),
        lpNorm_rpow hp0.ne', ← Real.rpow_mul hk_pos.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
    have hrpow_le : (2 * ε / c₁) ^ p ≤ 2 * ε / c₁ := by
      have hle1 : 2 * ε / c₁ ≤ 1 := (div_le_one hc₁).mpr hεc
      have hnn : 0 ≤ 2 * ε / c₁ := by positivity
      calc (2 * ε / c₁) ^ p ≤ (2 * ε / c₁) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge' hnn hle1 zero_le_one hp1.le
        _ = 2 * ε / c₁ := Real.rpow_one _
    calc ((I \ J).card : ℝ) * (2 * Δ) ^ p
        ≤ (k : ℝ) * (2 * Δ) ^ p :=
          mul_le_mul_of_nonneg_right hcard_le_k (Real.rpow_nonneg (by positivity) _)
      _ = (2 * ε / c₁) ^ p * R := by rw [hΔp]; field_simp [hk_pos.ne']
      _ ≤ (2 * ε / c₁) * R := mul_le_mul_of_nonneg_right hrpow_le (lpNormPow_nonneg p _)
  calc ∑ i ∈ I \ J, (|x i| ^ p - (b_of i) ^ p)
      ≤ ∑ i ∈ I \ J, p * (2 : ℝ) ^ (p - 1) * ((b_of i) ^ (p - 1) * (2 * Δ) + (2 * Δ) ^ p) :=
        Finset.sum_le_sum hpt
    _ = p * (2 : ℝ) ^ (p - 1) *
          ((∑ i ∈ I \ J, (b_of i) ^ (p - 1)) * (2 * Δ) + ((I \ J).card : ℝ) * (2 * Δ) ^ p) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
          nsmul_eq_mul]
    _ ≤ p * (2 : ℝ) ^ (p - 1) * ((2 * ε / c₁) * R + (2 * ε / c₁) * R) := by
        gcongr
    _ = p * (2 : ℝ) ^ (p + 1) * (ε / c₁) * R := by
        have h2pow : (2 : ℝ) ^ (p - 1) * 4 = (2 : ℝ) ^ (p + 1) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_add (by norm_num)]
          congr 1; ring
        calc p * (2 : ℝ) ^ (p - 1) * ((2 * ε / c₁) * R + (2 * ε / c₁) * R)
            = p * ((2 : ℝ) ^ (p - 1) * 4) * (ε / c₁) * R := by ring
          _ = p * (2 : ℝ) ^ (p + 1) * (ε / c₁) * R := by rw [h2pow]

/-- **Lemma 4.3** (`main.tex:686–726`): `S_J ≥ S_I - O_p(ε^{1 - 1/p}) * ‖x_{-k}‖_p^p` for
`0 ≤ ε ≤ 1`. Immediate corollary of `lem_S_J_ge_S_I_sub_sharp`. -/
theorem lem_S_J_ge_S_I_sub {n k : ℕ} (hk : 1 ≤ k) {p ε c₁ : ℝ}
    (hp : 2 < p) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hc₁ : 0 < c₁) (hεc : 2 * ε ≤ c₁)
    {x xhat : Fin n → ℝ} {I J : Finset (Fin n)}
    (hI : IsTopKSet k x I) (hJ : IsTopKSet k xhat J)
    (herr : ∀ i : Fin n, |xhat i - x i| ≤ ε * lpNorm p (tailVec k x) / (c₁ * (k : ℝ) ^ (1 / p))) :
    ∑ i ∈ I, |x i| ^ p - p * (2 : ℝ) ^ (p + 1) * (ε ^ (1 - 1 / p) / c₁) *
        lpNormPow p (tailVec k x) ≤
      ∑ j ∈ J, |x j| ^ p := by
  have hp0 : 0 < p := by linarith
  have hsharp := lem_S_J_ge_S_I_sub_sharp hk hp hε0 hc₁ hεc hI hJ herr
  have hε_le : ε ≤ ε ^ (1 - 1 / p) := by
    have h1p : 0 < 1 - 1 / p := by
      have : 1 / p < 1 := (div_lt_one hp0).mpr (by linarith)
      linarith
    have hle : 1 - 1 / p ≤ 1 := by linarith [show 0 < 1 / p by positivity]
    calc ε = ε ^ (1 : ℝ) := (Real.rpow_one ε).symm
      _ ≤ ε ^ (1 - 1 / p) := Real.rpow_le_rpow_of_exponent_ge' hε0 hε1 h1p.le hle
  have hmono : p * (2 : ℝ) ^ (p + 1) * (ε / c₁) * lpNormPow p (tailVec k x) ≤
      p * (2 : ℝ) ^ (p + 1) * (ε ^ (1 - 1 / p) / c₁) * lpNormPow p (tailVec k x) := by
    have hnn := lpNormPow_nonneg p (tailVec k x)
    gcongr
  linarith

/-- Approximation of the `k`-residual error by `x - x̂_J` (`main.tex:730–731`): under the
Corollary 4.2 coordinatewise error bound, `‖x_{-k}‖_p^p ≤ ‖x - x̂_J‖_p^p` and
`‖x - x̂_J‖_p^p - ‖x_{-k}‖_p^p ≤ (p * 2^(p + 2) / c₁) * ε * ‖x_{-k}‖_p^p`. -/
theorem lem_residual_hat_x_J_approx {n k : ℕ} (hk : 1 ≤ k) {p ε c₁ : ℝ}
    (hp : 2 < p) (hε0 : 0 ≤ ε) (hc₁ : 0 < c₁) (hεc : 2 * ε ≤ c₁)
    {x xhat : Fin n → ℝ} {J : Finset (Fin n)} (hJ : IsTopKSet k xhat J)
    (herr : ∀ i : Fin n, |xhat i - x i| ≤ ε * lpNorm p (tailVec k x) / (c₁ * (k : ℝ) ^ (1 / p))) :
    lpNormPow p (tailVec k x) ≤ lpNormPow p (x - restrictFinset xhat J) ∧
      lpNormPow p (x - restrictFinset xhat J) - lpNormPow p (tailVec k x) ≤
        p * (2 : ℝ) ^ (p + 2) * (ε / c₁) * lpNormPow p (tailVec k x) := by
  have hp0 : 0 < p := by linarith
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hlb : lpNormPow p (tailVec k x) ≤ lpNormPow p (x - restrictFinset xhat J) :=
    lpNormPow_tailVec_le_of_isKSparse hp0 x (restrictFinset xhat J)
      (isKSparse_restrictFinset xhat (hJ.1.le.trans (Nat.min_le_left k n)))
  refine ⟨hlb, ?_⟩
  let I := topKSet k x
  have hI := topKSet_spec k x
  have hSI_SJ := lem_S_J_ge_S_I_sub_sharp hk hp hε0 hc₁ hεc hI hJ herr
  -- Split `‖x - x̂_J‖_p^p = ∑_{j ∈ J} |x_j - x̂_j|^p + ∑_{j ∉ J} |x_j|^p`.
  have hsplit : lpNormPow p (x - restrictFinset xhat J) =
      ∑ j ∈ J, |xhat j - x j| ^ p + ∑ j ∈ Jᶜ, |x j| ^ p := by
    rw [lpNormPow_eq_sum]
    rw [← Finset.sum_compl_add_sum J, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ by
        simp [Pi.sub_apply, restrictFinset_apply, hj, abs_sub_comm]
    · refine Finset.sum_congr rfl fun j hj ↦ by
        simp [Pi.sub_apply, restrictFinset_apply, Finset.mem_compl.mp hj]
  -- Note `∑_{j ∉ J} |x_j|^p - ‖x_{-k}‖_p^p = S_I - S_J`.
  have hcompl_diff : ∑ j ∈ Jᶜ, |x j| ^ p - lpNormPow p (tailVec k x) =
      ∑ i ∈ I, |x i| ^ p - ∑ j ∈ J, |x j| ^ p := by
    rw [lpNormPow_tailVec_eq_sum_compl hp0 k x]
    have h1 := Finset.sum_compl_add_sum I (f := fun i : Fin n ↦ |x i| ^ p)
    have h2 := Finset.sum_compl_add_sum J (f := fun i : Fin n ↦ |x i| ^ p)
    linarith
  -- Bound `∑_{j ∈ J} |x̂_j - x_j|^p ≤ (ε / c₁) * ‖x_{-k}‖_p^p`.
  have hJ_err : ∑ j ∈ J, |xhat j - x j| ^ p ≤ (ε / c₁) * lpNormPow p (tailVec k x) := by
    have hJ_card : (J.card : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (hJ.1.le.trans (Nat.min_le_left k n))
    have hterm : ∀ j ∈ J, |xhat j - x j| ^ p ≤
        (ε / c₁) ^ p * lpNormPow p (tailVec k x) / (k : ℝ) := by
      intro j _
      have hj := Real.rpow_le_rpow (abs_nonneg _) (herr j) hp0.le
      refine hj.trans_eq ?_
      have hrw : ε * lpNorm p (tailVec k x) / (c₁ * (k : ℝ) ^ (1 / p)) =
          (ε / c₁) * lpNorm p (tailVec k x) / (k : ℝ) ^ (1 / p) := by ring
      rw [hrw, Real.div_rpow (mul_nonneg (by positivity) (lpNorm_nonneg p _))
          (Real.rpow_nonneg hk_pos.le _),
        Real.mul_rpow (by positivity) (lpNorm_nonneg p _),
        lpNorm_rpow hp0.ne', ← Real.rpow_mul hk_pos.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
    have hrpow_le : (ε / c₁) ^ p ≤ ε / c₁ := by
      have hle1 : ε / c₁ ≤ 1 := (div_le_one hc₁).mpr (by linarith)
      calc (ε / c₁) ^ p ≤ (ε / c₁) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge' (by positivity) hle1 zero_le_one (by linarith)
        _ = ε / c₁ := Real.rpow_one _
    calc ∑ j ∈ J, |xhat j - x j| ^ p
        ≤ ∑ _j ∈ J, ((ε / c₁) ^ p * lpNormPow p (tailVec k x) / (k : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = (J.card : ℝ) * ((ε / c₁) ^ p * lpNormPow p (tailVec k x) / (k : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k : ℝ) * ((ε / c₁) ^ p * lpNormPow p (tailVec k x) / (k : ℝ)) :=
          mul_le_mul_of_nonneg_right hJ_card
            (div_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (lpNormPow_nonneg p _))
              hk_pos.le)
      _ = (ε / c₁) ^ p * lpNormPow p (tailVec k x) := by field_simp [hk_pos.ne']
      _ ≤ (ε / c₁) * lpNormPow p (tailVec k x) :=
          mul_le_mul_of_nonneg_right hrpow_le (lpNormPow_nonneg p _)
  have h1_le : (1 : ℝ) ≤ p * (2 : ℝ) ^ (p + 1) := by
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (p + 1) :=
      Real.one_le_rpow (by norm_num) (by linarith)
    nlinarith
  have h2pow : (2 : ℝ) ^ (p + 1) * 2 = (2 : ℝ) ^ (p + 2) := by
    conv_rhs => rw [show p + 2 = (p + 1) + 1 by ring, Real.rpow_add (by norm_num), Real.rpow_one]
  have hcomb : lpNormPow p (x - restrictFinset xhat J) - lpNormPow p (tailVec k x) ≤
      (p * (2 : ℝ) ^ (p + 1) + 1) * (ε / c₁) * lpNormPow p (tailVec k x) := by
    rw [hsplit]
    linarith
  refine hcomb.trans ?_
  have hcoeff : p * (2 : ℝ) ^ (p + 1) + 1 ≤ p * (2 : ℝ) ^ (p + 2) := by nlinarith
  have hfac_nn : 0 ≤ (ε / c₁) * lpNormPow p (tailVec k x) :=
    mul_nonneg (by positivity) (lpNormPow_nonneg p _)
  have hmul := mul_le_mul_of_nonneg_right hcoeff hfac_nn
  linarith

/-! ### Theorem 4.5: `(1 + ε)`-`ℓ_p` Sparse Recovery Upper Bound (`main.tex:742–744`) -/

/-- **Theorem 4.5** (`main.tex:742–744`): for every `p > 2`, `1 ≤ k ≤ n`, `0 < ε ≤ 1/2`, and
`0 < δ ≤ 1/2`, there exists a linear CountSketch sparse-recovery scheme with total sketch
dimension `m = ℓ * b ≤ C_p * ε^{-2p/(p-1)} * k^{2/p} * n^{1 - 2/p} * (log(n / δ) + 1)`
(using `C_p = 512 * p^2 * 2^(2p + 4)`) that always outputs a `k`-sparse vector `x̂_J` and
satisfies `‖x - x̂_J‖_p^p ≤ (1 + ε) * ‖x_{-k}‖_p^p` with probability at least `1 - δ` (in
particular, `≥ 9 / 10` at `δ = 1 / 10`). -/
theorem thm_lp_sparse_recovery_upper {p : ℝ} (hp : 2 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n k : ℕ}, 1 ≤ k → k ≤ n →
      ∀ {ε δ : ℝ}, 0 < ε → ε ≤ 1 / 2 → 0 < δ → δ ≤ 1 / 2 →
      ∃ (ℓ b : ℕ), 1 ≤ ℓ ∧ 1 ≤ b ∧
        ((ℓ * b : ℕ) : ℝ) ≤
          C * ε ^ (-(2 * p / (p - 1))) * (k : ℝ) ^ (2 / p) * (n : ℝ) ^ (1 - 2 / p) *
            (Real.log ((n : ℝ) / δ) + 1) ∧
        (∀ (ω : CountSketchSeed ℓ b n) (x : Fin n → ℝ),
          IsKSparse k (countSketchSparseDecode k ω (countSketchVecMatrix ω *ᵥ x))) ∧
        (∀ x : Fin n → ℝ,
          1 - δ ≤ countSketchProb (ℓ := ℓ) (b := b) (n := n)
            (fun ω ↦ lpNormPow p (x - countSketchSparseDecode k ω (countSketchVecMatrix ω *ᵥ x)) ≤
              (1 + ε) * lpNormPow p (tailVec k x))) := by
  have hp0 : 0 < p := by linarith
  let c₁ : ℝ := p * (2 : ℝ) ^ (p + 2)
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  refine ⟨512 * c₁ ^ 2, by positivity, ?_⟩
  intro n k hk hkn ε δ hε0 hε1 hδ0 hδ1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hk.trans hkn)
  have hkn_r : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
  let B : ℝ := 8 * c₁ ^ 2 * ε ^ (-2 : ℝ) * (k : ℝ) ^ (2 / p) * (n : ℝ) ^ (1 - 2 / p)
  let L : ℝ := 16 * Real.log ((n : ℝ) / δ)
  let b : ℕ := ⌈B⌉₊
  let ℓ : ℕ := max 1 ⌈L⌉₊
  have hc₁_ge1 : (1 : ℝ) ≤ c₁ := by
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (p + 2) := Real.one_le_rpow (by norm_num) (by linarith)
    dsimp [c₁]; nlinarith
  have hε_neg2 : ε ^ (-2 : ℝ) = (ε ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hε0.le, Real.rpow_natCast]
  have hε_inv_ge : (4 : ℝ) ≤ ε ^ (-2 : ℝ) := by
    rw [hε_neg2, show (4 : ℝ) = ((1 / 4 : ℝ))⁻¹ by norm_num]
    exact inv_anti₀ (sq_pos_of_pos hε0) (by nlinarith)
  have hkn_prod : (k : ℝ) ≤ (k : ℝ) ^ (2 / p) * (n : ℝ) ^ (1 - 2 / p) := by
    have h1 : (k : ℝ) ^ (1 - 2 / p) ≤ (n : ℝ) ^ (1 - 2 / p) := by
      refine Real.rpow_le_rpow hk_pos.le hkn_r ?_
      have : 2 / p < 1 := (div_lt_one hp0).mpr hp
      linarith
    calc (k : ℝ) = (k : ℝ) ^ ((2 / p) + (1 - 2 / p)) := by
            rw [show 2 / p + (1 - 2 / p) = 1 by ring, Real.rpow_one]
      _ = (k : ℝ) ^ (2 / p) * (k : ℝ) ^ (1 - 2 / p) := Real.rpow_add hk_pos _ _
      _ ≤ (k : ℝ) ^ (2 / p) * (n : ℝ) ^ (1 - 2 / p) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hk_pos.le _)
  have hB_ge_8k : 8 * (k : ℝ) ≤ B := by
    have hc1_sq : (1 : ℝ) ≤ c₁ ^ 2 := by nlinarith
    have hfac : (8 : ℝ) ≤ 8 * c₁ ^ 2 * ε ^ (-2 : ℝ) := by nlinarith
    have hprod_nn : 0 ≤ (k : ℝ) ^ (2 / p) * (n : ℝ) ^ (1 - 2 / p) := by positivity
    calc 8 * (k : ℝ) ≤ 8 * ((k : ℝ) ^ (2 / p) * (n : ℝ) ^ (1 - 2 / p)) := by linarith
      _ ≤ (8 * c₁ ^ 2 * ε ^ (-2 : ℝ)) * ((k : ℝ) ^ (2 / p) * (n : ℝ) ^ (1 - 2 / p)) :=
          mul_le_mul_of_nonneg_right hfac hprod_nn
      _ = B := by dsimp [B]; ring
  have hb_ge_B : B ≤ (b : ℝ) := Nat.le_ceil B
  have hkb : 8 * k ≤ b := by
    have : (8 * k : ℝ) ≤ (b : ℝ) := by
      have h8k := hB_ge_8k.trans hb_ge_B
      simpa using h8k
    exact_mod_cast this
  have hb1 : 1 ≤ b := by omega
  have hℓ1 : 1 ≤ ℓ := le_max_left 1 _
  have hℓ_ge_L : L ≤ (ℓ : ℝ) := (Nat.le_ceil L).trans (by exact_mod_cast le_max_right 1 ⌈L⌉₊)
  have hB_ge1 : (1 : ℝ) ≤ B := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hb_le : (b : ℝ) ≤ 2 * B := by
    have hceil : (b : ℝ) < B + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hlog_nn : 0 ≤ Real.log ((n : ℝ) / δ) := by
    refine Real.log_nonneg ?_
    rw [one_le_div hδ0]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (hk.trans hkn)
    linarith
  have hℓ_le : (ℓ : ℝ) ≤ 32 * (Real.log ((n : ℝ) / δ) + 1) := by
    have h1 : (⌈L⌉₊ : ℝ) ≤ L + 1 := (Nat.ceil_lt_add_one (by dsimp [L]; positivity)).le
    have h2 : (ℓ : ℝ) ≤ max (1 : ℝ) (⌈L⌉₊ : ℝ) := by
      dsimp [ℓ]; push_cast; exact le_rfl
    have hmax : max (1 : ℝ) (⌈L⌉₊ : ℝ) ≤ 32 * (Real.log ((n : ℝ) / δ) + 1) := by
      refine max_le (by linarith) ?_
      dsimp [L] at h1; linarith
    exact h2.trans hmax
  have hε_exp : ε ^ (-2 : ℝ) ≤ ε ^ (-(2 * p / (p - 1))) := by
    refine Real.rpow_le_rpow_of_exponent_ge hε0 (by linarith) ?_
    have hpm1 : 0 < p - 1 := by linarith
    rw [neg_le_neg_iff, le_div_iff₀ hpm1]
    linarith
  have hdim_le : ((ℓ * b : ℕ) : ℝ) ≤
      512 * c₁ ^ 2 * ε ^ (-(2 * p / (p - 1))) * (k : ℝ) ^ (2 / p) * (n : ℝ) ^ (1 - 2 / p) *
        (Real.log ((n : ℝ) / δ) + 1) := by
    push_cast
    have hprod := mul_le_mul hℓ_le hb_le (by positivity) (by positivity)
    have hrhs_le : 32 * (Real.log ((n : ℝ) / δ) + 1) * (2 * B) ≤
        512 * c₁ ^ 2 * ε ^ (-(2 * p / (p - 1))) * (k : ℝ) ^ (2 / p) * (n : ℝ) ^ (1 - 2 / p) *
          (Real.log ((n : ℝ) / δ) + 1) := by
      have hB_le : B ≤ 8 * c₁ ^ 2 * ε ^ (-(2 * p / (p - 1))) *
          (k : ℝ) ^ (2 / p) * (n : ℝ) ^ (1 - 2 / p) := by
        dsimp [B]
        gcongr
      calc 32 * (Real.log ((n : ℝ) / δ) + 1) * (2 * B)
          = 64 * B * (Real.log ((n : ℝ) / δ) + 1) := by ring
        _ ≤ 64 * (8 * c₁ ^ 2 * ε ^ (-(2 * p / (p - 1))) *
              (k : ℝ) ^ (2 / p) * (n : ℝ) ^ (1 - 2 / p)) * (Real.log ((n : ℝ) / δ) + 1) := by
            gcongr
        _ = 512 * c₁ ^ 2 * ε ^ (-(2 * p / (p - 1))) * (k : ℝ) ^ (2 / p) * (n : ℝ) ^ (1 - 2 / p) *
              (Real.log ((n : ℝ) / δ) + 1) := by ring
    exact hprod.trans hrhs_le
  refine ⟨ℓ, b, hℓ1, hb1, hdim_le, fun ω x ↦ isKSparse_countSketchSparseDecode k ω _, ?_⟩
  intro x
  classical
  have hcor := cor_countSketch_lp_error hk hb1 hkb hp hε0 hc₁_pos hδ0 hb_ge_B hℓ_ge_L x
  refine hcor.trans ?_
  rw [countSketchProb_eq, countSketchProb_eq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Nat.cast_le.mpr (Finset.card_le_card fun ω hω ↦ ?_)
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  have herr := (Finset.mem_filter.mp hω).2
  have hdec : countSketchSparseDecode k ω (countSketchVecMatrix ω *ᵥ x) =
      restrictFinset (countSketchVecEst ω x) (topKSet k (countSketchVecEst ω x)) := by
    simp only [countSketchSparseDecode, countSketchDecodeVec_mulVec]
  rw [hdec]
  have happrox := (lem_residual_hat_x_J_approx hk hp hε0.le hc₁_pos (by linarith)
    (topKSet_spec k (countSketchVecEst ω x)) herr).2
  have hcancel : p * (2 : ℝ) ^ (p + 2) * (ε / c₁) = ε := by
    dsimp [c₁]; field_simp [hc₁_pos.ne']
  rw [hcancel] at happrox
  linarith

/-- Unconditional non-degenerate joint-hypothesis witness for `thm_lp_sparse_recovery_upper`
(Theorem 4.5) at `p = 3`, `n = 4`, `k = 2`, `ε = 1 / 4`, `δ = 1 / 10`, and `x = ![3, 2, 1, 0]`. -/
theorem thm_lp_sparse_recovery_upper_witness :
    ∃ (ℓ b : ℕ), 1 ≤ ℓ ∧ 1 ≤ b ∧
      9 / 10 ≤ countSketchProb (ℓ := ℓ) (b := b) (n := 4)
        (fun ω ↦
          IsKSparse 2 (countSketchSparseDecode 2 ω (countSketchVecMatrix ω *ᵥ ![3, 2, 1, 0])) ∧
          lpNormPow 3 (![3, 2, 1, 0] -
            countSketchSparseDecode 2 ω (countSketchVecMatrix ω *ᵥ ![3, 2, 1, 0])) ≤
            (5 / 4) * lpNormPow 3 (tailVec 2 ![3, 2, 1, 0])) := by
  classical
  obtain ⟨C, _, hthm⟩ := thm_lp_sparse_recovery_upper (p := 3) (by norm_num)
  obtain ⟨ℓ, b, hℓ, hb, _, hsp, hprob⟩ :=
    hthm (n := 4) (k := 2) (by norm_num) (by norm_num)
      (ε := 1 / 4) (δ := 1 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨ℓ, b, hℓ, hb, ?_⟩
  have hp := hprob ![3, 2, 1, 0]
  have h19 : (1 - (1 / 10 : ℝ)) = 9 / 10 := by norm_num
  have h54 : (1 + (1 / 4 : ℝ)) = 5 / 4 := by norm_num
  rw [h19, h54] at hp
  refine hp.trans ?_
  rw [countSketchProb_eq, countSketchProb_eq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Nat.cast_le.mpr (Finset.card_le_card fun ω hω ↦ ?_)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    ⟨hsp ω ![3, 2, 1, 0], (Finset.mem_filter.mp hω).2⟩⟩

end

end Papers.arxiv_2408_08494
