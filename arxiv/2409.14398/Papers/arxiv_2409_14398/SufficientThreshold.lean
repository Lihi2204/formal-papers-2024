module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahar Diskin, Anna Geisler, "Minimum degree
   k and k-connectedness usually arrive together", arXiv:2409.14398v1 (2024),
   https://arxiv.org/abs/2409.14398, DOI: https://doi.org/10.1016/j.disc.2025.114453. Original
   paper copyright (c) 2024 the author(s) (published version 2025), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Percolation.ThinningSprinkling
public import Papers.arxiv_2409_14398.Preliminaries
public import TauCeti.Probability.Independence.DisjointBlocks

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Bounds
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Percolation Threshold Parameter, Binomial Tails, and Asymptotic Toolkit (Diskin–Geisler)

Section 3 threshold parameter (Equation (1), $dp = O(\log n)$), sprinkling decomposition, binomial
lower-tail bounds, and shared disjoint-block / asymptotic helpers (`main.tex`,
lines 125–148) for Sahar Diskin and Anna Geisler, *Minimum degree $k$ and $k$-connectedness usually
arrive together* (`arXiv:2409.14398`).

## Main declarations

- `Papers.arxiv_2409_14398.thresholdProb`, `Papers.arxiv_2409_14398.thresholdProb_def`,
  `Papers.arxiv_2409_14398.coe_thresholdProb`,
  `Papers.arxiv_2409_14398.one_sub_thresholdProb_pow`,
  `Papers.arxiv_2409_14398.mul_thresholdProb_le_log`,
  `Papers.arxiv_2409_14398.sprinkling_thresholdProb_params`.
- `Papers.arxiv_2409_14398.bondMeasure_real_card_open_le`,
  `Papers.arxiv_2409_14398.binomial_tail_le_of_mul_le`,
  `Papers.arxiv_2409_14398.binomial_tail_le_exp_mul_pow`,
  `Papers.arxiv_2409_14398.incEdges`, `Papers.arxiv_2409_14398.incEdges_def`,
  `Papers.arxiv_2409_14398.mem_incEdges`,
  `Papers.arxiv_2409_14398.exists_nontrivial_sufficientThreshold_witness`.

## Source correspondence

- `main.tex` (`arXiv:2409.14398`):
  - Equation (1), $dp = O(\log n)$ (`l.137–144`): `thresholdProb`, `one_sub_thresholdProb_pow`,
    `mul_thresholdProb_le_log`.
  - `l.146` (sprinkling exposure decomposition): `sprinkling_thresholdProb_params`.
-/

@[expose] public section

namespace Papers.arxiv_2409_14398

open SimpleGraph MeasureTheory ProbabilityTheory Filter
open scoped Finset Topology ENNReal

/-! ### 1. Percolation parameter, Equation (1), and sprinkling decomposition -/

/-- Critical bond-percolation parameter $p = 1 - (\phi / n)^{1/d}$ clamped to `unitInterval`. -/
noncomputable def thresholdProb (n d : ℕ) (φ : ℝ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (1 - (φ / (n : ℝ)) ^ ((1 : ℝ) / (d : ℝ)))

/-- Definitional expansion of `thresholdProb`. -/
theorem thresholdProb_def (n d : ℕ) (φ : ℝ) :
    thresholdProb n d φ = Set.projIcc 0 1 zero_le_one (1 - (φ / n) ^ ((1 : ℝ) / d)) := rfl

/-- Real value of `thresholdProb n d φ` on the admissible range `1 ≤ n`, `1 ≤ d`, `0 ≤ φ ≤ n`. -/
theorem coe_thresholdProb {n d : ℕ} {φ : ℝ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hφ0 : 0 ≤ φ)
    (hφn : φ ≤ n) : (thresholdProb n d φ : ℝ) = 1 - (φ / (n : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have hq0 : 0 ≤ φ / n := div_nonneg hφ0 hn0.le
  rw [thresholdProb_def]
  exact congrArg Subtype.val <| Set.projIcc_of_mem zero_le_one
    ⟨sub_nonneg.mpr (Real.rpow_le_one hq0 ((div_le_one hn0).mpr hφn)
      (div_pos zero_lt_one (Nat.cast_pos.mpr hd)).le), sub_le_self 1 (Real.rpow_nonneg hq0 _)⟩

/-- Exact power identity `(1 - thresholdProb n d φ) ^ d = φ / n`. -/
theorem one_sub_thresholdProb_pow {n d : ℕ} {φ : ℝ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hφ0 : 0 ≤ φ)
    (hφn : φ ≤ n) : (1 - (thresholdProb n d φ : ℝ)) ^ d = φ / (n : ℝ) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [coe_thresholdProb hn hd hφ0 hφn, sub_sub_cancel, ← Real.rpow_natCast,
    ← Real.rpow_mul (div_nonneg hφ0 (Nat.cast_nonneg n)), one_div_mul_cancel hd_ne, Real.rpow_one]

/-- Degree-density upper bound `d * thresholdProb n d φ ≤ log n` when `1 ≤ n`, `1 ≤ d`, and
`1 ≤ φ ≤ n`. -/
theorem mul_thresholdProb_le_log {n d : ℕ} {φ : ℝ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hφ1 : 1 ≤ φ)
    (hφn : φ ≤ n) : (d : ℝ) * (thresholdProb n d φ : ℝ) ≤ Real.log (n : ℝ) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hφ0 : 0 < φ := by linarith
  rw [coe_thresholdProb hn hd hφ0.le hφn, Real.rpow_def_of_pos (div_pos hφ0 hn0)]
  calc (d : ℝ) * (1 - Real.exp (Real.log (φ / (n : ℝ)) * ((1 : ℝ) / (d : ℝ))))
      ≤ (d : ℝ) * -(Real.log (φ / (n : ℝ)) * ((1 : ℝ) / (d : ℝ))) := mul_le_mul_of_nonneg_left
          (by linarith [Real.add_one_le_exp (Real.log (φ / (n : ℝ)) * ((1 : ℝ) / (d : ℝ)))]) hd0.le
    _ = Real.log (n : ℝ) - Real.log φ := by
        rw [Real.log_div hφ0.ne' hn0.ne']; field_simp [hd0.ne']; ring
    _ ≤ Real.log (n : ℝ) := sub_le_self _ (Real.log_nonneg hφ1)

/-- Sprinkling decomposition: setting `p₂ = 1 / d` and `φ₁ = φ / (1 - 1 / d) ^ d`, we have
`φ ≤ φ₁ ≤ e² * φ`, `p₁ ≤ p`, `p₁ < 1`, and `sprinklingProb p₁ p = p₂`. -/
theorem sprinkling_thresholdProb_params {n d : ℕ} {φ : ℝ} (hn : 1 ≤ n) (hd : 2 ≤ d)
    (hφ1 : 1 ≤ φ) (hφn : Real.exp 2 * φ ≤ n) :
    let p := thresholdProb n d φ
    let p₂ : unitInterval := Set.projIcc 0 1 zero_le_one (1 / (d : ℝ))
    let φ₁ : ℝ := φ / (1 - 1 / (d : ℝ)) ^ d
    let p₁ := thresholdProb n d φ₁
    (p₂ : ℝ) = 1 / (d : ℝ) ∧ φ ≤ φ₁ ∧ φ₁ ≤ Real.exp 2 * φ ∧ p₁ ≤ p ∧ (p₁ : ℝ) < 1 ∧
      ProbabilityTheory.sprinklingProb p₁ p = p₂ := by
  intro p p₂ φ₁ p₁; have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd1; have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hφ0 : 0 < φ := by linarith
  have hp2_eq : (p₂ : ℝ) = 1 / (d : ℝ) := congrArg Subtype.val <| Set.projIcc_of_mem zero_le_one
    ⟨div_nonneg zero_le_one hd0.le, (div_le_one hd0).mpr (by exact_mod_cast hd1)⟩
  have h1d_pos : 0 < 1 - 1 / (d : ℝ) := by rw [sub_pos, div_lt_one hd0]; exact_mod_cast hd
  have hpow_pos : 0 < (1 - 1 / (d : ℝ)) ^ d := pow_pos h1d_pos d
  have hpow_ge : Real.exp (-2) ≤ (1 - 1 / (d : ℝ)) ^ d := by
    have hprod : 1 ≤ (1 + 2 / (d : ℝ)) * (1 - 1 / (d : ℝ)) := by
      have : (2 : ℝ) ≤ d := (by exact_mod_cast hd); field_simp [hd0.ne']; nlinarith
    have hstep : Real.exp (-(2 / (d : ℝ))) ≤ 1 - 1 / (d : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left (hprod.trans (mul_le_mul_of_nonneg_right
        (add_comm (2 / (d : ℝ)) 1 ▸ Real.add_one_le_exp (2 / (d : ℝ))) h1d_pos.le))
        (Real.exp_pos (-(2 / (d : ℝ)))).le
      rwa [mul_one, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h1
    simpa [← Real.exp_nat_mul, show (d : ℝ) * -(2 / (d : ℝ)) = -2 by field_simp [hd0.ne']] using
      pow_le_pow_left₀ (Real.exp_pos _).le hstep d
  have hφ_le_φ₁ : φ ≤ φ₁ := (le_div_iff₀ hpow_pos).mpr <|
    mul_le_of_le_one_right hφ0.le (pow_le_one₀ h1d_pos.le (sub_le_self 1 (by positivity)))
  have hφ₁_le : φ₁ ≤ Real.exp 2 * φ := (div_le_iff₀ hpow_pos).mpr <| by
    have h2 := mul_le_mul_of_nonneg_left hpow_ge (Real.exp_pos 2).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2; nlinarith
  have hp_eq := coe_thresholdProb hn hd1 hφ0.le (hφ_le_φ₁.trans (hφ₁_le.trans hφn))
  have hp₁_eq := coe_thresholdProb hn hd1 (hφ0.le.trans hφ_le_φ₁) (hφ₁_le.trans hφn)
  have hp₁_le_p : p₁ ≤ p := by
    change (p₁ : ℝ) ≤ (p : ℝ); rw [hp₁_eq, hp_eq]
    linarith [Real.rpow_le_rpow (div_nonneg hφ0.le hn0.le)
      (div_le_div_of_nonneg_right hφ_le_φ₁ hn0.le) (div_nonneg zero_le_one hd0.le)]
  have hp₁_lt : (p₁ : ℝ) < 1 := by
    rw [hp₁_eq]; linarith [Real.rpow_pos_of_pos (div_pos (hφ0.trans_le hφ_le_φ₁) hn0) ((1 : ℝ) / d)]
  refine ⟨hp2_eq, hφ_le_φ₁, hφ₁_le, hp₁_le_p, hp₁_lt, Subtype.ext ?_⟩
  have h1s := one_sub_sprinklingProb hp₁_le_p hp₁_lt
  have hratio : (φ₁ / n) ^ ((1 : ℝ) / d) = (φ / n) ^ ((1 : ℝ) / d) / (1 - 1 / (d : ℝ)) := by
    rw [show φ₁ / (n : ℝ) = (φ / (n : ℝ)) / (1 - 1 / (d : ℝ)) ^ d by
        dsimp only [φ₁]; rw [div_right_comm],
      Real.div_rpow (div_nonneg hφ0.le hn0.le) hpow_pos.le, ← Real.rpow_natCast,
      ← Real.rpow_mul h1d_pos.le, mul_one_div_cancel hd0.ne', Real.rpow_one]
  rw [show 1 - (p : ℝ) = (φ / (n : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) by rw [hp_eq]; ring,
    show 1 - (p₁ : ℝ) = (φ₁ / (n : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) by rw [hp₁_eq]; ring, hratio,
    div_div_eq_mul_div, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos (div_pos hφ0 hn0) _).ne']
    at h1s; linarith

/-! ### 2. Binomial tail bounds, disjoint-block helpers, and asymptotic toolkit -/

/-- Exact binomial CDF for the number of open edges in a finite edge subset `F ⊆ G.edgeSet`
under `G.bondMeasure p`. -/
theorem bondMeasure_real_card_open_le {V : Type*} (G : SimpleGraph V) (p : unitInterval)
    (F : Finset G.edgeSet) (r : ℕ) :
    (G.bondMeasure p).real {ω | #(F.filter fun e ↦ ω e = true) ≤ r} =
      ∑ i ∈ Finset.range (r + 1), ((#F).choose i : ℝ) * (p : ℝ) ^ i * (1 - (p : ℝ)) ^ (#F - i) := by
  let f : Bool → ℕ := fun b ↦ if b = true then 1 else 0
  let X : F → (G.edgeSet → Bool) → ℕ := fun e ω ↦ f (ω e.1)
  have hindep : iIndepFun X (G.bondMeasure p) := by
    rw [bondMeasure_def, bernoulliHomMeasure_def]
    exact ((iIndepFun_eval_bernoulliProdMeasure (fun _ : G.edgeSet ↦ p)).precomp
      (Subtype.val_injective (p := fun e : G.edgeSet ↦ e ∈ F))).comp
      (fun _ ↦ f) (fun _ ↦ measurable_of_countable f)
  have hX : ∀ e : F, HasLaw (X e) Ber((1 : ℕ), 0, p) (G.bondMeasure p) := fun e ↦
    ⟨((measurable_of_countable f).comp (measurable_pi_apply e.1)).aemeasurable, by
      change (G.bondMeasure p).map (f ∘ fun ω : G.edgeSet → Bool ↦ ω e.1) = _
      rw [← Measure.map_map (measurable_of_countable f) (measurable_pi_apply e.1),
        bondMeasure_def, bernoulliHomMeasure_def, map_eval_bernoulliProdMeasure,
        map_bernoulliMeasure' true false (measurable_of_countable f) p]
      simp only [f, ↓reduceIte, Bool.false_eq_true]⟩
  have hsum_law := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindep hX
  rw [Fintype.card_coe] at hsum_law
  have hcard : ∀ ω, (∑ e : F, X e ω) = #(F.filter fun e ↦ ω e = true) := fun ω ↦ by
    rw [Finset.sum_coe_sort F (fun e ↦ f (ω e)), Finset.card_filter]
  simpa only [hcard] using measureReal_le_eq_sum_of_hasLaw_binomial hsum_law r

/-- Elementary prefix bound for the binomial lower tail in terms of `max 1 (M * p)`. -/
theorem binomial_tail_le_of_mul_le {M r : ℕ} (p : unitInterval) (hrM : r ≤ M) :
    ∑ i ∈ Finset.range (r + 1), (M.choose i : ℝ) * (p : ℝ) ^ i * (1 - (p : ℝ)) ^ (M - i) ≤
      (r + 1 : ℝ) * (max 1 ((M : ℝ) * (p : ℝ))) ^ r * (1 - (p : ℝ)) ^ (M - r) := by
  set x : ℝ := max 1 ((M : ℝ) * (p : ℝ)); have h1p0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  refine (Finset.sum_le_sum (g := fun _ ↦ x ^ r * (1 - (p : ℝ)) ^ (M - r)) fun i hi ↦ ?_).trans_eq
    (by simp [mul_assoc])
  have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1 : (M.choose i : ℝ) * (p : ℝ) ^ i ≤ x ^ r :=
    (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Nat.choose_le_pow M i)).trans_eq
      (Nat.cast_pow M i)) (pow_nonneg p.2.1 i)).trans <| by
      rw [← mul_pow]; exact (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg M) p.2.1)
        (le_max_right _ _) i).trans (pow_le_pow_right₀ (le_max_left _ _) hir)
  exact mul_le_mul h1 (pow_le_pow_of_le_one h1p0 (sub_le_self 1 p.2.1) (by omega))
    (pow_nonneg h1p0 _) (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) r)

/-- Exponential prefix bound for the binomial lower tail when `s ≤ M ≤ s * d`. -/
theorem binomial_tail_le_exp_mul_pow {M s d : ℕ} (p : unitInterval) (hd : 1 ≤ d)
    (hsM : s ≤ M) (hMsd : M ≤ s * d) :
    ∑ i ∈ Finset.range (s + 1), (M.choose i : ℝ) * (p : ℝ) ^ i * (1 - (p : ℝ)) ^ (M - i) ≤
      (Real.exp 1 * max 1 ((d : ℝ) * (p : ℝ))) ^ s * (1 - (p : ℝ)) ^ (M - s) := by
  set x : ℝ := max 1 ((d : ℝ) * (p : ℝ)); have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h1p0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have hp_le : (p : ℝ) ≤ x * ((1 : ℝ) / d) := by
    rw [mul_one_div, le_div_iff₀ hd0, mul_comm]; exact le_max_right _ _
  have hsum : ∑ i ∈ Finset.range (s + 1), (M.choose i : ℝ) * ((1 : ℝ) / d) ^ i ≤ (Real.exp 1) ^ s :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hsM))
      fun _ _ _ ↦ by positivity).trans <|
    (show _ = ((1 : ℝ) / d + 1) ^ M by
      rw [add_pow]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]).trans_le <|
    (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) M).trans <| by
      rw [← Real.exp_nat_mul, mul_one_div, ← Real.exp_nat_mul, mul_one]
      exact Real.exp_le_exp.mpr ((div_le_iff₀ hd0).mpr (by exact_mod_cast hMsd))
  have hmain : ∑ i ∈ Finset.range (s + 1), (M.choose i : ℝ) * (p : ℝ) ^ i * (1 - (p : ℝ)) ^ (M - i)
      ≤ (∑ i ∈ Finset.range (s + 1), (M.choose i : ℝ) * ((1 : ℝ) / d) ^ i) *
        (x ^ s * (1 - (p : ℝ)) ^ (M - s)) := by
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i hi ↦ ?_
    have his : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hp_pow : (p : ℝ) ^ i ≤ x ^ s * ((1 : ℝ) / d) ^ i :=
      (pow_le_pow_left₀ p.2.1 hp_le i).trans <| by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_max_left _ _) his) (by positivity)
    linarith [mul_le_mul (mul_le_mul_of_nonneg_left hp_pow (Nat.cast_nonneg (M.choose i)))
      (pow_le_pow_of_le_one h1p0 (sub_le_self 1 p.2.1) (Nat.sub_le_sub_left his M))
      (pow_nonneg h1p0 _) (by positivity)]
  exact hmain.trans ((mul_le_mul_of_nonneg_right hsum (by positivity)).trans_eq
    (by rw [mul_pow, mul_assoc]))


/-! ### 3. Disjoint-block, incidence-edge, and asymptotic helpers -/

/-- Independence factorization under `G.bondMeasure p` for events in disjoint `blockSigma`s. -/
theorem bondMeasure_real_inter_of_disjoint_blockSigma {V : Type*} (G : SimpleGraph V)
    (p : unitInterval) {S T : Set G.edgeSet} (hST : Disjoint S T) {A B : Set (G.edgeSet → Bool)}
    (hA : MeasurableSet[TauCeti.Probability.blockSigma (fun e (ω : G.edgeSet → Bool) ↦ ω e) S] A)
    (hB : MeasurableSet[TauCeti.Probability.blockSigma (fun e (ω : G.edgeSet → Bool) ↦ ω e) T] B) :
    (G.bondMeasure p).real (A ∩ B) = (G.bondMeasure p).real A * (G.bondMeasure p).real B := by
  have hind := TauCeti.Probability.indep_blockSigma_of_disjoint (μ := G.bondMeasure p)
    (by rw [bondMeasure_def, bernoulliHomMeasure_def]; exact iIndepFun_eval_bernoulliProdMeasure _)
    measurable_pi_apply hST
  simp only [measureReal_def, (Indep_iff _ _ _).mp hind A B hA hB, ENNReal.toReal_mul]

/-- Measurability of the event `{ω | ∀ e ∈ F, ω e = b}` in `blockSigma` on `F`. -/
theorem measurableSet_blockSigma_forall_eq {V : Type*} (G : SimpleGraph V)
    (F : Finset G.edgeSet) (b : Bool) :
    MeasurableSet[TauCeti.Probability.blockSigma (fun e (ω : G.edgeSet → Bool) ↦ ω e)
      (F : Set G.edgeSet)] {ω | ∀ e ∈ F, ω e = b} := by
  rw [show {ω : G.edgeSet → Bool | ∀ e ∈ F, ω e = b} = ⋂ e ∈ F, {ω | ω e = b} by ext; simp]
  exact MeasurableSet.biInter F.countable_toSet fun e he ↦
    (TauCeti.Probability.measurable_blockSigma_of_mem (Z := fun e (ω : G.edgeSet → Bool) ↦ ω e)
      (Finset.mem_coe.mpr he)) (measurableSet_singleton b)

/-- Measurability of the open-edge count bound on `F` in `blockSigma` on `F`. -/
theorem measurableSet_blockSigma_card_open_le {V : Type*} (G : SimpleGraph V)
    (F : Finset G.edgeSet) (r : ℕ) :
    MeasurableSet[TauCeti.Probability.blockSigma (fun e (ω : G.edgeSet → Bool) ↦ ω e)
      (F : Set G.edgeSet)] {ω | #(F.filter fun e ↦ ω e = true) ≤ r} := by
  rw [show {ω : G.edgeSet → Bool | #(F.filter fun e ↦ ω e = true) ≤ r} =
      (fun ω ↦ ∑ e ∈ F, if ω e = true then (1 : ℕ) else 0) ⁻¹' Set.Iic r by
    ext ω; rw [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic, Finset.card_filter]]
  exact (Finset.measurable_sum F fun e he ↦
    (measurable_of_countable fun b : Bool ↦ if b = true then (1 : ℕ) else 0).comp
      (TauCeti.Probability.measurable_blockSigma_of_mem (Z := fun e (ω : G.edgeSet → Bool) ↦ ω e)
        (Finset.mem_coe.mpr he))) measurableSet_Iic

/-- An unordered pair containing distinct vertices `u ≠ v` equals `s(u, v)`. -/
theorem eq_mk_of_mem_of_mem {V : Type*} {u v : V} (huv : u ≠ v) {e : Sym2 V}
    (hu : u ∈ e) (hv : v ∈ e) : e = s(u, v) := by
  induction e using Sym2.ind with
  | _ x y =>
    simp only [Sym2.mem_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      first | rfl | exact Sym2.eq_swap | exact absurd rfl huv

/-- Cardinality of filtered `G.edgeSet` elements equals the `ncard` of the filtered set. -/
theorem card_filter_edgeSet_eq_ncard {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    (P : Sym2 V → Prop) [DecidablePred P] :
    #(Finset.univ.filter fun e : G.edgeSet ↦ P (e : Sym2 V)) = ({e ∈ G.edgeSet | P e}).ncard := by
  classical
  have hfin : ({e ∈ G.edgeSet | P e}).Finite := (Set.toFinite G.edgeSet).subset fun _ h ↦ h.1
  rw [← hfin.coe_toFinset, Set.ncard_coe_finset]
  exact Finset.card_bij (fun (e : G.edgeSet) _ ↦ (e : Sym2 V))
    (fun e he ↦ hfin.mem_toFinset.mpr ⟨e.2, (Finset.mem_filter.mp he).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun e he ↦ ⟨⟨e, (hfin.mem_toFinset.mp he).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hfin.mem_toFinset.mp he).2⟩, rfl⟩)

/-- The finset of edges in `G.edgeSet` incident to vertex `u`. -/
noncomputable def incEdges {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] (u : V) :
    Finset G.edgeSet := by classical exact Finset.univ.filter fun e : G.edgeSet ↦ u ∈ (e : Sym2 V)

/-- Definitional expansion of `incEdges`. -/
theorem incEdges_def {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] (u : V) :
    incEdges G u = @Finset.filter G.edgeSet (fun e ↦ u ∈ (e : Sym2 V)) (Classical.decPred _)
      Finset.univ := by classical ext e; simp [incEdges]

/-- Membership characterization for `incEdges`. -/
theorem mem_incEdges {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] (u : V)
    (e : G.edgeSet) : e ∈ incEdges G u ↔ u ∈ (e : Sym2 V) := by classical simp [incEdges]

/-- The number of open edges in `incEdges G u` equals the open neighbor count of `u`. -/
theorem card_incEdges_filter_open {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    [G.LocallyFinite] (ω : G.edgeSet → Bool) (u : V) :
    #((incEdges G u).filter fun e ↦ ω e = true) = (((G.bondOpenGraph ω).neighborSet u).ncard) := by
  classical
  have hfin : ((G.bondOpenGraph ω).neighborSet u).Finite :=
    (Set.toFinite (G.neighborSet u)).subset fun _ hv ↦ G.bondOpenGraph_le ω hv
  rw [← hfin.coe_toFinset, Set.ncard_coe_finset]; symm
  refine Finset.card_bij (fun v hv ↦ (⟨s(u, v),
      G.mem_edgeSet.mpr (G.bondOpenGraph_le ω (hfin.mem_toFinset.mp hv))⟩ : G.edgeSet))
    (fun v hv ↦ (Finset.mem_filter.mpr ⟨(mem_incEdges G u _).mpr (Sym2.mem_mk_left u v),
      ((G.bondOpenGraph_adj ω u v).mp (hfin.mem_toFinset.mp hv)).2⟩))
    (fun v₁ hv₁ _ _ heq ↦ (Sym2.eq_iff.mp (congrArg Subtype.val heq)).elim (fun h ↦ h.2)
      (fun h ↦ absurd (h.2 ▸ hfin.mem_toFinset.mp hv₁) ((G.bondOpenGraph ω).loopless.irrefl u)))
    (fun e he ↦ by
      rw [Finset.mem_filter, mem_incEdges] at he; obtain ⟨v, hv⟩ := Sym2.mem_iff_exists.mp he.1
      have hadj : G.Adj u v := G.mem_edgeSet.mp (hv ▸ e.2)
      exact ⟨v, hfin.mem_toFinset.mpr ((G.bondOpenGraph_adj ω u v).mpr ⟨hadj,
        (show (⟨s(u, v), G.mem_edgeSet.mpr hadj⟩ : G.edgeSet) = e from Subtype.ext hv.symm) ▸
          he.2⟩), Subtype.ext hv.symm⟩)

/-- The cardinality of `incEdges G u` equals `G.degree u`. -/
theorem card_incEdges_eq_degree {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    [G.LocallyFinite] (u : V) : #(incEdges G u) = G.degree u := by
  have h := card_incEdges_filter_open G (fun _ ↦ true) u
  simp only [Finset.filter_true, bondOpenGraph_true] at h
  rw [h, ← Set.fintypeCard_eq_ncard, G.card_neighborSet_eq_degree]

/-- In a `d`-regular graph, the union of incident edges of adjacent vertices has size
`2 * d - 1`. -/
theorem card_incEdges_union_of_adj {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] [G.LocallyFinite] {d : ℕ} (hreg : G.IsRegularOfDegree d) {u v : V}
    (huv : G.Adj u v) : #(incEdges G u ∪ incEdges G v) = 2 * d - 1 := by
  have hinter : incEdges G u ∩ incEdges G v = {⟨s(u, v), G.mem_edgeSet.mpr huv⟩} := by
    ext e; simp only [Finset.mem_inter, Finset.mem_singleton, mem_incEdges]
    exact ⟨fun ⟨hu, hv⟩ ↦ Subtype.ext (eq_mk_of_mem_of_mem (G.ne_of_adj huv) hu hv),
      fun h ↦ h ▸ ⟨Sym2.mem_mk_left u v, Sym2.mem_mk_right u v⟩⟩
  have hcard := Finset.card_union_add_card_inter (incEdges G u) (incEdges G v)
  rw [hinter, Finset.card_singleton, card_incEdges_eq_degree, card_incEdges_eq_degree,
    hreg.degree_eq u, hreg.degree_eq v] at hcard; omega

/-- Removing incident edges meeting `x` or `y` from `incEdges G u` leaves at least
`d - 2` edges. -/
theorem card_incEdges_filter_avoid_ge {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] [G.LocallyFinite] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    {u x y : V} (hux : u ≠ x) (huy : u ≠ y) :
    d - 2 ≤ #((incEdges G u).filter fun (e : G.edgeSet) ↦ x ∉ (e : Sym2 V) ∧ y ∉ (e : Sym2 V)) := by
  set F := (incEdges G u).filter fun (e : G.edgeSet) ↦ x ∉ (e : Sym2 V) ∧ y ∉ (e : Sym2 V)
  have hbad : #((incEdges G u) \ F) ≤ 2 :=
    (Finset.card_image_of_injective _ Subtype.val_injective).symm.trans_le <|
      (Finset.card_le_card (t := {s(u, x), s(u, y)}) fun s hs ↦ by
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
        rw [Finset.mem_sdiff, Finset.mem_filter] at he
        rcases or_iff_not_imp_left.mpr (by simpa [F, he.1] using he.2) with hx | hy
        · rw [eq_mk_of_mem_of_mem hux ((mem_incEdges G u e).mp he.1) hx]
          exact Finset.mem_insert_self ..
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr
            (eq_mk_of_mem_of_mem huy ((mem_incEdges G u e).mp he.1) hy))).trans Finset.card_le_two
  have hsum : #((incEdges G u) \ F) + #F = #(incEdges G u) :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  rw [card_incEdges_eq_degree, hreg.degree_eq u] at hsum; omega

/-- Binomial lower-tail bound on `G.bondMeasure p` from a density bound `d * p ≤ L`. -/
theorem bondMeasure_real_card_open_le_log {V : Type*} (G : SimpleGraph V) (p : unitInterval)
    {F : Finset G.edgeSet} {d r M : ℕ} {L : ℝ} (hL1 : 1 ≤ L) (hdp : (d : ℝ) * (p : ℝ) ≤ L)
    (hFM : M ≤ #F) (hFd : #F ≤ d) (hrM : r ≤ M) :
    (G.bondMeasure p).real {ω | #(F.filter fun e ↦ ω e = true) ≤ r} ≤
      (r + 1 : ℝ) * L ^ r * (1 - (p : ℝ)) ^ (M - r) := by
  rw [bondMeasure_real_card_open_le]; refine (binomial_tail_le_of_mul_le p (hrM.trans hFM)).trans ?_
  have hmax : max 1 ((#F : ℝ) * (p : ℝ)) ≤ L :=
    max_le hL1 ((mul_le_mul_of_nonneg_right (by exact_mod_cast hFd) p.2.1).trans hdp)
  have h1p0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have hpow := pow_le_pow_of_le_one h1p0 (sub_le_self 1 p.2.1) (by omega : M - r ≤ #F - r)
  have hmx0 : 0 ≤ max 1 ((#F : ℝ) * (p : ℝ)) := by positivity
  gcongr

/-- Divergence `d m → ∞` with `d m ≤ |V m|^(1 - a)` (`a > 0`) implies eventually
`d m ≤ |V m|` and `|V m| → ∞`. -/
theorem tendsto_card_of_hd {V : ℕ → Type*} [∀ m, Fintype (V m)] {d : ℕ → ℕ} {a : ℝ}
    (ha : 0 < a) (hd_tendsto : Tendsto d atTop atTop)
    (hd_le : ∀ᶠ m in atTop, (d m : ℝ) ≤ (Fintype.card (V m) : ℝ) ^ (1 - a)) :
    (∀ᶠ m in atTop, d m ≤ Fintype.card (V m)) ∧
      Tendsto (fun m ↦ Fintype.card (V m)) atTop atTop := by
  have hd2 := hd_tendsto.eventually_ge_atTop 2
  have h1a_pos : 0 < 1 - a := by
    by_contra hle; push Not at hle; obtain ⟨m, hm2, hmle⟩ := (hd2.and hd_le).exists
    have hpow : (Fintype.card (V m) : ℝ) ^ (1 - a) ≤ 1 := by
      rcases Nat.eq_zero_or_pos (Fintype.card (V m)) with h0 | hpos
      · rw [h0, Nat.cast_zero]; by_cases h1a : 1 - a = 0 <;> simp [h1a]
      · exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hpos) hle
    linarith [Nat.ofNat_le_cast (α := ℝ).mpr hm2]
  have hd_le_n : ∀ᶠ m in atTop, d m ≤ Fintype.card (V m) := by
    filter_upwards [hd2, hd_le] with m hm2 hmle
    have hpos : 0 < Fintype.card (V m) := by
      by_contra h0
      rw [show Fintype.card (V m) = 0 by omega, Nat.cast_zero, Real.zero_rpow h1a_pos.ne'] at hmle
      linarith [Nat.ofNat_le_cast (α := ℝ).mpr hm2]
    exact_mod_cast hmle.trans ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpos)
      (by linarith)).trans_eq (Real.rpow_one _))
  exact ⟨hd_le_n, tendsto_atTop_mono' atTop hd_le_n hd_tendsto⟩

/-- Eventually `thresholdProb` satisfies `1 ≤ n`, `1 ≤ d`, `1 ≤ log n`, `1 ≤ φ ≤ n`,
`d * p ≤ log n`, and `(1 - p)^d = φ / n`. -/
theorem eventually_thresholdProb_basics {V : ℕ → Type*} [∀ m, Fintype (V m)]
    {d : ℕ → ℕ} {φ : ℕ → ℝ} (hd_tendsto : Tendsto d atTop atTop)
    (hn_tendsto : Tendsto (fun m ↦ Fintype.card (V m)) atTop atTop)
    (hφ_tendsto : Tendsto φ atTop atTop)
    (hφ_subpoly : ∀ δ > (0 : ℝ), ∀ᶠ m in atTop, φ m ≤ (Fintype.card (V m) : ℝ) ^ δ) :
    ∀ᶠ m in atTop, let n := Fintype.card (V m); let p := thresholdProb n (d m) (φ m)
      1 ≤ n ∧ 1 ≤ d m ∧ 1 ≤ Real.log (n : ℝ) ∧ 1 ≤ φ m ∧ φ m ≤ n ∧
        (d m : ℝ) * (p : ℝ) ≤ Real.log (n : ℝ) ∧ (1 - (p : ℝ)) ^ d m = φ m / (n : ℝ) := by
  filter_upwards [hn_tendsto.eventually_ge_atTop 1, hd_tendsto.eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.comp hn_tendsto)).eventually_ge_atTop 1,
    hφ_tendsto.eventually_ge_atTop 1, hφ_subpoly (1 / 2) (by norm_num)] with
      m hmn hmd hlog hmφ hmφh
  have hφn : φ m ≤ Fintype.card (V m) := hmφh.trans ((Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hmn) (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  exact ⟨hmn, hmd, hlog, hmφ, hφn, mul_thresholdProb_le_log hmn hmd hmφ hφn,
    one_sub_thresholdProb_pow hmn hmd (by linarith) hφn⟩

/-- Eventually `0 < 1 - p` and `(1 - p)^(-c) ≤ n^η` for any fixed `c : ℕ` and `η > 0`. -/
theorem eventually_inv_one_sub_thresholdProb_pow_le {V : ℕ → Type*} [∀ m, Fintype (V m)]
    {d : ℕ → ℕ} {φ : ℕ → ℝ} (hd_tendsto : Tendsto d atTop atTop)
    (hn_tendsto : Tendsto (fun m ↦ Fintype.card (V m)) atTop atTop)
    (hφ_tendsto : Tendsto φ atTop atTop)
    (hφ_subpoly : ∀ δ > (0 : ℝ), ∀ᶠ m in atTop, φ m ≤ (Fintype.card (V m) : ℝ) ^ δ)
    (c : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m in atTop, 0 < 1 - (thresholdProb (Fintype.card (V m)) (d m) (φ m) : ℝ) ∧
      (((1 - (thresholdProb (Fintype.card (V m)) (d m) (φ m) : ℝ)) ^ c)⁻¹ ≤
        (Fintype.card (V m) : ℝ) ^ η) := by
  filter_upwards [eventually_thresholdProb_basics hd_tendsto hn_tendsto hφ_tendsto hφ_subpoly,
    (tendsto_natCast_atTop_atTop.comp hd_tendsto).eventually_ge_atTop ((c : ℝ) / η)] with
      m ⟨hmn, hmd, _, hmφ, hφn, _, _⟩ hmdc
  dsimp only [Function.comp_apply] at hmdc
  have hn_ge1 : (1 : ℝ) ≤ Fintype.card (V m) := by exact_mod_cast hmn
  have hn0 : (0 : ℝ) < Fintype.card (V m) := by linarith
  have hd0 : (0 : ℝ) < d m := Nat.cast_pos.mpr hmd; have hφ0 : 0 < φ m := by linarith
  have h1p : 1 - (thresholdProb (Fintype.card (V m)) (d m) (φ m) : ℝ) =
      (φ m / Fintype.card (V m)) ^ ((1 : ℝ) / d m) := by
    rw [coe_thresholdProb hmn hmd hφ0.le hφn]; ring
  refine ⟨by rw [h1p]; exact Real.rpow_pos_of_pos (div_pos hφ0 hn0) _, ?_⟩
  rw [h1p, ← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hφ0.le hn0.le),
    ← Real.rpow_neg (div_nonneg hφ0.le hn0.le), Real.div_rpow hφ0.le hn0.le,
    div_eq_mul_inv, ← Real.rpow_neg hn0.le, neg_neg]
  exact (mul_le_of_le_one_left (Real.rpow_nonneg hn0.le _)
    (Real.rpow_le_one_of_one_le_of_nonpos hmφ (neg_nonpos.mpr (by positivity)))).trans
    (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by
      rw [one_div_mul_eq_div, div_le_iff₀ hd0]; linarith [(div_le_iff₀ hη).mp hmdc]))

/-- Algebraic identity `q^(2d - c) = (q^d)^2 * (q^c)⁻¹` for `q > 0` and `c ≤ 2d`. -/
theorem one_sub_pow_two_mul_sub {q y : ℝ} {d c : ℕ} (hq : 0 < q) (hcd : c ≤ 2 * d)
    (hqd : q ^ d = y) : q ^ (2 * d - c) = y ^ 2 * (q ^ c)⁻¹ :=
  (mul_inv_cancel_right₀ (pow_pos hq c).ne' _).symm.trans <| by
    rw [← pow_add, show 2 * d - c + c = d + d by omega, pow_add, hqd, sq]

/-- Union-bound wrapper over adjacent pairs `(u, v)` in a `d`-regular graph under
`G.bondMeasure p`. -/
theorem bondMeasure_real_biUnion_adj_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [G.LocallyFinite] {d c : ℕ} {a φ B : ℝ} (hreg : G.IsRegularOfDegree d) (hn : 1 ≤ Fintype.card V)
    (hdle : (d : ℝ) ≤ (Fintype.card V : ℝ) ^ (1 - a)) (hcd : c ≤ 2 * d) (hB : 0 ≤ B)
    (p : unitInterval) (h1p : 0 < 1 - (p : ℝ)) (hqd : (1 - (p : ℝ)) ^ d = φ / (Fintype.card V : ℝ))
    (hinv : ((1 - (p : ℝ)) ^ c)⁻¹ ≤ (Fintype.card V : ℝ) ^ (a / 2))
    {A : V → V → Set (G.edgeSet → Bool)}
    (hA : ∀ u : V, ∀ v ∈ G.neighborFinset u,
      (G.bondMeasure p).real (A u v) ≤ B * (1 - (p : ℝ)) ^ (2 * d - c)) :
    (G.bondMeasure p).real (⋃ u ∈ (Finset.univ : Finset V), ⋃ v ∈ G.neighborFinset u, A u v) ≤
      B * φ ^ 2 * (Fintype.card V : ℝ) ^ (-(a / 2)) := by
  set n := Fintype.card V; have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hinv0 : 0 ≤ ((1 - (p : ℝ)) ^ c)⁻¹ := inv_nonneg.mpr (pow_nonneg h1p.le _)
  calc _ ≤ (n : ℝ) * (d : ℝ) * (B * ((φ / n) ^ 2 * ((1 - (p : ℝ)) ^ c)⁻¹)) :=
        ((measureReal_biUnion_finset_le _ _).trans <| Finset.sum_le_sum fun u _ ↦
          (measureReal_biUnion_finset_le _ _).trans
            (Finset.sum_le_sum fun v hv ↦ hA u v hv)).trans_eq
        (by rw [one_sub_pow_two_mul_sub h1p hcd hqd]
            simp [n, card_neighborFinset_eq_degree, hreg.degree_eq, mul_assoc])
    _ ≤ (n : ℝ) * (n : ℝ) ^ (1 - a) * (B * ((φ / n) ^ 2 * (n : ℝ) ^ (a / 2))) := by gcongr
    _ = B * φ ^ 2 * (n : ℝ) ^ (-(a / 2)) := by
        have hc : (n : ℝ) * (n : ℝ) ^ (1 - a) * ((n : ℝ) ^ 2)⁻¹ * (n : ℝ) ^ (a / 2) =
            (n : ℝ) ^ (-(a / 2)) := by
          nth_rw 1 [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add hn0, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_neg hn0.le,
            ← Real.rpow_add hn0, ← Real.rpow_add hn0]; congr 1; norm_num; ring
        rw [← hc, div_pow, div_eq_mul_inv]; ring

/-- Real-power comparison `(1 - p)^M ≤ (φ * n^(-α))^s` when `M ≥ α d s` and
`(1 - p)^d = φ / n`. -/
theorem one_sub_thresholdProb_rpow_le {n d s M : ℕ} {φ α : ℝ} {p : unitInterval}
    (hn : 1 ≤ n) (hφ1 : 1 ≤ φ) (h1p : 0 < 1 - (p : ℝ)) (hqd : (1 - (p : ℝ)) ^ d = φ / (n : ℝ))
    (hα1 : α ≤ 1) (hM : α * (d : ℝ) * (s : ℝ) ≤ (M : ℝ)) :
    (1 - (p : ℝ)) ^ M ≤ (φ * (n : ℝ) ^ (-α)) ^ s := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have hφ0 : 0 < φ := by linarith
  calc (1 - (p : ℝ)) ^ M ≤ (1 - (p : ℝ)) ^ (α * (d : ℝ) * (s : ℝ)) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge h1p (sub_le_self 1 p.2.1) hM
    _ = ((φ / n) ^ α) ^ s := by
        rw [show α * (d : ℝ) * (s : ℝ) = (d : ℝ) * (α * (s : ℝ)) by ring, Real.rpow_mul h1p.le,
          Real.rpow_natCast, hqd, ← Real.rpow_natCast _ s,
          ← Real.rpow_mul (div_nonneg hφ0.le hn0.le)]
    _ ≤ (φ * (n : ℝ) ^ (-α)) ^ s := pow_le_pow_left₀ (Real.rpow_nonneg (div_nonneg hφ0.le hn0.le) _)
        (by rw [Real.div_rpow hφ0.le hn0.le, div_eq_mul_inv, ← Real.rpow_neg hn0.le]
            exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le hφ1 hα1).trans_eq
              (Real.rpow_one _)) (Real.rpow_nonneg hn0.le _)) s

/-- Polylogarithmic growth bound: eventually `c * (log n)^k ≤ n^η` for any `c, η > 0`. -/
theorem eventually_mul_log_pow_le_rpow {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {c η : ℝ}
    (hc : 0 < c) (k : ℕ) (hη : 0 < η) :
    ∀ᶠ m in atTop, c * (Real.log (n m : ℝ)) ^ k ≤ (n m : ℝ) ^ η := by
  filter_upwards [(tendsto_natCast_atTop_atTop.comp hn).eventually
      ((isLittleO_log_rpow_rpow_atTop (k : ℝ) hη).bound (c := c⁻¹) (inv_pos.mpr hc)),
    hn.eventually_ge_atTop 2] with m hm hm2
  have hlog0 : 0 ≤ Real.log (n m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n m))
  dsimp only [Function.comp_apply] at hm
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog0 _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), Real.rpow_natCast] at hm
  have hmul := mul_le_mul_of_nonneg_left hm hc.le
  rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at hmul

/-- Decay of `A * (log n)^k₁ * φ^k₂ * n^(-γ) → 0` for sub-polynomial `φ` and `γ > 0`. -/
theorem tendsto_poly_log_phi_div_rpow {n : ℕ → ℕ} {φ : ℕ → ℝ} (hn : Tendsto n atTop atTop)
    (hφ_pos : ∀ᶠ m in atTop, 0 ≤ φ m)
    (hφ_subpoly : ∀ δ > (0 : ℝ), ∀ᶠ m in atTop, φ m ≤ (n m : ℝ) ^ δ)
    (A : ℝ) (hA : 0 ≤ A) (k₁ k₂ : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun m ↦ A * (Real.log (n m : ℝ)) ^ k₁ * (φ m) ^ k₂ * (n m : ℝ) ^ (-γ))
      atTop (𝓝 0) := by
  have hφb : ∀ᶠ m in atTop, (φ m) ^ k₂ ≤ (n m : ℝ) ^ (γ / 3) := by
    filter_upwards [hφ_pos, hφ_subpoly _ (by positivity : 0 < γ / (3 * ((k₂ : ℝ) + 1))),
      hn.eventually_ge_atTop 1] with m hmφ hmle hm1
    exact ((pow_le_pow_left₀ hmφ hmle k₂).trans_eq
      (by rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)])).trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm1) <| by
        have : γ / (3 * ((k₂ : ℝ) + 1)) * ((k₂ : ℝ) + 1) = γ / 3 := by
          field_simp [show (k₂ : ℝ) + 1 ≠ 0 by positivity]
        nlinarith)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
      simpa using (tendsto_const_nhds (x := A)).mul
        ((tendsto_rpow_neg_atTop (by positivity : 0 < γ / 3)).comp
          (tendsto_natCast_atTop_atTop.comp hn)))
    ((hφ_pos.and (hn.eventually_ge_atTop 1)).mono fun m ⟨hmφ, hm1⟩ ↦ by
      have hlog0 : 0 ≤ Real.log (n m : ℝ) := Real.log_nonneg (by exact_mod_cast hm1); positivity) ?_
  filter_upwards [eventually_mul_log_pow_le_rpow hn zero_lt_one k₁ (by positivity : 0 < γ / 3),
    hφb, hφ_pos, hn.eventually_ge_atTop 1] with m hml hmφb hmφ hm1
  have hn0 : (0 : ℝ) < n m := Nat.cast_pos.mpr hm1
  have hlog0 : 0 ≤ Real.log (n m : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
  rw [one_mul] at hml
  exact (by gcongr : _ ≤ A * (n m : ℝ) ^ (γ / 3) * (n m : ℝ) ^ (γ / 3) * (n m : ℝ) ^ (-γ)
    ).trans_eq
    (by rw [mul_assoc A, mul_assoc A, ← Real.rpow_add hn0, ← Real.rpow_add hn0]; congr 2; ring)

/-- Complementary-event convergence criterion: `μ.real (E m)ᶜ ≤ u m → 0` implies
`μ.real (E m) → 1`. -/
theorem tendsto_bondMeasure_compl_eq_one {V : ℕ → Type*} [∀ m, Finite (V m)]
    (G : ∀ m, SimpleGraph (V m)) (p : ℕ → unitInterval) (E : ∀ m, Set ((G m).edgeSet → Bool))
    {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (hle : ∀ᶠ m in atTop, ((G m).bondMeasure (p m)).real (E m)ᶜ ≤ u m) :
    Tendsto (fun m ↦ ((G m).bondMeasure (p m)).real (E m)) atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hu) tendsto_const_nhds
    (hle.mono fun m hm ↦ by
      linarith [probReal_compl_eq_one_sub (μ := (G m).bondMeasure (p m))
        (Set.to_countable (E m)).measurableSet])
    (Eventually.of_forall fun _ ↦ measureReal_le_one)

/-- Intersection of two whp bond-percolation events is whp. -/
theorem tendsto_bondMeasure_inter_one {V : ℕ → Type*} [∀ m, Finite (V m)]
    (G : ∀ m, SimpleGraph (V m)) (p : ℕ → unitInterval) (A B : ∀ m, Set ((G m).edgeSet → Bool))
    (hA : Tendsto (fun m ↦ ((G m).bondMeasure (p m)).real (A m)) atTop (𝓝 1))
    (hB : Tendsto (fun m ↦ ((G m).bondMeasure (p m)).real (B m)) atTop (𝓝 1)) :
    Tendsto (fun m ↦ ((G m).bondMeasure (p m)).real (A m ∩ B m)) atTop (𝓝 1) :=
  tendsto_bondMeasure_compl_eq_one G p (fun m ↦ A m ∩ B m)
    (by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hA).add
          ((tendsto_const_nhds (x := (1 : ℝ))).sub hB))
    (Eventually.of_forall fun m ↦ by
      rw [Set.compl_inter]
      exact (measureReal_union_le _ _).trans_eq <| by
        rw [probReal_compl_eq_one_sub (Set.to_countable _).measurableSet,
          probReal_compl_eq_one_sub (Set.to_countable _).measurableSet])


/-! ### 4. Concrete non-vacuity witness -/

/-- Concrete non-vacuity witness exercising `mul_thresholdProb_le_log`,
`sprinkling_thresholdProb_params`, `binomial_tail_le_of_mul_le`, `binomial_tail_le_exp_mul_pow`
on `n = 1000`, `d = 10`, `φ = 10`, together with `bondMeasure_real_card_open_le` on
`cycleGraph 4`. -/
theorem exists_nontrivial_sufficientThreshold_witness :
    let p := thresholdProb 1000 10 10
    let p₂ : unitInterval := Set.projIcc 0 1 zero_le_one (1 / (10 : ℝ))
    let φ₁ : ℝ := 10 / (1 - 1 / (10 : ℝ)) ^ 10
    let p₁ := thresholdProb 1000 10 φ₁
    let C4 : SimpleGraph (Fin 4) := cycleGraph 4
    (10 : ℝ) * (p : ℝ) ≤ Real.log (1000 : ℝ) ∧
    (p₂ : ℝ) = 1 / 10 ∧ 10 ≤ φ₁ ∧ φ₁ ≤ Real.exp 2 * 10 ∧ p₁ ≤ p ∧ (p₁ : ℝ) < 1 ∧
    ProbabilityTheory.sprinklingProb p₁ p = p₂ ∧
    (∑ i ∈ Finset.range 3, ((10 : ℕ).choose i : ℝ) * (p : ℝ) ^ i * (1 - (p : ℝ)) ^ (10 - i) ≤
      (3 : ℝ) * (max 1 ((10 : ℝ) * (p : ℝ))) ^ 2 * (1 - (p : ℝ)) ^ 8) ∧
    (∑ i ∈ Finset.range 3, ((10 : ℕ).choose i : ℝ) * (p : ℝ) ^ i * (1 - (p : ℝ)) ^ (10 - i) ≤
      (Real.exp 1 * max 1 ((10 : ℝ) * (p : ℝ))) ^ 2 * (1 - (p : ℝ)) ^ 8) ∧
    ((C4.bondMeasure p).real
        {ω | #((Finset.univ : Finset C4.edgeSet).filter fun e ↦ ω e = true) ≤ 1} =
      ∑ i ∈ Finset.range 2,
        ((#(Finset.univ : Finset C4.edgeSet)).choose i : ℝ) * (p : ℝ) ^ i *
          (1 - (p : ℝ)) ^ (#(Finset.univ : Finset C4.edgeSet) - i)) := by
  have hexp2 : Real.exp 2 ≤ 16 := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(1 / 2) : ℝ))
      (Real.exp_pos (1 / 2)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
    have h4 := pow_le_pow_left₀ (Real.exp_pos (1 / 2)).le (by linarith : Real.exp (1 / 2) ≤ 2) 4
    rw [← Real.exp_nat_mul] at h4; norm_num at h4; exact h4
  have hspr := sprinkling_thresholdProb_params (n := 1000) (d := 10) (φ := 10)
    (by decide) (by decide) (by norm_num) (by norm_num; linarith)
  refine ⟨mul_thresholdProb_le_log (by decide) (by decide) (by norm_num) (by norm_num),
    hspr.1, hspr.2.1, hspr.2.2.1, hspr.2.2.2.1, hspr.2.2.2.2.1, hspr.2.2.2.2.2,
    (by convert binomial_tail_le_of_mul_le (M := 10) (r := 2) (thresholdProb 1000 10 10)
          (by decide) using 1; norm_num),
    (by convert binomial_tail_le_exp_mul_pow (M := 10) (s := 2) (d := 10)
          (thresholdProb 1000 10 10) (by decide) (by decide) (by decide) using 1),
    bondMeasure_real_card_open_le (cycleGraph 4) (thresholdProb 1000 10 10) Finset.univ 1⟩


end Papers.arxiv_2409_14398
