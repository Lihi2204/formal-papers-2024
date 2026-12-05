module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2409_19129.Asymptotics
public import Papers.arxiv_2409_19129.BSFModel
public import Papers.arxiv_2409_19129.Consistency
public import Papers.arxiv_2409_19129.PairwiseTails
public import Papers.arxiv_2409_19129.SingleRatio

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Refined-Counting Gaussian-BSF Consistency (`arXiv:2409.19129`)

Formalizes the refined-counting Gaussian-BSF clustering consistency theorem for diverging cluster
counts `K₀ n = o(√n)` under the sharp over-partitioning condition
`ρ n := ζ n / (δ n * lam n) ≾⁻¹ (K₀ n + 1 + ι) ^ (-n)` from Sections 3.2 and 4.1 of Yu Zheng,
Leo L. Duan, and Arkaprava Roy, *"Consistency of Graphical Model-based Clustering: Robust Clustering
using Bayesian Spanning Forest"* (`arXiv:2409.19129`, `CC0 1.0`). All results are proved under
standard Lean axioms.

## Main declarations

* `clustering_consistency_gaussianBSF_exp`: expected posterior misclustering probability convergence
  using exact `K₀ * 2 ^ n` refinement counting for `K = K₀ + 1` and intersection-count margins.
* `isClusteringConsistent_gaussianBSF_exp`: in-probability `IsClusteringConsistent` formulation.

## Source correspondence

`main_bj.tex` (`arXiv:2409.19129`, `CC0 1.0`):
* Sections 3.2, 4.1, and S2 (`L573–588`, `L647–661`, `L712–727`, `L1741–1883`):
  `clustering_consistency_gaussianBSF_exp`, `isClusteringConsistent_gaussianBSF_exp`.
-/

public section

open Filter MeasureTheory Real Set
open scoped BigOperators Finset Topology

namespace Papers.arxiv_2409_19129

private lemma eq_top_of_card_parts_eq_one {n : ℕ} [Nonempty (Fin n)]
    {P : Finpartition (Finset.univ : Finset (Fin n))} (hK : P.parts.card = 1) : P = ⊤ := by
  have htop : (⊤ : Finpartition (Finset.univ : Finset (Fin n))).parts = {Finset.univ} :=
    Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨Finset.nonempty_iff_ne_empty.mpr
      fun h0 ↦ Finset.univ_nonempty.ne_empty (by
        have hsup := (⊤ : Finpartition (Finset.univ : Finset (Fin n))).sup_parts
        rw [h0, Finset.sup_empty] at hsup; exact hsup.symm),
      fun _ hA ↦ Finset.mem_singleton.mp (Finpartition.parts_top_subset _ hA)⟩
  obtain ⟨B, hB⟩ := Finset.card_eq_one.mp hK
  have hsup := P.sup_parts; rw [hB, Finset.sup_singleton, id_eq] at hsup
  exact Finpartition.ext (by rw [hB, hsup, htop])

/-! ### 6. Refined-Counting Gaussian-BSF Consistency (`K₀` Diverging, Sharp Overpartitioning) -/

section RefinedCountGaussianMain

private lemma exists_eta_pos_le_one_tenth_of_pos {ι : ℝ} (hι : 0 < ι) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 10 ∧ 2 + ι / 2 ≤ (2 + ι) ^ (1 - η) := by
  have hcont : ContinuousAt (fun t : ℝ ↦ (2 + ι) ^ (1 - t)) 0 :=
    (continuousAt_const.rpow (continuousAt_const.sub continuousAt_id)
      (Or.inl (by linarith))).comp continuousAt_id
  have hval : (2 + ι) ^ (1 - (0 : ℝ)) = 2 + ι := by simp
  have hev : ∀ᶠ t : ℝ in nhds 0, 2 + ι / 2 < (2 + ι) ^ (1 - t) :=
    hcont.eventually (lt_mem_nhds (by
      change 2 + ι / 2 < (2 + ι) ^ (1 - (0 : ℝ)); rw [hval]; linarith))
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨min (1 / 10) (r / 2), lt_min (by norm_num) (half_pos hr_pos), min_le_left _ _, ?_⟩
  refine (hr_ball (y := min (1 / 10) (r / 2)) ?_).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_min (by norm_num) (half_pos hr_pos).le)]
  exact (min_le_right _ _).trans_lt (half_lt_self hr_pos)

private lemma add_pow_ten_le_of_two_le {K₀ d : ℕ} (hK₀ : 1 ≤ K₀) (hd : 2 ≤ d) :
    ((K₀ + d : ℕ) : ℝ) ^ 10 ≤
      (9 / 10 : ℝ) ^ 10 * (3 / 4 : ℝ) ^ (10 * (d - 2)) * ((K₀ + 1 : ℕ) : ℝ) ^ (9 * d) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  have hK₀1 : (2 : ℝ) ≤ ((K₀ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ K₀ + 1)
  induction m with
  | zero =>
    have hK₀_pos : (0 : ℝ) < ((K₀ + 1 : ℕ) : ℝ) := by linarith
    have hrat : ((K₀ + 2 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * ((K₀ + 1 : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ (K₀ : ℝ) := Nat.one_le_cast.mpr hK₀
      push_cast; linarith
    have hpow2 : (2 : ℝ) ^ 8 ≤ ((K₀ + 1 : ℕ) : ℝ) ^ 8 :=
      pow_le_pow_left₀ (by norm_num) hK₀1 8
    have hnum : (3 / 2 : ℝ) ^ 10 ≤ (9 / 10 : ℝ) ^ 10 * (2 : ℝ) ^ 8 := by norm_num
    calc ((K₀ + (0 + 2) : ℕ) : ℝ) ^ 10
        = ((K₀ + 2 : ℕ) : ℝ) ^ 10 := by norm_num
      _ ≤ ((3 / 2 : ℝ) * ((K₀ + 1 : ℕ) : ℝ)) ^ 10 :=
          pow_le_pow_left₀ (by positivity) hrat 10
      _ = (3 / 2 : ℝ) ^ 10 * ((K₀ + 1 : ℕ) : ℝ) ^ 10 := by rw [mul_pow]
      _ ≤ ((9 / 10 : ℝ) ^ 10 * (2 : ℝ) ^ 8) * ((K₀ + 1 : ℕ) : ℝ) ^ 10 :=
          mul_le_mul_of_nonneg_right hnum (by positivity)
      _ ≤ (9 / 10 : ℝ) ^ 10 * ((K₀ + 1 : ℕ) : ℝ) ^ 8 * ((K₀ + 1 : ℕ) : ℝ) ^ 10 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow2 (by positivity)) (by positivity)
      _ = (9 / 10 : ℝ) ^ 10 * (3 / 4 : ℝ) ^ (10 * (0 + 2 - 2)) *
            ((K₀ + 1 : ℕ) : ℝ) ^ (9 * (0 + 2)) := by
          rw [show 10 * (0 + 2 - 2) = 0 by decide, pow_zero, mul_one, mul_assoc, ← pow_add,
            show 8 + 10 = 9 * (0 + 2) by decide]
  | succ m ih =>
    have hK₀m : (3 : ℝ) ≤ ((K₀ + (m + 2) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 3 ≤ K₀ + (m + 2))
    have hrat : ((K₀ + (m + 1 + 2) : ℕ) : ℝ) ≤ (4 / 3 : ℝ) * ((K₀ + (m + 2) : ℕ) : ℝ) := by
      have : (3 : ℝ) ≤ (K₀ : ℝ) + ((m : ℝ) + 2) := by push_cast at hK₀m; exact hK₀m
      push_cast; linarith
    have hpow2 : (2 : ℝ) ^ 9 ≤ ((K₀ + 1 : ℕ) : ℝ) ^ 9 :=
      pow_le_pow_left₀ (by norm_num) hK₀1 9
    have hnum : (4 / 3 : ℝ) ^ 10 ≤ (3 / 4 : ℝ) ^ 10 * (2 : ℝ) ^ 9 := by norm_num
    have hih := ih (by omega)
    calc ((K₀ + (m + 1 + 2) : ℕ) : ℝ) ^ 10
        ≤ ((4 / 3 : ℝ) * ((K₀ + (m + 2) : ℕ) : ℝ)) ^ 10 :=
          pow_le_pow_left₀ (by positivity) hrat 10
      _ = (4 / 3 : ℝ) ^ 10 * ((K₀ + (m + 2) : ℕ) : ℝ) ^ 10 := by rw [mul_pow]
      _ ≤ ((3 / 4 : ℝ) ^ 10 * (2 : ℝ) ^ 9) *
            ((9 / 10 : ℝ) ^ 10 * (3 / 4 : ℝ) ^ (10 * (m + 2 - 2)) *
              ((K₀ + 1 : ℕ) : ℝ) ^ (9 * (m + 2))) :=
          mul_le_mul hnum hih (by positivity) (by positivity)
      _ ≤ ((3 / 4 : ℝ) ^ 10 * ((K₀ + 1 : ℕ) : ℝ) ^ 9) *
            ((9 / 10 : ℝ) ^ 10 * (3 / 4 : ℝ) ^ (10 * m) *
              ((K₀ + 1 : ℕ) : ℝ) ^ (9 * (m + 2))) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow2 (by positivity)) (by positivity)
      _ = (9 / 10 : ℝ) ^ 10 * (3 / 4 : ℝ) ^ (10 * (m + 1 + 2 - 2)) *
            ((K₀ + 1 : ℕ) : ℝ) ^ (9 * (m + 1 + 2)) := by
          rw [show m + 1 + 2 - 2 = m + 1 by omega, show 10 * (m + 1) = 10 + 10 * m by ring,
            show 9 * (m + 1 + 2) = 9 + 9 * (m + 2) by ring, pow_add, pow_add]
          ring

private lemma add_le_rpow_of_two_le {K₀ d : ℕ} (hK₀ : 1 ≤ K₀) (hd : 2 ≤ d)
    {ι η : ℝ} (hι : 0 < ι) (hη : η ≤ 1 / 10) :
    ((K₀ + d : ℕ) : ℝ) ≤
      (9 / 10 : ℝ) * (3 / 4 : ℝ) ^ (d - 2) * ((K₀ : ℝ) + 1 + ι) ^ ((d : ℝ) * (1 - η)) := by
  have h10 := add_pow_ten_le_of_two_le hK₀ hd
  have hK₀1_ge : (1 : ℝ) ≤ (K₀ : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (K₀ : ℝ) := Nat.one_le_cast.mpr hK₀; linarith
  have hbase_le : (K₀ : ℝ) + 1 ≤ (K₀ : ℝ) + 1 + ι := by linarith
  have hexp_le : (9 / 10 : ℝ) * (d : ℝ) ≤ (d : ℝ) * (1 - η) := by
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    nlinarith
  have hrpow_le : ((K₀ + 1 : ℕ) : ℝ) ^ ((9 / 10 : ℝ) * (d : ℝ)) ≤
      ((K₀ : ℝ) + 1 + ι) ^ ((d : ℝ) * (1 - η)) := by
    calc ((K₀ + 1 : ℕ) : ℝ) ^ ((9 / 10 : ℝ) * (d : ℝ))
        = ((K₀ : ℝ) + 1) ^ ((9 / 10 : ℝ) * (d : ℝ)) := by push_cast; rfl
      _ ≤ ((K₀ : ℝ) + 1) ^ ((d : ℝ) * (1 - η)) :=
          Real.rpow_le_rpow_of_exponent_le hK₀1_ge hexp_le
      _ ≤ ((K₀ : ℝ) + 1 + ι) ^ ((d : ℝ) * (1 - η)) :=
          Real.rpow_le_rpow (by linarith) hbase_le (mul_nonneg (Nat.cast_nonneg d) (by linarith))
  have h10_rpow :
      (((K₀ + 1 : ℕ) : ℝ) ^ ((9 / 10 : ℝ) * (d : ℝ))) ^ (10 : ℕ) =
        ((K₀ + 1 : ℕ) : ℝ) ^ (9 * d) := by
    rw [← Real.rpow_natCast (((K₀ + 1 : ℕ) : ℝ) ^ ((9 / 10 : ℝ) * (d : ℝ))) 10,
      ← Real.rpow_mul (by positivity), ← Real.rpow_natCast ((K₀ + 1 : ℕ) : ℝ) (9 * d)]
    congr 1; push_cast; ring
  have hrhs_pow :
      ((9 / 10 : ℝ) * (3 / 4 : ℝ) ^ (d - 2) * ((K₀ : ℝ) + 1 + ι) ^ ((d : ℝ) * (1 - η))) ^ 10 ≥
        ((K₀ + d : ℕ) : ℝ) ^ 10 := by
    calc ((K₀ + d : ℕ) : ℝ) ^ 10
        ≤ (9 / 10 : ℝ) ^ 10 * (3 / 4 : ℝ) ^ (10 * (d - 2)) *
            ((K₀ + 1 : ℕ) : ℝ) ^ (9 * d) := h10
      _ = (9 / 10 : ℝ) ^ 10 * ((3 / 4 : ℝ) ^ (d - 2)) ^ 10 *
            (((K₀ + 1 : ℕ) : ℝ) ^ ((9 / 10 : ℝ) * (d : ℝ))) ^ 10 := by
          rw [← pow_mul, mul_comm (d - 2) 10, h10_rpow]
      _ ≤ (9 / 10 : ℝ) ^ 10 * ((3 / 4 : ℝ) ^ (d - 2)) ^ 10 *
            (((K₀ : ℝ) + 1 + ι) ^ ((d : ℝ) * (1 - η))) ^ 10 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrpow_le 10) (by positivity)
      _ = ((9 / 10 : ℝ) * (3 / 4 : ℝ) ^ (d - 2) *
            ((K₀ : ℝ) + 1 + ι) ^ ((d : ℝ) * (1 - η))) ^ 10 := by
          rw [mul_pow, mul_pow]
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hrhs_pow

private lemma single_cluster_refined_bound {n : ℕ} (hn : 1 ≤ n)
    {C₁ C₂ δ lam γ A ι η : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hδ : 0 < δ) (hlam : 0 < lam) (hγ : 0 < γ) (hA : 0 < A) (hι : 0 < ι)
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / 10)
    (h_dlγ_2 : (δ * lam) / γ ≤ A * (2 + ι / 2)⁻¹ ^ n)
    (h_dlγ_pow : (δ * lam) / γ ≤ A * (((2 + ι) ^ (n : ℝ)) ^ (1 - η))⁻¹)
    (h_small_34 : C₂ * A * (3 / 4 : ℝ) ^ n ≤ 1)
    {P₀ : Finpartition (Finset.univ : Finset (Fin n))} (hK₀ : P₀.parts.card = 1)
    {r : Fin n → ℝ} {f : Fin n → Fin n → ℝ} (hr : ∀ i, C₁ * δ ≤ r i ∧ r i ≤ C₂ * δ)
    (hf_symm : ∀ s t, f s t = f t s) (hf_nonneg : ∀ s t, s ≠ t → 0 ≤ f s t)
    (h_within : ∀ s t, s ≠ t → γ ≤ f s t) :
    bsfMisclusterProb r f lam P₀ ≤
      (2 * C₂ ^ 2 * A / C₁) * (2 / (2 + ι / 2)) ^ n +
        2 * Real.exp (C₂ / C₁) * (C₂ * A) ^ 2 * (n : ℝ) * (9 / 10 : ℝ) ^ n := by
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hw₀ := bsfUnnormWeight_pos_of_within_pos (P₀ := P₀) hC₁ hδ hlam hγ
    (fun i ↦ (hr i).1) hf_symm (fun s t _ hne ↦ h_within s t hne)
  have hsum_le := bsfMisclusterProb_le_sum_ratio hlam.le
    (fun i ↦ (mul_pos hC₁ hδ).le.trans (hr i).1) hf_symm hf_nonneg hw₀
  rw [sum_erase_eq_sum_Icc_filter hn P₀] at hsum_le
  let fK : ℕ → ℝ := fun K ↦
    ∑ P ∈ (Finset.univ.erase P₀).filter (fun P ↦ P.parts.card = K),
      ((P.parts.card.factorial : ℝ) / (P₀.parts.card.factorial : ℝ)) *
        (bsfUnnormWeight r f lam P / bsfUnnormWeight r f lam P₀)
  have h1 : fK 1 = 0 := by
    dsimp only [fK]
    rw [Finset.filter_eq_empty_iff.mpr fun P hP hPK ↦ (Finset.mem_erase.mp hP).1
      ((eq_top_of_card_parts_eq_one hPK).trans (eq_top_of_card_parts_eq_one hK₀).symm),
      Finset.sum_empty]
  have h2 : fK 2 ≤ (2 * C₂ ^ 2 * A / C₁) * (2 / (2 + ι / 2)) ^ n := by
    by_cases h2_mem : 2 ∈ Finset.Icc 1 n
    · have hsub : (Finset.univ.erase P₀).filter (fun P ↦ P.parts.card = 2) ⊆
          Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin n)) ↦
            P.parts.card = P₀.parts.card + 1 ∧ P ⊓ P₀ = P) := by
        intro P hP
        have hPK : P.parts.card = 2 := (Finset.mem_filter.mp hP).2
        have hP₀_top : P₀ = ⊤ := eq_top_of_card_parts_eq_one hK₀
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by omega, by rw [hP₀_top, inf_top_eq]⟩
      have hcard_le : ((Finset.univ.erase P₀).filter (fun P ↦ P.parts.card = 2)).card ≤
          2 ^ n := by
        have hrc := card_refinements_succ_le P₀
        rw [hK₀, one_mul, Fintype.card_fin] at hrc
        rw [hK₀] at hsub
        exact (Finset.card_le_card hsub).trans hrc
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      have hterm : ∀ P ∈ (Finset.univ.erase P₀).filter (fun P ↦ P.parts.card = 2),
          ((P.parts.card.factorial : ℝ) / (P₀.parts.card.factorial : ℝ)) *
            (bsfUnnormWeight r f lam P / bsfUnnormWeight r f lam P₀) ≤
            2 * (C₂ ^ 2 / C₁) * (A * (2 + ι / 2)⁻¹ ^ n) := fun P hP ↦ by
        have hPK : P.parts.card = 2 := (Finset.mem_filter.mp hP).2
        have hrat := bsfUnnormWeight_div_le_single_cluster hK₀ hC₁ hδ hlam hγ hr hf_symm
          h_within (P := P)
        rw [Fintype.card_fin, hPK, show 2 - 1 = 1 by rfl, pow_one] at hrat
        have hdiv : δ * lam / ((n : ℝ) * γ) ≤ A * (2 + ι / 2)⁻¹ ^ n := by
          calc δ * lam / ((n : ℝ) * γ) = (1 / (n : ℝ)) * ((δ * lam) / γ) := by ring
            _ ≤ 1 * ((δ * lam) / γ) :=
                mul_le_mul_of_nonneg_right ((div_le_one (by linarith)).mpr hn1) (by positivity)
            _ = (δ * lam) / γ := one_mul _
            _ ≤ A * (2 + ι / 2)⁻¹ ^ n := h_dlγ_2
        rw [hPK, hK₀, show (2 : ℕ).factorial = 2 by decide, Nat.factorial_one,
          Nat.cast_one, div_one]
        exact (mul_le_mul_of_nonneg_left
          (hrat.trans (mul_le_mul_of_nonneg_right hdiv (by positivity))) zero_le_two).trans_eq
          (by ring)
      calc fK 2
          ≤ (((Finset.univ.erase P₀).filter (fun P ↦ P.parts.card = 2)).card : ℝ) *
              (2 * (C₂ ^ 2 / C₁) * (A * (2 + ι / 2)⁻¹ ^ n)) :=
            (Finset.sum_le_card_nsmul _ _ _ hterm).trans_eq (nsmul_eq_mul _ _)
        _ ≤ ((2 ^ n : ℕ) : ℝ) * (2 * (C₂ ^ 2 / C₁) * (A * (2 + ι / 2)⁻¹ ^ n)) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) (by positivity)
        _ = (2 * C₂ ^ 2 * A / C₁) * (2 / (2 + ι / 2)) ^ n := by
            push_cast; rw [div_pow]; ring
    · have hlt : n < 2 := by simp only [Finset.mem_Icc, not_and] at h2_mem; omega
      have hne : ∀ P : Finpartition (Finset.univ : Finset (Fin n)), P.parts.card ≠ 2 :=
        fun P hP ↦ by
          have := P.card_parts_le_card
          simp only [Finset.card_univ, Fintype.card_fin] at this; omega
      dsimp only [fK]
      rw [Finset.filter_eq_empty_iff.mpr fun P _ ↦ hne P, Finset.sum_empty]
      positivity
  have hge3 : ∑ K ∈ (Finset.Icc 1 n).filter (3 ≤ ·), fK K ≤
      2 * Real.exp (C₂ / C₁) * (C₂ * A) ^ 2 * (n : ℝ) * (9 / 10 : ℝ) ^ n := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    let M : ℝ := 2 * Real.exp (C₂ / C₁) * (C₂ * A) ^ 2 * (9 / 10 : ℝ) ^ n
    refine (sum_filter_Icc_le_mul n (3 ≤ ·) M
      (by dsimp only [M]; positivity) fun K hK ↦ ?_).trans_eq (by dsimp only [M]; ring)
    have hK3 : 3 ≤ K := (Finset.mem_filter.mp hK).2
    let d : ℕ := K - 1
    have hd2 : 2 ≤ d := by omega
    have hKd : K = 1 + d := by omega
    have hsub := sum_filter_card_parts_factorial_ratio_mul_le P₀ K (hM := by positivity)
      (g := fun P ↦ bsfUnnormWeight r f lam P / bsfUnnormWeight r f lam P₀)
      (M := (δ * lam / ((n : ℝ) * γ)) ^ (K - 1) * (C₂ ^ K / C₁)) fun P hP ↦ by
        have hPK := (Finset.mem_filter.mp hP).2
        simpa only [Fintype.card_fin, hPK] using
          bsfUnnormWeight_div_le_single_cluster hK₀ hC₁ hδ hlam hγ hr hf_symm h_within (P := P)
    rw [hK₀, Nat.factorial_one, Nat.cast_one, div_one] at hsub
    have h_step1 : (K : ℝ) ^ n * ((δ * lam / ((n : ℝ) * γ)) ^ d * (C₂ ^ K / C₁)) ≤
        (C₂ / C₁) * ((K : ℝ) ^ n * (C₂ * ((δ * lam) / γ)) ^ d) := by
      have hdiv : δ * lam / ((n : ℝ) * γ) ≤ (δ * lam) / γ := by
        calc δ * lam / ((n : ℝ) * γ) = (1 / (n : ℝ)) * ((δ * lam) / γ) := by ring
          _ ≤ 1 * ((δ * lam) / γ) :=
              mul_le_mul_of_nonneg_right ((div_le_one (by linarith)).mpr hn1) (by positivity)
          _ = (δ * lam) / γ := one_mul _
      have hC₂_pow : C₂ ^ K = C₂ * C₂ ^ d := by rw [hKd, pow_add, pow_one]
      rw [hC₂_pow]
      calc (K : ℝ) ^ n * ((δ * lam / ((n : ℝ) * γ)) ^ d * (C₂ * C₂ ^ d / C₁))
          ≤ (K : ℝ) ^ n * (((δ * lam) / γ) ^ d * (C₂ * C₂ ^ d / C₁)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hdiv d) (by positivity))
              (by positivity)
        _ = (C₂ / C₁) * ((K : ℝ) ^ n * (C₂ * ((δ * lam) / γ)) ^ d) := by rw [mul_pow]; ring
    have hK_rpow := add_le_rpow_of_two_le (K₀ := 1) (d := d) (by omega) hd2 hι hη_le
    rw [← hKd] at hK_rpow
    have hpow_n : (K : ℝ) ^ n ≤
        (9 / 10 : ℝ) ^ n * ((3 / 4 : ℝ) ^ n) ^ (d - 2) *
          (((2 + ι) ^ (n : ℝ)) ^ (1 - η)) ^ d := by
      have hbase_eq : (((1 : ℕ) : ℝ) + 1 + ι) ^ ((d : ℝ) * (1 - η)) =
          (2 + ι) ^ ((d : ℝ) * (1 - η)) := by norm_num
      rw [hbase_eq] at hK_rpow
      have hpow_ex : ((2 + ι) ^ ((d : ℝ) * (1 - η))) ^ n =
          (((2 + ι) ^ (n : ℝ)) ^ (1 - η)) ^ d := by
        rw [← Real.rpow_natCast ((2 + ι) ^ ((d : ℝ) * (1 - η))) n,
          ← Real.rpow_mul (by linarith),
          ← Real.rpow_natCast (((2 + ι) ^ (n : ℝ)) ^ (1 - η)) d,
          ← Real.rpow_mul (by positivity),
          ← Real.rpow_mul (by linarith)]
        congr 1; ring
      calc (K : ℝ) ^ n
          ≤ ((9 / 10 : ℝ) * (3 / 4 : ℝ) ^ (d - 2) *
              (2 + ι) ^ ((d : ℝ) * (1 - η))) ^ n :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hK_rpow n
        _ = (9 / 10 : ℝ) ^ n * ((3 / 4 : ℝ) ^ n) ^ (d - 2) *
              ((2 + ι) ^ ((d : ℝ) * (1 - η))) ^ n := by
            rw [mul_pow, mul_pow, ← pow_mul, mul_comm (d - 2) n, pow_mul]
        _ = (9 / 10 : ℝ) ^ n * ((3 / 4 : ℝ) ^ n) ^ (d - 2) *
              (((2 + ι) ^ (n : ℝ)) ^ (1 - η)) ^ d := by rw [hpow_ex]
    have hprod_cancel : (K : ℝ) ^ n * (C₂ * ((δ * lam) / γ)) ^ d ≤
        (9 / 10 : ℝ) ^ n * (C₂ * A) ^ 2 := by
      have h_le1 : C₂ * ((δ * lam) / γ) ≤ (C₂ * A) * (((2 + ι) ^ (n : ℝ)) ^ (1 - η))⁻¹ := by
        calc C₂ * ((δ * lam) / γ)
            ≤ C₂ * (A * (((2 + ι) ^ (n : ℝ)) ^ (1 - η))⁻¹) :=
              mul_le_mul_of_nonneg_left h_dlγ_pow hC₂.le
          _ = (C₂ * A) * (((2 + ι) ^ (n : ℝ)) ^ (1 - η))⁻¹ := by ring
      have h_pow_cancel :
          ((((2 + ι) ^ (n : ℝ)) ^ (1 - η)) ^ d) *
            ((((2 + ι) ^ (n : ℝ)) ^ (1 - η))⁻¹) ^ d = 1 := by
        rw [← mul_pow, mul_inv_cancel₀
          (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (by linarith) _) _).ne', one_pow]
      have hd_split : (C₂ * A) ^ d = (C₂ * A) ^ 2 * (C₂ * A) ^ (d - 2) := by
        rw [← pow_add, show 2 + (d - 2) = d by omega]
      calc (K : ℝ) ^ n * (C₂ * ((δ * lam) / γ)) ^ d
          ≤ ((9 / 10 : ℝ) ^ n * ((3 / 4 : ℝ) ^ n) ^ (d - 2) *
              (((2 + ι) ^ (n : ℝ)) ^ (1 - η)) ^ d) *
              ((C₂ * A) * (((2 + ι) ^ (n : ℝ)) ^ (1 - η))⁻¹) ^ d :=
            mul_le_mul hpow_n (pow_le_pow_left₀ (by positivity) h_le1 d)
              (by positivity) (by positivity)
        _ = (9 / 10 : ℝ) ^ n * ((3 / 4 : ℝ) ^ n) ^ (d - 2) * (C₂ * A) ^ d *
              (((((2 + ι) ^ (n : ℝ)) ^ (1 - η)) ^ d) *
                ((((2 + ι) ^ (n : ℝ)) ^ (1 - η))⁻¹) ^ d) := by rw [mul_pow]; ring
        _ = (9 / 10 : ℝ) ^ n * (C₂ * A) ^ 2 * (C₂ * A * (3 / 4 : ℝ) ^ n) ^ (d - 2) := by
            rw [h_pow_cancel, mul_one, hd_split, mul_pow]; ring
        _ ≤ (9 / 10 : ℝ) ^ n * (C₂ * A) ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) h_small_34) (by positivity)
        _ = (9 / 10 : ℝ) ^ n * (C₂ * A) ^ 2 := mul_one _
    have hC_exp : C₂ / C₁ ≤ 2 * Real.exp (C₂ / C₁) := by
      have hexp := Real.add_one_le_exp (C₂ / C₁)
      have hexp_pos : 0 < Real.exp (C₂ / C₁) := Real.exp_pos _
      linarith
    calc fK K ≤ (K : ℝ) ^ n * ((δ * lam / ((n : ℝ) * γ)) ^ d * (C₂ ^ K / C₁)) := by
          simpa only [fK, hK₀, Nat.factorial_one, Nat.cast_one] using hsub
      _ ≤ (C₂ / C₁) * ((K : ℝ) ^ n * (C₂ * ((δ * lam) / γ)) ^ d) := h_step1
      _ ≤ (C₂ / C₁) * ((9 / 10 : ℝ) ^ n * (C₂ * A) ^ 2) :=
          mul_le_mul_of_nonneg_left hprod_cancel (by positivity)
      _ ≤ (2 * Real.exp (C₂ / C₁)) * ((9 / 10 : ℝ) ^ n * (C₂ * A) ^ 2) :=
          mul_le_mul_of_nonneg_right hC_exp (by positivity)
      _ = M := by dsimp only [M]; ring
  have hsum_split : ∑ K ∈ Finset.Icc 1 n, fK K =
      fK 1 + (if 2 ∈ Finset.Icc 1 n then fK 2 else 0) +
        ∑ K ∈ (Finset.Icc 1 n).filter (3 ≤ ·), fK K := by
    have hIcc : ∑ K ∈ Finset.Icc 1 n, fK K =
        (∑ K ∈ (Finset.Icc 1 n).filter (· < 3), fK K) +
          ∑ K ∈ (Finset.Icc 1 n).filter (3 ≤ ·), fK K := by
      simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun K _ ↦ ?_
      by_cases hK : K < 3
      · simp [hK, not_le.mpr hK]
      · simp [hK, le_of_not_gt hK]
    have hlt3 : ∑ K ∈ (Finset.Icc 1 n).filter (· < 3), fK K =
        fK 1 + (if 2 ∈ Finset.Icc 1 n then fK 2 else 0) := by
      by_cases hn2 : 2 ≤ n
      · have heq : (Finset.Icc 1 n).filter (· < 3) = {1, 2} := by
          ext K; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert,
            Finset.mem_singleton]; omega
        have h2m : 2 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, hn2⟩
        rw [heq, Finset.sum_pair (by decide), ite_eq_left h2m]
      · have heq : (Finset.Icc 1 n).filter (· < 3) = {1} := by
          ext K; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]; omega
        have h2nm : 2 ∉ Finset.Icc 1 n := by simp only [Finset.mem_Icc]; omega
        rw [heq, Finset.sum_singleton, ite_eq_right h2nm, add_zero]
    rw [hIcc, hlt3]
  have hite_2 : (if 2 ∈ Finset.Icc 1 n then fK 2 else 0) ≤ fK 2 := by
    split_ifs
    · exact le_rfl
    · dsimp only [fK]
      exact Finset.sum_nonneg fun P _ ↦ mul_nonneg (by positivity)
        (div_nonneg (bsfUnnormWeight_nonneg hlam.le (fun i ↦ (mul_pos hC₁ hδ).le.trans (hr i).1)
          hf_symm hf_nonneg P) hw₀.le)
  exact hsum_le.trans (by
    rw [hsum_split, h1, zero_add]
    exact add_le_add (hite_2.trans h2) hge3)

private lemma multi_cluster_refined_bound {n K₀ : ℕ} (hn : 1 ≤ n) (hK₀2 : 2 ≤ K₀)
    {C₁ C₂ δ lam ε γ A Cρ ρn ι η : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hδ : 0 < δ) (hlam : 0 < lam) (hε : 0 < ε) (hγ : 0 < γ)
    (hA : 0 < A) (hCρ : 0 < Cρ) (hρ1 : 1 ≤ ρn) (hι : 0 < ι) (hη : η ≤ 1 / 10)
    (h_dlγ_pow : (δ * lam) / γ ≤ A * ((((K₀ : ℝ) + 1 + ι) ^ (n : ℝ)) ^ (1 - η))⁻¹)
    (h_dlγ_2 : (δ * lam) / γ ≤ A * (2 + ι / 2)⁻¹ ^ n)
    (h_dlγ_le1 : (δ * lam) / γ ≤ 1)
    (h_eps_dl : ε / (δ * lam) ≤ (ρn ^ 11)⁻¹)
    (h_eps_γ : ε / γ ≤ (ρn ^ 11)⁻¹)
    (h_rho_lower : ((K₀ : ℝ) + 1 + ι) ^ n ≤ Cρ * ρn)
    (h_rho_inv : (ρn ^ 10)⁻¹ ≤ Cρ ^ 10 * ((2 + ι)⁻¹ ^ 10) ^ n)
    (h_sq : (n : ℝ) ^ 2 * (ρn ^ 11)⁻¹ ≤ min 1 (Real.log 2))
    (h_MC : (max (C₂ / C₁) 1) ^ K₀ * (2 / (2 + ι / 2)) ^ n ≤
      (Real.sqrt (2 / (2 + ι / 2))) ^ n)
    (h_small_34 : C₂ * A * (3 / 4 : ℝ) ^ n ≤ 1)
    {P₀ : Finpartition (Finset.univ : Finset (Fin n))} (hP₀_card : P₀.parts.card = K₀)
    {r : Fin n → ℝ} {f : Fin n → Fin n → ℝ} (hr : ∀ i, C₁ * δ ≤ r i ∧ r i ≤ C₂ * δ)
    (hf_symm : ∀ s t, f s t = f t s) (hf_nonneg : ∀ s t, s ≠ t → 0 ≤ f s t)
    (h_between : ∀ s t, ¬ sameClusterPartition P₀ s t → f s t ≤ ε)
    (h_within : ∀ s t, sameClusterPartition P₀ s t → s ≠ t → γ ≤ f s t) :
    bsfMisclusterProb r f lam P₀ ≤
      2 * Real.exp (max C₂ 1 / C₁) * Cρ ^ 11 * (n : ℝ) ^ 2 * ((2 + ι)⁻¹ ^ 10) ^ n +
      2 * Real.exp (C₂ / C₁) * Cρ ^ 11 * (n : ℝ) * ((2 + ι)⁻¹ ^ 10) ^ n +
      4 * C₂ * A * (n : ℝ) ^ 2 * (Real.sqrt (2 / (2 + ι / 2))) ^ n +
      2 * C₂ * Real.exp (C₂ / C₁) * Cρ ^ 11 * (n : ℝ) * ((2 + ι)⁻¹ ^ 10) ^ n +
      2 * Real.exp (C₂ / C₁) * (C₂ * A) ^ 2 * (n : ℝ) * (9 / 10 : ℝ) ^ n := by
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hK₀_le_n : K₀ ≤ n :=
    hP₀_card ▸ by simpa [Finset.card_univ] using P₀.card_parts_le_card
  obtain ⟨hsmall, hexp_le⟩ := small_and_exp_le_two hn hK₀_le_n hε hγ h_eps_γ h_sq
  have hw_bnd := single_ratio_two_bound hC₁ hC₂ hδ hlam hε hγ hexp_le hP₀_card hr
    hf_symm hf_nonneg h_between h_within
  have hw₀ := bsfUnnormWeight_pos_of_within_pos hC₁ hδ hlam hγ
    (fun i ↦ (hr i).1) hf_symm h_within
  have hsum_le := bsfMisclusterProb_le_sum_ratio hlam.le
    (fun i ↦ (mul_pos hC₁ hδ).le.trans (hr i).1) hf_symm hf_nonneg hw₀
  rw [sum_erase_eq_sum_Icc_filter hn P₀] at hsum_le
  let fK : ℕ → ℝ := fun K ↦
    ∑ P ∈ (Finset.univ.erase P₀).filter (fun P ↦ P.parts.card = K),
      ((P.parts.card.factorial : ℝ) / (P₀.parts.card.factorial : ℝ)) *
        (bsfUnnormWeight r f lam P / bsfUnnormWeight r f lam P₀)
  have hsplit : ∑ K ∈ Finset.Icc 1 n, fK K =
      (∑ K ∈ (Finset.Icc 1 n).filter (· < K₀), fK K) +
      (∑ K ∈ (Finset.Icc 1 n).filter (· = K₀), fK K) +
      (∑ K ∈ (Finset.Icc 1 n).filter (· = K₀ + 1), fK K) +
      (∑ K ∈ (Finset.Icc 1 n).filter (K₀ + 2 ≤ ·), fK K) := by
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rcases lt_trichotomy K K₀ with h1 | h_eq | h2
    · have ha : K ≠ K₀ := h1.ne
      have hb : K ≠ K₀ + 1 := by omega
      have hc : ¬ K₀ + 2 ≤ K := by omega
      rw [ite_eq_left h1, ite_eq_right ha, ite_eq_right hb, ite_eq_right hc]; ring
    · subst h_eq
      rw [ite_eq_right (lt_irrefl K), ite_eq_left rfl, ite_eq_right (by omega : K ≠ K + 1),
        ite_eq_right (by omega : ¬ K + 2 ≤ K)]; ring
    · rcases eq_or_lt_of_le (show K₀ + 1 ≤ K by omega) with rfl | h3
      · rw [ite_eq_right (by omega : ¬ K₀ + 1 < K₀), ite_eq_right (by omega : K₀ + 1 ≠ K₀),
          ite_eq_left rfl, ite_eq_right (by omega : ¬ K₀ + 2 ≤ K₀ + 1)]; ring
      · have ha : ¬ K < K₀ := by omega
        have hb : K ≠ K₀ := by omega
        have hc : K ≠ K₀ + 1 := by omega
        have hd : K₀ + 2 ≤ K := by omega
        rw [ite_eq_right ha, ite_eq_right hb, ite_eq_right hc, ite_eq_left hd]; ring
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hR_le1 : (n : ℝ) * (ρn ^ 11)⁻¹ ≤ 1 := by
    have hn_le_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    exact (mul_le_mul_of_nonneg_right hn_le_sq (by positivity)).trans (h_sq.trans (min_le_left _ _))
  have h_rho_inv_11 : ρn * (ρn ^ 11)⁻¹ = (ρn ^ 10)⁻¹ := by
    have hρ_pos : 0 < ρn := by linarith
    rw [show ρn ^ 11 = ρn * ρn ^ 10 by rw [← pow_succ'], mul_inv, ← mul_assoc,
      mul_inv_cancel₀ hρ_pos.ne', one_mul]
  have hS1 : ∑ K ∈ (Finset.Icc 1 n).filter (· < K₀), fK K ≤
      2 * Real.exp (max C₂ 1 / C₁) * Cρ ^ 11 * (n : ℝ) ^ 2 * ((2 + ι)⁻¹ ^ 10) ^ n := by
    let M1 : ℝ := 2 * Real.exp (max C₂ 1 / C₁) * Cρ ^ 11 * (n : ℝ) * ((2 + ι)⁻¹ ^ 10) ^ n
    refine (sum_filter_Icc_le_mul n (· < K₀) M1
      (by dsimp only [M1]; positivity) fun K hK ↦ ?_).trans_eq (by dsimp only [M1]; ring)
    have hKK₀ : K < K₀ := (Finset.mem_filter.mp hK).2
    have hR_ge : (n : ℝ) * (ε / (δ * lam)) ≤ (n : ℝ) * (ρn ^ 11)⁻¹ :=
      mul_le_mul_of_nonneg_left h_eps_dl (Nat.cast_nonneg n)
    have h_u := sum_filter_under_K₀_le hP₀_card hw_bnd hKK₀ hC₁ hC₂ hδ hlam hε hγ
      (by positivity) hR_ge hR_le1 hsmall
    have hK_pow : (K : ℝ) ^ n ≤ Cρ * ρn := by
      have hK_le : (K : ℝ) ≤ (K₀ : ℝ) + 1 + ι := by
        have : (K : ℝ) ≤ (K₀ : ℝ) := Nat.cast_le.mpr hKK₀.le; linarith
      exact (pow_le_pow_left₀ (Nat.cast_nonneg K) hK_le n).trans h_rho_lower
    calc fK K ≤ 2 * Real.exp (max C₂ 1 / C₁) * ((K : ℝ) ^ n * ((n : ℝ) * (ρn ^ 11)⁻¹)) := h_u
      _ ≤ 2 * Real.exp (max C₂ 1 / C₁) * ((Cρ * ρn) * ((n : ℝ) * (ρn ^ 11)⁻¹)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK_pow (by positivity))
            (by positivity)
      _ = 2 * Real.exp (max C₂ 1 / C₁) * Cρ * (n : ℝ) * (ρn * (ρn ^ 11)⁻¹) := by ring
      _ = 2 * Real.exp (max C₂ 1 / C₁) * Cρ * (n : ℝ) * (ρn ^ 10)⁻¹ := by rw [h_rho_inv_11]
      _ ≤ 2 * Real.exp (max C₂ 1 / C₁) * Cρ * (n : ℝ) * (Cρ ^ 10 * ((2 + ι)⁻¹ ^ 10) ^ n) :=
          mul_le_mul_of_nonneg_left h_rho_inv (by positivity)
      _ = M1 := by dsimp only [M1]; ring
  have hS2 : ∑ K ∈ (Finset.Icc 1 n).filter (· = K₀), fK K ≤
      2 * Real.exp (C₂ / C₁) * Cρ ^ 11 * (n : ℝ) * ((2 + ι)⁻¹ ^ 10) ^ n := by
    have hflt : (Finset.Icc 1 n).filter (· = K₀) = {K₀} := by
      ext K; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨by omega, h ▸ hK₀_le_n⟩, h⟩⟩
    rw [hflt, Finset.sum_singleton]
    have h_e := sum_filter_eq_K₀_le hP₀_card hw_bnd hC₁ hC₂ hε hγ hsmall
    have hK₀_pow : (K₀ : ℝ) ^ n ≤ Cρ * ρn :=
      (pow_le_pow_left₀ (Nat.cast_nonneg K₀) (by linarith) n).trans h_rho_lower
    have hn_eps_le : (n : ℝ) * ε / γ ≤ (n : ℝ) * (ρn ^ 11)⁻¹ := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h_eps_γ (Nat.cast_nonneg n)
    calc fK K₀ ≤ 2 * Real.exp (C₂ / C₁) * ((K₀ : ℝ) ^ n * ((n : ℝ) * ε / γ)) := h_e
      _ ≤ 2 * Real.exp (C₂ / C₁) * ((Cρ * ρn) * ((n : ℝ) * (ρn ^ 11)⁻¹)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hK₀_pow hn_eps_le (by positivity) (by positivity))
            (by positivity)
      _ = 2 * Real.exp (C₂ / C₁) * Cρ * (n : ℝ) * (ρn ^ 10)⁻¹ := by
          rw [← h_rho_inv_11]; ring
      _ ≤ 2 * Real.exp (C₂ / C₁) * Cρ * (n : ℝ) * (Cρ ^ 10 * ((2 + ι)⁻¹ ^ 10) ^ n) :=
          mul_le_mul_of_nonneg_left h_rho_inv (by positivity)
      _ = 2 * Real.exp (C₂ / C₁) * Cρ ^ 11 * (n : ℝ) * ((2 + ι)⁻¹ ^ 10) ^ n := by ring
  have hS_succ : ∑ K ∈ (Finset.Icc 1 n).filter (· = K₀ + 1), fK K ≤
      4 * C₂ * A * (n : ℝ) ^ 2 * (Real.sqrt (2 / (2 + ι / 2))) ^ n +
      2 * C₂ * Real.exp (C₂ / C₁) * Cρ ^ 11 * (n : ℝ) * ((2 + ι)⁻¹ ^ 10) ^ n := by
    by_cases h_mem : K₀ + 1 ∈ Finset.Icc 1 n
    · have hflt : (Finset.Icc 1 n).filter (· = K₀ + 1) = {K₀ + 1} := by
        ext K; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_Icc.mp (h ▸ h_mem), h⟩⟩
      rw [hflt, Finset.sum_singleton]
      let S_all := (Finset.univ.erase P₀).filter (fun P ↦ P.parts.card = K₀ + 1)
      let R_ref := S_all.filter (fun P ↦ P ⊓ P₀ = P)
      let R_non := S_all.filter (fun P ↦ P ⊓ P₀ ≠ P)
      have hpart : fK (K₀ + 1) =
          (∑ P ∈ R_ref, ((P.parts.card.factorial : ℝ) / (P₀.parts.card.factorial : ℝ)) *
            (bsfUnnormWeight r f lam P / bsfUnnormWeight r f lam P₀)) +
          (∑ P ∈ R_non, ((P.parts.card.factorial : ℝ) / (P₀.parts.card.factorial : ℝ)) *
            (bsfUnnormWeight r f lam P / bsfUnnormWeight r f lam P₀)) := by
        change ∑ P ∈ S_all, _ = _
        rw [← Finset.sum_filter_add_sum_filter_not S_all (fun P ↦ P ⊓ P₀ = P)]
      have h_ref_bound :
          ∑ P ∈ R_ref, ((P.parts.card.factorial : ℝ) / (P₀.parts.card.factorial : ℝ)) *
            (bsfUnnormWeight r f lam P / bsfUnnormWeight r f lam P₀) ≤
          4 * C₂ * A * (n : ℝ) ^ 2 * (Real.sqrt (2 / (2 + ι / 2))) ^ n := by
        have hcard_ref : R_ref.card ≤ K₀ * 2 ^ n := by
          have hsub : R_ref ⊆ Finset.univ.filter
              (fun P : Finpartition (Finset.univ : Finset (Fin n)) ↦
                P.parts.card = P₀.parts.card + 1 ∧ P ⊓ P₀ = P) := by
            intro P hP
            obtain ⟨hPS, hPinf⟩ := Finset.mem_filter.mp hP
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hP₀_card ▸ (Finset.mem_filter.mp hPS).2, hPinf⟩
          have hrc := card_refinements_succ_le P₀
          rw [hP₀_card, Fintype.card_fin] at hrc
          rw [hP₀_card] at hsub
          exact (Finset.card_le_card hsub).trans hrc
        have hterm_ref : ∀ P ∈ R_ref,
            ((P.parts.card.factorial : ℝ) / (P₀.parts.card.factorial : ℝ)) *
              (bsfUnnormWeight r f lam P / bsfUnnormWeight r f lam P₀) ≤
            2 * C₂ * ((K₀ : ℝ) + 1) * (max (C₂ / C₁) 1) ^ K₀ *
              (A * (2 + ι / 2)⁻¹ ^ n) := fun P hP ↦ by
          obtain ⟨hPS, hPinf⟩ := Finset.mem_filter.mp hP
          have hPK : P.parts.card = K₀ + 1 := (Finset.mem_filter.mp hPS).2
          have hb := hw_bnd P
          rw [hPK, hPinf, hPK, Nat.sub_self, pow_zero, one_div,
            show ((K₀ + 1 : ℕ) : ℤ) - (K₀ : ℤ) = 1 by omega, zpow_one,
            show K₀ + 1 - K₀ = 1 by omega, pow_one] at hb
          have hfac : (P.parts.card.factorial : ℝ) / (P₀.parts.card.factorial : ℝ) =
              ((K₀ : ℝ) + 1) := by
            rw [hPK, hP₀_card, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
            exact mul_div_cancel_right₀ _ (Nat.cast_pos.mpr (Nat.factorial_pos K₀)).ne'
          have hC_rat : C₂ ^ (K₀ + 1) / C₁ ^ K₀ ≤ C₂ * (max (C₂ / C₁) 1) ^ K₀ := by
            rw [pow_succ', div_eq_mul_inv, mul_assoc, ← div_eq_mul_inv, ← div_pow]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) (le_max_left _ _) K₀) hC₂.le
          have hb' : bsfUnnormWeight r f lam P / bsfUnnormWeight r f lam P₀ ≤
              2 * C₂ * (max (C₂ / C₁) 1) ^ K₀ * (A * (2 + ι / 2)⁻¹ ^ n) := by
            calc bsfUnnormWeight r f lam P / bsfUnnormWeight r f lam P₀
                ≤ 2 * ((δ * lam) * (C₂ ^ (K₀ + 1) / C₁ ^ K₀) * γ⁻¹) := hb
              _ = 2 * (C₂ ^ (K₀ + 1) / C₁ ^ K₀) * ((δ * lam) / γ) := by ring
              _ ≤ 2 * (C₂ * (max (C₂ / C₁) 1) ^ K₀) * (A * (2 + ι / 2)⁻¹ ^ n) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hC_rat zero_le_two) h_dlγ_2
                    (by positivity) (by positivity)
              _ = 2 * C₂ * (max (C₂ / C₁) 1) ^ K₀ * (A * (2 + ι / 2)⁻¹ ^ n) := by ring
          rw [hfac]
          exact (mul_le_mul_of_nonneg_left hb' (by positivity)).trans_eq (by ring)
        have hK₀_prod : (K₀ : ℝ) * ((K₀ : ℝ) + 1) ≤ 2 * (n : ℝ) ^ 2 := by
          have h1 : (K₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hK₀_le_n
          have h2 : (K₀ : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
          nlinarith
        calc ∑ P ∈ R_ref, ((P.parts.card.factorial : ℝ) / (P₀.parts.card.factorial : ℝ)) *
              (bsfUnnormWeight r f lam P / bsfUnnormWeight r f lam P₀)
            ≤ (R_ref.card : ℝ) * (2 * C₂ * ((K₀ : ℝ) + 1) * (max (C₂ / C₁) 1) ^ K₀ *
                (A * (2 + ι / 2)⁻¹ ^ n)) :=
              (Finset.sum_le_card_nsmul _ _ _ hterm_ref).trans_eq (nsmul_eq_mul _ _)
          _ ≤ ((K₀ * 2 ^ n : ℕ) : ℝ) * (2 * C₂ * ((K₀ : ℝ) + 1) * (max (C₂ / C₁) 1) ^ K₀ *
                (A * (2 + ι / 2)⁻¹ ^ n)) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_ref) (by positivity)
          _ = 2 * C₂ * A * ((K₀ : ℝ) * ((K₀ : ℝ) + 1)) *
                ((max (C₂ / C₁) 1) ^ K₀ * (2 / (2 + ι / 2)) ^ n) := by
              push_cast; rw [div_pow]; ring
          _ ≤ 2 * C₂ * A * (2 * (n : ℝ) ^ 2) * (Real.sqrt (2 / (2 + ι / 2))) ^ n :=
              mul_le_mul (mul_le_mul_of_nonneg_left hK₀_prod (by positivity)) h_MC
                (by positivity) (by positivity)
          _ = 4 * C₂ * A * (n : ℝ) ^ 2 * (Real.sqrt (2 / (2 + ι / 2))) ^ n := by ring
      have h_non_bound :
          ∑ P ∈ R_non, ((P.parts.card.factorial : ℝ) / (P₀.parts.card.factorial : ℝ)) *
            (bsfUnnormWeight r f lam P / bsfUnnormWeight r f lam P₀) ≤
          2 * C₂ * Real.exp (C₂ / C₁) * Cρ ^ 11 * (n : ℝ) * ((2 + ι)⁻¹ ^ 10) ^ n := by
        have hsub : R_non ⊆ S_all := Finset.filter_subset _ _
        have hterm_non : ∀ P ∈ S_all,
            (if P ∈ R_non then bsfUnnormWeight r f lam P / bsfUnnormWeight r f lam P₀ else 0) ≤
              2 * (C₂ ^ (K₀ + 1) / C₁ ^ K₀) * ((n : ℝ) * (ρn ^ 11)⁻¹) := fun P hP ↦ by
          by_cases hPR : P ∈ R_non
          · simp only [hPR, ↓reduceIte]
            have hPK : P.parts.card = K₀ + 1 := (Finset.mem_filter.mp hP).2
            have hne_inf : P ⊓ P₀ ≠ P := (Finset.mem_filter.mp hPR).2
            have hnot_le : ¬ P ≤ P₀ := fun hle ↦ hne_inf (inf_eq_left.mpr hle)
            have hKstar_ge : K₀ + 2 ≤ (P ⊓ P₀).parts.card := by
              have hlt := card_parts_add_one_le_card_inf_of_not_le hnot_le; omega
            have hb := hw_bnd P; rw [hPK] at hb
            have hpow_le : (((n : ℝ) * ε) ^ ((P ⊓ P₀).parts.card - (K₀ + 1)) /
                γ ^ ((P ⊓ P₀).parts.card - K₀)) =
                (1 / γ) * ((n : ℝ) * ε / γ) ^ ((P ⊓ P₀).parts.card - (K₀ + 1)) := by
              rw [show (P ⊓ P₀).parts.card - K₀ = ((P ⊓ P₀).parts.card - (K₀ + 1)) + 1 by omega,
                pow_succ', div_pow]; ring
            have hpow1 : ((n : ℝ) * ε / γ) ^ ((P ⊓ P₀).parts.card - (K₀ + 1)) ≤
                (n : ℝ) * ε / γ :=
              pow_le_self_of_le_one (by positivity) hsmall (by omega)
            have hn_eps : (n : ℝ) * ε / γ ≤ (n : ℝ) * (ρn ^ 11)⁻¹ := by
              rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h_eps_γ (Nat.cast_nonneg n)
            rw [show ((K₀ + 1 : ℕ) : ℤ) - (K₀ : ℤ) = 1 by omega, zpow_one] at hb
            rw [hpow_le] at hb
            calc bsfUnnormWeight r f lam P / bsfUnnormWeight r f lam P₀
                ≤ 2 * ((δ * lam) * (C₂ ^ (K₀ + 1) / C₁ ^ K₀) *
                    ((1 / γ) * ((n : ℝ) * ε / γ) ^ ((P ⊓ P₀).parts.card - (K₀ + 1)))) := hb
              _ = 2 * (C₂ ^ (K₀ + 1) / C₁ ^ K₀) *
                    (((δ * lam) / γ) * ((n : ℝ) * ε / γ) ^ ((P ⊓ P₀).parts.card - (K₀ + 1))) := by
                  ring
              _ ≤ 2 * (C₂ ^ (K₀ + 1) / C₁ ^ K₀) * (1 * ((n : ℝ) * (ρn ^ 11)⁻¹)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul h_dlγ_le1 (hpow1.trans hn_eps) (by positivity) zero_le_one)
                    (by positivity)
              _ = 2 * (C₂ ^ (K₀ + 1) / C₁ ^ K₀) * ((n : ℝ) * (ρn ^ 11)⁻¹) := by ring
          · simp only [hPR, ↓reduceIte]; positivity
        have hsum_eq :
            (∑ P ∈ R_non, ((P.parts.card.factorial : ℝ) / (P₀.parts.card.factorial : ℝ)) *
              (bsfUnnormWeight r f lam P / bsfUnnormWeight r f lam P₀)) =
            ∑ P ∈ S_all, ((P.parts.card.factorial : ℝ) / (P₀.parts.card.factorial : ℝ)) *
              (if P ∈ R_non then bsfUnnormWeight r f lam P / bsfUnnormWeight r f lam P₀
                else 0) := by
          simp only [mul_ite, mul_zero, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr hsub]
        rw [hsum_eq]
        have hgrp := sum_filter_card_parts_factorial_ratio_mul_le P₀ (K₀ + 1)
          (by positivity) hterm_non
        rw [hP₀_card] at hgrp
        have hK1_pow : ((K₀ + 1 : ℕ) : ℝ) ^ n ≤ Cρ * ρn := by
          have hle : ((K₀ + 1 : ℕ) : ℝ) ≤ (K₀ : ℝ) + 1 + ι := by push_cast; linarith
          exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hle n).trans h_rho_lower
        have hC_exp : C₂ ^ (K₀ + 1) / C₁ ^ K₀ / (K₀.factorial : ℝ) ≤ C₂ * Real.exp (C₂ / C₁) := by
          have hpow : C₂ ^ (K₀ + 1) / C₁ ^ K₀ / (K₀.factorial : ℝ) =
              C₂ * ((C₂ / C₁) ^ K₀ / (K₀.factorial : ℝ)) := by
            rw [pow_succ', div_pow]; ring
          rw [hpow]
          exact mul_le_mul_of_nonneg_left
            (pow_div_factorial_le_exp (div_nonneg hC₂.le hC₁.le) K₀) hC₂.le
        calc ∑ P ∈ S_all, ((P.parts.card.factorial : ℝ) / (P₀.parts.card.factorial : ℝ)) *
                (if P ∈ R_non then bsfUnnormWeight r f lam P / bsfUnnormWeight r f lam P₀
                  else 0)
            ≤ ((K₀ + 1 : ℕ) : ℝ) ^ n / (K₀.factorial : ℝ) *
                (2 * (C₂ ^ (K₀ + 1) / C₁ ^ K₀) * ((n : ℝ) * (ρn ^ 11)⁻¹)) := by
              simpa only [S_all, hP₀_card] using hgrp
          _ = 2 * (C₂ ^ (K₀ + 1) / C₁ ^ K₀ / (K₀.factorial : ℝ)) *
                (((K₀ + 1 : ℕ) : ℝ) ^ n * ((n : ℝ) * (ρn ^ 11)⁻¹)) := by ring
          _ ≤ 2 * (C₂ * Real.exp (C₂ / C₁)) * ((Cρ * ρn) * ((n : ℝ) * (ρn ^ 11)⁻¹)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hC_exp zero_le_two)
                (mul_le_mul_of_nonneg_right hK1_pow (by positivity))
                (by positivity) (by positivity)
          _ = 2 * C₂ * Real.exp (C₂ / C₁) * Cρ * (n : ℝ) * (ρn ^ 10)⁻¹ := by
              rw [← h_rho_inv_11]; ring
          _ ≤ 2 * C₂ * Real.exp (C₂ / C₁) * Cρ * (n : ℝ) * (Cρ ^ 10 * ((2 + ι)⁻¹ ^ 10) ^ n) :=
              mul_le_mul_of_nonneg_left h_rho_inv (by positivity)
          _ = 2 * C₂ * Real.exp (C₂ / C₁) * Cρ ^ 11 * (n : ℝ) * ((2 + ι)⁻¹ ^ 10) ^ n := by ring
      exact hpart.trans_le (add_le_add h_ref_bound h_non_bound)
    · have hflt : (Finset.Icc 1 n).filter (· = K₀ + 1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro K hK; exact fun h ↦ h_mem (h ▸ hK)
      rw [hflt, Finset.sum_empty]; positivity
  have hS3 : ∑ K ∈ (Finset.Icc 1 n).filter (K₀ + 2 ≤ ·), fK K ≤
      2 * Real.exp (C₂ / C₁) * (C₂ * A) ^ 2 * (n : ℝ) * (9 / 10 : ℝ) ^ n := by
    let M3 : ℝ := 2 * Real.exp (C₂ / C₁) * (C₂ * A) ^ 2 * (9 / 10 : ℝ) ^ n
    refine (sum_filter_Icc_le_mul n (K₀ + 2 ≤ ·) M3
      (by dsimp only [M3]; positivity) fun K hK ↦ ?_).trans_eq (by dsimp only [M3]; ring)
    have hKK₀_2 : K₀ + 2 ≤ K := (Finset.mem_filter.mp hK).2
    let d : ℕ := K - K₀
    have hd2 : 2 ≤ d := by omega
    have hKd : K = K₀ + d := by omega
    let R : ℝ := C₂ * A * ((((K₀ : ℝ) + 1 + ι) ^ (n : ℝ)) ^ (1 - η))⁻¹
    have hR_ge : C₂ * ((δ * lam) / γ) ≤ R := by
      dsimp only [R]
      calc C₂ * ((δ * lam) / γ)
          ≤ C₂ * (A * ((((K₀ : ℝ) + 1 + ι) ^ (n : ℝ)) ^ (1 - η))⁻¹) :=
            mul_le_mul_of_nonneg_left h_dlγ_pow hC₂.le
        _ = R := by ring
    have h_over := sum_filter_over_K₀_le hP₀_card hw_bnd (by omega : K₀ < K) hC₁ hC₂ hδ hlam hε hγ
      (by positivity) hR_ge hsmall
    have hK_rpow := add_le_rpow_of_two_le (K₀ := K₀) (d := d) (by omega) hd2 hι hη
    rw [← hKd] at hK_rpow
    have hpow_n : (K : ℝ) ^ n ≤
        (9 / 10 : ℝ) ^ n * ((3 / 4 : ℝ) ^ n) ^ (d - 2) *
          ((((K₀ : ℝ) + 1 + ι) ^ (n : ℝ)) ^ (1 - η)) ^ d := by
      have hB_pos : 0 < (K₀ : ℝ) + 1 + ι := by positivity
      have hpow_ex : (((K₀ : ℝ) + 1 + ι) ^ ((d : ℝ) * (1 - η))) ^ n =
          ((((K₀ : ℝ) + 1 + ι) ^ (n : ℝ)) ^ (1 - η)) ^ d := by
        have hnn1 : 0 ≤ ((K₀ : ℝ) + 1 + ι) ^ (n : ℝ) := Real.rpow_nonneg hB_pos.le _
        calc (((K₀ : ℝ) + 1 + ι) ^ ((d : ℝ) * (1 - η))) ^ n
            = (((K₀ : ℝ) + 1 + ι) ^ ((d : ℝ) * (1 - η))) ^ (n : ℝ) :=
                (Real.rpow_natCast _ _).symm
          _ = ((K₀ : ℝ) + 1 + ι) ^ ((d : ℝ) * (1 - η) * (n : ℝ)) :=
                (Real.rpow_mul hB_pos.le _ _).symm
          _ = ((K₀ : ℝ) + 1 + ι) ^ ((n : ℝ) * ((1 - η) * (d : ℝ))) := by congr 1; ring
          _ = (((K₀ : ℝ) + 1 + ι) ^ (n : ℝ)) ^ ((1 - η) * (d : ℝ)) :=
                Real.rpow_mul hB_pos.le _ _
          _ = ((((K₀ : ℝ) + 1 + ι) ^ (n : ℝ)) ^ (1 - η)) ^ (d : ℝ) :=
                Real.rpow_mul hnn1 _ _
          _ = ((((K₀ : ℝ) + 1 + ι) ^ (n : ℝ)) ^ (1 - η)) ^ d := Real.rpow_natCast _ _
      calc (K : ℝ) ^ n
          ≤ ((9 / 10 : ℝ) * (3 / 4 : ℝ) ^ (d - 2) *
              ((K₀ : ℝ) + 1 + ι) ^ ((d : ℝ) * (1 - η))) ^ n :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hK_rpow n
        _ = (9 / 10 : ℝ) ^ n * ((3 / 4 : ℝ) ^ n) ^ (d - 2) *
              (((K₀ : ℝ) + 1 + ι) ^ ((d : ℝ) * (1 - η))) ^ n := by
            rw [mul_pow, mul_pow, ← pow_mul, mul_comm (d - 2) n, pow_mul]
        _ = (9 / 10 : ℝ) ^ n * ((3 / 4 : ℝ) ^ n) ^ (d - 2) *
              ((((K₀ : ℝ) + 1 + ι) ^ (n : ℝ)) ^ (1 - η)) ^ d := by rw [hpow_ex]
    have hpow_cancel :
        ((((K₀ : ℝ) + 1 + ι) ^ (n : ℝ)) ^ (1 - η)) ^ d *
          (((((K₀ : ℝ) + 1 + ι) ^ (n : ℝ)) ^ (1 - η))⁻¹) ^ d = 1 := by
      rw [← mul_pow, mul_inv_cancel₀
        (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (by positivity) _) _).ne', one_pow]
    have hd_split : (C₂ * A) ^ d = (C₂ * A) ^ 2 * (C₂ * A) ^ (d - 2) := by
      rw [← pow_add, show 2 + (d - 2) = d by omega]
    calc fK K ≤ 2 * Real.exp (C₂ / C₁) * ((K : ℝ) ^ n * R ^ d) := h_over
      _ ≤ 2 * Real.exp (C₂ / C₁) *
            (((9 / 10 : ℝ) ^ n * ((3 / 4 : ℝ) ^ n) ^ (d - 2) *
                ((((K₀ : ℝ) + 1 + ι) ^ (n : ℝ)) ^ (1 - η)) ^ d) *
              ((C₂ * A) * ((((K₀ : ℝ) + 1 + ι) ^ (n : ℝ)) ^ (1 - η))⁻¹) ^ d) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hpow_n (pow_nonneg (by dsimp only [R]; positivity) d))
            (by positivity)
      _ = 2 * Real.exp (C₂ / C₁) *
            ((9 / 10 : ℝ) ^ n * (C₂ * A) ^ 2 * (C₂ * A * (3 / 4 : ℝ) ^ n) ^ (d - 2) *
              (((((K₀ : ℝ) + 1 + ι) ^ (n : ℝ)) ^ (1 - η)) ^ d *
                (((((K₀ : ℝ) + 1 + ι) ^ (n : ℝ)) ^ (1 - η))⁻¹) ^ d)) := by
          rw [mul_pow, hd_split, mul_pow]; ring
      _ = 2 * Real.exp (C₂ / C₁) *
            ((9 / 10 : ℝ) ^ n * (C₂ * A) ^ 2 * (C₂ * A * (3 / 4 : ℝ) ^ n) ^ (d - 2)) := by
          rw [hpow_cancel, mul_one]
      _ ≤ 2 * Real.exp (C₂ / C₁) * ((9 / 10 : ℝ) ^ n * (C₂ * A) ^ 2 * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) h_small_34) (by positivity))
            (by positivity)
      _ = M3 := by dsimp only [M3]; ring
  exact hsum_le.trans
    ((hsplit.symm ▸ (add_le_add (add_le_add (add_le_add hS1 hS2) hS_succ) hS3)).trans_eq (by ring))

section RefinedGaussianMain

variable {𝒴 : ℕ → Type*} [∀ n, MeasurableSpace (𝒴 n)]
  (μ : ∀ n, MeasureTheory.Measure (Fin n → 𝒴 n))
  [hProb : ∀ n, MeasureTheory.IsProbabilityMeasure (μ n)]
  (P₀ : ∀ n, Finpartition (Finset.univ : Finset (Fin n)))
  (r : ∀ n, 𝒴 n → ℝ) (d : ∀ n, 𝒴 n → 𝒴 n → ℝ) (δ lam ζ σ : ℕ → ℝ)
  (hAssump1 : SatisfiesAssump1 r δ) (hAssump2 : SatisfiesAssump2 (fun n ↦ (P₀ n).parts.card))
  (hpos : ∀ᶠ n in Filter.atTop, 0 < δ n ∧ 0 < lam n ∧ 0 < ζ n ∧ 0 < σ n)
  (hd_symm : ∀ n x y, d n x y = d n y x)
  (hr_meas : ∀ n, Measurable (r n)) (hd_meas : ∀ n, Measurable (Function.uncurry (d n)))
  (hρ : ∃ ι > 0, AsympLe (fun n ↦ (((P₀ n).parts.card : ℝ) + 1 + ι) ^ n)
    (fun n ↦ ζ n / (δ n * lam n)))
  (a' : ℕ → ℝ)
  (ha_large : ∀ᶠ n in Filter.atTop,
    2 ≤ (P₀ n).parts.card →
      12 * Real.log (ζ n / (δ n * lam n)) ≤ a' n / (2 * (σ n) ^ 2))
  (hpBetween : ∃ pBetween : ℕ → ℝ, (∀ n, 0 ≤ pBetween n) ∧
    LittleO pBetween (fun n ↦ 1 / (n : ℝ) ^ 2) ∧
    ∀ᶠ n in Filter.atTop, ∀ s t : Fin n, ¬ sameClusterPartition (P₀ n) s t →
      (μ n).real {y | d n (y s) (y t) ^ 2 < a' n} ≤ pBetween n)
  (hpWithin : ∀ η : ℝ, 0 < η → η ≤ 1 / 10 → ∃ pWithin : ℕ → ℝ, (∀ n, 0 ≤ pWithin n) ∧
    LittleO pWithin (fun n ↦ 1 / (n : ℝ) ^ 2) ∧
    ∀ᶠ n in Filter.atTop, ∀ s t : Fin n, sameClusterPartition (P₀ n) s t → s ≠ t →
      (μ n).real {y | 2 * η * (σ n) ^ 2 * Real.log (ζ n / (δ n * lam n)) <
        d n (y s) (y t) ^ 2} ≤ pWithin n)
include hProb hAssump1 hAssump2 hpos hd_symm hr_meas hd_meas hρ ha_large hpBetween hpWithin

/-- Refined-counting Gaussian-BSF clustering consistency in expectation: bypasses the `K ^ n`
union bound on `K = K₀ + 1` via exact refinement counting (`K₀ * 2 ^ n`) and non-refinement
intersection margins (`K* ≥ K + 1`), handling both bounded and diverging `K₀ n = o(√n)` under
`ρ n := ζ n / (δ n * lam n) ≾⁻¹ (K₀ n + 1 + ι) ^ (-n)`. -/
theorem clustering_consistency_gaussianBSF_exp :
    Filter.Tendsto (fun n ↦ ∫ y, bsfMisclusterProb (fun i ↦ r n (y i))
      (fun s t ↦ gaussianBSFKernel (ζ n) (σ n) (d n) (y s) (y t)) (lam n) (P₀ n) ∂(μ n))
      Filter.atTop (nhds 0) := by
  let K₀ : ℕ → ℕ := fun n ↦ (P₀ n).parts.card
  let ρ : ℕ → ℝ := fun n ↦ ζ n / (δ n * lam n)
  obtain ⟨C₁, hC₁, C₂, hC₂, hr_ev⟩ := (satisfiesAssump1_iff r δ).mp hAssump1
  obtain ⟨ι, hι, Cρ, hCρ, hρ_ev⟩ := hρ
  obtain ⟨η, hη_pos, hη_le, hι_exp⟩ := exists_eta_pos_le_one_tenth_of_pos hι
  let b' : ℕ → ℝ := fun n ↦ 2 * η * (σ n) ^ 2 * Real.log (ρ n)
  obtain ⟨pBetween, hpB_nn, hpB_o, hpB_ev⟩ := hpBetween
  obtain ⟨pWithin, hpW_nn, hpW_o, hpW_ev⟩ := hpWithin η hη_pos hη_le
  let A : ℝ := Cρ ^ (1 - η)
  have hA_pos : 0 < A := Real.rpow_pos_of_pos hCρ _
  let q₀ : ℝ := 2 / (2 + ι / 2)
  let q₁ : ℝ := (2 + ι)⁻¹ ^ 10
  have hq₀_nn : 0 ≤ q₀ := by dsimp only [q₀]; positivity
  have hq₀_lt1 : q₀ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hq_sqrt_nn : 0 ≤ Real.sqrt q₀ := Real.sqrt_nonneg _
  have hq_sqrt_lt1 : Real.sqrt q₀ < 1 := by
    rw [Real.sqrt_lt' zero_lt_one, one_pow]; exact hq₀_lt1
  have hq₁_nn : 0 ≤ q₁ := by dsimp only [q₁]; positivity
  have hq₁_lt1 : q₁ < 1 :=
    pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (by linarith)) (by norm_num)
  let U₁ : ℕ → ℝ := fun n ↦ (2 * C₂ ^ 2 * A / C₁) * q₀ ^ n
  let U₂ : ℕ → ℝ := fun n ↦ 2 * Real.exp (C₂ / C₁) * (C₂ * A) ^ 2 * (n : ℝ) * (9 / 10 : ℝ) ^ n
  let U₃ : ℕ → ℝ := fun n ↦ 2 * Real.exp (max C₂ 1 / C₁) * Cρ ^ 11 * (n : ℝ) ^ 2 * q₁ ^ n
  let U₄ : ℕ → ℝ := fun n ↦ 2 * Real.exp (C₂ / C₁) * Cρ ^ 11 * (n : ℝ) * q₁ ^ n
  let U₅ : ℕ → ℝ := fun n ↦ 4 * C₂ * A * (n : ℝ) ^ 2 * (Real.sqrt q₀) ^ n
  let U₆ : ℕ → ℝ := fun n ↦ 2 * C₂ * Real.exp (C₂ / C₁) * Cρ ^ 11 * (n : ℝ) * q₁ ^ n
  let U : ℕ → ℝ := fun n ↦ U₁ n + U₂ n + U₃ n + U₄ n + U₅ n + U₆ n
  have hU_nn : ∀ n, 0 ≤ U n := fun n ↦ by
    dsimp only [U, U₁, U₂, U₃, U₄, U₅, U₆]; positivity
  have hU_lim : Tendsto U atTop (nhds 0) := by
    have ht1 : Tendsto U₁ atTop (nhds 0) := by
      simpa only [U₁, pow_zero, one_mul, mul_zero] using
        (tendsto_pow_mul_geom 0 hq₀_nn hq₀_lt1).const_mul (2 * C₂ ^ 2 * A / C₁)
    have ht2 : Tendsto U₂ atTop (nhds 0) := by
      simpa only [pow_one, mul_zero] using
        ((tendsto_pow_mul_geom 1 (by norm_num) (by norm_num : (9 / 10 : ℝ) < 1)).const_mul
          (2 * Real.exp (C₂ / C₁) * (C₂ * A) ^ 2)).congr fun n ↦ by dsimp only [U₂]; ring
    have ht3 : Tendsto U₃ atTop (nhds 0) := by
      simpa only [mul_zero] using
        ((tendsto_pow_mul_geom 2 hq₁_nn hq₁_lt1).const_mul
          (2 * Real.exp (max C₂ 1 / C₁) * Cρ ^ 11)).congr fun n ↦ by dsimp only [U₃]; ring
    have ht4 : Tendsto U₄ atTop (nhds 0) := by
      simpa only [pow_one, mul_zero] using
        ((tendsto_pow_mul_geom 1 hq₁_nn hq₁_lt1).const_mul
          (2 * Real.exp (C₂ / C₁) * Cρ ^ 11)).congr fun n ↦ by dsimp only [U₄]; ring
    have ht5 : Tendsto U₅ atTop (nhds 0) := by
      simpa only [mul_zero] using
        ((tendsto_pow_mul_geom 2 hq_sqrt_nn hq_sqrt_lt1).const_mul
          (4 * C₂ * A)).congr fun n ↦ by dsimp only [U₅]; ring
    have ht6 : Tendsto U₆ atTop (nhds 0) := by
      simpa only [pow_one, mul_zero] using
        ((tendsto_pow_mul_geom 1 hq₁_nn hq₁_lt1).const_mul
          (2 * C₂ * Real.exp (C₂ / C₁) * Cρ ^ 11)).congr fun n ↦ by dsimp only [U₆]; ring
    simpa only [U, add_zero] using ((((ht1.add ht2).add ht3).add ht4).add ht5).add ht6
  have hev_rho_ge1 : ∀ᶠ n in atTop, 1 ≤ ρ n := by
    have hev := eventually_mul_pow_geom_lt 0 (c := Cρ) (q := (2 + ι)⁻¹) (M := 1)
      (by positivity) (inv_lt_one_of_one_lt₀ (by linarith)) zero_lt_one
    filter_upwards [eventually_ge_atTop 1, hρ_ev, hev] with n hn hρn hlt
    have hK₀1 : 1 ≤ K₀ n :=
      Finset.card_pos.mpr ⟨(P₀ n).part ⟨0, by omega⟩, (P₀ n).part_mem.mpr (Finset.mem_univ _)⟩
    have h2_le : (2 + ι) ^ n ≤ Cρ * ρ n :=
      (pow_le_pow_left₀ (by positivity)
        (by have : (1 : ℝ) ≤ (K₀ n : ℝ) := Nat.one_le_cast.mpr hK₀1; linarith) n).trans hρn
    have hinv_le : Cρ ≤ (2 + ι) ^ n := by
      simp only [pow_zero, one_mul, inv_pow] at hlt
      rw [← div_eq_mul_inv, div_lt_one (pow_pos (by linarith) n)] at hlt
      exact hlt.le
    nlinarith [hinv_le.trans h2_le]
  have hev_sq : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ 2 * (ρ n ^ 11)⁻¹ ≤ min 1 (Real.log 2) := by
    let q11 : ℝ := (2 + ι)⁻¹ ^ 11
    have hq11_lt1 : q11 < 1 :=
      pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (by linarith)) (by norm_num)
    have hev := eventually_mul_pow_geom_lt 2 (c := Cρ ^ 11) (q := q11)
      (M := min 1 (Real.log 2)) (by positivity) hq11_lt1
      (lt_min zero_lt_one (Real.log_pos one_lt_two))
    filter_upwards [eventually_ge_atTop 1, hρ_ev, hev_rho_ge1, hev] with n hn hρn hρ1 hlt
    have hK₀1 : 1 ≤ K₀ n :=
      Finset.card_pos.mpr ⟨(P₀ n).part ⟨0, by omega⟩, (P₀ n).part_mem.mpr (Finset.mem_univ _)⟩
    have h2_le : (2 + ι) ^ n ≤ Cρ * ρ n :=
      (pow_le_pow_left₀ (by positivity)
        (by have : (1 : ℝ) ≤ (K₀ n : ℝ) := Nat.one_le_cast.mpr hK₀1; linarith) n).trans hρn
    have hinv : (ρ n ^ 11)⁻¹ ≤ Cρ ^ 11 * q11 ^ n := by
      have hpos1 : 0 < (2 + ι) ^ (11 * n) := pow_pos (by linarith) _
      have hpos2 : 0 < ρ n ^ 11 := pow_pos (by linarith) _
      have hpow11 : (2 + ι) ^ (11 * n) ≤ Cρ ^ 11 * ρ n ^ 11 := by
        rw [mul_comm 11 n, pow_mul, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) h2_le 11
      have h1 : (ρ n ^ 11)⁻¹ ≤ Cρ ^ 11 * ((2 + ι) ^ (11 * n))⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hpos1, inv_mul_le_iff₀ hpos2]
        exact hpow11.trans_eq (mul_comm _ _)
      refine h1.trans_eq ?_
      dsimp only [q11]; rw [← pow_mul, inv_pow]
    calc (n : ℝ) ^ 2 * (ρ n ^ 11)⁻¹
        ≤ (n : ℝ) ^ 2 * (Cρ ^ 11 * q11 ^ n) :=
          mul_le_mul_of_nonneg_left hinv (sq_nonneg _)
      _ = Cρ ^ 11 * ((n : ℝ) ^ 2 * q11 ^ n) := by ring
      _ ≤ min 1 (Real.log 2) := hlt.le
  have hev_34 : ∀ᶠ n in atTop, C₂ * A * (3 / 4 : ℝ) ^ n ≤ 1 :=
    (eventually_mul_pow_geom_lt 0 (c := C₂ * A) (q := 3 / 4) (M := 1)
      (by norm_num) (by norm_num) zero_lt_one).mono fun _ h ↦ by
      simpa only [pow_zero, one_mul] using h.le
  have hev_MC : ∀ᶠ n in atTop,
      (max (C₂ / C₁) 1) ^ (K₀ n) * q₀ ^ n ≤ (Real.sqrt q₀) ^ n := by
    let M_C : ℝ := max (C₂ / C₁) 1
    have hM_C : 1 ≤ M_C := le_max_right _ _
    have hq₀_pos : 0 < q₀ := by dsimp only [q₀]; positivity
    have hlog_neg : Real.log q₀ < 0 := Real.log_neg hq₀_pos hq₀_lt1
    have hK₀_n : LittleO (fun n ↦ (K₀ n : ℝ)) (fun n : ℕ ↦ (n : ℝ)) := by
      have hsq_le : ∀ᶠ n : ℕ in atTop, Real.sqrt (n : ℝ) ≤ (n : ℝ) :=
        (eventually_ge_atTop 1).mono fun n hn ↦ by
          have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
          exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
      exact ((satisfiesAssump2_iff K₀).mp hAssump2).trans_asympLe
        (AsympLe.of_eventually_le hsq_le)
        ((eventually_ge_atTop 1).mono fun _ hn ↦ Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
        ((eventually_ge_atTop 1).mono fun _ hn ↦ Nat.cast_pos.mpr hn)
    have hev_K₀ : ∀ᶠ n in atTop,
        (K₀ n : ℝ) * Real.log M_C ≤ (-Real.log q₀ / 2) * (n : ℝ) := by
      by_cases hlog0 : Real.log M_C = 0
      · filter_upwards with n
        rw [hlog0, mul_zero]; exact mul_nonneg (by linarith) (Nat.cast_nonneg n)
      · have hlog_pos : 0 < Real.log M_C :=
          lt_of_le_of_ne (Real.log_nonneg hM_C) (Ne.symm hlog0)
        have hev := hK₀_n.eventually_le
          ((eventually_ge_atTop 1).mono fun _ hn ↦ Nat.cast_pos.mpr hn)
          (ε := (-Real.log q₀ / 2) / Real.log M_C) (div_pos (by linarith) hlog_pos)
        filter_upwards [hev] with n hn
        calc (K₀ n : ℝ) * Real.log M_C
            ≤ ((-Real.log q₀ / 2) / Real.log M_C * (n : ℝ)) * Real.log M_C :=
              mul_le_mul_of_nonneg_right hn hlog_pos.le
          _ = (-Real.log q₀ / 2) * (n : ℝ) := by field_simp [hlog_pos.ne']
    filter_upwards [hev_K₀] with n hn
    have hsqrt_eq : (Real.sqrt q₀) ^ n = Real.exp ((n : ℝ) * Real.log q₀ / 2) := by
      rw [← Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_mul hq₀_pos.le,
        Real.rpow_def_of_pos hq₀_pos]
      congr 1; ring
    have hpow_eq : M_C ^ (K₀ n) * q₀ ^ n =
        Real.exp ((K₀ n : ℝ) * Real.log M_C + (n : ℝ) * Real.log q₀) := by
      rw [← Real.rpow_natCast M_C (K₀ n), Real.rpow_def_of_pos (by positivity),
        ← Real.rpow_natCast q₀ n, Real.rpow_def_of_pos hq₀_pos, ← Real.exp_add]
      congr 1; ring
    rw [hpow_eq, hsqrt_eq]
    exact Real.exp_le_exp.mpr (by linarith)
  have hlim_tot : Tendsto
      (fun n : ℕ ↦ 1 * ((n : ℝ) ^ 2 * pBetween n + (n : ℝ) ^ 2 * pWithin n) + U n)
      atTop (nhds 0) := by
    simpa only [one_mul, add_zero] using
      (((tendsto_sq_mul_of_littleO_inv_sq hpB_o).add
        (tendsto_sq_mul_of_littleO_inv_sq hpW_o)).const_mul 1).add hU_lim
  refine squeeze_zero' ?_ ?_ hlim_tot
  · filter_upwards [eventually_ge_atTop 1, hpos, hr_ev] with n hn ⟨hδ, hlam, hζ, hσ⟩ hr
    have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact integral_nonneg fun y ↦
      (bsf_comp_mem_Icc hC₁ hδ hlam (fun x ↦ (hr x).1)
        (fun x₁ x₂ ↦ gaussianBSFKernel_symm (ζ n) (σ n) (hd_symm n) x₁ x₂)
        (fun x₁ x₂ ↦ (gaussianBSFKernel_pos hζ (σ n) (d n) x₁ x₂).le) (P₀ n) y).1
  · filter_upwards [eventually_ge_atTop 1, hpos, hr_ev, hρ_ev, ha_large, hpB_ev, hpW_ev,
      hev_rho_ge1, hev_sq, hev_34, hev_MC] with
      n hn ⟨hδ, hlam, hζ, hσ⟩ hr hρn ha_l hBn hWn hρ1 hsq h34 hMC
    have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    let D := pairwiseDistanceEvent (P₀ n) (d n) (a' n) (b' n)
    have hD_meas : MeasurableSet D :=
      measurableSet_pairwiseDistanceEvent (P₀ n) (hd_meas n) (a' n) (b' n)
    have hF_meas := bsf_comp_measurable (hr_meas n)
      (measurable_uncurry_gaussianBSFKernel (ζ n) (σ n) (hd_meas n)) (lam n) (P₀ n)
    have hb := fun y ↦ bsf_comp_mem_Icc hC₁ hδ hlam (fun x ↦ (hr x).1)
      (fun x₁ x₂ ↦ gaussianBSFKernel_symm (ζ n) (σ n) (hd_symm n) x₁ x₂)
      (fun x₁ x₂ ↦ (gaussianBSFKernel_pos hζ (σ n) (d n) x₁ x₂).le) (P₀ n) y
    have hcompl : (μ n).real Dᶜ ≤ (n : ℝ) ^ 2 * pBetween n + (n : ℝ) ^ 2 * pWithin n := by
      simpa only [Fintype.card_fin] using
        measureReal_compl_pairwiseDistanceEvent_le (P₀ n) (d n) (hpB_nn n) (hpW_nn n) hBn hWn
    have hint := integral_le_mul_measureReal_compl_add (P := μ n) hD_meas
      hF_meas.aestronglyMeasurable (hU_nn n) (fun y ↦ (hb y).1) (fun y ↦ (hb y).2) ?_
    · linarith [hint, hcompl]
    intro y hy
    obtain ⟨hy_b, hy_w⟩ := (mem_pairwiseDistanceEvent_iff).mp hy
    let f : Fin n → Fin n → ℝ := fun s t ↦ gaussianBSFKernel (ζ n) (σ n) (d n) (y s) (y t)
    have hdl : 0 < δ n * lam n := mul_pos hδ hlam
    have hρ_pos : 0 < ρ n := by linarith
    let γ : ℝ := ζ n * (ρ n) ^ (-η)
    have hγ_pos : 0 < γ := mul_pos hζ (Real.rpow_pos_of_pos hρ_pos _)
    have h_within : ∀ s t : Fin n, sameClusterPartition (P₀ n) s t → s ≠ t → γ ≤ f s t :=
      fun s t hsc hne ↦ by
        have hd_le : d n (y s) (y t) ^ 2 ≤ b' n := hy_w s t hsc hne
        have h2σ : 0 < 2 * (σ n) ^ 2 := by positivity
        have hexp_le : -η * Real.log (ρ n) ≤ -(d n (y s) (y t) ^ 2) / (2 * (σ n) ^ 2) := by
          rw [le_div_iff₀ h2σ]
          dsimp only [b'] at hd_le; linarith
        have hγ_eq : γ = ζ n * Real.exp (-η * Real.log (ρ n)) := by
          dsimp only [γ]; rw [Real.rpow_def_of_pos hρ_pos]; ring_nf
        rw [hγ_eq]
        dsimp only [f]; rw [gaussianBSFKernel_apply]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hζ.le
    have h_dlγ_pow : (δ n * lam n) / γ ≤
        A * ((((K₀ n : ℝ) + 1 + ι) ^ (n : ℝ)) ^ (1 - η))⁻¹ := by
      have hdlγ_eq : (δ n * lam n) / γ = ((ρ n) ^ (1 - η))⁻¹ := by
        have hζ_eq : ζ n = (δ n * lam n) * ρ n := by dsimp only [ρ]; field_simp [hdl.ne']
        have hrpow_eq : ρ n * (ρ n) ^ (-η) = (ρ n) ^ (1 - η) := by
          calc ρ n * (ρ n) ^ (-η) = (ρ n) ^ (1 : ℝ) * (ρ n) ^ (-η) := by rw [Real.rpow_one]
            _ = (ρ n) ^ (1 + -η) := (Real.rpow_add hρ_pos 1 (-η)).symm
            _ = (ρ n) ^ (1 - η) := by rw [sub_eq_add_neg]
        dsimp only [γ]; rw [hζ_eq, mul_assoc, hrpow_eq]
        field_simp [hdl.ne']
      have hbase_rpow : (((K₀ n : ℝ) + 1 + ι) ^ (n : ℝ)) ^ (1 - η) ≤ A * (ρ n) ^ (1 - η) := by
        have hρn' : ((K₀ n : ℝ) + 1 + ι) ^ (n : ℝ) ≤ Cρ * ρ n := by
          simpa only [Real.rpow_natCast] using hρn
        have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hρn'
          (by linarith : 0 ≤ 1 - η)
        rwa [Real.mul_rpow hCρ.le hρ_pos.le] at h1
      have hpos_lhs : 0 < (((K₀ n : ℝ) + 1 + ι) ^ (n : ℝ)) ^ (1 - η) :=
        Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (by positivity) _) _
      have hpos_rhs : 0 < (ρ n) ^ (1 - η) := Real.rpow_pos_of_pos hρ_pos _
      rw [hdlγ_eq]
      calc ((ρ n) ^ (1 - η))⁻¹
          = A * (A * (ρ n) ^ (1 - η))⁻¹ := by field_simp [hA_pos.ne', hpos_rhs.ne']
        _ ≤ A * ((((K₀ n : ℝ) + 1 + ι) ^ (n : ℝ)) ^ (1 - η))⁻¹ :=
              mul_le_mul_of_nonneg_left (inv_anti₀ hpos_lhs hbase_rpow) hA_pos.le
    have h_dlγ_2 : (δ n * lam n) / γ ≤ A * (2 + ι / 2)⁻¹ ^ n := by
      have hK₀1 : 1 ≤ K₀ n :=
        Finset.card_pos.mpr ⟨(P₀ n).part ⟨0, by omega⟩, (P₀ n).part_mem.mpr (Finset.mem_univ _)⟩
      have hbase_le : (2 + ι / 2) ^ n ≤ (((K₀ n : ℝ) + 1 + ι) ^ (n : ℝ)) ^ (1 - η) := by
        have h1 : (2 + ι / 2 : ℝ) ≤ ((K₀ n : ℝ) + 1 + ι) ^ (1 - η) :=
          hι_exp.trans (Real.rpow_le_rpow (by linarith)
            (by have : (1 : ℝ) ≤ (K₀ n : ℝ) := Nat.one_le_cast.mpr hK₀1; linarith)
            (by linarith))
        have hB_pos : 0 < (K₀ n : ℝ) + 1 + ι := by positivity
        calc (2 + ι / 2) ^ n
            ≤ (((K₀ n : ℝ) + 1 + ι) ^ (1 - η)) ^ n := pow_le_pow_left₀ (by linarith) h1 n
          _ = (((K₀ n : ℝ) + 1 + ι) ^ (1 - η)) ^ (n : ℝ) := (Real.rpow_natCast _ _).symm
          _ = ((K₀ n : ℝ) + 1 + ι) ^ ((1 - η) * (n : ℝ)) :=
              (Real.rpow_mul hB_pos.le _ _).symm
          _ = ((K₀ n : ℝ) + 1 + ι) ^ ((n : ℝ) * (1 - η)) := by congr 1; ring
          _ = (((K₀ n : ℝ) + 1 + ι) ^ (n : ℝ)) ^ (1 - η) := Real.rpow_mul hB_pos.le _ _
      refine h_dlγ_pow.trans (mul_le_mul_of_nonneg_left ?_ hA_pos.le)
      rw [inv_pow]
      exact inv_anti₀ (pow_pos (by linarith) n) hbase_le
    have hP₀_pos : 1 ≤ K₀ n :=
      Finset.card_pos.mpr ⟨(P₀ n).part ⟨0, by omega⟩, (P₀ n).part_mem.mpr (Finset.mem_univ _)⟩
    rcases eq_or_lt_of_le hP₀_pos with hK₀1 | hK₀gt1
    · have h_dlγ_2p : (δ n * lam n) / γ ≤ A * (2 + ι / 2)⁻¹ ^ n := h_dlγ_2
      have h_dlγ_p : (δ n * lam n) / γ ≤ A * (((2 + ι) ^ (n : ℝ)) ^ (1 - η))⁻¹ := by
        have h1 : (K₀ n : ℝ) + 1 + ι = 2 + ι := by rw [← hK₀1]; norm_num
        rwa [h1] at h_dlγ_pow
      have hsc_all : ∀ s t : Fin n, sameClusterPartition (P₀ n) s t := fun s t ↦ by
        rw [sameClusterPartition_iff]
        obtain ⟨B, hB⟩ := Finset.card_eq_one.mp hK₀1.symm
        exact (Finset.mem_singleton.mp (hB ▸ (P₀ n).part_mem.mpr (Finset.mem_univ s))).trans
          (Finset.mem_singleton.mp (hB ▸ (P₀ n).part_mem.mpr (Finset.mem_univ t))).symm
      have hsingle := single_cluster_refined_bound hn hC₁ hC₂ hδ hlam hγ_pos hA_pos hι
        hη_pos hη_le h_dlγ_2p h_dlγ_p h34 hK₀1.symm (fun i ↦ hr (y i))
        (fun s t ↦ gaussianBSFKernel_symm (ζ n) (σ n) (hd_symm n) (y s) (y t))
        (fun s t _ ↦ (gaussianBSFKernel_pos hζ (σ n) (d n) (y s) (y t)).le)
        (fun s t hne ↦ h_within s t (hsc_all s t) hne)
      have hrest : 0 ≤ U₃ n + U₄ n + U₅ n + U₆ n := by
        dsimp only [U₃, U₄, U₅, U₆]; positivity
      dsimp only [U, U₁, U₂, q₀]; linarith
    · have hK₀2 : 2 ≤ K₀ n := by omega
      let ε : ℝ := ζ n * Real.exp (-a' n / (2 * (σ n) ^ 2))
      have hε_pos : 0 < ε := mul_pos hζ (Real.exp_pos _)
      have h_between : ∀ s t : Fin n, ¬ sameClusterPartition (P₀ n) s t → f s t ≤ ε :=
        fun s t hnot ↦ by
          have hd_ge := hy_b s t hnot
          have hexp : -(d n (y s) (y t) ^ 2) / (2 * (σ n) ^ 2) ≤ -a' n / (2 * (σ n) ^ 2) :=
            div_le_div_of_nonneg_right (neg_le_neg hd_ge) (by positivity)
          dsimp only [f, ε]; rw [gaussianBSFKernel_apply]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hζ.le
      have hexp_a' : Real.exp (-a' n / (2 * (σ n) ^ 2)) ≤ (ρ n ^ 12)⁻¹ := by
        have h12 : 12 * Real.log (ρ n) ≤ a' n / (2 * (σ n) ^ 2) := ha_l hK₀2
        have hexp_12 : -a' n / (2 * (σ n) ^ 2) ≤ -(12 * Real.log (ρ n)) := by
          rw [neg_div]; linarith
        refine (Real.exp_le_exp.mpr hexp_12).trans_eq ?_
        rw [show (12 : ℝ) * Real.log (ρ n) = ((12 : ℕ) : ℝ) * Real.log (ρ n) by norm_num,
          Real.exp_neg, Real.exp_nat_mul, Real.exp_log hρ_pos]
      have h_eps_dl : ε / (δ n * lam n) ≤ (ρ n ^ 11)⁻¹ := by
        have hζ_eq : ζ n / (δ n * lam n) = ρ n := rfl
        have hmul : ρ n * (ρ n ^ 12)⁻¹ = (ρ n ^ 11)⁻¹ := by
          rw [show ρ n ^ 12 = ρ n * ρ n ^ 11 by rw [← pow_succ'], mul_inv, ← mul_assoc,
            mul_inv_cancel₀ hρ_pos.ne', one_mul]
        calc ε / (δ n * lam n) = ρ n * Real.exp (-a' n / (2 * (σ n) ^ 2)) := by
              dsimp only [ε]; rw [mul_div_right_comm, hζ_eq]
          _ ≤ ρ n * (ρ n ^ 12)⁻¹ := mul_le_mul_of_nonneg_left hexp_a' hρ_pos.le
          _ = (ρ n ^ 11)⁻¹ := hmul
      have h_eps_γ : ε / γ ≤ (ρ n ^ 11)⁻¹ := by
        have hρ_η : (ρ n) ^ η ≤ ρ n := by
          conv_rhs => rw [← Real.rpow_one (ρ n)]
          exact Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith)
        have hmul : ρ n * (ρ n ^ 12)⁻¹ = (ρ n ^ 11)⁻¹ := by
          rw [show ρ n ^ 12 = ρ n * ρ n ^ 11 by rw [← pow_succ'], mul_inv, ← mul_assoc,
            mul_inv_cancel₀ hρ_pos.ne', one_mul]
        calc ε / γ = (ρ n) ^ η * Real.exp (-a' n / (2 * (σ n) ^ 2)) := by
              dsimp only [ε, γ]
              rw [mul_div_mul_left _ _ hζ.ne', div_eq_mul_inv, ← Real.rpow_neg hρ_pos.le,
                neg_neg, mul_comm]
          _ ≤ ρ n * (ρ n ^ 12)⁻¹ := mul_le_mul hρ_η hexp_a' (Real.exp_pos _).le hρ_pos.le
          _ = (ρ n ^ 11)⁻¹ := hmul
      have h_dlγ_le1 : (δ n * lam n) / γ ≤ 1 := by
        have hζ_eq : ζ n = (δ n * lam n) * ρ n := by dsimp only [ρ]; field_simp [hdl.ne']
        have hrpow_eq : ρ n * (ρ n) ^ (-η) = (ρ n) ^ (1 - η) := by
          calc ρ n * (ρ n) ^ (-η) = (ρ n) ^ (1 : ℝ) * (ρ n) ^ (-η) := by rw [Real.rpow_one]
            _ = (ρ n) ^ (1 + -η) := (Real.rpow_add hρ_pos 1 (-η)).symm
            _ = (ρ n) ^ (1 - η) := by rw [sub_eq_add_neg]
        dsimp only [γ]; rw [hζ_eq, mul_assoc, hrpow_eq]
        rw [show (δ n * lam n) / ((δ n * lam n) * (ρ n) ^ (1 - η)) =
          ((ρ n) ^ (1 - η))⁻¹ by field_simp [hdl.ne']]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow hρ1 (by linarith))
      have h_rho_inv : (ρ n ^ 10)⁻¹ ≤ Cρ ^ 10 * q₁ ^ n := by
        have hK₀1 : 1 ≤ K₀ n := by omega
        have hpos1 : 0 < (2 + ι) ^ (10 * n) := pow_pos (by linarith) _
        have hpos2 : 0 < ρ n ^ 10 := pow_pos hρ_pos _
        have h2_le : (2 + ι) ^ n ≤ Cρ * ρ n :=
          (pow_le_pow_left₀ (by positivity)
            (by have : (1 : ℝ) ≤ (K₀ n : ℝ) := Nat.one_le_cast.mpr hK₀1; linarith) n).trans hρn
        have hpow10 : (2 + ι) ^ (10 * n) ≤ Cρ ^ 10 * ρ n ^ 10 := by
          rw [mul_comm 10 n, pow_mul, ← mul_pow]
          exact pow_le_pow_left₀ (by positivity) h2_le 10
        have h1 : (ρ n ^ 10)⁻¹ ≤ Cρ ^ 10 * ((2 + ι) ^ (10 * n))⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ hpos1, inv_mul_le_iff₀ hpos2]
          exact hpow10.trans_eq (mul_comm _ _)
        refine h1.trans_eq ?_
        dsimp only [q₁]; rw [← pow_mul, inv_pow]
      have hmult := multi_cluster_refined_bound hn hK₀2 hC₁ hC₂ hδ hlam hε_pos hγ_pos
        hA_pos hCρ hρ1 hι hη_le h_dlγ_pow h_dlγ_2 h_dlγ_le1 h_eps_dl h_eps_γ hρn h_rho_inv
        hsq hMC h34 (P₀ := P₀ n) rfl (fun i ↦ hr (y i))
        (fun s t ↦ gaussianBSFKernel_symm (ζ n) (σ n) (hd_symm n) (y s) (y t))
        (fun s t _ ↦ (gaussianBSFKernel_pos hζ (σ n) (d n) (y s) (y t)).le)
        h_between h_within
      have hU₁_nn : 0 ≤ U₁ n := by dsimp only [U₁]; positivity
      dsimp only [U, U₁, U₂, U₃, U₄, U₅, U₆, q₀, q₁]; linarith

/-- In-probability formulation of `clustering_consistency_gaussianBSF_exp`
(`IsClusteringConsistent`). -/
theorem isClusteringConsistent_gaussianBSF_exp :
    IsClusteringConsistent μ (fun n y ↦ bsfMisclusterProb (fun i ↦ r n (y i))
      (fun s t ↦ gaussianBSFKernel (ζ n) (σ n) (d n) (y s) (y t)) (lam n) (P₀ n)) := by
  obtain ⟨C₁, hC₁, _, _, hr_ev⟩ := (satisfiesAssump1_iff r δ).mp hAssump1
  refine isClusteringConsistent_of_expectation_tendsto_zero μ _
    (fun n ↦ bsf_comp_measurable (hr_meas n)
      (measurable_uncurry_gaussianBSFKernel (ζ n) (σ n) (hd_meas n)) (lam n) (P₀ n)) ?_
    (clustering_consistency_gaussianBSF_exp μ P₀ r d δ lam ζ σ hAssump1 hAssump2 hpos hd_symm
      hr_meas hd_meas hρ a' ha_large hpBetween hpWithin)
  filter_upwards [eventually_ge_atTop 1, hpos, hr_ev] with n hn ⟨hδ, hlam, hζ, _⟩ hr y
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact bsf_comp_mem_Icc hC₁ hδ hlam (fun x ↦ (hr x).1)
    (fun x₁ x₂ ↦ gaussianBSFKernel_symm (ζ n) (σ n) (hd_symm n) x₁ x₂)
    (fun x₁ x₂ ↦ (gaussianBSFKernel_pos hζ (σ n) (d n) x₁ x₂).le) (P₀ n) y

end RefinedGaussianMain

end RefinedCountGaussianMain

end Papers.arxiv_2409_19129
