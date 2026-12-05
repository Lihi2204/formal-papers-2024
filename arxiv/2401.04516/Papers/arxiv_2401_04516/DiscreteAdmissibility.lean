module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davor Dragičević,
   "Hyers-Ulam stability for finite-dimensional nonautonomous dynamics",
   arXiv:2401.04516 (v1), https://arxiv.org/abs/2401.04516. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2401_04516.DiscreteDefs

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Discrete-Time Half-Line Admissibility and Green Operator Helpers

This module proves unique bounded inhomogeneous solvability on the discrete half-lines
$\mathbb{Z}^+$ and $\mathbb{Z}^-$ under Hyers–Ulam stability, together with exponential-decay,
bounded-projection, and closed-graph Green operator tools used to construct half-line exponential
dichotomies.

## Main declarations

- **Half-line inhomogeneous unique solvability**:
  `existsUnique_bounded_inhomogeneous_Ici_of_isCompl`,
  `existsUnique_bounded_inhomogeneous_Iic_of_isCompl`.
- **Decay, projection, and closed-graph Green operator helpers**:
  `bdd_of_support_Icc`, `singleNat`, `singleNat_def`, `singleNat_apply`, `norm_singleNat_le`,
  `exp_decay_of_green_partial`, `exp_decay_of_green_partial_plus_one`, `submoduleProjCLM`,
  `submoduleProjCLM_def`, `submoduleProjCLM_apply`, `range_submoduleProjCLM`,
  `ker_submoduleProjCLM`, `isIdempotentElem_submoduleProjCLM`, `submoduleProjCLM_comm_of_invariant`,
  `isKerIsomorphism_of_ker_equiv`, `greenOpOfUnique`, `greenOpOfUnique_eq`.

## Source correspondence

Corresponds to Section 2 (`\label{L3}`, the unlabelled backward half-line lemma on $\mathbb{Z}^-$,
and the discrete admissibility/Green operator machinery) of Davor Dragičević,
*Hyers-Ulam stability for finite-dimensional nonautonomous dynamics* (`arXiv:2401.04516v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_04516

open Dynamics Filter Set Topology
open scoped BoundedContinuousFunction

/-! ### 1. Unique bounded inhomogeneous solutions on $\mathbb{Z}^+$ and $\mathbb{Z}^-$ -/

section HalfLineSolvability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- In a finite-dimensional real normed space, if `x_{n+1} = A_n x_n` is Hyers–Ulam stable and
`Z` complements `discreteStableSubspace A`, then for every sequence `w : ℤ → E` bounded on `Ici 0`,
there exists a unique sequence `x : ℤ → E` vanishing on `Iio 0`, starting with `x 0 ∈ Z`,
bounded on `Ici 0`, and solving `x (n + 1) = A n (x n) + w n` for all `n ≥ 0`. -/
theorem existsUnique_bounded_inhomogeneous_Ici_of_isCompl {A : ℤ → E →L[ℝ] E}
    (hHU : IsDiscreteHyersUlamStable A) {Z : Submodule ℝ E}
    (hcompl : IsCompl (discreteStableSubspace A) Z) (w : ℤ → E)
    (hw : ∃ M : ℝ, ∀ n : ℤ, 0 ≤ n → ‖w n‖ ≤ M) :
    ∃! x : ℤ → E, (∀ n : ℤ, n < 0 → x n = 0) ∧ x 0 ∈ Z ∧
      (∃ C : ℝ, ∀ n : ℤ, 0 ≤ n → ‖x n‖ ≤ C) ∧
      ∀ n : ℤ, 0 ≤ n → x (n + 1) = A n (x n) + w n := by
  rcases hHU with ⟨L, hL⟩
  rcases hw with ⟨M, hM⟩
  let M' : ℝ := max M 0
  let w' : ℤ → E := fun n ↦ if 0 ≤ n then w n else 0
  obtain ⟨z, hz_step, hz_bd⟩ := exists_bounded_inhomogeneous_of_hyersUlam hL
    (w := w') (M := M') (le_max_right M 0) fun n ↦ by
      by_cases hn : 0 ≤ n
      · simp only [w', hn, ↓reduceIte]; exact (hM n hn).trans (le_max_left M 0)
      · simp only [w', hn, ↓reduceIte, norm_zero]; exact le_max_right M 0
  obtain ⟨v₁, hv₁, v₂, hv₂, hv12⟩ :=
    Submodule.mem_sup.mp (hcompl.sup_eq_top ▸ Submodule.mem_top : z 0 ∈ _ ⊔ _)
  rcases mem_discreteStableSubspace_iff.mp hv₁ with ⟨C₁, hC₁⟩
  let x : ℤ → E := fun n ↦ if 0 ≤ n then z n - discreteCocycle A n 0 v₁ else 0
  have hx0_Z : x 0 ∈ Z := by
    simp only [x, le_refl, ↓reduceIte, discreteCocycle_self, ContinuousLinearMap.id_apply, ← hv12]
    simpa using hv₂
  have hx_bd : ∀ n : ℤ, 0 ≤ n → ‖x n‖ ≤ L * M' + C₁ := fun n hn ↦ by
    simp only [x, hn, ↓reduceIte]; exact (norm_sub_le _ _).trans (add_le_add (hz_bd n) (hC₁ n hn))
  have hx_step : ∀ n : ℤ, 0 ≤ n → x (n + 1) = A n (x n) + w n := fun n hn ↦ by
    simp only [x, hn, show 0 ≤ n + 1 by omega, ↓reduceIte, discreteCocycle_succ_left A hn,
      ContinuousLinearMap.comp_apply, map_sub]
    have hzn : z (n + 1) = A n (z n) + w n := by simpa [w', hn] using hz_step n
    rw [hzn]; abel
  refine ⟨x, ⟨fun n hn ↦ by simp [x, not_le.mpr hn], hx0_Z, ⟨L * M' + C₁, hx_bd⟩, hx_step⟩, ?_⟩
  rintro x' ⟨hx'_neg, hx'0, ⟨C', hC'⟩, hx'_step⟩
  ext n
  by_cases hn : 0 ≤ n
  · let d : ℤ → E := fun k ↦ x' k - x k
    have hd_coc : ∀ k : ℤ, 0 ≤ k → d k = discreteCocycle A k 0 (d 0) := fun k hk ↦
      discreteCocycle_apply_eq_of_step (fun j hj _ ↦ by
        dsimp only [d]; rw [hx'_step j hj, hx_step j hj, map_sub]; abel) hk
    have hd0_S : d 0 ∈ discreteStableSubspace A := mem_discreteStableSubspace_iff.mpr
      ⟨C' + (L * M' + C₁), fun k hk ↦ by
        have hdk := hd_coc k hk; dsimp only [d] at hdk; rw [← hdk]
        exact (norm_sub_le _ _).trans (add_le_add (hC' k hk) (hx_bd k hk))⟩
    have hd0_zero : d 0 = 0 := by
      have hmem : d 0 ∈ discreteStableSubspace A ⊓ Z := ⟨hd0_S, Z.sub_mem hx'0 hx0_Z⟩
      rwa [hcompl.disjoint.eq_bot, Submodule.mem_bot] at hmem
    have hdn := hd_coc n hn; rw [hd0_zero, map_zero] at hdn; exact sub_eq_zero.mp hdn
  · rw [hx'_neg n (not_le.mp hn)]; simp [x, hn]

/-- In a finite-dimensional real normed space, if `x_{n+1} = A_n x_n` is Hyers–Ulam stable,
satisfies `HasUniqueBackwardBoundedZero A`, and `Z'` complements `discreteUnstableSubspace A`,
then for every sequence `w : ℤ → E` bounded on `Iic (-1)`, there exists a unique sequence
`x : ℤ → E` vanishing on `Ioi 0`, ending with `x 0 ∈ Z'`, bounded on `Iic 0`, and solving
`x (n + 1) = A n (x n) + w n` for all `n ≤ -1`. -/
theorem existsUnique_bounded_inhomogeneous_Iic_of_isCompl {A : ℤ → E →L[ℝ] E}
    (hHU : IsDiscreteHyersUlamStable A) (huniq0 : HasUniqueBackwardBoundedZero A)
    {Z' : Submodule ℝ E} (hcompl : IsCompl Z' (discreteUnstableSubspace A)) (w : ℤ → E)
    (hw : ∃ M : ℝ, ∀ n : ℤ, n ≤ -1 → ‖w n‖ ≤ M) :
    ∃! x : ℤ → E, (∀ n : ℤ, 0 < n → x n = 0) ∧ x 0 ∈ Z' ∧
      (∃ C : ℝ, ∀ n : ℤ, n ≤ 0 → ‖x n‖ ≤ C) ∧
      ∀ n : ℤ, n ≤ -1 → x (n + 1) = A n (x n) + w n := by
  rcases hHU with ⟨L, hL⟩
  rcases hw with ⟨M, hM⟩
  let M' : ℝ := max M 0
  let w' : ℤ → E := fun n ↦ if n ≤ -1 then w n else 0
  obtain ⟨z, hz_step, hz_bd⟩ := exists_bounded_inhomogeneous_of_hyersUlam hL
    (w := w') (M := M') (le_max_right M 0) fun n ↦ by
      by_cases hn : n ≤ -1
      · simp only [w', hn, ↓reduceIte]; exact (hM n hn).trans (le_max_left M 0)
      · simp only [w', hn, ↓reduceIte, norm_zero]; exact le_max_right M 0
  obtain ⟨v₁, hv₁, v₂, hv₂, hv12⟩ :=
    Submodule.mem_sup.mp (hcompl.sup_eq_top ▸ Submodule.mem_top : z 0 ∈ _ ⊔ _)
  rcases mem_discreteUnstableSubspace_iff.mp hv₂ with ⟨t, ht0, ht_step, Ct, hCt⟩
  let x : ℤ → E := fun n ↦ if n ≤ 0 then z n - t n else 0
  have hx0_Z' : x 0 ∈ Z' := by simp only [x, le_refl, ↓reduceIte, ht0, ← hv12]; simpa using hv₁
  have hx_bd : ∀ n : ℤ, n ≤ 0 → ‖x n‖ ≤ L * M' + Ct := fun n hn ↦ by
    simp only [x, hn, ↓reduceIte]; exact (norm_sub_le _ _).trans (add_le_add (hz_bd n) (hCt n hn))
  have hx_step : ∀ n : ℤ, n ≤ -1 → x (n + 1) = A n (x n) + w n := fun n hn ↦ by
    simp only [x, show n ≤ 0 by omega, show n + 1 ≤ 0 by omega, ↓reduceIte, ht_step n hn, map_sub]
    have hzn : z (n + 1) = A n (z n) + w n := by simpa [w', hn] using hz_step n
    rw [hzn]; abel
  refine ⟨x, ⟨fun n hn ↦ by simp [x, not_le.mpr hn], hx0_Z', ⟨L * M' + Ct, hx_bd⟩, hx_step⟩, ?_⟩
  rintro x' ⟨hx'_pos, hx'0, ⟨C', hC'⟩, hx'_step⟩
  let d : ℤ → E := fun k ↦ x' k - x k
  have hd_step : ∀ k : ℤ, k ≤ -1 → d (k + 1) = A k (d k) := fun k hk ↦ by
    dsimp only [d]; rw [hx'_step k hk, hx_step k hk, map_sub]; abel
  have hd_bd : ∃ C : ℝ, ∀ k : ℤ, k ≤ 0 → ‖d k‖ ≤ C := ⟨C' + (L * M' + Ct), fun k hk ↦
    (norm_sub_le _ _).trans (add_le_add (hC' k hk) (hx_bd k hk))⟩
  have hd0_zero : d 0 = 0 := by
    have hmem : d 0 ∈ Z' ⊓ discreteUnstableSubspace A :=
      ⟨Z'.sub_mem hx'0 hx0_Z', mem_discreteUnstableSubspace_iff.mpr ⟨d, rfl, hd_step, hd_bd⟩⟩
    rwa [hcompl.disjoint.eq_bot, Submodule.mem_bot] at hmem
  have hd_zero_le := huniq0 d hd0_zero hd_step hd_bd
  ext n
  by_cases hn : n ≤ 0
  · exact sub_eq_zero.mp (hd_zero_le n hn)
  · rw [hx'_pos n (not_le.mp hn)]; simp [x, hn]

end HalfLineSolvability

/-! ### 2. Decay, projection, and closed-graph Green operator helpers -/

section Helpers

/-- Any sequence `z : ℤ → E` supported on the finite integer interval `[a, b]` is globally
norm-bounded. -/
lemma bdd_of_support_Icc {E : Type*} [NormedAddCommGroup E] (z : ℤ → E) (a b : ℤ)
    (hsupp : ∀ k : ℤ, ¬ (a ≤ k ∧ k ≤ b) → z k = 0) :
    ∃ C : ℝ, ∀ k : ℤ, ‖z k‖ ≤ C := by
  let B : ℝ := ∑ i ∈ Finset.range (b - a + 1).toNat, ‖z (a + (i : ℤ))‖
  refine ⟨B, fun k ↦ ?_⟩
  by_cases hk : a ≤ k ∧ k ≤ b
  · have hkeq : a + (((k - a).toNat : ℕ) : ℤ) = k := by omega
    calc ‖z k‖ = ‖z (a + (((k - a).toNat : ℕ) : ℤ))‖ := by rw [hkeq]
      _ ≤ B := Finset.single_le_sum (f := fun i : ℕ ↦ ‖z (a + (i : ℤ))‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr (by omega))
  · rw [hsupp k hk, norm_zero]; exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

private lemma exp_decay_of_inv_sum_bound {a : ℕ → ℝ} {d : ℕ} {K : ℝ} (hK : 2 ≤ K)
    (ha_pos : ∀ i : ℕ, i ≤ d → 0 < a i)
    (hsum : ∀ r : ℕ, 1 ≤ r → r ≤ d → (∑ i ∈ Finset.range (r + 1), (a i)⁻¹) * a r ≤ K) :
    a d ≤ K * Real.exp (-Real.log (K / (K - 1)) * (d : ℝ)) * a 0 := by
  have hKm1_pos : 0 < K - 1 := by linarith
  let q : ℝ := K / (K - 1)
  have hq_gt_one : 1 < q := (one_lt_div hKm1_pos).mpr (by linarith)
  have hq_pos : 0 < q := zero_lt_one.trans hq_gt_one
  let S : ℕ → ℝ := fun r ↦ ∑ i ∈ Finset.range (r + 1), (a i)⁻¹
  have hS_step : ∀ r : ℕ, 1 ≤ r → r ≤ d → q * S (r - 1) ≤ S r := fun r hr1 hrd ↦ by
    have har : 0 < a r := ha_pos r hrd
    have hdiff : S r = S (r - 1) + (a r)⁻¹ := by
      dsimp only [S]; rw [Finset.sum_range_succ, Nat.sub_add_cancel hr1]
    have hSr_le : S r ≤ K * (a r)⁻¹ := by
      rw [← div_eq_mul_inv]; exact (le_div_iff₀ har).mpr (hsum r hr1 hrd)
    have h1 : S r ≤ K * (S r - S (r - 1)) := by rw [hdiff] at hSr_le ⊢; linarith
    dsimp only [q]; rw [div_mul_eq_mul_div]; exact (div_le_iff₀ hKm1_pos).mpr (by linarith)
  have hS_geom : ∀ r : ℕ, r ≤ d → q ^ r * S 0 ≤ S r := fun r ↦ by
    induction r with
    | zero => intro _; simp
    | succ k ih =>
      intro hk1
      calc q ^ (k + 1) * S 0 = q * (q ^ k * S 0) := by rw [pow_succ']; ring
        _ ≤ q * S k := mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk1)) hq_pos.le
        _ ≤ S (k + 1) := hS_step (k + 1) (Nat.le_add_left 1 k) hk1
  have ha0 : 0 < a 0 := ha_pos 0 (Nat.zero_le d)
  have had : 0 < a d := ha_pos d le_rfl
  have hSd_upper : S d ≤ K * (a d)⁻¹ := by
    rw [← div_eq_mul_inv]; refine (le_div_iff₀ had).mpr ?_
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, S,
        inv_mul_cancel₀ ha0.ne']; linarith
    · exact hsum d hd_pos le_rfl
  have hSd_lower : q ^ d * (a 0)⁻¹ ≤ K * (a d)⁻¹ := by
    have hS0 : S 0 = (a 0)⁻¹ := by simp [S]
    rw [← hS0]
    exact (hS_geom d le_rfl).trans hSd_upper
  have hpow_pos : 0 < q ^ d := pow_pos hq_pos d
  have hmul : q ^ d * a d ≤ K * a 0 := by
    have h1 := mul_le_mul_of_nonneg_right hSd_lower (mul_nonneg had.le ha0.le)
    have hlhs : q ^ d * (a 0)⁻¹ * (a d * a 0) = q ^ d * a d := by
      calc q ^ d * (a 0)⁻¹ * (a d * a 0) = q ^ d * (((a 0)⁻¹ * a 0) * a d) := by ring
        _ = q ^ d * a d := by rw [inv_mul_cancel₀ ha0.ne', one_mul]
    have hrhs : K * (a d)⁻¹ * (a d * a 0) = K * a 0 := by
      calc K * (a d)⁻¹ * (a d * a 0) = K * (((a d)⁻¹ * a d) * a 0) := by ring
        _ = K * a 0 := by rw [inv_mul_cancel₀ had.ne', one_mul]
    linarith
  have hexp : Real.exp (-Real.log q * (d : ℝ)) = (q ^ d)⁻¹ := by
    rw [neg_mul, Real.exp_neg, Real.exp_mul, Real.exp_log hq_pos, Real.rpow_natCast]
  rw [hexp]
  calc a d = (q ^ d)⁻¹ * (q ^ d * a d) := by rw [inv_mul_cancel_left₀ hpow_pos.ne']
    _ ≤ (q ^ d)⁻¹ * (K * a 0) := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hpow_pos.le)
    _ = K * (q ^ d)⁻¹ * a 0 := by ring

private lemma exp_decay_of_nonneg_partial_sum {a : ℕ → ℝ} {d : ℕ} {K M : ℝ}
    (hK : 2 ≤ K) (hM : 0 ≤ M) (ha_nonneg : ∀ i : ℕ, i ≤ d → 0 ≤ a i)
    (ha0 : a 0 ≤ M) (hzero : ∀ i : ℕ, i ≤ d → a i = 0 → a d = 0)
    (hsum : ∀ r : ℕ, 1 ≤ r → r ≤ d → (∀ i : ℕ, i ≤ r → 0 < a i) →
      (∑ i ∈ Finset.range (r + 1), (a i)⁻¹) * a r ≤ K) :
    a d ≤ K * Real.exp (-Real.log (K / (K - 1)) * (d : ℝ)) * M := by
  have hlam_pos : 0 < Real.log (K / (K - 1)) :=
    Real.log_pos ((one_lt_div (by linarith)).mpr (by linarith))
  by_cases had : a d = 0
  · rw [had]; positivity
  · have ha_pos : ∀ i : ℕ, i ≤ d → 0 < a i := fun i hid ↦
      lt_of_le_of_ne (ha_nonneg i hid) (Ne.symm fun hi0 ↦ had (hzero i hid hi0))
    exact (exp_decay_of_inv_sum_bound hK ha_pos
      (fun r hr1 hrd ↦ hsum r hr1 hrd fun i hir ↦ ha_pos i (le_trans hir hrd))).trans
      (mul_le_mul_of_nonneg_left ha0 (by positivity))

/-- The bounded sequence on `ℕ` supported at the single index `m` with value `v`. -/
def singleNat {E : Type*} [NormedAddCommGroup E] (m : ℕ) (v : E) :
    ℕ →ᵇ E :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun k ↦ if k = m then v else 0) ‖v‖ (fun k ↦ by by_cases hk : k = m <;> simp [hk])

/-- Pointwise functional form of `singleNat`. -/
lemma singleNat_def {E : Type*} [NormedAddCommGroup E] (m : ℕ) (v : E) :
    (singleNat m v : ℕ → E) = fun k ↦ if k = m then v else 0 := by rfl

/-- Evaluation of `singleNat m v` at index `k`. -/
@[simp]
lemma singleNat_apply {E : Type*} [NormedAddCommGroup E]
    (m : ℕ) (v : E) (k : ℕ) : singleNat m v k = if k = m then v else 0 := by rfl

/-- The supremum norm of `singleNat m v` is bounded by `‖v‖`. -/
lemma norm_singleNat_le {E : Type*} [NormedAddCommGroup E]
    (m : ℕ) (v : E) : ‖singleNat m v‖ ≤ ‖v‖ :=
  BoundedContinuousFunction.norm_ofNormedAddCommGroup_le
    continuous_of_discreteTopology (norm_nonneg v) (fun k ↦ by by_cases hk : k = m <;> simp [hk])

private lemma norm_sum_singleNat_inj {E : Type*} [NormedAddCommGroup E]
    (S : Finset ℕ) (idx : ℕ → ℕ) (hinj : Set.InjOn idx S) (u : ℕ → E)
    (hu : ∀ i ∈ S, ‖u i‖ ≤ 1) :
    ‖∑ i ∈ S, singleNat (idx i) (u i)‖ ≤ 1 := by
  refine (BoundedContinuousFunction.norm_le zero_le_one).mpr fun k ↦ ?_
  simp only [FunLike.coe_sum, Finset.sum_apply, singleNat_apply]
  by_cases hk : ∃ i ∈ S, idx i = k
  · rcases hk with ⟨i, hi, hik⟩
    rw [Finset.sum_eq_single i
      (fun j hj hne ↦ ite_eq_right_iff.mpr fun h ↦
        False.elim (hne (hinj hj hi (h.symm.trans hik.symm))))
      (fun h ↦ False.elim (h hi)), ite_eq_left_iff.mpr fun h ↦ False.elim (h hik.symm)]
    exact hu i hi
  · push Not at hk
    rw [Finset.sum_eq_zero fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hk i hi h.symm),
      norm_zero]
    exact zero_le_one

/-- Discrete exponential decay derived from a bounded Green operator `G` via test pulses whose
output recovers `(∑_{i ≤ r} a_i⁻¹) * a_r`. -/
lemma exp_decay_of_green_partial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : (ℕ →ᵇ E) →L[ℝ] (ℕ →ᵇ E)) (a : ℕ → ℝ) (d : ℕ) (M : ℝ) (hM : 0 ≤ M)
    (ha_nonneg : ∀ i ≤ d, 0 ≤ a i) (ha0 : a 0 ≤ M) (hzero : ∀ i ≤ d, a i = 0 → a d = 0)
    (hsum_G : ∀ r : ℕ, 1 ≤ r → r ≤ d → (∀ i ≤ r, 0 < a i) →
      ∃ (S : Finset ℕ) (idx : ℕ → ℕ) (u : ℕ → E) (k₀ : ℕ),
        Set.InjOn idx S ∧ (∀ i ∈ S, ‖u i‖ ≤ 1) ∧
        ‖G (∑ i ∈ S, singleNat (idx i) (u i)) k₀‖ =
          (∑ i ∈ Finset.range (r + 1), (a i)⁻¹) * a r) :
    a d ≤ max (max ‖G‖ 1) 2 *
      Real.exp (-Real.log (max (max ‖G‖ 1) 2 / (max (max ‖G‖ 1) 2 - 1)) * (d : ℝ)) * M :=
  exp_decay_of_nonneg_partial_sum (le_max_right _ _) hM ha_nonneg ha0 hzero fun r hr1 hrd hap ↦ by
    rcases hsum_G r hr1 hrd hap with ⟨S, idx, u, k₀, hinj, hu, hnorm⟩
    rw [← hnorm]
    calc ‖G (∑ i ∈ S, singleNat (idx i) (u i)) k₀‖
        ≤ ‖G‖ * ‖∑ i ∈ S, singleNat (idx i) (u i)‖ :=
          ((G _).norm_coe_le_norm k₀).trans (ContinuousLinearMap.le_opNorm _ _)
      _ ≤ max ‖G‖ 1 * 1 :=
          mul_le_mul (le_max_left _ _) (norm_sum_singleNat_inj S idx hinj u hu)
            (norm_nonneg _) (by positivity)
      _ ≤ max (max ‖G‖ 1) 2 := by linarith [le_max_left (max ‖G‖ 1) (2 : ℝ)]

/-- Variant of `exp_decay_of_green_partial` when the Green operator recovers the strict partial sum
`(∑_{i < r} b_i⁻¹) * b_r` (shifted by adding the `i = r` unit term). -/
lemma exp_decay_of_green_partial_plus_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (G : (ℕ →ᵇ E) →L[ℝ] (ℕ →ᵇ E)) (b : ℕ → ℝ) (d : ℕ) (M : ℝ) (hM : 0 ≤ M)
    (hb_nonneg : ∀ i ≤ d, 0 ≤ b i) (hb0 : b 0 ≤ M) (hzero : ∀ i ≤ d, b i = 0 → b d = 0)
    (hsum_G : ∀ r : ℕ, 1 ≤ r → r ≤ d → (∀ i ≤ r, 0 < b i) →
      ∃ (S : Finset ℕ) (idx : ℕ → ℕ) (u : ℕ → E) (k₀ : ℕ),
        Set.InjOn idx S ∧ (∀ i ∈ S, ‖u i‖ ≤ 1) ∧
        ‖G (∑ i ∈ S, singleNat (idx i) (u i)) k₀‖ =
          (∑ i ∈ Finset.range r, (b i)⁻¹) * b r) :
    b d ≤ max (max ‖G‖ 1 + 1) 2 *
      Real.exp (-Real.log (max (max ‖G‖ 1 + 1) 2 / (max (max ‖G‖ 1 + 1) 2 - 1)) * (d : ℝ)) * M :=
  exp_decay_of_nonneg_partial_sum (le_max_right _ _) hM hb_nonneg hb0 hzero fun r hr1 hrd hbp ↦ by
    rcases hsum_G r hr1 hrd hbp with ⟨S, idx, u, k₀, hinj, hu, hnorm⟩
    have hbound1 : (∑ i ∈ Finset.range r, (b i)⁻¹) * b r ≤ max ‖G‖ 1 := by
      rw [← hnorm]
      calc ‖G (∑ i ∈ S, singleNat (idx i) (u i)) k₀‖
          ≤ ‖G‖ * ‖∑ i ∈ S, singleNat (idx i) (u i)‖ :=
            ((G _).norm_coe_le_norm k₀).trans (ContinuousLinearMap.le_opNorm _ _)
        _ ≤ max ‖G‖ 1 := by
            simpa using mul_le_mul (le_max_left _ _) (norm_sum_singleNat_inj S idx hinj u hu)
              (norm_nonneg _) (by positivity)
    rw [Finset.sum_range_succ, add_mul, inv_mul_cancel₀ (hbp r le_rfl).ne']
    linarith [le_max_left (max ‖G‖ 1 + 1) (2 : ℝ)]

section SubmoduleProjAndGreen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Continuous linear projection onto `U` along a complementary submodule `V` in a
finite-dimensional real normed space. -/
noncomputable def submoduleProjCLM {U V : Submodule ℝ E} (hc : IsCompl U V) : E →L[ℝ] E :=
  (U.projection V hc).toContinuousLinearMap

/-- Underlying linear map characterization of `submoduleProjCLM`. -/
lemma submoduleProjCLM_def {U V : Submodule ℝ E} (hc : IsCompl U V) :
    (submoduleProjCLM hc : E →ₗ[ℝ] E) = U.projection V hc := by
  ext x; rfl

/-- Pointwise evaluation of `submoduleProjCLM`. -/
@[simp]
lemma submoduleProjCLM_apply {U V : Submodule ℝ E} (hc : IsCompl U V) (x : E) :
    submoduleProjCLM hc x = U.projection V hc x := by rfl

/-- The range of `submoduleProjCLM hc` equals `U`. -/
lemma range_submoduleProjCLM {U V : Submodule ℝ E} (hc : IsCompl U V) :
    LinearMap.range (submoduleProjCLM hc : E →ₗ[ℝ] E) = U := Submodule.range_projection hc

/-- The kernel of `submoduleProjCLM hc` equals `V`. -/
lemma ker_submoduleProjCLM {U V : Submodule ℝ E} (hc : IsCompl U V) :
    LinearMap.ker (submoduleProjCLM hc : E →ₗ[ℝ] E) = V := Submodule.ker_projection hc

/-- `submoduleProjCLM hc` is an idempotent continuous linear operator. -/
lemma isIdempotentElem_submoduleProjCLM {U V : Submodule ℝ E} (hc : IsCompl U V) :
    IsIdempotentElem (submoduleProjCLM hc) := by
  ext x; exact DFunLike.congr_fun (Submodule.isIdempotentElem_projection hc) x

/-- A continuous linear map preserving two complementary decompositions intertwines their
corresponding projections. -/
lemma submoduleProjCLM_comm_of_invariant {U₁ V₁ U₂ V₂ : Submodule ℝ E}
    (hc₁ : IsCompl U₁ V₁) (hc₂ : IsCompl U₂ V₂) {T : E →L[ℝ] E}
    (hU : ∀ u ∈ U₁, T u ∈ U₂) (hV : ∀ v ∈ V₁, T v ∈ V₂) :
    (submoduleProjCLM hc₂).comp T = T.comp (submoduleProjCLM hc₁) := by
  ext x; change U₂.projection V₂ hc₂ (T x) = T (U₁.projection V₁ hc₁ x)
  have hdecomp : x = U₁.projection V₁ hc₁ x + (x - U₁.projection V₁ hc₁ x) := by abel
  calc U₂.projection V₂ hc₂ (T x)
      = U₂.projection V₂ hc₂ (T (U₁.projection V₁ hc₁ x) + T (x - U₁.projection V₁ hc₁ x)) := by
        conv_lhs => rw [hdecomp, map_add]
    _ = U₂.projection V₂ hc₂ (T (U₁.projection V₁ hc₁ x)) +
        U₂.projection V₂ hc₂ (T (x - U₁.projection V₁ hc₁ x)) := map_add _ _ _
    _ = T (U₁.projection V₁ hc₁ x) := by
        rw [Submodule.projection_apply_left hc₂ ⟨_, hU _ (Submodule.projection_apply_mem hc₁ x)⟩,
          Submodule.projection_apply_of_mem_right hc₂
            (hV _ (Submodule.sub_projection_mem hc₁ x)), add_zero]

/-- In finite dimensions, a linear equivalence between the kernels of `P` and `Q` agreeing with
`T` upgrades to `Dynamics.IsKerIsomorphism T P Q`. -/
lemma isKerIsomorphism_of_ker_equiv {T P Q : E →L[ℝ] E}
    {K₁ K₂ : Submodule ℝ E} (hK₁ : LinearMap.ker (P : E →ₗ[ℝ] E) = K₁)
    (hK₂ : LinearMap.ker (Q : E →ₗ[ℝ] E) = K₂)
    (e : K₁ ≃ₗ[ℝ] K₂) (he : ∀ v : K₁, (e v : E) = T v) :
    Dynamics.IsKerIsomorphism T P Q := by
  classical
  let e' : LinearMap.ker (P : E →ₗ[ℝ] E) ≃ₗ[ℝ] LinearMap.ker (Q : E →ₗ[ℝ] E) :=
    (LinearEquiv.ofEq _ _ hK₁).trans (e.trans (LinearEquiv.ofEq _ _ hK₂).symm)
  exact ⟨e'.toContinuousLinearEquiv, fun v ↦ by
    change (e ⟨v.1, (SetLike.ext_iff.mp hK₁ v.1).mp v.2⟩ : E) = T v.1; exact he _⟩

/-- Bounded Green operator on `ℕ →ᵇ E` constructed via the closed-graph theorem from unique
solvability of a linear recurrence with initial value in a closed subspace `S₀`. -/
noncomputable def greenOpOfUnique (S₀ : Submodule ℝ E) (T : ℕ → E →L[ℝ] E)
    (lhsIdx rhsIdx : ℕ → ℕ)
    (huniq : ∀ f : ℕ →ᵇ E, ∃! g : ℕ →ᵇ E,
      g 0 ∈ S₀ ∧ ∀ k : ℕ, g (lhsIdx k) = T k (g (rhsIdx k)) + f k) :
    (ℕ →ᵇ E) →L[ℝ] (ℕ →ᵇ E) :=
  ContinuousLinearMap.ofSeqClosedGraph
    (g := {
      toFun := fun f ↦ Classical.choose (huniq f)
      map_add' := fun f₁ f₂ ↦ by
        have h1 := Classical.choose_spec (huniq f₁)
        have h2 := Classical.choose_spec (huniq f₂)
        exact ((Classical.choose_spec (huniq (f₁ + f₂))).2
          (Classical.choose (huniq f₁) + Classical.choose (huniq f₂))
          ⟨S₀.add_mem h1.1.1 h2.1.1, fun k ↦ by
            simp only [add_apply, h1.1.2 k, h2.1.2 k, map_add]; abel⟩).symm
      map_smul' := fun c f ↦ by
        have h1 := Classical.choose_spec (huniq f)
        exact ((Classical.choose_spec (huniq (c • f))).2
          (c • Classical.choose (huniq f))
          ⟨S₀.smul_mem c h1.1.1, fun k ↦ by
            simp only [smul_apply, h1.1.2 k, map_smul, smul_add]⟩).symm
    })
    (fun u f y huf huy ↦ by
      refine (Classical.choose_spec (huniq f)).2 y ⟨?_, ?_⟩
      · exact S₀.isClosed_of_finiteDimensional.mem_of_tendsto
          ((((continuous_apply 0).comp BoundedContinuousFunction.continuous_coe).tendsto y).comp
            huy) (Eventually.of_forall fun m ↦ (Classical.choose_spec (huniq (u m))).1.1)
      · intro k
        have hevr : Continuous (fun g : ℕ →ᵇ E ↦ g (rhsIdx k)) :=
          (continuous_apply (rhsIdx k)).comp BoundedContinuousFunction.continuous_coe
        have hlhs : Tendsto (fun m : ℕ ↦ Classical.choose (huniq (u m)) (lhsIdx k)) atTop
            (𝓝 (y (lhsIdx k))) :=
          (((continuous_apply (lhsIdx k)).comp BoundedContinuousFunction.continuous_coe).tendsto
            y).comp huy
        have hrhs : Tendsto (fun m : ℕ ↦ T k (Classical.choose (huniq (u m)) (rhsIdx k)) + u m k)
            atTop (𝓝 (T k (y (rhsIdx k)) + f k)) :=
          (((T k).continuous.tendsto (y (rhsIdx k))).comp ((hevr.tendsto y).comp huy)).add
            (((continuous_apply k).comp BoundedContinuousFunction.continuous_coe).tendsto f |>.comp
              huf)
        have heq : (fun m : ℕ ↦ Classical.choose (huniq (u m)) (lhsIdx k)) =
            fun m : ℕ ↦ T k (Classical.choose (huniq (u m)) (rhsIdx k)) + u m k :=
          funext fun m ↦ (Classical.choose_spec (huniq (u m))).1.2 k
        rw [heq] at hlhs; exact tendsto_nhds_unique hlhs hrhs)

/-- Uniqueness characterization of `greenOpOfUnique`: any bounded sequence satisfying the initial
subspace membership and recurrence for `f` equals `greenOpOfUnique ... f`. -/
lemma greenOpOfUnique_eq {S₀ : Submodule ℝ E} {T : ℕ → E →L[ℝ] E}
    {lhsIdx rhsIdx : ℕ → ℕ}
    (huniq : ∀ f : ℕ →ᵇ E, ∃! g : ℕ →ᵇ E,
      g 0 ∈ S₀ ∧ ∀ k : ℕ, g (lhsIdx k) = T k (g (rhsIdx k)) + f k)
    (f g : ℕ →ᵇ E) (hg0 : g 0 ∈ S₀)
    (hg_step : ∀ k : ℕ, g (lhsIdx k) = T k (g (rhsIdx k)) + f k) :
    greenOpOfUnique S₀ T lhsIdx rhsIdx huniq f = g :=
  ((Classical.choose_spec (huniq f)).2 g ⟨hg0, hg_step⟩).symm

end SubmoduleProjAndGreen

end Helpers

end Papers.arxiv_2401_04516
