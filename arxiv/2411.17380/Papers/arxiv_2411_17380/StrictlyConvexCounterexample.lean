module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Aleksei Kulikov and Feng Shao,
"Fekete's lemma in Banach spaces", arXiv:2411.17380 (v1), https://arxiv.org/abs/2411.17380v1.
Original paper copyright (c) 2024 Aleksei Kulikov and Feng Shao, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2411_17380.MainTheorem

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Strictly Convex and Incomplete Counterexamples in Section 4

Formalization of Examples 4.1 and 4.3 of Section 4 of Aleksei Kulikov and Feng Shao,
*Fekete's lemma in Banach spaces* (`arXiv:2411.17380v1`, <https://arxiv.org/abs/2411.17380v1>):

1. **Strictly convex Banach space (`main.tex`, lines 358–363)**: `weightedL1ToL2`,
   `weightedL1ToL2_apply`, `weightedL1ToL2_injective`, `norm_weightedL1ToL2_le`,
   `StrictlyConvexFeketeFailSpace`, `strictlyConvexFeketeFailSeq`,
   `norm_strictlyConvexFeketeFailSeq`, `norm_strictlyConvexFeketeFailSeq_add_le`,
   `not_exists_tendsto_inv_smul_strictlyConvexFeketeFailSeq`,
   `strictly_convex_banach_space_fekete_counterexample`.
2. **Incomplete uniformly convex normed space (`main.tex`, lines 384–387)**:
   `eventuallyZeroL2Submodule`, `mem_eventuallyZeroL2Submodule_iff`,
   `not_completeSpace_eventuallyZeroL2Submodule`, `incompleteFeketeFailCoeff`,
   `incompleteUniformlyConvexFeketeFailSeq`, `incompleteUniformlyConvexFeketeFailSeq_apply`,
   `norm_incompleteUniformlyConvexFeketeFailSeq_add_le`,
   `not_exists_tendsto_inv_smul_incompleteUniformlyConvexFeketeFailSeq`,
   `incomplete_uniformly_convex_fekete_counterexample`.

## Formalization Notes

None.
-/

public section

open Filter NormedSpace Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2411_17380

/-! ### 1. Strictly convex Banach space where Fekete's lemma fails -/

/-- The injective linear operator `ℓ¹(ℕ, ℝ) →ₗ[ℝ] ℓ²(ℕ, ℝ)` multiplying the `k`-th coordinate
by `1 / 4 ^ (k + 1)`. -/
@[expose] noncomputable def weightedL1ToL2 :
    lp (fun _ : ℕ ↦ ℝ) 1 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 where
  toFun x := ⟨fun k ↦ (1 / (4 : ℝ) ^ (k + 1)) * x k, by
    refine (x.2.of_exponent_ge (by norm_num : (1 : ℝ≥0∞) ≤ 2)).norm.mono fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (abs_nonneg _)
      ((div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num)))⟩
  map_add' x y := by ext k; simp only [lp.coeFn_add, Pi.add_apply, mul_add]
  map_smul' c x := by ext k; simp [lp.coeFn_smul, mul_left_comm]

/-- Pointwise evaluation of `weightedL1ToL2`. -/
@[simp] theorem weightedL1ToL2_apply (x : lp (fun _ : ℕ ↦ ℝ) 1) (k : ℕ) :
    weightedL1ToL2 x k = (1 / (4 : ℝ) ^ (k + 1)) * x k := rfl

/-- `weightedL1ToL2` is injective. -/
theorem weightedL1ToL2_injective : Function.Injective weightedL1ToL2 := fun x y hxy ↦ by
  ext k
  exact mul_left_cancel₀ (by positivity : (1 / (4 : ℝ) ^ (k + 1)) ≠ 0)
    (congr_arg (fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ z k) hxy)

/-- `weightedL1ToL2` is a contraction from `ℓ¹(ℕ, ℝ)` to `ℓ²(ℕ, ℝ)`. -/
theorem norm_weightedL1ToL2_le (x : lp (fun _ : ℕ ↦ ℝ) 1) : ‖weightedL1ToL2 x‖ ≤ ‖x‖ := by
  refine lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg x) fun s ↦ ?_
  calc ∑ k ∈ s, ‖weightedL1ToL2 x k‖ ^ (2 : ℝ≥0∞).toReal
    _ = ∑ k ∈ s, ((1 / (4 : ℝ) ^ (k + 1)) * |x k|) ^ 2 := Finset.sum_congr rfl fun k _ ↦ by
      have hpos : (0 : ℝ) ≤ 1 / (4 : ℝ) ^ (k + 1) := by positivity
      norm_num [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpos]
    _ ≤ ∑ k ∈ s, ‖x‖ * |x k| := Finset.sum_le_sum fun k _ ↦ by
      have h1 : (1 / (4 : ℝ) ^ (k + 1)) * |x k| ≤ |x k| := mul_le_of_le_one_left (abs_nonneg _)
        ((div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num)))
      have h2 : |x k| ≤ ‖x‖ := by
        simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm one_ne_zero x k
      linarith [pow_le_pow_left₀ (by positivity) h1 2,
        mul_le_mul_of_nonneg_right h2 (abs_nonneg (x k)), sq (|x k|)]
    _ = ‖x‖ * ∑ k ∈ s, ‖x k‖ ^ (1 : ℝ≥0∞).toReal := by simp [Finset.mul_sum, Real.norm_eq_abs]
    _ ≤ ‖x‖ * ‖x‖ ^ (1 : ℝ≥0∞).toReal :=
      mul_le_mul_of_nonneg_left (lp.sum_rpow_le_norm_rpow (by norm_num) x s) (norm_nonneg x)
    _ = ‖x‖ ^ (2 : ℝ≥0∞).toReal := by norm_num [sq]

private theorem weightedL1ToL2_single (m : ℕ) (a : ℝ) :
    weightedL1ToL2 (lp.single 1 m a) = lp.single 2 m ((1 / (4 : ℝ) ^ (m + 1)) * a) := by
  ext k; by_cases hkm : k = m <;> simp [hkm]

/-- The sequence space `ℓ¹(ℕ, ℝ)` equipped with the strictly convex equivalent norm
`‖x‖ = ‖x.toL1‖ + ‖weightedL1ToL2 x.toL1‖` (Section 4, Example 1 of `arXiv:2411.17380v1`). -/
@[ext] structure StrictlyConvexFeketeFailSpace where
  /-- The underlying sequence in `ℓ¹(ℕ, ℝ)`. -/
  toL1 : lp (fun _ : ℕ ↦ ℝ) 1

noncomputable instance : AddCommGroup StrictlyConvexFeketeFailSpace :=
  let _ : Zero StrictlyConvexFeketeFailSpace := ⟨⟨0⟩⟩
  let _ : Add StrictlyConvexFeketeFailSpace := ⟨fun x y ↦ ⟨x.toL1 + y.toL1⟩⟩
  let _ : Neg StrictlyConvexFeketeFailSpace := ⟨fun x ↦ ⟨-x.toL1⟩⟩
  let _ : Sub StrictlyConvexFeketeFailSpace := ⟨fun x y ↦ ⟨x.toL1 - y.toL1⟩⟩
  let _ : SMul ℕ StrictlyConvexFeketeFailSpace := ⟨fun n x ↦ ⟨n • x.toL1⟩⟩
  let _ : SMul ℤ StrictlyConvexFeketeFailSpace := ⟨fun n x ↦ ⟨n • x.toL1⟩⟩
  Function.Injective.addCommGroup StrictlyConvexFeketeFailSpace.toL1
    (fun _ _ h ↦ StrictlyConvexFeketeFailSpace.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

noncomputable instance : Module ℝ StrictlyConvexFeketeFailSpace :=
  let _ : SMul ℝ StrictlyConvexFeketeFailSpace := ⟨fun c x ↦ ⟨c • x.toL1⟩⟩
  Function.Injective.module ℝ
    { toFun := StrictlyConvexFeketeFailSpace.toL1, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ StrictlyConvexFeketeFailSpace.ext h) (fun _ _ ↦ rfl)

@[simp] theorem StrictlyConvexFeketeFailSpace.toL1_zero :
    (0 : StrictlyConvexFeketeFailSpace).toL1 = 0 := rfl
@[simp] theorem StrictlyConvexFeketeFailSpace.toL1_add (x y : StrictlyConvexFeketeFailSpace) :
    (x + y).toL1 = x.toL1 + y.toL1 := rfl
@[simp] theorem StrictlyConvexFeketeFailSpace.toL1_sub (x y : StrictlyConvexFeketeFailSpace) :
    (x - y).toL1 = x.toL1 - y.toL1 := rfl
@[simp] theorem StrictlyConvexFeketeFailSpace.toL1_smul
    (c : ℝ) (x : StrictlyConvexFeketeFailSpace) : (c • x).toL1 = c • x.toL1 := rfl

noncomputable instance : NormedAddCommGroup StrictlyConvexFeketeFailSpace :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun x ↦ ‖x.toL1‖ + ‖weightedL1ToL2 x.toL1‖
      map_zero' := by simp
      neg' := fun x ↦ by have hneg : (-x).toL1 = -x.toL1 := rfl; simp [hneg]
      add_le' := fun x y ↦ by
        simp only [StrictlyConvexFeketeFailSpace.toL1_add, map_add]
        linarith [norm_add_le x.toL1 y.toL1,
          norm_add_le (weightedL1ToL2 x.toL1) (weightedL1ToL2 y.toL1)]
      eq_zero_of_map_eq_zero' := fun x hx ↦ by
        have h1 : ‖x.toL1‖ = 0 := by
          linarith [norm_nonneg x.toL1, norm_nonneg (weightedL1ToL2 x.toL1)]
        ext k; simp [norm_eq_zero.mp h1] }

theorem StrictlyConvexFeketeFailSpace.norm_def (x : StrictlyConvexFeketeFailSpace) :
    ‖x‖ = ‖x.toL1‖ + ‖weightedL1ToL2 x.toL1‖ := rfl

noncomputable instance : NormedSpace ℝ StrictlyConvexFeketeFailSpace where
  norm_smul_le c x := by
    simp only [StrictlyConvexFeketeFailSpace.norm_def, StrictlyConvexFeketeFailSpace.toL1_smul,
      map_smul, norm_smul, Real.norm_eq_abs]; linarith

instance : CompleteSpace StrictlyConvexFeketeFailSpace := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have huL1 : CauchySeq (fun n ↦ (u n).toL1) := by
    rw [Metric.cauchySeq_iff] at hu ⊢; intro ε hε; obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun n hn m hm ↦ ?_⟩; have hlt := hN n hn m hm
    rw [dist_eq_norm, StrictlyConvexFeketeFailSpace.norm_def,
      StrictlyConvexFeketeFailSpace.toL1_sub] at hlt
    rw [dist_eq_norm]; linarith [norm_nonneg (weightedL1ToL2 ((u n).toL1 - (u m).toL1))]
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete huL1; refine ⟨⟨y⟩, ?_⟩
  rw [Metric.tendsto_atTop] at hy ⊢; intro ε hε; obtain ⟨N, hN⟩ := hy (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩; have hlt := hN n hn; rw [dist_eq_norm] at hlt ⊢
  rw [StrictlyConvexFeketeFailSpace.norm_def, StrictlyConvexFeketeFailSpace.toL1_sub]
  linarith [norm_weightedL1ToL2_le ((u n).toL1 - y)]

instance : StrictConvexSpace ℝ StrictlyConvexFeketeFailSpace := by
  rw [strictConvexSpace_iff_unit_sphere_norm_add_lt_two]; intro u v huv hu hv
  have h1 := norm_add_le u.toL1 v.toL1
  have h2 := norm_add_le (weightedL1ToL2 u.toL1) (weightedL1ToL2 v.toL1)
  rw [StrictlyConvexFeketeFailSpace.norm_def] at hu hv
  have hsum_le : ‖u + v‖ ≤ 2 := by
    rw [StrictlyConvexFeketeFailSpace.norm_def, StrictlyConvexFeketeFailSpace.toL1_add,
      map_add]; linarith
  refine lt_of_le_of_ne hsum_le fun heq ↦ huv ?_
  have heq₂ : ‖weightedL1ToL2 u.toL1 + weightedL1ToL2 v.toL1‖ =
      ‖weightedL1ToL2 u.toL1‖ + ‖weightedL1ToL2 v.toL1‖ := by
    rw [StrictlyConvexFeketeFailSpace.norm_def, StrictlyConvexFeketeFailSpace.toL1_add,
      map_add] at heq; linarith
  rcases sameRay_iff_norm_add.mpr heq₂ with hu0 | hv0 | ⟨r₁, r₂, hr₁, hr₂, hr⟩
  · have huL1 : u.toL1 = 0 := weightedL1ToL2_injective (by simpa using hu0); simp [huL1] at hu
  · have hvL1 : v.toL1 = 0 := weightedL1ToL2_injective (by simpa using hv0); simp [hvL1] at hv
  · have hvec : r₁ • u = r₂ • v := StrictlyConvexFeketeFailSpace.ext (weightedL1ToL2_injective
      (by simpa only [StrictlyConvexFeketeFailSpace.toL1_smul, map_smul] using hr))
    have hnorm : r₁ = r₂ := by
      have := congrArg norm hvec
      simpa [norm_smul, Real.norm_of_nonneg hr₁.le, Real.norm_of_nonneg hr₂.le,
        StrictlyConvexFeketeFailSpace.norm_def, hu, hv] using this
    subst hnorm; exact smul_right_injective StrictlyConvexFeketeFailSpace hr₁.ne' hvec

/-- The counterexample sequence `v_n = n • e_{n-1}` (`n ≥ 1`, `v_0 = 0`) in
`StrictlyConvexFeketeFailSpace`. -/
@[expose] noncomputable def strictlyConvexFeketeFailSeq (n : ℕ) : StrictlyConvexFeketeFailSpace :=
  if n = 0 then 0 else ⟨(n : ℝ) • lp.single 1 (n - 1) (1 : ℝ)⟩

@[simp] theorem strictlyConvexFeketeFailSeq_zero : strictlyConvexFeketeFailSeq 0 = 0 := by
  simp [strictlyConvexFeketeFailSeq]

theorem strictlyConvexFeketeFailSeq_of_pos {n : ℕ} (hn : 1 ≤ n) :
    strictlyConvexFeketeFailSeq n = ⟨(n : ℝ) • lp.single 1 (n - 1) (1 : ℝ)⟩ := by
  simp [strictlyConvexFeketeFailSeq, Nat.ne_of_gt hn]

/-- Exact norm formula `‖v_n‖ = n + n / 4 ^ n` for `1 ≤ n`. -/
theorem norm_strictlyConvexFeketeFailSeq (n : ℕ) (hn : 1 ≤ n) :
    ‖strictlyConvexFeketeFailSeq n‖ = (n : ℝ) + (n : ℝ) / (4 : ℝ) ^ n := by
  rw [strictlyConvexFeketeFailSeq_of_pos hn, StrictlyConvexFeketeFailSpace.norm_def]
  simp only [map_smul, weightedL1ToL2_single, Nat.sub_add_cancel hn, mul_one, norm_smul,
    Real.norm_of_nonneg (Nat.cast_nonneg n), lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 1),
    lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one, mul_one,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (4 : ℝ) ^ n), mul_one_div]

private theorem nat_div_four_pow_antitone {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    (m : ℝ) / (4 : ℝ) ^ m ≤ (n : ℝ) / (4 : ℝ) ^ n := by
  induction hnm with
  | refl => exact le_rfl
  | @step k hnk ih =>
    refine le_trans ?_ ih
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (hn.trans hnk)
    rw [pow_succ, ← div_div, div_le_iff₀ (by positivity), div_mul_eq_mul_div]; push_cast
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Subadditivity `‖v_{n+m}‖ ≤ ‖v_n + v_m‖` for all `1 ≤ n, m`. -/
theorem norm_strictlyConvexFeketeFailSeq_add_le (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ‖strictlyConvexFeketeFailSeq (n + m)‖ ≤
      ‖strictlyConvexFeketeFailSeq n + strictlyConvexFeketeFailSeq m‖ := by
  rw [norm_strictlyConvexFeketeFailSeq (n + m) (le_add_right hn)]
  have hdec := nat_div_four_pow_antitone hn (Nat.le_add_right n m)
  by_cases heq : n = m
  · subst heq
    rw [← two_smul ℝ (strictlyConvexFeketeFailSeq n), norm_smul,
      Real.norm_of_nonneg (by norm_num), norm_strictlyConvexFeketeFailSeq n hn]
    push_cast at hdec ⊢; linarith [show (0 : ℝ) ≤ (n : ℝ) / (4 : ℝ) ^ n by positivity]
  · have hidx : n - 1 ≠ m - 1 := by omega
    rw [strictlyConvexFeketeFailSeq_of_pos hn, strictlyConvexFeketeFailSeq_of_pos hm,
      StrictlyConvexFeketeFailSpace.norm_def, StrictlyConvexFeketeFailSpace.toL1_add, map_add,
      map_smul, map_smul, weightedL1ToL2_single, weightedL1ToL2_single,
      Nat.sub_add_cancel hn, Nat.sub_add_cancel hm]
    simp only [mul_one, mul_one_div, ← lp.single_smul, smul_eq_mul]
    have hL1 : ‖lp.single (E := fun _ : ℕ ↦ ℝ) 1 (n - 1) (n : ℝ) +
        lp.single (E := fun _ : ℕ ↦ ℝ) 1 (m - 1) (m : ℝ)‖ = (n : ℝ) + (m : ℝ) := by
      have hsum := lp.norm_sum_single (by norm_num : 0 < (1 : ℝ≥0∞).toReal)
        (fun k ↦ if k = n - 1 then (n : ℝ) else (m : ℝ)) {n - 1, m - 1}
      rw [Finset.sum_pair hidx, Finset.sum_pair hidx] at hsum
      simpa [hidx.symm, Real.norm_of_nonneg (Nat.cast_nonneg _)] using hsum
    have hL2 : (n : ℝ) / (4 : ℝ) ^ n ≤
        ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 (n - 1) ((n : ℝ) / (4 : ℝ) ^ n) +
          lp.single (E := fun _ : ℕ ↦ ℝ) 2 (m - 1) ((m : ℝ) / (4 : ℝ) ^ m)‖ := by
      have hsum := lp.norm_sum_single (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
        (fun k ↦ if k = n - 1 then (n : ℝ) / (4 : ℝ) ^ n else (m : ℝ) / (4 : ℝ) ^ m)
        {n - 1, m - 1}
      rw [Finset.sum_pair hidx, Finset.sum_pair hidx] at hsum
      simp only [↓reduceIte, hidx.symm, ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs,
        sq_abs] at hsum
      have hsq : ((n : ℝ) / (4 : ℝ) ^ n) ^ 2 ≤
          ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 (n - 1) ((n : ℝ) / (4 : ℝ) ^ n) +
            lp.single (E := fun _ : ℕ ↦ ℝ) 2 (m - 1) ((m : ℝ) / (4 : ℝ) ^ m)‖ ^ 2 := by
        rw [hsum]; linarith [sq_nonneg ((m : ℝ) / (4 : ℝ) ^ m)]
      nlinarith [norm_nonneg (lp.single (E := fun _ : ℕ ↦ ℝ) 2 (n - 1) ((n : ℝ) / (4 : ℝ) ^ n) +
        lp.single (E := fun _ : ℕ ↦ ℝ) 2 (m - 1) ((m : ℝ) / (4 : ℝ) ^ m)),
        show (0 : ℝ) ≤ (n : ℝ) / (4 : ℝ) ^ n by positivity]
    push_cast at hdec ⊢; linarith

/-- Failure of convergence of `(n : ℝ)⁻¹ • strictlyConvexFeketeFailSeq n`. -/
theorem not_exists_tendsto_inv_smul_strictlyConvexFeketeFailSeq :
    ¬ ∃ l : StrictlyConvexFeketeFailSpace,
      Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • strictlyConvexFeketeFailSeq n)
        Filter.atTop (𝓝 l) := by
  rintro ⟨l, hl⟩
  have hl_zero : l = 0 := by
    ext k
    have heval : Continuous (fun x : StrictlyConvexFeketeFailSpace ↦ x.toL1 k) := by
      rw [continuous_iff_continuousAt]; intro x; rw [Metric.continuousAt_iff]
      intro ε hε; refine ⟨ε, hε, fun {y} hy ↦ ?_⟩
      have hk := (lp.lipschitzWith_one_eval 1 k).dist_le_mul y.toL1 x.toL1 |>.trans_eq (one_mul _)
      rw [dist_eq_norm, dist_eq_norm] at hk
      rw [dist_eq_norm, StrictlyConvexFeketeFailSpace.norm_def,
        StrictlyConvexFeketeFailSpace.toL1_sub] at hy
      rw [dist_eq_norm]; linarith [norm_nonneg (weightedL1ToL2 (y.toL1 - x.toL1))]
    have hev : ∀ᶠ n : ℕ in atTop, ((n : ℝ)⁻¹ • strictlyConvexFeketeFailSeq n).toL1 k = 0 := by
      filter_upwards [eventually_ge_atTop (k + 2)] with n hn
      rw [strictlyConvexFeketeFailSeq_of_pos (by omega)]; simp [show k ≠ n - 1 by omega]
    exact tendsto_nhds_unique ((heval.tendsto l).comp hl)
      (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  have hnorm_tend := hl.norm; rw [hl_zero, norm_zero] at hnorm_tend
  have hge_one : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ ‖(n : ℝ)⁻¹ • strictlyConvexFeketeFailSeq n‖ := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnpos.le),
      norm_strictlyConvexFeketeFailSeq n hn, mul_add, inv_mul_cancel₀ hnpos.ne']
    linarith [show (0 : ℝ) ≤ (n : ℝ)⁻¹ * ((n : ℝ) / (4 : ℝ) ^ n) by positivity]
  linarith [ge_of_tendsto hnorm_tend hge_one]

/-- Summary theorem for Example 4.1: `StrictlyConvexFeketeFailSpace` is a strictly convex real
Banach space admitting a subadditive sequence `v : ℕ → StrictlyConvexFeketeFailSpace` for which
`(n : ℝ)⁻¹ • v n` does not converge. -/
theorem strictly_convex_banach_space_fekete_counterexample :
    StrictConvexSpace ℝ StrictlyConvexFeketeFailSpace ∧
    CompleteSpace StrictlyConvexFeketeFailSpace ∧
    ∃ v : ℕ → StrictlyConvexFeketeFailSpace,
      (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → ‖v (n + m)‖ ≤ ‖v n + v m‖) ∧
      ¬ ∃ l : StrictlyConvexFeketeFailSpace,
        Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • v n) Filter.atTop (𝓝 l) :=
  ⟨inferInstance, inferInstance, strictlyConvexFeketeFailSeq,
    norm_strictlyConvexFeketeFailSeq_add_le,
    not_exists_tendsto_inv_smul_strictlyConvexFeketeFailSeq⟩

/-! ### 2. Incomplete uniformly convex normed space where Fekete's lemma fails -/

/-- The `ℝ`-submodule of `ℓ²(ℕ, ℝ)` consisting of sequences that are eventually zero. -/
@[expose] def eventuallyZeroL2Submodule : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) where
  carrier := {x : lp (fun _ : ℕ ↦ ℝ) 2 | ∃ N : ℕ, ∀ k : ℕ, N ≤ k → x k = 0}
  zero_mem' := ⟨0, fun _ _ ↦ rfl⟩
  add_mem' {x y} hx hy := by
    rcases hx with ⟨Nx, hNx⟩; rcases hy with ⟨Ny, hNy⟩
    exact ⟨max Nx Ny, fun k hk ↦ by
      simp [hNx k ((le_max_left Nx Ny).trans hk), hNy k ((le_max_right Nx Ny).trans hk)]⟩
  smul_mem' c {x} hx := by rcases hx with ⟨N, hN⟩; exact ⟨N, fun k hk ↦ by simp [hN k hk]⟩

/-- Characterization of membership in `eventuallyZeroL2Submodule`. -/
@[simp] theorem mem_eventuallyZeroL2Submodule_iff {x : lp (fun _ : ℕ ↦ ℝ) 2} :
    x ∈ eventuallyZeroL2Submodule ↔ ∃ N : ℕ, ∀ k : ℕ, N ≤ k → x k = 0 := Iff.rfl

private theorem two_pow_add_le_two_pow (n j : ℕ) : 2 ^ (n + 1) + j ≤ 2 ^ (n + 1 + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have : 1 ≤ 2 ^ (n + 1 + j) := Nat.one_le_two_pow
    have h2 : 2 ^ (n + 1 + (j + 1)) = 2 ^ (n + 1 + j) + 2 ^ (n + 1 + j) := by ring
    omega

private noncomputable def doublyExpL2Limit : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun k : ℕ ↦ (2 : ℝ) ^ (-(2 ^ (k + 1) : ℤ)), by
    refine memℓp_gen (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)))
    have h0 : 0 ≤ (2 : ℝ) ^ (-(2 ^ (k + 1) : ℤ)) := by positivity
    have hk2 : k ≤ 2 ^ (k + 1) := by
      have := two_pow_add_le_two_pow 0 k; simp only [Nat.zero_add] at this
      rw [Nat.add_comm 1 k] at this; omega
    have hle : (2 : ℝ) ^ (-(2 ^ (k + 1) : ℤ)) ≤ (1 / 2 : ℝ) ^ k := by
      rw [zpow_neg, one_div, inv_pow]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hk2)
    have hsq := pow_le_pow_left₀ h0 hle 2
    have h2 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_of_nonneg h0]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]⟩

/-- `eventuallyZeroL2Submodule` is not complete (even though it is an inner product space and
hence `UniformConvexSpace`). -/
theorem not_completeSpace_eventuallyZeroL2Submodule :
    ¬ CompleteSpace eventuallyZeroL2Submodule := by
  intro hcomp
  let u : ℕ → eventuallyZeroL2Submodule := fun N ↦
    ⟨∑ k ∈ Finset.range N, lp.single 2 k ((2 : ℝ) ^ (-(2 ^ (k + 1) : ℤ))),
      ⟨N, fun m hm ↦ by
        simp only [lp.coeFn_sum, Finset.sum_apply, lp.single_apply]
        exact Finset.sum_eq_zero fun k hk ↦
          Pi.single_eq_of_ne (by rw [Finset.mem_range] at hk; omega) _⟩⟩
  have htend_amb : Tendsto (fun N : ℕ ↦ (u N : lp (fun _ : ℕ ↦ ℝ) 2)) atTop
      (𝓝 doublyExpL2Limit) :=
    (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) doublyExpL2Limit).tendsto_sum_nat
  have hcauchy : CauchySeq u := by
    have hcamb := htend_amb.cauchySeq; rw [Metric.cauchySeq_iff] at hcamb ⊢; exact hcamb
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hleq : (l : lp (fun _ : ℕ ↦ ℝ) 2) = doublyExpL2Limit :=
    tendsto_nhds_unique ((eventuallyZeroL2Submodule.subtypeL.continuous.tendsto l).comp hl)
      htend_amb
  obtain ⟨N, hN⟩ := l.2; have hzero : doublyExpL2Limit N = 0 := by rw [← hleq]; exact hN N le_rfl
  have hpos : 0 < doublyExpL2Limit N := by dsimp [doublyExpL2Limit]; positivity
  linarith

/-- The scaling coefficient `c_n = n * (1 + 10 / Real.log (Real.log (10 * n)))` (`n ≥ 1`, `c_0 = 0`)
from Example 4.3 of `arXiv:2411.17380v1`. -/
@[expose] noncomputable def incompleteFeketeFailCoeff (n : ℕ) : ℝ :=
  if n = 0 then 0 else (n : ℝ) * (1 + 10 / Real.log (Real.log (10 * (n : ℝ))))

theorem incompleteFeketeFailCoeff_of_pos {n : ℕ} (hn : 1 ≤ n) :
    incompleteFeketeFailCoeff n = (n : ℝ) * (1 + 10 / Real.log (Real.log (10 * (n : ℝ)))) := by
  simp [incompleteFeketeFailCoeff, Nat.ne_of_gt hn]

/-- The sequence `v_n ∈ eventuallyZeroL2Submodule` (`n ≥ 1`, `v_0 = 0`) whose `k`-th coordinate
(`0 ≤ k < n`) is `c_n / 2 ^ (2 ^ (k + 1))`. -/
@[expose] noncomputable def incompleteUniformlyConvexFeketeFailSeq (n : ℕ) :
    eventuallyZeroL2Submodule :=
  ⟨∑ k ∈ Finset.range n,
      lp.single 2 k (incompleteFeketeFailCoeff n * (2 : ℝ) ^ (-(2 ^ (k + 1) : ℤ))),
    ⟨n, fun m hm ↦ by
      simp only [lp.coeFn_sum, Finset.sum_apply, lp.single_apply]
      exact Finset.sum_eq_zero fun k hk ↦
        Pi.single_eq_of_ne (by rw [Finset.mem_range] at hk; omega) _⟩⟩

/-- Coordinate formula for `incompleteUniformlyConvexFeketeFailSeq n`. -/
@[simp] theorem incompleteUniformlyConvexFeketeFailSeq_apply (n k : ℕ) :
    (incompleteUniformlyConvexFeketeFailSeq n : lp (fun _ : ℕ ↦ ℝ) 2) k =
      if k < n then incompleteFeketeFailCoeff n * (2 : ℝ) ^ (-(2 ^ (k + 1) : ℤ)) else 0 := by
  simp only [incompleteUniformlyConvexFeketeFailSeq, lp.coeFn_sum, Finset.sum_apply,
    lp.single_apply, Finset.sum_pi_single, Finset.mem_range]

private noncomputable def doublyExpTailSum (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, ((2 : ℝ) ^ (-(2 ^ (k + 1) : ℤ))) ^ 2

private theorem doublyExpTailSum_mono {n m : ℕ} (hnm : n ≤ m) :
    doublyExpTailSum n ≤ doublyExpTailSum m :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnm) fun _ _ _ ↦ sq_nonneg _

private theorem doublyExpTailSum_sub_le {n m : ℕ} (hnm : n ≤ m) :
    doublyExpTailSum m - doublyExpTailSum n ≤
      (4 / 3 : ℝ) * ((2 : ℝ) ^ (-(2 ^ (n + 1) : ℤ))) ^ 2 := by
  rw [doublyExpTailSum, doublyExpTailSum, ← Finset.sum_Ico_eq_sub _ hnm,
    Finset.sum_Ico_eq_sum_range]
  have hterm : ∀ j : ℕ, ((2 : ℝ) ^ (-(2 ^ (n + j + 1) : ℤ))) ^ 2 ≤
      ((2 : ℝ) ^ (-(2 ^ (n + 1) : ℤ))) ^ 2 * (1 / 4 : ℝ) ^ j := fun j ↦ by
    have hexp : 2 ^ (n + 1) + j ≤ 2 ^ (n + j + 1) := by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using two_pow_add_le_two_pow n j
    have hinv : ((2 : ℝ) ^ (2 ^ (n + j + 1)))⁻¹ ≤ ((2 : ℝ) ^ (2 ^ (n + 1) + j))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hexp)
    have hq : ((2 : ℝ) ^ j)⁻¹ ^ 2 = (1 / 4 : ℝ) ^ j := by
      rw [← inv_pow, ← pow_mul, mul_comm j 2, pow_mul]; norm_num [one_div]
    calc ((2 : ℝ) ^ (-(2 ^ (n + j + 1) : ℤ))) ^ 2
      _ ≤ ((2 : ℝ) ^ (2 ^ (n + 1) + j))⁻¹ ^ 2 := by
          rw [zpow_neg]; exact pow_le_pow_left₀ (by positivity) hinv 2
      _ = ((2 : ℝ) ^ (2 ^ (n + 1)))⁻¹ ^ 2 * ((2 : ℝ) ^ j)⁻¹ ^ 2 := by rw [pow_add, mul_inv, mul_pow]
      _ = ((2 : ℝ) ^ (-(2 ^ (n + 1) : ℤ))) ^ 2 * (1 / 4 : ℝ) ^ j := by
          simp only [zpow_neg, hq]; norm_cast
  have hgeom : ∑ j ∈ Finset.range (m - n), (1 / 4 : ℝ) ^ j ≤ 4 / 3 := by
    induction (m - n) with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ', pow_zero]; simp_rw [pow_succ']; rw [← Finset.mul_sum]; linarith
  calc ∑ j ∈ Finset.range (m - n), ((2 : ℝ) ^ (-(2 ^ (n + j + 1) : ℤ))) ^ 2
    _ ≤ ((2 : ℝ) ^ (-(2 ^ (n + 1) : ℤ))) ^ 2 * ∑ j ∈ Finset.range (m - n), (1 / 4 : ℝ) ^ j := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ hterm j
    _ ≤ (4 / 3 : ℝ) * ((2 : ℝ) ^ (-(2 ^ (n + 1) : ℤ))) ^ 2 := by
        nlinarith [sq_nonneg ((2 : ℝ) ^ (-(2 ^ (n + 1) : ℤ)))]

private theorem norm_sq_incompleteSeq (n : ℕ) :
    ‖incompleteUniformlyConvexFeketeFailSeq n‖ ^ 2 =
      (incompleteFeketeFailCoeff n) ^ 2 * doublyExpTailSum n := by
  have h := lp.norm_sum_single (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    (fun k : ℕ ↦ incompleteFeketeFailCoeff n * (2 : ℝ) ^ (-(2 ^ (k + 1) : ℤ))) (Finset.range n)
  change ‖(incompleteUniformlyConvexFeketeFailSeq n : lp (fun _ : ℕ ↦ ℝ) 2)‖ ^ 2 = _
  dsimp [incompleteUniformlyConvexFeketeFailSeq] at h ⊢
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, sq_abs] at h
  rw [h, doublyExpTailSum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_pow _ _ 2

private theorem norm_sq_incompleteSeq_add {n m : ℕ} (hnm : n ≤ m) :
    ‖incompleteUniformlyConvexFeketeFailSeq n + incompleteUniformlyConvexFeketeFailSeq m‖ ^ 2 =
      (incompleteFeketeFailCoeff n + incompleteFeketeFailCoeff m) ^ 2 * doublyExpTailSum n +
        (incompleteFeketeFailCoeff m) ^ 2 * (doublyExpTailSum m - doublyExpTailSum n) := by
  let v := incompleteUniformlyConvexFeketeFailSeq; let c := incompleteFeketeFailCoeff
  have hrepr : ((v n + v m : eventuallyZeroL2Submodule) : lp (fun _ : ℕ ↦ ℝ) 2) =
      ∑ k ∈ Finset.range m, lp.single 2 k
        ((if k < n then c n + c m else c m) * (2 : ℝ) ^ (-(2 ^ (k + 1) : ℤ))) := by
    ext k; simp only [Submodule.coe_add, lp.coeFn_add, Pi.add_apply, lp.coeFn_sum,
      Finset.sum_apply, lp.single_apply, Finset.sum_pi_single, Finset.mem_range]
    split_ifs with h1 h2
    · simp [v, c, h1, h2, add_mul]
    · simp [v, c, h1, h2]
    · simp [v, h1, show ¬ k < n by omega]
  change ‖((v n + v m : eventuallyZeroL2Submodule) : lp (fun _ : ℕ ↦ ℝ) 2)‖ ^ 2 = _
  have h := lp.norm_sum_single (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    (fun k : ℕ ↦ (if k < n then c n + c m else c m) * (2 : ℝ) ^ (-(2 ^ (k + 1) : ℤ)))
    (Finset.range m)
  rw [hrepr]; simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at h
  rw [h, ← Finset.sum_range_add_sum_Ico _ hnm, doublyExpTailSum, doublyExpTailSum,
    ← Finset.sum_Ico_eq_sub _ hnm, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_range] at hk; simp [c, hk, mul_pow]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk; simp [c, not_lt.mpr hk.1, mul_pow]

private noncomputable def invLogLogTen (x : ℝ) : ℝ := 1 / Real.log (Real.log (10 * x))
private noncomputable def coeffFactor (x : ℝ) : ℝ := 1 + 10 * invLogLogTen x

private theorem coeffFactor_eq (x : ℝ) :
    1 + 10 / Real.log (Real.log (10 * x)) = coeffFactor x := by
  dsimp [coeffFactor, invLogLogTen]; ring

private theorem log_gt_of_div_exp {x lo : ℝ} (hx : 0 < x)
    (hlo : Real.exp 1 / x < 2 - lo) : lo < Real.log x := by
  have hdiv : Real.log x = 1 + Real.log (x / Real.exp 1) := by
    rw [Real.log_div hx.ne' (Real.exp_ne_zero 1), Real.log_exp]; ring
  have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hx (Real.exp_pos 1))
  rw [inv_div] at h1; linarith

private theorem log_lt_of_div_exp {x hi : ℝ} (hx : 0 < x)
    (hhi : x / Real.exp 1 < hi) : Real.log x < hi := by
  have hdiv : Real.log x = 1 + Real.log (x / Real.exp 1) := by
    rw [Real.log_div hx.ne' (Real.exp_ne_zero 1), Real.log_exp]; ring
  linarith [Real.log_le_sub_one_of_pos (div_pos hx (Real.exp_pos 1))]

private theorem log_ten_bounds : 2.3025 < Real.log 10 ∧ Real.log 10 < 2.3026 := by
  rw [Real.log_ten_eq]; constructor <;>
    linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]

private theorem log_twenty_bounds : 2.9956 < Real.log 20 ∧ Real.log 20 < 2.9958 := by
  rw [show Real.log 20 = Real.log 2 + Real.log 10 by norm_num [← Real.log_mul]]; constructor <;>
    linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, log_ten_bounds.1, log_ten_bounds.2]

private theorem log_log_ten_bounds :
    0.819 < Real.log (Real.log 10) ∧ Real.log (Real.log 10) < 0.8471 := by
  have hlo := log_gt_of_div_exp (x := 2.3025) (lo := 0.819) (by norm_num)
    (by rw [div_lt_iff₀ (by norm_num)]; linarith [Real.exp_one_lt_d9])
  have hhi := log_lt_of_div_exp (x := 2.3026) (hi := 0.8471) (by norm_num)
    (by rw [div_lt_iff₀ (Real.exp_pos 1)]; linarith [Real.exp_one_gt_d9])
  exact ⟨hlo.trans (Real.log_lt_log (by norm_num) log_ten_bounds.1),
    (Real.log_lt_log (by linarith [log_ten_bounds.1]) log_ten_bounds.2).trans hhi⟩

private theorem log_log_twenty_bounds :
    1.092 < Real.log (Real.log 20) ∧ Real.log (Real.log 20) < 1.1021 := by
  have hlo := log_gt_of_div_exp (x := 2.9956) (lo := 1.092) (by norm_num)
    (by rw [div_lt_iff₀ (by norm_num)]; linarith [Real.exp_one_lt_d9])
  have hhi := log_lt_of_div_exp (x := 2.9958) (hi := 1.1021) (by norm_num)
    (by rw [div_lt_iff₀ (Real.exp_pos 1)]; linarith [Real.exp_one_gt_d9])
  exact ⟨hlo.trans (Real.log_lt_log (by norm_num) log_twenty_bounds.1),
    (Real.log_lt_log (by linarith [log_twenty_bounds.1]) log_twenty_bounds.2).trans hhi⟩

private theorem invLogLogTen_one_sub_two_gt : (1 / 4 : ℝ) < invLogLogTen 1 - invLogLogTen 2 := by
  have h1 : (1 / 0.8471 : ℝ) < invLogLogTen 1 := by
    dsimp [invLogLogTen]; rw [mul_one]
    exact one_div_lt_one_div_of_lt (by linarith [log_log_ten_bounds.1]) log_log_ten_bounds.2
  have h2 : invLogLogTen 2 < (1 / 1.092 : ℝ) := by
    dsimp [invLogLogTen]; rw [show (10 : ℝ) * 2 = 20 by norm_num]
    exact one_div_lt_one_div_of_lt (by norm_num) log_log_twenty_bounds.1
  linarith

private theorem invLogLogTen_two_sub_four_gt : (1 / 9 : ℝ) < invLogLogTen 2 - invLogLogTen 4 := by
  have h2 : (1 / 1.1021 : ℝ) < invLogLogTen 2 := by
    dsimp [invLogLogTen]; rw [show (10 : ℝ) * 2 = 20 by norm_num]
    exact one_div_lt_one_div_of_lt (by linarith [log_log_twenty_bounds.1]) log_log_twenty_bounds.2
  have h40 : 3.6887 < Real.log 40 := by
    rw [show Real.log 40 = Real.log 2 + Real.log 20 by norm_num [← Real.log_mul]]
    linarith [Real.log_two_gt_d9, log_twenty_bounds.1]
  have h4 : invLogLogTen 4 < (1 / 1.263 : ℝ) := by
    dsimp [invLogLogTen]; rw [show (10 : ℝ) * 4 = 40 by norm_num]
    exact one_div_lt_one_div_of_lt (by norm_num) ((log_gt_of_div_exp (x := 3.6887) (lo := 1.263)
      (by norm_num) (by rw [div_lt_iff₀ (by norm_num)]; linarith [Real.exp_one_lt_d9])).trans
      (Real.log_lt_log (by norm_num) h40))
  linarith

private theorem log_ten_mul_gt_two {x : ℝ} (hx : 1 ≤ x) : 2.3025 < Real.log (10 * x) :=
  log_ten_bounds.1.trans_le (Real.log_le_log (by norm_num) (by linarith))

private theorem log_log_ten_mul_gt {x : ℝ} (hx : 1 ≤ x) : 0.819 < Real.log (Real.log (10 * x)) :=
  log_log_ten_bounds.1.trans_le
    (Real.log_le_log (by linarith [log_ten_bounds.1])
      (Real.log_le_log (by norm_num) (by linarith)))

private theorem invLogLogTen_antitone {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    invLogLogTen y ≤ invLogLogTen x :=
  one_div_le_one_div_of_le (by linarith [log_log_ten_mul_gt hx])
    (Real.log_le_log (by linarith [log_ten_mul_gt_two hx])
      (Real.log_le_log (by linarith) (by linarith)))

private theorem coeffFactor_ge_one {x : ℝ} (hx : 1 ≤ x) : 1 ≤ coeffFactor x := by
  have : 0 < invLogLogTen x := one_div_pos.mpr (by linarith [log_log_ten_mul_gt hx])
  dsimp [coeffFactor]; linarith

private theorem coeffFactor_antitone {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    coeffFactor y ≤ coeffFactor x := by
  dsimp [coeffFactor]; linarith [invLogLogTen_antitone hx hxy]

private theorem coeffFactor_le_fourteen {x : ℝ} (hx : 1 ≤ x) : coeffFactor x ≤ 14 := by
  have hle := coeffFactor_antitone le_rfl hx
  have h1 : invLogLogTen 1 < 1 / 0.819 := by
    dsimp [invLogLogTen]; rw [mul_one]
    exact one_div_lt_one_div_of_lt (by norm_num) log_log_ten_bounds.1
  dsimp [coeffFactor] at hle ⊢; linarith

private theorem coeffFactor_double_ge_half {x : ℝ} (hx : 1 ≤ x) :
    coeffFactor x / 2 ≤ coeffFactor (2 * x) := by
  set A := Real.log (10 * x)
  have hA : 2.3025 < A := log_ten_mul_gt_two hx
  have hlogA : 0.819 < Real.log A := log_log_ten_mul_gt hx
  have h2x_pos : 0 < Real.log (10 * (2 * x)) := by
    linarith [log_ten_mul_gt_two (by linarith : 1 ≤ 2 * x)]
  have hlogB_pos : 0 < Real.log (Real.log (10 * (2 * x))) := by
    linarith [log_log_ten_mul_gt (by linarith : 1 ≤ 2 * x)]
  have h2x : Real.log (10 * (2 * x)) < 2 * A := by
    rw [show 10 * (2 * x) = 2 * (10 * x) by ring, Real.log_mul (by norm_num) (by linarith)]
    linarith [Real.log_two_lt_d9]
  have hlog2A : Real.log (2 * A) < 2 * Real.log A := by
    rw [Real.log_mul (by norm_num) (by linarith)]; linarith [Real.log_two_lt_d9]
  have hinv : invLogLogTen x / 2 ≤ invLogLogTen (2 * x) := by
    dsimp [invLogLogTen]; rw [div_div, mul_comm (Real.log A) 2]
    exact one_div_le_one_div_of_le hlogB_pos ((Real.log_lt_log h2x_pos h2x).le.trans hlog2A.le)
  dsimp [coeffFactor]; linarith

private theorem invLogLogTen_sub_double_gt {x : ℝ} (hx : 1 ≤ x) :
    1 / (2 * (Real.log (10 * x)) ^ 3) < invLogLogTen x - invLogLogTen (2 * x) := by
  set A := Real.log (10 * x); set B := Real.log (10 * (2 * x))
  have hA : 2.3025 < A := log_ten_mul_gt_two hx
  have hlogA : 0.819 < Real.log A := log_log_ten_mul_gt hx
  have hB_eq : B = A + Real.log 2 := by
    dsimp [B, A]; rw [show 10 * (2 * x) = 2 * (10 * x) by ring]
    rw [Real.log_mul (by norm_num) (by linarith)]; ring
  have hB_pos : 0 < B := by linarith [Real.log_two_gt_d9]
  have hlogB : 0 < Real.log B := by
    linarith [Real.log_le_log (by linarith) (show A ≤ B by linarith [Real.log_two_gt_d9])]
  have hdiff_log : 1 / (4 * A) < Real.log B - Real.log A := by
    have hdiv : Real.log B - Real.log A = Real.log (1 + Real.log 2 / A) := by
      rw [← Real.log_div hB_pos.ne' (by linarith), hB_eq, add_div, div_self (by linarith)]
    have h1 := Real.one_sub_inv_le_log_of_pos (by positivity : 0 < 1 + Real.log 2 / A)
    have hfrac : 1 / (4 * A) < 1 - (1 + Real.log 2 / A)⁻¹ := by
      have ht1 : Real.log 2 / A < 1 := by
        rw [div_lt_one (by linarith)]; linarith [Real.log_two_lt_d9]
      have hrew : 1 - (1 + Real.log 2 / A)⁻¹ = (Real.log 2 / A) / (1 + Real.log 2 / A) := by
        field_simp; ring
      rw [hrew, div_lt_div_iff₀ (by positivity) (by positivity : 0 < 1 + Real.log 2 / A)]
      have hmul : (1 / 2 : ℝ) < Real.log 2 / A * A := by
        rw [div_mul_cancel₀ _ (by linarith)]; linarith [Real.log_two_gt_d9]
      nlinarith
    linarith
  have hdiff' : 1 < (Real.log B - Real.log A) * (4 * A) := by
    rwa [div_lt_iff₀ (by positivity)] at hdiff_log
  have hlogA_half : Real.log A ≤ A / 2 := by
    have hdiv : Real.log A = Real.log 2 + Real.log (A / 2) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]; ring_nf
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < A / 2), Real.log_two_lt_d9]
  have hlogB_le : Real.log B ≤ A := by
    have h2 := Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by linarith : A ≠ 0)
    linarith [Real.log_le_log hB_pos (show B ≤ 2 * A by linarith [Real.log_two_lt_d9]),
      Real.log_two_lt_d9]
  have hprod : Real.log A * Real.log B ≤ A ^ 2 / 2 := by nlinarith [sq_nonneg A]
  have hstep : A ^ 2 / 2 < (Real.log B - Real.log A) * (2 * A ^ 3) := by
    nlinarith [sq_pos_of_pos (show 0 < A by linarith)]
  dsimp [invLogLogTen]; change 1 / (2 * A ^ 3) < 1 / Real.log A - 1 / Real.log B
  rw [div_sub_div 1 1 (by linarith) hlogB.ne', one_mul, mul_one,
    div_lt_div_iff₀ (by positivity) (by positivity)]; linarith

private theorem nat_le_two_pow_sq (m : ℕ) : (m : ℝ) ≤ ((2 : ℝ) ^ m) ^ 2 := by
  have hm1 : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast le_of_lt Nat.lt_two_pow_self
  have hm2 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num); nlinarith

private theorem four_pow_two_pow_ge_mul_sq {n : ℕ} (hn : 3 ≤ n) :
    46000 * (n : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (2 ^ (n + 1))) ^ 2 := by
  have hexp : 2 * n + 10 ≤ 2 ^ (n + 1) := by
    induction hn with
    | refl => norm_num
    | @step k hk ih =>
      have h1 : 2 ≤ 2 ^ (k + 1) := le_trans (by norm_num)
        (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ k + 1))
      have h2 : 2 ^ (k + 1 + 1) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
      omega
  have hsq : (n : ℝ) ^ 2 ≤ (16 : ℝ) ^ n := by
    clear hexp
    induction hn with
    | refl => norm_num
    | @step k hk ih =>
      have hk3 : (3 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
      rw [Nat.cast_add_one, pow_succ (16 : ℝ) k]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 16) k]
  calc 46000 * (n : ℝ) ^ 2
    _ ≤ (4 : ℝ) ^ 10 * (16 : ℝ) ^ n := by
        have : (46000 : ℝ) ≤ (4 : ℝ) ^ 10 := by norm_num
        nlinarith
    _ = ((2 : ℝ) ^ (2 * n + 10)) ^ 2 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, show (4 : ℝ) = 2 ^ 2 by norm_num,
          ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
    _ ≤ ((2 : ℝ) ^ (2 ^ (n + 1))) ^ 2 := by gcongr; norm_num

private theorem m_tail_le_n_tail {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    (m : ℝ) * ((2 : ℝ) ^ (-(2 ^ (m + 1) : ℤ))) ^ 2 ≤
      (n : ℝ) * ((2 : ℝ) ^ (-(2 ^ (n + 1) : ℤ))) ^ 2 := by
  by_cases heq : n = m
  · subst heq; exact le_rfl
  · have hlt : n < m := lt_of_le_of_ne hnm heq
    have hexp : 2 ^ (n + 1) + m ≤ 2 ^ (m + 1) := by
      have h1 : 2 ^ (n + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : m ≤ 2 ^ m := le_of_lt Nat.lt_two_pow_self
      have h3 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
      omega
    have hpow4 : (m : ℝ) * ((2 : ℝ) ^ (2 ^ (n + 1))) ^ 2 ≤ ((2 : ℝ) ^ (2 ^ (m + 1))) ^ 2 := by
      have h2 := nat_le_two_pow_sq m
      calc (m : ℝ) * ((2 : ℝ) ^ (2 ^ (n + 1))) ^ 2
        _ ≤ ((2 : ℝ) ^ m) ^ 2 * ((2 : ℝ) ^ (2 ^ (n + 1))) ^ 2 := by gcongr
        _ = ((2 : ℝ) ^ (2 ^ (n + 1) + m)) ^ 2 := by rw [pow_add]; ring
        _ ≤ ((2 : ℝ) ^ (2 ^ (m + 1))) ^ 2 := by gcongr; norm_num
    have hdiv : (m : ℝ) * ((2 : ℝ) ^ (-(2 ^ (m + 1) : ℤ))) ^ 2 ≤
        ((2 : ℝ) ^ (-(2 ^ (n + 1) : ℤ))) ^ 2 := by
      rw [zpow_neg, inv_pow, ← one_div, zpow_neg, inv_pow, ← one_div, mul_one_div,
        div_le_div_iff₀ (by positivity) (by positivity), one_mul]; exact hpow4
    have hnr : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    nlinarith [show (0 : ℝ) ≤ ((2 : ℝ) ^ (-(2 ^ (n + 1) : ℤ))) ^ 2 by positivity]

private theorem m_tail_le_one_tail_of_two {m : ℕ} (hm : 2 ≤ m) :
    (m : ℝ) * ((2 : ℝ) ^ (-(2 ^ (m + 1) : ℤ))) ^ 2 ≤
      (1 / 128 : ℝ) * ((2 : ℝ) ^ (-(2 ^ (1 + 1) : ℤ))) ^ 2 := by
  rw [show ((2 : ℝ) ^ (-(2 ^ (1 + 1) : ℤ))) ^ 2 = 1 / 256 by norm_num]
  rcases eq_or_ne m 2 with rfl | hm3_ne
  · norm_num
  · have hm3 : 3 ≤ m := by omega
    have hexp : 8 + m ≤ 2 ^ (m + 1) := by
      clear hm hm3_ne
      induction hm3 with
      | refl => norm_num
      | @step k hk ih =>
        have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
        have h2 : 2 ^ (k + 1 + 1) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
        omega
    have hpow4 : 32768 * (m : ℝ) ≤ ((2 : ℝ) ^ (2 ^ (m + 1))) ^ 2 := by
      have h2 := nat_le_two_pow_sq m
      calc 32768 * (m : ℝ) ≤ 65536 * ((2 : ℝ) ^ m) ^ 2 := by nlinarith
        _ = ((2 : ℝ) ^ (8 + m)) ^ 2 := by rw [pow_add]; ring
        _ ≤ ((2 : ℝ) ^ (2 ^ (m + 1))) ^ 2 := by gcongr; norm_num
    have hmul := mul_le_mul_of_nonneg_right hpow4
      (by positivity : 0 ≤ ((2 : ℝ) ^ (-(2 ^ (m + 1) : ℤ))) ^ 2)
    have h3 : ((2 : ℝ) ^ (2 ^ (m + 1))) ^ 2 * ((2 : ℝ) ^ (-(2 ^ (m + 1) : ℤ))) ^ 2 = 1 := by
      rw [zpow_neg, inv_pow]; exact mul_inv_cancel₀ (by positivity)
    linarith [show (32768 * (m : ℝ)) * ((2 : ℝ) ^ (-(2 ^ (m + 1) : ℤ))) ^ 2 =
      (m : ℝ) * ((2 : ℝ) ^ (-(2 ^ (m + 1) : ℤ))) ^ 2 * 32768 by ring]

private theorem algebraic_norm_sq_bound
    {nr mr cn cm cnm Sn Sm Snm Hm gd tn tm β : ℝ}
    (hnr : 1 ≤ nr) (hmr : 1 ≤ mr) (hSn : 1 / 16 ≤ Sn) (hHm : 1 ≤ Hm) (hgd : 0 ≤ gd)
    (hSn_le_Sm : Sn ≤ Sm) (hSm_le_Snm : Sm ≤ Snm)
    (hsub_c : 10 * nr * gd ≤ cn + cm - cnm) (hsum_c : (5 / 4) * mr * Hm ≤ cn + cm + cnm)
    (hcm_sub : cnm - cm ≤ nr * Hm) (hcm_add0 : 0 ≤ cnm + cm) (hcm_add : cnm + cm ≤ 3 * mr * Hm)
    (hcnm0 : 0 ≤ cnm) (hcnm_le : cnm ≤ 2 * mr * Hm)
    (htail_mn : Sm - Sn ≤ (4 / 3) * tn) (htail_nmm : Snm - Sm ≤ (4 / 3) * tm)
    (hm_tail : mr * tm ≤ β * nr * tn) (hkey : (4 + (16 / 3) * β) * Hm * tn ≤ (25 / 32) * gd) :
    cnm ^ 2 * Snm ≤ (cn + cm) ^ 2 * Sn + cm ^ 2 * (Sm - Sn) := by
  have hnr0 : 0 ≤ nr := by linarith
  have hmr0 : 0 ≤ mr := by linarith
  have hpos_term : (25 / 32) * nr * mr * Hm * gd ≤ ((cn + cm) ^ 2 - cnm ^ 2) * Sn := by
    have hsq : (cn + cm) ^ 2 - cnm ^ 2 = (cn + cm - cnm) * (cn + cm + cnm) := by ring
    have hfac : 10 * nr * gd * ((5 / 4) * mr * Hm) ≤ (cn + cm) ^ 2 - cnm ^ 2 := by
      rw [hsq]; exact mul_le_mul hsub_c hsum_c
        (mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 5 / 4) hmr0) (by linarith))
        (le_trans (mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 10) hnr0) hgd) hsub_c)
    nlinarith [show 0 ≤ 10 * nr * gd * ((5 / 4) * mr * Hm) by positivity]
  have hneg1 : (cnm ^ 2 - cm ^ 2) * (Sm - Sn) ≤ 4 * nr * mr * Hm ^ 2 * tn := by
    have hsq : cnm ^ 2 - cm ^ 2 = (cnm - cm) * (cnm + cm) := by ring
    have hfac : (cnm ^ 2 - cm ^ 2) * (Sm - Sn) ≤ (nr * Hm) * (3 * mr * Hm) * ((4 / 3) * tn) := by
      rw [hsq]; exact mul_le_mul (mul_le_mul hcm_sub hcm_add hcm_add0 (by positivity))
        htail_mn (sub_nonneg.mpr hSn_le_Sm) (by positivity)
    linarith [show (nr * Hm) * (3 * mr * Hm) * ((4 / 3) * tn) = 4 * nr * mr * Hm ^ 2 * tn by ring]
  have hneg2 : cnm ^ 2 * (Snm - Sm) ≤ (16 / 3) * β * nr * mr * Hm ^ 2 * tn := by
    have h1 := mul_le_mul (pow_le_pow_left₀ hcnm0 hcnm_le 2) htail_nmm
      (sub_nonneg.mpr hSm_le_Snm) (by positivity)
    have h2 : (2 * mr * Hm) ^ 2 * ((4 / 3) * tm) = (16 / 3) * mr * Hm ^ 2 * (mr * tm) := by ring
    have h3 : (16 / 3) * mr * Hm ^ 2 * (mr * tm) ≤ (16 / 3) * mr * Hm ^ 2 * (β * nr * tn) :=
      mul_le_mul_of_nonneg_left hm_tail
        (mul_nonneg (mul_nonneg (by positivity) hmr0) (sq_nonneg Hm))
    linarith [show (16 / 3) * mr * Hm ^ 2 * (β * nr * tn) =
      (16 / 3) * β * nr * mr * Hm ^ 2 * tn by ring]
  have hmul : (4 + (16 / 3) * β) * nr * mr * Hm ^ 2 * tn ≤ (25 / 32) * nr * mr * Hm * gd := by
    have h := mul_le_mul_of_nonneg_left hkey (by positivity : 0 ≤ nr * mr * Hm); linarith
  have hid : (cn + cm) ^ 2 * Sn + cm ^ 2 * (Sm - Sn) - cnm ^ 2 * Snm =
      ((cn + cm) ^ 2 - cnm ^ 2) * Sn - (cnm ^ 2 - cm ^ 2) * (Sm - Sn) -
        cnm ^ 2 * (Snm - Sm) := by ring
  linarith

private theorem key_gap_ineq_ge_two {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    (4 + (16 / 3) * (1 : ℝ)) * coeffFactor m * ((2 : ℝ) ^ (-(2 ^ (n + 1) : ℤ))) ^ 2 ≤
      (25 / 32 : ℝ) * (invLogLogTen n - invLogLogTen (2 * n)) := by
  have hnr : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hHm : coeffFactor m ≤ 14 := coeffFactor_le_fourteen (Nat.one_le_cast.mpr hm)
  rcases eq_or_ne n 2 with rfl | hn2_ne
  · have ht2 : ((2 : ℝ) ^ (-(2 ^ (2 + 1) : ℤ))) ^ 2 = 1 / 65536 := by norm_num
    have hg24 := invLogLogTen_two_sub_four_gt; rw [ht2]; norm_num; linarith
  have hn3 : 3 ≤ n := by omega
  have hlog_pos : 0 < Real.log (10 * (n : ℝ)) := by linarith [log_ten_mul_gt_two hnr]
  have hlog_bound : (Real.log (10 * (n : ℝ))) ^ 3 ≤ 27 * (n : ℝ) ^ 2 := by
    have hsq_sqrt : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (by linarith)
    have h1_sqrt : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by simpa using Real.sqrt_le_sqrt hnr
    have hsqrt_le_n : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by nlinarith
    have hlogn : Real.log (10 * (n : ℝ)) ≤ 3 * Real.sqrt (n : ℝ) := by
      have hsq : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
        rw [Real.sqrt_eq_rpow, Real.log_rpow (by positivity)]; ring
      rw [Real.log_mul (by norm_num) (by positivity)]
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < Real.sqrt (n : ℝ)),
        log_ten_bounds.2]
    calc (Real.log (10 * (n : ℝ))) ^ 3
      _ ≤ (3 * Real.sqrt (n : ℝ)) ^ 3 := pow_le_pow_left₀ hlog_pos.le hlogn 3
      _ = 27 * (Real.sqrt (n : ℝ)) ^ 2 * Real.sqrt (n : ℝ) := by ring
      _ ≤ 27 * (n : ℝ) * (n : ℝ) := by rw [hsq_sqrt]; gcongr
      _ = 27 * (n : ℝ) ^ 2 := by ring
  have hinv_lower : 1 / (54 * (n : ℝ) ^ 2) < invLogLogTen n - invLogLogTen (2 * n) := by
    refine lt_of_le_of_lt ?_ (invLogLogTen_sub_double_gt hnr)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have htail_upper : ((2 : ℝ) ^ (-(2 ^ (n + 1) : ℤ))) ^ 2 ≤ 1 / (46000 * (n : ℝ) ^ 2) := by
    rw [zpow_neg, inv_pow, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (four_pow_two_pow_ge_mul_sq hn3)
  have hleft : (4 + (16 / 3) * (1 : ℝ)) * coeffFactor m * ((2 : ℝ) ^ (-(2 ^ (n + 1) : ℤ))) ^ 2 ≤
      (28 / 3 : ℝ) * 14 * (1 / (46000 * (n : ℝ) ^ 2)) :=
    mul_le_mul (by linarith) htail_upper (by positivity) (by norm_num)
  have hright : (28 / 3 : ℝ) * 14 * (1 / (46000 * (n : ℝ) ^ 2)) ≤
      (25 / 32 : ℝ) * (1 / (54 * (n : ℝ) ^ 2)) := by
    rw [mul_one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_pos_of_pos (show 0 < (n : ℝ) by linarith)]
  linarith

private theorem norm_sq_incompleteSeq_add_ge_of_le {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    ‖incompleteUniformlyConvexFeketeFailSeq (n + m)‖ ^ 2 ≤
      ‖incompleteUniformlyConvexFeketeFailSeq n +
        incompleteUniformlyConvexFeketeFailSeq m‖ ^ 2 := by
  rw [norm_sq_incompleteSeq (n + m), norm_sq_incompleteSeq_add hnm]
  have hm : 1 ≤ m := hn.trans hnm; have hnm1 : 1 ≤ n + m := le_add_right hn
  have hnr : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hmr : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hnmr : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hnm
  have hcn : incompleteFeketeFailCoeff n = (n : ℝ) * coeffFactor n := by
    simp only [incompleteFeketeFailCoeff_of_pos hn, coeffFactor_eq]
  have hcm : incompleteFeketeFailCoeff m = (m : ℝ) * coeffFactor m := by
    simp only [incompleteFeketeFailCoeff_of_pos hm, coeffFactor_eq]
  have hcnm : incompleteFeketeFailCoeff (n + m) =
      ((n : ℝ) + (m : ℝ)) * coeffFactor ((n : ℝ) + (m : ℝ)) := by
    have h := incompleteFeketeFailCoeff_of_pos hnm1
    rw [coeffFactor_eq] at h; exact_mod_cast h
  have hSn : (1 / 16 : ℝ) ≤ doublyExpTailSum n :=
    (show (1 / 16 : ℝ) = doublyExpTailSum 1 by simp [doublyExpTailSum]; norm_num).trans_le
      (doublyExpTailSum_mono hn)
  by_cases h11 : n = 1 ∧ m = 1
  · rcases h11 with ⟨rfl, rfl⟩
    have hS2 : doublyExpTailSum 2 = 17 / 256 := by
      simp [doublyExpTailSum, Finset.sum_range_succ]; norm_num
    have hc1 : 12.8 ≤ incompleteFeketeFailCoeff 1 := by
      have h1 : (1 / 0.8471 : ℝ) < invLogLogTen 1 := by
        dsimp [invLogLogTen]; rw [mul_one]
        exact one_div_lt_one_div_of_lt (by linarith [log_log_ten_bounds.1]) log_log_ten_bounds.2
      rw [hcn]; dsimp [coeffFactor]; norm_num; linarith
    have hc2 : incompleteFeketeFailCoeff 2 ≤ 20.4 := by
      have h2 : invLogLogTen 2 < (1 / 1.092 : ℝ) := by
        dsimp [invLogLogTen]; rw [show (10 : ℝ) * 2 = 20 by norm_num]
        exact one_div_lt_one_div_of_lt (by norm_num) log_log_twenty_bounds.1
      simp only [incompleteFeketeFailCoeff_of_pos (by norm_num : 1 ≤ 2), coeffFactor_eq]
      dsimp [coeffFactor]; norm_num; linarith
    have hc2_0 : 0 ≤ incompleteFeketeFailCoeff 2 := by
      simp only [incompleteFeketeFailCoeff_of_pos (by norm_num : 1 ≤ 2), coeffFactor_eq]
      have := coeffFactor_ge_one (by norm_num : (1 : ℝ) ≤ 2); norm_num; linarith
    rw [show doublyExpTailSum 1 = 1 / 16 by simp [doublyExpTailSum]; norm_num, hS2]; nlinarith
  · have hm2 : 2 ≤ m := by omega
    have hmr2 : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm2
    have hHm1 := coeffFactor_ge_one hmr
    have hHnm1 : 1 ≤ coeffFactor ((n : ℝ) + (m : ℝ)) := coeffFactor_ge_one (by linarith)
    have hsub_c : 10 * (n : ℝ) * (invLogLogTen n - invLogLogTen (2 * (n : ℝ))) ≤
        incompleteFeketeFailCoeff n + incompleteFeketeFailCoeff m -
          incompleteFeketeFailCoeff (n + m) := by
      rw [hcn, hcm, hcnm]
      have h1 := invLogLogTen_antitone (by linarith : 1 ≤ 2 * (n : ℝ))
        (by linarith : 2 * (n : ℝ) ≤ (n : ℝ) + (m : ℝ))
      have h2 := invLogLogTen_antitone hmr (by linarith : (m : ℝ) ≤ (n : ℝ) + (m : ℝ))
      dsimp [coeffFactor] at *; nlinarith
    have hsum_c : (5 / 4 : ℝ) * (m : ℝ) * coeffFactor m ≤
        incompleteFeketeFailCoeff n + incompleteFeketeFailCoeff m +
          incompleteFeketeFailCoeff (n + m) := by
      rw [hcn, hcm, hcnm]
      have hpos_cn : 0 ≤ (n : ℝ) * coeffFactor n := by nlinarith [coeffFactor_ge_one hnr]
      have hhalf : coeffFactor m / 2 ≤ coeffFactor ((n : ℝ) + (m : ℝ)) :=
        (coeffFactor_double_ge_half hmr).trans
          (coeffFactor_antitone (x := (n : ℝ) + (m : ℝ)) (y := 2 * (m : ℝ))
            (by linarith) (by linarith))
      nlinarith
    have hHnm_le := coeffFactor_antitone hmr (by linarith : (m : ℝ) ≤ (n : ℝ) + (m : ℝ))
    have hgd0 : 0 ≤ invLogLogTen n - invLogLogTen (2 * (n : ℝ)) := by
      have := invLogLogTen_antitone hnr (by linarith : (n : ℝ) ≤ 2 * (n : ℝ)); linarith
    rcases eq_or_ne n 1 with rfl | hn2_ne
    · refine algebraic_norm_sq_bound (β := 1 / 128) hnr hmr hSn hHm1 hgd0
        (doublyExpTailSum_mono hnm) (doublyExpTailSum_mono (Nat.le_add_left m 1)) hsub_c hsum_c
        (by rw [hcnm, hcm]; nlinarith) (by rw [hcnm, hcm]; nlinarith) (by rw [hcnm, hcm]; nlinarith)
        (by rw [hcnm]; nlinarith) (by rw [hcnm]; nlinarith)
        (doublyExpTailSum_sub_le hnm) (doublyExpTailSum_sub_le (Nat.le_add_left m 1))
        (by simpa using m_tail_le_one_tail_of_two hm2) ?_
      have hHm11 : coeffFactor m ≤ 11 := by
        have hle := coeffFactor_antitone (by norm_num : (1 : ℝ) ≤ 2) hmr2
        have h2 : invLogLogTen 2 < 1 / 1.092 := by
          dsimp [invLogLogTen]; rw [show (10 : ℝ) * 2 = 20 by norm_num]
          exact one_div_lt_one_div_of_lt (by norm_num) log_log_twenty_bounds.1
        dsimp [coeffFactor] at hle ⊢; linarith
      have ht1 : ((2 : ℝ) ^ (-(2 ^ (1 + 1) : ℤ))) ^ 2 = 1 / 256 := by norm_num
      have hg12 := invLogLogTen_one_sub_two_gt; rw [ht1]; norm_num; linarith
    · refine algebraic_norm_sq_bound (β := 1) hnr hmr hSn hHm1 hgd0
        (doublyExpTailSum_mono hnm) (doublyExpTailSum_mono (Nat.le_add_left m n)) hsub_c hsum_c
        (by rw [hcnm, hcm]; nlinarith) (by rw [hcnm, hcm]; nlinarith) (by rw [hcnm, hcm]; nlinarith)
        (by rw [hcnm]; nlinarith) (by rw [hcnm]; nlinarith)
        (doublyExpTailSum_sub_le hnm) (doublyExpTailSum_sub_le (Nat.le_add_left m n))
        (by simpa using m_tail_le_n_tail hn hnm) (key_gap_ineq_ge_two (by omega) hm)

/-- Subadditivity `‖v_{n+m}‖ ≤ ‖v_n + v_m‖` for all `1 ≤ n, m` in `eventuallyZeroL2Submodule`. -/
theorem norm_incompleteUniformlyConvexFeketeFailSeq_add_le (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ‖incompleteUniformlyConvexFeketeFailSeq (n + m)‖ ≤
      ‖incompleteUniformlyConvexFeketeFailSeq n + incompleteUniformlyConvexFeketeFailSeq m‖ := by
  have hsq : ‖incompleteUniformlyConvexFeketeFailSeq (n + m)‖ ^ 2 ≤
      ‖incompleteUniformlyConvexFeketeFailSeq n +
        incompleteUniformlyConvexFeketeFailSeq m‖ ^ 2 := by
    rcases le_total n m with hnm | hmn
    · exact norm_sq_incompleteSeq_add_ge_of_le hn hnm
    · rw [Nat.add_comm n m, add_comm (incompleteUniformlyConvexFeketeFailSeq n)]
      exact norm_sq_incompleteSeq_add_ge_of_le hm hmn
  nlinarith [norm_nonneg (incompleteUniformlyConvexFeketeFailSeq (n + m)),
    norm_nonneg (incompleteUniformlyConvexFeketeFailSeq n +
      incompleteUniformlyConvexFeketeFailSeq m)]

/-- Failure of convergence of `(n : ℝ)⁻¹ • incompleteUniformlyConvexFeketeFailSeq n` in
`eventuallyZeroL2Submodule`. -/
theorem not_exists_tendsto_inv_smul_incompleteUniformlyConvexFeketeFailSeq :
    ¬ ∃ l : eventuallyZeroL2Submodule,
      Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • incompleteUniformlyConvexFeketeFailSeq n)
        Filter.atTop (𝓝 l) := by
  rintro ⟨l, hl⟩; obtain ⟨N, hN⟩ := l.2
  have heval : Continuous
      (fun x : eventuallyZeroL2Submodule ↦ (x : lp (fun _ : ℕ ↦ ℝ) 2) N) :=
    (lp.lipschitzWith_one_eval 2 N).continuous.comp eventuallyZeroL2Submodule.subtypeL.continuous
  have htend := (heval.tendsto l).comp hl; rw [hN N le_rfl] at htend
  have hge : ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (-(2 ^ (N + 1) : ℤ)) ≤
        (((n : ℝ)⁻¹ • incompleteUniformlyConvexFeketeFailSeq n : eventuallyZeroL2Submodule) :
          lp (fun _ : ℕ ↦ ℝ) 2) N := by
    filter_upwards [eventually_ge_atTop (N + 1)] with n hn
    have hn1 : 1 ≤ n := by omega
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    simp only [Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      incompleteUniformlyConvexFeketeFailSeq_apply, show N < n by omega, ↓reduceIte,
      incompleteFeketeFailCoeff_of_pos hn1]
    have hfac : (1 : ℝ) ≤ (n : ℝ)⁻¹ * ((n : ℝ) *
        (1 + 10 / Real.log (Real.log (10 * (n : ℝ))))) := by
      rw [← mul_assoc, inv_mul_cancel₀ hnpos.ne', one_mul]
      have hpos_log := log_log_ten_mul_gt (Nat.one_le_cast.mpr hn1)
      linarith [show (0 : ℝ) < 10 / Real.log (Real.log (10 * (n : ℝ))) by positivity]
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-(2 ^ (N + 1) : ℤ)) by positivity]
  have hlim_ge := ge_of_tendsto htend hge
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(2 ^ (N + 1) : ℤ)) := by positivity
  linarith

/-- Summary theorem for Example 4.3: `eventuallyZeroL2Submodule` is an incomplete uniformly convex
inner product space admitting a subadditive sequence `v : ℕ → eventuallyZeroL2Submodule` for which
`(n : ℝ)⁻¹ • v n` does not converge. -/
theorem incomplete_uniformly_convex_fekete_counterexample :
    UniformConvexSpace eventuallyZeroL2Submodule ∧
    ¬ CompleteSpace eventuallyZeroL2Submodule ∧
    ∃ v : ℕ → eventuallyZeroL2Submodule,
      (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → ‖v (n + m)‖ ≤ ‖v n + v m‖) ∧
      ¬ ∃ l : eventuallyZeroL2Submodule,
        Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • v n) Filter.atTop (𝓝 l) :=
  ⟨inferInstance, not_completeSpace_eventuallyZeroL2Submodule,
    incompleteUniformlyConvexFeketeFailSeq,
    norm_incompleteUniformlyConvexFeketeFailSeq_add_le,
    not_exists_tendsto_inv_smul_incompleteUniformlyConvexFeketeFailSeq⟩

end Papers.arxiv_2411_17380
