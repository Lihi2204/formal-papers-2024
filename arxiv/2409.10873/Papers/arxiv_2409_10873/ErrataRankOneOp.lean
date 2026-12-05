module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingxuan Zhang, "Spectral localization
   estimates for abstract linear Schr\"odinger equations", arXiv:2409.10873,
   https://arxiv.org/abs/2409.10873. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnboundedOperator.HelfferSjostrand.Commutator

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.PSeries

/-!
# Self-Adjoint Rank-One Extension Witness for Resolvent-Invariance Counterexamples

This module constructs the self-adjoint operator `rankOneOp` on `ℓ²(ℕ, ℂ)` agreeing with
`LinearPMap.hsWitnessDiag` on a dense subspace `rankOneDom0` where
`HasBoundedFormCommutator rankOneOp LinearPMap.hsWitnessDiag 0` holds, used to refute
unconditional resolvent-domain invariance in `ErrataWitnessesAbstract.lean` for Jingxuan Zhang,
*"Spectral localization estimates for abstract linear Schrödinger equations"*, `arXiv:2409.10873v1`,
in Lean with standard axioms.

## Main declarations

* `witnessV0`, `witnessU0`, `rankOneDom0`, `dense_rankOneDom0`
* `rankOneOp`, `isSelfAdjoint_rankOneOp`, `domain_inf_rankOneOp`,
  `hasBoundedFormCommutator_rankOneOp`
* `conjSeq`, `mem_hsWitnessDiag_domain_of_eq_inner`

## Source correspondence

* `MVENonLoc7.tex`, Section 2.1 (line 542) and Section 5.2 (`lemA.2`, lines 1895–1935).
-/

public section

noncomputable section

namespace Papers.arxiv_2409_10873

open Complex Filter Function MeasureTheory Set Topology TauCeti
open scoped InnerProductSpace LinearPMap ENNReal ContDiff BigOperators

namespace LinearPMap

/-- Diagonal self-adjoint multiplication operator `(A x)_n = (n + 1) x_n` on `ℓ²(ℕ, ℂ)`. -/
def hsWitnessDiag : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  domain :=
    { carrier := {x | Memℓp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * x n) 2}
      zero_mem' := by
        change Memℓp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * (0 : lp (fun _ : ℕ ↦ ℂ) 2) n) 2
        have h : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * (0 : lp (fun _ : ℕ ↦ ℂ) 2) n) =
            (0 : lp (fun _ : ℕ ↦ ℂ) 2) := by
          ext n; simp
        rw [h]
        exact (0 : lp (fun _ : ℕ ↦ ℂ) 2).2
      add_mem' := fun {x y} hx hy ↦ by
        change Memℓp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * (x + y) n) 2
        have h : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * (x + y) n) =
            (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * x n) + (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * y n) := by
          ext n; simp [mul_add]
        rw [h]
        exact hx.add hy
      smul_mem' := fun c {x} hx ↦ by
        change Memℓp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * (c • x) n) 2
        have h : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * (c • x) n) =
            c • (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * x n) := by
          ext n; simp [mul_left_comm]
        rw [h]
        exact hx.const_smul c }
  toFun :=
    { toFun := fun x ↦ ⟨fun n ↦ ((n + 1 : ℕ) : ℂ) * x.1 n, x.2⟩
      map_add' := fun x y ↦ by ext n; simp [mul_add]; rfl
      map_smul' := fun c x ↦ by ext n; simp [mul_left_comm] }

theorem hsWitnessDiag_apply (x : hsWitnessDiag.domain) (n : ℕ) :
    hsWitnessDiag x n = ((n + 1 : ℕ) : ℂ) * (x : lp (fun _ : ℕ ↦ ℂ) 2) n := by
  rfl

theorem isSelfAdjoint_hsWitnessDiag : IsSelfAdjoint hsWitnessDiag := by
  have hfa : hsWitnessDiag.IsFormalAdjoint hsWitnessDiag := by
    intro x y
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    simp only [hsWitnessDiag_apply, RCLike.inner_apply, map_mul, map_natCast]
    ring
  refine _root_.LinearPMap.isSelfAdjoint_of_surjective_sub_smul hfa (μ := -1) fun z ↦ ?_
  have hy_mem : Memℓp (fun n : ℕ ↦ (((n + 2 : ℕ) : ℂ))⁻¹ * z n) 2 :=
    (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr <|
      ((memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp z.2).of_nonneg_of_le
        (fun _ ↦ by positivity) fun n ↦ by
          simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, norm_inv, Complex.norm_natCast]
          have h1 : (((n + 2 : ℕ) : ℝ))⁻¹ ≤ 1 :=
            inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ n + 2))
          exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) h1) 2
  let y : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨fun n ↦ (((n + 2 : ℕ) : ℂ))⁻¹ * z n, hy_mem⟩
  have hy_dom : y ∈ hsWitnessDiag.domain :=
    (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr <|
      ((memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp z.2).of_nonneg_of_le
        (fun _ ↦ by positivity) fun n ↦ by
          simp only [y, ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, norm_inv,
            Complex.norm_natCast]
          have h1 : ((n + 1 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ))⁻¹ ≤ 1 := by
            rw [← div_eq_mul_inv, div_le_one (by positivity)]
            exact_mod_cast (by omega : n + 1 ≤ n + 2)
          rw [← mul_assoc]
          exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) h1) 2
  refine ⟨⟨y, hy_dom⟩, ?_⟩
  ext n
  change (hsWitnessDiag ⟨y, hy_dom⟩ - ((-1 : ℝ) : ℂ) • y) n = z n
  simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    hsWitnessDiag_apply, y, Complex.ofReal_neg, Complex.ofReal_one]
  have hne : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc ((n + 1 : ℕ) : ℂ) * (((n + 2 : ℕ) : ℂ)⁻¹ * z n) - (-1) * (((n + 2 : ℕ) : ℂ)⁻¹ * z n)
      = ((n + 2 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ)⁻¹ * z n := by push_cast; ring
    _ = z n := by rw [mul_inv_cancel₀ hne, one_mul]

end LinearPMap

section RankOneWitnessModel

private lemma memℓp_invSucc : Memℓp (fun n : ℕ ↦ (((n + 1 : ℕ) : ℂ))⁻¹) 2 :=
  (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr <|
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).congr fun n ↦ by
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_inv, Complex.norm_natCast, one_div,
        inv_pow]

/-- Unnormalized witness vector `(n + 1)⁻¹` in `ℓ²(ℕ, ℂ)`. -/
def witnessW : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨fun n ↦ (((n + 1 : ℕ) : ℂ))⁻¹, memℓp_invSucc⟩

theorem witnessW_ne_zero : witnessW ≠ 0 := by
  intro h0
  have h := congrArg (fun x : lp (fun _ : ℕ ↦ ℂ) 2 ↦ x 0) h0
  simp [witnessW] at h

/-- Normalized defect vector `v₀ = ‖w‖⁻¹ w` lying outside `hsWitnessDiag.domain`. -/
def witnessV0 : lp (fun _ : ℕ ↦ ℂ) 2 := ((‖witnessW‖⁻¹ : ℝ) : ℂ) • witnessW

theorem norm_witnessV0 : ‖witnessV0‖ = 1 := by
  have hw_pos : 0 < ‖witnessW‖ := norm_pos_iff.mpr witnessW_ne_zero
  rw [witnessV0, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos),
    inv_mul_cancel₀ hw_pos.ne']

private lemma witnessW_apply (n : ℕ) : witnessW n = (((n + 1 : ℕ) : ℂ))⁻¹ := by
  dsimp [witnessW]

theorem witnessV0_apply (n : ℕ) :
    witnessV0 n = ((‖witnessW‖⁻¹ : ℝ) : ℂ) * (((n + 1 : ℕ) : ℂ))⁻¹ := by
  rw [witnessV0, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, witnessW_apply]

theorem witnessV0_notMem_domain : witnessV0 ∉ LinearPMap.hsWitnessDiag.domain := by
  intro hmem
  have hw_pos : 0 < ‖witnessW‖ := norm_pos_iff.mpr witnessW_ne_zero
  have hscaled : witnessW = ((‖witnessW‖ : ℝ) : ℂ) • witnessV0 := by
    rw [witnessV0, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hw_pos.ne', Complex.ofReal_one,
      one_smul]
  have hmem_w : witnessW ∈ LinearPMap.hsWitnessDiag.domain := by
    rw [hscaled]
    exact LinearPMap.hsWitnessDiag.domain.smul_mem _ hmem
  change Memℓp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * witnessW n) 2 at hmem_w
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hmem_w
  have heq : (fun n : ℕ ↦ ‖((n + 1 : ℕ) : ℂ) * witnessW n‖ ^ (2 : ℝ≥0∞).toReal) =
      fun _ : ℕ ↦ (1 : ℝ) := by
    ext n
    rw [witnessW_apply, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), norm_one,
      ENNReal.toReal_ofNat, Real.one_rpow]
  rw [heq] at hmem_w
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hmem_w.tendsto_atTop_zero)

private lemma memℓp_witnessU0 : Memℓp (fun n : ℕ ↦ (((n + 1 : ℕ) : ℂ))⁻¹ * witnessV0 n) 2 :=
  (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr <|
    ((memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp witnessV0.2).of_nonneg_of_le
      (fun _ ↦ by positivity) fun n ↦ by
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, norm_inv, Complex.norm_natCast]
        have h1 : (((n + 1 : ℕ) : ℝ))⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ n + 1))
        exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) h1) 2

/-- Preimage vector `u₀ = A⁻¹ v₀ ∈ hsWitnessDiag.domain`. -/
def witnessU0 : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨fun n ↦ (((n + 1 : ℕ) : ℂ))⁻¹ * witnessV0 n, memℓp_witnessU0⟩

theorem witnessU0_apply (n : ℕ) :
    witnessU0 n = (((n + 1 : ℕ) : ℂ))⁻¹ * witnessV0 n := by
  dsimp [witnessU0]

theorem witnessU0_mem_domain : witnessU0 ∈ LinearPMap.hsWitnessDiag.domain := by
  change Memℓp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * witnessU0 n) 2
  have heq : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * witnessU0 n) = fun n ↦ witnessV0 n := by
    ext n
    rw [witnessU0_apply, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)),
      one_mul]
  rw [heq]
  exact witnessV0.2

theorem hsWitnessDiag_witnessU0 :
    LinearPMap.hsWitnessDiag ⟨witnessU0, witnessU0_mem_domain⟩ = witnessV0 := by
  ext n
  rw [LinearPMap.hsWitnessDiag_apply, witnessU0_apply, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), one_mul]

/-- Dense submodule `{d ∈ D(A) | ⟪v₀, A d⟫ = 0}` where `rankOneOp` agrees with `A`. -/
def rankOneDom0 : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) where
  carrier := {d | ∃ hd : d ∈ LinearPMap.hsWitnessDiag.domain,
    ⟪witnessV0, LinearPMap.hsWitnessDiag ⟨d, hd⟩⟫_ℂ = 0}
  zero_mem' := ⟨LinearPMap.hsWitnessDiag.domain.zero_mem, by
    have h0 : LinearPMap.hsWitnessDiag ⟨0, LinearPMap.hsWitnessDiag.domain.zero_mem⟩ = 0 :=
      LinearPMap.map_zero _
    rw [h0, inner_zero_right]⟩
  add_mem' {x y} hx hy := by
    obtain ⟨hx_dom, hxu⟩ := hx
    obtain ⟨hy_dom, hyu⟩ := hy
    refine ⟨LinearPMap.hsWitnessDiag.domain.add_mem hx_dom hy_dom, ?_⟩
    have hadd : LinearPMap.hsWitnessDiag
        ⟨x + y, LinearPMap.hsWitnessDiag.domain.add_mem hx_dom hy_dom⟩ =
        LinearPMap.hsWitnessDiag ⟨x, hx_dom⟩ + LinearPMap.hsWitnessDiag ⟨y, hy_dom⟩ := by
      ext n; simp [LinearPMap.hsWitnessDiag_apply, mul_add]
    rw [hadd, inner_add_right, hxu, hyu, add_zero]
  smul_mem' c {x} hx := by
    obtain ⟨hx_dom, hxu⟩ := hx
    refine ⟨LinearPMap.hsWitnessDiag.domain.smul_mem c hx_dom, ?_⟩
    have hsm : LinearPMap.hsWitnessDiag
        ⟨c • x, LinearPMap.hsWitnessDiag.domain.smul_mem c hx_dom⟩ =
        c • LinearPMap.hsWitnessDiag ⟨x, hx_dom⟩ := by
      ext n; simp [LinearPMap.hsWitnessDiag_apply, mul_left_comm]
    rw [hsm, inner_smul_right, hxu, mul_zero]

theorem mem_rankOneDom0_iff {d : lp (fun _ : ℕ ↦ ℂ) 2} :
    d ∈ rankOneDom0 ↔ ∃ hd : d ∈ LinearPMap.hsWitnessDiag.domain,
      ⟪witnessV0, LinearPMap.hsWitnessDiag ⟨d, hd⟩⟫_ℂ = 0 := by
  dsimp [rankOneDom0]; rfl

theorem rankOneDom0_mem_domain {d : lp (fun _ : ℕ ↦ ℂ) 2} (hd : d ∈ rankOneDom0) :
    d ∈ LinearPMap.hsWitnessDiag.domain :=
  (mem_rankOneDom0_iff.mp hd).choose

theorem rankOneDom0_inner_eq_zero {d : lp (fun _ : ℕ ↦ ℂ) 2} (hd : d ∈ rankOneDom0) :
    ⟪witnessV0, LinearPMap.hsWitnessDiag ⟨d, rankOneDom0_mem_domain hd⟩⟫_ℂ = 0 :=
  (mem_rankOneDom0_iff.mp hd).choose_spec

private lemma single_mem_hsWitnessDiag_domain' (k : ℕ) :
    lp.single (E := fun _ : ℕ ↦ ℂ) 2 k 1 ∈ LinearPMap.hsWitnessDiag.domain := by
  change Memℓp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * lp.single (E := fun _ : ℕ ↦ ℂ) 2 k 1 n) 2
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  exact summable_of_ne_finset_zero (s := {k}) fun n hn ↦ by
    simp [lp.single_apply, show n ≠ k by simpa using hn]

theorem dense_rankOneDom0 : Dense (rankOneDom0 : Set (lp (fun _ : ℕ ↦ ℂ) 2)) := by
  have hA := LinearPMap.isSelfAdjoint_hsWitnessDiag
  have hdenseA : Dense (LinearPMap.hsWitnessDiag.domain : Set (lp (fun _ : ℕ ↦ ℂ) 2)) :=
    hA.dense_domain
  rw [Metric.dense_iff]
  intro z ε hε
  obtain ⟨x, hx_ball, hx_dom⟩ := Metric.dense_iff.mp hdenseA z (ε / 2) (half_pos hε)
  set c_x : ℂ := ⟪witnessV0, LinearPMap.hsWitnessDiag ⟨x, hx_dom⟩⟫_ℂ
  have hw_pos : 0 < ‖witnessW‖ := norm_pos_iff.mpr witnessW_ne_zero
  let S : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 := fun N ↦
    ∑ k ∈ Finset.range N, lp.single (E := fun _ : ℕ ↦ ℂ) 2 k 1
  have hS_dom (N : ℕ) : S N ∈ LinearPMap.hsWitnessDiag.domain :=
    Submodule.sum_mem _ fun k _ ↦ single_mem_hsWitnessDiag_domain' k
  have hS_coord (N n : ℕ) : S N n = if n < N then (1 : ℂ) else 0 := by
    dsimp only [S]
    rw [lp.coeFn_sum]
    simp only [Finset.sum_apply, lp.single_apply]
    by_cases hn : n < N
    · simp only [hn, ↓reduceIte]
      rw [Finset.sum_eq_single n]
      · simp
      · intro b _ hbn; simp [hbn.symm]
      · intro hn'; exact absurd (Finset.mem_range.mpr hn) hn'
    · simp only [hn, ↓reduceIte]
      exact Finset.sum_eq_zero fun b hb ↦ by
        have hbn : n ≠ b := by rintro rfl; exact hn (Finset.mem_range.mp hb)
        simp [hbn]
  have hS_norm_sq (N : ℕ) : ‖S N‖ ^ 2 = (N : ℝ) := by
    have hnorm : ‖S N‖ ^ (2 : ℝ) = ∑' n : ℕ, ‖S N n‖ ^ (2 : ℝ) := by
      simpa using lp.norm_rpow_eq_tsum (p := 2) (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (S N)
    have htsum : (∑' n : ℕ, ‖S N n‖ ^ (2 : ℝ)) = (N : ℝ) := by
      have hterm : (fun n : ℕ ↦ ‖S N n‖ ^ (2 : ℝ)) = fun n ↦ if n < N then (1 : ℝ) else 0 := by
        ext n; rw [hS_coord N n]; by_cases hn : n < N <;> simp [hn]
      rw [hterm, tsum_eq_sum (s := Finset.range N) (fun n hn ↦ by
        have hlt : ¬ n < N := fun h ↦ hn (Finset.mem_range.mpr h)
        simp [hlt])]
      have hcongr : ∑ n ∈ Finset.range N, (if n < N then (1 : ℝ) else 0) =
          ∑ _ ∈ Finset.range N, (1 : ℝ) :=
        Finset.sum_congr rfl fun n hn ↦ by simp [Finset.mem_range.mp hn]
      rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    simpa [Real.rpow_two] using hnorm.trans htsum
  have hS_inner (N : ℕ) :
      ⟪witnessV0, LinearPMap.hsWitnessDiag ⟨S N, hS_dom N⟩⟫_ℂ =
        (N : ℂ) * ((‖witnessW‖⁻¹ : ℝ) : ℂ) := by
    rw [lp.inner_eq_tsum]
    have hterm (n : ℕ) : ⟪witnessV0 n, LinearPMap.hsWitnessDiag ⟨S N, hS_dom N⟩ n⟫_ℂ =
        if n < N then ((‖witnessW‖⁻¹ : ℝ) : ℂ) else 0 := by
      rw [LinearPMap.hsWitnessDiag_apply, hS_coord N n]
      by_cases hn : n < N
      · simp only [hn, ↓reduceIte, mul_one, witnessV0_apply, RCLike.inner_apply, map_mul,
          Complex.conj_ofReal, map_inv₀, map_natCast]
        have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        calc ((n + 1 : ℕ) : ℂ) * (((‖witnessW‖⁻¹ : ℝ) : ℂ) * (((n + 1 : ℕ) : ℂ))⁻¹)
            = ((‖witnessW‖⁻¹ : ℝ) : ℂ) * (((n + 1 : ℕ) : ℂ) * (((n + 1 : ℕ) : ℂ))⁻¹) := by ring
          _ = ((‖witnessW‖⁻¹ : ℝ) : ℂ) := by rw [mul_inv_cancel₀ hne, mul_one]
      · simp [hn]
    simp_rw [hterm]
    rw [tsum_eq_sum (s := Finset.range N) (fun n hn ↦ by
      have hlt : ¬ n < N := fun h ↦ hn (Finset.mem_range.mpr h)
      simp [hlt])]
    have hcongr : ∑ n ∈ Finset.range N, (if n < N then ((‖witnessW‖⁻¹ : ℝ) : ℂ) else 0) =
        ∑ _ ∈ Finset.range N, ((‖witnessW‖⁻¹ : ℝ) : ℂ) :=
      Finset.sum_congr rfl fun n hn ↦ by simp [Finset.mem_range.mp hn]
    rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * ‖c_x‖ * ‖witnessW‖ / ε) ^ 2 + 1)
  have hN_pos : 0 < N := by
    have hnonneg : (0 : ℝ) ≤ (2 * ‖c_x‖ * ‖witnessW‖ / ε) ^ 2 := sq_nonneg _
    exact_mod_cast (by linarith : (0 : ℝ) < N)
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let coeff : ℂ := c_x * ((N : ℂ)⁻¹ * (‖witnessW‖ : ℂ))
  let x' : lp (fun _ : ℕ ↦ ℂ) 2 := x - coeff • S N
  have hx'_dom : x' ∈ LinearPMap.hsWitnessDiag.domain :=
    LinearPMap.hsWitnessDiag.domain.sub_mem hx_dom
      (LinearPMap.hsWitnessDiag.domain.smul_mem coeff (hS_dom N))
  have hx'_orth : ⟪witnessV0, LinearPMap.hsWitnessDiag ⟨x', hx'_dom⟩⟫_ℂ = 0 := by
    have heq : LinearPMap.hsWitnessDiag ⟨x', hx'_dom⟩ =
        LinearPMap.hsWitnessDiag ⟨x, hx_dom⟩ -
          coeff • LinearPMap.hsWitnessDiag ⟨S N, hS_dom N⟩ := by
      ext n
      simp only [x', LinearPMap.hsWitnessDiag_apply, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
    rw [heq, inner_sub_right, inner_smul_right, hS_inner N]
    have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
    have hwc : (‖witnessW‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_pos.ne'
    calc c_x - coeff * ((N : ℂ) * ((‖witnessW‖⁻¹ : ℝ) : ℂ))
        = c_x - c_x * (((N : ℂ)⁻¹ * (N : ℂ)) * ((‖witnessW‖ : ℂ) * ((‖witnessW‖ : ℂ)⁻¹))) := by
          dsimp only [coeff]; rw [Complex.ofReal_inv]; ring
      _ = 0 := by rw [inv_mul_cancel₀ hNc, mul_inv_cancel₀ hwc, mul_one, mul_one, sub_self]
  have hdiff_lt : ‖coeff • S N‖ < ε / 2 := by
    have hSn : ‖S N‖ = Real.sqrt N := by
      rw [← hS_norm_sq N, Real.sqrt_sq (norm_nonneg _)]
    rw [norm_smul, hSn]
    dsimp only [coeff]
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg hw_pos.le]
    have hsqrt_gt : 2 * ‖c_x‖ * ‖witnessW‖ / ε < Real.sqrt N := by
      have hnonneg : (0 : ℝ) ≤ 2 * ‖c_x‖ * ‖witnessW‖ / ε := by positivity
      exact Real.lt_sqrt_of_sq_lt (by linarith)
    have hcalc : ‖c_x‖ * ((N : ℝ)⁻¹ * ‖witnessW‖) * Real.sqrt N =
        (‖c_x‖ * ‖witnessW‖) / Real.sqrt N := by
      have hspos : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN_real).ne'
      calc ‖c_x‖ * ((N : ℝ)⁻¹ * ‖witnessW‖) * Real.sqrt N
          = ‖c_x‖ * ‖witnessW‖ * (Real.sqrt N / N) := by ring
        _ = ‖c_x‖ * ‖witnessW‖ * (Real.sqrt N / (Real.sqrt N * Real.sqrt N)) := by
            rw [Real.mul_self_sqrt hN_real.le]
        _ = (‖c_x‖ * ‖witnessW‖) / Real.sqrt N := by field_simp [hspos]
    rw [hcalc, div_lt_iff₀ (Real.sqrt_pos.mpr hN_real)]
    have hmul : (2 * ‖c_x‖ * ‖witnessW‖ / ε) * (ε / 2) < Real.sqrt N * (ε / 2) :=
      mul_lt_mul_of_pos_right hsqrt_gt (half_pos hε)
    have h2 : (2 * ‖c_x‖ * ‖witnessW‖ / ε) * (ε / 2) = ‖c_x‖ * ‖witnessW‖ := by
      field_simp [hε.ne']
    linarith
  refine ⟨x', ?_, hx'_dom, hx'_orth⟩
  rw [Metric.mem_ball, dist_eq_norm] at hx_ball ⊢
  calc ‖x' - z‖ = ‖(x - z) - coeff • S N‖ := by congr 1; simp only [x']; abel
    _ ≤ ‖x - z‖ + ‖coeff • S N‖ := norm_sub_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hx_ball hdiff_lt
    _ = ε := add_halves ε

theorem rankOne_unique_decomp {d₁ d₂ : lp (fun _ : ℕ ↦ ℂ) 2} (hd₁ : d₁ ∈ rankOneDom0)
    (hd₂ : d₂ ∈ rankOneDom0) {c₁ c₂ : ℂ}
    (heq : d₁ + c₁ • (witnessU0 + witnessV0) = d₂ + c₂ • (witnessU0 + witnessV0)) :
    c₁ = c₂ ∧ d₁ = d₂ := by
  have hc : c₁ - c₂ = 0 := by
    by_contra hne
    have hmem : (c₁ - c₂) • witnessV0 ∈ LinearPMap.hsWitnessDiag.domain := by
      have hdiff : (c₁ - c₂) • witnessV0 = (d₂ - d₁) - (c₁ - c₂) • witnessU0 := by
        ext n
        have hcoord := congrArg (fun z : lp (fun _ : ℕ ↦ ℂ) 2 ↦ z n) heq
        simp only [lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul] at hcoord ⊢
        linear_combination hcoord
      rw [hdiff]
      exact LinearPMap.hsWitnessDiag.domain.sub_mem
        (LinearPMap.hsWitnessDiag.domain.sub_mem (rankOneDom0_mem_domain hd₂)
          (rankOneDom0_mem_domain hd₁))
        (LinearPMap.hsWitnessDiag.domain.smul_mem _ witnessU0_mem_domain)
    have hv : witnessV0 ∈ LinearPMap.hsWitnessDiag.domain := by
      rw [show witnessV0 = (c₁ - c₂)⁻¹ • ((c₁ - c₂) • witnessV0) by
        rw [smul_smul, inv_mul_cancel₀ hne, one_smul]]
      exact LinearPMap.hsWitnessDiag.domain.smul_mem _ hmem
    exact witnessV0_notMem_domain hv
  have hcc : c₁ = c₂ := sub_eq_zero.mp hc
  subst hcc
  exact ⟨rfl, add_right_cancel heq⟩

/-- Domain `rankOneDom0 ⊕ ℂ (u₀ + v₀)` of `rankOneOp`. -/
def rankOneDom : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) where
  carrier := {x | ∃ (d : lp (fun _ : ℕ ↦ ℂ) 2) (_ : d ∈ rankOneDom0) (c : ℂ),
    x = d + c • (witnessU0 + witnessV0)}
  zero_mem' := ⟨0, rankOneDom0.zero_mem, 0, by simp⟩
  add_mem' {x y} hx hy := by
    obtain ⟨dx, hdx, cx, rfl⟩ := hx
    obtain ⟨dy, hdy, cy, rfl⟩ := hy
    exact ⟨dx + dy, rankOneDom0.add_mem hdx hdy, cx + cy, by simp [add_smul]; abel⟩
  smul_mem' a {x} hx := by
    obtain ⟨dx, hdx, cx, rfl⟩ := hx
    exact ⟨a • dx, rankOneDom0.smul_mem a hdx, a * cx, by simp [smul_add, smul_smul]⟩

/-- Self-adjoint rank-one extension `d + c (u₀ + v₀) ↦ A d + c v₀` of
`hsWitnessDiag|rankOneDom0`. -/
def rankOneOp : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  domain := rankOneDom
  toFun :=
    { toFun := fun x ↦
        let d := Classical.choose x.2
        let hd := Classical.choose (Classical.choose_spec x.2)
        let c := Classical.choose (Classical.choose_spec (Classical.choose_spec x.2))
        LinearPMap.hsWitnessDiag ⟨d, rankOneDom0_mem_domain hd⟩ + c • witnessV0
      map_add' := fun x y ↦ by
        set dx := Classical.choose x.2
        have hdx : dx ∈ rankOneDom0 := Classical.choose (Classical.choose_spec x.2)
        set cx := Classical.choose (Classical.choose_spec (Classical.choose_spec x.2))
        have hx_eq : (x : lp (fun _ : ℕ ↦ ℂ) 2) = dx + cx • (witnessU0 + witnessV0) :=
          Classical.choose_spec (Classical.choose_spec (Classical.choose_spec x.2))
        set dy := Classical.choose y.2
        have hdy : dy ∈ rankOneDom0 := Classical.choose (Classical.choose_spec y.2)
        set cy := Classical.choose (Classical.choose_spec (Classical.choose_spec y.2))
        have hy_eq : (y : lp (fun _ : ℕ ↦ ℂ) 2) = dy + cy • (witnessU0 + witnessV0) :=
          Classical.choose_spec (Classical.choose_spec (Classical.choose_spec y.2))
        set dxy := Classical.choose (x + y).2
        have hdxy : dxy ∈ rankOneDom0 := Classical.choose (Classical.choose_spec (x + y).2)
        set cxy := Classical.choose (Classical.choose_spec (Classical.choose_spec (x + y).2))
        have hxy_eq : ((x + y : rankOneDom) : lp (fun _ : ℕ ↦ ℂ) 2) =
            dxy + cxy • (witnessU0 + witnessV0) :=
          Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (x + y).2))
        have hsum_eq : dxy + cxy • (witnessU0 + witnessV0) =
            (dx + dy) + (cx + cy) • (witnessU0 + witnessV0) := by
          rw [← hxy_eq]
          change (x : lp (fun _ : ℕ ↦ ℂ) 2) + (y : lp (fun _ : ℕ ↦ ℂ) 2) = _
          rw [hx_eq, hy_eq, add_smul]; abel
        obtain ⟨hc, hd⟩ := rankOne_unique_decomp hdxy (rankOneDom0.add_mem hdx hdy) hsum_eq
        change LinearPMap.hsWitnessDiag ⟨dxy, rankOneDom0_mem_domain hdxy⟩ + cxy • witnessV0 =
          (LinearPMap.hsWitnessDiag ⟨dx, rankOneDom0_mem_domain hdx⟩ + cx • witnessV0) +
          (LinearPMap.hsWitnessDiag ⟨dy, rankOneDom0_mem_domain hdy⟩ + cy • witnessV0)
        have hlin : LinearPMap.hsWitnessDiag ⟨dxy, rankOneDom0_mem_domain hdxy⟩ =
            LinearPMap.hsWitnessDiag ⟨dx, rankOneDom0_mem_domain hdx⟩ +
              LinearPMap.hsWitnessDiag ⟨dy, rankOneDom0_mem_domain hdy⟩ := by
          ext n; simp [hd, LinearPMap.hsWitnessDiag_apply, mul_add]
        rw [hlin, hc, add_smul]; abel
      map_smul' := fun a x ↦ by
        set dx := Classical.choose x.2
        have hdx : dx ∈ rankOneDom0 := Classical.choose (Classical.choose_spec x.2)
        set cx := Classical.choose (Classical.choose_spec (Classical.choose_spec x.2))
        have hx_eq : (x : lp (fun _ : ℕ ↦ ℂ) 2) = dx + cx • (witnessU0 + witnessV0) :=
          Classical.choose_spec (Classical.choose_spec (Classical.choose_spec x.2))
        set dax := Classical.choose (a • x).2
        have hdax : dax ∈ rankOneDom0 := Classical.choose (Classical.choose_spec (a • x).2)
        set cax := Classical.choose (Classical.choose_spec (Classical.choose_spec (a • x).2))
        have hax_eq : ((a • x : rankOneDom) : lp (fun _ : ℕ ↦ ℂ) 2) =
            dax + cax • (witnessU0 + witnessV0) :=
          Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (a • x).2))
        have hsm_eq : dax + cax • (witnessU0 + witnessV0) =
            (a • dx) + (a * cx) • (witnessU0 + witnessV0) := by
          rw [← hax_eq]
          change a • (x : lp (fun _ : ℕ ↦ ℂ) 2) = _
          rw [hx_eq, smul_add, smul_smul]
        obtain ⟨hc, hd⟩ := rankOne_unique_decomp hdax (rankOneDom0.smul_mem a hdx) hsm_eq
        change LinearPMap.hsWitnessDiag ⟨dax, rankOneDom0_mem_domain hdax⟩ + cax • witnessV0 =
          a • (LinearPMap.hsWitnessDiag ⟨dx, rankOneDom0_mem_domain hdx⟩ + cx • witnessV0)
        have hlin : LinearPMap.hsWitnessDiag ⟨dax, rankOneDom0_mem_domain hdax⟩ =
            a • LinearPMap.hsWitnessDiag ⟨dx, rankOneDom0_mem_domain hdx⟩ := by
          ext n; simp [hd, LinearPMap.hsWitnessDiag_apply, mul_left_comm]
        rw [hlin, hc, smul_add, smul_smul] }

theorem mem_rankOneOp_domain_iff {x : lp (fun _ : ℕ ↦ ℂ) 2} :
    x ∈ rankOneOp.domain ↔ ∃ (d : lp (fun _ : ℕ ↦ ℂ) 2) (_ : d ∈ rankOneDom0) (c : ℂ),
      x = d + c • (witnessU0 + witnessV0) := by
  dsimp [rankOneOp, rankOneDom]; rfl

theorem rankOneOp_apply {d : lp (fun _ : ℕ ↦ ℂ) 2} (hd : d ∈ rankOneDom0) (c : ℂ)
    (hmem : d + c • (witnessU0 + witnessV0) ∈ rankOneOp.domain) :
    rankOneOp ⟨d + c • (witnessU0 + witnessV0), hmem⟩ =
      LinearPMap.hsWitnessDiag ⟨d, rankOneDom0_mem_domain hd⟩ + c • witnessV0 := by
  change LinearPMap.hsWitnessDiag
      ⟨Classical.choose hmem,
        rankOneDom0_mem_domain (Classical.choose (Classical.choose_spec hmem))⟩ +
      Classical.choose (Classical.choose_spec (Classical.choose_spec hmem)) • witnessV0 =
    LinearPMap.hsWitnessDiag ⟨d, rankOneDom0_mem_domain hd⟩ + c • witnessV0
  obtain ⟨hc, hd_eq⟩ := rankOne_unique_decomp (Classical.choose (Classical.choose_spec hmem)) hd
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hmem))).symm
  have hsub : (⟨Classical.choose hmem,
      rankOneDom0_mem_domain (Classical.choose (Classical.choose_spec hmem))⟩ :
      LinearPMap.hsWitnessDiag.domain) = ⟨d, rankOneDom0_mem_domain hd⟩ :=
    Subtype.ext hd_eq
  rw [hsub, hc]

private lemma isFormalAdjoint_rankOneOp : rankOneOp.IsFormalAdjoint rankOneOp := by
  intro x y
  obtain ⟨dx, hdx, cx, hx_eq⟩ := (mem_rankOneOp_domain_iff).mp x.2
  obtain ⟨dy, hdy, cy, hy_eq⟩ := (mem_rankOneOp_domain_iff).mp y.2
  have hx' : x = ⟨dx + cx • (witnessU0 + witnessV0), by rw [← hx_eq]; exact x.2⟩ :=
    Subtype.ext hx_eq
  have hy' : y = ⟨dy + cy • (witnessU0 + witnessV0), by rw [← hy_eq]; exact y.2⟩ :=
    Subtype.ext hy_eq
  have hAx := rankOneOp_apply hdx cx (by rw [← hx_eq]; exact x.2)
  have hAy := rankOneOp_apply hdy cy (by rw [← hy_eq]; exact y.2)
  rw [hx', hy', hAx, hAy]
  have hsym := LinearPMap.isSelfAdjoint_hsWitnessDiag.isFormalAdjoint
  have hdd := hsym ⟨dx, rankOneDom0_mem_domain hdx⟩ ⟨dy, rankOneDom0_mem_domain hdy⟩
  have hdyu : ⟪witnessV0, LinearPMap.hsWitnessDiag ⟨dy, rankOneDom0_mem_domain hdy⟩⟫_ℂ = 0 :=
    rankOneDom0_inner_eq_zero hdy
  have hdxu' : ⟪LinearPMap.hsWitnessDiag ⟨dx, rankOneDom0_mem_domain hdx⟩, witnessV0⟫_ℂ = 0 := by
    rw [← inner_conj_symm _ witnessV0, rankOneDom0_inner_eq_zero hdx, map_zero]
  have hdx_u : ⟪LinearPMap.hsWitnessDiag ⟨dx, rankOneDom0_mem_domain hdx⟩, witnessU0⟫_ℂ =
      ⟪dx, witnessV0⟫_ℂ := by
    calc ⟪LinearPMap.hsWitnessDiag ⟨dx, rankOneDom0_mem_domain hdx⟩, witnessU0⟫_ℂ
        = ⟪dx, LinearPMap.hsWitnessDiag ⟨witnessU0, witnessU0_mem_domain⟩⟫_ℂ :=
          hsym ⟨dx, rankOneDom0_mem_domain hdx⟩ ⟨witnessU0, witnessU0_mem_domain⟩
      _ = ⟪dx, witnessV0⟫_ℂ := by rw [hsWitnessDiag_witnessU0]
  have hu_dy : ⟪witnessU0, LinearPMap.hsWitnessDiag ⟨dy, rankOneDom0_mem_domain hdy⟩⟫_ℂ =
      ⟪witnessV0, dy⟫_ℂ := by
    calc ⟪witnessU0, LinearPMap.hsWitnessDiag ⟨dy, rankOneDom0_mem_domain hdy⟩⟫_ℂ
        = ⟪LinearPMap.hsWitnessDiag ⟨witnessU0, witnessU0_mem_domain⟩, dy⟫_ℂ :=
          (hsym ⟨witnessU0, witnessU0_mem_domain⟩ ⟨dy, rankOneDom0_mem_domain hdy⟩).symm
      _ = ⟪witnessV0, dy⟫_ℂ := by rw [hsWitnessDiag_witnessU0]
  have huv_eq : ⟪witnessU0, witnessV0⟫_ℂ = ⟪witnessV0, witnessU0⟫_ℂ := by
    rw [← hsWitnessDiag_witnessU0]
    exact (hsym ⟨witnessU0, witnessU0_mem_domain⟩ ⟨witnessU0, witnessU0_mem_domain⟩).symm
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hdd, hdyu, hdxu',
    hdx_u, hu_dy, huv_eq]
  ring

private lemma memℓp_shift_inv (y : lp (fun _ : ℕ ↦ ℂ) 2) :
    Memℓp (fun n : ℕ ↦ (((n + 2 : ℕ) : ℂ))⁻¹ * y n) 2 :=
  (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr <|
    ((memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp y.2).of_nonneg_of_le
      (fun _ ↦ by positivity) fun n ↦ by
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, norm_inv, Complex.norm_natCast]
        have h1 : (((n + 2 : ℕ) : ℝ))⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ n + 2))
        exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) h1) 2

private def shiftInv (y : lp (fun _ : ℕ ↦ ℂ) 2) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨fun n ↦ (((n + 2 : ℕ) : ℂ))⁻¹ * y n, memℓp_shift_inv y⟩

private lemma shiftInv_mem_domain (y : lp (fun _ : ℕ ↦ ℂ) 2) :
    shiftInv y ∈ LinearPMap.hsWitnessDiag.domain := by
  change Memℓp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * shiftInv y n) 2
  refine (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr <|
    ((memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp y.2).of_nonneg_of_le
      (fun _ ↦ by positivity) fun n ↦ ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, shiftInv, norm_mul, norm_inv,
    Complex.norm_natCast, ← mul_assoc]
  have hle : ((n + 1 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ))⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact_mod_cast (by omega : n + 1 ≤ n + 2)
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) hle) 2

private lemma memℓp_shiftRatioV0 :
    Memℓp (fun n : ℕ ↦ (((n + 1 : ℕ) : ℂ) / ((n + 2 : ℕ) : ℂ)) * witnessV0 n) 2 :=
  (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr <|
    ((memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp witnessV0.2).of_nonneg_of_le
      (fun _ ↦ by positivity) fun n ↦ by
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, norm_div, Complex.norm_natCast]
        have hle : ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]; exact_mod_cast (by omega : n + 1 ≤ n + 2)
        exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) hle) 2

private def shiftRatioV0 : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨fun n ↦ (((n + 1 : ℕ) : ℂ) / ((n + 2 : ℕ) : ℂ)) * witnessV0 n, memℓp_shiftRatioV0⟩

private lemma inner_witnessV0_hsWitnessDiag_shiftInv (y : lp (fun _ : ℕ ↦ ℂ) 2) :
    ⟪witnessV0, LinearPMap.hsWitnessDiag ⟨shiftInv y, shiftInv_mem_domain y⟩⟫_ℂ =
      ⟪shiftRatioV0, y⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1; ext n
  simp only [LinearPMap.hsWitnessDiag_apply, shiftInv, shiftRatioV0, RCLike.inner_apply, map_mul,
    map_div₀, map_natCast]
  ring

private lemma inner_shiftRatioV0_ne_zero :
    ⟪shiftRatioV0, witnessU0 + (2 : ℂ) • witnessV0⟫_ℂ ≠ 0 := by
  have hs_sum := lp.summable_inner (𝕜 := ℂ) shiftRatioV0 (witnessU0 + (2 : ℂ) • witnessV0)
  have hts : ⟪shiftRatioV0, witnessU0 + (2 : ℂ) • witnessV0⟫_ℂ =
      ∑' n : ℕ, ⟪shiftRatioV0 n, (witnessU0 + (2 : ℂ) • witnessV0) n⟫_ℂ := lp.inner_eq_tsum _ _
  have hre : (⟪shiftRatioV0, witnessU0 + (2 : ℂ) • witnessV0⟫_ℂ).re =
      ∑' n : ℕ, (⟪shiftRatioV0 n, (witnessU0 + (2 : ℂ) • witnessV0) n⟫_ℂ).re := by
    rw [hts]
    exact Complex.reCLM.map_tsum hs_sum
  have hterm (n : ℕ) : 0 ≤ (⟪shiftRatioV0 n, (witnessU0 + (2 : ℂ) • witnessV0) n⟫_ℂ).re := by
    have hv_real : ∃ r : ℝ, 0 < r ∧ witnessV0 n = (r : ℂ) := by
      refine ⟨‖witnessW‖⁻¹ * (((n + 1 : ℕ) : ℝ))⁻¹, ?_, ?_⟩
      · exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr witnessW_ne_zero)) (by positivity)
      · rw [witnessV0_apply]; push_cast; rfl
    obtain ⟨r, -, hvr⟩ := hv_real
    have hval : ⟪shiftRatioV0 n, (witnessU0 + (2 : ℂ) • witnessV0) n⟫_ℂ =
        ((((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) *
          ((((n + 1 : ℕ) : ℝ))⁻¹ + 2) * r ^ 2 : ℝ) : ℂ) := by
      simp only [shiftRatioV0, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, witnessU0_apply, hvr, RCLike.inner_apply, map_mul, map_div₀, map_natCast,
        Complex.conj_ofReal]
      push_cast; ring
    rw [hval, Complex.ofReal_re]
    positivity
  have hterm0 : 0 < (⟪shiftRatioV0 0, (witnessU0 + (2 : ℂ) • witnessV0) 0⟫_ℂ).re := by
    have hv0 : witnessV0 0 = ((‖witnessW‖⁻¹ : ℝ) : ℂ) := by
      rw [witnessV0_apply]; simp
    have hval0 : ⟪shiftRatioV0 0, (witnessU0 + (2 : ℂ) • witnessV0) 0⟫_ℂ =
        (((1 / 2 : ℝ) * (1 + 2) * (‖witnessW‖⁻¹) ^ 2 : ℝ) : ℂ) := by
      simp only [shiftRatioV0, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, witnessU0_apply, hv0, RCLike.inner_apply, map_mul, map_div₀, map_natCast,
        Complex.conj_ofReal]
      push_cast; norm_num; ring
    rw [hval0, Complex.ofReal_re]
    exact mul_pos (by norm_num) (sq_pos_of_pos (inv_pos.mpr (norm_pos_iff.mpr witnessW_ne_zero)))
  have hre_pos : 0 < (⟪shiftRatioV0, witnessU0 + (2 : ℂ) • witnessV0⟫_ℂ).re := by
    rw [hre]
    exact lt_of_lt_of_le hterm0 ((Complex.reCLM.summable hs_sum).le_tsum 0 fun k _ ↦ hterm k)
  intro h0
  rw [h0, Complex.zero_re] at hre_pos
  exact lt_irrefl 0 hre_pos

theorem isSelfAdjoint_rankOneOp : IsSelfAdjoint rankOneOp := by
  refine LinearPMap.isSelfAdjoint_of_surjective_sub_smul isFormalAdjoint_rankOneOp
    (μ := -1) fun z ↦ ?_
  set den : ℂ := ⟪shiftRatioV0, witnessU0 + (2 : ℂ) • witnessV0⟫_ℂ
  have hden : den ≠ 0 := inner_shiftRatioV0_ne_zero
  set c : ℂ := ⟪shiftRatioV0, z⟫_ℂ / den
  set y : lp (fun _ : ℕ ↦ ℂ) 2 := z - c • (witnessU0 + (2 : ℂ) • witnessV0)
  set d : lp (fun _ : ℕ ↦ ℂ) 2 := shiftInv y
  have hd_dom : d ∈ LinearPMap.hsWitnessDiag.domain := shiftInv_mem_domain y
  have hd_orth : ⟪witnessV0, LinearPMap.hsWitnessDiag ⟨d, hd_dom⟩⟫_ℂ = 0 := by
    rw [inner_witnessV0_hsWitnessDiag_shiftInv]
    simp only [y, inner_sub_right, inner_smul_right]
    change ⟪shiftRatioV0, z⟫_ℂ - c * den = 0
    rw [show c * den = ⟪shiftRatioV0, z⟫_ℂ from div_mul_cancel₀ _ hden, sub_self]
  have hd0 : d ∈ rankOneDom0 := ⟨hd_dom, hd_orth⟩
  have hmem : d + c • (witnessU0 + witnessV0) ∈ rankOneOp.domain := ⟨d, hd0, c, rfl⟩
  refine ⟨⟨d + c • (witnessU0 + witnessV0), hmem⟩, ?_⟩
  change rankOneOp ⟨d + c • (witnessU0 + witnessV0), hmem⟩ -
    ((-1 : ℝ) : ℂ) • (d + c • (witnessU0 + witnessV0)) = z
  rw [rankOneOp_apply hd0 c hmem]
  have hdiag : LinearPMap.hsWitnessDiag ⟨d, hd_dom⟩ + d = y := by
    ext n
    simp only [lp.coeFn_add, Pi.add_apply, LinearPMap.hsWitnessDiag_apply, d, shiftInv]
    have hne : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc ((n + 1 : ℕ) : ℂ) * (((n + 2 : ℕ) : ℂ)⁻¹ * y n) + ((n + 2 : ℕ) : ℂ)⁻¹ * y n
        = ((n + 2 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ)⁻¹ * y n := by push_cast; ring
      _ = y n := by rw [mul_inv_cancel₀ hne, one_mul]
  calc LinearPMap.hsWitnessDiag ⟨d, hd_dom⟩ + c • witnessV0 -
        ((-1 : ℝ) : ℂ) • (d + c • (witnessU0 + witnessV0))
      = (LinearPMap.hsWitnessDiag ⟨d, hd_dom⟩ + d) + c • (witnessU0 + (2 : ℂ) • witnessV0) := by
        simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, smul_add]
        module
    _ = y + c • (witnessU0 + (2 : ℂ) • witnessV0) := by rw [hdiag]
    _ = z := by simp only [y]; abel

theorem domain_inf_rankOneOp :
    LinearPMap.hsWitnessDiag.domain ⊓ rankOneOp.domain = rankOneDom0 := by
  ext x
  constructor
  · rintro ⟨hxA, ⟨d, hd, c, hx⟩⟩
    have hc : c = 0 := by
      by_contra hne
      have hmem : c • witnessV0 ∈ LinearPMap.hsWitnessDiag.domain := by
        have heq : c • witnessV0 = (x - d) - c • witnessU0 := by rw [hx, smul_add]; abel
        rw [heq]
        exact LinearPMap.hsWitnessDiag.domain.sub_mem
          (LinearPMap.hsWitnessDiag.domain.sub_mem hxA (rankOneDom0_mem_domain hd))
          (LinearPMap.hsWitnessDiag.domain.smul_mem c witnessU0_mem_domain)
      have hv : witnessV0 ∈ LinearPMap.hsWitnessDiag.domain := by
        rw [show witnessV0 = c⁻¹ • (c • witnessV0) by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]]
        exact LinearPMap.hsWitnessDiag.domain.smul_mem _ hmem
      exact witnessV0_notMem_domain hv
    subst hc
    rw [zero_smul, add_zero] at hx
    rwa [hx]
  · intro hx0
    refine ⟨rankOneDom0_mem_domain hx0, ⟨x, hx0, 0, by simp⟩⟩

theorem hasBoundedFormCommutator_rankOneOp :
    LinearPMap.HasBoundedFormCommutator rankOneOp LinearPMap.hsWitnessDiag 0 := by
  intro u v huA huφ hvA hvφ
  have hu0 : u ∈ rankOneDom0 := domain_inf_rankOneOp ▸ ⟨huA, huφ⟩
  have hv0 : v ∈ rankOneDom0 := domain_inf_rankOneOp ▸ ⟨hvA, hvφ⟩
  have hfu : rankOneOp ⟨u, huφ⟩ = LinearPMap.hsWitnessDiag ⟨u, huA⟩ := by
    have hmem : u + (0 : ℂ) • (witnessU0 + witnessV0) ∈ rankOneOp.domain := by simpa using huφ
    have happ := rankOneOp_apply hu0 0 hmem
    simpa using happ
  have hfv : rankOneOp ⟨v, hvφ⟩ = LinearPMap.hsWitnessDiag ⟨v, hvA⟩ := by
    have hmem : v + (0 : ℂ) • (witnessU0 + witnessV0) ∈ rankOneOp.domain := by simpa using hvφ
    have happ := rankOneOp_apply hv0 0 hmem
    simpa using happ
  rw [hfu, hfv, sub_self, zero_apply, inner_zero_right]

private lemma memℓp_conjSeq (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    Memℓp (fun n : ℕ ↦ starRingEnd ℂ (x n)) 2 :=
  (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr <|
    ((memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp x.2).congr fun n ↦ by
      simp

/-- Coordinatewise complex conjugation on `ℓ²(ℕ, ℂ)`. -/
def conjSeq (x : lp (fun _ : ℕ ↦ ℂ) 2) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨fun n ↦ starRingEnd ℂ (x n), memℓp_conjSeq x⟩

theorem conjSeq_apply (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    conjSeq x n = starRingEnd ℂ (x n) := by
  dsimp [conjSeq]

theorem conjSeq_witnessV0 : conjSeq witnessV0 = witnessV0 := by
  ext n; simp [conjSeq_apply, witnessV0_apply]

theorem conjSeq_witnessU0 : conjSeq witnessU0 = witnessU0 := by
  ext n; simp [conjSeq_apply, witnessU0_apply, witnessV0_apply]

theorem conjSeq_mem_domain {d : lp (fun _ : ℕ ↦ ℂ) 2} (hd : d ∈ LinearPMap.hsWitnessDiag.domain) :
    conjSeq d ∈ LinearPMap.hsWitnessDiag.domain := by
  change Memℓp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * starRingEnd ℂ (d n)) 2
  refine (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr <|
    ((memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp hd).congr fun n ↦ ?_
  change ‖((n + 1 : ℕ) : ℂ) * d n‖ ^ (2 : ℝ≥0∞).toReal =
    ‖((n + 1 : ℕ) : ℂ) * starRingEnd ℂ (d n)‖ ^ (2 : ℝ≥0∞).toReal
  rw [norm_mul, norm_mul, RCLike.norm_conj]

theorem conjSeq_mem_rankOneDom0 {d : lp (fun _ : ℕ ↦ ℂ) 2} (hd : d ∈ rankOneDom0) :
    conjSeq d ∈ rankOneDom0 := by
  refine ⟨conjSeq_mem_domain (rankOneDom0_mem_domain hd), ?_⟩
  have hterm_conj (n : ℕ) :
      ⟪witnessV0 n, LinearPMap.hsWitnessDiag
          ⟨conjSeq d, conjSeq_mem_domain (rankOneDom0_mem_domain hd)⟩ n⟫_ℂ =
        starRingEnd ℂ
          (⟪witnessV0 n, LinearPMap.hsWitnessDiag ⟨d, rankOneDom0_mem_domain hd⟩ n⟫_ℂ) := by
    simp only [LinearPMap.hsWitnessDiag_apply, conjSeq_apply, RCLike.inner_apply, map_mul,
      witnessV0_apply, ← Complex.ofReal_inv, ← Complex.ofReal_natCast, Complex.conj_ofReal]
  have hconj : ⟪witnessV0,
      LinearPMap.hsWitnessDiag ⟨conjSeq d, conjSeq_mem_domain (rankOneDom0_mem_domain hd)⟩⟫_ℂ =
      starRingEnd ℂ (⟪witnessV0, LinearPMap.hsWitnessDiag ⟨d, rankOneDom0_mem_domain hd⟩⟫_ℂ) := by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    simp_rw [hterm_conj]
    rw [Complex.conj_tsum]
  rw [hconj, rankOneDom0_inner_eq_zero hd, map_zero]

/-- Self-adjointness criterion for membership in `hsWitnessDiag.domain` from an inner-product
identity `⟪A x, w⟫ = ⟪x, g⟫` for all `x ∈ A.domain`. -/
theorem mem_hsWitnessDiag_domain_of_eq_inner (w g : lp (fun _ : ℕ ↦ ℂ) 2)
    (h : ∀ x : LinearPMap.hsWitnessDiag.domain,
      ⟪LinearPMap.hsWitnessDiag x, w⟫_ℂ = ⟪(x : lp (fun _ : ℕ ↦ ℂ) 2), g⟫_ℂ) :
    w ∈ LinearPMap.hsWitnessDiag.domain := by
  have hA := LinearPMap.isSelfAdjoint_hsWitnessDiag
  have hres := hA.mem_resolventSet_of_im_ne_zero (z := -Complex.I) (by simp)
  set y₀ : lp (fun _ : ℕ ↦ ℂ) 2 :=
    LinearPMap.hsWitnessDiag.resolvent (-Complex.I) ((-Complex.I) • w - g)
  have hy₀ : y₀ ∈ LinearPMap.hsWitnessDiag.domain := LinearPMap.resolvent_mem_domain hres _
  have hsol : (-Complex.I) • y₀ - LinearPMap.hsWitnessDiag ⟨y₀, hy₀⟩ = (-Complex.I) • w - g :=
    LinearPMap.hsWitnessDiag.smul_sub_apply_resolvent hres ((-Complex.I) • w - g)
  have hinner_eq (x : LinearPMap.hsWitnessDiag.domain) :
      ⟪Complex.I • (x : lp (fun _ : ℕ ↦ ℂ) 2) - LinearPMap.hsWitnessDiag x, w - y₀⟫_ℂ = 0 := by
    have h1 : ⟪Complex.I • (x : lp (fun _ : ℕ ↦ ℂ) 2) - LinearPMap.hsWitnessDiag x, w⟫_ℂ =
        ⟪(x : lp (fun _ : ℕ ↦ ℂ) 2), (-Complex.I) • w - g⟫_ℂ := by
      rw [inner_sub_left, inner_smul_left, h x, inner_sub_right, inner_smul_right]
      simp [Complex.conj_I]
    have h2 : ⟪Complex.I • (x : lp (fun _ : ℕ ↦ ℂ) 2) - LinearPMap.hsWitnessDiag x, y₀⟫_ℂ =
        ⟪(x : lp (fun _ : ℕ ↦ ℂ) 2), (-Complex.I) • y₀ - LinearPMap.hsWitnessDiag ⟨y₀, hy₀⟩⟫_ℂ := by
      rw [inner_sub_left, inner_smul_left, hA.isFormalAdjoint x ⟨y₀, hy₀⟩,
        inner_sub_right, inner_smul_right]
      simp [Complex.conj_I]
    rw [inner_sub_right, h1, h2, hsol, sub_self]
  obtain ⟨x, hx⟩ := hA.smul_sub_surjective (c := Complex.I) (by simp) (w - y₀)
  have hx' : Complex.I • (x : lp (fun _ : ℕ ↦ ℂ) 2) - LinearPMap.hsWitnessDiag x = w - y₀ := hx
  have hself : ⟪w - y₀, w - y₀⟫_ℂ = 0 := by
    calc ⟪w - y₀, w - y₀⟫_ℂ
        = ⟪Complex.I • (x : lp (fun _ : ℕ ↦ ℂ) 2) - LinearPMap.hsWitnessDiag x, w - y₀⟫_ℂ :=
          congrArg (⟪·, w - y₀⟫_ℂ) hx'.symm
      _ = 0 := hinner_eq x
  have hzero : w - y₀ = 0 := inner_self_eq_zero.mp hself
  rw [sub_eq_zero.mp hzero]
  exact hy₀

end RankOneWitnessModel

end Papers.arxiv_2409_10873

end
