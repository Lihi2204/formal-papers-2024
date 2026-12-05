module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihail N. Kolountzakis, Nir Lev, Máté
   Matolcsi, "Maximality and completeness of orthogonal exponentials on the cube",
   arXiv:2410.12387v1, https://arxiv.org/abs/2410.12387v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12387.CubeOrthogonality
public import Papers.arxiv_2410_12387.GeneralProperties

import Mathlib.Analysis.PSeries
import Papers.arxiv_2410_12387.DimensionLifting
import Papers.arxiv_2410_12387.ThickThreeDim

/-!
# Weak-Limit Compactness of Cube Spectra and Finite Unembeddable Orthogonal Sets

Uniform separation, local cardinality bounds, uniform $\mathrm{sinc}$-product tail tightness,
sequential weak-limit compactness of spectra for the closed centered unit cube
$Q = [-\frac{1}{2}, \frac{1}{2}]^d$, and existence of finite orthogonal exponential sets that
cannot be embedded into any spectrum in dimensions $d \ge 3$.

## Main declarations

* `MeasureTheory.exists_one_le_abs_of_mem_cubeZeroSet`,
  `MeasureTheory.dist_ge_one_of_mem_cubeZeroSet`,
  `MeasureTheory.norm_sub_ge_one_of_isCubePacking`,
  `MeasureTheory.norm_sub_ge_one_of_isOrthogonalExpSet`,
  `MeasureTheory.injOn_floor_of_isCubePacking`,
  `MeasureTheory.injective_floor_on_isOrthogonalExpSet`,
  `MeasureTheory.finite_inter_closedBall_of_isOrthogonalExpSet`,
  `MeasureTheory.ncard_inter_closedBall_nat_le_of_isOrthogonalExpSet`:
  $1$-separation and uniform local cardinality bounds on cube packings and orthogonal sets.
* `MeasureTheory.summable_fourierMeasure_sq_closedCenteredCube_of_isOrthogonalExpSet`,
  `MeasureTheory.exists_closedBall_tsum_fourierMeasure_sq_compl_lt`:
  uniform $\mathrm{sinc}$-product tail bound over all orthogonal exponential sets for $Q$.
* `MeasureTheory.IsWeakLimitPointSet`, `MeasureTheory.isWeakLimitPointSet_def`,
  `MeasureTheory.isWeakLimitPointSet_iff`,
  `MeasureTheory.IsWeakLimitPointSet.isCubePacking`,
  `MeasureTheory.IsWeakLimitPointSet.isOrthogonalExpSet`,
  `MeasureTheory.IsWeakLimitPointSet.tendsto_tsum_of_continuous_hasCompactSupport`,
  `MeasureTheory.exists_subseq_weakLimit_isOrthogonalExpSet`,
  `MeasureTheory.exists_subseq_weakLimit_isSpectrumExpSet`:
  sequential weak compactness of orthogonal exponential sets and cube spectra.
* `MeasureTheory.exists_finite_isOrthogonalExpSet_not_subset_isSpectrumExpSet_of_exists`,
  `MeasureTheory.exists_finite_unembeddable_isOrthogonalExpSet_finThree`,
  `exists_finite_isOrthogonalExpSet_not_subset_isSpectrumExpSet_of_three_le`:
  finite orthogonal exponential sets unembeddable in any spectrum of $Q$ in dimensions $d \ge 3$.

## Source correspondence

* `main.tex` (`arXiv:2410.12387v1`): §6 (lines 928–964), including
  weak-limit compactness of cube spectra and the unlabelled finite-unembeddable theorem for
  $d \ge 3$.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal

namespace Papers.arxiv_2410_12387

namespace MeasureTheory

/-! ### 1. Uniform separation and local cardinality bounds -/

section SeparationAndCardinality

/-- Every element of `cubeZeroSet d` has some coordinate with absolute value at least $1$. -/
theorem exists_one_le_abs_of_mem_cubeZeroSet {d : ℕ} {ξ : EuclideanSpace ℝ (Fin d)}
    (hξ : ξ ∈ cubeZeroSet d) : ∃ i : Fin d, 1 ≤ |ξ i| := by
  obtain ⟨i, k, hk, hki⟩ := mem_cubeZeroSet_iff.mp hξ
  exact ⟨i, hki ▸ by exact_mod_cast Int.one_le_abs hk⟩

/-- Every element of `cubeZeroSet d` has Euclidean distance at least $1$ from the origin. -/
theorem dist_ge_one_of_mem_cubeZeroSet {d : ℕ} {ξ : EuclideanSpace ℝ (Fin d)}
    (hξ : ξ ∈ cubeZeroSet d) : 1 ≤ dist ξ 0 := by
  obtain ⟨i, hi⟩ := exists_one_le_abs_of_mem_cubeZeroSet hξ
  rw [dist_zero_right]
  exact hi.trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ i)

/-- Distinct points of any cube packing differ by at least $1$ in some coordinate. -/
theorem exists_one_le_abs_sub_of_isCubePacking {d : ℕ}
    {T : Set (EuclideanSpace ℝ (Fin d))} (hT : IsCubePacking d T)
    {t₁ t₂ : EuclideanSpace ℝ (Fin d)} (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T) (hne : t₁ ≠ t₂) :
    ∃ i : Fin d, 1 ≤ |t₁ i - t₂ i| := by
  by_contra hlt
  push Not at hlt
  refine (isCubePacking_iff_diff_notMem_openUnitCube.mp hT) t₁ ht₁ t₂ ht₂ hne fun i ↦ ?_
  rw [PiLp.sub_apply, Set.mem_Ioo]
  exact abs_lt.mp (hlt i)

/-- Distinct points of any cube packing have Euclidean separation `1 ≤ ‖t₁ - t₂‖`. -/
theorem norm_sub_ge_one_of_isCubePacking {d : ℕ}
    {T : Set (EuclideanSpace ℝ (Fin d))} (hT : IsCubePacking d T)
    {t₁ t₂ : EuclideanSpace ℝ (Fin d)} (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T) (hne : t₁ ≠ t₂) :
    1 ≤ ‖t₁ - t₂‖ := by
  obtain ⟨i, hi⟩ := exists_one_le_abs_sub_of_isCubePacking hT ht₁ ht₂ hne
  exact hi.trans
    (by simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (t₁ - t₂) i)

/-- Distinct points of an orthogonal exponential set for `closedCenteredCube d` satisfy
`1 ≤ ‖l₁ - l₂‖`. -/
theorem norm_sub_ge_one_of_isOrthogonalExpSet {d : ℕ}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : IsOrthogonalExpSet (closedCenteredCube d) Λ)
    {l₁ l₂ : EuclideanSpace ℝ (Fin d)} (hl₁ : l₁ ∈ Λ) (hl₂ : l₂ ∈ Λ) (hne : l₁ ≠ l₂) :
    1 ≤ ‖l₁ - l₂‖ :=
  norm_sub_ge_one_of_isCubePacking hΛ.isCubePacking hl₁ hl₂ hne

/-- The coordinatewise floor map `l ↦ (fun i ↦ ⌊l i⌋)` is injective on any cube packing. -/
theorem injOn_floor_of_isCubePacking {d : ℕ}
    {T : Set (EuclideanSpace ℝ (Fin d))} (hT : IsCubePacking d T) :
    Set.InjOn (fun (l : EuclideanSpace ℝ (Fin d)) (i : Fin d) ↦ ⌊l i⌋) T := by
  intro t₁ ht₁ t₂ ht₂ hfl
  by_contra hne
  obtain ⟨i, hi⟩ := exists_one_le_abs_sub_of_isCubePacking hT ht₁ ht₂ hne
  have hfi : ⌊t₁ i⌋ = ⌊t₂ i⌋ := congrFun hfl i
  have h1 : (⌊t₁ i⌋ : ℝ) ≤ t₁ i ∧ t₁ i < (⌊t₁ i⌋ : ℝ) + 1 :=
    ⟨Int.floor_le (t₁ i), Int.lt_floor_add_one (t₁ i)⟩
  have h2 : (⌊t₁ i⌋ : ℝ) ≤ t₂ i ∧ t₂ i < (⌊t₁ i⌋ : ℝ) + 1 := by
    rw [hfi]; exact ⟨Int.floor_le (t₂ i), Int.lt_floor_add_one (t₂ i)⟩
  have hab : |t₁ i - t₂ i| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  linarith

/-- The coordinatewise floor map `l ↦ (fun i ↦ ⌊l i⌋)` is injective on any orthogonal exponential
set for `closedCenteredCube d`. -/
theorem injective_floor_on_isOrthogonalExpSet {d : ℕ}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : IsOrthogonalExpSet (closedCenteredCube d) Λ) :
    Set.InjOn (fun (l : EuclideanSpace ℝ (Fin d)) (i : Fin d) ↦ ⌊l i⌋) Λ :=
  injOn_floor_of_isCubePacking hΛ.isCubePacking

private lemma floor_mem_pi_Icc_of_mem_closedBall_nat {d m : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) m) :
    (fun i : Fin d ↦ ⌊x i⌋) ∈
      Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(m : ℤ)) (m : ℤ) := by
  rw [mem_closedBall, dist_zero_right] at hx
  refine Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ?_
  have hxi : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  have hbi := abs_le.mp (hxi.trans hx)
  exact ⟨Int.le_floor.mpr (by exact_mod_cast hbi.1),
    Int.floor_le_iff.mpr (by push_cast; linarith [hbi.2])⟩

/-- Every closed ball of integer radius $m$ meets any cube packing in a finite set of cardinality
at most $(2m + 1)^d$. -/
theorem finite_and_ncard_inter_closedBall_nat_le_of_isCubePacking {d : ℕ}
    {T : Set (EuclideanSpace ℝ (Fin d))} (hT : IsCubePacking d T) (m : ℕ) :
    (T ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) m).Finite ∧
      (T ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) m).ncard ≤ (2 * m + 1) ^ d := by
  let box : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(m : ℤ)) (m : ℤ)
  have hinj : Set.InjOn (fun (l : EuclideanSpace ℝ (Fin d)) (i : Fin d) ↦ ⌊l i⌋)
      (T ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) m) :=
    (injOn_floor_of_isCubePacking hT).mono Set.inter_subset_left
  have himg : (fun (l : EuclideanSpace ℝ (Fin d)) (i : Fin d) ↦ ⌊l i⌋) ''
      (T ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) m) ⊆ (box : Set (Fin d → ℤ)) := by
    rintro k ⟨l, ⟨_, hl⟩, rfl⟩
    exact floor_mem_pi_Icc_of_mem_closedBall_nat hl
  have hfin : (T ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) m).Finite :=
    (box.finite_toSet.subset himg).of_finite_image hinj
  refine ⟨hfin, ?_⟩
  have hcard_box : box.card = (2 * m + 1) ^ d := by
    rw [Fintype.card_piFinset]
    have h1 : (Finset.Icc (-(m : ℤ)) (m : ℤ)).card = 2 * m + 1 := by
      have hc : ((Finset.Icc (-(m : ℤ)) (m : ℤ)).card : ℤ) = (m : ℤ) + 1 - -(m : ℤ) :=
        Int.card_Icc_of_le (-(m : ℤ)) (m : ℤ) (by omega)
      omega
    simp [h1]
  rw [← hinj.ncard_image]
  exact (Set.ncard_le_ncard himg box.finite_toSet).trans (by rw [Set.ncard_coe_finset, hcard_box])

/-- Every closed ball meets any cube packing in finitely many points. -/
theorem finite_inter_closedBall_of_isCubePacking {d : ℕ}
    {T : Set (EuclideanSpace ℝ (Fin d))} (hT : IsCubePacking d T)
    (x : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    (T ∩ closedBall x R).Finite := by
  let m : ℕ := ⌈‖x‖ + max R 0⌉₊
  have hm_fin := (finite_and_ncard_inter_closedBall_nat_le_of_isCubePacking hT m).1
  refine hm_fin.subset (Set.inter_subset_inter_right T fun y hy ↦ ?_)
  rw [mem_closedBall, dist_zero_right]
  rw [mem_closedBall, dist_eq_norm] at hy
  have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa [sub_add_cancel] using norm_add_le (y - x) x
  calc ‖y‖ ≤ ‖y - x‖ + ‖x‖ := htri
    _ ≤ ‖x‖ + max R 0 := by linarith [le_max_left R 0]
    _ ≤ (m : ℝ) := Nat.le_ceil _

/-- Every closed ball meets any orthogonal exponential set for `closedCenteredCube d` in
finitely many points. -/
theorem finite_inter_closedBall_of_isOrthogonalExpSet {d : ℕ}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : IsOrthogonalExpSet (closedCenteredCube d) Λ)
    (x : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    (Λ ∩ closedBall x R).Finite :=
  finite_inter_closedBall_of_isCubePacking hΛ.isCubePacking x R

/-- Any orthogonal exponential set for `closedCenteredCube d` has at most $(2m + 1)^d$ points in
the closed ball of integer radius $m$ centered at $0$. -/
theorem ncard_inter_closedBall_nat_le_of_isOrthogonalExpSet {d : ℕ}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : IsOrthogonalExpSet (closedCenteredCube d) Λ)
    (m : ℕ) :
    (Λ ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) m).ncard ≤ (2 * m + 1) ^ d :=
  (finite_and_ncard_inter_closedBall_nat_le_of_isCubePacking hΛ.isCubePacking m).2

end SeparationAndCardinality

/-! ### 2. Uniform sinc-product tail bound -/

section UniformTailBound

private def sincBoxMajorant (t : ℝ) (m : ℤ) : ℝ :=
  if ⌈|t|⌉₊ + 1 < m.natAbs then (Real.pi * ((m.natAbs - (⌈|t|⌉₊ + 1) : ℕ) : ℝ))⁻¹ ^ 2 else 1

private lemma sincBoxMajorant_nonneg (t : ℝ) (m : ℤ) : 0 ≤ sincBoxMajorant t m := by
  dsimp only [sincBoxMajorant]; split_ifs <;> positivity

private lemma sincBox_sq_le_sincBoxMajorant (t u : ℝ) :
    sincBox (t + u) ^ 2 ≤ sincBoxMajorant t ⌊u⌋ := by
  dsimp only [sincBoxMajorant]
  split_ifs with hlt
  · set K : ℕ := ⌈|t|⌉₊ + 1
    set n : ℕ := ⌊u⌋.natAbs - K
    have hn_real : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hlt)
    have hfl : (⌊u⌋ : ℝ) ≤ u ∧ u < (⌊u⌋ : ℝ) + 1 := ⟨Int.floor_le u, Int.lt_floor_add_one u⟩
    have hum : |u - (⌊u⌋ : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith [hfl.1], by linarith [hfl.2]⟩
    have hm_abs : |(⌊u⌋ : ℝ)| = (⌊u⌋.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
    have hK_add : (⌊u⌋.natAbs : ℝ) = (n : ℝ) + (K : ℝ) := by
      exact_mod_cast (Nat.sub_add_cancel hlt.le).symm
    have hK_ge : |t| + 1 ≤ (K : ℝ) := by
      simp only [K, Nat.cast_add, Nat.cast_one]; linarith [Nat.le_ceil |t|]
    have htri1 : |(⌊u⌋ : ℝ)| ≤ |t + u| + |t + (u - (⌊u⌋ : ℝ))| := by
      simpa [show (t + u) - (t + (u - (⌊u⌋ : ℝ))) = (⌊u⌋ : ℝ) by ring] using
        abs_sub (t + u) (t + (u - (⌊u⌋ : ℝ)))
    have htri2 : |t + (u - (⌊u⌋ : ℝ))| ≤ |t| + |u - (⌊u⌋ : ℝ)| := abs_add_le _ _
    have hn_le_tu : (n : ℝ) ≤ |t + u| := by linarith
    have htu_ne : t + u ≠ 0 := abs_pos.mp (hn_real.trans_le hn_le_tu)
    have hinv : |sincBox (t + u)| ≤ (Real.pi * (n : ℝ))⁻¹ :=
      (abs_sincBox_le_inv_pi_mul htu_ne).trans
        (inv_anti₀ (mul_pos Real.pi_pos hn_real)
          (mul_le_mul_of_nonneg_left hn_le_tu Real.pi_pos.le))
    rw [← sq_abs (sincBox (t + u))]
    exact pow_le_pow_left₀ (abs_nonneg _) hinv 2
  · rw [← sq_abs (sincBox (t + u)), ← one_pow 2]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_sincBox_le_one _) 2

private lemma summable_sincBoxMajorant (t : ℝ) : Summable (sincBoxMajorant t) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have hneg : (fun n : ℕ ↦ sincBoxMajorant t (-(n : ℤ))) =
      fun n : ℕ ↦ sincBoxMajorant t (n : ℤ) := by ext n; simp [sincBoxMajorant, Int.natAbs_neg]
  rw [hneg, and_self]
  set K : ℕ := ⌈|t|⌉₊ + 1
  rw [← summable_nat_add_iff (K + 1)]
  have hbase : Summable (fun j : ℕ ↦ (Real.pi ^ 2)⁻¹ * (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)).mul_left _
  refine hbase.congr fun j ↦ ?_
  have hcast : ((j + (K + 1) : ℕ) : ℤ).natAbs = j + (K + 1) := Int.natAbs_natCast _
  have hgt : K < ((j + (K + 1) : ℕ) : ℤ).natAbs := by rw [hcast]; omega
  have hsub : ((j + (K + 1) : ℕ) : ℤ).natAbs - K = j + 1 := by rw [hcast]; omega
  dsimp only [sincBoxMajorant]
  split_ifs with h
  · rw [hsub, inv_pow, mul_pow, mul_inv]
  · exact absurd hgt h

private lemma summable_pi_prod_of_nonneg :
    ∀ {d : ℕ} (g : Fin d → ℤ → ℝ), (∀ i m, 0 ≤ g i m) → (∀ i, Summable (g i)) →
      Summable (fun k : Fin d → ℤ ↦ ∏ i : Fin d, g i (k i))
  | 0, _, _, _ => Summable.of_finite
  | d + 1, g, hnn, hsum => by
    let e : ℤ × (Fin d → ℤ) ≃ (Fin (d + 1) → ℤ) := Fin.consEquiv (fun _ ↦ ℤ)
    rw [← e.summable_iff]
    have hprod : ((fun k : Fin (d + 1) → ℤ ↦ ∏ i : Fin (d + 1), g i (k i)) ∘ e) =
        fun p : ℤ × (Fin d → ℤ) ↦ g 0 p.1 * ∏ i : Fin d, g i.succ (p.2 i) := by
      ext p; dsimp only [Function.comp_apply]; rw [Fin.prod_univ_succ]; simp [e]
    rw [hprod]
    exact (hsum 0).mul_of_nonneg
      (summable_pi_prod_of_nonneg (fun i ↦ g i.succ) (fun i ↦ hnn i.succ) (fun i ↦ hsum i.succ))
      (fun m ↦ hnn 0 m) (fun k ↦ Finset.prod_nonneg fun i _ ↦ hnn i.succ (k i))

private lemma norm_sub_floorVec_le {d : ℕ} (l : EuclideanSpace ℝ (Fin d)) :
    ‖l - zLatticeVec (fun i : Fin d ↦ ⌊l i⌋)‖ ≤ (d : ℝ) := by
  have hsq : ‖l - zLatticeVec (fun i : Fin d ↦ ⌊l i⌋)‖ ^ 2 ≤ (d : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin d, ‖(l - zLatticeVec (fun j : Fin d ↦ ⌊l j⌋)) i‖ ^ 2
        ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          rw [PiLp.sub_apply, zLatticeVec_apply, Real.norm_eq_abs, sq_abs]
          have hfl : (⌊l i⌋ : ℝ) ≤ l i ∧ l i < (⌊l i⌋ : ℝ) + 1 :=
            ⟨Int.floor_le (l i), Int.lt_floor_add_one (l i)⟩
          have hab : |l i - (⌊l i⌋ : ℝ)| ≤ 1 :=
            abs_le.mpr ⟨by linarith [hfl.1], by linarith [hfl.2]⟩
          nlinarith [abs_nonneg (l i - (⌊l i⌋ : ℝ))]
      _ = (d : ℝ) := by simp
      _ ≤ (d : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero d
  exact le_of_sq_le_sq hsq (Nat.cast_nonneg d)

private lemma norm_fourierMeasure_closedCenteredCube_sq_eq {d : ℕ}
    (ξ l : EuclideanSpace ℝ (Fin d)) :
    ‖fourierMeasure (volume.restrict (closedCenteredCube d)) (ξ + l)‖ ^ 2 =
      ∏ i : Fin d, sincBox (ξ i + l i) ^ 2 := by
  rw [fourierMeasure_closedCenteredCube, norm_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [PiLp.add_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- For every orthogonal exponential set `Λ` for `closedCenteredCube d` and every `ξ ∈ ℝ^d`, the
Parseval series `l ↦ ‖fourierMeasure (volume.restrict (closedCenteredCube d)) (ξ + l)‖^2` is
summable over `Λ`. -/
theorem summable_fourierMeasure_sq_closedCenteredCube_of_isOrthogonalExpSet {d : ℕ}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : IsOrthogonalExpSet (closedCenteredCube d) Λ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    Summable (fun l : Λ ↦
      ‖fourierMeasure (volume.restrict (closedCenteredCube d)) (ξ + l.1)‖ ^ 2) := by
  let M : (Fin d → ℤ) → ℝ := fun k ↦ ∏ i : Fin d, sincBoxMajorant (ξ i) (k i)
  have hM : Summable M :=
    summable_pi_prod_of_nonneg (fun i ↦ sincBoxMajorant (ξ i))
      (fun i ↦ sincBoxMajorant_nonneg (ξ i)) (fun i ↦ summable_sincBoxMajorant (ξ i))
  have hinj : Function.Injective (fun (l : Λ) (i : Fin d) ↦ ⌊l.1 i⌋) :=
    fun l₁ l₂ h ↦ Subtype.ext (injective_floor_on_isOrthogonalExpSet hΛ l₁.2 l₂.2 h)
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun l ↦ ?_) (hM.comp_injective hinj)
  rw [norm_fourierMeasure_closedCenteredCube_sq_eq]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun _ _ ↦ sincBox_sq_le_sincBoxMajorant _ _

/-- **Uniform sinc-product tail bound**: given `d`, `ξ`, and `ε > 0`, there is a radius `R > 0`
(independent of `Λ`) such that for every orthogonal exponential set `Λ` for `closedCenteredCube d`,
the Parseval sum over `{l ∈ Λ : l ∉ closedBall 0 R}` is strictly less than `ε`. -/
theorem exists_closedBall_tsum_fourierMeasure_sq_compl_lt (d : ℕ)
    (ξ : EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R > 0, ∀ Λ : Set (EuclideanSpace ℝ (Fin d)),
      IsOrthogonalExpSet (closedCenteredCube d) Λ →
        ∑' l : {l : Λ // l.1 ∉ closedBall 0 R},
          ‖fourierMeasure (volume.restrict (closedCenteredCube d)) (ξ + l.1.1)‖ ^ 2 < ε := by
  let M : (Fin d → ℤ) → ℝ := fun k ↦ ∏ i : Fin d, sincBoxMajorant (ξ i) (k i)
  have hM_nn : ∀ k, 0 ≤ M k := fun k ↦ Finset.prod_nonneg fun i _ ↦ sincBoxMajorant_nonneg _ _
  have hM : Summable M :=
    summable_pi_prod_of_nonneg (fun i ↦ sincBoxMajorant (ξ i))
      (fun i ↦ sincBoxMajorant_nonneg (ξ i)) (fun i ↦ summable_sincBoxMajorant (ξ i))
  obtain ⟨S, hS⟩ := Metric.tendsto_atTop.mp hM.hasSum ε hε
  have hcompl_lt : (∑' k : ↥(S : Set (Fin d → ℤ))ᶜ, M k.1) < ε := by
    have hsplit := hM.sum_add_tsum_compl (s := S)
    have hS0 := hS S Subset.rfl
    rw [Real.dist_eq, abs_sub_comm] at hS0
    linarith [le_abs_self ((∑' k, M k) - ∑ k ∈ S, M k)]
  let R : ℝ := 1 + ∑ k ∈ S, (‖zLatticeVec k‖ + (d : ℝ))
  have hR_pos : 0 < R := by
    have hsum_nn : 0 ≤ ∑ k ∈ S, (‖zLatticeVec k‖ + (d : ℝ)) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  refine ⟨R, hR_pos, fun Λ hΛ ↦ ?_⟩
  let floorVec : EuclideanSpace ℝ (Fin d) → (Fin d → ℤ) := fun l i ↦ ⌊l i⌋
  have hnot_mem : ∀ l : EuclideanSpace ℝ (Fin d),
      l ∉ closedBall 0 R → floorVec l ∉ S := fun l hl hmem ↦ by
    rw [mem_closedBall, dist_zero_right, not_le] at hl
    have htri : ‖l‖ ≤ ‖zLatticeVec (floorVec l)‖ + ‖l - zLatticeVec (floorVec l)‖ := by
      simpa [add_sub_cancel] using
        norm_add_le (zLatticeVec (floorVec l)) (l - zLatticeVec (floorVec l))
    have hle_sum : ‖zLatticeVec (floorVec l)‖ + (d : ℝ) ≤
        ∑ k ∈ S, (‖zLatticeVec k‖ + (d : ℝ)) :=
      Finset.single_le_sum (f := fun k ↦ ‖zLatticeVec k‖ + (d : ℝ))
        (fun k _ ↦ by positivity) hmem
    linarith [norm_sub_floorVec_le l]
  let φ : {l : Λ // l.1 ∉ closedBall 0 R} → ↥(S : Set (Fin d → ℤ))ᶜ :=
    fun l ↦ ⟨floorVec l.1.1, hnot_mem l.1.1 l.2⟩
  have hφ_inj : Function.Injective φ := fun l₁ l₂ h ↦
    Subtype.ext (Subtype.ext (injective_floor_on_isOrthogonalExpSet hΛ l₁.1.2 l₂.1.2
      (congrArg Subtype.val h)))
  have hM_compl : Summable (fun k : ↥(S : Set (Fin d → ℤ))ᶜ ↦ M k.1) := hM.subtype _
  have hcomp_summ : Summable (fun l : {l : Λ // l.1 ∉ closedBall 0 R} ↦ M (φ l).1) :=
    hM_compl.comp_injective hφ_inj
  have hle_term : ∀ l : {l : Λ // l.1 ∉ closedBall 0 R},
      ‖fourierMeasure (volume.restrict (closedCenteredCube d)) (ξ + l.1.1)‖ ^ 2 ≤ M (φ l).1 := by
    intro l
    rw [norm_fourierMeasure_closedCenteredCube_sq_eq]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _)
      fun _ _ ↦ sincBox_sq_le_sincBoxMajorant _ _
  have htail_summ : Summable (fun l : {l : Λ // l.1 ∉ closedBall 0 R} ↦
      ‖fourierMeasure (volume.restrict (closedCenteredCube d)) (ξ + l.1.1)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle_term hcomp_summ
  have h1 : (∑' l : {l : Λ // l.1 ∉ closedBall 0 R},
      ‖fourierMeasure (volume.restrict (closedCenteredCube d)) (ξ + l.1.1)‖ ^ 2) ≤
      ∑' l : {l : Λ // l.1 ∉ closedBall 0 R}, M (φ l).1 :=
    htail_summ.tsum_le_tsum hle_term hcomp_summ
  have h2 : (∑' l : {l : Λ // l.1 ∉ closedBall 0 R}, M (φ l).1) ≤
      ∑' k : ↥(S : Set (Fin d → ℤ))ᶜ, M k.1 :=
    tsum_comp_le_tsum_of_inj hM_compl (fun k ↦ hM_nn k.1) hφ_inj
  exact (h1.trans h2).trans_lt hcompl_lt

end UniformTailBound

/-! ### 3. Weak limits and sequential compactness of cube spectra -/

section WeakLimitsAndCompactness

/-- A set `Γ_lim ⊆ ℝ^d` is the weak limit point set of a sequence `Γ : ℕ → Set ℝ^d` if every point
of `Γ_lim` is a limit of points eventually in `Γ j`, and every convergent sequence along a strictly
monotone subsequence `a k ∈ Γ (ψ k)` has its limit in `Γ_lim`. -/
def IsWeakLimitPointSet {d : ℕ}
    (Γ : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (Γ_lim : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ x ∈ Γ_lim, ∃ a : ℕ → EuclideanSpace ℝ (Fin d),
    (∀ᶠ j in atTop, a j ∈ Γ j) ∧ Tendsto a atTop (𝓝 x)) ∧
  (∀ (ψ : ℕ → ℕ), StrictMono ψ →
    ∀ (a : ℕ → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)),
      (∀ k, a k ∈ Γ (ψ k)) → Tendsto a atTop (𝓝 x) → x ∈ Γ_lim)

lemma isWeakLimitPointSet_def {d : ℕ}
    (Γ : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (Γ_lim : Set (EuclideanSpace ℝ (Fin d))) :
    IsWeakLimitPointSet Γ Γ_lim =
      ((∀ x ∈ Γ_lim, ∃ a : ℕ → EuclideanSpace ℝ (Fin d),
        (∀ᶠ j in atTop, a j ∈ Γ j) ∧ Tendsto a atTop (𝓝 x)) ∧
      (∀ (ψ : ℕ → ℕ), StrictMono ψ →
        ∀ (a : ℕ → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)),
          (∀ k, a k ∈ Γ (ψ k)) → Tendsto a atTop (𝓝 x) → x ∈ Γ_lim)) := rfl

@[grind =] lemma isWeakLimitPointSet_iff {d : ℕ}
    {Γ : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    {Γ_lim : Set (EuclideanSpace ℝ (Fin d))} :
    IsWeakLimitPointSet Γ Γ_lim ↔
      (∀ x ∈ Γ_lim, ∃ a : ℕ → EuclideanSpace ℝ (Fin d),
        (∀ᶠ j in atTop, a j ∈ Γ j) ∧ Tendsto a atTop (𝓝 x)) ∧
      (∀ (ψ : ℕ → ℕ), StrictMono ψ →
        ∀ (a : ℕ → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)),
          (∀ k, a k ∈ Γ (ψ k)) → Tendsto a atTop (𝓝 x) → x ∈ Γ_lim) := Iff.rfl

/-- Every convergent sequence `a j ∈ Γ j` has its limit in `Γ_lim` when
`IsWeakLimitPointSet Γ Γ_lim`. -/
theorem IsWeakLimitPointSet.mem_of_tendsto {d : ℕ}
    {Γ : ℕ → Set (EuclideanSpace ℝ (Fin d))} {Γ_lim : Set (EuclideanSpace ℝ (Fin d))}
    (hw : IsWeakLimitPointSet Γ Γ_lim) {a : ℕ → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (ha : ∀ j, a j ∈ Γ j) (ht : Tendsto a atTop (𝓝 x)) :
    x ∈ Γ_lim :=
  (isWeakLimitPointSet_iff.mp hw).2 id strictMono_id a x ha ht

/-- Any point belonging to `Γ j` for all sufficiently large `j` lies in `Γ_lim`. -/
theorem IsWeakLimitPointSet.mem_of_eventually_mem {d : ℕ}
    {Γ : ℕ → Set (EuclideanSpace ℝ (Fin d))} {Γ_lim : Set (EuclideanSpace ℝ (Fin d))}
    (hw : IsWeakLimitPointSet Γ Γ_lim) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ᶠ j in atTop, x ∈ Γ j) : x ∈ Γ_lim := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hx
  exact (isWeakLimitPointSet_iff.mp hw).2 (fun k ↦ N + k)
    (fun m n hmn ↦ Nat.add_lt_add_left hmn N) (fun _ ↦ x) x
    (fun k ↦ hN (N + k) (Nat.le_add_right N k)) tendsto_const_nhds

/-- When every `Γ j` is nonempty and `IsWeakLimitPointSet Γ Γ_lim`, every `x ∈ Γ_lim` is the
limit of a globally supported sequence `a j ∈ Γ j` for all `j : ℕ`. -/
theorem IsWeakLimitPointSet.exists_forall_mem_tendsto {d : ℕ}
    {Γ : ℕ → Set (EuclideanSpace ℝ (Fin d))} {Γ_lim : Set (EuclideanSpace ℝ (Fin d))}
    (hw : IsWeakLimitPointSet Γ Γ_lim) (hne : ∀ j, (Γ j).Nonempty)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Γ_lim) :
    ∃ a : ℕ → EuclideanSpace ℝ (Fin d), (∀ j, a j ∈ Γ j) ∧ Tendsto a atTop (𝓝 x) := by
  classical
  obtain ⟨a, ha_ev, ha_t⟩ := (isWeakLimitPointSet_iff.mp hw).1 x hx
  obtain ⟨N, hN⟩ := eventually_atTop.mp ha_ev
  let a' : ℕ → EuclideanSpace ℝ (Fin d) := fun j ↦ if N ≤ j then a j else (hne j).some
  refine ⟨a', fun j ↦ ?_, ?_⟩
  · dsimp only [a']; split_ifs with hj; exacts [hN j hj, (hne j).some_mem]
  · refine ha_t.congr' ?_; filter_upwards [eventually_ge_atTop N] with j hj; simp [a', hj]

private lemma eventually_ne_of_tendsto_ne {d : ℕ}
    {a b : ℕ → EuclideanSpace ℝ (Fin d)} {x y : EuclideanSpace ℝ (Fin d)}
    (ha : Tendsto a atTop (𝓝 x)) (hb : Tendsto b atTop (𝓝 y)) (hne : x ≠ y) :
    ∀ᶠ j in atTop, a j ≠ b j := by
  have hpos : 0 < dist x y := dist_pos.mpr hne
  filter_upwards [Metric.tendsto_nhds.mp ha _ (half_pos hpos),
    Metric.tendsto_nhds.mp hb _ (half_pos hpos)] with j hja hjb heq
  have htri : dist x y ≤ dist (a j) x + dist (b j) y := by
    rw [dist_comm (a j) x, heq]; exact dist_triangle x (b j) y
  linarith

/-- A weak limit of cube packings is a cube packing. -/
theorem IsWeakLimitPointSet.isCubePacking {d : ℕ}
    {Γ : ℕ → Set (EuclideanSpace ℝ (Fin d))} {Γ_lim : Set (EuclideanSpace ℝ (Fin d))}
    (hw : IsWeakLimitPointSet Γ Γ_lim) (hΓ : ∀ j, IsCubePacking d (Γ j)) :
    IsCubePacking d Γ_lim := by
  classical
  rw [isCubePacking_iff_diff_notMem_openUnitCube]
  intro x hx y hy hne hmem
  obtain ⟨a, ha_ev, ha_t⟩ := (isWeakLimitPointSet_iff.mp hw).1 x hx
  obtain ⟨b, hb_ev, hb_t⟩ := (isWeakLimitPointSet_iff.mp hw).1 y hy
  have hne_ev := eventually_ne_of_tendsto_ne ha_t hb_t hne
  have hfreq_coord : ∃ i : Fin d, ∃ᶠ j in atTop,
      a j ∈ Γ j ∧ b j ∈ Γ j ∧ a j ≠ b j ∧ 1 ≤ |a j i - b j i| := by
    by_contra hno
    have hno' : ∀ i : Fin d, ∀ᶠ j in atTop,
        ¬ (a j ∈ Γ j ∧ b j ∈ Γ j ∧ a j ≠ b j ∧ 1 ≤ |a j i - b j i|) :=
      fun i ↦ not_frequently.mp fun hf ↦ hno ⟨i, hf⟩
    have hall : ∀ᶠ j in atTop, a j ∈ Γ j ∧ b j ∈ Γ j ∧ a j ≠ b j ∧
        ∀ i : Fin d, ¬ (a j ∈ Γ j ∧ b j ∈ Γ j ∧ a j ≠ b j ∧ 1 ≤ |a j i - b j i|) :=
      ha_ev.and (hb_ev.and (hne_ev.and (eventually_all.mpr hno')))
    obtain ⟨j, hja, hjb, hjne, hbad⟩ := hall.exists
    obtain ⟨i, hi⟩ := exists_one_le_abs_sub_of_isCubePacking (hΓ j) hja hjb hjne
    exact hbad i ⟨hja, hjb, hjne, hi⟩
  obtain ⟨i, hfreq⟩ := hfreq_coord
  have ht_abs : Tendsto (fun j ↦ |a j i - b j i|) atTop (𝓝 |x i - y i|) :=
    (((continuous_apply i).comp
        (EuclideanSpace.equiv (Fin d) ℝ).continuous).continuousAt.tendsto.comp
      ha_t |>.sub (((continuous_apply i).comp
        (EuclideanSpace.equiv (Fin d) ℝ).continuous).continuousAt.tendsto.comp hb_t)).abs
  have hle : 1 ≤ |x i - y i| :=
    isClosed_Ici.mem_of_frequently_of_tendsto (hfreq.mono fun _ h ↦ h.2.2.2) ht_abs
  have hxi := hmem i
  rw [PiLp.sub_apply, Set.mem_Ioo] at hxi
  linarith [abs_lt.mpr hxi]

/-- A weak limit of orthogonal exponential sets for `closedCenteredCube d` is an orthogonal
exponential set for `closedCenteredCube d`. -/
theorem IsWeakLimitPointSet.isOrthogonalExpSet {d : ℕ}
    {Γ : ℕ → Set (EuclideanSpace ℝ (Fin d))} {Γ_lim : Set (EuclideanSpace ℝ (Fin d))}
    (hw : IsWeakLimitPointSet Γ Γ_lim)
    (hΓ : ∀ j, IsOrthogonalExpSet (closedCenteredCube d) (Γ j)) :
    IsOrthogonalExpSet (closedCenteredCube d) Γ_lim := by
  rw [isOrthogonalExpSet_iff_fourierMeasure]
  refine ⟨measurableSet_closedCenteredCube d, by simp, by simp, fun x hx y hy hne ↦ ?_⟩
  obtain ⟨a, ha_ev, ha_t⟩ := (isWeakLimitPointSet_iff.mp hw).1 x hx
  obtain ⟨b, hb_ev, hb_t⟩ := (isWeakLimitPointSet_iff.mp hw).1 y hy
  have hne_ev := eventually_ne_of_tendsto_ne ha_t hb_t hne
  have hzero_ev : ∀ᶠ j in atTop,
      fourierMeasure (volume.restrict (closedCenteredCube d)) (a j - b j) = 0 := by
    filter_upwards [ha_ev, hb_ev, hne_ev] with j hja hjb hjne
    exact (isOrthogonalExpSet_iff_fourierMeasure.mp (hΓ j)).2.2.2 (a j) hja (b j) hjb hjne
  have ht_f : Tendsto (fun j ↦ fourierMeasure (volume.restrict (closedCenteredCube d)) (a j - b j))
      atTop (𝓝 (fourierMeasure (volume.restrict (closedCenteredCube d)) (x - y))) :=
    (continuous_fourierMeasure _).continuousAt.tendsto.comp (ha_t.sub hb_t)
  exact tendsto_nhds_unique ht_f (tendsto_const_nhds.congr' (hzero_ev.mono fun _ h ↦ h.symm))

private lemma eventually_cover_closedBall_of_isWeakLimitPointSet
    {d : ℕ} {Γ : ℕ → Set (EuclideanSpace ℝ (Fin d))} {Γ_lim : Set (EuclideanSpace ℝ (Fin d))}
    (hw : IsWeakLimitPointSet Γ Γ_lim) (hΓ : ∀ j, IsCubePacking d (Γ j))
    (R : ℝ) (F : Finset (EuclideanSpace ℝ (Fin d)))
    (hF : ∀ z, z ∈ F ↔ z ∈ Γ_lim ∧ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
    (a' : EuclideanSpace ℝ (Fin d) → ℕ → EuclideanSpace ℝ (Fin d))
    (ha'_mem : ∀ x ∈ F, ∀ᶠ j in atTop, a' x j ∈ Γ j)
    (ha'_t : ∀ x ∈ F, Tendsto (a' x) atTop (𝓝 x)) :
    ∀ᶠ j in atTop,
      ∀ γ ∈ Γ j ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ∃ x ∈ F, γ = a' x j := by
  by_contra hno
  rw [not_eventually] at hno
  have hfreq : ∃ᶠ j in atTop,
      ∃ γ ∈ Γ j ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ∀ x ∈ F, γ ≠ a' x j := by
    refine hno.mono fun j hj ↦ ?_; push Not at hj; exact hj
  obtain ⟨ψ, hψ_mono, hψ⟩ := extraction_of_frequently_atTop hfreq
  choose b hb_mem hb_ne using hψ
  obtain ⟨z, hz_ball, σ, hσ_mono, hz_lim⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).tendsto_subseq fun k ↦ (hb_mem k).2
  have hz_Γ : z ∈ Γ_lim :=
    (isWeakLimitPointSet_iff.mp hw).2 (ψ ∘ σ) (hψ_mono.comp hσ_mono) (b ∘ σ) z
      (fun k ↦ (hb_mem (σ k)).1) hz_lim
  have hz_F : z ∈ F := (hF z).mpr ⟨hz_Γ, hz_ball⟩
  have haz_mem : ∀ᶠ k in atTop, a' z (ψ (σ k)) ∈ Γ (ψ (σ k)) :=
    (hψ_mono.comp hσ_mono).tendsto_atTop.eventually (ha'_mem z hz_F)
  have haz_lim : Tendsto (fun k ↦ a' z (ψ (σ k))) atTop (𝓝 z) :=
    (ha'_t z hz_F).comp (hψ_mono.comp hσ_mono).tendsto_atTop
  have hdist_lt : ∀ᶠ k in atTop, dist (b (σ k)) (a' z (ψ (σ k))) < 1 := by
    filter_upwards [Metric.tendsto_nhds.mp hz_lim _ (by norm_num : (0 : ℝ) < 1 / 2),
      Metric.tendsto_nhds.mp haz_lim _ (by norm_num : (0 : ℝ) < 1 / 2)] with k hk1 hk2
    have h1 : dist (b (σ k)) z < 1 / 2 := hk1
    have h2 : dist (a' z (ψ (σ k))) z < 1 / 2 := hk2
    exact (dist_triangle (b (σ k)) z (a' z (ψ (σ k)))).trans_lt
      (by linarith [dist_comm z (a' z (ψ (σ k)))])
  obtain ⟨k, hkm, hkd⟩ := (haz_mem.and hdist_lt).exists
  have hbeq : b (σ k) = a' z (ψ (σ k)) := by
    by_contra hne
    have hsep := norm_sub_ge_one_of_isCubePacking (hΓ (ψ (σ k))) (hb_mem (σ k)).1 hkm hne
    rw [← dist_eq_norm] at hsep
    linarith
  exact hb_ne (σ k) z hz_F hbeq

/-- Weak convergence of sums of continuous functions supported inside a closed ball along a weak
limit of cube packings. -/
theorem IsWeakLimitPointSet.tendsto_tsum_of_support_subset_closedBall
    {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {Γ : ℕ → Set (EuclideanSpace ℝ (Fin d))} {Γ_lim : Set (EuclideanSpace ℝ (Fin d))}
    (hw : IsWeakLimitPointSet Γ Γ_lim) (hΓ : ∀ j, IsCubePacking d (Γ j))
    {g : EuclideanSpace ℝ (Fin d) → E} (hg_cont : Continuous g) {R : ℝ}
    (hg_supp : ∀ z, z ∉ closedBall (0 : EuclideanSpace ℝ (Fin d)) R → g z = 0) :
    Tendsto (fun j ↦ ∑' γ : Γ j, g γ.1) atTop (𝓝 (∑' γ : Γ_lim, g γ.1)) := by
  classical
  have hpack_lim : IsCubePacking d Γ_lim := hw.isCubePacking hΓ
  have hF_fin : (Γ_lim ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) R).Finite :=
    finite_inter_closedBall_of_isCubePacking hpack_lim 0 R
  let F : Finset (EuclideanSpace ℝ (Fin d)) := hF_fin.toFinset
  choose a ha_spec using fun x : F ↦
    (isWeakLimitPointSet_iff.mp hw).1 x.1 (hF_fin.mem_toFinset.mp x.2).1
  let a' : EuclideanSpace ℝ (Fin d) → ℕ → EuclideanSpace ℝ (Fin d) := fun x j ↦
    if hx : x ∈ F then a ⟨x, hx⟩ j else 0
  have ha'_mem_pt : ∀ x ∈ F, ∀ᶠ j in atTop, a' x j ∈ Γ j := fun x hx ↦
    (ha_spec ⟨x, hx⟩).1.mono fun j hj ↦ by simpa [a', hx] using hj
  have ha'_mem : ∀ᶠ j in atTop, ∀ x ∈ F, a' x j ∈ Γ j := (eventually_all_finset F).mpr ha'_mem_pt
  have ha'_t : ∀ x ∈ F, Tendsto (a' x) atTop (𝓝 x) := fun x hx ↦
    ((ha_spec ⟨x, hx⟩).2).congr fun j ↦ by simp [a', hx]
  have ha'_close : ∀ᶠ j in atTop, ∀ x ∈ F, dist (a' x j) x < 1 / 3 :=
    (eventually_all_finset F).mpr fun x hx ↦ Metric.tendsto_nhds.mp (ha'_t x hx) _ (by norm_num)
  have ha'_inj :
      ∀ᶠ j in atTop, Set.InjOn (fun x ↦ a' x j) (F : Set (EuclideanSpace ℝ (Fin d))) := by
    filter_upwards [ha'_close] with j hclose x hx y hy heq
    dsimp only at heq
    by_contra hne
    have hsep : 1 ≤ ‖x - y‖ := norm_sub_ge_one_of_isCubePacking hpack_lim
      (hF_fin.mem_toFinset.mp hx).1 (hF_fin.mem_toFinset.mp hy).1 hne
    rw [← dist_eq_norm] at hsep
    have htri : dist x y ≤ dist (a' x j) x + dist (a' y j) y := by
      calc dist x y ≤ dist x (a' x j) + dist (a' x j) y := dist_triangle _ _ _
        _ = dist (a' x j) x + dist (a' y j) y := by rw [dist_comm x (a' x j), heq]
    linarith [hclose x hx, hclose y hy]
  have ha'_cover := eventually_cover_closedBall_of_isWeakLimitPointSet hw hΓ R F
    (fun z ↦ hF_fin.mem_toFinset) a' ha'_mem_pt ha'_t
  have htsum_lim : (∑' γ : Γ_lim, g γ.1) = ∑ x ∈ F, g x := by
    let f_lim : {x // x ∈ F} → Γ_lim := fun x ↦ ⟨x.1, (hF_fin.mem_toFinset.mp x.2).1⟩
    rw [tsum_eq_sum (s := F.attach.image f_lim) fun γ hγ ↦ hg_supp γ.1 fun hball ↦
      hγ (Finset.mem_image.mpr ⟨⟨γ.1, hF_fin.mem_toFinset.mpr ⟨γ.2, hball⟩⟩,
        Finset.mem_attach _ _, rfl⟩)]
    rw [Finset.sum_image (f := fun γ : Γ_lim ↦ g γ.1) (g := f_lim)
      (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : Γ_lim → _) h))]
    exact Finset.sum_attach F fun x ↦ g x
  have htsum_ev : ∀ᶠ j in atTop, (∑' γ : Γ j, g γ.1) = ∑ x ∈ F, g (a' x j) := by
    filter_upwards [ha'_mem, ha'_inj, ha'_cover] with j hmem hinj hcov
    let f_j : {x // x ∈ F} → Γ j := fun x ↦ ⟨a' x.1 j, hmem x.1 x.2⟩
    rw [tsum_eq_sum (s := F.attach.image f_j) fun γ hγ ↦ hg_supp γ.1 fun hball ↦ by
      obtain ⟨x, hxF, hxeq⟩ := hcov γ.1 ⟨γ.2, hball⟩
      exact hγ (Finset.mem_image.mpr ⟨⟨x, hxF⟩, Finset.mem_attach _ _, Subtype.ext hxeq.symm⟩)]
    rw [Finset.sum_image (f := fun γ : Γ j ↦ g γ.1) (g := f_j)
      (fun x _ y _ h ↦ Subtype.ext (hinj x.2 y.2 (congrArg (Subtype.val : Γ j → _) h)))]
    exact Finset.sum_attach F fun x ↦ g (a' x j)
  have ht_sum : Tendsto (fun j ↦ ∑ x ∈ F, g (a' x j)) atTop (𝓝 (∑ x ∈ F, g x)) :=
    tendsto_finsetSum F fun x hx ↦ hg_cont.continuousAt.tendsto.comp (ha'_t x hx)
  rw [htsum_lim]
  exact ht_sum.congr' (htsum_ev.mono fun _ h ↦ h.symm)

/-- Weak convergence of sums of continuous compactly supported functions along a weak limit of
cube packings. -/
theorem IsWeakLimitPointSet.tendsto_tsum_of_continuous_hasCompactSupport
    {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {Γ : ℕ → Set (EuclideanSpace ℝ (Fin d))} {Γ_lim : Set (EuclideanSpace ℝ (Fin d))}
    (hw : IsWeakLimitPointSet Γ Γ_lim) (hΓ : ∀ j, IsCubePacking d (Γ j))
    {f : EuclideanSpace ℝ (Fin d) → E} (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) :
    Tendsto (fun j ↦ ∑' γ : Γ j, f γ.1) atTop (𝓝 (∑' γ : Γ_lim, f γ.1)) := by
  obtain ⟨R, hR⟩ := hf_supp.isBounded.subset_closedBall 0
  refine hw.tendsto_tsum_of_support_subset_closedBall hΓ hf_cont (R := R)
    fun z hz ↦ image_eq_zero_of_notMem_tsupport fun htz ↦ hz (hR htz)

private def diagStep {P : ℕ → (ℕ → ℕ) → Prop}
    (hstep : ∀ m (f : ℕ → ℕ), StrictMono f → ∃ g : ℕ → ℕ, StrictMono g ∧ P m (f ∘ g))
    (m : ℕ) (prev : {f : ℕ → ℕ // StrictMono f}) : {g : ℕ → ℕ // StrictMono g} :=
  ⟨(hstep m prev.1 prev.2).choose, (hstep m prev.1 prev.2).choose_spec.1⟩

private def diagState {P : ℕ → (ℕ → ℕ) → Prop}
    (hstep : ∀ m (f : ℕ → ℕ), StrictMono f → ∃ g : ℕ → ℕ, StrictMono g ∧ P m (f ∘ g)) :
    ℕ → {f : ℕ → ℕ // StrictMono f}
  | 0 => ⟨id, strictMono_id⟩
  | m + 1 =>
    let prev := diagState hstep m
    let step := diagStep hstep m prev
    ⟨prev.1 ∘ step.1, prev.2.comp step.2⟩

private def diagBridge {P : ℕ → (ℕ → ℕ) → Prop}
    (hstep : ∀ m (f : ℕ → ℕ), StrictMono f → ∃ g : ℕ → ℕ, StrictMono g ∧ P m (f ∘ g))
    (s : ℕ) : ℕ → ℕ → ℕ
  | 0 => id
  | k + 1 => diagBridge hstep s k ∘ (diagStep hstep (s + k) (diagState hstep (s + k))).1

private lemma diagBridge_strictMono {P : ℕ → (ℕ → ℕ) → Prop}
    (hstep : ∀ m (f : ℕ → ℕ), StrictMono f → ∃ g : ℕ → ℕ, StrictMono g ∧ P m (f ∘ g))
    (s k : ℕ) : StrictMono (diagBridge hstep s k) := by
  induction k with
  | zero => exact strictMono_id
  | succ k ih => exact ih.comp (diagStep hstep (s + k) (diagState hstep (s + k))).2

private lemma diagState_add {P : ℕ → (ℕ → ℕ) → Prop}
    (hstep : ∀ m (f : ℕ → ℕ), StrictMono f → ∃ g : ℕ → ℕ, StrictMono g ∧ P m (f ∘ g))
    (s k : ℕ) : (diagState hstep (s + k)).1 = (diagState hstep s).1 ∘ diagBridge hstep s k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (diagState hstep (s + k)).1 ∘ (diagStep hstep (s + k) (diagState hstep (s + k))).1 = _
    rw [ih]; rfl

private lemma exists_strictMono_diagonal
    (P : ℕ → (ℕ → ℕ) → Prop)
    (hstep : ∀ m (f : ℕ → ℕ), StrictMono f → ∃ g : ℕ → ℕ, StrictMono g ∧ P m (f ∘ g))
    (hmono : ∀ m f g, StrictMono g → P m f → P m (f ∘ g)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m : ℕ, P m (fun k ↦ φ (m + k)) := by
  let φ : ℕ → ℕ := fun n ↦ (diagState hstep (n + 1)).1 n
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦ by
    dsimp only [φ]
    change (diagState hstep (n + 1)).1 n <
      (diagState hstep (n + 1)).1 ((diagStep hstep (n + 1) (diagState hstep (n + 1))).1 (n + 1))
    exact (diagState hstep (n + 1)).2
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self n)
        ((diagStep hstep (n + 1) (diagState hstep (n + 1))).2.id_le (n + 1)))
  refine ⟨φ, hφ_mono, fun m ↦ ?_⟩
  let tail : ℕ → ℕ := fun k ↦ diagBridge hstep (m + 1) k (m + k)
  have htail_mono : StrictMono tail := strictMono_nat_of_lt_succ fun k ↦ by
    dsimp only [tail, diagBridge]
    exact diagBridge_strictMono hstep (m + 1) k
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self (m + k))
        ((diagStep hstep (m + 1 + k) (diagState hstep (m + 1 + k))).2.id_le (m + k + 1)))
  have hcomp : (fun k ↦ φ (m + k)) = (diagState hstep (m + 1)).1 ∘ tail := by
    ext k; dsimp only [φ, Function.comp_apply, tail]
    rw [show m + k + 1 = m + 1 + k by omega, diagState_add]; rfl
  rw [hcomp]
  exact hmono m (diagState hstep (m + 1)).1 tail htail_mono
    (hstep m (diagState hstep m).1 (diagState hstep m).2).choose_spec.2

private lemma exists_subseq_converge_on_closedBall {d : ℕ}
    (Λ : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (hΛ : ∀ n, IsOrthogonalExpSet (closedCenteredCube d) (Λ n)) (m : ℕ) :
    ∃ (ψ : ℕ → ℕ) (k : ℕ) (p : ℕ → Fin k → EuclideanSpace ℝ (Fin d))
      (q : Fin k → EuclideanSpace ℝ (Fin d)),
      StrictMono ψ ∧
      (∀ n, Set.range (p n) = Λ (ψ n) ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) m) ∧
      (∀ i : Fin k, Tendsto (fun n ↦ p n i) atTop (𝓝 (q i))) := by
  classical
  let B : ℕ := (2 * m + 1) ^ d
  let c : ℕ → Fin (B + 1) := fun n ↦
    ⟨(Λ n ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) m).ncard,
      Nat.lt_succ_of_le (ncard_inter_closedBall_nat_le_of_isOrthogonalExpSet (hΛ n) m)⟩
  obtain ⟨k₀, hk₀_inf⟩ := Finite.exists_infinite_fiber c
  have hk₀_set : (c ⁻¹' {k₀}).Infinite := Set.infinite_coe_iff.mp hk₀_inf
  have hfreq : ∃ᶠ n in atTop, c n = k₀ := frequently_atTop.mpr fun a ↦ by
    obtain ⟨b, hb_mem, hba⟩ := hk₀_set.exists_gt a
    exact ⟨b, hba.le, hb_mem⟩
  obtain ⟨σ₀, hσ₀_mono, hσ₀_eq⟩ := extraction_of_frequently_atTop hfreq
  let k : ℕ := k₀.1
  have hfin : ∀ n, (Λ (σ₀ n) ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) m).Finite :=
    fun n ↦ finite_inter_closedBall_of_isOrthogonalExpSet (hΛ (σ₀ n)) 0 m
  have hcard : ∀ n, (hfin n).toFinset.card = k := fun n ↦ by
    rw [← Set.ncard_eq_toFinset_card _ (hfin n)]; exact congrArg Fin.val (hσ₀_eq n)
  let e : ∀ n, Fin k ≃ (hfin n).toFinset := fun n ↦
    (Fintype.equivFinOfCardEq (by simp [hcard n])).symm
  let p₀ : ℕ → Fin k → EuclideanSpace ℝ (Fin d) := fun n i ↦ (e n i).1
  have hp₀_range : ∀ n, Set.range (p₀ n) =
      Λ (σ₀ n) ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) m := fun n ↦ by
    ext x; simp only [Set.mem_range, p₀]
    refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ (hfin n).mem_toFinset.mp (e n i).2, fun hx ↦ ?_⟩
    obtain ⟨i, hi⟩ := (e n).surjective ⟨x, (hfin n).mem_toFinset.mpr hx⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  let Kpi : Set (Fin k → EuclideanSpace ℝ (Fin d)) :=
    Set.univ.pi fun _ ↦ closedBall (0 : EuclideanSpace ℝ (Fin d)) m
  have hKpi_cpt : IsCompact Kpi := isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 (m : ℝ)
  have hp₀_mem : ∀ n, p₀ n ∈ Kpi := fun n i _ ↦ ((hfin n).mem_toFinset.mp (e n i).2).2
  obtain ⟨q, _, σ₁, hσ₁_mono, hq_lim⟩ := hKpi_cpt.tendsto_subseq hp₀_mem
  refine ⟨σ₀ ∘ σ₁, k, p₀ ∘ σ₁, q, hσ₀_mono.comp hσ₁_mono,
    fun n ↦ hp₀_range (σ₁ n), fun i ↦ (tendsto_pi_nhds.mp hq_lim) i⟩

/-- **Sequential weak compactness for orthogonal exponential sets on the cube**: every sequence
of orthogonal exponential sets for `closedCenteredCube d` has a subsequence converging in the
weak-limit sense to an orthogonal exponential set. -/
theorem exists_subseq_weakLimit_isOrthogonalExpSet {d : ℕ}
    (Γ : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (hΓ : ∀ n, IsOrthogonalExpSet (closedCenteredCube d) (Γ n)) :
    ∃ (φ : ℕ → ℕ) (Γ_lim : Set (EuclideanSpace ℝ (Fin d))),
      StrictMono φ ∧
      IsOrthogonalExpSet (closedCenteredCube d) Γ_lim ∧
      IsWeakLimitPointSet (Γ ∘ φ) Γ_lim := by
  let P (m : ℕ) (f : ℕ → ℕ) : Prop :=
    ∃ (k : ℕ) (p : ℕ → Fin k → EuclideanSpace ℝ (Fin d))
      (q : Fin k → EuclideanSpace ℝ (Fin d)),
      (∀ n, Set.range (p n) = Γ (f n) ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) m) ∧
      (∀ i : Fin k, Tendsto (fun n ↦ p n i) atTop (𝓝 (q i)))
  have hstep : ∀ m (f : ℕ → ℕ), StrictMono f → ∃ g : ℕ → ℕ, StrictMono g ∧ P m (f ∘ g) :=
    fun m f _ ↦ by
      obtain ⟨g, k, p, q, hg_mono, hrange, htend⟩ :=
        exists_subseq_converge_on_closedBall (fun n ↦ Γ (f n)) (fun n ↦ hΓ (f n)) m
      exact ⟨g, hg_mono, k, p, q, hrange, htend⟩
  have hmono : ∀ m f g, StrictMono g → P m f → P m (f ∘ g) := by
    rintro m f g hg ⟨k, p, q, hrange, htend⟩
    exact ⟨k, p ∘ g, q, fun n ↦ hrange (g n), fun i ↦ (htend i).comp hg.tendsto_atTop⟩
  obtain ⟨φ, hφ_mono, hP⟩ := exists_strictMono_diagonal P hstep hmono
  let Γ_lim : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | ∃ a : ℕ → EuclideanSpace ℝ (Fin d),
      (∀ᶠ j in atTop, a j ∈ Γ (φ j)) ∧ Tendsto a atTop (𝓝 x)}
  have hw : IsWeakLimitPointSet (Γ ∘ φ) Γ_lim := by
    rw [isWeakLimitPointSet_iff]
    refine ⟨fun x hx ↦ hx, fun ψ hψ_mono a x ha_mem ha_lim ↦ ?_⟩
    obtain ⟨R, hR⟩ := (ha_lim.cauchySeq.isBounded_range).subset_closedBall 0
    obtain ⟨m, hm⟩ := exists_nat_ge R
    have ha_ball : ∀ k, a k ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) m := fun k ↦
      closedBall_subset_closedBall hm (hR ⟨k, rfl⟩)
    obtain ⟨k, p, q, hrange, htend⟩ := hP m
    have hmem_range : ∀ r ≥ m, ∃ i : Fin k, a r = p (ψ r - m) i := fun r hr ↦ by
      have hψr : m ≤ ψ r := hr.trans (hψ_mono.id_le r)
      have har : a r ∈ Γ (φ (m + (ψ r - m))) ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) m := by
        rw [Nat.add_sub_cancel' hψr]; exact ⟨ha_mem r, ha_ball r⟩
      rw [← hrange (ψ r - m)] at har
      obtain ⟨i, hi⟩ := har; exact ⟨i, hi.symm⟩
    have hnonempty : 0 < k := by
      by_contra hk0
      obtain ⟨i, _⟩ := hmem_range m le_rfl
      exact Fin.elim0 (Nat.eq_zero_of_not_pos hk0 ▸ i)
    have hex_i : ∃ i₀ : Fin k, ∃ᶠ r in atTop, a r = p (ψ r - m) i₀ := by
      let idx : ℕ → Fin k := fun r ↦
        if hr : m ≤ r then (hmem_range r hr).choose else ⟨0, hnonempty⟩
      obtain ⟨i₀, hi₀⟩ := Finite.exists_infinite_fiber idx
      have hi₀_set : (idx ⁻¹' {i₀}).Infinite := Set.infinite_coe_iff.mp hi₀
      refine ⟨i₀, frequently_atTop.mpr fun N ↦ ?_⟩
      obtain ⟨r, hr_mem, hr_gt⟩ := hi₀_set.exists_gt (max N m)
      have hrm : m ≤ r := (le_max_right N m).trans hr_gt.le
      refine ⟨r, (le_max_left N m).trans hr_gt.le, ?_⟩
      change (if hr : m ≤ r then (hmem_range r hr).choose else ⟨0, hnonempty⟩) = i₀ at hr_mem
      rw [dite_eq_left hrm] at hr_mem
      exact hr_mem ▸ (hmem_range r hrm).choose_spec
    obtain ⟨i₀, hfreq_i⟩ := hex_i
    obtain ⟨σ, hσ_mono, hσ_eq⟩ := extraction_of_frequently_atTop hfreq_i
    have ht_diff : Tendsto (fun s ↦ ψ (σ s) - m) atTop atTop :=
      tendsto_atTop_atTop.mpr fun N ↦ ⟨N + m, fun s hs ↦
        Nat.le_sub_of_add_le (hs.trans ((hψ_mono.comp hσ_mono).id_le s))⟩
    have ha_sub_q : Tendsto (fun s ↦ a (σ s)) atTop (𝓝 (q i₀)) :=
      ((htend i₀).comp ht_diff).congr fun s ↦ (hσ_eq s).symm
    have hx_eq : x = q i₀ := tendsto_nhds_unique (ha_lim.comp hσ_mono.tendsto_atTop) ha_sub_q
    refine ⟨fun j ↦ if hj : m ≤ j then p (j - m) i₀ else 0, ?_, ?_⟩
    · filter_upwards [eventually_ge_atTop m] with j hj
      rw [dite_eq_left hj]
      have hinc : p (j - m) i₀ ∈ Set.range (p (j - m)) := ⟨i₀, rfl⟩
      rw [hrange (j - m)] at hinc; dsimp only at hinc
      rw [Nat.add_sub_cancel' hj] at hinc; exact hinc.1
    · rw [hx_eq]
      have ht_sub : Tendsto (fun j : ℕ ↦ j - m) atTop atTop :=
        tendsto_atTop_atTop.mpr fun N ↦ ⟨N + m, fun j hj ↦ by omega⟩
      exact ((htend i₀).comp ht_sub).congr' (by
        filter_upwards [eventually_ge_atTop m] with j hj; simp [hj])
  exact ⟨φ, Γ_lim, hφ_mono, hw.isOrthogonalExpSet fun n ↦ hΓ (φ n), hw⟩

private lemma spectralSum_sub_cutoff_lt {d : ℕ}
    {ξ : EuclideanSpace ℝ (Fin d)} {R ε : ℝ}
    (htail : ∀ Λ : Set (EuclideanSpace ℝ (Fin d)),
      IsOrthogonalExpSet (closedCenteredCube d) Λ →
        ∑' l : {l : Λ // l.1 ∉ closedBall 0 R},
          ‖fourierMeasure (volume.restrict (closedCenteredCube d)) (ξ + l.1.1)‖ ^ 2 < ε)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hχ_bounds : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1)
    (hχ_one : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R, χ z = 1)
    {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsOrthogonalExpSet (closedCenteredCube d) Λ) :
    0 ≤ spectralSum (volume.restrict (closedCenteredCube d)) Λ ξ -
      (∑' γ : Λ, χ γ.1 *
        ‖fourierMeasure (volume.restrict (closedCenteredCube d)) (ξ + γ.1)‖ ^ 2) ∧
    spectralSum (volume.restrict (closedCenteredCube d)) Λ ξ -
      (∑' γ : Λ, χ γ.1 *
        ‖fourierMeasure (volume.restrict (closedCenteredCube d)) (ξ + γ.1)‖ ^ 2) < ε := by
  let f_full : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun z ↦ ‖fourierMeasure (volume.restrict (closedCenteredCube d)) (ξ + z)‖ ^ 2
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ χ z * f_full z
  have hsum_full : Summable (fun γ : Λ ↦ f_full γ.1) :=
    summable_fourierMeasure_sq_closedCenteredCube_of_isOrthogonalExpSet hΛ ξ
  have hsum_g : Summable (fun γ : Λ ↦ g γ.1) :=
    Summable.of_nonneg_of_le (fun γ ↦ mul_nonneg (hχ_bounds γ.1).1 (sq_nonneg _))
      (fun γ ↦ mul_le_of_le_one_left (sq_nonneg _) (hχ_bounds γ.1).2) hsum_full
  have hdiff_eq : spectralSum (volume.restrict (closedCenteredCube d)) Λ ξ -
      (∑' γ : Λ, g γ.1) = ∑' γ : Λ, (1 - χ γ.1) * f_full γ.1 := by
    rw [spectralSum_def, ← hsum_full.tsum_sub hsum_g]
    exact tsum_congr fun γ ↦ by dsimp only [g, f_full]; ring
  have hdiff_nn : 0 ≤ ∑' γ : Λ, (1 - χ γ.1) * f_full γ.1 :=
    tsum_nonneg fun γ ↦ mul_nonneg (sub_nonneg.mpr (hχ_bounds γ.1).2) (sq_nonneg _)
  let incl : {γ : Λ // γ.1 ∉ closedBall (0 : EuclideanSpace ℝ (Fin d)) R} → Λ := Subtype.val
  have hsupp : Function.support (fun γ : Λ ↦ (1 - χ γ.1) * f_full γ.1) ⊆ Set.range incl :=
    fun γ hγ ↦ ⟨⟨γ, fun hmem ↦ hγ (by dsimp only; rw [hχ_one γ.1 hmem, sub_self, zero_mul])⟩, rfl⟩
  have hsplit_eq : (∑' γ : {γ : Λ // γ.1 ∉ closedBall (0 : EuclideanSpace ℝ (Fin d)) R},
        (1 - χ γ.1.1) * f_full γ.1.1) = ∑' γ : Λ, (1 - χ γ.1) * f_full γ.1 :=
    Subtype.val_injective.tsum_eq hsupp
  rw [hdiff_eq]
  refine ⟨hdiff_nn, ?_⟩
  rw [← hsplit_eq]
  have hout_summ : Summable
      (fun γ : {γ : Λ // γ.1 ∉ closedBall (0 : EuclideanSpace ℝ (Fin d)) R} ↦ f_full γ.1.1) :=
    hsum_full.subtype _
  have hout_le : (∑' γ : {γ : Λ // γ.1 ∉ closedBall (0 : EuclideanSpace ℝ (Fin d)) R},
        (1 - χ γ.1.1) * f_full γ.1.1) ≤
      ∑' γ : {γ : Λ // γ.1 ∉ closedBall (0 : EuclideanSpace ℝ (Fin d)) R}, f_full γ.1.1 :=
    (hout_summ.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (sub_nonneg.mpr (hχ_bounds _).2) (sq_nonneg _))
      fun _ ↦ mul_le_of_le_one_left (sq_nonneg _) (sub_le_self 1 (hχ_bounds _).1)).tsum_le_tsum
      (fun _ ↦ mul_le_of_le_one_left (sq_nonneg _) (sub_le_self 1 (hχ_bounds _).1)) hout_summ
  exact hout_le.trans_lt (htail Λ hΛ)

/-- **Sequential weak compactness of cube spectra (`[GL16, Section 3]`, `[Kol16]`)**: any sequence
of spectra `Γ n` of `closedCenteredCube d` admits a strictly monotone subsequence `Γ ∘ φ` whose
weak limit `Γ_lim` is again a spectrum of `closedCenteredCube d`, contains every point lying
eventually in `Γ (φ j)`, and satisfies `∑' γ : Γ (φ j), f γ → ∑' γ : Γ_lim, f γ` for every
continuous compactly supported `f : ℝ^d → ℂ`. -/
theorem exists_subseq_weakLimit_isSpectrumExpSet {d : ℕ}
    (Γ : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (hΓ : ∀ n, IsSpectrumExpSet (closedCenteredCube d) (Γ n)) :
    ∃ (φ : ℕ → ℕ) (Γ_lim : Set (EuclideanSpace ℝ (Fin d))),
      StrictMono φ ∧
      IsSpectrumExpSet (closedCenteredCube d) Γ_lim ∧
      IsWeakLimitPointSet (Γ ∘ φ) Γ_lim ∧
      (∀ x, (∀ᶠ j in atTop, x ∈ Γ (φ j)) → x ∈ Γ_lim) ∧
      (∀ f : EuclideanSpace ℝ (Fin d) → ℂ, Continuous f → HasCompactSupport f →
        Tendsto (fun j ↦ ∑' γ : Γ (φ j), f γ.1) atTop (𝓝 (∑' γ : Γ_lim, f γ.1))) := by
  classical
  have hΓ_orth : ∀ n, IsOrthogonalExpSet (closedCenteredCube d) (Γ n) :=
    fun n ↦ (hΓ n).isOrthogonalExpSet
  obtain ⟨φ, Γ_lim, hφ_mono, horth_lim, hw⟩ :=
    exists_subseq_weakLimit_isOrthogonalExpSet Γ hΓ_orth
  have hspec_lim : IsSpectrumExpSet (closedCenteredCube d) Γ_lim := by
    rw [isSpectrumExpSet_closedCenteredCube_iff_spectralSum_eq_one]
    intro ξ
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨R, _, htail⟩ :=
      exists_closedBall_tsum_fourierMeasure_sq_compl_lt d ξ (by positivity : 0 < ε / 3)
    let χ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ max 0 (min 1 (R + 1 - ‖z‖))
    have hχ_cont : Continuous χ := by fun_prop
    have hχ_bounds : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1 := fun z ↦
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hχ_one : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R, χ z = 1 := fun z hz ↦ by
      rw [mem_closedBall, dist_zero_right] at hz
      simp [χ, min_eq_left (by linarith : 1 ≤ R + 1 - ‖z‖)]
    have hχ_zero : ∀ z, z ∉ closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1) →
        χ z = 0 := fun z hz ↦ by
      rw [mem_closedBall, dist_zero_right, not_le] at hz
      exact max_eq_left (min_le_of_right_le (by linarith))
    let f_full : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun z ↦ ‖fourierMeasure (volume.restrict (closedCenteredCube d)) (ξ + z)‖ ^ 2
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ χ z * f_full z
    have hg_cont : Continuous g := hχ_cont.mul ((by fun_prop : Continuous f_full))
    have hg_supp : ∀ z, z ∉ closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1) →
        g z = 0 := fun z hz ↦ by simp [g, hχ_zero z hz]
    have ht_g : Tendsto (fun j ↦ ∑' γ : Γ (φ j), g γ.1) atTop (𝓝 (∑' γ : Γ_lim, g γ.1)) :=
      hw.tendsto_tsum_of_support_subset_closedBall
        (fun j ↦ (hΓ_orth (φ j)).isCubePacking) hg_cont hg_supp
    have hdiff_lim := spectralSum_sub_cutoff_lt htail hχ_bounds hχ_one horth_lim
    obtain ⟨j, hj⟩ := (Metric.tendsto_nhds.mp ht_g _ (by positivity : 0 < ε / 3)).exists
    have hdiff_j := spectralSum_sub_cutoff_lt htail hχ_bounds hχ_one (hΓ_orth (φ j))
    have hspec_j : spectralSum (volume.restrict (closedCenteredCube d)) (Γ (φ j)) ξ = 1 :=
      isSpectrumExpSet_closedCenteredCube_iff_spectralSum_eq_one.mp (hΓ (φ j)) ξ
    rw [Real.dist_eq] at hj ⊢
    have htri1 := abs_add_le
      (spectralSum (volume.restrict (closedCenteredCube d)) Γ_lim ξ - ∑' γ : Γ_lim, g γ.1)
      ((∑' γ : Γ_lim, g γ.1 - ∑' γ : Γ (φ j), g γ.1) + (∑' γ : Γ (φ j), g γ.1 - 1))
    have htri2 := abs_add_le
      (∑' γ : Γ_lim, g γ.1 - ∑' γ : Γ (φ j), g γ.1) (∑' γ : Γ (φ j), g γ.1 - 1)
    have hterm1 :
        |spectralSum (volume.restrict (closedCenteredCube d)) Γ_lim ξ - ∑' γ : Γ_lim, g γ.1| <
          ε / 3 := by rw [abs_of_nonneg hdiff_lim.1]; exact hdiff_lim.2
    have hterm2 : |∑' γ : Γ_lim, g γ.1 - ∑' γ : Γ (φ j), g γ.1| < ε / 3 := by
      rw [abs_sub_comm]; exact hj
    have hterm3 : |∑' γ : Γ (φ j), g γ.1 - 1| < ε / 3 := by
      rw [← hspec_j, abs_sub_comm, abs_of_nonneg hdiff_j.1]; exact hdiff_j.2
    have hsum_eq : spectralSum (volume.restrict (closedCenteredCube d)) Γ_lim ξ - 1 =
        (spectralSum (volume.restrict (closedCenteredCube d)) Γ_lim ξ - ∑' γ : Γ_lim, g γ.1) +
        ((∑' γ : Γ_lim, g γ.1 - ∑' γ : Γ (φ j), g γ.1) +
        (∑' γ : Γ (φ j), g γ.1 - 1)) := by ring
    rw [hsum_eq]; linarith
  exact ⟨φ, Γ_lim, hφ_mono, hspec_lim, hw, fun _ hx ↦ hw.mem_of_eventually_mem hx,
    fun f hf_cont hf_supp ↦ hw.tendsto_tsum_of_continuous_hasCompactSupport
      (fun j ↦ (hΓ_orth (φ j)).isCubePacking) hf_cont hf_supp⟩

end WeakLimitsAndCompactness

/-! ### 4. Finite unembeddable orthogonal sets -/

section FiniteUnembeddable

/-- If `closedCenteredCube d` admits a maximal incomplete orthogonal exponential set `Λ`, then
there exists a finite orthogonal exponential set `F ⊆ ℝ^d` for `closedCenteredCube d` that cannot
be embedded into any spectrum of `closedCenteredCube d`. -/
theorem exists_finite_isOrthogonalExpSet_not_subset_isSpectrumExpSet_of_exists {d : ℕ}
    (hex : ∃ Λ : Set (EuclideanSpace ℝ (Fin d)),
      IsMaximalOrthogonalExpSet (closedCenteredCube d) Λ ∧
        ¬ IsSpectrumExpSet (closedCenteredCube d) Λ) :
    ∃ F : Set (EuclideanSpace ℝ (Fin d)),
      F.Finite ∧
      IsOrthogonalExpSet (closedCenteredCube d) F ∧
      ¬ ∃ Γ : Set (EuclideanSpace ℝ (Fin d)),
        F ⊆ Γ ∧ IsSpectrumExpSet (closedCenteredCube d) Γ := by
  classical
  obtain ⟨Λ, hΛ_max, hΛ_notspec⟩ := hex
  have hΛ_orth : IsOrthogonalExpSet (closedCenteredCube d) Λ :=
    (isMaximalOrthogonalExpSet_iff.mp hΛ_max).1
  let Λn : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun n ↦ Λ ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) n
  by_contra hno
  push Not at hno
  have hex_spec : ∀ n : ℕ, ∃ Γ : Set (EuclideanSpace ℝ (Fin d)),
      Λn n ⊆ Γ ∧ IsSpectrumExpSet (closedCenteredCube d) Γ := fun n ↦
    hno (Λn n) (finite_inter_closedBall_of_isOrthogonalExpSet hΛ_orth 0 n)
      (hΛ_orth.mono Set.inter_subset_left)
  choose Γ hΓ_sub hΓ_spec using hex_spec
  obtain ⟨φ, Γ_lim, hφ_mono, hspec_lim, _, hev, _⟩ :=
    exists_subseq_weakLimit_isSpectrumExpSet Γ hΓ_spec
  have hΛ_sub : Λ ⊆ Γ_lim := by
    intro x hxΛ
    obtain ⟨m, hm⟩ := exists_nat_ge ‖x‖
    refine hev x (eventually_atTop.mpr ⟨m, fun j hj ↦ ?_⟩)
    have hm_le : (m : ℝ) ≤ (φ j : ℝ) := by exact_mod_cast hj.trans (hφ_mono.id_le j)
    have hx_mem : x ∈ Λn (φ j) := ⟨hxΛ, by
      rw [mem_closedBall, dist_zero_right]; exact hm.trans hm_le⟩
    exact hΓ_sub (φ j) hx_mem
  have hΓ_eq : Γ_lim = Λ :=
    (isMaximalOrthogonalExpSet_iff_forall_subset.mp hΛ_max).2 Γ_lim
      hspec_lim.isOrthogonalExpSet hΛ_sub
  exact hΛ_notspec (hΓ_eq ▸ hspec_lim)

/-- In dimension $d = 3$, there exists a finite orthogonal exponential set for
`closedCenteredCube 3` that cannot be embedded as a subset of any spectrum of
`closedCenteredCube 3`. -/
theorem exists_finite_unembeddable_isOrthogonalExpSet_finThree :
    ∃ F : Set (EuclideanSpace ℝ (Fin 3)),
      F.Finite ∧
      IsOrthogonalExpSet (closedCenteredCube 3) F ∧
      ¬ ∃ Γ : Set (EuclideanSpace ℝ (Fin 3)),
        F ⊆ Γ ∧ IsSpectrumExpSet (closedCenteredCube 3) Γ :=
  exists_finite_isOrthogonalExpSet_not_subset_isSpectrumExpSet_of_exists
    exists_isMaximalOrthogonalExpSet_not_isSpectrumExpSet_finThree

/-- For every dimension $d \ge 3$, there exists a finite orthogonal exponential set for
`closedCenteredCube d` that cannot be embedded as a subset of any spectrum of
`closedCenteredCube d`. -/
theorem exists_finite_isOrthogonalExpSet_not_subset_isSpectrumExpSet_of_three_le
    {d : ℕ} (hd : 3 ≤ d) :
    ∃ F : Set (EuclideanSpace ℝ (Fin d)),
      F.Finite ∧
      IsOrthogonalExpSet (closedCenteredCube d) F ∧
      ¬ ∃ Γ : Set (EuclideanSpace ℝ (Fin d)),
        F ⊆ Γ ∧ IsSpectrumExpSet (closedCenteredCube d) Γ :=
  exists_finite_isOrthogonalExpSet_not_subset_isSpectrumExpSet_of_exists
    (exists_isMaximalOrthogonalExpSet_not_isSpectrumExpSet_of_three_le hd)

end FiniteUnembeddable

end MeasureTheory

end Papers.arxiv_2410_12387
