module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Alexeev, Dustin G. Mixon, "The nerd
   snipers problem", arXiv:2409.06068, https://arxiv.org/abs/2409.06068. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06068.ChangeOfVariables
public import Papers.arxiv_2409_06068.QuadrantDomains

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadrant Partition, Dihedral Symmetries, Decomposition of `c_2..c_5`, and Tao–Wu `I` Integrals

Formalizes the quadrant partition of `c_n`, cyclic and dihedral symmetry invariance of the quadrant
integrals `quadIntegral n qs`, elimination of all infeasible quadrant tuples for `n = 2, 3, 4, 5`,
the orbit-decomposed identities `\eqref{eq.decompose c_2}`–`\eqref{eq.decompose c_5}`, and the
identities connecting `quadIntegral` to Tao and Wu's `I(...)` integrals (`main.tex`, lines 228–294).

## Main declarations

* `Papers.«arxiv-2409.06068».quadIntegral`,
  `Papers.«arxiv-2409.06068».cCoeff_eq_sum_quadIntegral`: quadrant integral definition and exact
  sum partition over `qs : Fin n → Quadrant` for `2 ≤ n`.
* `Papers.«arxiv-2409.06068».quadIntegral_comp_cyclicNext`,
  `Papers.«arxiv-2409.06068».quadRev`,
  `Papers.«arxiv-2409.06068».quadIntegral_quadRev`: cyclic and reflectional (dihedral) invariance of
  `quadIntegral`.
* `Papers.«arxiv-2409.06068».XQuadDomain_eq_empty_of_sum_bounds`,
  `Papers.«arxiv-2409.06068».quadIntegral_eq_zero_of_sum_bounds`: infeasible-quadrant elimination.
* `Papers.«arxiv-2409.06068».cCoeff_two_eq`,
  `Papers.«arxiv-2409.06068».cCoeff_three_eq`,
  `Papers.«arxiv-2409.06068».cCoeff_four_eq`,
  `Papers.«arxiv-2409.06068».cCoeff_five_eq`: equations `\eqref{eq.decompose c_2}` through
  `\eqref{eq.decompose c_5}`.
* `Papers.«arxiv-2409.06068».Quadrant.isAcute`, `Papers.«arxiv-2409.06068».taoWuI`, and the eleven
  Tao–Wu comparison identities (`taoWuI_0_0_eq` through `taoWuI_1_1_1_1_1_eq`).

## Source correspondence

* `main.tex`, Section 3 (`\label{eq.decompose c_2}` through
  `\label{eq.decompose c_5}` and the Tao–Wu comparison display, lines 218–294).

-/

@[expose] public section

namespace Papers.arxiv_2409_06068

open EuclideanGeometry MeasureTheory Metric Set
open scoped BigOperators ENNReal InnerProductSpace Real

noncomputable section

/-! ### Section 1: Quadrant Integrals and Partition of `c_n` -/

section Partition

/-- Openness of every `Quadrant.Ioo` interval. -/
theorem Quadrant.isOpen_Ioo (q : Quadrant) : IsOpen q.Ioo := by
  cases q <;> exact _root_.isOpen_Ioo

/-- Openness of `XQuadDomain n qs` in `(Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ)`. -/
theorem isOpen_XQuadDomain (n : ℕ) (qs : Fin n → Quadrant) : IsOpen (XQuadDomain n qs) := by
  cases n with
  | zero =>
    have heq : XQuadDomain 0 qs = {p | isValidAngleRatio p.1 p.2} := by
      ext p; simp only [mem_XQuadDomain_iff, Set.mem_ofPred_eq, IsEmpty.forall_iff, and_true]
    rw [heq]; exact isOpen_isValidAngleRatio 0
  | succ m =>
    have hcont (i : Fin (m + 1)) :
        Continuous (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ totalTheta (n := m + 1) p.1 i) := by
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp_rw [totalTheta_last]; fun_prop
      · simp_rw [totalTheta_castSucc]; fun_prop
    have heq : XQuadDomain (m + 1) qs = {p | isValidAngleRatio p.1 p.2} ∩
        ⋂ i : Fin (m + 1), {p | totalTheta (n := m + 1) p.1 i ∈ (qs i).Ioo} := by
      ext p
      simp only [mem_XQuadDomain_iff, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
        Quadrant.mem_def]
    rw [heq]
    exact (isOpen_isValidAngleRatio (m + 1)).inter
      (isOpen_iInter_of_finite fun i ↦ (qs i).isOpen_Ioo.preimage (hcont i))

/-- Borel measurability of `XQuadDomain n qs`. -/
theorem measurableSet_XQuadDomain (n : ℕ) (qs : Fin n → Quadrant) :
    MeasurableSet (XQuadDomain n qs) :=
  (isOpen_XQuadDomain n qs).measurableSet

/-- Inclusion `XQuadDomain n qs ⊆ {p | isValidAngleRatio p.1 p.2}`. -/
theorem XQuadDomain_subset_valid (n : ℕ) (qs : Fin n → Quadrant) :
    XQuadDomain n qs ⊆ {p | isValidAngleRatio p.1 p.2} := fun _ hp ↦ hp.1

/-- Reduced integrand `(∏ j, t_j^{2(n - 1 - j) - 1}) * W_n(θ, t)^{-n}` on `(θs, ts)`. -/
def reducedIntegrand (n : ℕ) (p : (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ)) : ℝ :=
  (∏ j : Fin (n - 1), p.2 j ^ (2 * (n - 1 - j.1) - 1)) * (closedFormW n p.1 p.2) ^ (-(n : ℤ))

/-- Definitional unfolding of `reducedIntegrand`. -/
theorem reducedIntegrand_def (n : ℕ) (p : (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ)) :
    reducedIntegrand n p =
      (∏ j : Fin (n - 1), p.2 j ^ (2 * (n - 1 - j.1) - 1)) *
        (closedFormW n p.1 p.2) ^ (-(n : ℤ)) := rfl

/-- The quadrant integral `\smallint(qs_1, \dots, qs_n)` contributing to `c_n`. -/
def quadIntegral (n : ℕ) (qs : Fin n → Quadrant) : ℝ :=
  ((Nat.factorial (n - 1) : ℝ) * Real.pi / n) *
    ∫ p in XQuadDomain n qs, reducedIntegrand n p

/-- Definitional unfolding of `quadIntegral`. -/
theorem quadIntegral_def (n : ℕ) (qs : Fin n → Quadrant) :
    quadIntegral n qs =
      ((Nat.factorial (n - 1) : ℝ) * Real.pi / n) *
        ∫ p in XQuadDomain n qs,
          (∏ j : Fin (n - 1), p.2 j ^ (2 * (n - 1 - j.1) - 1)) *
            (closedFormW n p.1 p.2) ^ (-(n : ℤ)) := rfl

/-- Nonnegativity of `quadIntegral n qs` for `2 ≤ n`. -/
theorem quadIntegral_nonneg {n : ℕ} (hn : 2 ≤ n) (qs : Fin n → Quadrant) :
    0 ≤ quadIntegral n qs := by
  rw [quadIntegral_def]
  refine mul_nonneg (by positivity) (setIntegral_nonneg (measurableSet_XQuadDomain n qs) ?_)
  intro p hp
  have ht := (totalT_pos_iff (by omega : 1 ≤ n) p.2).mp fun i ↦ (hp.1 i).2.1
  have hW := lt_of_lt_of_le Real.pi_pos (pi_le_closedFormW_of_isValidAngleRatio hn hp.1)
  exact mul_nonneg (Finset.prod_nonneg fun j _ ↦ pow_nonneg (ht j).le _) (zpow_nonneg hW.le _)

/-- Pullback representation of `quadIntegral n qs` on `YSet n` (`2 ≤ n`). -/
theorem quadIntegral_eq_YSet_integral {n : ℕ} (hn : 2 ≤ n) (qs : Fin n → Quadrant) :
    quadIntegral n qs =
      (n : ℝ)⁻¹ *
        ∫ y in {y ∈ YSet n |
            ∀ i : Fin n, (qs i).mem (totalTheta (paramInverse hn y).1.2 i)},
          Real.exp (-sniperDiskVol y) := by
  have hset : {y ∈ YSet n | ((paramInverse hn y).1.2, (paramInverse hn y).2.2) ∈
      XQuadDomain n qs} =
      {y ∈ YSet n | ∀ i : Fin n, (qs i).mem (totalTheta (paramInverse hn y).1.2 i)} := by
    ext y; simp only [Set.mem_ofPred_eq, mem_XQuadDomain_iff]
    exact ⟨fun ⟨hy, _, hq⟩ ↦ ⟨hy, hq⟩,
      fun ⟨hy, hq⟩ ↦ ⟨hy, (paramInverse_mem_XDomain hn hy).2.2, hq⟩⟩
  rw [quadIntegral_def, ← integral_YPreimage_eq_closedFormW hn (measurableSet_XQuadDomain n qs)
      (XQuadDomain_subset_valid n qs), hset]

/-- Finite enumeration instance for the four quadrants `Quadrant`. -/
local instance instFintypeQuadrant : Fintype Quadrant :=
  ⟨{.I, .II, .III, .IV}, fun q ↦ by cases q <;> simp⟩

/-- Exact partition `cCoeff n = ∑ qs, quadIntegral n qs` over all `4^n` quadrant tuples
(`2 ≤ n`). -/
theorem cCoeff_eq_sum_quadIntegral {n : ℕ} (hn : 2 ≤ n) :
    cCoeff n = ∑ qs : Fin n → Quadrant, quadIntegral n qs := by
  let V : Set ((Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ)) := {p | isValidAngleRatio p.1 p.2}
  let U : Set ((Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ)) := ⋃ qs : Fin n → Quadrant, XQuadDomain n qs
  have hsub : U ⊆ V := Set.iUnion_subset fun qs ↦ XQuadDomain_subset_valid n qs
  have hbd_null : volume {p : (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ) |
      ∃ i : Fin n, totalTheta p.1 i ∈ ({Real.pi / 2, Real.pi, 3 * Real.pi / 2} : Set ℝ)} = 0 := by
    have hprod : {p : (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ) |
        ∃ i : Fin n, totalTheta p.1 i ∈ ({Real.pi / 2, Real.pi, 3 * Real.pi / 2} : Set ℝ)} =
        {θs : Fin (n - 1) → ℝ |
          ∃ i : Fin n, totalTheta θs i ∈ ({Real.pi / 2, Real.pi, 3 * Real.pi / 2} : Set ℝ)} ×ˢ
        (Set.univ : Set (Fin (n - 1) → ℝ)) := by ext p; simp
    rw [hprod, Measure.volume_eq_prod, Measure.prod_prod, volume_totalTheta_boundary_eq_zero n,
      zero_mul]
  have hdiff_sub : V \ U ⊆ {p : (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ) |
      ∃ i : Fin n, totalTheta p.1 i ∈ ({Real.pi / 2, Real.pi, 3 * Real.pi / 2} : Set ℝ)} := by
    intro p ⟨hpV, hpU⟩
    rcases isValidAngleRatio_quad_partition hpV with ⟨qs, hqs⟩ | hbd
    · exact False.elim (hpU (Set.mem_iUnion.mpr ⟨qs, hqs⟩))
    · exact hbd
  have hae : U =ᵐ[volume] V := ae_eq_set.mpr
    ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty], measure_mono_null hdiff_sub hbd_null⟩
  have hbiU : (⋃ qs ∈ (Finset.univ : Finset (Fin n → Quadrant)), XQuadDomain n qs) = U := by
    ext p; simp [U]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n → Quadrant)))
      (XQuadDomain n) := fun _ _ _ _ hne ↦ XQuadDomain_disjoint hne
  rw [cCoeff_eq_integral_closedFormW hn, ← setIntegral_congr_set hae, ← hbiU,
    integral_biUnion_finset (Finset.univ : Finset (Fin n → Quadrant))
      (fun qs _ ↦ measurableSet_XQuadDomain n qs) hdisj
      (fun qs _ ↦ (integrableOn_angleRatio_closedFormW_on hn (XQuadDomain_subset_valid n qs))),
    Finset.mul_sum]
  rfl

end Partition

/-! ### Section 2: Cyclic and Dihedral Symmetry Invariance of `quadIntegral` -/

section DihedralSymmetry

/-- Cyclic shift equivalence on `Fin n` induced by `cyclicNext`. -/
def cyclicNextEquiv (n : ℕ) : Equiv.Perm (Fin n) where
  toFun := cyclicNext
  invFun := cyclicPrev
  left_inv := cyclicPrev_cyclicNext
  right_inv := cyclicNext_cyclicPrev

private def ccwGap (p q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if arg02pi q < arg02pi p then arg02pi q + 2 * Real.pi - arg02pi p else arg02pi q - arg02pi p

private lemma ccwGap_mem_Ico (p q : EuclideanSpace ℝ (Fin 2)) :
    ccwGap p q ∈ Set.Ico 0 (2 * Real.pi) := by
  have hp := arg02pi_mem_Ico p; have hq := arg02pi_mem_Ico q
  dsimp [ccwGap]; split_ifs with h
  · exact ⟨by linarith [hp.2, hq.1], by linarith⟩
  · exact ⟨by linarith, by linarith [hp.1, hq.2]⟩

private lemma totalTheta_paramInverse_eq_ccwGap {n : ℕ} (hn : 2 ≤ n)
    {y : Fin n → EuclideanSpace ℝ (Fin 2)} (hy : y ∈ YSet n) (i : Fin n) :
    totalTheta (paramInverse hn y).1.2 i = ccwGap (y i) (y (cyclicNext i)) := by
  have hmem := (paramInverse_mem_XDomain hn hy).2.2 i
  have hθ_Ico : totalTheta (paramInverse hn y).1.2 i ∈ Set.Ico 0 (2 * Real.pi) :=
    ⟨by linarith [hmem.1.1, Real.pi_pos], by linarith [hmem.1.2, Real.pi_pos]⟩
  have hgap_Ico := ccwGap_mem_Ico (y i) (y (cyclicNext i))
  have hvec (z : EuclideanSpace ℝ (Fin 2)) : z = ‖z‖ • unitDir (arg02pi z) := by
    ext j; have hc := eq_norm_mul_cos_sin_arg02pi z
    rw [PiLp.smul_apply, smul_eq_mul]; fin_cases j
    · change z 0 = ‖z‖ * unitDir (arg02pi z) 0; rw [unitDir_apply_zero, hc.1]
    · change z 1 = ‖z‖ * unitDir (arg02pi z) 1; rw [unitDir_apply_one, hc.2]
  have hy_eq : paramTuplePair (paramInverse hn y) = y := paramTuplePair_paramInverse hn hy
  set p := paramInverse hn y
  have hunit_step : unitDir (p.1.1 + cumAngle p.1.2 (cyclicNext i)) =
      unitDir (p.1.1 + cumAngle p.1.2 i + totalTheta p.1.2 i) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    let θs : Fin m → ℝ := p.1.2
    change unitDir (p.1.1 + cumAngle (n := m + 1) θs (cyclicNext i)) =
      unitDir (p.1.1 + cumAngle (n := m + 1) θs i + totalTheta (n := m + 1) θs i)
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have hcn : cyclicNext (Fin.last m) = 0 := by ext; rw [cyclicNext_val]; simp
      have hcl : cumAngle (n := m + 1) θs (Fin.last m) = ∑ k : Fin m, θs k := by
        rw [cumAngle_def]; congr 1; ext k; simp
      rw [hcn, cumAngle_zero, add_zero, hcl, totalTheta_last]
      rw [show p.1.1 + ∑ k : Fin m, θs k + (2 * Real.pi - ∑ k : Fin m, θs k) =
        p.1.1 + 2 * Real.pi by ring, unitDir_add_two_pi]
    · have hcn : cyclicNext (Fin.castSucc j) = j.succ := by
        ext; rw [cyclicNext_val]; simp [j.isLt]
      have hcs : cumAngle (n := m + 1) θs j.succ =
          cumAngle (n := m + 1) θs (Fin.castSucc j) + θs j := by
        have hsub : Finset.univ.filter (fun k : Fin m ↦ k.1 < j.1) ⊆
            Finset.univ.filter (fun k : Fin m ↦ k.1 < j.1 + 1) := fun k hk ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; omega
        have hsdiff : Finset.univ.filter (fun k : Fin m ↦ k.1 < j.1 + 1) \
            Finset.univ.filter (fun k : Fin m ↦ k.1 < j.1) = {j} := by
          ext k; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton, Fin.ext_iff]; omega
        rw [cumAngle_def, cumAngle_def]
        change (∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.1 < j.1 + 1), θs k) =
          (∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.1 < j.1), θs k) + θs j
        rw [← Finset.sum_sdiff hsub, hsdiff, Finset.sum_singleton, add_comm]
      rw [hcn, hcs, totalTheta_castSucc, add_assoc]
  have hp_mem : p ∈ XDomain n := paramInverse_mem_XDomain hn hy
  have ht_pos := (totalT_pos_iff (by omega : 1 ≤ n) p.2.2).mp fun k ↦ (hp_mem.2.2 k).2.1
  have hu_dir (k : Fin n) : unitDir (arg02pi (y k)) = unitDir (p.1.1 + cumAngle p.1.2 k) := by
    have hk : y k = (p.2.1 * cumRad p.2.2 k) • unitDir (p.1.1 + cumAngle p.1.2 k) := by
      rw [← hy_eq]; rfl
    have hnorm_yk : ‖y k‖ = p.2.1 * cumRad p.2.2 k := by
      rw [← hy_eq]; exact norm_paramTuple hp_mem.2.1.le ht_pos k
    have hpos : 0 < ‖y k‖ := norm_pos_iff.mpr (hy.1.ne_zero k)
    have heq := (hvec (y k)).symm.trans hk
    rw [← hnorm_yk] at heq
    exact smul_right_injective _ hpos.ne' heq
  have hud_gap : unitDir (ccwGap (y i) (y (cyclicNext i))) =
      unitDir (totalTheta p.1.2 i) := by
    have hrot : planarRot (-(arg02pi (y i))) (unitDir (arg02pi (y (cyclicNext i)))) =
        unitDir (ccwGap (y i) (y (cyclicNext i))) := by
      rw [planarRot_unitDir]; dsimp [ccwGap]; split_ifs
      · rw [show -(arg02pi (y i)) + arg02pi (y (cyclicNext i)) =
          (arg02pi (y (cyclicNext i)) + 2 * Real.pi - arg02pi (y i)) - 2 * Real.pi by ring]
        exact unitDir_sub_two_pi _
      · congr 1; ring
    have hrot2 : planarRot (-(p.1.1 + cumAngle p.1.2 i))
        (unitDir (p.1.1 + cumAngle p.1.2 (cyclicNext i))) = unitDir (totalTheta p.1.2 i) := by
      rw [hunit_step, planarRot_unitDir]; congr 1; ring
    have heq_rot : planarRot (-(arg02pi (y i))) (unitDir (arg02pi (y (cyclicNext i)))) =
        planarRot (-(p.1.1 + cumAngle p.1.2 i))
          (unitDir (p.1.1 + cumAngle p.1.2 (cyclicNext i))) := by
      have h1 := hu_dir i; have h2 := hu_dir (cyclicNext i)
      apply planeToComplexL2.injective
      have hc (α β : ℝ) : planeToComplexL2 (planarRot (-α) (unitDir β)) =
          planeToComplexL2 (unitDir β) * (starRingEnd ℂ) (planeToComplexL2 (unitDir α)) := by
        rw [planarRot_unitDir, planeToComplexL2_unitDir, planeToComplexL2_unitDir,
          planeToComplexL2_unitDir, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
          Complex.conj_I, mul_neg, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [hc, hc, h1, h2]
    exact hrot.symm.trans (heq_rot.trans hrot2)
  have hinj : Set.InjOn unitDir (Set.Ico 0 (2 * Real.pi)) := fun α hα β hβ heq ↦ by
    have ha : arg02pi (unitDir α) = α := arg02pi_of_polar zero_lt_one hα (by simp) (by simp)
    have hb : arg02pi (unitDir β) = β := arg02pi_of_polar zero_lt_one hβ (by simp) (by simp)
    simpa [ha, hb] using congrArg arg02pi heq
  exact hinj hθ_Ico hgap_Ico hud_gap.symm

private lemma isCounterclockwiseOrder_comp_cyclicNext {n : ℕ} (hn : 2 ≤ n)
    {y : Fin n → EuclideanSpace ℝ (Fin 2)} (hy : y ∈ YSet n) :
    IsCounterclockwiseOrder (y ∘ cyclicNext) := by
  intro h0
  have hbij := paramTuple_bijOn_XDomain_YSet hn
  set p := paramInverse hn y
  have hp : p ∈ XDomain n := paramInverse_mem_XDomain hn hy
  have hy_eq : y = paramTuplePair p := (paramTuplePair_paramInverse hn hy).symm
  let θ' : ℝ := if p.1.1 + p.1.2 ⟨0, by omega⟩ < 2 * Real.pi then p.1.1 + p.1.2 ⟨0, by omega⟩
    else p.1.1 + p.1.2 ⟨0, by omega⟩ - 2 * Real.pi
  let r' : ℝ := p.2.1 * p.2.2 ⟨0, by omega⟩
  let θs' : Fin (n - 1) → ℝ := fun k ↦ totalTheta p.1.2 (cyclicNext ⟨k.1, by omega⟩)
  let ts' : Fin (n - 1) → ℝ := fun k ↦ totalT p.2.2 (cyclicNext ⟨k.1, by omega⟩)
  have hθ0_pos : 0 < p.1.2 ⟨0, by omega⟩ := by
    have hm := (hp.2.2 ⟨0, h0⟩).1
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hm' : totalTheta (n := m + 1) p.1.2 (Fin.castSucc ⟨0, by omega⟩) ∈
        Set.Ioo (Real.pi / 3) (5 * Real.pi / 3) := hm
    rw [totalTheta_castSucc] at hm'; linarith [hm'.1, Real.pi_pos]
  have hθ0_lt : p.1.2 ⟨0, by omega⟩ < 2 * Real.pi := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hm' : totalTheta (n := m + 1) p.1.2 (Fin.castSucc ⟨0, by omega⟩) ∈
        Set.Ioo (Real.pi / 3) (5 * Real.pi / 3) := (hp.2.2 ⟨0, h0⟩).1
    rw [totalTheta_castSucc] at hm'; linarith [hm'.2, Real.pi_pos]
  have hθ'_mem : θ' ∈ Set.Ico 0 (2 * Real.pi) := by
    dsimp [θ']; split_ifs with h
    · exact ⟨by linarith [hp.1.1], h⟩
    · exact ⟨by linarith, by linarith [hp.1.2]⟩
  have ht_pos := (totalT_pos_iff (by omega : 1 ≤ n) p.2.2).mp fun i ↦ (hp.2.2 i).2.1
  have hr'_pos : 0 < r' := mul_pos hp.2.1 (ht_pos _)
  have htot_θ (i : Fin n) : totalTheta θs' i = totalTheta p.1.2 (cyclicNext i) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    let θsA : Fin m → ℝ := θs'
    let θsB : Fin m → ℝ := p.1.2
    change totalTheta (n := m + 1) θsA i = totalTheta (n := m + 1) θsB (cyclicNext i)
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [totalTheta_last]
      have hsum_all := sum_totalTheta (by omega : 1 ≤ m + 1) θsB
      have hbij_sum : ∑ a : Fin (m + 1), totalTheta (n := m + 1) θsB (cyclicNext a) =
          ∑ a : Fin (m + 1), totalTheta (n := m + 1) θsB a :=
        Equiv.sum_comp (cyclicNextEquiv (m + 1)) (totalTheta (n := m + 1) θsB)
      rw [Fin.sum_univ_castSucc] at hbij_sum
      have hinit : (∑ k : Fin m, totalTheta (n := m + 1) θsB (cyclicNext (Fin.castSucc k))) =
          ∑ k : Fin m, θsA k := rfl
      rw [hinit, hsum_all] at hbij_sum; linarith
    · rw [totalTheta_castSucc]; rfl
  have htot_t (i : Fin n) : totalT ts' i = totalT p.2.2 (cyclicNext i) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    let tsA : Fin m → ℝ := ts'
    let tsB : Fin m → ℝ := p.2.2
    change totalT (n := m + 1) tsA i = totalT (n := m + 1) tsB (cyclicNext i)
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [totalT_last]
      have hprod_all := prod_totalT (by omega : 1 ≤ m + 1) (fun k ↦ (ht_pos k).ne')
      have hbij_prod : ∏ a : Fin (m + 1), totalT (n := m + 1) tsB (cyclicNext a) =
          ∏ a : Fin (m + 1), totalT (n := m + 1) tsB a :=
        Equiv.prod_comp (cyclicNextEquiv (m + 1)) (totalT (n := m + 1) tsB)
      rw [Fin.prod_univ_castSucc] at hbij_prod
      have hinit : (∏ k : Fin m, totalT (n := m + 1) tsB (cyclicNext (Fin.castSucc k))) =
          ∏ k : Fin m, tsA k := rfl
      rw [hinit, hprod_all] at hbij_prod
      exact (eq_inv_of_mul_eq_one_right hbij_prod).symm
    · rw [totalT_castSucc]; rfl
  have hp'_mem : ((θ', θs'), (r', ts')) ∈ XDomain n := by
    refine ⟨hθ'_mem, hr'_pos, fun i ↦ ?_⟩
    rw [htot_θ i, htot_t i]; exact hp.2.2 (cyclicNext i)
  have hrad_all : ∀ i : Fin n, r' * cumRad ts' i = p.2.1 * cumRad p.2.2 (cyclicNext i) := by
    intro ⟨i, hi⟩; induction i with
    | zero =>
      have hcn0 : cyclicNext (⟨0, hi⟩ : Fin n) = ⟨1, by omega⟩ := by
        ext; rw [cyclicNext_val]; simp [show 1 < n by omega]
      have hcr1 : cumRad p.2.2 ⟨1, by omega⟩ = p.2.2 ⟨0, by omega⟩ := by
        rw [cumRad_def]
        have hf : Finset.univ.filter (fun k : Fin (n - 1) ↦ k.1 < 1) = {⟨0, by omega⟩} := by
          ext k; simp [Fin.ext_iff]
        rw [hf, Finset.prod_singleton]
      rw [cumRad_mk_zero, mul_one, hcn0, hcr1]
    | succ k ih =>
      by_cases hk1 : k + 1 < n - 1
      · have hcn_k : cyclicNext (⟨k, by omega⟩ : Fin n) = ⟨k + 1, hi⟩ := by
          ext; rw [cyclicNext_val]; simp [hi]
        have hcn_sk : cyclicNext (⟨k + 1, hi⟩ : Fin n) = ⟨k + 2, by omega⟩ := by
          ext; rw [cyclicNext_val]; simp [show k + 1 + 1 < n by omega]
        have hstep1 : cumRad ts' ⟨k + 1, hi⟩ = ts' ⟨k, by omega⟩ * cumRad ts' ⟨k, by omega⟩ := by
          have hf : Finset.univ.filter (fun j : Fin (n - 1) ↦ j.1 < k + 1) =
              insert ⟨k, by omega⟩ (Finset.univ.filter (fun j : Fin (n - 1) ↦ j.1 < k)) := by
            ext j; simp [Fin.ext_iff]; omega
          rw [cumRad_def, cumRad_def, hf, Finset.prod_insert (by simp)]
        have hstep2 : cumRad p.2.2 ⟨k + 2, by omega⟩ =
            p.2.2 ⟨k + 1, hk1⟩ * cumRad p.2.2 ⟨k + 1, hi⟩ := by
          have hf : Finset.univ.filter (fun j : Fin (n - 1) ↦ j.1 < k + 2) =
              insert ⟨k + 1, hk1⟩ (Finset.univ.filter (fun j : Fin (n - 1) ↦ j.1 < k + 1)) := by
            ext j; simp [Fin.ext_iff]; omega
          rw [cumRad_def, cumRad_def, hf, Finset.prod_insert (by simp)]
        have hts_k : ts' ⟨k, by omega⟩ = p.2.2 ⟨k + 1, hk1⟩ := by
          dsimp [ts']; rw [hcn_k]
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          exact totalT_castSucc p.2.2 ⟨k + 1, hk1⟩
        rw [hstep1, mul_left_comm r', ih (by omega), hcn_k, hcn_sk, hstep2, hts_k]; ring
      · have hklast : k + 1 = n - 1 := by omega
        have hcn_sk : cyclicNext (⟨k + 1, hi⟩ : Fin n) = ⟨0, h0⟩ := by
          ext; rw [cyclicNext_val]; simp [show ¬ (k + 1 + 1 < n) by omega]
        have hcn_k : cyclicNext (⟨k, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
          ext; rw [cyclicNext_val]; simp [hklast, show n ≠ 0 by omega]
        have hstep1 : cumRad ts' ⟨k + 1, hi⟩ = ts' ⟨k, by omega⟩ * cumRad ts' ⟨k, by omega⟩ := by
          have hf : Finset.univ.filter (fun j : Fin (n - 1) ↦ j.1 < k + 1) =
              insert ⟨k, by omega⟩ (Finset.univ.filter (fun j : Fin (n - 1) ↦ j.1 < k)) := by
            ext j; simp [Fin.ext_iff]; omega
          rw [cumRad_def, cumRad_def, hf, Finset.prod_insert (by simp)]
        have hcr_last : cumRad p.2.2 ⟨n - 1, by omega⟩ = ∏ j : Fin (n - 1), p.2.2 j := by
          rw [cumRad_def]; congr 1; ext j; simp
        have hts_k : ts' ⟨k, by omega⟩ = (∏ j : Fin (n - 1), p.2.2 j)⁻¹ := by
          dsimp [ts']; rw [hcn_k]
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          exact totalT_last p.2.2
        rw [hstep1, mul_left_comm r', ih (by omega), hcn_k, hcn_sk, cumRad_mk_zero, mul_one,
          hcr_last, hts_k, mul_left_comm,
          inv_mul_cancel₀ (Finset.prod_ne_zero_iff.mpr fun j _ ↦ (ht_pos j).ne'), mul_one]
  have hud_all : ∀ i : Fin n,
      unitDir (θ' + cumAngle θs' i) = unitDir (p.1.1 + cumAngle p.1.2 (cyclicNext i)) := by
    have hud_θ' : ∀ α, unitDir (θ' + α) = unitDir (p.1.1 + p.1.2 ⟨0, by omega⟩ + α) := fun α ↦ by
      dsimp [θ']; split_ifs
      · rfl
      · rw [show p.1.1 + p.1.2 ⟨0, by omega⟩ - 2 * Real.pi + α =
          (p.1.1 + p.1.2 ⟨0, by omega⟩ + α) - 2 * Real.pi by ring, unitDir_sub_two_pi]
    intro ⟨i, hi⟩; rw [hud_θ']
    induction i with
    | zero =>
      have hcn0 : cyclicNext (⟨0, hi⟩ : Fin n) = ⟨1, by omega⟩ := by
        ext; rw [cyclicNext_val]; simp [show 1 < n by omega]
      have hca1 : cumAngle p.1.2 ⟨1, by omega⟩ = p.1.2 ⟨0, by omega⟩ := by
        rw [cumAngle_def]
        have hf : Finset.univ.filter (fun k : Fin (n - 1) ↦ k.1 < 1) = {⟨0, by omega⟩} := by
          ext k; simp [Fin.ext_iff]
        rw [hf, Finset.sum_singleton]
      rw [cumAngle_mk_zero, add_zero, hcn0, hca1]
    | succ k ih =>
      by_cases hk1 : k + 1 < n - 1
      · have hcn_k : cyclicNext (⟨k, by omega⟩ : Fin n) = ⟨k + 1, hi⟩ := by
          ext; rw [cyclicNext_val]; simp [hi]
        have hcn_sk : cyclicNext (⟨k + 1, hi⟩ : Fin n) = ⟨k + 2, by omega⟩ := by
          ext; rw [cyclicNext_val]; simp [show k + 1 + 1 < n by omega]
        have hstep1 : cumAngle θs' ⟨k + 1, hi⟩ =
            cumAngle θs' ⟨k, by omega⟩ + θs' ⟨k, by omega⟩ := by
          have hf : Finset.univ.filter (fun j : Fin (n - 1) ↦ j.1 < k + 1) =
              insert ⟨k, by omega⟩ (Finset.univ.filter (fun j : Fin (n - 1) ↦ j.1 < k)) := by
            ext j; simp [Fin.ext_iff]; omega
          rw [cumAngle_def, cumAngle_def, hf, Finset.sum_insert (by simp), add_comm]
        have hstep2 : cumAngle p.1.2 ⟨k + 2, by omega⟩ =
            cumAngle p.1.2 ⟨k + 1, hi⟩ + p.1.2 ⟨k + 1, hk1⟩ := by
          have hf : Finset.univ.filter (fun j : Fin (n - 1) ↦ j.1 < k + 2) =
              insert ⟨k + 1, hk1⟩ (Finset.univ.filter (fun j : Fin (n - 1) ↦ j.1 < k + 1)) := by
            ext j; simp [Fin.ext_iff]; omega
          rw [cumAngle_def, cumAngle_def, hf, Finset.sum_insert (by simp), add_comm]
        have hθs_k : θs' ⟨k, by omega⟩ = p.1.2 ⟨k + 1, hk1⟩ := by
          dsimp [θs']; rw [hcn_k]
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          exact totalTheta_castSucc p.1.2 ⟨k + 1, hk1⟩
        rw [hstep1, hcn_sk, hstep2, hθs_k, ← add_assoc]
        have hrot := congrArg (planarRot (p.1.2 ⟨k + 1, hk1⟩)) (ih (by omega))
        rw [planarRot_unitDir, planarRot_unitDir, hcn_k] at hrot
        simpa [add_comm, add_left_comm, add_assoc] using hrot
      · have hklast : k + 1 = n - 1 := by omega
        have hcn_sk : cyclicNext (⟨k + 1, hi⟩ : Fin n) = ⟨0, h0⟩ := by
          ext; rw [cyclicNext_val]; simp [show ¬ (k + 1 + 1 < n) by omega]
        have hcn_k : cyclicNext (⟨k, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
          ext; rw [cyclicNext_val]; simp [hklast, show n ≠ 0 by omega]
        have hstep1 : cumAngle θs' ⟨k + 1, hi⟩ =
            cumAngle θs' ⟨k, by omega⟩ + θs' ⟨k, by omega⟩ := by
          have hf : Finset.univ.filter (fun j : Fin (n - 1) ↦ j.1 < k + 1) =
              insert ⟨k, by omega⟩ (Finset.univ.filter (fun j : Fin (n - 1) ↦ j.1 < k)) := by
            ext j; simp [Fin.ext_iff]; omega
          rw [cumAngle_def, cumAngle_def, hf, Finset.sum_insert (by simp), add_comm]
        have hca_last : cumAngle p.1.2 ⟨n - 1, by omega⟩ = ∑ j : Fin (n - 1), p.1.2 j := by
          rw [cumAngle_def]; congr 1; ext j; simp
        have hθs_k : θs' ⟨k, by omega⟩ = 2 * Real.pi - ∑ j : Fin (n - 1), p.1.2 j := by
          dsimp [θs']; rw [hcn_k]
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          exact totalTheta_last p.1.2
        have hrot := congrArg (planarRot (θs' ⟨k, by omega⟩)) (ih (by omega))
        rw [planarRot_unitDir, planarRot_unitDir, hcn_k, hca_last, hθs_k] at hrot
        rw [hstep1, hcn_sk, cumAngle_mk_zero, add_zero, hθs_k]
        have h1 : (2 * Real.pi - ∑ j : Fin (n - 1), p.1.2 j) +
            (p.1.1 + p.1.2 ⟨0, by omega⟩ + cumAngle θs' ⟨k, by omega⟩) =
            p.1.1 + p.1.2 ⟨0, by omega⟩ +
              (cumAngle θs' ⟨k, by omega⟩ + (2 * Real.pi - ∑ j : Fin (n - 1), p.1.2 j)) := by
          ring
        rw [← h1, hrot, show (2 * Real.pi - ∑ j : Fin (n - 1), p.1.2 j) +
            (p.1.1 + ∑ j : Fin (n - 1), p.1.2 j) = p.1.1 + 2 * Real.pi by ring,
          unitDir_add_two_pi]
  have htuple_eq : paramTuple θ' r' θs' ts' = y ∘ cyclicNext := by
    funext i
    rw [Function.comp_apply, hy_eq, paramTuplePair_apply, paramTuple_def, paramTuple_def,
      hrad_all i, hud_all i]
  have hy'_mem : y ∘ cyclicNext ∈ YSet n := htuple_eq ▸ hbij.mapsTo hp'_mem
  exact hy'_mem.2 h0

private lemma measurable_paramInverse {n : ℕ} (hn : 2 ≤ n) : Measurable (paramInverse hn) := by
  change Measurable fun y : Fin n → EuclideanSpace ℝ (Fin 2) ↦
    ((arg02pi (y ⟨0, by omega⟩), fun k : Fin (n - 1) ↦
      (let a0 := arg02pi (y ⟨0, by omega⟩)
       let ai := arg02pi (y ⟨k.1 + 1, by omega⟩)
       if ai < a0 then ai + 2 * Real.pi else ai) -
      (let a0 := arg02pi (y ⟨0, by omega⟩)
       let ai := arg02pi (y ⟨k.1, by omega⟩)
       if ai < a0 then ai + 2 * Real.pi else ai)),
     (‖y ⟨0, by omega⟩‖, fun k : Fin (n - 1) ↦
      ‖y ⟨k.1 + 1, by omega⟩‖ / ‖y ⟨k.1, by omega⟩‖))
  refine (measurable_arg02pi.comp (measurable_pi_apply (⟨0, by omega⟩ : Fin n))).prodMk
    (measurable_pi_iff.mpr fun k ↦ ?_) |>.prodMk
    (((continuous_apply (⟨0, by omega⟩ : Fin n)).norm.measurable).prodMk
      (measurable_pi_iff.mpr fun k ↦
        ((continuous_apply (⟨k.1 + 1, by omega⟩ : Fin n)).norm.measurable).div
          ((continuous_apply (⟨k.1, by omega⟩ : Fin n)).norm.measurable)))
  have hlift (i : Fin n) : Measurable (fun y : Fin n → EuclideanSpace ℝ (Fin 2) ↦
      if arg02pi (y i) < arg02pi (y ⟨0, by omega⟩) then arg02pi (y i) + 2 * Real.pi
      else arg02pi (y i)) :=
    Measurable.ite (measurableSet_lt (measurable_arg02pi.comp (measurable_pi_apply i))
      (measurable_arg02pi.comp (measurable_pi_apply (⟨0, by omega⟩ : Fin n))))
      ((measurable_arg02pi.comp (measurable_pi_apply i)).add_const _)
      (measurable_arg02pi.comp (measurable_pi_apply i))
  exact (hlift _).sub (hlift _)

/-- **Cyclic permutation invariance** of `quadIntegral`:
`quadIntegral n (qs ∘ cyclicNext) = quadIntegral n qs` (`2 ≤ n`). -/
theorem quadIntegral_comp_cyclicNext {n : ℕ} (hn : 2 ≤ n) (qs : Fin n → Quadrant) :
    quadIntegral n (qs ∘ cyclicNext) = quadIntegral n qs := by
  rw [quadIntegral_eq_YSet_integral hn (qs ∘ cyclicNext), quadIntegral_eq_YSet_integral hn qs]
  congr 1
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin 2))
    (cyclicNextEquiv n).symm
  have hmp : MeasurePreserving e volume volume :=
    measurePreserving_piCongrLeft (fun _ : Fin n ↦ (volume : Measure
      (EuclideanSpace ℝ (Fin 2)))) (cyclicNextEquiv n).symm
  have he_apply (y : Fin n → EuclideanSpace ℝ (Fin 2)) : e y = y ∘ cyclicNext := by
    ext i; simp [e, cyclicNextEquiv, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft]
  let S₁ : Set (Fin n → EuclideanSpace ℝ (Fin 2)) :=
    {y ∈ YSet n | ∀ i : Fin n, (qs (cyclicNext i)).mem (totalTheta (paramInverse hn y).1.2 i)}
  let S₂ : Set (Fin n → EuclideanSpace ℝ (Fin 2)) :=
    {y ∈ YSet n | ∀ i : Fin n, (qs i).mem (totalTheta (paramInverse hn y).1.2 i)}
  have himg : e '' S₂ = S₁ := by
    ext z; simp only [Set.mem_image, S₁, S₂, Set.mem_ofPred_eq]; constructor
    · rintro ⟨y, ⟨hy, hq⟩, rfl⟩
      rw [he_apply]
      have hy' : y ∘ cyclicNext ∈ YSet n :=
        ⟨(isPairwiseSnipingTuple_comp_perm_iff (cyclicNextEquiv n) y).mpr hy.1,
          isCounterclockwiseOrder_comp_cyclicNext hn hy⟩
      refine ⟨hy', fun i ↦ ?_⟩
      rw [totalTheta_paramInverse_eq_ccwGap hn hy' i]
      have hqi := hq (cyclicNext i)
      rw [totalTheta_paramInverse_eq_ccwGap hn hy (cyclicNext i)] at hqi
      exact hqi
    · intro ⟨hz, hq⟩
      let y := e.symm z
      have hy_eq : e y = z := e.apply_symm_apply z
      have hz_iter : Nat.iterate (fun w ↦ w ∘ cyclicNext) (n - 1) z ∈ YSet n := by
        have hstep : ∀ k (w : Fin n → EuclideanSpace ℝ (Fin 2)), w ∈ YSet n →
            Nat.iterate (fun u ↦ u ∘ cyclicNext) k w ∈ YSet n := fun k ↦ by
          induction k with
          | zero => intro w hw; exact hw
          | succ k ih =>
            intro w hw
            rw [Function.iterate_succ_apply']
            have hw' := ih w hw
            exact ⟨(isPairwiseSnipingTuple_comp_perm_iff (cyclicNextEquiv n) _).mpr hw'.1,
              isCounterclockwiseOrder_comp_cyclicNext hn hw'⟩
        exact hstep (n - 1) z hz
      have hiter_eq : Nat.iterate (fun w ↦ w ∘ cyclicNext) (n - 1) z = z ∘ cyclicPrev := by
        have hidx : ∀ k (w : Fin n → EuclideanSpace ℝ (Fin 2)) (a : Fin n),
            (Nat.iterate (fun u : Fin n → EuclideanSpace ℝ (Fin 2) ↦ u ∘ cyclicNext) k w a) =
              w ⟨(a.1 + k) % n, Nat.mod_lt _ (by omega)⟩ := fun k ↦ by
          induction k with
          | zero => intro w a; simp [Nat.mod_eq_of_lt a.2]
          | succ k ih =>
            intro w a; rw [Function.iterate_succ_apply, ih (w ∘ cyclicNext) a, Function.comp_apply]
            congr 1; apply Fin.ext
            simp only [cyclicNext_val]
            have hlt : (a.1 + k) % n < n := Nat.mod_lt _ (by omega)
            split_ifs with h1
            · rw [← Nat.add_assoc, Nat.add_mod (a.1 + k) 1 n,
                Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt h1]
            · have ha : (a.1 + k) % n + 1 = n := by omega
              rw [← Nat.add_assoc, Nat.add_mod (a.1 + k) 1 n,
                Nat.mod_eq_of_lt (by omega : 1 < n), ha, Nat.mod_self]
        funext i; rw [hidx (n - 1) z i, Function.comp_apply]; congr 1; apply Fin.ext; dsimp
        rw [cyclicPrev_val]; split_ifs with hi0
        · simp [hi0, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
        · rw [show i.1 + (n - 1) = n + (i.1 - 1) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega : i.1 - 1 < n)]
      have hy_val : y = z ∘ cyclicPrev := by
        funext i; have h1 := congrFun hy_eq (cyclicPrev i)
        rw [he_apply] at h1; simpa [Function.comp_apply, cyclicNext_cyclicPrev] using h1
      have hyY : y ∈ YSet n := hy_val ▸ hiter_eq ▸ hz_iter
      refine ⟨y, ⟨hyY, fun i ↦ ?_⟩, hy_eq⟩
      rw [totalTheta_paramInverse_eq_ccwGap hn hyY i, hy_val]
      have hqi := hq (cyclicPrev i)
      rw [cyclicNext_cyclicPrev, totalTheta_paramInverse_eq_ccwGap hn hz (cyclicPrev i)] at hqi
      simpa [Function.comp_apply, cyclicPrev_cyclicNext, cyclicNext_cyclicPrev] using hqi
  change ∫ y in S₁, Real.exp (-sniperDiskVol y) = ∫ y in S₂, Real.exp (-sniperDiskVol y)
  rw [← himg, hmp.setIntegral_image_emb e.measurableEmbedding]
  have hm_inv := measurable_paramInverse hn
  refine setIntegral_congr_fun ?_ fun y _ ↦ ?_
  · have hmeas : MeasurableSet {y ∈ YSet n | ((paramInverse hn y).1.2, (paramInverse hn y).2.2) ∈
        XQuadDomain n qs} := (measurableSet_YSet n).inter
      ((measurableSet_XQuadDomain n qs).preimage
        ((measurable_snd.comp (measurable_fst.comp hm_inv)).prodMk
          (measurable_snd.comp (measurable_snd.comp hm_inv))))
    convert hmeas using 1; ext y; simp only [S₂, Set.mem_ofPred_eq, mem_XQuadDomain_iff]
    exact ⟨fun ⟨hy, hq⟩ ↦ ⟨hy, (paramInverse_mem_XDomain hn hy).2.2, hq⟩,
      fun ⟨hy, _, hq⟩ ↦ ⟨hy, hq⟩⟩
  · rw [he_apply]
    change Real.exp (-sniperDiskVol (y ∘ cyclicNextEquiv n)) = _
    rw [sniperDiskVol_comp_perm]

/-- Reversed quadrant tuple `(qs (n - 2 - i))` induced by planar reflection
(`y' i = conj (y (n - 1 - i))`), where gap `i` of `y'` has angle `θ_{n - 2 - i mod n}` of `y`. -/
def quadRev {n : ℕ} (qs : Fin n → Quadrant) (i : Fin n) : Quadrant :=
  qs (cyclicPrev i.rev)

private lemma cyclicPrev_rev_invol {n : ℕ} (i : Fin n) :
    cyclicPrev (cyclicPrev i.rev).rev = i := by
  ext
  have h1 : (cyclicPrev i.rev).1 = if i.rev.1 = 0 then n - 1 else i.rev.1 - 1 := cyclicPrev_val _
  rw [cyclicPrev_val]; simp only [Fin.val_rev, h1]
  have hi : i.1 < n := i.2
  split_ifs with h2 h3 h4 <;> omega

private def reflectConjL2 : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  planeToComplexL2.trans (Complex.conjLIE.trans planeToComplexL2.symm)

private lemma reflectConjL2_apply_zero (v : EuclideanSpace ℝ (Fin 2)) :
    reflectConjL2 v 0 = v 0 := by
  simp [reflectConjL2, planeToComplexL2_symm_apply_zero, planeToComplexL2_apply]

private lemma reflectConjL2_apply_one (v : EuclideanSpace ℝ (Fin 2)) :
    reflectConjL2 v 1 = -v 1 := by
  simp [reflectConjL2, planeToComplexL2_symm_apply_one, planeToComplexL2_apply]

private lemma reflectConjL2_unitDir (θ : ℝ) :
    reflectConjL2 (unitDir θ) = unitDir (-θ) := by
  ext j; fin_cases j
  · change reflectConjL2 (unitDir θ) 0 = unitDir (-θ) 0
    rw [reflectConjL2_apply_zero, unitDir_apply_zero, unitDir_apply_zero, Real.cos_neg]
  · change reflectConjL2 (unitDir θ) 1 = unitDir (-θ) 1
    rw [reflectConjL2_apply_one, unitDir_apply_one, unitDir_apply_one, Real.sin_neg]

private lemma sniperDiskVol_comp_reflectConjL2 {n : ℕ} (y : Fin n → EuclideanSpace ℝ (Fin 2)) :
    sniperDiskVol (fun i ↦ reflectConjL2 (y i)) = sniperDiskVol y := by
  rw [sniperDiskVol_def, sniperDiskVol_def, measureReal_def, measureReal_def]
  have hpre : reflectConjL2 ⁻¹' (⋃ i, Metric.closedBall (reflectConjL2 (y i))
      ‖reflectConjL2 (y i)‖) = ⋃ i, Metric.closedBall (y i) ‖y i‖ := by
    ext q; simp only [Set.mem_preimage, Set.mem_iUnion, Metric.mem_closedBall,
      reflectConjL2.isometry.dist_eq, reflectConjL2.norm_map]
  rw [← hpre, reflectConjL2.measurePreserving.measure_preimage
    (MeasurableSet.iUnion fun _ ↦ Metric.isClosed_closedBall.measurableSet).nullMeasurableSet]

/-- **Dihedral reflection invariance** of `quadIntegral`:
`quadIntegral n (quadRev qs) = quadIntegral n qs` (`2 ≤ n`). -/
theorem quadIntegral_quadRev {n : ℕ} (hn : 2 ≤ n) (qs : Fin n → Quadrant) :
    quadIntegral n (quadRev qs) = quadIntegral n qs := by
  rw [quadIntegral_eq_YSet_integral hn (quadRev qs), quadIntegral_eq_YSet_integral hn qs]
  congr 1
  let e1 := MeasurableEquiv.piCongrRight fun _ : Fin n ↦
    reflectConjL2.toHomeomorph.toMeasurableEquiv
  let e2 := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin 2)) Fin.revPerm
  let e := e1.trans e2
  have hmp1 : MeasurePreserving e1 volume volume :=
    volume_preserving_pi fun _ ↦ reflectConjL2.measurePreserving
  have hmp2 : MeasurePreserving e2 volume volume :=
    measurePreserving_piCongrLeft (fun _ : Fin n ↦ (volume : Measure
      (EuclideanSpace ℝ (Fin 2)))) Fin.revPerm
  have hmp : MeasurePreserving e volume volume := hmp2.comp hmp1
  have he_apply (y : Fin n → EuclideanSpace ℝ (Fin 2)) :
      e y = fun i ↦ reflectConjL2 (y i.rev) := by
    funext i
    dsimp only [e, e1, e2]
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft]
    rfl
  have he_invol (y : Fin n → EuclideanSpace ℝ (Fin 2)) : e (e y) = y := by
    funext i; rw [he_apply, he_apply]; dsimp only; rw [Fin.rev_rev]
    ext j; fin_cases j
    · change reflectConjL2 (reflectConjL2 (y i)) 0 = y i 0
      rw [reflectConjL2_apply_zero, reflectConjL2_apply_zero]
    · change reflectConjL2 (reflectConjL2 (y i)) 1 = y i 1
      rw [reflectConjL2_apply_one, reflectConjL2_apply_one, neg_neg]
  have hstep_Y (y : Fin n → EuclideanSpace ℝ (Fin 2)) (hy : y ∈ YSet n) :
      e y ∈ YSet n ∧ ∀ i : Fin n,
        totalTheta (paramInverse hn (e y)).1.2 i =
          totalTheta (paramInverse hn y).1.2 (cyclicPrev i.rev) := by
    have hbij := paramTuple_bijOn_XDomain_YSet hn
    set p := paramInverse hn y
    have hp : p ∈ XDomain n := paramInverse_mem_XDomain hn hy
    have hy_eq : y = paramTuplePair p := (paramTuplePair_paramInverse hn hy).symm
    have ht_pos := (totalT_pos_iff (by omega : 1 ≤ n) p.2.2).mp fun k ↦ (hp.2.2 k).2.1
    set αlast := p.1.1 + cumAngle p.1.2 ⟨n - 1, by omega⟩
    let θ' : ℝ := (-(αlast / (2 * Real.pi)) - Int.floor (-(αlast / (2 * Real.pi)))) * (2 * Real.pi)
    have hθ'_mem : θ' ∈ Set.Ico 0 (2 * Real.pi) :=
      ⟨mul_nonneg (Int.fract_nonneg _) (by positivity),
        (mul_lt_iff_lt_one_left (by positivity)).mpr (Int.fract_lt_one _)⟩
    have hud_θ' : ∀ β, unitDir (θ' + β) = unitDir (-αlast + β) := fun β ↦ by
      have hθ'_eq : θ' = -αlast - (Int.floor (-(αlast / (2 * Real.pi))) : ℝ) * (2 * Real.pi) := by
        change (-(αlast / (2 * Real.pi)) - (Int.floor (-(αlast / (2 * Real.pi))) : ℝ)) *
            (2 * Real.pi) = _
        rw [sub_mul, neg_mul, div_mul_cancel₀ _ (by positivity)]
      rw [hθ'_eq, show -αlast - (Int.floor (-(αlast / (2 * Real.pi))) : ℝ) * (2 * Real.pi) + β =
        (-αlast + β) + (-(Int.floor (-(αlast / (2 * Real.pi))) : ℤ) : ℝ) * (2 * Real.pi) by
          ring]
      simpa [mul_comm] using (EuclideanGeometry.unitDir_periodic.int_mul
        (-(Int.floor (-(αlast / (2 * Real.pi))))) (-αlast + β))
    let r' : ℝ := p.2.1 * cumRad p.2.2 ⟨n - 1, by omega⟩
    let θs' : Fin (n - 1) → ℝ := fun k ↦ p.1.2 k.rev
    let ts' : Fin (n - 1) → ℝ := fun k ↦ (p.2.2 k.rev)⁻¹
    have hr'_pos : 0 < r' := mul_pos hp.2.1 (cumRad_pos ht_pos _)
    have htot_θ (i : Fin n) : totalTheta θs' i = totalTheta p.1.2 (cyclicPrev i.rev) := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      let θsA : Fin m → ℝ := θs'
      let θsB : Fin m → ℝ := p.1.2
      change totalTheta (n := m + 1) θsA i = totalTheta (n := m + 1) θsB (cyclicPrev i.rev)
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · have hrev : (Fin.last m).rev = 0 := Fin.rev_last m
        have hcp0 : cyclicPrev (0 : Fin (m + 1)) = Fin.last m := by
          ext; rw [cyclicPrev_val]; simp
        have hsum_rev : ∑ k : Fin m, θsB k.rev = ∑ k : Fin m, θsB k :=
          Equiv.sum_comp Fin.revPerm θsB
        rw [totalTheta_last, hrev, hcp0, totalTheta_last]; dsimp [θsA, θs']; rw [hsum_rev]
      · have hcp : cyclicPrev (Fin.castSucc j).rev = Fin.castSucc j.rev := by
          ext; rw [cyclicPrev_val]; simp only [Fin.val_rev, Fin.val_castSucc]
          have hj : j.1 < m := j.2
          split_ifs <;> omega
        rw [totalTheta_castSucc, hcp, totalTheta_castSucc]
    have htot_t (i : Fin n) : totalT ts' i = (totalT p.2.2 (cyclicPrev i.rev))⁻¹ := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      let tsA : Fin m → ℝ := ts'
      let tsB : Fin m → ℝ := p.2.2
      change totalT (n := m + 1) tsA i = (totalT (n := m + 1) tsB (cyclicPrev i.rev))⁻¹
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · have hrev : (Fin.last m).rev = 0 := Fin.rev_last m
        have hcp0 : cyclicPrev (0 : Fin (m + 1)) = Fin.last m := by
          ext; rw [cyclicPrev_val]; simp
        have hprod_rev : ∏ k : Fin m, (tsB k.rev)⁻¹ = (∏ k : Fin m, tsB k)⁻¹ := by
          rw [Finset.prod_inv_distrib]; congr 1; exact Equiv.prod_comp Fin.revPerm tsB
        rw [totalT_last, hrev, hcp0, totalT_last]; dsimp [tsA, ts']; rw [hprod_rev]
      · have hcp : cyclicPrev (Fin.castSucc j).rev = Fin.castSucc j.rev := by
          ext; rw [cyclicPrev_val]; simp only [Fin.val_rev, Fin.val_castSucc]
          have hj : j.1 < m := j.2
          split_ifs <;> omega
        rw [totalT_castSucc, hcp, totalT_castSucc]
    have hp'_mem : ((θ', θs'), (r', ts')) ∈ XDomain n := by
      refine ⟨hθ'_mem, hr'_pos, fun i ↦ ?_⟩
      rw [htot_θ i, htot_t i]
      rcases hp.2.2 (cyclicPrev i.rev) with ⟨hθi, hti, haci⟩
      refine ⟨hθi, inv_pos.mpr hti, fun hac ↦ ?_⟩
      have ht_mem := haci hac
      have hc0 : 0 < 2 * Real.cos (totalTheta p.1.2 (cyclicPrev i.rev)) := by
        rcases hac with hI | hIV
        · exact (two_cos_bounds_I hI).1
        · exact (two_cos_bounds_IV hIV).1
      have hlo : 2 * Real.cos (totalTheta p.1.2 (cyclicPrev i.rev)) <
          (totalT p.2.2 (cyclicPrev i.rev))⁻¹ := by
        have h1 : (1 / (2 * Real.cos (totalTheta p.1.2 (cyclicPrev i.rev))))⁻¹ <
            (totalT p.2.2 (cyclicPrev i.rev))⁻¹ :=
          (inv_lt_inv₀ (one_div_pos.mpr hc0) hti).mpr ht_mem.2
        simpa [one_div] using h1
      have hhi : (totalT p.2.2 (cyclicPrev i.rev))⁻¹ <
          1 / (2 * Real.cos (totalTheta p.1.2 (cyclicPrev i.rev))) := by
        have h2 : (totalT p.2.2 (cyclicPrev i.rev))⁻¹ <
            (2 * Real.cos (totalTheta p.1.2 (cyclicPrev i.rev)))⁻¹ :=
          (inv_lt_inv₀ hti hc0).mpr ht_mem.1
        simpa [one_div] using h2
      exact ⟨hlo, hhi⟩
    have htuple_eq : paramTuple θ' r' θs' ts' = e y := by
      funext i
      have hrad : r' * cumRad ts' i = p.2.1 * cumRad p.2.2 i.rev := by
        dsimp [r']
        have hcr_last : cumRad p.2.2 ⟨n - 1, by omega⟩ = ∏ k : Fin (n - 1), p.2.2 k := by
          rw [cumRad_def]; congr 1; ext k; simp
        have hpart : (∏ k : Fin (n - 1), p.2.2 k) =
            cumRad p.2.2 i.rev * ∏ k ∈ Finset.univ.filter (fun k : Fin (n - 1) ↦ k.1 < i.1),
              p.2.2 k.rev := by
          rw [cumRad_def]
          have himg_f : (Finset.univ.filter (fun k : Fin (n - 1) ↦ k.1 < i.1)).map
              Fin.revPerm.toEmbedding =
              Finset.univ.filter (fun k : Fin (n - 1) ↦ ¬ k.1 < i.rev.1) := by
            ext a; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
              Equiv.toEmbedding_apply, Fin.revPerm_apply]
            constructor
            · rintro ⟨k, hk, rfl⟩; simp [Fin.rev]; omega
            · intro ha; refine ⟨a.rev, ?_, Fin.rev_rev a⟩; simp [Fin.rev] at ha ⊢; omega
          change (∏ k : Fin (n - 1), p.2.2 k) =
            (∏ k ∈ Finset.univ.filter (fun k : Fin (n - 1) ↦ k.1 < i.rev.1), p.2.2 k) *
              ∏ k ∈ Finset.univ.filter (fun k : Fin (n - 1) ↦ k.1 < i.1),
                p.2.2 (Fin.revPerm.toEmbedding k)
          rw [← Finset.prod_map _ Fin.revPerm.toEmbedding, himg_f,
            Finset.prod_filter_mul_prod_filter_not]
        rw [hcr_last, hpart, cumRad_def, cumRad_def]; dsimp [ts']
        rw [Finset.prod_inv_distrib, mul_assoc, mul_assoc,
          mul_inv_cancel₀ (Finset.prod_ne_zero_iff.mpr fun k _ ↦ (ht_pos k.rev).ne'), mul_one]
      have hud : unitDir (θ' + cumAngle θs' i) =
          reflectConjL2 (unitDir (p.1.1 + cumAngle p.1.2 i.rev)) := by
        rw [hud_θ', reflectConjL2_unitDir]; congr 1
        dsimp [αlast]
        have hca_last : cumAngle p.1.2 ⟨n - 1, by omega⟩ = ∑ k : Fin (n - 1), p.1.2 k := by
          rw [cumAngle_def]; congr 1; ext k; simp
        have hpart : (∑ k : Fin (n - 1), p.1.2 k) =
            cumAngle p.1.2 i.rev + ∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) ↦ k.1 < i.1),
              p.1.2 k.rev := by
          rw [cumAngle_def]
          have himg_f : (Finset.univ.filter (fun k : Fin (n - 1) ↦ k.1 < i.1)).map
              Fin.revPerm.toEmbedding =
              Finset.univ.filter (fun k : Fin (n - 1) ↦ ¬ k.1 < i.rev.1) := by
            ext a; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
              Equiv.toEmbedding_apply, Fin.revPerm_apply]
            constructor
            · rintro ⟨k, hk, rfl⟩; simp [Fin.rev]; omega
            · intro ha; refine ⟨a.rev, ?_, Fin.rev_rev a⟩; simp [Fin.rev] at ha ⊢; omega
          change (∑ k : Fin (n - 1), p.1.2 k) =
            (∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) ↦ k.1 < i.rev.1), p.1.2 k) +
              ∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) ↦ k.1 < i.1),
                p.1.2 (Fin.revPerm.toEmbedding k)
          rw [← Finset.sum_map _ Fin.revPerm.toEmbedding, himg_f,
            Finset.sum_filter_add_sum_filter_not]
        rw [hca_last, hpart, cumAngle_def, cumAngle_def]; dsimp [θs']; ring
      rw [he_apply]; dsimp only
      rw [hy_eq, paramTuplePair_apply, paramTuple_def, paramTuple_def, map_smul, hrad, hud]
    have hey_Y : e y ∈ YSet n := htuple_eq ▸ hbij.mapsTo hp'_mem
    have hinv_ey : paramInverse hn (e y) = ((θ', θs'), (r', ts')) := by
      rw [← htuple_eq]; exact paramInverse_paramTuplePair hn hp'_mem
    exact ⟨hey_Y, fun i ↦ by rw [hinv_ey]; exact htot_θ i⟩
  let S₁ : Set (Fin n → EuclideanSpace ℝ (Fin 2)) :=
    {y ∈ YSet n | ∀ i : Fin n, (quadRev qs i).mem (totalTheta (paramInverse hn y).1.2 i)}
  let S₂ : Set (Fin n → EuclideanSpace ℝ (Fin 2)) :=
    {y ∈ YSet n | ∀ i : Fin n, (qs i).mem (totalTheta (paramInverse hn y).1.2 i)}
  have himg : e '' S₂ = S₁ := by
    ext z; simp only [Set.mem_image, S₁, S₂, Set.mem_ofPred_eq]; constructor
    · rintro ⟨y, ⟨hy, hq⟩, rfl⟩
      obtain ⟨hey_Y, htot⟩ := hstep_Y y hy
      refine ⟨hey_Y, fun i ↦ ?_⟩
      rw [htot i]; exact hq (cyclicPrev i.rev)
    · intro ⟨hz, hq⟩
      obtain ⟨hez_Y, htot⟩ := hstep_Y z hz
      refine ⟨e z, ⟨hez_Y, fun i ↦ ?_⟩, he_invol z⟩
      rw [htot i]
      have hqi := hq (cyclicPrev i.rev)
      dsimp [quadRev] at hqi
      rwa [cyclicPrev_rev_invol] at hqi
  change ∫ y in S₁, Real.exp (-sniperDiskVol y) = ∫ y in S₂, Real.exp (-sniperDiskVol y)
  rw [← himg, hmp.setIntegral_image_emb e.measurableEmbedding]
  have hm_inv := measurable_paramInverse hn
  refine setIntegral_congr_fun ?_ fun y _ ↦ ?_
  · have hmeas := (measurableSet_YSet n).inter
      ((measurableSet_XQuadDomain n qs).preimage
        ((measurable_snd.comp (measurable_fst.comp hm_inv)).prodMk
          (measurable_snd.comp (measurable_snd.comp hm_inv))))
    convert hmeas using 1; ext y; simp only [S₂, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hy, hq⟩ ↦ ⟨hy, (paramInverse_mem_XDomain hn hy).2.2, hq⟩,
      fun ⟨hy, _, hq⟩ ↦ ⟨hy, hq⟩⟩
  · rw [he_apply]
    have h1 : (fun i : Fin n ↦ reflectConjL2 (y i.rev)) =
        (fun i : Fin n ↦ reflectConjL2 (y i)) ∘ Fin.revPerm := rfl
    rw [h1, sniperDiskVol_comp_perm, sniperDiskVol_comp_reflectConjL2]

end DihedralSymmetry

/-! ### Section 3: Infeasible Quadrant Elimination & Decompositions of `c_2, c_3, c_4, c_5` -/

section Decompositions

/-- Local `Fintype` instance on `Quadrant` for finite orbit sums in `Decompositions`. -/
local instance instFintypeQuadrantDecomp : Fintype Quadrant :=
  ⟨{.I, .II, .III, .IV}, fun q ↦ by cases q <;> simp⟩

/-- If `2 * π ≤ ∑ i, (qs i).validLower` or `∑ i, (qs i).validUpper ≤ 2 * π`, then
`XQuadDomain n qs = ∅` (`1 ≤ n`). -/
theorem XQuadDomain_eq_empty_of_sum_bounds {n : ℕ} (hn : 1 ≤ n) {qs : Fin n → Quadrant}
    (h : ¬ (∑ i : Fin n, (qs i).validLower < 2 * Real.pi ∧
      2 * Real.pi < ∑ i : Fin n, (qs i).validUpper)) :
    XQuadDomain n qs = ∅ := by
  ext p; simp only [mem_XQuadDomain_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hv, hq⟩; apply h
  have hmem (i : Fin n) : totalTheta p.1 i ∈ Set.Ioo (qs i).validLower (qs i).validUpper :=
    (Quadrant.mem_and_valid_iff (qs i) _).mp ⟨hq i, (hv i).1⟩
  have hsum := sum_totalTheta hn p.1
  exact ⟨(Finset.sum_lt_sum (fun i _ ↦ (hmem i).1.le)
      ⟨⟨0, hn⟩, Finset.mem_univ _, (hmem ⟨0, hn⟩).1⟩).trans_eq hsum,
    hsum.symm.trans_lt (Finset.sum_lt_sum (fun i _ ↦ (hmem i).2.le)
      ⟨⟨0, hn⟩, Finset.mem_univ _, (hmem ⟨0, hn⟩).2⟩)⟩

/-- `quadIntegral n qs = 0` whenever `qs` violates the angle-sum feasibility bounds (`1 ≤ n`). -/
theorem quadIntegral_eq_zero_of_sum_bounds {n : ℕ} (hn : 1 ≤ n) {qs : Fin n → Quadrant}
    (h : ¬ (∑ i : Fin n, (qs i).validLower < 2 * Real.pi ∧
      2 * Real.pi < ∑ i : Fin n, (qs i).validUpper)) :
    quadIntegral n qs = 0 := by
  rw [quadIntegral, XQuadDomain_eq_empty_of_sum_bounds hn h, setIntegral_empty, mul_zero]

private def lowerSixths : Quadrant → ℕ | .I => 2 | .II => 3 | .III => 6 | .IV => 9
private def upperSixths : Quadrant → ℕ | .I => 3 | .II => 6 | .III => 9 | .IV => 10

private lemma validLower_eq_sixths (q : Quadrant) :
    q.validLower = (lowerSixths q : ℝ) * (Real.pi / 6) := by
  cases q <;> simp [Quadrant.validLower_I, Quadrant.validLower_II,
    Quadrant.validLower_III, Quadrant.validLower_IV, lowerSixths] <;> ring

private lemma validUpper_eq_sixths (q : Quadrant) :
    q.validUpper = (upperSixths q : ℝ) * (Real.pi / 6) := by
  cases q <;> simp [Quadrant.validUpper_I, Quadrant.validUpper_II,
    Quadrant.validUpper_III, Quadrant.validUpper_IV, upperSixths] <;> ring

private def isFeasibleSixths {n : ℕ} (qs : Fin n → Quadrant) : Bool :=
  decide (∑ i : Fin n, lowerSixths (qs i) < 12 ∧ 12 < ∑ i : Fin n, upperSixths (qs i))

private lemma quadIntegral_eq_zero_of_infeasible {n : ℕ} (hn : 1 ≤ n) {qs : Fin n → Quadrant}
    (h : isFeasibleSixths qs = false) : quadIntegral n qs = 0 := by
  apply quadIntegral_eq_zero_of_sum_bounds hn
  intro ⟨hlo, hhi⟩
  simp_rw [validLower_eq_sixths, validUpper_eq_sixths, ← Finset.sum_mul, ← Nat.cast_sum] at hlo hhi
  have hp6 : 0 < Real.pi / 6 := by positivity
  have h1r : ((∑ i : Fin n, lowerSixths (qs i) : ℕ) : ℝ) < 12 := by nlinarith
  have h2r : (12 : ℝ) < ((∑ i : Fin n, upperSixths (qs i) : ℕ) : ℝ) := by nlinarith
  have hb : isFeasibleSixths qs = true :=
    decide_eq_true ⟨by exact_mod_cast h1r, by exact_mod_cast h2r⟩
  rw [h] at hb; cases hb

private lemma quad_cyc {n : ℕ} (hn : 2 ≤ n) {qs₁ qs₂ : Fin n → Quadrant}
    (h : qs₁ = qs₂ ∘ cyclicNext) : quadIntegral n qs₁ = quadIntegral n qs₂ := by
  rw [h, quadIntegral_comp_cyclicNext hn]

private lemma quad_rev {n : ℕ} (hn : 2 ≤ n) {qs₁ qs₂ : Fin n → Quadrant}
    (h : qs₁ = quadRev qs₂) : quadIntegral n qs₁ = quadIntegral n qs₂ := by
  rw [h, quadIntegral_quadRev hn]

private lemma cCoeff_eq_sum_support {n : ℕ} (hn : 2 ≤ n) (S : Finset (Fin n → Quadrant))
    (hS : ∀ qs : Fin n → Quadrant, isFeasibleSixths qs = true → qs ∈ S) :
    cCoeff n = ∑ qs ∈ S, quadIntegral n qs := by
  rw [cCoeff_eq_sum_quadIntegral hn]
  refine (Finset.sum_subset (Finset.subset_univ S) fun qs _ hnot ↦ ?_).symm
  apply quadIntegral_eq_zero_of_infeasible (by omega)
  cases hf : isFeasibleSixths qs
  · rfl
  · exact absurd (hS qs hf) hnot

/-- **Decomposition of `c_2`** (`\eqref{eq.decompose c_2}`):
both the unreduced 4-term sum and the reduced `2 * ∫(I, IV) + 2 * ∫(II, III)` form. -/
theorem cCoeff_two_eq :
    cCoeff 2 = quadIntegral 2 ![.I, .IV] + quadIntegral 2 ![.II, .III] +
        quadIntegral 2 ![.III, .II] + quadIntegral 2 ![.IV, .I] ∧
      cCoeff 2 = 2 * quadIntegral 2 quadI_IV + 2 * quadIntegral 2 quadII_III := by
  let S : Finset (Fin 2 → Quadrant) := {![.I, .IV], ![.II, .III], ![.III, .II], ![.IV, .I]}
  have h1 : cCoeff 2 = quadIntegral 2 ![.I, .IV] + quadIntegral 2 ![.II, .III] +
      quadIntegral 2 ![.III, .II] + quadIntegral 2 ![.IV, .I] := by
    rw [cCoeff_eq_sum_support (by decide) S (by decide)]
    dsimp only [S]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]; ring
  have hs1 : quadIntegral 2 ![.IV, .I] = quadIntegral 2 quadI_IV :=
    quad_cyc (by decide) (by ext i; fin_cases i <;> rfl)
  have hs2 : quadIntegral 2 ![.III, .II] = quadIntegral 2 quadII_III :=
    quad_cyc (by decide) (by ext i; fin_cases i <;> rfl)
  exact ⟨h1, by
    rw [h1, hs1, hs2, show (![.I, .IV] : Fin 2 → Quadrant) = quadI_IV from rfl,
      show (![.II, .III] : Fin 2 → Quadrant) = quadII_III from rfl]
    ring⟩

/-- **Decomposition of `c_3`** (`\eqref{eq.decompose c_3}`):
`c_3 = 3 ∫(I,I,III) + 3 ∫(I,II,II) + 6 ∫(I,II,III) + ∫(II,II,II)`. -/
theorem cCoeff_three_eq :
    cCoeff 3 = 3 * quadIntegral 3 quadI_I_III + 3 * quadIntegral 3 quadI_II_II +
      6 * quadIntegral 3 quadI_II_III + quadIntegral 3 quadII_II_II := by
  let S : Finset (Fin 3 → Quadrant) :=
    {![.I, .I, .III], ![.I, .III, .I], ![.III, .I, .I],
     ![.I, .II, .II], ![.II, .I, .II], ![.II, .II, .I],
     ![.I, .II, .III], ![.II, .III, .I], ![.III, .I, .II],
     ![.II, .I, .III], ![.I, .III, .II], ![.III, .II, .I],
     ![.II, .II, .II]}
  have hI_III_I : quadIntegral 3 ![.I, .III, .I] = quadIntegral 3 quadI_I_III :=
    quad_cyc (by decide) (by ext i; fin_cases i <;> rfl)
  have hIII_I_I : quadIntegral 3 ![.III, .I, .I] = quadIntegral 3 quadI_I_III :=
    (quad_cyc (by decide) (by ext i; fin_cases i <;> rfl)).trans hI_III_I
  have hII_II_I : quadIntegral 3 ![.II, .II, .I] = quadIntegral 3 quadI_II_II :=
    quad_cyc (by decide) (by ext i; fin_cases i <;> rfl)
  have hII_I_II : quadIntegral 3 ![.II, .I, .II] = quadIntegral 3 quadI_II_II :=
    (quad_cyc (by decide) (by ext i; fin_cases i <;> rfl)).trans hII_II_I
  have hII_III_I : quadIntegral 3 ![.II, .III, .I] = quadIntegral 3 quadI_II_III :=
    quad_cyc (by decide) (by ext i; fin_cases i <;> rfl)
  have hIII_I_II : quadIntegral 3 ![.III, .I, .II] = quadIntegral 3 quadI_II_III :=
    (quad_cyc (by decide) (by ext i; fin_cases i <;> rfl)).trans hII_III_I
  have hII_I_III : quadIntegral 3 ![.II, .I, .III] = quadIntegral 3 quadI_II_III :=
    quad_rev (by decide) (by ext i; fin_cases i <;> rfl)
  have hI_III_II : quadIntegral 3 ![.I, .III, .II] = quadIntegral 3 quadI_II_III :=
    (quad_cyc (by decide) (by ext i; fin_cases i <;> rfl)).trans hII_I_III
  have hIII_II_I : quadIntegral 3 ![.III, .II, .I] = quadIntegral 3 quadI_II_III :=
    (quad_cyc (by decide) (by ext i; fin_cases i <;> rfl)).trans hI_III_II
  rw [cCoeff_eq_sum_support (by decide) S (by decide)]
  dsimp only [S]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton, hI_III_I, hIII_I_I, hII_I_II, hII_II_I, hIII_I_II, hII_III_I,
    hIII_II_I, hI_III_II, hII_I_III,
    show (![.I, .I, .III] : Fin 3 → Quadrant) = quadI_I_III from rfl,
    show (![.I, .II, .II] : Fin 3 → Quadrant) = quadI_II_II from rfl,
    show (![.I, .II, .III] : Fin 3 → Quadrant) = quadI_II_III from rfl,
    show (![.II, .II, .II] : Fin 3 → Quadrant) = quadII_II_II from rfl]
  ring

private lemma feasible_four_only_I_II {qs : Fin 4 → Quadrant} (h : isFeasibleSixths qs = true)
    (i : Fin 4) : qs i = .I ∨ qs i = .II := by
  have hlt : ∑ j : Fin 4, lowerSixths (qs j) < 12 := (of_decide_eq_true h).1
  have hge : ∀ j : Fin 4, 2 ≤ lowerSixths (qs j) := fun j ↦ by cases qs j <;> decide
  have hi_le : lowerSixths (qs i) + 6 ≤ ∑ j : Fin 4, lowerSixths (qs j) := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun j : Fin 4 ↦ lowerSixths (qs j))
      (Finset.mem_univ i)
    have hrest : 6 ≤ ∑ j ∈ Finset.univ.erase i, lowerSixths (qs j) := by
      calc 6 = ∑ _j ∈ Finset.univ.erase i, (2 : ℕ) := by simp
        _ ≤ ∑ j ∈ Finset.univ.erase i, lowerSixths (qs j) :=
          Finset.sum_le_sum fun j _ ↦ hge j
    omega
  cases hq : qs i <;> simp_all [lowerSixths] <;> omega

private lemma feasible_five_only_I_II {qs : Fin 5 → Quadrant} (h : isFeasibleSixths qs = true)
    (i : Fin 5) : qs i = .I ∨ qs i = .II := by
  have hlt : ∑ j : Fin 5, lowerSixths (qs j) < 12 := (of_decide_eq_true h).1
  have hge : ∀ j : Fin 5, 2 ≤ lowerSixths (qs j) := fun j ↦ by cases qs j <;> decide
  have hi_le : lowerSixths (qs i) + 8 ≤ ∑ j : Fin 5, lowerSixths (qs j) := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun j : Fin 5 ↦ lowerSixths (qs j))
      (Finset.mem_univ i)
    have hrest : 8 ≤ ∑ j ∈ Finset.univ.erase i, lowerSixths (qs j) := by
      calc 8 = ∑ _j ∈ Finset.univ.erase i, (2 : ℕ) := by simp
        _ ≤ ∑ j ∈ Finset.univ.erase i, lowerSixths (qs j) :=
          Finset.sum_le_sum fun j _ ↦ hge j
    omega
  cases hq : qs i <;> simp_all [lowerSixths] <;> omega

/-- **Decomposition of `c_4`** (`\eqref{eq.decompose c_4}`):
`c_4 = 4 ∫(I,I,I,II) + 4 ∫(I,I,II,II) + 2 ∫(I,II,I,II) + 4 ∫(I,II,II,II)`. -/
theorem cCoeff_four_eq :
    cCoeff 4 = 4 * quadIntegral 4 quadI_I_I_II + 4 * quadIntegral 4 quadI_I_II_II +
      2 * quadIntegral 4 quadI_II_I_II + 4 * quadIntegral 4 quadI_II_II_II := by
  let S : Finset (Fin 4 → Quadrant) :=
    {![.I, .I, .I, .II], ![.I, .I, .II, .I], ![.I, .II, .I, .I], ![.II, .I, .I, .I],
     ![.I, .I, .II, .II], ![.I, .II, .II, .I], ![.II, .II, .I, .I], ![.II, .I, .I, .II],
     ![.I, .II, .I, .II], ![.II, .I, .II, .I],
     ![.I, .II, .II, .II], ![.II, .II, .II, .I], ![.II, .II, .I, .II], ![.II, .I, .II, .II]}
  have hS : ∀ qs : Fin 4 → Quadrant, isFeasibleSixths qs = true → qs ∈ S := by
    intro qs hf
    have hq0 := feasible_four_only_I_II hf 0
    have hq1 := feasible_four_only_I_II hf 1
    have hq2 := feasible_four_only_I_II hf 2
    have hq3 := feasible_four_only_I_II hf 3
    have htuple : qs = ![qs 0, qs 1, qs 2, qs 3] := by ext i; fin_cases i <;> rfl
    rcases hq0 with h0 | h0 <;> rcases hq1 with h1 | h1 <;>
      rcases hq2 with h2 | h2 <;> rcases hq3 with h3 | h3 <;>
      (rw [htuple, h0, h1, h2, h3] at hf ⊢; first | exact absurd hf (by decide) | decide)
  have ha1 : quadIntegral 4 ![.I, .I, .II, .I] = quadIntegral 4 quadI_I_I_II :=
    quad_cyc (by decide) (by ext i; fin_cases i <;> rfl)
  have ha2 : quadIntegral 4 ![.I, .II, .I, .I] = quadIntegral 4 quadI_I_I_II :=
    (quad_cyc (by decide) (by ext i; fin_cases i <;> rfl)).trans ha1
  have ha3 : quadIntegral 4 ![.II, .I, .I, .I] = quadIntegral 4 quadI_I_I_II :=
    (quad_cyc (by decide) (by ext i; fin_cases i <;> rfl)).trans ha2
  have hb1 : quadIntegral 4 ![.I, .II, .II, .I] = quadIntegral 4 quadI_I_II_II :=
    quad_cyc (by decide) (by ext i; fin_cases i <;> rfl)
  have hb2 : quadIntegral 4 ![.II, .II, .I, .I] = quadIntegral 4 quadI_I_II_II :=
    (quad_cyc (by decide) (by ext i; fin_cases i <;> rfl)).trans hb1
  have hb3 : quadIntegral 4 ![.II, .I, .I, .II] = quadIntegral 4 quadI_I_II_II :=
    (quad_cyc (by decide) (by ext i; fin_cases i <;> rfl)).trans hb2
  have hc1 : quadIntegral 4 ![.II, .I, .II, .I] = quadIntegral 4 quadI_II_I_II :=
    quad_cyc (by decide) (by ext i; fin_cases i <;> rfl)
  have hd1 : quadIntegral 4 ![.II, .II, .II, .I] = quadIntegral 4 quadI_II_II_II :=
    quad_cyc (by decide) (by ext i; fin_cases i <;> rfl)
  have hd2 : quadIntegral 4 ![.II, .II, .I, .II] = quadIntegral 4 quadI_II_II_II :=
    (quad_cyc (by decide) (by ext i; fin_cases i <;> rfl)).trans hd1
  have hd3 : quadIntegral 4 ![.II, .I, .II, .II] = quadIntegral 4 quadI_II_II_II :=
    (quad_cyc (by decide) (by ext i; fin_cases i <;> rfl)).trans hd2
  rw [cCoeff_eq_sum_support (by decide) S hS]
  dsimp only [S]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton, ha1, ha2, ha3, hb1, hb2, hb3, hc1, hd1, hd2, hd3,
    show (![.I, .I, .I, .II] : Fin 4 → Quadrant) = quadI_I_I_II from rfl,
    show (![.I, .I, .II, .II] : Fin 4 → Quadrant) = quadI_I_II_II from rfl,
    show (![.I, .II, .I, .II] : Fin 4 → Quadrant) = quadI_II_I_II from rfl,
    show (![.I, .II, .II, .II] : Fin 4 → Quadrant) = quadI_II_II_II from rfl]
  ring

/-- **Decomposition of `c_5`** (`\eqref{eq.decompose c_5}`):
`c_5 = ∫(I,I,I,I,I) + 5 ∫(I,I,I,I,II)`. -/
theorem cCoeff_five_eq :
    cCoeff 5 = quadIntegral 5 quadI_I_I_I_I + 5 * quadIntegral 5 quadI_I_I_I_II := by
  let S : Finset (Fin 5 → Quadrant) :=
    {![.I, .I, .I, .I, .I], ![.I, .I, .I, .I, .II], ![.I, .I, .I, .II, .I],
     ![.I, .I, .II, .I, .I], ![.I, .II, .I, .I, .I], ![.II, .I, .I, .I, .I]}
  have hS : ∀ qs : Fin 5 → Quadrant, isFeasibleSixths qs = true → qs ∈ S := by
    intro qs hf
    have hq0 := feasible_five_only_I_II hf 0
    have hq1 := feasible_five_only_I_II hf 1
    have hq2 := feasible_five_only_I_II hf 2
    have hq3 := feasible_five_only_I_II hf 3
    have hq4 := feasible_five_only_I_II hf 4
    have htuple : qs = ![qs 0, qs 1, qs 2, qs 3, qs 4] := by ext i; fin_cases i <;> rfl
    rcases hq0 with h0 | h0 <;> rcases hq1 with h1 | h1 <;> rcases hq2 with h2 | h2 <;>
      rcases hq3 with h3 | h3 <;> rcases hq4 with h4 | h4 <;>
      (rw [htuple, h0, h1, h2, h3, h4] at hf ⊢; first | exact absurd hf (by decide) | decide)
  have he1 : quadIntegral 5 ![.I, .I, .I, .II, .I] = quadIntegral 5 quadI_I_I_I_II :=
    quad_cyc (by decide) (by ext i; fin_cases i <;> rfl)
  have he2 : quadIntegral 5 ![.I, .I, .II, .I, .I] = quadIntegral 5 quadI_I_I_I_II :=
    (quad_cyc (by decide) (by ext i; fin_cases i <;> rfl)).trans he1
  have he3 : quadIntegral 5 ![.I, .II, .I, .I, .I] = quadIntegral 5 quadI_I_I_I_II :=
    (quad_cyc (by decide) (by ext i; fin_cases i <;> rfl)).trans he2
  have he4 : quadIntegral 5 ![.II, .I, .I, .I, .I] = quadIntegral 5 quadI_I_I_I_II :=
    (quad_cyc (by decide) (by ext i; fin_cases i <;> rfl)).trans he3
  rw [cCoeff_eq_sum_support (by decide) S hS]
  dsimp only [S]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton, he1, he2, he3, he4,
    show (![.I, .I, .I, .I, .I] : Fin 5 → Quadrant) = quadI_I_I_I_I from rfl,
    show (![.I, .I, .I, .I, .II] : Fin 5 → Quadrant) = quadI_I_I_I_II from rfl]
  ring

end Decompositions

/-! ### Section 4: Tao–Wu `I(...)` Comparison Identities -/

section TaoWuComparison

/-- Local `Fintype` instance on `Quadrant` for finite sums in `TaoWuComparison`. -/
local instance instFintypeQuadrantTW : Fintype Quadrant :=
  ⟨{.I, .II, .III, .IV}, fun q ↦ by cases q <;> simp⟩

/-- Tao–Wu indicator (`1` for quadrant `I` where `θ_i ∈ (0, π/2)`, `0` for `θ_i ∈ (π/2, 2π)`).
Note that for `(I, IV)`, `θ_1 ∈ I` (`1`) and `θ_2 ∈ IV` (`0`), matching `I(1, 0) = ∫(I, IV)` and
`I(1, 0, 0) = ∫(I, II, II) + ∫(I, II, III) + ∫(I, III, II) = ∫(I, II, II) + 2 ∫(I, II, III)`. -/
def Quadrant.taoWuBit : Quadrant → Fin 2
  | .I => 1
  | .II => 0
  | .III => 0
  | .IV => 0

/-- Tao and Wu's coarse-partition integral `I(b_1, ..., b_n)` summing `quadIntegral n qs` over all
quadrant tuples `qs` with `qs_i ∈ I` iff `b_i = 1`. -/
def taoWuI {n : ℕ} (bs : Fin n → Fin 2) : ℝ :=
  ∑ qs ∈ (Finset.univ : Finset (Fin n → Quadrant)).filter
    (fun qs ↦ ∀ i, (qs i).taoWuBit = bs i), quadIntegral n qs

private lemma taoWuI_eq_sum_support {n : ℕ} (hn : 1 ≤ n) (bs : Fin n → Fin 2)
    (S : Finset (Fin n → Quadrant))
    (hS_sub : ∀ qs ∈ S, ∀ i, (qs i).taoWuBit = bs i)
    (hS_cov : ∀ qs : Fin n → Quadrant,
      (∀ i, (qs i).taoWuBit = bs i) → isFeasibleSixths qs = true → qs ∈ S) :
    taoWuI bs = ∑ qs ∈ S, quadIntegral n qs := by
  rw [taoWuI]
  refine (Finset.sum_subset (fun qs hqs ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS_sub qs hqs⟩)
    fun qs hqs hnot ↦ ?_).symm
  apply quadIntegral_eq_zero_of_infeasible hn
  cases hf : isFeasibleSixths qs
  · rfl
  · exact absurd (hS_cov qs (Finset.mem_filter.mp hqs).2 hf) hnot

private lemma taoWuI_eq_single {n : ℕ} (hn : 1 ≤ n) (bs : Fin n → Fin 2)
    (qs₀ : Fin n → Quadrant) (hbit : ∀ i, (qs₀ i).taoWuBit = bs i)
    (huniq : ∀ qs : Fin n → Quadrant,
      (∀ i, (qs i).taoWuBit = bs i) → isFeasibleSixths qs = true → qs = qs₀) :
    taoWuI bs = quadIntegral n qs₀ := by
  rw [taoWuI_eq_sum_support hn bs {qs₀}
      (fun qs hqs ↦ by rw [Finset.mem_singleton.mp hqs]; exact hbit)
      (fun qs hb hf ↦ Finset.mem_singleton.mpr (huniq qs hb hf)), Finset.sum_singleton]

private lemma eq_I_of_taoWuBit_one {q : Quadrant} (h : q.taoWuBit = 1) : q = .I := by
  cases q <;> simp_all [Quadrant.taoWuBit]

private lemma eq_II_of_I_II_and_zero {q : Quadrant} (h12 : q = .I ∨ q = .II)
    (h0 : q.taoWuBit = 0) : q = .II := by
  rcases h12 with rfl | rfl
  · simp [Quadrant.taoWuBit] at h0
  · rfl

/-- `I(0, 0) = 2 ∫(II, III)` (`main.tex`, line 259). -/
theorem taoWuI_0_0_eq : taoWuI ![0, 0] = 2 * quadIntegral 2 quadII_III := by
  have hs2 : quadIntegral 2 ![.III, .II] = quadIntegral 2 quadII_III :=
    quad_cyc (by decide) (by ext i; fin_cases i <;> rfl)
  rw [taoWuI_eq_sum_support (by decide) ![0, 0]
    {![.II, .III], ![.III, .II]} (by decide) (by decide)]
  rw [Finset.sum_insert (by decide), Finset.sum_singleton, hs2,
    show (![.II, .III] : Fin 2 → Quadrant) = quadII_III from rfl]
  ring

/-- `I(1, 0) = ∫(I, IV)` (`main.tex`, line 262). -/
theorem taoWuI_1_0_eq : taoWuI ![1, 0] = quadIntegral 2 quadI_IV :=
  taoWuI_eq_single (by decide) ![1, 0] quadI_IV (by decide) (by decide)

/-- `I(0, 0, 0) = ∫(II, II, II)` (`main.tex`, line 266). -/
theorem taoWuI_0_0_0_eq : taoWuI ![0, 0, 0] = quadIntegral 3 quadII_II_II :=
  taoWuI_eq_single (by decide) ![0, 0, 0] quadII_II_II (by decide) (by decide)

/-- `I(1, 0, 0) = ∫(I, II, II) + 2 ∫(I, II, III)` (`main.tex`, lines 268–270). -/
theorem taoWuI_1_0_0_eq :
    taoWuI ![1, 0, 0] = quadIntegral 3 quadI_II_II + 2 * quadIntegral 3 quadI_II_III := by
  have hII_I_III : quadIntegral 3 ![.II, .I, .III] = quadIntegral 3 quadI_II_III :=
    quad_rev (by decide) (by ext i; fin_cases i <;> rfl)
  have hI_III_II : quadIntegral 3 ![.I, .III, .II] = quadIntegral 3 quadI_II_III :=
    (quad_cyc (by decide) (by ext i; fin_cases i <;> rfl)).trans hII_I_III
  rw [taoWuI_eq_sum_support (by decide) ![1, 0, 0]
    {![.I, .II, .II], ![.I, .II, .III], ![.I, .III, .II]} (by decide) (by decide)]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton, hI_III_II,
    show (![.I, .II, .II] : Fin 3 → Quadrant) = quadI_II_II from rfl,
    show (![.I, .II, .III] : Fin 3 → Quadrant) = quadI_II_III from rfl]
  ring

/-- `I(1, 1, 0) = ∫(I, I, III)` (`main.tex`, line 273). -/
theorem taoWuI_1_1_0_eq : taoWuI ![1, 1, 0] = quadIntegral 3 quadI_I_III :=
  taoWuI_eq_single (by decide) ![1, 1, 0] quadI_I_III (by decide) (by decide)

/-- `I(1, 0, 0, 0) = ∫(I, II, II, II)` (`main.tex`, line 277). -/
theorem taoWuI_1_0_0_0_eq :
    taoWuI ![1, 0, 0, 0] = quadIntegral 4 quadI_II_II_II :=
  taoWuI_eq_single (by decide) ![1, 0, 0, 0] quadI_II_II_II (by decide) fun qs hb hf ↦ by
    ext i; fin_cases i
    · exact eq_I_of_taoWuBit_one (hb 0)
    · exact eq_II_of_I_II_and_zero (feasible_four_only_I_II hf 1) (hb 1)
    · exact eq_II_of_I_II_and_zero (feasible_four_only_I_II hf 2) (hb 2)
    · exact eq_II_of_I_II_and_zero (feasible_four_only_I_II hf 3) (hb 3)

/-- `I(1, 1, 0, 0) = ∫(I, I, II, II)` (`main.tex`, line 280). -/
theorem taoWuI_1_1_0_0_eq : taoWuI ![1, 1, 0, 0] = quadIntegral 4 quadI_I_II_II :=
  taoWuI_eq_single (by decide) ![1, 1, 0, 0] quadI_I_II_II (by decide) fun qs hb hf ↦ by
    ext i; fin_cases i
    · exact eq_I_of_taoWuBit_one (hb 0)
    · exact eq_I_of_taoWuBit_one (hb 1)
    · exact eq_II_of_I_II_and_zero (feasible_four_only_I_II hf 2) (hb 2)
    · exact eq_II_of_I_II_and_zero (feasible_four_only_I_II hf 3) (hb 3)

/-- `I(1, 0, 1, 0) = ∫(I, II, I, II)` (`main.tex`, line 283). -/
theorem taoWuI_1_0_1_0_eq : taoWuI ![1, 0, 1, 0] = quadIntegral 4 quadI_II_I_II :=
  taoWuI_eq_single (by decide) ![1, 0, 1, 0] quadI_II_I_II (by decide) fun qs hb hf ↦ by
    ext i; fin_cases i
    · exact eq_I_of_taoWuBit_one (hb 0)
    · exact eq_II_of_I_II_and_zero (feasible_four_only_I_II hf 1) (hb 1)
    · exact eq_I_of_taoWuBit_one (hb 2)
    · exact eq_II_of_I_II_and_zero (feasible_four_only_I_II hf 3) (hb 3)

/-- `I(1, 1, 1, 0) = ∫(I, I, I, II)` (`main.tex`, line 286). -/
theorem taoWuI_1_1_1_0_eq : taoWuI ![1, 1, 1, 0] = quadIntegral 4 quadI_I_I_II :=
  taoWuI_eq_single (by decide) ![1, 1, 1, 0] quadI_I_I_II (by decide) fun qs hb hf ↦ by
    ext i; fin_cases i
    · exact eq_I_of_taoWuBit_one (hb 0)
    · exact eq_I_of_taoWuBit_one (hb 1)
    · exact eq_I_of_taoWuBit_one (hb 2)
    · exact eq_II_of_I_II_and_zero (feasible_four_only_I_II hf 3) (hb 3)

/-- `I(1, 1, 1, 1, 0) = ∫(I, I, I, I, II)` (`main.tex`, line 290). -/
theorem taoWuI_1_1_1_1_0_eq : taoWuI ![1, 1, 1, 1, 0] = quadIntegral 5 quadI_I_I_I_II :=
  taoWuI_eq_single (by decide) ![1, 1, 1, 1, 0] quadI_I_I_I_II (by decide) fun qs hb hf ↦ by
    ext i; fin_cases i
    · exact eq_I_of_taoWuBit_one (hb 0)
    · exact eq_I_of_taoWuBit_one (hb 1)
    · exact eq_I_of_taoWuBit_one (hb 2)
    · exact eq_I_of_taoWuBit_one (hb 3)
    · exact eq_II_of_I_II_and_zero (feasible_five_only_I_II hf 4) (hb 4)

/-- `I(1, 1, 1, 1, 1) = ∫(I, I, I, I, I)` (`main.tex`, line 293). -/
theorem taoWuI_1_1_1_1_1_eq : taoWuI ![1, 1, 1, 1, 1] = quadIntegral 5 quadI_I_I_I_I :=
  taoWuI_eq_single (by decide) ![1, 1, 1, 1, 1] quadI_I_I_I_I (by decide) fun qs hb _ ↦ by
    ext i; fin_cases i <;> exact eq_I_of_taoWuBit_one (hb _)

end TaoWuComparison

end

end Papers.arxiv_2409_06068
