module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Vasin, "Characterization of weakly
   porous sets via dyadic coverings", arXiv:2407.03675v1, https://arxiv.org/abs/2407.03675.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_03675.DyadicCube
public import Papers.arxiv_2407_03675.SummationAndEntropy
public import Papers.arxiv_2407_03675.WeakPorosity
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# BLO Characterization of Weakly Porous Sets

This module formalizes Proposition 5 (`p_blo`) from `main.tex`
(`arXiv:2407.03675v1`), establishing the equivalence between dyadic weak porosity (`IsWeaklyPorous`)
and membership of $\log_2(1/\mathrm{dist}(\cdot, E))$ in the space $\mathrm{BLO}(\mathbb{R}^d)$
(`MemBLOLogInvDist`), proved under standard Lean axioms.

## Main declarations

- `MemBLOLogInvDist`, `memBLOLogInvDist_def`, `memBLOLogInvDist_iff`: predicate asserting that
  $E$ is nonempty with $|\overline{E}| = 0$ (guarding Lean's totalized `infDist · ∅ = 0` and
  `Real.logb 2 (1 / 0) = 0`) and that $\log_2(1/\mathrm{dist}(x, E))$ is locally integrable and
  satisfies the uniform bounded lower oscillation bound on all cubes $R \subset \mathbb{R}^d$.
- `IsWeaklyPorous.memBLOLogInvDist`: weak porosity implies `MemBLOLogInvDist` (proved via a
  clamped-cube intermediate value construction and Vitali covering decay of sublevel sets).
- `MemBLOLogInvDist.isWeaklyPorous`: `MemBLOLogInvDist` implies weak porosity (proved via
  Markov's inequality and the essential-infimum estimate from `SummationAndEntropy`).
- `memBLOLogInvDist_iff_isWeaklyPorous`: Proposition 5 equivalence.

## Source correspondence

- `main.tex` (`arXiv:2407.03675v1`, Section 1.3:
  Proposition 5 / `\label{p_blo}`).

## Formalization notes

None for Proposition 5 itself (the nonempty and null-closure conditions in `MemBLOLogInvDist`
guard Lean's real totalization `Real.logb 2 (1 / 0) = 0` and `Metric.infDist x ∅ = 0` rather than
altering the mathematical statement, since in extended arithmetic $\log_2(1 / 0) = +\infty$ forces
$|\overline{E}| = 0$ for locally integrable functions).
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace Papers.arxiv_2407_03675

section Definition

variable {d : ℕ} [NeZero d]

/-- Predicate expressing that $\log_2(1 / \mathrm{dist}(x, E))$ belongs to
$\mathrm{BLO}(\mathbb{R}^d)$: $E$ is nonempty with $|\overline{E}| = 0$, and there exists a
constant $C \in \mathbb{R}$ such that on every cube $R \subset \mathbb{R}^d$,
$\log_2(1/\mathrm{dist}(\cdot, E))$ is integrable over $R$ and
$$\fint_R \log_2 \frac{1}{\mathrm{dist}(x, E)}\,dx \le
\mathrm{essinf}_R \log_2 \frac{1}{\mathrm{dist}(x, E)} + C.$$ -/
def MemBLOLogInvDist (E : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  E.Nonempty ∧ volume (closure E) = 0 ∧
    ∃ C : ℝ, ∀ R : Cube d,
      IntegrableOn (fun x ↦ Real.logb 2 (1 / Metric.infDist x E))
        (R : Set (EuclideanSpace ℝ (Fin d))) volume ∧
      (⨍ x in (R : Set (EuclideanSpace ℝ (Fin d))),
        Real.logb 2 (1 / Metric.infDist x E)) ≤
        essInf (fun x ↦ Real.logb 2 (1 / Metric.infDist x E))
          (volume.restrict (R : Set (EuclideanSpace ℝ (Fin d)))) + C

lemma memBLOLogInvDist_def (E : Set (EuclideanSpace ℝ (Fin d))) :
    MemBLOLogInvDist E =
      (E.Nonempty ∧ volume (closure E) = 0 ∧
        ∃ C : ℝ, ∀ R : Cube d,
          IntegrableOn (fun x ↦ Real.logb 2 (1 / Metric.infDist x E))
            (R : Set (EuclideanSpace ℝ (Fin d))) volume ∧
          (⨍ x in (R : Set (EuclideanSpace ℝ (Fin d))),
            Real.logb 2 (1 / Metric.infDist x E)) ≤
            essInf (fun x ↦ Real.logb 2 (1 / Metric.infDist x E))
              (volume.restrict (R : Set (EuclideanSpace ℝ (Fin d)))) + C) :=
  rfl

@[simp, grind =]
lemma memBLOLogInvDist_iff {E : Set (EuclideanSpace ℝ (Fin d))} :
    MemBLOLogInvDist E ↔
      E.Nonempty ∧ volume (closure E) = 0 ∧
        ∃ C : ℝ, ∀ R : Cube d,
          IntegrableOn (fun x ↦ Real.logb 2 (1 / Metric.infDist x E))
            (R : Set (EuclideanSpace ℝ (Fin d))) volume ∧
          (⨍ x in (R : Set (EuclideanSpace ℝ (Fin d))),
            Real.logb 2 (1 / Metric.infDist x E)) ≤
            essInf (fun x ↦ Real.logb 2 (1 / Metric.infDist x E))
              (volume.restrict (R : Set (EuclideanSpace ℝ (Fin d)))) + C :=
  Iff.rfl

end Definition

section Helpers

variable {d : ℕ} [NeZero d]

private lemma two_sqrt_pos : (0 : ℝ) < 2 * √(d : ℝ) := by
  have hd : (0 : ℝ) < √(d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
  positivity

private lemma sqrt_ge_one : (1 : ℝ) ≤ √(d : ℝ) := by
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos d)
  simpa using Real.sqrt_le_sqrt hd

private lemma two_sqrt_gt_one : (1 : ℝ) < 2 * √(d : ℝ) := by
  linarith [sqrt_ge_one (d := d)]

omit [NeZero d] in
private lemma infDist_pos_of_notMem_closure {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE_ne : E.Nonempty) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ closure E) :
    0 < Metric.infDist x E := by
  simpa [Metric.infDist_closure] using (isClosed_closure.notMem_iff_infDist_pos hE_ne.closure).mp hx

omit [NeZero d] in
private lemma measurable_logb_div_infDist (c : ℝ) (s : Set (EuclideanSpace ℝ (Fin d))) :
    Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ Real.logb 2 (c / Metric.infDist x s) :=
  (Real.measurable_log.comp (measurable_const.div
    (Metric.continuous_infDist_pt s).measurable)).div_const (Real.log 2)

private lemma infDist_lt_two_sqrt_mul_side_maximalFree {R Q' : Cube d}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hQ' : Q' ∈ R.maximalFree E)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (Q' : Set (EuclideanSpace ℝ (Fin d)))) :
    Metric.infDist x E < 2 * √(d : ℝ) * Q'.side := by
  obtain ⟨y, hy_par, hyE⟩ := hQ'.2.2.2
  have hdist := (R.dyadicParent Q').dist_lt_of_mem (R.subset_dyadicParent hQ'.1 hx) hy_par
  rw [R.dyadicParent_side hQ'.1 hQ'.2.1] at hdist
  exact (Metric.infDist_le_dist_of_mem hyE).trans_lt
    ((by ring : √(d : ℝ) * (2 * Q'.side) = 2 * √(d : ℝ) * Q'.side) ▸ hdist)

private lemma largestFree_lower_bound_on_sdiff (R : Cube d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hRE : ((R : Set (EuclideanSpace ℝ (Fin d))) ∩ E).Nonempty)
    {M : Cube d} (hM : R.IsLargestFreeCube E M)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (R : Set (EuclideanSpace ℝ (Fin d))) \ closure E) :
    Real.logb 2 (1 / M.side) - Real.logb 2 (2 * √(d : ℝ)) ≤
      Real.logb 2 (1 / Metric.infDist x E) := by
  obtain ⟨Q', hQ'F, hxQ'⟩ := mem_iUnion₂.mp (R.sdiff_closure_subset_iUnion_maximalFree hRE hx)
  have h2s : (0 : ℝ) < 2 * √(d : ℝ) := two_sqrt_pos
  have hMpos : 0 < M.side := M.side_pos
  have hlog := Real.logb_le_logb_of_le one_lt_two
    (one_div_pos.mpr (mul_pos h2s hMpos))
    (one_div_le_one_div_of_le
      (infDist_pos_of_notMem_closure ⟨hRE.choose, hRE.choose_spec.2⟩ hx.2)
      ((infDist_lt_two_sqrt_mul_side_maximalFree hQ'F hxQ').le.trans
        (mul_le_mul_of_nonneg_left (R.maximalFree_subset_largestFree_side hM hQ'F) h2s.le)))
  rwa [show Real.logb 2 (1 / (2 * √(d : ℝ) * M.side)) =
      Real.logb 2 (1 / M.side) - Real.logb 2 (2 * √(d : ℝ)) from by
    rw [Real.logb_div one_ne_zero (mul_pos h2s hMpos).ne',
      Real.logb_div one_ne_zero hMpos.ne',
      Real.logb_mul h2s.ne' hMpos.ne', Real.logb_one]
    ring] at hlog

private lemma closure_cube_eq (Q : Cube d) :
    closure (Q : Set (EuclideanSpace ℝ (Fin d))) =
      {z | ∀ i : Fin d, Q.origin i ≤ z i ∧ z i ≤ Q.origin i + Q.side} := by
  let B : Set (EuclideanSpace ℝ (Fin d)) :=
    {z | ∀ i : Fin d, Q.origin i ≤ z i ∧ z i ≤ Q.origin i + Q.side}
  have hB_eq : B = ⋂ i : Fin d, {z | z i ∈ Icc (Q.origin i) (Q.origin i + Q.side)} := by
    ext z
    simp [B, mem_Icc]
  have hB_closed : IsClosed B := by
    rw [hB_eq]
    exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)
  refine le_antisymm (closure_minimal (fun z hz i ↦ ⟨(Cube.mem_coe_iff.mp hz i).1,
      (Cube.mem_coe_iff.mp hz i).2.le⟩) hB_closed) fun z hz ↦ ?_
  refine mem_closure_iff_seq_limit.mpr ⟨fun n : ℕ ↦ WithLp.toLp 2 fun i ↦
      if z i = Q.origin i + Q.side then Q.origin i + Q.side - Q.side / ((n : ℝ) + 2) else z i,
      fun n i ↦ ?_, ?_⟩
  · have hzi := hz i
    have hs := Q.side_pos
    simp only
    split_ifs with heq
    · have hle : Q.side / ((n : ℝ) + 2) ≤ Q.side / 2 :=
        div_le_div_of_nonneg_left hs.le zero_lt_two (by linarith)
      have hpos : 0 < Q.side / ((n : ℝ) + 2) := by positivity
      exact ⟨by linarith, by linarith⟩
    · exact ⟨hzi.1, lt_of_le_of_ne hzi.2 heq⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm : ∀ n : ℕ, ‖(WithLp.toLp 2 fun i : Fin d ↦
        if z i = Q.origin i + Q.side then Q.origin i + Q.side - Q.side / ((n : ℝ) + 2) else z i) -
        z‖ ≤ √(d : ℝ) * (Q.side / ((n : ℝ) + 2)) := by
      intro n
      rw [← dist_eq_norm, EuclideanSpace.dist_eq]
      have hsq : ∑ i : Fin d, dist (if z i = Q.origin i + Q.side
          then Q.origin i + Q.side - Q.side / ((n : ℝ) + 2) else z i) (z i) ^ 2 ≤
          (d : ℝ) * (Q.side / ((n : ℝ) + 2)) ^ 2 := by
        calc ∑ i : Fin d, dist (if z i = Q.origin i + Q.side
              then Q.origin i + Q.side - Q.side / ((n : ℝ) + 2) else z i) (z i) ^ 2
          _ ≤ ∑ _i : Fin d, (Q.side / ((n : ℝ) + 2)) ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              split_ifs with heq
              · rw [Real.dist_eq, heq]
                have hid : Q.origin i + Q.side - Q.side / ((n : ℝ) + 2) - (Q.origin i + Q.side) =
                    -(Q.side / ((n : ℝ) + 2)) := by ring
                rw [hid, abs_neg, abs_of_nonneg (by have := Q.side_pos; positivity)]
              · simp [sq_nonneg]
          _ = (d : ℝ) * (Q.side / ((n : ℝ) + 2)) ^ 2 := by simp
      calc √(∑ i : Fin d, _) ≤ √((d : ℝ) * (Q.side / ((n : ℝ) + 2)) ^ 2) :=
            Real.sqrt_le_sqrt hsq
        _ = √(d : ℝ) * (Q.side / ((n : ℝ) + 2)) := by
            rw [Real.sqrt_mul (Nat.cast_nonneg d),
              Real.sqrt_sq (by have := Q.side_pos; positivity)]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hnorm ?_
    have hzero : Tendsto (fun n : ℕ ↦ √(d : ℝ) * (Q.side / ((n : ℝ) + 2)))
        atTop (𝓝 (√(d : ℝ) * 0)) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    simpa using hzero

private lemma dist_le_of_mem_closure_cube {Q : Cube d} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closure (Q : Set (EuclideanSpace ℝ (Fin d))))
    (hy : y ∈ closure (Q : Set (EuclideanSpace ℝ (Fin d)))) :
    dist x y ≤ √(d : ℝ) * Q.side := by
  rw [closure_cube_eq] at hx hy
  rw [EuclideanSpace.dist_eq]
  have hsq : ∑ i : Fin d, dist (x i) (y i) ^ 2 ≤ (d : ℝ) * Q.side ^ 2 := by
    calc ∑ i : Fin d, dist (x i) (y i) ^ 2
      _ ≤ ∑ _i : Fin d, Q.side ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.dist_eq, sq_le_sq, abs_abs, abs_of_pos Q.side_pos, abs_le]
          have hxi := hx i; have hyi := hy i
          exact ⟨by linarith, by linarith⟩
      _ = (d : ℝ) * Q.side ^ 2 := by simp
  calc √(∑ i : Fin d, dist (x i) (y i) ^ 2) ≤ √((d : ℝ) * Q.side ^ 2) := Real.sqrt_le_sqrt hsq
    _ = √(d : ℝ) * Q.side := by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq Q.side_pos.le]

omit [NeZero d] in
private lemma volume_closedBall_pi {y : Fin d → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall y r) = ENNReal.ofReal ((2 * r) ^ d) := by
  have heq : Metric.closedBall y r = Set.univ.pi fun i ↦ Icc (y i - r) (y i + r) := by
    ext z
    simp only [Metric.mem_closedBall, dist_pi_le_iff hr, Set.mem_univ_pi, mem_Icc, Real.dist_eq,
      abs_le]
    exact forall_congr' fun i ↦ ⟨fun h ↦ ⟨by linarith, by linarith⟩,
      fun h ↦ ⟨by linarith, by linarith⟩⟩
  rw [heq, volume_pi, Measure.pi_pi]
  simp only [Real.volume_Icc, add_sub_sub_cancel, ← two_mul, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← ENNReal.ofReal_pow (mul_nonneg zero_le_two hr)]

private lemma preimage_closedBall_eq_closure_cube (Q : Cube d) :
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
        Metric.closedBall (fun i ↦ Q.origin i + Q.side / 2) (Q.side / 2) =
      closure (Q : Set (EuclideanSpace ℝ (Fin d))) := by
  ext z
  rw [closure_cube_eq]
  simp only [mem_preimage, Metric.mem_closedBall, dist_pi_le_iff (half_pos Q.side_pos).le,
    Real.dist_eq, abs_le, mem_ofPred_eq]
  change (∀ i : Fin d, -(Q.side / 2) ≤ z i - (Q.origin i + Q.side / 2) ∧
      z i - (Q.origin i + Q.side / 2) ≤ Q.side / 2) ↔
    ∀ i : Fin d, Q.origin i ≤ z i ∧ z i ≤ Q.origin i + Q.side
  exact forall_congr' fun i ↦ ⟨fun h ↦ ⟨by linarith, by linarith⟩,
    fun h ↦ ⟨by linarith, by linarith⟩⟩

end Helpers

section ForwardDirection

variable {d : ℕ} [NeZero d]

private def ESub (R : Cube d) (E : Set (EuclideanSpace ℝ (Fin d))) (s : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {z ∈ (R : Set (EuclideanSpace ℝ (Fin d))) | Metric.infDist z E < s}

private lemma measurableSet_eSub (R : Cube d) (E : Set (EuclideanSpace ℝ (Fin d))) (s : ℝ) :
    MeasurableSet (ESub R E s) :=
  R.measurableSet.inter
    (measurableSet_lt (Metric.continuous_infDist_pt E).measurable measurable_const)

private lemma eSub_subset_cube (R : Cube d) (E : Set (EuclideanSpace ℝ (Fin d))) (s : ℝ) :
    ESub R E s ⊆ (R : Set (EuclideanSpace ℝ (Fin d))) := fun _ h ↦ h.1

private lemma eSub_mono {R : Cube d} {E : Set (EuclideanSpace ℝ (Fin d))} {s₁ s₂ : ℝ}
    (h : s₁ ≤ s₂) : ESub R E s₁ ⊆ ESub R E s₂ := fun _ hz ↦ ⟨hz.1, hz.2.trans_le h⟩

private noncomputable def clampCube (R : Cube d) (x : EuclideanSpace ℝ (Fin d))
    (L : ℝ) (hL : 0 < L) : Cube d where
  origin i := max (R.origin i) (min (x i - L / 2) (R.origin i + R.side - L))
  side := L
  side_pos := hL

private lemma clampCube_subset {R : Cube d} {x : EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hL : 0 < L) (hLR : L ≤ R.side) :
    (clampCube R x L hL : Set (EuclideanSpace ℝ (Fin d))) ⊆
      (R : Set (EuclideanSpace ℝ (Fin d))) := by
  intro y hy i
  have hyi := Cube.mem_coe_iff.mp hy i
  dsimp [clampCube] at hyi
  have hlo : R.origin i ≤ max (R.origin i) (min (x i - L / 2) (R.origin i + R.side - L)) :=
    le_max_left _ _
  have hhi : max (R.origin i) (min (x i - L / 2) (R.origin i + R.side - L)) + L ≤
      R.origin i + R.side := by
    rcases max_cases (R.origin i) (min (x i - L / 2) (R.origin i + R.side - L)) with
      ⟨hmax, _⟩ | ⟨hmax, _⟩
    · linarith
    · linarith [min_le_right (x i - L / 2) (R.origin i + R.side - L)]
  exact ⟨hlo.trans hyi.1, hyi.2.trans_le hhi⟩

private lemma mem_clampCube {R : Cube d} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ (R : Set (EuclideanSpace ℝ (Fin d)))) {L : ℝ} (hL : 0 < L) :
    x ∈ (clampCube R x L hL : Set (EuclideanSpace ℝ (Fin d))) := by
  intro i
  have hxi := Cube.mem_coe_iff.mp hx i
  dsimp [clampCube]
  constructor
  · exact max_le hxi.1 ((min_le_left _ _).trans (by linarith))
  · have hmin : x i < min (x i - L / 2) (R.origin i + R.side - L) + L := by
      rcases min_cases (x i - L / 2) (R.origin i + R.side - L) with ⟨h, _⟩ | ⟨h, _⟩ <;>
        [linarith; linarith [hxi.2]]
    linarith [le_max_right (R.origin i) (min (x i - L / 2) (R.origin i + R.side - L))]

omit [NeZero d] in
private lemma clampCube_side_eq {R : Cube d} (x : EuclideanSpace ℝ (Fin d)) :
    clampCube R x R.side R.side_pos = R := by
  ext i
  · dsimp [clampCube]
    rw [add_sub_cancel_right]
    exact max_eq_left ((min_le_right _ _))
  · rfl

omit [NeZero d] in
private lemma clampCube_origin_dist_le {R : Cube d} (x : EuclideanSpace ℝ (Fin d))
    {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (i : Fin d) :
    |(clampCube R x L₁ hL₁).origin i - (clampCube R x L₂ hL₂).origin i| ≤ |L₁ - L₂| := by
  dsimp [clampCube]
  have hmin_le : ∀ {a b : ℝ},
      min (x i - a / 2) (R.origin i + R.side - a) -
        min (x i - b / 2) (R.origin i + R.side - b) ≤ |a - b| := fun {a b} ↦ by
    rcases le_total (x i - b / 2) (R.origin i + R.side - b) with h | h
    · rw [min_eq_left h]
      have h1 : (x i - a / 2) - (x i - b / 2) ≤ |a - b| := by
        linarith [neg_le_abs (a - b), abs_nonneg (a - b)]
      linarith [min_le_left (x i - a / 2) (R.origin i + R.side - a)]
    · rw [min_eq_right h]
      have h1 : (R.origin i + R.side - a) - (R.origin i + R.side - b) ≤ |a - b| := by
        linarith [neg_le_abs (a - b)]
      linarith [min_le_right (x i - a / 2) (R.origin i + R.side - a)]
  have hmin : |min (x i - L₁ / 2) (R.origin i + R.side - L₁) -
      min (x i - L₂ / 2) (R.origin i + R.side - L₂)| ≤ |L₁ - L₂| :=
    abs_sub_le_iff.mpr ⟨hmin_le, by rw [abs_sub_comm L₁ L₂]; exact hmin_le⟩
  rcases abs_sub_le_iff.mp hmin with ⟨hm1, hm2⟩
  have hmax1 : ∀ u v M : ℝ, 0 ≤ M → u - v ≤ M →
      max (R.origin i) u - max (R.origin i) v ≤ M := fun u v M hM huv ↦ by
    rcases le_total (R.origin i) u with h1 | h1
    · rw [max_eq_right h1]; linarith [le_max_right (R.origin i) v]
    · rw [max_eq_left h1]; linarith [le_max_left (R.origin i) v]
  refine abs_sub_le_iff.mpr ⟨hmax1 _ _ _ (abs_nonneg _) hm1, ?_⟩
  rw [abs_sub_comm L₁ L₂]
  exact hmax1 _ _ _ (abs_nonneg _) (by rw [abs_sub_comm]; exact hm2)

private noncomputable def maxInfDistOnClosure (Q : Cube d)
    (E : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sSup ((fun z ↦ Metric.infDist z E) '' closure (Q : Set (EuclideanSpace ℝ (Fin d))))

private lemma exists_max_infDist_closure (Q : Cube d) (E : Set (EuclideanSpace ℝ (Fin d))) :
    ∃ z₀ ∈ closure (Q : Set (EuclideanSpace ℝ (Fin d))),
      maxInfDistOnClosure Q E = Metric.infDist z₀ E ∧
        ∀ z ∈ closure (Q : Set (EuclideanSpace ℝ (Fin d))),
          Metric.infDist z E ≤ maxInfDistOnClosure Q E := by
  have hcomp : IsCompact (closure (Q : Set (EuclideanSpace ℝ (Fin d)))) :=
    Q.isBounded.isCompact_closure
  have hne : (closure (Q : Set (EuclideanSpace ℝ (Fin d)))).Nonempty := Q.nonempty.closure
  obtain ⟨z₀, hz₀, hz₀max⟩ :=
    hcomp.exists_isMaxOn hne (Metric.continuous_infDist_pt E).continuousOn
  have hbdd : BddAbove
      ((fun z ↦ Metric.infDist z E) '' closure (Q : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨Metric.infDist z₀ E, fun _ ⟨_, hz, h⟩ ↦ h ▸ hz₀max hz⟩
  have hle : ∀ z ∈ closure (Q : Set (EuclideanSpace ℝ (Fin d))),
      Metric.infDist z E ≤ maxInfDistOnClosure Q E := fun z hz ↦
    le_csSup hbdd (mem_image_of_mem _ hz)
  have heq : maxInfDistOnClosure Q E = Metric.infDist z₀ E :=
    le_antisymm (csSup_le (hne.image _) fun _ ⟨_, hz, h⟩ ↦ h ▸ hz₀max hz) (hle z₀ hz₀)
  exact ⟨z₀, hz₀, heq, hle⟩

private lemma continuousOn_maxInfDist_clampCube (R : Cube d) (x : EuclideanSpace ℝ (Fin d))
    (E : Set (EuclideanSpace ℝ (Fin d))) {L₀ : ℝ} (hL₀ : 0 < L₀) :
    ContinuousOn (fun L : ℝ ↦ if hL : 0 < L then maxInfDistOnClosure (clampCube R x L hL) E else 0)
      (Icc L₀ R.side) := by
  let f : ℝ → ℝ := fun L ↦ if hL : 0 < L then maxInfDistOnClosure (clampCube R x L hL) E else 0
  have hlip : ∀ L₁ ∈ Icc L₀ R.side, ∀ L₂ ∈ Icc L₀ R.side,
      |f L₁ - f L₂| ≤ 2 * √(d : ℝ) * |L₁ - L₂| := by
    intro L₁ hL₁ L₂ hL₂
    have h1 : 0 < L₁ := hL₀.trans_le hL₁.1
    have h2 : 0 < L₂ := hL₀.trans_le hL₂.1
    have hone : ∀ {a b : ℝ}, a ∈ Icc L₀ R.side → b ∈ Icc L₀ R.side →
        f a - f b ≤ 2 * √(d : ℝ) * |a - b| := by
      intro a b ha hb
      have ha_pos : 0 < a := hL₀.trans_le ha.1
      have hb_pos : 0 < b := hL₀.trans_le hb.1
      simp only [f, ha_pos, hb_pos, ↓reduceDIte]
      let Qa := clampCube R x a ha_pos
      let Qb := clampCube R x b hb_pos
      obtain ⟨z₁, hz₁cl, hz₁eq, _⟩ := exists_max_infDist_closure Qa E
      obtain ⟨_, _, _, hz₂max⟩ := exists_max_infDist_closure Qb E
      let z₂ : EuclideanSpace ℝ (Fin d) :=
        WithLp.toLp 2 fun i ↦ max (Qb.origin i) (min (z₁ i) (Qb.origin i + b))
      have hz₂cl : z₂ ∈ closure (Qb : Set (EuclideanSpace ℝ (Fin d))) := by
        rw [closure_cube_eq]
        intro i
        have hQb : Qb.side = b := rfl
        rw [hQb]
        dsimp [z₂]
        exact ⟨le_max_left _ _, max_le (by linarith [hb_pos]) (min_le_right _ _)⟩
      have hdist : dist z₁ z₂ ≤ 2 * √(d : ℝ) * |a - b| := by
        rw [EuclideanSpace.dist_eq]
        have hz₁cl' := hz₁cl
        rw [closure_cube_eq] at hz₁cl'
        have hz₁b : ∀ i : Fin d, Qa.origin i ≤ z₁ i ∧ z₁ i ≤ Qa.origin i + a := fun i ↦ by
          have hQa : Qa.side = a := rfl
          simpa [hQa] using hz₁cl' i
        have hcoord : ∀ i : Fin d, dist (z₁ i) (z₂ i) ≤ 2 * |a - b| := fun i ↦ by
          have ho := abs_le.mp (clampCube_origin_dist_le (R := R) x ha_pos hb_pos i)
          have ho₁ := ho.1
          have ho₂ := ho.2
          have hzi := hz₁b i
          dsimp [Qa] at ho₁ ho₂ hzi
          change |z₁ i - max ((clampCube R x b hb_pos).origin i)
              (min (z₁ i) ((clampCube R x b hb_pos).origin i + b))| ≤ 2 * |a - b|
          set o₁ := (clampCube R x a ha_pos).origin i
          set o₂ := (clampCube R x b hb_pos).origin i
          rcases le_total (z₁ i) o₂ with hlt | hge
          · have hmin : min (z₁ i) (o₂ + b) = z₁ i :=
              min_eq_left (hlt.trans (by linarith [hb_pos]))
            have hmax : max o₂ (min (z₁ i) (o₂ + b)) = o₂ := by
              rw [hmin]; exact max_eq_left hlt
            rw [hmax, abs_of_nonpos (by linarith)]
            linarith [abs_nonneg (a - b)]
          · rcases le_total (z₁ i) (o₂ + b) with hle | hgt
            · have hmin : min (z₁ i) (o₂ + b) = z₁ i := min_eq_left hle
              have hmax : max o₂ (min (z₁ i) (o₂ + b)) = z₁ i := by
                rw [hmin]; exact max_eq_right hge
              rw [hmax, sub_self, abs_zero]
              positivity
            · have hmin : min (z₁ i) (o₂ + b) = o₂ + b := min_eq_right hgt
              have hmax : max o₂ (min (z₁ i) (o₂ + b)) = o₂ + b := by
                rw [hmin]; exact max_eq_right (by linarith [hb_pos])
              rw [hmax, abs_of_nonneg (by linarith)]
              rcases le_total a b with hab | hba
              · rw [abs_of_nonpos (by linarith)] at ho₂ ⊢; linarith
              · rw [abs_of_nonneg (by linarith)] at ho₂ ⊢; linarith
        have hsq : ∑ i : Fin d, dist (z₁ i) (z₂ i) ^ 2 ≤ (d : ℝ) * (2 * |a - b|) ^ 2 := by
          calc ∑ i : Fin d, dist (z₁ i) (z₂ i) ^ 2
            _ ≤ ∑ _i : Fin d, (2 * |a - b|) ^ 2 := Finset.sum_le_sum fun i _ ↦
                sq_le_sq' (by linarith [dist_nonneg (x := z₁ i) (y := z₂ i), hcoord i]) (hcoord i)
            _ = (d : ℝ) * (2 * |a - b|) ^ 2 := by simp
        calc √(∑ i : Fin d, dist (z₁ i) (z₂ i) ^ 2)
          _ ≤ √((d : ℝ) * (2 * |a - b|) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = 2 * √(d : ℝ) * |a - b| := by
              rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by positivity)]
              ring
      have hlip_inf : Metric.infDist z₁ E - Metric.infDist z₂ E ≤ dist z₁ z₂ :=
        (abs_le.mp (by
          simpa [Real.dist_eq] using (Metric.lipschitz_infDist_pt E).dist_le_mul z₁ z₂)).2
      linarith [hz₂max z₂ hz₂cl]
    have h21 := hone hL₂ hL₁
    rw [abs_sub_comm] at h21
    exact abs_le.mpr ⟨by linarith, hone hL₁ hL₂⟩
  rw [Metric.continuousOn_iff]
  intro L hL ε hε
  have h2s : (0 : ℝ) < 2 * √(d : ℝ) := two_sqrt_pos
  refine ⟨ε / (2 * √(d : ℝ)), div_pos hε h2s, fun L' hL' hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  calc |f L' - f L| ≤ 2 * √(d : ℝ) * |L' - L| := hlip L' hL' L hL
    _ < 2 * √(d : ℝ) * (ε / (2 * √(d : ℝ))) := mul_lt_mul_of_pos_left hdist h2s
    _ = ε := mul_div_cancel₀ ε h2s.ne'

private noncomputable def midHalfCube (Q : Cube d) : Cube d where
  origin i := Q.origin i + Q.side / 4
  side := Q.side / 2
  side_pos := half_pos Q.side_pos

private lemma midHalfCube_subset (Q : Cube d) :
    (midHalfCube Q : Set (EuclideanSpace ℝ (Fin d))) ⊆ (Q : Set (EuclideanSpace ℝ (Fin d))) := by
  intro x hx i
  have hxi := Cube.mem_coe_iff.mp hx i
  dsimp [midHalfCube] at hxi
  have hs := Q.side_pos
  exact ⟨by linarith, by linarith⟩

private lemma ball_subset_cube_of_mem_midHalfCube {Q : Cube d} {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ (midHalfCube Q : Set (EuclideanSpace ℝ (Fin d)))) :
    Metric.ball z (Q.side / 4) ⊆ (Q : Set (EuclideanSpace ℝ (Fin d))) := by
  intro y hy i
  have hzi := Cube.mem_coe_iff.mp hz i
  dsimp [midHalfCube] at hzi
  have hdist : |y i - z i| < Q.side / 4 := (show |y i - z i| ≤ dist y z by
    rw [dist_eq_norm]
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - z) i).trans_lt (Metric.mem_ball.mp hy)
  rw [abs_sub_lt_iff] at hdist
  exact ⟨by linarith, by linarith⟩

omit [NeZero d] in
private lemma midHalfCube_vol (Q : Cube d) :
    (midHalfCube Q).vol = Q.vol / (2 : ℝ) ^ d := by
  change (Q.side / 2) ^ d = Q.side ^ d / (2 : ℝ) ^ d
  rw [div_pow]

private lemma exists_goodCube_around_point (R : Cube d) {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : E.Nonempty) {c δ : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hpor : ∀ Q : Cube d, ∃ F : Finset (Cube d),
      (∀ P ∈ F, P ∈ Q.dyadicDecomp ∧ Disjoint (P : Set (EuclideanSpace ℝ (Fin d))) E) ∧
      (F : Set (Cube d)).PairwiseDisjoint (fun P : Cube d ↦ (P : Set (EuclideanSpace ℝ (Fin d)))) ∧
      ∃ M : Cube d, Q.IsLargestFreeCube E M ∧
        (∀ P ∈ F, δ * M.vol ≤ P.vol) ∧ c * Q.vol ≤ ∑ P ∈ F, P.vol)
    {t : ℝ} (ht : 0 < t) (htD : 3 * t ≤ maxInfDistOnClosure R E)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ ESub R E t) :
    ∃ Qx : Cube d,
      (Qx : Set (EuclideanSpace ℝ (Fin d))) ⊆ ESub R E (3 * t) ∧
      x ∈ (Qx : Set (EuclideanSpace ℝ (Fin d))) ∧
      Qx.side ≤ R.side ∧
      ENNReal.ofReal (c / (2 : ℝ) ^ d) * volume (Qx : Set (EuclideanSpace ℝ (Fin d))) ≤
        volume ((Qx : Set (EuclideanSpace ℝ (Fin d))) \
          ESub R E ((δ ^ ((1 : ℝ) / d) / (64 * d)) * t)) := by
  have hd_pos : (0 : ℝ) < √(d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
  have hd_ge1 : (1 : ℝ) ≤ √(d : ℝ) := sqrt_ge_one
  have hdn_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  let L₀ : ℝ := t / (2 * √(d : ℝ))
  have hL₀_pos : 0 < L₀ := by positivity
  have hL₀_lt_R : L₀ < R.side := by
    by_contra hle
    push Not at hle
    have hRs : √(d : ℝ) * R.side ≤ t / 2 := by
      calc √(d : ℝ) * R.side ≤ √(d : ℝ) * (t / (2 * √(d : ℝ))) :=
            mul_le_mul_of_nonneg_left hle hd_pos.le
        _ = t / 2 := by field_simp [hd_pos.ne']
    obtain ⟨z_max, hz_max, hz_eq, _⟩ := exists_max_infDist_closure R E
    have hdist : dist z_max x ≤ √(d : ℝ) * R.side :=
      dist_le_of_mem_closure_cube hz_max (subset_closure hx.1)
    have hinf_le : Metric.infDist z_max E ≤ Metric.infDist x E + dist z_max x :=
      Metric.infDist_le_infDist_add_dist
    have hD_lt : maxInfDistOnClosure R E < (3 / 2 : ℝ) * t := by
      rw [hz_eq]
      linarith [hx.2]
    linarith
  let φ : ℝ → ℝ := fun L ↦ if hL : 0 < L then maxInfDistOnClosure (clampCube R x L hL) E else 0
  have hφ_cont : ContinuousOn φ (Icc L₀ R.side) := continuousOn_maxInfDist_clampCube R x E hL₀_pos
  have hφ_L₀ : φ L₀ < 2 * t := by
    simp only [φ, hL₀_pos, ↓reduceDIte]
    let Q₀ := clampCube R x L₀ hL₀_pos
    obtain ⟨z₀, hz₀cl, hz₀eq, _⟩ := exists_max_infDist_closure Q₀ E
    have hxcl : x ∈ closure (Q₀ : Set (EuclideanSpace ℝ (Fin d))) :=
      subset_closure (mem_clampCube hx.1 hL₀_pos)
    have hdist : dist z₀ x ≤ √(d : ℝ) * Q₀.side := dist_le_of_mem_closure_cube hz₀cl hxcl
    have hQ₀_d : √(d : ℝ) * Q₀.side = t / 2 := by
      change √(d : ℝ) * (t / (2 * √(d : ℝ))) = t / 2
      field_simp [hd_pos.ne']
    have hinf_le : Metric.infDist z₀ E ≤ Metric.infDist x E + dist z₀ x :=
      Metric.infDist_le_infDist_add_dist
    rw [hz₀eq]
    linarith [hx.2]
  have hφ_R : 2 * t ≤ φ R.side := by
    simp only [φ, R.side_pos, ↓reduceDIte, clampCube_side_eq]
    linarith
  have h2t_mem : 2 * t ∈ Icc (φ L₀) (φ R.side) := ⟨hφ_L₀.le, hφ_R⟩
  obtain ⟨Lx, hLx_Icc, hLx_eq⟩ := intermediate_value_Icc hL₀_lt_R.le hφ_cont h2t_mem
  have hLx_pos : 0 < Lx := hL₀_pos.trans_le hLx_Icc.1
  have hLx_eq' : maxInfDistOnClosure (clampCube R x Lx hLx_pos) E = 2 * t := by
    simpa [φ, hLx_pos] using hLx_eq
  let Qx := clampCube R x Lx hLx_pos
  have hQx_R : (Qx : Set (EuclideanSpace ℝ (Fin d))) ⊆ (R : Set (EuclideanSpace ℝ (Fin d))) :=
    clampCube_subset hLx_pos hLx_Icc.2
  obtain ⟨z₀, hz₀cl, hz₀eq, hz_max⟩ := exists_max_infDist_closure Qx E
  have hz₀_dist : Metric.infDist z₀ E = 2 * t := by rw [← hz₀eq, hLx_eq']
  have hQx_sub : (Qx : Set (EuclideanSpace ℝ (Fin d))) ⊆ ESub R E (3 * t) := fun z hz ↦
    ⟨hQx_R hz, (hz_max z (subset_closure hz)).trans_lt (by linarith [hLx_eq'])⟩
  let θ : ℝ := t / (4 * √(d : ℝ) * Lx)
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt_half : θ < 1 / 2 := by
    have h1 : t < 2 * √(d : ℝ) * Lx := by
      have hnot : ¬ Lx = L₀ := fun heq ↦ by rw [heq] at hLx_eq; linarith
      have hL₀_lt : L₀ < Lx := lt_of_le_of_ne hLx_Icc.1 (Ne.symm hnot)
      have h2 := mul_lt_mul_of_pos_left hL₀_lt (by positivity : 0 < 2 * √(d : ℝ))
      dsimp [L₀] at h2
      rwa [mul_div_cancel₀ t (by positivity : 2 * √(d : ℝ) ≠ 0)] at h2
    rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
    linarith
  let w : EuclideanSpace ℝ (Fin d) := (1 - θ) • z₀ + θ • Qx.center
  have hw_dist_coord : ∀ i : Fin d,
      Qx.origin i + θ * (Lx / 2) ≤ w i ∧ w i ≤ Qx.origin i + Lx - θ * (Lx / 2) := fun i ↦ by
    have hz₀cl' := hz₀cl
    rw [closure_cube_eq] at hz₀cl'
    have hz₀i := hz₀cl' i
    have hside : Qx.side = Lx := rfl
    rw [hside] at hz₀i
    dsimp [w]
    rw [hside]
    constructor <;> nlinarith [hz₀i.1, hz₀i.2, hθ_pos.le, hθ_lt_half.le]
  let r_ball : ℝ := t / (8 * √(d : ℝ))
  have hr_ball_pos : 0 < r_ball := by positivity
  have hr_eq : θ * (Lx / 2) = r_ball := by
    dsimp [θ, r_ball]
    field_simp [hd_pos.ne', hLx_pos.ne']
    norm_num
  have hw_mem : w ∈ (Qx : Set (EuclideanSpace ℝ (Fin d))) := fun i ↦ by
    have hwi := hw_dist_coord i
    have hside : Qx.side = Lx := rfl
    rw [hside]
    exact ⟨by linarith [mul_pos hθ_pos (half_pos hLx_pos)],
      by linarith [mul_pos hθ_pos (half_pos hLx_pos)]⟩
  have hball_sub_Qx :
      Metric.ball w r_ball ⊆ (Qx : Set (EuclideanSpace ℝ (Fin d))) := fun y hy i ↦ by
    have hdist : |y i - w i| < r_ball := (show |y i - w i| ≤ dist y w by
      rw [dist_eq_norm]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - w) i).trans_lt (Metric.mem_ball.mp hy)
    rw [abs_sub_lt_iff] at hdist
    have hwi := hw_dist_coord i
    rw [hr_eq] at hwi
    have hside : Qx.side = Lx := rfl
    rw [hside]
    exact ⟨by linarith, by linarith⟩
  have hdist_w_z₀ : dist w z₀ ≤ t / 8 := by
    have hc_dist : dist Qx.center z₀ ≤ √(d : ℝ) * (Lx / 2) := by
      have hz₀cl' := hz₀cl
      rw [closure_cube_eq] at hz₀cl'
      rw [EuclideanSpace.dist_eq]
      have hsq : ∑ i : Fin d, dist (Qx.center i) (z₀ i) ^ 2 ≤ (d : ℝ) * (Lx / 2) ^ 2 := by
        calc ∑ i : Fin d, dist (Qx.center i) (z₀ i) ^ 2
          _ ≤ ∑ _i : Fin d, (Lx / 2) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              rw [Real.dist_eq, sq_le_sq, abs_abs, abs_of_pos (half_pos hLx_pos), abs_le,
                Cube.center_apply]
              have hside : Qx.side = Lx := rfl
              have hzi := hz₀cl' i
              rw [hside] at hzi ⊢
              exact ⟨by linarith, by linarith⟩
          _ = (d : ℝ) * (Lx / 2) ^ 2 := by simp
      calc √(∑ i : Fin d, dist (Qx.center i) (z₀ i) ^ 2)
        _ ≤ √((d : ℝ) * (Lx / 2) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = √(d : ℝ) * (Lx / 2) := by
            rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (half_pos hLx_pos).le]
    have hwsub : w - z₀ = θ • (Qx.center - z₀) := by
      dsimp [w]
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [dist_eq_norm, hwsub, norm_smul, Real.norm_of_nonneg hθ_pos.le, ← dist_eq_norm]
    calc θ * dist Qx.center z₀ ≤ θ * (√(d : ℝ) * (Lx / 2)) :=
          mul_le_mul_of_nonneg_left hc_dist hθ_pos.le
      _ = t / 8 := by dsimp [θ]; field_simp [hd_pos.ne', hLx_pos.ne']; ring
  have hball_disj : Disjoint (Metric.ball w r_ball) E := by
    rw [Set.disjoint_left]
    intro y hy hyE
    have hdyw : dist y w < r_ball := Metric.mem_ball.mp hy
    have hr_le : r_ball ≤ t / 8 := by
      dsimp [r_ball]
      exact div_le_div_of_nonneg_left ht.le (by positivity) (by linarith)
    have hdyz₀ : dist y z₀ < 2 * t := by
      have htri := dist_triangle y w z₀
      linarith
    have hinf_le : Metric.infDist z₀ E ≤ dist z₀ y := Metric.infDist_le_dist_of_mem hyE
    rw [hz₀_dist, dist_comm] at hinf_le
    linarith
  obtain ⟨Qfree, hQfree_D, _, hQfree_ball, hQfree_side⟩ :=
    Qx.exists_subcube_subset_ball hw_mem hr_ball_pos
  have hQfree_disj : Disjoint (Qfree : Set (EuclideanSpace ℝ (Fin d))) E :=
    hball_disj.mono_left hQfree_ball
  have hQfree_lb : t / (16 * d) ≤ Qfree.side := by
    have hmin1 : t / (16 * d) ≤ Qx.side := by
      change t / (16 * d) ≤ Lx
      calc t / (16 * d) ≤ t / (2 * √(d : ℝ)) := by
            refine div_le_div_of_nonneg_left ht.le (by positivity) ?_
            have h16 : 2 * √(d : ℝ) ≤ 16 * √(d : ℝ) * √(d : ℝ) := by nlinarith
            simpa [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg d)] using h16
        _ ≤ Lx := hLx_Icc.1
    have hmin2 : t / (16 * d) ≤ r_ball / (2 * √(d : ℝ)) := by
      dsimp [r_ball]
      rw [div_div]
      have hsq : 8 * √(d : ℝ) * (2 * √(d : ℝ)) = 16 * (d : ℝ) := by
        calc 8 * √(d : ℝ) * (2 * √(d : ℝ)) = 16 * (√(d : ℝ) * √(d : ℝ)) := by ring
          _ = 16 * (d : ℝ) := by rw [Real.mul_self_sqrt (Nat.cast_nonneg d)]
      rw [hsq]
    exact (le_min hmin1 hmin2).trans hQfree_side
  obtain ⟨F, hF_free, hF_disj, M, hM, hP_vol, hsum⟩ := hpor Qx
  have hM_side : t / (16 * d) ≤ M.side := hQfree_lb.trans (hM.2.2 Qfree hQfree_D hQfree_disj)
  let δs : ℝ := δ ^ ((1 : ℝ) / d)
  have hδs_pos : 0 < δs := Real.rpow_pos_of_pos hδ.1 _
  have hδs_pow : δs ^ d = δ := by
    dsimp [δs]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.1.le, one_div_mul_cancel hdn_pos.ne',
      Real.rpow_one]
  have hP_side : ∀ P ∈ F, δs * (t / (16 * d)) ≤ P.side := fun P hP ↦ by
    have h1 : (δs * M.side) ^ d ≤ P.side ^ d := by
      calc (δs * M.side) ^ d = δs ^ d * M.side ^ d := mul_pow _ _ _
        _ = δ * M.vol := by rw [hδs_pow]; rfl
        _ ≤ P.vol := hP_vol P hP
        _ = P.side ^ d := rfl
    have h2 : δs * M.side ≤ P.side := by
      by_contra hlt
      push Not at hlt
      exact h1.not_gt (pow_lt_pow_left₀ hlt P.side_pos.le (NeZero.ne d))
    exact (mul_le_mul_of_nonneg_left hM_side hδs_pos.le).trans h2
  refine ⟨Qx, hQx_sub, mem_clampCube hx.1 hLx_pos, hLx_Icc.2, ?_⟩
  let s_cut : ℝ := (δs / (64 * d)) * t
  have hU_sub : (⋃ P ∈ F, (midHalfCube P : Set (EuclideanSpace ℝ (Fin d)))) ⊆
      (Qx : Set (EuclideanSpace ℝ (Fin d))) \ ESub R E s_cut := by
    refine iUnion₂_subset fun P hP z hz ↦ ?_
    have hzP : z ∈ (P : Set (EuclideanSpace ℝ (Fin d))) := midHalfCube_subset P hz
    have hzQx : z ∈ (Qx : Set (EuclideanSpace ℝ (Fin d))) :=
      Cube.subset_of_mem_dyadicDecomp (hF_free P hP).1 hzP
    refine ⟨hzQx, fun hzE ↦ ?_⟩
    have hball_P : Metric.ball z (P.side / 4) ⊆ (P : Set (EuclideanSpace ℝ (Fin d))) :=
      ball_subset_cube_of_mem_midHalfCube hz
    have hdist_ge : P.side / 4 ≤ Metric.infDist z E := (Metric.le_infDist hE).mpr fun e he ↦ by
      by_contra hlt
      push Not at hlt
      exact Set.disjoint_left.mp (hF_free P hP).2
        (hball_P (by rw [Metric.mem_ball, dist_comm]; exact hlt)) he
    have hs_le : s_cut ≤ P.side / 4 := by
      calc s_cut = (δs * (t / (16 * d))) / 4 := by dsimp [s_cut]; ring
        _ ≤ P.side / 4 := div_le_div_of_nonneg_right (hP_side P hP) (by norm_num)
    exact (hs_le.trans hdist_ge).not_gt hzE.2
  have hdisj_mid : (F : Set (Cube d)).PairwiseDisjoint
      (fun P : Cube d ↦ (midHalfCube P : Set (EuclideanSpace ℝ (Fin d)))) := by
    intro P₁ hP₁ P₂ hP₂ hne
    exact (hF_disj hP₁ hP₂ hne).mono (midHalfCube_subset P₁) (midHalfCube_subset P₂)
  have hc0 : 0 < c := hc.1
  calc ENNReal.ofReal (c / (2 : ℝ) ^ d) * volume (Qx : Set (EuclideanSpace ℝ (Fin d)))
    _ = ENNReal.ofReal ((c * Qx.vol) / (2 : ℝ) ^ d) := by
        rw [Qx.volume_eq, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
    _ ≤ ENNReal.ofReal ((∑ P ∈ F, P.vol) / (2 : ℝ) ^ d) :=
        ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hsum (by positivity))
    _ = ∑ P ∈ F, volume (midHalfCube P : Set (EuclideanSpace ℝ (Fin d))) := by
        rw [Finset.sum_div, ENNReal.ofReal_sum_of_nonneg fun P _ ↦ by
          have := P.vol_pos; positivity]
        refine Finset.sum_congr rfl fun P _ ↦ ?_
        rw [Cube.volume_eq, midHalfCube_vol]
    _ = volume (⋃ P ∈ F, (midHalfCube P : Set (EuclideanSpace ℝ (Fin d)))) :=
        (measure_biUnion_finset hdisj_mid fun P _ ↦ (midHalfCube P).measurableSet).symm
    _ ≤ volume ((Qx : Set (EuclideanSpace ℝ (Fin d))) \ ESub R E s_cut) := measure_mono hU_sub

private lemma eSub_vitali_decay (R : Cube d) {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : E.Nonempty) {c δ : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hpor : ∀ Q : Cube d, ∃ F : Finset (Cube d),
      (∀ P ∈ F, P ∈ Q.dyadicDecomp ∧ Disjoint (P : Set (EuclideanSpace ℝ (Fin d))) E) ∧
      (F : Set (Cube d)).PairwiseDisjoint (fun P : Cube d ↦ (P : Set (EuclideanSpace ℝ (Fin d)))) ∧
      ∃ M : Cube d, Q.IsLargestFreeCube E M ∧
        (∀ P ∈ F, δ * M.vol ≤ P.vol) ∧ c * Q.vol ≤ ∑ P ∈ F, P.vol)
    {s : ℝ} (hs : 0 < s) (hsD : s ≤ maxInfDistOnClosure R E) :
    volume (ESub R E ((δ ^ ((1 : ℝ) / d) / (192 * d)) * s)) ≤
      ENNReal.ofReal ((8 : ℝ) ^ d / (c + (8 : ℝ) ^ d)) * volume (ESub R E s) := by
  classical
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  let δs : ℝ := δ ^ ((1 : ℝ) / d)
  have hδs_pos : 0 < δs := Real.rpow_pos_of_pos hδ.1 _
  have hδs_lt1 : δs < 1 := Real.rpow_lt_one hδ.1.le hδ.2 (by positivity)
  let θ₀ : ℝ := δs / (64 * d)
  have hθ₀_pos : 0 < θ₀ := by positivity
  have hθ₀_lt1 : θ₀ < 1 := by
    have h64 : (1 : ℝ) ≤ 64 * (d : ℝ) := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos d)
      linarith
    exact (div_lt_one (by positivity)).mpr (hδs_lt1.trans_le h64)
  let t : ℝ := s / 3
  have ht : 0 < t := by positivity
  have htD : 3 * t ≤ maxInfDistOnClosure R E := by dsimp [t]; linarith
  have hκ_eq : (δs / (192 * d)) * s = θ₀ * t := by dsimp [θ₀, t]; ring
  rw [hκ_eq]
  let S : Set (EuclideanSpace ℝ (Fin d)) := ESub R E t
  have hgood : ∀ x : EuclideanSpace ℝ (Fin d), x ∈ S →
      ∃ Qx : Cube d,
        (Qx : Set (EuclideanSpace ℝ (Fin d))) ⊆ ESub R E (3 * t) ∧
        x ∈ (Qx : Set (EuclideanSpace ℝ (Fin d))) ∧
        Qx.side ≤ R.side ∧
        ENNReal.ofReal (c / (2 : ℝ) ^ d) * volume (Qx : Set (EuclideanSpace ℝ (Fin d))) ≤
          volume ((Qx : Set (EuclideanSpace ℝ (Fin d))) \ ESub R E (θ₀ * t)) :=
    fun x hx ↦ exists_goodCube_around_point R hE hc hδ hpor ht htD hx
  let Qof : EuclideanSpace ℝ (Fin d) → Cube d := fun x ↦
    if hx : x ∈ S then (hgood x hx).choose else R
  have hQof_sub : ∀ x ∈ S, (Qof x : Set (EuclideanSpace ℝ (Fin d))) ⊆ ESub R E s := fun x hx ↦ by
    dsimp [Qof]; simp only [hx, ↓reduceDIte]
    have h1 := (hgood x hx).choose_spec.1
    exact fun z hz ↦ let hz' := h1 hz; ⟨hz'.1, hz'.2.trans_eq (by dsimp [t]; ring)⟩
  have hQof_mem : ∀ x ∈ S, x ∈ (Qof x : Set (EuclideanSpace ℝ (Fin d))) := fun x hx ↦ by
    dsimp [Qof]; simp only [hx, ↓reduceDIte]
    exact (hgood x hx).choose_spec.2.1
  have hQof_side : ∀ x ∈ S, (Qof x).side ≤ R.side := fun x hx ↦ by
    dsimp [Qof]; simp only [hx, ↓reduceDIte]
    exact (hgood x hx).choose_spec.2.2.1
  have hQof_diff : ∀ x ∈ S,
      ENNReal.ofReal (c / (2 : ℝ) ^ d) * volume (Qof x : Set (EuclideanSpace ℝ (Fin d))) ≤
        volume ((Qof x : Set (EuclideanSpace ℝ (Fin d))) \ ESub R E (θ₀ * t)) := fun x hx ↦ by
    dsimp [Qof]; simp only [hx, ↓reduceDIte]
    exact (hgood x hx).choose_spec.2.2.2
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  let ctr : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ) := fun x i ↦ (Qof x).origin i + (Qof x).side / 2
  let rad : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (Qof x).side / 2
  obtain ⟨u, huS, hu_disj, hu_cov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
      S ctr rad (R.side / 2) (fun x hx ↦ div_le_div_of_nonneg_right (hQof_side x hx) zero_le_two)
      4 (by norm_num)
  have hu_count : u.Countable :=
    hu_disj.countable_of_nonempty_interior fun x _ ↦
      ⟨ctr x, ball_subset_interior_closedBall (Metric.mem_ball_self (half_pos (Qof x).side_pos))⟩
  have _ : Countable u := hu_count.to_subtype
  have hcov_pre : ESub R E (θ₀ * t) ⊆
      e ⁻¹' (⋃ x ∈ u, Metric.closedBall (ctr x) (4 * rad x)) := fun y hy ↦ by
    have hyS : y ∈ S := eSub_mono (mul_le_of_le_one_left ht.le hθ₀_lt1.le) hy
    obtain ⟨x, hxu, hsub⟩ := hu_cov y hyS
    have hycl : y ∈ closure (Qof y : Set (EuclideanSpace ℝ (Fin d))) :=
      subset_closure (hQof_mem y hyS)
    rw [← preimage_closedBall_eq_closure_cube (Qof y)] at hycl
    exact mem_preimage.mpr (mem_iUnion₂.mpr ⟨x, hxu, hsub hycl⟩)
  have hmeas_union : MeasurableSet (⋃ x : u, Metric.closedBall (ctr x.1) (4 * rad x.1)) :=
    MeasurableSet.iUnion fun x ↦ measurableSet_closedBall
  have hmeas_sub : volume (ESub R E (θ₀ * t)) ≤
      ENNReal.ofReal ((4 : ℝ) ^ d) *
        ∑' x : u, volume (Qof x.1 : Set (EuclideanSpace ℝ (Fin d))) := by
    have hpre_eq : (⋃ x ∈ u, Metric.closedBall (ctr x) (4 * rad x)) =
        ⋃ x : u, Metric.closedBall (ctr x.1) (4 * rad x.1) := by
      ext z; simp [mem_iUnion]
    rw [hpre_eq] at hcov_pre
    calc volume (ESub R E (θ₀ * t))
      _ ≤ volume (e ⁻¹' (⋃ x : u, Metric.closedBall (ctr x.1) (4 * rad x.1))) :=
          measure_mono hcov_pre
      _ = volume (⋃ x : u, Metric.closedBall (ctr x.1) (4 * rad x.1)) :=
          (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
            hmeas_union.nullMeasurableSet
      _ ≤ ∑' x : u, volume (Metric.closedBall (ctr x.1) (4 * rad x.1)) := measure_iUnion_le _
      _ = ∑' x : u, ENNReal.ofReal ((4 : ℝ) ^ d) *
            volume (Qof x.1 : Set (EuclideanSpace ℝ (Fin d))) := by
          refine tsum_congr fun x ↦ ?_
          rw [volume_closedBall_pi (mul_nonneg (by norm_num) (half_pos (Qof x.1).side_pos).le),
            Cube.volume_eq, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          change (2 * (4 * ((Qof x.1).side / 2))) ^ d = (4 : ℝ) ^ d * (Qof x.1).side ^ d
          rw [show (2 * (4 * ((Qof x.1).side / 2))) = 4 * (Qof x.1).side by ring, mul_pow]
      _ = ENNReal.ofReal ((4 : ℝ) ^ d) *
            ∑' x : u, volume (Qof x.1 : Set (EuclideanSpace ℝ (Fin d))) := ENNReal.tsum_mul_left
  have hu_cube_disj : Pairwise fun x₁ x₂ : u ↦
      Disjoint ((Qof x₁.1 : Set (EuclideanSpace ℝ (Fin d))) \ ESub R E (θ₀ * t))
        ((Qof x₂.1 : Set (EuclideanSpace ℝ (Fin d))) \ ESub R E (θ₀ * t)) := by
    intro x₁ x₂ hne
    have hball_disj := hu_disj x₁.2 x₂.2 (fun h ↦ hne (Subtype.ext h))
    have hcl_disj : Disjoint (closure (Qof x₁.1 : Set (EuclideanSpace ℝ (Fin d))))
        (closure (Qof x₂.1 : Set (EuclideanSpace ℝ (Fin d)))) := by
      rw [← preimage_closedBall_eq_closure_cube, ← preimage_closedBall_eq_closure_cube]
      exact hball_disj.preimage e
    exact hcl_disj.mono (sdiff_subset.trans subset_closure) (sdiff_subset.trans subset_closure)
  have hdiff_lb : ENNReal.ofReal (c / (2 : ℝ) ^ d) *
        ∑' x : u, volume (Qof x.1 : Set (EuclideanSpace ℝ (Fin d))) ≤
      volume (ESub R E s \ ESub R E (θ₀ * t)) := by
    calc ENNReal.ofReal (c / (2 : ℝ) ^ d) *
          ∑' x : u, volume (Qof x.1 : Set (EuclideanSpace ℝ (Fin d)))
      _ = ∑' x : u, ENNReal.ofReal (c / (2 : ℝ) ^ d) *
            volume (Qof x.1 : Set (EuclideanSpace ℝ (Fin d))) := ENNReal.tsum_mul_left.symm
      _ ≤ ∑' x : u, volume ((Qof x.1 : Set (EuclideanSpace ℝ (Fin d))) \ ESub R E (θ₀ * t)) :=
          tsum_le_tsum fun x ↦ hQof_diff x.1 (huS x.2)
      _ = volume (⋃ x : u, (Qof x.1 : Set (EuclideanSpace ℝ (Fin d))) \ ESub R E (θ₀ * t)) :=
          (measure_iUnion hu_cube_disj fun x ↦
            (Qof x.1).measurableSet.diff (measurableSet_eSub R E (θ₀ * t))).symm
      _ ≤ volume (ESub R E s \ ESub R E (θ₀ * t)) := measure_mono (iUnion_subset fun x ↦
          sdiff_le_sdiff_right (hQof_sub x.1 (huS x.2)))
  let M_const : ℝ := (8 : ℝ) ^ d / c
  have hM_pos : 0 < M_const := div_pos (by positivity) hc.1
  have hA_le_MB : volume (ESub R E (θ₀ * t)) ≤
      ENNReal.ofReal M_const * volume (ESub R E s \ ESub R E (θ₀ * t)) := by
    have hmul : ENNReal.ofReal ((8 : ℝ) ^ d / c) * ENNReal.ofReal (c / (2 : ℝ) ^ d) =
        ENNReal.ofReal ((4 : ℝ) ^ d) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have h8 : (8 : ℝ) ^ d = (4 : ℝ) ^ d * (2 : ℝ) ^ d := by
        rw [show (8 : ℝ) = 4 * 2 by norm_num, mul_pow]
      rw [h8]
      field_simp [hc.1.ne']
    calc volume (ESub R E (θ₀ * t))
      _ ≤ ENNReal.ofReal ((4 : ℝ) ^ d) *
            ∑' x : u, volume (Qof x.1 : Set (EuclideanSpace ℝ (Fin d))) := hmeas_sub
      _ = ENNReal.ofReal M_const * (ENNReal.ofReal (c / (2 : ℝ) ^ d) *
            ∑' x : u, volume (Qof x.1 : Set (EuclideanSpace ℝ (Fin d)))) := by
          rw [← mul_assoc, hmul]
      _ ≤ ENNReal.ofReal M_const * volume (ESub R E s \ ESub R E (θ₀ * t)) :=
          mul_le_mul_right hdiff_lb _
  have hsplit : volume (ESub R E s) =
      volume (ESub R E (θ₀ * t)) + volume (ESub R E s \ ESub R E (θ₀ * t)) := by
    have hsub : ESub R E (θ₀ * t) ⊆ ESub R E s := eSub_mono (by
      have : θ₀ * t ≤ t := mul_le_of_le_one_left ht.le hθ₀_lt1.le
      dsimp [t] at this ⊢; linarith)
    have h := measure_inter_add_sdiff (μ := volume) (ESub R E s) (measurableSet_eSub R E (θ₀ * t))
    rw [inter_eq_right.mpr hsub] at h
    exact h.symm
  have hrearr : ENNReal.ofReal (1 + M_const) * volume (ESub R E (θ₀ * t)) ≤
      ENNReal.ofReal M_const * volume (ESub R E s) := by
    calc ENNReal.ofReal (1 + M_const) * volume (ESub R E (θ₀ * t))
      _ = (1 + ENNReal.ofReal M_const) * volume (ESub R E (θ₀ * t)) := by
          rw [ENNReal.ofReal_add zero_le_one hM_pos.le, ENNReal.ofReal_one]
      _ = volume (ESub R E (θ₀ * t)) + ENNReal.ofReal M_const * volume (ESub R E (θ₀ * t)) := by
          rw [add_mul, one_mul]
      _ ≤ ENNReal.ofReal M_const * volume (ESub R E s \ ESub R E (θ₀ * t)) +
            ENNReal.ofReal M_const * volume (ESub R E (θ₀ * t)) :=
          add_le_add hA_le_MB (le_refl _)
      _ = ENNReal.ofReal M_const * volume (ESub R E s) := by
          rw [← mul_add, add_comm (volume (ESub R E s \ ESub R E (θ₀ * t))), ← hsplit]
  have hinv_mul := mul_le_mul_right hrearr (ENNReal.ofReal (1 + M_const)⁻¹)
  have hinv_l : ENNReal.ofReal (1 + M_const)⁻¹ * ENNReal.ofReal (1 + M_const) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by linarith), ENNReal.ofReal_one]
  have hinv_r : ENNReal.ofReal (1 + M_const)⁻¹ * ENNReal.ofReal M_const =
      ENNReal.ofReal ((8 : ℝ) ^ d / (c + (8 : ℝ) ^ d)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [M_const]
    field_simp [hc.1.ne']
  rw [← mul_assoc, hinv_l, one_mul, ← mul_assoc, hinv_r] at hinv_mul
  exact hinv_mul

private lemma eSub_vitali_pow_decay (R : Cube d) {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : E.Nonempty) {c δ : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hpor : ∀ Q : Cube d, ∃ F : Finset (Cube d),
      (∀ P ∈ F, P ∈ Q.dyadicDecomp ∧ Disjoint (P : Set (EuclideanSpace ℝ (Fin d))) E) ∧
      (F : Set (Cube d)).PairwiseDisjoint (fun P : Cube d ↦ (P : Set (EuclideanSpace ℝ (Fin d)))) ∧
      ∃ M : Cube d, Q.IsLargestFreeCube E M ∧
        (∀ P ∈ F, δ * M.vol ≤ P.vol) ∧ c * Q.vol ≤ ∑ P ∈ F, P.vol)
    (hD_pos : 0 < maxInfDistOnClosure R E) (k : ℕ) :
    volume (ESub R E ((δ ^ ((1 : ℝ) / d) / (192 * d)) ^ k * maxInfDistOnClosure R E)) ≤
      (ENNReal.ofReal ((8 : ℝ) ^ d / (c + (8 : ℝ) ^ d))) ^ k *
        volume (R : Set (EuclideanSpace ℝ (Fin d))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  let κ : ℝ := δ ^ ((1 : ℝ) / d) / (192 * d)
  have hκ_pos : 0 < κ := by
    have : 0 < δ ^ ((1 : ℝ) / d) := Real.rpow_pos_of_pos hδ.1 _
    positivity
  have hκ_le1 : κ ≤ 1 := by
    have hδs : δ ^ ((1 : ℝ) / d) ≤ 1 := Real.rpow_le_one hδ.1.le hδ.2.le (by positivity)
    have h192 : (1 : ℝ) ≤ 192 * d := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos d)
      linarith
    exact (div_le_one (by positivity)).mpr (hδs.trans h192)
  induction k with
  | zero =>
    simpa using measure_mono (eSub_subset_cube R E (maxInfDistOnClosure R E))
  | succ k ih =>
    have hs_pos : 0 < κ ^ k * maxInfDistOnClosure R E := mul_pos (pow_pos hκ_pos k) hD_pos
    have hs_le : κ ^ k * maxInfDistOnClosure R E ≤ maxInfDistOnClosure R E :=
      mul_le_of_le_one_left hD_pos.le (pow_le_one₀ hκ_pos.le hκ_le1)
    have hstep := eSub_vitali_decay R hE hc hδ hpor hs_pos hs_le
    rw [pow_succ', mul_assoc]
    rw [pow_succ', mul_assoc]
    exact hstep.trans (mul_le_mul_right ih _)

/-- Every weakly porous set $E \subseteq \mathbb{R}^d$ satisfies the $\mathrm{BLO}$ condition for
$\log_2(1/\mathrm{dist}(\cdot, E))$. -/
theorem IsWeaklyPorous.memBLOLogInvDist {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : IsWeaklyPorous E) : MemBLOLogInvDist E := by
  have hE_ne : E.Nonempty := hE.1
  have hE_vol : volume (closure E) = 0 := hE.volume_closure_eq_zero
  obtain ⟨_, c, hc, δ, hδ, hpor⟩ := hE
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  let κ : ℝ := δ ^ ((1 : ℝ) / d) / (192 * d)
  have hδs_pos : 0 < δ ^ ((1 : ℝ) / d) := Real.rpow_pos_of_pos hδ.1 _
  have hδs_lt1 : δ ^ ((1 : ℝ) / d) < 1 := Real.rpow_lt_one hδ.1.le hδ.2 (by positivity)
  have hκ_pos : 0 < κ := by positivity
  have hκ_lt1 : κ < 1 := by
    have h192 : (1 : ℝ) ≤ 192 * d := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos d)
      linarith
    exact (div_lt_one (by positivity)).mpr (hδs_lt1.trans_le h192)
  have hc0 : 0 < c := hc.1
  let γ : ℝ := (8 : ℝ) ^ d / (c + (8 : ℝ) ^ d)
  have hγ_nn : 0 ≤ γ := by positivity
  have hγ_lt1 : γ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  let K_step : ℝ := Real.logb 2 (1 / κ)
  have hK_pos : 0 < K_step := Real.logb_pos one_lt_two ((one_lt_div hκ_pos).mpr hκ_lt1)
  let C_blo : ℝ := K_step * (1 + (1 - γ)⁻¹)
  have hC_pos : 0 < C_blo := mul_pos hK_pos (by have := inv_pos.mpr (sub_pos.mpr hγ_lt1); linarith)
  refine ⟨hE_ne, hE_vol, C_blo, fun R ↦ ?_⟩
  let D₀ : ℝ := maxInfDistOnClosure R E
  have hD₀_pos : 0 < D₀ := by
    have hdiff_ne : ((R : Set (EuclideanSpace ℝ (Fin d))) \ closure E).Nonempty := by
      by_contra hnot
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hnot
      exact R.volume_pos.ne' (nonpos_iff_eq_zero.mp ((measure_mono hnot).trans_eq hE_vol))
    obtain ⟨z, hzR, hzcl⟩ := hdiff_ne
    obtain ⟨_, _, _, hzmax⟩ := exists_max_infDist_closure R E
    exact (infDist_pos_of_notMem_closure hE_ne hzcl).trans_le (hzmax z (subset_closure hzR))
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.logb 2 (D₀ / Metric.infDist x E)
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.logb 2 (1 / Metric.infDist x E)
  have hg_nn : ∀ᵐ x ∂(volume.restrict (R : Set (EuclideanSpace ℝ (Fin d)))), 0 ≤ g x := by
    refine (ae_restrict_of_ae (compl_mem_ae_iff.mpr hE_vol)).mp
      ((ae_restrict_mem R.measurableSet).mono fun x hxR hxcl ↦ ?_)
    obtain ⟨_, _, _, hzmax⟩ := exists_max_infDist_closure R E
    have hpos := infDist_pos_of_notMem_closure hE_ne hxcl
    exact Real.logb_nonneg one_lt_two ((one_le_div hpos).mpr (hzmax x (subset_closure hxR)))
  have hpt : ∀ x ∈ (R : Set (EuclideanSpace ℝ (Fin d))) \ closure E,
      ENNReal.ofReal (g x) ≤ ENNReal.ofReal K_step + ∑' k : ℕ,
        (ESub R E (κ ^ k * D₀)).indicator (fun _ ↦ ENNReal.ofReal K_step) x := by
    intro x ⟨hxR, hxcl⟩
    obtain ⟨_, _, _, hzmax⟩ := exists_max_infDist_closure R E
    have hinf_pos := infDist_pos_of_notMem_closure hE_ne hxcl
    have hinf_le : Metric.infDist x E ≤ D₀ := hzmax x (subset_closure hxR)
    rcases eq_or_lt_of_le hinf_le with heq | hlt
    · have hg0 : g x = 0 := by simp [g, heq, D₀, hD₀_pos.ne']
      rw [hg0, ENNReal.ofReal_zero]
      exact bot_le
    · let u : ℝ := D₀ / Metric.infDist x E
      have hu_gt1 : 1 < u := (one_lt_div hinf_pos).mpr hlt
      let b : ℝ := 1 / κ
      have hb_gt1 : 1 < b := (one_lt_div hκ_pos).mpr hκ_lt1
      have hex : ∃ n : ℕ, u < b ^ n := by
        obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt u hb_gt1
        exact ⟨n, hn⟩
      classical
      let k₀ := Nat.find hex
      have hk₀_pos : 0 < k₀ := by
        by_contra h0
        have hk0 : k₀ = 0 := by omega
        have hspec := Nat.find_spec hex
        rw [show Nat.find hex = 0 from hk0, pow_zero] at hspec
        linarith
      have hmin := Nat.find_min hex (Nat.sub_lt hk₀_pos zero_lt_one)
      push Not at hmin
      have hpow_lt : u < b ^ k₀ := Nat.find_spec hex
      have hlog_lt : g x < K_step + ((k₀ - 1 : ℕ) : ℝ) * K_step := by
        have h1 : Real.logb 2 u < Real.logb 2 (b ^ k₀) :=
          Real.logb_lt_logb one_lt_two (by positivity) hpow_lt
        rw [Real.logb_pow] at h1
        have hcast : (k₀ : ℝ) * K_step = K_step + ((k₀ - 1 : ℕ) : ℝ) * K_step := by
          have hkcast : ((k₀ - 1 : ℕ) : ℝ) + 1 = (k₀ : ℝ) := by
            rw [Nat.cast_sub hk₀_pos, Nat.cast_one]; ring
          nlinarith
        exact h1.trans_eq hcast
      have hmem : ∀ j ∈ Finset.range (k₀ - 1), x ∈ ESub R E (κ ^ j * D₀) := fun j hj ↦ by
        rw [Finset.mem_range] at hj
        refine ⟨hxR, ?_⟩
        have hpow_le : b ^ j < b ^ (k₀ - 1) := pow_lt_pow_right₀ hb_gt1 hj
        have hlt_u : b ^ j < u := hpow_le.trans_le hmin
        have hdiv : Metric.infDist x E < D₀ / b ^ j := by
          rw [lt_div_iff₀ (pow_pos (by positivity) j), mul_comm]
          exact (lt_div_iff₀ hinf_pos).mp hlt_u
        rwa [show D₀ / b ^ j = κ ^ j * D₀ by
          dsimp [b]; rw [one_div, inv_pow, div_inv_eq_mul, mul_comm]] at hdiv
      have hsum_le : ENNReal.ofReal (((k₀ - 1 : ℕ) : ℝ) * K_step) ≤
          ∑' j : ℕ, (ESub R E (κ ^ j * D₀)).indicator (fun _ ↦ ENNReal.ofReal K_step) x := by
        calc ENNReal.ofReal (((k₀ - 1 : ℕ) : ℝ) * K_step)
          _ = ∑ _j ∈ Finset.range (k₀ - 1), ENNReal.ofReal K_step := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
          _ = ∑ j ∈ Finset.range (k₀ - 1),
                (ESub R E (κ ^ j * D₀)).indicator (fun _ ↦ ENNReal.ofReal K_step) x :=
              Finset.sum_congr rfl fun j hj ↦
                (Set.indicator_of_mem (hmem j hj) (fun _ ↦ ENNReal.ofReal K_step)).symm
          _ ≤ ∑' j : ℕ, (ESub R E (κ ^ j * D₀)).indicator (fun _ ↦ ENNReal.ofReal K_step) x :=
              sum_le_tsum _
      calc ENNReal.ofReal (g x)
        _ ≤ ENNReal.ofReal (K_step + ((k₀ - 1 : ℕ) : ℝ) * K_step) :=
            ENNReal.ofReal_le_ofReal hlog_lt.le
        _ = ENNReal.ofReal K_step + ENNReal.ofReal (((k₀ - 1 : ℕ) : ℝ) * K_step) :=
            ENNReal.ofReal_add hK_pos.le (mul_nonneg (Nat.cast_nonneg _) hK_pos.le)
        _ ≤ ENNReal.ofReal K_step + ∑' j : ℕ,
              (ESub R E (κ ^ j * D₀)).indicator (fun _ ↦ ENNReal.ofReal K_step) x :=
            add_le_add (le_refl _) hsum_le
  have hae_pt : (fun x ↦ ENNReal.ofReal (g x)) ≤ᵐ[
      volume.restrict (R : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ ENNReal.ofReal K_step + ∑' k : ℕ,
        (ESub R E (κ ^ k * D₀)).indicator (fun _ ↦ ENNReal.ofReal K_step) x :=
    (ae_restrict_of_ae (compl_mem_ae_iff.mpr hE_vol)).mp
      ((ae_restrict_mem R.measurableSet).mono fun x hxR hxcl ↦ hpt x ⟨hxR, hxcl⟩)
  have hlint_g : ∫⁻ x in (R : Set (EuclideanSpace ℝ (Fin d))), ENNReal.ofReal (g x) ∂volume ≤
      ENNReal.ofReal C_blo * volume (R : Set (EuclideanSpace ℝ (Fin d))) := by
    have hm_ind : ∀ k : ℕ, Measurable
        ((ESub R E (κ ^ k * D₀)).indicator (fun _ ↦ ENNReal.ofReal K_step)) := fun k ↦
      Measurable.indicator measurable_const (measurableSet_eSub R E (κ ^ k * D₀))
    have hgeom : (∑' k : ℕ, (ENNReal.ofReal γ) ^ k) = ENNReal.ofReal (1 - γ)⁻¹ := by
      rw [ENNReal.tsum_geometric, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub 1 hγ_nn, ENNReal.ofReal_inv_of_pos (sub_pos.mpr hγ_lt1)]
    calc ∫⁻ x in (R : Set (EuclideanSpace ℝ (Fin d))), ENNReal.ofReal (g x) ∂volume
      _ ≤ ∫⁻ x in (R : Set (EuclideanSpace ℝ (Fin d))), (ENNReal.ofReal K_step + ∑' k : ℕ,
            (ESub R E (κ ^ k * D₀)).indicator (fun _ ↦ ENNReal.ofReal K_step) x) ∂volume :=
          lintegral_mono_ae hae_pt
      _ = ENNReal.ofReal K_step * volume (R : Set (EuclideanSpace ℝ (Fin d))) +
            ∑' k : ℕ, ENNReal.ofReal K_step * volume (ESub R E (κ ^ k * D₀)) := by
          rw [lintegral_add_left measurable_const, setLIntegral_const,
            lintegral_tsum fun k ↦ (hm_ind k).aemeasurable]
          congr 1
          refine tsum_congr fun k ↦ ?_
          rw [setLIntegral_indicator (measurableSet_eSub R E (κ ^ k * D₀)), lintegral_const,
            Measure.restrict_apply_univ, inter_eq_left.mpr (eSub_subset_cube R E _)]
      _ ≤ ENNReal.ofReal K_step * volume (R : Set (EuclideanSpace ℝ (Fin d))) +
            ∑' k : ℕ, ENNReal.ofReal K_step * ((ENNReal.ofReal γ) ^ k *
              volume (R : Set (EuclideanSpace ℝ (Fin d)))) := by
          refine add_le_add (le_refl _) (tsum_le_tsum fun k ↦ mul_le_mul_right
            (eSub_vitali_pow_decay R hE_ne hc hδ hpor hD₀_pos k) _)
      _ = ENNReal.ofReal K_step * volume (R : Set (EuclideanSpace ℝ (Fin d))) +
            ENNReal.ofReal K_step * ENNReal.ofReal (1 - γ)⁻¹ *
              volume (R : Set (EuclideanSpace ℝ (Fin d))) := by
          congr 1
          simp_rw [← mul_assoc]
          rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, hgeom]
      _ = ENNReal.ofReal C_blo * volume (R : Set (EuclideanSpace ℝ (Fin d))) := by
          have hinv_nn : 0 ≤ (1 - γ)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hγ_lt1).le
          rw [← add_mul, ← ENNReal.ofReal_mul hK_pos.le,
            ← ENNReal.ofReal_add hK_pos.le (mul_nonneg hK_pos.le hinv_nn)]
          congr 2
          dsimp [C_blo]; ring
  have hint_g : IntegrableOn g (R : Set (EuclideanSpace ℝ (Fin d))) volume := by
    refine ⟨(measurable_logb_div_infDist D₀ E).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def, lintegral_congr_ae (hg_nn.mono fun x hx ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hx])]
    exact hlint_g.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top R.volume_ne_top.lt_top)
  have hcongr_fg : (fun x ↦ g x - Real.logb 2 D₀) =ᵐ[
      volume.restrict (R : Set (EuclideanSpace ℝ (Fin d)))] f := by
    refine (ae_restrict_of_ae (compl_mem_ae_iff.mpr hE_vol)).mono fun x hxcl ↦ ?_
    have hpos := infDist_pos_of_notMem_closure hE_ne hxcl
    change Real.logb 2 (D₀ / Metric.infDist x E) - Real.logb 2 D₀ =
      Real.logb 2 (1 / Metric.infDist x E)
    rw [Real.logb_div hD₀_pos.ne' hpos.ne', Real.logb_div one_ne_zero hpos.ne', Real.logb_one]
    ring
  have hconst_int : IntegrableOn (fun _ ↦ Real.logb 2 D₀)
      (R : Set (EuclideanSpace ℝ (Fin d))) volume :=
    integrableOn_const R.volume_ne_top
  have hint_f : IntegrableOn f (R : Set (EuclideanSpace ℝ (Fin d))) volume :=
    (hint_g.sub hconst_int).congr_fun_ae hcongr_fg
  refine ⟨hint_f, ?_⟩
  have hint_g_real : ∫ x in (R : Set (EuclideanSpace ℝ (Fin d))), g x ≤ C_blo * R.vol := by
    have h1 : ENNReal.ofReal (∫ x in (R : Set (EuclideanSpace ℝ (Fin d))), g x) ≤
        ENNReal.ofReal (C_blo * R.vol) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_g hg_nn]
      exact hlint_g.trans_eq (by rw [R.volume_eq, ENNReal.ofReal_mul hC_pos.le])
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_pos.le R.vol_pos.le)).mp h1
  have havg_g : ⨍ x in (R : Set (EuclideanSpace ℝ (Fin d))), g x ≤ C_blo := by
    rw [setAverage_eq, Measure.real_def, R.toReal_volume_eq, smul_eq_mul]
    calc R.vol⁻¹ * ∫ x in (R : Set (EuclideanSpace ℝ (Fin d))), g x
      _ ≤ R.vol⁻¹ * (C_blo * R.vol) :=
          mul_le_mul_of_nonneg_left hint_g_real (inv_nonneg.mpr R.vol_pos.le)
      _ = C_blo := by field_simp [R.vol_ne_zero]
  have havg_f : (⨍ x in (R : Set (EuclideanSpace ℝ (Fin d))), f x) =
      (⨍ x in (R : Set (EuclideanSpace ℝ (Fin d))), g x) - Real.logb 2 D₀ := by
    simp_rw [setAverage_eq, Measure.real_def, R.toReal_volume_eq, smul_eq_mul]
    rw [← integral_congr_ae hcongr_fg, integral_sub hint_g hconst_int, setIntegral_const,
      Measure.real_def, R.toReal_volume_eq, smul_eq_mul, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ R.vol_ne_zero, one_mul]
  have hf_ae_lb : (fun _ ↦ Real.logb 2 (1 / D₀)) ≤ᵐ[
      volume.restrict (R : Set (EuclideanSpace ℝ (Fin d)))] f := by
    refine (ae_restrict_of_ae (compl_mem_ae_iff.mpr hE_vol)).mp
      ((ae_restrict_mem R.measurableSet).mono fun x hxR hxcl ↦ ?_)
    obtain ⟨_, _, _, hzmax⟩ := exists_max_infDist_closure R E
    exact Real.logb_le_logb_of_le one_lt_two (one_div_pos.mpr hD₀_pos)
      (one_div_le_one_div_of_le (infDist_pos_of_notMem_closure hE_ne hxcl)
        (hzmax x (subset_closure hxR)))
  have hcobdd : IsCoboundedUnder (· ≥ ·)
      (ae (volume.restrict (R : Set (EuclideanSpace ℝ (Fin d))))) f := by
    refine IsCoboundedUnder.of_frequently_le (a := Real.logb 2 (1 / D₀) + C_blo + 1) ?_
    by_contra hnot
    rw [Filter.not_frequently] at hnot
    have hint_gt : (Real.logb 2 (1 / D₀) + C_blo + 1) * R.vol ≤
        ∫ x in (R : Set (EuclideanSpace ℝ (Fin d))), f x := by
      have hc_int : IntegrableOn (fun _ ↦ Real.logb 2 (1 / D₀) + C_blo + 1)
          (R : Set (EuclideanSpace ℝ (Fin d))) volume := integrableOn_const R.volume_ne_top
      calc (Real.logb 2 (1 / D₀) + C_blo + 1) * R.vol
        _ = ∫ _ in (R : Set (EuclideanSpace ℝ (Fin d))),
              (Real.logb 2 (1 / D₀) + C_blo + 1) := by
            rw [setIntegral_const, Measure.real_def, R.toReal_volume_eq, smul_eq_mul, mul_comm]
        _ ≤ ∫ x in (R : Set (EuclideanSpace ℝ (Fin d))), f x :=
            integral_mono_ae hc_int hint_f (hnot.mono fun _ h ↦ (not_le.mp h).le)
    have havg_gt : Real.logb 2 (1 / D₀) + C_blo + 1 ≤
        ⨍ x in (R : Set (EuclideanSpace ℝ (Fin d))), f x := by
      rw [setAverage_eq, Measure.real_def, R.toReal_volume_eq, smul_eq_mul]
      calc Real.logb 2 (1 / D₀) + C_blo + 1
        _ = R.vol⁻¹ * ((Real.logb 2 (1 / D₀) + C_blo + 1) * R.vol) := by
            field_simp [R.vol_ne_zero]
        _ ≤ R.vol⁻¹ * ∫ x in (R : Set (EuclideanSpace ℝ (Fin d))), f x :=
            mul_le_mul_of_nonneg_left hint_gt (inv_nonneg.mpr R.vol_pos.le)
    have hlog_inv : Real.logb 2 (1 / D₀) = -Real.logb 2 D₀ := by rw [one_div, Real.logb_inv]
    linarith
  have hess : Real.logb 2 (1 / D₀) ≤
      essInf f (volume.restrict (R : Set (EuclideanSpace ℝ (Fin d)))) :=
    le_essInf_of_ae_le (Real.logb 2 (1 / D₀)) hf_ae_lb hcobdd
  have hlog_inv : Real.logb 2 (1 / D₀) = -Real.logb 2 D₀ := by rw [one_div, Real.logb_inv]
  linarith

end ForwardDirection

section ConverseDirection

variable {d : ℕ} [NeZero d]

/-- The $\mathrm{BLO}$ condition for $\log_2(1/\mathrm{dist}(\cdot, E))$ implies weak porosity. -/
theorem MemBLOLogInvDist.isWeaklyPorous {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : MemBLOLogInvDist E) : IsWeaklyPorous E := by
  classical
  obtain ⟨hE_ne, hE_vol, C, hC⟩ := hE
  have hd_pos : (0 : ℝ) < √(d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
  let C₀ : ℝ := max (essInfBoundConst d + Real.logb 2 (2 * √(d : ℝ)) + C) 1
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let ε : ℝ := 2 * C₀
  have hε_pos : 0 < ε := by positivity
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (Real.logb 2 (√(d : ℝ) * (2 : ℝ) ^ ε) + 1)
  have hm_ge1 : 1 ≤ m := by
    have hrhs_pos : 0 < √(d : ℝ) * (2 : ℝ) ^ ε :=
      mul_pos hd_pos (Real.rpow_pos_of_pos zero_lt_two ε)
    have hge1 : 1 ≤ √(d : ℝ) * (2 : ℝ) ^ ε := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ε := Real.one_le_rpow one_le_two hε_pos.le
      have h2 := sqrt_ge_one (d := d)
      nlinarith
    have hlog_nn : 0 ≤ Real.logb 2 (√(d : ℝ) * (2 : ℝ) ^ ε) :=
      Real.logb_nonneg one_lt_two hge1
    by_contra hm0
    have hm_zero : m = 0 := by omega
    rw [hm_zero, Nat.cast_zero] at hm_gt
    linarith
  have hm_pow : √(d : ℝ) * (2 : ℝ) ^ ε < (2 : ℝ) ^ m := by
    have hlt : Real.logb 2 (√(d : ℝ) * (2 : ℝ) ^ ε) < (m : ℝ) := by linarith
    have hpow := (Real.rpow_lt_rpow_left_iff one_lt_two).mpr hlt
    rw [Real.rpow_logb zero_lt_two one_lt_two.ne'
      (mul_pos hd_pos (Real.rpow_pos_of_pos zero_lt_two ε)), Real.rpow_natCast] at hpow
    exact hpow
  let δ : ℝ := (1 / (2 : ℝ) ^ m) ^ d
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt1 : δ < 1 := by
    have h2m : (1 : ℝ) < (2 : ℝ) ^ m := one_lt_pow₀ one_lt_two (by omega)
    have hbase : 1 / (2 : ℝ) ^ m < 1 := (div_lt_one (by positivity)).mpr h2m
    exact pow_lt_one₀ (by positivity) hbase (NeZero.ne d)
  refine ⟨hE_ne, 1 / 2, ⟨by norm_num, by norm_num⟩, δ, ⟨hδ_pos, hδ_lt1⟩, fun R ↦ ?_⟩
  obtain ⟨M, hM⟩ := R.isLargestFreeCube_of_volume_closure_eq_zero hE_vol
  by_cases hRE : ((R : Set (EuclideanSpace ℝ (Fin d))) ∩ E).Nonempty
  · obtain ⟨hint, havg⟩ := hC R
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.logb 2 (1 / Metric.infDist x E)
    let L : ℝ := Real.logb 2 (1 / M.side) - Real.logb 2 (2 * √(d : ℝ))
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ f x - L
    have hess := largestFree_logb_sub_essInf_abs_lt R hE_vol hRE hM
    have hess_le : essInf f (volume.restrict (R : Set (EuclideanSpace ℝ (Fin d)))) ≤
        Real.logb 2 (1 / M.side) + essInfBoundConst d := by
      linarith [(abs_lt.mp hess).1]
    have hg_nn : 0 ≤ᵐ[volume.restrict (R : Set (EuclideanSpace ℝ (Fin d)))] g :=
      (ae_restrict_of_ae (compl_mem_ae_iff.mpr hE_vol)).mp
        ((ae_restrict_mem R.measurableSet).mono fun x hxR hxcl ↦
          sub_nonneg.mpr (largestFree_lower_bound_on_sdiff R hRE hM ⟨hxR, hxcl⟩))
    have hconst_L : IntegrableOn (fun _ ↦ L) (R : Set (EuclideanSpace ℝ (Fin d))) volume :=
      integrableOn_const R.volume_ne_top
    have hg_int : Integrable g (volume.restrict (R : Set (EuclideanSpace ℝ (Fin d)))) :=
      hint.sub hconst_L
    have hg_integral_le : ∫ x in (R : Set (EuclideanSpace ℝ (Fin d))), g x ≤ C₀ * R.vol := by
      have havg_f_le : ⨍ x in (R : Set (EuclideanSpace ℝ (Fin d))), f x ≤
          Real.logb 2 (1 / M.side) + essInfBoundConst d + C := by linarith
      have havg_g_le : ⨍ x in (R : Set (EuclideanSpace ℝ (Fin d))), g x ≤ C₀ := by
        have heq : (⨍ x in (R : Set (EuclideanSpace ℝ (Fin d))), g x) =
            (⨍ x in (R : Set (EuclideanSpace ℝ (Fin d))), f x) - L := by
          simp_rw [setAverage_eq, Measure.real_def, R.toReal_volume_eq, smul_eq_mul]
          rw [integral_sub hint hconst_L, setIntegral_const, Measure.real_def,
            R.toReal_volume_eq, smul_eq_mul, mul_sub, ← mul_assoc,
            inv_mul_cancel₀ R.vol_ne_zero, one_mul]
        have hC₀_ge : essInfBoundConst d + Real.logb 2 (2 * √(d : ℝ)) + C ≤ C₀ := le_max_left _ _
        dsimp [L] at heq
        linarith
      rw [setAverage_eq, Measure.real_def, R.toReal_volume_eq, smul_eq_mul] at havg_g_le
      calc ∫ x in (R : Set (EuclideanSpace ℝ (Fin d))), g x
        _ = R.vol * (R.vol⁻¹ * ∫ x in (R : Set (EuclideanSpace ℝ (Fin d))), g x) := by
            rw [← mul_assoc, mul_inv_cancel₀ R.vol_ne_zero, one_mul]
        _ ≤ R.vol * C₀ := mul_le_mul_of_nonneg_left havg_g_le R.vol_pos.le
        _ = C₀ * R.vol := mul_comm _ _
    have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg hg_nn hg_int ε
    let B₁ : Set (EuclideanSpace ℝ (Fin d)) := (R : Set (EuclideanSpace ℝ (Fin d))) ∩ {x | ε ≤ g x}
    let A : Set (EuclideanSpace ℝ (Fin d)) :=
      ((R : Set (EuclideanSpace ℝ (Fin d))) \ closure E) ∩ {x | g x < ε}
    have hB₁_real : (volume.restrict (R : Set (EuclideanSpace ℝ (Fin d)))).real {x | ε ≤ g x} =
        (volume B₁).toReal := by
      rw [Measure.real_def, Measure.restrict_apply' R.measurableSet, Set.inter_comm]
    have hB₁_le : volume B₁ ≤ ENNReal.ofReal (R.vol / 2) := by
      have hreal_le : (volume B₁).toReal ≤ R.vol / 2 := by
        rw [← hB₁_real]
        have h1 : ε * (volume.restrict (R : Set (EuclideanSpace ℝ (Fin d)))).real {x | ε ≤ g x} ≤
            (ε / 2) * R.vol := by
          dsimp [ε]; linarith
        have h2 : ε * (volume.restrict (R : Set (EuclideanSpace ℝ (Fin d)))).real {x | ε ≤ g x} ≤
            ε * (R.vol / 2) := h1.trans_eq (by ring)
        exact le_of_mul_le_mul_left h2 hε_pos
      have hfin : volume B₁ ≠ ⊤ :=
        ((measure_mono Set.inter_subset_left).trans_lt R.volume_ne_top.lt_top).ne
      rw [← ENNReal.ofReal_toReal hfin]
      exact ENNReal.ofReal_le_ofReal hreal_le
    have hg_meas : Measurable g := (measurable_logb_div_infDist 1 E).sub measurable_const
    have hA_meas : MeasurableSet A :=
      (R.measurableSet.diff isClosed_closure.measurableSet).inter
        (measurableSet_lt hg_meas measurable_const)
    have hA_sub : A ⊆ (R : Set (EuclideanSpace ℝ (Fin d))) :=
      Set.inter_subset_left.trans Set.sdiff_subset
    have hdiff_sub : (R : Set (EuclideanSpace ℝ (Fin d))) \ A ⊆ B₁ ∪ closure E := by
      intro x ⟨hxR, hxA⟩
      by_cases hxcl : x ∈ closure E
      · exact .inr hxcl
      · exact .inl ⟨hxR, show ε ≤ g x from not_lt.mp fun hlt ↦ hxA ⟨⟨hxR, hxcl⟩, hlt⟩⟩
    have hA_lb : ENNReal.ofReal (R.vol / 2) ≤ volume A := by
      have hsplit : volume (R : Set (EuclideanSpace ℝ (Fin d))) =
          volume A + volume ((R : Set (EuclideanSpace ℝ (Fin d))) \ A) := by
        have h := measure_inter_add_sdiff (μ := volume) (R : Set (EuclideanSpace ℝ (Fin d))) hA_meas
        rw [inter_eq_right.mpr hA_sub] at h
        exact h.symm
      have hdiff_le :
          volume ((R : Set (EuclideanSpace ℝ (Fin d))) \ A) ≤ ENNReal.ofReal (R.vol / 2) :=
        calc volume ((R : Set (EuclideanSpace ℝ (Fin d))) \ A)
          _ ≤ volume (B₁ ∪ closure E) := measure_mono hdiff_sub
          _ ≤ volume B₁ + volume (closure E) := measure_union_le _ _
          _ = volume B₁ := by rw [hE_vol, add_zero]
          _ ≤ ENNReal.ofReal (R.vol / 2) := hB₁_le
      have hcomb : ENNReal.ofReal (R.vol / 2) + ENNReal.ofReal (R.vol / 2) ≤
          volume A + ENNReal.ofReal (R.vol / 2) := by
        calc ENNReal.ofReal (R.vol / 2) + ENNReal.ofReal (R.vol / 2)
          _ = ENNReal.ofReal R.vol := by
              rw [← ENNReal.ofReal_add (half_pos R.vol_pos).le (half_pos R.vol_pos).le, add_halves]
          _ = volume (R : Set (EuclideanSpace ℝ (Fin d))) := R.volume_eq.symm
          _ = volume A + volume ((R : Set (EuclideanSpace ℝ (Fin d))) \ A) := hsplit
          _ ≤ volume A + ENNReal.ofReal (R.vol / 2) := add_le_add (le_refl _) hdiff_le
      exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hcomb
    let j : ℕ := R.dyadicLevelOf M + m
    let F : Finset (Cube d) := (R.dyadicLevelFinset j).filter
      fun Q ↦ (A ∩ (Q : Set (EuclideanSpace ℝ (Fin d)))).Nonempty
    have hQ_side : ∀ Q ∈ R.dyadicLevelFinset j, Q.side = M.side / (2 : ℝ) ^ m := fun Q hQ ↦ by
      rw [R.mem_dyadicLevelFinset] at hQ
      rcases hQ with ⟨k, rfl⟩
      rw [Cube.subcube_side, Cube.side_eq_of_mem_dyadicDecomp hM.1, pow_add, div_div]
    refine ⟨F, ?_, ?_, M, hM, ?_, ?_⟩
    · intro Q hQ
      have hmem := (Finset.mem_filter.mp hQ).1
      have hhit := (Finset.mem_filter.mp hQ).2
      have hQD : Q ∈ R.dyadicDecomp :=
        Cube.mem_dyadicDecomp_iff.mpr ⟨j, (R.mem_dyadicLevelFinset j Q).mp hmem⟩
      refine ⟨hQD, Set.disjoint_left.mpr fun y hyQ hyE ↦ ?_⟩
      obtain ⟨x, hxA, hxQ⟩ := hhit
      have hx_inf : 0 < Metric.infDist x E :=
        infDist_pos_of_notMem_closure hE_ne hxA.1.2
      have hlog_lt : Real.logb 2 (1 / Metric.infDist x E) < Real.logb 2 ((2 : ℝ) ^ ε / M.side) := by
        have h2s_ge : (0 : ℝ) ≤ Real.logb 2 (2 * √(d : ℝ)) :=
          Real.logb_nonneg one_lt_two two_sqrt_gt_one.le
        have hg_lt : f x - L < ε := hxA.2
        have h1 : f x < Real.logb 2 (1 / M.side) + ε := by dsimp [L] at hg_lt; linarith
        have heq : Real.logb 2 (1 / M.side) + ε = Real.logb 2 ((2 : ℝ) ^ ε / M.side) := by
          rw [Real.logb_div (Real.rpow_pos_of_pos zero_lt_two ε).ne' M.side_pos.ne',
            Real.logb_rpow zero_lt_two one_lt_two.ne', Real.logb_div one_ne_zero M.side_pos.ne',
            Real.logb_one]
          ring
        exact h1.trans_eq heq
      have hratio_lt : 1 / Metric.infDist x E < (2 : ℝ) ^ ε / M.side :=
        (Real.logb_lt_logb_iff one_lt_two (one_div_pos.mpr hx_inf)
          (div_pos (Real.rpow_pos_of_pos zero_lt_two ε) M.side_pos)).mp hlog_lt
      have hinf_gt : M.side / (2 : ℝ) ^ ε < Metric.infDist x E := by
        rw [div_lt_div_iff₀ hx_inf M.side_pos] at hratio_lt
        exact (div_lt_iff₀ (Real.rpow_pos_of_pos zero_lt_two ε)).mpr (by linarith)
      have hdist_lt : dist x y < M.side / (2 : ℝ) ^ ε := by
        have hdistQ := Q.dist_lt_of_mem hxQ hyQ
        rw [hQ_side Q hmem] at hdistQ
        have hle : √(d : ℝ) * (M.side / (2 : ℝ) ^ m) ≤ M.side / (2 : ℝ) ^ ε := by
          rw [show √(d : ℝ) * (M.side / (2 : ℝ) ^ m) =
              M.side * (√(d : ℝ) / (2 : ℝ) ^ m) by ring,
            div_eq_mul_inv M.side ((2 : ℝ) ^ ε)]
          refine mul_le_mul_of_nonneg_left ?_ M.side_pos.le
          rw [div_le_iff₀ (pow_pos zero_lt_two m), inv_mul_eq_div]
          exact (le_div_iff₀ (Real.rpow_pos_of_pos zero_lt_two ε)).mpr hm_pow.le
        exact hdistQ.trans_le hle
      exact (hinf_gt.trans_le (Metric.infDist_le_dist_of_mem hyE)).not_gt hdist_lt
    · intro Q₁ hQ₁ Q₂ hQ₂ hne
      have hm₁ := (R.mem_dyadicLevelFinset j Q₁).mp (Finset.mem_filter.mp (Finset.mem_coe.mp hQ₁)).1
      have hm₂ := (R.mem_dyadicLevelFinset j Q₂).mp (Finset.mem_filter.mp (Finset.mem_coe.mp hQ₂)).1
      exact R.pairwiseDisjoint_dyadicLevel j hm₁ hm₂ hne
    · intro Q hQ
      have hmem := (Finset.mem_filter.mp hQ).1
      change δ * M.vol ≤ Q.side ^ d
      rw [hQ_side Q hmem, div_pow, ← one_div_mul_eq_div]
      change ((1 / (2 : ℝ) ^ m) ^ d) * M.side ^ d ≤ (1 / ((2 : ℝ) ^ m) ^ d) * M.side ^ d
      rw [one_div_pow]
    · have hcov : A ⊆ ⋃ Q ∈ F, (Q : Set (EuclideanSpace ℝ (Fin d))) := fun x hxA ↦ by
        let Q := R.subcube j (R.dyadicIndex j x)
        have hQL : Q ∈ R.dyadicLevelFinset j := (R.mem_dyadicLevelFinset j Q).mpr ⟨_, rfl⟩
        have hxQ : x ∈ (Q : Set (EuclideanSpace ℝ (Fin d))) :=
          R.mem_subcube_dyadicIndex j (hA_sub hxA)
        exact mem_biUnion (Finset.mem_filter.mpr ⟨hQL, ⟨x, hxA, hxQ⟩⟩) hxQ
      have hdisj_F : (F : Set (Cube d)).PairwiseDisjoint
          (fun Q : Cube d ↦ (Q : Set (EuclideanSpace ℝ (Fin d)))) := fun Q₁ hQ₁ Q₂ hQ₂ hne ↦
        R.pairwiseDisjoint_dyadicLevel j
          ((R.mem_dyadicLevelFinset j Q₁).mp (Finset.mem_filter.mp hQ₁).1)
          ((R.mem_dyadicLevelFinset j Q₂).mp (Finset.mem_filter.mp hQ₂).1) hne
      have hmeas_le : ENNReal.ofReal ((1 / 2 : ℝ) * R.vol) ≤ ENNReal.ofReal (∑ Q ∈ F, Q.vol) := by
        calc ENNReal.ofReal ((1 / 2 : ℝ) * R.vol) = ENNReal.ofReal (R.vol / 2) := by ring_nf
          _ ≤ volume A := hA_lb
          _ ≤ volume (⋃ Q ∈ F, (Q : Set (EuclideanSpace ℝ (Fin d)))) := measure_mono hcov
          _ = ∑ Q ∈ F, volume (Q : Set (EuclideanSpace ℝ (Fin d))) :=
              measure_biUnion_finset hdisj_F fun Q _ ↦ Q.measurableSet
          _ = ENNReal.ofReal (∑ Q ∈ F, Q.vol) := by
              simp_rw [Cube.volume_eq]
              exact (ENNReal.ofReal_sum_of_nonneg fun Q _ ↦ Q.vol_pos.le).symm
      exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun Q _ ↦ Q.vol_pos.le)).mp hmeas_le
  · rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hRE
    have hM_le : M.vol ≤ R.vol := by
      have hMR : M.side ≤ R.side := by
        rw [Cube.side_eq_of_mem_dyadicDecomp hM.1]
        exact div_le_self R.side_pos.le (one_le_pow₀ one_le_two)
      exact pow_le_pow_left₀ M.side_pos.le hMR d
    refine ⟨{R}, ?_, by simp, M, hM, ?_, ?_⟩
    · intro Q hQ; rw [Finset.mem_singleton.mp hQ]; exact ⟨R.self_mem_dyadicDecomp, hRE⟩
    · intro Q hQ; rw [Finset.mem_singleton.mp hQ]
      nlinarith [hδ_lt1, M.vol_pos]
    · simp only [Finset.sum_singleton]; nlinarith [R.vol_pos]

end ConverseDirection

section BLOEquivalence

variable {d : ℕ} [NeZero d]

/-- A subset $E \subset \mathbb{R}^d$ is weakly porous if and only if
$\log_2(1/\mathrm{dist}(\cdot, E))$ belongs to $\mathrm{BLO}(\mathbb{R}^d)$. -/
theorem memBLOLogInvDist_iff_isWeaklyPorous {E : Set (EuclideanSpace ℝ (Fin d))} :
    MemBLOLogInvDist E ↔ IsWeaklyPorous E :=
  ⟨MemBLOLogInvDist.isWeaklyPorous, IsWeaklyPorous.memBLOLogInvDist⟩

end BLOEquivalence

end Papers.arxiv_2407_03675
