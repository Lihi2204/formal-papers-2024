module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sebastian Allmeier and Nicolas Gast,
"Accuracy of the Graphon Mean Field Approximation for Interacting Particle Systems",
arXiv:2405.08623 (v1), https://arxiv.org/abs/2405.08623v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2405_08623/README.md.
-/

public import Papers.arxiv_2405_08623.MeanFieldODE
public import Papers.arxiv_2405_08623.ParticleSystem

import Mathlib.MeasureTheory.Integral.Indicator

/-!
# Orthogonal Cell Projections and Localized Spike-Smooth Drift Estimates

Orthogonal cell-indicator projections on `UnitIocL2` and `GraphonStateL2 S`, Pythagorean norm
decompositions across disjoint uniform cells `iocCell N k`, localized `L¹`-to-`L²` bounds, and
commutation and localization estimates for `graphonUniCLM`, `graphonPairBilin`, and
`graphonDriftDerivCLM` for Allmeier and Gast (`arXiv:2405.08623v1`).

## Main declarations

- **Orthogonal cell projections**: `cellProjUnitCLM`, `cellComplUnitCLM`, `cellProjCLM`,
  `cellComplCLM`, `coeFn_cellProjUnitCLM`, `coeFn_cellComplUnitCLM`,
  `cellProjCLM_add_cellComplCLM`, `norm_cellProjCLM_le_one`, `norm_cellComplCLM_le_one`,
  `cellComplCLM_stateStepL2_basisStepState`, `cellComplCLM_stateStepL2_basisStepState_sub`,
  `inner_cellProjCLM_eq_zero_of_ne`, `norm_sq_sum_cellProjCLM`, `norm_sum_cellProjCLM_le`.
- **Localized `L¹`-to-`L²` and drift-localization bounds**:
  `integral_abs_le_cellProjUnit_add_cellComplUnit`,
  `integral_abs_le_sqrt_inv_mul_norm_add_cellComplUnit`, `cellComplCLM_graphonUniCLM`,
  `cellComplCLM_graphonPairBilin_left`, `norm_graphonUniCLM_le`, `norm_graphonPairBilin_le`,
  `norm_graphonPairBilin_le_localized`, `norm_cellComplCLM_graphonPairBilin_le`,
  `norm_cellComplCLM_graphonPairBilin_self_le`, `norm_cellComplCLM_graphonDriftDerivCLM_le`.

## Source correspondence

- `arXiv:2405.08623v1`, Section 2.4 and Appendix A.2: uniform cell support of
  single-particle basis jumps `basisStepState k s` and orthogonal decomposition across `k : Fin N`.
- `arXiv:2405.08623v1`, Section 6.1: localized estimates on `graphonUniCLM`, `graphonPairBilin`,
  and `graphonDriftDerivCLM`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_08623

open Finset Function MeasureTheory Set

/-! ### 1. Orthogonal Cell Projections on `UnitIocL2` and `GraphonStateL2 S` -/

private lemma memLp_cellInd (N : ℕ) (k : Fin N) (f : UnitIocL2) :
    MemLp ((iocCell N k).indicator f) 2 unitIocMeasure :=
  MemLp.indicator (measurableSet_iocCell N k).nullMeasurableSet (Lp.memLp f)

/-- Orthogonal projection on `UnitIocL2` restricting `f` to `iocCell N k`. -/
def cellProjUnitCLM (N : ℕ) (k : Fin N) : UnitIocL2 →L[ℝ] UnitIocL2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_cellInd N k f).toLp ((iocCell N k).indicator f)
      map_add' := fun f g ↦ by
        rw [Lp.ext_iff]
        filter_upwards [(memLp_cellInd N k (f + g)).coeFn_toLp, (memLp_cellInd N k f).coeFn_toLp,
          (memLp_cellInd N k g).coeFn_toLp, Lp.coeFn_add f g,
          Lp.coeFn_add ((memLp_cellInd N k f).toLp _)
            ((memLp_cellInd N k g).toLp _)] with u hfg hf hg ha1 ha2
        rw [hfg, ha2, Pi.add_apply, hf, hg]
        by_cases hu : u ∈ iocCell N k
        · simp only [hu, Set.indicator_of_mem, ha1, Pi.add_apply]
        · simp [hu]
      map_smul' := fun c f ↦ by
        rw [Lp.ext_iff]
        filter_upwards [(memLp_cellInd N k (c • f)).coeFn_toLp, (memLp_cellInd N k f).coeFn_toLp,
          Lp.coeFn_smul c f,
          Lp.coeFn_smul c ((memLp_cellInd N k f).toLp _)] with u hcf hf hs1 hs2
        rw [RingHom.id_apply, hcf, hs2, Pi.smul_apply, smul_eq_mul, hf]
        by_cases hu : u ∈ iocCell N k
        · simp only [hu, Set.indicator_of_mem, hs1, Pi.smul_apply, smul_eq_mul]
        · simp [hu] }
    1 fun f ↦ by
      refine le_of_sq_le_sq ?_ (mul_nonneg zero_le_one (norm_nonneg f))
      rw [one_mul, norm_sq_unitIocL2, norm_sq_unitIocL2]
      refine integral_mono_ae ((Lp.memLp _).integrable_sq) ((Lp.memLp f).integrable_sq) ?_
      filter_upwards [(memLp_cellInd N k f).coeFn_toLp] with u hcoe
      change ((memLp_cellInd N k f).toLp ((iocCell N k).indicator f) u) ^ 2 ≤ (f u) ^ 2
      rw [hcoe]; by_cases hu : u ∈ iocCell N k <;> simp [hu, sq_nonneg]

/-- Definitional unfolding of `cellProjUnitCLM`. -/
theorem cellProjUnitCLM_def (N : ℕ) (k : Fin N) (f : UnitIocL2) :
    cellProjUnitCLM N k f =
      (MemLp.indicator (measurableSet_iocCell N k).nullMeasurableSet (Lp.memLp f)).toLp
        ((iocCell N k).indicator f) := by rfl

/-- Complementary cell projection `I - cellProjUnitCLM N k` on `UnitIocL2`. -/
def cellComplUnitCLM (N : ℕ) (k : Fin N) : UnitIocL2 →L[ℝ] UnitIocL2 :=
  ContinuousLinearMap.id ℝ UnitIocL2 - cellProjUnitCLM N k
/-- Definitional unfolding of `cellComplUnitCLM`. -/
theorem cellComplUnitCLM_def (N : ℕ) (k : Fin N) :
    cellComplUnitCLM N k = ContinuousLinearMap.id ℝ UnitIocL2 - cellProjUnitCLM N k := by rfl
/-- Evaluation of `cellComplUnitCLM N k f` as `f - cellProjUnitCLM N k f`. -/
theorem cellComplUnitCLM_eq_sub (N : ℕ) (k : Fin N) (f : UnitIocL2) :
    cellComplUnitCLM N k f = f - cellProjUnitCLM N k f := by rfl

/-- Almost everywhere pointwise action of `cellProjUnitCLM N k` on `UnitIocL2`. -/
theorem coeFn_cellProjUnitCLM (N : ℕ) (k : Fin N) (f : UnitIocL2) :
    (cellProjUnitCLM N k f : ℝ → ℝ) =ᵐ[unitIocMeasure] (iocCell N k).indicator f := by
  rw [cellProjUnitCLM_def]
  exact (MemLp.indicator (measurableSet_iocCell N k).nullMeasurableSet (Lp.memLp f)).coeFn_toLp

/-- Almost everywhere pointwise action of `cellComplUnitCLM N k` on `UnitIocL2`. -/
theorem coeFn_cellComplUnitCLM (N : ℕ) (k : Fin N) (f : UnitIocL2) :
    (cellComplUnitCLM N k f : ℝ → ℝ) =ᵐ[unitIocMeasure] (iocCell N k)ᶜ.indicator f := by
  rw [cellComplUnitCLM_eq_sub]
  filter_upwards [Lp.coeFn_sub f (cellProjUnitCLM N k f), coeFn_cellProjUnitCLM N k f] with
    u hsub hp
  rw [hsub, Pi.sub_apply, hp]; by_cases hu : u ∈ iocCell N k <;> simp [hu]

/-- Decomposition `cellProjUnitCLM N k f + cellComplUnitCLM N k f = f` on `UnitIocL2`. -/
@[simp, grind =] theorem cellProjUnitCLM_add_cellComplUnitCLM (N : ℕ) (k : Fin N) (f : UnitIocL2) :
    cellProjUnitCLM N k f + cellComplUnitCLM N k f = f := by
  rw [cellComplUnitCLM_eq_sub, add_sub_cancel]

private lemma norm_sq_cellProjUnit_add_compl (N : ℕ) (k : Fin N) (f : UnitIocL2) :
    ‖cellProjUnitCLM N k f‖ ^ 2 + ‖cellComplUnitCLM N k f‖ ^ 2 = ‖f‖ ^ 2 := by
  rw [norm_sq_unitIocL2, norm_sq_unitIocL2, norm_sq_unitIocL2,
    ← integral_add ((Lp.memLp _).integrable_sq) ((Lp.memLp _).integrable_sq)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_cellProjUnitCLM N k f, coeFn_cellComplUnitCLM N k f] with u hp hc
  rw [hp, hc]; by_cases hu : u ∈ iocCell N k <;> simp [hu]

/-- `cellProjUnitCLM N k` is a contraction on `UnitIocL2`. -/
theorem norm_cellProjUnitCLM_apply_le (N : ℕ) (k : Fin N) (f : UnitIocL2) :
    ‖cellProjUnitCLM N k f‖ ≤ ‖f‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg f)
  linarith [norm_sq_cellProjUnit_add_compl N k f, sq_nonneg ‖cellComplUnitCLM N k f‖]

/-- `cellComplUnitCLM N k` is a contraction on `UnitIocL2`. -/
theorem norm_cellComplUnitCLM_apply_le (N : ℕ) (k : Fin N) (f : UnitIocL2) :
    ‖cellComplUnitCLM N k f‖ ≤ ‖f‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg f)
  linarith [norm_sq_cellProjUnit_add_compl N k f, sq_nonneg ‖cellProjUnitCLM N k f‖]

/-- Coordinatewise orthogonal projection onto `iocCell N k` on `GraphonStateL2 S`. -/
def cellProjCLM {S : Type*} (N : ℕ) (k : Fin N) :
    GraphonStateL2 S →L[ℝ] GraphonStateL2 S :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : S ↦ UnitIocL2)).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi fun s ↦
      (cellProjUnitCLM N k).comp (PiLp.proj 2 (fun _ : S ↦ UnitIocL2) s))
/-- Definitional unfolding of `cellProjCLM`. -/
theorem cellProjCLM_def {S : Type*} (N : ℕ) (k : Fin N) :
    cellProjCLM (S := S) N k =
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : S ↦ UnitIocL2)).symm.toContinuousLinearMap).comp
        (ContinuousLinearMap.pi fun s ↦
          (cellProjUnitCLM N k).comp (PiLp.proj 2 (fun _ : S ↦ UnitIocL2) s)) := by rfl
/-- Coordinatewise evaluation of `cellProjCLM`. -/
@[simp, grind =] theorem cellProjCLM_apply {S : Type*} (N : ℕ) (k : Fin N)
    (x : GraphonStateL2 S) (s : S) : cellProjCLM N k x s = cellProjUnitCLM N k (x s) := by rfl

/-- Complementary cell projection `I - cellProjCLM N k` on `GraphonStateL2 S`. -/
def cellComplCLM {S : Type*} [Fintype S] (N : ℕ) (k : Fin N) :
    GraphonStateL2 S →L[ℝ] GraphonStateL2 S :=
  ContinuousLinearMap.id ℝ (GraphonStateL2 S) - cellProjCLM N k
/-- Definitional unfolding of `cellComplCLM`. -/
theorem cellComplCLM_def {S : Type*} [Fintype S] (N : ℕ) (k : Fin N) :
    cellComplCLM (S := S) N k =
      ContinuousLinearMap.id ℝ (GraphonStateL2 S) - cellProjCLM N k := by rfl
/-- Evaluation of `cellComplCLM N k x` as `x - cellProjCLM N k x`. -/
theorem cellComplCLM_eq_sub {S : Type*} [Fintype S] (N : ℕ) (k : Fin N) (x : GraphonStateL2 S) :
    cellComplCLM N k x = x - cellProjCLM N k x := by rfl
/-- Coordinatewise evaluation of `cellComplCLM`. -/
@[simp, grind =] theorem cellComplCLM_apply {S : Type*} [Fintype S] (N : ℕ) (k : Fin N)
    (x : GraphonStateL2 S) (s : S) : cellComplCLM N k x s = cellComplUnitCLM N k (x s) := by rfl

/-- Decomposition `cellProjCLM N k x + cellComplCLM N k x = x` on `GraphonStateL2 S`. -/
@[simp, grind =] theorem cellProjCLM_add_cellComplCLM {S : Type*} [Fintype S] (N : ℕ) (k : Fin N)
    (x : GraphonStateL2 S) : cellProjCLM N k x + cellComplCLM N k x = x := by
  rw [cellComplCLM_eq_sub, add_sub_cancel]

/-- Idempotence of `cellProjCLM N k`. -/
@[simp, grind =] theorem cellProjCLM_idem {S : Type*} (N : ℕ) (k : Fin N)
    (x : GraphonStateL2 S) : cellProjCLM N k (cellProjCLM N k x) = cellProjCLM N k x := by
  ext s : 1; rw [cellProjCLM_apply, cellProjCLM_apply, Lp.ext_iff]
  filter_upwards [coeFn_cellProjUnitCLM N k (cellProjUnitCLM N k (x s)),
    coeFn_cellProjUnitCLM N k (x s)] with u h1 h2
  rw [h1]; by_cases hu : u ∈ iocCell N k <;> simp [hu, h2]
/-- Annihilation `cellComplCLM N k (cellProjCLM N k x) = 0`. -/
@[simp, grind =] theorem cellComplCLM_cellProjCLM {S : Type*} [Fintype S] (N : ℕ) (k : Fin N)
    (x : GraphonStateL2 S) : cellComplCLM N k (cellProjCLM N k x) = 0 := by
  rw [cellComplCLM_eq_sub, cellProjCLM_idem, sub_self]
/-- Annihilation `cellProjCLM N k (cellComplCLM N k x) = 0`. -/
@[simp, grind =] theorem cellProjCLM_cellComplCLM {S : Type*} [Fintype S] (N : ℕ) (k : Fin N)
    (x : GraphonStateL2 S) : cellProjCLM N k (cellComplCLM N k x) = 0 := by
  rw [cellComplCLM_eq_sub, map_sub, cellProjCLM_idem, sub_self]
/-- Idempotence of `cellComplCLM N k`. -/
@[simp, grind =] theorem cellComplCLM_idem {S : Type*} [Fintype S] (N : ℕ) (k : Fin N)
    (x : GraphonStateL2 S) : cellComplCLM N k (cellComplCLM N k x) = cellComplCLM N k x := by
  rw [cellComplCLM_eq_sub (x := cellComplCLM N k x), cellProjCLM_cellComplCLM, sub_zero]

/-- Pythagorean norm identity for `cellProjCLM` and `cellComplCLM` on `GraphonStateL2 S`. -/
theorem norm_sq_cellProjCLM_add_norm_sq_cellComplCLM {S : Type*} [Fintype S] (N : ℕ) (k : Fin N)
    (x : GraphonStateL2 S) : ‖cellProjCLM N k x‖ ^ 2 + ‖cellComplCLM N k x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ ↦ norm_sq_cellProjUnit_add_compl N k (x s)

/-- `cellProjCLM N k` is a contraction on `GraphonStateL2 S`. -/
theorem norm_cellProjCLM_apply_le {S : Type*} [Fintype S] (N : ℕ) (k : Fin N)
    (x : GraphonStateL2 S) : ‖cellProjCLM N k x‖ ≤ ‖x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg x)
  linarith [norm_sq_cellProjCLM_add_norm_sq_cellComplCLM N k x, sq_nonneg ‖cellComplCLM N k x‖]
/-- Operator norm bound `‖cellProjCLM N k‖ ≤ 1` on `GraphonStateL2 S`. -/
theorem norm_cellProjCLM_le_one {S : Type*} [Fintype S] (N : ℕ) (k : Fin N) :
    ‖cellProjCLM (S := S) N k‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa only [one_mul] using norm_cellProjCLM_apply_le N k x
/-- `cellComplCLM N k` is a contraction on `GraphonStateL2 S`. -/
theorem norm_cellComplCLM_apply_le {S : Type*} [Fintype S] (N : ℕ) (k : Fin N)
    (x : GraphonStateL2 S) : ‖cellComplCLM N k x‖ ≤ ‖x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg x)
  linarith [norm_sq_cellProjCLM_add_norm_sq_cellComplCLM N k x, sq_nonneg ‖cellProjCLM N k x‖]
/-- Operator norm bound `‖cellComplCLM N k‖ ≤ 1` on `GraphonStateL2 S`. -/
theorem norm_cellComplCLM_le_one {S : Type*} [Fintype S] (N : ℕ) (k : Fin N) :
    ‖cellComplCLM (S := S) N k‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa only [one_mul] using norm_cellComplCLM_apply_le N k x

/-- The step lift of `basisStepState k s` has zero `k`-th cell complement. -/
@[simp, grind =] theorem cellComplCLM_stateStepL2_basisStepState {S : Type*} [Fintype S]
    [DecidableEq S] (N : ℕ) (k : Fin N) (s : S) :
    cellComplCLM N k (stateStepL2 (basisStepState k s)) = 0 := by
  ext t : 1; rw [cellComplCLM_apply, stateStepL2_apply, Lp.ext_iff]
  filter_upwards [coeFn_cellComplUnitCLM N k (vecStepL2 (fun k' ↦ basisStepState k s k' t)),
    coeFn_vecStepL2 (fun k' ↦ basisStepState k s k' t),
    Lp.coeFn_zero ℝ 2 unitIocMeasure] with u hc hv hz
  change cellComplUnitCLM N k (vecStepL2 (fun k' ↦ basisStepState k s k' t)) u = (0 : UnitIocL2) u
  rw [hc, hz, Pi.zero_apply]
  by_cases huk : u ∈ iocCell N k
  · simp [huk]
  · simp only [Set.mem_compl_iff, huk, not_false_eq_true, Set.indicator_of_mem, hv, vecStepFun_def]
    exact Finset.sum_eq_zero fun k' _ ↦ by by_cases hk' : k' = k <;> simp [hk', huk]
/-- Single-particle jump differences `basisStepState k s' - basisStepState k s` have zero
complement outside `iocCell N k`. -/
theorem cellComplCLM_stateStepL2_basisStepState_sub {S : Type*} [Fintype S] [DecidableEq S]
    (N : ℕ) (k : Fin N) (s s' : S) :
    cellComplCLM N k (stateStepL2 (basisStepState k s' - basisStepState k s)) = 0 := by
  rw [stateStepL2_sub, map_sub, cellComplCLM_stateStepL2_basisStepState,
    cellComplCLM_stateStepL2_basisStepState, sub_self]

private lemma inner_cellProjUnit_eq_zero_of_ne {N : ℕ} {k l : Fin N} (hkl : k ≠ l)
    (f g : UnitIocL2) : inner ℝ (cellProjUnitCLM N k f) (cellProjUnitCLM N l g) = 0 := by
  rw [inner_unitIocL2]
  have hae : (fun u ↦ cellProjUnitCLM N k f u * cellProjUnitCLM N l g u) =ᵐ[unitIocMeasure]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [coeFn_cellProjUnitCLM N k f, coeFn_cellProjUnitCLM N l g] with u hk hl
    rw [hk, hl]
    by_cases huk : u ∈ iocCell N k
    · simp [huk, Set.disjoint_left.mp (disjoint_iocCell hkl) huk]
    · simp [huk]
  rw [integral_congr_ae hae, integral_zero]

/-- Pairwise orthogonality of `cellProjCLM N k x` and `cellProjCLM N l y` for `k ≠ l`. -/
theorem inner_cellProjCLM_eq_zero_of_ne {S : Type*} [Fintype S] {N : ℕ} {k l : Fin N}
    (hkl : k ≠ l) (x y : GraphonStateL2 S) :
    inner ℝ (cellProjCLM N k x) (cellProjCLM N l y) = 0 := by
  rw [inner_graphonStateL2]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [← inner_unitIocL2, cellProjCLM_apply, cellProjCLM_apply]
  exact inner_cellProjUnit_eq_zero_of_ne hkl (x s) (y s)

/-- Exact Pythagorean identity for sums of pairwise orthogonal cell projections across `Fin N`. -/
theorem norm_sq_sum_cellProjCLM {S : Type*} [Fintype S] (N : ℕ)
    (V : Fin N → GraphonStateL2 S) :
    ‖∑ k : Fin N, cellProjCLM N k (V k)‖ ^ 2 = ∑ k : Fin N, ‖cellProjCLM N k (V k)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single k]
  · exact real_inner_self_eq_norm_sq _
  · exact fun l _ hlk ↦ inner_cellProjCLM_eq_zero_of_ne hlk.symm (V k) (V l)
  · exact fun hk ↦ absurd (Finset.mem_univ k) hk

/-- Square-root Pythagorean bound when each projected piece has norm at most `B`. -/
theorem norm_sum_cellProjCLM_le_of_proj_le {S : Type*} [Fintype S] (N : ℕ)
    (V : Fin N → GraphonStateL2 S) {B : ℝ} (hB : 0 ≤ B)
    (hV : ∀ k : Fin N, ‖cellProjCLM N k (V k)‖ ≤ B) :
    ‖∑ k : Fin N, cellProjCLM N k (V k)‖ ≤ Real.sqrt (N : ℝ) * B := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) hB)
  rw [norm_sq_sum_cellProjCLM, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  exact (Finset.sum_le_card_nsmul Finset.univ _ (B ^ 2) fun k _ ↦
    pow_le_pow_left₀ (norm_nonneg _) (hV k) 2).trans_eq (by simp [nsmul_eq_mul])
/-- Square-root Pythagorean bound `‖∑ k, cellProjCLM N k (V k)‖ ≤ √N * B` when `‖V k‖ ≤ B`. -/
theorem norm_sum_cellProjCLM_le {S : Type*} [Fintype S] (N : ℕ)
    (V : Fin N → GraphonStateL2 S) {B : ℝ} (hB : 0 ≤ B) (hV : ∀ k : Fin N, ‖V k‖ ≤ B) :
    ‖∑ k : Fin N, cellProjCLM N k (V k)‖ ≤ Real.sqrt (N : ℝ) * B :=
  norm_sum_cellProjCLM_le_of_proj_le N V hB fun k ↦
    (norm_cellProjCLM_apply_le N k (V k)).trans (hV k)

/-! ### 2. Localized `L¹`-to-`L²` Bounds and Commutation with Drift Operators -/

private lemma integral_abs_cellProjUnit_le (N : ℕ) (k : Fin N) (f : UnitIocL2) :
    ∫ v, |cellProjUnitCLM N k f v| ∂unitIocMeasure ≤
      Real.sqrt ((N : ℝ)⁻¹) * ‖cellProjUnitCLM N k f‖ := by
  let g : UnitIocL2 := cellProjUnitCLM N k f
  let indFun : ℝ → ℝ := (iocCell N k).indicator (fun _ ↦ (1 : ℝ))
  have hind_meas : AEStronglyMeasurable indFun unitIocMeasure :=
    (measurable_const.indicator (measurableSet_iocCell N k)).aestronglyMeasurable
  have hind_bdd : ∀ᵐ v ∂unitIocMeasure, ‖indFun v‖ ≤ (1 : ℝ) :=
    Filter.Eventually.of_forall fun v ↦ by
      dsimp only [indFun]; by_cases hv : v ∈ iocCell N k <;> simp [hv]
  let indL2 : UnitIocL2 := toUnitIocL2 indFun hind_meas 1 hind_bdd
  have hind_norm : ‖indL2‖ = Real.sqrt ((N : ℝ)⁻¹) := by
    have hsq : ‖indL2‖ ^ 2 = (N : ℝ)⁻¹ := by
      rw [norm_sq_unitIocL2]
      have hae : (fun v ↦ (indL2 v) ^ 2) =ᵐ[unitIocMeasure] indFun := by
        filter_upwards [coeFn_toUnitIocL2 indFun hind_meas 1 hind_bdd] with v hv
        dsimp only [indFun] at hv ⊢; rw [hv]; by_cases hvk : v ∈ iocCell N k <;> simp [hvk]
      rw [integral_congr_ae hae, integral_indicator_const (1 : ℝ) (measurableSet_iocCell N k),
        measureReal_iocCell, smul_eq_mul, mul_one]
    nlinarith [norm_nonneg indL2, Real.sqrt_nonneg ((N : ℝ)⁻¹),
      Real.sq_sqrt (inv_nonneg.mpr (Nat.cast_nonneg N))]
  let absg : UnitIocL2 := (Lp.memLp g).abs.toLp (fun v ↦ |g v|)
  have habsg_norm : ‖absg‖ = ‖g‖ := by
    have hsq : ‖absg‖ ^ 2 = ‖g‖ ^ 2 := by
      rw [norm_sq_unitIocL2, norm_sq_unitIocL2]
      refine integral_congr_ae ((Lp.memLp g).abs.coeFn_toLp.mono fun v hv ↦ ?_)
      change (absg v) ^ 2 = (g v) ^ 2; have hv' : absg v = |g v| := hv; rw [hv', sq_abs]
    nlinarith [norm_nonneg absg, norm_nonneg g]
  have hint : ∫ v, |g v| ∂unitIocMeasure = inner ℝ indL2 absg := by
    rw [inner_unitIocL2]; refine integral_congr_ae ?_
    filter_upwards [coeFn_cellProjUnitCLM N k f, coeFn_toUnitIocL2 indFun hind_meas 1 hind_bdd,
      (Lp.memLp g).abs.coeFn_toLp] with v hg hind habs
    have habs' : absg v = |g v| := habs
    have hind' : indL2 v = indFun v := hind
    have hg' : g v = (iocCell N k).indicator f v := hg
    change |g v| = indL2 v * absg v
    rw [hind', habs', hg']; dsimp only [indFun]; by_cases hvk : v ∈ iocCell N k <;> simp [hvk]
  change ∫ v, |g v| ∂unitIocMeasure ≤ Real.sqrt ((N : ℝ)⁻¹) * ‖g‖
  rw [hint]
  exact (le_abs_self _).trans ((abs_real_inner_le_norm indL2 absg).trans_eq
    (by rw [hind_norm, habsg_norm]))

/-- Localized `L¹`-to-`L²` bound via `‖cellProjUnitCLM N k f‖` and `‖cellComplUnitCLM N k f‖`. -/
theorem integral_abs_le_cellProjUnit_add_cellComplUnit (N : ℕ) (k : Fin N) (f : UnitIocL2) :
    ∫ v, |f v| ∂unitIocMeasure ≤
      Real.sqrt ((N : ℝ)⁻¹) * ‖cellProjUnitCLM N k f‖ + ‖cellComplUnitCLM N k f‖ := by
  have hae : (fun v ↦ |f v|) =ᵐ[unitIocMeasure]
      fun v ↦ |cellProjUnitCLM N k f v| + |cellComplUnitCLM N k f v| := by
    filter_upwards [coeFn_cellProjUnitCLM N k f, coeFn_cellComplUnitCLM N k f] with v hp hc
    rw [hp, hc]; by_cases hv : v ∈ iocCell N k <;> simp [hv]
  rw [integral_congr_ae hae,
    integral_add (integrable_unitIocL2 _).abs (integrable_unitIocL2 _).abs]
  exact add_le_add (integral_abs_cellProjUnit_le N k f)
    (integral_abs_le_norm_unitIocL2 (cellComplUnitCLM N k f))
/-- Localized `L¹`-to-`L²` inequality `∫ |f| ≤ √(N⁻¹) * ‖f‖ + ‖cellComplUnitCLM N k f‖`. -/
theorem integral_abs_le_sqrt_inv_mul_norm_add_cellComplUnit (N : ℕ) (k : Fin N) (f : UnitIocL2) :
    ∫ v, |f v| ∂unitIocMeasure ≤
      Real.sqrt ((N : ℝ)⁻¹) * ‖f‖ + ‖cellComplUnitCLM N k f‖ :=
  (integral_abs_le_cellProjUnit_add_cellComplUnit N k f).trans <| add_le_add
    (mul_le_mul_of_nonneg_left (norm_cellProjUnitCLM_apply_le N k f) (Real.sqrt_nonneg _)) le_rfl

/-- `cellProjCLM N k` commutes with `graphonUniCLM rUni`. -/
theorem cellProjCLM_graphonUniCLM {S : Type*} [Fintype S] [DecidableEq S]
    {C_R : ℝ} {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsBoundedRates C_R rUni rPair) (N : ℕ) (k : Fin N) (z : GraphonStateL2 S) :
    cellProjCLM N k (graphonUniCLM rUni z) = graphonUniCLM rUni (cellProjCLM N k z) := by
  ext s : 1; rw [cellProjCLM_apply, Lp.ext_iff]
  filter_upwards [coeFn_cellProjUnitCLM N k (graphonUniCLM rUni z s), coeFn_graphonUniCLM hR z s,
    coeFn_graphonUniCLM hR (cellProjCLM N k z) s,
    ae_all_iff.mpr fun s' ↦ coeFn_cellProjUnitCLM N k (z s')] with u hp hu1 hu2 hpz
  rw [hp, hu2]
  by_cases huk : u ∈ iocCell N k
  · rw [Set.indicator_of_mem huk, hu1]
    exact Finset.sum_congr rfl fun s' _ ↦ by
      rw [cellProjCLM_apply, hpz s', Set.indicator_of_mem huk]
  · rw [Set.indicator_of_notMem huk]; symm; refine Finset.sum_eq_zero fun s' _ ↦ ?_
    rw [cellProjCLM_apply, hpz s', Set.indicator_of_notMem huk, mul_zero]
/-- `cellComplCLM N k` commutes with `graphonUniCLM rUni`. -/
theorem cellComplCLM_graphonUniCLM {S : Type*} [Fintype S] [DecidableEq S]
    {C_R : ℝ} {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsBoundedRates C_R rUni rPair) (N : ℕ) (k : Fin N) (z : GraphonStateL2 S) :
    cellComplCLM N k (graphonUniCLM rUni z) = graphonUniCLM rUni (cellComplCLM N k z) := by
  simp only [cellComplCLM_eq_sub, map_sub, cellProjCLM_graphonUniCLM hR]

/-- `cellProjCLM N k` commutes with the left argument of `graphonPairBilin`. -/
theorem cellProjCLM_graphonPairBilin_left {S : Type*} [Fintype S] [DecidableEq S]
    {C_R : ℝ} {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsBoundedRates C_R rUni rPair) {G : ℝ → ℝ → ℝ} (hG : IsBoundedKernelOnIoc G)
    (N : ℕ) (k : Fin N) (z x : GraphonStateL2 S) :
    cellProjCLM N k (graphonPairBilin rPair G z x) =
      graphonPairBilin rPair G (cellProjCLM N k z) x := by
  ext s : 1; rw [cellProjCLM_apply, Lp.ext_iff]
  filter_upwards [coeFn_cellProjUnitCLM N k (graphonPairBilin rPair G z x s),
    coeFn_graphonPairBilin hR hG z x s, coeFn_graphonPairBilin hR hG (cellProjCLM N k z) x s,
    ae_all_iff.mpr fun s' ↦ coeFn_cellProjUnitCLM N k (z s')] with u hp hp1 hp2 hpz
  rw [hp, hp2]
  by_cases huk : u ∈ iocCell N k
  · rw [Set.indicator_of_mem huk, hp1]
    exact Finset.sum_congr rfl fun s' _ ↦ by
      rw [cellProjCLM_apply, hpz s', Set.indicator_of_mem huk]
  · rw [Set.indicator_of_notMem huk]; symm; refine Finset.sum_eq_zero fun s' _ ↦ ?_
    rw [cellProjCLM_apply, hpz s', Set.indicator_of_notMem huk, zero_mul]
/-- `cellComplCLM N k` commutes with the left argument of `graphonPairBilin`. -/
theorem cellComplCLM_graphonPairBilin_left {S : Type*} [Fintype S] [DecidableEq S]
    {C_R : ℝ} {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsBoundedRates C_R rUni rPair) {G : ℝ → ℝ → ℝ} (hG : IsBoundedKernelOnIoc G)
    (N : ℕ) (k : Fin N) (z x : GraphonStateL2 S) :
    cellComplCLM N k (graphonPairBilin rPair G z x) =
      graphonPairBilin rPair G (cellComplCLM N k z) x := by
  simp only [cellComplCLM_eq_sub, map_sub, FunLike.coe_sub, Pi.sub_apply,
    cellProjCLM_graphonPairBilin_left hR hG]

/-! ### 3. Localized Bilinear and Linearized Drift Norm Estimates -/

private lemma integrable_sum_unitIoc {ι : Type*} (I : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ I, Integrable (f i) unitIocMeasure) :
    Integrable (fun u ↦ ∑ i ∈ I, f i u) unitIocMeasure := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a I)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma sum_sq_matrix_bound_loc {S : Type*} [Fintype S] [DecidableEq S] {C_R : ℝ}
    (_hC : 0 ≤ C_R) (s : S) :
    ∑ s' : S, (if s' = s then ((Finset.univ.erase s).card : ℝ) * C_R else C_R) ^ 2 ≤
      C_R ^ 2 * (Fintype.card S : ℝ) ^ 2 := by
  have hcard_er : ((Finset.univ.erase s).card : ℝ) + 1 = (Fintype.card S : ℝ) := by
    exact_mod_cast Finset.card_erase_add_one (Finset.mem_univ s)
  have hle_er : ((Finset.univ.erase s).card : ℝ) ≤ (Fintype.card S : ℝ) := by linarith
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
  simp only [↓reduceIte]
  have hrest : ∑ s' ∈ Finset.univ.erase s,
      (if s' = s then ((Finset.univ.erase s).card : ℝ) * C_R else C_R) ^ 2 =
      ((Finset.univ.erase s).card : ℝ) * C_R ^ 2 := by
    rw [Finset.sum_congr rfl fun s' hs' ↦ by
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hs')],
      Finset.sum_const, nsmul_eq_mul]
  rw [hrest, show (((Finset.univ.erase s).card : ℝ) * C_R) ^ 2 +
    ((Finset.univ.erase s).card : ℝ) * C_R ^ 2 = C_R ^ 2 * ((Finset.univ.erase s).card : ℝ) *
      (((Finset.univ.erase s).card : ℝ) + 1) by ring, hcard_er]
  exact (by gcongr : _ ≤ C_R ^ 2 * (Fintype.card S : ℝ) * (Fintype.card S : ℝ)).trans_eq (by ring)

private lemma abs_continuumPairMatrix_le_loc {S : Type*} [Fintype S] [DecidableEq S]
    {C_R : ℝ} {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsBoundedRates C_R rUni rPair) {u v : ℝ}
    (hu : u ∈ Set.Ioc (0 : ℝ) 1) (hv : v ∈ Set.Ioc (0 : ℝ) 1) (s s' sl : S) :
    |continuumPairMatrix rPair u v s s' sl| ≤
      if s' = s then ((Finset.univ.erase s).card : ℝ) * C_R else C_R := by
  have hRb := (isBoundedRates_iff C_R rUni rPair).mp hR
  simp only [continuumPairMatrix_apply]; split_ifs
  · rw [abs_neg]; exact (Finset.abs_sum_le_sum_abs _ _).trans <| by
      simpa only [nsmul_eq_mul] using
        Finset.sum_le_card_nsmul _ _ C_R fun st _ ↦ hRb.2.2.2.2 s st sl u hu v hv
  · exact hRb.2.2.2.2 s' s sl u hu v hv

private lemma isBoundedKernelOnIoc_pair_mul_loc {S : Type*} [Fintype S] [DecidableEq S]
    {C_R : ℝ} {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsBoundedRates C_R rUni rPair) {G : ℝ → ℝ → ℝ} (hG : IsBoundedKernelOnIoc G)
    (s s' sl : S) :
    IsBoundedKernelOnIoc (fun u v ↦ continuumPairMatrix rPair u v s s' sl * G u v) := by
  have hRb := (isBoundedRates_iff C_R rUni rPair).mp hR
  have hC : 0 ≤ C_R := hRb.1
  rcases (isBoundedKernelOnIoc_def G).mp hG with ⟨hGm, C_G, hCG, hGb⟩
  have hm : AEStronglyMeasurable
      (Function.uncurry (fun u v ↦ continuumPairMatrix rPair u v s s' sl))
      (unitIocMeasure.prod unitIocMeasure) := by
    have heq : Function.uncurry (fun u v ↦ continuumPairMatrix rPair u v s s' sl) =
        if s' = s then fun p : ℝ × ℝ ↦ -∑ st ∈ Finset.univ.erase s, rPair p.1 p.2 s st sl
        else Function.uncurry (fun u v ↦ rPair u v s' s sl) := by
      ext ⟨u, v⟩; simp only [Function.uncurry_apply_pair, continuumPairMatrix_apply]
      split_ifs <;> rfl
    rw [heq]; split_ifs
    · exact (Finset.aestronglyMeasurable_fun_sum _ fun st _ ↦ hRb.2.2.1 s st sl).neg
    · exact hRb.2.2.1 s' s sl
  refine ⟨hm.mul hGm, ((Fintype.card S : ℝ) * C_R + C_R) * C_G, by positivity, fun u hu v hv ↦ ?_⟩
  rw [abs_mul]; refine mul_le_mul ?_ (hGb u hu v hv) (abs_nonneg _) (by positivity)
  refine (abs_continuumPairMatrix_le_loc hR hu hv s s' sl).trans ?_
  have hcard : ((Finset.univ.erase s).card : ℝ) ≤ (Fintype.card S : ℝ) := by
    exact_mod_cast Finset.card_le_univ _
  split_ifs <;> linarith [mul_le_mul_of_nonneg_right hcard hC,
    mul_nonneg (Nat.cast_nonneg (Fintype.card S)) hC]

private lemma card_pow_le {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) (n : ℕ) :
    (n : ℝ) ^ p ≤ (n : ℝ) ^ q := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [zero_pow (by omega : p ≠ 0), zero_pow (by omega : q ≠ 0)]
  · exact pow_le_pow_right₀ (by exact_mod_cast hn) hpq

/-- Norm bound `‖graphonUniCLM rUni z‖ ≤ C_R * |S|² * ‖z‖` under `IsBoundedRates`. -/
theorem norm_graphonUniCLM_le {S : Type*} [Fintype S] [DecidableEq S]
    {C_R : ℝ} {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsBoundedRates C_R rUni rPair) (z : GraphonStateL2 S) :
    ‖graphonUniCLM rUni z‖ ≤ C_R * (Fintype.card S : ℝ) ^ 2 * ‖z‖ := by
  have hRb := (isBoundedRates_iff C_R rUni rPair).mp hR
  have hC : 0 ≤ C_R := hRb.1
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2]
  have hcoord : ∀ s : S, ‖graphonUniCLM rUni z s‖ ^ 2 ≤
      C_R ^ 2 * (Fintype.card S : ℝ) ^ 2 * ‖z‖ ^ 2 := fun s ↦ by
    set M_s : S → ℝ := fun s' ↦ if s' = s then ((Finset.univ.erase s).card : ℝ) * C_R else C_R
    rw [norm_sq_unitIocL2]
    have hae : ∀ᵐ u ∂unitIocMeasure, (graphonUniCLM rUni z s u) ^ 2 ≤
        C_R ^ 2 * (Fintype.card S : ℝ) ^ 2 * ∑ s' : S, (z s' u) ^ 2 := by
      filter_upwards [ae_mem_Ioc_unitIocMeasure, coeFn_graphonUniCLM hR z s] with u hu hcoe
      rw [hcoe, ← sq_abs]
      have habs : |∑ s' : S, continuumUniMatrix rUni u s s' * z s' u| ≤
          ∑ s' : S, M_s s' * |z s' u| :=
        (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun s' _ ↦ by
          rw [abs_mul]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          dsimp only [M_s]; simp only [continuumUniMatrix_apply]; split_ifs
          · rw [abs_neg]; exact (Finset.abs_sum_le_sum_abs _ _).trans <| by
              simpa only [nsmul_eq_mul] using
                Finset.sum_le_card_nsmul _ _ C_R fun st _ ↦ hRb.2.2.2.1 s st u hu
          · exact hRb.2.2.2.1 s' s u hu
      refine (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans
        ((Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _).trans ?_)
      simp_rw [sq_abs]
      exact mul_le_mul_of_nonneg_right (sum_sq_matrix_bound_loc hC s)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    refine (integral_mono_ae ((Lp.memLp _).integrable_sq)
      ((integrable_sum_unitIoc Finset.univ fun s' _ ↦ (Lp.memLp (z s')).integrable_sq).const_mul _)
      hae).trans_eq ?_
    rw [integral_const_mul,
      integral_finsetSum Finset.univ fun s' _ ↦ (Lp.memLp (z s')).integrable_sq]
    simp_rw [← norm_sq_unitIocL2, ← PiLp.norm_sq_eq_of_L2]
  refine (Finset.sum_le_card_nsmul Finset.univ _ _ fun s _ ↦ hcoord s).trans ?_
  rw [Finset.card_univ, nsmul_eq_mul,
    show (Fintype.card S : ℝ) * (C_R ^ 2 * (Fintype.card S : ℝ) ^ 2 * ‖z‖ ^ 2) =
      C_R ^ 2 * ‖z‖ ^ 2 * (Fintype.card S : ℝ) ^ 3 by ring]
  exact (mul_le_mul_of_nonneg_left (card_pow_le (p := 3) (q := 4) (by norm_num) (by norm_num) _)
    (by positivity)).trans_eq (by ring)

private lemma norm_graphonPairBilin_le_of_l1_bound {S : Type*} [Fintype S] [DecidableEq S]
    {C_R : ℝ} {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsBoundedRates C_R rUni rPair) {G : ℝ → ℝ → ℝ} (hG : IsWeightGraphon G)
    (x y : GraphonStateL2 S) {B : ℝ} (hB : 0 ≤ B)
    (hy : ∀ sl : S, ∫ v, |y sl v| ∂unitIocMeasure ≤ B) :
    ‖graphonPairBilin rPair G x y‖ ≤ C_R * (Fintype.card S : ℝ) ^ 3 * ‖x‖ * B := by
  have hC : 0 ≤ C_R := ((isBoundedRates_iff C_R rUni rPair).mp hR).1
  have hGb := hG.isBoundedKernelOnIoc
  have hG1 : ∀ u ∈ Set.Ioc (0 : ℝ) 1, ∀ v ∈ Set.Ioc (0 : ℝ) 1, |G u v| ≤ 1 := fun u hu v hv ↦ by
    have hmem := ((isWeightGraphon_def G).mp hG).2 u hu v hv
    exact abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩
  have hK := fun s s' sl ↦ isBoundedKernelOnIoc_pair_mul_loc hR hGb s s' sl
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2]
  have hcoord : ∀ s : S, ‖graphonPairBilin rPair G x y s‖ ^ 2 ≤
      C_R ^ 2 * (Fintype.card S : ℝ) ^ 4 * B ^ 2 * ‖x‖ ^ 2 := fun s ↦ by
    set M_s : S → ℝ := fun s' ↦ if s' = s then ((Finset.univ.erase s).card : ℝ) * C_R else C_R
    have hMs : ∀ s' : S, 0 ≤ M_s s' := fun s' ↦ by dsimp [M_s]; split_ifs <;> positivity
    rw [norm_sq_unitIocL2]
    have hae : ∀ᵐ u ∂unitIocMeasure, (graphonPairBilin rPair G x y s u) ^ 2 ≤
        C_R ^ 2 * (Fintype.card S : ℝ) ^ 4 * B ^ 2 * ∑ s' : S, (x s' u) ^ 2 := by
      filter_upwards [ae_mem_Ioc_unitIocMeasure, coeFn_graphonPairBilin hR hGb x y s,
        ae_all_iff.mpr fun s' ↦ ae_all_iff.mpr fun sl ↦
          ae_integrable_kernel_mul _ (hK s s' sl) (y sl)] with u hu hcoe hint
      rw [hcoe, ← sq_abs]
      have hI : ∀ s' : S,
          |∫ v, (∑ sl : S, continuumPairMatrix rPair u v s s' sl * G u v * y sl v)
            ∂unitIocMeasure| ≤ (Fintype.card S : ℝ) * M_s s' * B := fun s' ↦ by
        rw [integral_finsetSum Finset.univ fun sl _ ↦ hint s' sl]
        refine (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_card_nsmul Finset.univ _ (M_s s' * B) fun sl _ ↦ ?_).trans_eq ?_)
        · refine abs_integral_le_integral_abs.trans <|
            (integral_mono_ae (hint s' sl).abs ((integrable_unitIocL2 (y sl)).abs.const_mul _)
              (ae_unitIocMeasure_of_forall_mem_Ioc fun v hv ↦ ?_)).trans <|
              (integral_const_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hy sl) (hMs s'))
          dsimp only; rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right
            ((mul_le_mul (abs_continuumPairMatrix_le_loc hR hu hv s s' sl)
              (hG1 u hu v hv) (abs_nonneg _) (hMs s')).trans_eq (mul_one _)) (abs_nonneg _)
        · rw [Finset.card_univ, nsmul_eq_mul]; ring
      have habs : |∑ s' : S, x s' u * ∫ v,
            (∑ sl : S, continuumPairMatrix rPair u v s s' sl * G u v * y sl v) ∂unitIocMeasure| ≤
          ∑ s' : S, ((Fintype.card S : ℝ) * M_s s' * B) * |x s' u| :=
        (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun s' _ ↦ by
          rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hI s') (abs_nonneg _)
      refine (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans
        ((Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _).trans ?_)
      simp_rw [sq_abs]
      have hpull : ∑ s' : S, ((Fintype.card S : ℝ) * M_s s' * B) ^ 2 =
          (Fintype.card S : ℝ) ^ 2 * B ^ 2 * ∑ s' : S, (M_s s') ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s' _ ↦ by ring
      rw [hpull]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sum_sq_matrix_bound_loc hC s) (by positivity))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans_eq (by ring)
    refine (integral_mono_ae ((Lp.memLp _).integrable_sq)
      ((integrable_sum_unitIoc Finset.univ fun s' _ ↦ (Lp.memLp (x s')).integrable_sq).const_mul _)
      hae).trans_eq ?_
    rw [integral_const_mul,
      integral_finsetSum Finset.univ fun s' _ ↦ (Lp.memLp (x s')).integrable_sq]
    simp_rw [← norm_sq_unitIocL2, ← PiLp.norm_sq_eq_of_L2]
  refine (Finset.sum_le_card_nsmul Finset.univ _ _ fun s _ ↦ hcoord s).trans ?_
  rw [Finset.card_univ, nsmul_eq_mul,
    show (Fintype.card S : ℝ) * (C_R ^ 2 * (Fintype.card S : ℝ) ^ 4 * B ^ 2 * ‖x‖ ^ 2) =
      C_R ^ 2 * ‖x‖ ^ 2 * B ^ 2 * (Fintype.card S : ℝ) ^ 5 by ring]
  exact (mul_le_mul_of_nonneg_left (card_pow_le (p := 5) (q := 6) (by norm_num) (by norm_num) _)
    (by positivity)).trans_eq (by ring)

private lemma norm_coord_le_norm {S : Type*} [Fintype S] (x : GraphonStateL2 S) (s : S) :
    ‖x s‖ ≤ ‖x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg x)
  rw [PiLp.norm_sq_eq_of_L2]; exact Finset.single_le_sum (fun t _ ↦ sq_nonneg ‖x t‖) (mem_univ s)

/-- Unlocalized bilinear norm bound `‖graphonPairBilin rPair G x y‖ ≤ C_R * |S|³ * ‖x‖ * ‖y‖`. -/
theorem norm_graphonPairBilin_le {S : Type*} [Fintype S] [DecidableEq S]
    {C_R : ℝ} {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsBoundedRates C_R rUni rPair) {G : ℝ → ℝ → ℝ} (hG : IsWeightGraphon G)
    (x y : GraphonStateL2 S) :
    ‖graphonPairBilin rPair G x y‖ ≤ C_R * (Fintype.card S : ℝ) ^ 3 * ‖x‖ * ‖y‖ :=
  norm_graphonPairBilin_le_of_l1_bound hR hG x y (norm_nonneg y) fun sl ↦
    (integral_abs_le_norm_unitIocL2 (y sl)).trans (norm_coord_le_norm y sl)

/-- Localized right-argument bilinear norm bound gaining `√(N⁻¹)` on the spike component of `z`. -/
theorem norm_graphonPairBilin_le_localized {S : Type*} [Fintype S] [DecidableEq S]
    {C_R : ℝ} {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsBoundedRates C_R rUni rPair) {G : ℝ → ℝ → ℝ} (hG : IsWeightGraphon G)
    (N : ℕ) (k : Fin N) (x z : GraphonStateL2 S) :
    ‖graphonPairBilin rPair G x z‖ ≤
      C_R * (Fintype.card S : ℝ) ^ 3 * ‖x‖ *
        (Real.sqrt ((N : ℝ)⁻¹) * ‖z‖ + ‖cellComplCLM N k z‖) :=
  norm_graphonPairBilin_le_of_l1_bound hR hG x z (by positivity) fun sl ↦
    (integral_abs_le_sqrt_inv_mul_norm_add_cellComplUnit N k (z sl)).trans <| add_le_add
      (mul_le_mul_of_nonneg_left (norm_coord_le_norm z sl) (Real.sqrt_nonneg _))
      (norm_coord_le_norm (cellComplCLM N k z) sl)

/-- Two-argument complement localization bound for `graphonPairBilin`. -/
theorem norm_cellComplCLM_graphonPairBilin_le {S : Type*} [Fintype S] [DecidableEq S]
    {C_R : ℝ} {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsBoundedRates C_R rUni rPair) {G : ℝ → ℝ → ℝ} (hG : IsWeightGraphon G)
    (N : ℕ) (k : Fin N) (z₁ z₂ : GraphonStateL2 S) :
    ‖cellComplCLM N k (graphonPairBilin rPair G z₁ z₂)‖ ≤
      C_R * (Fintype.card S : ℝ) ^ 3 * ‖cellComplCLM N k z₁‖ *
        (Real.sqrt ((N : ℝ)⁻¹) * ‖z₂‖ + ‖cellComplCLM N k z₂‖) := by
  rw [cellComplCLM_graphonPairBilin_left hR hG.isBoundedKernelOnIoc]
  exact norm_graphonPairBilin_le_localized hR hG N k (cellComplCLM N k z₁) z₂

/-- Quadratic self-localization bound on `cellComplCLM N k (graphonPairBilin rPair G z z)`. -/
theorem norm_cellComplCLM_graphonPairBilin_self_le {S : Type*} [Fintype S] [DecidableEq S]
    {C_R : ℝ} {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsBoundedRates C_R rUni rPair) {G : ℝ → ℝ → ℝ} (hG : IsWeightGraphon G)
    (N : ℕ) (k : Fin N) (z : GraphonStateL2 S) :
    ‖cellComplCLM N k (graphonPairBilin rPair G z z)‖ ≤
      C_R * (Fintype.card S : ℝ) ^ 3 * ‖cellComplCLM N k z‖ *
        (Real.sqrt ((N : ℝ)⁻¹) * ‖z‖ + ‖cellComplCLM N k z‖) :=
  norm_cellComplCLM_graphonPairBilin_le hR hG N k z z

/-- General linearized drift complement bound at any base state `x : GraphonStateL2 S`. -/
theorem norm_cellComplCLM_graphonDriftDerivCLM_le_general {S : Type*} [Fintype S] [DecidableEq S]
    {C_R : ℝ} {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsBoundedRates C_R rUni rPair) {G : ℝ → ℝ → ℝ} (hG : IsWeightGraphon G)
    (N : ℕ) (k : Fin N) (x z : GraphonStateL2 S) :
    ‖cellComplCLM N k (graphonDriftDerivCLM rUni rPair G x z)‖ ≤
      C_R * (Fintype.card S : ℝ) ^ 3 * (1 + 2 * ‖x‖) * ‖cellComplCLM N k z‖ +
        C_R * (Fintype.card S : ℝ) ^ 3 * ‖x‖ * Real.sqrt ((N : ℝ)⁻¹) * ‖z‖ := by
  have hC : 0 ≤ C_R := ((isBoundedRates_iff C_R rUni rPair).mp hR).1
  rw [graphonDriftDerivCLM_apply, map_add, map_add]
  have h1 : ‖cellComplCLM N k (graphonUniCLM rUni z)‖ ≤
      C_R * (Fintype.card S : ℝ) ^ 3 * ‖cellComplCLM N k z‖ := by
    rw [cellComplCLM_graphonUniCLM hR]
    refine (norm_graphonUniCLM_le hR (cellComplCLM N k z)).trans ?_
    have hpow := card_pow_le (p := 2) (q := 3) (by norm_num) (by norm_num) (Fintype.card S)
    nlinarith [mul_nonneg hC (norm_nonneg (cellComplCLM N k z))]
  have h2 : ‖cellComplCLM N k (graphonPairBilin rPair G z x)‖ ≤
      C_R * (Fintype.card S : ℝ) ^ 3 * ‖x‖ * ‖cellComplCLM N k z‖ := by
    rw [cellComplCLM_graphonPairBilin_left hR hG.isBoundedKernelOnIoc]
    exact (norm_graphonPairBilin_le hR hG (cellComplCLM N k z) x).trans_eq (by ring)
  have h3 : ‖cellComplCLM N k (graphonPairBilin rPair G x z)‖ ≤
      C_R * (Fintype.card S : ℝ) ^ 3 * ‖x‖ * ‖cellComplCLM N k z‖ +
        C_R * (Fintype.card S : ℝ) ^ 3 * ‖x‖ * Real.sqrt ((N : ℝ)⁻¹) * ‖z‖ :=
    ((norm_cellComplCLM_apply_le N k _).trans
      (norm_graphonPairBilin_le_localized hR hG N k x z)).trans_eq (by ring)
  linarith [(norm_add_le (cellComplCLM N k (graphonUniCLM rUni z) +
      cellComplCLM N k (graphonPairBilin rPair G z x))
    (cellComplCLM N k (graphonPairBilin rPair G x z))).trans
    (add_le_add (norm_add_le _ _) le_rfl)]

/-- Linearized drift complement bound on the unit ball `‖x‖ ≤ 1`, bounding the `k`-th cell
complement of `graphonDriftDerivCLM rUni rPair G x z` linearly in `‖cellComplCLM N k z‖` plus an
`O(N⁻¹/²)` source term in `‖z‖`. -/
theorem norm_cellComplCLM_graphonDriftDerivCLM_le {S : Type*} [Fintype S] [DecidableEq S]
    {C_R : ℝ} {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsBoundedRates C_R rUni rPair) {G : ℝ → ℝ → ℝ} (hG : IsWeightGraphon G)
    (N : ℕ) (k : Fin N) {x : GraphonStateL2 S} (hx : ‖x‖ ≤ 1) (z : GraphonStateL2 S) :
    ‖cellComplCLM N k (graphonDriftDerivCLM rUni rPair G x z)‖ ≤
      3 * C_R * (Fintype.card S : ℝ) ^ 3 * ‖cellComplCLM N k z‖ +
        C_R * (Fintype.card S : ℝ) ^ 3 * Real.sqrt ((N : ℝ)⁻¹) * ‖z‖ := by
  have hC : 0 ≤ C_R := ((isBoundedRates_iff C_R rUni rPair).mp hR).1
  refine (norm_cellComplCLM_graphonDriftDerivCLM_le_general hR hG N k x z).trans ?_
  have hnn1 : 0 ≤ C_R * (Fintype.card S : ℝ) ^ 3 * ‖cellComplCLM N k z‖ := by positivity
  have hnn2 : 0 ≤ C_R * (Fintype.card S : ℝ) ^ 3 * Real.sqrt ((N : ℝ)⁻¹) * ‖z‖ := by positivity
  nlinarith

end Papers.arxiv_2405_08623
