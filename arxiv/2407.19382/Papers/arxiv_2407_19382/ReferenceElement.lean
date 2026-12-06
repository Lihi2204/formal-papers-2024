module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ran Zhang, Shangyou Zhang, "Convergent
   finite elements on arbitrary meshes, the WG method", arXiv:2407.19382,
   https://arxiv.org/abs/2407.19382. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.RaviartThomas
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Reference Simplex Space Decomposition, Strengthened Cauchy–Schwarz, and Affine Scaling

This module formalizes the reference-element analysis from the proof of Lemma 2.1 in
Ran Zhang and Shangyou Zhang, *Convergent finite elements on arbitrary meshes, the WG method*
(`arXiv:2407.19382`, Section 2, equations (2.7)–(2.9), `max_angle.tex:228-268`).

## Main declarations

* `Papers.arxiv_2407_19382.unitRefSimplex`, `Papers.arxiv_2407_19382.unitRefSimplexInterior`:
  standard unit simplex $\hat T_d = \{x \in \mathbb{R}^d : x_i \ge 0,\ \sum_i x_i \le 1\}$ and
  its open interior.
* `Papers.arxiv_2407_19382.RefSimplexPolyVec`: vector polynomial space $[P_{k+1}(\hat T_d)]^d$
  equipped with the genuine Lebesgue $L^2(\hat T_d)$ inner product.
* `Papers.arxiv_2407_19382.refGradSubspace`, `Papers.arxiv_2407_19382.refJumpWeakGradSubspace`:
  the gradient subspace $V_1(\hat T_d) = \{\hat\nabla \hat v_0 : \hat v_0 \in P_k(\hat T_d)\}$ and
  boundary-jump weak-gradient subspace $V_2(\hat T_d) = N_0(\hat T_d)^\perp$.
* `Papers.arxiv_2407_19382.disjoint_refGradSubspace_refJumpWeakGradSubspace`:
  proof that $V_1(\hat T_d) \cap V_2(\hat T_d) = \{0\}$ for all $d \ge 0$ and $k \ge 0$.
* `Papers.arxiv_2407_19382.exists_strengthened_cauchy_schwarz_of_disjoint`,
  `Papers.arxiv_2407_19382.exists_refSimplex_strengthened_cauchy_schwarz`,
  `Papers.arxiv_2407_19382.refSimplexSCSConst`:
  strengthened Cauchy–Schwarz inequality $|\langle u, w\rangle| \le \gamma \|u\| \|w\|$ with
  $\gamma \in [0, 1)$, yielding `(1 - γ) * ‖p‖^2 ≤ ‖p + w‖^2` (`(2.7)`,
  `max_angle.tex:232`).
* `Papers.arxiv_2407_19382.refPolyVecLinearEquiv`,
  `Papers.arxiv_2407_19382.refSimplexSCSConst_affine_matrix_bound`,
  `Papers.arxiv_2407_19382.exists_refSimplex_affine_matrix_bound`:
  action of invertible $d \times d$ matrices on `RefSimplexPolyVec d k` and the
  condition-number-dependent strengthened Cauchy–Schwarz bound.
* `Papers.arxiv_2407_19382.exists_degenerate_simplex_angle_blowup`,
  `Papers.arxiv_2407_19382.not_uniform_t_g_on_refSimplex`:
  explicit $\varepsilon$-independent polynomials `p ∈ V_1(\hat T_2)` and `w ∈ V_2(\hat T_2)`
  showing that the uniform elementwise lower bound `(2.9)` (`max_angle.tex:255-267`) fails
  as the affine matrix condition number degenerates.

## Source correspondence

* `max_angle.tex` (`arXiv:2407.19382`, Section 2):
  * Proof of Lemma 2.1, equation (2.7) (`max_angle.tex:228-240`):
    `disjoint_refGradSubspace_refJumpWeakGradSubspace`,
    `exists_refSimplex_strengthened_cauchy_schwarz`.
  * Proof of Lemma 2.1, equations (2.8)–(2.9) (`max_angle.tex:241-268`):
    `exists_refSimplex_affine_matrix_bound`, `exists_degenerate_simplex_angle_blowup`,
    `not_uniform_t_g_on_refSimplex`.

## Formalization Notes

See `README.md#formalization-notes` (Item 1) regarding the elementwise bound (2.9) on
degenerate simplices.
-/

public section

noncomputable section

open scoped InnerProductSpace
open MeasureTheory

namespace Papers.arxiv_2407_19382

/-! ### 1. Standard Unit Reference Simplex and Polynomial Vanishing -/

/-- Standard unit reference simplex
`\hat T_d = {x ∈ ℝ^d : ∀ i, 0 ≤ x i ∧ ∑ i, x i ≤ 1}`. -/
def unitRefSimplex (d : ℕ) : Set (Fin d → ℝ) :=
  { x : Fin d → ℝ | (∀ i : Fin d, 0 ≤ x i) ∧ ∑ i : Fin d, x i ≤ 1 }

/-- Open interior `{x ∈ ℝ^d : ∀ i, 0 < x i ∧ ∑ i, x i < 1}` of `unitRefSimplex d`. -/
def unitRefSimplexInterior (d : ℕ) : Set (Fin d → ℝ) :=
  { x : Fin d → ℝ | (∀ i : Fin d, 0 < x i) ∧ ∑ i : Fin d, x i < 1 }

theorem mem_unitRefSimplex_iff {d : ℕ} {x : Fin d → ℝ} :
    x ∈ unitRefSimplex d ↔ (∀ i : Fin d, 0 ≤ x i) ∧ ∑ i : Fin d, x i ≤ 1 := Iff.rfl

theorem mem_unitRefSimplexInterior_iff {d : ℕ} {x : Fin d → ℝ} :
    x ∈ unitRefSimplexInterior d ↔
      (∀ i : Fin d, 0 < x i) ∧ ∑ i : Fin d, x i < 1 := Iff.rfl

theorem unitRefSimplexInterior_subset_unitRefSimplex (d : ℕ) :
    unitRefSimplexInterior d ⊆ unitRefSimplex d := fun _ hx ↦
  ⟨fun i ↦ (hx.1 i).le, hx.2.le⟩

private lemma continuous_sum_finset {α : Type*} [TopologicalSpace α] {ι : Type*}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem isOpen_unitRefSimplexInterior (d : ℕ) :
    IsOpen (unitRefSimplexInterior d) := by
  have h1 : IsOpen { x : Fin d → ℝ | ∀ i : Fin d, 0 < x i } := by
    rw [show { x : Fin d → ℝ | ∀ i : Fin d, 0 < x i } =
        ⋂ i : Fin d, { x : Fin d → ℝ | 0 < x i } by ext; simp]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)
  have h2 : IsOpen { x : Fin d → ℝ | ∑ i : Fin d, x i < 1 } :=
    isOpen_lt (continuous_sum_finset Finset.univ (fun i (x : Fin d → ℝ) ↦ x i)
      fun i _ ↦ continuous_apply i) continuous_const
  exact h1.inter h2

theorem unitRefSimplexInterior_nonempty (d : ℕ) :
    (unitRefSimplexInterior d).Nonempty := by
  refine ⟨fun _ ↦ 1 / (2 * ((d : ℝ) + 1)), fun i ↦ by positivity, ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  rw [mul_one_div, div_lt_one (by positivity)]
  linarith

theorem isClosed_unitRefSimplex (d : ℕ) :
    IsClosed (unitRefSimplex d) := by
  have h1 : IsClosed { x : Fin d → ℝ | ∀ i : Fin d, 0 ≤ x i } := by
    rw [show { x : Fin d → ℝ | ∀ i : Fin d, 0 ≤ x i } =
        ⋂ i : Fin d, { x : Fin d → ℝ | 0 ≤ x i } by ext; simp]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
  have h2 : IsClosed { x : Fin d → ℝ | ∑ i : Fin d, x i ≤ 1 } :=
    isClosed_le (continuous_sum_finset Finset.univ (fun i (x : Fin d → ℝ) ↦ x i)
      fun i _ ↦ continuous_apply i) continuous_const
  exact h1.inter h2

theorem isCompact_unitRefSimplex (d : ℕ) :
    IsCompact (unitRefSimplex d) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_unitRefSimplex d) ?_
  rw [isBounded_iff_forall_norm_le]
  refine ⟨1, fun x hx ↦ ?_⟩
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs, abs_of_nonneg (hx.1 i)]
  exact (Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)).trans hx.2

theorem measurableSet_unitRefSimplex (d : ℕ) :
    MeasurableSet (unitRefSimplex d) :=
  (isCompact_unitRefSimplex d).measurableSet

theorem volume_unitRefSimplex_ne_top (d : ℕ) :
    volume (unitRefSimplex d) ≠ ⊤ :=
  (isCompact_unitRefSimplex d).measure_lt_top.ne

private lemma integrableOn_unitRefSimplex_of_continuous {d : ℕ}
    {g : (Fin d → ℝ) → ℝ} (hg_cont : Continuous g) :
    IntegrableOn g (unitRefSimplex d) volume := by
  obtain ⟨C, hC⟩ :=
    (isCompact_unitRefSimplex d).exists_bound_of_continuousOn hg_cont.continuousOn
  refine Integrable.mono' (integrableOn_const (volume_unitRefSimplex_ne_top d) (C := C))
    hg_cont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_unitRefSimplex d)] with x hx
  exact hC x hx

/-- If a continuous function `g` is nonnegative on `unitRefSimplex d` and has zero Lebesgue
integral over `unitRefSimplex d`, then `g` vanishes identically on `unitRefSimplexInterior d`. -/
theorem eq_zero_on_unitRefSimplexInterior_of_setIntegral_eq_zero {d : ℕ}
    {g : (Fin d → ℝ) → ℝ} (hg_cont : Continuous g)
    (hg_nonneg : ∀ x ∈ unitRefSimplex d, 0 ≤ g x)
    (hg_int : ∫ x in unitRefSimplex d, g x = 0) :
    ∀ x ∈ unitRefSimplexInterior d, g x = 0 := by
  intro x₀ hx₀
  by_contra hne
  have hpos : 0 < g x₀ :=
    lt_of_le_of_ne (hg_nonneg x₀ (unitRefSimplexInterior_subset_unitRefSimplex d hx₀))
      (fun h ↦ hne h.symm)
  let U : Set (Fin d → ℝ) := unitRefSimplexInterior d ∩ { x | g x₀ / 2 < g x }
  have hU_open : IsOpen U :=
    (isOpen_unitRefSimplexInterior d).inter (isOpen_lt continuous_const hg_cont)
  have hx₀U : x₀ ∈ U := by
    dsimp only [U]
    exact ⟨hx₀, div_lt_self hpos one_lt_two⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU_open x₀ hx₀U
  have hball_sub : Metric.ball x₀ r ⊆ unitRefSimplex d :=
    hr_sub.trans (Set.inter_subset_left.trans (unitRefSimplexInterior_subset_unitRefSimplex d))
  have hball_meas_pos : 0 < volume (Metric.ball x₀ r) :=
    Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hr_pos)
  have hball_pos : 0 < volume.real (Metric.ball x₀ r) := by
    rw [Measure.real_def]
    exact ENNReal.toReal_pos hball_meas_pos.ne' measure_ball_lt_top.ne
  have h_le :
      (g x₀ / 2) * volume.real (Metric.ball x₀ r) ≤ ∫ x in unitRefSimplex d, g x := by
    calc
      (g x₀ / 2) * volume.real (Metric.ball x₀ r)
          = ∫ _x in Metric.ball x₀ r, (g x₀ / 2) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in Metric.ball x₀ r, g x := by
            refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
              ((integrableOn_unitRefSimplex_of_continuous hg_cont).mono_set hball_sub)
              measurableSet_ball fun x hx ↦ ?_
            exact (hr_sub hx).2.le
      _ ≤ ∫ x in unitRefSimplex d, g x :=
            setIntegral_mono_set (integrableOn_unitRefSimplex_of_continuous hg_cont)
              (ae_restrict_of_forall_mem (measurableSet_unitRefSimplex d) hg_nonneg)
              (Filter.Eventually.of_forall fun _ h ↦ hball_sub h)
  have hprod_pos : 0 < (g x₀ / 2) * volume.real (Metric.ball x₀ r) :=
    mul_pos (half_pos hpos) hball_pos
  exact absurd (hprod_pos.trans_le h_le) (by rw [hg_int]; exact lt_irrefl 0)

private lemma polynomial_eq_zero_of_eval_eq_zero_on_Ioo
    (q : Polynomial ℝ) {a b : ℝ} (hab : a < b)
    (hq : ∀ x ∈ Set.Ioo a b, q.eval x = 0) :
    q = 0 := by
  let pt : Fin (q.natDegree + 1) → ℝ :=
    fun k ↦ a + ((k : ℝ) + 1) * (b - a) / ((q.natDegree : ℝ) + 2)
  have hpt_inj : Function.Injective pt := by
    intro i j hij
    have hd : (0 : ℝ) < (q.natDegree : ℝ) + 2 := by positivity
    have hba : (0 : ℝ) < b - a := sub_pos.mpr hab
    have h1 : ((i : ℝ) + 1) * (b - a) / ((q.natDegree : ℝ) + 2) =
        ((j : ℝ) + 1) * (b - a) / ((q.natDegree : ℝ) + 2) := add_left_cancel hij
    have h2 : ((i : ℝ) + 1) * (b - a) = ((j : ℝ) + 1) * (b - a) :=
      (div_left_inj₀ hd.ne').mp h1
    have h3 : (i : ℝ) = (j : ℝ) := add_right_cancel (mul_right_cancel₀ hba.ne' h2)
    exact Fin.ext (Nat.cast_injective h3)
  let roots : Finset ℝ := Finset.univ.image pt
  refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' q roots ?_ ?_
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    refine hq _ ⟨?_, ?_⟩
    · have hk : (0 : ℝ) < ((k : ℝ) + 1) * (b - a) / ((q.natDegree : ℝ) + 2) := by positivity
      linarith
    · have hk_lt : (k : ℕ) < q.natDegree + 1 := k.isLt
      have hk_le : (k : ℝ) + 1 < (q.natDegree : ℝ) + 2 := by
        exact_mod_cast (by omega : k + 1 < q.natDegree + 2)
      have hd : (0 : ℝ) < (q.natDegree : ℝ) + 2 := by positivity
      have hfrac : ((k : ℝ) + 1) * (b - a) / ((q.natDegree : ℝ) + 2) < b - a := by
        rw [div_lt_iff₀ hd]
        nlinarith [sub_pos.mpr hab]
      linarith
  · rw [Finset.card_image_of_injective _ hpt_inj, Finset.card_fin]
    exact Nat.lt_succ_self _

private lemma mvPolynomial_eq_zero_of_eval_eq_zero_on_box :
    ∀ {d : ℕ} (p : MvPolynomial (Fin d) ℝ) {a b : ℝ}, a < b →
      (∀ x : Fin d → ℝ, (∀ i : Fin d, x i ∈ Set.Ioo a b) →
        MvPolynomial.eval x p = 0) →
      p = 0
  | 0, p, a, b, hab, h => by
    have h0 : MvPolynomial.eval (fun i : Fin 0 ↦ Fin.elim0 i) p = 0 :=
      h (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)
    ext s
    have hs : s = 0 := Subsingleton.elim s 0
    subst hs
    rw [MvPolynomial.eval_eq] at h0
    have hsupp : p.support ⊆ {0} := fun m _ ↦ Finset.mem_singleton.mpr (Subsingleton.elim m 0)
    rw [Finset.sum_subset hsupp (fun m _ hm ↦ by
      simp [MvPolynomial.notMem_support_iff.mp hm])] at h0
    simpa using h0
  | d + 1, p, a, b, hab, h => by
    rw [← (MvPolynomial.finSuccEquiv ℝ d).injective.eq_iff, map_zero]
    refine AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_)
    rw [Polynomial.coeff_zero]
    refine mvPolynomial_eq_zero_of_eval_eq_zero_on_box
      ((MvPolynomial.finSuccEquiv ℝ d p).coeff n) hab fun y hy ↦ ?_
    have hpoly : ((MvPolynomial.finSuccEquiv ℝ d p).map (MvPolynomial.eval y)) = 0 := by
      apply polynomial_eq_zero_of_eval_eq_zero_on_Ioo _ hab
      intro x₀ hx₀
      have hcons : ∀ i : Fin (d + 1), (Fin.cons (α := fun _ ↦ ℝ) x₀ y) i ∈ Set.Ioo a b :=
        Fin.cases hx₀ hy
      have hev := h (Fin.cons (α := fun _ ↦ ℝ) x₀ y) hcons
      rw [MvPolynomial.eval_eq_eval_mv_eval'] at hev
      exact hev
    have hcoeff := congrArg (fun q : Polynomial ℝ ↦ q.coeff n) hpoly
    simpa [Polynomial.coeff_map] using hcoeff

/-- Any multivariate polynomial in `MvPolynomial (Fin d) ℝ` vanishing on
`unitRefSimplexInterior d` is identically zero. -/
theorem mvPolynomial_eq_zero_of_eval_eq_zero_on_interior {d : ℕ}
    {p : MvPolynomial (Fin d) ℝ}
    (hp : ∀ x ∈ unitRefSimplexInterior d, MvPolynomial.eval x p = 0) :
    p = 0 := by
  have hpos : (0 : ℝ) < 1 / ((d : ℝ) + 1) := by positivity
  refine mvPolynomial_eq_zero_of_eval_eq_zero_on_box p hpos fun x hx ↦ hp x ⟨?_, ?_⟩
  · intro i; exact (hx i).1
  · calc
      ∑ i : Fin d, x i ≤ ∑ _i : Fin d, (1 / ((d : ℝ) + 1)) :=
        Finset.sum_le_sum fun i _ ↦ (hx i).2.le
      _ = (d : ℝ) * (1 / ((d : ℝ) + 1)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ < 1 := by
        rw [mul_one_div, div_lt_one (by positivity)]
        linarith

/-! ### 2. Polynomial Gradient and Genuine `L²(\hat T_d)` Inner Product Space -/

/-- Multivariate polynomial gradient `p ↦ (i ↦ ∂_i p)`. -/
def polyGrad {d : ℕ} :
    MvPolynomial (Fin d) ℝ →ₗ[ℝ] (Fin d → MvPolynomial (Fin d) ℝ) where
  toFun p i := MvPolynomial.pderiv i p
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp

@[simp]
theorem polyGrad_apply {d : ℕ} (p : MvPolynomial (Fin d) ℝ) (i : Fin d) :
    polyGrad p i = MvPolynomial.pderiv i p := by rfl

theorem polyGrad_mem_localBDMSpace_of_mem_restrictTotalDegree {d k : ℕ}
    {p : MvPolynomial (Fin d) ℝ} (hp : p ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ k) :
    polyGrad p ∈ FiniteElement.localBDMSpace d (k + 1) := by
  rw [FiniteElement.mem_localBDMSpace_iff]
  intro i
  have h1 := FiniteElement.pderiv_mem_restrictTotalDegree_pred_of_mem_localBDMSpace
    (d := d) (k := k) (v := fun _ ↦ p)
    (FiniteElement.mem_localBDMSpace_iff.mpr fun _ ↦
      (MvPolynomial.mem_restrictTotalDegree _ _ _).mp hp)
    i i
  have h2 := (MvPolynomial.mem_restrictTotalDegree _ _ _).mp h1
  exact h2.trans (by omega)

/-- Genuine $L^2(\hat T_d)$ inner product on vector polynomials
`Fin d → MvPolynomial (Fin d) ℝ`. -/
def refSimplexVecInner (d : ℕ) (p q : Fin d → MvPolynomial (Fin d) ℝ) : ℝ :=
  ∫ x in unitRefSimplex d, ∑ i : Fin d, MvPolynomial.eval x (p i) * MvPolynomial.eval x (q i)

theorem refSimplexVecInner_def (d : ℕ) (p q : Fin d → MvPolynomial (Fin d) ℝ) :
    refSimplexVecInner d p q =
      ∫ x in unitRefSimplex d,
        ∑ i : Fin d, MvPolynomial.eval x (p i) * MvPolynomial.eval x (q i) := by rfl

private lemma eval_smul_mvPolynomial {d : ℕ} (x : Fin d → ℝ) (c : ℝ)
    (p : MvPolynomial (Fin d) ℝ) :
    MvPolynomial.eval x (c • p) = c * MvPolynomial.eval x p := by
  rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.eval_mul, MvPolynomial.eval_C]

private lemma continuous_eval_mvPolynomial {d : ℕ} (p : MvPolynomial (Fin d) ℝ) :
    Continuous (fun x : Fin d → ℝ ↦ MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact continuous_const
  | add p q hp hq =>
    simp only [MvPolynomial.eval_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X]
    exact hp.mul (continuous_apply i)

private lemma integrableOn_refSimplex_sum_mul {d : ℕ}
    (p q : Fin d → MvPolynomial (Fin d) ℝ) :
    IntegrableOn
      (fun x : Fin d → ℝ ↦
        ∑ i : Fin d, MvPolynomial.eval x (p i) * MvPolynomial.eval x (q i))
      (unitRefSimplex d) volume := by
  refine integrableOn_unitRefSimplex_of_continuous ?_
  exact continuous_sum_finset Finset.univ
    (fun i (x : Fin d → ℝ) ↦ MvPolynomial.eval x (p i) * MvPolynomial.eval x (q i))
    fun i _ ↦ (continuous_eval_mvPolynomial (p i)).mul (continuous_eval_mvPolynomial (q i))

theorem refSimplexVecInner_self_nonneg (d : ℕ) (p : Fin d → MvPolynomial (Fin d) ℝ) :
    0 ≤ refSimplexVecInner d p p := by
  rw [refSimplexVecInner_def]
  refine setIntegral_nonneg (measurableSet_unitRefSimplex d) fun x _ ↦ ?_
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _

theorem refSimplexVecInner_self_eq_zero_iff (d : ℕ) (p : Fin d → MvPolynomial (Fin d) ℝ) :
    refSimplexVecInner d p p = 0 ↔ p = 0 := by
  constructor
  · intro h
    ext i : 1
    apply mvPolynomial_eq_zero_of_eval_eq_zero_on_interior
    intro x hx
    have hsum_zero :
        ∑ j : Fin d, MvPolynomial.eval x (p j) * MvPolynomial.eval x (p j) = 0 := by
      refine eq_zero_on_unitRefSimplexInterior_of_setIntegral_eq_zero ?_ ?_ h x hx
      · exact continuous_sum_finset Finset.univ
          (fun j (y : Fin d → ℝ) ↦ MvPolynomial.eval y (p j) * MvPolynomial.eval y (p j))
          fun j _ ↦ (continuous_eval_mvPolynomial (p j)).mul (continuous_eval_mvPolynomial (p j))
      · intro y _
        exact Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_self_nonneg _)).mp
      hsum_zero i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hterm
  · rintro rfl
    simp [refSimplexVecInner_def]

/-- Reference-simplex polynomial vector space `[P_{k+1}(\hat T_d)]^d` equipped with the
genuine Lebesgue $L^2(\hat T_d)$ inner product. -/
@[ext]
structure RefSimplexPolyVec (d k : ℕ) where
  /-- Component polynomials in `MvPolynomial.restrictTotalDegree (Fin d) ℝ (k + 1)`. -/
  coeff : Fin d → MvPolynomial.restrictTotalDegree (Fin d) ℝ (k + 1)

namespace RefSimplexPolyVec

/-- Underlying vector of multivariate polynomials `Fin d → MvPolynomial (Fin d) ℝ`. -/
def toPolyVec {d k : ℕ} (u : RefSimplexPolyVec d k) : Fin d → MvPolynomial (Fin d) ℝ :=
  fun i ↦ (u.coeff i).1

instance instZero (d k : ℕ) : Zero (RefSimplexPolyVec d k) := ⟨⟨0⟩⟩
instance instAdd (d k : ℕ) : Add (RefSimplexPolyVec d k) :=
  ⟨fun u v ↦ ⟨u.coeff + v.coeff⟩⟩
instance instNeg (d k : ℕ) : Neg (RefSimplexPolyVec d k) := ⟨fun u ↦ ⟨-u.coeff⟩⟩
instance instSub (d k : ℕ) : Sub (RefSimplexPolyVec d k) :=
  ⟨fun u v ↦ ⟨u.coeff - v.coeff⟩⟩
instance instSMulReal (d k : ℕ) : SMul ℝ (RefSimplexPolyVec d k) :=
  ⟨fun c u ↦ ⟨c • u.coeff⟩⟩

instance instAddCommGroup (d k : ℕ) : AddCommGroup (RefSimplexPolyVec d k) where
  add_assoc u v w := RefSimplexPolyVec.ext (add_assoc u.coeff v.coeff w.coeff)
  zero_add u := RefSimplexPolyVec.ext (zero_add u.coeff)
  add_zero u := RefSimplexPolyVec.ext (add_zero u.coeff)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel u := RefSimplexPolyVec.ext (neg_add_cancel u.coeff)
  add_comm u v := RefSimplexPolyVec.ext (add_comm u.coeff v.coeff)
  sub_eq_add_neg u v := RefSimplexPolyVec.ext (sub_eq_add_neg u.coeff v.coeff)

instance instModule (d k : ℕ) : Module ℝ (RefSimplexPolyVec d k) where
  one_smul u := RefSimplexPolyVec.ext (one_smul ℝ u.coeff)
  mul_smul c₁ c₂ u := RefSimplexPolyVec.ext (mul_smul c₁ c₂ u.coeff)
  smul_zero c := RefSimplexPolyVec.ext (smul_zero c)
  smul_add c u v := RefSimplexPolyVec.ext (smul_add c u.coeff v.coeff)
  add_smul c₁ c₂ u := RefSimplexPolyVec.ext (add_smul c₁ c₂ u.coeff)
  zero_smul u := RefSimplexPolyVec.ext (zero_smul ℝ u.coeff)

@[simp] theorem toPolyVec_zero (d k : ℕ) : (0 : RefSimplexPolyVec d k).toPolyVec = 0 := by rfl
@[simp] theorem toPolyVec_add {d k : ℕ} (u v : RefSimplexPolyVec d k) :
    (u + v).toPolyVec = u.toPolyVec + v.toPolyVec := by rfl
@[simp] theorem toPolyVec_smul {d k : ℕ} (c : ℝ) (u : RefSimplexPolyVec d k) :
    (c • u).toPolyVec = c • u.toPolyVec := by rfl
theorem toPolyVec_apply {d k : ℕ} (u : RefSimplexPolyVec d k) (i : Fin d) :
    u.toPolyVec i = (u.coeff i).1 := by rfl

/-- Linear equivalence between `RefSimplexPolyVec d k` and
`Fin d → MvPolynomial.restrictTotalDegree (Fin d) ℝ (k + 1)`. -/
def toPiEquiv (d k : ℕ) :
    RefSimplexPolyVec d k ≃ₗ[ℝ]
      (Fin d → MvPolynomial.restrictTotalDegree (Fin d) ℝ (k + 1)) where
  toFun u := u.coeff
  invFun v := ⟨v⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance instFiniteDimensional (d k : ℕ) : FiniteDimensional ℝ (RefSimplexPolyVec d k) := by
  have h1 : FiniteDimensional ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ (k + 1)) :=
    (MvPolynomial.basisRestrictTotalDegree (Fin d) ℝ (k + 1)).finiteDimensional_of_finite
  exact (toPiEquiv d k).symm.finiteDimensional

/-- Pre-Hilbert inner product core on `RefSimplexPolyVec d k` induced by `refSimplexVecInner`. -/
@[instance_reducible]
def core (d k : ℕ) : InnerProductSpace.Core ℝ (RefSimplexPolyVec d k) where
  inner u v := refSimplexVecInner d u.toPolyVec v.toPolyVec
  conj_inner_symm u v := by
    simp only [RCLike.conj_to_real, refSimplexVecInner_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  re_inner_nonneg u := by
    simpa only [RCLike.re_to_real] using refSimplexVecInner_self_nonneg d u.toPolyVec
  definite u hu := by
    rw [refSimplexVecInner_self_eq_zero_iff] at hu
    ext1; funext i; exact Subtype.ext (congrFun hu i)
  add_left u v w := by
    simp only [refSimplexVecInner_def, toPolyVec_add]
    rw [← integral_add (integrableOn_refSimplex_sum_mul u.toPolyVec w.toPolyVec)
      (integrableOn_refSimplex_sum_mul v.toPolyVec w.toPolyVec)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.add_apply, MvPolynomial.eval_add, add_mul]
  smul_left u v c := by
    simp only [refSimplexVecInner_def, toPolyVec_smul, RCLike.conj_to_real]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.smul_apply, eval_smul_mvPolynomial, mul_assoc]

instance instNormedAddCommGroup (d k : ℕ) : NormedAddCommGroup (RefSimplexPolyVec d k) :=
  InnerProductSpace.Core.toNormedAddCommGroup (cd := core d k)

instance instInnerProductSpace (d k : ℕ) : InnerProductSpace ℝ (RefSimplexPolyVec d k) :=
  InnerProductSpace.ofCore (core d k).toCore

theorem inner_eq (d k : ℕ) (u v : RefSimplexPolyVec d k) :
    ⟪u, v⟫_ℝ = refSimplexVecInner d u.toPolyVec v.toPolyVec := by rfl

end RefSimplexPolyVec

/-! ### 3. Subspaces `V_1(\hat T_d)` and `V_2(\hat T_d)` and Disjointness (`(2.7)`) -/

/-- Reference polynomial gradient subspace
`V_1(\hat T_d) = {\hat\nabla \hat v_0 : \hat v_0 ∈ P_k}`. -/
def refGradSubspace (d k : ℕ) : Submodule ℝ (RefSimplexPolyVec d k) where
  carrier :=
    { u | ∃ p ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ k, u.toPolyVec = polyGrad p }
  zero_mem' := ⟨0, Submodule.zero_mem _, by funext i; simp [RefSimplexPolyVec.toPolyVec_zero]⟩
  add_mem' := by
    rintro u v ⟨p, hp, hup⟩ ⟨q, hq, hvq⟩
    refine ⟨p + q, Submodule.add_mem _ hp hq, ?_⟩
    rw [RefSimplexPolyVec.toPolyVec_add, hup, hvq, map_add]
  smul_mem' c _ := by
    rintro ⟨p, hp, hup⟩
    refine ⟨c • p, Submodule.smul_mem _ c hp, ?_⟩
    rw [RefSimplexPolyVec.toPolyVec_smul, hup, map_smul]

theorem mem_refGradSubspace_iff {d k : ℕ} {u : RefSimplexPolyVec d k} :
    u ∈ refGradSubspace d k ↔
      ∃ p ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ k, u.toPolyVec = polyGrad p := by
  rfl

/-- Face-normal-vanishing polynomial vector subspace
`N_0(\hat T_d) = {q ∈ [P_{k+1}]^d : q·n|_{\partial\hat T_d} = 0}`. -/
def refFaceNormalVanishingSubspace (d k : ℕ) : Submodule ℝ (RefSimplexPolyVec d k) where
  carrier := { q |
    (∀ i : Fin d, ∀ x : Fin d → ℝ, x i = 0 → MvPolynomial.eval x (q.toPolyVec i) = 0) ∧
    (∀ x : Fin d → ℝ, (∑ i : Fin d, x i) = 1 →
      ∑ i : Fin d, MvPolynomial.eval x (q.toPolyVec i) = 0) }
  zero_mem' := ⟨fun _ _ _ ↦ by simp [RefSimplexPolyVec.toPolyVec_zero],
    fun _ _ ↦ by simp [RefSimplexPolyVec.toPolyVec_zero]⟩
  add_mem' ha hb := ⟨
    fun i x hx ↦ by
      rw [RefSimplexPolyVec.toPolyVec_add, Pi.add_apply, MvPolynomial.eval_add,
        ha.1 i x hx, hb.1 i x hx, add_zero],
    fun x hx ↦ by
      simp only [RefSimplexPolyVec.toPolyVec_add, Pi.add_apply, MvPolynomial.eval_add,
        Finset.sum_add_distrib]
      rw [ha.2 x hx, hb.2 x hx, add_zero]⟩
  smul_mem' c _ ha := ⟨
    fun i x hx ↦ by
      rw [RefSimplexPolyVec.toPolyVec_smul, Pi.smul_apply, eval_smul_mvPolynomial,
        ha.1 i x hx, mul_zero],
    fun x hx ↦ by
      simp only [RefSimplexPolyVec.toPolyVec_smul, Pi.smul_apply, eval_smul_mvPolynomial,
        ← Finset.mul_sum]
      rw [ha.2 x hx, mul_zero]⟩

theorem mem_refFaceNormalVanishingSubspace_iff {d k : ℕ} {q : RefSimplexPolyVec d k} :
    q ∈ refFaceNormalVanishingSubspace d k ↔
      (∀ i : Fin d, ∀ x : Fin d → ℝ, x i = 0 →
        MvPolynomial.eval x (q.toPolyVec i) = 0) ∧
      (∀ x : Fin d → ℝ, (∑ i : Fin d, x i) = 1 →
        ∑ i : Fin d, MvPolynomial.eval x (q.toPolyVec i) = 0) := by
  rfl

/-- Boundary-jump weak-gradient subspace
`V_2(\hat T_d) = N_0(\hat T_d)^\perp \le [P_{k+1}]^d`. -/
def refJumpWeakGradSubspace (d k : ℕ) : Submodule ℝ (RefSimplexPolyVec d k) :=
  (refFaceNormalVanishingSubspace d k)ᗮ

theorem mem_refJumpWeakGradSubspace_iff {d k : ℕ} {w : RefSimplexPolyVec d k} :
    w ∈ refJumpWeakGradSubspace d k ↔
      ∀ q ∈ refFaceNormalVanishingSubspace d k, ⟪q, w⟫_ℝ = 0 := by
  rw [refJumpWeakGradSubspace, Submodule.mem_orthogonal]

private lemma totalDegree_neg_eq (d : ℕ) (p : MvPolynomial (Fin d) ℝ) :
    (-p).totalDegree = p.totalDegree := by
  have hsupp : (-p).support = p.support := by ext s; simp [MvPolynomial.mem_support_iff]
  simp only [MvPolynomial.totalDegree, hsupp]

private lemma totalDegree_sum_X_le (d : ℕ) :
    (∑ m : Fin d, MvPolynomial.X (R := ℝ) m).totalDegree ≤ 1 := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun s hs ↦ ?_
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hs
  obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  rw [MvPolynomial.coeff_X] at hm
  split_ifs at hm with hsm
  · subst hsm; simp
  · exact absurd rfl hm

private noncomputable def bubbleTestPoly {d : ℕ} (i : Fin d) (r : MvPolynomial (Fin d) ℝ) :
    MvPolynomial (Fin d) ℝ :=
  MvPolynomial.X i * (1 + -(∑ m : Fin d, MvPolynomial.X m)) * r

private lemma totalDegree_bubbleTestPoly_le {d k : ℕ} (hk : 1 ≤ k) (i : Fin d)
    {r : MvPolynomial (Fin d) ℝ} (hr : r.totalDegree ≤ k - 1) :
    (bubbleTestPoly i r).totalDegree ≤ k + 1 := by
  let q : MvPolynomial (Fin d) ℝ :=
    MvPolynomial.X i * (1 + -(∑ m : Fin d, MvPolynomial.X m))
  have h1 : (MvPolynomial.X (R := ℝ) i).totalDegree ≤ 1 := by rw [MvPolynomial.totalDegree_X]
  have h2 : (1 + -(∑ m : Fin d, MvPolynomial.X (R := ℝ) m)).totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    rw [totalDegree_neg_eq]; exact totalDegree_sum_X_le d
  have h12 : q.totalDegree ≤ 2 := (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  have hmul2 : (q * r).totalDegree ≤ q.totalDegree + r.totalDegree :=
    MvPolynomial.totalDegree_mul q r
  change (q * r).totalDegree ≤ k + 1
  omega

/-- **Disjointness of `V_1(\hat T_d)` and `V_2(\hat T_d)`**: for every dimension `d` and degree `k`,
`V_1(\hat T_d) ⊓ V_2(\hat T_d) = ⊥`. -/
theorem disjoint_refGradSubspace_refJumpWeakGradSubspace (d k : ℕ) :
    Disjoint (refGradSubspace d k) (refJumpWeakGradSubspace d k) := by
  rw [disjoint_iff, eq_bot_iff]
  rintro u ⟨⟨p, hp, hup⟩, hu_orth⟩
  ext1; funext i; apply Subtype.ext
  by_cases hk : k = 0
  · subst hk
    have hp0 : p.totalDegree = 0 :=
      Nat.eq_zero_of_le_zero ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp hp)
    have hpC : p = MvPolynomial.C (p.coeff 0) := by
      ext s
      rw [MvPolynomial.coeff_C]
      split_ifs with hs
      · subst hs; rfl
      · by_contra hne
        have hle : s.sum (fun _ e ↦ e) ≤ p.totalDegree :=
          Finset.le_sup (f := fun m : Fin d →₀ ℕ ↦ m.sum fun _ e ↦ e)
            (MvPolynomial.mem_support_iff.mpr hne)
        obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hs
        simp only [Finsupp.coe_zero, Pi.zero_apply, ne_eq] at hj
        have hj_le : s j ≤ s.sum (fun _ e ↦ e) :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finsupp.mem_support_iff.mpr (Ne.symm hj))
        omega
    have hup_i : (u.coeff i).1 = MvPolynomial.pderiv i p := congrFun hup i
    rw [hup_i, hpC, MvPolynomial.pderiv_C]; rfl
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
  have hri_deg : (MvPolynomial.pderiv i p).totalDegree ≤ k - 1 := by
    have hmem := FiniteElement.pderiv_mem_restrictTotalDegree_pred_of_mem_localBDMSpace
      (d := d) (k := k) (v := fun _ ↦ p)
      (FiniteElement.mem_localBDMSpace_iff.mpr fun _ ↦
        (MvPolynomial.mem_restrictTotalDegree _ _ _).mp hp) i i
    exact (MvPolynomial.mem_restrictTotalDegree _ _ _).mp hmem
  let q : RefSimplexPolyVec d k :=
    ⟨fun j ↦ if hji : j = i then
      ⟨bubbleTestPoly i (MvPolynomial.pderiv i p),
        (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
          (totalDegree_bubbleTestPoly_le hk1 i hri_deg)⟩
    else 0⟩
  have hq_toPolyVec : ∀ j : Fin d,
      q.toPolyVec j = if j = i then bubbleTestPoly i (MvPolynomial.pderiv i p) else 0 := by
    intro j; dsimp only [RefSimplexPolyVec.toPolyVec, q]; split_ifs <;> rfl
  have hqN0 : q ∈ refFaceNormalVanishingSubspace d k := by
    refine ⟨fun m x hxm ↦ ?_, fun x hxsum ↦ ?_⟩
    · rw [hq_toPolyVec]; split_ifs with hmi
      · subst hmi; simp [bubbleTestPoly, hxm]
      · simp
    · have hzero : ∀ j : Fin d, MvPolynomial.eval x (q.toPolyVec j) = 0 := fun j ↦ by
        rw [hq_toPolyVec]; split_ifs with hji
        · simp [bubbleTestPoly, hxsum]
        · simp
      simp [hzero]
  have hinner : ⟪q, u⟫_ℝ = 0 := hu_orth q hqN0
  have hval : ⟪q, u⟫_ℝ =
      ∫ x in unitRefSimplex d,
        x i * (1 - ∑ m : Fin d, x m) * (MvPolynomial.eval x (MvPolynomial.pderiv i p)) ^ 2 := by
    rw [RefSimplexPolyVec.inner_eq, refSimplexVecInner_def, hup]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [Finset.sum_eq_single i]
    · simp only [hq_toPolyVec, ↓reduceIte]; unfold bubbleTestPoly
      rw [polyGrad_apply, MvPolynomial.eval_mul, MvPolynomial.eval_mul, MvPolynomial.eval_X,
        MvPolynomial.eval_add, map_one, map_neg, map_sum]
      simp only [MvPolynomial.eval_X]; ring
    · intro j _ hji; simp [hq_toPolyVec, hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hval] at hinner
  have hcont : Continuous (fun x : Fin d → ℝ ↦
      x i * (1 - ∑ m : Fin d, x m) * (MvPolynomial.eval x (MvPolynomial.pderiv i p)) ^ 2) := by
    refine ((continuous_apply i).mul (continuous_const.sub
      (continuous_sum_finset Finset.univ (fun m (y : Fin d → ℝ) ↦ y m)
        fun m _ ↦ continuous_apply m))).mul ?_
    exact (continuous_eval_mvPolynomial _).pow 2
  have hnonneg : ∀ x ∈ unitRefSimplex d,
      0 ≤ x i * (1 - ∑ m : Fin d, x m) *
        (MvPolynomial.eval x (MvPolynomial.pderiv i p)) ^ 2 :=
    fun x hx ↦ mul_nonneg (mul_nonneg (hx.1 i) (sub_nonneg.mpr hx.2)) (sq_nonneg _)
  have hint_zero := eq_zero_on_unitRefSimplexInterior_of_setIntegral_eq_zero hcont hnonneg hinner
  have hpderiv_zero : MvPolynomial.pderiv i p = 0 := by
    apply mvPolynomial_eq_zero_of_eval_eq_zero_on_interior
    intro x hx
    have hprod := hint_zero x hx
    have hxi : 0 < x i := hx.1 i
    have h1x : 0 < 1 - ∑ m : Fin d, x m := sub_pos.mpr hx.2
    have hsq : (MvPolynomial.eval x (MvPolynomial.pderiv i p)) ^ 2 = 0 := by
      rcases mul_eq_zero.mp hprod with hleft | hright
      · exfalso; linarith [mul_pos hxi h1x]
      · exact hright
    exact sq_eq_zero_iff.mp hsq
  have hup_i : (u.coeff i).1 = (polyGrad p) i := congrFun hup i
  rw [hup_i, polyGrad_apply, hpderiv_zero]; rfl

/-! ### 4. Strengthened Cauchy–Schwarz Inequality (`(2.7)`) -/

/-- **Strengthened Cauchy–Schwarz inequality** in any finite-dimensional real inner product space:
if `U` and `W` are disjoint submodules (`U ⊓ W = ⊥`), there exists `γ ∈ [0, 1)` such that
`|⟪u, w⟫| ≤ γ * ‖u‖ * ‖w‖` and `(1 - γ) * ‖u‖^2 ≤ ‖u + w‖^2` for all
`u ∈ U` and `w ∈ W`. -/
theorem exists_strengthened_cauchy_schwarz_of_disjoint
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (U W : Submodule ℝ H) (hdisj : Disjoint U W) :
    ∃ γ : ℝ, 0 ≤ γ ∧ γ < 1 ∧
      (∀ u ∈ U, ∀ w ∈ W, |⟪u, w⟫_ℝ| ≤ γ * ‖u‖ * ‖w‖) ∧
      (∀ u ∈ U, ∀ w ∈ W, (1 - γ) * ‖u‖ ^ 2 ≤ ‖u + w‖ ^ 2) := by
  by_cases hU : U = ⊥
  · refine ⟨0, le_rfl, zero_lt_one, ?_, ?_⟩
    · intro u hu _ _; rw [hU, Submodule.mem_bot] at hu; simp [hu]
    · intro u hu _ _; rw [hU, Submodule.mem_bot] at hu; simp [hu]
  · let S : Set U := Metric.sphere (0 : U) 1
    have hS_comp : IsCompact S := isCompact_sphere (0 : U) 1
    have hS_ne : S.Nonempty := by
      have hnt : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hU
      obtain ⟨v, hv⟩ := exists_ne (0 : U)
      have hv0 : ‖(v : H)‖ ≠ 0 := fun hzero ↦ hv (Subtype.ext (norm_eq_zero.mp hzero))
      refine ⟨‖v‖⁻¹ • v, ?_⟩
      simp only [S, Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_norm]
      exact inv_mul_cancel₀ hv0
    let f : U → ℝ := fun u ↦ ‖W.starProjection (u : H)‖
    have hf_cont : Continuous f :=
      (W.starProjection.continuous.comp continuous_subtype_val).norm
    obtain ⟨u₀, hu₀S, hu₀_max⟩ := hS_comp.exists_isMaxOn hS_ne hf_cont.continuousOn
    set γ : ℝ := f u₀
    have hγ_nonneg : 0 ≤ γ := norm_nonneg _
    have hu₀_norm : ‖(u₀ : H)‖ = 1 := by simpa [S] using hu₀S
    have hγ_lt_one : γ < 1 := by
      have hle : γ ≤ 1 := by
        calc
          γ = ‖W.starProjection (u₀ : H)‖ := rfl
          _ ≤ ‖W.starProjection‖ * ‖(u₀ : H)‖ := W.starProjection.le_opNorm (u₀ : H)
          _ ≤ 1 * ‖(u₀ : H)‖ :=
            mul_le_mul_of_nonneg_right W.starProjection_norm_le (norm_nonneg _)
          _ = 1 := by rw [one_mul, hu₀_norm]
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have hpyth : ‖(u₀ : H)‖ ^ 2 =
          ‖W.starProjection (u₀ : H)‖ ^ 2 +
            ‖(u₀ : H) - W.starProjection (u₀ : H)‖ ^ 2 := by
        simpa [sub_eq_add_neg] using (W.norm_sq_eq_add_norm_sq_starProjection (u₀ : H))
      have horth_zero : (u₀ : H) - W.starProjection (u₀ : H) = 0 := by
        have hsq0 : ‖(u₀ : H) - W.starProjection (u₀ : H)‖ ^ 2 = 0 := by
          have h1 : ‖W.starProjection (u₀ : H)‖ = 1 := heq
          rw [hu₀_norm, h1] at hpyth; linarith
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      have hu₀_mem_W : (u₀ : H) ∈ W := by
        rw [sub_eq_zero.mp horth_zero]; exact W.starProjection_apply_mem (u₀ : H)
      have hu₀_zero : (u₀ : H) = 0 :=
        Submodule.disjoint_def.mp hdisj (u₀ : H) u₀.2 hu₀_mem_W
      rw [hu₀_zero, norm_zero] at hu₀_norm
      exact zero_ne_one hu₀_norm
    have hproj_le : ∀ u ∈ U, ‖W.starProjection u‖ ≤ γ * ‖u‖ := by
      intro u hu
      by_cases huz : u = 0
      · simp [huz]
      · have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr huz
        let u' : U := ⟨‖u‖⁻¹ • u, U.smul_mem _ hu⟩
        have hu'S : u' ∈ S := by simp [S, u', norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
        have hmax : f u' ≤ f u₀ := hu₀_max hu'S
        have hscale : f u' = ‖u‖⁻¹ * ‖W.starProjection u‖ := by
          simp only [f, u', map_smul, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hnorm_pos)]
        rw [hscale, inv_mul_le_iff₀ hnorm_pos, mul_comm] at hmax
        exact hmax
    have hcs : ∀ u ∈ U, ∀ w ∈ W, |⟪u, w⟫_ℝ| ≤ γ * ‖u‖ * ‖w‖ := by
      intro u hu w hw
      have hw_proj : W.starProjection w = w := Submodule.starProjection_eq_self_iff.mpr hw
      have hsymm : ⟪u, w⟫_ℝ = ⟪W.starProjection u, w⟫_ℝ := by
        conv_lhs => rw [← hw_proj]
        exact (W.inner_starProjection_left_eq_right u w).symm
      rw [hsymm]
      calc
        |⟪W.starProjection u, w⟫_ℝ| ≤ ‖W.starProjection u‖ * ‖w‖ :=
          abs_real_inner_le_norm _ _
        _ ≤ (γ * ‖u‖) * ‖w‖ := mul_le_mul_of_nonneg_right (hproj_le u hu) (norm_nonneg w)
    refine ⟨γ, hγ_nonneg, hγ_lt_one, hcs, fun u hu w hw ↦ ?_⟩
    have hinner_ge : -(γ * ‖u‖ * ‖w‖) ≤ ⟪u, w⟫_ℝ := by
      linarith [(abs_le.mp (hcs u hu w hw)).1]
    have hquad : 0 ≤ γ * (‖u‖ - ‖w‖) ^ 2 + (1 - γ) * ‖w‖ ^ 2 :=
      add_nonneg (mul_nonneg hγ_nonneg (sq_nonneg _))
        (mul_nonneg (sub_nonneg.mpr hγ_lt_one.le) (sq_nonneg _))
    calc
      (1 - γ) * ‖u‖ ^ 2
          ≤ (1 - γ) * ‖u‖ ^ 2 + (γ * (‖u‖ - ‖w‖) ^ 2 + (1 - γ) * ‖w‖ ^ 2) := by
            linarith
      _ = ‖u‖ ^ 2 - 2 * (γ * ‖u‖ * ‖w‖) + ‖w‖ ^ 2 := by ring
      _ ≤ ‖u‖ ^ 2 + 2 * ⟪u, w⟫_ℝ + ‖w‖ ^ 2 := by linarith
      _ = ‖u + w‖ ^ 2 := (norm_add_sq_real u w).symm

/-- **Reference-element angle bound `(2.7)`**: on the standard unit reference simplex
`\hat T_d`, there exists `γ ∈ [0, 1)` depending only on `(d, k)` such that
`(1 - γ) * ‖p‖^2 ≤ ‖p + w‖^2` for all `p ∈ V_1(\hat T_d)` and `w ∈ V_2(\hat T_d)`. -/
theorem exists_refSimplex_strengthened_cauchy_schwarz (d k : ℕ) :
    ∃ γ : ℝ, 0 ≤ γ ∧ γ < 1 ∧
      ∀ p ∈ refGradSubspace d k, ∀ w ∈ refJumpWeakGradSubspace d k,
        (1 - γ) * ‖p‖ ^ 2 ≤ ‖p + w‖ ^ 2 := by
  obtain ⟨γ, h0, h1, _, hbound⟩ :=
    exists_strengthened_cauchy_schwarz_of_disjoint
      (refGradSubspace d k) (refJumpWeakGradSubspace d k)
      (disjoint_refGradSubspace_refJumpWeakGradSubspace d k)
  exact ⟨γ, h0, h1, hbound⟩

/-- Canonical reference-simplex strengthened Cauchy–Schwarz constant `γ₀ ∈ [0, 1)` on
`\hat T_d` for polynomial degree `k`, depending only on `(d, k)`. -/
def refSimplexSCSConst (d k : ℕ) : ℝ :=
  Classical.choose (exists_refSimplex_strengthened_cauchy_schwarz d k)

theorem refSimplexSCSConst_nonneg (d k : ℕ) : 0 ≤ refSimplexSCSConst d k :=
  (Classical.choose_spec (exists_refSimplex_strengthened_cauchy_schwarz d k)).1

theorem refSimplexSCSConst_lt_one (d k : ℕ) : refSimplexSCSConst d k < 1 :=
  (Classical.choose_spec (exists_refSimplex_strengthened_cauchy_schwarz d k)).2.1

theorem refSimplexSCSConst_spec (d k : ℕ) :
    ∀ p ∈ refGradSubspace d k, ∀ w ∈ refJumpWeakGradSubspace d k,
      (1 - refSimplexSCSConst d k) * ‖p‖ ^ 2 ≤ ‖p + w‖ ^ 2 :=
  (Classical.choose_spec (exists_refSimplex_strengthened_cauchy_schwarz d k)).2.2

/-! ### 5. Affine Matrix Scaling and Degenerate-Simplex Counterexample (`(2.8)`–`(2.9)`) -/

/-- Condition-number bound for invertible matrix scaling: if
`(1 - γ) * ‖p‖^2 ≤ ‖p + w‖^2` with `γ < 1`, then for any invertible linear equivalence
`M : H ≃ₗ[ℝ] H`, `‖M p‖^2` is bounded by
`(‖M‖^2 * ‖M⁻¹‖^2 / (1 - γ)) * ‖M (p + w)‖^2`. -/
theorem norm_map_sq_le_of_strengthened_cauchy_schwarz
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : H ≃ₗ[ℝ] H) {γ : ℝ} (hγ : γ < 1) {p w : H}
    (hbase : (1 - γ) * ‖p‖ ^ 2 ≤ ‖p + w‖ ^ 2) :
    ‖M p‖ ^ 2 ≤
      (‖M.toContinuousLinearMap‖ ^ 2 * ‖M.symm.toContinuousLinearMap‖ ^ 2 / (1 - γ)) *
        ‖M (p + w)‖ ^ 2 := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ
  have hMp : ‖M p‖ ≤ ‖M.toContinuousLinearMap‖ * ‖p‖ :=
    M.toContinuousLinearMap.le_opNorm p
  have hinv : ‖p + w‖ ≤ ‖M.symm.toContinuousLinearMap‖ * ‖M (p + w)‖ := by
    have h := M.symm.toContinuousLinearMap.le_opNorm (M (p + w))
    have hsymm : (M.symm.toContinuousLinearMap) (M (p + w)) = p + w :=
      M.symm_apply_apply (p + w)
    rwa [hsymm] at h
  have hMp_sq : ‖M p‖ ^ 2 ≤ ‖M.toContinuousLinearMap‖ ^ 2 * ‖p‖ ^ 2 := by
    calc
      ‖M p‖ ^ 2 ≤ (‖M.toContinuousLinearMap‖ * ‖p‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hMp 2
      _ = ‖M.toContinuousLinearMap‖ ^ 2 * ‖p‖ ^ 2 := by ring
  have hinv_sq :
      ‖p + w‖ ^ 2 ≤ ‖M.symm.toContinuousLinearMap‖ ^ 2 * ‖M (p + w)‖ ^ 2 := by
    calc
      ‖p + w‖ ^ 2 ≤ (‖M.symm.toContinuousLinearMap‖ * ‖M (p + w)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hinv 2
      _ = ‖M.symm.toContinuousLinearMap‖ ^ 2 * ‖M (p + w)‖ ^ 2 := by ring
  have hp_sq : ‖p‖ ^ 2 ≤ ‖p + w‖ ^ 2 / (1 - γ) := by
    rw [le_div_iff₀ h1γ, mul_comm]; exact hbase
  calc
    ‖M p‖ ^ 2 ≤ ‖M.toContinuousLinearMap‖ ^ 2 * ‖p‖ ^ 2 := hMp_sq
    _ ≤ ‖M.toContinuousLinearMap‖ ^ 2 * (‖p + w‖ ^ 2 / (1 - γ)) :=
      mul_le_mul_of_nonneg_left hp_sq (sq_nonneg _)
    _ ≤ ‖M.toContinuousLinearMap‖ ^ 2 *
          (‖M.symm.toContinuousLinearMap‖ ^ 2 * ‖M (p + w)‖ ^ 2 / (1 - γ)) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hinv_sq h1γ.le) (sq_nonneg _)
    _ = (‖M.toContinuousLinearMap‖ ^ 2 * ‖M.symm.toContinuousLinearMap‖ ^ 2 / (1 - γ)) *
          ‖M (p + w)‖ ^ 2 := by ring

/-- Pointwise action of a linear map `A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _`
on `RefSimplexPolyVec d k`. -/
def refPolyVecLinearMap {d k : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    RefSimplexPolyVec d k →ₗ[ℝ] RefSimplexPolyVec d k where
  toFun u :=
    ⟨fun i ↦ ∑ j : Fin d, (A (EuclideanSpace.single j 1)).ofLp i • u.coeff j⟩
  map_add' u v := by
    refine RefSimplexPolyVec.ext (funext fun i ↦ ?_)
    change (∑ j : Fin d, (A (EuclideanSpace.single j 1)).ofLp i • (u.coeff j + v.coeff j)) =
      (∑ j : Fin d, (A (EuclideanSpace.single j 1)).ofLp i • u.coeff j) +
        (∑ j : Fin d, (A (EuclideanSpace.single j 1)).ofLp i • v.coeff j)
    simp [smul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    refine RefSimplexPolyVec.ext (funext fun i ↦ ?_)
    change (∑ j : Fin d, (A (EuclideanSpace.single j 1)).ofLp i • (c • u.coeff j)) =
      c • (∑ j : Fin d, (A (EuclideanSpace.single j 1)).ofLp i • u.coeff j)
    simp [smul_comm _ c, ← Finset.smul_sum]

theorem eval_refPolyVecLinearMap {d k : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (u : RefSimplexPolyVec d k) (x : Fin d → ℝ) (i : Fin d) :
    MvPolynomial.eval x ((refPolyVecLinearMap A u).toPolyVec i) =
      (A (WithLp.toLp 2 (fun j ↦ MvPolynomial.eval x (u.toPolyVec j)))).ofLp i := by
  have hsum_ofLp : ∀ (s : Finset (Fin d)) (f : Fin d → EuclideanSpace ℝ (Fin d)) (m : Fin d),
      (∑ j ∈ s, f j).ofLp m = ∑ j ∈ s, (f j).ofLp m := by
    intro s f m
    induction s using Finset.induction with
    | empty => simp
    | insert j s hj ih => simp [Finset.sum_insert hj, ih]
  have hsum_sub : ∀ (s : Finset (Fin d))
      (f : Fin d → MvPolynomial.restrictTotalDegree (Fin d) ℝ (k + 1)),
      ((∑ j ∈ s, f j : MvPolynomial.restrictTotalDegree (Fin d) ℝ (k + 1)) :
        MvPolynomial (Fin d) ℝ) = ∑ j ∈ s, (f j : MvPolynomial (Fin d) ℝ) := by
    intro s f
    induction s using Finset.induction with
    | empty => simp
    | insert j s hj ih => simp [Finset.sum_insert hj, ih]
  have hvec :
      WithLp.toLp 2 (fun j ↦ MvPolynomial.eval x (u.toPolyVec j)) =
        ∑ j : Fin d,
          MvPolynomial.eval x (u.toPolyVec j) • EuclideanSpace.single j (1 : ℝ) := by
    ext m; rw [hsum_ofLp]; simp
  rw [hvec, map_sum]
  dsimp only [refPolyVecLinearMap, RefSimplexPolyVec.toPolyVec, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hsum_sub, map_sum, hsum_ofLp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [SetLike.val_smul, eval_smul_mvPolynomial, map_smul]; simp [mul_comm]

theorem refPolyVecLinearMap_comp {d k : ℕ}
    (A B : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (u : RefSimplexPolyVec d k) :
    refPolyVecLinearMap A (refPolyVecLinearMap B u) = refPolyVecLinearMap (A.comp B) u := by
  refine RefSimplexPolyVec.ext (funext fun i ↦ Subtype.ext ?_)
  rw [← sub_eq_zero]
  apply mvPolynomial_eq_zero_of_eval_eq_zero_on_interior
  intro x _; rw [map_sub]
  change MvPolynomial.eval x ((refPolyVecLinearMap A (refPolyVecLinearMap B u)).toPolyVec i) -
      MvPolynomial.eval x ((refPolyVecLinearMap (A.comp B) u).toPolyVec i) = 0
  rw [eval_refPolyVecLinearMap, eval_refPolyVecLinearMap]
  have hinner :
      WithLp.toLp 2 (fun j ↦ MvPolynomial.eval x ((refPolyVecLinearMap B u).toPolyVec j)) =
        B (WithLp.toLp 2 (fun m ↦ MvPolynomial.eval x (u.toPolyVec m))) := by
    ext j; exact eval_refPolyVecLinearMap B u x j
  rw [hinner]; simp [LinearMap.comp_apply]

theorem refPolyVecLinearMap_id {d k : ℕ} (u : RefSimplexPolyVec d k) :
    refPolyVecLinearMap (LinearMap.id : EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin d)) u = u := by
  refine RefSimplexPolyVec.ext (funext fun i ↦ Subtype.ext ?_)
  rw [← sub_eq_zero]
  apply mvPolynomial_eq_zero_of_eval_eq_zero_on_interior
  intro x _; rw [map_sub]
  change MvPolynomial.eval x ((refPolyVecLinearMap LinearMap.id u).toPolyVec i) -
      MvPolynomial.eval x (u.toPolyVec i) = 0
  rw [eval_refPolyVecLinearMap]; simp

/-- Pointwise invertible matrix action on `RefSimplexPolyVec d k` induced by an invertible
linear equivalence `A : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)`. -/
def refPolyVecLinearEquiv {d k : ℕ}
    (A : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    RefSimplexPolyVec d k ≃ₗ[ℝ] RefSimplexPolyVec d k where
  toLinearMap := refPolyVecLinearMap A.toLinearMap
  invFun := refPolyVecLinearMap A.symm.toLinearMap
  left_inv u := by
    change refPolyVecLinearMap A.symm.toLinearMap (refPolyVecLinearMap A.toLinearMap u) = u
    rw [refPolyVecLinearMap_comp, LinearEquiv.symm_comp, refPolyVecLinearMap_id]
  right_inv u := by
    change refPolyVecLinearMap A.toLinearMap (refPolyVecLinearMap A.symm.toLinearMap u) = u
    rw [refPolyVecLinearMap_comp, LinearEquiv.comp_symm, refPolyVecLinearMap_id]

@[simp]
theorem coe_refPolyVecLinearEquiv {d k : ℕ}
    (A : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    (refPolyVecLinearEquiv (k := k) A : RefSimplexPolyVec d k → RefSimplexPolyVec d k) =
      refPolyVecLinearMap A.toLinearMap := by rfl

@[simp]
theorem symm_refPolyVecLinearEquiv {d k : ℕ}
    (A : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    (refPolyVecLinearEquiv (k := k) A).symm = refPolyVecLinearEquiv A.symm := by rfl

theorem norm_refPolyVecLinearMap_le {d k : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (u : RefSimplexPolyVec d k) :
    ‖refPolyVecLinearMap A u‖ ≤ ‖A.toContinuousLinearMap‖ * ‖u‖ := by
  have hsq :
      ‖refPolyVecLinearMap A u‖ ^ 2 ≤ (‖A.toContinuousLinearMap‖ * ‖u‖) ^ 2 := by
    rw [mul_pow, ← real_inner_self_eq_norm_sq (refPolyVecLinearMap A u),
      ← real_inner_self_eq_norm_sq u, RefSimplexPolyVec.inner_eq, RefSimplexPolyVec.inner_eq,
      refSimplexVecInner_def, refSimplexVecInner_def, ← integral_const_mul]
    refine setIntegral_mono_on ?_ ?_ (measurableSet_unitRefSimplex d) fun x _ ↦ ?_
    · exact integrableOn_refSimplex_sum_mul _ _
    · exact (integrableOn_refSimplex_sum_mul _ _).const_mul _
    · let y : EuclideanSpace ℝ (Fin d) :=
        WithLp.toLp 2 (fun j ↦ MvPolynomial.eval x (u.toPolyVec j))
      have hLHS :
          ∑ i : Fin d,
              MvPolynomial.eval x ((refPolyVecLinearMap A u).toPolyVec i) *
                MvPolynomial.eval x ((refPolyVecLinearMap A u).toPolyVec i) =
            ‖A y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [eval_refPolyVecLinearMap]; simp [y, Real.norm_eq_abs, sq]
      have hRHS :
          ‖A.toContinuousLinearMap‖ ^ 2 *
              ∑ i : Fin d,
                MvPolynomial.eval x (u.toPolyVec i) * MvPolynomial.eval x (u.toPolyVec i) =
            ‖A.toContinuousLinearMap‖ ^ 2 * ‖y‖ ^ 2 := by
        congr 1; rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [y, Real.norm_eq_abs, sq]
      rw [hLHS, hRHS, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (A.toContinuousLinearMap.le_opNorm y) 2
  have hnonneg : 0 ≤ ‖A.toContinuousLinearMap‖ * ‖u‖ :=
    mul_nonneg (norm_nonneg _) (norm_nonneg _)
  calc
    ‖refPolyVecLinearMap A u‖ = Real.sqrt (‖refPolyVecLinearMap A u‖ ^ 2) :=
      (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((‖A.toContinuousLinearMap‖ * ‖u‖) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = ‖A.toContinuousLinearMap‖ * ‖u‖ := Real.sqrt_sq hnonneg

theorem opNorm_refPolyVecLinearEquiv_le {d k : ℕ}
    (A : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    ‖(refPolyVecLinearEquiv (k := k) A).toContinuousLinearMap‖ ≤
      ‖A.toContinuousLinearMap‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ ?_
  change ‖refPolyVecLinearEquiv (k := k) A u‖ ≤ _
  rw [coe_refPolyVecLinearEquiv]
  exact norm_refPolyVecLinearMap_le A.toLinearMap u

/-- **Affine matrix-scaled reference-simplex inequality** at `refSimplexSCSConst d k`: combining
the reference-element strengthened Cauchy–Schwarz bound `(2.7)` with
`norm_map_sq_le_of_strengthened_cauchy_schwarz` and the pointwise-to-`L²` operator norm bound
gives a condition-number-dependent bound for any invertible linear map `A` on `ℝ^d`. -/
theorem refSimplexSCSConst_affine_matrix_bound (d k : ℕ)
    (A : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    {p : RefSimplexPolyVec d k} (hp : p ∈ refGradSubspace d k)
    {w : RefSimplexPolyVec d k} (hw : w ∈ refJumpWeakGradSubspace d k) :
    ‖refPolyVecLinearEquiv A p‖ ^ 2 ≤
      (‖A.toContinuousLinearMap‖ ^ 2 *
          ‖A.symm.toContinuousLinearMap‖ ^ 2 / (1 - refSimplexSCSConst d k)) *
        ‖refPolyVecLinearEquiv A (p + w)‖ ^ 2 := by
  have h1 := refSimplexSCSConst_lt_one d k
  have hM := norm_map_sq_le_of_strengthened_cauchy_schwarz
    (refPolyVecLinearEquiv A) h1 (refSimplexSCSConst_spec d k p hp w hw)
  have hnorm1 : ‖(refPolyVecLinearEquiv (k := k) A).toContinuousLinearMap‖ ^ 2 ≤
      ‖A.toContinuousLinearMap‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (opNorm_refPolyVecLinearEquiv_le A) 2
  have hnorm2 : ‖(refPolyVecLinearEquiv (k := k) A).symm.toContinuousLinearMap‖ ^ 2 ≤
      ‖A.symm.toContinuousLinearMap‖ ^ 2 := by
    rw [symm_refPolyVecLinearEquiv]
    exact pow_le_pow_left₀ (norm_nonneg _) (opNorm_refPolyVecLinearEquiv_le A.symm) 2
  exact hM.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul hnorm1 hnorm2 (sq_nonneg _) (sq_nonneg _))
      (sub_pos.mpr h1).le) (sq_nonneg _))

/-- **Affine matrix-scaled reference-simplex inequality**: existential form of
`refSimplexSCSConst_affine_matrix_bound`. -/
theorem exists_refSimplex_affine_matrix_bound (d k : ℕ) :
    ∃ γ : ℝ, 0 ≤ γ ∧ γ < 1 ∧
      ∀ (A : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
        (p : RefSimplexPolyVec d k), p ∈ refGradSubspace d k →
        ∀ w : RefSimplexPolyVec d k, w ∈ refJumpWeakGradSubspace d k →
          ‖refPolyVecLinearEquiv A p‖ ^ 2 ≤
            (‖A.toContinuousLinearMap‖ ^ 2 *
                ‖A.symm.toContinuousLinearMap‖ ^ 2 / (1 - γ)) *
              ‖refPolyVecLinearEquiv A (p + w)‖ ^ 2 :=
  ⟨refSimplexSCSConst d k, refSimplexSCSConst_nonneg d k, refSimplexSCSConst_lt_one d k,
    fun A _ hp _ hw ↦ refSimplexSCSConst_affine_matrix_bound d k A hp hw⟩

private lemma setIntegral_unitRefSimplex_two {g : (Fin 2 → ℝ) → ℝ} (hg : Continuous g) :
    ∫ x in unitRefSimplex 2, g x =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), g ![x, y] := by
  let S : Set (ℝ × ℝ) :=
    { p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) (1 - p.1) }
  have hpre : unitRefSimplex 2 = MeasurableEquiv.finTwoArrow ⁻¹' S := by
    ext x
    simp only [Set.mem_preimage, MeasurableEquiv.finTwoArrow_apply, Set.mem_ofPred_eq, S,
      unitRefSimplex, Set.mem_Icc, Fin.forall_fin_two, Fin.sum_univ_two]
    constructor
    · rintro ⟨⟨hx0, hx1⟩, hsum⟩; exact ⟨⟨hx0, by linarith⟩, ⟨hx1, by linarith⟩⟩
    · rintro ⟨⟨hx0, _⟩, ⟨hx1, hsum⟩⟩; exact ⟨⟨hx0, hx1⟩, by linarith⟩
  have hmp : MeasurePreserving MeasurableEquiv.finTwoArrow volume volume :=
    MeasureTheory.volume_preserving_finTwoArrow ℝ
  have hS_meas : MeasurableSet S := by
    have h1 : MeasurableSet { p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 1 } :=
      (isClosed_le continuous_const continuous_fst).measurableSet.inter
        (isClosed_le continuous_fst continuous_const).measurableSet
    have h2 : MeasurableSet { p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ 1 - p.1 } :=
      (isClosed_le continuous_const continuous_snd).measurableSet.inter
        (isClosed_le continuous_snd (continuous_const.sub continuous_fst)).measurableSet
    have hSeq : S = { p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 1 } ∩
        { p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ 1 - p.1 } := rfl
    rw [hSeq]; exact h1.inter h2
  have hcomp : (fun p : ℝ × ℝ ↦ g ![p.1, p.2]) ∘ MeasurableEquiv.finTwoArrow = g := by
    ext x; simp only [Function.comp_apply, MeasurableEquiv.finTwoArrow_apply]
    congr 1; ext i; fin_cases i <;> rfl
  have hint_S : IntegrableOn (fun p : ℝ × ℝ ↦ g ![p.1, p.2]) S volume := by
    have hint0 : IntegrableOn g (unitRefSimplex 2) volume :=
      integrableOn_unitRefSimplex_of_continuous hg
    rw [hpre, ← hcomp] at hint0
    have hmap : IntegrableOn (fun p : ℝ × ℝ ↦ g ![p.1, p.2]) S
        (volume.map MeasurableEquiv.finTwoArrow) :=
      MeasurableEquiv.finTwoArrow.measurableEmbedding.integrableOn_map_iff.mpr hint0
    rwa [hmp.map_eq] at hmap
  have hstep1 : ∫ x in unitRefSimplex 2, g x = ∫ p in S, g ![p.1, p.2] := by
    rw [hpre, ← hcomp]
    exact hmp.setIntegral_preimage_emb MeasurableEquiv.finTwoArrow.measurableEmbedding
      (fun p ↦ g ![p.1, p.2]) S
  rw [hstep1, ← integral_indicator hS_meas]
  have hind :
      S.indicator (fun p : ℝ × ℝ ↦ g ![p.1, p.2]) =
        fun p : ℝ × ℝ ↦
          (Set.Icc (0 : ℝ) 1).indicator
            (fun x ↦ (Set.Icc (0 : ℝ) (1 - x)).indicator (fun y ↦ g ![x, y]) p.2) p.1 := by
    ext ⟨x, y⟩
    by_cases hx : 0 ≤ x ∧ x ≤ 1 <;> by_cases hy : 0 ≤ y ∧ y ≤ 1 - x <;>
      simp [S, Set.mem_Icc, hx, hy]
  have hint_ind :
      Integrable (fun p : ℝ × ℝ ↦ S.indicator (fun q : ℝ × ℝ ↦ g ![q.1, q.2]) p)
        (volume.prod volume) := by
    rw [← MeasureTheory.Measure.volume_eq_prod]
    exact (integrable_indicator_iff hS_meas).mpr hint_S
  rw [hind, MeasureTheory.Measure.volume_eq_prod (α := ℝ) (β := ℝ),
    MeasureTheory.integral_prod _ (by simpa [hind] using hint_ind)]
  have houter :
      (fun x : ℝ ↦
          ∫ y, (Set.Icc (0 : ℝ) 1).indicator
            (fun a ↦ (Set.Icc (0 : ℝ) (1 - a)).indicator (fun b ↦ g ![a, b]) y) x) =
        (Set.Icc (0 : ℝ) 1).indicator
          (fun x ↦ ∫ y in Set.Icc (0 : ℝ) (1 - x), g ![x, y]) := by
    ext x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · simp only [hx, Set.indicator_of_mem, integral_indicator measurableSet_Icc]
    · simp [hx]
  rw [houter, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hx
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (sub_nonneg.mpr hx.2)]

private lemma integral_zero_one_pow_mul_one_sub_pow : ∀ (b a : ℕ),
    ∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ b =
      (a.factorial * b.factorial : ℝ) / ((a + b + 1).factorial : ℝ)
  | 0, a => by
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, add_zero]
    rw [integral_pow, zero_pow (Nat.succ_ne_zero a), one_pow, sub_zero]
    have ha : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; field_simp [ha]
  | b + 1, a => by
    let u : ℝ → ℝ := fun x ↦ x ^ (a + 1) / ((a + 1 : ℕ) : ℝ)
    let v : ℝ → ℝ := fun x ↦ (1 - x) ^ (b + 1)
    let u' : ℝ → ℝ := fun x ↦ x ^ a
    let v' : ℝ → ℝ := fun x ↦ -(((b + 1 : ℕ) : ℝ) * (1 - x) ^ b)
    have hu : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u (u' x) x := fun x _ ↦ by
      have ha : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hd := (hasDerivAt_pow (a + 1) x).div_const ((a + 1 : ℕ) : ℝ)
      convert hd using 1
      simp only [u', Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; field_simp [ha]
    have hv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt v (v' x) x := fun x _ ↦ by
      have h1mx : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
        simpa [zero_sub] using (hasDerivAt_id x).const_sub (1 : ℝ)
      have hd := (hasDerivAt_pow (b + 1) (1 - x)).comp x h1mx
      exact hd.congr_deriv (by simp [v'])
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
      ((by fun_prop : Continuous u').intervalIntegrable 0 1)
      ((by fun_prop : Continuous v').intervalIntegrable 0 1)
    have hbdry : u 1 * v 1 - u 0 * v 0 = 0 := by
      simp [u, v, zero_pow (Nat.succ_ne_zero a), zero_pow (Nat.succ_ne_zero b)]
    have hrhs : (∫ x in (0 : ℝ)..1, u x * v' x) =
        -(((b + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) *
          ∫ x in (0 : ℝ)..1, x ^ (a + 1) * (1 - x) ^ b := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_; simp only [u, v']; ring
    have hlhs : ∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ (b + 1) =
        (((b + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) *
          ∫ x in (0 : ℝ)..1, x ^ (a + 1) * (1 - x) ^ b := by
      change ∫ x in (0 : ℝ)..1, u' x * v x = _; linarith [hibp, hbdry, hrhs]
    rw [hlhs, integral_zero_one_pow_mul_one_sub_pow b (a + 1)]
    have ha1 : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hfac_a : ((a + 1).factorial : ℝ) = ((a + 1 : ℕ) : ℝ) * (a.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hfac_b : ((b + 1).factorial : ℝ) = ((b + 1 : ℕ) : ℝ) * (b.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [show a + 1 + b + 1 = a + (b + 1) + 1 by omega, hfac_a, hfac_b]
    field_simp [ha1]

private lemma integral_unitRefSimplex_two_monomial (a b : ℕ) :
    ∫ x in unitRefSimplex 2, x 0 ^ a * x 1 ^ b =
      (a.factorial * b.factorial : ℝ) / ((a + b + 2).factorial : ℝ) := by
  rw [setIntegral_unitRefSimplex_two (by fun_prop)]
  have hcongr :
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), ![x, y] 0 ^ a * ![x, y] 1 ^ b) =
        (1 / ((b + 1 : ℕ) : ℝ)) * ∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ (b + 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero b), sub_zero]
    push_cast; ring
  rw [hcongr, integral_zero_one_pow_mul_one_sub_pow (b + 1) a]
  have hb1 : ((b + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hfac_b : ((b + 1).factorial : ℝ) = ((b + 1 : ℕ) : ℝ) * (b.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  rw [hfac_b, show a + (b + 1) + 1 = a + b + 2 by omega]
  field_simp [hb1]

/-- Exact integral of any degree-`≤ 3` bivariate polynomial on `unitRefSimplex 2`. -/
theorem integral_unitRefSimplex_two_poly3
    (c00 c10 c01 c20 c11 c02 c30 c21 c12 c03 : ℝ) :
    ∫ x in unitRefSimplex 2,
      (c00 + c10 * x 0 + c01 * x 1 + c20 * x 0 ^ 2 + c11 * x 0 * x 1 + c02 * x 1 ^ 2 +
        c30 * x 0 ^ 3 + c21 * x 0 ^ 2 * x 1 + c12 * x 0 * x 1 ^ 2 + c03 * x 1 ^ 3) =
      c00 / 2 + c10 / 6 + c01 / 6 + c20 / 12 + c11 / 24 + c02 / 12 +
        c30 / 20 + c21 / 60 + c12 / 60 + c03 / 20 := by
  have hintAdd : ∀ {f g : (Fin 2 → ℝ) → ℝ}, Continuous f → Continuous g →
      (∫ x in unitRefSimplex 2, (f x + g x)) =
        (∫ x in unitRefSimplex 2, f x) + ∫ x in unitRefSimplex 2, g x :=
    fun hf hg ↦ integral_add (integrableOn_unitRefSimplex_of_continuous hf)
      (integrableOn_unitRefSimplex_of_continuous hg)
  have hintMul : ∀ (c : ℝ) {f : (Fin 2 → ℝ) → ℝ},
      (∫ x in unitRefSimplex 2, c * f x) = c * ∫ x in unitRefSimplex 2, f x :=
    fun c f ↦ integral_const_mul c f
  have heq : (fun x : Fin 2 → ℝ ↦
      c00 + c10 * x 0 + c01 * x 1 + c20 * x 0 ^ 2 + c11 * x 0 * x 1 + c02 * x 1 ^ 2 +
        c30 * x 0 ^ 3 + c21 * x 0 ^ 2 * x 1 + c12 * x 0 * x 1 ^ 2 + c03 * x 1 ^ 3) =
      fun x : Fin 2 → ℝ ↦
        c00 * (x 0 ^ 0 * x 1 ^ 0) + (c10 * (x 0 ^ 1 * x 1 ^ 0) + (c01 * (x 0 ^ 0 * x 1 ^ 1) +
        (c20 * (x 0 ^ 2 * x 1 ^ 0) + (c11 * (x 0 ^ 1 * x 1 ^ 1) + (c02 * (x 0 ^ 0 * x 1 ^ 2) +
        (c30 * (x 0 ^ 3 * x 1 ^ 0) + (c21 * (x 0 ^ 2 * x 1 ^ 1) +
        (c12 * (x 0 ^ 1 * x 1 ^ 2) + c03 * (x 0 ^ 0 * x 1 ^ 3))))))))) := by ext x; ring
  rw [heq]
  repeat rw [hintAdd (by fun_prop) (by fun_prop)]
  simp only [hintMul, integral_unitRefSimplex_two_monomial, Nat.factorial]
  norm_num; ring

private lemma mvPoly_two_deg_le_two_decomp (q : MvPolynomial (Fin 2) ℝ)
    (hq : q.totalDegree ≤ 2) :
    ∃ a b c d e f : ℝ,
      q = MvPolynomial.C a + MvPolynomial.C b * MvPolynomial.X 0 +
          MvPolynomial.C c * MvPolynomial.X 1 + MvPolynomial.C d * MvPolynomial.X 0 ^ 2 +
          MvPolynomial.C e * (MvPolynomial.X 0 * MvPolynomial.X 1) +
          MvPolynomial.C f * MvPolynomial.X 1 ^ 2 := by
  let m10 : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let m01 : Fin 2 →₀ ℕ := Finsupp.single 1 1
  let m20 : Fin 2 →₀ ℕ := Finsupp.single 0 2
  let m11 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  let m02 : Fin 2 →₀ ℕ := Finsupp.single 1 2
  refine ⟨q.coeff 0, q.coeff m10, q.coeff m01, q.coeff m20, q.coeff m11, q.coeff m02, ?_⟩
  have hX : ∀ i : Fin 2,
      MvPolynomial.X i = MvPolynomial.monomial (Finsupp.single i 1) (1 : ℝ) := fun _ ↦ rfl
  have hRHS :
      MvPolynomial.C (q.coeff 0) + MvPolynomial.C (q.coeff m10) * MvPolynomial.X 0 +
        MvPolynomial.C (q.coeff m01) * MvPolynomial.X 1 +
        MvPolynomial.C (q.coeff m20) * MvPolynomial.X 0 ^ 2 +
        MvPolynomial.C (q.coeff m11) * (MvPolynomial.X 0 * MvPolynomial.X 1) +
        MvPolynomial.C (q.coeff m02) * MvPolynomial.X 1 ^ 2 =
      MvPolynomial.monomial 0 (q.coeff 0) + MvPolynomial.monomial m10 (q.coeff m10) +
        MvPolynomial.monomial m01 (q.coeff m01) + MvPolynomial.monomial m20 (q.coeff m20) +
        MvPolynomial.monomial m11 (q.coeff m11) + MvPolynomial.monomial m02 (q.coeff m02) := by
    simp only [m10, m01, m20, m11, m02, pow_two, MvPolynomial.C_apply, hX,
      MvPolynomial.monomial_mul_monomial, zero_add, mul_one, ← Finsupp.single_add]
  have hsub : q.support ⊆ {0, m10, m01, m20, m11, m02} := by
    intro s hs
    have hle : s.sum (fun _ k ↦ k) ≤ 2 :=
      (Finset.le_sup (f := fun m : Fin 2 →₀ ℕ ↦ m.sum fun _ k ↦ k) hs).trans hq
    have hsum : s 0 + s 1 ≤ 2 := by simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using hle
    have hs01 : s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) := by
      ext i; fin_cases i <;> simp
    have hcas : (s 0 = 0 ∧ s 1 = 0) ∨ (s 0 = 1 ∧ s 1 = 0) ∨ (s 0 = 0 ∧ s 1 = 1) ∨
        (s 0 = 2 ∧ s 1 = 0) ∨ (s 0 = 1 ∧ s 1 = 1) ∨ (s 0 = 0 ∧ s 1 = 2) := by omega
    rcases hcas with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ |
        ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    all_goals rw [hs01, h0, h1]; simp [m10, m01, m20, m11, m02]
  rw [hRHS]
  conv_lhs =>
    rw [q.as_sum, Finset.sum_subset hsub (fun m _ hm ↦ by
      simp [MvPolynomial.notMem_support_iff.mp hm])]
  repeat rw [Finset.sum_insert (by
    simp [Finsupp.ext_iff, Fin.forall_fin_two, m10, m01, m20, m11, m02])]
  rw [Finset.sum_singleton]; ring

/-- **Degenerate-simplex elementwise blow-up counterexample (`(2.8)`–`(2.9)`)**: there exist
fixed (`ε`-independent) polynomial vector fields `p ∈ V_1(\hat T_2)` (`refGradSubspace 2 1`)
and `w ∈ V_2(\hat T_2)` (`refJumpWeakGradSubspace 2 1`) with `p ≠ 0`, satisfying the
reference-simplex strengthened Cauchy–Schwarz inequality `(2.7)`, together with an invertible
`2 × 2` scaling family `M ε` and positive constants `C_p C_pw : ℝ` (witnessed in the proof by
`C_p = 2` and `C_pw > 0`) such that `‖M_ε p‖^2 = C_p` while `‖M_ε (p + w)‖^2 = C_pw * ε^2`
for all `ε ≠ 0`. -/
theorem exists_degenerate_simplex_angle_blowup :
    ∃ (p w : RefSimplexPolyVec 2 1),
      p ∈ refGradSubspace 2 1 ∧ w ∈ refJumpWeakGradSubspace 2 1 ∧ p ≠ 0 ∧
      (∃ γ : ℝ, 0 ≤ γ ∧ γ < 1 ∧ (1 - γ) * ‖p‖ ^ 2 ≤ ‖p + w‖ ^ 2) ∧
      (∃ (M : ℝ → (EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)))
          (C_p C_pw : ℝ),
        0 < C_p ∧ 0 < C_pw ∧
        ∀ ε : ℝ, ε ≠ 0 →
          ‖refPolyVecLinearEquiv (M ε) p‖ ^ 2 = C_p ∧
          ‖refPolyVecLinearEquiv (M ε) (p + w)‖ ^ 2 = C_pw * ε ^ 2) := by
  have hdegX : ∀ i : Fin 2, (MvPolynomial.X (R := ℝ) i).totalDegree ≤ 1 := fun i ↦ by
    rw [MvPolynomial.totalDegree_X]
  have hdegCmulX : ∀ (c : ℝ) (i : Fin 2),
      (MvPolynomial.C c * MvPolynomial.X i).totalDegree ≤ 2 := fun c i ↦
    (MvPolynomial.totalDegree_mul _ _).trans (by
      rw [MvPolynomial.totalDegree_C, zero_add]; exact (hdegX i).trans (by norm_num))
  have hdegNeg1 : (-1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 := by
    rw [show (-1 : MvPolynomial (Fin 2) ℝ) = MvPolynomial.C (-1) by simp,
      MvPolynomial.totalDegree_C]
    norm_num
  have hp_mem : (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ∈
      MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1 := by
    rw [MvPolynomial.mem_restrictTotalDegree]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hdegX 0) (hdegX 1))
  have h1_mem :
      (1 : MvPolynomial (Fin 2) ℝ) ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ 2 := by
    rw [MvPolynomial.mem_restrictTotalDegree]; simp
  have hw0_mem :
      (-1 + 5 * MvPolynomial.X 0 - 5 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ∈
        MvPolynomial.restrictTotalDegree (Fin 2) ℝ 2 := by
    rw [MvPolynomial.mem_restrictTotalDegree,
      show (-1 + 5 * MvPolynomial.X 0 - 5 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) =
        (-1 : MvPolynomial (Fin 2) ℝ) + MvPolynomial.C 5 * MvPolynomial.X 0 +
          MvPolynomial.C (-5) * MvPolynomial.X 1 by simp only [map_neg, map_ofNat]; ring]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le ((MvPolynomial.totalDegree_add _ _).trans (max_le hdegNeg1 (hdegCmulX 5 0)))
        (hdegCmulX (-5) 1))
  have hw1_mem :
      (-1 - 5 * MvPolynomial.X 0 + 5 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ∈
        MvPolynomial.restrictTotalDegree (Fin 2) ℝ 2 := by
    rw [MvPolynomial.mem_restrictTotalDegree,
      show (-1 - 5 * MvPolynomial.X 0 + 5 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) =
        (-1 : MvPolynomial (Fin 2) ℝ) + MvPolynomial.C (-5) * MvPolynomial.X 0 +
          MvPolynomial.C 5 * MvPolynomial.X 1 by simp only [map_neg, map_ofNat]; ring]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le ((MvPolynomial.totalDegree_add _ _).trans (max_le hdegNeg1 (hdegCmulX (-5) 0)))
        (hdegCmulX 5 1))
  let p : RefSimplexPolyVec 2 1 := ⟨![⟨1, h1_mem⟩, ⟨1, h1_mem⟩]⟩
  let w : RefSimplexPolyVec 2 1 :=
    ⟨![⟨-1 + 5 * MvPolynomial.X 0 - 5 * MvPolynomial.X 1, hw0_mem⟩,
       ⟨-1 - 5 * MvPolynomial.X 0 + 5 * MvPolynomial.X 1, hw1_mem⟩]⟩
  have hp_sub : p ∈ refGradSubspace 2 1 := by
    refine ⟨MvPolynomial.X 0 + MvPolynomial.X 1, hp_mem, ?_⟩
    ext i; fin_cases i <;> simp [p, RefSimplexPolyVec.toPolyVec, MvPolynomial.pderiv_X]
  have hw_sub : w ∈ refJumpWeakGradSubspace 2 1 := by
    intro q hq
    obtain ⟨a0, b0, c0, d0, e0, f0, hq0⟩ := mvPoly_two_deg_le_two_decomp (q.toPolyVec 0)
      ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp (q.coeff 0).2)
    obtain ⟨a1, b1, c1, d1, e1, f1, hq1⟩ := mvPoly_two_deg_le_two_decomp (q.toPolyVec 1)
      ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp (q.coeff 1).2)
    have hx0 : ∀ y : ℝ, a0 + c0 * y + f0 * y ^ 2 = 0 := fun y ↦ by
      have h := hq.1 0 ![0, y] rfl; rw [hq0] at h; simpa using h
    have ha0 : a0 = 0 := by simpa using hx0 0
    have hf0 : f0 = 0 := by have h1 := hx0 1; have h2 := hx0 (-1); linarith
    have hc0 : c0 = 0 := by have h1 := hx0 1; linarith
    have hy0 : ∀ x : ℝ, a1 + b1 * x + d1 * x ^ 2 = 0 := fun x ↦ by
      have h := hq.1 1 ![x, 0] rfl; rw [hq1] at h; simpa using h
    have ha1 : a1 = 0 := by simpa using hy0 0
    have hd1 : d1 = 0 := by have h1 := hy0 1; have h2 := hy0 (-1); linarith
    have hb1 : b1 = 0 := by have h1 := hy0 1; linarith
    have hdiag : ∀ x : ℝ, (b0 * x + d0 * x ^ 2 + e0 * (x * (1 - x))) +
        (c1 * (1 - x) + e1 * (x * (1 - x)) + f1 * (1 - x) ^ 2) = 0 := fun x ↦ by
      have h := hq.2 ![x, 1 - x] (by simp)
      rw [Fin.sum_univ_two, hq0, hq1] at h
      simp only [ha0, hf0, hc0, ha1, hd1, hb1, map_zero, zero_mul, add_zero, zero_add] at h
      simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using h
    have hc1f1 : c1 + f1 = 0 := by simpa using hdiag 0
    have hb0d0 : b0 + d0 = 0 := by simpa using hdiag 1
    have he0e1 : b0 / 2 + d0 / 4 + e0 / 4 + c1 / 2 + e1 / 4 + f1 / 4 = 0 := by
      have h := hdiag (1 / 2); norm_num at h; linarith
    have hd0_eq : d0 = -b0 := by linarith
    have hf1_eq : f1 = -c1 := by linarith
    have he_rel : e0 + e1 = -b0 - c1 := by linarith
    rw [RefSimplexPolyVec.inner_eq, refSimplexVecInner_def]
    have hint_eq :
        (fun x : Fin 2 → ℝ ↦
            ∑ i : Fin 2,
              MvPolynomial.eval x (q.toPolyVec i) * MvPolynomial.eval x (w.toPolyVec i)) =
          fun x : Fin 2 → ℝ ↦
            (0 : ℝ) + (-b0) * x 0 + (-c1) * x 1 +
              (6 * b0) * x 0 ^ 2 + (-e0 - e1 - 5 * b0 - 5 * c1) * x 0 * x 1 +
              (6 * c1) * x 1 ^ 2 + (-5 * b0) * x 0 ^ 3 +
              (5 * b0 + 5 * e0 - 5 * e1) * x 0 ^ 2 * x 1 +
              (5 * c1 - 5 * e0 + 5 * e1) * x 0 * x 1 ^ 2 + (-5 * c1) * x 1 ^ 3 := by
      ext x
      rw [Fin.sum_univ_two, hq0, hq1]
      simp only [w, RefSimplexPolyVec.toPolyVec, Matrix.cons_val_zero, Matrix.cons_val_one,
        ha0, hc0, hf0, ha1, hb1, hd1, hd0_eq, hf1_eq]
      simp only [map_add, map_sub, map_neg, map_one, map_mul, map_ofNat, map_pow,
        MvPolynomial.eval_X, MvPolynomial.eval_C, zero_mul, add_zero, zero_add]
      ring
    rw [hint_eq, integral_unitRefSimplex_two_poly3]; linarith
  have hp_ne : p ≠ 0 := by
    intro hp0
    have h0 := congrArg
      (fun u : RefSimplexPolyVec 2 1 ↦ MvPolynomial.eval ![0, 0] (u.toPolyVec 0)) hp0
    rw [RefSimplexPolyVec.toPolyVec_zero, Pi.zero_apply, map_zero] at h0
    dsimp only [p, RefSimplexPolyVec.toPolyVec, Matrix.cons_val_zero] at h0
    simp only [map_one] at h0; norm_num at h0
  obtain ⟨γ, hγ0, hγ1, hscs⟩ := exists_refSimplex_strengthened_cauchy_schwarz 2 1
  let M_nz : ∀ {ε : ℝ}, ε ≠ 0 →
      (EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    fun {ε} hε ↦
      { toFun := fun v ↦ WithLp.toLp 2 ![v.ofLp 0 + v.ofLp 1, ε * (v.ofLp 0 - v.ofLp 1)]
        invFun := fun y ↦
          WithLp.toLp 2 ![(y.ofLp 0 + ε⁻¹ * y.ofLp 1) / 2, (y.ofLp 0 - ε⁻¹ * y.ofLp 1) / 2]
        map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp <;> ring
        left_inv := fun v ↦ by
          ext i; fin_cases i
          · simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one]
            field_simp [hε]; ring
          · simp only [Fin.isValue, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
            field_simp [hε]; ring
        right_inv := fun y ↦ by
          ext i; fin_cases i
          · simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one]
            field_simp [hε]; ring
          · simp only [Fin.isValue, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
            field_simp [hε]; ring }
  let M : ℝ → (EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := fun ε ↦
    if hε : ε = 0 then LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)) else M_nz hε
  let q₀ : RefSimplexPolyVec 2 1 :=
    ⟨![⟨0, Submodule.zero_mem _⟩,
       ⟨10 * MvPolynomial.X 0 - 10 * MvPolynomial.X 1, by
         rw [MvPolynomial.mem_restrictTotalDegree,
           show (10 * MvPolynomial.X 0 - 10 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) =
             MvPolynomial.C 10 * MvPolynomial.X 0 + MvPolynomial.C (-10) * MvPolynomial.X 1 by
             simp only [map_neg, map_ofNat]; ring]
         exact (MvPolynomial.totalDegree_add _ _).trans
           (max_le (hdegCmulX 10 0) (hdegCmulX (-10) 1))⟩]⟩
  have hq₀_pos : 0 < ‖q₀‖ ^ 2 := by
    have hq₀_ne : q₀ ≠ 0 := by
      intro h0
      have h1 := congrArg
        (fun u : RefSimplexPolyVec 2 1 ↦ MvPolynomial.eval ![1, 0] (u.toPolyVec 1)) h0
      rw [RefSimplexPolyVec.toPolyVec_zero, Pi.zero_apply, map_zero] at h1
      dsimp only [q₀, RefSimplexPolyVec.toPolyVec, Matrix.cons_val_one, Matrix.head_cons] at h1
      simp only [map_sub, map_mul, map_ofNat, MvPolynomial.eval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h1
      norm_num at h1
    exact sq_pos_of_pos (norm_pos_iff.mpr hq₀_ne)
  refine ⟨p, w, hp_sub, hw_sub, hp_ne, ⟨γ, hγ0, hγ1, hscs p hp_sub w hw_sub⟩,
    M, 2, ‖q₀‖ ^ 2, by norm_num, hq₀_pos, fun ε hε ↦ ?_⟩
  have hM_nz : M ε = M_nz hε := by
    dsimp only [M]; split_ifs with h0
    · exact absurd h0 hε
    · exact LinearEquiv.ext fun _ ↦ rfl
  have hMp_eval : ∀ x : Fin 2 → ℝ,
      ∑ i : Fin 2, MvPolynomial.eval x ((refPolyVecLinearEquiv (M ε) p).toPolyVec i) *
        MvPolynomial.eval x ((refPolyVecLinearEquiv (M ε) p).toPolyVec i) = 4 := fun x ↦ by
    rw [Fin.sum_univ_two, coe_refPolyVecLinearEquiv, eval_refPolyVecLinearMap,
      eval_refPolyVecLinearMap, hM_nz]
    dsimp only [M_nz, p, RefSimplexPolyVec.toPolyVec]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, map_one]
    ring
  have hMpw_eq : refPolyVecLinearEquiv (M ε) (p + w) = ε • q₀ := by
    refine RefSimplexPolyVec.ext (funext fun i ↦ Subtype.ext ?_)
    rw [← sub_eq_zero]
    apply mvPolynomial_eq_zero_of_eval_eq_zero_on_interior
    intro x _
    rw [map_sub]
    change MvPolynomial.eval x ((refPolyVecLinearEquiv (M ε) (p + w)).toPolyVec i) -
        MvPolynomial.eval x ((ε • q₀).toPolyVec i) = 0
    rw [coe_refPolyVecLinearEquiv, eval_refPolyVecLinearMap, RefSimplexPolyVec.toPolyVec_smul,
      Pi.smul_apply, eval_smul_mvPolynomial, RefSimplexPolyVec.toPolyVec_add, hM_nz]
    fin_cases i <;>
      · simp [M_nz, p, w, q₀, RefSimplexPolyVec.toPolyVec]
        ring
  refine ⟨?_, ?_⟩
  · rw [← real_inner_self_eq_norm_sq, RefSimplexPolyVec.inner_eq, refSimplexVecInner_def]
    simp_rw [hMp_eval]
    have hconst := integral_unitRefSimplex_two_poly3 4 0 0 0 0 0 0 0 0 0
    simp only [zero_mul, add_zero] at hconst
    exact hconst.trans (by norm_num)
  · rw [hMpw_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]

/-- **Refutation of uniform elementwise affine scaling `(2.9)`**: on `RefSimplexPolyVec 2 1`,
there exist fixed `p ∈ V_1(\hat T_2)` and `w ∈ V_2(\hat T_2)` (`p ≠ 0`) and an invertible
`2 × 2` matrix family `M ε` such that no constant `γ < 1` satisfies
`(1 - γ) * ‖M_ε p‖^2 ≤ ‖M_ε (p + w)‖^2` uniformly over `ε ≠ 0`. -/
theorem not_uniform_t_g_on_refSimplex :
    ∃ (p w : RefSimplexPolyVec 2 1)
      (M : ℝ → (EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))),
      p ∈ refGradSubspace 2 1 ∧ w ∈ refJumpWeakGradSubspace 2 1 ∧ p ≠ 0 ∧
      ¬ ∃ γ : ℝ, γ < 1 ∧ ∀ ε : ℝ, ε ≠ 0 →
        (1 - γ) * ‖refPolyVecLinearEquiv (M ε) p‖ ^ 2 ≤
          ‖refPolyVecLinearEquiv (M ε) (p + w)‖ ^ 2 := by
  obtain ⟨p, w, hp, hw, hp_ne, _, M, C_p, C_pw, hCp, hCpw, hscale⟩ :=
    exists_degenerate_simplex_angle_blowup
  refine ⟨p, w, M, hp, hw, hp_ne, ?_⟩
  rintro ⟨γ, hγ, hbound⟩
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ
  have hpos : 0 < (1 - γ) * C_p / C_pw := div_pos (mul_pos h1γ hCp) hCpw
  let ε : ℝ := Real.sqrt ((1 - γ) * C_p / C_pw) / 2
  have hε_pos : 0 < ε := by positivity
  obtain ⟨hp_eq, hpw_eq⟩ := hscale ε hε_pos.ne'
  have hle := hbound ε hε_pos.ne'
  rw [hp_eq, hpw_eq] at hle
  have hlt : C_pw * ε ^ 2 < (1 - γ) * C_p := by
    dsimp only [ε]
    rw [div_pow, Real.sq_sqrt hpos.le, show C_pw * ((1 - γ) * C_p / C_pw / 2 ^ 2) =
      (1 - γ) * C_p / 4 by field_simp [hCpw.ne']; ring]
    linarith [mul_pos h1γ hCp]
  linarith

end Papers.arxiv_2407_19382
