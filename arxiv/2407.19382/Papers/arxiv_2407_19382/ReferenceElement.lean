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
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Reference Simplex Space Decomposition, Strengthened Cauchy–Schwarz, and Affine Scaling

This module formalizes the reference-element analysis from the proof of Lemma 2.1 in
Ran Zhang and Shangyou Zhang, *Convergent finite elements on arbitrary meshes, the WG method*
(`arXiv:2407.19382`, Section 2, equations `\eqref{t-0}` and `\eqref{t-g}`).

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
  `Papers.arxiv_2407_19382.exists_refSimplex_strengthened_cauchy_schwarz`:
  strengthened Cauchy–Schwarz inequality $|\langle u, w\rangle| \le \gamma \|u\| \|w\|$ with
  $\gamma \in [0, 1)$, yielding `(1 - γ) * ‖p‖^2 ≤ ‖p + w‖^2` (`\eqref{t-0}`).
* `Papers.arxiv_2407_19382.exists_degenerate_simplex_angle_blowup`:
  explicit degenerate-simplex family showing that the uniform elementwise lower bound
  `\eqref{t-g}` does not hold uniformly in the matrix condition number without mesh assumptions.

## Source correspondence

* `max_angle.tex` (`arXiv:2407.19382`, Section 2):
  * Proof of Lemma 2.1, equation `\eqref{t-0}` (lines 228–240):
    `disjoint_refGradSubspace_refJumpWeakGradSubspace`,
    `exists_refSimplex_strengthened_cauchy_schwarz`.
  * Proof of Lemma 2.1, equations `\eqref{Zhang}`–`\eqref{t-g}` (lines 241–268):
    `exists_degenerate_simplex_angle_blowup`.

## Formalization Notes

See `README.md#formalization-notes` (Item 1) regarding the elementwise bound `\eqref{t-g}` on
degenerate simplices.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace
open MeasureTheory

namespace Papers.arxiv_2407_19382

/-! ### 1. Standard Unit Reference Simplex and Polynomial Vanishing -/

/-- Standard unit reference simplex `\hat T_d = {x ∈ ℝ^d : ∀ i, 0 ≤ x i ∧ ∑ i, x i ≤ 1}`. -/
def unitRefSimplex (d : ℕ) : Set (Fin d → ℝ) :=
  { x : Fin d → ℝ | (∀ i : Fin d, 0 ≤ x i) ∧ ∑ i : Fin d, x i ≤ 1 }

/-- Open interior `{x ∈ ℝ^d : ∀ i, 0 < x i ∧ ∑ i, x i < 1}` of `unitRefSimplex d`. -/
def unitRefSimplexInterior (d : ℕ) : Set (Fin d → ℝ) :=
  { x : Fin d → ℝ | (∀ i : Fin d, 0 < x i) ∧ ∑ i : Fin d, x i < 1 }

theorem mem_unitRefSimplex_iff {d : ℕ} {x : Fin d → ℝ} :
    x ∈ unitRefSimplex d ↔ (∀ i : Fin d, 0 ≤ x i) ∧ ∑ i : Fin d, x i ≤ 1 := Iff.rfl

theorem mem_unitRefSimplexInterior_iff {d : ℕ} {x : Fin d → ℝ} :
    x ∈ unitRefSimplexInterior d ↔ (∀ i : Fin d, 0 < x i) ∧ ∑ i : Fin d, x i < 1 := Iff.rfl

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
  obtain ⟨C, hC⟩ := (isCompact_unitRefSimplex d).exists_bound_of_continuousOn hg_cont.continuousOn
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
  have h_le : (g x₀ / 2) * volume.real (Metric.ball x₀ r) ≤ ∫ x in unitRefSimplex d, g x := by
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
      (∀ x : Fin d → ℝ, (∀ i : Fin d, x i ∈ Set.Ioo a b) → MvPolynomial.eval x p = 0) →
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

/-- Any multivariate polynomial in `MvPolynomial (Fin d) ℝ` vanishing on `unitRefSimplexInterior d`
is identically zero. -/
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
def polyGrad {d : ℕ} : MvPolynomial (Fin d) ℝ →ₗ[ℝ] (Fin d → MvPolynomial (Fin d) ℝ) where
  toFun p i := MvPolynomial.pderiv i p
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp

@[simp]
theorem polyGrad_apply {d : ℕ} (p : MvPolynomial (Fin d) ℝ) (i : Fin d) :
    polyGrad p i = MvPolynomial.pderiv i p := rfl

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

/-- Genuine $L^2(\hat T_d)$ inner product on vector polynomials `Fin d → MvPolynomial (Fin d) ℝ`. -/
def refSimplexVecInner (d : ℕ) (p q : Fin d → MvPolynomial (Fin d) ℝ) : ℝ :=
  ∫ x in unitRefSimplex d, ∑ i : Fin d, MvPolynomial.eval x (p i) * MvPolynomial.eval x (q i)

theorem refSimplexVecInner_def (d : ℕ) (p q : Fin d → MvPolynomial (Fin d) ℝ) :
    refSimplexVecInner d p q =
      ∫ x in unitRefSimplex d,
        ∑ i : Fin d, MvPolynomial.eval x (p i) * MvPolynomial.eval x (q i) := rfl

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
      (fun x : Fin d → ℝ ↦ ∑ i : Fin d, MvPolynomial.eval x (p i) * MvPolynomial.eval x (q i))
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
instance instAdd (d k : ℕ) : Add (RefSimplexPolyVec d k) := ⟨fun u v ↦ ⟨u.coeff + v.coeff⟩⟩
instance instNeg (d k : ℕ) : Neg (RefSimplexPolyVec d k) := ⟨fun u ↦ ⟨-u.coeff⟩⟩
instance instSub (d k : ℕ) : Sub (RefSimplexPolyVec d k) := ⟨fun u v ↦ ⟨u.coeff - v.coeff⟩⟩
instance instSMulReal (d k : ℕ) : SMul ℝ (RefSimplexPolyVec d k) := ⟨fun c u ↦ ⟨c • u.coeff⟩⟩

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

@[simp]
theorem toPolyVec_zero (d k : ℕ) : (0 : RefSimplexPolyVec d k).toPolyVec = 0 := rfl

@[simp]
theorem toPolyVec_add {d k : ℕ} (u v : RefSimplexPolyVec d k) :
    (u + v).toPolyVec = u.toPolyVec + v.toPolyVec := rfl

@[simp]
theorem toPolyVec_smul {d k : ℕ} (c : ℝ) (u : RefSimplexPolyVec d k) :
    (c • u).toPolyVec = c • u.toPolyVec := rfl

/-- Linear equivalence between `RefSimplexPolyVec d k` and
`Fin d → MvPolynomial.restrictTotalDegree (Fin d) ℝ (k + 1)`. -/
def toPiEquiv (d k : ℕ) :
    RefSimplexPolyVec d k ≃ₗ[ℝ] (Fin d → MvPolynomial.restrictTotalDegree (Fin d) ℝ (k + 1)) where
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
    ext1
    funext i
    exact Subtype.ext (congrFun hu i)
  add_left u v w := by
    simp only [refSimplexVecInner_def, toPolyVec_add]
    rw [← integral_add (integrableOn_refSimplex_sum_mul u.toPolyVec w.toPolyVec)
      (integrableOn_refSimplex_sum_mul v.toPolyVec w.toPolyVec)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.add_apply, MvPolynomial.eval_add, add_mul]
  smul_left u v c := by
    simp only [refSimplexVecInner_def, toPolyVec_smul, RCLike.conj_to_real]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.smul_apply, eval_smul_mvPolynomial, mul_assoc]

instance instNormedAddCommGroup (d k : ℕ) : NormedAddCommGroup (RefSimplexPolyVec d k) :=
  InnerProductSpace.Core.toNormedAddCommGroup (cd := core d k)

instance instInnerProductSpace (d k : ℕ) : InnerProductSpace ℝ (RefSimplexPolyVec d k) :=
  InnerProductSpace.ofCore (core d k).toCore

theorem inner_eq (d k : ℕ) (u v : RefSimplexPolyVec d k) :
    ⟪u, v⟫_ℝ = refSimplexVecInner d u.toPolyVec v.toPolyVec := rfl

end RefSimplexPolyVec

/-! ### 3. Subspaces `V_1(\hat T_d)` and `V_2(\hat T_d)` and Disjointness (`\eqref{t-0}`) -/

/-- Reference polynomial gradient subspace `V_1(\hat T_d) = {\hat\nabla \hat v_0 : \hat v_0 ∈ P_k}`.
-/
def refGradSubspace (d k : ℕ) : Submodule ℝ (RefSimplexPolyVec d k) where
  carrier := { u | ∃ p ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ k, u.toPolyVec = polyGrad p }
  zero_mem' := ⟨0, Submodule.zero_mem _, by
    funext i
    simp [RefSimplexPolyVec.toPolyVec_zero]⟩
  add_mem' := by
    rintro u v ⟨p, hp, hup⟩ ⟨q, hq, hvq⟩
    refine ⟨p + q, Submodule.add_mem _ hp hq, ?_⟩
    rw [RefSimplexPolyVec.toPolyVec_add, hup, hvq, map_add]
  smul_mem' c _ := by
    rintro ⟨p, hp, hup⟩
    refine ⟨c • p, Submodule.smul_mem _ c hp, ?_⟩
    rw [RefSimplexPolyVec.toPolyVec_smul, hup, map_smul]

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

/-- Boundary-jump weak-gradient subspace `V_2(\hat T_d) = N_0(\hat T_d)^\perp \le [P_{k+1}]^d`. -/
def refJumpWeakGradSubspace (d k : ℕ) : Submodule ℝ (RefSimplexPolyVec d k) :=
  (refFaceNormalVanishingSubspace d k)ᗮ

private lemma totalDegree_neg_eq (d : ℕ) (p : MvPolynomial (Fin d) ℝ) :
    (-p).totalDegree = p.totalDegree := by
  have hsupp : (-p).support = p.support := by
    ext s
    simp [MvPolynomial.mem_support_iff]
  simp only [MvPolynomial.totalDegree, hsupp]

private lemma totalDegree_sum_X_le (d : ℕ) :
    (∑ m : Fin d, MvPolynomial.X (R := ℝ) m).totalDegree ≤ 1 := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun s hs ↦ ?_
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hs
  obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  rw [MvPolynomial.coeff_X] at hm
  split_ifs at hm with hsm
  · subst hsm
    simp
  · exact absurd rfl hm

private noncomputable def bubbleTestPoly {d : ℕ} (i : Fin d) (r : MvPolynomial (Fin d) ℝ) :
    MvPolynomial (Fin d) ℝ :=
  MvPolynomial.X i * (1 + -(∑ m : Fin d, MvPolynomial.X m)) * r

private lemma totalDegree_bubbleTestPoly_le {d k : ℕ} (hk : 1 ≤ k) (i : Fin d)
    {r : MvPolynomial (Fin d) ℝ} (hr : r.totalDegree ≤ k - 1) :
    (bubbleTestPoly i r).totalDegree ≤ k + 1 := by
  let q : MvPolynomial (Fin d) ℝ :=
    MvPolynomial.X i * (1 + -(∑ m : Fin d, MvPolynomial.X m))
  have h1 : (MvPolynomial.X (R := ℝ) i).totalDegree ≤ 1 := by
    rw [MvPolynomial.totalDegree_X]
  have h2 : (1 + -(∑ m : Fin d, MvPolynomial.X (R := ℝ) m)).totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · simp
    · rw [totalDegree_neg_eq]
      exact totalDegree_sum_X_le d
  have h12 : q.totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_mul _ _).trans (by omega)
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
  ext1
  funext i
  apply Subtype.ext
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
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr (Ne.symm hj))
        omega
    have hup_i : (u.coeff i).1 = MvPolynomial.pderiv i p := congrFun hup i
    rw [hup_i, hpC, MvPolynomial.pderiv_C]
    rfl
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
  have hri_deg : (MvPolynomial.pderiv i p).totalDegree ≤ k - 1 := by
    have hmem := FiniteElement.pderiv_mem_restrictTotalDegree_pred_of_mem_localBDMSpace
      (d := d) (k := k) (v := fun _ ↦ p)
      (FiniteElement.mem_localBDMSpace_iff.mpr fun _ ↦
        (MvPolynomial.mem_restrictTotalDegree _ _ _).mp hp)
      i i
    exact (MvPolynomial.mem_restrictTotalDegree _ _ _).mp hmem
  let q : RefSimplexPolyVec d k :=
    ⟨fun j ↦ if hji : j = i then
      ⟨bubbleTestPoly i (MvPolynomial.pderiv i p),
        (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
          (totalDegree_bubbleTestPoly_le hk1 i hri_deg)⟩
    else 0⟩
  have hq_toPolyVec : ∀ j : Fin d,
      q.toPolyVec j = if j = i then bubbleTestPoly i (MvPolynomial.pderiv i p) else 0 := by
    intro j
    dsimp only [RefSimplexPolyVec.toPolyVec, q]
    split_ifs <;> rfl
  have hqN0 : q ∈ refFaceNormalVanishingSubspace d k := by
    refine ⟨fun m x hxm ↦ ?_, fun x hxsum ↦ ?_⟩
    · rw [hq_toPolyVec]
      split_ifs with hmi
      · subst hmi
        simp [bubbleTestPoly, hxm]
      · simp
    · have hzero : ∀ j : Fin d, MvPolynomial.eval x (q.toPolyVec j) = 0 := by
        intro j
        rw [hq_toPolyVec]
        split_ifs with hji
        · simp [bubbleTestPoly, hxsum]
        · simp
      simp [hzero]
  have hinner : ⟪q, u⟫_ℝ = 0 := hu_orth q hqN0
  have hval : ⟪q, u⟫_ℝ =
      ∫ x in unitRefSimplex d,
        x i * (1 - ∑ m : Fin d, x m) * (MvPolynomial.eval x (MvPolynomial.pderiv i p)) ^ 2 := by
    rw [RefSimplexPolyVec.inner_eq, refSimplexVecInner_def, hup]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Finset.sum_eq_single i]
    · simp only [hq_toPolyVec, ↓reduceIte]
      unfold bubbleTestPoly
      rw [polyGrad_apply, MvPolynomial.eval_mul, MvPolynomial.eval_mul, MvPolynomial.eval_X,
        MvPolynomial.eval_add, map_one, map_neg, map_sum]
      simp only [MvPolynomial.eval_X]
      ring
    · intro j _ hji
      simp [hq_toPolyVec, hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hval] at hinner
  have hcont : Continuous (fun x : Fin d → ℝ ↦
      x i * (1 - ∑ m : Fin d, x m) * (MvPolynomial.eval x (MvPolynomial.pderiv i p)) ^ 2) := by
    refine ((continuous_apply i).mul (continuous_const.sub
      (continuous_sum_finset Finset.univ (fun m (y : Fin d → ℝ) ↦ y m)
        fun m _ ↦ continuous_apply m))).mul ?_
    exact (continuous_eval_mvPolynomial _).pow 2
  have hnonneg : ∀ x ∈ unitRefSimplex d,
      0 ≤ x i * (1 - ∑ m : Fin d, x m) * (MvPolynomial.eval x (MvPolynomial.pderiv i p)) ^ 2 := by
    intro x hx
    exact mul_nonneg (mul_nonneg (hx.1 i) (sub_nonneg.mpr hx.2)) (sq_nonneg _)
  have hint_zero := eq_zero_on_unitRefSimplexInterior_of_setIntegral_eq_zero hcont hnonneg hinner
  have hpderiv_zero : MvPolynomial.pderiv i p = 0 := by
    apply mvPolynomial_eq_zero_of_eval_eq_zero_on_interior
    intro x hx
    have hprod := hint_zero x hx
    have hxi : 0 < x i := hx.1 i
    have h1x : 0 < 1 - ∑ m : Fin d, x m := sub_pos.mpr hx.2
    have hsq : (MvPolynomial.eval x (MvPolynomial.pderiv i p)) ^ 2 = 0 := by
      rcases mul_eq_zero.mp hprod with hleft | hright
      · exfalso
        linarith [mul_pos hxi h1x]
      · exact hright
    exact sq_eq_zero_iff.mp hsq
  have hup_i : (u.coeff i).1 = (polyGrad p) i := congrFun hup i
  rw [hup_i, polyGrad_apply, hpderiv_zero]
  rfl

/-! ### 4. Strengthened Cauchy–Schwarz Inequality (`\eqref{t-0}`) -/

/-- **Strengthened Cauchy–Schwarz inequality** in any finite-dimensional real inner product space:
if `U` and `W` are disjoint submodules (`U ⊓ W = ⊥`), there exists `γ ∈ [0, 1)` such that
`|⟪u, w⟫| ≤ γ * ‖u‖ * ‖w‖` and `(1 - γ) * ‖u‖^2 ≤ ‖u + w‖^2` for all `u ∈ U`, `w ∈ W`. -/
theorem exists_strengthened_cauchy_schwarz_of_disjoint
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (U W : Submodule ℝ H) (hdisj : Disjoint U W) :
    ∃ γ : ℝ, 0 ≤ γ ∧ γ < 1 ∧
      (∀ u ∈ U, ∀ w ∈ W, |⟪u, w⟫_ℝ| ≤ γ * ‖u‖ * ‖w‖) ∧
      (∀ u ∈ U, ∀ w ∈ W, (1 - γ) * ‖u‖ ^ 2 ≤ ‖u + w‖ ^ 2) := by
  by_cases hU : U = ⊥
  · refine ⟨0, le_rfl, zero_lt_one, ?_, ?_⟩
    · intro u hu _ _
      rw [hU, Submodule.mem_bot] at hu
      simp [hu]
    · intro u hu _ _
      rw [hU, Submodule.mem_bot] at hu
      simp [hu]
  · let S : Set U := Metric.sphere (0 : U) 1
    have hS_comp : IsCompact S := isCompact_sphere (0 : U) 1
    have hS_ne : S.Nonempty := by
      have hnt : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hU
      obtain ⟨v, hv⟩ := exists_ne (0 : U)
      have hv0 : ‖(v : H)‖ ≠ 0 := by
        intro hzero
        exact hv (Subtype.ext (norm_eq_zero.mp hzero))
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
    have hu₀_norm : ‖(u₀ : H)‖ = 1 := by
      simpa [S] using hu₀S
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
          ‖W.starProjection (u₀ : H)‖ ^ 2 + ‖(u₀ : H) - W.starProjection (u₀ : H)‖ ^ 2 := by
        simpa [sub_eq_add_neg] using
          (W.norm_sq_eq_add_norm_sq_starProjection (u₀ : H))
      have horth_zero : (u₀ : H) - W.starProjection (u₀ : H) = 0 := by
        have hsq0 : ‖(u₀ : H) - W.starProjection (u₀ : H)‖ ^ 2 = 0 := by
          have h1 : ‖W.starProjection (u₀ : H)‖ = 1 := heq
          rw [hu₀_norm, h1] at hpyth
          linarith
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      have hu₀_mem_W : (u₀ : H) ∈ W := by
        rw [sub_eq_zero.mp horth_zero]
        exact W.starProjection_apply_mem (u₀ : H)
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
        have hu'S : u' ∈ S := by
          simp [S, u', norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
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
        _ ≤ (γ * ‖u‖) * ‖w‖ :=
          mul_le_mul_of_nonneg_right (hproj_le u hu) (norm_nonneg w)
    refine ⟨γ, hγ_nonneg, hγ_lt_one, hcs, fun u hu w hw ↦ ?_⟩
    have hinner_ge : -(γ * ‖u‖ * ‖w‖) ≤ ⟪u, w⟫_ℝ := by
      linarith [(abs_le.mp (hcs u hu w hw)).1]
    have hquad : 0 ≤ γ * (‖u‖ - ‖w‖) ^ 2 + (1 - γ) * ‖w‖ ^ 2 :=
      add_nonneg (mul_nonneg hγ_nonneg (sq_nonneg _))
        (mul_nonneg (sub_nonneg.mpr hγ_lt_one.le) (sq_nonneg _))
    calc
      (1 - γ) * ‖u‖ ^ 2
          ≤ (1 - γ) * ‖u‖ ^ 2 + (γ * (‖u‖ - ‖w‖) ^ 2 + (1 - γ) * ‖w‖ ^ 2) := by linarith
      _ = ‖u‖ ^ 2 - 2 * (γ * ‖u‖ * ‖w‖) + ‖w‖ ^ 2 := by ring
      _ ≤ ‖u‖ ^ 2 + 2 * ⟪u, w⟫_ℝ + ‖w‖ ^ 2 := by linarith
      _ = ‖u + w‖ ^ 2 := (norm_add_sq_real u w).symm

/-- **Reference-element angle bound `\eqref{t-0}`**: on the standard unit reference simplex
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

/-! ### 5. Affine Matrix Scaling and Degenerate-Simplex Counterexample (`\eqref{t-g}`) -/

/-- Condition-number bound for invertible matrix scaling: if `(1 - γ) * ‖p‖^2 ≤ ‖p + w‖^2` with
`γ < 1`, then for any invertible linear equivalence `M : H ≃ₗ[ℝ] H`, `‖M p‖^2` is bounded by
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
  have hinv_sq : ‖p + w‖ ^ 2 ≤ ‖M.symm.toContinuousLinearMap‖ ^ 2 * ‖M (p + w)‖ ^ 2 := by
    calc
      ‖p + w‖ ^ 2 ≤ (‖M.symm.toContinuousLinearMap‖ * ‖M (p + w)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hinv 2
      _ = ‖M.symm.toContinuousLinearMap‖ ^ 2 * ‖M (p + w)‖ ^ 2 := by ring
  have hp_sq : ‖p‖ ^ 2 ≤ ‖p + w‖ ^ 2 / (1 - γ) := by
    rw [le_div_iff₀ h1γ, mul_comm]
    exact hbase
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

/-- **Degenerate-simplex elementwise blow-up counterexample**: for every `ε > 0`, there exist an
invertible 3×3 scaling matrix `M_ε` (corresponding to a sliver tetrahedron of thickness `ε`) and
vectors `p, w ∈ EuclideanSpace ℝ (Fin 3)` with `p ≠ 0` such that `‖M_ε p‖^2 = 1` while
`‖M_ε (p + w)‖^2 = 2 * ε^2`, refuting any `ε`-independent lower bound
`‖M_ε (p + w)‖^2 ≥ (1 - γ) * ‖M_ε p‖^2` with `γ < 1` on arbitrary simplices (`\eqref{t-g}`). -/
theorem exists_degenerate_simplex_angle_blowup {ε : ℝ} (hε : ε ≠ 0) :
    ∃ (M : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
      (p w : EuclideanSpace ℝ (Fin 3)),
      p ≠ 0 ∧ ‖M p‖ ^ 2 = 1 ∧ ‖M (p + w)‖ ^ 2 = 2 * ε ^ 2 := by
  let fwd : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun v ↦ WithLp.toLp 2 ![v.ofLp 0 + v.ofLp 1 + v.ofLp 2, ε * v.ofLp 1, ε * v.ofLp 2]
      map_add' := fun u v ↦ by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v ↦ by
        ext i; fin_cases i <;> simp <;> ring }
  let inv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun y ↦
        WithLp.toLp 2 ![y.ofLp 0 - ε⁻¹ * y.ofLp 1 - ε⁻¹ * y.ofLp 2, ε⁻¹ * y.ofLp 1, ε⁻¹ * y.ofLp 2]
      map_add' := fun u v ↦ by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v ↦ by
        ext i; fin_cases i <;> simp <;> ring }
  let M : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toLinearMap := fwd
      invFun := inv
      left_inv := fun v ↦ by
        ext i
        fin_cases i <;> simp [fwd, inv, inv_mul_cancel_left₀ hε]
        ring
      right_inv := fun y ↦ by
        ext i
        fin_cases i <;> simp [fwd, inv, mul_inv_cancel_left₀ hε]
        ring }
  let p : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1, 0, 0]
  let w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1, 1, 1]
  refine ⟨M, p, w, ?_, ?_, ?_⟩
  · intro hp0
    have h0 : p.ofLp 0 = 0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z.ofLp 0) hp0
    simp [p] at h0
  · rw [EuclideanSpace.norm_sq_eq]
    simp [M, fwd, p, Fin.sum_univ_three]
  · rw [EuclideanSpace.norm_sq_eq]
    simp [M, fwd, p, w, Fin.sum_univ_three]
    ring

end Papers.arxiv_2407_19382
