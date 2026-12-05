module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ala' Alalabi and Kirsten Morris, "Finite-time Linear-Quadratic optimal control of partial
differential-algebraic equations", arXiv:2404.03766 (v1), https://arxiv.org/abs/2404.03766.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2404_03766.GeneralRiccatiSolutions
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Counterexamples for Compiled-Source Discrepancies (`arXiv:2404.03766v1`)

This module provides compiling, constructive counterexamples on a genuine radial degree-0 PDAE
`twoDimPDAE` (`X = Z = EuclideanSpace ℝ (Fin 2)`, `U = ℝ`) demonstrating the exact scope
conditions for three discrepancies in `ex_article.tex`
(`arXiv:2404.03766v1`):

1. **Theorem 3.2 (`ex_article.tex:311-318, 400`) — Initial-value consistency for `u^{opt} ∈ 𝒰_a`**:
   For `G = Q = 0`, `R = I`, `B = (1, 1)`, and `x_i = (0, 1)`, the unique minimizer on
   `C([0, 1]; ℝ)` is `u^{opt} ≡ 0`, which violates `(x_i)₀ = -B̃₀ u^{opt}(0)` and hence does not
   belong to `𝒰_a` unless `x_i` satisfies the consistency compatibility condition.
2. **Theorem 3.2 proof (`ex_article.tex:361-364`) — Omitted terminal `G₁` term in `F u₁ - F u₂`**:
   When `G₁ ≠ 0` and `Q₁ = 0`, the fixed-point map difference `(F u₁)(0) - (F u₂)(0)` retains the
   nonzero terminal term `-R̃⁻¹ B̃₁† T†(t_f) G₁ (V₁ u₁(t_f) - V₁ u₂(t_f))`.
3. **Theorem 4.6, equation (4.23a) (`ex_article.tex:574-575, 661`) — `R⁻¹` vs `R̃⁻¹` off the
   consistency manifold**:
   When `Q₀ ≠ 0`, `B₀ ≠ 0`, and `B₁ ≠ 0` (`R̃ = 2 I ≠ R`), `Π̃₁(t)` solves equation (4.23a)
   identically along all optimal trajectories `x^{opt}(t)` (and on all of `D(A)` when
   `Q P^{X₀} = 0`), whereas evaluating the `R⁻¹` left-hand side of equation (4.23a) at
   `x^a = x^b = (1, 0) ∈ D(A)` outside the consistency manifold yields `-1/2 ≠ 0`.

## Source correspondence

Corresponds to `README.md#formalization-notes` and
`ex_article.tex` (`arXiv:2404.03766v1`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Semigroups
open scoped Topology NNReal RealInnerProductSpace

namespace Papers.arxiv_2404_03766

namespace Errata

/-- Two-dimensional Euclidean Hilbert space `ℝ²` used for counterexample state and range spaces. -/
abbrev Vec2 : Type := EuclideanSpace ℝ (Fin 2)

/-- First basis vector `e₀ = (1, 0) ∈ EuclideanSpace ℝ (Fin 2)`. -/
def vecE0 : Vec2 := WithLp.toLp 2 ![1, 0]

/-- Second basis vector `e₁ = (0, 1) ∈ EuclideanSpace ℝ (Fin 2)`. -/
def vecE1 : Vec2 := WithLp.toLp 2 ![0, 1]

@[simp]
theorem vecE0_apply_zero : vecE0 0 = 1 := rfl

@[simp]
theorem vecE0_apply_one : vecE0 1 = 0 := rfl

@[simp]
theorem vecE1_apply_zero : vecE1 0 = 0 := rfl

@[simp]
theorem vecE1_apply_one : vecE1 1 = 1 := rfl

/-- Diagonal `2 × 2` continuous linear operator `diag(d₀, d₁)` on `Vec2`. -/
def diag2 (d0 d1 : ℝ) : Vec2 →L[ℝ] Vec2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![d0 * x 0, d1 * x 1]
      map_add' := fun x y ↦ by
        ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c x ↦ by
        ext i; fin_cases i <;> simp [mul_left_comm] }

@[simp]
theorem diag2_apply_zero (d0 d1 : ℝ) (x : Vec2) : diag2 d0 d1 x 0 = d0 * x 0 := rfl

@[simp]
theorem diag2_apply_one (d0 d1 : ℝ) (x : Vec2) : diag2 d0 d1 x 1 = d1 * x 1 := rfl

theorem diag2_comp (a0 a1 b0 b1 : ℝ) :
    (diag2 a0 a1).comp (diag2 b0 b1) = diag2 (a0 * b0) (a1 * b1) := by
  ext x i; fin_cases i <;> simp [mul_assoc]

theorem isSelfAdjoint_diag2 (d0 d1 : ℝ) : IsSelfAdjoint (diag2 d0 d1) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪diag2 d0 d1 x, y⟫ = ⟪x, diag2 d0 d1 y⟫
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
    diag2_apply_zero, diag2_apply_one]
  ring

/-- Scalar input operator `u ↦ (b₁ u, b₀ u)` from `ℝ` to `Vec2`. -/
def input2 (b1 b0 : ℝ) : ℝ →L[ℝ] Vec2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 ![b1 * u, b0 * u]
      map_add' := fun u v ↦ by
        ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c u ↦ by
        ext i; fin_cases i <;> simp [mul_left_comm] }

@[simp]
theorem input2_apply_zero (b1 b0 u : ℝ) : input2 b1 b0 u 0 = b1 * u := rfl

@[simp]
theorem input2_apply_one (b1 b0 u : ℝ) : input2 b1 b0 u 1 = b0 * u := rfl

@[simp]
theorem input2_adjoint_apply (b1 b0 : ℝ) (z : Vec2) :
    (input2 b1 b0).adjoint z = b1 * z 0 + b0 * z 1 := by
  have h : ⟪(1 : ℝ), (input2 b1 b0).adjoint z⟫ = ⟪input2 b1 b0 1, z⟫ :=
    ContinuousLinearMap.adjoint_inner_right (input2 b1 b0) 1 z
  simp only [RCLike.inner_apply, conj_trivial, mul_one, PiLp.inner_apply, Fin.sum_univ_two,
    input2_apply_zero, input2_apply_one] at h
  linarith

/-- Linear operator `A = diag(-1, 1)` on `Vec2` with full domain `⊤`. -/
def twoDimA : Vec2 →ₗ.[ℝ] Vec2 where
  domain := ⊤
  toFun :=
    { toFun := fun x ↦ diag2 (-1) 1 (x : Vec2)
      map_add' := fun _ _ ↦ (diag2 (-1) 1).map_add _ _
      map_smul' := fun _ _ ↦ (diag2 (-1) 1).map_smul _ _ }

/-- Two-dimensional radial degree-0 PDAE on `X = Z = EuclideanSpace ℝ (Fin 2)`, `U = ℝ`:
`E = diag(1, 0)`, `A = diag(-1, 1)`, `B u = (b₁ u, b₀ u)`, `P^{X₁} = P^{Z₁} = diag(1, 0)`. -/
def twoDimPDAE (b1 b0 : ℝ) : RadialPDAE Vec2 Vec2 ℝ where
  E := diag2 1 0
  A := twoDimA
  isClosed_A := by
    have hgraph : (twoDimA.graph : Set (Vec2 × Vec2)) =
        { p : Vec2 × Vec2 | diag2 (-1) 1 p.1 = p.2 } := by
      ext ⟨x, y⟩
      simp [twoDimA, LinearPMap.mem_graph_iff, eq_comm]
    change _root_.IsClosed (twoDimA.graph : Set (Vec2 × Vec2))
    rw [hgraph]
    exact isClosed_eq ((diag2 (-1) 1).continuous.comp continuous_fst) continuous_snd
  dense_domain_A := by
    change Dense (⊤ : Set Vec2)
    exact dense_univ
  B := input2 b1 b0
  PX1 := diag2 1 0
  PZ1 := diag2 1 0
  PX1_idem := by rw [diag2_comp]; norm_num
  PZ1_idem := by rw [diag2_comp]; norm_num
  intertwine_E := rfl
  PX1_mem_domain := fun _ ↦ trivial
  intertwine_A := fun x ↦ by
    have htwo (y : twoDimA.domain) : (twoDimA y : Vec2) = diag2 (-1) 1 (y : Vec2) := rfl
    rw [htwo, htwo]
    ext i; fin_cases i <;> simp [diag2]
  E_comp_PX0 := by
    ext x i; fin_cases i <;> simp [diag2]
  E1Inv := diag2 1 0
  PX1_comp_E1Inv := by rw [diag2_comp]; norm_num
  E1Inv_comp_PZ1 := by rw [diag2_comp]; norm_num
  E1Inv_comp_E := by rw [diag2_comp]; norm_num
  E_comp_E1Inv := by rw [diag2_comp]; norm_num
  A0Inv := diag2 0 1
  PX1_comp_A0Inv := by ext x i; fin_cases i <;> simp [diag2]
  A0Inv_comp_PZ1 := by ext x i; fin_cases i <;> simp [diag2]
  A0Inv_mem_domain := fun _ ↦ trivial
  A_A0Inv := fun z ↦ by
    have htwo (y : twoDimA.domain) : (twoDimA y : Vec2) = diag2 (-1) 1 (y : Vec2) := rfl
    rw [htwo]
    ext i; fin_cases i <;> simp [diag2]
  A0Inv_A := fun x ↦ by
    have htwo (y : twoDimA.domain) : (twoDimA y : Vec2) = diag2 (-1) 1 (y : Vec2) := rfl
    rw [htwo]
    ext i; fin_cases i <;> simp [diag2]
  T :=
    { toFun := fun t ↦ Real.exp (-(t : ℝ)) • ContinuousLinearMap.id ℝ _
      map_zero' := by simp
      map_add' := fun s t ↦ by
        ext x
        simp only [NNReal.coe_add, neg_add, Real.exp_add, smul_apply,
          ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, mul_smul]
      continuousAt_zero' := fun x ↦ by
        have hcont : Continuous (fun t : ℝ≥0 ↦ Real.exp (-(t : ℝ)) • x) :=
          (Real.continuous_exp.comp (continuous_neg.comp NNReal.continuous_coe)).smul
            continuous_const
        simpa using hcont.continuousAt }
  mem_T_domain_iff := fun x1 ↦ by
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    rw [StronglyContinuousSemigroup.mem_domain_iff_tendsto]
    refine ⟨-x1, ?_⟩
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-1) 0 := by
      have h0 : HasDerivAt Real.exp 1 (-(0 : ℝ)) := by simpa using Real.hasDerivAt_exp 0
      have hc := h0.comp (0 : ℝ) (hasDerivAt_id (0 : ℝ)).neg
      simpa only [Function.comp_def, mul_neg, mul_one] using hc
    have hslope1 : Tendsto (fun t : ℝ ↦ (1 / t) * (Real.exp (-t) - 1))
        (nhdsWithin 0 (Ioi 0)) (nhds (-1)) := by
      have hs := (hasDerivAt_iff_tendsto_slope.mp h1).mono_left
        (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) fun _ ht ↦ ne_of_gt ht)
      refine hs.congr fun t ↦ ?_
      rw [slope_def_field]
      simp [div_eq_inv_mul]
    have hsmul := hslope1.smul_const x1
    rw [neg_one_smul] at hsmul
    refine hsmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hro :
        (StronglyContinuousSemigroup.realOperator
          { toFun := fun s : ℝ≥0 ↦ Real.exp (-(s : ℝ)) • ContinuousLinearMap.id ℝ _
            map_zero' := by simp
            map_add' := fun s r ↦ by
              ext y
              simp only [NNReal.coe_add, neg_add, Real.exp_add, smul_apply,
                ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, mul_smul]
            continuousAt_zero' := fun y ↦ by
              have hc : Continuous (fun s : ℝ≥0 ↦ Real.exp (-(s : ℝ)) • y) :=
                (Real.continuous_exp.comp (continuous_neg.comp NNReal.continuous_coe)).smul
                  continuous_const
              simpa using hc.continuousAt } t x1 :
          LinearMap.range (diag2 1 0).toLinearMap) = Real.exp (-t) • x1 := by
      rw [StronglyContinuousSemigroup.realOperator_def]
      simp [Real.toNNReal_of_nonneg ht.le]
      rfl
    rw [hro, mul_smul, sub_smul, one_smul]
  T_generator_apply := fun x1 hx1 ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-1) 0 := by
      have h0 : HasDerivAt Real.exp 1 (-(0 : ℝ)) := by simpa using Real.hasDerivAt_exp 0
      have hc := h0.comp (0 : ℝ) (hasDerivAt_id (0 : ℝ)).neg
      simpa only [Function.comp_def, mul_neg, mul_one] using hc
    have hslope1 : Tendsto (fun t : ℝ ↦ (1 / t) * (Real.exp (-t) - 1))
        (nhdsWithin 0 (Ioi 0)) (nhds (-1)) := by
      have hs := (hasDerivAt_iff_tendsto_slope.mp h1).mono_left
        (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) fun _ ht ↦ ne_of_gt ht)
      refine hs.congr fun t ↦ ?_
      rw [slope_def_field]
      simp [div_eq_inv_mul]
    have hlim : Tendsto (fun t : ℝ ↦ (1 / t) •
        (({ toFun := fun s : ℝ≥0 ↦ Real.exp (-(s : ℝ)) • ContinuousLinearMap.id ℝ _
            map_zero' := by simp
            map_add' := fun s r ↦ by
              ext y
              simp only [NNReal.coe_add, neg_add, Real.exp_add, smul_apply,
                ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, mul_smul]
            continuousAt_zero' := fun y ↦ by
              have hc : Continuous (fun s : ℝ≥0 ↦ Real.exp (-(s : ℝ)) • y) :=
                (Real.continuous_exp.comp (continuous_neg.comp NNReal.continuous_coe)).smul
                  continuous_const
              simpa using hc.continuousAt } :
          StronglyContinuousSemigroup _).realOperator t x1 - x1))
        (nhdsWithin 0 (Ioi 0)) (nhds (-x1)) := by
      have hsmul := hslope1.smul_const x1
      rw [neg_one_smul] at hsmul
      refine hsmul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hro :
          (StronglyContinuousSemigroup.realOperator
            { toFun := fun s : ℝ≥0 ↦ Real.exp (-(s : ℝ)) • ContinuousLinearMap.id ℝ _
              map_zero' := by simp
              map_add' := fun s r ↦ by
                ext y
                simp only [NNReal.coe_add, neg_add, Real.exp_add, smul_apply,
                  ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, mul_smul]
              continuousAt_zero' := fun y ↦ by
                have hc : Continuous (fun s : ℝ≥0 ↦ Real.exp (-(s : ℝ)) • y) :=
                  (Real.continuous_exp.comp (continuous_neg.comp NNReal.continuous_coe)).smul
                    continuous_const
                simpa using hc.continuousAt } t x1 :
            LinearMap.range (diag2 1 0).toLinearMap) = Real.exp (-t) • x1 := by
        rw [StronglyContinuousSemigroup.realOperator_def]
        simp [Real.toNNReal_of_nonneg ht.le]
        rfl
      rw [hro, mul_smul, sub_smul, one_smul]
    have hgen_eq := StronglyContinuousSemigroup.generator_eq_of_tendsto _ hx1 hlim
    have hval := congrArg Subtype.val hgen_eq
    ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
    · have h0 := congrFun (congrArg WithLp.ofLp hval) 0
      simp only [Submodule.coe_neg, PiLp.neg_apply] at h0
      rw [h0]
      simp [twoDimA, diag2]
    · have h1 := congrFun (congrArg WithLp.ofLp hval) 1
      have hx1_1 : (x1 : Vec2) 1 = 0 := by
        obtain ⟨y, hy⟩ := x1.2
        have hy1 := congrFun (congrArg WithLp.ofLp hy) 1
        simpa using hy1.symm
      simp only [Submodule.coe_neg, PiLp.neg_apply, hx1_1] at h1
      rw [h1]
      simp [twoDimA, diag2, hx1_1]

/-- Diagonal quadratic weights `G = diag(g₁, 0)`, `Q = diag(q₁, q₀)`, `R = I` on
`twoDimPDAE b1 b0` for `0 ≤ g₁, q₁, q₀`. -/
def twoDimWeights (b1 b0 g1 q1 q0 : ℝ) (hg1 : 0 ≤ g1) (hq1 : 0 ≤ q1) (hq0 : 0 ≤ q0) :
    (twoDimPDAE b1 b0).QuadraticWeights where
  G := diag2 g1 0
  Q := diag2 q1 q0
  R := ContinuousLinearMap.id ℝ ℝ
  isSelfAdjoint_G := isSelfAdjoint_diag2 g1 0
  G_nonneg := fun x ↦ by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
      diag2_apply_zero, diag2_apply_one, zero_mul, add_zero]
    nlinarith [mul_self_nonneg (x 0)]
  isSelfAdjoint_Q := isSelfAdjoint_diag2 q1 q0
  Q_nonneg := fun x ↦ by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
      diag2_apply_zero, diag2_apply_one]
    nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1)]
  isSelfAdjoint_R := IsSelfAdjoint.one _
  eps := 1
  eps_pos := zero_lt_one
  R_coercive := fun u ↦ by
    simp only [one_mul, ContinuousLinearMap.id_apply, RCLike.inner_apply, conj_trivial,
      Real.norm_eq_abs, sq_abs]
    linarith [mul_self_nonneg u]
  PX1Adj_G_PX0 := by
    apply ContinuousLinearMap.ext; intro x
    refine ext_inner_left ℝ fun y ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      zero_apply, inner_zero_right]
    simp [twoDimPDAE, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply]
  PX0Adj_G_PX1 := by
    apply ContinuousLinearMap.ext; intro x
    refine ext_inner_left ℝ fun y ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      zero_apply, inner_zero_right]
    simp [twoDimPDAE, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply]
  PX0Adj_G_PX0 := by
    apply ContinuousLinearMap.ext; intro x
    refine ext_inner_left ℝ fun y ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      zero_apply, inner_zero_right]
    simp [twoDimPDAE, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply]
  PX0Adj_Q_PX1 := by
    apply ContinuousLinearMap.ext; intro x
    refine ext_inner_left ℝ fun y ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      zero_apply, inner_zero_right]
    simp [twoDimPDAE, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply]
  PX1Adj_Q_PX0 := by
    apply ContinuousLinearMap.ext; intro x
    refine ext_inner_left ℝ fun y ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      zero_apply, inner_zero_right]
    simp [twoDimPDAE, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply]

/-- **Counterexample 1 (Theorem 3.2, `ex_article.tex:311-318, 400`)**:
For `sys = twoDimPDAE 1 1`, `G = Q = 0`, `R = I`, and `x_i = e₁ = (0, 1)`, the unconstrained
minimizer on `C([0, 1]; ℝ)` is `u^{opt} ≡ 0`, which violates `(x_i)₀ = -B̃₀ u^{opt}(0)` and hence
`u^{opt} ∉ 𝒰_a`. -/
theorem optControl_not_admissible_of_inconsistent_initial :
    let sys := twoDimPDAE 1 1
    let w := twoDimWeights 1 1 0 0 0 le_rfl le_rfl le_rfl
    ¬ sys.IsAdmissibleControl vecE1 0 1 (w.optControl vecE1 0 1) := by
  intro sys w hadm
  have hG1 : w.G1 = 0 := by
    apply ContinuousLinearMap.ext; intro x1
    refine ext_inner_left ℝ fun y1 ↦ ?_
    rw [w.inner_G1]
    simp [w, twoDimWeights, PiLp.inner_apply, Fin.sum_univ_two]
  have hQ1 : w.Q1 = 0 := by
    apply ContinuousLinearMap.ext; intro x1
    refine ext_inner_left ℝ fun y1 ↦ ?_
    rw [w.inner_Q1]
    simp [w, twoDimWeights, PiLp.inner_apply, Fin.sum_univ_two]
  have hQ0 : w.Q0 = 0 := by
    apply ContinuousLinearMap.ext; intro x0
    refine ext_inner_left ℝ fun y0 ↦ ?_
    rw [w.inner_Q0]
    simp [w, twoDimWeights, PiLp.inner_apply, Fin.sum_univ_two]
  have hopt_zero : Set.EqOn (w.optControl vecE1 0 1) 0 (Icc (0 : ℝ) 1) := by
    refine (w.eqOn_optControl_of_costGrad_eq_zero vecE1 zero_le_one continuous_zero.continuousOn
      fun t ht ↦ ?_).symm
    simp [RadialPDAE.QuadraticWeights.costGrad_def, hG1, hQ1, hQ0]
  have hu0 : w.optControl vecE1 0 1 0 = 0 := hopt_zero ⟨le_rfl, zero_le_one⟩
  have hcons := congrArg (fun x0 : sys.X0 ↦ (x0 : Vec2) 1) hadm.2
  rw [hu0, map_zero, neg_zero] at hcons
  change ((ContinuousLinearMap.id ℝ Vec2 - diag2 1 0) vecE1) 1 = 0 at hcons
  simp [diag2, vecE1] at hcons

/-- **Counterexample 2 (Theorem 3.2 proof, `ex_article.tex:361-364`)**:
The fixed-point map `F(u)(t)` defined in `ex_article.tex:339-359` includes the terminal `G₁` term
`-R⁻¹ B̃₁† T†(t_f - t) G₁ (V₁ u)(t_f)`. When `G₁ = I ≠ 0`, `Q₁ = 0`, `u₁ ≡ 1`, `u₂ ≡ 0`,
`(F u₁)(0) - (F u₂)(0) = -e⁻¹ (1 - e⁻¹) ≠ 0`, refuting the dropped-`G₁` difference formula in
`ex_article.tex:361-364`. -/
theorem fixedPointOperator_diff_ne_zero_of_nonzero_G1 :
    let sys := twoDimPDAE 1 0
    let w := twoDimWeights 1 0 1 0 0 zero_le_one le_rfl le_rfl
    let F : (ℝ → ℝ) → ℝ → ℝ := fun u t ↦
      -(w.RInv (sys.B1Tilde.adjoint (sys.TAdj.realOperator (1 - t)
          (w.G1 (sys.stateVar1 u 0 1))) +
        sys.B1Tilde.adjoint (∫ s in t..1,
          sys.TAdj.realOperator (s - t) (w.Q1 (sys.stateVar1 u 0 s))) +
        sys.B0Tilde.adjoint (w.Q0 (-(sys.B0Tilde (u t))))))
    F (fun _ ↦ 1) 0 - F 0 0 ≠ 0 := by
  intro sys w F
  have hQ1 : w.Q1 = 0 := by
    apply ContinuousLinearMap.ext; intro x1
    refine ext_inner_left ℝ fun y1 ↦ ?_
    rw [w.inner_Q1]
    simp [w, twoDimWeights, PiLp.inner_apply, Fin.sum_univ_two]
  have hB0 : sys.B0Tilde = 0 := by
    apply ContinuousLinearMap.ext; intro u
    apply Subtype.ext
    ext i; fin_cases i <;>
      change (diag2 0 1 (input2 1 0 u)) _ = 0 <;>
      simp [diag2, input2]
  have hF0 : F 0 0 = 0 := by
    simp [F, hQ1, hB0, RadialPDAE.stateVar1_def]
  have hB1 : (sys.B1Tilde 1 : Vec2) = vecE0 := by
    ext i; fin_cases i <;>
      change (diag2 1 0 (input2 1 0 1)) _ = vecE0 _ <;>
      simp [diag2, input2, vecE0]
  have hstate1 : ((sys.stateVar1 (fun _ ↦ (1 : ℝ)) 0 1 : sys.X1) : Vec2) 0 =
      1 - Real.exp (-1) := by
    let hcoord : Vec2 →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
        (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearMap
    have hv : ((sys.stateVar1 (fun _ ↦ (1 : ℝ)) 0 1 : sys.X1) : Vec2) 0 =
        (hcoord.comp sys.X1.subtypeL)
          (∫ s in (0 : ℝ)..1, sys.T.realOperator (1 - s) (sys.B1Tilde 1)) := rfl
    rw [hv, ← ContinuousLinearMap.intervalIntegral_comp_comm (hcoord.comp sys.X1.subtypeL)
      (f := fun s ↦ sys.T.realOperator (1 - s) (sys.B1Tilde 1))
      (sys.intervalIntegrable_semigroup_B1Tilde zero_le_one continuousOn_const)]
    have hfn : ∀ s ∈ uIcc (0 : ℝ) 1,
        (hcoord.comp sys.X1.subtypeL) (sys.T.realOperator (1 - s) (sys.B1Tilde 1)) =
          Real.exp (-(1 - s)) := by
      intro s hs
      have hs1 : s ≤ 1 := by
        rcases Set.mem_uIcc.mp hs with h | h
        · exact h.2
        · linarith [h.1]
      have hro : sys.T.realOperator (1 - s) (sys.B1Tilde 1) =
          Real.exp (-(1 - s)) • sys.B1Tilde 1 := by
        rw [StronglyContinuousSemigroup.realOperator_def]
        simp only [sys, twoDimPDAE, Real.toNNReal_of_nonneg (sub_nonneg.mpr hs1)]
        rfl
      have hcoe : ((sys.T.realOperator (1 - s) (sys.B1Tilde 1) : sys.X1) : Vec2) =
          Real.exp (-(1 - s)) • vecE0 := by
        rw [hro, Submodule.coe_smul, hB1]
      change hcoord ((sys.T.realOperator (1 - s) (sys.B1Tilde 1) : sys.X1) : Vec2) = _
      rw [hcoe]
      simp [hcoord, vecE0]
    rw [intervalIntegral.integral_congr hfn]
    have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun r ↦ Real.exp (-(1 - r))) (Real.exp (-(1 - s))) s := fun s _ ↦ by
      have h1 : HasDerivAt (fun r : ℝ ↦ -(1 - r)) 1 s := by
        convert ((hasDerivAt_id s).const_sub (1 : ℝ)).neg using 1
        · ext r; simp
        · norm_num
      convert (Real.hasDerivAt_exp (-(1 - s))).comp s h1 using 1
      · ext r; simp
      · simp
    have hint : IntervalIntegrable (fun x ↦ Real.exp (-(1 - x))) MeasureTheory.volume 0 1 :=
      (Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    norm_num
  have hF1 : F (fun _ ↦ 1) 0 = -(Real.exp (-1) * (1 - Real.exp (-1))) := by
    simp only [F, hQ1, hB0, zero_apply, intervalIntegral.integral_zero,
      map_zero, add_zero, sub_zero, neg_zero]
    have hadj : ⟪(1 : ℝ), sys.B1Tilde.adjoint (sys.TAdj.realOperator 1
        (w.G1 (sys.stateVar1 (fun _ ↦ (1 : ℝ)) 0 1)))⟫ =
        ⟪((sys.T.realOperator 1 (sys.B1Tilde 1) : sys.X1) : Vec2),
          w.G ((sys.stateVar1 (fun _ ↦ (1 : ℝ)) 0 1 : sys.X1) : Vec2)⟫ := by
      rw [ContinuousLinearMap.adjoint_inner_right, sys.TAdj_realOperator,
        ContinuousLinearMap.adjoint_inner_right, w.inner_G1]
    have hT_vec : ((sys.T.realOperator 1 (sys.B1Tilde 1) : sys.X1) : Vec2) =
        Real.exp (-1) • vecE0 := by
      have hro : sys.T.realOperator 1 (sys.B1Tilde 1) = Real.exp (-1) • sys.B1Tilde 1 := by
        rw [StronglyContinuousSemigroup.realOperator_def]
        simp [sys, twoDimPDAE]
        rfl
      rw [hro, Submodule.coe_smul, hB1]
    simp only [RCLike.inner_apply, conj_trivial, mul_one, hT_vec, PiLp.inner_apply,
      Fin.sum_univ_two] at hadj
    have hG_vec : w.G ((sys.stateVar1 (fun _ ↦ (1 : ℝ)) 0 1 : sys.X1) : Vec2) =
        diag2 1 0 ((sys.stateVar1 (fun _ ↦ (1 : ℝ)) 0 1 : sys.X1) : Vec2) := rfl
    rw [hG_vec] at hadj
    simp only [vecE0, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_zero, diag2_apply_zero,
      diag2_apply_one, zero_mul, hstate1] at hadj
    have hR : w.RInv = ContinuousLinearMap.id ℝ ℝ := by
      apply ContinuousLinearMap.ext; intro u
      calc w.RInv u = w.RInv (w.R u) := rfl
        _ = u := w.RInv_R_apply u
    rw [hR, ContinuousLinearMap.id_apply, hadj]
    ring
  rw [hF1, hF0, sub_zero]
  have h1 : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have h2 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  nlinarith

/-- **Counterexample 3 (Theorem 4.6, equation (4.23a), `ex_article.tex:574-575, 661`)**:
For `sys = twoDimPDAE 1 1`, `G = diag(1, 0)`, `Q = diag(0, 1)`, `R = I` (so `R̃ = 2 I ≠ R`), and
`x^a = x^b = e₀ = (1, 0) ∈ D(A)` outside the consistency manifold, evaluating the `R⁻¹` / `Π̃₀`
left-hand side of equation (4.23a) at `r = 1` gives `-1/2 ≠ 0` (whereas along all optimal
trajectories `x^{opt}(r)` equation (4.23a) holds identically by
`Pi1Tilde_hasDerivWithinAt_dre_along_optState`). -/
theorem Pi1Tilde_eq_4_23a_fails_off_consistency_manifold :
    let sys := twoDimPDAE 1 1
    let w := twoDimWeights 1 1 1 0 1 zero_le_one le_rfl zero_le_one
    let xa : sys.A.domain := ⟨vecE0, show vecE0 ∈ sys.A.domain from trivial⟩
    let d :=
      -⟪sys.E xa, w.Pi1Tilde 1 1 (sys.A xa)⟫
      - ⟪sys.A xa, w.Pi1Tilde 1 1 (sys.E xa)⟫
      + ⟪sys.E xa, w.Pi1Tilde 1 1 (sys.B (w.RTildeInv (sys.B.adjoint (w.Pi1Tilde 1 1 (sys.E xa)))))⟫
      - ⟪(xa : Vec2), w.Q (sys.PX1 xa)⟫
    d + ⟪sys.E xa, w.Pi1Tilde 1 1 (sys.A xa)⟫
      + ⟪sys.A xa, w.Pi1Tilde 1 1 (sys.E xa)⟫
      - ⟪sys.E xa, w.Pi1Tilde 1 1 (sys.B (w.RInv (sys.B.adjoint (w.Pi1Tilde 1 1 (sys.E xa)))))⟫
      - ⟪sys.E xa, w.Pi1Tilde 1 1 (sys.B (w.RInv (sys.B.adjoint (w.Pi0Tilde xa))))⟫
      + ⟪(xa : Vec2), w.Q (sys.PX1 xa)⟫ ≠ 0 := by
  intro sys w xa d
  have hE0 : sys.E vecE0 = vecE0 := by ext i; fin_cases i <;> simp [sys, twoDimPDAE, vecE0]
  have hPi1E : w.Pi1Tilde 1 1 (sys.E xa) = vecE0 := by
    have hfin : sys.E.adjoint (w.Pi1Tilde 1 1 (sys.E vecE0)) = w.G vecE0 :=
      DFunLike.congr_fun (w.Pi1Tilde_final 1) vecE0
    have hG0 : w.G vecE0 = vecE0 := by
      change diag2 1 0 vecE0 = vecE0
      ext i; fin_cases i <;> simp [diag2, vecE0]
    rw [hE0, hG0] at hfin
    have hExa : sys.E (xa : Vec2) = vecE0 := hE0
    rw [hExa]
    refine ext_inner_left ℝ fun y ↦ ?_
    have hy : y = (sys.PZ1 y) + (sys.PZ0 y) := (sys.PZ1_add_PZ0_apply y).symm
    have h0 : ⟪sys.PZ0 y, w.Pi1Tilde 1 1 vecE0⟫ = 0 := by
      have hc0 : sys.PZ0.adjoint (w.Pi1Tilde 1 1 vecE0) = 0 :=
        DFunLike.congr_fun (w.PZ0Adj_comp_Pi1Tilde 1 1) vecE0
      rw [← ContinuousLinearMap.adjoint_inner_right, hc0, inner_zero_right]
    have h1 : ⟪sys.PZ1 y, w.Pi1Tilde 1 1 vecE0⟫ = ⟪y 0 • vecE0, w.Pi1Tilde 1 1 vecE0⟫ := by
      congr 1; ext i; fin_cases i <;> simp [sys, twoDimPDAE, vecE0]
    have hy0 : ⟪y 0 • vecE0, w.Pi1Tilde 1 1 vecE0⟫ = y 0 * ⟪vecE0, w.Pi1Tilde 1 1 vecE0⟫ :=
      real_inner_smul_left _ _ _
    have hEA : ⟪vecE0, sys.E.adjoint (w.Pi1Tilde 1 1 vecE0)⟫ = ⟪vecE0, vecE0⟫ :=
      congrArg (fun v ↦ ⟪vecE0, v⟫) hfin
    rw [ContinuousLinearMap.adjoint_inner_right, hE0] at hEA
    conv_lhs => rw [hy, inner_add_left, h1, h0, add_zero, hy0, hEA]
    simp only [PiLp.inner_apply, Fin.sum_univ_two, vecE0, RCLike.inner_apply, conj_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hPi0 : w.Pi0Tilde xa = 0 := by
    have h0 : sys.PX0 (xa : Vec2) = 0 := by
      ext i; fin_cases i <;> simp [xa, sys, twoDimPDAE, vecE0]
    rw [RadialPDAE.QuadraticWeights.Pi0Tilde_eq_neg_A0StarInv_Q_PX0]
    change -(twoDimPDAE 1 1).A0StarInv (w.Q (sys.PX0 (xa : Vec2))) = 0
    rw [h0, map_zero, map_zero, neg_zero]
  have hRT : w.RTilde 1 = 2 := by
    have hB0 : ((sys.B0Tilde 1 : sys.X0) : Vec2) = vecE1 := by
      ext i; fin_cases i <;>
        change (diag2 0 1 (input2 1 1 1)) _ = vecE1 _ <;>
        simp [diag2, input2, vecE1]
    have hQ0 : ((w.Q0 (sys.B0Tilde 1) : sys.X0) : Vec2) = vecE1 := by
      refine ext_inner_left ℝ fun y ↦ ?_
      have h1 : ⟪y, ((w.Q0 (sys.B0Tilde 1) : sys.X0) : Vec2)⟫ =
          ⟪sys.projX0 y, w.Q0 (sys.B0Tilde 1)⟫ := by
        have hy : y = (sys.projX1 y : Vec2) + (sys.projX0 y : Vec2) :=
          (sys.PX1_add_PX0_apply y).symm
        have horth : ⟪(sys.projX1 y : Vec2), ((w.Q0 (sys.B0Tilde 1) : sys.X0) : Vec2)⟫ = 0 := by
          obtain ⟨a, ha⟩ := (sys.projX1 y).2
          obtain ⟨b, hb⟩ := (w.Q0 (sys.B0Tilde 1)).2
          rw [← ha, ← hb]
          simp [sys, twoDimPDAE, PiLp.inner_apply, Fin.sum_univ_two]
        conv_lhs => rw [hy, inner_add_left, horth, zero_add]
        rfl
      rw [h1, w.inner_Q0, hB0]
      have hy0 : (sys.projX0 y : Vec2) = y 1 • vecE1 := by
        ext i; fin_cases i <;>
          change ((ContinuousLinearMap.id ℝ Vec2 - diag2 1 0) y) _ = (y 1 • vecE1) _ <;>
          simp [diag2, vecE1]
      rw [hy0]
      simp [w, twoDimWeights, PiLp.inner_apply, Fin.sum_univ_two, vecE1]
    have hadj : sys.B0Tilde.adjoint (w.Q0 (sys.B0Tilde 1)) = 1 := by
      have h := ContinuousLinearMap.adjoint_inner_right sys.B0Tilde (1 : ℝ) (w.Q0 (sys.B0Tilde 1))
      simp only [RCLike.inner_apply, conj_trivial, mul_one, Submodule.coe_inner,
        hB0, hQ0, PiLp.inner_apply, Fin.sum_univ_two, vecE1] at h
      norm_num at h
      exact h
    rw [RadialPDAE.QuadraticWeights.RTilde_apply, hadj]
    simp [w, twoDimWeights]
    norm_num
  have hRTInv : w.RTildeInv 1 = (2 : ℝ)⁻¹ := by
    have h2 : w.RTilde ((2 : ℝ)⁻¹) = 1 := by
      have hsmul := w.RTilde.map_smul ((2 : ℝ)⁻¹) (1 : ℝ)
      simp only [smul_eq_mul, mul_one, hRT] at hsmul
      linarith
    calc w.RTildeInv 1 = w.RTildeInv (w.RTilde ((2 : ℝ)⁻¹)) := by rw [h2]
      _ = (2 : ℝ)⁻¹ := w.RTildeInv_RTilde_apply _
  have hRInv : w.RInv 1 = 1 := by
    calc w.RInv 1 = w.RInv (w.R 1) := rfl
      _ = 1 := w.RInv_R_apply 1
  have hB1 : sys.B 1 = WithLp.toLp 2 ![1, 1] := by
    ext i; fin_cases i <;> simp [sys, twoDimPDAE]
  have hPi1B : w.Pi1Tilde 1 1 (sys.B 1) = vecE0 := by
    have hsplit : sys.B 1 = sys.PZ1 (sys.B 1) + sys.PZ0 (sys.B 1) :=
      (sys.PZ1_add_PZ0_apply (sys.B 1)).symm
    have h0 : w.Pi1Tilde 1 1 (sys.PZ0 (sys.B 1)) = 0 :=
      DFunLike.congr_fun (w.Pi1Tilde_comp_PZ0 1 1) (sys.B 1)
    have h1 : sys.PZ1 (sys.B 1) = sys.E xa := by
      ext i; fin_cases i <;> simp [xa, sys, twoDimPDAE, vecE0]
    rw [hsplit, map_add, h0, add_zero, h1, hPi1E]
  have hBadj : sys.B.adjoint (w.Pi1Tilde 1 1 (sys.E xa)) = 1 := by
    rw [hPi1E]
    simp [sys, twoDimPDAE, vecE0]
  have hB_half : sys.B ((2 : ℝ)⁻¹) = (2 : ℝ)⁻¹ • sys.B 1 := by
    simpa using sys.B.map_smul ((2 : ℝ)⁻¹) (1 : ℝ)
  dsimp only [d]
  rw [hPi0, map_zero, map_zero, map_zero, map_zero, inner_zero_right, sub_zero]
  rw [hBadj, hRTInv, hRInv, hB_half, map_smul, hPi1B, inner_smul_right]
  have hE0_norm : ⟪sys.E xa, vecE0⟫ = 1 := by
    simp [xa, sys, twoDimPDAE, PiLp.inner_apply, Fin.sum_univ_two, vecE0]
  rw [hE0_norm]
  linarith

end Errata

end Papers.arxiv_2404_03766
