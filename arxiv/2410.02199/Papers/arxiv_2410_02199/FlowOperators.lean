module

/-
Source paper attribution (adapted work):
  Title: Deep Koopman-layered Model with Universal Property Based on Toeplitz Matrices
  Authors: Yuka Hashimoto, Tomoharu Iwata
  Source: https://arxiv.org/abs/2410.02199 (arXiv:2410.02199v1)
  Copyright: Copyright (c) 2025 Yuka Hashimoto, Tomoharu Iwata (retained under CC BY 4.0)
  Source license: CC-BY-4.0 (https://creativecommons.org/licenses/by/4.0/)
  Disclaimer: Provided without warranties (https://creativecommons.org/licenses/by/4.0/legalcode)
  Formalization license: Apache-2.0
  Modifications: Formalized in Lean 4 for Formal Papers; adapted statements, definitions, and
    proofs. No
    endorsement by the original authors is implied. See Papers/arxiv-2410.02199/README.md.
-/

public import Papers.arxiv_2410_02199.Defs
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Function.Jacobian
public import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Koopman Flow Operators, Representation Matrix, and Training Step

This module formalizes the Koopman operator, bounded Koopman generator differentiation, deep
Koopman-layered flow composition, vector embedding, smooth bump extension reduction to the torus,
Proposition 3 (representation matrix of factored Fourier generators) and its truncation to Toeplitz
matrix products, real-valued conjugate-symmetry reductions, measure-preserving unitarity and
Jacobian boundedness properties, and the backward training recursion (Algorithm 1) from
Hashimoto–Iwata (`arXiv:2410.02199v1`), strictly inside `namespace Papers.«arxiv-2410.02199»`.

## Main declarations

- `Papers.«arxiv-2410.02199».koopmanOp`, `koopmanSemigroup`, `hasDerivAt_koopmanSemigroup`,
  `hasDerivAt_koopmanSemigroup_zero`, `koopmanFlowModel`, `koopmanFlowModel_eq_foldl_koopmanOp`:
  Koopman operator `(K^t h)(x) = h(g(t, x))`, bounded generator semigroup `e^{tL}`, time
  differentiation `∂_t (e^{tL} h) = L (e^{tL} h)`, and flow-composition equivalence
  `G = K_1^{t_1} ⋯ K_J^{t_J} v`.
- `Papers.«arxiv-2410.02199».embedVectorFlow`, `embedVectorFlow_aux`, `trigReadout2D`:
  vector-valued flow embedding via discrete or continuous auxiliary coordinates (`rmk:d+1`,
  `ap:exp_detail_rep`).
- `Papers.«arxiv-2410.02199».hasDerivAt_pushforward_ode`, `bumpExtensionOnBall`,
  `contDiff_bumpExtensionOnBall`, `bumpExtensionOnBall_eq_on_closedBall`,
  `bumpExtensionOnBall_eq_zero_of_norm_ge`, `bumpExtensionOnBall_eq_zero_on_cube_boundary`:
  diffeomorphic ODE pushforward and smooth bump extension for reducing compact domains to `𝕋^d`
  (`rmk:equiv_transform`, `ap:equiv_transform`).
- `Papers.«arxiv-2410.02199».factoredVectorField`,
  `toLp_factoredVectorField_deriv_eq_factoredGeneratorMode`, `factoredGeneratorMode`,
  `prop_representation_matrix`, `prop_representation_matrix_chain`,
  `prop_representation_matrix_seq`, `sparseMultiToeplitz`, `truncatedGeneratorMatrix_apply`:
  factored Fourier vector fields (`eq:f`), Proposition 3 (`prop:representation_matrix`,
  `eq:representation_matrix`), and truncation to Toeplitz matrix products (`eq:generator_ap`).
- `Papers.«arxiv-2410.02199».realValued_of_conjSymm`, `factoredVectorField_realValued_of_conjSymm`:
  real-valued reduction under symmetric index sets and conjugate-symmetric coefficients (Remark 4).
- `Papers.«arxiv-2410.02199».koopmanUnitary`, `norm_eigenvalue_koopmanUnitary_eq_one`,
  `measurePreserving_torusAddRight`, `koopmanOp_isometry_of_measurePreserving`,
  `koopmanOp_norm_sq_le_of_jacobian_bound`, `koopmanOp_norm_sq_le_of_jacobian_bound_witness`:
  unitarity and unit-circle eigenvalues of measure-preserving Koopman operators on `L^2(𝕋^d)`
  (Remark 5, Sec. 6.2.1) and Jacobian change-of-variables bound (Appendix F `ap:boundedness`).
- `Papers.«arxiv-2410.02199».algDeepKoopmanStep`, `algDeepKoopmanStep_head`,
  `algDeepKoopmanStep_getElem`: backward layer recursion of Algorithm 1 (`al:deep_koopman`).

## Source correspondence (`main_arXiv_neurips.tex`, `v1`)

- Section 2 (L225–247), Remark 5 (L367–372), Sec. 6.2.1 (L644–645), Appendix F (L988–994):
  `koopmanOp`, `koopmanSemigroup`, `hasDerivAt_koopmanSemigroup`, `koopmanUnitary`,
  `norm_eigenvalue_koopmanUnitary_eq_one`, `koopmanOp_isometry_of_measurePreserving`,
  `koopmanOp_norm_sq_le_of_jacobian_bound`.
- Section 3.1 (L251–296), Appendix B (L865–880), Appendix I.1 (L1063–1065): `koopmanFlowModel`
  (`eq:model_flows`), `koopmanFlowModel_eq_foldl_koopmanOp`, `embedVectorFlow`,
  `embedVectorFlow_aux`, `trigReadout2D` (`rmk:d+1`), `hasDerivAt_pushforward_ode`,
  `bumpExtensionOnBall`, `contDiff_bumpExtensionOnBall` (`rmk:equiv_transform`,
  `ap:equiv_transform`).
- Section 3.2 (L314–365) & Appendix A (L776–795): `factoredVectorField` (`eq:f`),
  `toLp_factoredVectorField_deriv_eq_factoredGeneratorMode`, `factoredGeneratorMode`,
  `prop_representation_matrix`, `prop_representation_matrix_chain`,
  `prop_representation_matrix_seq` (`prop:representation_matrix`), `sparseMultiToeplitz`,
  `truncatedGeneratorMatrix_apply` (`eq:generator_ap`), `realValued_of_conjSymm`,
  `factoredVectorField_realValued_of_conjSymm`.
- Section 3.3 (L400–417) & Appendix G (L996–1018): `algDeepKoopmanStep`,
  `algDeepKoopmanStep_head`, `algDeepKoopmanStep_getElem` (`al:deep_koopman`).

## Formalization notes

In Proposition 3 (`prop:representation_matrix`), L336 prints `m_{R_j}` in the main text whereas
Appendix A (L783) includes the layer index `j` throughout. Minor typographic conventions in
Section 2 (L238 `t → ∞` for `t → 0` in the generator derivative and L244 `i = 1` for `i = 0` in the
exponential series) and Appendix B (L871–873 diffeomorphism pushforward formula) are formalized in
their standard mathematical form. See `## Formalization Notes` in
`Papers/arxiv-2410.02199/README.md`.

-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2410_02199

open scoped BigOperators InnerProductSpace Matrix
open Complex MeasureTheory

/-! ### 1. Koopman Operator, Flow Model, Vector Embedding, and Torus Reduction -/

section KoopmanFlows

/-- The **Koopman operator** `(K^t h)(x) = h(g(t, x))` induced by a transformation `g : α → α`. -/
def koopmanOp {α β : Type*} (g : α → α) (h : α → β) : α → β :=
  fun x ↦ h (g x)

lemma koopmanOp_def {α β : Type*} (g : α → α) (h : α → β) :
    koopmanOp g h = fun x ↦ h (g x) := rfl

@[simp]
lemma koopmanOp_apply {α β : Type*} (g : α → α) (h : α → β) (x : α) :
    koopmanOp g h x = h (g x) := rfl

lemma koopmanOp_comp {α β : Type*} (g₁ g₂ : α → α) (h : α → β) :
    koopmanOp g₂ (koopmanOp g₁ h) = koopmanOp (g₁ ∘ g₂) h := rfl

/-- Bounded-generator Koopman semigroup `K^t = e^{tL}` on `L^2(𝕋^d)` (Sec. 2, L242–244). -/
def koopmanSemigroup {d : ℕ} (L : L2Torus d →L[ℂ] L2Torus d) (t : ℝ) :
    L2Torus d →L[ℂ] L2Torus d :=
  NormedSpace.exp ((t : ℂ) • L)

@[simp]
lemma koopmanSemigroup_zero {d : ℕ} (L : L2Torus d →L[ℂ] L2Torus d) :
    koopmanSemigroup L 0 = 1 := by
  simp [koopmanSemigroup]

lemma koopmanSemigroup_add {d : ℕ} (L : L2Torus d →L[ℂ] L2Torus d) (s t : ℝ) :
    koopmanSemigroup L (s + t) = koopmanSemigroup L s * koopmanSemigroup L t := by
  simp only [koopmanSemigroup, Complex.ofReal_add]
  exact NormedSpace.exp_add_smul L (s : ℂ) (t : ℂ)

/-- Evolution equation `∂_t (e^{tL} h) = L (e^{tL} h)` in `L^2(𝕋^d)` for any bounded Koopman
generator `L` and time `t ∈ ℝ` (Sec. 2, L243). -/
theorem hasDerivAt_koopmanSemigroup {d : ℕ} (L : L2Torus d →L[ℂ] L2Torus d)
    (h : L2Torus d) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ koopmanSemigroup L s h) (L (koopmanSemigroup L t h)) t := by
  have A : HasFDerivAt ((↑) : ℝ → ℂ) Complex.ofRealCLM t := Complex.ofRealCLM.hasFDerivAt
  have B : HasFDerivAt (fun z : ℂ ↦ NormedSpace.exp (z • L))
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
        (L * NormedSpace.exp ((t : ℂ) • L))).restrictScalars ℝ)
      (Complex.ofRealCLM t) :=
    (hasDerivAt_exp_smul_const' L (t : ℂ)).hasFDerivAt.restrictScalars ℝ
  have C : HasFDerivAt (fun T : L2Torus d →L[ℂ] L2Torus d ↦ T h)
      ((ContinuousLinearMap.apply ℂ (L2Torus d) h).restrictScalars ℝ)
      (NormedSpace.exp ((Complex.ofRealCLM t) • L)) :=
    ((ContinuousLinearMap.apply ℂ (L2Torus d) h).restrictScalars ℝ).hasFDerivAt
  have hcomp := (C.comp t (B.comp t A)).hasDerivAt
  simpa [Function.comp_def, koopmanSemigroup] using hcomp

/-- Infinitesimal generator derivative at `t = 0`:
`lim_{t → 0} t⁻¹ (e^{tL} h - h) = L h` in `L^2(𝕋^d)` (Sec. 2, L238). -/
theorem hasDerivAt_koopmanSemigroup_zero {d : ℕ} (L : L2Torus d →L[ℂ] L2Torus d)
    (h : L2Torus d) :
    HasDerivAt (fun t : ℝ ↦ koopmanSemigroup L t h) (L h) 0 := by
  have h0 := hasDerivAt_koopmanSemigroup L h 0
  rwa [koopmanSemigroup_zero, one_apply_eq_self] at h0

/-- The deep Koopman-layered flow model `G(x) = v(g_J(t_J, ⋯ g_1(t_1, x)))` obtained by composing
a list of state transformations with an observable `v`. -/
def koopmanFlowModel {α β : Type*} (flows : List (α → α)) (v : α → β) : α → β :=
  fun x ↦ v (flows.foldl (fun y f ↦ f y) x)

lemma koopmanFlowModel_def {α β : Type*} (flows : List (α → α)) (v : α → β) :
    koopmanFlowModel flows v = fun x ↦ v (flows.foldl (fun y f ↦ f y) x) := rfl

@[simp]
lemma koopmanFlowModel_nil {α β : Type*} (v : α → β) :
    koopmanFlowModel [] v = v := rfl

@[simp]
lemma koopmanFlowModel_cons {α β : Type*} (f : α → α) (flows : List (α → α)) (v : α → β) :
    koopmanFlowModel (f :: flows) v = koopmanFlowModel flows v ∘ f := rfl

/-- Equivalence `G = K_1^{t_1} ⋯ K_J^{t_J} v` between forward flow composition and iterated
Koopman operators. -/
theorem koopmanFlowModel_eq_foldl_koopmanOp {α β : Type*} (flows : List (α → α)) (v : α → β) :
    koopmanFlowModel flows v = flows.foldr (fun f h ↦ koopmanOp f h) v := by
  induction flows with
  | nil => rfl
  | cons f fs ih =>
    rw [koopmanFlowModel_cons, List.foldr_cons, ih]
    rfl

/-- Extending the state space by an index coordinate `k ∈ Fin d` recovers the `k`-th component of
`g_J(t_J, ⋯ g_1(t_1, x))` from the scalar-valued flow model on `α × Fin d`. -/
theorem embedVectorFlow {d : ℕ} {α : Type*} (flows : List (α → α))
    (coord : α → Fin d → ℂ) (x : α) (k : Fin d) :
    koopmanFlowModel
        (flows.map fun f (p : α × Fin d) ↦ (f p.1, p.2))
        (fun p : α × Fin d ↦ coord p.1 p.2) (x, k) =
      coord (flows.foldl (fun y f ↦ f y) x) k := by
  have hfold : ∀ (fs : List (α → α)) (p : α × Fin d),
      (fs.map fun f (q : α × Fin d) ↦ (f q.1, q.2)).foldl (fun q f ↦ f q) p =
        (fs.foldl (fun y f ↦ f y) p.1, p.2) := by
    intro fs p
    induction fs generalizing p with
    | nil => rfl
    | cons f fs ih => simp [ih]
  have hres := hfold flows (x, k)
  rw [koopmanFlowModel_def]
  exact congrArg (fun p : α × Fin d ↦ coord p.1 p.2) hres

/-- Continuous-coordinate generalization of `embedVectorFlow` (`rmk:d+1`, L274–276): for any
auxiliary coordinate space `γ` (such as `Set.Icc (0 : ℝ) d` in `ℝ^{d+1}` or `Torus 1` in `𝕋^{d+1}`),
evaluation nodes `node : Fin d → γ`, and scalar observable `v_aux : α × γ → ℂ` satisfying
`v_aux (x, node k) = coord x k`, evaluating the lifted flow model at `(x, node k)` recovers the
`k`-th component of the composed state flow. -/
theorem embedVectorFlow_aux {d : ℕ} {α γ : Type*} (flows : List (α → α))
    (coord : α → Fin d → ℂ) (node : Fin d → γ) (v_aux : α × γ → ℂ)
    (hv : ∀ (x : α) (k : Fin d), v_aux (x, node k) = coord x k) (x : α) (k : Fin d) :
    koopmanFlowModel
        (flows.map fun f (p : α × γ) ↦ (f p.1, p.2))
        v_aux (x, node k) =
      coord (flows.foldl (fun y f ↦ f y) x) k := by
  have hfold : ∀ (fs : List (α → α)) (p : α × γ),
      (fs.map fun f (q : α × γ) ↦ (f q.1, q.2)).foldl (fun q f ↦ f q) p =
        (fs.foldl (fun y f ↦ f y) p.1, p.2) := by
    intro fs p
    induction fs generalizing p with
    | nil => rfl
    | cons f fs ih => simp [ih]
  have hres := hfold flows (x, node k)
  rw [koopmanFlowModel_def]
  dsimp only
  rw [hres, hv]

/-- Concrete trigonometric readout observable `v(x, y) = sin(y) x_1 + cos(y) x_2` from Appendix I.1
(`ap:exp_detail_rep`, L1063–1064) recovering `x_1` at `y = π / 2` and `x_2` at `y = 0`. -/
def trigReadout2D (x : Fin 2 → ℝ) (y : ℝ) : ℝ :=
  Real.sin y * x 0 + Real.cos y * x 1

theorem trigReadout2D_recover (x : Fin 2 → ℝ) :
    trigReadout2D x (Real.pi / 2) = x 0 ∧ trigReadout2D x 0 = x 1 := by
  simp [trigReadout2D]

/-- Diffeomorphic pushforward of ODE trajectories (Appendix B, `ap:equiv_transform`, L870–874): if
`x'(t) = f(x(t))` and `ψ` has Fréchet derivative `ψ'` at `x(t)`, then `y(t) = ψ(x(t))` satisfies
`y'(t) = ψ'(f(x(t)))`. -/
theorem hasDerivAt_pushforward_ode {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {x : ℝ → E} {f : E → E} {ψ : E → F}
    {ψ' : E →L[ℝ] F} {t : ℝ}
    (hx : HasDerivAt x (f (x t)) t) (hψ : HasFDerivAt ψ ψ' (x t)) :
    HasDerivAt (ψ ∘ x) (ψ' (f (x t))) t :=
  hψ.comp_hasDerivAt t hx

/-- Multiplying a vector field on `EuclideanSpace ℝ (Fin d)` by a smooth radial bump function
`ContDiffBump 0` with inner radius `1` and outer radius `a > 1` yields a smooth extension agreeing
with `vField` on `closedBall 0 1` and vanishing outside `ball 0 a`. -/
def bumpExtensionOnBall {d : ℕ} (a : ℝ) (ha : 1 < a)
    (vField : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨1, a, zero_lt_one, ha⟩
  fun x ↦ b x • vField x

/-- Smoothness (`ContDiff ℝ n`) of `bumpExtensionOnBall` whenever `vField` is `C^n` smooth
(Appendix B, L876–877). -/
theorem contDiff_bumpExtensionOnBall {d : ℕ} {n : ℕ∞} {a : ℝ} (ha : 1 < a)
    {vField : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hv : ContDiff ℝ n vField) :
    ContDiff ℝ n (bumpExtensionOnBall a ha vField) := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨1, a, zero_lt_one, ha⟩
  exact (b.contDiff (n := n)).smul hv

lemma bumpExtensionOnBall_eq_on_closedBall {d : ℕ} {a : ℝ} (ha : 1 < a)
    (vField : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.closedBall 0 1) :
    bumpExtensionOnBall a ha vField x = vField x := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨1, a, zero_lt_one, ha⟩
  have h1 : b x = 1 := b.one_of_mem_closedBall hx
  change b x • vField x = vField x
  rw [h1, one_smul]

lemma bumpExtensionOnBall_eq_zero_of_norm_ge {d : ℕ} {a : ℝ} (ha : 1 < a)
    (vField : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {x : EuclideanSpace ℝ (Fin d)} (hx : a ≤ ‖x‖) :
    bumpExtensionOnBall a ha vField x = 0 := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨1, a, zero_lt_one, ha⟩
  have hd : b.rOut ≤ dist x 0 := by
    simpa [b, dist_zero_right] using hx
  have h0 : b x = 0 := b.zero_of_le_dist hd
  change b x • vField x = 0
  rw [h0, zero_smul]

/-- For `1 < a ≤ π`, `bumpExtensionOnBall` vanishes whenever `π ≤ |x k|` for some coordinate `k`
(in particular everywhere on the boundary of `[-π, π]^d`), enabling periodic extension to `𝕋^d`. -/
theorem bumpExtensionOnBall_eq_zero_on_cube_boundary {d : ℕ} {a : ℝ}
    (ha : 1 < a) (hap : a ≤ Real.pi)
    (vField : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∃ k : Fin d, Real.pi ≤ |x k|) :
    bumpExtensionOnBall a ha vField x = 0 := by
  obtain ⟨k, hk⟩ := hx
  have hnorm : Real.pi ≤ ‖x‖ := hk.trans (by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x k)
  exact bumpExtensionOnBall_eq_zero_of_norm_ge ha vField (hap.trans hnorm)

end KoopmanFlows

/-! ### 2. Proposition 3 (Representation Matrix), Remark 4, Remark 5 / App. F, and Algorithm 1 -/

section Prop3AndRemarks

/-- The `k`-th component `f_k(x) = ∏_{r=1}^R ∑_{m ∈ M_r^k} a_{m,r}^k q_m(x)` of the factored
Fourier ODE vector field in Eq. (2) (`eq:f`, L318) as a continuous function on `𝕋^d`. -/
def factoredVectorField {d : ℕ} (R : ℕ) (M : Fin d → Fin R → Finset (Fin d → ℤ))
    (a : Fin d → ∀ _ : Fin R, (Fin d → ℤ) → ℂ) (k : Fin d) : C(Torus d, ℂ) :=
  ∏ r : Fin R, ∑ m ∈ M k r, a k r m • fourierMode m

lemma factoredVectorField_apply {d : ℕ} (R : ℕ) (M : Fin d → Fin R → Finset (Fin d → ℤ))
    (a : Fin d → ∀ _ : Fin R, (Fin d → ℤ) → ℂ) (k : Fin d) (x : Torus d) :
    factoredVectorField R M a k x =
      ∏ r : Fin R, ∑ m ∈ M k r, a k r m * fourierMode m x := by
  simp [factoredVectorField]

/-- Action of the factored Fourier differential generator `L` on a basis Fourier mode `q_l`: for
`f_k = ∏_{r=1}^R (∑_{m ∈ M_r^k} a_{m,r}^k q_m)` and `D_k q_l = (i l_k) q_l`, `L` maps `q_l` to
`∑_{k=1}^d f_k ⋅ (i l_k q_l)`. -/
def factoredGeneratorMode {d : ℕ} (R : ℕ) (M : Fin d → Fin R → Finset (Fin d → ℤ))
    (a : Fin d → ∀ _ : Fin R, (Fin d → ℤ) → ℂ) (l : Fin d → ℤ) : L2Torus d :=
  ∑ k : Fin d,
    ((Finset.univ : Finset (∀ r : Fin R, ↥(M k r))).sum fun m ↦
      ((∏ r : Fin R, a k r (m r).1) * (Complex.I * (l k : ℂ))) •
        fourierModeLp ((∑ r : Fin R, (m r).1) + l))

private lemma fourierMode_prod_eq {d : ℕ} {ι : Type*} (s : Finset ι) (g : ι → Fin d → ℤ) :
    (∏ i ∈ s, fourierMode (g i)) = fourierMode (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext x
    simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih]
    ext x
    simp [fourierMode_add]

/-- Bridge from Eq. (2) (`eq:f`, `factoredVectorField`) to `factoredGeneratorMode`: projecting the
continuous differential action `∑_{k=1}^d f_k ⋅ (i l_k q_l)` to `L^2(𝕋^d)` equals
`factoredGeneratorMode R M a l` (Appendix A, L789–790). -/
theorem toLp_factoredVectorField_deriv_eq_factoredGeneratorMode {d : ℕ} (R : ℕ)
    (M : Fin d → Fin R → Finset (Fin d → ℤ))
    (a : Fin d → ∀ _ : Fin R, (Fin d → ℤ) → ℂ) (l : Fin d → ℤ) :
    ContinuousMap.toLp 2 (torusMeasure d) ℂ
        (∑ k : Fin d, factoredVectorField R M a k * ((Complex.I * (l k : ℂ)) • fourierMode l)) =
      factoredGeneratorMode R M a l := by
  have hexpand : ∀ k : Fin d,
      factoredVectorField R M a k * ((Complex.I * (l k : ℂ)) • fourierMode l) =
        ∑ m : (∀ r : Fin R, ↥(M k r)),
          ((∏ r : Fin R, a k r (m r).1) * (Complex.I * (l k : ℂ))) •
            fourierMode ((∑ r : Fin R, (m r).1) + l) := fun k ↦ by
    have hcoe : factoredVectorField R M a k =
        ∏ r : Fin R, ∑ m : ↥(M k r), a k r m.1 • fourierMode m.1 := by
      dsimp only [factoredVectorField]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      exact (Finset.sum_coe_sort (M k r) (fun m ↦ a k r m • fourierMode m)).symm
    rw [hcoe, Fintype.prod_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hprod_smul : (∏ r : Fin R, a k r (m r).1 • fourierMode (m r).1) =
        (∏ r : Fin R, a k r (m r).1) • fourierMode (∑ r : Fin R, (m r).1) := by
      rw [← fourierMode_prod_eq Finset.univ (fun r : Fin R ↦ (m r).1)]
      ext x
      simp [Finset.prod_mul_distrib]
    rw [hprod_smul]
    ext x
    simp only [ContinuousMap.mul_apply, ContinuousMap.smul_apply, smul_eq_mul, fourierMode_add]
    ring
  simp_rw [hexpand]
  simp only [map_sum, map_smul]
  rfl

/-- The `(n, l)`-entry `⟪q_n, L q_l⟫_ℂ` of the representation matrix `Q_N^* L Q_N` equals the sum
over tuples `(m_r)_{r=1}^R ∈ ∏_r M_r^k` satisfying `∑_r m_r + l = n`. -/
theorem prop_representation_matrix {d : ℕ} (R : ℕ)
    (M : Fin d → Fin R → Finset (Fin d → ℤ))
    (a : Fin d → ∀ _ : Fin R, (Fin d → ℤ) → ℂ) (n l : Fin d → ℤ) :
    ⟪fourierModeLp n, factoredGeneratorMode R M a l⟫_ℂ =
      ∑ k : Fin d,
        ∑ m : (∀ r : Fin R, ↥(M k r)),
          if (∑ r : Fin R, (m r).1) + l = n then
            (∏ r : Fin R, a k r (m r).1) * (Complex.I * (l k : ℂ))
          else 0 := by
  simp only [factoredGeneratorMode, inner_sum, inner_smul_right, inner_fourierModeLp]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  split_ifs with h1 h2 h2
  · ring
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rw [mul_zero]

/-- Nested difference form of `prop_representation_matrix`, expressing each factor via consecutive
differences `m_r = n_r - n_{r+1}` of the cumulative sequence `n_t = ∑_{r ≥ t} m_r + l` with
`n_1 = n` and `n_{R+1} = l`. -/
theorem prop_representation_matrix_chain {d : ℕ} (R : ℕ)
    (M : Fin d → Fin R → Finset (Fin d → ℤ))
    (a : Fin d → ∀ _ : Fin R, (Fin d → ℤ) → ℂ) (n l : Fin d → ℤ) :
    ⟪fourierModeLp n, factoredGeneratorMode R M a l⟫_ℂ =
      ∑ k : Fin d,
        ∑ m ∈ Finset.univ.filter (fun m : ∀ r : Fin R, ↥(M k r) ↦
          (∑ r : Fin R, (m r).1) + l = n),
          let seq : Fin (R + 1) → Fin d → ℤ := fun t ↦
            (∑ r : Fin R with t.1 ≤ r.1, (m r).1) + l
          (∏ r : Fin R, a k r (seq r.castSucc - seq r.succ)) *
            (Complex.I * (l k : ℂ)) := by
  classical
  rw [prop_representation_matrix]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_filter (p := fun m : ∀ r : Fin R, ↥(M k r) ↦
    (∑ r : Fin R, (m r).1) + l = n)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hstep : ∀ r : Fin R,
      ((∑ j : Fin R with (r.castSucc).1 ≤ j.1, (m j).1) + l) -
        ((∑ j : Fin R with (r.succ).1 ≤ j.1, (m j).1) + l) = (m r).1 := by
    intro r
    simp only [Fin.val_castSucc, Fin.val_succ, add_sub_add_right_eq_sub]
    have hset : Finset.univ.filter (fun j : Fin R ↦ r.1 ≤ j.1) =
        insert r (Finset.univ.filter (fun j : Fin R ↦ r.1 + 1 ≤ j.1)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : r ∉ Finset.univ.filter (fun j : Fin R ↦ r.1 + 1 ≤ j.1) := by simp
    rw [hset, Finset.sum_insert hnot, add_sub_cancel_right]
  dsimp only
  simp_rw [hstep]

/-- Explicit bijection between `M_r`-difference tuples summing to `n - l` and admissible
telescoping frequency sequences `(n_1, ..., n_{R+1})` with `n_1 = n`, `n_{R+1} = l`, and
`n_r - n_{r+1} ∈ M_r`. -/
def factoredSeqEquiv {d R : ℕ} (M : Fin R → Finset (Fin d → ℤ)) (n l : Fin d → ℤ) :
    {m : ∀ r : Fin R, ↥(M r) // (∑ r : Fin R, (m r).1) + l = n} ≃
      {seq : Fin (R + 1) → Fin d → ℤ //
        seq 0 = n ∧ seq (Fin.last R) = l ∧
          ∀ r : Fin R, seq r.castSucc - seq r.succ ∈ M r} where
  toFun m :=
    ⟨fun t ↦ (∑ r : Fin R with t.1 ≤ r.1, (m.1 r).1) + l, by
      refine ⟨?_, ?_, fun r ↦ ?_⟩
      · have h0 : ∑ r : Fin R with (0 : Fin (R + 1)).1 ≤ r.1, (m.1 r).1 =
            ∑ r : Fin R, (m.1 r).1 := by
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext r; simp
        dsimp only
        rw [h0, m.2]
      · have hR : ∑ r : Fin R with (Fin.last R).1 ≤ r.1, (m.1 r).1 = 0 := by
          refine Finset.sum_eq_zero fun r hr ↦ ?_
          exfalso
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.last] at hr
          omega
        dsimp only
        rw [hR, zero_add]
      · have hset : Finset.univ.filter (fun j : Fin R ↦ (r.castSucc).1 ≤ j.1) =
            insert r (Finset.univ.filter (fun j : Fin R ↦ (r.succ).1 ≤ j.1)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]
          omega
        have hnot : r ∉ Finset.univ.filter (fun j : Fin R ↦ (r.succ).1 ≤ j.1) := by
          simp
        rw [add_sub_add_right_eq_sub, hset, Finset.sum_insert hnot, add_sub_cancel_right]
        exact (m.1 r).2⟩
  invFun seq :=
    ⟨fun r ↦ ⟨seq.1 r.castSucc - seq.1 r.succ, seq.2.2.2 r⟩, by
      have htel : ∀ t : ℕ, (ht : t ≤ R) →
          ∑ r : Fin R with r.1 < t, (seq.1 r.castSucc - seq.1 r.succ) =
            seq.1 0 - seq.1 ⟨t, Nat.lt_succ_of_le ht⟩ := by
        intro t ht
        induction t with
        | zero =>
          have h0 : ∑ r : Fin R with r.1 < 0, (seq.1 r.castSucc - seq.1 r.succ) = 0 := by
            refine Finset.sum_eq_zero fun r hr ↦ ?_
            exfalso
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
            omega
          rw [h0]
          change 0 = seq.1 0 - seq.1 0
          rw [sub_self]
        | succ t ih =>
          have ht' : t ≤ R := Nat.le_of_succ_le ht
          have hset : Finset.univ.filter (fun r : Fin R ↦ r.1 < t + 1) =
              insert ⟨t, ht⟩ (Finset.univ.filter (fun r : Fin R ↦ r.1 < t)) := by
            ext r
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]
            omega
          have hnot : (⟨t, ht⟩ : Fin R) ∉ Finset.univ.filter (fun r : Fin R ↦ r.1 < t) := by
            simp
          rw [hset, Finset.sum_insert hnot, ih ht']
          change seq.1 ⟨t, Nat.lt_succ_of_lt ht⟩ - seq.1 ⟨t + 1, Nat.lt_succ_of_le ht⟩ +
            (seq.1 0 - seq.1 ⟨t, Nat.lt_succ_of_le ht'⟩) =
              seq.1 0 - seq.1 ⟨t + 1, Nat.lt_succ_of_le ht⟩
          abel
      have hall : Finset.univ.filter (fun r : Fin R ↦ r.1 < R) = Finset.univ := by
        ext r; simp
      have hR := htel R le_rfl
      rw [hall] at hR
      change (∑ r : Fin R, (seq.1 r.castSucc - seq.1 r.succ)) + l = n
      have hlast : (⟨R, Nat.lt_succ_of_le le_rfl⟩ : Fin (R + 1)) = Fin.last R := rfl
      rw [hR, hlast, seq.2.1, seq.2.2.1, sub_add_cancel]⟩
  left_inv m := by
    ext r
    simp only [add_sub_add_right_eq_sub]
    have hset : Finset.univ.filter (fun j : Fin R ↦ (r.castSucc).1 ≤ j.1) =
        insert r (Finset.univ.filter (fun j : Fin R ↦ (r.succ).1 ≤ j.1)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]
      omega
    have hnot : r ∉ Finset.univ.filter (fun j : Fin R ↦ (r.succ).1 ≤ j.1) := by simp
    rw [hset, Finset.sum_insert hnot, add_sub_cancel_right]
  right_inv seq := by
    ext t k
    dsimp only
    have htail : ∀ (u : ℕ) (hu : u ≤ R),
        (∑ r : Fin R with u ≤ r.1, (seq.1 r.castSucc - seq.1 r.succ)) =
          seq.1 ⟨u, Nat.lt_succ_of_le hu⟩ - seq.1 (Fin.last R) := by
      intro u hu
      have hrec : ∀ s : ℕ, (hs : u + s ≤ R) →
          (∑ r : Fin R with R - s ≤ r.1, (seq.1 r.castSucc - seq.1 r.succ)) =
            seq.1 ⟨R - s, by omega⟩ - seq.1 (Fin.last R) := by
        intro s hs
        induction s with
        | zero =>
          have h0 : ∑ r : Fin R with R - 0 ≤ r.1, (seq.1 r.castSucc - seq.1 r.succ) = 0 := by
            refine Finset.sum_eq_zero fun r hr ↦ ?_
            exfalso
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
            omega
          rw [h0]
          have hlast : (⟨R - 0, by omega⟩ : Fin (R + 1)) = Fin.last R := by
            ext; simp [Fin.last]
          rw [hlast, sub_self]
        | succ s ih =>
          have hlt : R - (s + 1) < R := by omega
          have hs' : u + s ≤ R := by omega
          have hset : Finset.univ.filter (fun r : Fin R ↦ R - (s + 1) ≤ r.1) =
              insert ⟨R - (s + 1), hlt⟩
                (Finset.univ.filter (fun r : Fin R ↦ R - s ≤ r.1)) := by
            ext r
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]
            omega
          have hnot : (⟨R - (s + 1), hlt⟩ : Fin R) ∉
              Finset.univ.filter (fun r : Fin R ↦ R - s ≤ r.1) := by
            simp; omega
          rw [hset, Finset.sum_insert hnot, ih hs']
          have heq1 : ((⟨R - (s + 1), hlt⟩ : Fin R).castSucc) = ⟨R - (s + 1), by omega⟩ := rfl
          have heq2 : ((⟨R - (s + 1), hlt⟩ : Fin R).succ) = ⟨R - s, by omega⟩ := by
            ext; simp; omega
          rw [heq1, heq2]
          abel
      have hs0 : u + (R - u) ≤ R := by omega
      have hfin := hrec (R - u) hs0
      have hsub : R - (R - u) = u := by omega
      simpa [hsub] using hfin
    have ht : t.1 ≤ R := Nat.lt_succ_iff.mp t.2
    have hres := htail t.1 ht
    rw [hres, seq.2.2.1, sub_add_cancel]

/-- Finite set of admissible telescoping frequency sequences `(n_1, ..., n_{R+1})` with `n_1 = n`,
`n_{R+1} = l`, and `n_r - n_{r+1} ∈ M_r`. -/
def admissibleSeqs {d R : ℕ} (M : Fin R → Finset (Fin d → ℤ)) (n l : Fin d → ℤ) :
    Finset (Fin (R + 1) → Fin d → ℤ) := by
  classical
  exact (Finset.univ.filter (fun m : ∀ r : Fin R, ↥(M r) ↦
    (∑ r : Fin R, (m r).1) + l = n)).image
      fun m t ↦ (∑ r : Fin R with t.1 ≤ r.1, (m r).1) + l

lemma mem_admissibleSeqs_iff {d R : ℕ} (M : Fin R → Finset (Fin d → ℤ)) (n l : Fin d → ℤ)
    (seq : Fin (R + 1) → Fin d → ℤ) :
    seq ∈ admissibleSeqs M n l ↔
      seq 0 = n ∧ seq (Fin.last R) = l ∧
        ∀ r : Fin R, seq r.castSucc - seq r.succ ∈ M r := by
  classical
  simp only [admissibleSeqs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact (factoredSeqEquiv M n l ⟨m, hm⟩).2
  · intro hseq
    let m0 := (factoredSeqEquiv M n l).symm ⟨seq, hseq⟩
    refine ⟨m0.1, m0.2, ?_⟩
    have hrt := congrArg Subtype.val ((factoredSeqEquiv M n l).apply_symm_apply ⟨seq, hseq⟩)
    exact hrt

/-- Admissible-sequence form of the representation matrix entry: `⟪q_n, L q_l⟫_ℂ` equals the sum
over all sequences `(n_1, ..., n_{R+1})` with `n_1 = n`, `n_{R+1} = l`, and
`n_r - n_{r+1} ∈ M_r^k`. -/
theorem prop_representation_matrix_seq {d : ℕ} (R : ℕ)
    (M : Fin d → Fin R → Finset (Fin d → ℤ))
    (a : Fin d → ∀ _ : Fin R, (Fin d → ℤ) → ℂ) (n l : Fin d → ℤ) :
    ⟪fourierModeLp n, factoredGeneratorMode R M a l⟫_ℂ =
      ∑ k : Fin d,
        ∑ seq ∈ admissibleSeqs (M k) n l,
          (∏ r : Fin R, a k r (seq r.castSucc - seq r.succ)) *
            (Complex.I * (l k : ℂ)) := by
  classical
  rw [prop_representation_matrix_chain]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine Finset.sum_bij
    (fun m hm ↦ (factoredSeqEquiv (M k) n l ⟨m, (Finset.mem_filter.mp hm).2⟩).1)
    (fun m hm ↦ (mem_admissibleSeqs_iff (M k) n l _).mpr
      (factoredSeqEquiv (M k) n l ⟨m, (Finset.mem_filter.mp hm).2⟩).2)
    ?_ ?_ ?_
  · intro m₁ hm₁ m₂ hm₂ heq
    have hsub := (factoredSeqEquiv (M k) n l).injective (Subtype.ext heq)
    exact congrArg Subtype.val hsub
  · intro seq hseq
    have hmem := (mem_admissibleSeqs_iff (M k) n l seq).mp hseq
    let m0 := (factoredSeqEquiv (M k) n l).symm ⟨seq, hmem⟩
    refine ⟨m0.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, m0.2⟩, ?_⟩
    exact congrArg Subtype.val ((factoredSeqEquiv (M k) n l).apply_symm_apply ⟨seq, hmem⟩)
  · intro m _
    rfl

/-- Sparse multi-index Toeplitz matrix `[a_{n-l}]_{n, l ∈ N, n - l ∈ M}` with support restricted to
`M ⊂ ℤ^d` (Sec. 3.2–3.3, L344, L410, L1014). -/
def sparseMultiToeplitz {d : ℕ} (N : Finset (Fin d → ℤ)) (M : Finset (Fin d → ℤ))
    (a : (Fin d → ℤ) → ℂ) : Matrix N N ℂ :=
  multiToeplitz N (fun m ↦ if m ∈ M then a m else 0)

@[simp]
lemma sparseMultiToeplitz_apply {d : ℕ} (N : Finset (Fin d → ℤ)) (M : Finset (Fin d → ℤ))
    (a : (Fin d → ℤ) → ℂ) (n l : N) :
    sparseMultiToeplitz N M a n l = if n.1 - l.1 ∈ M then a (n.1 - l.1) else 0 := rfl

lemma isMultiToeplitz_sparseMultiToeplitz {d : ℕ} (N : Finset (Fin d → ℤ))
    (M : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ) :
    IsMultiToeplitz (sparseMultiToeplitz N M a) :=
  isMultiToeplitz_multiToeplitz N _

private lemma list_ofFn_sparseMultiToeplitz_prod_apply {d : ℕ} (N : Finset (Fin d → ℤ)) :
    ∀ (R : ℕ) (M : Fin R → Finset (Fin d → ℤ)) (a : ∀ _ : Fin R, (Fin d → ℤ) → ℂ) (n l : N),
      ((List.ofFn fun r : Fin R ↦ sparseMultiToeplitz N (M r) (a r)).prod) n l =
        ∑ seq ∈ (admissibleSeqs M n.1 l.1).filter (fun seq ↦ ∀ s : Fin (R + 1), seq s ∈ N),
          ∏ r : Fin R, a r (seq r.castSucc - seq r.succ)
  | 0, M, a, n, l => by
    classical
    simp only [List.ofFn_zero, List.prod_nil, Matrix.one_apply, Fin.prod_univ_zero]
    by_cases hnl : n = l
    · subst hnl
      have hfilt : (admissibleSeqs M n.1 n.1).filter (fun seq ↦ ∀ s : Fin 1, seq s ∈ N) =
          {fun _ : Fin 1 ↦ n.1} := by
        ext seq
        simp only [Finset.mem_filter, mem_admissibleSeqs_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨h0, _, _⟩, _⟩
          funext s
          rw [Fin.eq_zero s]
          exact h0
        · rintro rfl
          exact ⟨⟨rfl, rfl, fun r ↦ r.elim0⟩, fun _ ↦ n.2⟩
      rw [hfilt]
      simp
    · have hfilt : (admissibleSeqs M n.1 l.1).filter (fun seq ↦ ∀ s : Fin 1, seq s ∈ N) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro seq hseq
        rcases (mem_admissibleSeqs_iff M n.1 l.1 seq).mp (Finset.mem_filter.mp hseq).1 with
          ⟨h0, hlast, _⟩
        have hlast0 : (Fin.last 0 : Fin 1) = 0 := rfl
        rw [hlast0] at hlast
        exact hnl (Subtype.ext (h0.symm.trans hlast))
      rw [hfilt]
      simp [hnl]
  | R + 1, M, a, n, l => by
    classical
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
    have ih := fun u : N ↦ list_ofFn_sparseMultiToeplitz_prod_apply N R
      (fun r ↦ M r.succ) (fun r ↦ a r.succ) u l
    simp_rw [ih, sparseMultiToeplitz_apply]
    let S_lhs := Finset.univ.sigma fun u : N ↦
      if n.1 - u.1 ∈ M 0 then
        (admissibleSeqs (fun r : Fin R ↦ M r.succ) u.1 l.1).filter
          (fun tail ↦ ∀ s : Fin (R + 1), tail s ∈ N)
      else ∅
    have hlhs : (∑ u : N, (if n.1 - u.1 ∈ M 0 then a 0 (n.1 - u.1) else 0) *
        ∑ tail ∈ (admissibleSeqs (fun r : Fin R ↦ M r.succ) u.1 l.1).filter
          (fun tail ↦ ∀ s : Fin (R + 1), tail s ∈ N),
          ∏ r : Fin R, a r.succ (tail r.castSucc - tail r.succ)) =
        ∑ p ∈ S_lhs, a 0 (n.1 - p.1.1) *
          ∏ r : Fin R, a r.succ (p.2 r.castSucc - p.2 r.succ) := by
      dsimp only [S_lhs]
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hnu : n.1 - u.1 ∈ M 0
      · simp only [hnu, ↓reduceIte, Finset.mul_sum]
      · simp [hnu]
    rw [hlhs]
    refine Finset.sum_bij (fun p _ ↦ Fin.cons n.1 p.2) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S_lhs, Finset.mem_sigma, Finset.mem_univ, true_and] at hp
      split_ifs at hp with hnu
      swap
      · exact absurd hp (Finset.notMem_empty _)
      rcases Finset.mem_filter.mp hp with ⟨htail_adm, htail_N⟩
      rcases (mem_admissibleSeqs_iff _ p.1.1 l.1 p.2).mp htail_adm with ⟨ht0, htlast, htstep⟩
      refine Finset.mem_filter.mpr ⟨(mem_admissibleSeqs_iff M n.1 l.1 _).mpr ⟨by simp, ?_, ?_⟩, ?_⟩
      · rw [← Fin.succ_last, Fin.cons_succ]
        exact htlast
      · intro r
        refine Fin.cases ?_ (fun r' ↦ ?_) r
        · simpa [ht0] using hnu
        · simpa using htstep r'
      · intro s
        refine Fin.cases n.2 (fun s' ↦ htail_N s') s
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [S_lhs, Finset.mem_sigma, Finset.mem_univ, true_and] at hp₁ hp₂
      split_ifs at hp₁ with hnu₁
      swap
      · exact absurd hp₁ (Finset.notMem_empty _)
      split_ifs at hp₂ with hnu₂
      swap
      · exact absurd hp₂ (Finset.notMem_empty _)
      have htail_eq : p₁.2 = p₂.2 := funext fun s ↦ by
        simpa using congrFun heq s.succ
      have hu₁ := ((mem_admissibleSeqs_iff _ p₁.1.1 l.1 p₁.2).mp (Finset.mem_filter.mp hp₁).1).1
      have hu₂ := ((mem_admissibleSeqs_iff _ p₂.1.1 l.1 p₂.2).mp (Finset.mem_filter.mp hp₂).1).1
      have hp1_eq : p₁.1 = p₂.1 := Subtype.ext (hu₁.symm.trans ((congrFun htail_eq 0).trans hu₂))
      exact Sigma.ext hp1_eq (heq_of_eq htail_eq)
    · intro seq hseq
      rcases Finset.mem_filter.mp hseq with ⟨hseq_adm, hseq_N⟩
      rcases (mem_admissibleSeqs_iff M n.1 l.1 seq).mp hseq_adm with ⟨hs0, hslast, hsstep⟩
      let u : N := ⟨seq 1, hseq_N 1⟩
      let tail : Fin (R + 1) → Fin d → ℤ := fun s ↦ seq s.succ
      have hnu : n.1 - u.1 ∈ M 0 := by
        simpa [hs0, u] using hsstep 0
      have htail_mem : tail ∈ (admissibleSeqs (fun r : Fin R ↦ M r.succ) u.1 l.1).filter
          (fun t ↦ ∀ s : Fin (R + 1), t s ∈ N) := by
        refine Finset.mem_filter.mpr ⟨(mem_admissibleSeqs_iff _ u.1 l.1 tail).mpr
          ⟨rfl, ?_, fun r ↦ ?_⟩, fun s ↦ hseq_N s.succ⟩
        · simpa [tail, Fin.succ_last] using hslast
        · dsimp only [tail]
          rw [Fin.succ_castSucc]
          exact hsstep r.succ
      refine ⟨⟨u, tail⟩, ?_, ?_⟩
      · simp [S_lhs, hnu, htail_mem]
      · funext s
        refine Fin.cases ?_ (fun _ ↦ rfl) s
        exact hs0.symm
    · intro p hp
      simp only [S_lhs, Finset.mem_sigma, Finset.mem_univ, true_and] at hp
      split_ifs at hp with hnu
      swap
      · exact absurd hp (Finset.notMem_empty _)
      have hu := ((mem_admissibleSeqs_iff _ p.1.1 l.1 p.2).mp (Finset.mem_filter.mp hp).1).1
      rw [Fin.prod_univ_succ]
      simp [hu]

/-- Exact bridge from Proposition 3 (`prop_representation_matrix_seq`) to Eq. (4)
(`eq:generator_ap`, L340–345): restricting intermediate frequencies `seq s` to `N` yields the
Toeplitz matrix product `t ∑_{k=1}^d A_1^k ⋯ A_R^k D_k ∈ KoopmanGenSet d N`. -/
theorem truncatedGeneratorMatrix_apply {d : ℕ} (N : Finset (Fin d → ℤ)) (R : ℕ)
    (M : Fin d → Fin R → Finset (Fin d → ℤ))
    (a : Fin d → ∀ _ : Fin R, (Fin d → ℤ) → ℂ) (t : ℂ) (n l : N) :
    let L_mat : Matrix N N ℂ :=
      t • ∑ k : Fin d,
        (List.ofFn fun r : Fin R ↦ sparseMultiToeplitz N (M k r) (a k r)).prod *
          diagFreqMat d N k
    L_mat ∈ KoopmanGenSet d N ∧
      L_mat n l =
        t * ∑ k : Fin d,
          ∑ seq ∈ (admissibleSeqs (M k) n.1 l.1).filter (fun seq ↦ ∀ s : Fin (R + 1), seq s ∈ N),
            (∏ r : Fin R, a k r (seq r.castSucc - seq r.succ)) * (Complex.I * (l.1 k : ℂ)) := by
  intro L_mat
  refine ⟨?_, ?_⟩
  · rw [koopmanGenSet_def]
    refine ⟨fun k ↦ (t • (1 : Matrix N N ℂ)) ::
        List.ofFn (fun r : Fin R ↦ sparseMultiToeplitz N (M k r) (a k r)),
      fun k K hK ↦ ?_, ?_⟩
    · rcases List.mem_cons.mp hK with rfl | hK'
      · exact isMultiToeplitz_one.smul t
      · obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hK'
        exact isMultiToeplitz_sparseMultiToeplitz N (M k r) (a k r)
    · simp [L_mat, Finset.smul_sum]
  · simp only [L_mat, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, diagFreqMat_def,
      Matrix.mul_diagonal]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [list_ofFn_sparseMultiToeplitz_prod_apply, Finset.sum_mul]

/-- When a finite frequency set `M` is symmetric under negation and the coefficients satisfy
conjugate symmetry `a (-m) = star (a m)`, the Fourier sum `∑_{m ∈ M} a m * q_m(x)` is real-valued.
-/
theorem realValued_of_conjSymm {d : ℕ} (M : Finset (Fin d → ℤ)) (hM : ∀ m ∈ M, -m ∈ M)
    (a : (Fin d → ℤ) → ℂ) (ha : ∀ m ∈ M, a (-m) = star (a m)) (x : Torus d) :
    (∑ m ∈ M, a m * fourierMode m x).im = 0 := by
  have hsum : (∑ m ∈ M, a m * fourierMode m x) =
      star (∑ m ∈ M, a m * fourierMode m x) := by
    rw [star_sum]
    calc ∑ m ∈ M, a m * fourierMode m x
        = ∑ m ∈ M, a (-m) * fourierMode (-m) x := by
          refine Finset.sum_bij (fun m _ ↦ -m) (fun m hm ↦ hM m hm)
            (fun m₁ _ m₂ _ h ↦ neg_inj.mp h)
            (fun m hm ↦ ⟨-m, hM m hm, neg_neg m⟩) ?_
          intro m _
          simp
      _ = ∑ m ∈ M, star (a m * fourierMode m x) := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [ha m hm, fourierMode_neg, star_mul', starRingEnd_apply]
  have him := congrArg Complex.im hsum
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- Full `R`-factor real-valuedness for Eq. (2) (Remark 4, L361–365): when every factor support
`M_{k, r}` is negation-symmetric and `a_{k, r}(-m) = star (a_{k, r}(m))`, each mode pair satisfies
`a_{k, r}(m) q_m(x) = star (a_{k, r}(-m) q_{-m}(x))` and the product vector field
`factoredVectorField R M a k x` is real-valued. -/
theorem factoredVectorField_realValued_of_conjSymm {d : ℕ} (R : ℕ)
    (M : Fin d → Fin R → Finset (Fin d → ℤ))
    (hM : ∀ k r, ∀ m ∈ M k r, -m ∈ M k r)
    (a : Fin d → ∀ _ : Fin R, (Fin d → ℤ) → ℂ)
    (ha : ∀ k r, ∀ m ∈ M k r, a k r (-m) = star (a k r m))
    (k : Fin d) (x : Torus d) :
    (∀ r, ∀ m ∈ M k r,
      a k r m * fourierMode m x = star (a k r (-m) * fourierMode (-m) x)) ∧
    (factoredVectorField R M a k x).im = 0 := by
  refine ⟨fun r m hm ↦ ?_, ?_⟩
  · rw [ha k r m hm, fourierMode_neg, star_mul', starRingEnd_apply, star_star, star_star]
  · rw [factoredVectorField_apply]
    have hstar_prod : (∏ r : Fin R, ∑ m ∈ M k r, a k r m * fourierMode m x) =
        star (∏ r : Fin R, ∑ m ∈ M k r, a k r m * fourierMode m x) := by
      rw [star_prod]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      let z : ℂ := ∑ m ∈ M k r, a k r m * fourierMode m x
      have hre : z.im = 0 := realValued_of_conjSymm (M k r) (hM k r) (a k r) (ha k r) x
      change z = star z
      exact Complex.ext rfl (by simp only [Complex.star_def, Complex.conj_im, hre, neg_zero])
    have him := congrArg Complex.im hstar_prod
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith

/-- Unitary Koopman operator on `L^2(𝕋^d)` induced by a Haar measure-preserving measurable
automorphism `g : Torus d ≃ᵐ Torus d` (Remark 5, L369; Sec. 6.2.1, L644). -/
def koopmanUnitary {d : ℕ} (g : Torus d ≃ᵐ Torus d)
    (hg : MeasurePreserving g (torusMeasure d) (torusMeasure d)) :
    L2Torus d ≃ₗᵢ[ℂ] L2Torus d :=
  let hid_eval : ∀ (f : L2Torus d) (φ : Torus d → Torus d)
      (hφ : MeasurePreserving φ (torusMeasure d) (torusMeasure d)),
      φ = id → MeasureTheory.Lp.compMeasurePreserving φ hφ f = f := by
    rintro f _ hφ rfl
    rw [Subsingleton.elim hφ (MeasurePreserving.id (torusMeasure d))]
    exact MeasureTheory.Lp.compMeasurePreserving_id_apply f
  LinearIsometryEquiv.ofLinearIsometry
    (MeasureTheory.Lp.compMeasurePreservingₗᵢ ℂ g hg)
    (MeasureTheory.Lp.compMeasurePreservingₗᵢ ℂ g.symm (hg.symm g)).toLinearMap
    (LinearMap.ext fun f ↦ by
      change MeasureTheory.Lp.compMeasurePreserving g hg
          (MeasureTheory.Lp.compMeasurePreserving g.symm (hg.symm g) f) = f
      rw [← MeasureTheory.Lp.compMeasurePreserving_comp_apply f (hg.symm g) hg]
      exact hid_eval f _ _ (funext g.symm_apply_apply))
    (LinearMap.ext fun f ↦ by
      change MeasureTheory.Lp.compMeasurePreserving g.symm (hg.symm g)
          (MeasureTheory.Lp.compMeasurePreserving g hg f) = f
      rw [← MeasureTheory.Lp.compMeasurePreserving_comp_apply f hg (hg.symm g)]
      exact hid_eval f _ _ (funext g.apply_symm_apply))

/-- Almost-everywhere agreement `(koopmanUnitary g hg f)(x) = f(g(x))`. -/
lemma coeFn_koopmanUnitary {d : ℕ} (g : Torus d ≃ᵐ Torus d)
    (hg : MeasurePreserving g (torusMeasure d) (torusMeasure d)) (f : L2Torus d) :
    (koopmanUnitary g hg f : Torus d → ℂ) =ᵐ[torusMeasure d] koopmanOp g f :=
  MeasureTheory.Lp.coeFn_compMeasurePreserving f hg

/-- Every eigenvalue `μ ∈ ℂ` of a measure-preserving Koopman operator `koopmanUnitary g hg` lies on
the unit circle `‖μ‖ = 1` (Remark 5, L369; Sec. 6.2.1, L644–645). -/
theorem norm_eigenvalue_koopmanUnitary_eq_one {d : ℕ} (g : Torus d ≃ᵐ Torus d)
    (hg : MeasurePreserving g (torusMeasure d) (torusMeasure d))
    {μ : ℂ} {v : L2Torus d} (hv : v ≠ 0) (heig : koopmanUnitary g hg v = μ • v) :
    ‖μ‖ = 1 := by
  have hnorm := (koopmanUnitary g hg).norm_map v
  rw [heig, norm_smul] at hnorm
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  exact mul_right_cancel₀ hv_pos.ne' (hnorm.trans (one_mul ‖v‖).symm)

/-- Concrete non-vacuity witness: translation `x ↦ x + a` on `𝕋^d` preserves `torusMeasure d`. -/
theorem measurePreserving_torusAddRight {d : ℕ} (a : Torus d) :
    MeasurePreserving (MeasurableEquiv.addRight a) (torusMeasure d) (torusMeasure d) := by
  have hvol : torusMeasure d = volume := TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle.symm
  rw [hvol]
  exact measurePreserving_add_right volume a

/-- If a measurable automorphism `g` preserves the normalized Haar probability measure on `𝕋^d`,
the induced Koopman composition operator preserves the squared `L^2(𝕋^d)` norm. -/
theorem koopmanOp_isometry_of_measurePreserving {d : ℕ} {g : Torus d ≃ᵐ Torus d}
    (hg : MeasurePreserving g (torusMeasure d) (torusMeasure d)) (h : Torus d → ℂ) :
    ∫ x : Torus d, ‖koopmanOp g h x‖ ^ 2 ∂torusMeasure d =
      ∫ x : Torus d, ‖h x‖ ^ 2 ∂torusMeasure d :=
  hg.integral_comp' (fun y ↦ ‖h y‖ ^ 2)

/-- Change-of-variables Jacobian bound `∫_{gInv '' s'} ‖h(g(x))‖^2 ≤ C * ∫_{s'} ‖h(y)‖^2` when
`gInv` is an injective right inverse of `g` on a measurable set `s' ⊂ ℝ^d` with `|det gInv'| ≤ C`.
-/
theorem koopmanOp_norm_sq_le_of_jacobian_bound {d : ℕ}
    {s' : Set (Fin d → ℝ)} (hs' : MeasurableSet s')
    {g gInv : (Fin d → ℝ) → (Fin d → ℝ)}
    {gInv' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    (hg_inv : ∀ y ∈ s', g (gInv y) = y)
    (hgInv_inj : Set.InjOn gInv s')
    (hgInv_deriv : ∀ y ∈ s', HasFDerivWithinAt gInv (gInv' y) s' y)
    {C : ℝ}
    (hdet : ∀ y ∈ s', |(gInv' y).det| ≤ C)
    {h : (Fin d → ℝ) → ℂ} (hh_int : IntegrableOn (fun y ↦ ‖h y‖ ^ 2) s') :
    ∫ x in gInv '' s', ‖koopmanOp g h x‖ ^ 2 ≤
      C * ∫ y in s', ‖h y‖ ^ 2 := by
  have hcov := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure (Fin d → ℝ))
    hs' hgInv_deriv hgInv_inj (fun x ↦ ‖koopmanOp g h x‖ ^ 2)
  rw [hcov]
  have hcongr : ∫ y in s', |(gInv' y).det| • ‖koopmanOp g h (gInv y)‖ ^ 2 =
      ∫ y in s', |(gInv' y).det| * ‖h y‖ ^ 2 := by
    refine setIntegral_congr_fun hs' fun y hy ↦ ?_
    simp [koopmanOp_apply, hg_inv y hy, smul_eq_mul]
  rw [hcongr, ← integral_const_mul]
  refine setIntegral_mono_on ?_ (hh_int.const_mul C) hs' fun y hy ↦ ?_
  · refine (hh_int.const_mul C).mono' ?_ ?_
    · have hmeas_det : AEStronglyMeasurable (fun y ↦ |(gInv' y).det|) (volume.restrict s') := by
        have hm := aemeasurable_toNNReal_abs_det_fderivWithin
          (volume : Measure (Fin d → ℝ)) hs' hgInv_deriv
        have : (fun y ↦ (|(gInv' y).det|.toNNReal : ℝ)) = fun y ↦ |(gInv' y).det| := by
          ext y
          exact Real.coe_toNNReal _ (abs_nonneg _)
        rw [← this]
        exact (AEMeasurable.coe_nnreal_real hm).aestronglyMeasurable
      exact hmeas_det.mul hh_int.aestronglyMeasurable
    · refine ae_restrict_of_forall_mem hs' fun y hy ↦ ?_
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hdet y hy) (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right (hdet y hy) (sq_nonneg _)

/-- Joint-hypothesis non-vacuity witness for `koopmanOp_norm_sq_le_of_jacobian_bound`: dilation
`g(x) = 2x` with inverse `gInv(y) = (1 / 2) y` on `[0, 1]^1` and `h = 1`. -/
theorem koopmanOp_norm_sq_le_of_jacobian_bound_witness :
    let s' : Set (Fin 1 → ℝ) := Set.Icc (fun _ ↦ 0) (fun _ ↦ 1)
    let g : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x i ↦ 2 * x i
    let gInv : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun y i ↦ (1 / 2 : ℝ) * y i
    let L : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ) := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (Fin 1 → ℝ)
    let h : (Fin 1 → ℝ) → ℂ := fun _ ↦ 1
    MeasurableSet s' ∧
      (∀ y ∈ s', g (gInv y) = y) ∧
      Set.InjOn gInv s' ∧
      (∀ y ∈ s', HasFDerivWithinAt gInv L s' y) ∧
      (∀ y ∈ s', |L.det| ≤ (1 / 2 : ℝ)) ∧
      IntegrableOn (fun y ↦ ‖h y‖ ^ 2) s' ∧
      ∫ x in gInv '' s', ‖koopmanOp g h x‖ ^ 2 ≤ (1 / 2 : ℝ) * ∫ y in s', ‖h y‖ ^ 2 := by
  intro s' g gInv L h
  have hs' : MeasurableSet s' := measurableSet_Icc
  have hg_inv : ∀ y ∈ s', g (gInv y) = y := fun y _ ↦ funext fun i ↦ by dsimp [g, gInv]; ring
  have hgInv_inj : Set.InjOn gInv s' := fun y₁ _ y₂ _ h12 ↦ funext fun i ↦ by
    have hi := congrFun h12 i
    dsimp [gInv] at hi
    linarith
  have hgInv_eq : gInv = ⇑L := funext fun y ↦ funext fun i ↦ by simp [gInv, L]
  have hgInv_deriv : ∀ y ∈ s', HasFDerivWithinAt gInv L s' y := fun y _ ↦ by
    rw [hgInv_eq]
    exact L.hasFDerivAt.hasFDerivWithinAt
  have hdet : ∀ y ∈ s', |L.det| ≤ (1 / 2 : ℝ) := fun _ _ ↦ by
    change |LinearMap.det ((1 / 2 : ℝ) • LinearMap.id (R := ℝ) (M := Fin 1 → ℝ))| ≤ 1 / 2
    rw [LinearMap.det_smul, LinearMap.det_id, Module.finrank_fin_fun]
    norm_num
  have h_cpt : IsCompact s' := isCompact_Icc
  have hh_int : IntegrableOn (fun y ↦ ‖h y‖ ^ 2) s' :=
    (continuousOn_const : ContinuousOn (fun _ : Fin 1 → ℝ ↦ ‖(1 : ℂ)‖ ^ 2) s').integrableOn_compact
      h_cpt
  exact ⟨hs', hg_inv, hgInv_inj, hgInv_deriv, hdet, hh_int,
    koopmanOp_norm_sq_le_of_jacobian_bound hs' hg_inv hgInv_inj hgInv_deriv hdet hh_int⟩

/-- Backward layer recursion updating the Fourier coefficient vector `u` from the terminal state
`Q_N^* v` across the generator list `L` via `u ↦ e^M u`. -/
def algDeepKoopmanStep {d : ℕ} (N : Finset (Fin d → ℤ)) (L : List (Matrix N N ℂ))
    (v : L2Torus d) : List (EuclideanSpace ℂ N) :=
  L.scanr (fun M u ↦ WithLp.toLp 2 (NormedSpace.exp M *ᵥ u.ofLp)) (analysisMap d N v)

@[simp]
lemma algDeepKoopmanStep_length {d : ℕ} (N : Finset (Fin d → ℤ)) (L : List (Matrix N N ℂ))
    (v : L2Torus d) :
    (algDeepKoopmanStep N L v).length = L.length + 1 := by
  simp [algDeepKoopmanStep]

lemma algDeepKoopmanStep_head {d : ℕ} (N : Finset (Fin d → ℤ)) (L : List (Matrix N N ℂ))
    (v : L2Torus d) (hne : algDeepKoopmanStep N L v ≠ []) :
    (algDeepKoopmanStep N L v).head hne = deepKoopmanCoeffs N L v := by
  induction L with
  | nil => simp [algDeepKoopmanStep]
  | cons M Ms ih =>
    have hne' : algDeepKoopmanStep N Ms v ≠ [] := by
      simp [algDeepKoopmanStep]
    have ih' := ih hne'
    simp only [algDeepKoopmanStep] at ih'
    rw [List.head_scanr] at ih'
    simp only [algDeepKoopmanStep, List.head_scanr, deepKoopmanCoeffs_cons]
    rw [List.foldr_cons, ih']

/-- Every intermediate entry `(algDeepKoopmanStep N L v)[k]` across the backward loop `j = J, …, 1`
of Algorithm 1 (`al:deep_koopman`, L409–413) equals `deepKoopmanCoeffs N (L.drop k) v`. -/
theorem algDeepKoopmanStep_getElem {d : ℕ} (N : Finset (Fin d → ℤ)) (L : List (Matrix N N ℂ))
    (v : L2Torus d) (k : ℕ) (hk : k < (algDeepKoopmanStep N L v).length) :
    (algDeepKoopmanStep N L v)[k] = deepKoopmanCoeffs N (L.drop k) v := by
  induction L generalizing k with
  | nil =>
    have hlen : (algDeepKoopmanStep N [] v).length = 1 := algDeepKoopmanStep_length N [] v
    have hk0 : k = 0 := by omega
    subst hk0
    simp [algDeepKoopmanStep]
  | cons M Ms ih =>
    cases k with
    | zero =>
      have hne : algDeepKoopmanStep N (M :: Ms) v ≠ [] := by simp [algDeepKoopmanStep]
      simpa [List.head_eq_getElem_zero] using algDeepKoopmanStep_head N (M :: Ms) v hne
    | succ k' =>
      have hlen1 : (algDeepKoopmanStep N (M :: Ms) v).length = Ms.length + 2 := by
        simp [algDeepKoopmanStep]
      have hlen2 : (algDeepKoopmanStep N Ms v).length = Ms.length + 1 := by
        simp [algDeepKoopmanStep]
      have hk' : k' < (algDeepKoopmanStep N Ms v).length := by omega
      simpa [algDeepKoopmanStep] using ih k' hk'

end Prop3AndRemarks

end Papers.arxiv_2410_02199
