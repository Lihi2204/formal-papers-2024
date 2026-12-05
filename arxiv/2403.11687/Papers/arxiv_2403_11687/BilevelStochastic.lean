module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Riccardo Grazzi, Massimiliano Pontil, and Saverio Salzo, "Nonsmooth Implicit Differentiation:
Deterministic and Stochastic Convergence Rates", arXiv:2403.11687 (v1),
https://arxiv.org/abs/2403.11687v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2403_11687.BilevelDeterministic
public import Papers.arxiv_2403_11687.StochasticAlgorithm

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Nonsmooth Stochastic Bilevel Optimization Algorithm and Convergence Rates

Formalizes the row-vector to column-vector linear isometry (`Euc p` and `Euc p →L[ℝ] Euc 1`), the
composite bilevel objective and conservative derivatives, Assumptions `ass:elip` and `ass:Estoch`,
the NSID-Bilevel algorithm `nsidBilevelOutput` (`alg:nsid-bilevel`), and its convergence rates
(`th:nsidhgrates`) for `arXiv:2403.11687v1` (Section 6.1 and Appendix E.2).

## Main declarations

- `Papers.arxiv_2403_11687.eucOneUnit`, `Papers.arxiv_2403_11687.vecToRow`,
  `Papers.arxiv_2403_11687.rowToVec`, `Papers.arxiv_2403_11687.vecToRow_adjoint_rowToVec`:
  isometric duality between `Euc p` and `Euc p →L[ℝ] Euc 1`.
- `Papers.arxiv_2403_11687.compBilevelObj`, `Papers.arxiv_2403_11687.compBilevelFixDeriv`,
  `Papers.arxiv_2403_11687.compBilevelImpDeriv`,
  `Papers.arxiv_2403_11687.compBilevelImpDeriv_subset_fix`: composite bilevel objective and
  conservative derivatives.
- `Papers.arxiv_2403_11687.AssElip`, `Papers.arxiv_2403_11687.AssEstoch`: Assumptions
  `ass:elip` and `ass:Estoch`.
- `Papers.arxiv_2403_11687.eBarDeriv`, `Papers.arxiv_2403_11687.nsidBilevelOutput`:
  mini-batch upper-level derivative estimator and NSID-Bilevel (`alg:nsid-bilevel`).
- `Papers.arxiv_2403_11687.eBarDeriv_var_le`,
  `Papers.arxiv_2403_11687.rowToVec_block₁_eBarDeriv_sq_le`,
  `Papers.arxiv_2403_11687.nsid_bilevel_rate`: upper-level mini-batch bounds and Theorem
  `th:nsidhgrates`.

## Source correspondence

- `main.tex` (`arXiv:2403.11687v1`):
  - Algorithm `alg:nsid-bilevel` and \eqref{eq:bilevelstoch} (lines 678–700): `eBarDeriv`,
    `nsidBilevelOutput`.
  - Assumptions `ass:elip` and `ass:Estoch` (lines 1546–1568): `AssElip`, `AssEstoch`.
  - Theorem `th:nsidhgrates` (lines 1573–1637): `nsid_bilevel_rate`.

## Formalization Notes

- In `main.tex:1574`, Theorem `th:nsidhgrates` writes $\mathbb{E}[\lVert w_t(\lambda) - w(\lambda)
  \rVert] \le \rho_\lambda(t)$, whereas Assumption `ass:new`(i) (`main.tex:569`, invoked via
  Theorem `th:nsidrate`) and the proof on lines 1620 and 1632 use the $L^2$ MSE
  $\mathbb{E}[\lVert w_t(\lambda) - w(\lambda) \rVert^2] \le \rho_\lambda(t)$. Here
  `nsid_bilevel_rate` uses the $L^2$ MSE hypothesis; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2403_11687

open Set Filter Metric MeasureTheory ProbabilityTheory TopologicalSpace Topology
open scoped RealInnerProductSpace ENNReal

/-! ### Row-Vector and Column-Vector Linear Isometry -/

/-- Canonical unit basis vector $e_0 = (1) \in \mathbb{R}^1$. -/
noncomputable def eucOneUnit : Euc 1 := EuclideanSpace.single (0 : Fin 1) 1
lemma eucOneUnit_def : eucOneUnit = EuclideanSpace.single (0 : Fin 1) 1 := by rfl
@[simp] lemma norm_eucOneUnit : ‖eucOneUnit‖ = 1 := by
  simp [eucOneUnit_def, EuclideanSpace.single, PiLp.norm_single]
lemma inner_eucOneUnit_self : ⟪eucOneUnit, eucOneUnit⟫ = (1 : ℝ) := by
  rw [real_inner_self_eq_norm_sq, norm_eucOneUnit, one_pow]
private lemma eucOne_eq_inner_smul (z : Euc 1) : ⟪eucOneUnit, z⟫ • eucOneUnit = z := by
  ext i
  simp [Fin.eq_zero i, eucOneUnit_def, EuclideanSpace.inner_single_left, EuclideanSpace.single]

/-- Row-vector map $v^\top \colon \mathbb{R}^p \to \mathbb{R}^1$ of $v \in \mathbb{R}^p$. -/
noncomputable def vecToRow {p : ℕ} (v : Euc p) : Euc p →L[ℝ] Euc 1 :=
  ContinuousLinearMap.smulRight (innerSL ℝ v) eucOneUnit
lemma vecToRow_def {p : ℕ} :
    vecToRow (p := p) = fun v ↦ ContinuousLinearMap.smulRight (innerSL ℝ v) eucOneUnit := by rfl
@[simp] lemma vecToRow_apply {p : ℕ} (v x : Euc p) : vecToRow v x = ⟪v, x⟫ • eucOneUnit := by
  simp [vecToRow_def]

/-- Column-vector representation $R^* e_0 \in \mathbb{R}^p$ of $R \colon \mathbb{R}^p \to
\mathbb{R}^1$. -/
noncomputable def rowToVec {p : ℕ} (R : Euc p →L[ℝ] Euc 1) : Euc p := R.adjoint eucOneUnit
lemma rowToVec_def {p : ℕ} : rowToVec (p := p) = fun R ↦ R.adjoint eucOneUnit := by rfl

private noncomputable def vecToRowCLM (p : ℕ) : Euc p →L[ℝ] (Euc p →L[ℝ] Euc 1) :=
  ((ContinuousLinearMap.smulRightL ℝ (Euc p) (Euc 1)).flip eucOneUnit).comp (innerSL ℝ)
private noncomputable def rowToVecCLM (p : ℕ) : (Euc p →L[ℝ] Euc 1) →L[ℝ] Euc p :=
  (ContinuousLinearMap.apply ℝ (Euc p) eucOneUnit).comp
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
private lemma continuous_vecToRow {p : ℕ} : Continuous (vecToRow (p := p)) :=
  (vecToRowCLM p).continuous
private lemma vecToRow_sub {p : ℕ} (u v : Euc p) : vecToRow (u - v) = vecToRow u - vecToRow v :=
  (vecToRowCLM p).map_sub u v

/-- Left inverse identity `rowToVec (vecToRow v) = v`. -/
@[simp] theorem rowToVec_vecToRow {p : ℕ} (v : Euc p) : rowToVec (vecToRow v) = v := by
  refine ext_inner_right ℝ fun x ↦ ?_
  rw [rowToVec_def, ContinuousLinearMap.adjoint_inner_left, vecToRow_apply,
    real_inner_smul_right, inner_eucOneUnit_self, mul_one]

/-- Right inverse identity `vecToRow (rowToVec R) = R`. -/
@[simp] theorem vecToRow_rowToVec {p : ℕ} (R : Euc p →L[ℝ] Euc 1) : vecToRow (rowToVec R) = R := by
  ext x; rw [vecToRow_apply, rowToVec_def, ContinuousLinearMap.adjoint_inner_left]
  exact congrArg (fun z : Euc 1 ↦ z _) (eucOne_eq_inner_smul (R x))

private lemma norm_vecToRow_le {p : ℕ} (v : Euc p) : ‖vecToRow v‖ ≤ ‖v‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun x ↦ by
    rw [vecToRow_apply, norm_smul, norm_eucOneUnit, mul_one, Real.norm_eq_abs]
    exact abs_real_inner_le_norm v x
private lemma norm_rowToVec_le {p : ℕ} (R : Euc p →L[ℝ] Euc 1) : ‖rowToVec R‖ ≤ ‖R‖ :=
  (R.adjoint.le_opNorm eucOneUnit).trans_eq (by rw [norm_adjoint, norm_eucOneUnit, mul_one])

/-- Operator norm isometry `‖vecToRow v‖ = ‖v‖`. -/
@[simp] theorem norm_vecToRow {p : ℕ} (v : Euc p) : ‖vecToRow v‖ = ‖v‖ :=
  le_antisymm (norm_vecToRow_le v)
    (by simpa only [rowToVec_vecToRow] using norm_rowToVec_le (vecToRow v))

/-- Euclidean norm isometry `‖rowToVec R‖ = ‖R‖`. -/
@[simp] theorem norm_rowToVec {p : ℕ} (R : Euc p →L[ℝ] Euc 1) : ‖rowToVec R‖ = ‖R‖ :=
  le_antisymm (norm_rowToVec_le R)
    (by simpa only [vecToRow_rowToVec] using norm_vecToRow_le (rowToVec R))

/-- Transpose-composition identity $(X^* R_1^*)^\top = R_1 X$. -/
theorem vecToRow_adjoint_rowToVec {d m : ℕ} (X : Euc m →L[ℝ] Euc d) (R₁ : Euc d →L[ℝ] Euc 1) :
    vecToRow (X.adjoint (rowToVec R₁)) = R₁.comp X := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  rw [vecToRow_apply, rowToVec_def, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.comp_apply]
  exact eucOne_eq_inner_smul (R₁ (X u))

/-! ### Composite Bilevel Objective, Conservative Derivatives, and Upper-Level Assumptions -/

section CompositeBilevel
variable {D : Real.OMinimalStructure} {d m rT rG rE : ℕ}

/-- Upper-level composite bilevel objective $f(\lambda) = E(w(\lambda), \lambda)$. -/
noncomputable def compBilevelObj (C : AssContlip D d m rT rG)
    (E : AssElipGradsel D d m rE C.openLambda) (l : Euc m) : Euc 1 :=
  E.eMap (pair2 (C.fixedPointSol l) l)
lemma compBilevelObj_def (C : AssContlip D d m rT rG) (E : AssElipGradsel D d m rE C.openLambda) :
    compBilevelObj C E = fun l ↦ E.eMap (pair2 (C.fixedPointSol l) l) := by rfl
@[simp] lemma compBilevelObj_apply (C : AssContlip D d m rT rG)
    (E : AssElipGradsel D d m rE C.openLambda) (l : Euc m) :
    compBilevelObj C E l = E.eMap (pair2 (C.fixedPointSol l) l) := by rfl

/-- Composite bilevel fixed-point conservative derivative $D_f^{\mathrm{fix}}(\lambda)$. -/
noncomputable def compBilevelFixDeriv (C : AssContlip D d m rT rG)
    (E : AssElipGradsel D d m rE C.openLambda) (l : Euc m) : Set (Euc m →L[ℝ] Euc 1) :=
  affineSetMap (E.DE (C.fixedPointSol l) l) (C.fixConservativeDeriv l)
lemma compBilevelFixDeriv_def (C : AssContlip D d m rT rG)
    (E : AssElipGradsel D d m rE C.openLambda) (l : Euc m) :
    compBilevelFixDeriv C E l =
      affineSetMap (E.DE (C.fixedPointSol l) l) (C.fixConservativeDeriv l) := by rfl
@[simp] lemma mem_compBilevelFixDeriv_iff {C : AssContlip D d m rT rG}
    {E : AssElipGradsel D d m rE C.openLambda} {l : Euc m} {Y : Euc m →L[ℝ] Euc 1} :
    Y ∈ compBilevelFixDeriv C E l ↔
      ∃ M ∈ E.DE (C.fixedPointSol l) l, ∃ X ∈ C.fixConservativeDeriv l,
        Y = (block₁ M).comp X + block₂ M := by rw [compBilevelFixDeriv_def, mem_affineSetMap_iff]

/-- Composite bilevel implicit conservative derivative $D_f^{\mathrm{imp}}(\lambda)$. -/
noncomputable def compBilevelImpDeriv (C : AssContlip D d m rT rG)
    (E : AssElipGradsel D d m rE C.openLambda) (l : Euc m) : Set (Euc m →L[ℝ] Euc 1) :=
  affineSetMap (E.DE (C.fixedPointSol l) l) (C.impConservativeDeriv l)
lemma compBilevelImpDeriv_def (C : AssContlip D d m rT rG)
    (E : AssElipGradsel D d m rE C.openLambda) (l : Euc m) :
    compBilevelImpDeriv C E l =
      affineSetMap (E.DE (C.fixedPointSol l) l) (C.impConservativeDeriv l) := by rfl
@[simp] lemma mem_compBilevelImpDeriv_iff {C : AssContlip D d m rT rG}
    {E : AssElipGradsel D d m rE C.openLambda} {l : Euc m} {Y : Euc m →L[ℝ] Euc 1} :
    Y ∈ compBilevelImpDeriv C E l ↔
      ∃ M ∈ E.DE (C.fixedPointSol l) l, ∃ X ∈ C.impConservativeDeriv l,
        Y = (block₁ M).comp X + block₂ M := by rw [compBilevelImpDeriv_def, mem_affineSetMap_iff]

/-- Inclusion $D_f^{\mathrm{imp}}(\lambda) \subseteq D_f^{\mathrm{fix}}(\lambda)$ on $O_\Lambda$. -/
theorem compBilevelImpDeriv_subset_fix (C : AssContlip D d m rT rG)
    (E : AssElipGradsel D d m rE C.openLambda) {l : Euc m} (hl : l ∈ C.openLambda) :
    compBilevelImpDeriv C E l ⊆ compBilevelFixDeriv C E l := by
  intro Y hY; rw [mem_compBilevelImpDeriv_iff] at hY; obtain ⟨M, hM, X, hX, rfl⟩ := hY
  exact mem_compBilevelFixDeriv_iff.mpr
    ⟨M, hM, X, C.impConservativeDeriv_subset_fixConservativeDeriv hl hX, rfl⟩

/-- Uniform first-block conservative derivative bound over $w \in \mathbb{R}^d$ for each
$\lambda \in \Lambda$. -/
def AssElip (C : AssContlip D d m rT rG) (E : AssElipGradsel D d m rE C.openLambda) : Prop :=
  ∀ l ∈ C.Λ, ∃ B_El ≥ 0, ∀ w : Euc d, setSupNorm (E.DE₁ w l) ≤ B_El
lemma AssElip_def (C : AssContlip D d m rT rG) (E : AssElipGradsel D d m rE C.openLambda) :
    AssElip C E = (∀ l ∈ C.Λ, ∃ B_El ≥ 0, ∀ w : Euc d, setSupNorm (E.DE₁ w l) ≤ B_El) := by rfl
@[simp] lemma AssElip_iff {C : AssContlip D d m rT rG} {E : AssElipGradsel D d m rE C.openLambda} :
    AssElip C E ↔ ∀ l ∈ C.Λ, ∃ B_El ≥ 0, ∀ w : Euc d, setSupNorm (E.DE₁ w l) ≤ B_El := Iff.rfl
end CompositeBilevel

/-- Stochastic upper-level estimator assumptions for $\hat{E}_\zeta(u, \lambda)$ and its selected
conservative derivative $\hat{E}'_\zeta(u, \lambda)$. -/
structure AssEstoch {D : Real.OMinimalStructure} {d m rT rG rE : ℕ}
    (C : AssContlip D d m rT rG) (E : AssElipGradsel D d m rE C.openLambda)
    {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] (μ : Measure Ω) (ζ : Ω → Z) where
  /-- Deterministic conservative derivative selection $E'(u, \lambda) \in D_E(u, \lambda)$. -/
  eDerivSel : EucSum d m → (EucSum d m →L[ℝ] Euc 1)
  eDerivSel_mem : ∀ u : Euc d, ∀ l ∈ C.openLambda, eDerivSel (pair2 u l) ∈ E.DE u l
  measurable_eDerivSel : Measurable (fun p : Euc d × Euc m ↦ eDerivSel (pair2 p.1 p.2))
  /-- Sampled upper-level objective $\hat{E}_z(u, \lambda)$. -/
  eHat : Z → EucSum d m → Euc 1
  /-- Conservative derivative set-valued map $D_{\hat{E}_z}$ of $\hat{E}_z$. -/
  DE_hat : Z → EucSum d m → Set (EucSum d m →L[ℝ] Euc 1)
  /-- Selected conservative derivative $\hat{E}'_z(u, \lambda) \in D_{\hat{E}_z}(u, \lambda)$. -/
  eHatDeriv : Z → EucSum d m → (EucSum d m →L[ℝ] Euc 1)
  isConservativeDeriv_eHat :
    ∀ z : Z, IsConservativeDeriv (snd2 d m ⁻¹' C.openLambda) (eHat z) (DE_hat z)
  eHatDeriv_mem : ∀ z : Z, ∀ x ∈ snd2 d m ⁻¹' C.openLambda, eHatDeriv z x ∈ DE_hat z x
  /-- Variance bound $\sigma_{E,1} \ge 0$ for $\partial_1 \hat{E}_\zeta(u, \lambda)$. -/
  sigmaE1 : ℝ
  /-- Variance bound $\sigma_{E,2} \ge 0$ for $\partial_2 \hat{E}_\zeta(u, \lambda)$. -/
  sigmaE2 : ℝ
  sigmaE1_nonneg : 0 ≤ sigmaE1
  sigmaE2_nonneg : 0 ≤ sigmaE2
  measurable_ζ : Measurable ζ
  measurable_eHat : Measurable (fun p : Z × Euc d × Euc m ↦ eHat p.1 (pair2 p.2.1 p.2.2))
  measurable_eHatDeriv : Measurable (fun p : Z × Euc d × Euc m ↦ eHatDeriv p.1 (pair2 p.2.1 p.2.2))
  memLp_eHat : ∀ u : Euc d, ∀ l : Euc m, MemLp (fun ω ↦ eHat (ζ ω) (pair2 u l)) 2 μ
  memLp_eHatDeriv : ∀ u : Euc d, ∀ l : Euc m, MemLp (fun ω ↦ eHatDeriv (ζ ω) (pair2 u l)) 2 μ
  unbiased_eHat : ∀ u : Euc d, ∀ l ∈ C.openLambda,
    ∫ ω, eHat (ζ ω) (pair2 u l) ∂μ = E.eMap (pair2 u l)
  unbiased_eHatDeriv : ∀ u : Euc d, ∀ l ∈ C.Λ,
    ∫ ω, eHatDeriv (ζ ω) (pair2 u l) ∂μ = eDerivSel (pair2 u l)
  var_eHatDeriv₁ : ∀ u : Euc d, ∀ l ∈ C.Λ,
    vecVar μ (fun ω ↦ block₁ (eHatDeriv (ζ ω) (pair2 u l))) ≤ sigmaE1
  var_eHatDeriv₂ : ∀ u : Euc d, ∀ l ∈ C.Λ,
    vecVar μ (fun ω ↦ block₂ (eHatDeriv (ζ ω) (pair2 u l))) ≤ sigmaE2

/-! ### NSID-Bilevel Algorithm -/

section BilevelAlg

variable {D : Real.OMinimalStructure} {d m rT rG J₁ J₂ : ℕ}

/-- Mini-batch upper-level conservative derivative estimator
$\bar{E}'(u, \lambda) = \frac{1}{J_1} \sum_{j=1}^{J_1} \hat{E}'_{z_j}(u, \lambda)$. -/
noncomputable def eBarDeriv {Z : Type*} (eHatDeriv : Z → EucSum d m → (EucSum d m →L[ℝ] Euc 1))
    (zBatch : Fin J₁ → Z) (x : EucSum d m) : EucSum d m →L[ℝ] Euc 1 :=
  (J₁ : ℝ)⁻¹ • ∑ j : Fin J₁, eHatDeriv (zBatch j) x
lemma eBarDeriv_def {Z : Type*} (eHatDeriv : Z → EucSum d m → (EucSum d m →L[ℝ] Euc 1))
    (zBatch : Fin J₁ → Z) :
    eBarDeriv eHatDeriv zBatch = fun x ↦ (J₁ : ℝ)⁻¹ • ∑ j : Fin J₁, eHatDeriv (zBatch j) x := by rfl
@[simp] lemma eBarDeriv_apply {Z : Type*} (eHatDeriv : Z → EucSum d m → (EucSum d m →L[ℝ] Euc 1))
    (zBatch : Fin J₁ → Z) (x : EucSum d m) :
    eBarDeriv eHatDeriv zBatch x = (J₁ : ℝ)⁻¹ • ∑ j : Fin J₁, eHatDeriv (zBatch j) x := by rfl

/-- Output $\hat{\nabla} f(\lambda)^\top := r(w, \lambda)^\top + \partial_2 \bar{E}(w, \lambda)$
of the NSID-Bilevel algorithm. -/
noncomputable def nsidBilevelOutput (C : AssContlip D d m rT rG) {Ξ Z : Type*}
    (tHat : Ξ → EucSum d m → Euc d) (tHatDeriv : Ξ → EucSum d m → (EucSum d m →L[ℝ] Euc d))
    (eHatDeriv : Z → EucSum d m → (EucSum d m →L[ℝ] Euc 1)) (l : Euc m) (wVal : Euc d)
    (η : ℕ → ℝ) (zBatch₁ : Fin J₁ → Z) (xBatch₁ : Fin J₂ → Ξ) (xSeq₂ : ℕ → Ξ) (k : ℕ) :
    Euc m →L[ℝ] Euc 1 :=
  let eBar := eBarDeriv eHatDeriv zBatch₁ (pair2 wVal l)
  let y := rowToVec (block₁ eBar)
  let r := nsidOutput C tHat tHatDeriv l wVal y η xBatch₁ xSeq₂ k
  vecToRow r + block₂ eBar
lemma nsidBilevelOutput_def (C : AssContlip D d m rT rG) {Ξ Z : Type*}
    (tHat : Ξ → EucSum d m → Euc d) (tHatDeriv : Ξ → EucSum d m → (EucSum d m →L[ℝ] Euc d))
    (eHatDeriv : Z → EucSum d m → (EucSum d m →L[ℝ] Euc 1)) (l : Euc m) (wVal : Euc d)
    (η : ℕ → ℝ) (zBatch₁ : Fin J₁ → Z) (xBatch₁ : Fin J₂ → Ξ) (xSeq₂ : ℕ → Ξ) :
    nsidBilevelOutput C tHat tHatDeriv eHatDeriv l wVal η zBatch₁ xBatch₁ xSeq₂ = fun k ↦
      let eBar := eBarDeriv eHatDeriv zBatch₁ (pair2 wVal l)
      vecToRow (nsidOutput C tHat tHatDeriv l wVal (rowToVec (block₁ eBar)) η xBatch₁ xSeq₂ k) +
        block₂ eBar := by rfl
@[simp] lemma nsidBilevelOutput_apply (C : AssContlip D d m rT rG) {Ξ Z : Type*}
    (tHat : Ξ → EucSum d m → Euc d) (tHatDeriv : Ξ → EucSum d m → (EucSum d m →L[ℝ] Euc d))
    (eHatDeriv : Z → EucSum d m → (EucSum d m →L[ℝ] Euc 1)) (l : Euc m) (wVal : Euc d)
    (η : ℕ → ℝ) (zBatch₁ : Fin J₁ → Z) (xBatch₁ : Fin J₂ → Ξ) (xSeq₂ : ℕ → Ξ) (k : ℕ) :
    nsidBilevelOutput C tHat tHatDeriv eHatDeriv l wVal η zBatch₁ xBatch₁ xSeq₂ k =
      vecToRow (nsidOutput C tHat tHatDeriv l wVal
        (rowToVec (block₁ (eBarDeriv eHatDeriv zBatch₁ (pair2 wVal l)))) η xBatch₁ xSeq₂ k) +
      block₂ (eBarDeriv eHatDeriv zBatch₁ (pair2 wVal l)) := by rfl

end BilevelAlg

/-! ### Mini-Batch Upper-Level Bounds and Stochastic Helpers -/

private noncomputable def block₁CLM (d m : ℕ) :
    (EucSum d m →L[ℝ] Euc 1) →L[ℝ] (Euc d →L[ℝ] Euc 1) :=
  (ContinuousLinearMap.compL ℝ (Euc d) (EucSum d m) (Euc 1)).flip (inl2 d m)

private noncomputable def block₂CLM (d m : ℕ) :
    (EucSum d m →L[ℝ] Euc 1) →L[ℝ] (Euc m →L[ℝ] Euc 1) :=
  (ContinuousLinearMap.compL ℝ (Euc m) (EucSum d m) (Euc 1)).flip (inr2 d m)

private lemma and_of_imp {P Q : Prop} (hP : P) (hQ : P → Q) : P ∧ Q := ⟨hP, hQ hP⟩

private lemma sq_le_two_sum {x a b : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ a + b) :
    x ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_le_sq' (by linarith) hx, sq_nonneg (a - b)]

private lemma sq_le_three_sum {x a b c : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ a + b + c) :
    x ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by
  nlinarith [sq_le_sq' (by linarith) hx, sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

private lemma weighted_three_sum_le {c₁ c₂ c₃ x y z : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    c₁ * (x + y) + c₂ * z + c₃ * y ≤ (c₁ + c₂ + c₃) * (x + y + z) := by nlinarith

private lemma one_add_mul_sq_le {κ B : ℝ} (hκ : 1 ≤ κ) (hB : 0 ≤ B) :
    (1 + κ * B) ^ 2 ≤ (1 + B) ^ 2 * κ ^ 2 :=
  ((sq_le_sq₀ (by positivity) (by positivity)).mpr (by nlinarith : 1 + κ * B ≤ (1 + B) * κ)
    ).trans_eq (mul_pow _ _ 2)

private lemma memLp_comp_law_eq {Ω Z F : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {μ : Measure Ω} {ζ ζ' : Ω → Z} (hζ : Measurable ζ) (hζ' : Measurable ζ')
    (hlaw : μ.map ζ' = μ.map ζ) {f : Z → F} (hf : Measurable f)
    (hf_lp : MemLp (fun ω ↦ f (ζ ω)) 2 μ) : MemLp (fun ω ↦ f (ζ' ω)) 2 μ :=
  (hlaw.symm ▸ (memLp_map_measure_iff hf.aestronglyMeasurable hζ.aemeasurable).mpr hf_lp
    ).comp_of_map hζ'.aemeasurable

private lemma integral_comp_law_eq {Ω Z F : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] {μ : Measure Ω} {ζ ζ' : Ω → Z}
    (hζ : Measurable ζ) (hζ' : Measurable ζ') (hlaw : μ.map ζ' = μ.map ζ)
    {f : Z → F} (hf : Measurable f) : ∫ ω, f (ζ' ω) ∂μ = ∫ ω, f (ζ ω) ∂μ := by
  rw [← integral_map hζ'.aemeasurable hf.aestronglyMeasurable, hlaw,
    integral_map hζ.aemeasurable hf.aestronglyMeasurable]

section UpperMiniBatch

variable {D : Real.OMinimalStructure} {d m rT rG rE J₁ : ℕ}
  {C : AssContlip D d m rT rG} {E : AssElipGradsel D d m rE C.openLambda}
  {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] {μ : Measure Ω} {ζ : Ω → Z}

private lemma eBarDeriv_memLp (S : AssEstoch C E μ ζ) {ζBatch : Fin J₁ → Ω → Z}
    (hζ_meas : ∀ j : Fin J₁, Measurable (ζBatch j))
    (hζ_law : ∀ j : Fin J₁, μ.map (ζBatch j) = μ.map ζ) (u : Euc d) (l : Euc m) :
    MemLp (fun ω ↦ eBarDeriv S.eHatDeriv (fun j ↦ ζBatch j ω) (pair2 u l)) 2 μ := by
  have hmeas_at : Measurable (fun z : Z ↦ S.eHatDeriv z (pair2 u l)) :=
    S.measurable_eHatDeriv.comp (measurable_id.prodMk (measurable_const (a := (u, l))))
  have hsum_lp : MemLp (fun ω ↦ ∑ j : Fin J₁, S.eHatDeriv (ζBatch j ω) (pair2 u l)) 2 μ := by
    convert memLp_finsetSum' (Finset.univ : Finset (Fin J₁)) fun j _ ↦
      memLp_comp_law_eq S.measurable_ζ (hζ_meas j) (hζ_law j) hmeas_at (S.memLp_eHatDeriv u l)
      using 1
    ext ω; simp only [Finset.sum_apply]
  simp_rw [eBarDeriv_apply]; exact hsum_lp.const_smul (J₁ : ℝ)⁻¹

private lemma clm_one_eBarDeriv_var_le {p : ℕ} (hJ₁ : 1 ≤ J₁) [IsProbabilityMeasure μ]
    (S : AssEstoch C E μ ζ) (P : (EucSum d m →L[ℝ] Euc 1) →L[ℝ] (Euc p →L[ℝ] Euc 1))
    {ζBatch : Fin J₁ → Ω → Z} (hζ_meas : ∀ j : Fin J₁, Measurable (ζBatch j))
    (hζ_indep : iIndepFun ζBatch μ) (hζ_law : ∀ j : Fin J₁, μ.map (ζBatch j) = μ.map ζ)
    (u : Euc d) {l : Euc m} (hl : l ∈ C.Λ) {σ : ℝ}
    (hvar : vecVar μ (fun ω ↦ P (S.eHatDeriv (ζ ω) (pair2 u l))) ≤ σ) :
    ∫ ω, ‖P (eBarDeriv S.eHatDeriv (fun j ↦ ζBatch j ω) (pair2 u l) -
        S.eDerivSel (pair2 u l))‖ ^ 2 ∂μ ≤ σ / J₁ := by
  let L : (EucSum d m →L[ℝ] Euc 1) →L[ℝ] Euc p := (rowToVecCLM p).comp P
  have hL_apply : ∀ A, L A = rowToVec (P A) := fun _ ↦ rfl
  have hf_meas : Measurable (fun z : Z ↦ L (S.eHatDeriv z (pair2 u l))) :=
    L.continuous.measurable.comp
      (S.measurable_eHatDeriv.comp (measurable_id.prodMk (measurable_const (a := (u, l)))))
  have hX_indep : iIndepFun (fun j ω ↦ L (S.eHatDeriv (ζBatch j ω) (pair2 u l))) μ :=
    hζ_indep.comp (fun _ z ↦ L (S.eHatDeriv z (pair2 u l))) fun _ ↦ hf_meas
  have hX_lp : ∀ j : Fin J₁, MemLp (fun ω ↦ L (S.eHatDeriv (ζBatch j ω) (pair2 u l))) 2 μ :=
    fun j ↦ memLp_comp_law_eq S.measurable_ζ (hζ_meas j) (hζ_law j) hf_meas
      (L.comp_memLp' (S.memLp_eHatDeriv u l))
  have hX_mean : ∀ j : Fin J₁,
      ∫ ω, L (S.eHatDeriv (ζBatch j ω) (pair2 u l)) ∂μ = L (S.eDerivSel (pair2 u l)) := fun j ↦ by
    rw [integral_comp_law_eq S.measurable_ζ (hζ_meas j) (hζ_law j) hf_meas,
      L.integral_comp_comm ((S.memLp_eHatDeriv u l).integrable one_le_two),
      S.unbiased_eHatDeriv u l hl]
  have hX_var : ∀ j : Fin J₁, ∫ ω, ‖L (S.eHatDeriv (ζBatch j ω) (pair2 u l)) -
      L (S.eDerivSel (pair2 u l))‖ ^ 2 ∂μ ≤ σ := fun j ↦ by
    rw [integral_comp_law_eq S.measurable_ζ (hζ_meas j) (hζ_law j)
      ((hf_meas.sub_const (L (S.eDerivSel (pair2 u l)))).norm.pow_const 2)]
    have hP_mean : ∫ ω, P (S.eHatDeriv (ζ ω) (pair2 u l)) ∂μ = P (S.eDerivSel (pair2 u l)) := by
      rw [P.integral_comp_comm ((S.memLp_eHatDeriv u l).integrable one_le_two),
        S.unbiased_eHatDeriv u l hl]
    simp_rw [show ∀ ω, ‖L (S.eHatDeriv (ζ ω) (pair2 u l)) - L (S.eDerivSel (pair2 u l))‖ ^ 2 =
      ‖P (S.eHatDeriv (ζ ω) (pair2 u l)) - P (S.eDerivSel (pair2 u l))‖ ^ 2 from fun ω ↦ by
        rw [← map_sub, hL_apply, norm_rowToVec, map_sub]]
    rwa [vecVar_def, hP_mean] at hvar
  simp_rw [show ∀ ω, ‖P (eBarDeriv S.eHatDeriv (fun j ↦ ζBatch j ω) (pair2 u l) -
      S.eDerivSel (pair2 u l))‖ ^ 2 =
      ‖(J₁ : ℝ)⁻¹ • ∑ j : Fin J₁, L (S.eHatDeriv (ζBatch j ω) (pair2 u l)) -
        L (S.eDerivSel (pair2 u l))‖ ^ 2 from fun ω ↦ by
    rw [← map_sum, ← map_smul, ← map_sub, hL_apply, norm_rowToVec, eBarDeriv_apply]]
  exact hilbert_minibatch_var_le hJ₁ hX_indep hX_lp hX_mean hX_var

/-- Mini-batch operator-norm mean-squared error bound for $\bar{E}'(u, \lambda)$. -/
theorem eBarDeriv_var_le (hJ₁ : 1 ≤ J₁) [IsProbabilityMeasure μ] (S : AssEstoch C E μ ζ)
    {ζBatch : Fin J₁ → Ω → Z} (hζ_meas : ∀ j : Fin J₁, Measurable (ζBatch j))
    (hζ_indep : iIndepFun ζBatch μ) (hζ_law : ∀ j : Fin J₁, μ.map (ζBatch j) = μ.map ζ)
    (u : Euc d) {l : Euc m} (hl : l ∈ C.Λ) :
    ∫ ω, ‖eBarDeriv S.eHatDeriv (fun j ↦ ζBatch j ω) (pair2 u l) -
        S.eDerivSel (pair2 u l)‖ ^ 2 ∂μ ≤ (S.sigmaE1 + S.sigmaE2) / J₁ := by
  let δ : Ω → EucSum d m →L[ℝ] Euc 1 :=
    fun ω ↦ eBarDeriv S.eHatDeriv (fun j ↦ ζBatch j ω) (pair2 u l) - S.eDerivSel (pair2 u l)
  have hdiff_lp : MemLp δ 2 μ :=
    (eBarDeriv_memLp S hζ_meas hζ_law u l).sub (memLp_const (S.eDerivSel (pair2 u l)))
  have h1_lp := (block₁CLM d m).comp_memLp' hdiff_lp
  have h2_lp := (block₂CLM d m).comp_memLp' hdiff_lp
  have h1_int : Integrable (fun ω ↦ ‖block₁ (δ ω)‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm h1_lp.aestronglyMeasurable).1 h1_lp
  have h2_int : Integrable (fun ω ↦ ‖block₂ (δ ω)‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm h2_lp.aestronglyMeasurable).1 h2_lp
  change ∫ ω, ‖δ ω‖ ^ 2 ∂μ ≤ _
  simp_rw [fun ω ↦ norm_block_sq_eq_of_dim_one (δ ω)]
  rw [integral_add h1_int h2_int]
  exact (add_le_add
    (clm_one_eBarDeriv_var_le hJ₁ S (block₁CLM d m) hζ_meas hζ_indep hζ_law u hl
      (S.var_eHatDeriv₁ u l hl))
    (clm_one_eBarDeriv_var_le hJ₁ S (block₂CLM d m) hζ_meas hζ_indep hζ_law u hl
      (S.var_eHatDeriv₂ u l hl))).trans_eq (add_div _ _ _).symm

/-- Second-moment bound on the transposed first-block mini-batch estimator
$\partial_1 \bar{E}(u, \lambda)^\top$. -/
theorem rowToVec_block₁_eBarDeriv_sq_le (hJ₁ : 1 ≤ J₁) [IsProbabilityMeasure μ]
    (S : AssEstoch C E μ ζ) {ζBatch : Fin J₁ → Ω → Z}
    (hζ_meas : ∀ j : Fin J₁, Measurable (ζBatch j)) (hζ_indep : iIndepFun ζBatch μ)
    (hζ_law : ∀ j : Fin J₁, μ.map (ζBatch j) = μ.map ζ) (u : Euc d) {l : Euc m} (hl : l ∈ C.Λ)
    {B_El : ℝ} (hB_El : ∀ w : Euc d, setSupNorm (E.DE₁ w l) ≤ B_El) :
    ∫ ω, ‖rowToVec (block₁ (eBarDeriv S.eHatDeriv (fun j ↦ ζBatch j ω) (pair2 u l)))‖ ^ 2 ∂μ ≤
      2 * S.sigmaE1 / J₁ + 2 * B_El ^ 2 := by
  let g : Ω → EucSum d m →L[ℝ] Euc 1 :=
    fun ω ↦ eBarDeriv S.eHatDeriv (fun j ↦ ζBatch j ω) (pair2 u l)
  let δ : Ω → EucSum d m →L[ℝ] Euc 1 := fun ω ↦ g ω - S.eDerivSel (pair2 u l)
  have hg_lp : MemLp g 2 μ := eBarDeriv_memLp S hζ_meas hζ_law u l
  have hy_lp := ((rowToVecCLM d).comp (block₁CLM d m)).comp_memLp' hg_lp
  have h1_lp := (block₁CLM d m).comp_memLp' (hg_lp.sub (memLp_const (S.eDerivSel (pair2 u l))))
  have hy_int : Integrable (fun ω ↦ ‖rowToVec (block₁ (g ω))‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hy_lp.aestronglyMeasurable).1 hy_lp
  have h1_int : Integrable (fun ω ↦ ‖block₁ (δ ω)‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm h1_lp.aestronglyMeasurable).1 h1_lp
  have hsel_le : ‖block₁ (S.eDerivSel (pair2 u l))‖ ≤ B_El :=
    (norm_le_setSupNorm (E.isBounded_DE₁ u l)
      (mem_image_of_mem block₁ (S.eDerivSel_mem u l (C.subset_O hl)))).trans (hB_El u)
  have hpt : ∀ ω, ‖rowToVec (block₁ (g ω))‖ ^ 2 ≤ 2 * ‖block₁ (δ ω)‖ ^ 2 + 2 * B_El ^ 2 :=
    fun ω ↦ by
      rw [norm_rowToVec]; refine sq_le_two_sum (norm_nonneg _) ?_
      have hsub : block₁ (g ω) = block₁ (δ ω) + block₁ (S.eDerivSel (pair2 u l)) := by
        change (block₁CLM d m) (g ω) =
          (block₁CLM d m) (δ ω) + (block₁CLM d m) (S.eDerivSel (pair2 u l))
        rw [← map_add]; dsimp only [δ]; rw [sub_add_cancel]
      rw [hsub]; exact (norm_add_le _ _).trans (add_le_add le_rfl hsel_le)
  calc ∫ ω, ‖rowToVec (block₁ (g ω))‖ ^ 2 ∂μ
      ≤ ∫ ω, (2 * ‖block₁ (δ ω)‖ ^ 2 + 2 * B_El ^ 2) ∂μ :=
          integral_mono hy_int ((h1_int.const_mul 2).add (integrable_const _)) hpt
    _ = 2 * (∫ ω, ‖block₁ (δ ω)‖ ^ 2 ∂μ) + 2 * B_El ^ 2 := by
          change ∫ ω, (fun x ↦ 2 * ‖block₁ (δ x)‖ ^ 2) ω + 2 * B_El ^ 2 ∂μ = _
          rw [integral_add (h1_int.const_mul 2) (integrable_const _), integral_const_mul,
            integral_const, probReal_univ, one_smul]
    _ ≤ 2 * (S.sigmaE1 / J₁) + 2 * B_El ^ 2 := add_le_add (mul_le_mul_of_nonneg_left
          (clm_one_eBarDeriv_var_le hJ₁ S (block₁CLM d m) hζ_meas hζ_indep hζ_law u hl
            (S.var_eHatDeriv₁ u l hl)) zero_le_two) le_rfl
    _ = 2 * S.sigmaE1 / J₁ + 2 * B_El ^ 2 := by ring

end UpperMiniBatch

private lemma integrable_and_integral_le_of_indep {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → α} {Y : Ω → β} (hX : Measurable X) (hY : Measurable Y)
    (hind : IndepFun X Y μ) {f : α × β → ℝ} (hf : Measurable f) (hf0 : ∀ p, 0 ≤ f p)
    {K : ℝ} (hK0 : 0 ≤ K)
    (hslice : ∀ x : α, Integrable (fun ω ↦ f (x, Y ω)) μ ∧ ∫ ω, f (x, Y ω) ∂μ ≤ K) :
    Integrable (fun ω ↦ f (X ω, Y ω)) μ ∧ ∫ ω, f (X ω, Y ω) ∂μ ≤ K := by
  have hprod := hind.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable
  have hlint : ∫⁻ ω, ENNReal.ofReal (f (X ω, Y ω)) ∂μ ≤ ENNReal.ofReal K := by
    have hmap := lintegral_map (μ := μ) (ENNReal.continuous_ofReal.measurable.comp hf)
      (hX.prodMk hY)
    simp only [Function.comp_apply] at hmap
    rw [← hmap, hprod, lintegral_prod (fun p ↦ ENNReal.ofReal (f p))
      (ENNReal.continuous_ofReal.measurable.comp hf).aemeasurable]
    have hinner : ∀ x : α, ∫⁻ y, ENNReal.ofReal (f (x, y)) ∂(μ.map Y) ≤ ENNReal.ofReal K :=
      fun x ↦ by
        have hm : Measurable (fun y : β ↦ ENNReal.ofReal (f (x, y))) :=
          ENNReal.continuous_ofReal.measurable.comp
            (hf.comp (measurable_const.prodMk measurable_id))
        rw [lintegral_map hm hY,
          ← ofReal_integral_eq_lintegral_ofReal (hslice x).1 (ae_of_all μ fun ω ↦ hf0 (x, Y ω))]
        exact ENNReal.ofReal_le_ofReal (hslice x).2
    refine (lintegral_mono hinner).trans_eq ?_
    rw [lintegral_const, Measure.map_apply hX MeasurableSet.univ, Set.preimage_univ, measure_univ,
      mul_one]
  have hint : Integrable (fun ω ↦ f (X ω, Y ω)) μ := by
    refine ⟨(hf.comp (hX.prodMk hY)).aestronglyMeasurable, ?_⟩
    change ∫⁻ ω, ‖f (X ω, Y ω)‖ₑ ∂μ < ⊤
    simp_rw [fun ω ↦ (Real.eNorm_eq_ofReal_abs (f (X ω, Y ω))).trans
      (congrArg ENNReal.ofReal (abs_of_nonneg (hf0 (X ω, Y ω))))]
    exact hlint.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint, (ENNReal.ofReal_le_ofReal_iff hK0).mp ?_⟩
  rwa [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all μ fun ω ↦ hf0 (X ω, Y ω))]

private lemma measurable_nsidOutput_rv {D : Real.OMinimalStructure} {d m rT rG J₂ : ℕ}
    {C : AssContlip D d m rT rG} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ξ : Ω → Ξ} (V : AssVariance C μ ξ) (l : Euc m) (η : ℕ → ℝ)
    {w y : Ω → Euc d} (hw : Measurable w) (hy : Measurable y)
    {ξ₁ : Fin J₂ → Ω → Ξ} (hξ₁ : ∀ j : Fin J₂, Measurable (ξ₁ j))
    {ξ₂ : ℕ → Ω → Ξ} (hξ₂ : ∀ i : ℕ, Measurable (ξ₂ i)) (k : ℕ) :
    Measurable (fun ω ↦ nsidOutput C V.tHat V.tHatDeriv l (w ω) (y ω) η
      (fun j ↦ ξ₁ j ω) (fun i ↦ ξ₂ i ω) k) := by
  let uBar : Ω → Euc d := fun ω ↦ tBar V.tHat (fun j ↦ ξ₁ j ω) (pair2 (w ω) l)
  have huBar : Measurable uBar := (Finset.measurable_sum Finset.univ fun j _ ↦
    V.measurable_tHat.comp ((hξ₁ j).prodMk (hw.prodMk (measurable_const (a := l))))).const_smul
      (J₂ : ℝ)⁻¹
  have ht2 := continuous_block₂.measurable.comp ((Finset.measurable_sum Finset.univ fun j _ ↦
    V.measurable_tHatDeriv.comp ((hξ₁ j).prodMk (hw.prodMk (measurable_const (a := l))))).const_smul
      (J₂ : ℝ)⁻¹)
  have hgSel : Measurable (fun ω ↦ C.gDerivSel (pair2 (uBar ω) l)) :=
    C.measurable_gDerivSel.comp (huBar.prodMk (measurable_const (a := l)))
  have hdPhi₂ : Measurable (fun ω ↦ dPhi₂Bar C V.tHat V.tHatDeriv (fun j ↦ ξ₁ j ω) (w ω) l) :=
    ((ContinuousLinearMap.compL ℝ (Euc m) (Euc d) (Euc d)).continuous₂.measurable.comp
      ((continuous_block₁.measurable.comp hgSel).prodMk ht2)).add
      (continuous_block₂.measurable.comp hgSel)
  let v : ℕ → Ω → Euc d :=
    fun i ω ↦ lsSolverIterate C V.tHatDeriv l (w ω) (uBar ω) (y ω) η (fun n ↦ ξ₂ n ω) i
  have hvk : ∀ i : ℕ, Measurable (v i) := fun i ↦ by
    induction i with
    | zero =>
      rw [show v 0 = fun _ ↦ (0 : Euc d) by ext ω; simp [v, lsSolverIterate_def]]
      exact measurable_const
    | succ i ih =>
      have htHat := ContinuousLinearMap.adjoint.continuous.measurable.comp
        (continuous_block₁.measurable.comp
          (V.measurable_tHatDeriv.comp ((hξ₂ i).prodMk (hw.prodMk (measurable_const (a := l))))))
      have hop := (ContinuousLinearMap.compL ℝ (Euc d) (Euc d) (Euc d)).continuous₂.measurable.comp
        (htHat.prodMk (ContinuousLinearMap.adjoint.continuous.measurable.comp
          (continuous_block₁.measurable.comp hgSel)))
      have happ := (ContinuousLinearMap.id ℝ (Euc d →L[ℝ] Euc d)).continuous₂.measurable.comp
        (hop.prodMk ih)
      rw [show v (i + 1) = fun ω ↦ (1 - η i) • v i ω + η i •
          (((block₁ (V.tHatDeriv (ξ₂ i ω) (pair2 (w ω) l))).adjoint.comp
            (block₁ (C.gDerivSel (pair2 (uBar ω) l))).adjoint) (v i ω) + y ω) by
        ext ω; simp only [v, lsSolverIterate_def, stochFixedPointIterate_succ]]
      exact (ih.const_smul (1 - η i)).add ((happ.add hy).const_smul (η i))
  simp_rw [nsidOutput_apply]
  exact (ContinuousLinearMap.id ℝ (Euc d →L[ℝ] Euc m)).continuous₂.measurable.comp
    ((ContinuousLinearMap.adjoint.continuous.measurable.comp hdPhi₂).prodMk (hvk k))

/-! ### Deterministic Pointwise Decomposition and NSID-Bilevel Convergence Rates -/

private lemma excess_vecToRow_add_block₂_le {d m : ℕ} {S : Set (Euc m →L[ℝ] Euc d)}
    (hSne : S.Nonempty) (r : Euc m) (eBar : EucSum d m →L[ℝ] Euc 1) :
    excess ({vecToRow r + block₂ eBar} : Set (Euc m →L[ℝ] Euc 1)) (affineSetMap {eBar} S) ≤
      excess ({r} : Set (Euc m))
        ((fun X : Euc m →L[ℝ] Euc d ↦ X.adjoint (rowToVec (block₁ eBar))) '' S) := by
  rw [excess_singleton_left, excess_singleton_left]
  refine (Metric.le_infDist (hSne.image _)).mpr ?_; rintro _ ⟨X, hX, rfl⟩
  have hmem : (block₁ eBar).comp X + block₂ eBar ∈ affineSetMap {eBar} S := ⟨eBar, rfl, X, hX, rfl⟩
  refine (Metric.infDist_le_dist_of_mem hmem).trans_eq ?_
  rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub, ← vecToRow_adjoint_rowToVec,
    ← vecToRow_sub, norm_vecToRow]

private lemma bilevel_pointwise_excess_sq_le {D : Real.OMinimalStructure} {d m rT rG rE : ℕ}
    {C : AssContlip D d m rT rG} {E : AssElipGradsel D d m rE C.openLambda}
    {l : Euc m} (hlO : l ∈ C.openLambda) {C_El : ℝ}
    (hlipE : ∀ u : Euc d,
      excess (E.DE u l) (E.DE (C.fixedPointSol l) l) ≤ C_El * ‖u - C.fixedPointSol l‖)
    (u : Euc d) (r : Euc m) (eBar eSel : EucSum d m →L[ℝ] Euc 1) (heSel : eSel ∈ E.DE u l) :
    let wStar := C.fixedPointSol l
    let B_Phi2 := setSupNorm (C.DPhi₂ wStar l)
    let κ := (1 - C.q)⁻¹
    excess ({vecToRow r + block₂ eBar} : Set (Euc m →L[ℝ] Euc 1)) (compBilevelImpDeriv C E l) ^ 2 ≤
      3 * excess ({r} : Set (Euc m))
          ((fun X : Euc m →L[ℝ] Euc d ↦ X.adjoint (rowToVec (block₁ eBar))) ''
            C.impConservativeDeriv l) ^ 2 +
        3 * (1 + κ * B_Phi2) ^ 2 * ‖eBar - eSel‖ ^ 2 +
        3 * (1 + κ * B_Phi2) ^ 2 * C_El ^ 2 * ‖u - wStar‖ ^ 2 := by
  dsimp only
  set wStar : Euc d := C.fixedPointSol l; set B_Phi2 : ℝ := setSupNorm (C.DPhi₂ wStar l)
  set κ : ℝ := (1 - C.q)⁻¹
  have hX_ne : (C.impConservativeDeriv l).Nonempty := by
    obtain ⟨M, hM⟩ := C.nonempty_DPhi wStar hlO
    exact ⟨(linv (1 - block₁ M)).comp (block₂ M), M, hM, rfl⟩
  have hX_bd : Bornology.IsBounded (C.impConservativeDeriv l) :=
    (C.isBounded_fixConservativeDeriv l).subset
      (C.impConservativeDeriv_subset_fixConservativeDeriv hlO)
  have htri1 : excess ({vecToRow r + block₂ eBar} : Set (Euc m →L[ℝ] Euc 1))
      (compBilevelImpDeriv C E l) ≤
      excess ({vecToRow r + block₂ eBar} : Set (Euc m →L[ℝ] Euc 1))
        (affineSetMap {eBar} (C.impConservativeDeriv l)) +
      excess (affineSetMap {eBar} (C.impConservativeDeriv l)) (compBilevelImpDeriv C E l) := by
    rw [compBilevelImpDeriv_def]
    exact excess_triangle Bornology.isBounded_singleton
      (nonempty_affineSetMap (singleton_nonempty eBar) hX_ne)
      (isBounded_affineSetMap Bornology.isBounded_singleton hX_bd)
  have hsupX : 1 + setSupNorm (C.impConservativeDeriv l) ≤ 1 + κ * B_Phi2 := by
    have h1 := (C.setSupNorm_impConservativeDeriv_le_fix hlO).trans
      (C.setSupNorm_fixConservativeDeriv_le hlO)
    have h2 : B_Phi2 / (1 - C.q) = κ * B_Phi2 := by dsimp only [κ]; rw [div_eq_mul_inv, mul_comm]
    linarith
  have heBar_DE : excess ({eBar} : Set (EucSum d m →L[ℝ] Euc 1)) (E.DE wStar l) ≤
      ‖eBar - eSel‖ + C_El * ‖u - wStar‖ := by
    have htri2 := excess_triangle (A := {eBar}) (B := {eSel}) (C := E.DE wStar l)
      Bornology.isBounded_singleton (singleton_nonempty eSel) Bornology.isBounded_singleton
    have h1 : excess ({eBar} : Set (EucSum d m →L[ℝ] Euc 1)) {eSel} = ‖eBar - eSel‖ := by
      rw [excess_singleton_singleton, dist_eq_norm]
    have h2 : excess ({eSel} : Set (EucSum d m →L[ℝ] Euc 1)) (E.DE wStar l) ≤
        C_El * ‖u - wStar‖ := by
      rw [excess_singleton_left]
      exact (infDist_le_excess (E.isBounded_DE u l) heSel).trans (hlipE u)
    exact htri2.trans (add_le_add h1.le h2)
  have hterm2 : excess (affineSetMap {eBar} (C.impConservativeDeriv l))
      (compBilevelImpDeriv C E l) ≤
      (1 + κ * B_Phi2) * ‖eBar - eSel‖ + (1 + κ * B_Phi2) * C_El * ‖u - wStar‖ := by
    rw [compBilevelImpDeriv_def]
    refine (excess_affineSetMap_right_le Bornology.isBounded_singleton
      (E.nonempty_DE wStar hlO) hX_bd).trans ?_
    have hκ0 : 0 ≤ κ := inv_nonneg.mpr (sub_pos.mpr C.q_lt_one).le
    exact (mul_le_mul hsupX heBar_DE (excess_nonneg _ _)
      (by positivity [setSupNorm_nonneg (C.DPhi₂ wStar l)])).trans_eq (by ring)
  exact (sq_le_three_sum (excess_nonneg _ _) (htri1.trans ((add_le_add
    (excess_vecToRow_add_block₂_le hX_ne r eBar) hterm2).trans_eq (add_assoc _ _ _).symm))
    ).trans_eq (by ring)

private lemma rate_step1_to_step2 {M₁ κ α K_ρ ρ_t : ℝ} {k J₁ J₂ t : ℕ}
    (hM₁0 : 0 ≤ M₁) (hκ_ge1 : 1 ≤ κ) (hρ0 : 0 ≤ ρ_t) (hρ_le : ρ_t ≤ K_ρ * κ ^ α / t) :
    M₁ * (κ ^ 5 / k + κ ^ 4 * ((J₂ : ℝ)⁻¹ + ρ_t) + κ ^ 2 / J₁) ≤
      (M₁ * max 1 K_ρ) * (κ ^ 2 / J₁ + κ ^ 5 * ((k : ℝ)⁻¹ + (J₂ : ℝ)⁻¹ + κ ^ α / t)) := by
  have hκ0 : 0 ≤ κ := zero_le_one.trans hκ_ge1
  have hκa0 : 0 ≤ κ ^ α := Real.rpow_nonneg hκ0 α
  let c : ℝ := max 1 K_ρ
  have h1 : (J₂ : ℝ)⁻¹ + ρ_t ≤ c * ((J₂ : ℝ)⁻¹ + κ ^ α / t) :=
    (add_le_add le_rfl (hρ_le.trans_eq (mul_div_assoc _ _ _))).trans ((add_le_add
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 K_ρ) (by positivity))
      (mul_le_mul_of_nonneg_right (le_max_right 1 K_ρ) (by positivity))).trans_eq (by ring))
  have hmid : κ ^ 4 * ((J₂ : ℝ)⁻¹ + ρ_t) ≤ c * (κ ^ 5 * ((J₂ : ℝ)⁻¹ + κ ^ α / t)) :=
    (mul_le_mul (pow_le_pow_right₀ hκ_ge1 (by omega)) h1 (by positivity)
      (pow_nonneg hκ0 5)).trans_eq (by ring)
  have hk_le : κ ^ 5 / k ≤ c * (κ ^ 5 * (k : ℝ)⁻¹) := by
    rw [div_eq_mul_inv]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 K_ρ) (by positivity)
  have hJ1_le : κ ^ 2 / J₁ ≤ c * (κ ^ 2 / J₁) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 K_ρ) (by positivity)
  exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hk_le hmid) hJ1_le) hM₁0).trans_eq
    (by ring)

private lemma rate_step2_to_step3 {M₂ κ α : ℝ} {t : ℕ}
    (hM₂0 : 0 ≤ M₂) (hκ_ge1 : 1 ≤ κ) (hα : 0 < α) :
    M₂ * (κ ^ 2 / t + κ ^ 5 * ((t : ℝ)⁻¹ + (t : ℝ)⁻¹ + κ ^ α / t)) ≤
      (4 * M₂) * (κ ^ (5 + α) / t) := by
  have hκ_pos : 0 < κ := zero_lt_one.trans_le hκ_ge1
  have hpow : ∀ n : ℕ, (n : ℝ) ≤ 5 + α → κ ^ n ≤ κ ^ (5 + α) := fun n hn ↦ by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hκ_ge1 hn
  have hpow2 := hpow 2 (by norm_num; linarith); have hpow5 := hpow 5 (by norm_num; linarith)
  have hpow5a : κ ^ (5 : ℕ) * κ ^ α = κ ^ (5 + α) := by
    rw [← Real.rpow_natCast κ 5, ← Real.rpow_add hκ_pos]; norm_num
  have hcol : κ ^ 2 / t + κ ^ 5 * ((t : ℝ)⁻¹ + (t : ℝ)⁻¹ + κ ^ α / t) ≤ 4 * (κ ^ (5 + α) / t) := by
    calc κ ^ 2 / t + κ ^ 5 * ((t : ℝ)⁻¹ + (t : ℝ)⁻¹ + κ ^ α / t)
        = κ ^ 2 * (t : ℝ)⁻¹ + κ ^ 5 * (t : ℝ)⁻¹ + κ ^ 5 * (t : ℝ)⁻¹ +
            (κ ^ 5 * κ ^ α) * (t : ℝ)⁻¹ := by simp only [div_eq_mul_inv]; ring
      _ ≤ κ ^ (5 + α) * (t : ℝ)⁻¹ + κ ^ (5 + α) * (t : ℝ)⁻¹ +
            κ ^ (5 + α) * (t : ℝ)⁻¹ + κ ^ (5 + α) * (t : ℝ)⁻¹ := by rw [hpow5a]; gcongr
      _ = 4 * (κ ^ (5 + α) / t) := by simp only [div_eq_mul_inv]; ring
  exact (mul_le_mul_of_nonneg_left hcol hM₂0).trans_eq (by ring)

/-- Convergence rates of `nsidBilevelOutput` toward $D_f^{\mathrm{imp}}(\lambda)$ under
`AssContlip`, `AssVariance`, `AssElipGradsel`, `AssElip`, and `AssEstoch` with
$\kappa = (1 - q)^{-1}$, $\beta = 2 / (1 - q^2)$,
$\gamma = 2(1 + 2\sigma'_1/(1 - q)^2)/(1 - q^2)$, and $\eta_j = \beta / (\gamma + j)$:
1. General inner MSE sequence $\rho_\lambda(t) \to 0$: MSE bounded by
   $O(\kappa^5 / k + \kappa^4 (J_2^{-1} + \rho_\lambda(t)) + \kappa^2 / J_1)$.
2. Polynomial inner rate $\rho_\lambda(t) \le K_\rho \kappa^\alpha t^{-1}$ ($\alpha > 0$): MSE
   bounded by $O(\kappa^2 J_1^{-1} + \kappa^5 (k^{-1} + J_2^{-1} + \kappa^\alpha t^{-1}))$.
3. Diagonal budget $k = J_1 = J_2 = t$: MSE bounded by $O(\kappa^{5+\alpha} t^{-1})$. -/
theorem nsid_bilevel_rate {D : Real.OMinimalStructure} {d m rT rG rE : ℕ}
    {C : AssContlip D d m rT rG} {E : AssElipGradsel D d m rE C.openLambda} (hElip : AssElip C E)
    {Ω Ξ Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Z]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Ω → Ξ} {ζ : Ω → Z}
    (V : AssVariance C μ ξ) (S : AssEstoch C E μ ζ) {l : Euc m} (hl : l ∈ C.Λ)
    {rho : ℕ → ℝ} (hrho_nonneg : ∀ t : ℕ, 0 ≤ rho t) (hrho_tendsto : Tendsto rho atTop (𝓝 0))
    (wSeq : ℕ → Ω → Euc d) (hw_meas : ∀ t : ℕ, Measurable (wSeq t))
    (hw_memLp : ∀ t : ℕ, MemLp (wSeq t) 2 μ)
    (hw_mse : ∀ t : ℕ, ∫ ω, ‖wSeq t ω - C.fixedPointSol l‖ ^ 2 ∂μ ≤ rho t) :
    let κ : ℝ := (1 - C.q)⁻¹
    let β : ℝ := 2 / (1 - C.q ^ 2)
    let γ : ℝ := 2 * (1 + 2 * V.sigmaDeriv1 / (1 - C.q) ^ 2) / (1 - C.q ^ 2)
    let η : ℕ → ℝ := fun j ↦ β / (γ + j)
    (∃ M₁ ≥ 0, ∀ {k J₁ J₂ : ℕ} (t : ℕ), 1 ≤ k → 1 ≤ J₁ → 1 ≤ J₂ →
      ∀ (ζ₁ : Fin J₁ → Ω → Z) (ξ₁ : Fin J₂ → Ω → Ξ) (ξ₂ : ℕ → Ω → Ξ),
        (∀ j, Measurable (ζ₁ j)) → iIndepFun ζ₁ μ → (∀ j, μ.map (ζ₁ j) = μ.map ζ) →
        (∀ j, Measurable (ξ₁ j)) → iIndepFun ξ₁ μ → (∀ j, μ.map (ξ₁ j) = μ.map ξ) →
        (∀ i, Measurable (ξ₂ i)) → iIndepFun ξ₂ μ → (∀ i, μ.map (ξ₂ i) = μ.map ξ) →
        IndepFun (wSeq t) (fun ω j ↦ ζ₁ j ω) μ →
        IndepFun (fun ω ↦ (wSeq t ω, fun j ↦ ζ₁ j ω)) (fun ω j ↦ ξ₁ j ω) μ →
        IndepFun (fun ω ↦ (wSeq t ω, (fun j ↦ ζ₁ j ω), (fun j ↦ ξ₁ j ω))) (fun ω i ↦ ξ₂ i ω) μ →
        let hatGrad := fun ω ↦ nsidBilevelOutput C V.tHat V.tHatDeriv S.eHatDeriv l
          (wSeq t ω) η (fun j ↦ ζ₁ j ω) (fun j ↦ ξ₁ j ω) (fun i ↦ ξ₂ i ω) k
        Integrable (fun ω ↦ excess ({hatGrad ω} : Set (Euc m →L[ℝ] Euc 1))
          (compBilevelImpDeriv C E l) ^ 2) μ ∧
        ∫ ω, excess ({hatGrad ω} : Set (Euc m →L[ℝ] Euc 1)) (compBilevelImpDeriv C E l) ^ 2 ∂μ ≤
          M₁ * (κ ^ 5 / k + κ ^ 4 * ((J₂ : ℝ)⁻¹ + rho t) + κ ^ 2 / J₁)) ∧
    (∀ {α K_ρ : ℝ}, 0 < α → 0 ≤ K_ρ → (∀ t : ℕ, 1 ≤ t → rho t ≤ K_ρ * κ ^ α / t) →
      (∃ M₂ ≥ 0, ∀ {k J₁ J₂ t : ℕ}, 1 ≤ k → 1 ≤ J₁ → 1 ≤ J₂ → 1 ≤ t →
        ∀ (ζ₁ : Fin J₁ → Ω → Z) (ξ₁ : Fin J₂ → Ω → Ξ) (ξ₂ : ℕ → Ω → Ξ),
          (∀ j, Measurable (ζ₁ j)) → iIndepFun ζ₁ μ → (∀ j, μ.map (ζ₁ j) = μ.map ζ) →
          (∀ j, Measurable (ξ₁ j)) → iIndepFun ξ₁ μ → (∀ j, μ.map (ξ₁ j) = μ.map ξ) →
          (∀ i, Measurable (ξ₂ i)) → iIndepFun ξ₂ μ → (∀ i, μ.map (ξ₂ i) = μ.map ξ) →
          IndepFun (wSeq t) (fun ω j ↦ ζ₁ j ω) μ →
          IndepFun (fun ω ↦ (wSeq t ω, fun j ↦ ζ₁ j ω)) (fun ω j ↦ ξ₁ j ω) μ →
          IndepFun (fun ω ↦ (wSeq t ω, (fun j ↦ ζ₁ j ω), (fun j ↦ ξ₁ j ω))) (fun ω i ↦ ξ₂ i ω) μ →
          let hatGrad := fun ω ↦ nsidBilevelOutput C V.tHat V.tHatDeriv S.eHatDeriv l
            (wSeq t ω) η (fun j ↦ ζ₁ j ω) (fun j ↦ ξ₁ j ω) (fun i ↦ ξ₂ i ω) k
          Integrable (fun ω ↦ excess ({hatGrad ω} : Set (Euc m →L[ℝ] Euc 1))
            (compBilevelImpDeriv C E l) ^ 2) μ ∧
          ∫ ω, excess ({hatGrad ω} : Set (Euc m →L[ℝ] Euc 1)) (compBilevelImpDeriv C E l) ^ 2 ∂μ ≤
            M₂ * (κ ^ 2 / J₁ + κ ^ 5 * ((k : ℝ)⁻¹ + (J₂ : ℝ)⁻¹ + κ ^ α / t))) ∧
      (∃ M₃ ≥ 0, ∀ {t : ℕ}, 1 ≤ t →
        ∀ (ζ₁ : Fin t → Ω → Z) (ξ₁ : Fin t → Ω → Ξ) (ξ₂ : ℕ → Ω → Ξ),
          (∀ j, Measurable (ζ₁ j)) → iIndepFun ζ₁ μ → (∀ j, μ.map (ζ₁ j) = μ.map ζ) →
          (∀ j, Measurable (ξ₁ j)) → iIndepFun ξ₁ μ → (∀ j, μ.map (ξ₁ j) = μ.map ξ) →
          (∀ i, Measurable (ξ₂ i)) → iIndepFun ξ₂ μ → (∀ i, μ.map (ξ₂ i) = μ.map ξ) →
          IndepFun (wSeq t) (fun ω j ↦ ζ₁ j ω) μ →
          IndepFun (fun ω ↦ (wSeq t ω, fun j ↦ ζ₁ j ω)) (fun ω j ↦ ξ₁ j ω) μ →
          IndepFun (fun ω ↦ (wSeq t ω, (fun j ↦ ζ₁ j ω), (fun j ↦ ξ₁ j ω))) (fun ω i ↦ ξ₂ i ω) μ →
          let hatGrad := fun ω ↦ nsidBilevelOutput C V.tHat V.tHatDeriv S.eHatDeriv l
            (wSeq t ω) η (fun j ↦ ζ₁ j ω) (fun j ↦ ξ₁ j ω) (fun i ↦ ξ₂ i ω) t
          Integrable (fun ω ↦ excess ({hatGrad ω} : Set (Euc m →L[ℝ] Euc 1))
            (compBilevelImpDeriv C E l) ^ 2) μ ∧
          ∫ ω, excess ({hatGrad ω} : Set (Euc m →L[ℝ] Euc 1)) (compBilevelImpDeriv C E l) ^ 2 ∂μ ≤
            M₃ * (κ ^ (5 + α) / t))) := by
  dsimp only
  have hlO : l ∈ C.openLambda := C.subset_O hl
  set wStar : Euc d := C.fixedPointSol l
  set B_Phi2 : ℝ := setSupNorm (C.DPhi₂ wStar l)
  set κ : ℝ := (1 - C.q)⁻¹
  set η : ℕ → ℝ := fun j ↦ (2 / (1 - C.q ^ 2)) /
    (2 * (1 + 2 * V.sigmaDeriv1 / (1 - C.q) ^ 2) / (1 - C.q ^ 2) + j)
  have hκ_ge1 : 1 ≤ κ := (one_le_inv₀ (sub_pos.mpr C.q_lt_one)).mpr (by linarith [C.q_nonneg])
  have hκ0 : 0 ≤ κ := zero_le_one.trans hκ_ge1
  refine and_of_imp ?_ fun ⟨M₁, hM₁0, h1⟩ {α K_ρ} hα hK_ρ hrho_rate ↦ ?_
  · obtain ⟨B_El, _, hB_El⟩ := hElip l hl
    obtain ⟨R_El, _, hlipE⟩ := E.lipE_bound_at wStar hlO
    set C_El : ℝ := E.lipE + localJumpConstant E.eSeq E.eDerivSeq E.eMap (pair2 wStar l) / R_El
    obtain ⟨R₀, hR₀⟩ := hrho_tendsto.bddAbove_range
    obtain ⟨M_nsid, hM_nsid0, huni⟩ := nsidOutput_mse_uniform V hl (le_max_right R₀ 0)
    let bSq : ℝ := 2 * S.sigmaE1 + 2 * B_El ^ 2
    let b : ℝ := √bSq
    have hb_sq : b ^ 2 = bSq := Real.sq_sqrt (by have := S.sigmaE1_nonneg; positivity)
    let c_nsid : ℝ := 3 * M_nsid * b ^ 2
    let c_J1 : ℝ := 3 * (1 + B_Phi2) ^ 2 * (S.sigmaE1 + S.sigmaE2)
    let c_rho : ℝ := 3 * (1 + B_Phi2) ^ 2 * C_El ^ 2
    have hc_nsid0 : 0 ≤ c_nsid := by dsimp only [c_nsid]; positivity
    have hc_J10 : 0 ≤ c_J1 := by
      have := S.sigmaE1_nonneg; have := S.sigmaE2_nonneg; dsimp only [c_J1]; positivity
    have hc_rho0 : 0 ≤ c_rho := by dsimp only [c_rho]; positivity
    refine ⟨c_nsid + c_J1 + c_rho, by positivity,
      fun {k J₁ J₂} t hk hJ₁ hJ₂ ζ₁ ξ₁ ξ₂ hζ₁_meas hζ₁_indep hζ₁_law hξ₁_meas hξ₁_indep hξ₁_law
        hξ₂_meas hξ₂_indep hξ₂_law hind_w_ζ₁ hind_wζ₁_ξ₁ hind_wζ₁ξ₁_ξ₂ ↦ ?_⟩
    let Z₁ : Ω → Fin J₁ → Z := fun ω j ↦ ζ₁ j ω
    have hZ₁_meas : Measurable Z₁ := measurable_pi_iff.mpr hζ₁_meas
    let eBarFn : Euc d × (Fin J₁ → Z) → (EucSum d m →L[ℝ] Euc 1) :=
      fun p ↦ eBarDeriv S.eHatDeriv p.2 (pair2 p.1 l)
    have heBarFn_meas : Measurable eBarFn := (Finset.measurable_sum Finset.univ fun j _ ↦
      S.measurable_eHatDeriv.comp (((measurable_pi_apply j).comp measurable_snd).prodMk
        (measurable_fst.prodMk (measurable_const (a := l))))).const_smul (J₁ : ℝ)⁻¹
    let yFn : Euc d × (Fin J₁ → Z) → Euc d := fun p ↦ rowToVec (block₁ (eBarFn p))
    have hyFn_meas : Measurable yFn :=
      (rowToVecCLM d).continuous.measurable.comp (continuous_block₁.measurable.comp heBarFn_meas)
    let y : Ω → Euc d := fun ω ↦ yFn (wSeq t ω, Z₁ ω)
    have hy_meas : Measurable y := hyFn_meas.comp ((hw_meas t).prodMk hZ₁_meas)
    have hy_slice : ∀ u : Euc d,
        Integrable (fun ω ↦ ‖yFn (u, Z₁ ω)‖ ^ 2) μ ∧ ∫ ω, ‖yFn (u, Z₁ ω)‖ ^ 2 ∂μ ≤ b ^ 2 :=
      fun u ↦ by
        have hlp := ((rowToVecCLM d).comp (block₁CLM d m)).comp_memLp'
          (eBarDeriv_memLp S hζ₁_meas hζ₁_law u l)
        refine ⟨(memLp_two_iff_integrable_sq_norm hlp.aestronglyMeasurable).1 hlp,
          (rowToVec_block₁_eBarDeriv_sq_le hJ₁ S hζ₁_meas hζ₁_indep hζ₁_law u hl hB_El).trans ?_⟩
        rw [hb_sq]; dsimp only [bSq]
        exact add_le_add
          (div_le_self (mul_nonneg zero_le_two S.sigmaE1_nonneg) (Nat.one_le_cast.mpr hJ₁)) le_rfl
    obtain ⟨hy_sq_int, _⟩ := integrable_and_integral_le_of_indep (hw_meas t) hZ₁_meas hind_w_ζ₁
      (hyFn_meas.norm.pow_const 2) (fun _ ↦ sq_nonneg _) (sq_nonneg b) hy_slice
    have hy_lp : MemLp y 2 μ :=
      (memLp_two_iff_integrable_sq_norm hy_meas.aestronglyMeasurable).2 hy_sq_int
    have hy_cond : μ[fun ω ↦ ‖y ω‖ ^ 2 | MeasurableSpace.comap (wSeq t) inferInstance] ≤ᵐ[μ]
        fun _ ↦ b ^ 2 := by
      filter_upwards [TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
        (hw_meas t).comap_le (Measurable.of_comap_le le_rfl) hZ₁_meas hind_w_ζ₁.symm
        (f := fun p : Euc d × (Fin J₁ → Z) ↦ ‖yFn p‖ ^ 2)
        (hyFn_meas.norm.pow_const 2).stronglyMeasurable hy_sq_int] with ω hω
      have hmap_u : ∫ zBatch, ‖yFn (wSeq t ω, zBatch)‖ ^ 2 ∂(μ.map Z₁) =
          ∫ ω', ‖yFn (wSeq t ω, Z₁ ω')‖ ^ 2 ∂μ := integral_map hZ₁_meas.aemeasurable
        ((hyFn_meas.comp (measurable_const.prodMk measurable_id)).norm.pow_const 2
          |>.aestronglyMeasurable)
      rw [hω, hmap_u]; exact (hy_slice (wSeq t ω)).2
    obtain ⟨hr_int, hr_mse⟩ := huni (hrho_nonneg t)
      ((hR₀ (Set.mem_range_self t)).trans (le_max_left R₀ 0))
      (wSeq t) (hw_meas t) (hw_memLp t) (hw_mse t) y hy_meas hy_lp (Real.sqrt_nonneg bSq) hy_cond
      hk hJ₂ ξ₁ ξ₂ hξ₁_meas hξ₁_indep hξ₁_law hξ₂_meas hξ₂_indep hξ₂_law
      (hind_wζ₁_ξ₁.comp (measurable_fst.prodMk hyFn_meas) measurable_id)
      (hind_wζ₁ξ₁_ξ₂.comp (measurable_fst.prodMk
        ((hyFn_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
          (measurable_snd.comp measurable_snd))) measurable_id)
    let errFn : Euc d × (Fin J₁ → Z) → ℝ := fun p ↦ ‖eBarFn p - S.eDerivSel (pair2 p.1 l)‖ ^ 2
    have herrFn_meas : Measurable errFn := (heBarFn_meas.sub (S.measurable_eDerivSel.comp
      (measurable_fst.prodMk (measurable_const (a := l))))).norm.pow_const 2
    have herr_slice : ∀ u : Euc d, Integrable (fun ω ↦ errFn (u, Z₁ ω)) μ ∧
        ∫ ω, errFn (u, Z₁ ω) ∂μ ≤ (S.sigmaE1 + S.sigmaE2) / J₁ := fun u ↦ by
      have hdiff_lp :=
        (eBarDeriv_memLp S hζ₁_meas hζ₁_law u l).sub (memLp_const (S.eDerivSel (pair2 u l)))
      exact ⟨(memLp_two_iff_integrable_sq_norm hdiff_lp.aestronglyMeasurable).1 hdiff_lp,
        eBarDeriv_var_le hJ₁ S hζ₁_meas hζ₁_indep hζ₁_law u hl⟩
    obtain ⟨herr_int, herr_mse⟩ := integrable_and_integral_le_of_indep (hw_meas t) hZ₁_meas
      hind_w_ζ₁ herrFn_meas (fun _ ↦ sq_nonneg _)
      (div_nonneg (add_nonneg S.sigmaE1_nonneg S.sigmaE2_nonneg) (Nat.cast_nonneg J₁)) herr_slice
    have hΔ_lp := (hw_memLp t).sub (memLp_const wStar)
    have hΔ_int : Integrable (fun ω ↦ ‖wSeq t ω - wStar‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm hΔ_lp.aestronglyMeasurable).1 hΔ_lp
    let hatGrad : Ω → (Euc m →L[ℝ] Euc 1) := fun ω ↦ nsidBilevelOutput C V.tHat V.tHatDeriv
      S.eHatDeriv l (wSeq t ω) η (fun j ↦ ζ₁ j ω) (fun j ↦ ξ₁ j ω) (fun i ↦ ξ₂ i ω) k
    have hlhs_meas : Measurable (fun ω ↦
        excess ({hatGrad ω} : Set (Euc m →L[ℝ] Euc 1)) (compBilevelImpDeriv C E l) ^ 2) := by
      have hhat_meas : Measurable hatGrad := by
        dsimp only [hatGrad, nsidBilevelOutput_apply]
        refine Measurable.add (continuous_vecToRow.measurable.comp
          (measurable_nsidOutput_rv V l η (hw_meas t) hy_meas hξ₁_meas hξ₂_meas k)) ?_
        exact continuous_block₂.measurable.comp ((Finset.measurable_sum Finset.univ fun j _ ↦
          S.measurable_eHatDeriv.comp
            ((hζ₁_meas j).prodMk ((hw_meas t).prodMk (measurable_const (a := l))))).const_smul
            (J₁ : ℝ)⁻¹)
      have hcont : Continuous (fun A : Euc m →L[ℝ] Euc 1 ↦
          excess ({A} : Set (Euc m →L[ℝ] Euc 1)) (compBilevelImpDeriv C E l) ^ 2) := by
        simp_rw [excess_singleton_left]
        exact (Metric.continuous_infDist_pt (compBilevelImpDeriv C E l)).pow 2
      exact hcont.measurable.comp hhat_meas
    let f₁ : Ω → ℝ := fun ω ↦ 3 * excess
      ({nsidOutput C V.tHat V.tHatDeriv l (wSeq t ω) (y ω) η
          (fun j ↦ ξ₁ j ω) (fun i ↦ ξ₂ i ω) k} : Set (Euc m))
      ((fun X : Euc m →L[ℝ] Euc d ↦ X.adjoint (y ω)) '' C.impConservativeDeriv l) ^ 2
    let f₂ : Ω → ℝ := fun ω ↦ 3 * (1 + κ * B_Phi2) ^ 2 * errFn (wSeq t ω, Z₁ ω)
    let f₃ : Ω → ℝ := fun ω ↦ 3 * (1 + κ * B_Phi2) ^ 2 * C_El ^ 2 * ‖wSeq t ω - wStar‖ ^ 2
    have hf₁ : Integrable f₁ μ := hr_int.const_mul 3
    have hf₂ : Integrable f₂ μ := herr_int.const_mul _
    have hf₃ : Integrable f₃ μ := hΔ_int.const_mul _
    have hrhs_int : Integrable (f₁ + f₂ + f₃) μ := (hf₁.add hf₂).add hf₃
    have hpt : ∀ ω, excess ({hatGrad ω} : Set (Euc m →L[ℝ] Euc 1))
        (compBilevelImpDeriv C E l) ^ 2 ≤ (f₁ + f₂ + f₃) ω := fun ω ↦ by
      dsimp only [hatGrad, nsidBilevelOutput_apply, f₁, f₂, f₃]
      exact bilevel_pointwise_excess_sq_le hlO hlipE (wSeq t ω)
        (nsidOutput C V.tHat V.tHatDeriv l (wSeq t ω) (y ω) η (fun j ↦ ξ₁ j ω) (fun i ↦ ξ₂ i ω) k)
        (eBarFn (wSeq t ω, Z₁ ω)) (S.eDerivSel (pair2 (wSeq t ω) l))
        (S.eDerivSel_mem (wSeq t ω) l hlO)
    have hlhs_int : Integrable (fun ω ↦
        excess ({hatGrad ω} : Set (Euc m →L[ℝ] Euc 1)) (compBilevelImpDeriv C E l) ^ 2) μ :=
      hrhs_int.mono' hlhs_meas.aestronglyMeasurable
        (ae_of_all μ fun ω ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hpt ω))
    refine ⟨hlhs_int, ?_⟩
    have hint_le : ∫ ω, excess ({hatGrad ω} : Set (Euc m →L[ℝ] Euc 1))
        (compBilevelImpDeriv C E l) ^ 2 ∂μ ≤
        c_nsid * (κ ^ 5 / k + κ ^ 4 * ((J₂ : ℝ)⁻¹ + rho t)) +
          3 * (1 + κ * B_Phi2) ^ 2 * ((S.sigmaE1 + S.sigmaE2) / J₁) +
          3 * (1 + κ * B_Phi2) ^ 2 * C_El ^ 2 * rho t := by
      calc ∫ ω, excess ({hatGrad ω} : Set (Euc m →L[ℝ] Euc 1)) (compBilevelImpDeriv C E l) ^ 2 ∂μ
          ≤ ∫ ω, (f₁ + f₂ + f₃) ω ∂μ := integral_mono hlhs_int hrhs_int hpt
        _ = ∫ ω, f₁ ω ∂μ + ∫ ω, f₂ ω ∂μ + ∫ ω, f₃ ω ∂μ := by
              change ∫ ω, (f₁ + f₂) ω + f₃ ω ∂μ = _; rw [integral_add (hf₁.add hf₂) hf₃]
              change ∫ ω, f₁ ω + f₂ ω ∂μ + ∫ ω, f₃ ω ∂μ = _; rw [integral_add hf₁ hf₂]
        _ ≤ 3 * (M_nsid * b ^ 2 * (κ ^ 5 / k + κ ^ 4 * ((J₂ : ℝ)⁻¹ + rho t))) +
            3 * (1 + κ * B_Phi2) ^ 2 * ((S.sigmaE1 + S.sigmaE2) / J₁) +
            3 * (1 + κ * B_Phi2) ^ 2 * C_El ^ 2 * rho t := by
              dsimp only [f₁, f₂, f₃]
              rw [integral_const_mul, integral_const_mul, integral_const_mul]
              exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hr_mse (by norm_num))
                (mul_le_mul_of_nonneg_left herr_mse (by positivity)))
                (mul_le_mul_of_nonneg_left (hw_mse t) (by positivity))
        _ = _ := by dsimp only [c_nsid]; ring
    have h1BP := one_add_mul_sq_le hκ_ge1 (setSupNorm_nonneg (C.DPhi₂ wStar l))
    have ht2_le : 3 * (1 + κ * B_Phi2) ^ 2 * ((S.sigmaE1 + S.sigmaE2) / J₁) ≤
        c_J1 * (κ ^ 2 / J₁) := by
      have := S.sigmaE1_nonneg; have := S.sigmaE2_nonneg
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1BP (by norm_num))
        (by positivity)).trans_eq (by dsimp only [c_J1]; ring)
    have ht3_le : 3 * (1 + κ * B_Phi2) ^ 2 * C_El ^ 2 * rho t ≤
        c_rho * (κ ^ 4 * ((J₂ : ℝ)⁻¹ + rho t)) := by
      have hρ0 := hrho_nonneg t
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h1BP (by norm_num)) (sq_nonneg C_El)) hρ0).trans ?_
      rw [show 3 * ((1 + B_Phi2) ^ 2 * κ ^ 2) * C_El ^ 2 * rho t = c_rho * (κ ^ 2 * rho t) by
        dsimp only [c_rho]; ring]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hκ_ge1 (by omega)) hρ0).trans (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (inv_nonneg.mpr (Nat.cast_nonneg J₂))) (pow_nonneg hκ0 4))) hc_rho0
    exact hint_le.trans ((add_le_add (add_le_add le_rfl ht2_le) ht3_le).trans
      (weighted_three_sum_le hc_nsid0 hc_J10 hc_rho0 (by positivity)
        (by have := hrho_nonneg t; positivity) (by positivity)))
  · have hM₂0 : 0 ≤ M₁ * max 1 K_ρ := mul_nonneg hM₁0 (hK_ρ.trans (le_max_right 1 K_ρ))
    refine ⟨⟨M₁ * max 1 K_ρ, hM₂0,
      fun {k J₁ J₂ t} hk hJ₁ hJ₂ ht ζ₁ ξ₁ ξ₂ a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ d₁ d₂ d₃ ↦ ?_⟩,
      ⟨4 * (M₁ * max 1 K_ρ), by positivity,
        fun {t} ht ζ₁ ξ₁ ξ₂ a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ d₁ d₂ d₃ ↦ ?_⟩⟩
    · obtain ⟨hint, hbd⟩ := @h1 k J₁ J₂ t hk hJ₁ hJ₂ ζ₁ ξ₁ ξ₂ a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ d₁ d₂ d₃
      exact ⟨hint, hbd.trans (rate_step1_to_step2 hM₁0 hκ_ge1 (hrho_nonneg t) (hrho_rate t ht))⟩
    · obtain ⟨hint, hbd⟩ := @h1 t t t t ht ht ht ζ₁ ξ₁ ξ₂ a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ d₁ d₂ d₃
      exact ⟨hint, (hbd.trans (rate_step1_to_step2 hM₁0 hκ_ge1 (hrho_nonneg t)
        (hrho_rate t ht))).trans (rate_step2_to_step3 hM₂0 hκ_ge1 hα)⟩

end Papers.arxiv_2403_11687
