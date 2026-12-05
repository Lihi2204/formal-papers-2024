module

public import Papers.arxiv_2410_01749.Continuation
public import Papers.arxiv_2410_01749.LQVariational

/-!
# Backward Linear-Quadratic Stochastic Optimal Control (`arXiv:2410.01749`)

Formalization of Section 4.2 (`\label{sec:4.2}`, `\label{eq:4.17}`–`\label{eq:4.191}`) of
Zhipeng Niu,
Qingxin Meng, Xun Li, and Maoning Tang, *Fully Coupled Nonlinear FBS$\Delta$Es: Solvability and
LQ Control Insights* (`arXiv:2410.01749`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_01749.IsBackwardLQCoeff`, `Papers.arxiv_2410_01749.IsBackwardLQAss`:
  coefficient regularity and Assumption 4.2 positivity/coercivity predicates.
* `Papers.arxiv_2410_01749.blqDriver`, `Papers.arxiv_2410_01749.blqState`,
  `Papers.arxiv_2410_01749.existsUnique_blqState`, `Papers.arxiv_2410_01749.blqCostOfPath`,
  `Papers.arxiv_2410_01749.blqCost`: linear $\mathrm{BS}\Delta\mathrm{E}$ state equation
  (`eq:4.14`) and quadratic cost functional (`eq:4.131`).
* `Papers.arxiv_2410_01749.IsBackwardLQHamiltonianTriple`,
  `Papers.arxiv_2410_01749.IsBackwardLQHamiltonianSolution`,
  `Papers.arxiv_2410_01749.blqOptimalControl`,
  `Papers.arxiv_2410_01749.existsUnique_blqHamiltonianSolution`,
  `Papers.arxiv_2410_01749.existsUnique_blqHamiltonianTriple`: Hamiltonian system (`eq:4.17`),
  feedback formula (`eq:4.18`), and unique solvability via scaled domination-monotonicity.
* `Papers.arxiv_2410_01749.blqCost_sub_eq`, `Papers.arxiv_2410_01749.blqOptimal_le_cost`,
  `Papers.arxiv_2410_01749.eq_blqOptimal_of_cost_le`,
  `Papers.arxiv_2410_01749.blq_solvable_unique`: variational cost comparison (`eq:4.19`–
  `eq:4.191`) and Theorem 4.2 (`thm:4.2`).

## Source correspondence & errata

`FBSDE2500801new.tex` (`arXiv:2410.01749`), Section 4.2
(`sec:4.2`, lines 1199–1328). Source discrepancies: None.
-/

public section

open MeasureTheory Filter ProbabilityTheory Matrix
open scoped ENNReal NNReal Topology InnerProductSpace BigOperators Matrix.Norms.Elementwise

namespace Papers.arxiv_2410_01749

local notation "Vec" n:max => EuclideanSpace ℝ (Fin n)

/-! ### 1. Coefficients, Assumption 4.2, Backward State (`eq:4.14`), and Cost (`eq:4.131`) -/

section StateAndCost

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N n m : ℕ}

section CoeffPredicates

variable (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω)
  (A B : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) (C : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ)
  (Q Lmat : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) (R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ)

/-- Adapted essential boundedness of all Problem (BLQ) matrix coefficients `(A, B, C, Q, L, R)`.
-/
def IsBackwardLQCoeff : Prop :=
  IsAdaptedEssBounded ℱ P A ∧ IsAdaptedEssBounded ℱ P B ∧ IsAdaptedEssBounded ℱ P C ∧
    IsAdaptedEssBounded ℱ P Q ∧ IsAdaptedEssBounded ℱ P Lmat ∧ IsAdaptedEssBounded ℱ P R

/-- Definitional equality for `IsBackwardLQCoeff`. -/
theorem isBackwardLQCoeff_def : IsBackwardLQCoeff ℱ P A B C Q Lmat R =
    (IsAdaptedEssBounded ℱ P A ∧ IsAdaptedEssBounded ℱ P B ∧ IsAdaptedEssBounded ℱ P C ∧
      IsAdaptedEssBounded ℱ P Q ∧ IsAdaptedEssBounded ℱ P Lmat ∧
      IsAdaptedEssBounded ℱ P R) := by rfl

/-- Characterization equivalence for `IsBackwardLQCoeff`. -/
@[simp, grind =] theorem isBackwardLQCoeff_iff :
    IsBackwardLQCoeff ℱ P A B C Q Lmat R ↔
      IsAdaptedEssBounded ℱ P A ∧ IsAdaptedEssBounded ℱ P B ∧ IsAdaptedEssBounded ℱ P C ∧
        IsAdaptedEssBounded ℱ P Q ∧ IsAdaptedEssBounded ℱ P Lmat ∧
        IsAdaptedEssBounded ℱ P R := by rfl

end CoeffPredicates

section CoeffProjections

variable {ℱ : Filtration (Fin N) mΩ} {P : Measure Ω}
  {A B Q Lmat : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
  {C : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ} {R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ}

/-- Projection extracting `IsAdaptedEssBounded ℱ P A` from `IsBackwardLQCoeff`. -/
theorem IsBackwardLQCoeff.hA (h : IsBackwardLQCoeff ℱ P A B C Q Lmat R) :
    IsAdaptedEssBounded ℱ P A := h.1

/-- Projection extracting `IsAdaptedEssBounded ℱ P B` from `IsBackwardLQCoeff`. -/
theorem IsBackwardLQCoeff.hB (h : IsBackwardLQCoeff ℱ P A B C Q Lmat R) :
    IsAdaptedEssBounded ℱ P B := h.2.1

/-- Projection extracting `IsAdaptedEssBounded ℱ P C` from `IsBackwardLQCoeff`. -/
theorem IsBackwardLQCoeff.hC (h : IsBackwardLQCoeff ℱ P A B C Q Lmat R) :
    IsAdaptedEssBounded ℱ P C := h.2.2.1

/-- Projection extracting `IsAdaptedEssBounded ℱ P Q` from `IsBackwardLQCoeff`. -/
theorem IsBackwardLQCoeff.hQ (h : IsBackwardLQCoeff ℱ P A B C Q Lmat R) :
    IsAdaptedEssBounded ℱ P Q := h.2.2.2.1

/-- Projection extracting `IsAdaptedEssBounded ℱ P Lmat` from `IsBackwardLQCoeff`. -/
theorem IsBackwardLQCoeff.hLmat (h : IsBackwardLQCoeff ℱ P A B C Q Lmat R) :
    IsAdaptedEssBounded ℱ P Lmat := h.2.2.2.2.1

/-- Projection extracting `IsAdaptedEssBounded ℱ P R` from `IsBackwardLQCoeff`. -/
theorem IsBackwardLQCoeff.hR (h : IsBackwardLQCoeff ℱ P A B C Q Lmat R) :
    IsAdaptedEssBounded ℱ P R := h.2.2.2.2.2

end CoeffProjections

/-- Assumption 4.2: `M ≻ 0`, `Q_k ⪰ 0`, `L_k ⪰ 0`, and `R_k - δ I_m ⪰ 0`
for some `δ > 0`. -/
def IsBackwardLQAss (_ℱ : Filtration (Fin N) mΩ) (P : Measure Ω)
    (M : Matrix (Fin n) (Fin n) ℝ) (Q Lmat : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ) : Prop :=
  M.PosDef ∧ (∀ k : Fin N, ∀ᵐ ω ∂P, (Q k ω).PosSemidef) ∧
    (∀ k : Fin N, ∀ᵐ ω ∂P, (Lmat k ω).PosSemidef) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ k : Fin N, ∀ᵐ ω ∂P,
      (R k ω - δ • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef

/-- Definitional equality for `IsBackwardLQAss`. -/
theorem isBackwardLQAss_def (_ℱ : Filtration (Fin N) mΩ) (P : Measure Ω)
    (M : Matrix (Fin n) (Fin n) ℝ) (Q Lmat : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ) :
    IsBackwardLQAss _ℱ P M Q Lmat R =
      (M.PosDef ∧ (∀ k : Fin N, ∀ᵐ ω ∂P, (Q k ω).PosSemidef) ∧
        (∀ k : Fin N, ∀ᵐ ω ∂P, (Lmat k ω).PosSemidef) ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ k : Fin N, ∀ᵐ ω ∂P,
          (R k ω - δ • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef) := by rfl

/-- Characterization equivalence for `IsBackwardLQAss`. -/
@[simp, grind =] theorem isBackwardLQAss_iff (_ℱ : Filtration (Fin N) mΩ) (P : Measure Ω)
    (M : Matrix (Fin n) (Fin n) ℝ) (Q Lmat : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ) :
    IsBackwardLQAss _ℱ P M Q Lmat R ↔
      M.PosDef ∧ (∀ k : Fin N, ∀ᵐ ω ∂P, (Q k ω).PosSemidef) ∧
        (∀ k : Fin N, ∀ᵐ ω ∂P, (Lmat k ω).PosSemidef) ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ k : Fin N, ∀ᵐ ω ∂P,
          (R k ω - δ • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef := by rfl

variable {ℱ : Filtration (Fin N) mΩ} {P : Measure Ω}

/-- Linear backward $\mathrm{BS}\Delta\mathrm{E}$ driver for (`eq:4.14`):
`A_k y' + B_k z' + C_k v_k + α_k`. -/
noncomputable def blqDriver (A B : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (C : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ) (α : AdaptedStepL2 ℱ P (Vec n))
    (v : AdmissibleControlL2 ℱ P m) (k : Fin N) (ω : Ω) (y' z' : Vec n) : Vec n :=
  euclMul (A k ω) y' + euclMul (B k ω) z' +
    euclMul (C k ω) ((v k : Lp (Vec m) 2 P) ω) + ((α k : Lp (Vec n) 2 P) ω)

/-- Definitional equality for `blqDriver`. -/
theorem blqDriver_def (A B : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (C : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ) (α : AdaptedStepL2 ℱ P (Vec n))
    (v : AdmissibleControlL2 ℱ P m) :
    blqDriver A B C α v = fun k ω y' z' ↦ euclMul (A k ω) y' + euclMul (B k ω) z' +
      euclMul (C k ω) ((v k : Lp (Vec m) 2 P) ω) + ((α k : Lp (Vec n) 2 P) ω) := by rfl

/-- Pointwise evaluation formula for `blqDriver`. -/
@[simp, grind =] theorem blqDriver_apply (A B : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (C : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ) (α : AdaptedStepL2 ℱ P (Vec n))
    (v : AdmissibleControlL2 ℱ P m) (k : Fin N) (ω : Ω) (y' z' : Vec n) :
    blqDriver A B C α v k ω y' z' = euclMul (A k ω) y' + euclMul (B k ω) z' +
      euclMul (C k ω) ((v k : Lp (Vec m) 2 P) ω) + ((α k : Lp (Vec n) 2 P) ω) := by rfl

private lemma aesm_euclMul_const {l d : ℕ} {j : Fin (N + 1)} {M : Ω → Matrix (Fin l) (Fin d) ℝ}
    (hM : AEStronglyMeasurable[shiftedFiltration ℱ j] M P) (x : Vec d) :
    AEStronglyMeasurable[shiftedFiltration ℱ j] (fun ω ↦ euclMul (M ω) x) P :=
  continuous_euclMul.comp_aestronglyMeasurable (hM.prodMk aestronglyMeasurable_const)

private lemma aesm_euclMul_slice {l d : ℕ} {j : Fin (N + 1)} {M : Ω → Matrix (Fin l) (Fin d) ℝ}
    (hM : AEStronglyMeasurable[shiftedFiltration ℱ j] M P) (u : SliceL2 ℱ P j (Vec d)) :
    AEStronglyMeasurable[shiftedFiltration ℱ j]
      (fun ω ↦ euclMul (M ω) ((u : Lp (Vec d) 2 P) ω)) P :=
  continuous_euclMul.comp_aestronglyMeasurable (hM.prodMk (lpMeas.aestronglyMeasurable u))

/-- `blqDriver A B C α v` satisfies `IsLipschitzBSDEDriver` for some `L > 0`. -/
theorem exists_isLipschitzBSDEDriver_blq {A B : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    {C : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ} (hA : IsAdaptedEssBounded ℱ P A)
    (hB : IsAdaptedEssBounded ℱ P B) (hC : IsAdaptedEssBounded ℱ P C)
    (α : AdaptedStepL2 ℱ P (Vec n)) (v : AdmissibleControlL2 ℱ P m) :
    ∃ L > 0, IsLipschitzBSDEDriver ℱ P (blqDriver A B C α v) L := by
  obtain ⟨CA, hCA, hbA⟩ := exists_ae_frobeniusNorm_le_of_adapted hA
  obtain ⟨CB, hCB, hbB⟩ := exists_ae_frobeniusNorm_le_of_adapted hB
  rw [isAdaptedEssBounded_iff] at hA hB
  let L : ℝ := CA + CB + 1; have hL : 0 < L := by positivity
  refine ⟨L, hL, (isLipschitzBSDEDriver_iff ℱ P _ L).mpr ⟨hL, ?_, ?_, ?_⟩⟩
  · intro k y' z'
    exact (((aesm_euclMul_const (hA k).1 y').add (aesm_euclMul_const (hB k).1 z')).add
      (aesm_euclMul_slice ((isAdaptedEssBounded_iff ℱ P C).mp hC k).1 (v k))).add
      (lpMeas.aestronglyMeasurable (α k))
  · intro k
    have hCv : MemLp (fun ω ↦ euclMul (C k ω) ((v k : Lp (Vec m) 2 P) ω)) 2 P :=
      (Lp.memLp (sliceL2_mulVec_adapted ℱ P hC k (v k) : Lp (Vec n) 2 P)).ae_eq
        (coeFn_sliceL2_mulVec_adapted ℱ P hC k (v k))
    exact (hCv.add (Lp.memLp (α k : Lp (Vec n) 2 P))).ae_eq
      (ae_of_all P fun _ ↦ by simp [blqDriver_apply])
  · intro k; filter_upwards [hbA k, hbB k] with ω hωA hωB y' y_bar' z' z_bar'
    have h1 := (norm_euclMul_le (A k ω) (y' - y_bar')).trans
      (mul_le_mul_of_nonneg_right (hωA.trans (by linarith [hCB] : CA ≤ L)) (norm_nonneg _))
    have h2 := (norm_euclMul_le (B k ω) (z' - z_bar')).trans
      (mul_le_mul_of_nonneg_right (hωB.trans (by linarith [hCA] : CB ≤ L)) (norm_nonneg _))
    rw [show blqDriver A B C α v k ω y' z' - blqDriver A B C α v k ω y_bar' z_bar' =
        euclMul (A k ω) (y' - y_bar') + euclMul (B k ω) (z' - z_bar') from by
        simp only [blqDriver_apply, euclMul_sub_right]; module]
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (mul_add L _ _).symm)

/-- Unique adapted $L^2$ state process solving the backward control equation (`eq:4.14`). -/
noncomputable def blqState [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
    (hw : IsMartingaleDiffSeq ℱ P w) {A B : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    {C : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ} (hA : IsAdaptedEssBounded ℱ P A)
    (hB : IsAdaptedEssBounded ℱ P B) (hC : IsAdaptedEssBounded ℱ P C)
    (α : AdaptedStepL2 ℱ P (Vec n)) (η : TerminalL2 ℱ P (Vec n))
    (v : AdmissibleControlL2 ℱ P m) : AdaptedPathL2 ℱ P (Vec n) :=
  bsdeSolution hw (Classical.choose_spec (exists_isLipschitzBSDEDriver_blq hA hB hC α v)).2 η

/-- `blqState` satisfies `IsBSDESolution` for `blqDriver A B C α v` and terminal `η`. -/
theorem blqState_isBSDESolution [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
    (hw : IsMartingaleDiffSeq ℱ P w) {A B : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    {C : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ} (hA : IsAdaptedEssBounded ℱ P A)
    (hB : IsAdaptedEssBounded ℱ P B) (hC : IsAdaptedEssBounded ℱ P C)
    (α : AdaptedStepL2 ℱ P (Vec n)) (η : TerminalL2 ℱ P (Vec n))
    (v : AdmissibleControlL2 ℱ P m) :
    IsBSDESolution ℱ P w (blqDriver A B C α v) η (blqState hw hA hB hC α η v) :=
  bsdeSolution_isBSDESolution hw _ η

/-- Any solution of the backward state equation (`eq:4.14`) coincides with `blqState`. -/
theorem eq_blqState_of_isBSDESolution [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
    (hw : IsMartingaleDiffSeq ℱ P w) {A B : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    {C : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ} (hA : IsAdaptedEssBounded ℱ P A)
    (hB : IsAdaptedEssBounded ℱ P B) (hC : IsAdaptedEssBounded ℱ P C)
    (α : AdaptedStepL2 ℱ P (Vec n)) (η : TerminalL2 ℱ P (Vec n))
    (v : AdmissibleControlL2 ℱ P m) {y : AdaptedPathL2 ℱ P (Vec n)}
    (hy : IsBSDESolution ℱ P w (blqDriver A B C α v) η y) :
    y = blqState hw hA hB hC α η v :=
  eq_bsdeSolution_of_isBSDESolution hw _ hy

/-- Existence and uniqueness of the backward state process solving (`eq:4.14`). -/
theorem existsUnique_blqState [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
    (hw : IsMartingaleDiffSeq ℱ P w) {A B : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    {C : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ} (hA : IsAdaptedEssBounded ℱ P A)
    (hB : IsAdaptedEssBounded ℱ P B) (hC : IsAdaptedEssBounded ℱ P C)
    (α : AdaptedStepL2 ℱ P (Vec n)) (η : TerminalL2 ℱ P (Vec n))
    (v : AdmissibleControlL2 ℱ P m) :
    ∃! y : AdaptedPathL2 ℱ P (Vec n), IsBSDESolution ℱ P w (blqDriver A B C α v) η y :=
  existsUnique_bsde_solution hw
    (Classical.choose_spec (exists_isLipschitzBSDEDriver_blq hA hB hC α v)).2 η

/-- Quadratic cost functional (`eq:4.131`) evaluated along an adapted path `y` and control `v`. -/
noncomputable def blqCostOfPath (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω)
    [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ} (hw : IsMartingaleDiffSeq ℱ P w)
    (M : Matrix (Fin n) (Fin n) ℝ) (Q Lmat : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ) (y : AdaptedPathL2 ℱ P (Vec n))
    (v : AdmissibleControlL2 ℱ P m) : ℝ :=
  (1 / 2 : ℝ) * (quadFormIntegral P (fun _ ↦ M) (y 0 : Lp (Vec n) 2 P) +
    ∑ k : Fin N, (quadFormIntegral P (Q k) (bsdeCondExp ℱ P y k : Lp (Vec n) 2 P) +
      quadFormIntegral P (Lmat k) (bsdeCondCov ℱ P hw y k : Lp (Vec n) 2 P) +
      quadFormIntegral P (R k) (v k : Lp (Vec m) 2 P)))

/-- Definitional equality for `blqCostOfPath`. -/
theorem blqCostOfPath_def [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
    (hw : IsMartingaleDiffSeq ℱ P w) (M : Matrix (Fin n) (Fin n) ℝ)
    (Q Lmat : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) (R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ)
    (y : AdaptedPathL2 ℱ P (Vec n)) (v : AdmissibleControlL2 ℱ P m) :
    blqCostOfPath ℱ P hw M Q Lmat R y v = (1 / 2 : ℝ) * (quadFormIntegral P (fun _ ↦ M)
        (y 0 : Lp (Vec n) 2 P) + ∑ k : Fin N, (quadFormIntegral P (Q k)
        (bsdeCondExp ℱ P y k : Lp (Vec n) 2 P) + quadFormIntegral P (Lmat k)
        (bsdeCondCov ℱ P hw y k : Lp (Vec n) 2 P) + quadFormIntegral P (R k)
        (v k : Lp (Vec m) 2 P))) := by rfl

/-- Problem (BLQ) quadratic cost functional $J(N; \eta, v(\cdot))$ (`eq:4.131`). -/
noncomputable def blqCost [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
    (hw : IsMartingaleDiffSeq ℱ P w) {A B : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    {C : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ} (hA : IsAdaptedEssBounded ℱ P A)
    (hB : IsAdaptedEssBounded ℱ P B) (hC : IsAdaptedEssBounded ℱ P C)
    (α : AdaptedStepL2 ℱ P (Vec n)) (η : TerminalL2 ℱ P (Vec n))
    (M : Matrix (Fin n) (Fin n) ℝ) (Q Lmat : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ) (v : AdmissibleControlL2 ℱ P m) : ℝ :=
  blqCostOfPath ℱ P hw M Q Lmat R (blqState hw hA hB hC α η v) v

/-- Definitional equality for `blqCost`. -/
theorem blqCost_def [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
    (hw : IsMartingaleDiffSeq ℱ P w) {A B : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    {C : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ} (hA : IsAdaptedEssBounded ℱ P A)
    (hB : IsAdaptedEssBounded ℱ P B) (hC : IsAdaptedEssBounded ℱ P C)
    (α : AdaptedStepL2 ℱ P (Vec n)) (η : TerminalL2 ℱ P (Vec n))
    (M : Matrix (Fin n) (Fin n) ℝ) (Q Lmat : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ) (v : AdmissibleControlL2 ℱ P m) :
    blqCost hw hA hB hC α η M Q Lmat R v =
      blqCostOfPath ℱ P hw M Q Lmat R (blqState hw hA hB hC α η v) v := by rfl

end StateAndCost

/-! ### 2. Hamiltonian System (`eq:4.17`) and FBS$\Delta$E Reduction (`thm:4.2`) -/

section HamiltonianReduction

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N n m : ℕ}

section HamiltonianDefs

variable (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω) (w : Fin N → Ω → ℝ)
  (A B : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) (C : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ)
  (α : AdaptedStepL2 ℱ P (Vec n)) (η : TerminalL2 ℱ P (Vec n))
  (M : Matrix (Fin n) (Fin n) ℝ) (Q Lmat : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
  (R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ) (x_bar y_bar : AdaptedPathL2 ℱ P (Vec n))

/-- Stochastic Hamiltonian system (`eq:4.17`) for Problem (BLQ). -/
def IsBackwardLQHamiltonianTriple (v_bar : AdmissibleControlL2 ℱ P m) : Prop :=
  (∀ k : Fin N, ((x_bar k.succ : Lp (Vec n) 2 P) : Ω → _) =ᵐ[P] fun ω ↦
    (euclMul (A k ω)ᵀ ((x_bar k.castSucc : Lp (Vec n) 2 P) ω) - euclMul (Q k ω)
      (P[((y_bar k.succ : Lp (Vec n) 2 P) : Ω → _) | shiftedFiltration ℱ k.castSucc] ω)) +
    w k ω • (euclMul (B k ω)ᵀ ((x_bar k.castSucc : Lp (Vec n) 2 P) ω) - euclMul (Lmat k ω)
      (P[fun ω' ↦ w k ω' • (y_bar k.succ : Lp (Vec n) 2 P) ω' |
        shiftedFiltration ℱ k.castSucc] ω))) ∧
  (∀ k : Fin N, ((y_bar k.castSucc : Lp (Vec n) 2 P) : Ω → _) =ᵐ[P] fun ω ↦
    blqDriver A B C α v_bar k ω
      (P[((y_bar k.succ : Lp (Vec n) 2 P) : Ω → _) | shiftedFiltration ℱ k.castSucc] ω)
      (P[fun ω' ↦ w k ω' • (y_bar k.succ : Lp (Vec n) 2 P) ω' |
        shiftedFiltration ℱ k.castSucc] ω)) ∧
  (((x_bar 0 : Lp (Vec n) 2 P) : Ω → _) =ᵐ[P]
    fun ω ↦ -euclMul M ((y_bar 0 : Lp (Vec n) 2 P) ω)) ∧
  (((y_bar (Fin.last N) : Lp (Vec n) 2 P) : Ω → _) =ᵐ[P] ((η : Lp (Vec n) 2 P) : Ω → _)) ∧
  (∀ k : Fin N, (fun ω ↦ euclMul (C k ω)ᵀ ((x_bar k.castSucc : Lp (Vec n) 2 P) ω) -
    euclMul (R k ω) ((v_bar k : Lp (Vec m) 2 P) ω)) =ᵐ[P] 0)

/-- Characterization equivalence for `IsBackwardLQHamiltonianTriple`. -/
@[simp, grind =] theorem isBackwardLQHamiltonianTriple_iff
    (v_bar : AdmissibleControlL2 ℱ P m) :
    IsBackwardLQHamiltonianTriple ℱ P w A B C α η M Q Lmat R x_bar y_bar v_bar ↔
      (∀ k : Fin N, ((x_bar k.succ : Lp (Vec n) 2 P) : Ω → _) =ᵐ[P] fun ω ↦
        (euclMul (A k ω)ᵀ ((x_bar k.castSucc : Lp (Vec n) 2 P) ω) - euclMul (Q k ω)
          (P[((y_bar k.succ : Lp (Vec n) 2 P) : Ω → _) | shiftedFiltration ℱ k.castSucc] ω)) +
        w k ω • (euclMul (B k ω)ᵀ ((x_bar k.castSucc : Lp (Vec n) 2 P) ω) - euclMul (Lmat k ω)
          (P[fun ω' ↦ w k ω' • (y_bar k.succ : Lp (Vec n) 2 P) ω' |
            shiftedFiltration ℱ k.castSucc] ω))) ∧
      (∀ k : Fin N, ((y_bar k.castSucc : Lp (Vec n) 2 P) : Ω → _) =ᵐ[P] fun ω ↦
        blqDriver A B C α v_bar k ω
          (P[((y_bar k.succ : Lp (Vec n) 2 P) : Ω → _) | shiftedFiltration ℱ k.castSucc] ω)
          (P[fun ω' ↦ w k ω' • (y_bar k.succ : Lp (Vec n) 2 P) ω' |
            shiftedFiltration ℱ k.castSucc] ω)) ∧
      (((x_bar 0 : Lp (Vec n) 2 P) : Ω → _) =ᵐ[P]
        fun ω ↦ -euclMul M ((y_bar 0 : Lp (Vec n) 2 P) ω)) ∧
      (((y_bar (Fin.last N) : Lp (Vec n) 2 P) : Ω → _) =ᵐ[P]
        ((η : Lp (Vec n) 2 P) : Ω → _)) ∧
      (∀ k : Fin N, (fun ω ↦ euclMul (C k ω)ᵀ ((x_bar k.castSucc : Lp (Vec n) 2 P) ω) -
        euclMul (R k ω) ((v_bar k : Lp (Vec m) 2 P) ω)) =ᵐ[P] 0) := by rfl

/-- Solution predicate for the Problem (BLQ) Hamiltonian system (`eq:4.17`). -/
def IsBackwardLQHamiltonianSolution : Prop :=
  ∃ v_bar : AdmissibleControlL2 ℱ P m,
    IsBackwardLQHamiltonianTriple ℱ P w A B C α η M Q Lmat R x_bar y_bar v_bar

/-- Characterization equivalence for `IsBackwardLQHamiltonianSolution`. -/
@[simp, grind =] theorem isBackwardLQHamiltonianSolution_iff :
    IsBackwardLQHamiltonianSolution ℱ P w A B C α η M Q Lmat R x_bar y_bar ↔
      ∃ v_bar : AdmissibleControlL2 ℱ P m,
        IsBackwardLQHamiltonianTriple ℱ P w A B C α η M Q Lmat R x_bar y_bar v_bar := by rfl

end HamiltonianDefs

variable {ℱ : Filtration (Fin N) mΩ} {P : Measure Ω}

/-- Reduced FBS$\Delta$E initial map $\Lambda(y) = -M y$ for (`eq:4.17`). -/
noncomputable def blqFBSDELambda (M : Matrix (Fin n) (Fin n) ℝ) (y : Vec n) : Vec n :=
  -euclMul M y

/-- Pointwise evaluation of `blqFBSDELambda`. -/
@[simp, grind =] theorem blqFBSDELambda_apply (M : Matrix (Fin n) (Fin n) ℝ) (y : Vec n) :
    blqFBSDELambda M y = -euclMul M y := by rfl

/-- Reduced FBS$\Delta$E terminal map $\Phi(\omega, x) = \eta(\omega)$ for (`eq:4.17`). -/
noncomputable def blqFBSDEPhi (η : TerminalL2 ℱ P (Vec n)) (ω : Ω) (_ : Vec n) : Vec n :=
  ((η : Lp (Vec n) 2 P) : Ω → Vec n) ω

/-- Pointwise evaluation of `blqFBSDEPhi`. -/
@[simp, grind =] theorem blqFBSDEPhi_apply (η : TerminalL2 ℱ P (Vec n)) (ω : Ω) (x : Vec n) :
    blqFBSDEPhi η ω x = ((η : Lp (Vec n) 2 P) : Ω → Vec n) ω := by rfl

/-- Reduced FBS$\Delta$E backward driver $f(k, x, y', z') = -(A_k y' + B_k z' +
C_k R_k^{-1} C_k^\top x + \alpha_k)$ for (`eq:4.17`). -/
noncomputable def blqFBSDEF (A B : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (C : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ) (R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ)
    (α : AdaptedStepL2 ℱ P (Vec n)) (k : Fin N) (ω : Ω) (x y' z' : Vec n) : Vec n :=
  -(euclMul (A k ω) y' + euclMul (B k ω) z' +
    euclMul (C k ω) (euclMul (R k ω)⁻¹ (euclMul (C k ω)ᵀ x)) + ((α k : Lp (Vec n) 2 P) ω))

/-- Pointwise evaluation of `blqFBSDEF`. -/
@[simp, grind =] theorem blqFBSDEF_apply (A B : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (C : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ) (R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ)
    (α : AdaptedStepL2 ℱ P (Vec n)) (k : Fin N) (ω : Ω) (x y' z' : Vec n) :
    blqFBSDEF A B C R α k ω x y' z' = -(euclMul (A k ω) y' + euclMul (B k ω) z' +
      euclMul (C k ω) (euclMul (R k ω)⁻¹ (euclMul (C k ω)ᵀ x)) +
      ((α k : Lp (Vec n) 2 P) ω)) := by rfl

/-- Reduced FBS$\Delta$E forward drift $b(k, x, y', z') = A_k^\top x - Q_k y'$. -/
noncomputable def blqFBSDEB (A Q : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (k : Fin N) (ω : Ω) (x y' _ : Vec n) : Vec n :=
  euclMul (A k ω)ᵀ x - euclMul (Q k ω) y'

/-- Pointwise evaluation of `blqFBSDEB`. -/
@[simp, grind =] theorem blqFBSDEB_apply (A Q : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (k : Fin N) (ω : Ω) (x y' z' : Vec n) :
    blqFBSDEB A Q k ω x y' z' = euclMul (A k ω)ᵀ x - euclMul (Q k ω) y' := by rfl

/-- Reduced FBS$\Delta$E forward diffusion $\sigma(k, x, y', z') = B_k^\top x - L_k z'$. -/
noncomputable def blqFBSDESigma (B Lmat : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (k : Fin N) (ω : Ω) (x _ z' : Vec n) : Vec n :=
  euclMul (B k ω)ᵀ x - euclMul (Lmat k ω) z'

/-- Pointwise evaluation of `blqFBSDESigma`. -/
@[simp, grind =] theorem blqFBSDESigma_apply (B Lmat : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (k : Fin N) (ω : Ω) (x y' z' : Vec n) :
    blqFBSDESigma B Lmat k ω x y' z' = euclMul (B k ω)ᵀ x - euclMul (Lmat k ω) z' := by rfl

/-- Explicit optimal feedback control $\bar v_k = R_k^{-1} C_k^\top \bar x_k$ (`eq:4.18`). -/
noncomputable def blqOptimalControl {C : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ}
    {R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ} (hC : IsAdaptedEssBounded ℱ P C)
    (hR : IsAdaptedEssBounded ℱ P R) {δ : ℝ} (hδ : 0 < δ)
    (hR_pos : ∀ k : Fin N, ∀ᵐ ω ∂P, (R k ω - δ • 1).PosSemidef)
    (x_bar : AdaptedPathL2 ℱ P (Vec n)) : AdmissibleControlL2 ℱ P m :=
  WithLp.toLp 2 fun k ↦ sliceL2_inv_mulVec ℱ P hR hδ hR_pos k
    (sliceL2_mulVec_adapted ℱ P (isAdaptedEssBounded_transpose hC) k (x_bar k.castSucc))

/-- Almost-everywhere evaluation of `blqOptimalControl`. -/
theorem coeFn_blqOptimalControl {C : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ}
    {R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ} (hC : IsAdaptedEssBounded ℱ P C)
    (hR : IsAdaptedEssBounded ℱ P R) {δ : ℝ} (hδ : 0 < δ)
    (hR_pos : ∀ k : Fin N, ∀ᵐ ω ∂P, (R k ω - δ • 1).PosSemidef)
    (x_bar : AdaptedPathL2 ℱ P (Vec n)) (k : Fin N) :
    ((blqOptimalControl hC hR hδ hR_pos x_bar k : Lp (Vec m) 2 P) : Ω → Vec m) =ᵐ[P]
      fun ω ↦ euclMul (R k ω)⁻¹ (euclMul (C k ω)ᵀ ((x_bar k.castSucc : Lp (Vec n) 2 P) ω)) := by
  change ((sliceL2_inv_mulVec ℱ P hR hδ hR_pos k
    (sliceL2_mulVec_adapted ℱ P (isAdaptedEssBounded_transpose hC) k (x_bar k.castSucc)) :
      Lp (Vec m) 2 P) : Ω → Vec m) =ᵐ[P] _
  filter_upwards [coeFn_sliceL2_inv_mulVec ℱ P hR hδ hR_pos k _,
    coeFn_sliceL2_mulVec_adapted ℱ P (isAdaptedEssBounded_transpose hC) k (x_bar k.castSucc)]
    with ω hinv hmul; rw [hinv, hmul]

/-- Any triple satisfying (`eq:4.17`) has `v_bar` equal to `blqOptimalControl ... x_bar`
(`eq:4.18`). -/
theorem eq_blqOptimalControl_of_hamiltonianTriple {w : Fin N → Ω → ℝ}
    {A B Q Lmat : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    {C : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ} {α : AdaptedStepL2 ℱ P (Vec n)}
    {η : TerminalL2 ℱ P (Vec n)} {M : Matrix (Fin n) (Fin n) ℝ}
    {R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ} (hC : IsAdaptedEssBounded ℱ P C)
    (hR : IsAdaptedEssBounded ℱ P R) {δ : ℝ} (hδ : 0 < δ)
    (hR_pos : ∀ k : Fin N, ∀ᵐ ω ∂P, (R k ω - δ • 1).PosSemidef)
    {x_bar y_bar : AdaptedPathL2 ℱ P (Vec n)} {v_bar : AdmissibleControlL2 ℱ P m}
    (hham : IsBackwardLQHamiltonianTriple ℱ P w A B C α η M Q Lmat R x_bar y_bar v_bar) :
    v_bar = blqOptimalControl hC hR hδ hR_pos x_bar := by
  ext k : 1; refine sliceL2_ext_ae.mpr ?_
  filter_upwards [(isBackwardLQHamiltonianTriple_iff ℱ P w A B C α η M Q Lmat R x_bar y_bar
      v_bar).mp hham |>.2.2.2.2 k,
    coeFn_blqOptimalControl hC hR hδ hR_pos x_bar k, hR_pos k] with ω h5 hopt hω
  simp only [Pi.zero_apply, sub_eq_zero] at h5
  rw [hopt, h5, euclMul_inv_cancel_left (posDef_of_sub_smul_one_posSemidef hδ hω)]

/-- Equivalence between solving the reduced FBS$\Delta$E and solving (`eq:4.17`) with the
feedback control (`eq:4.18`). -/
theorem isFBSDESolution_blq_iff_hamiltonian {w : Fin N → Ω → ℝ}
    {A B Q Lmat : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    {C : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ} {α : AdaptedStepL2 ℱ P (Vec n)}
    {η : TerminalL2 ℱ P (Vec n)} {M : Matrix (Fin n) (Fin n) ℝ}
    {R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ} (hC : IsAdaptedEssBounded ℱ P C)
    (hR : IsAdaptedEssBounded ℱ P R) {δ : ℝ} (hδ : 0 < δ)
    (hR_pos : ∀ k : Fin N, ∀ᵐ ω ∂P, (R k ω - δ • 1).PosSemidef)
    (x_bar y_bar : AdaptedPathL2 ℱ P (Vec n)) :
    IsFBSDESolution ℱ P w (blqFBSDELambda M) (blqFBSDEPhi η) (blqFBSDEF A B C R α)
      (blqFBSDEB A Q) (blqFBSDESigma B Lmat) x_bar y_bar ↔
      IsBackwardLQHamiltonianTriple ℱ P w A B C α η M Q Lmat R x_bar y_bar
        (blqOptimalControl hC hR hδ hR_pos x_bar) := by
  rw [isFBSDESolution_iff, isBackwardLQHamiltonianTriple_iff]
  have h5 : ∀ k : Fin N, (fun ω ↦ euclMul (C k ω)ᵀ ((x_bar k.castSucc : Lp (Vec n) 2 P) ω) -
      euclMul (R k ω) ((blqOptimalControl hC hR hδ hR_pos x_bar k : Lp (Vec m) 2 P) ω)) =ᵐ[P]
      0 := fun k ↦ by
    filter_upwards [coeFn_blqOptimalControl hC hR hδ hR_pos x_bar k, hR_pos k] with ω hopt hω
    dsimp only [Pi.zero_apply]
    rw [hopt, euclMul_inv_cancel_right (posDef_of_sub_smul_one_posSemidef hδ hω), sub_self]
  simp only [blqFBSDELambda_apply, blqFBSDEPhi_apply, blqFBSDEB_apply, blqFBSDESigma_apply]
  refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h3, fun k ↦ (h4 k).trans ?_, h1, h2, h5⟩,
    fun ⟨h1, h2, h3, h4, _⟩ ↦ ⟨h3, h4, h1, fun k ↦ (h2 k).trans ?_.symm⟩⟩
  · exact (coeFn_blqOptimalControl hC hR hδ hR_pos x_bar k).mono fun ω hω ↦ by
      simp only [blqFBSDEF_apply, neg_neg, blqDriver_apply, hω]
  · exact (coeFn_blqOptimalControl hC hR hδ hR_pos x_bar k).mono fun ω hω ↦ by
      simp only [blqFBSDEF_apply, neg_neg, blqDriver_apply, hω]

/-- The reduced Problem (BLQ) FBS$\Delta$E satisfies Assumption 3.1 (`IsFBSDECoeff`). -/
theorem isFBSDECoeff_blq {A B Q Lmat : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    {C : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ} (α : AdaptedStepL2 ℱ P (Vec n))
    (η : TerminalL2 ℱ P (Vec n)) (M : Matrix (Fin n) (Fin n) ℝ)
    {R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ} (hcoeff : IsBackwardLQCoeff ℱ P A B C Q Lmat R)
    {δ : ℝ} (hδ : 0 < δ) (hR_pos : ∀ k : Fin N, ∀ᵐ ω ∂P, (R k ω - δ • 1).PosSemidef) :
    ∃ L > 0, IsFBSDECoeff ℱ P (blqFBSDELambda M) (blqFBSDEPhi η) (blqFBSDEF A B C R α)
      (blqFBSDEB A Q) (blqFBSDESigma B Lmat) L := by
  rcases (isBackwardLQCoeff_iff ℱ P A B C Q Lmat R).mp hcoeff with ⟨hA, hB, hC, hQ, hLmat, hR⟩
  have hRinv := isAdaptedEssBounded_inv_of_sub_smul_one_posSemidef hR hδ hR_pos
  have hAt := isAdaptedEssBounded_transpose hA; have hBt := isAdaptedEssBounded_transpose hB
  have hCt := isAdaptedEssBounded_transpose hC
  obtain ⟨CA, hCA, hbA⟩ := exists_ae_frobeniusNorm_le_of_adapted hA
  obtain ⟨CB, hCB, hbB⟩ := exists_ae_frobeniusNorm_le_of_adapted hB
  obtain ⟨CC, hCC, hbC⟩ := exists_ae_frobeniusNorm_le_of_adapted hC
  obtain ⟨CQ, hCQ, hbQ⟩ := exists_ae_frobeniusNorm_le_of_adapted hQ
  obtain ⟨CL, hCL, hbL⟩ := exists_ae_frobeniusNorm_le_of_adapted hLmat
  let L : ℝ := matrixFrobeniusNorm M + CA + CB + CC ^ 2 * δ⁻¹ + CQ + CL + 1
  have hMnn := matrixFrobeniusNorm_nonneg M
  have hCCδ : 0 ≤ CC ^ 2 * δ⁻¹ := mul_nonneg (sq_nonneg CC) (inv_nonneg.mpr hδ.le)
  have hL : 0 < L := by positivity
  rw [isAdaptedEssBounded_iff] at hA hB hC hQ hLmat hRinv hAt hBt hCt
  refine ⟨L, hL, (isFBSDECoeff_iff _ _ _ _ _ _ _ _).mpr
    ⟨hL, fun _ ↦ lpMeas.aestronglyMeasurable η, Lp.memLp (η : Lp (Vec n) 2 P),
      fun k x y' z' ↦ ⟨?_, ?_, ?_⟩, fun k ↦ ⟨?_, ?_, ?_⟩, ?_, ?_, fun k ↦ ?_⟩⟩
  · have hmC : AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc]
        (fun ω ↦ euclMul (C k ω) (euclMul (R k ω)⁻¹ (euclMul (C k ω)ᵀ x))) P :=
      continuous_euclMul.comp_aestronglyMeasurable ((hC k).1.prodMk
        (continuous_euclMul.comp_aestronglyMeasurable ((hRinv k).1.prodMk
          (aesm_euclMul_const (hCt k).1 x))))
    exact ((((aesm_euclMul_const (hA k).1 y').add (aesm_euclMul_const (hB k).1 z')).add hmC).add
      (lpMeas.aestronglyMeasurable (α k))).neg
  · exact (aesm_euclMul_const (hAt k).1 x).sub (aesm_euclMul_const (hQ k).1 y')
  · exact (aesm_euclMul_const (hBt k).1 x).sub (aesm_euclMul_const (hLmat k).1 z')
  · exact (Lp.memLp (α k : Lp (Vec n) 2 P)).neg.ae_eq
      (ae_of_all P fun _ ↦ by simp [blqFBSDEF_apply])
  · exact MemLp.zero.ae_eq (ae_of_all P fun _ ↦ by simp [blqFBSDEB_apply])
  · exact MemLp.zero.ae_eq (ae_of_all P fun _ ↦ by simp [blqFBSDESigma_apply])
  · intro y y_bar
    rw [show blqFBSDELambda M y - blqFBSDELambda M y_bar = -euclMul M (y - y_bar) from by
      simp only [blqFBSDELambda_apply, euclMul_sub_right]; module, norm_neg]
    exact (norm_euclMul_le M (y - y_bar)).trans
      (mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (norm_nonneg _))
  · exact ae_of_all P fun _ _ _ ↦ by
      simp only [blqFBSDEPhi_apply, sub_self, norm_zero]; exact mul_nonneg hL.le (norm_nonneg _)
  · filter_upwards [hbA k, hbB k, hbC k, hbQ k, hbL k, hR_pos k]
      with ω hωA hωB hωC hωQ hωL hωR θ θ_bar
    let dx := θ.1 - θ_bar.1; let dy' := θ.2.1 - θ_bar.2.1; let dz' := θ.2.2 - θ_bar.2.2
    have hn1 := norm_fst_le_tripleNorm (θ - θ_bar)
    have hn2 := norm_snd_fst_le_tripleNorm (θ - θ_bar)
    have hn3 := norm_snd_snd_le_tripleNorm (θ - θ_bar)
    have ht_nn := tripleNorm_nonneg (θ - θ_bar)
    refine ⟨?_, ?_, ?_⟩
    · have h1 := (norm_euclMul_le (A k ω) dy').trans (mul_le_mul hωA hn2 (norm_nonneg _) hCA)
      have h2 := (norm_euclMul_le (B k ω) dz').trans (mul_le_mul hωB hn3 (norm_nonneg _) hCB)
      have h3 : ‖euclMul (C k ω) (euclMul (R k ω)⁻¹ (euclMul (C k ω)ᵀ dx))‖ ≤
          CC ^ 2 * δ⁻¹ * tripleNorm (θ - θ_bar) := calc
        _ ≤ CC * ‖euclMul (R k ω)⁻¹ (euclMul (C k ω)ᵀ dx)‖ :=
          (norm_euclMul_le _ _).trans (mul_le_mul_of_nonneg_right hωC (norm_nonneg _))
        _ ≤ CC * (δ⁻¹ * ‖euclMul (C k ω)ᵀ dx‖) :=
          mul_le_mul_of_nonneg_left (norm_euclMul_inv_le_of_sub_smul_one_posSemidef hδ hωR _) hCC
        _ ≤ CC * (δ⁻¹ * (CC * tripleNorm (θ - θ_bar))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            ((norm_euclMul_transpose_le _ _).trans (mul_le_mul hωC hn1 (norm_nonneg _) hCC))
            (inv_nonneg.mpr hδ.le)) hCC
        _ = CC ^ 2 * δ⁻¹ * tripleNorm (θ - θ_bar) := by ring
      rw [show blqFBSDEF A B C R α k ω θ.1 θ.2.1 θ.2.2 -
            blqFBSDEF A B C R α k ω θ_bar.1 θ_bar.2.1 θ_bar.2.2 =
          -(euclMul (A k ω) dy' + euclMul (B k ω) dz' +
            euclMul (C k ω) (euclMul (R k ω)⁻¹ (euclMul (C k ω)ᵀ dx))) from by
          simp only [blqFBSDEF_apply, dx, dy', dz', euclMul_sub_right]; module, norm_neg]
      have hLge : CA + CB + CC ^ 2 * δ⁻¹ ≤ L := by dsimp [L]; linarith
      exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add h1 h2)) h3)).trans (by nlinarith)
    · have h1 := (norm_euclMul_transpose_le (A k ω) dx).trans
        (mul_le_mul hωA hn1 (norm_nonneg _) hCA)
      have h2 := (norm_euclMul_le (Q k ω) dy').trans (mul_le_mul hωQ hn2 (norm_nonneg _) hCQ)
      rw [show blqFBSDEB A Q k ω θ.1 θ.2.1 θ.2.2 - blqFBSDEB A Q k ω θ_bar.1 θ_bar.2.1 θ_bar.2.2 =
          euclMul (A k ω)ᵀ dx - euclMul (Q k ω) dy' from by
          simp only [blqFBSDEB_apply, dx, dy', euclMul_sub_right]; module]
      have hLge : CA + CQ ≤ L := by dsimp [L]; linarith
      exact ((norm_sub_le _ _).trans (add_le_add h1 h2)).trans (by nlinarith)
    · have h1 := (norm_euclMul_transpose_le (B k ω) dx).trans
        (mul_le_mul hωB hn1 (norm_nonneg _) hCB)
      have h2 := (norm_euclMul_le (Lmat k ω) dz').trans (mul_le_mul hωL hn3 (norm_nonneg _) hCL)
      rw [show blqFBSDESigma B Lmat k ω θ.1 θ.2.1 θ.2.2 -
            blqFBSDESigma B Lmat k ω θ_bar.1 θ_bar.2.1 θ_bar.2.2 =
          euclMul (B k ω)ᵀ dx - euclMul (Lmat k ω) dz' from by
          simp only [blqFBSDESigma_apply, dx, dz', euclMul_sub_right]; module]
      have hLge : CB + CL ≤ L := by dsimp [L]; linarith
      exact ((norm_sub_le _ _).trans (add_le_add h1 h2)).trans (by nlinarith)

/-- The reduced Problem (BLQ) FBS$\Delta$E satisfies scaled domination-monotonicity
(`IsDominationMonotoneScaled`) in Case 2 (`μ = 0, ν > 0`) with domination matrix `C_kᵀ`. -/
theorem isDominationMonotoneScaled_blq {A B Q Lmat : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    {C : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ} (α : AdaptedStepL2 ℱ P (Vec n))
    (η : TerminalL2 ℱ P (Vec n)) {M : Matrix (Fin n) (Fin n) ℝ}
    {R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ} (hC : IsAdaptedEssBounded ℱ P C)
    (hR : IsAdaptedEssBounded ℱ P R) (hass : IsBackwardLQAss ℱ P M Q Lmat R) :
    ∃ ν K, 0 < ν ∧ 0 < K ∧ IsDominationMonotoneScaled ℱ P
      (blqFBSDELambda M) (blqFBSDEPhi η) (blqFBSDEF A B C R α)
      (blqFBSDEB A Q) (blqFBSDESigma B Lmat) 0 ν
      (0 : Matrix (Fin n) (Fin n) ℝ) (0 : Ω → Matrix (Fin n) (Fin n) ℝ)
      (fun k ω ↦ (C k ω)ᵀ) (0 : Fin N → Ω → Matrix (Fin m) (Fin n) ℝ)
      (0 : Fin N → Ω → Matrix (Fin m) (Fin n) ℝ) K := by
  rcases (isBackwardLQAss_iff ℱ P M Q Lmat R).mp hass with ⟨hM, hQ_psd, hL_psd, δ, hδ, hR_pos⟩
  obtain ⟨CC, hCC, hbC⟩ := exists_ae_frobeniusNorm_le_of_adapted hC
  obtain ⟨CR₀, hCR₀, hbR⟩ := exists_ae_frobeniusNorm_le_of_adapted hR
  let CR : ℝ := CR₀ + 1; have hCR : 0 < CR := by positivity
  let ν : ℝ := δ / CR ^ 2; have hν : 0 < ν := by positivity
  let K : ℝ := max (ν * (CC * δ⁻¹)) (1 : ℝ)
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ (1 : ℝ))
  refine ⟨ν, K, hν, hK, (isDominationMonotoneScaled_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
    ⟨hK, (isTerminalEssBounded_iff _ _ _).mpr ⟨stronglyMeasurable_zero.aestronglyMeasurable,
      MemLp.zero⟩, isAdaptedEssBounded_transpose hC,
      (isAdaptedEssBounded_iff _ _ _).mpr fun _ ↦ ⟨stronglyMeasurable_zero.aestronglyMeasurable,
        MemLp.zero⟩,
      (isAdaptedEssBounded_iff _ _ _).mpr fun _ ↦ ⟨stronglyMeasurable_zero.aestronglyMeasurable,
        MemLp.zero⟩,
      Or.inr ⟨rfl, hν⟩, fun h ↦ absurd h (lt_irrefl 0), fun _ ↦ ⟨?_, fun k ↦ ?_⟩,
      ?_, ?_, fun k ↦ ?_⟩⟩
  · exact ae_of_all P fun _ _ _ ↦ by simp [blqFBSDEPhi_apply]
  · filter_upwards [hbC k, hR_pos k] with ω hωC hωR x x_bar y z
    rw [show blqFBSDEF A B C R α k ω x y z - blqFBSDEF A B C R α k ω x_bar y z =
        -euclMul (C k ω) (euclMul (R k ω)⁻¹ (euclMul (C k ω)ᵀ (x - x_bar))) from by
        simp only [blqFBSDEF_apply, euclMul_sub_right]; module, norm_neg]
    have hbd : ‖euclMul (C k ω) (euclMul (R k ω)⁻¹ (euclMul (C k ω)ᵀ (x - x_bar)))‖ ≤
        CC * δ⁻¹ * ‖euclMul (C k ω)ᵀ (x - x_bar)‖ :=
      ((norm_euclMul_le _ _).trans (mul_le_mul hωC
        (norm_euclMul_inv_le_of_sub_smul_one_posSemidef hδ hωR _) (norm_nonneg _) hCC)).trans_eq
        (by ring)
    exact ((mul_le_mul_of_nonneg_left hbd hν.le).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ (1 : ℝ)) (norm_nonneg _))
  · intro y y_bar
    rw [show blqFBSDELambda M y - blqFBSDELambda M y_bar = -euclMul M (y - y_bar) from by
      simp only [blqFBSDELambda_apply, euclMul_sub_right]; module,
      inner_neg_left, neg_zero, zero_mul, neg_nonpos]
    exact inner_euclMul_nonneg_of_posSemidef hM.posSemidef (y - y_bar)
  · exact ae_of_all P fun _ _ _ ↦ by simp [blqFBSDEPhi_apply]
  · filter_upwards [hQ_psd k, hL_psd k, hR_pos k, hbR k] with ω hωQ hωL hωR hωRb θ θ_bar
    let dx := θ.1 - θ_bar.1; let dy' := θ.2.1 - θ_bar.2.1; let dz' := θ.2.2 - θ_bar.2.2
    have hpair : driverInner
        (blqFBSDEF A B C R α k ω θ.1 θ.2.1 θ.2.2 -
          blqFBSDEF A B C R α k ω θ_bar.1 θ_bar.2.1 θ_bar.2.2,
          blqFBSDEB A Q k ω θ.1 θ.2.1 θ.2.2 - blqFBSDEB A Q k ω θ_bar.1 θ_bar.2.1 θ_bar.2.2,
          blqFBSDESigma B Lmat k ω θ.1 θ.2.1 θ.2.2 -
            blqFBSDESigma B Lmat k ω θ_bar.1 θ_bar.2.1 θ_bar.2.2) (θ - θ_bar) =
        -inner ℝ (euclMul (R k ω)⁻¹ (euclMul (C k ω)ᵀ dx)) (euclMul (C k ω)ᵀ dx) -
          inner ℝ (euclMul (Q k ω) dy') dy' - inner ℝ (euclMul (Lmat k ω) dz') dz' := by
      change driverInner _ (dx, dy', dz') = _; rw [driverInner_def]
      rw [show blqFBSDEF A B C R α k ω θ.1 θ.2.1 θ.2.2 -
            blqFBSDEF A B C R α k ω θ_bar.1 θ_bar.2.1 θ_bar.2.2 =
          -(euclMul (A k ω) dy' + euclMul (B k ω) dz' +
            euclMul (C k ω) (euclMul (R k ω)⁻¹ (euclMul (C k ω)ᵀ dx))) from by
          simp only [blqFBSDEF_apply, dx, dy', dz', euclMul_sub_right]; module,
        show blqFBSDEB A Q k ω θ.1 θ.2.1 θ.2.2 - blqFBSDEB A Q k ω θ_bar.1 θ_bar.2.1 θ_bar.2.2 =
          euclMul (A k ω)ᵀ dx - euclMul (Q k ω) dy' from by
          simp only [blqFBSDEB_apply, dx, dy', euclMul_sub_right]; module,
        show blqFBSDESigma B Lmat k ω θ.1 θ.2.1 θ.2.2 -
            blqFBSDESigma B Lmat k ω θ_bar.1 θ_bar.2.1 θ_bar.2.2 =
          euclMul (B k ω)ᵀ dx - euclMul (Lmat k ω) dz' from by
          simp only [blqFBSDESigma_apply, dx, dz', euclMul_sub_right]; module]
      simp only [inner_neg_left, inner_add_left, inner_sub_left,
        inner_euclMul_left (A k ω) dy' dx, inner_euclMul_left (B k ω) dz' dx,
        inner_euclMul_left (C k ω) _ dx, real_inner_comm dy' (euclMul (A k ω)ᵀ dx),
        real_inner_comm dz' (euclMul (B k ω)ᵀ dx)]
      ring
    have hR_coer := le_inner_euclMul_inv_of_sub_smul_one_posSemidef hδ hωR hCR
      (hωRb.trans (le_add_of_nonneg_right zero_le_one)) (euclMul (C k ω)ᵀ dx)
    have hQnn := inner_euclMul_nonneg_of_posSemidef hωQ dy'
    have hLnn := inner_euclMul_nonneg_of_posSemidef hωL dz'
    simp only [zero_mul, sub_zero]
    change driverInner _ (θ - θ_bar) ≤ -ν * ‖euclMul (C k ω)ᵀ dx‖ ^ 2
    rw [hpair]; change _ ≤ -(δ / CR ^ 2) * ‖euclMul (C k ω)ᵀ dx‖ ^ 2; linarith

/-- Unique solvability of the Problem (BLQ) Hamiltonian system (`eq:4.17`) in
`CoupledPathL2 ℱ P n` (`thm:4.2`). -/
theorem existsUnique_blqHamiltonianSolution [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
    (hw : IsMartingaleDiffSeq ℱ P w) {A B Q Lmat : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    {C : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ} (α : AdaptedStepL2 ℱ P (Vec n))
    (η : TerminalL2 ℱ P (Vec n)) {M : Matrix (Fin n) (Fin n) ℝ}
    {R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ}
    (hcoeff : IsBackwardLQCoeff ℱ P A B C Q Lmat R) (hass : IsBackwardLQAss ℱ P M Q Lmat R) :
    ∃! z : CoupledPathL2 ℱ P n,
      IsBackwardLQHamiltonianSolution ℱ P w A B C α η M Q Lmat R z.fst z.snd := by
  obtain ⟨_, _, _, δ, hδ, hR_pos⟩ := (isBackwardLQAss_iff ℱ P M Q Lmat R).mp hass
  obtain ⟨L, _, hL⟩ := isFBSDECoeff_blq α η M hcoeff hδ hR_pos
  obtain ⟨ν, K, _, _, hdm⟩ := isDominationMonotoneScaled_blq α η hcoeff.hC hcoeff.hR hass
  obtain ⟨z, hz, huniq⟩ := existsUnique_fbsdeSolution_of_scaled hw hL hdm
  refine ⟨z, ⟨blqOptimalControl hcoeff.hC hcoeff.hR hδ hR_pos z.fst,
    (isFBSDESolution_blq_iff_hamiltonian hcoeff.hC hcoeff.hR hδ hR_pos z.fst z.snd).mp hz⟩,
    fun z' ⟨v', hv'⟩ ↦ ?_⟩
  rw [eq_blqOptimalControl_of_hamiltonianTriple hcoeff.hC hcoeff.hR hδ hR_pos hv'] at hv'
  exact huniq z'
    ((isFBSDESolution_blq_iff_hamiltonian hcoeff.hC hcoeff.hR hδ hR_pos z'.fst z'.snd).mpr hv')

/-- Unique solvability of the full Hamiltonian triple `(x_bar, y_bar, v_bar)` (`eq:4.17`). -/
theorem existsUnique_blqHamiltonianTriple [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
    (hw : IsMartingaleDiffSeq ℱ P w) {A B Q Lmat : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    {C : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ} (α : AdaptedStepL2 ℱ P (Vec n))
    (η : TerminalL2 ℱ P (Vec n)) {M : Matrix (Fin n) (Fin n) ℝ}
    {R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ}
    (hcoeff : IsBackwardLQCoeff ℱ P A B C Q Lmat R) (hass : IsBackwardLQAss ℱ P M Q Lmat R) :
    ∃! p : CoupledPathL2 ℱ P n × AdmissibleControlL2 ℱ P m,
      IsBackwardLQHamiltonianTriple ℱ P w A B C α η M Q Lmat R p.1.fst p.1.snd p.2 := by
  obtain ⟨_, _, _, δ, hδ, hR_pos⟩ := (isBackwardLQAss_iff ℱ P M Q Lmat R).mp hass
  obtain ⟨z, ⟨v_bar, hv_bar⟩, hz_uniq⟩ := existsUnique_blqHamiltonianSolution hw α η hcoeff hass
  refine ⟨(z, v_bar), hv_bar, fun ⟨z', v'⟩ h' ↦ ?_⟩
  have hz' : z' = z := hz_uniq z' ⟨v', h'⟩; subst hz'
  exact Prod.ext rfl
    ((eq_blqOptimalControl_of_hamiltonianTriple hcoeff.hC hcoeff.hR hδ hR_pos h').trans
      (eq_blqOptimalControl_of_hamiltonianTriple hcoeff.hC hcoeff.hR hδ hR_pos hv_bar).symm)

end HamiltonianReduction

/-! ### 3. Variational Cost Difference (`eq:4.19`–`eq:4.191`) and Theorem 4.2 (`thm:4.2`) -/

section CostComparison

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N n m : ℕ}
  {ℱ : Filtration (Fin N) mΩ} {P : Measure Ω}

private lemma isBSDESolution_of_hamiltonian {w : Fin N → Ω → ℝ}
    {A B Q Lmat : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    {C : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ} {α : AdaptedStepL2 ℱ P (Vec n)}
    {η : TerminalL2 ℱ P (Vec n)} {M : Matrix (Fin n) (Fin n) ℝ}
    {R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ} {x_bar y_bar : AdaptedPathL2 ℱ P (Vec n)}
    {v_bar : AdmissibleControlL2 ℱ P m}
    (hham : IsBackwardLQHamiltonianTriple ℱ P w A B C α η M Q Lmat R x_bar y_bar v_bar) :
    IsBSDESolution ℱ P w (blqDriver A B C α v_bar) η y_bar := by
  rcases (isBackwardLQHamiltonianTriple_iff ℱ P w A B C α η M Q Lmat R x_bar y_bar v_bar).mp
    hham with ⟨_, h2, _, h4, _⟩
  exact (isBSDESolution_iff _ _ _ _ _ _).mpr ⟨sliceL2_ext_ae.mpr h4, h2⟩

private lemma sliceL2_hamiltonian_x_succ [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
    (hw : IsMartingaleDiffSeq ℱ P w) {A B Q Lmat : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    {C : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ} {α : AdaptedStepL2 ℱ P (Vec n)}
    {η : TerminalL2 ℱ P (Vec n)} {M : Matrix (Fin n) (Fin n) ℝ}
    {R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ} (hcoeff : IsBackwardLQCoeff ℱ P A B C Q Lmat R)
    {x_bar y_bar : AdaptedPathL2 ℱ P (Vec n)} {v_bar : AdmissibleControlL2 ℱ P m}
    (hham : IsBackwardLQHamiltonianTriple ℱ P w A B C α η M Q Lmat R x_bar y_bar v_bar)
    (k : Fin N) :
    x_bar k.succ =
      castSliceL2 ℱ P k.castSucc_le_succ
          (sliceL2_mulVec_adapted ℱ P (isAdaptedEssBounded_transpose hcoeff.hA) k (x_bar k.castSucc)
            - sliceL2_mulVec_adapted ℱ P hcoeff.hQ k (bsdeCondExp ℱ P y_bar k)) +
        mdsDiffusiveStepL2 ℱ P hw k
          (sliceL2_mulVec_adapted ℱ P (isAdaptedEssBounded_transpose hcoeff.hB) k (x_bar k.castSucc)
            - sliceL2_mulVec_adapted ℱ P hcoeff.hLmat k (bsdeCondCov ℱ P hw y_bar k)) := by
  refine sliceL2_ext_ae.mpr ?_
  have h1 := ((isBackwardLQHamiltonianTriple_iff ℱ P w A B C α η M Q Lmat R x_bar y_bar
    v_bar).mp hham).1 k
  let d₀ :=
    sliceL2_mulVec_adapted ℱ P (isAdaptedEssBounded_transpose hcoeff.hA) k (x_bar k.castSucc) -
      sliceL2_mulVec_adapted ℱ P hcoeff.hQ k (bsdeCondExp ℱ P y_bar k)
  let s₀ :=
    sliceL2_mulVec_adapted ℱ P (isAdaptedEssBounded_transpose hcoeff.hB) k (x_bar k.castSucc) -
      sliceL2_mulVec_adapted ℱ P hcoeff.hLmat k (bsdeCondCov ℱ P hw y_bar k)
  have hd_ae := sliceL2_sub_ae
    (coeFn_sliceL2_mulVec_adapted ℱ P (isAdaptedEssBounded_transpose hcoeff.hA) k
      (x_bar k.castSucc))
    (coeFn_sliceL2_mulVec_adapted ℱ P hcoeff.hQ k (bsdeCondExp ℱ P y_bar k))
  have hs_ae := sliceL2_sub_ae
    (coeFn_sliceL2_mulVec_adapted ℱ P (isAdaptedEssBounded_transpose hcoeff.hB) k
      (x_bar k.castSucc))
    (coeFn_sliceL2_mulVec_adapted ℱ P hcoeff.hLmat k (bsdeCondCov ℱ P hw y_bar k))
  filter_upwards [h1, sliceL2_add_ae (u₁ := castSliceL2 ℱ P k.castSucc_le_succ d₀)
      (u₂ := mdsDiffusiveStepL2 ℱ P hw k s₀) EventuallyEq.rfl
      (coeFn_mdsDiffusiveStepL2 ℱ P hw k s₀),
    hd_ae, hs_ae, coeFn_bsdeCondExp y_bar (j := k), coeFn_bsdeCondCov hw y_bar (j := k)]
    with ω hxω hadd hdω hsω hy' hz'
  rw [hxω, hadd, coe_castSliceL2, hdω, hsω, hy', hz']

private lemma sliceL2_diff_y_castSucc [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
    (hw : IsMartingaleDiffSeq ℱ P w) {A B : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    {C : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ} {α : AdaptedStepL2 ℱ P (Vec n)}
    {η : TerminalL2 ℱ P (Vec n)} (hA : IsAdaptedEssBounded ℱ P A)
    (hB : IsAdaptedEssBounded ℱ P B) (hC : IsAdaptedEssBounded ℱ P C)
    {y y_bar : AdaptedPathL2 ℱ P (Vec n)} {v v_bar : AdmissibleControlL2 ℱ P m}
    (hy : IsBSDESolution ℱ P w (blqDriver A B C α v) η y)
    (hy_bar : IsBSDESolution ℱ P w (blqDriver A B C α v_bar) η y_bar) (k : Fin N) :
    (y - y_bar) k.castSucc =
      sliceL2_mulVec_adapted ℱ P hA k (bsdeCondExp ℱ P (y - y_bar) k) +
        sliceL2_mulVec_adapted ℱ P hB k (bsdeCondCov ℱ P hw (y - y_bar) k) +
        sliceL2_mulVec_adapted ℱ P hC k (v k - v_bar k) := by
  refine sliceL2_ext_ae.mpr ?_
  have hRHS := sliceL2_add_ae (sliceL2_add_ae
      (coeFn_sliceL2_mulVec_adapted ℱ P hA k (bsdeCondExp ℱ P (y - y_bar) k))
      (coeFn_sliceL2_mulVec_adapted ℱ P hB k (bsdeCondCov ℱ P hw (y - y_bar) k)))
    (coeFn_sliceL2_mulVec_adapted ℱ P hC k (v k - v_bar k))
  filter_upwards [sliceL2_sub_ae (u₁ := y k.castSucc) (u₂ := y_bar k.castSucc)
      EventuallyEq.rfl EventuallyEq.rfl,
    ((isBSDESolution_iff _ _ _ _ _ _).mp hy).2 k, ((isBSDESolution_iff _ _ _ _ _ _).mp hy_bar).2 k,
    hRHS, coeFn_bsdeCondExp_sub y y_bar k, coeFn_bsdeCondExp y (j := k),
    coeFn_bsdeCondExp y_bar (j := k), coeFn_bsdeCondCov_sub hw y y_bar k,
    coeFn_bsdeCondCov hw y (j := k), coeFn_bsdeCondCov hw y_bar (j := k),
    sliceL2_sub_ae (u₁ := v k) (u₂ := v_bar k) EventuallyEq.rfl EventuallyEq.rfl]
    with ω hsubω hyω hybω hRω hdy_s hdy1 hdy2 hdz_s hdz1 hdz2 hdvω
  have hLHSω : (((y - y_bar) k.castSucc : Lp (Vec n) 2 P) : Ω → _) ω =
      (y k.castSucc : Lp (Vec n) 2 P) ω - (y_bar k.castSucc : Lp (Vec n) 2 P) ω := hsubω
  have hvω : ((v k - v_bar k : SliceL2 ℱ P k.castSucc (Vec m)) : Lp _ 2 P) ω =
      (v k : Lp (Vec m) 2 P) ω - (v_bar k : Lp (Vec m) 2 P) ω := hdvω
  rw [hLHSω, hyω, hybω, hRω, hdy_s, hdy1, hdy2, hdz_s, hdz1, hdz2, hvω]
  simp only [blqDriver_apply, euclMul_sub_right]; module

private lemma inner_sliceL2_mulVec_adapted_eq_integral {k : Fin N} {d l : ℕ}
    {M : Fin N → Ω → Matrix (Fin d) (Fin l) ℝ} (hM : IsAdaptedEssBounded ℱ P M)
    (u : SliceL2 ℱ P k.castSucc (Vec l)) (v : SliceL2 ℱ P k.castSucc (Vec d)) :
    inner ℝ v (sliceL2_mulVec_adapted ℱ P hM k u) =
      ∫ ω, inner ℝ (euclMul (M k ω) ((u : Lp (Vec l) 2 P) ω)) ((v : Lp (Vec d) 2 P) ω) ∂P := by
  rw [real_inner_comm, inner_sliceL2_eq_integral]
  exact integral_congr_ae ((coeFn_sliceL2_mulVec_adapted ℱ P hM k u).mono fun _ hω ↦ by
    dsimp only; rw [hω])

private lemma blq_delta_two_eq_zero [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
    (hw : IsMartingaleDiffSeq ℱ P w) {A B Q Lmat : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    {C : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ} {α : AdaptedStepL2 ℱ P (Vec n)}
    {η : TerminalL2 ℱ P (Vec n)} {M : Matrix (Fin n) (Fin n) ℝ}
    {R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ} (hcoeff : IsBackwardLQCoeff ℱ P A B C Q Lmat R)
    {x_bar y_bar : AdaptedPathL2 ℱ P (Vec n)} {v_bar : AdmissibleControlL2 ℱ P m}
    (hham : IsBackwardLQHamiltonianTriple ℱ P w A B C α η M Q Lmat R x_bar y_bar v_bar)
    {y : AdaptedPathL2 ℱ P (Vec n)} {v : AdmissibleControlL2 ℱ P m}
    (hy_sol : IsBSDESolution ℱ P w (blqDriver A B C α v) η y) :
    ∫ ω, inner ℝ (euclMul M ((y_bar 0 : Lp (Vec n) 2 P) ω))
        (((y 0 : Lp (Vec n) 2 P) - (y_bar 0 : Lp (Vec n) 2 P)) ω) ∂P +
      ∑ k : Fin N, (∫ ω, inner ℝ (euclMul (Q k ω) ((bsdeCondExp ℱ P y_bar k : Lp (Vec n) 2 P) ω))
          ((bsdeCondExp ℱ P (y - y_bar) k : Lp (Vec n) 2 P) ω) ∂P +
        ∫ ω, inner ℝ (euclMul (Lmat k ω) ((bsdeCondCov ℱ P hw y_bar k : Lp (Vec n) 2 P) ω))
          ((bsdeCondCov ℱ P hw (y - y_bar) k : Lp (Vec n) 2 P) ω) ∂P +
        ∫ ω, inner ℝ (euclMul (R k ω) ((v_bar k : Lp (Vec m) 2 P) ω))
          (((v k : Lp (Vec m) 2 P) - (v_bar k : Lp (Vec m) 2 P)) ω) ∂P) = 0 := by
  have hyb_sol := isBSDESolution_of_hamiltonian hham
  rcases (isBackwardLQCoeff_iff ℱ P A B C Q Lmat R).mp hcoeff with ⟨hA, hB, hC, hQ, hLmat, hR⟩
  have hsbp := adaptedPathL2_summation_by_parts_right ℱ P hw x_bar (y - y_bar) _ _
    (sliceL2_hamiltonian_x_succ hw hcoeff hham)
  have hlast : (y - y_bar) (Fin.last N) = 0 := by
    change y (Fin.last N) - y_bar (Fin.last N) = 0
    rw [((isBSDESolution_iff _ _ _ _ _ _).mp hy_sol).1,
      ((isBSDESolution_iff _ _ _ _ _ _).mp hyb_sol).1, sub_self]
  rw [hlast, inner_zero_left, zero_sub] at hsbp
  have hx0_ae := ((isBackwardLQHamiltonianTriple_iff ℱ P w A B C α η M Q Lmat R x_bar y_bar
    v_bar).mp hham).2.2.1
  have hΔ_M : ∫ ω, inner ℝ (euclMul M ((y_bar 0 : Lp (Vec n) 2 P) ω))
      (((y 0 : Lp (Vec n) 2 P) - (y_bar 0 : Lp (Vec n) 2 P)) ω) ∂P =
      -inner ℝ ((y - y_bar) 0) (x_bar 0) := by
    rw [inner_sliceL2_eq_integral, ← integral_neg]
    refine integral_congr_ae (hx0_ae.mono fun ω hω ↦ ?_)
    change inner ℝ (euclMul M ((y_bar 0 : Lp (Vec n) 2 P) ω))
        (((y 0 - y_bar 0 : SliceL2 ℱ P 0 (Vec n)) : Lp (Vec n) 2 P) ω) =
      -inner ℝ (((y 0 - y_bar 0 : SliceL2 ℱ P 0 (Vec n)) : Lp (Vec n) 2 P) ω)
        ((x_bar 0 : Lp (Vec n) 2 P) ω)
    rw [hω, inner_neg_right, neg_neg, real_inner_comm]
  have hΔ_sum : ∀ k : Fin N,
      inner ℝ (bsdeCondExp ℱ P (y - y_bar) k)
          (sliceL2_mulVec_adapted ℱ P (isAdaptedEssBounded_transpose hA) k (x_bar k.castSucc) -
            sliceL2_mulVec_adapted ℱ P hQ k (bsdeCondExp ℱ P y_bar k)) +
        inner ℝ (bsdeCondCov ℱ P hw (y - y_bar) k)
          (sliceL2_mulVec_adapted ℱ P (isAdaptedEssBounded_transpose hB) k (x_bar k.castSucc) -
            sliceL2_mulVec_adapted ℱ P hLmat k (bsdeCondCov ℱ P hw y_bar k)) -
        inner ℝ ((y - y_bar) k.castSucc) (x_bar k.castSucc) =
      -(∫ ω, inner ℝ (euclMul (Q k ω) ((bsdeCondExp ℱ P y_bar k : Lp (Vec n) 2 P) ω))
          ((bsdeCondExp ℱ P (y - y_bar) k : Lp (Vec n) 2 P) ω) ∂P +
        ∫ ω, inner ℝ (euclMul (Lmat k ω) ((bsdeCondCov ℱ P hw y_bar k : Lp (Vec n) 2 P) ω))
          ((bsdeCondCov ℱ P hw (y - y_bar) k : Lp (Vec n) 2 P) ω) ∂P +
        ∫ ω, inner ℝ (euclMul (R k ω) ((v_bar k : Lp (Vec m) 2 P) ω))
          (((v k : Lp (Vec m) 2 P) - (v_bar k : Lp (Vec m) 2 P)) ω) ∂P) := fun k ↦ by
    have hC_eq :
        sliceL2_mulVec_adapted ℱ P (isAdaptedEssBounded_transpose hC) k (x_bar k.castSucc) =
        sliceL2_mulVec_adapted ℱ P hR k (v_bar k) := by
      refine sliceL2_ext_ae.mpr ?_
      filter_upwards [coeFn_sliceL2_mulVec_adapted ℱ P (isAdaptedEssBounded_transpose hC) k
          (x_bar k.castSucc), coeFn_sliceL2_mulVec_adapted ℱ P hR k (v_bar k),
        ((isBackwardLQHamiltonianTriple_iff ℱ P w A B C α η M Q Lmat R x_bar y_bar v_bar).mp
          hham).2.2.2.2 k] with ω h1 h2 h5
      simp only [Pi.zero_apply, sub_eq_zero] at h5; rw [h1, h2, h5]
    rw [inner_sub_right, inner_sub_right, sliceL2_diff_y_castSucc hw hA hB hC hy_sol hyb_sol k,
      inner_add_left, inner_add_left, inner_sliceL2_mulVec_adapted_left ℱ P hA k,
      inner_sliceL2_mulVec_adapted_left ℱ P hB k, inner_sliceL2_mulVec_adapted_left ℱ P hC k,
      hC_eq, inner_sliceL2_mulVec_adapted_eq_integral hQ,
      inner_sliceL2_mulVec_adapted_eq_integral hLmat,
      inner_sliceL2_mulVec_adapted_eq_integral hR (u := v_bar k) (v := v k - v_bar k),
      show ((v k - v_bar k : SliceL2 ℱ P k.castSucc (Vec m)) : Lp (Vec m) 2 P) =
        (v k : Lp (Vec m) 2 P) - (v_bar k : Lp (Vec m) 2 P) from rfl]
    ring
  rw [hΔ_M, hsbp]; simp_rw [hΔ_sum]; rw [Finset.sum_neg_distrib, neg_add_cancel]

private lemma half_quadFormIntegral_sub_of_eq {Q : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hQ : MemLp Q ∞ P) (hQs : ∀ᵐ ω ∂P, (Q ω).IsSymm)
    {u u₁ u₂ : Lp (Vec n) 2 P} (hu : u = u₁ - u₂) :
    (1 / 2 : ℝ) * quadFormIntegral P Q u₁ - (1 / 2 : ℝ) * quadFormIntegral P Q u₂ =
      (1 / 2 : ℝ) * quadFormIntegral P Q u + ∫ ω, inner ℝ (euclMul (Q ω) (u₂ ω)) (u ω) ∂P := by
  subst hu; exact half_quadFormIntegral_sub hQ hQs u₁ u₂

/-- Exact quadratic cost difference (`eq:4.19`, `eq:4.191`) between an arbitrary control `v` and
a Hamiltonian control `v_bar` (`Δ_2 = 0`). -/
theorem blqCost_sub_eq [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
    (hw : IsMartingaleDiffSeq ℱ P w) {A B Q Lmat : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    {C : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ} {α : AdaptedStepL2 ℱ P (Vec n)}
    {η : TerminalL2 ℱ P (Vec n)} {M : Matrix (Fin n) (Fin n) ℝ}
    {R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ}
    (hcoeff : IsBackwardLQCoeff ℱ P A B C Q Lmat R) (hass : IsBackwardLQAss ℱ P M Q Lmat R)
    {x_bar y_bar : AdaptedPathL2 ℱ P (Vec n)} {v_bar : AdmissibleControlL2 ℱ P m}
    (hham : IsBackwardLQHamiltonianTriple ℱ P w A B C α η M Q Lmat R x_bar y_bar v_bar)
    (v : AdmissibleControlL2 ℱ P m) :
    let y := blqState hw hcoeff.hA hcoeff.hB hcoeff.hC α η v
    blqCost hw hcoeff.hA hcoeff.hB hcoeff.hC α η M Q Lmat R v -
      blqCost hw hcoeff.hA hcoeff.hB hcoeff.hC α η M Q Lmat R v_bar =
      (1 / 2 : ℝ) * (quadFormIntegral P (fun _ ↦ M) (y 0 - y_bar 0) +
        ∑ k : Fin N, (quadFormIntegral P (Q k) (bsdeCondExp ℱ P (y - y_bar) k) +
          quadFormIntegral P (Lmat k) (bsdeCondCov ℱ P hw (y - y_bar) k) +
          quadFormIntegral P (R k) (v k - v_bar k))) := by
  intro y
  have hy_sol := blqState_isBSDESolution hw hcoeff.hA hcoeff.hB hcoeff.hC α η v
  have hyb_eq : blqState hw hcoeff.hA hcoeff.hB hcoeff.hC α η v_bar = y_bar :=
    (eq_blqState_of_isBSDESolution hw hcoeff.hA hcoeff.hB hcoeff.hC α η v_bar
      (isBSDESolution_of_hamiltonian hham)).symm
  have hΔ2 := blq_delta_two_eq_zero hw hcoeff hham hy_sol
  rcases (isBackwardLQCoeff_iff ℱ P A B C Q Lmat R).mp hcoeff with ⟨_, _, _, hQ, hLmat, hR⟩
  rcases (isBackwardLQAss_iff ℱ P M Q Lmat R).mp hass with ⟨hM, hQ_psd, hL_psd, δ, hδ, hR_pos⟩
  have hM_half := half_quadFormIntegral_sub (memLp_top_const M)
    (ae_of_all P fun _ ↦ isSymm_of_posDef hM) (y 0 : Lp (Vec n) 2 P) (y_bar 0 : Lp (Vec n) 2 P)
  have hQ_half := fun k ↦ half_quadFormIntegral_sub_of_eq
    ((isAdaptedEssBounded_iff ℱ P Q).mp hQ k).2
    ((hQ_psd k).mono fun _ hω ↦ isSymm_of_posSemidef hω)
    (show (bsdeCondExp ℱ P (y - y_bar) k : Lp (Vec n) 2 P) =
      (bsdeCondExp ℱ P y k : Lp (Vec n) 2 P) - (bsdeCondExp ℱ P y_bar k : Lp (Vec n) 2 P) from by
      simp only [bsdeCondExp_apply, PiLp.sub_apply, map_sub]; rfl)
  have hL_half := fun k ↦ half_quadFormIntegral_sub_of_eq
    ((isAdaptedEssBounded_iff ℱ P Lmat).mp hLmat k).2
    ((hL_psd k).mono fun _ hω ↦ isSymm_of_posSemidef hω)
    (show (bsdeCondCov ℱ P hw (y - y_bar) k : Lp (Vec n) 2 P) =
      (bsdeCondCov ℱ P hw y k : Lp (Vec n) 2 P) -
        (bsdeCondCov ℱ P hw y_bar k : Lp (Vec n) 2 P) from by
      simp only [bsdeCondCov_apply, PiLp.sub_apply, map_sub]; rfl)
  have hR_half := fun k ↦ half_quadFormIntegral_sub ((isAdaptedEssBounded_iff ℱ P R).mp hR k).2
    ((hR_pos k).mono fun _ hω ↦ isSymm_of_posDef (posDef_of_sub_smul_one_posSemidef hδ hω))
    (v k : Lp (Vec m) 2 P) (v_bar k : Lp (Vec m) 2 P)
  have hexp (a a' : ℝ) (f f' g g' h h' : Fin N → ℝ) :
      (1 / 2 : ℝ) * (a + ∑ k : Fin N, (f k + g k + h k)) -
        (1 / 2 : ℝ) * (a' + ∑ k : Fin N, (f' k + g' k + h' k)) =
      ((1 / 2 : ℝ) * a - (1 / 2 : ℝ) * a') + ∑ k : Fin N,
        (((1 / 2 : ℝ) * f k - (1 / 2 : ℝ) * f' k) + ((1 / 2 : ℝ) * g k - (1 / 2 : ℝ) * g' k) +
          ((1 / 2 : ℝ) * h k - (1 / 2 : ℝ) * h' k)) := by
    simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
  dsimp only [y] at *
  rw [blqCost_def, blqCost_def, hyb_eq, blqCostOfPath_def, blqCostOfPath_def, hexp, hM_half]
  simp_rw [hQ_half, hL_half, hR_half, Finset.sum_add_distrib]
  simp only [mul_add, Finset.mul_sum]; simp only [Finset.sum_add_distrib] at hΔ2
  linarith [hΔ2]

/-- Optimality of a Hamiltonian control `v_bar` (`thm:4.2`): `blqCost ... v_bar ≤ blqCost ... v`
for all admissible controls `v`. -/
theorem blqOptimal_le_cost [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
    (hw : IsMartingaleDiffSeq ℱ P w) {A B Q Lmat : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    {C : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ} {α : AdaptedStepL2 ℱ P (Vec n)}
    {η : TerminalL2 ℱ P (Vec n)} {M : Matrix (Fin n) (Fin n) ℝ}
    {R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ}
    (hcoeff : IsBackwardLQCoeff ℱ P A B C Q Lmat R) (hass : IsBackwardLQAss ℱ P M Q Lmat R)
    {x_bar y_bar : AdaptedPathL2 ℱ P (Vec n)} {v_bar : AdmissibleControlL2 ℱ P m}
    (hham : IsBackwardLQHamiltonianTriple ℱ P w A B C α η M Q Lmat R x_bar y_bar v_bar)
    (v : AdmissibleControlL2 ℱ P m) :
    blqCost hw hcoeff.hA hcoeff.hB hcoeff.hC α η M Q Lmat R v_bar ≤
      blqCost hw hcoeff.hA hcoeff.hB hcoeff.hC α η M Q Lmat R v := by
  have hsub := blqCost_sub_eq hw hcoeff hass hham v
  rcases (isBackwardLQAss_iff ℱ P M Q Lmat R).mp hass with ⟨hM, hQ_psd, hL_psd, δ, hδ, hR_pos⟩
  have hM_nn := quadFormIntegral_nonneg (ae_of_all P fun _ ↦ hM.posSemidef)
    ((blqState hw hcoeff.hA hcoeff.hB hcoeff.hC α η v 0 : Lp (Vec n) 2 P) -
      (y_bar 0 : Lp (Vec n) 2 P))
  have hsum_nn : 0 ≤ ∑ k : Fin N, (quadFormIntegral P (Q k)
        (bsdeCondExp ℱ P (blqState hw hcoeff.hA hcoeff.hB hcoeff.hC α η v - y_bar) k) +
      quadFormIntegral P (Lmat k)
        (bsdeCondCov ℱ P hw (blqState hw hcoeff.hA hcoeff.hB hcoeff.hC α η v - y_bar) k) +
      quadFormIntegral P (R k) (v k - v_bar k)) :=
    Finset.sum_nonneg fun k _ ↦ add_nonneg
      (add_nonneg (quadFormIntegral_nonneg (hQ_psd k) _) (quadFormIntegral_nonneg (hL_psd k) _))
      (quadFormIntegral_nonneg
        ((hR_pos k).mono fun _ hω ↦ (posDef_of_sub_smul_one_posSemidef hδ hω).posSemidef) _)
  linarith [hsub, mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) (add_nonneg hM_nn hsum_nn)]

/-- Uniqueness of the optimal control (`thm:4.2`): any control achieving cost at most that of
`v_bar` equals `v_bar`. -/
theorem eq_blqOptimal_of_cost_le [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
    (hw : IsMartingaleDiffSeq ℱ P w) {A B Q Lmat : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    {C : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ} {α : AdaptedStepL2 ℱ P (Vec n)}
    {η : TerminalL2 ℱ P (Vec n)} {M : Matrix (Fin n) (Fin n) ℝ}
    {R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ}
    (hcoeff : IsBackwardLQCoeff ℱ P A B C Q Lmat R) (hass : IsBackwardLQAss ℱ P M Q Lmat R)
    {x_bar y_bar : AdaptedPathL2 ℱ P (Vec n)} {v_bar : AdmissibleControlL2 ℱ P m}
    (hham : IsBackwardLQHamiltonianTriple ℱ P w A B C α η M Q Lmat R x_bar y_bar v_bar)
    {v : AdmissibleControlL2 ℱ P m}
    (hle : blqCost hw hcoeff.hA hcoeff.hB hcoeff.hC α η M Q Lmat R v ≤
      blqCost hw hcoeff.hA hcoeff.hB hcoeff.hC α η M Q Lmat R v_bar) : v = v_bar := by
  have hsub := blqCost_sub_eq hw hcoeff hass hham v
  rcases (isBackwardLQAss_iff ℱ P M Q Lmat R).mp hass with ⟨hM, hQ_psd, hL_psd, δ, hδ, hR_pos⟩
  have hM_nn := quadFormIntegral_nonneg (ae_of_all P fun _ ↦ hM.posSemidef)
    ((blqState hw hcoeff.hA hcoeff.hB hcoeff.hC α η v 0 : Lp (Vec n) 2 P) -
      (y_bar 0 : Lp (Vec n) 2 P))
  have hQ_nn : 0 ≤ ∑ k : Fin N, quadFormIntegral P (Q k)
      (bsdeCondExp ℱ P (blqState hw hcoeff.hA hcoeff.hB hcoeff.hC α η v - y_bar) k) :=
    Finset.sum_nonneg fun k _ ↦ quadFormIntegral_nonneg (hQ_psd k) _
  have hL_nn : 0 ≤ ∑ k : Fin N, quadFormIntegral P (Lmat k)
      (bsdeCondCov ℱ P hw (blqState hw hcoeff.hA hcoeff.hB hcoeff.hC α η v - y_bar) k) :=
    Finset.sum_nonneg fun k _ ↦ quadFormIntegral_nonneg (hL_psd k) _
  have hR_le : ∑ k : Fin N,
      quadFormIntegral P (R k) ((v k : Lp (Vec m) 2 P) - (v_bar k : Lp (Vec m) 2 P)) ≤ 0 := by
    simp only [Finset.sum_add_distrib] at hsub; linarith
  have hzero := eq_zero_of_sum_quadFormIntegral_le_zero
    (fun k ↦ ((isAdaptedEssBounded_iff ℱ P R).mp hcoeff.hR k).2) hδ hR_pos hR_le
  ext k : 1; exact Subtype.ext (sub_eq_zero.mp (hzero k))

/-- Theorem 4.2: Under Assumption 4.2, the Hamiltonian system (`eq:4.17`)
admits a unique solution `(x_bar, y_bar)`, and `v_bar k = R_k⁻¹ C_kᵀ x_bar k` (`eq:4.18`) is the
unique optimal control of Problem (BLQ). -/
theorem blq_solvable_unique [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
    (hw : IsMartingaleDiffSeq ℱ P w) {A B Q Lmat : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    {C : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ} (α : AdaptedStepL2 ℱ P (Vec n))
    (η : TerminalL2 ℱ P (Vec n)) {M : Matrix (Fin n) (Fin n) ℝ}
    {R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ}
    (hcoeff : IsBackwardLQCoeff ℱ P A B C Q Lmat R) (hass : IsBackwardLQAss ℱ P M Q Lmat R) :
    ∃ (z : CoupledPathL2 ℱ P n) (v_bar : AdmissibleControlL2 ℱ P m),
      IsBackwardLQHamiltonianTriple ℱ P w A B C α η M Q Lmat R z.fst z.snd v_bar ∧
      (∀ z' : CoupledPathL2 ℱ P n,
        IsBackwardLQHamiltonianSolution ℱ P w A B C α η M Q Lmat R z'.fst z'.snd → z' = z) ∧
      (∀ {δ : ℝ} (hδ : 0 < δ) (hR_pos : ∀ k : Fin N, ∀ᵐ ω ∂P, (R k ω - δ • 1).PosSemidef),
        v_bar = blqOptimalControl hcoeff.hC hcoeff.hR hδ hR_pos z.fst) ∧
      (∀ v : AdmissibleControlL2 ℱ P m,
        blqCost hw hcoeff.hA hcoeff.hB hcoeff.hC α η M Q Lmat R v_bar ≤
          blqCost hw hcoeff.hA hcoeff.hB hcoeff.hC α η M Q Lmat R v) ∧
      (∀ v : AdmissibleControlL2 ℱ P m,
        blqCost hw hcoeff.hA hcoeff.hB hcoeff.hC α η M Q Lmat R v ≤
          blqCost hw hcoeff.hA hcoeff.hB hcoeff.hC α η M Q Lmat R v_bar → v = v_bar) := by
  obtain ⟨z, ⟨v_bar, hv_bar⟩, hz_uniq⟩ := existsUnique_blqHamiltonianSolution hw α η hcoeff hass
  exact ⟨z, v_bar, hv_bar, hz_uniq,
    fun hδ hR_pos ↦ eq_blqOptimalControl_of_hamiltonianTriple hcoeff.hC hcoeff.hR hδ hR_pos hv_bar,
    fun v ↦ blqOptimal_le_cost hw hcoeff hass hv_bar v,
    fun v hle ↦ eq_blqOptimal_of_cost_le hw hcoeff hass hv_bar hle⟩

end CostComparison

end Papers.arxiv_2410_01749
