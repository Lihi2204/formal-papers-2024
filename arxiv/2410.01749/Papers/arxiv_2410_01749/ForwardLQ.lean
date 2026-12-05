module

public import Papers.arxiv_2410_01749.Continuation
public import Papers.arxiv_2410_01749.LQVariational

/-!
# Forward Linear-Quadratic Optimal Control Problem (`arXiv:2410.01749`)

Formalization of Section 4.1 (`sec:4.1`, `ass:4.1`, `eq:4.1`–`eq:4.8`, repaired `thm:4.1` with
$G \in L^\infty_{\mathcal{F}_{N-1}}(\Omega; \mathbb{S}^n)$) of Zhipeng Niu, Qingxin Meng,
Xun Li, and Maoning Tang,
*Fully Coupled Nonlinear FBS$\Delta$Es: Solvability and LQ Control Insights* (`arXiv:2410.01749`)
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_01749.IsForwardLQCoeff`,
  `Papers.arxiv_2410_01749.IsForwardLQAss`: coefficients and Assumption 4.1 (`ass:4.1`).
* `Papers.arxiv_2410_01749.flqDrift`, `Papers.arxiv_2410_01749.flqDiff`,
  `Papers.arxiv_2410_01749.flqState`, `Papers.arxiv_2410_01749.flqCostOfPath`,
  `Papers.arxiv_2410_01749.flqCost`: linear forward S$\Delta$E (`eq:4.1`) and quadratic cost
  (`eq:4.2`).
* `Papers.arxiv_2410_01749.IsForwardLQHamiltonianTriple`,
  `Papers.arxiv_2410_01749.IsForwardLQHamiltonianSolution`,
  `Papers.arxiv_2410_01749.flqOptimalInitialState`,
  `Papers.arxiv_2410_01749.flqOptimalControl`: stochastic Hamiltonian system (`eq:4.6`) and
  explicit feedback formulas (`eq:4.7`, `eq:4.8`).
* `Papers.arxiv_2410_01749.flqFBSDELambda`, `Papers.arxiv_2410_01749.flqFBSDEPhi`,
  `Papers.arxiv_2410_01749.flqFBSDEF`, `Papers.arxiv_2410_01749.flqFBSDEB`,
  `Papers.arxiv_2410_01749.flqFBSDESigma`: reduced $\mathrm{FBS}\Delta\mathrm{E}$ coefficients
  associated with (`eq:4.6`) (solvability and optimality are in `ForwardLQSolvability.lean`).

## Source correspondence & errata

`FBSDE2500801new.tex` (`arXiv:2410.01749`), Section 4.1
(`sec:4.1`, `ass:4.1`, `eq:4.1`–`eq:4.8`, `thm:4.1`, `eq:4.10`–`eq:411`, lines 1061–1197).
Source erratum: Theorem 4.1 requires $G \in L^\infty_{\mathcal{F}_{N-1}}(\Omega; \mathbb{S}^n)$
rather than $G \in L^2_{\mathcal{F}_{N-1}}(\Omega; \mathbb{S}^n)$.
-/

public section

open MeasureTheory Filter ProbabilityTheory Matrix
open scoped ENNReal NNReal Topology InnerProductSpace BigOperators Matrix.Norms.Elementwise

namespace Papers.arxiv_2410_01749

local notation "Vec" n:max => EuclideanSpace ℝ (Fin n)

/-! ### 1. Problem (FLQ) Coefficients, Assumption 4.1, State Equation, and Criterion -/

section Setup

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N n m : ℕ}
  (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω)

/-- Regularity predicate for Problem (FLQ) coefficients `(A, C, B, D, G, Q, R)` with repaired
$G \in L^\infty_{\mathcal{F}_{N-1}}(\Omega; \mathbb{R}^{n \times n})$. -/
def IsForwardLQCoeff (A C : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (B D : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ) (G : Ω → Matrix (Fin n) (Fin n) ℝ)
    (Q : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ) : Prop :=
  IsAdaptedEssBounded ℱ P A ∧ IsAdaptedEssBounded ℱ P C ∧
  IsAdaptedEssBounded ℱ P B ∧ IsAdaptedEssBounded ℱ P D ∧
  IsTerminalEssBounded ℱ P G ∧ IsAdaptedEssBounded ℱ P Q ∧ IsAdaptedEssBounded ℱ P R

/-- Definitional equality for `IsForwardLQCoeff`. -/
theorem isForwardLQCoeff_def (A C : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (B D : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ) (G : Ω → Matrix (Fin n) (Fin n) ℝ)
    (Q : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ) :
    IsForwardLQCoeff ℱ P A C B D G Q R =
      (IsAdaptedEssBounded ℱ P A ∧ IsAdaptedEssBounded ℱ P C ∧
       IsAdaptedEssBounded ℱ P B ∧ IsAdaptedEssBounded ℱ P D ∧
       IsTerminalEssBounded ℱ P G ∧ IsAdaptedEssBounded ℱ P Q ∧
       IsAdaptedEssBounded ℱ P R) := by rfl

/-- Characterization equivalence for `IsForwardLQCoeff`. -/
@[simp, grind =] theorem isForwardLQCoeff_iff (A C : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (B D : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ) (G : Ω → Matrix (Fin n) (Fin n) ℝ)
    (Q : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ) :
    IsForwardLQCoeff ℱ P A C B D G Q R ↔
      IsAdaptedEssBounded ℱ P A ∧ IsAdaptedEssBounded ℱ P C ∧
      IsAdaptedEssBounded ℱ P B ∧ IsAdaptedEssBounded ℱ P D ∧
      IsTerminalEssBounded ℱ P G ∧ IsAdaptedEssBounded ℱ P Q ∧
      IsAdaptedEssBounded ℱ P R := by rfl

section Projections
variable {ℱ P}
variable {A C : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
  {B D : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ} {G : Ω → Matrix (Fin n) (Fin n) ℝ}
  {Q : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ} {R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ}

/-- Projection of `IsAdaptedEssBounded` on `A`. -/
theorem IsForwardLQCoeff.adaptedA (h : IsForwardLQCoeff ℱ P A C B D G Q R) :
    IsAdaptedEssBounded ℱ P A := ((isForwardLQCoeff_iff ℱ P A C B D G Q R).mp h).1
/-- Projection of `IsAdaptedEssBounded` on `C`. -/
theorem IsForwardLQCoeff.adaptedC (h : IsForwardLQCoeff ℱ P A C B D G Q R) :
    IsAdaptedEssBounded ℱ P C := ((isForwardLQCoeff_iff ℱ P A C B D G Q R).mp h).2.1
/-- Projection of `IsAdaptedEssBounded` on `B`. -/
theorem IsForwardLQCoeff.adaptedB (h : IsForwardLQCoeff ℱ P A C B D G Q R) :
    IsAdaptedEssBounded ℱ P B := ((isForwardLQCoeff_iff ℱ P A C B D G Q R).mp h).2.2.1
/-- Projection of `IsAdaptedEssBounded` on `D`. -/
theorem IsForwardLQCoeff.adaptedD (h : IsForwardLQCoeff ℱ P A C B D G Q R) :
    IsAdaptedEssBounded ℱ P D := ((isForwardLQCoeff_iff ℱ P A C B D G Q R).mp h).2.2.2.1
/-- Projection of `IsTerminalEssBounded` on `G`. -/
theorem IsForwardLQCoeff.terminalG (h : IsForwardLQCoeff ℱ P A C B D G Q R) :
    IsTerminalEssBounded ℱ P G := ((isForwardLQCoeff_iff ℱ P A C B D G Q R).mp h).2.2.2.2.1
/-- Projection of `IsAdaptedEssBounded` on `Q`. -/
theorem IsForwardLQCoeff.adaptedQ (h : IsForwardLQCoeff ℱ P A C B D G Q R) :
    IsAdaptedEssBounded ℱ P Q := ((isForwardLQCoeff_iff ℱ P A C B D G Q R).mp h).2.2.2.2.2.1
/-- Projection of `IsAdaptedEssBounded` on `R`. -/
theorem IsForwardLQCoeff.adaptedR (h : IsForwardLQCoeff ℱ P A C B D G Q R) :
    IsAdaptedEssBounded ℱ P R := ((isForwardLQCoeff_iff ℱ P A C B D G Q R).mp h).2.2.2.2.2.2
end Projections

/-- Assumption 4.1 (`ass:4.1`) for Problem (FLQ): `M ≻ 0`, `G ≥ 0`, `Q ≥ 0`, and
`R - δ • 1 ≥ 0` for some `δ > 0`. -/
def IsForwardLQAss (_ℱ : Filtration (Fin N) mΩ) (P : Measure Ω) (M : Matrix (Fin n) (Fin n) ℝ)
    (G : Ω → Matrix (Fin n) (Fin n) ℝ) (Q : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ) : Prop :=
  M.PosDef ∧ (∀ᵐ ω ∂P, (G ω).PosSemidef) ∧ (∀ k : Fin N, ∀ᵐ ω ∂P, (Q k ω).PosSemidef) ∧
  ∃ δ : ℝ, 0 < δ ∧ ∀ k : Fin N, ∀ᵐ ω ∂P, (R k ω - δ • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef

/-- Definitional equality for `IsForwardLQAss`. -/
theorem isForwardLQAss_def (_ℱ : Filtration (Fin N) mΩ) (P : Measure Ω)
    (M : Matrix (Fin n) (Fin n) ℝ) (G : Ω → Matrix (Fin n) (Fin n) ℝ)
    (Q : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) (R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ) :
    IsForwardLQAss _ℱ P M G Q R =
      (M.PosDef ∧ (∀ᵐ ω ∂P, (G ω).PosSemidef) ∧
       (∀ k : Fin N, ∀ᵐ ω ∂P, (Q k ω).PosSemidef) ∧
       ∃ δ : ℝ, 0 < δ ∧ ∀ k : Fin N, ∀ᵐ ω ∂P,
         (R k ω - δ • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef) := by rfl

/-- Characterization equivalence for `IsForwardLQAss`. -/
@[simp, grind =] theorem isForwardLQAss_iff (_ℱ : Filtration (Fin N) mΩ) (P : Measure Ω)
    (M : Matrix (Fin n) (Fin n) ℝ) (G : Ω → Matrix (Fin n) (Fin n) ℝ)
    (Q : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) (R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ) :
    IsForwardLQAss _ℱ P M G Q R ↔
      M.PosDef ∧ (∀ᵐ ω ∂P, (G ω).PosSemidef) ∧
      (∀ k : Fin N, ∀ᵐ ω ∂P, (Q k ω).PosSemidef) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ k : Fin N, ∀ᵐ ω ∂P,
        (R k ω - δ • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef := by rfl

/-- Forward drift of Problem (FLQ) state equation (`eq:4.1`). -/
noncomputable def flqDrift (A : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ) (b : AdaptedStepL2 ℱ P (Vec n))
    (u : AdmissibleControlL2 ℱ P m) (k : Fin N) (ω : Ω) (x : Vec n) : Vec n :=
  euclMul (A k ω) x + euclMul (B k ω) ((u k : Lp (Vec m) 2 P) ω) + ((b k : Lp (Vec n) 2 P) ω)

/-- Definitional equality for `flqDrift`. -/
theorem flqDrift_def (A : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ) (b : AdaptedStepL2 ℱ P (Vec n))
    (u : AdmissibleControlL2 ℱ P m) :
    flqDrift ℱ P A B b u = fun k ω x ↦
      euclMul (A k ω) x + euclMul (B k ω) ((u k : Lp (Vec m) 2 P) ω) +
        ((b k : Lp (Vec n) 2 P) ω) := by rfl

/-- Pointwise evaluation for `flqDrift`. -/
@[simp, grind =] theorem flqDrift_apply (A : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ) (b : AdaptedStepL2 ℱ P (Vec n))
    (u : AdmissibleControlL2 ℱ P m) (k : Fin N) (ω : Ω) (x : Vec n) :
    flqDrift ℱ P A B b u k ω x =
      euclMul (A k ω) x + euclMul (B k ω) ((u k : Lp (Vec m) 2 P) ω) +
        ((b k : Lp (Vec n) 2 P) ω) := by rfl

/-- Forward diffusion of Problem (FLQ) state equation (`eq:4.1`). -/
noncomputable def flqDiff (C : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ) (σ : AdaptedStepL2 ℱ P (Vec n))
    (u : AdmissibleControlL2 ℱ P m) (k : Fin N) (ω : Ω) (x : Vec n) : Vec n :=
  euclMul (C k ω) x + euclMul (D k ω) ((u k : Lp (Vec m) 2 P) ω) + ((σ k : Lp (Vec n) 2 P) ω)

/-- Definitional equality for `flqDiff`. -/
theorem flqDiff_def (C : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ) (σ : AdaptedStepL2 ℱ P (Vec n))
    (u : AdmissibleControlL2 ℱ P m) :
    flqDiff ℱ P C D σ u = fun k ω x ↦
      euclMul (C k ω) x + euclMul (D k ω) ((u k : Lp (Vec m) 2 P) ω) +
        ((σ k : Lp (Vec n) 2 P) ω) := by rfl

/-- Pointwise evaluation for `flqDiff`. -/
@[simp, grind =] theorem flqDiff_apply (C : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ) (σ : AdaptedStepL2 ℱ P (Vec n))
    (u : AdmissibleControlL2 ℱ P m) (k : Fin N) (ω : Ω) (x : Vec n) :
    flqDiff ℱ P C D σ u k ω x =
      euclMul (C k ω) x + euclMul (D k ω) ((u k : Lp (Vec m) 2 P) ω) +
        ((σ k : Lp (Vec n) 2 P) ω) := by rfl

private lemma aesm_euclMul_vec {l₁ l₂ : ℕ} {j : Fin (N + 1)}
    {M : Ω → Matrix (Fin l₁) (Fin l₂) ℝ}
    (hMm : AEStronglyMeasurable[shiftedFiltration ℱ j] M P)
    {v : Ω → Vec l₂} (hv : AEStronglyMeasurable[shiftedFiltration ℱ j] v P) :
    AEStronglyMeasurable[shiftedFiltration ℱ j] (fun ω ↦ euclMul (M ω) (v ω)) P :=
  continuous_euclMul.comp_aestronglyMeasurable (hMm.prodMk hv)

/-- `(flqDrift, flqDiff)` satisfies `IsLipschitzSDEDriver` for every admissible control `u`. -/
theorem exists_isLipschitzSDEDriver_flq {A C : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    {B D : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ}
    (hA : IsAdaptedEssBounded ℱ P A) (hC : IsAdaptedEssBounded ℱ P C)
    (hB : IsAdaptedEssBounded ℱ P B) (hD : IsAdaptedEssBounded ℱ P D)
    (b σ : AdaptedStepL2 ℱ P (Vec n)) (u : AdmissibleControlL2 ℱ P m) :
    ∃ L > 0, IsLipschitzSDEDriver ℱ P (flqDrift ℱ P A B b u) (flqDiff ℱ P C D σ u) L := by
  obtain ⟨CA, _, hCA⟩ := exists_ae_frobeniusNorm_le_of_adapted hA
  obtain ⟨CC, _, hCC⟩ := exists_ae_frobeniusNorm_le_of_adapted hC
  let L : ℝ := max CA CC + 1
  have hL : 0 < L := by positivity
  refine ⟨L, hL, (isLipschitzSDEDriver_iff _ _ _ _ _).mpr
    ⟨hL, fun k x ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩⟩
  · refine ⟨?_, ?_⟩
    · exact ((aesm_euclMul_vec ℱ P ((isAdaptedEssBounded_iff ℱ P A).mp hA k).1
        stronglyMeasurable_const.aestronglyMeasurable).add
        (aesm_euclMul_vec ℱ P ((isAdaptedEssBounded_iff ℱ P B).mp hB k).1
          (lpMeas.aestronglyMeasurable (u k)))).add (lpMeas.aestronglyMeasurable (b k))
    · exact ((aesm_euclMul_vec ℱ P ((isAdaptedEssBounded_iff ℱ P C).mp hC k).1
        stronglyMeasurable_const.aestronglyMeasurable).add
        (aesm_euclMul_vec ℱ P ((isAdaptedEssBounded_iff ℱ P D).mp hD k).1
          (lpMeas.aestronglyMeasurable (u k)))).add (lpMeas.aestronglyMeasurable (σ k))
  · refine ⟨?_, ?_⟩
    · refine ((Lp.memLp (sliceL2_mulVec_adapted ℱ P hB k (u k) : Lp (Vec n) 2 P)).add
        (Lp.memLp (b k : Lp (Vec n) 2 P))).ae_eq ?_
      filter_upwards [coeFn_sliceL2_mulVec_adapted ℱ P hB k (u k)] with ω hω
      simp only [Pi.add_apply, flqDrift_apply, euclMul_zero_right, zero_add]; rw [hω]
    · refine ((Lp.memLp (sliceL2_mulVec_adapted ℱ P hD k (u k) : Lp (Vec n) 2 P)).add
        (Lp.memLp (σ k : Lp (Vec n) 2 P))).ae_eq ?_
      filter_upwards [coeFn_sliceL2_mulVec_adapted ℱ P hD k (u k)] with ω hω
      simp only [Pi.add_apply, flqDiff_apply, euclMul_zero_right, zero_add]; rw [hω]
  · filter_upwards [hCA k, hCC k] with ω hAω hCω x₁ x₂
    have hd : flqDrift ℱ P A B b u k ω x₁ - flqDrift ℱ P A B b u k ω x₂ =
        euclMul (A k ω) (x₁ - x₂) := by
      simp only [flqDrift_apply, euclMul_sub_right]; abel
    have hs : flqDiff ℱ P C D σ u k ω x₁ - flqDiff ℱ P C D σ u k ω x₂ =
        euclMul (C k ω) (x₁ - x₂) := by
      simp only [flqDiff_apply, euclMul_sub_right]; abel
    rw [hd, hs]
    exact ⟨(norm_euclMul_le _ _).trans <| mul_le_mul_of_nonneg_right
        (hAω.trans ((le_max_left CA CC).trans (by linarith))) (norm_nonneg _),
      (norm_euclMul_le _ _).trans <| mul_le_mul_of_nonneg_right
        (hCω.trans ((le_max_right CA CC).trans (by linarith))) (norm_nonneg _)⟩

end Setup

section StateAndCost

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N n m : ℕ}
  (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω) [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
  (hw : IsMartingaleDiffSeq ℱ P w) {A C : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
  {B D : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ}
  (hA : IsAdaptedEssBounded ℱ P A) (hC : IsAdaptedEssBounded ℱ P C)
  (hB : IsAdaptedEssBounded ℱ P B) (hD : IsAdaptedEssBounded ℱ P D)
  (b σ : AdaptedStepL2 ℱ P (Vec n))

/-- Unique adapted $L^2$ state trajectory $x(\cdot)$ of (`eq:4.1`) for initial state `ξ` and
admissible control `u`. -/
noncomputable def flqState (ξ : Vec n) (u : AdmissibleControlL2 ℱ P m) :
    AdaptedPathL2 ℱ P (Vec n) :=
  sdeSolution hw (Classical.choose_spec (exists_isLipschitzSDEDriver_flq ℱ P hA hC hB hD b σ u)).2 ξ

/-- `flqState` solves the forward S$\Delta$E (`eq:4.1`). -/
theorem flqState_isSDESolution (ξ : Vec n) (u : AdmissibleControlL2 ℱ P m) :
    IsSDESolution ℱ P w (flqDrift ℱ P A B b u) (flqDiff ℱ P C D σ u) ξ
      (flqState ℱ P hw hA hC hB hD b σ ξ u) :=
  sdeSolution_isSDESolution hw _ ξ

/-- Every adapted $L^2$ solution of (`eq:4.1`) coincides with `flqState`. -/
theorem eq_flqState_of_isSDESolution {ξ : Vec n} {u : AdmissibleControlL2 ℱ P m}
    {x : AdaptedPathL2 ℱ P (Vec n)}
    (hx : IsSDESolution ℱ P w (flqDrift ℱ P A B b u) (flqDiff ℱ P C D σ u) ξ x) :
    x = flqState ℱ P hw hA hC hB hD b σ ξ u :=
  eq_sdeSolution_of_isSDESolution hw
    (Classical.choose_spec (exists_isLipschitzSDEDriver_flq ℱ P hA hC hB hD b σ u)).2 hx

include hw hA hC hB hD in
/-- Existence and uniqueness of the forward S$\Delta$E state trajectory (`eq:4.1`). -/
theorem existsUnique_flqState (ξ : Vec n) (u : AdmissibleControlL2 ℱ P m) :
    ∃! x : AdaptedPathL2 ℱ P (Vec n),
      IsSDESolution ℱ P w (flqDrift ℱ P A B b u) (flqDiff ℱ P C D σ u) ξ x :=
  existsUnique_sde_solution hw
    (Classical.choose_spec (exists_isLipschitzSDEDriver_flq ℱ P hA hC hB hD b σ u)).2 ξ

end StateAndCost

section CostDefs

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N n m : ℕ}
  (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω)

/-- Quadratic criterion functional (`eq:4.2`) evaluated along a state path `x` and control `u`. -/
noncomputable def flqCostOfPath (M : Matrix (Fin n) (Fin n) ℝ) (G : Ω → Matrix (Fin n) (Fin n) ℝ)
    (Q : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) (R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ)
    (x : AdaptedPathL2 ℱ P (Vec n)) (u : AdmissibleControlL2 ℱ P m) : ℝ :=
  (1 / 2 : ℝ) *
    (quadFormIntegral P (fun _ ↦ M) (x 0 : Lp (Vec n) 2 P) +
      quadFormIntegral P G (x (Fin.last N) : Lp (Vec n) 2 P) +
      ∑ k : Fin N,
        (quadFormIntegral P (Q k) (x k.castSucc : Lp (Vec n) 2 P) +
          quadFormIntegral P (R k) (u k : Lp (Vec m) 2 P)))

/-- Definitional equality for `flqCostOfPath`. -/
theorem flqCostOfPath_def (M : Matrix (Fin n) (Fin n) ℝ) (G : Ω → Matrix (Fin n) (Fin n) ℝ)
    (Q : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) (R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ)
    (x : AdaptedPathL2 ℱ P (Vec n)) (u : AdmissibleControlL2 ℱ P m) :
    flqCostOfPath ℱ P M G Q R x u =
      (1 / 2 : ℝ) *
        (quadFormIntegral P (fun _ ↦ M) (x 0 : Lp (Vec n) 2 P) +
          quadFormIntegral P G (x (Fin.last N) : Lp (Vec n) 2 P) +
          ∑ k : Fin N,
            (quadFormIntegral P (Q k) (x k.castSucc : Lp (Vec n) 2 P) +
              quadFormIntegral P (R k) (u k : Lp (Vec m) 2 P))) := by rfl

/-- Problem (FLQ) quadratic cost `J(0; ξ, u)` (`eq:4.2`) along `x = flqState ... ξ u`. -/
noncomputable def flqCost [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
    (hw : IsMartingaleDiffSeq ℱ P w) {A C : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    {B D : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ}
    (hA : IsAdaptedEssBounded ℱ P A) (hC : IsAdaptedEssBounded ℱ P C)
    (hB : IsAdaptedEssBounded ℱ P B) (hD : IsAdaptedEssBounded ℱ P D)
    (b σ : AdaptedStepL2 ℱ P (Vec n)) (M : Matrix (Fin n) (Fin n) ℝ)
    (G : Ω → Matrix (Fin n) (Fin n) ℝ) (Q : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ) (ξ : Vec n) (u : AdmissibleControlL2 ℱ P m) :
    ℝ :=
  flqCostOfPath ℱ P M G Q R (flqState ℱ P hw hA hC hB hD b σ ξ u) u

/-- Definitional equality for `flqCost`. -/
theorem flqCost_def [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
    (hw : IsMartingaleDiffSeq ℱ P w) {A C : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    {B D : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ}
    (hA : IsAdaptedEssBounded ℱ P A) (hC : IsAdaptedEssBounded ℱ P C)
    (hB : IsAdaptedEssBounded ℱ P B) (hD : IsAdaptedEssBounded ℱ P D)
    (b σ : AdaptedStepL2 ℱ P (Vec n)) (M : Matrix (Fin n) (Fin n) ℝ)
    (G : Ω → Matrix (Fin n) (Fin n) ℝ) (Q : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ) (ξ : Vec n) (u : AdmissibleControlL2 ℱ P m) :
    flqCost ℱ P hw hA hC hB hD b σ M G Q R ξ u =
      flqCostOfPath ℱ P M G Q R (flqState ℱ P hw hA hC hB hD b σ ξ u) u := by rfl

end CostDefs

/-! ### 2. Stochastic Hamiltonian System (`eq:4.6`) and Reduction to FBS$\Delta$E (`thm:4.1`) -/

section HamiltonianAndReduction

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N n m : ℕ}
  (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω)

/-- Stochastic Hamiltonian system (`eq:4.6`) for `(x_bar, y_bar, u_bar)`. -/
def IsForwardLQHamiltonianTriple (w : Fin N → Ω → ℝ)
    (A C : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (B D : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ) (b σ : AdaptedStepL2 ℱ P (Vec n))
    (M : Matrix (Fin n) (Fin n) ℝ) (G : Ω → Matrix (Fin n) (Fin n) ℝ)
    (Q : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) (R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ)
    (x_bar y_bar : AdaptedPathL2 ℱ P (Vec n)) (u_bar : AdmissibleControlL2 ℱ P m) : Prop :=
  (∀ k : Fin N, ((x_bar k.succ : Lp (Vec n) 2 P) : Ω → _) =ᵐ[P] fun ω ↦
    flqDrift ℱ P A B b u_bar k ω ((x_bar k.castSucc : Lp (Vec n) 2 P) ω) +
      w k ω • flqDiff ℱ P C D σ u_bar k ω ((x_bar k.castSucc : Lp (Vec n) 2 P) ω)) ∧
  (∀ k : Fin N, ((y_bar k.castSucc : Lp (Vec n) 2 P) : Ω → _) =ᵐ[P] fun ω ↦
    euclMul (A k ω)ᵀ (P[((y_bar k.succ : Lp (Vec n) 2 P) : Ω → _) |
        shiftedFiltration ℱ k.castSucc] ω) +
      euclMul (C k ω)ᵀ (P[fun ω' ↦ w k ω' • (y_bar k.succ : Lp (Vec n) 2 P) ω' |
        shiftedFiltration ℱ k.castSucc] ω) +
      euclMul (Q k ω) ((x_bar k.castSucc : Lp (Vec n) 2 P) ω)) ∧
  (((x_bar 0 : Lp (Vec n) 2 P) : Ω → _) =ᵐ[P] fun ω ↦
    -euclMul M⁻¹ ((y_bar 0 : Lp (Vec n) 2 P) ω)) ∧
  (((y_bar (Fin.last N) : Lp (Vec n) 2 P) : Ω → _) =ᵐ[P] fun ω ↦
    euclMul (G ω) ((x_bar (Fin.last N) : Lp (Vec n) 2 P) ω)) ∧
  (∀ k : Fin N, (fun ω ↦
    euclMul (B k ω)ᵀ (P[((y_bar k.succ : Lp (Vec n) 2 P) : Ω → _) |
        shiftedFiltration ℱ k.castSucc] ω) +
      euclMul (D k ω)ᵀ (P[fun ω' ↦ w k ω' • (y_bar k.succ : Lp (Vec n) 2 P) ω' |
        shiftedFiltration ℱ k.castSucc] ω) +
      euclMul (R k ω) ((u_bar k : Lp (Vec m) 2 P) ω)) =ᵐ[P] 0)

/-- Definitional equality for `IsForwardLQHamiltonianTriple`. -/
theorem isForwardLQHamiltonianTriple_def (w : Fin N → Ω → ℝ)
    (A C : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (B D : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ) (b σ : AdaptedStepL2 ℱ P (Vec n))
    (M : Matrix (Fin n) (Fin n) ℝ) (G : Ω → Matrix (Fin n) (Fin n) ℝ)
    (Q : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) (R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ)
    (x_bar y_bar : AdaptedPathL2 ℱ P (Vec n)) (u_bar : AdmissibleControlL2 ℱ P m) :
    IsForwardLQHamiltonianTriple ℱ P w A C B D b σ M G Q R x_bar y_bar u_bar =
      ((∀ k : Fin N, ((x_bar k.succ : Lp (Vec n) 2 P) : Ω → _) =ᵐ[P] fun ω ↦
        flqDrift ℱ P A B b u_bar k ω ((x_bar k.castSucc : Lp (Vec n) 2 P) ω) +
          w k ω • flqDiff ℱ P C D σ u_bar k ω ((x_bar k.castSucc : Lp (Vec n) 2 P) ω)) ∧
      (∀ k : Fin N, ((y_bar k.castSucc : Lp (Vec n) 2 P) : Ω → _) =ᵐ[P] fun ω ↦
        euclMul (A k ω)ᵀ (P[((y_bar k.succ : Lp (Vec n) 2 P) : Ω → _) |
            shiftedFiltration ℱ k.castSucc] ω) +
          euclMul (C k ω)ᵀ (P[fun ω' ↦ w k ω' • (y_bar k.succ : Lp (Vec n) 2 P) ω' |
            shiftedFiltration ℱ k.castSucc] ω) +
          euclMul (Q k ω) ((x_bar k.castSucc : Lp (Vec n) 2 P) ω)) ∧
      (((x_bar 0 : Lp (Vec n) 2 P) : Ω → _) =ᵐ[P] fun ω ↦
        -euclMul M⁻¹ ((y_bar 0 : Lp (Vec n) 2 P) ω)) ∧
      (((y_bar (Fin.last N) : Lp (Vec n) 2 P) : Ω → _) =ᵐ[P] fun ω ↦
        euclMul (G ω) ((x_bar (Fin.last N) : Lp (Vec n) 2 P) ω)) ∧
      (∀ k : Fin N, (fun ω ↦
        euclMul (B k ω)ᵀ (P[((y_bar k.succ : Lp (Vec n) 2 P) : Ω → _) |
            shiftedFiltration ℱ k.castSucc] ω) +
          euclMul (D k ω)ᵀ (P[fun ω' ↦ w k ω' • (y_bar k.succ : Lp (Vec n) 2 P) ω' |
            shiftedFiltration ℱ k.castSucc] ω) +
          euclMul (R k ω) ((u_bar k : Lp (Vec m) 2 P) ω)) =ᵐ[P] 0)) := by rfl

/-- Characterization equivalence for `IsForwardLQHamiltonianTriple`. -/
@[simp, grind =] theorem isForwardLQHamiltonianTriple_iff (w : Fin N → Ω → ℝ)
    (A C : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (B D : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ) (b σ : AdaptedStepL2 ℱ P (Vec n))
    (M : Matrix (Fin n) (Fin n) ℝ) (G : Ω → Matrix (Fin n) (Fin n) ℝ)
    (Q : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) (R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ)
    (x_bar y_bar : AdaptedPathL2 ℱ P (Vec n)) (u_bar : AdmissibleControlL2 ℱ P m) :
    IsForwardLQHamiltonianTriple ℱ P w A C B D b σ M G Q R x_bar y_bar u_bar ↔
      (∀ k : Fin N, ((x_bar k.succ : Lp (Vec n) 2 P) : Ω → _) =ᵐ[P] fun ω ↦
        flqDrift ℱ P A B b u_bar k ω ((x_bar k.castSucc : Lp (Vec n) 2 P) ω) +
          w k ω • flqDiff ℱ P C D σ u_bar k ω ((x_bar k.castSucc : Lp (Vec n) 2 P) ω)) ∧
      (∀ k : Fin N, ((y_bar k.castSucc : Lp (Vec n) 2 P) : Ω → _) =ᵐ[P] fun ω ↦
        euclMul (A k ω)ᵀ (P[((y_bar k.succ : Lp (Vec n) 2 P) : Ω → _) |
            shiftedFiltration ℱ k.castSucc] ω) +
          euclMul (C k ω)ᵀ (P[fun ω' ↦ w k ω' • (y_bar k.succ : Lp (Vec n) 2 P) ω' |
            shiftedFiltration ℱ k.castSucc] ω) +
          euclMul (Q k ω) ((x_bar k.castSucc : Lp (Vec n) 2 P) ω)) ∧
      (((x_bar 0 : Lp (Vec n) 2 P) : Ω → _) =ᵐ[P] fun ω ↦
        -euclMul M⁻¹ ((y_bar 0 : Lp (Vec n) 2 P) ω)) ∧
      (((y_bar (Fin.last N) : Lp (Vec n) 2 P) : Ω → _) =ᵐ[P] fun ω ↦
        euclMul (G ω) ((x_bar (Fin.last N) : Lp (Vec n) 2 P) ω)) ∧
      (∀ k : Fin N, (fun ω ↦
        euclMul (B k ω)ᵀ (P[((y_bar k.succ : Lp (Vec n) 2 P) : Ω → _) |
            shiftedFiltration ℱ k.castSucc] ω) +
          euclMul (D k ω)ᵀ (P[fun ω' ↦ w k ω' • (y_bar k.succ : Lp (Vec n) 2 P) ω' |
            shiftedFiltration ℱ k.castSucc] ω) +
          euclMul (R k ω) ((u_bar k : Lp (Vec m) 2 P) ω)) =ᵐ[P] 0) := by rfl

/-- Existence of a control completing `(x_bar, y_bar)` to a Hamiltonian triple (`eq:4.6`). -/
def IsForwardLQHamiltonianSolution (w : Fin N → Ω → ℝ)
    (A C : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (B D : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ) (b σ : AdaptedStepL2 ℱ P (Vec n))
    (M : Matrix (Fin n) (Fin n) ℝ) (G : Ω → Matrix (Fin n) (Fin n) ℝ)
    (Q : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) (R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ)
    (x_bar y_bar : AdaptedPathL2 ℱ P (Vec n)) : Prop :=
  ∃ u_bar : AdmissibleControlL2 ℱ P m,
    IsForwardLQHamiltonianTriple ℱ P w A C B D b σ M G Q R x_bar y_bar u_bar

/-- Definitional equality for `IsForwardLQHamiltonianSolution`. -/
theorem isForwardLQHamiltonianSolution_def (w : Fin N → Ω → ℝ)
    (A C : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (B D : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ) (b σ : AdaptedStepL2 ℱ P (Vec n))
    (M : Matrix (Fin n) (Fin n) ℝ) (G : Ω → Matrix (Fin n) (Fin n) ℝ)
    (Q : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) (R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ)
    (x_bar y_bar : AdaptedPathL2 ℱ P (Vec n)) :
    IsForwardLQHamiltonianSolution ℱ P w A C B D b σ M G Q R x_bar y_bar =
      (∃ u_bar : AdmissibleControlL2 ℱ P m,
        IsForwardLQHamiltonianTriple ℱ P w A C B D b σ M G Q R x_bar y_bar u_bar) := by rfl

/-- Characterization equivalence for `IsForwardLQHamiltonianSolution`. -/
@[simp, grind =] theorem isForwardLQHamiltonianSolution_iff (w : Fin N → Ω → ℝ)
    (A C : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (B D : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ) (b σ : AdaptedStepL2 ℱ P (Vec n))
    (M : Matrix (Fin n) (Fin n) ℝ) (G : Ω → Matrix (Fin n) (Fin n) ℝ)
    (Q : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) (R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ)
    (x_bar y_bar : AdaptedPathL2 ℱ P (Vec n)) :
    IsForwardLQHamiltonianSolution ℱ P w A C B D b σ M G Q R x_bar y_bar ↔
      ∃ u_bar : AdmissibleControlL2 ℱ P m,
        IsForwardLQHamiltonianTriple ℱ P w A C B D b σ M G Q R x_bar y_bar u_bar := by rfl

/-- Reduced FBS$\Delta$E initial coupling $\Lambda(y_0) = -M^{-1} y_0$. -/
noncomputable def flqFBSDELambda (M : Matrix (Fin n) (Fin n) ℝ) (y₀ : Vec n) : Vec n :=
  -euclMul M⁻¹ y₀
/-- Definitional equality for `flqFBSDELambda`. -/
theorem flqFBSDELambda_def (M : Matrix (Fin n) (Fin n) ℝ) :
    flqFBSDELambda M = fun y₀ ↦ -euclMul M⁻¹ y₀ := by rfl
/-- Pointwise evaluation for `flqFBSDELambda`. -/
@[simp, grind =] theorem flqFBSDELambda_apply (M : Matrix (Fin n) (Fin n) ℝ) (y₀ : Vec n) :
    flqFBSDELambda M y₀ = -euclMul M⁻¹ y₀ := by rfl

/-- Reduced FBS$\Delta$E terminal coupling $\Phi(\omega, x_N) = G(\omega) x_N$. -/
noncomputable def flqFBSDEPhi (G : Ω → Matrix (Fin n) (Fin n) ℝ) (ω : Ω) (xN : Vec n) : Vec n :=
  euclMul (G ω) xN
/-- Definitional equality for `flqFBSDEPhi`. -/
theorem flqFBSDEPhi_def (G : Ω → Matrix (Fin n) (Fin n) ℝ) :
    flqFBSDEPhi G = fun ω xN ↦ euclMul (G ω) xN := by rfl
/-- Pointwise evaluation for `flqFBSDEPhi`. -/
@[simp, grind =] theorem flqFBSDEPhi_apply (G : Ω → Matrix (Fin n) (Fin n) ℝ) (ω : Ω)
    (xN : Vec n) : flqFBSDEPhi G ω xN = euclMul (G ω) xN := by rfl

/-- Reduced FBS$\Delta$E backward driver $f(k, \omega, x, y', z') = -(A_k^\top y' + C_k^\top z' +
Q_k x)$ matching the sign convention `y_k = -f` of `IsFBSDESolution`. -/
noncomputable def flqFBSDEF (A C Q : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) (k : Fin N) (ω : Ω)
    (x y' z' : Vec n) : Vec n :=
  -(euclMul (A k ω)ᵀ y' + euclMul (C k ω)ᵀ z' + euclMul (Q k ω) x)
/-- Definitional equality for `flqFBSDEF`. -/
theorem flqFBSDEF_def (A C Q : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) :
    flqFBSDEF A C Q = fun k ω x y' z' ↦
      -(euclMul (A k ω)ᵀ y' + euclMul (C k ω)ᵀ z' + euclMul (Q k ω) x) := by rfl
/-- Pointwise evaluation for `flqFBSDEF`. -/
@[simp, grind =] theorem flqFBSDEF_apply (A C Q : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (k : Fin N) (ω : Ω) (x y' z' : Vec n) :
    flqFBSDEF A C Q k ω x y' z' =
      -(euclMul (A k ω)ᵀ y' + euclMul (C k ω)ᵀ z' + euclMul (Q k ω) x) := by rfl

/-- Reduced FBS$\Delta$E forward drift after substituting (`eq:4.8`). -/
noncomputable def flqFBSDEB (A : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (B D : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ) (R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ)
    (b : AdaptedStepL2 ℱ P (Vec n)) (k : Fin N) (ω : Ω) (x y' z' : Vec n) : Vec n :=
  euclMul (A k ω) x -
    euclMul (B k ω) (euclMul (R k ω)⁻¹ (euclMul (B k ω)ᵀ y' + euclMul (D k ω)ᵀ z')) +
    ((b k : Lp (Vec n) 2 P) ω)
/-- Definitional equality for `flqFBSDEB`. -/
theorem flqFBSDEB_def (A : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (B D : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ) (R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ)
    (b : AdaptedStepL2 ℱ P (Vec n)) :
    flqFBSDEB ℱ P A B D R b = fun k ω x y' z' ↦ euclMul (A k ω) x -
      euclMul (B k ω) (euclMul (R k ω)⁻¹ (euclMul (B k ω)ᵀ y' + euclMul (D k ω)ᵀ z')) +
      ((b k : Lp (Vec n) 2 P) ω) := by rfl
/-- Pointwise evaluation for `flqFBSDEB`. -/
@[simp, grind =] theorem flqFBSDEB_apply (A : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (B D : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ) (R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ)
    (b : AdaptedStepL2 ℱ P (Vec n)) (k : Fin N) (ω : Ω) (x y' z' : Vec n) :
    flqFBSDEB ℱ P A B D R b k ω x y' z' = euclMul (A k ω) x -
      euclMul (B k ω) (euclMul (R k ω)⁻¹ (euclMul (B k ω)ᵀ y' + euclMul (D k ω)ᵀ z')) +
      ((b k : Lp (Vec n) 2 P) ω) := by rfl

/-- Reduced FBS$\Delta$E forward diffusion after substituting (`eq:4.8`). -/
noncomputable def flqFBSDESigma (C : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (B D : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ) (R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ)
    (σ : AdaptedStepL2 ℱ P (Vec n)) (k : Fin N) (ω : Ω) (x y' z' : Vec n) : Vec n :=
  euclMul (C k ω) x -
    euclMul (D k ω) (euclMul (R k ω)⁻¹ (euclMul (B k ω)ᵀ y' + euclMul (D k ω)ᵀ z')) +
    ((σ k : Lp (Vec n) 2 P) ω)
/-- Definitional equality for `flqFBSDESigma`. -/
theorem flqFBSDESigma_def (C : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (B D : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ) (R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ)
    (σ : AdaptedStepL2 ℱ P (Vec n)) :
    flqFBSDESigma ℱ P C B D R σ = fun k ω x y' z' ↦ euclMul (C k ω) x -
      euclMul (D k ω) (euclMul (R k ω)⁻¹ (euclMul (B k ω)ᵀ y' + euclMul (D k ω)ᵀ z')) +
      ((σ k : Lp (Vec n) 2 P) ω) := by rfl
/-- Pointwise evaluation for `flqFBSDESigma`. -/
@[simp, grind =] theorem flqFBSDESigma_apply (C : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (B D : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ) (R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ)
    (σ : AdaptedStepL2 ℱ P (Vec n)) (k : Fin N) (ω : Ω) (x y' z' : Vec n) :
    flqFBSDESigma ℱ P C B D R σ k ω x y' z' = euclMul (C k ω) x -
      euclMul (D k ω) (euclMul (R k ω)⁻¹ (euclMul (B k ω)ᵀ y' + euclMul (D k ω)ᵀ z')) +
      ((σ k : Lp (Vec n) 2 P) ω) := by rfl

/-- Optimal initial state $\bar{\xi} = -M^{-1}\bar{y}_0$ (`eq:4.7`). -/
noncomputable def flqOptimalInitialState [IsProbabilityMeasure P] (M : Matrix (Fin n) (Fin n) ℝ)
    (y_bar : AdaptedPathL2 ℱ P (Vec n)) : Vec n :=
  -euclMul M⁻¹ (sliceZeroIso ℱ P (y_bar 0))

/-- Definitional equality for `flqOptimalInitialState`. -/
theorem flqOptimalInitialState_def [IsProbabilityMeasure P] (M : Matrix (Fin n) (Fin n) ℝ)
    (y_bar : AdaptedPathL2 ℱ P (Vec n)) :
    flqOptimalInitialState ℱ P M y_bar = -euclMul M⁻¹ (sliceZeroIso ℱ P (y_bar 0)) := by rfl

/-- Optimal feedback control $\bar{u}_k = -R_k^{-1}(B_k^\top \bar{y}'_{k+1} +
D_k^\top \bar{z}'_{k+1})$ (`eq:4.8`). -/
noncomputable def flqOptimalControl [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
    (hw : IsMartingaleDiffSeq ℱ P w) {B D : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ}
    {R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ}
    (hB : IsAdaptedEssBounded ℱ P B) (hD : IsAdaptedEssBounded ℱ P D)
    (hR : IsAdaptedEssBounded ℱ P R) {δ : ℝ} (hδ : 0 < δ)
    (hR_pos : ∀ k : Fin N, ∀ᵐ ω ∂P, (R k ω - δ • 1).PosSemidef)
    (y_bar : AdaptedPathL2 ℱ P (Vec n)) : AdmissibleControlL2 ℱ P m :=
  WithLp.toLp 2 fun k : Fin N ↦
    -sliceL2_inv_mulVec ℱ P hR hδ hR_pos k
      (sliceL2_mulVec_adapted ℱ P (isAdaptedEssBounded_transpose hB) k (bsdeCondExp ℱ P y_bar k) +
        sliceL2_mulVec_adapted ℱ P (isAdaptedEssBounded_transpose hD) k
          (bsdeCondCov ℱ P hw y_bar k))

/-- Slicewise evaluation of `flqOptimalControl`. -/
@[simp, grind =] theorem flqOptimalControl_apply [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
    (hw : IsMartingaleDiffSeq ℱ P w) {B D : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ}
    {R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ}
    (hB : IsAdaptedEssBounded ℱ P B) (hD : IsAdaptedEssBounded ℱ P D)
    (hR : IsAdaptedEssBounded ℱ P R) {δ : ℝ} (hδ : 0 < δ)
    (hR_pos : ∀ k : Fin N, ∀ᵐ ω ∂P, (R k ω - δ • 1).PosSemidef)
    (y_bar : AdaptedPathL2 ℱ P (Vec n)) (k : Fin N) :
    flqOptimalControl ℱ P hw hB hD hR hδ hR_pos y_bar k =
      -sliceL2_inv_mulVec ℱ P hR hδ hR_pos k
        (sliceL2_mulVec_adapted ℱ P (isAdaptedEssBounded_transpose hB) k
            (bsdeCondExp ℱ P y_bar k) +
          sliceL2_mulVec_adapted ℱ P (isAdaptedEssBounded_transpose hD) k
            (bsdeCondCov ℱ P hw y_bar k)) := by rfl

/-- Almost-everywhere evaluation of `flqOptimalControl`. -/
theorem coeFn_flqOptimalControl [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
    (hw : IsMartingaleDiffSeq ℱ P w) {B D : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ}
    {R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ}
    (hB : IsAdaptedEssBounded ℱ P B) (hD : IsAdaptedEssBounded ℱ P D)
    (hR : IsAdaptedEssBounded ℱ P R) {δ : ℝ} (hδ : 0 < δ)
    (hR_pos : ∀ k : Fin N, ∀ᵐ ω ∂P, (R k ω - δ • 1).PosSemidef)
    (y_bar : AdaptedPathL2 ℱ P (Vec n)) (k : Fin N) :
    ((flqOptimalControl ℱ P hw hB hD hR hδ hR_pos y_bar k : Lp (Vec m) 2 P) : Ω → Vec m) =ᵐ[P]
      fun ω ↦ -euclMul (R k ω)⁻¹
        (euclMul (B k ω)ᵀ (P[((y_bar k.succ : Lp (Vec n) 2 P) : Ω → _) |
            shiftedFiltration ℱ k.castSucc] ω) +
          euclMul (D k ω)ᵀ (P[fun ω' ↦ w k ω' • (y_bar k.succ : Lp (Vec n) 2 P) ω' |
            shiftedFiltration ℱ k.castSucc] ω)) := by
  have hs := sliceL2_add_ae
    (coeFn_sliceL2_mulVec_adapted ℱ P (isAdaptedEssBounded_transpose hB) k
      (bsdeCondExp ℱ P y_bar k))
    (coeFn_sliceL2_mulVec_adapted ℱ P (isAdaptedEssBounded_transpose hD) k
      (bsdeCondCov ℱ P hw y_bar k))
  filter_upwards [sliceL2_neg_ae (coeFn_sliceL2_inv_mulVec ℱ P hR hδ hR_pos k _),
    hs, coeFn_bsdeCondExp y_bar, coeFn_bsdeCondCov hw y_bar] with ω h1 h2 h3 h4
  simp only [flqOptimalControl_apply] at h1 ⊢
  rw [h1, h2, h3, h4]

end HamiltonianAndReduction

end Papers.arxiv_2410_01749
