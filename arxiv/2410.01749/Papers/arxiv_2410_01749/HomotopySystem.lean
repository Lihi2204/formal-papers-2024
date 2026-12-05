module

public import Papers.arxiv_2410_01749.DominationMonotonicity
public import Papers.arxiv_2410_01749.DifferenceEquations

/-!
# FBS$\Delta$E Homotopy System, Slice Lifts, and `α = 0` Solvability (`arXiv:2410.01749`)

Formalization of the fully coupled nonlinear FBS$\Delta$E (`eq:1.1`), the perturbed homotopy
system (`eq:3.8`–`eq:3.10`), slice $L^2$ lifts of random matrices and drivers, and unique
solvability at $\alpha = 0$ from Section 3 of Zhipeng Niu, Qingxin Meng, Xun Li, and Maoning Tang,
*Fully Coupled Nonlinear FBS$\Delta$Es: Solvability and LQ Control Insights* (`arXiv:2410.01749`)
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_01749.IsFBSDESolution`,
  `Papers.arxiv_2410_01749.isFBSDESolution_negBackward`:
  solution predicate for (`eq:1.1`) and backward-negation symmetry.
* `Papers.arxiv_2410_01749.homotopyΛ`, `Papers.arxiv_2410_01749.homotopyΦ`,
  `Papers.arxiv_2410_01749.homotopyF`, `Papers.arxiv_2410_01749.homotopyB`,
  `Papers.arxiv_2410_01749.homotopySigma`,
  `Papers.arxiv_2410_01749.IsPerturbedFBSDESolution`: perturbed homotopy system (`eq:3.8`).
* `Papers.arxiv_2410_01749.sliceL2EuclMul`, `Papers.arxiv_2410_01749.tripleLiftSliceL2`,
  `Papers.arxiv_2410_01749.terminalPhiSliceL2`: $L^2$ slice lift operators and a.e. evaluation.
* `Papers.arxiv_2410_01749.existsUnique_perturbedFBSDESolution_zero`: unique solvability of
  (`eq:3.10`) at $\alpha = 0$.

## Source correspondence & errata

`FBSDE2500801new.tex` (`arXiv:2410.01749`), Section 1 (`eq:1.1`)
and Section 3 (`sec:3`, lines 785–845). Source discrepancies: None.
-/

public section

open MeasureTheory Filter ProbabilityTheory Matrix
open scoped ENNReal NNReal Topology InnerProductSpace BigOperators Matrix.Norms.Elementwise

namespace Papers.arxiv_2410_01749

local notation "Vec" n:max => EuclideanSpace ℝ (Fin n)
local notation "Tri" n:max =>
  EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)

/-! ### 1. Almost-Everywhere `SliceL2` and Conditional-Operator Helpers -/

section SliceHelpers
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N n : ℕ} {ℱ : Filtration (Fin N) mΩ}
  {P : Measure Ω} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {k : Fin (N + 1)}

/-- Extensionality for `SliceL2` elements via a.e. equality of underlying functions. -/
theorem sliceL2_ext_ae {u v : SliceL2 ℱ P k H} :
    u = v ↔ ((u : Lp H 2 P) : Ω → H) =ᵐ[P] ((v : Lp H 2 P) : Ω → H) :=
  ⟨fun h ↦ h ▸ EventuallyEq.rfl, fun h ↦ Subtype.ext (Lp.ext h)⟩

/-- Almost-everywhere vanishing of `0 : SliceL2 ℱ P k H`. -/
theorem sliceL2_zero_ae : (((0 : SliceL2 ℱ P k H) : Lp H 2 P) : Ω → H) =ᵐ[P] 0 := by
  rw [ZeroMemClass.coe_zero]; exact Lp.coeFn_zero _ 2 P

/-- Almost-everywhere evaluation of `u₁ + u₂` in `SliceL2`. -/
theorem sliceL2_add_ae {u₁ u₂ : SliceL2 ℱ P k H} {φ₁ φ₂ : Ω → H}
    (h₁ : ((u₁ : Lp H 2 P) : Ω → H) =ᵐ[P] φ₁) (h₂ : ((u₂ : Lp H 2 P) : Ω → H) =ᵐ[P] φ₂) :
    (((u₁ + u₂ : SliceL2 ℱ P k H) : Lp H 2 P) : Ω → H) =ᵐ[P] fun ω ↦ φ₁ ω + φ₂ ω := by
  filter_upwards [Lp.coeFn_add (u₁ : Lp H 2 P) (u₂ : Lp H 2 P), h₁, h₂] with ω h h1 h2
  simp only [Submodule.coe_add, Pi.add_apply] at h ⊢; rw [h, h1, h2]

/-- Almost-everywhere evaluation of `u₁ - u₂` in `SliceL2`. -/
theorem sliceL2_sub_ae {u₁ u₂ : SliceL2 ℱ P k H} {φ₁ φ₂ : Ω → H}
    (h₁ : ((u₁ : Lp H 2 P) : Ω → H) =ᵐ[P] φ₁) (h₂ : ((u₂ : Lp H 2 P) : Ω → H) =ᵐ[P] φ₂) :
    (((u₁ - u₂ : SliceL2 ℱ P k H) : Lp H 2 P) : Ω → H) =ᵐ[P] fun ω ↦ φ₁ ω - φ₂ ω := by
  filter_upwards [Lp.coeFn_sub (u₁ : Lp H 2 P) (u₂ : Lp H 2 P), h₁, h₂] with ω h h1 h2
  simp only [Submodule.coe_sub, Pi.sub_apply] at h ⊢; rw [h, h1, h2]

/-- Almost-everywhere evaluation of `c • u` in `SliceL2`. -/
theorem sliceL2_smul_ae (c : ℝ) {u : SliceL2 ℱ P k H} {φ : Ω → H}
    (h : ((u : Lp H 2 P) : Ω → H) =ᵐ[P] φ) :
    (((c • u : SliceL2 ℱ P k H) : Lp H 2 P) : Ω → H) =ᵐ[P] fun ω ↦ c • φ ω := by
  filter_upwards [Lp.coeFn_smul c (u : Lp H 2 P), h] with ω hs h1
  simp only [Submodule.coe_smul, Pi.smul_apply] at hs ⊢; rw [hs, h1]

/-- Almost-everywhere evaluation of `-u` in `SliceL2`. -/
theorem sliceL2_neg_ae {u : SliceL2 ℱ P k H} {φ : Ω → H}
    (h : ((u : Lp H 2 P) : Ω → H) =ᵐ[P] φ) :
    (((-u : SliceL2 ℱ P k H) : Lp H 2 P) : Ω → H) =ᵐ[P] fun ω ↦ -φ ω := by
  filter_upwards [Lp.coeFn_neg (u : Lp H 2 P), h] with ω hn h1
  simp only [Submodule.coe_neg, Pi.neg_apply] at hn ⊢; rw [hn, h1]

/-- Squared-norm integrability transferred across an a.e. equality from `SliceL2`. -/
theorem integrable_sq_of_ae (u : SliceL2 ℱ P k H) {φ : Ω → H}
    (hφ : ((u : Lp H 2 P) : Ω → H) =ᵐ[P] φ) : Integrable (fun ω ↦ ‖φ ω‖ ^ 2) P :=
  ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp
    (Lp.memLp (u : Lp H 2 P))).congr (hφ.mono fun _ h ↦ by dsimp only; rw [h])

/-- Almost-everywhere evaluation of `bsdeCondExp`. -/
theorem coeFn_bsdeCondExp [IsProbabilityMeasure P] {j : Fin N}
    (y : AdaptedPathL2 ℱ P (Vec n)) :
    ((bsdeCondExp ℱ P y j : Lp (Vec n) 2 P) : Ω → Vec n) =ᵐ[P]
      P[((y j.succ : Lp (Vec n) 2 P) : Ω → Vec n) | shiftedFiltration ℱ j.castSucc] := by
  rw [bsdeCondExp_apply]; exact coeFn_condExpStepL2 ℱ P j (y j.succ)

/-- Almost-everywhere evaluation of `bsdeCondCov`. -/
theorem coeFn_bsdeCondCov [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
    (hw : IsMartingaleDiffSeq ℱ P w) {j : Fin N} (y : AdaptedPathL2 ℱ P (Vec n)) :
    ((bsdeCondCov ℱ P hw y j : Lp (Vec n) 2 P) : Ω → Vec n) =ᵐ[P]
      P[fun ω' ↦ w j ω' • (y j.succ : Lp (Vec n) 2 P) ω' | shiftedFiltration ℱ j.castSucc] := by
  rw [bsdeCondCov_apply]; exact coeFn_mdsCondCovStepL2 ℱ P hw j (y j.succ)

/-- Almost-everywhere evaluation of `bsdeCondExp ℱ P (y - y_bar) j`. -/
theorem coeFn_bsdeCondExp_sub (y y_bar : AdaptedPathL2 ℱ P (Vec n)) (j : Fin N) :
    ((bsdeCondExp ℱ P (y - y_bar) j : Lp (Vec n) 2 P) : Ω → Vec n) =ᵐ[P] fun ω ↦
      ((bsdeCondExp ℱ P y j : Lp (Vec n) 2 P) ω) -
        ((bsdeCondExp ℱ P y_bar j : Lp (Vec n) 2 P) ω) := by
  rw [bsdeCondExp_apply, PiLp.sub_apply, map_sub, ← bsdeCondExp_apply, ← bsdeCondExp_apply]
  exact sliceL2_sub_ae (u₁ := bsdeCondExp ℱ P y j)
    (u₂ := bsdeCondExp ℱ P y_bar j) EventuallyEq.rfl EventuallyEq.rfl

/-- Almost-everywhere evaluation of `bsdeCondCov ℱ P hw (y - y_bar) j`. -/
theorem coeFn_bsdeCondCov_sub [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
    (hw : IsMartingaleDiffSeq ℱ P w) (y y_bar : AdaptedPathL2 ℱ P (Vec n)) (j : Fin N) :
    ((bsdeCondCov ℱ P hw (y - y_bar) j : Lp (Vec n) 2 P) : Ω → Vec n) =ᵐ[P] fun ω ↦
      ((bsdeCondCov ℱ P hw y j : Lp (Vec n) 2 P) ω) -
        ((bsdeCondCov ℱ P hw y_bar j : Lp (Vec n) 2 P) ω) := by
  rw [bsdeCondCov_apply, PiLp.sub_apply, map_sub, ← bsdeCondCov_apply, ← bsdeCondCov_apply]
  exact sliceL2_sub_ae (u₁ := bsdeCondCov ℱ P hw y j)
    (u₂ := bsdeCondCov ℱ P hw y_bar j) EventuallyEq.rfl EventuallyEq.rfl
end SliceHelpers

/-! ### 2. FBSDE Solutions and Perturbed Homotopy Family (`eq:1.1`, `eq:3.8`) -/

section SolutionDefs
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N n m_bar m_tilde m : ℕ}
  (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω) (w : Fin N → Ω → ℝ)
  (Λ : Vec n → Vec n) (Φ : Ω → Vec n → Vec n)
  (f b σ : Fin N → Ω → Vec n → Vec n → Vec n → Vec n)

/-- Solution predicate for the fully coupled nonlinear FBS$\Delta$E (`eq:1.1`). -/
def IsFBSDESolution (x y : AdaptedPathL2 ℱ P (Vec n)) : Prop :=
  (((x 0 : Lp _ 2 P) : Ω → _) =ᵐ[P] fun ω ↦ Λ ((y 0 : Lp _ 2 P) ω)) ∧
  (((y (Fin.last N) : Lp _ 2 P) : Ω → _) =ᵐ[P] fun ω ↦ Φ ω ((x (Fin.last N) : Lp _ 2 P) ω)) ∧
  (∀ k : Fin N, (((x k.succ : Lp _ 2 P) : Ω → _) =ᵐ[P] fun ω ↦
    b k ω ((x k.castSucc : Lp _ 2 P) ω)
      (P[((y k.succ : Lp _ 2 P) : Ω → _) | shiftedFiltration ℱ k.castSucc] ω)
      (P[fun ω' ↦ w k ω' • (y k.succ : Lp _ 2 P) ω' | shiftedFiltration ℱ k.castSucc] ω) +
    w k ω • σ k ω ((x k.castSucc : Lp _ 2 P) ω)
      (P[((y k.succ : Lp _ 2 P) : Ω → _) | shiftedFiltration ℱ k.castSucc] ω)
      (P[fun ω' ↦ w k ω' • (y k.succ : Lp _ 2 P) ω' | shiftedFiltration ℱ k.castSucc] ω))) ∧
  (∀ k : Fin N, (((y k.castSucc : Lp _ 2 P) : Ω → _) =ᵐ[P] fun ω ↦
    -(f k ω ((x k.castSucc : Lp _ 2 P) ω)
      (P[((y k.succ : Lp _ 2 P) : Ω → _) | shiftedFiltration ℱ k.castSucc] ω)
      (P[fun ω' ↦ w k ω' • (y k.succ : Lp _ 2 P) ω' | shiftedFiltration ℱ k.castSucc] ω))))

/-- Characterization equivalence for `IsFBSDESolution`. -/
@[simp, grind =] theorem isFBSDESolution_iff (x y : AdaptedPathL2 ℱ P (Vec n)) :
    IsFBSDESolution ℱ P w Λ Φ f b σ x y ↔
      (((x 0 : Lp _ 2 P) : Ω → _) =ᵐ[P] fun ω ↦ Λ ((y 0 : Lp _ 2 P) ω)) ∧
      (((y (Fin.last N) : Lp _ 2 P) : Ω → _) =ᵐ[P]
        fun ω ↦ Φ ω ((x (Fin.last N) : Lp _ 2 P) ω)) ∧
      (∀ k : Fin N, (((x k.succ : Lp _ 2 P) : Ω → _) =ᵐ[P] fun ω ↦
        b k ω ((x k.castSucc : Lp _ 2 P) ω)
          (P[((y k.succ : Lp _ 2 P) : Ω → _) | shiftedFiltration ℱ k.castSucc] ω)
          (P[fun ω' ↦ w k ω' • (y k.succ : Lp _ 2 P) ω' | shiftedFiltration ℱ k.castSucc] ω) +
        w k ω • σ k ω ((x k.castSucc : Lp _ 2 P) ω)
          (P[((y k.succ : Lp _ 2 P) : Ω → _) | shiftedFiltration ℱ k.castSucc] ω)
          (P[fun ω' ↦ w k ω' • (y k.succ : Lp _ 2 P) ω' |
            shiftedFiltration ℱ k.castSucc] ω))) ∧
      (∀ k : Fin N, (((y k.castSucc : Lp _ 2 P) : Ω → _) =ᵐ[P] fun ω ↦
        -(f k ω ((x k.castSucc : Lp _ 2 P) ω)
          (P[((y k.succ : Lp _ 2 P) : Ω → _) | shiftedFiltration ℱ k.castSucc] ω)
          (P[fun ω' ↦ w k ω' • (y k.succ : Lp _ 2 P) ω' |
            shiftedFiltration ℱ k.castSucc] ω)))) := by rfl

/-- Negating `y ↦ -y` preserves `IsFBSDESolution` with negated backward coefficients. -/
theorem isFBSDESolution_negBackward {ℱ : Filtration (Fin N) mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ} (hw : IsMartingaleDiffSeq ℱ P w)
    {Λ : Vec n → Vec n} {Φ : Ω → Vec n → Vec n}
    {f b σ : Fin N → Ω → Vec n → Vec n → Vec n → Vec n} {x y : AdaptedPathL2 ℱ P (Vec n)} :
    IsFBSDESolution ℱ P w Λ Φ f b σ x y ↔
      IsFBSDESolution ℱ P w (fun y₀ ↦ Λ (-y₀)) (fun ω x₀ ↦ -Φ ω x₀)
        (fun k ω x₀ y' z' ↦ -f k ω x₀ (-y') (-z')) (fun k ω x₀ y' z' ↦ b k ω x₀ (-y') (-z'))
        (fun k ω x₀ y' z' ↦ σ k ω x₀ (-y') (-z')) x (-y) := by
  have hny : ∀ j : Fin (N + 1), ((((-y) j : SliceL2 ℱ P j (Vec n)) : Lp (Vec n) 2 P) : Ω → _)
      =ᵐ[P] fun ω ↦ -((y j : Lp (Vec n) 2 P) ω) := fun j ↦ sliceL2_neg_ae EventuallyEq.rfl
  have hce : ∀ k : Fin N, P[(((-y) k.succ : SliceL2 ℱ P k.succ (Vec n)) : Lp (Vec n) 2 P) |
      shiftedFiltration ℱ k.castSucc] =ᵐ[P]
      -P[((y k.succ : Lp (Vec n) 2 P) : Ω → _) | shiftedFiltration ℱ k.castSucc] := fun k ↦
    (coeFn_condExpStepL2 ℱ P k ((-y) k.succ)).symm.trans <|
      (map_neg (condExpStepL2 ℱ P k) (y k.succ)) ▸
        sliceL2_neg_ae (coeFn_condExpStepL2 ℱ P k (y k.succ))
  have hcov : ∀ k : Fin N, P[fun ω' ↦ w k ω' • (((-y) k.succ : SliceL2 ℱ P k.succ (Vec n)) :
      Lp (Vec n) 2 P) ω' | shiftedFiltration ℱ k.castSucc] =ᵐ[P]
      -P[fun ω' ↦ w k ω' • (y k.succ : Lp (Vec n) 2 P) ω' | shiftedFiltration ℱ k.castSucc] :=
    fun k ↦ (coeFn_mdsCondCovStepL2 ℱ P hw k ((-y) k.succ)).symm.trans <|
      (map_neg (mdsCondCovStepL2 ℱ P hw k) (y k.succ)) ▸
        sliceL2_neg_ae (coeFn_mdsCondCovStepL2 ℱ P hw k (y k.succ))
  rw [isFBSDESolution_iff, isFBSDESolution_iff]
  refine and_congr ?_ (and_congr ?_ (and_congr (forall_congr' fun k ↦ ?_)
    (forall_congr' fun k ↦ ?_)))
  · constructor <;> intro h <;> filter_upwards [h, hny 0] with ω hω hn <;> rw [hω, hn, neg_neg]
  · constructor <;> intro h <;> filter_upwards [h, hny (Fin.last N)] with ω hω hn
    · rw [hn, hω]
    · rw [hn] at hω; exact neg_inj.mp hω
  · constructor <;> intro h <;> filter_upwards [h, hce k, hcov k] with ω hω hc1 hc2 <;>
      simp only [Pi.neg_apply] at hc1 hc2 <;>
      [rw [hω, hc1, hc2, neg_neg, neg_neg]; rwa [hc1, hc2, neg_neg, neg_neg] at hω]
  · constructor <;> intro h <;>
      filter_upwards [h, hny k.castSucc, hce k, hcov k] with ω hω hn c1 c2 <;>
      simp only [Pi.neg_apply] at c1 c2
    · rw [hn, c1, c2, hω]; simp only [neg_neg]
    · rw [hn, c1, c2] at hω; simp only [neg_neg] at hω; exact neg_eq_iff_eq_neg.mp hω

/-- Homotopy initial map $\Lambda^\alpha(y) = \alpha \Lambda(y) - (1 - \alpha)\mu M^\top M y$. -/
noncomputable def homotopyΛ (μ : ℝ) (M : Matrix (Fin m_bar) (Fin n) ℝ) (Λ : Vec n → Vec n)
    (α : ℝ) (y : Vec n) : Vec n := α • Λ y - ((1 - α) * μ) • euclMul (Mᵀ * M) y
/-- Definitional unfolding of `homotopyΛ`. -/
theorem homotopyΛ_def (μ : ℝ) (M : Matrix (Fin m_bar) (Fin n) ℝ) (Λ : Vec n → Vec n) :
    homotopyΛ μ M Λ = fun α y ↦ α • Λ y - ((1 - α) * μ) • euclMul (Mᵀ * M) y := by rfl
/-- Pointwise evaluation of `homotopyΛ`. -/
@[simp, grind =] theorem homotopyΛ_apply (μ : ℝ) (M : Matrix (Fin m_bar) (Fin n) ℝ)
    (Λ : Vec n → Vec n) (α : ℝ) (y : Vec n) :
    homotopyΛ μ M Λ α y = α • Λ y - ((1 - α) * μ) • euclMul (Mᵀ * M) y := by rfl
/-- Incremental parameter expansion `homotopyΛ` at `α₀ + δ`. -/
theorem homotopyΛ_add (μ : ℝ) (M : Matrix (Fin m_bar) (Fin n) ℝ) (Λ : Vec n → Vec n)
    (α₀ δ : ℝ) (y : Vec n) : homotopyΛ μ M Λ (α₀ + δ) y =
    homotopyΛ μ M Λ α₀ y + δ • (Λ y + μ • euclMul (Mᵀ * M) y) := by
  simp only [homotopyΛ_apply]; module

/-- Homotopy terminal map $\Phi^\alpha(x) = \alpha \Phi(x) + (1 - \alpha)\nu G^\top G x$. -/
noncomputable def homotopyΦ (ν : ℝ) (G : Ω → Matrix (Fin m_tilde) (Fin n) ℝ)
    (Φ : Ω → Vec n → Vec n) (α : ℝ) (ω : Ω) (x : Vec n) : Vec n :=
  α • Φ ω x + ((1 - α) * ν) • euclMul ((G ω)ᵀ * G ω) x
/-- Definitional unfolding of `homotopyΦ`. -/
theorem homotopyΦ_def (ν : ℝ) (G : Ω → Matrix (Fin m_tilde) (Fin n) ℝ) (Φ : Ω → Vec n → Vec n) :
    homotopyΦ ν G Φ = fun α ω x ↦ α • Φ ω x + ((1 - α) * ν) • euclMul ((G ω)ᵀ * G ω) x := by rfl
/-- Pointwise evaluation of `homotopyΦ`. -/
@[simp, grind =] theorem homotopyΦ_apply (ν : ℝ) (G : Ω → Matrix (Fin m_tilde) (Fin n) ℝ)
    (Φ : Ω → Vec n → Vec n) (α : ℝ) (ω : Ω) (x : Vec n) :
    homotopyΦ ν G Φ α ω x = α • Φ ω x + ((1 - α) * ν) • euclMul ((G ω)ᵀ * G ω) x := by rfl
/-- Incremental parameter expansion `homotopyΦ` at `α₀ + δ`. -/
theorem homotopyΦ_add (ν : ℝ) (G : Ω → Matrix (Fin m_tilde) (Fin n) ℝ) (Φ : Ω → Vec n → Vec n)
    (α₀ δ : ℝ) (ω : Ω) (x : Vec n) : homotopyΦ ν G Φ (α₀ + δ) ω x =
    homotopyΦ ν G Φ α₀ ω x + δ • (Φ ω x - ν • euclMul ((G ω)ᵀ * G ω) x) := by
  simp only [homotopyΦ_apply]; module

/-- Homotopy backward driver
$f^\alpha(k+1,\theta)=\alpha f(k+1,\theta)-(1-\alpha)\nu A_k^\top A_k x$. -/
noncomputable def homotopyF (ν : ℝ) (A : Fin N → Ω → Matrix (Fin m) (Fin n) ℝ)
    (f : Fin N → Ω → Vec n → Vec n → Vec n → Vec n) (α : ℝ) (k : Fin N) (ω : Ω)
    (x y' z' : Vec n) : Vec n := α • f k ω x y' z' - ((1 - α) * ν) • euclMul ((A k ω)ᵀ * A k ω) x
/-- Definitional unfolding of `homotopyF`. -/
theorem homotopyF_def (ν : ℝ) (A : Fin N → Ω → Matrix (Fin m) (Fin n) ℝ)
    (f : Fin N → Ω → Vec n → Vec n → Vec n → Vec n) : homotopyF ν A f = fun α k ω x y' z' ↦
    α • f k ω x y' z' - ((1 - α) * ν) • euclMul ((A k ω)ᵀ * A k ω) x := by rfl
/-- Pointwise evaluation of `homotopyF`. -/
@[simp, grind =] theorem homotopyF_apply (ν : ℝ) (A : Fin N → Ω → Matrix (Fin m) (Fin n) ℝ)
    (f : Fin N → Ω → Vec n → Vec n → Vec n → Vec n) (α : ℝ) (k : Fin N) (ω : Ω)
    (x y' z' : Vec n) : homotopyF ν A f α k ω x y' z' =
    α • f k ω x y' z' - ((1 - α) * ν) • euclMul ((A k ω)ᵀ * A k ω) x := by rfl
/-- Incremental parameter expansion `homotopyF` at `α₀ + δ`. -/
theorem homotopyF_add (ν : ℝ) (A : Fin N → Ω → Matrix (Fin m) (Fin n) ℝ)
    (f : Fin N → Ω → Vec n → Vec n → Vec n → Vec n) (α₀ δ : ℝ) (k : Fin N) (ω : Ω)
    (x y' z' : Vec n) : homotopyF ν A f (α₀ + δ) k ω x y' z' =
    homotopyF ν A f α₀ k ω x y' z' + δ • (f k ω x y' z' + ν • euclMul ((A k ω)ᵀ * A k ω) x) := by
  simp only [homotopyF_apply]; module

/-- Homotopy forward drift
$b^\alpha(k,\theta)=\alpha b(k,\theta)-(1-\alpha)\mu B_k^\top (B_k y' + C_k z')$. -/
noncomputable def homotopyB (μ : ℝ) (B C : Fin N → Ω → Matrix (Fin m) (Fin n) ℝ)
    (b : Fin N → Ω → Vec n → Vec n → Vec n → Vec n) (α : ℝ) (k : Fin N) (ω : Ω)
    (x y' z' : Vec n) : Vec n :=
  α • b k ω x y' z' - ((1 - α) * μ) • euclMul (B k ω)ᵀ (euclMul (B k ω) y' + euclMul (C k ω) z')
/-- Definitional unfolding of `homotopyB`. -/
theorem homotopyB_def (μ : ℝ) (B C : Fin N → Ω → Matrix (Fin m) (Fin n) ℝ)
    (b : Fin N → Ω → Vec n → Vec n → Vec n → Vec n) : homotopyB μ B C b = fun α k ω x y' z' ↦
    α • b k ω x y' z' -
      ((1 - α) * μ) • euclMul (B k ω)ᵀ (euclMul (B k ω) y' + euclMul (C k ω) z') := by rfl
/-- Pointwise evaluation of `homotopyB`. -/
@[simp, grind =] theorem homotopyB_apply (μ : ℝ) (B C : Fin N → Ω → Matrix (Fin m) (Fin n) ℝ)
    (b : Fin N → Ω → Vec n → Vec n → Vec n → Vec n) (α : ℝ) (k : Fin N) (ω : Ω)
    (x y' z' : Vec n) : homotopyB μ B C b α k ω x y' z' = α • b k ω x y' z' -
    ((1 - α) * μ) • euclMul (B k ω)ᵀ (euclMul (B k ω) y' + euclMul (C k ω) z') := by rfl
/-- Incremental parameter expansion `homotopyB` at `α₀ + δ`. -/
theorem homotopyB_add (μ : ℝ) (B C : Fin N → Ω → Matrix (Fin m) (Fin n) ℝ)
    (b : Fin N → Ω → Vec n → Vec n → Vec n → Vec n) (α₀ δ : ℝ) (k : Fin N) (ω : Ω)
    (x y' z' : Vec n) : homotopyB μ B C b (α₀ + δ) k ω x y' z' =
    homotopyB μ B C b α₀ k ω x y' z' +
      δ • (b k ω x y' z' + μ • euclMul (B k ω)ᵀ (euclMul (B k ω) y' + euclMul (C k ω) z')) := by
  simp only [homotopyB_apply]; module

/-- Homotopy diffusion
$\sigma^\alpha(k,\theta)=\alpha\sigma(k,\theta)-(1-\alpha)\mu C_k^\top (B_k y' + C_k z')$. -/
noncomputable def homotopySigma (μ : ℝ) (B C : Fin N → Ω → Matrix (Fin m) (Fin n) ℝ)
    (σ : Fin N → Ω → Vec n → Vec n → Vec n → Vec n) (α : ℝ) (k : Fin N) (ω : Ω)
    (x y' z' : Vec n) : Vec n :=
  α • σ k ω x y' z' - ((1 - α) * μ) • euclMul (C k ω)ᵀ (euclMul (B k ω) y' + euclMul (C k ω) z')
/-- Definitional unfolding of `homotopySigma`. -/
theorem homotopySigma_def (μ : ℝ) (B C : Fin N → Ω → Matrix (Fin m) (Fin n) ℝ)
    (σ : Fin N → Ω → Vec n → Vec n → Vec n → Vec n) : homotopySigma μ B C σ = fun α k ω x y' z' ↦
    α • σ k ω x y' z' -
      ((1 - α) * μ) • euclMul (C k ω)ᵀ (euclMul (B k ω) y' + euclMul (C k ω) z') := by rfl
/-- Pointwise evaluation of `homotopySigma`. -/
@[simp, grind =] theorem homotopySigma_apply (μ : ℝ) (B C : Fin N → Ω → Matrix (Fin m) (Fin n) ℝ)
    (σ : Fin N → Ω → Vec n → Vec n → Vec n → Vec n) (α : ℝ) (k : Fin N) (ω : Ω)
    (x y' z' : Vec n) : homotopySigma μ B C σ α k ω x y' z' = α • σ k ω x y' z' -
    ((1 - α) * μ) • euclMul (C k ω)ᵀ (euclMul (B k ω) y' + euclMul (C k ω) z') := by rfl
/-- Incremental parameter expansion `homotopySigma` at `α₀ + δ`. -/
theorem homotopySigma_add (μ : ℝ) (B C : Fin N → Ω → Matrix (Fin m) (Fin n) ℝ)
    (σ : Fin N → Ω → Vec n → Vec n → Vec n → Vec n) (α₀ δ : ℝ) (k : Fin N) (ω : Ω)
    (x y' z' : Vec n) : homotopySigma μ B C σ (α₀ + δ) k ω x y' z' =
    homotopySigma μ B C σ α₀ k ω x y' z' +
      δ • (σ k ω x y' z' + μ • euclMul (C k ω)ᵀ (euclMul (B k ω) y' + euclMul (C k ω) z')) := by
  simp only [homotopySigma_apply]; module

section PerturbedDef
variable (μ ν : ℝ) (M : Matrix (Fin m_bar) (Fin n) ℝ) (G : Ω → Matrix (Fin m_tilde) (Fin n) ℝ)
  (A B C : Fin N → Ω → Matrix (Fin m) (Fin n) ℝ)

/-- Solution predicate for the perturbed homotopy FBS$\Delta$E (`eq:3.8`). -/
def IsPerturbedFBSDESolution (α : ℝ) (p : PerturbationSpace ℱ P n)
    (x y : AdaptedPathL2 ℱ P (Vec n)) : Prop :=
  IsFBSDESolution ℱ P w (fun y₀ ↦ homotopyΛ μ M Λ α y₀ + p.fst)
    (fun ω x₀ ↦ homotopyΦ ν G Φ α ω x₀ + ((p.snd.fst : Lp _ 2 P) : Ω → _) ω)
    (fun k ω x₀ y' z' ↦ homotopyF ν A f α k ω x₀ y' z' + ((p.snd.snd.fst k : Lp _ 2 P) : Ω → _) ω)
    (fun k ω x₀ y' z' ↦ homotopyB μ B C b α k ω x₀ y' z' +
      ((p.snd.snd.snd.fst k : Lp _ 2 P) : Ω → _) ω)
    (fun k ω x₀ y' z' ↦ homotopySigma μ B C σ α k ω x₀ y' z' +
      ((p.snd.snd.snd.snd k : Lp _ 2 P) : Ω → _) ω) x y

/-- Characterization equivalence for `IsPerturbedFBSDESolution`. -/
@[simp, grind =] theorem isPerturbedFBSDESolution_iff (α : ℝ) (p : PerturbationSpace ℱ P n)
    (x y : AdaptedPathL2 ℱ P (Vec n)) :
    IsPerturbedFBSDESolution ℱ P w Λ Φ f b σ μ ν M G A B C α p x y ↔
      IsFBSDESolution ℱ P w (fun y₀ ↦ homotopyΛ μ M Λ α y₀ + p.fst)
        (fun ω x₀ ↦ homotopyΦ ν G Φ α ω x₀ + ((p.snd.fst : Lp _ 2 P) : Ω → _) ω)
        (fun k ω x₀ y' z' ↦ homotopyF ν A f α k ω x₀ y' z' +
          ((p.snd.snd.fst k : Lp _ 2 P) : Ω → _) ω)
        (fun k ω x₀ y' z' ↦ homotopyB μ B C b α k ω x₀ y' z' +
          ((p.snd.snd.snd.fst k : Lp _ 2 P) : Ω → _) ω)
        (fun k ω x₀ y' z' ↦ homotopySigma μ B C σ α k ω x₀ y' z' +
          ((p.snd.snd.snd.snd k : Lp _ 2 P) : Ω → _) ω) x y := by rfl

/-- At `α = 1` and `p = 0`, `IsPerturbedFBSDESolution` reduces to `IsFBSDESolution`. -/
theorem isPerturbedFBSDESolution_one_zero (x y : AdaptedPathL2 ℱ P (Vec n)) :
    IsPerturbedFBSDESolution ℱ P w Λ Φ f b σ μ ν M G A B C 1 0 x y ↔
      IsFBSDESolution ℱ P w Λ Φ f b σ x y := by
  have h0 : ∀ j : Fin (N + 1), (((0 : SliceL2 ℱ P j (Vec n)) : Lp (Vec n) 2 P) : Ω → _) =ᵐ[P] 0 :=
    fun _ ↦ sliceL2_zero_ae
  simp only [isPerturbedFBSDESolution_iff, isFBSDESolution_iff, homotopyΛ_apply, homotopyΦ_apply,
    homotopyF_apply, homotopyB_apply, homotopySigma_apply, sub_self, zero_mul, zero_smul,
    sub_zero, one_smul, WithLp.zero_fst, WithLp.zero_snd, PiLp.zero_apply, add_zero]
  refine and_congr Iff.rfl (and_congr ?_ (and_congr (forall_congr' fun k ↦ ?_)
    (forall_congr' fun k ↦ ?_)))
  · constructor <;> intro h <;> filter_upwards [h, h0 (Fin.last N)] with ω hω h0' <;>
      simp only [h0', Pi.zero_apply, add_zero] at hω ⊢ <;> exact hω
  · constructor <;> intro h <;> filter_upwards [h, h0 k.castSucc] with ω hω h0' <;>
      simp only [h0', Pi.zero_apply, add_zero] at hω ⊢ <;> exact hω
  · constructor <;> intro h <;> filter_upwards [h, h0 k.castSucc] with ω hω h0' <;>
      simp only [h0', Pi.zero_apply, add_zero] at hω ⊢ <;> exact hω
end PerturbedDef
end SolutionDefs

/-! ### 3. Adapted Matrix and Lipschitz Driver Lifts onto `SliceL2` -/

section SliceLifts
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N n : ℕ}
  {ℱ : Filtration (Fin N) mΩ} {P : Measure Ω}

/-- Measurability of the transpose of a filtration-adapted matrix-valued map. -/
theorem aesm_transpose {l k : ℕ} {j : Fin (N + 1)} {M : Ω → Matrix (Fin l) (Fin k) ℝ}
    (hM_meas : AEStronglyMeasurable[shiftedFiltration ℱ j] M P) :
    AEStronglyMeasurable[shiftedFiltration ℱ j] (fun ω ↦ (M ω)ᵀ) P :=
  continuous_id.matrix_transpose.comp_aestronglyMeasurable hM_meas

/-- `MemLp · ∞ P` preservation under pointwise matrix transpose. -/
theorem memLp_top_transpose {l k : ℕ} {j : Fin (N + 1)} {M : Ω → Matrix (Fin l) (Fin k) ℝ}
    (hM_meas : AEStronglyMeasurable[shiftedFiltration ℱ j] M P) (hM_Lp : MemLp M ∞ P) :
    MemLp (fun ω ↦ (M ω)ᵀ) ∞ P :=
  hM_Lp.norm.mono' ((aesm_transpose hM_meas).mono ((shiftedFiltration ℱ).le j))
    (ae_of_all P fun _ ↦ by simp)

private lemma sliceL2EuclMul_memLp {l k : ℕ} {j : Fin (N + 1)} {M : Ω → Matrix (Fin l) (Fin k) ℝ}
    (hM_meas : AEStronglyMeasurable[shiftedFiltration ℱ j] M P) (hM_Lp : MemLp M ∞ P)
    (u : SliceL2 ℱ P j (Vec k)) : MemLp (fun ω ↦ euclMul (M ω) ((u : Lp (Vec k) 2 P) ω)) 2 P := by
  obtain ⟨C, hC⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp
    ((eLpNorm_exponent_top hM_Lp.aestronglyMeasurable).symm ▸ hM_Lp.eLpNorm_lt_top)
  refine ((Lp.memLp (u : Lp (Vec k) 2 P)).norm.const_smul (Real.sqrt (l * k) * C)).mono'
    ((continuous_euclMul.comp_aestronglyMeasurable
      (hM_meas.prodMk (lpMeas.aestronglyMeasurable u))).mono ((shiftedFiltration ℱ).le j)) ?_
  filter_upwards [hC] with ω hω
  exact (norm_euclMul_le _ _).trans <| mul_le_mul_of_nonneg_right
    ((matrixFrobeniusNorm_le_sqrt_mul_norm (M ω)).trans
      (mul_le_mul_of_nonneg_left hω (Real.sqrt_nonneg _))) (norm_nonneg _)

/-- Action of an essentially bounded adapted random matrix on `SliceL2`. -/
noncomputable def sliceL2EuclMul {l k : ℕ} {j : Fin (N + 1)} {M : Ω → Matrix (Fin l) (Fin k) ℝ}
    (hM_meas : AEStronglyMeasurable[shiftedFiltration ℱ j] M P) (hM_Lp : MemLp M ∞ P)
    (u : SliceL2 ℱ P j (Vec k)) : SliceL2 ℱ P j (Vec l) :=
  ⟨(sliceL2EuclMul_memLp hM_meas hM_Lp u).toLp _, mem_lpMeas_iff_aestronglyMeasurable.mpr
    ((continuous_euclMul.comp_aestronglyMeasurable
      (hM_meas.prodMk (lpMeas.aestronglyMeasurable u))).congr
      (sliceL2EuclMul_memLp hM_meas hM_Lp u).coeFn_toLp.symm)⟩

/-- Almost-everywhere evaluation of `sliceL2EuclMul`. -/
theorem coeFn_sliceL2EuclMul {l k : ℕ} {j : Fin (N + 1)} {M : Ω → Matrix (Fin l) (Fin k) ℝ}
    (hM_meas : AEStronglyMeasurable[shiftedFiltration ℱ j] M P) (hM_Lp : MemLp M ∞ P)
    (u : SliceL2 ℱ P j (Vec k)) :
    ((sliceL2EuclMul hM_meas hM_Lp u : Lp (Vec l) 2 P) : Ω → _) =ᵐ[P]
      fun ω ↦ euclMul (M ω) ((u : Lp (Vec k) 2 P) ω) :=
  (sliceL2EuclMul_memLp hM_meas hM_Lp u).coeFn_toLp

/-- Linearity with respect to subtraction for `sliceL2EuclMul`. -/
theorem sliceL2EuclMul_sub {l k : ℕ} {j : Fin (N + 1)} {M : Ω → Matrix (Fin l) (Fin k) ℝ}
    (hM_meas : AEStronglyMeasurable[shiftedFiltration ℱ j] M P) (hM_Lp : MemLp M ∞ P)
    (u v : SliceL2 ℱ P j (Vec k)) : sliceL2EuclMul hM_meas hM_Lp (u - v) =
    sliceL2EuclMul hM_meas hM_Lp u - sliceL2EuclMul hM_meas hM_Lp v := by
  refine sliceL2_ext_ae.mpr ?_
  filter_upwards [coeFn_sliceL2EuclMul hM_meas hM_Lp (u - v),
    sliceL2_sub_ae (coeFn_sliceL2EuclMul hM_meas hM_Lp u) (coeFn_sliceL2EuclMul hM_meas hM_Lp v),
    Lp.coeFn_sub (u : Lp (Vec k) 2 P) (v : Lp (Vec k) 2 P)] with ω h1 h2 hsub
  have hsub' : (((u - v : SliceL2 ℱ P j (Vec k)) : Lp (Vec k) 2 P) : Ω → _) ω =
      (u : Lp (Vec k) 2 P) ω - (v : Lp (Vec k) 2 P) ω := hsub
  rw [h1, h2, hsub', euclMul_sub_right]

/-- Adjoint identity for `sliceL2EuclMul` in `SliceL2`. -/
theorem inner_sliceL2EuclMul_left {l k : ℕ} {j : Fin (N + 1)} {M : Ω → Matrix (Fin l) (Fin k) ℝ}
    (hM_meas : AEStronglyMeasurable[shiftedFiltration ℱ j] M P) (hM_Lp : MemLp M ∞ P)
    (u : SliceL2 ℱ P j (Vec k)) (v : SliceL2 ℱ P j (Vec l)) :
    inner ℝ (sliceL2EuclMul hM_meas hM_Lp u) v = inner ℝ u
      (sliceL2EuclMul (aesm_transpose hM_meas) (memLp_top_transpose hM_meas hM_Lp) v) := by
  rw [inner_sliceL2_eq_integral, inner_sliceL2_eq_integral]; refine integral_congr_ae ?_
  filter_upwards [coeFn_sliceL2EuclMul hM_meas hM_Lp u,
    coeFn_sliceL2EuclMul (aesm_transpose hM_meas) (memLp_top_transpose hM_meas hM_Lp) v]
    with ω h1 h2; rw [h1, h2, inner_euclMul_left]

private noncomputable def sliceL2MulT {l k : ℕ} {j : Fin (N + 1)}
    {M : Ω → Matrix (Fin l) (Fin k) ℝ}
    (hMm : AEStronglyMeasurable[shiftedFiltration ℱ j] M P) (hML : MemLp M ∞ P)
    (u : SliceL2 ℱ P j (Vec l)) : SliceL2 ℱ P j (Vec k) :=
  sliceL2EuclMul (aesm_transpose hMm) (memLp_top_transpose hMm hML) u

private lemma coeFn_sliceL2MulT {l k : ℕ} {j : Fin (N + 1)} {M : Ω → Matrix (Fin l) (Fin k) ℝ}
    (hMm : AEStronglyMeasurable[shiftedFiltration ℱ j] M P) (hML : MemLp M ∞ P)
    (u : SliceL2 ℱ P j (Vec l)) : ((sliceL2MulT hMm hML u : Lp (Vec k) 2 P) : Ω → _) =ᵐ[P]
      fun ω ↦ euclMul (M ω)ᵀ ((u : Lp (Vec l) 2 P) ω) :=
  coeFn_sliceL2EuclMul (aesm_transpose hMm) (memLp_top_transpose hMm hML) u

/-- Uniform Frobenius norm bound for `IsTerminalEssBounded`. -/
theorem exists_ae_frobeniusNorm_le_of_terminal {m_tilde : ℕ}
    {G : Ω → Matrix (Fin m_tilde) (Fin n) ℝ} (hG : IsTerminalEssBounded ℱ P G) :
    ∃ C ≥ 0, ∀ᵐ ω ∂P, matrixFrobeniusNorm (G ω) ≤ C := by
  obtain ⟨C, hC, hbd⟩ := hG.exists_ae_norm_le
  exact ⟨Real.sqrt (m_tilde * n) * C, mul_nonneg (Real.sqrt_nonneg _) hC, hbd.mono fun _ hω ↦
    (matrixFrobeniusNorm_le_sqrt_mul_norm _).trans
      (mul_le_mul_of_nonneg_left hω (Real.sqrt_nonneg _))⟩

/-- Uniform Frobenius norm bound across all steps for `IsAdaptedEssBounded`. -/
theorem exists_ae_frobeniusNorm_le_of_adapted {m : ℕ}
    {A : Fin N → Ω → Matrix (Fin m) (Fin n) ℝ} (hA : IsAdaptedEssBounded ℱ P A) :
    ∃ C ≥ 0, ∀ k : Fin N, ∀ᵐ ω ∂P, matrixFrobeniusNorm (A k ω) ≤ C := by
  obtain ⟨C, hC, hbd⟩ := hA.exists_ae_norm_le
  exact ⟨Real.sqrt (m * n) * C, mul_nonneg (Real.sqrt_nonneg _) hC, fun k ↦
    (hbd k).mono fun _ hω ↦ (matrixFrobeniusNorm_le_sqrt_mul_norm _).trans
      (mul_le_mul_of_nonneg_left hω (Real.sqrt_nonneg _))⟩

private lemma tripleLift_lip {g : Ω → Vec n → Vec n → Vec n → Vec n} {L : ℝ} (hL : 0 ≤ L)
    (hg_lip : ∀ᵐ ω ∂P, ∀ θ θ_bar : Tri n,
      ‖g ω θ.1 θ.2.1 θ.2.2 - g ω θ_bar.1 θ_bar.2.1 θ_bar.2.2‖ ≤ L * tripleNorm (θ - θ_bar)) :
    ∀ᵐ ω ∂P, ∀ θ θ_bar : Tri n,
      ‖g ω θ.1 θ.2.1 θ.2.2 - g ω θ_bar.1 θ_bar.2.1 θ_bar.2.2‖ ≤ (3 * L) * ‖θ - θ_bar‖ := by
  filter_upwards [hg_lip] with ω hω θ θ_bar
  have h1 : ‖(θ - θ_bar).1‖ ≤ ‖θ - θ_bar‖ := norm_fst_le _
  have h2 : ‖(θ - θ_bar).2.1‖ ≤ ‖θ - θ_bar‖ := (norm_fst_le _).trans (norm_snd_le _)
  have h3 : ‖(θ - θ_bar).2.2‖ ≤ ‖θ - θ_bar‖ := (norm_snd_le _).trans (norm_snd_le _)
  exact (hω θ θ_bar).trans (by nlinarith [tripleNorm_le_add_norm (θ - θ_bar)])

private lemma tripleLift_memLp {j : Fin (N + 1)} (g : Ω → Vec n → Vec n → Vec n → Vec n)
    (hg_meas : ∀ x y' z', AEStronglyMeasurable[shiftedFiltration ℱ j] (fun ω ↦ g ω x y' z') P)
    (hg_zero : MemLp (fun ω ↦ g ω 0 0 0) 2 P) {L : ℝ} (hL : 0 ≤ L)
    (hg_lip : ∀ᵐ ω ∂P, ∀ θ θ_bar : Tri n,
      ‖g ω θ.1 θ.2.1 θ.2.2 - g ω θ_bar.1 θ_bar.2.1 θ_bar.2.2‖ ≤ L * tripleNorm (θ - θ_bar))
    (u₁ u₂ u₃ : SliceL2 ℱ P j (Vec n)) :
    MemLp (fun ω ↦ g ω ((u₁ : Lp (Vec n) 2 P) ω) ((u₂ : Lp (Vec n) 2 P) ω)
      ((u₃ : Lp (Vec n) 2 P) ω)) 2 P :=
  memLp_two_comp_of_lipschitz (g := fun ω (θ : Tri n) ↦ g ω θ.1 θ.2.1 θ.2.2)
    ((shiftedFiltration ℱ).le j) (fun θ ↦ hg_meas θ.1 θ.2.1 θ.2.2) hg_zero
    (tripleLift_lip hL hg_lip) ((lpMeas.aestronglyMeasurable u₁).prodMk
      ((lpMeas.aestronglyMeasurable u₂).prodMk (lpMeas.aestronglyMeasurable u₃)))
    (((Lp.memLp (u₁ : Lp (Vec n) 2 P)).norm.add ((Lp.memLp (u₂ : Lp (Vec n) 2 P)).norm.add
      (Lp.memLp (u₃ : Lp (Vec n) 2 P)).norm)).mono' ((Lp.aestronglyMeasurable _).prodMk
        ((Lp.aestronglyMeasurable _).prodMk (Lp.aestronglyMeasurable _)))
      (ae_of_all P fun _ ↦ (Prod.norm_def _).trans_le (max_le_add_of_nonneg (norm_nonneg _)
        (norm_nonneg _)) |>.trans (add_le_add le_rfl ((Prod.norm_def _).trans_le
          (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _))))))

/-- Superposition lift of a `tripleNorm`-Lipschitz three-argument driver onto `SliceL2`. -/
noncomputable def tripleLiftSliceL2 {j : Fin (N + 1)} (g : Ω → Vec n → Vec n → Vec n → Vec n)
    (hg_meas : ∀ x y' z', AEStronglyMeasurable[shiftedFiltration ℱ j] (fun ω ↦ g ω x y' z') P)
    (hg_zero : MemLp (fun ω ↦ g ω 0 0 0) 2 P) {L : ℝ} (hL : 0 ≤ L)
    (hg_lip : ∀ᵐ ω ∂P, ∀ θ θ_bar : Tri n,
      ‖g ω θ.1 θ.2.1 θ.2.2 - g ω θ_bar.1 θ_bar.2.1 θ_bar.2.2‖ ≤ L * tripleNorm (θ - θ_bar))
    (u₁ u₂ u₃ : SliceL2 ℱ P j (Vec n)) : SliceL2 ℱ P j (Vec n) :=
  ⟨(tripleLift_memLp g hg_meas hg_zero hL hg_lip u₁ u₂ u₃).toLp _,
    mem_lpMeas_iff_aestronglyMeasurable.mpr
      ((aestronglyMeasurable_comp_of_lipschitz (g := fun ω (θ : Tri n) ↦ g ω θ.1 θ.2.1 θ.2.2)
        (fun θ ↦ hg_meas θ.1 θ.2.1 θ.2.2) (tripleLift_lip hL hg_lip)
        ((lpMeas.aestronglyMeasurable u₁).prodMk ((lpMeas.aestronglyMeasurable u₂).prodMk
          (lpMeas.aestronglyMeasurable u₃)))).congr
        (tripleLift_memLp g hg_meas hg_zero hL hg_lip u₁ u₂ u₃).coeFn_toLp.symm)⟩

/-- Almost-everywhere evaluation of `tripleLiftSliceL2`. -/
theorem coeFn_tripleLiftSliceL2 {j : Fin (N + 1)} (g : Ω → Vec n → Vec n → Vec n → Vec n)
    (hg_meas : ∀ x y' z', AEStronglyMeasurable[shiftedFiltration ℱ j] (fun ω ↦ g ω x y' z') P)
    (hg_zero : MemLp (fun ω ↦ g ω 0 0 0) 2 P) {L : ℝ} (hL : 0 ≤ L)
    (hg_lip : ∀ᵐ ω ∂P, ∀ θ θ_bar : Tri n,
      ‖g ω θ.1 θ.2.1 θ.2.2 - g ω θ_bar.1 θ_bar.2.1 θ_bar.2.2‖ ≤ L * tripleNorm (θ - θ_bar))
    (u₁ u₂ u₃ : SliceL2 ℱ P j (Vec n)) :
    ((tripleLiftSliceL2 g hg_meas hg_zero hL hg_lip u₁ u₂ u₃ : Lp (Vec n) 2 P) : Ω → _) =ᵐ[P]
      fun ω ↦ g ω ((u₁ : Lp (Vec n) 2 P) ω) ((u₂ : Lp (Vec n) 2 P) ω)
        ((u₃ : Lp (Vec n) 2 P) ω) :=
  (tripleLift_memLp g hg_meas hg_zero hL hg_lip u₁ u₂ u₃).coeFn_toLp

/-- Superposition lift of the terminal map `Φ` onto `TerminalL2`. -/
noncomputable def terminalPhiSliceL2 {Λ : Vec n → Vec n} {Φ : Ω → Vec n → Vec n}
    {f b σ : Fin N → Ω → Vec n → Vec n → Vec n → Vec n} {L : ℝ}
    (hcoeff : IsFBSDECoeff ℱ P Λ Φ f b σ L) (u : TerminalL2 ℱ P (Vec n)) :
    TerminalL2 ℱ P (Vec n) :=
  let hc := (isFBSDECoeff_iff ℱ P Λ Φ f b σ L).mp hcoeff
  liftLipschitzLpMeas ((shiftedFiltration ℱ).le (Fin.last N)) Φ hc.2.1 hc.2.2.1
    hc.2.2.2.2.2.2.1 u

/-- Almost-everywhere evaluation of `terminalPhiSliceL2`. -/
theorem coeFn_terminalPhiSliceL2 {Λ : Vec n → Vec n} {Φ : Ω → Vec n → Vec n}
    {f b σ : Fin N → Ω → Vec n → Vec n → Vec n → Vec n} {L : ℝ}
    (hcoeff : IsFBSDECoeff ℱ P Λ Φ f b σ L) (u : TerminalL2 ℱ P (Vec n)) :
    ((terminalPhiSliceL2 hcoeff u : Lp (Vec n) 2 P) : Ω → _) =ᵐ[P]
      fun ω ↦ Φ ω ((u : Lp (Vec n) 2 P) ω) :=
  let hc := (isFBSDECoeff_iff ℱ P Λ Φ f b σ L).mp hcoeff
  coeFn_liftLipschitzLpMeas ((shiftedFiltration ℱ).le (Fin.last N)) Φ hc.2.1 hc.2.2.1
    hc.2.2.2.2.2.2.1 u
end SliceLifts

/-! ### 4. Unique Solvability of the Decoupled Homotopy at `α = 0` (`eq:3.10`) -/

section ZeroHomotopy
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N n m_bar m_tilde m : ℕ}

/-- Unique solvability of the decoupled homotopy FBS$\Delta$E (`eq:3.10`) at `α = 0` under
`IsDominationMonotone`. -/
theorem existsUnique_perturbedFBSDESolution_zero
    (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω) [IsProbabilityMeasure P]
    {w : Fin N → Ω → ℝ} (hw : IsMartingaleDiffSeq ℱ P w)
    (Λ : Vec n → Vec n) (Φ : Ω → Vec n → Vec n)
    (f b σ : Fin N → Ω → Vec n → Vec n → Vec n → Vec n)
    (μ ν : ℝ) (M : Matrix (Fin m_bar) (Fin n) ℝ) (G : Ω → Matrix (Fin m_tilde) (Fin n) ℝ)
    (A B C : Fin N → Ω → Matrix (Fin m) (Fin n) ℝ)
    (hdm : IsDominationMonotone ℱ P Λ Φ f b σ μ ν M G A B C) (p : PerturbationSpace ℱ P n) :
    ∃! z : CoupledPathL2 ℱ P n,
      IsPerturbedFBSDESolution ℱ P w Λ Φ f b σ μ ν M G A B C 0 p z.fst z.snd := by
  rw [isDominationMonotone_iff] at hdm; rcases hdm with ⟨hG, hA, hB, hC, hcase, _⟩
  rw [isTerminalEssBounded_iff] at hG; rw [isAdaptedEssBounded_iff] at hA hB hC
  rcases hcase with ⟨_, hν0⟩ | ⟨hμ0, _⟩
  · let y : AdaptedPathL2 ℱ P (Vec n) :=
      WithLp.toLp 2 <| Fin.lastCases p.snd.fst (fun k ↦ -p.snd.snd.fst k)
    let c0 : Vec n := -μ • euclMul (Mᵀ * M) (sliceZeroIso ℱ P (y 0)) + p.fst
    let x0 := constSliceL2 ℱ P 0 c0
    let qS : (k : Fin N) → SliceL2 ℱ P k.castSucc (Vec m) := fun k ↦
      sliceL2EuclMul (hB k).1 (hB k).2 (bsdeCondExp ℱ P y k) +
      sliceL2EuclMul (hC k).1 (hC k).2 (bsdeCondCov ℱ P hw y k)
    let bS : (k : Fin N) → SliceL2 ℱ P k.castSucc (Vec n) := fun k ↦
      -μ • sliceL2MulT (hB k).1 (hB k).2 (qS k) + p.snd.snd.snd.fst k
    let σS : (k : Fin N) → SliceL2 ℱ P k.castSucc (Vec n) := fun k ↦
      -μ • sliceL2MulT (hC k).1 (hC k).2 (qS k) + p.snd.snd.snd.snd k
    let x : AdaptedPathL2 ℱ P (Vec n) := WithLp.toLp 2 <| Fin.cases x0 fun k ↦
      castSliceL2 ℱ P k.castSucc_le_succ (bS k) + mdsDiffusiveStepL2 ℱ P hw k (σS k)
    have hsol : IsPerturbedFBSDESolution ℱ P w Λ Φ f b σ μ 0 M G A B C 0 p x y := by
      rw [isPerturbedFBSDESolution_iff, isFBSDESolution_iff]
      refine ⟨?_, ?_, fun k ↦ ?_, fun k ↦ ?_⟩
      · rw [show x 0 = x0 by simp [x]]
        filter_upwards [coeFn_constSliceL2 ℱ P 0 c0, coeFn_eq_sliceZeroIso ℱ P (y 0)]
          with ω h1 h2; rw [h1, h2]; simp [c0, homotopyΛ_apply]
      · rw [show y (Fin.last N) = p.snd.fst by simp [y]]
        exact ae_of_all P fun _ ↦ by simp [homotopyΦ_apply]
      · have hq : ((qS k : Lp (Vec m) 2 P) : Ω → _) =ᵐ[P] fun ω ↦
            euclMul (B k ω) (P[((y k.succ : Lp _ 2 P) : Ω → _) |
              shiftedFiltration ℱ k.castSucc] ω) +
            euclMul (C k ω) (P[fun ω' ↦ w k ω' • (y k.succ : Lp _ 2 P) ω' |
              shiftedFiltration ℱ k.castSucc] ω) := by
          filter_upwards [sliceL2_add_ae (coeFn_sliceL2EuclMul (hB k).1 (hB k).2 _)
              (coeFn_sliceL2EuclMul (hC k).1 (hC k).2 _),
            coeFn_condExpStepL2 ℱ P k (y k.succ),
            coeFn_mdsCondCovStepL2 ℱ P hw k (y k.succ)] with ω ha hy' hz'
          rw [ha]; simp only [bsdeCondExp_apply, bsdeCondCov_apply, hy', hz']
        have hb := sliceL2_add_ae (u₂ := p.snd.snd.snd.fst k)
          (sliceL2_smul_ae (-μ) (coeFn_sliceL2MulT (hB k).1 (hB k).2 (qS k))) EventuallyEq.rfl
        have hσ := sliceL2_add_ae (u₂ := p.snd.snd.snd.snd k)
          (sliceL2_smul_ae (-μ) (coeFn_sliceL2MulT (hC k).1 (hC k).2 (qS k))) EventuallyEq.rfl
        rw [show x k.succ = castSliceL2 ℱ P k.castSucc_le_succ (bS k) +
          mdsDiffusiveStepL2 ℱ P hw k (σS k) by simp [x]]
        filter_upwards [sliceL2_add_ae (u₁ := castSliceL2 ℱ P k.castSucc_le_succ (bS k))
            EventuallyEq.rfl (coeFn_mdsDiffusiveStepL2 ℱ P hw k (σS k)),
          hb, hσ, hq] with ω h1 h2 h3 h4
        rw [h1, coe_castSliceL2, h2, h3, h4]
        simp only [homotopyB_apply, homotopySigma_apply, euclMul_add_right]; module
      · rw [show y k.castSucc = -p.snd.snd.fst k by simp [y]]
        filter_upwards [sliceL2_neg_ae (u := p.snd.snd.fst k) EventuallyEq.rfl] with ω hn
        rw [hn]; simp [homotopyF_apply]
    refine ⟨WithLp.toLp 2 (x, y), by rw [hν0]; exact hsol, fun z' hz' ↦ ?_⟩
    rw [hν0, isPerturbedFBSDESolution_iff, isFBSDESolution_iff] at hz'
    have hsol' := (isFBSDESolution_iff ℱ P w _ _ _ _ _ _ _).mp
      ((isPerturbedFBSDESolution_iff ℱ P w Λ Φ f b σ μ 0 M G A B C 0 p x y).mp hsol)
    have hy_eq : z'.snd = y := by
      ext j : 1; induction j using Fin.lastCases with
      | last =>
        rw [show y (Fin.last N) = p.snd.fst by simp [y]]
        exact sliceL2_ext_ae.mpr (hz'.2.1.mono fun _ hω ↦ by simpa [homotopyΦ_apply] using hω)
      | cast k =>
        rw [show y k.castSucc = -p.snd.snd.fst k by simp [y]]
        exact sliceL2_ext_ae.mpr <| by
          filter_upwards [hz'.2.2.2 k, sliceL2_neg_ae (u := p.snd.snd.fst k) EventuallyEq.rfl]
            with ω hω hn; rw [hn, hω]; simp [homotopyF_apply]
    have hx_eq : z'.fst = x := by
      ext j : 1; induction j using Fin.induction with
      | zero => exact sliceL2_ext_ae.mpr (hz'.1.trans (by rw [hy_eq]; exact hsol'.1.symm))
      | succ k ih =>
        exact sliceL2_ext_ae.mpr ((hz'.2.2.1 k).trans
          (by rw [hy_eq, ih]; exact (hsol'.2.2.1 k).symm))
    exact WithLp.ofLp_injective 2 (Prod.ext hx_eq hy_eq)
  · let x : AdaptedPathL2 ℱ P (Vec n) :=
      WithLp.toLp 2 <| Fin.cases (constSliceL2 ℱ P 0 p.fst) fun k ↦
        castSliceL2 ℱ P k.castSucc_le_succ (p.snd.snd.snd.fst k) +
          mdsDiffusiveStepL2 ℱ P hw k (p.snd.snd.snd.snd k)
    let yN : TerminalL2 ℱ P (Vec n) :=
      ν • sliceL2MulT hG.1 hG.2 (sliceL2EuclMul hG.1 hG.2 (x (Fin.last N))) + p.snd.fst
    let yS : (k : Fin N) → SliceL2 ℱ P k.castSucc (Vec n) := fun k ↦
      ν • sliceL2MulT (hA k).1 (hA k).2 (sliceL2EuclMul (hA k).1 (hA k).2 (x k.castSucc)) -
        p.snd.snd.fst k
    let y : AdaptedPathL2 ℱ P (Vec n) := WithLp.toLp 2 <| Fin.lastCases yN yS
    have hsol : IsPerturbedFBSDESolution ℱ P w Λ Φ f b σ 0 ν M G A B C 0 p x y := by
      rw [isPerturbedFBSDESolution_iff, isFBSDESolution_iff]
      refine ⟨?_, ?_, fun k ↦ ?_, fun k ↦ ?_⟩
      · rw [show x 0 = constSliceL2 ℱ P 0 p.fst by simp [x]]
        filter_upwards [coeFn_constSliceL2 ℱ P 0 p.fst] with ω h1
        simpa [homotopyΛ_apply] using h1
      · have h1 := sliceL2_add_ae (u₂ := p.snd.fst)
          (sliceL2_smul_ae ν (coeFn_sliceL2MulT hG.1 hG.2
            (sliceL2EuclMul hG.1 hG.2 (x (Fin.last N))))) EventuallyEq.rfl
        rw [show y (Fin.last N) = yN by simp [y]]
        filter_upwards [h1, coeFn_sliceL2EuclMul hG.1 hG.2 (x (Fin.last N))] with ω ha hGω
        rw [ha, hGω, ← euclMul_mul]; simp [homotopyΦ_apply]
      · rw [show x k.succ = castSliceL2 ℱ P k.castSucc_le_succ (p.snd.snd.snd.fst k) +
          mdsDiffusiveStepL2 ℱ P hw k (p.snd.snd.snd.snd k) by simp [x]]
        filter_upwards [sliceL2_add_ae
            (u₁ := castSliceL2 ℱ P k.castSucc_le_succ (p.snd.snd.snd.fst k))
            EventuallyEq.rfl (coeFn_mdsDiffusiveStepL2 ℱ P hw k (p.snd.snd.snd.snd k))] with ω h1
        rw [h1, coe_castSliceL2]; simp [homotopyB_apply, homotopySigma_apply]
      · have h1 := sliceL2_sub_ae (u₂ := p.snd.snd.fst k)
          (sliceL2_smul_ae ν (coeFn_sliceL2MulT (hA k).1 (hA k).2
            (sliceL2EuclMul (hA k).1 (hA k).2 (x k.castSucc)))) EventuallyEq.rfl
        rw [show y k.castSucc = yS k by simp [y]]
        filter_upwards [h1, coeFn_sliceL2EuclMul (hA k).1 (hA k).2 (x k.castSucc)] with ω hs hAω
        rw [hs, hAω, ← euclMul_mul, homotopyF_apply, zero_smul, sub_zero, zero_sub]; module
    refine ⟨WithLp.toLp 2 (x, y), by rw [hμ0]; exact hsol, fun z' hz' ↦ ?_⟩
    rw [hμ0, isPerturbedFBSDESolution_iff, isFBSDESolution_iff] at hz'
    have hsol' := (isFBSDESolution_iff ℱ P w _ _ _ _ _ _ _).mp
      ((isPerturbedFBSDESolution_iff ℱ P w Λ Φ f b σ 0 ν M G A B C 0 p x y).mp hsol)
    have hx_eq : z'.fst = x := by
      ext j : 1; induction j using Fin.induction with
      | zero =>
        rw [show x 0 = constSliceL2 ℱ P 0 p.fst by simp [x]]
        exact sliceL2_ext_ae.mpr <| by
          filter_upwards [hz'.1, coeFn_constSliceL2 ℱ P 0 p.fst] with ω hω hc
          rw [hc, hω]; simp [homotopyΛ_apply]
      | succ k =>
        exact sliceL2_ext_ae.mpr <| by
          filter_upwards [hz'.2.2.1 k, hsol'.2.2.1 k] with ω h1 h2
          simp only [homotopyB_apply, homotopySigma_apply, zero_smul, mul_zero, sub_self,
            zero_add] at h1 h2 ⊢; exact h1.trans h2.symm
    have hy_eq : z'.snd = y := by
      ext j : 1; induction j using Fin.reverseInduction with
      | last => exact sliceL2_ext_ae.mpr (hz'.2.1.trans (by rw [hx_eq]; exact hsol'.2.1.symm))
      | cast k ih =>
        exact sliceL2_ext_ae.mpr ((hz'.2.2.2 k).trans
          (by rw [hx_eq, ih]; exact (hsol'.2.2.2 k).symm))
    exact WithLp.ofLp_injective 2 (Prod.ext hx_eq hy_eq)
end ZeroHomotopy

end Papers.arxiv_2410_01749
