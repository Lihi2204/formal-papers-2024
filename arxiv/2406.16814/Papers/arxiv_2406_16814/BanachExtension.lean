module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Qinian Jin and Yanjun Liu,
"Convergence analysis of a stochastic heavy-ball method for linear ill-posed problems",
arXiv:2406.16814 (v1), https://arxiv.org/abs/2406.16814. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2406_16814.Basic
public import PaperLib.Optimization.FirstOrder.BregmanMirror.BanachConjugate

/-!
# Stochastic Heavy-Ball Method in Banach Spaces: Algorithm 2 and Gronwall Lemma

Banach-space extension of the stochastic heavy-ball method (Algorithm 2) for linear ill-posed
systems $A_i x = y_i$ ($i = 1, \dots, p$) regularized by a proper, lower semicontinuous,
$\mu$-strongly convex functional $\mathcal{R} : X \to (-\infty, \infty]$, including existence and
uniqueness of $\mathcal{R}$-minimizing solutions, dual/primal iterations, discrepancy-principle
step rules, deterministic prefix measurability, and the nonlinear discrete Gronwall inequality.

## Main declarations

- **$\mathcal{R}$-minimizing solutions**: `Papers.arxiv_2406_16814.IsRMinimizingSolution`,
  `Papers.arxiv_2406_16814.isRMinimizingSolution_def`,
  `Papers.arxiv_2406_16814.isRMinimizingSolution_iff`,
  `Papers.arxiv_2406_16814.IsRMinimizingSolution.eq`,
  `Papers.arxiv_2406_16814.existsUnique_isRMinimizingSolution`.
- **Algorithm 2 & dual sequences**: `Papers.arxiv_2406_16814.banachShbDualXi`,
  `Papers.arxiv_2406_16814.banachShbPrimalX`, `Papers.arxiv_2406_16814.banachShbDualLambda`,
  `Papers.arxiv_2406_16814.banachShbDualU`, `Papers.arxiv_2406_16814.banachShbDualU_succ_apply`,
  `Papers.arxiv_2406_16814.bundledBanachAdjoint_banachShbDualU`,
  `Papers.arxiv_2406_16814.banachShbBregmanGap`, `Papers.arxiv_2406_16814.banachShbDualEnergy`,
  `Papers.arxiv_2406_16814.HasBanachSourceCondition`.
- **Measurability & integrability**: `Papers.arxiv_2406_16814.integrable_banachShbDualEnergy`,
  `Papers.arxiv_2406_16814.integrable_banachShbBregmanGap`,
  `Papers.arxiv_2406_16814.integrable_norm_banachShbPrimalX_sub_sq`.
- **Nonlinear Gronwall inequality**: `Papers.arxiv_2406_16814.nonlinear_gronwall_sq_le`.
- **Banach-space discrepancy-principle step rule**:
  `Papers.arxiv_2406_16814.banachShbDiscrepancyDualXi`,
  `Papers.arxiv_2406_16814.banachShbDiscrepancyPrimalX`,
  `Papers.arxiv_2406_16814.banachShbDiscrepancyPrimalX_eq_initial_of_forall_le`.

## Source correspondence

Formalizes the setup, Lemma 3.1, and Remark 3.2 of Section 3 (`\label{sect3}`, lines 920–1039,
1214–1220) of Qinian Jin and Yanjun Liu, "Convergence analysis of a stochastic heavy-ball method
for linear ill-posed problems", `arXiv:2406.16814v1`
(`main-2024.tex`):
- `\label{SHB.B1}` (lines 936–943): `IsRMinimizingSolution`, `IsRMinimizingSolution.eq`,
  `existsUnique_isRMinimizingSolution`.
- Algorithm 2 (`\label{alg:SHB2}`, lines 987–1025) & `\label{SC2}`: `banachShbDualXi`,
  `banachShbPrimalX`, `banachShbDualLambda`, `banachShbDualU`, `banachShbBregmanGap`,
  `banachShbDualEnergy`, `HasBanachSourceCondition`.
- Lemma 3.1 (`\label{rbdgm.lem4}`, lines 1030–1039): `nonlinear_gronwall_sq_le`.
- Remark 3.2 (`\label{DP}`, lines 1214–1220): `banachShbDiscrepancyDualXi`,
  `banachShbDiscrepancyPrimalX`, `banachShbDiscrepancyPrimalX_eq_initial_of_forall_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_16814

open Filter MeasureTheory Metric PaperLib.Optimization ProbabilityTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### $\mathcal{R}$-Minimizing Solutions in Banach Spaces -/

section RMinimizingDefs
variable {p : ℕ} {X : Type*} {Y : Fin p → Type*}
  [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [∀ i, SeminormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]

/-- Predicate stating that $x^\dagger \in \mathrm{dom}\,\mathcal{R}$ is an
$\mathcal{R}$-minimizing solution of $A_i x = y_i$ ($i = 1, \dots, p$): $x^\dagger$ solves all
$p$ equations and minimizes $\mathcal{R}(x)$ over all solutions. -/
def IsRMinimizingSolution (R : X → EReal) (A : ∀ i : Fin p, X →L[ℝ] Y i)
    (y : ∀ i : Fin p, Y i) (xDag : X) : Prop :=
  R xDag ≠ ⊤ ∧ (∀ i, A i xDag = y i) ∧ ∀ x, (∀ i, A i x = y i) → R xDag ≤ R x
theorem isRMinimizingSolution_def (R : X → EReal) (A : ∀ i : Fin p, X →L[ℝ] Y i)
    (y : ∀ i : Fin p, Y i) (xDag : X) :
    IsRMinimizingSolution R A y xDag =
      (R xDag ≠ ⊤ ∧ (∀ i, A i xDag = y i) ∧ ∀ x, (∀ i, A i x = y i) → R xDag ≤ R x) := rfl
@[simp, grind =]
theorem isRMinimizingSolution_iff {R : X → EReal} {A : ∀ i : Fin p, X →L[ℝ] Y i}
    {y : ∀ i : Fin p, Y i} {xDag : X} :
    IsRMinimizingSolution R A y xDag ↔
      R xDag ≠ ⊤ ∧ (∀ i, A i xDag = y i) ∧ ∀ x, (∀ i, A i x = y i) → R xDag ≤ R x := Iff.rfl

theorem IsRMinimizingSolution.ne_top {R : X → EReal} {A : ∀ i : Fin p, X →L[ℝ] Y i}
    {y : ∀ i : Fin p, Y i} {xDag : X} (h : IsRMinimizingSolution R A y xDag) : R xDag ≠ ⊤ := h.1

theorem IsRMinimizingSolution.solves {R : X → EReal} {A : ∀ i : Fin p, X →L[ℝ] Y i}
    {y : ∀ i : Fin p, Y i} {xDag : X} (h : IsRMinimizingSolution R A y xDag) (i : Fin p) :
    A i xDag = y i := h.2.1 i

theorem IsRMinimizingSolution.le_of_solves {R : X → EReal} {A : ∀ i : Fin p, X →L[ℝ] Y i}
    {y : ∀ i : Fin p, Y i} {xDag x : X} (h : IsRMinimizingSolution R A y xDag)
    (hx : ∀ i, A i x = y i) : R xDag ≤ R x := h.2.2 x hx
end RMinimizingDefs

section RMinimizingNormed
variable {p : ℕ} {X : Type*} {Y : Fin p → Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [∀ i, SeminormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]

private lemma convex_solutionSet (A : ∀ i : Fin p, X →L[ℝ] Y i) (y : ∀ i : Fin p, Y i) :
    Convex ℝ {x : X | ∀ i, A i x = y i} := by
  intro x hx z hz a b ha hb hab i
  change ∀ j, A j x = y j at hx
  change ∀ j, A j z = y j at hz
  rw [map_add, map_smul, map_smul, hx i, hz i, ← add_smul, hab, one_smul]

/-- Uniqueness of the $\mathcal{R}$-minimizing solution on any real normed space when
$\mathcal{R}$ is $\mu$-strongly convex with $\mu > 0$. -/
theorem IsRMinimizingSolution.eq {μ : ℝ} {R : X → EReal} {A : ∀ i : Fin p, X →L[ℝ] Y i}
    {y : ∀ i : Fin p, Y i} {x₁ x₂ : X} (hμ : 0 < μ) (hR : IsERealStronglyConvex μ R)
    (h₁ : IsRMinimizingSolution R A y x₁) (h₂ : IsRMinimizingSolution R A y x₂) :
    x₁ = x₂ := by
  let S : Set X := {x : X | ∀ i, A i x = y i}
  have hS : Convex ℝ S := convex_solutionSet A y
  have hg₁ := mul_norm_sq_le_sub_of_isMinOn hR hS h₁.2.1 h₁.1
    (isMinOn_iff.mpr h₁.2.2) h₂.2.1 h₂.1
  have hg₂ := mul_norm_sq_le_sub_of_isMinOn hR hS h₂.2.1 h₂.1
    (isMinOn_iff.mpr h₂.2.2) h₁.2.1 h₁.1
  rw [norm_sub_rev x₂ x₁] at hg₁
  have hsq : ‖x₁ - x₂‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖x₁ - x₂‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))
end RMinimizingNormed

section RMinimizingBanach
variable {p : ℕ} {X : Type*} {Y : Fin p → Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]

/-- Existence and uniqueness of the $\mathcal{R}$-minimizing solution on a real Banach space $X$
when $\mathcal{R}$ is proper on the solution set, lower semicontinuous, and $\mu$-strongly
convex with $\mu > 0$. -/
theorem existsUnique_isRMinimizingSolution {μ : ℝ} {R : X → EReal}
    {A : ∀ i : Fin p, X →L[ℝ] Y i} {y : ∀ i : Fin p, Y i}
    (hμ : 0 < μ) (hR : IsERealStronglyConvex μ R) (hlsc : LowerSemicontinuous R)
    (hcons : ∃ x, R x ≠ ⊤ ∧ ∀ i, A i x = y i) :
    ∃! xDag, IsRMinimizingSolution R A y xDag := by
  let S : Set X := {x : X | ∀ i, A i x = y i}
  have hS_eq : S = ⋂ i : Fin p, {x : X | A i x = y i} := by ext x; simp [S]
  have hS_closed : IsClosed S := by
    rw [hS_eq]
    exact isClosed_iInter fun i ↦ isClosed_eq (A i).continuous continuous_const
  obtain ⟨x₀, hx₀_top, hx₀_sol⟩ := hcons
  obtain ⟨xDag, ⟨hxDag_S, hxDag_top, hxDag_min⟩, huniq⟩ :=
    existsUnique_isMinOn_of_isERealStronglyConvex hμ hR hlsc hS_closed (convex_solutionSet A y)
      ⟨x₀, hx₀_sol, hx₀_top⟩
  exact ⟨xDag, ⟨hxDag_top, hxDag_S, hxDag_min⟩, fun z hz ↦ huniq z ⟨hz.2.1, hz.1, hz.2.2⟩⟩
end RMinimizingBanach

/-! ### Algorithm 2: Banach-Space Stochastic Heavy-Ball Method -/

section BanachIterations
variable {p : ℕ} {Ω X : Type*} {Y : Fin p → Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)]

/-- Auxiliary state-pair recursion `(ξ_n, ξ_{n-1})` for Algorithm 2 dual iterates. -/
noncomputable def banachShbDualXiPair (R : X → EReal)
    (A : ∀ i : Fin p, X →L[ℝ] Y i) (yδ : ∀ i : Fin p, Y i) (η : Fin p → ℝ)
    (idx : ℕ → Ω → Fin p) : ℕ → Ω → StrongDual ℝ X × StrongDual ℝ X
  | 0, _ => (0, 0)
  | n + 1, ω =>
    let cur := (banachShbDualXiPair R A yδ η idx n ω).1
    let prev := (banachShbDualXiPair R A yδ η idx n ω).2
    let i := idx n ω
    let xn := banachConjGrad R cur
    (cur - (shbAlpha n * η i) • banachAdjoint (A i) (A i xn - yδ i) + shbBeta n • (cur - prev),
      cur)

/-- Dual iterate sequence $\xi_n^\delta(\omega) \in X^*$ of Algorithm 2 initialized at
$\xi_{-1}^\delta = \xi_0^\delta = 0$. -/
noncomputable def banachShbDualXi (R : X → EReal) (A : ∀ i : Fin p, X →L[ℝ] Y i)
    (yδ : ∀ i : Fin p, Y i) (η : Fin p → ℝ) (idx : ℕ → Ω → Fin p)
    (n : ℕ) (ω : Ω) : StrongDual ℝ X :=
  (banachShbDualXiPair R A yδ η idx n ω).1

private theorem banachShbDualXiPair_snd (R : X → EReal) (A : ∀ i : Fin p, X →L[ℝ] Y i)
    (yδ : ∀ i : Fin p, Y i) (η : Fin p → ℝ) (idx : ℕ → Ω → Fin p) (n : ℕ) (ω : Ω) :
    (banachShbDualXiPair R A yδ η idx n ω).2 = banachShbDualXi R A yδ η idx (n - 1) ω := by
  cases n <;> simp [banachShbDualXiPair, banachShbDualXi]

@[simp, grind =] theorem banachShbDualXi_zero (R : X → EReal) (A : ∀ i : Fin p, X →L[ℝ] Y i)
    (yδ : ∀ i : Fin p, Y i) (η : Fin p → ℝ) (idx : ℕ → Ω → Fin p) (ω : Ω) :
    banachShbDualXi R A yδ η idx 0 ω = 0 := rfl

/-- Primal iterate sequence $x_n^\delta(\omega) = \nabla \mathcal{R}^*(\xi_n^\delta(\omega)) \in X$
of Algorithm 2. -/
noncomputable def banachShbPrimalX (R : X → EReal) (A : ∀ i : Fin p, X →L[ℝ] Y i)
    (yδ : ∀ i : Fin p, Y i) (η : Fin p → ℝ) (idx : ℕ → Ω → Fin p)
    (n : ℕ) (ω : Ω) : X :=
  banachConjGrad R (banachShbDualXi R A yδ η idx n ω)
theorem banachShbPrimalX_def (R : X → EReal) (A : ∀ i : Fin p, X →L[ℝ] Y i)
    (yδ : ∀ i : Fin p, Y i) (η : Fin p → ℝ) (idx : ℕ → Ω → Fin p) (n : ℕ) (ω : Ω) :
    banachShbPrimalX R A yδ η idx n ω = banachConjGrad R (banachShbDualXi R A yδ η idx n ω) :=
  rfl
@[simp, grind =] theorem banachShbPrimalX_zero (R : X → EReal) (A : ∀ i : Fin p, X →L[ℝ] Y i)
    (yδ : ∀ i : Fin p, Y i) (η : Fin p → ℝ) (idx : ℕ → Ω → Fin p) (ω : Ω) :
    banachShbPrimalX R A yδ η idx 0 ω = banachConjGrad R 0 := rfl

/-- Two-step recursion for `banachShbDualXi` with $\xi_{-1}^\delta = \xi_0^\delta = 0$. -/
theorem banachShbDualXi_succ (R : X → EReal) (A : ∀ i : Fin p, X →L[ℝ] Y i)
    (yδ : ∀ i : Fin p, Y i) (η : Fin p → ℝ) (idx : ℕ → Ω → Fin p) (n : ℕ) (ω : Ω) :
    banachShbDualXi R A yδ η idx (n + 1) ω =
      banachShbDualXi R A yδ η idx n ω -
        (shbAlpha n * η (idx n ω)) •
          banachAdjoint (A (idx n ω))
            (A (idx n ω) (banachShbPrimalX R A yδ η idx n ω) - yδ (idx n ω)) +
        shbBeta n •
          (banachShbDualXi R A yδ η idx n ω - banachShbDualXi R A yδ η idx (n - 1) ω) := by
  simp only [banachShbDualXi, banachShbDualXiPair, banachShbDualXiPair_snd, banachShbPrimalX_def]

/-- Auxiliary state-pair recursion `(λ_n, λ_{n-1})` in `PiLp 2 Y` for Algorithm 2. -/
noncomputable def banachShbDualLambdaPair (R : X → EReal)
    (A : ∀ i : Fin p, X →L[ℝ] Y i) (yδ : ∀ i : Fin p, Y i) (η : Fin p → ℝ)
    (idx : ℕ → Ω → Fin p) : ℕ → Ω → PiLp 2 Y × PiLp 2 Y
  | 0, _ => (0, 0)
  | n + 1, ω =>
    let cur := (banachShbDualLambdaPair R A yδ η idx n ω).1
    let prev := (banachShbDualLambdaPair R A yδ η idx n ω).2
    let i := idx n ω
    let xn := banachShbPrimalX R A yδ η idx n ω
    (cur + shbBeta n • (cur - prev) - (shbAlpha n * η i) • PiLp.single 2 i (A i xn - yδ i), cur)

/-- Lifted dual sequence $\lambda_n^\delta(\omega) \in \bigoplus_{i=1}^p Y_i$ initialized at
$\lambda_{-1}^\delta = \lambda_0^\delta = 0$ satisfying
$\xi_n^\delta = A^* \lambda_n^\delta$. -/
noncomputable def banachShbDualLambda (R : X → EReal) (A : ∀ i : Fin p, X →L[ℝ] Y i)
    (yδ : ∀ i : Fin p, Y i) (η : Fin p → ℝ) (idx : ℕ → Ω → Fin p)
    (n : ℕ) (ω : Ω) : PiLp 2 Y :=
  (banachShbDualLambdaPair R A yδ η idx n ω).1

private theorem banachShbDualLambdaPair_snd (R : X → EReal) (A : ∀ i : Fin p, X →L[ℝ] Y i)
    (yδ : ∀ i : Fin p, Y i) (η : Fin p → ℝ) (idx : ℕ → Ω → Fin p) (n : ℕ) (ω : Ω) :
    (banachShbDualLambdaPair R A yδ η idx n ω).2 =
      banachShbDualLambda R A yδ η idx (n - 1) ω := by
  cases n <;> simp [banachShbDualLambdaPair, banachShbDualLambda]

@[simp, grind =] theorem banachShbDualLambda_zero (R : X → EReal) (A : ∀ i : Fin p, X →L[ℝ] Y i)
    (yδ : ∀ i : Fin p, Y i) (η : Fin p → ℝ) (idx : ℕ → Ω → Fin p) (ω : Ω) :
    banachShbDualLambda R A yδ η idx 0 ω = 0 := rfl

/-- Vector update formula for `banachShbDualLambda` in `PiLp 2 Y`. -/
theorem banachShbDualLambda_succ (R : X → EReal) (A : ∀ i : Fin p, X →L[ℝ] Y i)
    (yδ : ∀ i : Fin p, Y i) (η : Fin p → ℝ) (idx : ℕ → Ω → Fin p) (n : ℕ) (ω : Ω) :
    banachShbDualLambda R A yδ η idx (n + 1) ω =
      banachShbDualLambda R A yδ η idx n ω +
        shbBeta n •
          (banachShbDualLambda R A yδ η idx n ω - banachShbDualLambda R A yδ η idx (n - 1) ω) -
        (shbAlpha n * η (idx n ω)) •
          PiLp.single 2 (idx n ω)
            (A (idx n ω) (banachShbPrimalX R A yδ η idx n ω) - yδ (idx n ω)) := by
  simp only [banachShbDualLambda, banachShbDualLambdaPair, banachShbDualLambdaPair_snd]

/-- Adjoint representation $\xi_n^\delta = A^* \lambda_n^\delta$ connecting `banachShbDualXi`
and `banachShbDualLambda`. -/
theorem banachShbDualXi_eq_bundledBanachAdjoint_banachShbDualLambda (R : X → EReal)
    (A : ∀ i : Fin p, X →L[ℝ] Y i) (yδ : ∀ i : Fin p, Y i) (η : Fin p → ℝ)
    (idx : ℕ → Ω → Fin p) (n : ℕ) (ω : Ω) :
    banachShbDualXi R A yδ η idx n ω =
      bundledBanachAdjoint A (banachShbDualLambda R A yδ η idx n ω) := by
  suffices ∀ k ≤ n, banachShbDualXi R A yδ η idx k ω =
      bundledBanachAdjoint A (banachShbDualLambda R A yδ η idx k ω) from this n le_rfl
  induction n with
  | zero => intro k hk; obtain rfl := Nat.eq_zero_of_le_zero hk; simp
  | succ n ih =>
    intro k hk
    rcases Nat.of_le_succ hk with hle | rfl
    · exact ih k hle
    · simp only [banachShbDualXi_succ, banachShbDualLambda_succ, map_sub, map_add, map_smul,
        bundledBanachAdjoint_single, ih n le_rfl, ih (n - 1) (Nat.sub_le n 1)]
      abel_nf

/-- Auxiliary dual sequence $u_n^\delta := \lambda_n^\delta + n(\lambda_n^\delta -
\lambda_{n-1}^\delta)$ in `PiLp 2 Y`. -/
noncomputable def banachShbDualU (R : X → EReal) (A : ∀ i : Fin p, X →L[ℝ] Y i)
    (yδ : ∀ i : Fin p, Y i) (η : Fin p → ℝ) (idx : ℕ → Ω → Fin p)
    (n : ℕ) (ω : Ω) : PiLp 2 Y :=
  banachShbDualLambda R A yδ η idx n ω +
    (n : ℝ) •
      (banachShbDualLambda R A yδ η idx n ω - banachShbDualLambda R A yδ η idx (n - 1) ω)
theorem banachShbDualU_def (R : X → EReal) (A : ∀ i : Fin p, X →L[ℝ] Y i)
    (yδ : ∀ i : Fin p, Y i) (η : Fin p → ℝ) (idx : ℕ → Ω → Fin p) (n : ℕ) (ω : Ω) :
    banachShbDualU R A yδ η idx n ω =
      banachShbDualLambda R A yδ η idx n ω +
        (n : ℝ) •
          (banachShbDualLambda R A yδ η idx n ω - banachShbDualLambda R A yδ η idx (n - 1) ω) :=
  rfl
@[simp, grind =] theorem banachShbDualU_zero (R : X → EReal) (A : ∀ i : Fin p, X →L[ℝ] Y i)
    (yδ : ∀ i : Fin p, Y i) (η : Fin p → ℝ) (idx : ℕ → Ω → Fin p) (ω : Ω) :
    banachShbDualU R A yδ η idx 0 ω = 0 := by simp [banachShbDualU_def]

/-- Vector update formula $u_{n+1}^\delta = u_n^\delta - \eta_{i_n} e_{i_n}(A_{i_n} x_n^\delta -
y_{i_n}^\delta)$ for `banachShbDualU`. -/
theorem banachShbDualU_succ (R : X → EReal) (A : ∀ i : Fin p, X →L[ℝ] Y i)
    (yδ : ∀ i : Fin p, Y i) (η : Fin p → ℝ) (idx : ℕ → Ω → Fin p) (n : ℕ) (ω : Ω) :
    banachShbDualU R A yδ η idx (n + 1) ω =
      banachShbDualU R A yδ η idx n ω -
        η (idx n ω) •
          PiLp.single 2 (idx n ω)
            (A (idx n ω) (banachShbPrimalX R A yδ η idx n ω) - yδ (idx n ω)) := by
  let l1 := banachShbDualLambda R A yδ η idx (n + 1) ω
  let l0 := banachShbDualLambda R A yδ η idx n ω
  let lm1 := banachShbDualLambda R A yδ η idx (n - 1) ω
  let s := PiLp.single 2 (idx n ω)
    (A (idx n ω) (banachShbPrimalX R A yδ η idx n ω) - yδ (idx n ω))
  have hl1 : l1 = l0 + shbBeta n • (l0 - lm1) - (shbAlpha n * η (idx n ω)) • s :=
    banachShbDualLambda_succ R A yδ η idx n ω
  have hu1 : banachShbDualU R A yδ η idx (n + 1) ω =
      ((n : ℝ) + 2) • l1 - ((n : ℝ) + 1) • l0 := by
    rw [banachShbDualU_def]
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, l1, l0, add_smul, two_smul,
      one_smul, smul_sub]
    abel
  have hmul : ((n : ℝ) + 2) • l1 =
      ((n : ℝ) + 2) • l0 + (n : ℝ) • (l0 - lm1) - η (idx n ω) • s := by
    rw [hl1, smul_sub, smul_add, smul_smul, smul_smul, mul_shbBeta, ← mul_assoc, mul_shbAlpha,
      one_mul]
  have hsub : ((n : ℝ) + 2) • l0 - ((n : ℝ) + 1) • l0 = l0 := by
    rw [← sub_smul]; ring_nf; exact one_smul ℝ l0
  rw [hu1, hmul]
  calc
    (((n : ℝ) + 2) • l0 + (n : ℝ) • (l0 - lm1) - η (idx n ω) • s) - ((n : ℝ) + 1) • l0
      = (((n : ℝ) + 2) • l0 - ((n : ℝ) + 1) • l0) + (n : ℝ) • (l0 - lm1) - η (idx n ω) • s := by
        abel
    _ = banachShbDualU R A yδ η idx n ω - η (idx n ω) • s := by
        rw [hsub, banachShbDualU_def]

/-- Componentwise one-step coordinate update of `banachShbDualU`. -/
theorem banachShbDualU_succ_apply (R : X → EReal) (A : ∀ i : Fin p, X →L[ℝ] Y i)
    (yδ : ∀ i : Fin p, Y i) (η : Fin p → ℝ) (idx : ℕ → Ω → Fin p)
    (n : ℕ) (ω : Ω) (i : Fin p) :
    banachShbDualU R A yδ η idx (n + 1) ω i =
      if i = idx n ω then
        banachShbDualU R A yδ η idx n ω i -
          η i • (A i (banachShbPrimalX R A yδ η idx n ω) - yδ i)
      else
        banachShbDualU R A yδ η idx n ω i := by
  rw [banachShbDualU_succ]
  by_cases h : i = idx n ω
  · subst h; simp
  · simp [h]

@[simp, grind =] theorem banachShbDualU_succ_apply_same (R : X → EReal)
    (A : ∀ i : Fin p, X →L[ℝ] Y i) (yδ : ∀ i : Fin p, Y i) (η : Fin p → ℝ)
    (idx : ℕ → Ω → Fin p) (n : ℕ) (ω : Ω) :
    banachShbDualU R A yδ η idx (n + 1) ω (idx n ω) =
      banachShbDualU R A yδ η idx n ω (idx n ω) -
        η (idx n ω) • (A (idx n ω) (banachShbPrimalX R A yδ η idx n ω) - yδ (idx n ω)) := by
  simp [banachShbDualU_succ_apply]

theorem banachShbDualU_succ_apply_of_ne (R : X → EReal) (A : ∀ i : Fin p, X →L[ℝ] Y i)
    (yδ : ∀ i : Fin p, Y i) (η : Fin p → ℝ) (idx : ℕ → Ω → Fin p)
    (n : ℕ) (ω : Ω) {i : Fin p} (hi : i ≠ idx n ω) :
    banachShbDualU R A yδ η idx (n + 1) ω i = banachShbDualU R A yδ η idx n ω i := by
  simp [banachShbDualU_succ_apply, hi]

/-- Adjoint image identity $A^* u_n^\delta = \xi_n^\delta + n(\xi_n^\delta - \xi_{n-1}^\delta)$. -/
theorem bundledBanachAdjoint_banachShbDualU (R : X → EReal) (A : ∀ i : Fin p, X →L[ℝ] Y i)
    (yδ : ∀ i : Fin p, Y i) (η : Fin p → ℝ) (idx : ℕ → Ω → Fin p) (n : ℕ) (ω : Ω) :
    bundledBanachAdjoint A (banachShbDualU R A yδ η idx n ω) =
      banachShbDualXi R A yδ η idx n ω +
        (n : ℝ) • (banachShbDualXi R A yδ η idx n ω - banachShbDualXi R A yδ η idx (n - 1) ω) := by
  rw [banachShbDualU_def, map_add, map_smul, map_sub,
    ← banachShbDualXi_eq_bundledBanachAdjoint_banachShbDualLambda R A yδ η idx n ω,
    ← banachShbDualXi_eq_bundledBanachAdjoint_banachShbDualLambda R A yδ η idx (n - 1) ω]

/-- Bregman iterate gap $\Delta_n^\delta(\omega) := D_{\mathcal{R}}^{\xi_n^\delta}
(x^\dagger, x_n^\delta)$. -/
noncomputable def banachShbBregmanGap (R : X → EReal) (A : ∀ i : Fin p, X →L[ℝ] Y i)
    (yδ : ∀ i : Fin p, Y i) (η : Fin p → ℝ) (idx : ℕ → Ω → Fin p)
    (xDag : X) (n : ℕ) (ω : Ω) : ℝ :=
  banachSubgradBregmanDiv R (banachShbDualXi R A yδ η idx n ω) xDag
    (banachShbPrimalX R A yδ η idx n ω)
theorem banachShbBregmanGap_def (R : X → EReal) (A : ∀ i : Fin p, X →L[ℝ] Y i)
    (yδ : ∀ i : Fin p, Y i) (η : Fin p → ℝ) (idx : ℕ → Ω → Fin p)
    (xDag : X) (n : ℕ) (ω : Ω) :
    banachShbBregmanGap R A yδ η idx xDag n ω =
      banachSubgradBregmanDiv R (banachShbDualXi R A yδ η idx n ω) xDag
        (banachShbPrimalX R A yδ η idx n ω) := rfl

/-- Weighted dual energy $r_n^\delta(\omega) := \sum_{i=1}^p \frac{1}{\eta_i}
\|u_{n,i}^\delta(\omega) - \lambda_i^\dagger\|^2$. -/
noncomputable def banachShbDualEnergy (R : X → EReal) (A : ∀ i : Fin p, X →L[ℝ] Y i)
    (yδ : ∀ i : Fin p, Y i) (η : Fin p → ℝ) (idx : ℕ → Ω → Fin p)
    (lamDag : PiLp 2 Y) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i : Fin p, (1 / η i) * ‖banachShbDualU R A yδ η idx n ω i - lamDag i‖ ^ 2
theorem banachShbDualEnergy_def (R : X → EReal) (A : ∀ i : Fin p, X →L[ℝ] Y i)
    (yδ : ∀ i : Fin p, Y i) (η : Fin p → ℝ) (idx : ℕ → Ω → Fin p)
    (lamDag : PiLp 2 Y) (n : ℕ) (ω : Ω) :
    banachShbDualEnergy R A yδ η idx lamDag n ω =
      ∑ i : Fin p, (1 / η i) * ‖banachShbDualU R A yδ η idx n ω i - lamDag i‖ ^ 2 := rfl

@[simp, grind =] theorem banachShbDualEnergy_zero (R : X → EReal)
    (A : ∀ i : Fin p, X →L[ℝ] Y i) (yδ : ∀ i : Fin p, Y i) (η : Fin p → ℝ)
    (idx : ℕ → Ω → Fin p) (lamDag : PiLp 2 Y) (ω : Ω) :
    banachShbDualEnergy R A yδ η idx lamDag 0 ω =
      ∑ i : Fin p, (1 / η i) * ‖lamDag i‖ ^ 2 := by
  simp [banachShbDualEnergy_def]

theorem banachShbDualEnergy_nonneg (R : X → EReal) (A : ∀ i : Fin p, X →L[ℝ] Y i)
    (yδ : ∀ i : Fin p, Y i) {η : Fin p → ℝ} (idx : ℕ → Ω → Fin p)
    (hη : ∀ i, 0 ≤ η i) (lamDag : PiLp 2 Y) (n : ℕ) (ω : Ω) :
    0 ≤ banachShbDualEnergy R A yδ η idx lamDag n ω := by
  rw [banachShbDualEnergy_def]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (one_div_nonneg.mpr (hη i)) (sq_nonneg _)

/-- Benchmark source condition $\xi^\dagger := A^* \lambda^\dagger \in \partial \mathcal{R}
(x^\dagger)$. -/
def HasBanachSourceCondition (R : X → EReal) (A : ∀ i : Fin p, X →L[ℝ] Y i)
    (xDag : X) (lamDag : PiLp 2 Y) : Prop :=
  bundledBanachAdjoint A lamDag ∈ TauCeti.subdifferential TauCeti.strongDualPairing R xDag
theorem hasBanachSourceCondition_def (R : X → EReal) (A : ∀ i : Fin p, X →L[ℝ] Y i)
    (xDag : X) (lamDag : PiLp 2 Y) :
    HasBanachSourceCondition R A xDag lamDag =
      (bundledBanachAdjoint A lamDag ∈ TauCeti.subdifferential TauCeti.strongDualPairing R xDag) :=
  rfl
@[simp, grind =]
theorem hasBanachSourceCondition_iff {R : X → EReal} {A : ∀ i : Fin p, X →L[ℝ] Y i}
    {xDag : X} {lamDag : PiLp 2 Y} :
    HasBanachSourceCondition R A xDag lamDag ↔
      bundledBanachAdjoint A lamDag ∈ TauCeti.subdifferential TauCeti.strongDualPairing R xDag :=
  Iff.rfl

/-! #### Deterministic Prefix Factorization on Arbitrary Banach Spaces -/

section BanachPrefixFactorization

/-- Deterministic map $(\mathrm{Fin}\ n \to \mathrm{Fin}\ p) \to X^*$ computing `banachShbDualXi`
at step $n$ from the index prefix $(i_0, \dots, i_{n-1})$. -/
noncomputable def banachShbDualXiFromPrefix (R : X → EReal) (A : ∀ i : Fin p, X →L[ℝ] Y i)
    (yδ : ∀ i : Fin p, Y i) (η : Fin p → ℝ) : ∀ n : ℕ, (Fin n → Fin p) → StrongDual ℝ X :=
  twoStepFromPrefix 0 fun k cur prev i ↦
    cur - (shbAlpha k * η i) • banachAdjoint (A i) (A i (banachConjGrad R cur) - yδ i) +
      shbBeta k • (cur - prev)

/-- `banachShbDualXi` at step $n$ factors deterministically through `shbPrefix idx n`. -/
theorem banachShbDualXi_eq_comp_shbPrefix (R : X → EReal) (A : ∀ i : Fin p, X →L[ℝ] Y i)
    (yδ : ∀ i : Fin p, Y i) (η : Fin p → ℝ) (idx : ℕ → Ω → Fin p) (n : ℕ) (ω : Ω) :
    banachShbDualXi R A yδ η idx n ω =
      banachShbDualXiFromPrefix R A yδ η n (shbPrefix idx n ω) :=
  eq_twoStepFromPrefix_shbPrefix 0 _ idx
    (banachShbDualXi_zero R A yδ η idx) (banachShbDualXi_succ R A yδ η idx) n ω

/-- Deterministic map $(\mathrm{Fin}\ n \to \mathrm{Fin}\ p) \to X$ computing `banachShbPrimalX`
at step $n$ from the index prefix $(i_0, \dots, i_{n-1})$. -/
noncomputable def banachShbPrimalXFromPrefix (R : X → EReal) (A : ∀ i : Fin p, X →L[ℝ] Y i)
    (yδ : ∀ i : Fin p, Y i) (η : Fin p → ℝ) (n : ℕ) (σ : Fin n → Fin p) : X :=
  banachConjGrad R (banachShbDualXiFromPrefix R A yδ η n σ)

/-- `banachShbPrimalX` at step $n$ factors deterministically through `shbPrefix idx n`. -/
theorem banachShbPrimalX_eq_comp_shbPrefix (R : X → EReal) (A : ∀ i : Fin p, X →L[ℝ] Y i)
    (yδ : ∀ i : Fin p, Y i) (η : Fin p → ℝ) (idx : ℕ → Ω → Fin p) (n : ℕ) (ω : Ω) :
    banachShbPrimalX R A yδ η idx n ω =
      banachShbPrimalXFromPrefix R A yδ η n (shbPrefix idx n ω) := by
  rw [banachShbPrimalX_def, banachShbDualXi_eq_comp_shbPrefix]; rfl

/-- Deterministic map $(\mathrm{Fin}\ n \to \mathrm{Fin}\ p) \to \mathrm{PiLp}\ 2\ Y$ computing
`banachShbDualLambda` at step $n$ from the index prefix $(i_0, \dots, i_{n-1})$. -/
noncomputable def banachShbDualLambdaFromPrefix (R : X → EReal) (A : ∀ i : Fin p, X →L[ℝ] Y i)
    (yδ : ∀ i : Fin p, Y i) (η : Fin p → ℝ) (n : ℕ) (σ : Fin n → Fin p) : PiLp 2 Y :=
  (twoStepFromPrefix ((0 : StrongDual ℝ X), (0 : PiLp 2 Y))
    (fun k cur prev i ↦
      (cur.1 - (shbAlpha k * η i) •
          banachAdjoint (A i) (A i (banachConjGrad R cur.1) - yδ i) +
          shbBeta k • (cur.1 - prev.1),
        cur.2 + shbBeta k • (cur.2 - prev.2) -
          (shbAlpha k * η i) • PiLp.single 2 i (A i (banachConjGrad R cur.1) - yδ i))) n σ).2

/-- `banachShbDualLambda` at step $n$ factors deterministically through `shbPrefix idx n`. -/
theorem banachShbDualLambda_eq_comp_shbPrefix (R : X → EReal) (A : ∀ i : Fin p, X →L[ℝ] Y i)
    (yδ : ∀ i : Fin p, Y i) (η : Fin p → ℝ) (idx : ℕ → Ω → Fin p) (n : ℕ) (ω : Ω) :
    banachShbDualLambda R A yδ η idx n ω =
      banachShbDualLambdaFromPrefix R A yδ η n (shbPrefix idx n ω) := by
  let u : ℕ → Ω → StrongDual ℝ X × PiLp 2 Y :=
    fun k ω' ↦ (banachShbDualXi R A yδ η idx k ω', banachShbDualLambda R A yδ η idx k ω')
  have hu := eq_twoStepFromPrefix_shbPrefix ((0 : StrongDual ℝ X), (0 : PiLp 2 Y))
    (fun k cur prev i ↦
      (cur.1 - (shbAlpha k * η i) •
          banachAdjoint (A i) (A i (banachConjGrad R cur.1) - yδ i) +
          shbBeta k • (cur.1 - prev.1),
        cur.2 + shbBeta k • (cur.2 - prev.2) -
          (shbAlpha k * η i) • PiLp.single 2 i (A i (banachConjGrad R cur.1) - yδ i)))
    idx (u := u) (fun ω' ↦ by simp [u])
    (fun k ω' ↦ Prod.ext
      (banachShbDualXi_succ R A yδ η idx k ω')
      (banachShbDualLambda_succ R A yδ η idx k ω')) n ω
  exact congr_arg Prod.snd hu

/-- Deterministic map $(\mathrm{Fin}\ n \to \mathrm{Fin}\ p) \to \mathrm{PiLp}\ 2\ Y$ computing
`banachShbDualU` at step $n$ from the index prefix $(i_0, \dots, i_{n-1})$. -/
noncomputable def banachShbDualUFromPrefix (R : X → EReal) (A : ∀ i : Fin p, X →L[ℝ] Y i)
    (yδ : ∀ i : Fin p, Y i) (η : Fin p → ℝ) (n : ℕ) (σ : Fin n → Fin p) : PiLp 2 Y :=
  banachShbDualLambdaFromPrefix R A yδ η n σ +
    (n : ℝ) •
      (banachShbDualLambdaFromPrefix R A yδ η n σ -
        banachShbDualLambdaFromPrefix R A yδ η (n - 1) (shbPrefixTrunc (Nat.sub_le n 1) σ))

/-- `banachShbDualU` at step $n$ factors deterministically through `shbPrefix idx n`. -/
theorem banachShbDualU_eq_comp_shbPrefix (R : X → EReal) (A : ∀ i : Fin p, X →L[ℝ] Y i)
    (yδ : ∀ i : Fin p, Y i) (η : Fin p → ℝ) (idx : ℕ → Ω → Fin p) (n : ℕ) (ω : Ω) :
    banachShbDualU R A yδ η idx n ω =
      banachShbDualUFromPrefix R A yδ η n (shbPrefix idx n ω) := by
  rw [banachShbDualU_def, banachShbDualLambda_eq_comp_shbPrefix R A yδ η idx n ω,
    banachShbDualLambda_eq_comp_shbPrefix R A yδ η idx (n - 1) ω,
    ← shbPrefixTrunc_shbPrefix idx (Nat.sub_le n 1) ω]
  rfl

private lemma stronglyMeasurable_of_prefix_fn [MeasurableSpace Ω]
    {idx : ℕ → Ω → Fin p} (hidx : ∀ k, Measurable (idx k)) (n : ℕ)
    (f : Ω → ℝ) (F : (Fin n → Fin p) → ℝ) (h : ∀ ω, f ω = F (shbPrefix idx n ω)) :
    StronglyMeasurable[shbFiltration idx n] f := by
  have heq : f = fun ω ↦ F (shbPrefix idx n ω) := funext h
  rw [heq]; exact stronglyMeasurable_comp_shbPrefix_filtration hidx n F

private lemma integrable_of_prefix_fn [MeasurableSpace Ω] {μMeas : Measure Ω}
    [IsFiniteMeasure μMeas] {idx : ℕ → Ω → Fin p} (hidx : ∀ k, Measurable (idx k)) (n : ℕ)
    (f : Ω → ℝ) (F : (Fin n → Fin p) → ℝ) (h : ∀ ω, f ω = F (shbPrefix idx n ω)) :
    Integrable f μMeas := by
  have heq : f = fun ω ↦ F (shbPrefix idx n ω) := funext h
  rw [heq]; exact integrable_comp_shbPrefix hidx n F

/-- `banachShbDualEnergy` is $\mathcal{F}_n$-strongly measurable on any real Banach space. -/
theorem stronglyMeasurable_banachShbDualEnergy [MeasurableSpace Ω]
    (R : X → EReal) (A : ∀ i : Fin p, X →L[ℝ] Y i) (yδ : ∀ i : Fin p, Y i) (η : Fin p → ℝ)
    {idx : ℕ → Ω → Fin p} (hidx : ∀ k, Measurable (idx k)) (lamDag : PiLp 2 Y) (n : ℕ) :
    StronglyMeasurable[shbFiltration idx n] (banachShbDualEnergy R A yδ η idx lamDag n) :=
  stronglyMeasurable_of_prefix_fn hidx n _
    (fun σ ↦ ∑ i : Fin p, (1 / η i) * ‖banachShbDualUFromPrefix R A yδ η n σ i - lamDag i‖ ^ 2)
    fun ω ↦ by simp [banachShbDualEnergy_def, banachShbDualU_eq_comp_shbPrefix]

/-- `banachShbDualEnergy` is Bochner integrable on any finite measure space without separability
assumptions on $X$. -/
theorem integrable_banachShbDualEnergy [MeasurableSpace Ω] {μMeas : Measure Ω}
    [IsFiniteMeasure μMeas] (R : X → EReal) (A : ∀ i : Fin p, X →L[ℝ] Y i)
    (yδ : ∀ i : Fin p, Y i) (η : Fin p → ℝ)
    {idx : ℕ → Ω → Fin p} (hidx : ∀ k, Measurable (idx k)) (lamDag : PiLp 2 Y) (n : ℕ) :
    Integrable (banachShbDualEnergy R A yδ η idx lamDag n) μMeas :=
  integrable_of_prefix_fn hidx n _
    (fun σ ↦ ∑ i : Fin p, (1 / η i) * ‖banachShbDualUFromPrefix R A yδ η n σ i - lamDag i‖ ^ 2)
    fun ω ↦ by simp [banachShbDualEnergy_def, banachShbDualU_eq_comp_shbPrefix]

/-- `banachShbBregmanGap` is $\mathcal{F}_n$-strongly measurable on any real Banach space. -/
theorem stronglyMeasurable_banachShbBregmanGap [MeasurableSpace Ω]
    (R : X → EReal) (A : ∀ i : Fin p, X →L[ℝ] Y i) (yδ : ∀ i : Fin p, Y i) (η : Fin p → ℝ)
    {idx : ℕ → Ω → Fin p} (hidx : ∀ k, Measurable (idx k)) (xDag : X) (n : ℕ) :
    StronglyMeasurable[shbFiltration idx n] (banachShbBregmanGap R A yδ η idx xDag n) :=
  stronglyMeasurable_of_prefix_fn hidx n _
    (fun σ ↦ banachSubgradBregmanDiv R (banachShbDualXiFromPrefix R A yδ η n σ) xDag
      (banachShbPrimalXFromPrefix R A yδ η n σ))
    fun ω ↦ by
      simp [banachShbBregmanGap_def, banachShbDualXi_eq_comp_shbPrefix,
        banachShbPrimalX_eq_comp_shbPrefix]

/-- `banachShbBregmanGap` is Bochner integrable on any finite measure space without separability
assumptions on $X$. -/
theorem integrable_banachShbBregmanGap [MeasurableSpace Ω] {μMeas : Measure Ω}
    [IsFiniteMeasure μMeas] (R : X → EReal) (A : ∀ i : Fin p, X →L[ℝ] Y i)
    (yδ : ∀ i : Fin p, Y i) (η : Fin p → ℝ)
    {idx : ℕ → Ω → Fin p} (hidx : ∀ k, Measurable (idx k)) (xDag : X) (n : ℕ) :
    Integrable (banachShbBregmanGap R A yδ η idx xDag n) μMeas :=
  integrable_of_prefix_fn hidx n _
    (fun σ ↦ banachSubgradBregmanDiv R (banachShbDualXiFromPrefix R A yδ η n σ) xDag
      (banachShbPrimalXFromPrefix R A yδ η n σ))
    fun ω ↦ by
      simp [banachShbBregmanGap_def, banachShbDualXi_eq_comp_shbPrefix,
        banachShbPrimalX_eq_comp_shbPrefix]

/-- Squared primal error $\|x_n^\delta(\omega) - x^\dagger\|^2$ is $\mathcal{F}_n$-strongly
measurable on any real Banach space. -/
theorem stronglyMeasurable_norm_banachShbPrimalX_sub_sq [MeasurableSpace Ω]
    (R : X → EReal) (A : ∀ i : Fin p, X →L[ℝ] Y i) (yδ : ∀ i : Fin p, Y i) (η : Fin p → ℝ)
    {idx : ℕ → Ω → Fin p} (hidx : ∀ k, Measurable (idx k)) (xDag : X) (n : ℕ) :
    StronglyMeasurable[shbFiltration idx n]
      (fun ω ↦ ‖banachShbPrimalX R A yδ η idx n ω - xDag‖ ^ 2) :=
  stronglyMeasurable_of_prefix_fn hidx n _
    (fun σ ↦ ‖banachShbPrimalXFromPrefix R A yδ η n σ - xDag‖ ^ 2)
    fun ω ↦ by simp [banachShbPrimalX_eq_comp_shbPrefix]

/-- Squared primal error $\|x_n^\delta(\omega) - x^\dagger\|^2$ is Bochner integrable on any
finite measure space without separability assumptions on $X$. -/
theorem integrable_norm_banachShbPrimalX_sub_sq [MeasurableSpace Ω] {μMeas : Measure Ω}
    [IsFiniteMeasure μMeas] (R : X → EReal) (A : ∀ i : Fin p, X →L[ℝ] Y i)
    (yδ : ∀ i : Fin p, Y i) (η : Fin p → ℝ)
    {idx : ℕ → Ω → Fin p} (hidx : ∀ k, Measurable (idx k)) (xDag : X) (n : ℕ) :
    Integrable (fun ω ↦ ‖banachShbPrimalX R A yδ η idx n ω - xDag‖ ^ 2) μMeas :=
  integrable_of_prefix_fn hidx n _
    (fun σ ↦ ‖banachShbPrimalXFromPrefix R A yδ η n σ - xDag‖ ^ 2)
    fun ω ↦ by simp [banachShbPrimalX_eq_comp_shbPrefix]

theorem integrable_norm_banachShbDualU_sub_sq [MeasurableSpace Ω] {μMeas : Measure Ω}
    [IsFiniteMeasure μMeas] (R : X → EReal) (A : ∀ i : Fin p, X →L[ℝ] Y i)
    (yδ : ∀ i : Fin p, Y i) (η : Fin p → ℝ)
    {idx : ℕ → Ω → Fin p} (hidx : ∀ k, Measurable (idx k)) (lamDag : PiLp 2 Y)
    (n : ℕ) (i : Fin p) :
    Integrable (fun ω ↦ ‖banachShbDualU R A yδ η idx n ω i - lamDag i‖ ^ 2) μMeas :=
  integrable_of_prefix_fn hidx n _
    (fun σ ↦ ‖banachShbDualUFromPrefix R A yδ η n σ i - lamDag i‖ ^ 2)
    fun ω ↦ by simp [banachShbDualU_eq_comp_shbPrefix]

theorem integrable_norm_banachShbDualU_sub [MeasurableSpace Ω] {μMeas : Measure Ω}
    [IsFiniteMeasure μMeas] (R : X → EReal) (A : ∀ i : Fin p, X →L[ℝ] Y i)
    (yδ : ∀ i : Fin p, Y i) (η : Fin p → ℝ)
    {idx : ℕ → Ω → Fin p} (hidx : ∀ k, Measurable (idx k)) (lamDag : PiLp 2 Y)
    (n : ℕ) (i : Fin p) :
    Integrable (fun ω ↦ ‖banachShbDualU R A yδ η idx n ω i - lamDag i‖) μMeas :=
  integrable_of_prefix_fn hidx n _
    (fun σ ↦ ‖banachShbDualUFromPrefix R A yδ η n σ i - lamDag i‖)
    fun ω ↦ by simp [banachShbDualU_eq_comp_shbPrefix]

theorem integrable_sum_step_norm_residual_sq [MeasurableSpace Ω] {μMeas : Measure Ω}
    [IsFiniteMeasure μMeas] (R : X → EReal) (A : ∀ i : Fin p, X →L[ℝ] Y i)
    (yδ : ∀ i : Fin p, Y i) (η : Fin p → ℝ)
    {idx : ℕ → Ω → Fin p} (hidx : ∀ k, Measurable (idx k)) (n : ℕ) :
    Integrable (fun ω ↦ ∑ i : Fin p,
      η i * ‖A i (banachShbPrimalX R A yδ η idx n ω) - yδ i‖ ^ 2) μMeas :=
  integrable_of_prefix_fn hidx n _
    (fun σ ↦ ∑ i : Fin p, η i * ‖A i (banachShbPrimalXFromPrefix R A yδ η n σ) - yδ i‖ ^ 2)
    fun ω ↦ by simp [banachShbPrimalX_eq_comp_shbPrefix]
end BanachPrefixFactorization
end BanachIterations

/-! ### Lemma 3.1: Nonlinear Discrete Gronwall Inequality -/

section NonlinearGronwall

private lemma two_mul_sum_range_nat_le_sq (n : ℕ) :
    2 * ∑ j ∈ Finset.range n, (j : ℝ) ≤ (n : ℝ) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- **Lemma 3.1.** If $\{a_n\}$ and $\{b_n\}$ are sequences of nonnegative
real numbers with $\{b_n\}$ non-decreasing and $c \ge 0$ such that
$a_n^2 \le b_n^2 + c \sum_{j=0}^{n-1} a_j$ for all $n \ge 0$, then $a_n \le b_n + c n$ for all
$n \ge 0$. -/
theorem nonlinear_gronwall_sq_le {a b : ℕ → ℝ} {c : ℝ}
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n) (hb_mono : Monotone b) (hc : 0 ≤ c)
    (hrec : ∀ n, (a n) ^ 2 ≤ (b n) ^ 2 + c * ∑ j ∈ Finset.range n, a j) (n : ℕ) :
    a n ≤ b n + c * (n : ℝ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hsum_le : ∑ j ∈ Finset.range n, a j ≤
        (n : ℝ) * b n + c * ∑ j ∈ Finset.range n, (j : ℝ) := by
      calc
        ∑ j ∈ Finset.range n, a j
          ≤ ∑ j ∈ Finset.range n, (b n + c * (j : ℝ)) :=
            Finset.sum_le_sum fun j hj ↦ by
              have hjn : j < n := Finset.mem_range.mp hj
              linarith [ih j hjn, hb_mono hjn.le]
        _ = (n : ℝ) * b n + c * ∑ j ∈ Finset.range n, (j : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              Finset.mul_sum]
    have h1 := hrec n
    have hc_sum : c * ∑ j ∈ Finset.range n, a j ≤
        c * ((n : ℝ) * b n + c * ∑ j ∈ Finset.range n, (j : ℝ)) :=
      mul_le_mul_of_nonneg_left hsum_le hc
    have hc_sq : c ^ 2 * (2 * ∑ j ∈ Finset.range n, (j : ℝ)) ≤ c ^ 2 * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left (two_mul_sum_range_nat_le_sq n) (sq_nonneg c)
    have hquad : (a n) ^ 2 ≤ (b n + c * (n : ℝ)) ^ 2 := by
      have hid : (b n + c * (n : ℝ)) ^ 2 =
          (b n) ^ 2 + 2 * (c * ((n : ℝ) * b n)) +
            (1 / 2 : ℝ) * (c ^ 2 * (n : ℝ) ^ 2) + (1 / 2 : ℝ) * (c ^ 2 * (n : ℝ) ^ 2) := by
        ring
      have hexp : c * ((n : ℝ) * b n + c * ∑ j ∈ Finset.range n, (j : ℝ)) =
          c * ((n : ℝ) * b n) + (1 / 2 : ℝ) * (c ^ 2 * (2 * ∑ j ∈ Finset.range n, (j : ℝ))) := by
        ring
      have hcb : 0 ≤ c * ((n : ℝ) * b n) :=
        mul_nonneg hc (mul_nonneg (Nat.cast_nonneg n) (hb n))
      have hcsq_nn : 0 ≤ c ^ 2 * (n : ℝ) ^ 2 := by positivity
      rw [hexp] at hc_sum
      linarith
    have habs := sq_le_sq.mp hquad
    rwa [abs_of_nonneg (ha n),
      abs_of_nonneg (add_nonneg (hb n) (mul_nonneg hc (Nat.cast_nonneg n)))] at habs

end NonlinearGronwall

/-! ### Remark 3.2: Discrepancy-Principle Adaptive Step Rule in Banach Spaces -/

section BanachDiscrepancyPrinciple
variable {p : ℕ} {Ω X : Type*} {Y : Fin p → Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)]
  (R : X → EReal) (A : ∀ i : Fin p, X →L[ℝ] Y i) (yδ : ∀ i : Fin p, Y i) (δ : Fin p → ℝ)
  (μ₀ τ : ℝ) (idx : ℕ → Ω → Fin p)

/-- Auxiliary state-pair recursion `(\xi_n^\delta, \xi_{n-1}^\delta)` for Algorithm 2 with the
discrepancy-principle step size `shbDiscrepancyStep` (Remark 3.2). -/
noncomputable def banachShbDiscrepancyDualXiPair :
    ℕ → Ω → StrongDual ℝ X × StrongDual ℝ X
  | 0, _ => (0, 0)
  | n + 1, ω =>
    let cur := (banachShbDiscrepancyDualXiPair n ω).1
    let prev := (banachShbDiscrepancyDualXiPair n ω).2
    let i := idx n ω
    let xn := banachConjGrad R cur
    let step := shbDiscrepancyStep A yδ δ μ₀ τ xn i
    (cur - (shbAlpha n * step) • banachAdjoint (A i) (A i xn - yδ i) + shbBeta n • (cur - prev),
      cur)

/-- Dual iterate sequence $\xi_n^\delta(\omega) \in X^*$ of Algorithm 2 incorporating the
discrepancy-principle adaptive step rule `shbDiscrepancyStep`. -/
noncomputable def banachShbDiscrepancyDualXi (n : ℕ) (ω : Ω) : StrongDual ℝ X :=
  (banachShbDiscrepancyDualXiPair R A yδ δ μ₀ τ idx n ω).1

private theorem banachShbDiscrepancyDualXiPair_snd (n : ℕ) (ω : Ω) :
    (banachShbDiscrepancyDualXiPair R A yδ δ μ₀ τ idx n ω).2 =
      banachShbDiscrepancyDualXi R A yδ δ μ₀ τ idx (n - 1) ω := by
  cases n <;> simp [banachShbDiscrepancyDualXiPair, banachShbDiscrepancyDualXi]

@[simp, grind =] theorem banachShbDiscrepancyDualXi_zero (ω : Ω) :
    banachShbDiscrepancyDualXi R A yδ δ μ₀ τ idx 0 ω = 0 := rfl

/-- Primal iterate sequence $x_n^\delta(\omega) = \nabla \mathcal{R}^*(\xi_n^\delta(\omega))$
of Algorithm 2 with the discrepancy-principle adaptive step rule. -/
noncomputable def banachShbDiscrepancyPrimalX (n : ℕ) (ω : Ω) : X :=
  banachConjGrad R (banachShbDiscrepancyDualXi R A yδ δ μ₀ τ idx n ω)
theorem banachShbDiscrepancyPrimalX_def (n : ℕ) (ω : Ω) :
    banachShbDiscrepancyPrimalX R A yδ δ μ₀ τ idx n ω =
      banachConjGrad R (banachShbDiscrepancyDualXi R A yδ δ μ₀ τ idx n ω) := rfl
@[simp, grind =] theorem banachShbDiscrepancyPrimalX_zero (ω : Ω) :
    banachShbDiscrepancyPrimalX R A yδ δ μ₀ τ idx 0 ω = banachConjGrad R 0 := rfl

/-- Two-step recursion for `banachShbDiscrepancyDualXi` with $\xi_{-1}^\delta = \xi_0^\delta = 0$.
-/
theorem banachShbDiscrepancyDualXi_succ (n : ℕ) (ω : Ω) :
    banachShbDiscrepancyDualXi R A yδ δ μ₀ τ idx (n + 1) ω =
      banachShbDiscrepancyDualXi R A yδ δ μ₀ τ idx n ω -
        (shbAlpha n *
            shbDiscrepancyStep A yδ δ μ₀ τ
              (banachShbDiscrepancyPrimalX R A yδ δ μ₀ τ idx n ω) (idx n ω)) •
          banachAdjoint (A (idx n ω))
            (A (idx n ω) (banachShbDiscrepancyPrimalX R A yδ δ μ₀ τ idx n ω) -
              yδ (idx n ω)) +
        shbBeta n •
          (banachShbDiscrepancyDualXi R A yδ δ μ₀ τ idx n ω -
            banachShbDiscrepancyDualXi R A yδ δ μ₀ τ idx (n - 1) ω) := by
  simp only [banachShbDiscrepancyDualXi, banachShbDiscrepancyDualXiPair,
    banachShbDiscrepancyDualXiPair_snd, banachShbDiscrepancyPrimalX_def]

/-- Stationarity under the discrepancy threshold: if $x_0 = \nabla \mathcal{R}^*(0)$ already
satisfies $\|A_i x_0 - y_i^\delta\| \le \tau \delta_i$ for all $i$, then the discrepancy-principle
Algorithm 2 iterates remain fixed at $x_0$. -/
theorem banachShbDiscrepancyPrimalX_eq_initial_of_forall_le
    (hstop : ∀ i, ‖A i (banachConjGrad R 0) - yδ i‖ ≤ τ * δ i) (n : ℕ) (ω : Ω) :
    banachShbDiscrepancyPrimalX R A yδ δ μ₀ τ idx n ω = banachConjGrad R 0 := by
  suffices ∀ k ≤ n, banachShbDiscrepancyDualXi R A yδ δ μ₀ τ idx k ω = 0 by
    rw [banachShbDiscrepancyPrimalX_def, this n le_rfl]
  induction n with
  | zero => intro k hk; obtain rfl := Nat.eq_zero_of_le_zero hk; rfl
  | succ n ih =>
    intro k hk
    rcases Nat.of_le_succ hk with hle | rfl
    · exact ih k hle
    · rw [banachShbDiscrepancyDualXi_succ, banachShbDiscrepancyPrimalX_def, ih n le_rfl,
        ih (n - 1) (Nat.sub_le n 1), shbDiscrepancyStep_eq_zero_of_le (hstop (idx n ω))]
      simp

end BanachDiscrepancyPrinciple

end Papers.arxiv_2406_16814
