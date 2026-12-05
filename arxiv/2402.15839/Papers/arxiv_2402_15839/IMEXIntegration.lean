module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel A. Serino, Allen Alvarez Loya,
   Joshua W. Burby, Ioannis G. Kevrekidis, Qi Tang, "Fast-Slow Neural Networks for Learning
   Singularly Perturbed Dynamical Systems", arXiv:2402.15839, https://arxiv.org/abs/2402.15839.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15839.SchurNormalForm

import PaperLib.Analysis.ODE.Observability

/-!
# Diagonally Implicit-Explicit (IMEX) Runge–Kutta Integration for Fast-Slow Systems

This module formalizes the Section 3.4 scheme definitions, unconditional Hurwitz stage
invertibility, closed-form back-substitution, and exact slow-manifold reduction
(`main.tex:1262–1370`) of *Fast-Slow Neural Networks for Learning Singularly Perturbed Dynamical
Systems* (`arXiv:2402.15839`, May 2025 version):

1. `IMEXButcherTableau`, `IMEXButcherTableau.IsFirstOrderConsistent`, `imexEulerTableau`,
   `pareschiRussoTableau`: diagonally implicit / strictly explicit Runge–Kutta Butcher tableaus
   (`main.tex:1280–1288`, `1332–1334`).
2. `isUnit_one_sub_smul_of_isHurwitzStable`: unconditional invertibility of $I - \gamma T$ for
   $\gamma = \Delta t\,a_{ii} \ge 0$ and Hurwitz-stable $T$, plus preservation of $2 \times 2$
   block upper-triangular `Matrix.IsCanonicalRealSchurForm` (`main.tex:1310–1316`).
3. `imexStages`, `IsIMEXStageSolution`, `isIMEXStageSolution_iff_eq_imexStages`: closed-form
   stage recursion (eq. 3.20) and exact equivalence with the implicit Butcher equations (eq. 3.19,
   `\label{eq:tbs}`).
4. `imexStep`, `imexRollout`, `imexSlowStages`, `imexSlowStep`, `imexSlowRollout`,
   `imexStages_zero_fast`, `imexStep_zero_fast`, `imexRollout_zero_fast`: additive time-step update
   (eq. 3.21, `\label{eq:additive}`) and exact vanishing $Y^i = 0$ on the slow manifold $y = 0$
   reducing eq. (3.21) identically to explicit slow integration eq. (3.22)
   (`\label{eq:slowintegration}`, `main.tex:1336–1348`).

Perturbed discrete Grönwall rollout stability and vanishing global discretization error are proved
in `Papers.«arxiv-2402.15839».IMEXConvergence`.

## Source correspondence

* Source file: `main.tex` (`arXiv:2402.15839`), Section 3.4
  (`\label{eq:tbs}`, `\label{eq:additive}`, `\label{eq:slowintegration}`, `main.tex:1262–1370`).

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2402_15839

open Filter Function Matrix Metric Set Topology
open scoped ContDiff NNReal Polynomial

section IMEXIntegration

/-- Butcher tableau for an $s$-stage diagonally implicit-explicit (IMEX) Runge–Kutta method
(`main.tex:1280–1288`): lower-triangular implicit matrix $a$ with nonnegative diagonal $a_{ii} \ge
0$, strictly lower-triangular explicit matrix $\alpha$, and stage weights $b, \beta$. -/
structure IMEXButcherTableau (s : ℕ) where
  /-- Diagonally implicit Runge–Kutta matrix $a_{ij}$. -/
  a : Fin s → Fin s → ℝ
  /-- Explicit Runge–Kutta matrix $\alpha_{ij}$. -/
  α : Fin s → Fin s → ℝ
  /-- Implicit quadrature weights $b_i$. -/
  b : Fin s → ℝ
  /-- Explicit quadrature weights $\beta_i$. -/
  β : Fin s → ℝ
  /-- Lower triangularity of $a$: $a_{ij} = 0$ for $j > i$. -/
  ha_lower : ∀ i j : Fin s, i < j → a i j = 0
  /-- Nonnegative implicit diagonal entries $a_{ii} \ge 0$. -/
  ha_diag_nonneg : ∀ i : Fin s, 0 ≤ a i i
  /-- Strict lower triangularity of $\alpha$: $\alpha_{ij} = 0$ for $j \ge i$. -/
  hα_strict : ∀ i j : Fin s, i ≤ j → α i j = 0

/-- First-order consistency condition $\sum_{i=1}^s b_i = 1$ and $\sum_{i=1}^s \beta_i = 1$ for an
`IMEXButcherTableau` (`main.tex:758–761`). -/
def IMEXButcherTableau.IsFirstOrderConsistent {s : ℕ} (tab : IMEXButcherTableau s) : Prop :=
  (∑ i : Fin s, tab.b i = 1) ∧ (∑ i : Fin s, tab.β i = 1)

theorem IMEXButcherTableau.isFirstOrderConsistent_iff {s : ℕ} (tab : IMEXButcherTableau s) :
    tab.IsFirstOrderConsistent ↔ (∑ i : Fin s, tab.b i = 1) ∧ (∑ i : Fin s, tab.β i = 1) :=
  Iff.rfl

/-- Canonical 1-stage backward-implicit / forward-explicit IMEX Euler tableau ($a_{11} = 1,
\alpha_{11} = 0, b_1 = \beta_1 = 1$). -/
def imexEulerTableau : IMEXButcherTableau 1 where
  a _ _ := 1
  α _ _ := 0
  b _ := 1
  β _ := 1
  ha_lower i j hij := by omega
  ha_diag_nonneg _ := zero_le_one
  hα_strict _ _ _ := rfl

theorem imexEulerTableau_isFirstOrderConsistent :
    imexEulerTableau.IsFirstOrderConsistent := by
  simp [IMEXButcherTableau.IsFirstOrderConsistent, imexEulerTableau]

/-- Two-stage second-order L-stable SSP IMEX tableau of Pareschi–Russo (`\cite{pareschi}`,
`main.tex:1332–1334`) with $\gamma = 1 - 1/\sqrt{2} > 0$. -/
noncomputable def pareschiRussoTableau : IMEXButcherTableau 2 :=
  let γ : ℝ := 1 - 1 / Real.sqrt 2
  have hγ : 0 ≤ γ := by
    dsimp [γ]
    have h1 : 1 ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt zero_le_one (by norm_num)]
      norm_num
    have hdiv : 1 / Real.sqrt 2 ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
    linarith
  { a := ![![γ, 0], ![1 - 2 * γ, γ]]
    α := ![![0, 0], ![1, 0]]
    b := ![1 / 2, 1 / 2]
    β := ![1 / 2, 1 / 2]
    ha_lower := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    ha_diag_nonneg := fun i ↦ by
      fin_cases i <;> simpa using hγ
    hα_strict := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ }

theorem pareschiRussoTableau_isFirstOrderConsistent :
    pareschiRussoTableau.IsFirstOrderConsistent := by
  constructor <;> simp [pareschiRussoTableau, Fin.sum_univ_two] <;> norm_num

/-- **Unconditional Invertibility and Block-Schur Preservation of $I - \gamma T$
(`main.tex:1310–1316`)**: for any Hurwitz-stable matrix $T \in \mathbb{R}^{N_y \times N_y}$ and any
nonnegative scalar $\gamma \ge 0$ (in particular $\gamma = \Delta t\,a_{ii}$ for $\Delta t \ge 0$),
the implicit stage matrix $I - \gamma T$ has nonzero determinant, is invertible (`IsUnit`), and
preserves canonical $2 \times 2$ block upper-triangular real Schur structure
(`Matrix.IsCanonicalRealSchurForm`). -/
theorem isUnit_one_sub_smul_of_isHurwitzStable {Ny : ℕ} {T : Matrix (Fin Ny) (Fin Ny) ℝ}
    (hT : T.IsHurwitzStable) {γ : ℝ} (hγ : 0 ≤ γ) :
    (1 - γ • T).det ≠ 0 ∧ IsUnit (1 - γ • T) ∧
      (T.IsCanonicalRealSchurForm → (1 - γ • T).IsCanonicalRealSchurForm) := by
  have hdet : (1 - γ • T).det ≠ 0 := by
    rcases eq_or_lt_of_le hγ with rfl | hγ_pos
    · simp
    · intro hdet0
      obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      have hv_eq : T *ᵥ v = γ⁻¹ • v := by
        have h1 : v - γ • (T *ᵥ v) = 0 := by
          simpa [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] using hv_ker
        have h2 : γ • (T *ᵥ v) = v := (sub_eq_zero.mp h1).symm
        calc T *ᵥ v = γ⁻¹ • (γ • (T *ᵥ v)) := (inv_smul_smul₀ hγ_pos.ne' _).symm
          _ = γ⁻¹ • v := by rw [h2]
      let w : Fin Ny → ℂ := fun i ↦ (v i : ℂ)
      have hw_ne : w ≠ 0 :=
        fun h0 ↦ hv_ne (funext fun i ↦ Complex.ofReal_injective (congrFun h0 i))
      have hw_eig : (T.map (algebraMap ℝ ℂ)) *ᵥ w = ((γ⁻¹ : ℝ) : ℂ) • w := by
        ext i
        have hi := congrArg (fun r : ℝ ↦ (r : ℂ)) (congrFun hv_eq i)
        simpa [w, Matrix.mulVec, dotProduct] using hi
      have hre_neg := (Matrix.isHurwitzStable_iff_forall_eigenvector T).mp hT
        ((γ⁻¹ : ℝ) : ℂ) w hw_ne hw_eig
      simp only [Complex.ofReal_re] at hre_neg
      linarith [inv_pos.mpr hγ_pos]
  have hunit : IsUnit (1 - γ • T) := (Matrix.isUnit_iff_isUnit_det _).mpr hdet.isUnit
  refine ⟨hdet, hunit, fun hcanon ↦ Matrix.isCanonicalRealSchurForm_iff.mpr fun i j hlt ↦ ?_⟩
  have hij_ne : i ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hlt
  have hT0 : T i j = 0 := Matrix.isCanonicalRealSchurForm_iff.mp hcanon i j hlt
  simp [hij_ne, hT0]

/-- Nonlinear fast remainder $f(x, y, \epsilon) = B(x, y, \epsilon)(y, y) +
\epsilon C(x, y, \epsilon) y$ separated out from the linear stiff term $T(x) y$
(`main.tex:1296`). -/
def SchurNormalFormData.nonlinearFastRHS {Nx Ny : ℕ} (snf : SchurNormalFormData Nx Ny)
    (x : EuclideanSpace ℝ (Fin Nx)) (y : EuclideanSpace ℝ (Fin Ny)) (ε : ℝ) :
    EuclideanSpace ℝ (Fin Ny) :=
  snf.B x y ε y y + ε • WithLp.toLp 2 (snf.C x y ε *ᵥ y.ofLp)

/-- Definitional formula for `SchurNormalFormData.nonlinearFastRHS`. -/
theorem SchurNormalFormData.nonlinearFastRHS_def {Nx Ny : ℕ} (snf : SchurNormalFormData Nx Ny)
    (x : EuclideanSpace ℝ (Fin Nx)) (y : EuclideanSpace ℝ (Fin Ny)) (ε : ℝ) :
    snf.nonlinearFastRHS x y ε =
      snf.B x y ε y y + ε • WithLp.toLp 2 (snf.C x y ε *ᵥ y.ofLp) := by rfl

theorem SchurNormalFormData.fastRHS_eq_add_nonlinear {Nx Ny : ℕ} (snf : SchurNormalFormData Nx Ny)
    (x : EuclideanSpace ℝ (Fin Nx)) (y : EuclideanSpace ℝ (Fin Ny)) (ε : ℝ) :
    snf.fastRHS x y ε = WithLp.toLp 2 (snf.T x *ᵥ y.ofLp) + snf.nonlinearFastRHS x y ε := by
  change (WithLp.toLp 2 (snf.T x *ᵥ y.ofLp) + snf.B x y ε y y) +
      ε • WithLp.toLp 2 (snf.C x y ε *ᵥ y.ofLp) =
    WithLp.toLp 2 (snf.T x *ᵥ y.ofLp) +
      (snf.B x y ε y y + ε • WithLp.toLp 2 (snf.C x y ε *ᵥ y.ofLp))
  abel

@[simp]
theorem SchurNormalFormData.nonlinearFastRHS_zero {Nx Ny : ℕ} (snf : SchurNormalFormData Nx Ny)
    (x : EuclideanSpace ℝ (Fin Nx)) (ε : ℝ) :
    snf.nonlinearFastRHS x 0 ε = 0 := by
  simp [SchurNormalFormData.nonlinearFastRHS]

/-- Structural prefix stage builder computing $(X^1, Y^1), \dots, (X^k, Y^k)$ via eq. (3.20)
(`main.tex:1300`, `1310`). -/
noncomputable def imexStagePrefix {s Nx Ny : ℕ} (tab : IMEXButcherTableau s)
    (snf : SchurNormalFormData Nx Ny) (ε Δt : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin Nx)) (y₀ : EuclideanSpace ℝ (Fin Ny)) :
    ∀ (k : ℕ), k ≤ s → Fin k → EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny)
  | 0, _, idx => Fin.elim0 idx
  | k + 1, hk, idx =>
      let prev := imexStagePrefix tab snf ε Δt x₀ y₀ k (Nat.le_of_succ_le hk)
      let i_s : Fin s := ⟨k, hk⟩
      let X_i : EuclideanSpace ℝ (Fin Nx) :=
        x₀ + (ε * Δt) • ∑ j : Fin k,
          tab.α i_s ⟨j.1, j.2.trans hk⟩ • snf.g (prev j).1 (prev j).2 ε
      let rhs_Y : EuclideanSpace ℝ (Fin Ny) :=
        y₀ + Δt • ∑ j : Fin k,
          (tab.a i_s ⟨j.1, j.2.trans hk⟩ • WithLp.toLp 2 (snf.T (prev j).1 *ᵥ (prev j).2.ofLp) +
            tab.α i_s ⟨j.1, j.2.trans hk⟩ • snf.nonlinearFastRHS (prev j).1 (prev j).2 ε)
      let Y_i : EuclideanSpace ℝ (Fin Ny) :=
        WithLp.toLp 2 (((1 - (Δt * tab.a i_s i_s) • snf.T X_i)⁻¹) *ᵥ rhs_Y.ofLp)
      Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny))
        prev (X_i, Y_i) idx

private lemma imexStagePrefix_coherent {s Nx Ny : ℕ} (tab : IMEXButcherTableau s)
    (snf : SchurNormalFormData Nx Ny) (ε Δt : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin Nx)) (y₀ : EuclideanSpace ℝ (Fin Ny)) :
    ∀ {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ k₂) (hk₂ : k₂ ≤ s) (j : Fin k₁),
      imexStagePrefix tab snf ε Δt x₀ y₀ k₁ (hk₁.trans hk₂) j =
        imexStagePrefix tab snf ε Δt x₀ y₀ k₂ hk₂ ⟨j.1, j.2.trans_le hk₁⟩ := by
  intro k₁ k₂ hk₁ hk₂ j
  induction k₂ with
  | zero =>
      have hk0 : k₁ = 0 := Nat.eq_zero_of_le_zero hk₁
      subst hk0
      exact Fin.elim0 j
  | succ k₂ ih =>
      rcases Nat.of_le_succ hk₁ with hle | rfl
      · rw [ih hle (Nat.le_of_succ_le hk₂)]
        dsimp only [imexStagePrefix]
        have hcast : (⟨j.1, j.2.trans_le hk₁⟩ : Fin (k₂ + 1)) =
            (⟨j.1, j.2.trans_le hle⟩ : Fin k₂).castSucc := rfl
        rw [hcast, Fin.snoc_castSucc]
      · rfl

/-- Explicit stage-by-stage evaluation $(X^i, Y^i)$ ($i \in \mathrm{Fin}\,s$) of the diagonally
implicit IMEX Runge–Kutta scheme via eq. (3.20) (`main.tex:1300`, `1310`). -/
noncomputable def imexStages {s Nx Ny : ℕ} (tab : IMEXButcherTableau s)
    (snf : SchurNormalFormData Nx Ny) (ε Δt : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin Nx)) (y₀ : EuclideanSpace ℝ (Fin Ny)) :
    Fin s → EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) :=
  imexStagePrefix tab snf ε Δt x₀ y₀ s (le_refl s)

/-- Closed-form stage equation (3.20) (`main.tex:1300`, `1310`) satisfied by `imexStages`. -/
theorem imexStages_eq {s Nx Ny : ℕ} (tab : IMEXButcherTableau s)
    (snf : SchurNormalFormData Nx Ny) (ε Δt : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin Nx)) (y₀ : EuclideanSpace ℝ (Fin Ny)) (i : Fin s) :
    let stages := imexStages tab snf ε Δt x₀ y₀
    let X_i := x₀ + (ε * Δt) • ∑ j ∈ Finset.univ.filter (· < i),
      tab.α i j • snf.g (stages j).1 (stages j).2 ε
    let rhs_Y := y₀ + Δt • ∑ j ∈ Finset.univ.filter (· < i),
      (tab.a i j • WithLp.toLp 2 (snf.T (stages j).1 *ᵥ (stages j).2.ofLp) +
        tab.α i j • snf.nonlinearFastRHS (stages j).1 (stages j).2 ε)
    stages i =
      (X_i, WithLp.toLp 2 (((1 - (Δt * tab.a i i) • snf.T X_i)⁻¹) *ᵥ rhs_Y.ofLp)) := by
  dsimp only [imexStages]
  have hcoh := (imexStagePrefix_coherent tab snf ε Δt x₀ y₀ i.2 (le_refl s) (Fin.last i.1)).symm
  have hi_eq : (⟨(Fin.last i.1).1, i.2⟩ : Fin s) = i := Fin.ext rfl
  rw [hi_eq] at hcoh
  rw [hcoh]
  dsimp only [imexStagePrefix]
  rw [Fin.snoc_last]
  have hsum_eq : ∀ {E : Type} [AddCommMonoid E] (F : Fin s → E),
      (∑ j : Fin i.1, F ⟨j.1, j.2.trans i.2⟩) = ∑ j ∈ Finset.univ.filter (· < i), F j := by
    intro E _ F
    let emb : Fin i.1 ↪ Fin s :=
      ⟨Fin.castLE (Nat.le_of_succ_le i.2), Fin.castLE_injective _⟩
    have hfilt : Finset.univ.filter (· < i) = Finset.univ.map emb := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
      constructor
      · intro hj; exact ⟨⟨j.1, hj⟩, rfl⟩
      · rintro ⟨⟨m, hm⟩, rfl⟩; exact hm
    rw [hfilt, Finset.sum_map]
    rfl
  have hi_mk : (⟨i.1, i.2⟩ : Fin s) = i := Fin.ext rfl
  have hX : (x₀ + (ε * Δt) • ∑ j : Fin i.1,
      tab.α ⟨i.1, i.2⟩ ⟨j.1, j.2.trans i.2⟩ •
        snf.g (imexStagePrefix tab snf ε Δt x₀ y₀ i.1 (Nat.le_of_succ_le i.2) j).1
          (imexStagePrefix tab snf ε Δt x₀ y₀ i.1 (Nat.le_of_succ_le i.2) j).2 ε) =
      (x₀ + (ε * Δt) • ∑ j ∈ Finset.univ.filter (· < i),
        tab.α i j •
          snf.g (imexStagePrefix tab snf ε Δt x₀ y₀ s (le_refl s) j).1
            (imexStagePrefix tab snf ε Δt x₀ y₀ s (le_refl s) j).2 ε) := by
    rw [hi_mk, ← hsum_eq (fun j : Fin s ↦ tab.α i j •
      snf.g (imexStagePrefix tab snf ε Δt x₀ y₀ s (le_refl s) j).1
        (imexStagePrefix tab snf ε Δt x₀ y₀ s (le_refl s) j).2 ε)]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [imexStagePrefix_coherent tab snf ε Δt x₀ y₀ (Nat.le_of_succ_le i.2) (le_refl s) j]
  have hY : (y₀ + Δt • ∑ j : Fin i.1,
      (tab.a ⟨i.1, i.2⟩ ⟨j.1, j.2.trans i.2⟩ •
          WithLp.toLp 2 (snf.T (imexStagePrefix tab snf ε Δt x₀ y₀ i.1 (Nat.le_of_succ_le i.2) j).1
            *ᵥ (imexStagePrefix tab snf ε Δt x₀ y₀ i.1 (Nat.le_of_succ_le i.2) j).2.ofLp) +
        tab.α ⟨i.1, i.2⟩ ⟨j.1, j.2.trans i.2⟩ •
          snf.nonlinearFastRHS
            (imexStagePrefix tab snf ε Δt x₀ y₀ i.1 (Nat.le_of_succ_le i.2) j).1
            (imexStagePrefix tab snf ε Δt x₀ y₀ i.1 (Nat.le_of_succ_le i.2) j).2 ε)) =
      (y₀ + Δt • ∑ j ∈ Finset.univ.filter (· < i),
        (tab.a i j •
            WithLp.toLp 2 (snf.T (imexStagePrefix tab snf ε Δt x₀ y₀ s (le_refl s) j).1 *ᵥ
              (imexStagePrefix tab snf ε Δt x₀ y₀ s (le_refl s) j).2.ofLp) +
          tab.α i j •
            snf.nonlinearFastRHS (imexStagePrefix tab snf ε Δt x₀ y₀ s (le_refl s) j).1
              (imexStagePrefix tab snf ε Δt x₀ y₀ s (le_refl s) j).2 ε)) := by
    rw [hi_mk, ← hsum_eq (fun j : Fin s ↦ tab.a i j •
        WithLp.toLp 2 (snf.T (imexStagePrefix tab snf ε Δt x₀ y₀ s (le_refl s) j).1 *ᵥ
          (imexStagePrefix tab snf ε Δt x₀ y₀ s (le_refl s) j).2.ofLp) +
      tab.α i j •
        snf.nonlinearFastRHS (imexStagePrefix tab snf ε Δt x₀ y₀ s (le_refl s) j).1
          (imexStagePrefix tab snf ε Δt x₀ y₀ s (le_refl s) j).2 ε)]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [imexStagePrefix_coherent tab snf ε Δt x₀ y₀ (Nat.le_of_succ_le i.2) (le_refl s) j]
  rw [hX, hY, hi_mk]

/-- Implicit Butcher stage equations (eq. 3.19, `\label{eq:tbs}`, `main.tex:1299–1303`). -/
def IsIMEXStageSolution {s Nx Ny : ℕ} (tab : IMEXButcherTableau s)
    (snf : SchurNormalFormData Nx Ny) (ε Δt : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin Nx)) (y₀ : EuclideanSpace ℝ (Fin Ny))
    (X : Fin s → EuclideanSpace ℝ (Fin Nx)) (Y : Fin s → EuclideanSpace ℝ (Fin Ny)) : Prop :=
  ∀ i : Fin s,
    X i = x₀ + (ε * Δt) • ∑ j ∈ Finset.univ.filter (· < i), tab.α i j • snf.g (X j) (Y j) ε ∧
    Y i = y₀ + Δt • ∑ j ∈ Finset.univ.filter (· ≤ i),
        tab.a i j • WithLp.toLp 2 (snf.T (X j) *ᵥ (Y j).ofLp) +
      Δt • ∑ j ∈ Finset.univ.filter (· < i),
        tab.α i j • snf.nonlinearFastRHS (X j) (Y j) ε

/-- **Equivalence of Implicit Stage Equations (3.19) and Closed-Form Back-Substitution (3.20)**
(`main.tex:1299–1311`): whenever $\Delta t \ge 0$ and $T(x)$ is Hurwitz-stable, a stage tuple
$(X, Y)$ solves the implicit Butcher equations `IsIMEXStageSolution` if and only if
$(X^i, Y^i) = \mathrm{imexStages}_i$ for every $i \in \mathrm{Fin}\,s$. -/
theorem isIMEXStageSolution_iff_eq_imexStages {s Nx Ny : ℕ} (tab : IMEXButcherTableau s)
    (snf : SchurNormalFormData Nx Ny) (ε : ℝ) {Δt : ℝ} (hΔt : 0 ≤ Δt)
    (hHurw : ∀ x, (snf.T x).IsHurwitzStable)
    (x₀ : EuclideanSpace ℝ (Fin Nx)) (y₀ : EuclideanSpace ℝ (Fin Ny))
    (X : Fin s → EuclideanSpace ℝ (Fin Nx)) (Y : Fin s → EuclideanSpace ℝ (Fin Ny)) :
    IsIMEXStageSolution tab snf ε Δt x₀ y₀ X Y ↔
      ∀ i : Fin s, (X i, Y i) = imexStages tab snf ε Δt x₀ y₀ i := by
  have hfilter_le : ∀ (i : Fin s) (F : Fin s → EuclideanSpace ℝ (Fin Ny)),
      ∑ j ∈ Finset.univ.filter (· ≤ i), F j =
        (∑ j ∈ Finset.univ.filter (· < i), F j) + F i := by
    intro i F
    have hsplit : Finset.univ.filter (· ≤ i) = insert i (Finset.univ.filter (· < i)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact ⟨fun h ↦ (lt_or_eq_of_le h).elim Or.inr (fun heq ↦ Or.inl heq),
        fun h ↦ h.elim (fun heq ↦ heq.le) le_of_lt⟩
    have hnot : i ∉ Finset.univ.filter (· < i) := by simp
    rw [hsplit, Finset.sum_insert hnot, add_comm]
  have hlin_iff : ∀ (i : Fin s) (Xi : EuclideanSpace ℝ (Fin Nx))
      (Yi rhs : EuclideanSpace ℝ (Fin Ny)),
      Yi = rhs + (Δt * tab.a i i) • WithLp.toLp 2 (snf.T Xi *ᵥ Yi.ofLp) ↔
        Yi = WithLp.toLp 2 (((1 - (Δt * tab.a i i) • snf.T Xi)⁻¹) *ᵥ rhs.ofLp) := by
    intro i Xi Yi rhs
    let γ := Δt * tab.a i i
    have hγ : 0 ≤ γ := mul_nonneg hΔt (tab.ha_diag_nonneg i)
    obtain ⟨hdet, _, _⟩ := isUnit_one_sub_smul_of_isHurwitzStable (hHurw Xi) hγ
    let M := 1 - γ • snf.T Xi
    have hMinv_mul : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hdet.isUnit
    have hmul_Minv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet.isUnit
    constructor
    · intro hY
      have hM_vec : M *ᵥ Yi.ofLp = rhs.ofLp := by
        ext r
        have hr := congrArg (fun v : EuclideanSpace ℝ (Fin Ny) ↦ v.ofLp r) hY
        simp only [M, γ, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
          WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply] at hr ⊢
        linarith
      ext r
      have h1 := congrFun (congrArg (M⁻¹ *ᵥ ·) hM_vec) r
      rw [Matrix.mulVec_mulVec, hMinv_mul, Matrix.one_mulVec] at h1
      exact h1
    · intro hY
      have hM_rhs : M *ᵥ (M⁻¹ *ᵥ rhs.ofLp) = rhs.ofLp := by
        rw [Matrix.mulVec_mulVec, hmul_Minv, Matrix.one_mulVec]
      rw [hY]
      ext r
      have hr := congrFun hM_rhs r
      simp only [M, γ, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply] at hr ⊢
      linarith
  constructor
  · intro hsol i
    suffices h_ind : ∀ n : ℕ, ∀ idx : Fin s, idx.1 = n →
        (X idx, Y idx) = imexStages tab snf ε Δt x₀ y₀ idx from h_ind i.1 i rfl
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro idx hidx
      obtain ⟨hX_i, hY_i⟩ := hsol idx
      have hprev_eq : ∀ j ∈ Finset.univ.filter (· < idx),
          (X j, Y j) = imexStages tab snf ε Δt x₀ y₀ j := by
        intro j hj
        have hj_lt : j.1 < n := by
          rw [← hidx]
          exact (Finset.mem_filter.mp hj).2
        exact ih j.1 hj_lt j rfl
      have hstage := imexStages_eq tab snf ε Δt x₀ y₀ idx
      dsimp only at hstage
      have hX_match : X idx = (imexStages tab snf ε Δt x₀ y₀ idx).1 := by
        rw [congrArg Prod.fst hstage, hX_i]
        dsimp only
        congr 2
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hp1 : X j = (imexStages tab snf ε Δt x₀ y₀ j).1 := congrArg Prod.fst (hprev_eq j hj)
        have hp2 : Y j = (imexStages tab snf ε Δt x₀ y₀ j).2 := congrArg Prod.snd (hprev_eq j hj)
        rw [hp1, hp2]
      rw [hfilter_le] at hY_i
      have hY_rearr : Y idx =
          (y₀ + Δt • ∑ j ∈ Finset.univ.filter (· < idx),
            (tab.a idx j • WithLp.toLp 2 (snf.T (X j) *ᵥ (Y j).ofLp) +
              tab.α idx j • snf.nonlinearFastRHS (X j) (Y j) ε)) +
            (Δt * tab.a idx idx) • WithLp.toLp 2 (snf.T (X idx) *ᵥ (Y idx).ofLp) := by
        conv_lhs => rw [hY_i]
        rw [smul_add, Finset.sum_add_distrib, smul_add, smul_smul]
        abel
      have hY_solved := (hlin_iff idx (X idx) (Y idx) _).mp hY_rearr
      have hY_match : Y idx = (imexStages tab snf ε Δt x₀ y₀ idx).2 := by
        rw [congrArg Prod.snd hstage, hY_solved, hX_match, congrArg Prod.fst hstage]
        dsimp only
        congr 3
        congr 2
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hp1 : X j = (imexStages tab snf ε Δt x₀ y₀ j).1 := congrArg Prod.fst (hprev_eq j hj)
        have hp2 : Y j = (imexStages tab snf ε Δt x₀ y₀ j).2 := congrArg Prod.snd (hprev_eq j hj)
        rw [hp1, hp2]
      exact Prod.ext hX_match hY_match
  · intro heq i
    have hX_all : ∀ j, X j = (imexStages tab snf ε Δt x₀ y₀ j).1 :=
      fun j ↦ congrArg Prod.fst (heq j)
    have hY_all : ∀ j, Y j = (imexStages tab snf ε Δt x₀ y₀ j).2 :=
      fun j ↦ congrArg Prod.snd (heq j)
    have hstage := imexStages_eq tab snf ε Δt x₀ y₀ i
    dsimp only at hstage
    have hXi_eq : X i = x₀ + (ε * Δt) • ∑ j ∈ Finset.univ.filter (· < i),
        tab.α i j • snf.g (X j) (Y j) ε := by
      rw [hX_all i, congrArg Prod.fst hstage]
      dsimp only
      congr 2
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hX_all j, hY_all j]
    refine ⟨hXi_eq, ?_⟩
    have hYi_closed : Y i = WithLp.toLp 2 (((1 - (Δt * tab.a i i) • snf.T (X i))⁻¹) *ᵥ
        (y₀ + Δt • ∑ j ∈ Finset.univ.filter (· < i),
          (tab.a i j • WithLp.toLp 2 (snf.T (X j) *ᵥ (Y j).ofLp) +
            tab.α i j • snf.nonlinearFastRHS (X j) (Y j) ε)).ofLp) := by
      rw [hY_all i, congrArg Prod.snd hstage]
      dsimp only
      have hX_sub : (x₀ + (ε * Δt) • ∑ j ∈ Finset.univ.filter (· < i),
          tab.α i j • snf.g (imexStages tab snf ε Δt x₀ y₀ j).1
            (imexStages tab snf ε Δt x₀ y₀ j).2 ε) = X i := by
        rw [hXi_eq]
        congr 2
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hX_all j, hY_all j]
      rw [hX_sub]
      congr 3
      congr 2
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hX_all j, hY_all j]
    have hYi_imp := (hlin_iff i (X i) (Y i) _).mpr hYi_closed
    rw [hfilter_le, smul_add]
    rw [Finset.sum_add_distrib, smul_add] at hYi_imp
    conv_lhs => rw [hYi_imp]
    rw [smul_smul]
    abel

/-- Single IMEX Runge–Kutta step $(x_{n-1}, y_{n-1}) \mapsto (x_n, y_n)$ via eq. (3.21)
(`\label{eq:additive}`, `main.tex:1325–1330`). -/
noncomputable def imexStep {s Nx Ny : ℕ} (tab : IMEXButcherTableau s)
    (snf : SchurNormalFormData Nx Ny) (ε Δt : ℝ)
    (xy : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny)) :
    EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) :=
  let stages := imexStages tab snf ε Δt xy.1 xy.2
  (xy.1 + (ε * Δt) • ∑ i : Fin s, tab.β i • snf.g (stages i).1 (stages i).2 ε,
   xy.2 + Δt • ∑ i : Fin s,
     (tab.b i • WithLp.toLp 2 (snf.T (stages i).1 *ᵥ (stages i).2.ofLp) +
       tab.β i • snf.nonlinearFastRHS (stages i).1 (stages i).2 ε))

/-- Slow component of `imexStep`. -/
theorem imexStep_fst {s Nx Ny : ℕ} (tab : IMEXButcherTableau s)
    (snf : SchurNormalFormData Nx Ny) (ε Δt : ℝ)
    (xy : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny)) :
    (imexStep tab snf ε Δt xy).1 =
      xy.1 + (ε * Δt) • ∑ i : Fin s,
        tab.β i • snf.g (imexStages tab snf ε Δt xy.1 xy.2 i).1
          (imexStages tab snf ε Δt xy.1 xy.2 i).2 ε := by rfl

/-- Fast component of `imexStep`. -/
theorem imexStep_snd {s Nx Ny : ℕ} (tab : IMEXButcherTableau s)
    (snf : SchurNormalFormData Nx Ny) (ε Δt : ℝ)
    (xy : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny)) :
    (imexStep tab snf ε Δt xy).2 =
      xy.2 + Δt • ∑ i : Fin s,
        (tab.b i • WithLp.toLp 2 (snf.T (imexStages tab snf ε Δt xy.1 xy.2 i).1 *ᵥ
            (imexStages tab snf ε Δt xy.1 xy.2 i).2.ofLp) +
          tab.β i • snf.nonlinearFastRHS (imexStages tab snf ε Δt xy.1 xy.2 i).1
            (imexStages tab snf ε Δt xy.1 xy.2 i).2 ε) := by rfl

/-- Multi-step IMEX rollout on a discrete time grid $t_0, \dots, t_{N_t}$ (`main.tex:705–708`,
`1325–1330`). -/
noncomputable def imexRollout {s Nx Ny : ℕ} (tab : IMEXButcherTableau s)
    (snf : SchurNormalFormData Nx Ny) (ε : ℝ) :
    ∀ {Nt : ℕ}, (Fin (Nt + 1) → ℝ) →
      (EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny)) →
      Fin (Nt + 1) → EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny)
  | 0, _, xy₀, _ => xy₀
  | Nt + 1, t, xy₀, idx =>
      let prev := imexRollout tab snf ε (fun k : Fin (Nt + 1) ↦ t k.castSucc) xy₀
      let Δt := t (Fin.last (Nt + 1)) - t (Fin.last Nt).castSucc
      Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny))
        prev (imexStep tab snf ε Δt (prev (Fin.last Nt))) idx

@[simp]
theorem imexRollout_zero {s Nx Ny Nt : ℕ} (tab : IMEXButcherTableau s)
    (snf : SchurNormalFormData Nx Ny) (ε : ℝ) (t : Fin (Nt + 1) → ℝ)
    (xy₀ : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny)) :
    imexRollout tab snf ε t xy₀ 0 = xy₀ := by
  induction Nt with
  | zero => rfl
  | succ Nt ih =>
      dsimp only [imexRollout]
      have h0 : (0 : Fin (Nt + 2)) = (0 : Fin (Nt + 1)).castSucc := rfl
      rw [h0, Fin.snoc_castSucc]
      exact ih _

theorem imexRollout_succ {s Nx Ny Nt : ℕ} (tab : IMEXButcherTableau s)
    (snf : SchurNormalFormData Nx Ny) (ε : ℝ) (t : Fin (Nt + 1) → ℝ)
    (xy₀ : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny)) (n : Fin Nt) :
    imexRollout tab snf ε t xy₀ n.succ =
      imexStep tab snf ε (t n.succ - t n.castSucc) (imexRollout tab snf ε t xy₀ n.castSucc) := by
  induction Nt with
  | zero => exact Fin.elim0 n
  | succ Nt ih =>
      refine Fin.lastCases (motive := fun m : Fin (Nt + 1) ↦
        imexRollout tab snf ε t xy₀ m.succ =
          imexStep tab snf ε (t m.succ - t m.castSucc)
            (imexRollout tab snf ε t xy₀ m.castSucc))
        (by
          dsimp only [imexRollout]
          have hs : (Fin.last Nt).succ = Fin.last (Nt + 1) := rfl
          rw [hs, Fin.snoc_last, Fin.snoc_castSucc])
        (fun k ↦ by
          dsimp only [imexRollout]
          have h1 : k.castSucc.succ = k.succ.castSucc := rfl
          have h2 : k.castSucc.castSucc = (k.castSucc : Fin (Nt + 1)).castSucc := rfl
          rw [h1, Fin.snoc_castSucc, h2, Fin.snoc_castSucc, ih _ k]) n

/-! #### Exact Slow-Manifold Reduction (`y = 0`, Equation 3.22) -/

/-- Structural prefix builder for the reduced slow-variable explicit Runge–Kutta stages (eq. 3.22b,
`main.tex:1345`). -/
noncomputable def imexSlowStagePrefix {s Nx Ny : ℕ} (tab : IMEXButcherTableau s)
    (snf : SchurNormalFormData Nx Ny) (ε Δt : ℝ) (x₀ : EuclideanSpace ℝ (Fin Nx)) :
    ∀ (k : ℕ), k ≤ s → Fin k → EuclideanSpace ℝ (Fin Nx)
  | 0, _, idx => Fin.elim0 idx
  | k + 1, hk, idx =>
      let prev := imexSlowStagePrefix tab snf ε Δt x₀ k (Nat.le_of_succ_le hk)
      let i_s : Fin s := ⟨k, hk⟩
      let X_i := x₀ + (ε * Δt) • ∑ j : Fin k, tab.α i_s ⟨j.1, j.2.trans hk⟩ • snf.g (prev j) 0 ε
      Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin Nx)) prev X_i idx

/-- Reduced slow-manifold stages $X^i = x_{n-1} + \epsilon \Delta t \sum_{j < i} \alpha_{ij}
g(X^j, 0, \epsilon)$ (eq. 3.22b, `main.tex:1345`). -/
noncomputable def imexSlowStages {s Nx Ny : ℕ} (tab : IMEXButcherTableau s)
    (snf : SchurNormalFormData Nx Ny) (ε Δt : ℝ) (x₀ : EuclideanSpace ℝ (Fin Nx)) :
    Fin s → EuclideanSpace ℝ (Fin Nx) :=
  imexSlowStagePrefix tab snf ε Δt x₀ s (le_refl s)

/-- Reduced slow-manifold step $x_n = x_{n-1} + \epsilon \Delta t \sum_{i=1}^s \beta_i
g(X^i, 0, \epsilon)$ (eq. 3.22a, `\label{eq:slowintegration}`, `main.tex:1344`). -/
noncomputable def imexSlowStep {s Nx Ny : ℕ} (tab : IMEXButcherTableau s)
    (snf : SchurNormalFormData Nx Ny) (ε Δt : ℝ) (x₀ : EuclideanSpace ℝ (Fin Nx)) :
    EuclideanSpace ℝ (Fin Nx) :=
  let X := imexSlowStages tab snf ε Δt x₀
  x₀ + (ε * Δt) • ∑ i : Fin s, tab.β i • snf.g (X i) 0 ε

/-- Multi-step slow-manifold closure rollout via eq. (3.22) (`main.tex:1342–1347`). -/
noncomputable def imexSlowRollout {s Nx Ny : ℕ} (tab : IMEXButcherTableau s)
    (snf : SchurNormalFormData Nx Ny) (ε : ℝ) :
    ∀ {Nt : ℕ}, (Fin (Nt + 1) → ℝ) → EuclideanSpace ℝ (Fin Nx) →
      Fin (Nt + 1) → EuclideanSpace ℝ (Fin Nx)
  | 0, _, x₀, _ => x₀
  | Nt + 1, t, x₀, idx =>
      let prev := imexSlowRollout tab snf ε (fun k : Fin (Nt + 1) ↦ t k.castSucc) x₀
      let Δt := t (Fin.last (Nt + 1)) - t (Fin.last Nt).castSucc
      Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin Nx))
        prev (imexSlowStep tab snf ε Δt (prev (Fin.last Nt))) idx

/-- **Exact Vanishing of Fast Stages on the Slow Manifold (`main.tex:1336–1347`)**: when $y_{n-1} =
0$, every intermediate fast stage $Y^i$ ($i = 1, \dots, s$) evaluates **identically** to $0$ and
every slow stage $X^i$ coincides with `imexSlowStages`. -/
theorem imexStages_zero_fast {s Nx Ny : ℕ} (tab : IMEXButcherTableau s)
    (snf : SchurNormalFormData Nx Ny) (ε Δt : ℝ) (x₀ : EuclideanSpace ℝ (Fin Nx)) (i : Fin s) :
    imexStages tab snf ε Δt x₀ 0 i = (imexSlowStages tab snf ε Δt x₀ i, 0) := by
  suffices hpref : ∀ (k : ℕ) (hk : k ≤ s) (idx : Fin k),
      imexStagePrefix tab snf ε Δt x₀ 0 k hk idx =
        (imexSlowStagePrefix tab snf ε Δt x₀ k hk idx, 0) from
    hpref s (le_refl s) i
  intro k
  induction k with
  | zero => intro _ idx; exact Fin.elim0 idx
  | succ k ih =>
      intro hk idx
      refine Fin.lastCases (motive := fun m : Fin (k + 1) ↦
        imexStagePrefix tab snf ε Δt x₀ 0 (k + 1) hk m =
          (imexSlowStagePrefix tab snf ε Δt x₀ (k + 1) hk m, 0)) ?_ ?_ idx
      · dsimp only [imexStagePrefix, imexSlowStagePrefix]
        rw [Fin.snoc_last, Fin.snoc_last]
        have hprev1 : ∀ j : Fin k,
            (imexStagePrefix tab snf ε Δt x₀ 0 k (Nat.le_of_succ_le hk) j).1 =
              imexSlowStagePrefix tab snf ε Δt x₀ k (Nat.le_of_succ_le hk) j :=
          fun j ↦ congrArg Prod.fst (ih (Nat.le_of_succ_le hk) j)
        have hprev2 : ∀ j : Fin k,
            (imexStagePrefix tab snf ε Δt x₀ 0 k (Nat.le_of_succ_le hk) j).2 = 0 :=
          fun j ↦ congrArg Prod.snd (ih (Nat.le_of_succ_le hk) j)
        refine Prod.ext ?_ ?_
        · dsimp only
          congr 2
          exact Finset.sum_congr rfl fun j _ ↦ by rw [hprev1 j, hprev2 j]
        · dsimp only
          have hrhs0 : ((0 : EuclideanSpace ℝ (Fin Ny)) + Δt • ∑ j : Fin k,
              (tab.a ⟨k, hk⟩ ⟨j.1, j.2.trans hk⟩ •
                  WithLp.toLp 2 (snf.T (imexStagePrefix tab snf ε Δt x₀ 0 k
                    (Nat.le_of_succ_le hk) j).1 *ᵥ
                    (imexStagePrefix tab snf ε Δt x₀ 0 k (Nat.le_of_succ_le hk) j).2.ofLp) +
                tab.α ⟨k, hk⟩ ⟨j.1, j.2.trans hk⟩ •
                  snf.nonlinearFastRHS
                    (imexStagePrefix tab snf ε Δt x₀ 0 k (Nat.le_of_succ_le hk) j).1
                    (imexStagePrefix tab snf ε Δt x₀ 0 k (Nat.le_of_succ_le hk) j).2 ε)) = 0 := by
            have hsum0 : (∑ j : Fin k,
                (tab.a ⟨k, hk⟩ ⟨j.1, j.2.trans hk⟩ •
                    WithLp.toLp 2 (snf.T (imexStagePrefix tab snf ε Δt x₀ 0 k
                      (Nat.le_of_succ_le hk) j).1 *ᵥ
                      (imexStagePrefix tab snf ε Δt x₀ 0 k (Nat.le_of_succ_le hk) j).2.ofLp) +
                  tab.α ⟨k, hk⟩ ⟨j.1, j.2.trans hk⟩ •
                    snf.nonlinearFastRHS
                      (imexStagePrefix tab snf ε Δt x₀ 0 k (Nat.le_of_succ_le hk) j).1
                      (imexStagePrefix tab snf ε Δt x₀ 0 k
                        (Nat.le_of_succ_le hk) j).2 ε)) = 0 := by
              refine Finset.sum_eq_zero fun j _ ↦ ?_
              rw [hprev2 j]
              simp
            rw [hsum0, smul_zero, add_zero]
          rw [hrhs0]
          ext r
          simp
      · intro j
        dsimp only [imexStagePrefix, imexSlowStagePrefix]
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact ih (Nat.le_of_succ_le hk) j

/-- **Exact Slow-Manifold Invariance and Reduction of `imexStep` (`\label{eq:slowintegration}`,
`main.tex:1336–1348`)**: stepping from $(x_{n-1}, 0)$ yields $(x_n, 0)$ where $x_n$ is given
identically by `imexSlowStep`. -/
@[simp]
theorem imexStep_zero_fast {s Nx Ny : ℕ} (tab : IMEXButcherTableau s)
    (snf : SchurNormalFormData Nx Ny) (ε Δt : ℝ) (x₀ : EuclideanSpace ℝ (Fin Nx)) :
    imexStep tab snf ε Δt (x₀, 0) = (imexSlowStep tab snf ε Δt x₀, 0) := by
  dsimp only [imexStep, imexSlowStep]
  have hst : ∀ i : Fin s,
      imexStages tab snf ε Δt x₀ 0 i = (imexSlowStages tab snf ε Δt x₀ i, 0) :=
    imexStages_zero_fast tab snf ε Δt x₀
  refine Prod.ext ?_ ?_
  · dsimp only
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi1 : (imexStages tab snf ε Δt x₀ 0 i).1 = imexSlowStages tab snf ε Δt x₀ i :=
      congrArg Prod.fst (hst i)
    have hi2 : (imexStages tab snf ε Δt x₀ 0 i).2 = 0 := congrArg Prod.snd (hst i)
    rw [hi1, hi2]
  · dsimp only
    have hsum0 : (∑ i : Fin s,
        (tab.b i • WithLp.toLp 2 (snf.T (imexStages tab snf ε Δt x₀ 0 i).1 *ᵥ
            (imexStages tab snf ε Δt x₀ 0 i).2.ofLp) +
          tab.β i • snf.nonlinearFastRHS (imexStages tab snf ε Δt x₀ 0 i).1
            (imexStages tab snf ε Δt x₀ 0 i).2 ε)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi2 : (imexStages tab snf ε Δt x₀ 0 i).2 = 0 := congrArg Prod.snd (hst i)
      rw [hi2]
      simp
    rw [hsum0, smul_zero, add_zero]

/-- Multi-step slow-manifold invariance: `imexRollout` starting on $y_0 = 0$ stays identically on
$y_n = 0$ and evolves $x_n$ by `imexSlowRollout`. -/
theorem imexRollout_zero_fast {s Nx Ny Nt : ℕ} (tab : IMEXButcherTableau s)
    (snf : SchurNormalFormData Nx Ny) (ε : ℝ) (t : Fin (Nt + 1) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin Nx)) (n : Fin (Nt + 1)) :
    imexRollout tab snf ε t (x₀, 0) n = (imexSlowRollout tab snf ε t x₀ n, 0) := by
  induction Nt with
  | zero => rfl
  | succ Nt ih =>
      refine Fin.lastCases (motive := fun m : Fin (Nt + 2) ↦
        imexRollout tab snf ε t (x₀, 0) m = (imexSlowRollout tab snf ε t x₀ m, 0)) ?_ ?_ n
      · dsimp only [imexRollout, imexSlowRollout]
        rw [Fin.snoc_last, Fin.snoc_last, ih _ (Fin.last Nt), imexStep_zero_fast]
      · intro k
        dsimp only [imexRollout, imexSlowRollout]
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact ih _ k

end IMEXIntegration

end Papers.arxiv_2402_15839
