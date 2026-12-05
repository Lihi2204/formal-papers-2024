module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael B. Giles, "Strong convergence of
   path sensitivities", arXiv:2411.15930, https://arxiv.org/abs/2411.15930. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2411_15930.VectorGronwall

/-!
# Continuous-Time Moment and Short-Time Increment Bounds for Vector SDEs and Sensitivities

Formalizes the continuous Euler–Maruyama discretization predicates (with exact $d = m = r = 1$
scalar reductions), continuous-time $L^p$ running-supremum moment bounds, and $O((t - t_0)^{p/2})$
short-time increment estimates for Section 4.1 (`Vector SDEs and vector parameters`,
`SDE_analysis.tex:478-490`) of Michael B. Giles, *Strong convergence of path sensitivities*
(`arXiv:2411.15930v1`):
1. Continuous Euler–Maruyama discretizations `IsEulerVectorStateSDE`,
   `IsEulerVectorFirstSensitivitySDE`, and `IsEulerVectorSecondSensitivitySDE`, together with exact
   $d = m = r = 1$ scalar reduction equivalences.
2. Vector state $S_t \in \mathbb{R}^d$: running-supremum $L^p$ moments
   (`vectorStateSDE_memLp_and_rpow_sSup_le`) and $O((t - t_0)^{p/2})$ short-time increments
   (`vectorStateSDE_rpow_sSup_sub_le`).
3. First-order Jacobian sensitivity matrix $J_{i,j}(t) = \partial (S_t)_i / \partial \theta_j$:
   running-supremum $L^p$ moments (`vectorFirstSensitivitySDE_memLp_and_rpow_sSup_le`) and
   $O((t - t_0)^{p/2})$ short-time increments (`vectorFirstSensitivitySDE_rpow_sSup_sub_le`).
4. Second-order Hessian sensitivity tensor
   $H_{i,j,k}(t) = \partial^2 (S_t)_i / (\partial \theta_j \partial \theta_k)$:
   running-supremum $L^p$ moments (`vectorSecondSensitivitySDE_memLp_and_rpow_sSup_le`) and
   $O((t - t_0)^{p/2})$ short-time increments (`vectorSecondSensitivitySDE_rpow_sSup_sub_le`).

## Main declarations

* `Papers.«arxiv-2411.15930».IsEulerVectorStateSDE`,
  `Papers.«arxiv-2411.15930».IsEulerVectorFirstSensitivitySDE`,
  `Papers.«arxiv-2411.15930».IsEulerVectorSecondSensitivitySDE`.
* `Papers.«arxiv-2411.15930».isEulerVectorStateSDE_finOne_iff`,
  `Papers.«arxiv-2411.15930».isEulerVectorFirstSensitivitySDE_finOne_iff`,
  `Papers.«arxiv-2411.15930».isEulerVectorSecondSensitivitySDE_finOne_iff`.
* `Papers.«arxiv-2411.15930».vectorStateSDE_memLp_and_rpow_sSup_le`,
  `Papers.«arxiv-2411.15930».vectorStateSDE_rpow_sSup_sub_le`.
* `Papers.«arxiv-2411.15930».vectorFirstSensitivitySDE_memLp_and_rpow_sSup_le`,
  `Papers.«arxiv-2411.15930».vectorFirstSensitivitySDE_rpow_sSup_sub_le`.
* `Papers.«arxiv-2411.15930».vectorSecondSensitivitySDE_memLp_and_rpow_sSup_le`,
  `Papers.«arxiv-2411.15930».vectorSecondSensitivitySDE_rpow_sSup_sub_le`.

## Source correspondence

* `SDE_analysis.tex` (`arXiv:2411.15930v1`):
  * Section 4.1 (`SDE_analysis.tex:478-490`): continuous-time moment and short-time increment
    bounds for vector state, Jacobian first-sensitivity, and Hessian second-sensitivity processes.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset Real TauCeti TauCeti.Probability
open scoped BigOperators NNReal ENNReal Topology

namespace Papers.arxiv_2411_15930

/-! ### Continuous Euler–Maruyama predicates for Section 4.1 vector SDEs -/

section EulerVectorPredicates

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- Continuous Euler–Maruyama discretization $\widehat{S}_t \in \mathbb{R}^d$ of the vector state
SDE with uniform timestep $h \in \mathbb{R}_{\ge 0}$ (`SDE_analysis.tex:128, 480-489`). -/
def IsEulerVectorStateSDE {d m r : ℕ} {W : ℝ≥0 → Ω → Fin m → ℝ}
    (hW : ∀ l : Fin m, IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω l) P)
    (a : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → ℝ)
    (b : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → ℝ)
    (θ : Fin r → ℝ) (h : ℝ≥0) (S₀ : Ω → Fin d → ℝ) (Shat : ℝ≥0 → Ω → Fin d → ℝ) : Prop :=
  ∀ i : Fin d,
    IsComponentMultiItoProcess hW
      (fun ω ↦ S₀ ω i)
      (fun t ω ↦ a θ (Shat (floorStep h t) ω) i)
      (fun l t ω ↦ b θ (Shat (floorStep h t) ω) i l)
      (fun t ω ↦ Shat t ω i)

/-- Unfolding characterization for `IsEulerVectorStateSDE`. -/
@[simp] theorem isEulerVectorStateSDE_iff {d m r : ℕ} {W : ℝ≥0 → Ω → Fin m → ℝ}
    (hW : ∀ l : Fin m, IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω l) P)
    (a : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → ℝ)
    (b : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → ℝ)
    (θ : Fin r → ℝ) (h : ℝ≥0) (S₀ : Ω → Fin d → ℝ) (Shat : ℝ≥0 → Ω → Fin d → ℝ) :
    IsEulerVectorStateSDE hW a b θ h S₀ Shat ↔
      ∀ i : Fin d,
        IsComponentMultiItoProcess hW
          (fun ω ↦ S₀ ω i)
          (fun t ω ↦ a θ (Shat (floorStep h t) ω) i)
          (fun l t ω ↦ b θ (Shat (floorStep h t) ω) i l)
          (fun t ω ↦ Shat t ω i) := Iff.rfl

/-- Exact reduction of `IsEulerVectorStateSDE` with $d = m = r = 1$ to scalar `IsEulerStateSDE`. -/
theorem isEulerVectorStateSDE_finOne_iff {W : ℝ≥0 → Ω → ℝ}
    {hW : ∀ _ : Fin 1, IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω) P}
    {a b : ℝ → ℝ → ℝ} {θ : ℝ} {h : ℝ≥0} {S₀ : Ω → ℝ} {Shat : ℝ≥0 → Ω → ℝ} :
    IsEulerVectorStateSDE (d := 1) (m := 1) (r := 1) hW
      (fun θ' S' _ ↦ a (θ' 0) (S' 0))
      (fun θ' S' _ _ ↦ b (θ' 0) (S' 0))
      (fun _ ↦ θ) h (fun ω _ ↦ S₀ ω) (fun t ω _ ↦ Shat t ω) ↔
    IsEulerStateSDE (hW 0) a b θ h S₀ Shat := by
  simp only [isEulerVectorStateSDE_iff, Fin.forall_fin_one, isComponentMultiItoProcess_iff,
    isEulerStateSDE_iff, isBrownianItoProcess_iff, Fin.sum_univ_one]

/-- Continuous Euler–Maruyama discretization $\widehat{J}_{i,j}(t)$ of the first-order Jacobian
sensitivity matrix SDE (`SDE_analysis.tex:344, 484`). -/
def IsEulerVectorFirstSensitivitySDE {d m r : ℕ} {W : ℝ≥0 → Ω → Fin m → ℝ}
    (hW : ∀ l : Fin m, IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω l) P)
    (a' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin d → ℝ)
    (da : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin r → ℝ)
    (b' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin d → ℝ)
    (db : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin r → ℝ)
    (θ : Fin r → ℝ) (h : ℝ≥0) (Shat : ℝ≥0 → Ω → Fin d → ℝ)
    (J₀ : Ω → Fin d → Fin r → ℝ) (Jhat : ℝ≥0 → Ω → Fin d → Fin r → ℝ) : Prop :=
  ∀ (i : Fin d) (j : Fin r),
    IsComponentMultiItoProcess hW
      (fun ω ↦ J₀ ω i j)
      (fun t ω ↦ da θ (Shat (floorStep h t) ω) i j +
        ∑ q : Fin d, a' θ (Shat (floorStep h t) ω) i q * Jhat (floorStep h t) ω q j)
      (fun l t ω ↦ db θ (Shat (floorStep h t) ω) i l j +
        ∑ q : Fin d, b' θ (Shat (floorStep h t) ω) i l q * Jhat (floorStep h t) ω q j)
      (fun t ω ↦ Jhat t ω i j)

/-- Unfolding characterization for `IsEulerVectorFirstSensitivitySDE`. -/
@[simp] theorem isEulerVectorFirstSensitivitySDE_iff {d m r : ℕ} {W : ℝ≥0 → Ω → Fin m → ℝ}
    (hW : ∀ l : Fin m, IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω l) P)
    (a' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin d → ℝ)
    (da : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin r → ℝ)
    (b' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin d → ℝ)
    (db : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin r → ℝ)
    (θ : Fin r → ℝ) (h : ℝ≥0) (Shat : ℝ≥0 → Ω → Fin d → ℝ)
    (J₀ : Ω → Fin d → Fin r → ℝ) (Jhat : ℝ≥0 → Ω → Fin d → Fin r → ℝ) :
    IsEulerVectorFirstSensitivitySDE hW a' da b' db θ h Shat J₀ Jhat ↔
      ∀ (i : Fin d) (j : Fin r),
        IsComponentMultiItoProcess hW
          (fun ω ↦ J₀ ω i j)
          (fun t ω ↦ da θ (Shat (floorStep h t) ω) i j +
            ∑ q : Fin d, a' θ (Shat (floorStep h t) ω) i q * Jhat (floorStep h t) ω q j)
          (fun l t ω ↦ db θ (Shat (floorStep h t) ω) i l j +
            ∑ q : Fin d, b' θ (Shat (floorStep h t) ω) i l q * Jhat (floorStep h t) ω q j)
          (fun t ω ↦ Jhat t ω i j) := Iff.rfl

/-- Exact reduction of `IsEulerVectorFirstSensitivitySDE` with $d = m = r = 1$ to scalar
`IsEulerSensitivitySDE`. -/
theorem isEulerVectorFirstSensitivitySDE_finOne_iff {W : ℝ≥0 → Ω → ℝ}
    {hW : ∀ _ : Fin 1, IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω) P}
    {a' da b' db : ℝ → ℝ → ℝ} {θ : ℝ} {h : ℝ≥0}
    {Shat : ℝ≥0 → Ω → ℝ} {dS₀ : Ω → ℝ} {hdS : ℝ≥0 → Ω → ℝ} :
    IsEulerVectorFirstSensitivitySDE (d := 1) (m := 1) (r := 1) hW
      (fun θ' S' _ _ ↦ a' (θ' 0) (S' 0))
      (fun θ' S' _ _ ↦ da (θ' 0) (S' 0))
      (fun θ' S' _ _ _ ↦ b' (θ' 0) (S' 0))
      (fun θ' S' _ _ _ ↦ db (θ' 0) (S' 0))
      (fun _ ↦ θ) h (fun t ω _ ↦ Shat t ω)
      (fun ω _ _ ↦ dS₀ ω) (fun t ω _ _ ↦ hdS t ω) ↔
    IsEulerSensitivitySDE (hW 0) a' da b' db θ h Shat dS₀ hdS := by
  simp only [isEulerVectorFirstSensitivitySDE_iff, Fin.forall_fin_one,
    isComponentMultiItoProcess_iff, isEulerSensitivitySDE_iff, isBrownianItoProcess_iff,
    Fin.sum_univ_one]

/-- Continuous Euler–Maruyama discretization $\widehat{H}_{i,j,k}(t)$ of the second-order Hessian
sensitivity tensor SDE (`SDE_analysis.tex:485, 523-525`). -/
def IsEulerVectorSecondSensitivitySDE {d m r : ℕ} {W : ℝ≥0 → Ω → Fin m → ℝ}
    (hW : ∀ l : Fin m, IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω l) P)
    (a' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin d → ℝ)
    (a'' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ)
    (da' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin d → Fin r → ℝ)
    (dda : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin r → Fin r → ℝ)
    (b' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin d → ℝ)
    (b'' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin d → Fin d → ℝ)
    (db' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin d → Fin r → ℝ)
    (ddb : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin r → Fin r → ℝ)
    (θ : Fin r → ℝ) (h : ℝ≥0)
    (Shat : ℝ≥0 → Ω → Fin d → ℝ) (Jhat : ℝ≥0 → Ω → Fin d → Fin r → ℝ)
    (H₀ : Ω → Fin d → Fin r → Fin r → ℝ)
    (Hhat : ℝ≥0 → Ω → Fin d → Fin r → Fin r → ℝ) : Prop :=
  ∀ (i : Fin d) (j k : Fin r),
    IsComponentMultiItoProcess hW
      (fun ω ↦ H₀ ω i j k)
      (fun t ω ↦ vectorSecondSensitivityDrift a' a'' da' dda θ
        (Shat (floorStep h t) ω) (Jhat (floorStep h t) ω) (Hhat (floorStep h t) ω) i j k)
      (fun l t ω ↦ vectorSecondSensitivityDiff b' b'' db' ddb θ
        (Shat (floorStep h t) ω) (Jhat (floorStep h t) ω) (Hhat (floorStep h t) ω) i l j k)
      (fun t ω ↦ Hhat t ω i j k)

/-- Unfolding characterization for `IsEulerVectorSecondSensitivitySDE`. -/
@[simp] theorem isEulerVectorSecondSensitivitySDE_iff {d m r : ℕ} {W : ℝ≥0 → Ω → Fin m → ℝ}
    (hW : ∀ l : Fin m, IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω l) P)
    (a' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin d → ℝ)
    (a'' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ)
    (da' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin d → Fin r → ℝ)
    (dda : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin r → Fin r → ℝ)
    (b' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin d → ℝ)
    (b'' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin d → Fin d → ℝ)
    (db' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin d → Fin r → ℝ)
    (ddb : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin r → Fin r → ℝ)
    (θ : Fin r → ℝ) (h : ℝ≥0)
    (Shat : ℝ≥0 → Ω → Fin d → ℝ) (Jhat : ℝ≥0 → Ω → Fin d → Fin r → ℝ)
    (H₀ : Ω → Fin d → Fin r → Fin r → ℝ)
    (Hhat : ℝ≥0 → Ω → Fin d → Fin r → Fin r → ℝ) :
    IsEulerVectorSecondSensitivitySDE hW a' a'' da' dda b' b'' db' ddb θ h Shat Jhat H₀ Hhat ↔
      ∀ (i : Fin d) (j k : Fin r),
        IsComponentMultiItoProcess hW
          (fun ω ↦ H₀ ω i j k)
          (fun t ω ↦ vectorSecondSensitivityDrift a' a'' da' dda θ
            (Shat (floorStep h t) ω) (Jhat (floorStep h t) ω) (Hhat (floorStep h t) ω) i j k)
          (fun l t ω ↦ vectorSecondSensitivityDiff b' b'' db' ddb θ
            (Shat (floorStep h t) ω) (Jhat (floorStep h t) ω) (Hhat (floorStep h t) ω) i l j k)
          (fun t ω ↦ Hhat t ω i j k) := Iff.rfl

/-- Exact reduction of `IsEulerVectorSecondSensitivitySDE` with $d = m = r = 1$ to scalar
`IsEulerSecondOrderSensitivitySDE`. -/
theorem isEulerVectorSecondSensitivitySDE_finOne_iff {W : ℝ≥0 → Ω → ℝ}
    {hW : ∀ _ : Fin 1, IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω) P}
    {a' a'' da' dda b' b'' db' ddb : ℝ → ℝ → ℝ} {θ : ℝ} {h : ℝ≥0}
    {Shat hdS : ℝ≥0 → Ω → ℝ} {ddS₀ : Ω → ℝ} {hddS : ℝ≥0 → Ω → ℝ} :
    IsEulerVectorSecondSensitivitySDE (d := 1) (m := 1) (r := 1) hW
      (fun θ' S' _ _ ↦ a' (θ' 0) (S' 0))
      (fun θ' S' _ _ _ ↦ a'' (θ' 0) (S' 0))
      (fun θ' S' _ _ _ ↦ da' (θ' 0) (S' 0))
      (fun θ' S' _ _ _ ↦ dda (θ' 0) (S' 0))
      (fun θ' S' _ _ _ ↦ b' (θ' 0) (S' 0))
      (fun θ' S' _ _ _ _ ↦ b'' (θ' 0) (S' 0))
      (fun θ' S' _ _ _ _ ↦ db' (θ' 0) (S' 0))
      (fun θ' S' _ _ _ _ ↦ ddb (θ' 0) (S' 0))
      (fun _ ↦ θ) h (fun t ω _ ↦ Shat t ω) (fun t ω _ _ ↦ hdS t ω)
      (fun ω _ _ _ ↦ ddS₀ ω) (fun t ω _ _ _ ↦ hddS t ω) ↔
    IsEulerSecondOrderSensitivitySDE (hW 0) a' a'' da' dda b' b'' db' ddb θ h
      Shat hdS ddS₀ hddS := by
  simp only [isEulerVectorSecondSensitivitySDE_iff, Fin.forall_fin_one,
    isComponentMultiItoProcess_iff, vectorSecondSensitivityDrift_finOne,
    vectorSecondSensitivityDiff_finOne, isEulerSecondOrderSensitivitySDE_iff,
    isBrownianItoProcess_iff, Fin.sum_univ_one]

end EulerVectorPredicates

/-! ### Moment and short-time increment theorems for vector state SDEs -/

section VectorStateMoments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

private lemma localized_multiItoSystem_exists_sSup_le [IsProbabilityMeasure P]
    {ι : Type*} [Fintype ι] {m : ℕ} {W : ℝ≥0 → Ω → Fin m → ℝ}
    (hW : ∀ l : Fin m, IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω l) P)
    (hc : ∀ l : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω l))
    {Z₀ : ι → Ω → ℝ} {μ : ι → ℝ≥0 → Ω → ℝ} {σ : ι → Fin m → ℝ≥0 → Ω → ℝ}
    {Z : ι → ℝ≥0 → Ω → ℝ}
    (hZ : ∀ i : ι, IsComponentMultiItoProcess hW (Z₀ i) (μ i) (σ i) (Z i))
    (T : ℝ≥0) {p : ℝ} (hp : 2 ≤ p)
    (hZ₀_lp : ∀ i : ι, MemLp (Z₀ i) (ENNReal.ofReal p) P)
    {L_a L_b : ℝ} (hLa : 0 ≤ L_a) (hLb : 0 ≤ L_b)
    {A₀ : ι → Ω → ℝ} {B₀ : ι → Fin m → Ω → ℝ}
    (hA₀_lp : ∀ i : ι, MemLp (A₀ i) (ENNReal.ofReal p) P)
    (hB₀_lp : ∀ (i : ι) (l : Fin m), MemLp (B₀ i l) (ENNReal.ofReal p) P)
    (hμ_b : ∀ i : ι, ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T,
      |μ i s ω| ≤ |A₀ i ω| +
        L_a * ∑ q : ι, sSup ((fun u ↦ |Z q u ω - Z q 0 ω|) '' Set.Icc 0 s))
    (hσ_b : ∀ (i : ι) (l : Fin m), ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T,
      |σ i l s ω| ≤ |B₀ i l ω| +
        L_b * ∑ q : ι, sSup ((fun u ↦ |Z q u ω - Z q 0 ω|) '' Set.Icc 0 s)) :
    (∀ i : ι, MemLp (fun ω ↦ sSup ((fun t ↦ |Z i t ω|) '' Set.Icc 0 T))
        (ENNReal.ofReal p) P) ∧
      ∃ c₁ : ℝ, 0 ≤ c₁ ∧
        ∑ i : ι, ∫ ω, (sSup ((fun t ↦ |Z i t ω|) '' Set.Icc 0 T)) ^ p ∂P ≤ c₁ := by
  let c_init : ℝ := ∑ i : ι, ∫ ω, |Z₀ i ω| ^ p ∂P
  let c_A : ℝ := ∑ i : ι, ∫ ω, |A₀ i ω| ^ p ∂P
  let c_B : ℝ := ∑ i : ι, ∑ l : Fin m, ∫ ω, |B₀ i l ω| ^ p ∂P
  have hc_init_nn : 0 ≤ c_init := Finset.sum_nonneg fun _ _ ↦
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hc_A_nn : 0 ≤ c_A := Finset.sum_nonneg fun _ _ ↦
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hc_B_nn : 0 ≤ c_B := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  obtain ⟨hmem, hbound⟩ := localized_multiItoSystem_sSup_le hW hc hZ T hp hZ₀_lp hc_init_nn
    le_rfl hLa hLb hc_A_nn hc_B_nn hA₀_lp hB₀_lp le_rfl le_rfl hμ_b hσ_b
  refine ⟨hmem, _, ?_, hbound⟩
  have := multiConstShortTimeConst_nonneg (N := Fintype.card ι) (m := m) hp hLa hLb
    (zero_le : (0 : ℝ≥0) ≤ T) hc_A_nn hc_B_nn
  positivity

private lemma localized_multiItoSystem_exists_rpow_sSup_sub_le [IsProbabilityMeasure P]
    {ι : Type*} [Fintype ι] {m : ℕ} {W : ℝ≥0 → Ω → Fin m → ℝ}
    (hW : ∀ l : Fin m, IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω l) P)
    (hc : ∀ l : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω l))
    {Z₀ : ι → Ω → ℝ} {μ : ι → ℝ≥0 → Ω → ℝ} {σ : ι → Fin m → ℝ≥0 → Ω → ℝ}
    {Z : ι → ℝ≥0 → Ω → ℝ}
    (hZ : ∀ i : ι, IsComponentMultiItoProcess hW (Z₀ i) (μ i) (σ i) (Z i))
    (T : ℝ≥0) {p : ℝ} (hp : 2 ≤ p)
    {A₀ : ι → Ω → ℝ} {B₀ : ι → Fin m → Ω → ℝ}
    (hA₀_lp : ∀ i : ι, MemLp (A₀ i) (ENNReal.ofReal p) P)
    (hB₀_lp : ∀ (i : ι) (l : Fin m), MemLp (B₀ i l) (ENNReal.ofReal p) P)
    (hμ_b : ∀ t₀ : ℝ≥0, t₀ ≤ T → ∀ i : ι, ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc t₀ T,
      |μ i s ω| ≤ |A₀ i ω| +
        0 * ∑ q : ι, sSup ((fun u ↦ |Z q u ω - Z q t₀ ω|) '' Set.Icc t₀ s))
    (hσ_b : ∀ t₀ : ℝ≥0, t₀ ≤ T → ∀ (i : ι) (l : Fin m), ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc t₀ T,
      |σ i l s ω| ≤ |B₀ i l ω| +
        0 * ∑ q : ι, sSup ((fun u ↦ |Z q u ω - Z q t₀ ω|) '' Set.Icc t₀ s)) :
    ∃ c₂ : ℝ, 0 ≤ c₂ ∧ ∀ t₀ t : ℝ≥0, t₀ ≤ t → t ≤ T →
      (∀ i : ι, MemLp (fun ω ↦ sSup ((fun s ↦ |Z i s ω - Z i t₀ ω|) '' Set.Icc t₀ t))
        (ENNReal.ofReal p) P) ∧
      ∑ i : ι, ∫ ω, (sSup ((fun s ↦ |Z i s ω - Z i t₀ ω|) '' Set.Icc t₀ t)) ^ p ∂P ≤
        c₂ * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2) := by
  let c_A : ℝ := ∑ i : ι, ∫ ω, |A₀ i ω| ^ p ∂P
  let c_B : ℝ := ∑ i : ι, ∑ l : Fin m, ∫ ω, |B₀ i l ω| ^ p ∂P
  have hc_A_nn : 0 ≤ c_A := Finset.sum_nonneg fun _ _ ↦
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hc_B_nn : 0 ≤ c_B := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  let c₂ : ℝ := multiConstShortTimeConst (Fintype.card ι) m p 0 0 0 T c_A c_B
  have hc₂_nn : 0 ≤ c₂ :=
    multiConstShortTimeConst_nonneg hp le_rfl le_rfl (zero_le : (0 : ℝ≥0) ≤ T) hc_A_nn hc_B_nn
  refine ⟨c₂, hc₂_nn, fun t₀ t ht₀t htT ↦ ?_⟩
  have ht₀T : t₀ ≤ T := ht₀t.trans htT
  obtain ⟨hmem_T, hbound_T⟩ := localized_multiItoSystem_const_bound hW hc hZ
    ht₀T hp le_rfl le_rfl hc_A_nn hc_B_nn hA₀_lp hB₀_lp le_rfl le_rfl (hμ_b t₀ ht₀T) (hσ_b t₀ ht₀T)
  have hmem_t (i : ι) :
      MemLp (fun ω ↦ sSup ((fun s ↦ |Z i s ω - Z i t₀ ω|) '' Set.Icc t₀ t))
        (ENNReal.ofReal p) P := by
    refine (hmem_T i).mono
      (aestronglyMeasurable_sSup_Icc_vec (Z := fun s ω ↦ |Z i s ω - Z i t₀ ω|) ht₀t
        (fun s hs ↦ (((hZ i).stronglyAdapted s).sub
          (((hZ i).stronglyAdapted t₀).mono (ℱ.mono hs.1))).norm)
        ((hZ i).ae_continuous.mono fun _ hω ↦ (hω.sub continuous_const).abs)) ?_
    filter_upwards [(hZ i).ae_continuous] with ω hcZ
    have hnn := sSup_abs_Icc_nonneg_vec (f := fun s ↦ Z i s ω - Z i t₀ ω) ht₀t
      (hcZ.sub continuous_const)
    have hle : sSup ((fun s ↦ |Z i s ω - Z i t₀ ω|) '' Set.Icc t₀ t) ≤
        sSup ((fun s ↦ |Z i s ω - Z i t₀ ω|) '' Set.Icc t₀ T) :=
      csSup_le_csSup (isCompact_Icc.image (hcZ.sub continuous_const).abs).bddAbove
        ((Set.nonempty_Icc.mpr ht₀t).image _)
        (Set.image_mono (Set.Icc_subset_Icc_right htT))
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (hnn.trans hle)]; exact hle
  refine ⟨hmem_t, (hbound_T t ⟨ht₀t, htT⟩).trans ?_⟩
  refine mul_le_mul_of_nonneg_right ?_
    (Real.rpow_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht₀t)) _)
  dsimp [c₂, multiConstShortTimeConst]
  simp only [sub_zero, Real.zero_rpow (zero_lt_two.trans_le hp).ne', mul_zero,
    zero_add, zero_mul, Real.exp_zero, mul_one]
  have hp2_nn : 0 ≤ p / 2 := (half_pos (zero_lt_two.trans_le hp)).le
  have hdT_le : (T : ℝ) - (t₀ : ℝ) ≤ (T : ℝ) := sub_le_self _ (NNReal.coe_nonneg t₀)
  have hdT_nn : 0 ≤ (T : ℝ) - (t₀ : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht₀T)
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hdT_nn hdT_le hp2_nn) hc_A_nn)
      le_rfl) (by positivity)

/-- **$L^p$ running-supremum moment bound for the $d$-dimensional vector state SDE**
(`SDE_analysis.tex:119, 480-489`): under state-Lipschitz drift and diffusion bounds, if
$(S_0)_i \in L^p(P)$ ($p \ge 2$) for all $i \in \mathrm{Fin}\,d$, then
$\sup_{0 \le t \le T} |(S_t)_i| \in L^p(P)$ for every $i$ and
$\sum_{i=1}^d \mathbb{E}[\sup_{0 \le t \le T} |(S_t)_i|^p] \le c_p^{(1,S)}$. -/
theorem vectorStateSDE_memLp_and_rpow_sSup_le [IsProbabilityMeasure P]
    {d m r : ℕ} {W : ℝ≥0 → Ω → Fin m → ℝ}
    (hW : ∀ l : Fin m, IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω l) P)
    (hc : ∀ l : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω l))
    {a : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → ℝ}
    {b : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → ℝ}
    {θ : Fin r → ℝ} {L_a L_b : ℝ} (hLa : 0 ≤ L_a) (hLb : 0 ≤ L_b)
    (ha_lip : ∀ x y i, |a θ x i - a θ y i| ≤ L_a * ∑ q : Fin d, |x q - y q|)
    (hb_lip : ∀ x y i l, |b θ x i l - b θ y i l| ≤ L_b * ∑ q : Fin d, |x q - y q|)
    (T : ℝ≥0) {p : ℝ} (hp : 2 ≤ p)
    {S₀ : Ω → Fin d → ℝ} (hS₀_lp : ∀ i : Fin d, MemLp (fun ω ↦ S₀ ω i) (ENNReal.ofReal p) P)
    {S : ℝ≥0 → Ω → Fin d → ℝ} (hS : IsVectorStateSDE hW a b θ S₀ S) :
    (∀ i : Fin d, MemLp (fun ω ↦ sSup ((fun t ↦ |S t ω i|) '' Set.Icc 0 T))
        (ENNReal.ofReal p) P) ∧
      ∃ c₁ : ℝ, 0 ≤ c₁ ∧
        ∑ i : Fin d, ∫ ω, (sSup ((fun t ↦ |S t ω i|) '' Set.Icc 0 T)) ^ p ∂P ≤ c₁ := by
  have hS_proc (i : Fin d) := (isVectorStateSDE_iff hW a b θ S₀ S).mp hS i
  let A₀ (i : Fin d) (ω : Ω) : ℝ := |a θ 0 i| + L_a * ∑ q : Fin d, |S₀ ω q|
  let B₀ (i : Fin d) (l : Fin m) (ω : Ω) : ℝ := |b θ 0 i l| + L_b * ∑ q : Fin d, |S₀ ω q|
  have hsumS₀_lp : MemLp (fun ω ↦ ∑ q : Fin d, |S₀ ω q|) (ENNReal.ofReal p) P :=
    memLp_sum_finset Finset.univ fun q _ ↦ (hS₀_lp q).norm
  have hA₀_lp (i : Fin d) : MemLp (A₀ i) (ENNReal.ofReal p) P :=
    (memLp_const |a θ 0 i|).add (hsumS₀_lp.const_mul L_a)
  have hB₀_lp (i : Fin d) (l : Fin m) : MemLp (B₀ i l) (ENNReal.ofReal p) P :=
    (memLp_const |b θ 0 i l|).add (hsumS₀_lp.const_mul L_b)
  have hμ_b (i : Fin d) : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T,
      |a θ (S s ω) i| ≤ |A₀ i ω| +
        L_a * ∑ q : Fin d, sSup ((fun u ↦ |S u ω q - S 0 ω q|) '' Set.Icc 0 s) := by
    filter_upwards [ae_all_iff.mpr fun q : Fin d ↦ (hS_proc q).ae_continuous,
      ae_all_iff.mpr fun q : Fin d ↦ (hS_proc q).zero_ae_eq hc] with ω hcS h0 s _
    have h1 : |a θ (S s ω) i| ≤ |a θ 0 i| + |a θ (S s ω) i - a θ 0 i| := by
      simpa using abs_add_le (a θ 0 i) (a θ (S s ω) i - a θ 0 i)
    have h2 : |a θ (S s ω) i - a θ 0 i| ≤
        L_a * ∑ q : Fin d, (|S₀ ω q| +
          sSup ((fun u ↦ |S u ω q - S 0 ω q|) '' Set.Icc 0 s)) := by
      refine (ha_lip (S s ω) 0 i).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ ↦ ?_)
        hLa)
      simp only [Pi.zero_apply, sub_zero]
      calc |S s ω q|
          ≤ |S 0 ω q| + |S s ω q - S 0 ω q| := by
            simpa using abs_add_le (S 0 ω q) (S s ω q - S 0 ω q)
        _ = |S₀ ω q| + |S s ω q - S 0 ω q| :=
            congr_arg (· + _) (congr_arg abs (h0 q))
        _ ≤ _ := add_le_add le_rfl
            (le_csSup (isCompact_Icc.image ((hcS q).sub continuous_const).abs).bddAbove
              ⟨s, ⟨zero_le, le_rfl⟩, rfl⟩)
    rw [Finset.sum_add_distrib, mul_add] at h2
    have hA_nn : 0 ≤ A₀ i ω :=
      add_nonneg (abs_nonneg _) (mul_nonneg hLa (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    rw [abs_of_nonneg hA_nn]; dsimp [A₀]; linarith
  have hσ_b (i : Fin d) (l : Fin m) : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T,
      |b θ (S s ω) i l| ≤ |B₀ i l ω| +
        L_b * ∑ q : Fin d, sSup ((fun u ↦ |S u ω q - S 0 ω q|) '' Set.Icc 0 s) := by
    filter_upwards [ae_all_iff.mpr fun q : Fin d ↦ (hS_proc q).ae_continuous,
      ae_all_iff.mpr fun q : Fin d ↦ (hS_proc q).zero_ae_eq hc] with ω hcS h0 s _
    have h1 : |b θ (S s ω) i l| ≤ |b θ 0 i l| + |b θ (S s ω) i l - b θ 0 i l| := by
      simpa using abs_add_le (b θ 0 i l) (b θ (S s ω) i l - b θ 0 i l)
    have h2 : |b θ (S s ω) i l - b θ 0 i l| ≤
        L_b * ∑ q : Fin d, (|S₀ ω q| +
          sSup ((fun u ↦ |S u ω q - S 0 ω q|) '' Set.Icc 0 s)) := by
      refine (hb_lip (S s ω) 0 i l).trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun q _ ↦ ?_) hLb)
      simp only [Pi.zero_apply, sub_zero]
      calc |S s ω q|
          ≤ |S 0 ω q| + |S s ω q - S 0 ω q| := by
            simpa using abs_add_le (S 0 ω q) (S s ω q - S 0 ω q)
        _ = |S₀ ω q| + |S s ω q - S 0 ω q| :=
            congr_arg (· + _) (congr_arg abs (h0 q))
        _ ≤ _ := add_le_add le_rfl
            (le_csSup (isCompact_Icc.image ((hcS q).sub continuous_const).abs).bddAbove
              ⟨s, ⟨zero_le, le_rfl⟩, rfl⟩)
    rw [Finset.sum_add_distrib, mul_add] at h2
    have hB_nn : 0 ≤ B₀ i l ω :=
      add_nonneg (abs_nonneg _) (mul_nonneg hLb (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    rw [abs_of_nonneg hB_nn]; dsimp [B₀]; linarith
  exact localized_multiItoSystem_exists_sSup_le hW hc hS_proc T hp hS₀_lp hLa hLb
    hA₀_lp hB₀_lp hμ_b hσ_b

/-- **$O((t - t_0)^{p/2})$ short-time increment bound for the vector state SDE**
(`SDE_analysis.tex:120, 480-489`). -/
theorem vectorStateSDE_rpow_sSup_sub_le [IsProbabilityMeasure P]
    {d m r : ℕ} {W : ℝ≥0 → Ω → Fin m → ℝ}
    (hW : ∀ l : Fin m, IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω l) P)
    (hc : ∀ l : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω l))
    {a : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → ℝ}
    {b : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → ℝ}
    {θ : Fin r → ℝ} {L_a L_b : ℝ} (hLa : 0 ≤ L_a) (hLb : 0 ≤ L_b)
    (ha_lip : ∀ x y i, |a θ x i - a θ y i| ≤ L_a * ∑ q : Fin d, |x q - y q|)
    (hb_lip : ∀ x y i l, |b θ x i l - b θ y i l| ≤ L_b * ∑ q : Fin d, |x q - y q|)
    (T : ℝ≥0) {p : ℝ} (hp : 2 ≤ p)
    {S₀ : Ω → Fin d → ℝ} (hS₀_lp : ∀ i : Fin d, MemLp (fun ω ↦ S₀ ω i) (ENNReal.ofReal p) P)
    {S : ℝ≥0 → Ω → Fin d → ℝ} (hS : IsVectorStateSDE hW a b θ S₀ S) :
    ∃ c₂ : ℝ, 0 ≤ c₂ ∧ ∀ t₀ t : ℝ≥0, t₀ ≤ t → t ≤ T →
      (∀ i : Fin d, MemLp (fun ω ↦ sSup ((fun s ↦ |S s ω i - S t₀ ω i|) '' Set.Icc t₀ t))
        (ENNReal.ofReal p) P) ∧
      ∑ i : Fin d, ∫ ω, (sSup ((fun s ↦ |S s ω i - S t₀ ω i|) '' Set.Icc t₀ t)) ^ p ∂P ≤
        c₂ * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2) := by
  have hS_proc (i : Fin d) := (isVectorStateSDE_iff hW a b θ S₀ S).mp hS i
  obtain ⟨hMS_lp, _⟩ := vectorStateSDE_memLp_and_rpow_sSup_le hW hc hLa hLb ha_lip hb_lip T hp
    hS₀_lp hS
  let M_S (q : Fin d) (ω : Ω) : ℝ := sSup ((fun u ↦ |S u ω q|) '' Set.Icc 0 T)
  have hsumM_lp : MemLp (fun ω ↦ ∑ q : Fin d, M_S q ω) (ENNReal.ofReal p) P :=
    memLp_sum_finset Finset.univ fun q _ ↦ hMS_lp q
  let A₀ (i : Fin d) (ω : Ω) : ℝ := |a θ 0 i| + L_a * ∑ q : Fin d, M_S q ω
  let B₀ (i : Fin d) (l : Fin m) (ω : Ω) : ℝ := |b θ 0 i l| + L_b * ∑ q : Fin d, M_S q ω
  have hA₀_lp (i : Fin d) : MemLp (A₀ i) (ENNReal.ofReal p) P :=
    (memLp_const |a θ 0 i|).add (hsumM_lp.const_mul L_a)
  have hB₀_lp (i : Fin d) (l : Fin m) : MemLp (B₀ i l) (ENNReal.ofReal p) P :=
    (memLp_const |b θ 0 i l|).add (hsumM_lp.const_mul L_b)
  refine localized_multiItoSystem_exists_rpow_sSup_sub_le hW hc hS_proc T hp hA₀_lp hB₀_lp
    (fun t₀ _ i ↦ ?_) (fun t₀ _ i l ↦ ?_)
  · filter_upwards [ae_all_iff.mpr fun q : Fin d ↦ (hS_proc q).ae_continuous] with ω hcS s hs
    rw [zero_mul, add_zero]
    have h1 : |a θ (S s ω) i| ≤ |a θ 0 i| + |a θ (S s ω) i - a θ 0 i| := by
      simpa using abs_add_le (a θ 0 i) (a θ (S s ω) i - a θ 0 i)
    have h2 : |a θ (S s ω) i - a θ 0 i| ≤ L_a * ∑ q : Fin d, M_S q ω := by
      refine (ha_lip (S s ω) 0 i).trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun q _ ↦ ?_) hLa)
      simp only [Pi.zero_apply, sub_zero]
      exact le_csSup (isCompact_Icc.image (hcS q).abs).bddAbove
        ⟨s, ⟨zero_le, hs.2⟩, rfl⟩
    exact (h1.trans (add_le_add le_rfl h2)).trans (le_abs_self _)
  · filter_upwards [ae_all_iff.mpr fun q : Fin d ↦ (hS_proc q).ae_continuous] with ω hcS s hs
    rw [zero_mul, add_zero]
    have h1 : |b θ (S s ω) i l| ≤ |b θ 0 i l| + |b θ (S s ω) i l - b θ 0 i l| := by
      simpa using abs_add_le (b θ 0 i l) (b θ (S s ω) i l - b θ 0 i l)
    have h2 : |b θ (S s ω) i l - b θ 0 i l| ≤ L_b * ∑ q : Fin d, M_S q ω := by
      refine (hb_lip (S s ω) 0 i l).trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun q _ ↦ ?_) hLb)
      simp only [Pi.zero_apply, sub_zero]
      exact le_csSup (isCompact_Icc.image (hcS q).abs).bddAbove
        ⟨s, ⟨zero_le, hs.2⟩, rfl⟩
    exact (h1.trans (add_le_add le_rfl h2)).trans (le_abs_self _)

end VectorStateMoments

/-! ### Moment and short-time increment theorems for first-order Jacobian sensitivities -/

section VectorFirstSensitivityMoments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- **$L^p$ running-supremum moment bound for the first-order Jacobian sensitivity matrix**
$J_{i,j}(t) = \partial (S_t)_i / \partial \theta_j$ (`SDE_analysis.tex:484`). -/
theorem vectorFirstSensitivitySDE_memLp_and_rpow_sSup_le [IsProbabilityMeasure P]
    {d m r : ℕ} {W : ℝ≥0 → Ω → Fin m → ℝ}
    (hW : ∀ l : Fin m, IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω l) P)
    (hc : ∀ l : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω l))
    {a' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin d → ℝ}
    {da : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin r → ℝ}
    {b' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin d → ℝ}
    {db : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin r → ℝ}
    {θ : Fin r → ℝ} {L_a L_b : ℝ} (hLa : 0 ≤ L_a) (hLb : 0 ≤ L_b)
    (ha'_bdd : ∀ x i q, |a' θ x i q| ≤ L_a) (hda_bdd : ∀ x i j, |da θ x i j| ≤ L_a)
    (hb'_bdd : ∀ x i l q, |b' θ x i l q| ≤ L_b) (hdb_bdd : ∀ x i l j, |db θ x i l j| ≤ L_b)
    (T : ℝ≥0) {p : ℝ} (hp : 2 ≤ p)
    {S : ℝ≥0 → Ω → Fin d → ℝ}
    {J₀ : Ω → Fin d → Fin r → ℝ}
    (hJ₀_lp : ∀ (i : Fin d) (j : Fin r), MemLp (fun ω ↦ J₀ ω i j) (ENNReal.ofReal p) P)
    {J : ℝ≥0 → Ω → Fin d → Fin r → ℝ}
    (hJ : IsVectorFirstSensitivitySDE hW a' da b' db θ S J₀ J) :
    (∀ (i : Fin d) (j : Fin r),
      MemLp (fun ω ↦ sSup ((fun t ↦ |J t ω i j|) '' Set.Icc 0 T)) (ENNReal.ofReal p) P) ∧
      ∃ c₁ : ℝ, 0 ≤ c₁ ∧
        ∑ x : Fin d × Fin r,
          ∫ ω, (sSup ((fun t ↦ |J t ω x.1 x.2|) '' Set.Icc 0 T)) ^ p ∂P ≤ c₁ := by
  have hJ_proc (x : Fin d × Fin r) :=
    (isVectorFirstSensitivitySDE_iff hW a' da b' db θ S J₀ J).mp hJ x.1 x.2
  let A₀ (x : Fin d × Fin r) (ω : Ω) : ℝ := L_a + L_a * ∑ q : Fin d, |J₀ ω q x.2|
  let B₀ (x : Fin d × Fin r) (_ : Fin m) (ω : Ω) : ℝ := L_b + L_b * ∑ q : Fin d, |J₀ ω q x.2|
  have hA₀_lp (x : Fin d × Fin r) : MemLp (A₀ x) (ENNReal.ofReal p) P :=
    (memLp_const L_a).add
      ((memLp_sum_finset Finset.univ fun q _ ↦ (hJ₀_lp q x.2).norm).const_mul L_a)
  have hB₀_lp (x : Fin d × Fin r) (l : Fin m) : MemLp (B₀ x l) (ENNReal.ofReal p) P :=
    (memLp_const L_b).add
      ((memLp_sum_finset Finset.univ fun q _ ↦ (hJ₀_lp q x.2).norm).const_mul L_b)
  have hμ_b (x : Fin d × Fin r) : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T,
      |da θ (S s ω) x.1 x.2 + ∑ q : Fin d, a' θ (S s ω) x.1 q * J s ω q x.2| ≤
        |A₀ x ω| + L_a * ∑ y : Fin d × Fin r,
          sSup ((fun u ↦ |J u ω y.1 y.2 - J 0 ω y.1 y.2|) '' Set.Icc 0 s) := by
    filter_upwards [ae_all_iff.mpr fun y : Fin d × Fin r ↦ (hJ_proc y).ae_continuous,
      ae_all_iff.mpr fun y : Fin d × Fin r ↦ (hJ_proc y).zero_ae_eq hc] with ω hcJ h0 s _
    have h1 := (abs_add_le (da θ (S s ω) x.1 x.2)
        (∑ q : Fin d, a' θ (S s ω) x.1 q * J s ω q x.2)).trans
      (add_le_add (hda_bdd (S s ω) x.1 x.2) (Finset.abs_sum_le_sum_abs _ Finset.univ))
    have h2 : (∑ q : Fin d, |a' θ (S s ω) x.1 q * J s ω q x.2|) ≤
        L_a * ∑ q : Fin d, (|J₀ ω q x.2| +
          sSup ((fun u ↦ |J u ω q x.2 - J 0 ω q x.2|) '' Set.Icc 0 s)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q _ ↦ ?_
      rw [abs_mul]
      refine mul_le_mul (ha'_bdd (S s ω) x.1 q) ?_ (abs_nonneg _) hLa
      calc |J s ω q x.2|
          ≤ |J 0 ω q x.2| + |J s ω q x.2 - J 0 ω q x.2| := by
            simpa using abs_add_le (J 0 ω q x.2) (J s ω q x.2 - J 0 ω q x.2)
        _ = |J₀ ω q x.2| + |J s ω q x.2 - J 0 ω q x.2| :=
            congr_arg (· + _) (congr_arg abs (h0 (q, x.2)))
        _ ≤ _ := add_le_add le_rfl
            (le_csSup (isCompact_Icc.image ((hcJ (q, x.2)).sub continuous_const).abs).bddAbove
              ⟨s, ⟨zero_le, le_rfl⟩, rfl⟩)
    rw [Finset.sum_add_distrib, mul_add] at h2
    have hslice := sum_slice_prod_le_vec
      (f := fun y : Fin d × Fin r ↦
        sSup ((fun u ↦ |J u ω y.1 y.2 - J 0 ω y.1 y.2|) '' Set.Icc 0 s))
      (fun y ↦ sSup_abs_Icc_nonneg_vec zero_le ((hcJ y).sub continuous_const)) x.2
    have hA_nn : 0 ≤ A₀ x ω :=
      add_nonneg hLa (mul_nonneg hLa (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    rw [abs_of_nonneg hA_nn]; dsimp [A₀]
    linarith [mul_le_mul_of_nonneg_left hslice hLa]
  have hσ_b (x : Fin d × Fin r) (l : Fin m) : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T,
      |db θ (S s ω) x.1 l x.2 + ∑ q : Fin d, b' θ (S s ω) x.1 l q * J s ω q x.2| ≤
        |B₀ x l ω| + L_b * ∑ y : Fin d × Fin r,
          sSup ((fun u ↦ |J u ω y.1 y.2 - J 0 ω y.1 y.2|) '' Set.Icc 0 s) := by
    filter_upwards [ae_all_iff.mpr fun y : Fin d × Fin r ↦ (hJ_proc y).ae_continuous,
      ae_all_iff.mpr fun y : Fin d × Fin r ↦ (hJ_proc y).zero_ae_eq hc] with ω hcJ h0 s _
    have h1 := (abs_add_le (db θ (S s ω) x.1 l x.2)
        (∑ q : Fin d, b' θ (S s ω) x.1 l q * J s ω q x.2)).trans
      (add_le_add (hdb_bdd (S s ω) x.1 l x.2) (Finset.abs_sum_le_sum_abs _ Finset.univ))
    have h2 : (∑ q : Fin d, |b' θ (S s ω) x.1 l q * J s ω q x.2|) ≤
        L_b * ∑ q : Fin d, (|J₀ ω q x.2| +
          sSup ((fun u ↦ |J u ω q x.2 - J 0 ω q x.2|) '' Set.Icc 0 s)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q _ ↦ ?_
      rw [abs_mul]
      refine mul_le_mul (hb'_bdd (S s ω) x.1 l q) ?_ (abs_nonneg _) hLb
      calc |J s ω q x.2|
          ≤ |J 0 ω q x.2| + |J s ω q x.2 - J 0 ω q x.2| := by
            simpa using abs_add_le (J 0 ω q x.2) (J s ω q x.2 - J 0 ω q x.2)
        _ = |J₀ ω q x.2| + |J s ω q x.2 - J 0 ω q x.2| :=
            congr_arg (· + _) (congr_arg abs (h0 (q, x.2)))
        _ ≤ _ := add_le_add le_rfl
            (le_csSup (isCompact_Icc.image ((hcJ (q, x.2)).sub continuous_const).abs).bddAbove
              ⟨s, ⟨zero_le, le_rfl⟩, rfl⟩)
    rw [Finset.sum_add_distrib, mul_add] at h2
    have hslice := sum_slice_prod_le_vec
      (f := fun y : Fin d × Fin r ↦
        sSup ((fun u ↦ |J u ω y.1 y.2 - J 0 ω y.1 y.2|) '' Set.Icc 0 s))
      (fun y ↦ sSup_abs_Icc_nonneg_vec zero_le ((hcJ y).sub continuous_const)) x.2
    have hB_nn : 0 ≤ B₀ x l ω :=
      add_nonneg hLb (mul_nonneg hLb (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    rw [abs_of_nonneg hB_nn]; dsimp [B₀]
    linarith [mul_le_mul_of_nonneg_left hslice hLb]
  obtain ⟨hmem, hex⟩ := localized_multiItoSystem_exists_sSup_le hW hc hJ_proc T hp
    (fun x ↦ hJ₀_lp x.1 x.2) hLa hLb hA₀_lp hB₀_lp hμ_b hσ_b
  exact ⟨fun i j ↦ hmem (i, j), hex⟩

/-- **$O((t - t_0)^{p/2})$ short-time increment bound for the Jacobian sensitivity matrix**
$J_{i,j}(t)$ (`SDE_analysis.tex:484`). -/
theorem vectorFirstSensitivitySDE_rpow_sSup_sub_le [IsProbabilityMeasure P]
    {d m r : ℕ} {W : ℝ≥0 → Ω → Fin m → ℝ}
    (hW : ∀ l : Fin m, IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω l) P)
    (hc : ∀ l : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω l))
    {a' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin d → ℝ}
    {da : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin r → ℝ}
    {b' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin d → ℝ}
    {db : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin r → ℝ}
    {θ : Fin r → ℝ} {L_a L_b : ℝ} (hLa : 0 ≤ L_a) (hLb : 0 ≤ L_b)
    (ha'_bdd : ∀ x i q, |a' θ x i q| ≤ L_a) (hda_bdd : ∀ x i j, |da θ x i j| ≤ L_a)
    (hb'_bdd : ∀ x i l q, |b' θ x i l q| ≤ L_b) (hdb_bdd : ∀ x i l j, |db θ x i l j| ≤ L_b)
    (T : ℝ≥0) {p : ℝ} (hp : 2 ≤ p)
    {S : ℝ≥0 → Ω → Fin d → ℝ}
    {J₀ : Ω → Fin d → Fin r → ℝ}
    (hJ₀_lp : ∀ (i : Fin d) (j : Fin r), MemLp (fun ω ↦ J₀ ω i j) (ENNReal.ofReal p) P)
    {J : ℝ≥0 → Ω → Fin d → Fin r → ℝ}
    (hJ : IsVectorFirstSensitivitySDE hW a' da b' db θ S J₀ J) :
    ∃ c₂ : ℝ, 0 ≤ c₂ ∧ ∀ t₀ t : ℝ≥0, t₀ ≤ t → t ≤ T →
      (∀ (i : Fin d) (j : Fin r),
        MemLp (fun ω ↦ sSup ((fun s ↦ |J s ω i j - J t₀ ω i j|) '' Set.Icc t₀ t))
          (ENNReal.ofReal p) P) ∧
      ∑ x : Fin d × Fin r,
        ∫ ω, (sSup ((fun s ↦ |J s ω x.1 x.2 - J t₀ ω x.1 x.2|) '' Set.Icc t₀ t)) ^ p ∂P ≤
          c₂ * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2) := by
  have hJ_proc (x : Fin d × Fin r) :=
    (isVectorFirstSensitivitySDE_iff hW a' da b' db θ S J₀ J).mp hJ x.1 x.2
  obtain ⟨hMJ_lp, _⟩ := vectorFirstSensitivitySDE_memLp_and_rpow_sSup_le hW hc hLa hLb
    ha'_bdd hda_bdd hb'_bdd hdb_bdd T hp hJ₀_lp hJ
  let M_J (q : Fin d) (j : Fin r) (ω : Ω) : ℝ := sSup ((fun u ↦ |J u ω q j|) '' Set.Icc 0 T)
  let A₀ (x : Fin d × Fin r) (ω : Ω) : ℝ := L_a + L_a * ∑ q : Fin d, M_J q x.2 ω
  let B₀ (x : Fin d × Fin r) (_ : Fin m) (ω : Ω) : ℝ := L_b + L_b * ∑ q : Fin d, M_J q x.2 ω
  have hA₀_lp (x : Fin d × Fin r) : MemLp (A₀ x) (ENNReal.ofReal p) P :=
    (memLp_const L_a).add
      ((memLp_sum_finset Finset.univ fun q _ ↦ hMJ_lp q x.2).const_mul L_a)
  have hB₀_lp (x : Fin d × Fin r) (l : Fin m) : MemLp (B₀ x l) (ENNReal.ofReal p) P :=
    (memLp_const L_b).add
      ((memLp_sum_finset Finset.univ fun q _ ↦ hMJ_lp q x.2).const_mul L_b)
  obtain ⟨c₂, hc₂_nn, hc₂_b⟩ := localized_multiItoSystem_exists_rpow_sSup_sub_le hW hc hJ_proc T hp
    hA₀_lp hB₀_lp
    (fun t₀ _ x ↦ by
      filter_upwards [ae_all_iff.mpr fun y : Fin d × Fin r ↦ (hJ_proc y).ae_continuous] with
        ω hcJ s hs
      rw [zero_mul, add_zero]
      have h1 := (abs_add_le (da θ (S s ω) x.1 x.2)
          (∑ q : Fin d, a' θ (S s ω) x.1 q * J s ω q x.2)).trans
        (add_le_add (hda_bdd (S s ω) x.1 x.2) (Finset.abs_sum_le_sum_abs _ Finset.univ))
      have h2 : (∑ q : Fin d, |a' θ (S s ω) x.1 q * J s ω q x.2|) ≤
          L_a * ∑ q : Fin d, M_J q x.2 ω := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun q _ ↦ ?_
        rw [abs_mul]
        exact mul_le_mul (ha'_bdd (S s ω) x.1 q)
          (le_csSup (isCompact_Icc.image (hcJ (q, x.2)).abs).bddAbove ⟨s, ⟨zero_le, hs.2⟩, rfl⟩)
          (abs_nonneg _) hLa
      exact (h1.trans (add_le_add le_rfl h2)).trans (le_abs_self _))
    (fun t₀ _ x l ↦ by
      filter_upwards [ae_all_iff.mpr fun y : Fin d × Fin r ↦ (hJ_proc y).ae_continuous] with
        ω hcJ s hs
      rw [zero_mul, add_zero]
      have h1 := (abs_add_le (db θ (S s ω) x.1 l x.2)
          (∑ q : Fin d, b' θ (S s ω) x.1 l q * J s ω q x.2)).trans
        (add_le_add (hdb_bdd (S s ω) x.1 l x.2) (Finset.abs_sum_le_sum_abs _ Finset.univ))
      have h2 : (∑ q : Fin d, |b' θ (S s ω) x.1 l q * J s ω q x.2|) ≤
          L_b * ∑ q : Fin d, M_J q x.2 ω := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun q _ ↦ ?_
        rw [abs_mul]
        exact mul_le_mul (hb'_bdd (S s ω) x.1 l q)
          (le_csSup (isCompact_Icc.image (hcJ (q, x.2)).abs).bddAbove ⟨s, ⟨zero_le, hs.2⟩, rfl⟩)
          (abs_nonneg _) hLb
      exact (h1.trans (add_le_add le_rfl h2)).trans (le_abs_self _))
  refine ⟨c₂, hc₂_nn, fun t₀ t ht₀t htT ↦ ?_⟩
  obtain ⟨hmem_t, hb_t⟩ := hc₂_b t₀ t ht₀t htT
  exact ⟨fun i j ↦ hmem_t (i, j), hb_t⟩

end VectorFirstSensitivityMoments

/-! ### Moment and short-time increment theorems for second-order Hessian sensitivities -/

section VectorSecondSensitivityMoments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

lemma abs_vectorSecondDrift_le {d r : ℕ}
    {a' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin d → ℝ}
    {a'' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ}
    {da' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin d → Fin r → ℝ}
    {dda : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin r → Fin r → ℝ}
    {θ : Fin r → ℝ} {L : ℝ} (_hL : 0 ≤ L)
    (ha' : ∀ x i q, |a' θ x i q| ≤ L)
    (ha'' : ∀ x i p' q, |a'' θ x i p' q| ≤ L)
    (hda' : ∀ x i q j, |da' θ x i q j| ≤ L)
    (hdda : ∀ x i j k, |dda θ x i j k| ≤ L)
    (S : Fin d → ℝ) (J : Fin d → Fin r → ℝ) (H : Fin d → Fin r → Fin r → ℝ)
    (i : Fin d) (j k : Fin r) :
    |vectorSecondSensitivityDrift a' a'' da' dda θ S J H i j k| ≤
      L + L * (∑ q : Fin d, |J q k|) + L * (∑ q : Fin d, |J q j|) +
        L * (∑ p' : Fin d, |J p' k|) * (∑ q : Fin d, |J q j|) +
        L * (∑ q : Fin d, |H q j k|) := by
  rw [vectorSecondSensitivityDrift_apply]
  have b1 : |dda θ S i j k| ≤ L := hdda S i j k
  have b2 : |∑ q : Fin d, da' θ S i q j * J q k| ≤ L * ∑ q : Fin d, |J q k| := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hda' S i q j) (abs_nonneg _)
  have b3 : |∑ q : Fin d, da' θ S i q k * J q j| ≤ L * ∑ q : Fin d, |J q j| := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hda' S i q k) (abs_nonneg _)
  have b4 : |∑ p' : Fin d, ∑ q : Fin d, a'' θ S i p' q * J p' k * J q j| ≤
      L * (∑ p' : Fin d, |J p' k|) * (∑ q : Fin d, |J q j|) := by
    have hrewrite : L * (∑ p' : Fin d, |J p' k|) * (∑ q : Fin d, |J q j|) =
        ∑ p' : Fin d, ∑ q : Fin d, L * |J p' k| * |J q j| := by
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_comm
    rw [hrewrite]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p' _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (ha'' S i p' q) (abs_nonneg _)) (abs_nonneg _)
  have b5 : |∑ q : Fin d, a' θ S i q * H q j k| ≤ L * ∑ q : Fin d, |H q j k| := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (ha' S i q) (abs_nonneg _)
  have a1 := abs_add_le
    (dda θ S i j k + (∑ q, da' θ S i q j * J q k) + (∑ q, da' θ S i q k * J q j) +
      ∑ p', ∑ q, a'' θ S i p' q * J p' k * J q j)
    (∑ q, a' θ S i q * H q j k)
  have a2 := abs_add_le
    (dda θ S i j k + (∑ q, da' θ S i q j * J q k) + (∑ q, da' θ S i q k * J q j))
    (∑ p', ∑ q, a'' θ S i p' q * J p' k * J q j)
  have a3 := abs_add_le (dda θ S i j k + ∑ q, da' θ S i q j * J q k)
    (∑ q, da' θ S i q k * J q j)
  have a4 := abs_add_le (dda θ S i j k) (∑ q, da' θ S i q j * J q k)
  linarith

/-- **$L^p$ running-supremum moment bound for the second-order Hessian sensitivity tensor**
$H_{i,j,k}(t) = \partial^2 (S_t)_i / (\partial \theta_j \partial \theta_k)$
(`SDE_analysis.tex:485`). -/
theorem vectorSecondSensitivitySDE_memLp_and_rpow_sSup_le [IsProbabilityMeasure P]
    {d m r : ℕ} {W : ℝ≥0 → Ω → Fin m → ℝ}
    (hW : ∀ l : Fin m, IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω l) P)
    (hc : ∀ l : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω l))
    {a' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin d → ℝ}
    {a'' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ}
    {da' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin d → Fin r → ℝ}
    {dda : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin r → Fin r → ℝ}
    {b' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin d → ℝ}
    {b'' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin d → Fin d → ℝ}
    {db' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin d → Fin r → ℝ}
    {ddb : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin r → Fin r → ℝ}
    {θ : Fin r → ℝ} {L_a L_b : ℝ} (hLa : 0 ≤ L_a) (hLb : 0 ≤ L_b)
    (ha'_bdd : ∀ x i q, |a' θ x i q| ≤ L_a)
    (ha''_bdd : ∀ x i p' q, |a'' θ x i p' q| ≤ L_a)
    (hda'_bdd : ∀ x i q j, |da' θ x i q j| ≤ L_a)
    (hdda_bdd : ∀ x i j k, |dda θ x i j k| ≤ L_a)
    (hb'_bdd : ∀ x i l q, |b' θ x i l q| ≤ L_b)
    (hb''_bdd : ∀ x i l p' q, |b'' θ x i l p' q| ≤ L_b)
    (hdb'_bdd : ∀ x i l q j, |db' θ x i l q j| ≤ L_b)
    (hddb_bdd : ∀ x i l j k, |ddb θ x i l j k| ≤ L_b)
    (T : ℝ≥0) {p : ℝ} (hp : 2 ≤ p)
    {S : ℝ≥0 → Ω → Fin d → ℝ}
    {J : ℝ≥0 → Ω → Fin d → Fin r → ℝ}
    (hJ_cont : ∀ (i : Fin d) (j : Fin r), ∀ᵐ ω ∂P, Continuous (fun t ↦ J t ω i j))
    (hMJ_lp2 : ∀ (i : Fin d) (j : Fin r),
      MemLp (fun ω ↦ sSup ((fun t ↦ |J t ω i j|) '' Set.Icc 0 T)) (ENNReal.ofReal (2 * p)) P)
    {H₀ : Ω → Fin d → Fin r → Fin r → ℝ}
    (hH₀_lp : ∀ (i : Fin d) (j k : Fin r), MemLp (fun ω ↦ H₀ ω i j k) (ENNReal.ofReal p) P)
    {H : ℝ≥0 → Ω → Fin d → Fin r → Fin r → ℝ}
    (hH : IsVectorSecondSensitivitySDE hW a' a'' da' dda b' b'' db' ddb θ S J H₀ H) :
    (∀ (i : Fin d) (j k : Fin r),
      MemLp (fun ω ↦ sSup ((fun t ↦ |H t ω i j k|) '' Set.Icc 0 T)) (ENNReal.ofReal p) P) ∧
      ∃ c₁ : ℝ, 0 ≤ c₁ ∧
        ∑ x : Fin d × Fin r × Fin r,
          ∫ ω, (sSup ((fun t ↦ |H t ω x.1 x.2.1 x.2.2|) '' Set.Icc 0 T)) ^ p ∂P ≤ c₁ := by
  have hp0 : 0 < p := zero_lt_two.trans_le hp
  have hp_le_2p : ENNReal.ofReal p ≤ ENNReal.ofReal (2 * p) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  have hH_proc (x : Fin d × Fin r × Fin r) :=
    (isVectorSecondSensitivitySDE_iff hW a' a'' da' dda b' b'' db' ddb θ S J H₀ H).mp hH
      x.1 x.2.1 x.2.2
  let M_J (q : Fin d) (j : Fin r) (ω : Ω) : ℝ := sSup ((fun u ↦ |J u ω q j|) '' Set.Icc 0 T)
  let SJ (j : Fin r) (ω : Ω) : ℝ := ∑ q : Fin d, M_J q j ω
  have hSJ_lp2 (j : Fin r) : MemLp (SJ j) (ENNReal.ofReal (2 * p)) P :=
    memLp_sum_finset Finset.univ fun q _ ↦ hMJ_lp2 q j
  have hSJ_lp (j : Fin r) : MemLp (SJ j) (ENNReal.ofReal p) P :=
    (hSJ_lp2 j).mono_exponent hp_le_2p
  have hSJ_prod_lp (j k : Fin r) : MemLp (fun ω ↦ SJ k ω * SJ j ω) (ENNReal.ofReal p) P :=
    (memLp_mul_of_memLp_two_mul_vec hp0 (hSJ_lp2 k) (hSJ_lp2 j)).1
  let F_env (L : ℝ) (x : Fin d × Fin r × Fin r) (ω : Ω) : ℝ :=
    L + L * SJ x.2.2 ω + L * SJ x.2.1 ω + L * (SJ x.2.2 ω * SJ x.2.1 ω) +
      L * ∑ q : Fin d, |H₀ ω q x.2.1 x.2.2|
  have hF_lp (L : ℝ) (x : Fin d × Fin r × Fin r) :
      MemLp (F_env L x) (ENNReal.ofReal p) P :=
    ((((memLp_const L).add ((hSJ_lp x.2.2).const_mul L)).add
      ((hSJ_lp x.2.1).const_mul L)).add ((hSJ_prod_lp x.2.1 x.2.2).const_mul L)).add
      ((memLp_sum_finset Finset.univ fun q _ ↦
        (hH₀_lp q x.2.1 x.2.2).norm).const_mul L)
  let A₀ (x : Fin d × Fin r × Fin r) : Ω → ℝ := F_env L_a x
  let B₀ (x : Fin d × Fin r × Fin r) (_ : Fin m) : Ω → ℝ := F_env L_b x
  have hμ_b (x : Fin d × Fin r × Fin r) : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T,
      |vectorSecondSensitivityDrift a' a'' da' dda θ (S s ω) (J s ω) (H s ω) x.1 x.2.1 x.2.2| ≤
        |A₀ x ω| + L_a * ∑ y : Fin d × Fin r × Fin r,
          sSup ((fun u ↦ |H u ω y.1 y.2.1 y.2.2 - H 0 ω y.1 y.2.1 y.2.2|) '' Set.Icc 0 s) := by
    filter_upwards [ae_all_iff.mpr fun q : Fin d ↦ ae_all_iff.mpr fun j : Fin r ↦ hJ_cont q j,
      ae_all_iff.mpr fun y : Fin d × Fin r × Fin r ↦ (hH_proc y).ae_continuous,
      ae_all_iff.mpr fun y : Fin d × Fin r × Fin r ↦ (hH_proc y).zero_ae_eq hc] with
      ω hcJ hcH h0 s hs
    have hd := abs_vectorSecondDrift_le hLa ha'_bdd ha''_bdd hda'_bdd hdda_bdd
      (S s ω) (J s ω) (H s ω) x.1 x.2.1 x.2.2
    have hJs_le (j : Fin r) : (∑ q : Fin d, |J s ω q j|) ≤ SJ j ω :=
      Finset.sum_le_sum fun q _ ↦
        le_csSup (isCompact_Icc.image (hcJ q j).abs).bddAbove ⟨s, ⟨zero_le, hs.2⟩, rfl⟩
    have hSJ_nn (j : Fin r) : 0 ≤ SJ j ω :=
      Finset.sum_nonneg fun q _ ↦ sSup_abs_Icc_nonneg_vec zero_le (hcJ q j)
    have hHs_le : (∑ q : Fin d, |H s ω q x.2.1 x.2.2|) ≤
        (∑ q : Fin d, |H₀ ω q x.2.1 x.2.2|) +
        ∑ y : Fin d × Fin r × Fin r,
          sSup ((fun u ↦ |H u ω y.1 y.2.1 y.2.2 - H 0 ω y.1 y.2.1 y.2.2|) '' Set.Icc 0 s) := by
      have h1 : (∑ q : Fin d, |H s ω q x.2.1 x.2.2|) ≤
          (∑ q : Fin d, |H₀ ω q x.2.1 x.2.2|) +
          ∑ q : Fin d, sSup ((fun u ↦ |H u ω q x.2.1 x.2.2 - H 0 ω q x.2.1 x.2.2|) ''
            Set.Icc 0 s) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun q _ ↦ ?_
        calc |H s ω q x.2.1 x.2.2|
            ≤ |H 0 ω q x.2.1 x.2.2| + |H s ω q x.2.1 x.2.2 - H 0 ω q x.2.1 x.2.2| := by
              simpa using abs_add_le (H 0 ω q x.2.1 x.2.2)
                (H s ω q x.2.1 x.2.2 - H 0 ω q x.2.1 x.2.2)
          _ = |H₀ ω q x.2.1 x.2.2| + |H s ω q x.2.1 x.2.2 - H 0 ω q x.2.1 x.2.2| :=
              congr_arg (· + _) (congr_arg abs (h0 (q, x.2.1, x.2.2)))
          _ ≤ _ := add_le_add le_rfl
              (le_csSup (isCompact_Icc.image
                ((hcH (q, x.2.1, x.2.2)).sub continuous_const).abs).bddAbove
                ⟨s, ⟨zero_le, le_rfl⟩, rfl⟩)
      exact h1.trans (add_le_add le_rfl (sum_slice_triple_le_vec
        (f := fun y : Fin d × Fin r × Fin r ↦
          sSup ((fun u ↦ |H u ω y.1 y.2.1 y.2.2 - H 0 ω y.1 y.2.1 y.2.2|) '' Set.Icc 0 s))
        (fun y ↦ sSup_abs_Icc_nonneg_vec zero_le ((hcH y).sub continuous_const))
        x.2.1 x.2.2))
    have hprod_J : (∑ p' : Fin d, |J s ω p' x.2.2|) * (∑ q : Fin d, |J s ω q x.2.1|) ≤
        SJ x.2.2 ω * SJ x.2.1 ω :=
      mul_le_mul (hJs_le x.2.2) (hJs_le x.2.1)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (hSJ_nn x.2.2)
    have hA_nn : 0 ≤ A₀ x ω := by
      dsimp [A₀, F_env]
      have := hSJ_nn x.2.1; have := hSJ_nn x.2.2
      have : 0 ≤ ∑ q : Fin d, |H₀ ω q x.2.1 x.2.2| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      positivity
    rw [abs_of_nonneg hA_nn]; dsimp only [A₀, F_env]
    rw [mul_assoc L_a (∑ p', _) (∑ q, _)] at hd
    have hHm := mul_le_mul_of_nonneg_left hHs_le hLa
    rw [mul_add] at hHm
    linarith [mul_le_mul_of_nonneg_left (hJs_le x.2.2) hLa,
      mul_le_mul_of_nonneg_left (hJs_le x.2.1) hLa,
      mul_le_mul_of_nonneg_left hprod_J hLa, hHm]
  have hσ_b (x : Fin d × Fin r × Fin r) (l : Fin m) : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T,
      |vectorSecondSensitivityDiff b' b'' db' ddb θ (S s ω) (J s ω) (H s ω) x.1 l x.2.1 x.2.2| ≤
        |B₀ x l ω| + L_b * ∑ y : Fin d × Fin r × Fin r,
          sSup ((fun u ↦ |H u ω y.1 y.2.1 y.2.2 - H 0 ω y.1 y.2.1 y.2.2|) '' Set.Icc 0 s) := by
    filter_upwards [ae_all_iff.mpr fun q : Fin d ↦ ae_all_iff.mpr fun j : Fin r ↦ hJ_cont q j,
      ae_all_iff.mpr fun y : Fin d × Fin r × Fin r ↦ (hH_proc y).ae_continuous,
      ae_all_iff.mpr fun y : Fin d × Fin r × Fin r ↦ (hH_proc y).zero_ae_eq hc] with
      ω hcJ hcH h0 s hs
    have hd := abs_vectorSecondDrift_le (a' := fun θ' y i q ↦ b' θ' y i l q)
      (a'' := fun θ' y i p' q ↦ b'' θ' y i l p' q)
      (da' := fun θ' y i q j ↦ db' θ' y i l q j)
      (dda := fun θ' y i j k ↦ ddb θ' y i l j k)
      hLb (fun y i q ↦ hb'_bdd y i l q) (fun y i p' q ↦ hb''_bdd y i l p' q)
      (fun y i q j ↦ hdb'_bdd y i l q j) (fun y i j k ↦ hddb_bdd y i l j k)
      (S s ω) (J s ω) (H s ω) x.1 x.2.1 x.2.2
    simp only [vectorSecondSensitivityDrift_apply, ← vectorSecondSensitivityDiff_apply] at hd
    have hJs_le (j : Fin r) : (∑ q : Fin d, |J s ω q j|) ≤ SJ j ω :=
      Finset.sum_le_sum fun q _ ↦
        le_csSup (isCompact_Icc.image (hcJ q j).abs).bddAbove ⟨s, ⟨zero_le, hs.2⟩, rfl⟩
    have hSJ_nn (j : Fin r) : 0 ≤ SJ j ω :=
      Finset.sum_nonneg fun q _ ↦ sSup_abs_Icc_nonneg_vec zero_le (hcJ q j)
    have hHs_le : (∑ q : Fin d, |H s ω q x.2.1 x.2.2|) ≤
        (∑ q : Fin d, |H₀ ω q x.2.1 x.2.2|) +
        ∑ y : Fin d × Fin r × Fin r,
          sSup ((fun u ↦ |H u ω y.1 y.2.1 y.2.2 - H 0 ω y.1 y.2.1 y.2.2|) '' Set.Icc 0 s) := by
      have h1 : (∑ q : Fin d, |H s ω q x.2.1 x.2.2|) ≤
          (∑ q : Fin d, |H₀ ω q x.2.1 x.2.2|) +
          ∑ q : Fin d, sSup ((fun u ↦ |H u ω q x.2.1 x.2.2 - H 0 ω q x.2.1 x.2.2|) ''
            Set.Icc 0 s) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun q _ ↦ ?_
        calc |H s ω q x.2.1 x.2.2|
            ≤ |H 0 ω q x.2.1 x.2.2| + |H s ω q x.2.1 x.2.2 - H 0 ω q x.2.1 x.2.2| := by
              simpa using abs_add_le (H 0 ω q x.2.1 x.2.2)
                (H s ω q x.2.1 x.2.2 - H 0 ω q x.2.1 x.2.2)
          _ = |H₀ ω q x.2.1 x.2.2| + |H s ω q x.2.1 x.2.2 - H 0 ω q x.2.1 x.2.2| :=
              congr_arg (· + _) (congr_arg abs (h0 (q, x.2.1, x.2.2)))
          _ ≤ _ := add_le_add le_rfl
              (le_csSup (isCompact_Icc.image
                ((hcH (q, x.2.1, x.2.2)).sub continuous_const).abs).bddAbove
                ⟨s, ⟨zero_le, le_rfl⟩, rfl⟩)
      exact h1.trans (add_le_add le_rfl (sum_slice_triple_le_vec
        (f := fun y : Fin d × Fin r × Fin r ↦
          sSup ((fun u ↦ |H u ω y.1 y.2.1 y.2.2 - H 0 ω y.1 y.2.1 y.2.2|) '' Set.Icc 0 s))
        (fun y ↦ sSup_abs_Icc_nonneg_vec zero_le ((hcH y).sub continuous_const))
        x.2.1 x.2.2))
    have hprod_J : (∑ p' : Fin d, |J s ω p' x.2.2|) * (∑ q : Fin d, |J s ω q x.2.1|) ≤
        SJ x.2.2 ω * SJ x.2.1 ω :=
      mul_le_mul (hJs_le x.2.2) (hJs_le x.2.1)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (hSJ_nn x.2.2)
    have hB_nn : 0 ≤ B₀ x l ω := by
      dsimp [B₀, F_env]
      have := hSJ_nn x.2.1; have := hSJ_nn x.2.2
      have : 0 ≤ ∑ q : Fin d, |H₀ ω q x.2.1 x.2.2| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      positivity
    rw [abs_of_nonneg hB_nn]; dsimp only [B₀, F_env]
    rw [mul_assoc L_b (∑ p', _) (∑ q, _)] at hd
    have hHm := mul_le_mul_of_nonneg_left hHs_le hLb
    rw [mul_add] at hHm
    linarith [mul_le_mul_of_nonneg_left (hJs_le x.2.2) hLb,
      mul_le_mul_of_nonneg_left (hJs_le x.2.1) hLb,
      mul_le_mul_of_nonneg_left hprod_J hLb, hHm]
  obtain ⟨hmem, hex⟩ := localized_multiItoSystem_exists_sSup_le hW hc hH_proc T hp
    (fun x ↦ hH₀_lp x.1 x.2.1 x.2.2) hLa hLb
    (fun x ↦ hF_lp L_a x) (fun x _ ↦ hF_lp L_b x) hμ_b hσ_b
  exact ⟨fun i j k ↦ hmem (i, j, k), hex⟩

/-- **$O((t - t_0)^{p/2})$ short-time increment bound for the Hessian sensitivity tensor**
$H_{i,j,k}(t)$ (`SDE_analysis.tex:485`). -/
theorem vectorSecondSensitivitySDE_rpow_sSup_sub_le [IsProbabilityMeasure P]
    {d m r : ℕ} {W : ℝ≥0 → Ω → Fin m → ℝ}
    (hW : ∀ l : Fin m, IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω l) P)
    (hc : ∀ l : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω l))
    {a' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin d → ℝ}
    {a'' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ}
    {da' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin d → Fin r → ℝ}
    {dda : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin r → Fin r → ℝ}
    {b' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin d → ℝ}
    {b'' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin d → Fin d → ℝ}
    {db' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin d → Fin r → ℝ}
    {ddb : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin r → Fin r → ℝ}
    {θ : Fin r → ℝ} {L_a L_b : ℝ} (hLa : 0 ≤ L_a) (hLb : 0 ≤ L_b)
    (ha'_bdd : ∀ x i q, |a' θ x i q| ≤ L_a)
    (ha''_bdd : ∀ x i p' q, |a'' θ x i p' q| ≤ L_a)
    (hda'_bdd : ∀ x i q j, |da' θ x i q j| ≤ L_a)
    (hdda_bdd : ∀ x i j k, |dda θ x i j k| ≤ L_a)
    (hb'_bdd : ∀ x i l q, |b' θ x i l q| ≤ L_b)
    (hb''_bdd : ∀ x i l p' q, |b'' θ x i l p' q| ≤ L_b)
    (hdb'_bdd : ∀ x i l q j, |db' θ x i l q j| ≤ L_b)
    (hddb_bdd : ∀ x i l j k, |ddb θ x i l j k| ≤ L_b)
    (T : ℝ≥0) {p : ℝ} (hp : 2 ≤ p)
    {S : ℝ≥0 → Ω → Fin d → ℝ}
    {J : ℝ≥0 → Ω → Fin d → Fin r → ℝ}
    (hJ_cont : ∀ (i : Fin d) (j : Fin r), ∀ᵐ ω ∂P, Continuous (fun t ↦ J t ω i j))
    (hMJ_lp2 : ∀ (i : Fin d) (j : Fin r),
      MemLp (fun ω ↦ sSup ((fun t ↦ |J t ω i j|) '' Set.Icc 0 T)) (ENNReal.ofReal (2 * p)) P)
    {H₀ : Ω → Fin d → Fin r → Fin r → ℝ}
    (hH₀_lp : ∀ (i : Fin d) (j k : Fin r), MemLp (fun ω ↦ H₀ ω i j k) (ENNReal.ofReal p) P)
    {H : ℝ≥0 → Ω → Fin d → Fin r → Fin r → ℝ}
    (hH : IsVectorSecondSensitivitySDE hW a' a'' da' dda b' b'' db' ddb θ S J H₀ H) :
    ∃ c₂ : ℝ, 0 ≤ c₂ ∧ ∀ t₀ t : ℝ≥0, t₀ ≤ t → t ≤ T →
      (∀ (i : Fin d) (j k : Fin r),
        MemLp (fun ω ↦ sSup ((fun s ↦ |H s ω i j k - H t₀ ω i j k|) '' Set.Icc t₀ t))
          (ENNReal.ofReal p) P) ∧
      ∑ x : Fin d × Fin r × Fin r,
        ∫ ω, (sSup ((fun s ↦ |H s ω x.1 x.2.1 x.2.2 - H t₀ ω x.1 x.2.1 x.2.2|) ''
          Set.Icc t₀ t)) ^ p ∂P ≤ c₂ * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2) := by
  have hp0 : 0 < p := zero_lt_two.trans_le hp
  have hp_le_2p : ENNReal.ofReal p ≤ ENNReal.ofReal (2 * p) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  have hH_proc (x : Fin d × Fin r × Fin r) :=
    (isVectorSecondSensitivitySDE_iff hW a' a'' da' dda b' b'' db' ddb θ S J H₀ H).mp hH
      x.1 x.2.1 x.2.2
  obtain ⟨hMH_lp, _⟩ := vectorSecondSensitivitySDE_memLp_and_rpow_sSup_le hW hc hLa hLb
    ha'_bdd ha''_bdd hda'_bdd hdda_bdd hb'_bdd hb''_bdd hdb'_bdd hddb_bdd T hp
    hJ_cont hMJ_lp2 hH₀_lp hH
  let SJ (j : Fin r) (ω : Ω) : ℝ :=
    ∑ q : Fin d, sSup ((fun u ↦ |J u ω q j|) '' Set.Icc 0 T)
  let SH (j k : Fin r) (ω : Ω) : ℝ :=
    ∑ q : Fin d, sSup ((fun u ↦ |H u ω q j k|) '' Set.Icc 0 T)
  have hSJ_lp2 (j : Fin r) : MemLp (SJ j) (ENNReal.ofReal (2 * p)) P :=
    memLp_sum_finset Finset.univ fun q _ ↦ hMJ_lp2 q j
  have hSJ_lp (j : Fin r) : MemLp (SJ j) (ENNReal.ofReal p) P :=
    (hSJ_lp2 j).mono_exponent hp_le_2p
  have hSJ_prod (j k : Fin r) : MemLp (fun ω ↦ SJ k ω * SJ j ω) (ENNReal.ofReal p) P :=
    (memLp_mul_of_memLp_two_mul_vec hp0 (hSJ_lp2 k) (hSJ_lp2 j)).1
  have hSH_lp (j k : Fin r) : MemLp (SH j k) (ENNReal.ofReal p) P :=
    memLp_sum_finset Finset.univ fun q _ ↦ hMH_lp q j k
  let F_env (L : ℝ) (x : Fin d × Fin r × Fin r) (ω : Ω) : ℝ :=
    L + L * SJ x.2.2 ω + L * SJ x.2.1 ω + L * (SJ x.2.2 ω * SJ x.2.1 ω) +
      L * SH x.2.1 x.2.2 ω
  have hF_lp (L : ℝ) (x : Fin d × Fin r × Fin r) :
      MemLp (F_env L x) (ENNReal.ofReal p) P :=
    ((((memLp_const L).add ((hSJ_lp x.2.2).const_mul L)).add
      ((hSJ_lp x.2.1).const_mul L)).add ((hSJ_prod x.2.1 x.2.2).const_mul L)).add
      ((hSH_lp x.2.1 x.2.2).const_mul L)
  let A₀ (x : Fin d × Fin r × Fin r) : Ω → ℝ := F_env L_a x
  let B₀ (x : Fin d × Fin r × Fin r) (_ : Fin m) : Ω → ℝ := F_env L_b x
  obtain ⟨c₂, hc₂_nn, hc₂_b⟩ := localized_multiItoSystem_exists_rpow_sSup_sub_le hW hc hH_proc T hp
    (fun x ↦ hF_lp L_a x) (fun x _ ↦ hF_lp L_b x)
    (fun t₀ _ x ↦ by
      filter_upwards [ae_all_iff.mpr fun q : Fin d ↦ ae_all_iff.mpr fun j : Fin r ↦ hJ_cont q j,
        ae_all_iff.mpr fun y : Fin d × Fin r × Fin r ↦ (hH_proc y).ae_continuous] with
        ω hcJ hcH s hs
      rw [zero_mul, add_zero]
      have hd := abs_vectorSecondDrift_le hLa ha'_bdd ha''_bdd hda'_bdd hdda_bdd
        (S s ω) (J s ω) (H s ω) x.1 x.2.1 x.2.2
      have hJs (j : Fin r) : (∑ q : Fin d, |J s ω q j|) ≤ SJ j ω :=
        Finset.sum_le_sum fun q _ ↦
          le_csSup (isCompact_Icc.image (hcJ q j).abs).bddAbove ⟨s, ⟨zero_le, hs.2⟩, rfl⟩
      have hSJ_nn (j : Fin r) : 0 ≤ SJ j ω :=
        Finset.sum_nonneg fun q _ ↦ sSup_abs_Icc_nonneg_vec zero_le (hcJ q j)
      have hHs : (∑ q : Fin d, |H s ω q x.2.1 x.2.2|) ≤ SH x.2.1 x.2.2 ω :=
        Finset.sum_le_sum fun q _ ↦
          le_csSup (isCompact_Icc.image (hcH (q, x.2.1, x.2.2)).abs).bddAbove
            ⟨s, ⟨zero_le, hs.2⟩, rfl⟩
      have hpJ := mul_le_mul (hJs x.2.2) (hJs x.2.1)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (hSJ_nn x.2.2)
      refine (hd.trans ?_).trans (le_abs_self _)
      dsimp [A₀, F_env]
      have := mul_le_mul_of_nonneg_left (hJs x.2.2) hLa
      have := mul_le_mul_of_nonneg_left (hJs x.2.1) hLa
      rw [mul_assoc L_a (∑ p', _) (∑ q, _)] at hd
      have := mul_le_mul_of_nonneg_left hpJ hLa
      have := mul_le_mul_of_nonneg_left hHs hLa
      linarith)
    (fun t₀ _ x l ↦ by
      filter_upwards [ae_all_iff.mpr fun q : Fin d ↦ ae_all_iff.mpr fun j : Fin r ↦ hJ_cont q j,
        ae_all_iff.mpr fun y : Fin d × Fin r × Fin r ↦ (hH_proc y).ae_continuous] with
        ω hcJ hcH s hs
      rw [zero_mul, add_zero]
      have hd := abs_vectorSecondDrift_le (a' := fun θ' y i q ↦ b' θ' y i l q)
        (a'' := fun θ' y i p' q ↦ b'' θ' y i l p' q)
        (da' := fun θ' y i q j ↦ db' θ' y i l q j)
        (dda := fun θ' y i j k ↦ ddb θ' y i l j k)
        hLb (fun y i q ↦ hb'_bdd y i l q) (fun y i p' q ↦ hb''_bdd y i l p' q)
        (fun y i q j ↦ hdb'_bdd y i l q j) (fun y i j k ↦ hddb_bdd y i l j k)
        (S s ω) (J s ω) (H s ω) x.1 x.2.1 x.2.2
      simp only [vectorSecondSensitivityDrift_apply, ← vectorSecondSensitivityDiff_apply] at hd
      have hJs (j : Fin r) : (∑ q : Fin d, |J s ω q j|) ≤ SJ j ω :=
        Finset.sum_le_sum fun q _ ↦
          le_csSup (isCompact_Icc.image (hcJ q j).abs).bddAbove ⟨s, ⟨zero_le, hs.2⟩, rfl⟩
      have hSJ_nn (j : Fin r) : 0 ≤ SJ j ω :=
        Finset.sum_nonneg fun q _ ↦ sSup_abs_Icc_nonneg_vec zero_le (hcJ q j)
      have hHs : (∑ q : Fin d, |H s ω q x.2.1 x.2.2|) ≤ SH x.2.1 x.2.2 ω :=
        Finset.sum_le_sum fun q _ ↦
          le_csSup (isCompact_Icc.image (hcH (q, x.2.1, x.2.2)).abs).bddAbove
            ⟨s, ⟨zero_le, hs.2⟩, rfl⟩
      have hpJ := mul_le_mul (hJs x.2.2) (hJs x.2.1)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (hSJ_nn x.2.2)
      refine (hd.trans ?_).trans (le_abs_self _)
      dsimp [B₀, F_env]
      have := mul_le_mul_of_nonneg_left (hJs x.2.2) hLb
      have := mul_le_mul_of_nonneg_left (hJs x.2.1) hLb
      rw [mul_assoc L_b (∑ p', _) (∑ q, _)] at hd
      have := mul_le_mul_of_nonneg_left hpJ hLb
      have := mul_le_mul_of_nonneg_left hHs hLb
      linarith)
  refine ⟨c₂, hc₂_nn, fun t₀ t ht₀t htT ↦ ?_⟩
  obtain ⟨hmem_t, hb_t⟩ := hc₂_b t₀ t ht₀t htT
  exact ⟨fun i j k ↦ hmem_t (i, j, k), hb_t⟩

end VectorSecondSensitivityMoments

end Papers.arxiv_2411_15930

end
end
