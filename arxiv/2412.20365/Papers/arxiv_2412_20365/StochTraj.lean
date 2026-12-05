module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyriakos Lotidis, Angeliki Giannou,
   Panayotis Mertikopoulos, Nicholas Bambos, "Accelerated regularized learning in finite
   N-person games", arXiv:2412.20365 (v1), https://arxiv.org/abs/2412.20365. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20365.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Stochastic Trajectory Spaces and Finite-Sum Comparison Bounds for `(FTXL)`

This module constructs canonical probability spaces and trajectory processes for both
realization-based and bandit-feedback discrete-time `(FTXL)` via the Ionescu–Tulcea kernel
construction (`ProbabilityTheory.Kernel.traj`), and provides elementary integral-comparison
bounds for finite power sums:

- `trajMeasSpace`, `trajFiltration`, `trajAction`: product measurable space on
  `ℕ → ∀ i, A i` with discrete coordinate σ-algebras and canonical filtration `Filtration.piLE`.
- `realizationY`, `realizationP`, `realizationX`, `realizationTrajMeasure`,
  `isRealizationFtxl_traj`, `exists_realizationFtxl_traj`: explicit trajectory realization and
  existence theorem for `IsRealizationFtxl`.
- `banditY`, `banditP`, `banditX`, `banditTrajMeasure`, `isBanditFtxl_traj`,
  `exists_banditFtxl_traj`: explicit trajectory realization and existence theorem for
  `IsBanditFtxl`.
- `sum_Ico_rpow_le_div`, `sum_Icc_rpow_neg_le`: elementary mean-value comparison bounds for
  finite power sums used in the stochastic convergence rates.
-/

namespace Papers.arxiv_2412_20365

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

public section

/-! ## Canonical Trajectory Space and General FTXL State Recursion -/

section TrajectorySpace

/-- Product measurable space on action-profile trajectories `ℕ → ∀ i, A i` with discrete
measurable space `⊤` on each coordinate. -/
@[instance_reducible]
def trajMeasSpace {ι : Type*} (A : ι → Type*) : MeasurableSpace (ℕ → ∀ i, A i) :=
  @MeasurableSpace.pi ℕ (fun _ ↦ ∀ i, A i) (fun _ ↦ ⊤)

/-- Canonical filtration `Filtration.piLE` on `ℕ → ∀ i, A i` with discrete coordinates. -/
def trajFiltration {ι : Type*} (A : ι → Type*) : Filtration ℕ (trajMeasSpace A) :=
  @Filtration.piLE ℕ _ (fun _ ↦ ∀ i, A i) (fun _ ↦ ⊤)

/-- Realized action profile at 1-based step `n ≥ 1`, aligned to coordinate `n + 1` so that
step-`n` scores are `trajFiltration A n`-measurable and `trajAction n` is
`trajFiltration A (n + 1)`-measurable. -/
def trajAction {ι : Type*} {A : ι → Type*} (n : ℕ) (ω : ℕ → ∀ i, A i) : ∀ i, A i :=
  ω (n + 1)

/-- Pointwise evaluation formula for `trajAction`. -/
@[simp, grind =]
theorem trajAction_apply {ι : Type*} {A : ι → Type*} (n : ℕ) (ω : ℕ → ∀ i, A i) :
    trajAction n ω = ω (n + 1) :=
  by rfl

/-- General deterministic 1-based `(FTXL)` score/momentum recursion driven by a feedback map
`sigFn` evaluated along `trajAction`. -/
noncomputable def ftxlStateRec {ι : Type*} {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (K : ι → DecomposableKernel) (γ : ℝ) (y₀ : ∀ i, A i → ℝ)
    (sigFn : ℕ → (∀ i, Convexity.StdSimplex ℝ (A i)) → (∀ i, A i) → ∀ i, A i → ℝ) :
    ℕ → (ℕ → ∀ i, A i) → (∀ i, A i → ℝ) × (∀ i, A i → ℝ)
  | 0, _ => (y₀, 0)
  | 1, _ => (y₀, 0)
  | n + 2, ω =>
      let st := ftxlStateRec K γ y₀ sigFn (n + 1) ω
      let xn := mirrorProfile K st.1
      let pn1 := st.2 + γ • sigFn (n + 1) xn (ω (n + 2))
      (st.1 + γ • pn1, pn1)

private lemma ftxlStateRec_succ {ι : Type*} {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (K : ι → DecomposableKernel) (γ : ℝ) (y₀ : ∀ i, A i → ℝ)
    (sigFn : ℕ → (∀ i, Convexity.StdSimplex ℝ (A i)) → (∀ i, A i) → ∀ i, A i → ℝ)
    {n : ℕ} (hn : 1 ≤ n) (ω : ℕ → ∀ i, A i) :
    ftxlStateRec K γ y₀ sigFn (n + 1) ω =
      let st := ftxlStateRec K γ y₀ sigFn n ω
      let pn1 := st.2 + γ • sigFn n (mirrorProfile K st.1) (ω (n + 1))
      (st.1 + γ • pn1, pn1) := by
  cases n with
  | zero => exact absurd hn (by decide)
  | succ k => rfl

private lemma ftxlStateRec_eq_of_eqOn_Iic {ι : Type*} {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (K : ι → DecomposableKernel) (γ : ℝ) (y₀ : ∀ i, A i → ℝ)
    (sigFn : ℕ → (∀ i, Convexity.StdSimplex ℝ (A i)) → (∀ i, A i) → ∀ i, A i → ℝ) :
    ∀ m {ω₁ ω₂ : ℕ → ∀ i, A i}, (∀ k ≤ m, ω₁ k = ω₂ k) →
      ftxlStateRec K γ y₀ sigFn m ω₁ = ftxlStateRec K γ y₀ sigFn m ω₂
  | 0, _, _, _ => rfl
  | 1, _, _, _ => rfl
  | n + 2, ω₁, ω₂, h => by
      have ih := ftxlStateRec_eq_of_eqOn_Iic K γ y₀ sigFn (n + 1)
        (fun k hk ↦ h k (hk.trans (Nat.le_succ _)))
      have hcoord : ω₁ (n + 2) = ω₂ (n + 2) := h (n + 2) le_rfl
      simp only [ftxlStateRec, ih, hcoord]

private noncomputable def extendPrefix {ι : Type*} {A : ι → Type*} [∀ i, Nonempty (A i)]
    {n : ℕ} (h : (k : Finset.Iic n) → ∀ i, A i) (k : ℕ) : ∀ i, A i :=
  if hk : k ≤ n then h ⟨k, Finset.mem_Iic.mpr hk⟩ else fun i ↦ Classical.arbitrary (A i)

private lemma extendPrefix_frestrictLe_eq {ι : Type*} {A : ι → Type*} [∀ i, Nonempty (A i)]
    {n : ℕ} (ω : ℕ → ∀ i, A i) {k : ℕ} (hk : k ≤ n) :
    extendPrefix (Preorder.frestrictLe n ω) k = ω k := by
  simp [extendPrefix, hk, Preorder.frestrictLe]

private lemma prodWeight_sum_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (w : ∀ i, A i → ℝ)
    (hw_nn : ∀ i α, 0 ≤ w i α) (hw_sum : ∀ i, ∑ α : A i, w i α = 1) :
    ∑ b : ∀ i, A i, ENNReal.ofReal (∏ i, w i (b i)) = 1 := by
  have hprod_nn : ∀ b : ∀ i, A i, 0 ≤ ∏ i, w i (b i) := fun b ↦
    Finset.prod_nonneg fun i _ ↦ hw_nn i (b i)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ ↦ hprod_nn b)]
  have hreal : ∑ b : ∀ i, A i, ∏ i, w i (b i) = 1 := by
    rw [← Fintype.prod_sum w]
    simp [hw_sum]
  rw [hreal, ENNReal.ofReal_one]

private noncomputable def prodWeightPMF {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (w : ∀ i, A i → ℝ)
    (hw_nn : ∀ i α, 0 ≤ w i α) (hw_sum : ∀ i, ∑ α : A i, w i α = 1) :
    PMF (∀ i, A i) :=
  let : DecidableEq ι := Classical.decEq ι
  PMF.ofFintype (fun b : ∀ i, A i ↦ ENNReal.ofReal (∏ i, w i (b i)))
    (prodWeight_sum_eq_one w hw_nn hw_sum)

private noncomputable def prodWeightMeasure {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (w : ∀ i, A i → ℝ)
    (hw_nn : ∀ i α, 0 ≤ w i α) (hw_sum : ∀ i, ∑ α : A i, w i α = 1) :
    @Measure (∀ i, A i) ⊤ :=
  let : MeasurableSpace (∀ i, A i) := ⊤
  (prodWeightPMF w hw_nn hw_sum).toMeasure

private lemma isProbabilityMeasure_prodWeightMeasure {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (w : ∀ i, A i → ℝ)
    (hw_nn : ∀ i α, 0 ≤ w i α) (hw_sum : ∀ i, ∑ α : A i, w i α = 1) :
    @IsProbabilityMeasure (∀ i, A i) ⊤ (prodWeightMeasure w hw_nn hw_sum) := by
  let : MeasurableSpace (∀ i, A i) := ⊤
  exact PMF.toMeasure.isProbabilityMeasure (prodWeightPMF w hw_nn hw_sum)

private lemma prodWeightMeasure_singleton {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (w : ∀ i, A i → ℝ)
    (hw_nn : ∀ i α, 0 ≤ w i α) (hw_sum : ∀ i, ∑ α : A i, w i α = 1)
    (b : ∀ i, A i) :
    prodWeightMeasure w hw_nn hw_sum {b} = ENNReal.ofReal (∏ i, w i (b i)) := by
  let : MeasurableSpace (∀ i, A i) := ⊤
  have h := PMF.toMeasure_apply_singleton (prodWeightPMF w hw_nn hw_sum) b trivial
  simpa [prodWeightMeasure, prodWeightPMF] using h

private noncomputable def ftxlStepKernel {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (K : ι → DecomposableKernel) (γ : ℝ) (y₀ : ∀ i, A i → ℝ)
    (sigFn : ℕ → (∀ i, Convexity.StdSimplex ℝ (A i)) → (∀ i, A i) → ∀ i, A i → ℝ)
    (wFn : ℕ → (∀ i, Convexity.StdSimplex ℝ (A i)) → ∀ i, A i → ℝ)
    (hw_nn : ∀ n ≥ 1, ∀ x i α, 0 ≤ wFn n x i α)
    (hw_sum : ∀ n ≥ 1, ∀ x i, ∑ α : A i, wFn n x i α = 1) (n : ℕ) :
    @Kernel ((k : Finset.Iic n) → ∀ i, A i) (∀ i, A i)
      (@MeasurableSpace.pi (Finset.Iic n) (fun _ ↦ ∀ i, A i) (fun _ ↦ ⊤)) ⊤ :=
  let : MeasurableSpace (∀ i, A i) := ⊤
  have : MeasurableSingletonClass (∀ i, A i) := ⟨fun _ ↦ trivial⟩
  Kernel.ofFunOfCountable fun h ↦
    if hn : 1 ≤ n then
      prodWeightMeasure
        (wFn n (mirrorProfile K (ftxlStateRec K γ y₀ sigFn n (extendPrefix h)).1))
        (hw_nn n hn _) (hw_sum n hn _)
    else
      Measure.dirac (fun i ↦ Classical.arbitrary (A i))

private lemma isMarkovKernel_ftxlStepKernel {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (K : ι → DecomposableKernel) (γ : ℝ) (y₀ : ∀ i, A i → ℝ)
    (sigFn : ℕ → (∀ i, Convexity.StdSimplex ℝ (A i)) → (∀ i, A i) → ∀ i, A i → ℝ)
    (wFn : ℕ → (∀ i, Convexity.StdSimplex ℝ (A i)) → ∀ i, A i → ℝ)
    (hw_nn : ∀ n ≥ 1, ∀ x i α, 0 ≤ wFn n x i α)
    (hw_sum : ∀ n ≥ 1, ∀ x i, ∑ α : A i, wFn n x i α = 1) (n : ℕ) :
    @IsMarkovKernel ((k : Finset.Iic n) → ∀ i, A i) (∀ i, A i)
      (@MeasurableSpace.pi (Finset.Iic n) (fun _ ↦ ∀ i, A i) (fun _ ↦ ⊤)) ⊤
      (ftxlStepKernel K γ y₀ sigFn wFn hw_nn hw_sum n) := by
  let : MeasurableSpace (∀ i, A i) := ⊤
  have : MeasurableSingletonClass (∀ i, A i) := ⟨fun _ ↦ trivial⟩
  refine ⟨fun h ↦ ?_⟩
  change IsProbabilityMeasure
    (if hn : 1 ≤ n then
      prodWeightMeasure
        (wFn n (mirrorProfile K (ftxlStateRec K γ y₀ sigFn n (extendPrefix h)).1))
        (hw_nn n hn _) (hw_sum n hn _)
    else
      Measure.dirac (fun i ↦ Classical.arbitrary (A i)))
  split_ifs with hn
  · exact isProbabilityMeasure_prodWeightMeasure _ _ _
  · exact Measure.dirac.isProbabilityMeasure

private noncomputable def ftxlTrajMeasure {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (K : ι → DecomposableKernel) (γ : ℝ) (y₀ : ∀ i, A i → ℝ)
    (sigFn : ℕ → (∀ i, Convexity.StdSimplex ℝ (A i)) → (∀ i, A i) → ∀ i, A i → ℝ)
    (wFn : ℕ → (∀ i, Convexity.StdSimplex ℝ (A i)) → ∀ i, A i → ℝ)
    (hw_nn : ∀ n ≥ 1, ∀ x i α, 0 ≤ wFn n x i α)
    (hw_sum : ∀ n ≥ 1, ∀ x i, ∑ α : A i, wFn n x i α = 1) :
    @Measure (ℕ → ∀ i, A i) (trajMeasSpace A) :=
  let : MeasurableSpace (∀ i, A i) := ⊤
  let κ := ftxlStepKernel K γ y₀ sigFn wFn hw_nn hw_sum
  have : ∀ n, IsMarkovKernel (κ n) := isMarkovKernel_ftxlStepKernel K γ y₀ sigFn wFn hw_nn hw_sum
  Kernel.traj κ 0 (fun _ ↦ fun i ↦ Classical.arbitrary (A i))

private lemma isProbabilityMeasure_traj_top {Act : Type*} [MeasurableSpace Act]
    (κ : (n : ℕ) → Kernel ((k : Finset.Iic n) → Act) Act) [∀ n, IsMarkovKernel (κ n)]
    (x₀ : (k : Finset.Iic 0) → Act) :
    IsProbabilityMeasure (Kernel.traj (X := fun _ : ℕ ↦ Act) κ 0 x₀) :=
  Kernel.isProbabilityMeasure_trajFun (X := fun _ : ℕ ↦ Act) κ 0 x₀

private lemma isProbabilityMeasure_ftxlTrajMeasure {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (K : ι → DecomposableKernel) (γ : ℝ) (y₀ : ∀ i, A i → ℝ)
    (sigFn : ℕ → (∀ i, Convexity.StdSimplex ℝ (A i)) → (∀ i, A i) → ∀ i, A i → ℝ)
    (wFn : ℕ → (∀ i, Convexity.StdSimplex ℝ (A i)) → ∀ i, A i → ℝ)
    (hw_nn : ∀ n ≥ 1, ∀ x i α, 0 ≤ wFn n x i α)
    (hw_sum : ∀ n ≥ 1, ∀ x i, ∑ α : A i, wFn n x i α = 1) :
    @IsProbabilityMeasure (ℕ → ∀ i, A i) (trajMeasSpace A)
      (ftxlTrajMeasure K γ y₀ sigFn wFn hw_nn hw_sum) :=
  @isProbabilityMeasure_traj_top (∀ i, A i) ⊤
    (ftxlStepKernel K γ y₀ sigFn wFn hw_nn hw_sum)
    (isMarkovKernel_ftxlStepKernel K γ y₀ sigFn wFn hw_nn hw_sum)
    (fun _ ↦ fun i ↦ Classical.arbitrary (A i))

private lemma stronglyMeasurable_ftxlY {ι : Type*} [Finite ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (K : ι → DecomposableKernel) (γ : ℝ) (y₀ : ∀ i, A i → ℝ)
    (sigFn : ℕ → (∀ i, Convexity.StdSimplex ℝ (A i)) → (∀ i, A i) → ∀ i, A i → ℝ)
    (n : ℕ) :
    StronglyMeasurable[trajFiltration A n] (fun ω ↦ (ftxlStateRec K γ y₀ sigFn n ω).1) := by
  let : MeasurableSpace (∀ i, A i) := ⊤
  have : MeasurableSingletonClass (∀ i, A i) := ⟨fun _ ↦ trivial⟩
  have hfac : (fun ω ↦ (ftxlStateRec K γ y₀ sigFn n ω).1) =
      (fun h : (k : Finset.Iic n) → ∀ i, A i ↦
        (ftxlStateRec K γ y₀ sigFn n (extendPrefix h)).1) ∘
        Preorder.frestrictLe (π := fun _ : ℕ ↦ ∀ i, A i) n := by
    ext ω i α
    have hEq := ftxlStateRec_eq_of_eqOn_Iic K γ y₀ sigFn n
      (fun k hk ↦ (extendPrefix_frestrictLe_eq ω hk).symm)
    exact congrArg (fun st ↦ st.1 i α) hEq
  rw [hfac]
  have hpi : trajFiltration A n =
      (@MeasurableSpace.pi (Finset.Iic n) (fun _ ↦ ∀ i, A i) (fun _ ↦ ⊤)).comap
        (Preorder.frestrictLe (π := fun _ : ℕ ↦ ∀ i, A i) n) :=
    Filtration.piLE_eq_comap_frestrictLe (X := fun _ : ℕ ↦ ∀ i, A i) n
  rw [hpi]
  have hf_meas :
      Measurable (fun h : (k : Finset.Iic n) → ∀ i, A i ↦
        (ftxlStateRec K γ y₀ sigFn n (extendPrefix h)).1) :=
    measurable_of_countable _
  have hres :
      Measurable[(@MeasurableSpace.pi (Finset.Iic n) (fun _ ↦ ∀ i, A i) (fun _ ↦ ⊤)).comap
          (Preorder.frestrictLe (π := fun _ : ℕ ↦ ∀ i, A i) n)]
        (Preorder.frestrictLe (π := fun _ : ℕ ↦ ∀ i, A i) n) :=
    comap_measurable _
  exact hf_meas.stronglyMeasurable.comp_measurable hres

private lemma measurableSet_trajAction_eq {ι : Type*} {A : ι → Type*}
    (n : ℕ) (b : ∀ i, A i) :
    MeasurableSet[trajFiltration A (n + 1)] {ω : ℕ → ∀ i, A i | trajAction n ω = b} := by
  let : MeasurableSpace (∀ i, A i) := ⊤
  have hpi : trajFiltration A (n + 1) =
      (@MeasurableSpace.pi (Finset.Iic (n + 1)) (fun _ ↦ ∀ i, A i) (fun _ ↦ ⊤)).comap
        (Preorder.frestrictLe (π := fun _ : ℕ ↦ ∀ i, A i) (n + 1)) :=
    Filtration.piLE_eq_comap_frestrictLe (X := fun _ : ℕ ↦ ∀ i, A i) (n + 1)
  rw [hpi]
  refine ⟨(fun h : (k : Finset.Iic (n + 1)) → ∀ i, A i ↦
      h ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩) ⁻¹' {b}, ?_, ?_⟩
  · exact (measurable_pi_apply (⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic (n + 1)))
      (show MeasurableSet ({b} : Set (∀ i, A i)) from trivial)
  · ext ω
    simp [Preorder.frestrictLe, trajAction]

private lemma condExp_traj_coord_indicator {Act : Type*} [MeasurableSpace Act]
    [DiscreteMeasurableSpace Act]
    (κ : (n : ℕ) → Kernel ((k : Finset.Iic n) → Act) Act) [∀ n, IsMarkovKernel (κ n)]
    (x₀ : (k : Finset.Iic 0) → Act) (n : ℕ) (b : Act) :
    condExp (Filtration.piLE (X := fun _ : ℕ ↦ Act) n)
      (Kernel.traj (X := fun _ : ℕ ↦ Act) κ 0 x₀)
      ({ω : ℕ → Act | ω (n + 1) = b}.indicator (fun _ ↦ (1 : ℝ)))
      =ᵐ[Kernel.traj (X := fun _ : ℕ ↦ Act) κ 0 x₀]
      fun ω ↦ (κ n (Preorder.frestrictLe (π := fun _ : ℕ ↦ Act) n ω)).real {b} := by
  have hpre : {ω : ℕ → Act | ω (n + 1) = b} = (fun ω ↦ ω (n + 1)) ⁻¹' {b} := rfl
  have hs : MeasurableSet {ω : ℕ → Act | ω (n + 1) = b} := by
    rw [hpre]
    exact (measurable_pi_apply (n + 1)) (.of_discrete)
  have hint : Integrable ({ω : ℕ → Act | ω (n + 1) = b}.indicator (fun _ ↦ (1 : ℝ)))
      (Kernel.traj (X := fun _ : ℕ ↦ Act) κ 0 x₀) :=
    (integrable_const (1 : ℝ)).indicator hs
  have hce := Kernel.condExp_traj (X := fun _ : ℕ ↦ Act) (κ := κ) (Nat.zero_le n) (x₀ := x₀) hint
  refine hce.trans (.of_forall fun ω ↦ ?_)
  have h1 : ∫ ω', {ω' : ℕ → Act | ω' (n + 1) = b}.indicator (fun _ ↦ (1 : ℝ)) ω'
      ∂Kernel.traj (X := fun _ : ℕ ↦ Act) κ n (Preorder.frestrictLe n ω) =
      (Kernel.traj (X := fun _ : ℕ ↦ Act) κ n (Preorder.frestrictLe n ω)).real
        {ω' | ω' (n + 1) = b} :=
    integral_indicator_one hs
  have hmap :
      Kernel.traj (X := fun _ : ℕ ↦ Act) κ n (Preorder.frestrictLe n ω) {ω' | ω' (n + 1) = b} =
        κ n (Preorder.frestrictLe n ω) {b} := by
    rw [hpre, ← Measure.map_apply (measurable_pi_apply (n + 1)) .of_discrete]
    have hm := congrFun
      (congrArg DFunLike.coe (Kernel.map_traj_succ_self (X := fun _ : ℕ ↦ Act) (κ := κ) (a := n)))
      (Preorder.frestrictLe n ω)
    rw [Kernel.map_apply _ (measurable_pi_apply (n + 1))] at hm
    rw [hm]
  dsimp only
  rw [h1, measureReal_def, hmap, measureReal_def]

private lemma condExp_trajAction_indicator {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (K : ι → DecomposableKernel) (γ : ℝ) (y₀ : ∀ i, A i → ℝ)
    (sigFn : ℕ → (∀ i, Convexity.StdSimplex ℝ (A i)) → (∀ i, A i) → ∀ i, A i → ℝ)
    (wFn : ℕ → (∀ i, Convexity.StdSimplex ℝ (A i)) → ∀ i, A i → ℝ)
    (hw_nn : ∀ n ≥ 1, ∀ x i α, 0 ≤ wFn n x i α)
    (hw_sum : ∀ n ≥ 1, ∀ x i, ∑ α : A i, wFn n x i α = 1)
    {n : ℕ} (hn : 1 ≤ n) (b : ∀ i, A i) :
    let : MeasurableSpace (ℕ → ∀ i, A i) := trajMeasSpace A
    let μ := ftxlTrajMeasure K γ y₀ sigFn wFn hw_nn hw_sum
    μ[{ω | trajAction n ω = b}.indicator (fun _ ↦ (1 : ℝ)) | trajFiltration A n] =ᵐ[μ]
      fun ω ↦ ∏ i, wFn n (mirrorProfile K (ftxlStateRec K γ y₀ sigFn n ω).1) i (b i) := by
  have hdisc : @DiscreteMeasurableSpace (∀ i, A i) ⊤ :=
    @DiscreteMeasurableSpace.mk _ ⊤ fun _ ↦ trivial
  have hce := @condExp_traj_coord_indicator (∀ i, A i) ⊤ hdisc
    (ftxlStepKernel K γ y₀ sigFn wFn hw_nn hw_sum)
    (isMarkovKernel_ftxlStepKernel K γ y₀ sigFn wFn hw_nn hw_sum)
    (fun _ ↦ fun i ↦ Classical.arbitrary (A i)) n b
  refine hce.trans (.of_forall fun ω ↦ ?_)
  dsimp only
  have hEq := ftxlStateRec_eq_of_eqOn_Iic K γ y₀ sigFn n
    (fun k hk ↦ extendPrefix_frestrictLe_eq ω hk)
  have hκ : ftxlStepKernel K γ y₀ sigFn wFn hw_nn hw_sum n
      (Preorder.frestrictLe (π := fun _ : ℕ ↦ ∀ i, A i) n ω) {b} =
      ENNReal.ofReal
        (∏ i, wFn n (mirrorProfile K (ftxlStateRec K γ y₀ sigFn n ω).1) i (b i)) := by
    let : MeasurableSpace (∀ i, A i) := ⊤
    change (if h : 1 ≤ n then
      prodWeightMeasure
        (wFn n (mirrorProfile K
          (ftxlStateRec K γ y₀ sigFn n
            (extendPrefix (Preorder.frestrictLe (π := fun _ : ℕ ↦ ∀ i, A i) n ω))).1))
        (hw_nn n h _) (hw_sum n h _)
      else Measure.dirac (fun i ↦ Classical.arbitrary (A i))) {b} = _
    rw [dite_eq_left hn, hEq]
    exact prodWeightMeasure_singleton _ _ _ b
  have hnn : 0 ≤ ∏ i, wFn n (mirrorProfile K (ftxlStateRec K γ y₀ sigFn n ω).1) i (b i) :=
    Finset.prod_nonneg fun i _ ↦ hw_nn n hn _ i (b i)
  rw [measureReal_def, hκ, ENNReal.toReal_ofReal hnn]

end TrajectorySpace

/-! ## Realization-Based Trajectory Construction -/

section RealizationTraj

/-- Score process `y` for the canonical realization-based `(FTXL)` trajectory space. -/
noncomputable def realizationY {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel) (γ : ℝ)
    (y₀ : ∀ i, A i → ℝ) (n : ℕ) (ω : ℕ → ∀ i, A i) : ∀ i, A i → ℝ :=
  (ftxlStateRec K γ y₀ (fun _ _ a i ↦ purePayoffVector u i a) n ω).1

/-- Momentum process `p` for the canonical realization-based `(FTXL)` trajectory space. -/
noncomputable def realizationP {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel) (γ : ℝ)
    (y₀ : ∀ i, A i → ℝ) (n : ℕ) (ω : ℕ → ∀ i, A i) : ∀ i, A i → ℝ :=
  (ftxlStateRec K γ y₀ (fun _ _ a i ↦ purePayoffVector u i a) n ω).2

/-- Mixed-strategy process `x` for the canonical realization-based `(FTXL)` trajectory space. -/
noncomputable def realizationX {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel) (γ : ℝ)
    (y₀ : ∀ i, A i → ℝ) (n : ℕ) (ω : ℕ → ∀ i, A i) :
    ∀ i, Convexity.StdSimplex ℝ (A i) :=
  mirrorProfile K (realizationY u K γ y₀ n ω)

/-- Initial score `realizationY u K γ y₀ 1 ω = y₀`. -/
@[simp, grind =]
theorem realizationY_one {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel) (γ : ℝ)
    (y₀ : ∀ i, A i → ℝ) (ω : ℕ → ∀ i, A i) :
    realizationY u K γ y₀ 1 ω = y₀ :=
  by rfl

/-- Initial momentum `realizationP u K γ y₀ 1 ω = 0`. -/
@[simp, grind =]
theorem realizationP_one {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel) (γ : ℝ)
    (y₀ : ∀ i, A i → ℝ) (ω : ℕ → ∀ i, A i) :
    realizationP u K γ y₀ 1 ω = 0 :=
  by rfl

/-- Evaluation formula `realizationX u K γ y₀ n ω = mirrorProfile K (realizationY ...)`. -/
@[simp, grind =]
theorem realizationX_apply {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel) (γ : ℝ)
    (y₀ : ∀ i, A i → ℝ) (n : ℕ) (ω : ℕ → ∀ i, A i) :
    realizationX u K γ y₀ n ω = mirrorProfile K (realizationY u K γ y₀ n ω) :=
  by rfl

/-- Canonical Ionescu–Tulcea probability measure on `ℕ → ∀ i, A i` for realization-based `(FTXL)`.
-/
noncomputable def realizationTrajMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel) (γ : ℝ)
    (y₀ : ∀ i, A i → ℝ) : @Measure (ℕ → ∀ i, A i) (trajMeasSpace A) :=
  ftxlTrajMeasure K γ y₀ (fun _ _ a i ↦ purePayoffVector u i a)
    (fun _ x i α ↦ (x i).weights α)
    (fun _ _ x i α ↦ (x i).weights_nonneg α)
    (fun _ _ x i ↦ (x i).total_of_fintype)

/-- `realizationTrajMeasure` is a probability measure on `(ℕ → ∀ i, A i, trajMeasSpace A)`. -/
theorem isProbabilityMeasure_realizationTrajMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel) (γ : ℝ)
    (y₀ : ∀ i, A i → ℝ) :
    @IsProbabilityMeasure (ℕ → ∀ i, A i) (trajMeasSpace A)
      (realizationTrajMeasure u K γ y₀) :=
  isProbabilityMeasure_ftxlTrajMeasure K γ y₀ _ _ _ _

/-- The canonical realization-based trajectory space satisfies `IsRealizationFtxl`. -/
theorem isRealizationFtxl_traj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel) (γ : ℝ)
    (y₀ : ∀ i, A i → ℝ) :
    @IsRealizationFtxl ι _ _ A _ _ (ℕ → ∀ i, A i) (trajMeasSpace A)
      u K γ y₀ (realizationTrajMeasure u K γ y₀) (trajFiltration A)
      (realizationY u K γ y₀) (realizationP u K γ y₀) (realizationX u K γ y₀) trajAction := by
  let : MeasurableSpace (ℕ → ∀ i, A i) := trajMeasSpace A
  rw [isRealizationFtxl_iff]
  refine ⟨fun _ ↦ rfl, fun n _ ↦ stronglyMeasurable_ftxlY K γ y₀ _ n,
    fun n _ b ↦ measurableSet_trajAction_eq n b, fun n hn b ↦ ?_, fun ω ↦ ?_⟩
  · simpa only [realizationTrajMeasure, realizationX, realizationY] using
      condExp_trajAction_indicator K γ y₀ (fun _ _ a i ↦ purePayoffVector u i a)
        (fun _ x i α ↦ (x i).weights α)
        (fun _ _ x i α ↦ (x i).weights_nonneg α)
        (fun _ _ x i ↦ (x i).total_of_fintype) hn b
  · rw [isDiscreteFtxlRec_iff]
    refine ⟨rfl, fun n hn ↦ ?_, fun n hn ↦ ?_, fun _ _ ↦ rfl⟩
    · simp only [realizationP, ftxlStateRec_succ K γ y₀ _ hn ω, trajAction]
    · simp only [realizationY, realizationP, ftxlStateRec_succ K γ y₀ _ hn ω]

section ExistsRealization
universe uι uA

/-- Existence (non-vacuity) of a probability space and stochastic trajectory realizing
`IsRealizationFtxl`. -/
theorem exists_realizationFtxl_traj {ι : Type uι} [Fintype ι] [DecidableEq ι]
    {A : ι → Type uA} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel) (γ : ℝ)
    (y₀ : ∀ i, A i → ℝ) :
    ∃ (Ω : Type (max uι uA)) (mΩ : MeasurableSpace Ω) (μ : Measure Ω)
      (ℱ : Filtration ℕ mΩ) (y p : ℕ → Ω → ∀ i, A i → ℝ)
      (x : ℕ → Ω → ∀ i, Convexity.StdSimplex ℝ (A i)) (a : ℕ → Ω → ∀ i, A i),
      IsProbabilityMeasure μ ∧ IsRealizationFtxl u K γ y₀ μ ℱ y p x a :=
  ⟨ℕ → ∀ i, A i, trajMeasSpace A, realizationTrajMeasure u K γ y₀, trajFiltration A,
    realizationY u K γ y₀, realizationP u K γ y₀, realizationX u K γ y₀, trajAction,
    isProbabilityMeasure_realizationTrajMeasure u K γ y₀,
    isRealizationFtxl_traj u K γ y₀⟩

end ExistsRealization

end RealizationTraj

/-! ## Bandit-Feedback Trajectory Construction -/

section BanditTraj

/-- Score process `y` for the canonical bandit-feedback `(FTXL)` trajectory space. -/
noncomputable def banditY {ι : Type*} {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel) (γ : ℝ)
    (ε : ℕ → ℝ) (y₀ : ∀ i, A i → ℝ) (n : ℕ) (ω : ℕ → ∀ i, A i) : ∀ i, A i → ℝ :=
  (ftxlStateRec K γ y₀ (fun m x a ↦ banditIweSignal u (ε m) x a) n ω).1

/-- Momentum process `p` for the canonical bandit-feedback `(FTXL)` trajectory space. -/
noncomputable def banditP {ι : Type*} {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel) (γ : ℝ)
    (ε : ℕ → ℝ) (y₀ : ∀ i, A i → ℝ) (n : ℕ) (ω : ℕ → ∀ i, A i) : ∀ i, A i → ℝ :=
  (ftxlStateRec K γ y₀ (fun m x a ↦ banditIweSignal u (ε m) x a) n ω).2

/-- Mixed-strategy process `x` for the canonical bandit-feedback `(FTXL)` trajectory space. -/
noncomputable def banditX {ι : Type*} {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel) (γ : ℝ)
    (ε : ℕ → ℝ) (y₀ : ∀ i, A i → ℝ) (n : ℕ) (ω : ℕ → ∀ i, A i) :
    ∀ i, Convexity.StdSimplex ℝ (A i) :=
  mirrorProfile K (banditY u K γ ε y₀ n ω)

/-- Initial score `banditY u K γ ε y₀ 1 ω = y₀`. -/
@[simp, grind =]
theorem banditY_one {ι : Type*} {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel) (γ : ℝ)
    (ε : ℕ → ℝ) (y₀ : ∀ i, A i → ℝ) (ω : ℕ → ∀ i, A i) :
    banditY u K γ ε y₀ 1 ω = y₀ :=
  by rfl

/-- Initial momentum `banditP u K γ ε y₀ 1 ω = 0`. -/
@[simp, grind =]
theorem banditP_one {ι : Type*} {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel) (γ : ℝ)
    (ε : ℕ → ℝ) (y₀ : ∀ i, A i → ℝ) (ω : ℕ → ∀ i, A i) :
    banditP u K γ ε y₀ 1 ω = 0 :=
  by rfl

/-- Evaluation formula `banditX u K γ ε y₀ n ω = mirrorProfile K (banditY ...)`. -/
@[simp, grind =]
theorem banditX_apply {ι : Type*} {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel) (γ : ℝ)
    (ε : ℕ → ℝ) (y₀ : ∀ i, A i → ℝ) (n : ℕ) (ω : ℕ → ∀ i, A i) :
    banditX u K γ ε y₀ n ω = mirrorProfile K (banditY u K γ ε y₀ n ω) :=
  by rfl

/-- Canonical Ionescu–Tulcea probability measure on `ℕ → ∀ i, A i` for bandit-feedback `(FTXL)`.
-/
noncomputable def banditTrajMeasure {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel) (γ : ℝ)
    (ε : ℕ → ℝ) (hε0 : ∀ n ≥ 1, 0 < ε n) (hε1 : ∀ n ≥ 1, ε n ≤ 1)
    (y₀ : ∀ i, A i → ℝ) : @Measure (ℕ → ∀ i, A i) (trajMeasSpace A) :=
  ftxlTrajMeasure K γ y₀ (fun m x a ↦ banditIweSignal u (ε m) x a)
    (fun m x i α ↦ banditMixWeight (ε m) (x i) α)
    (fun m hm x i α ↦ (banditMixWeight_pos (hε0 m hm) (hε1 m hm) (x i) α).le)
    (fun m _ x i ↦ sum_banditMixWeight (ε m) (x i))

/-- `banditTrajMeasure` is a probability measure on `(ℕ → ∀ i, A i, trajMeasSpace A)`. -/
theorem isProbabilityMeasure_banditTrajMeasure {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel) (γ : ℝ)
    (ε : ℕ → ℝ) (hε0 : ∀ n ≥ 1, 0 < ε n) (hε1 : ∀ n ≥ 1, ε n ≤ 1)
    (y₀ : ∀ i, A i → ℝ) :
    @IsProbabilityMeasure (ℕ → ∀ i, A i) (trajMeasSpace A)
      (banditTrajMeasure u K γ ε hε0 hε1 y₀) :=
  isProbabilityMeasure_ftxlTrajMeasure K γ y₀ _ _ _ _

/-- The canonical bandit-feedback trajectory space satisfies `IsBanditFtxl`. -/
theorem isBanditFtxl_traj {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel) (γ : ℝ)
    (ε : ℕ → ℝ) (hε0 : ∀ n ≥ 1, 0 < ε n) (hε1 : ∀ n ≥ 1, ε n ≤ 1)
    (y₀ : ∀ i, A i → ℝ) :
    @IsBanditFtxl ι _ A _ _ _ u K γ ε y₀ (ℕ → ∀ i, A i) (trajMeasSpace A)
      (banditTrajMeasure u K γ ε hε0 hε1 y₀) (trajFiltration A)
      (banditY u K γ ε y₀) (banditP u K γ ε y₀) (banditX u K γ ε y₀) trajAction := by
  let : MeasurableSpace (ℕ → ∀ i, A i) := trajMeasSpace A
  rw [isBanditFtxl_iff]
  refine ⟨fun _ ↦ rfl, fun n _ ↦ stronglyMeasurable_ftxlY K γ y₀ _ n,
    fun n _ b ↦ measurableSet_trajAction_eq n b, fun n hn b ↦ ?_, fun ω ↦ ?_⟩
  · simpa only [banditTrajMeasure, banditX, banditY] using
      condExp_trajAction_indicator K γ y₀ (fun m x a ↦ banditIweSignal u (ε m) x a)
        (fun m x i α ↦ banditMixWeight (ε m) (x i) α)
        (fun m hm x i α ↦ (banditMixWeight_pos (hε0 m hm) (hε1 m hm) (x i) α).le)
        (fun m _ x i ↦ sum_banditMixWeight (ε m) (x i)) hn b
  · rw [isDiscreteFtxlRec_iff]
    refine ⟨rfl, fun n hn ↦ ?_, fun n hn ↦ ?_, fun _ _ ↦ rfl⟩
    · simp only [banditP, banditX, banditY, ftxlStateRec_succ K γ y₀ _ hn ω, trajAction]
    · simp only [banditY, banditP, ftxlStateRec_succ K γ y₀ _ hn ω]

section ExistsBandit
universe uι uA

/-- Existence (non-vacuity) of a probability space and stochastic trajectory realizing
`IsBanditFtxl`. -/
theorem exists_banditFtxl_traj {ι : Type uι} [Fintype ι] {A : ι → Type uA}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel) (γ : ℝ)
    (ε : ℕ → ℝ) (hε0 : ∀ n ≥ 1, 0 < ε n) (hε1 : ∀ n ≥ 1, ε n ≤ 1)
    (y₀ : ∀ i, A i → ℝ) :
    ∃ (Ω : Type (max uι uA)) (mΩ : MeasurableSpace Ω) (μ : Measure Ω)
      (ℱ : Filtration ℕ mΩ) (y p : ℕ → Ω → ∀ i, A i → ℝ)
      (x : ℕ → Ω → ∀ i, Convexity.StdSimplex ℝ (A i)) (a : ℕ → Ω → ∀ i, A i),
      IsProbabilityMeasure μ ∧ IsBanditFtxl u K γ ε y₀ μ ℱ y p x a :=
  ⟨ℕ → ∀ i, A i, trajMeasSpace A, banditTrajMeasure u K γ ε hε0 hε1 y₀, trajFiltration A,
    banditY u K γ ε y₀, banditP u K γ ε y₀, banditX u K γ ε y₀, trajAction,
    isProbabilityMeasure_banditTrajMeasure u K γ ε hε0 hε1 y₀,
    isBanditFtxl_traj u K γ ε hε0 hε1 y₀⟩

end ExistsBandit

end BanditTraj

/-! ## Finite-Sum Integral Comparison Bounds -/

section SumComparison

/-- Integral comparison for increasing powers: for `0 ≤ μ` and any `T : ℕ`,
`∑ k ∈ Finset.Ico 1 T, (k : ℝ) ^ μ ≤ (T : ℝ) ^ (μ + 1) / (μ + 1)`. -/
theorem sum_Ico_rpow_le_div {μ : ℝ} (hμ : 0 ≤ μ) (T : ℕ) :
    ∑ k ∈ Finset.Ico 1 T, (k : ℝ) ^ μ ≤ (T : ℝ) ^ (μ + 1) / (μ + 1) := by
  have hμ1 : 0 < μ + 1 := by linarith
  let f : ℝ → ℝ := fun t ↦ t ^ (μ + 1) / (μ + 1)
  have hstep : ∀ k ∈ Finset.Ico 1 T, (k : ℝ) ^ μ ≤ f ((k + 1 : ℕ) : ℝ) - f (k : ℝ) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Finset.mem_Ico.mp hk).1
    have hlt : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hcont : ContinuousOn f (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
      refine ContinuousOn.div_const ?_ _
      exact ContinuousOn.rpow_const continuousOn_id fun t ht ↦
        Or.inl (lt_of_lt_of_le hk_pos ht.1).ne'
    have hderiv : ∀ t ∈ Set.Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ), HasDerivAt f (t ^ μ) t := by
      intro t ht
      have ht_pos : 0 < t := lt_trans hk_pos ht.1
      have hd := (Real.hasDerivAt_rpow_const (p := μ + 1) (Or.inl ht_pos.ne')).div_const (μ + 1)
      exact hd.congr_deriv (by
        rw [add_sub_cancel_right]
        field_simp [hμ1.ne'])
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun t ↦ t ^ μ) hlt hcont hderiv
    have hden : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
    rw [hden, div_one] at hslope
    rw [← hslope]
    exact Real.rpow_le_rpow hk_pos.le hc.1.le hμ
  rcases le_or_gt T 1 with hT | hT
  · have hemp : Finset.Ico 1 T = ∅ := Finset.Ico_eq_empty (not_lt.mpr hT)
    rw [hemp, Finset.sum_empty]
    exact div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg T) _) hμ1.le
  · have hsum_le :
        ∑ k ∈ Finset.Ico 1 T, (k : ℝ) ^ μ ≤
          ∑ k ∈ Finset.Ico 1 T, (f ((k + 1 : ℕ) : ℝ) - f (k : ℝ)) :=
      Finset.sum_le_sum hstep
    have htele :
        ∑ k ∈ Finset.Ico 1 T, (f ((k + 1 : ℕ) : ℝ) - f (k : ℝ)) =
          f (T : ℝ) - f (1 : ℝ) := by
      have h1 := Finset.sum_Ico_sub (fun k ↦ f (k : ℝ)) hT.le
      simpa only [Nat.cast_one] using h1
    have hf1_nn : 0 ≤ f (1 : ℝ) := div_nonneg (Real.rpow_nonneg zero_le_one _) hμ1.le
    linarith

/-- Integral comparison for decaying negative powers: for `0 < s < 1` and any `n : ℕ`,
`∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-s) ≤ (n : ℝ) ^ (1 - s) / (1 - s)`. -/
theorem sum_Icc_rpow_neg_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-s) ≤ (n : ℝ) ^ (1 - s) / (1 - s) := by
  have h1ms : 0 < 1 - s := sub_pos.mpr hs1
  let g : ℝ → ℝ := fun t ↦ t ^ (1 - s) / (1 - s)
  have hstep : ∀ k ∈ Finset.Icc 1 n,
      (k : ℝ) ^ (-s) ≤ g (k : ℝ) - g ((k - 1 : ℕ) : ℝ) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · simp only [Nat.cast_one, Real.one_rpow, Nat.sub_self, Nat.cast_zero, g,
        Real.zero_rpow h1ms.ne', zero_div, sub_zero]
      exact (le_div_iff₀ h1ms).mpr (by linarith)
    · have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlt : ((k - 1 : ℕ) : ℝ) < (k : ℝ) := by
        have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
          rw [Nat.cast_sub hk1, Nat.cast_one]
          ring
        linarith
      have hcont : ContinuousOn g (Set.Icc ((k - 1 : ℕ) : ℝ) (k : ℝ)) := by
        refine ContinuousOn.div_const ?_ _
        exact ContinuousOn.rpow_const continuousOn_id fun t ht ↦
          Or.inl (lt_of_lt_of_le hk1_pos ht.1).ne'
      have hderiv : ∀ t ∈ Set.Ioo ((k - 1 : ℕ) : ℝ) (k : ℝ),
          HasDerivAt g (t ^ (-s)) t := by
        intro t ht
        have ht_pos : 0 < t := lt_trans hk1_pos ht.1
        have hd := (Real.hasDerivAt_rpow_const (p := 1 - s) (Or.inl ht_pos.ne')).div_const (1 - s)
        exact hd.congr_deriv (by
          rw [show (1 - s) - 1 = -s by ring]
          field_simp [h1ms.ne'])
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun t ↦ t ^ (-s)) hlt hcont hderiv
      have hden : (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 := by
        rw [Nat.cast_sub hk1, Nat.cast_one]
        ring
      rw [hden, div_one] at hslope
      rw [← hslope]
      exact Real.rpow_le_rpow_of_nonpos (lt_trans hk1_pos hc.1) hc.2.le (neg_nonpos.mpr hs0.le)
  have hsum_le :
      ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-s) ≤
        ∑ k ∈ Finset.Icc 1 n, (g (k : ℝ) - g ((k - 1 : ℕ) : ℝ)) :=
    Finset.sum_le_sum hstep
  have htele :
      ∑ k ∈ Finset.Icc 1 n, (g (k : ℝ) - g ((k - 1 : ℕ) : ℝ)) = g (n : ℝ) := by
    have hbij :
        ∑ k ∈ Finset.Icc 1 n, (g (k : ℝ) - g ((k - 1 : ℕ) : ℝ)) =
          ∑ k ∈ Finset.range n, (g ((k + 1 : ℕ) : ℝ) - g (k : ℝ)) := by
      refine Finset.sum_bij (fun k _ ↦ k - 1) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
        (fun k hk ↦ ?_) (fun k hk ↦ ?_)
      · simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
      · simp only [Finset.mem_Icc] at hk₁ hk₂; omega
      · simp only [Finset.mem_range] at hk
        exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · simp only [Finset.mem_Icc] at hk
        have hsucc : k - 1 + 1 = k := by omega
        rw [hsucc]
    rw [hbij, Finset.sum_range_sub (fun k ↦ g (k : ℝ)) n]
    simp [g, Real.zero_rpow h1ms.ne']
  exact hsum_le.trans_eq htele

end SumComparison

end

end Papers.arxiv_2412_20365
