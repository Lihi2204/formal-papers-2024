module

public import Papers.arxiv_2410_01749.StepOperators

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# Forward and Backward Stochastic Difference Equations (`arXiv:2410.01749`)

This module formalizes decoupled forward stochastic difference equations
($\mathrm{S}\Delta\mathrm{E}$) and backward stochastic difference equations
($\mathrm{BS}\Delta\mathrm{E}$), their Lipschitz driver hypotheses, adapted $L^2$ slice operator
characterizations, existence and uniqueness of adapted $L^2$ solutions, and $L^2$ stability and
growth estimates for Section 2 of Zhipeng Niu, Qingxin Meng, Xun Li, and Maoning Tang,
*Fully Coupled Nonlinear FBS$\Delta$Es: Solvability and LQ Control Insights* (`arXiv:2410.01749`)
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_01749.IsLipschitzSDEDriver`, `Papers.arxiv_2410_01749.sdeDriftSliceL2`,
  `Papers.arxiv_2410_01749.sdeDiffSliceL2`, `Papers.arxiv_2410_01749.IsSDESolution`,
  `Papers.arxiv_2410_01749.isSDESolution_iff_sliceL2`.
* `Papers.arxiv_2410_01749.sdeSolution`, `Papers.arxiv_2410_01749.existsUnique_sde_solution`,
  `Papers.arxiv_2410_01749.sdeEstimateConst`, `Papers.arxiv_2410_01749.sde_solution_sub_sq_le`,
  `Papers.arxiv_2410_01749.sde_solution_sub_sq_integral_le`,
  `Papers.arxiv_2410_01749.sde_solution_sq_le`,
  `Papers.arxiv_2410_01749.sde_solution_sq_integral_le`.
* `Papers.arxiv_2410_01749.IsLipschitzBSDEDriver`, `Papers.arxiv_2410_01749.bsdeCondExp`,
  `Papers.arxiv_2410_01749.bsdeCondCov`, `Papers.arxiv_2410_01749.bsdeDriverSliceL2`,
  `Papers.arxiv_2410_01749.IsBSDESolution`,
  `Papers.arxiv_2410_01749.isBSDESolution_iff_sliceL2`.
* `Papers.arxiv_2410_01749.bsdeSolution`, `Papers.arxiv_2410_01749.existsUnique_bsde_solution`,
  `Papers.arxiv_2410_01749.bsdeEstimateConst`,
  `Papers.arxiv_2410_01749.bsde_solution_sub_sq_le`,
  `Papers.arxiv_2410_01749.bsde_solution_sub_sq_integral_le`,
  `Papers.arxiv_2410_01749.bsde_solution_sq_le`,
  `Papers.arxiv_2410_01749.bsde_solution_sq_integral_le`.

## Source correspondence

* Section 2, lines 353–498: forward $\mathrm{S}\Delta\mathrm{E}$, Assumption 2.1, and Lemma 2.2.
* Section 2, lines 499–593: backward $\mathrm{BS}\Delta\mathrm{E}$, Assumption 2.2, and Lemma 2.3.

## Formalization Notes

None.
-/

public section

open MeasureTheory Filter ProbabilityTheory

open scoped ENNReal NNReal Topology InnerProductSpace BigOperators

namespace Papers.arxiv_2410_01749

/-! ### 1. Internal Slice, Integral, and Discrete Gronwall Helpers -/

section PrivateHelpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N : ℕ}
  {ℱ : Filtration (Fin N) mΩ} {P : Measure Ω}
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

private lemma sliceL2_ext_ae {k : Fin (N + 1)} {u v : SliceL2 ℱ P k H} :
    u = v ↔ ((u : Lp H 2 P) : Ω → H) =ᵐ[P] ((v : Lp H 2 P) : Ω → H) :=
  ⟨fun h ↦ h ▸ EventuallyEq.rfl, fun h ↦ Subtype.ext (Lp.ext h)⟩

private lemma sliceL2_sub_ae {k : Fin (N + 1)} {u₁ u₂ : SliceL2 ℱ P k H} {φ₁ φ₂ : Ω → H}
    (h₁ : ((u₁ : Lp H 2 P) : Ω → H) =ᵐ[P] φ₁) (h₂ : ((u₂ : Lp H 2 P) : Ω → H) =ᵐ[P] φ₂) :
    (((u₁ - u₂ : SliceL2 ℱ P k H) : Lp H 2 P) : Ω → H) =ᵐ[P] fun ω ↦ φ₁ ω - φ₂ ω := by
  filter_upwards [Lp.coeFn_sub (u₁ : Lp H 2 P) (u₂ : Lp H 2 P), h₁, h₂] with ω hsub h1 h2
  simp only [Submodule.coe_sub, Pi.sub_apply] at hsub ⊢
  rw [hsub, h1, h2]

private lemma integrable_sq_norm_of_sliceL2_ae {k : Fin (N + 1)} (u : SliceL2 ℱ P k H)
    {φ : Ω → H} (hφ : ((u : Lp H 2 P) : Ω → H) =ᵐ[P] φ) :
    Integrable (fun ω ↦ ‖φ ω‖ ^ 2) P :=
  ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp
    (Lp.memLp (u : Lp H 2 P))).congr (hφ.mono fun _ hω ↦ by dsimp only; rw [hω])

private lemma norm_sliceL2_sq_eq_integral_of_ae {k : Fin (N + 1)} (u : SliceL2 ℱ P k H)
    {φ : Ω → H} (hφ : ((u : Lp H 2 P) : Ω → H) =ᵐ[P] φ) :
    ‖u‖ ^ 2 = ∫ ω, ‖φ ω‖ ^ 2 ∂P :=
  (norm_sliceL2_sq u).trans (integral_congr_ae (hφ.mono fun _ hω ↦ by dsimp only; rw [hω]))

private lemma sum_norm_sliceL2_sq_eq_integral {ι : Type*} [Fintype ι] {k : ι → Fin (N + 1)}
    (u : ∀ i, SliceL2 ℱ P (k i) H) {φ : ι → Ω → H}
    (hφ : ∀ i, ((u i : Lp H 2 P) : Ω → H) =ᵐ[P] φ i) :
    ∑ i, ‖u i‖ ^ 2 = ∫ ω, ∑ i, ‖φ i ω‖ ^ 2 ∂P := by
  simp_rw [fun i ↦ norm_sliceL2_sq_eq_integral_of_ae (u i) (hφ i)]
  exact (integral_finsetSum Finset.univ fun i _ ↦
    integrable_sq_norm_of_sliceL2_ae (u i) (hφ i)).symm

private lemma sum_add_norm_sliceL2_sq_eq_integral {ι : Type*} [Fintype ι] {k : ι → Fin (N + 1)}
    (u v : ∀ i, SliceL2 ℱ P (k i) H) {φ ψ : ι → Ω → H}
    (hφ : ∀ i, ((u i : Lp H 2 P) : Ω → H) =ᵐ[P] φ i)
    (hψ : ∀ i, ((v i : Lp H 2 P) : Ω → H) =ᵐ[P] ψ i) :
    ∑ i, (‖u i‖ ^ 2 + ‖v i‖ ^ 2) = ∫ ω, ∑ i, (‖φ i ω‖ ^ 2 + ‖ψ i ω‖ ^ 2) ∂P := by
  have hterm : ∀ i, ‖u i‖ ^ 2 + ‖v i‖ ^ 2 = ∫ ω, (‖φ i ω‖ ^ 2 + ‖ψ i ω‖ ^ 2) ∂P := fun i ↦ by
    rw [norm_sliceL2_sq_eq_integral_of_ae (u i) (hφ i),
      norm_sliceL2_sq_eq_integral_of_ae (v i) (hψ i),
      ← integral_add (integrable_sq_norm_of_sliceL2_ae (u i) (hφ i))
        (integrable_sq_norm_of_sliceL2_ae (v i) (hψ i))]
  simp_rw [hterm]
  exact (integral_finsetSum Finset.univ fun i _ ↦
    (integrable_sq_norm_of_sliceL2_ae (u i) (hφ i)).add
      (integrable_sq_norm_of_sliceL2_ae (v i) (hψ i))).symm

private lemma norm_adaptedPathL2_sub_sq_eq_integral (x y : AdaptedPathL2 ℱ P H) :
    ‖x - y‖ ^ 2 =
      ∫ ω, ∑ k : Fin (N + 1), ‖(x k : Lp H 2 P) ω - (y k : Lp H 2 P) ω‖ ^ 2 ∂P := by
  rw [norm_adaptedPathL2_sq]
  exact sum_norm_sliceL2_sq_eq_integral (fun k ↦ (x - y) k)
    (fun k ↦ sliceL2_sub_ae EventuallyEq.rfl EventuallyEq.rfl)

private lemma norm_sub_sq_le_of_mid {E : Type*} [SeminormedAddCommGroup E] (a₁ a₂ a₃ : E)
    {B : ℝ} (h12 : ‖a₁ - a₂‖ ^ 2 ≤ B) :
    ‖a₁ - a₃‖ ^ 2 ≤ 2 * B + 2 * ‖a₂ - a₃‖ ^ 2 := by
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub a₁ a₂ a₃) 2
  nlinarith [sq_nonneg (‖a₁ - a₂‖ - ‖a₂ - a₃‖)]

private lemma forward_gronwall_sum_le :
    ∀ {M : ℕ} {a : Fin (M + 1) → ℝ} {δ : Fin M → ℝ} {d₀ α : ℝ},
      0 ≤ α → 0 ≤ d₀ → (∀ j : Fin (M + 1), 0 ≤ a j) → (∀ k : Fin M, 0 ≤ δ k) →
      a 0 ≤ d₀ → (∀ k : Fin M, a k.succ ≤ α * a k.castSucc + 2 * δ k) →
      ∑ j : Fin (M + 1), a j ≤ 2 * (1 + α) ^ M * (d₀ + ∑ k : Fin M, δ k)
  | 0, a, δ, d₀, α, _, hd₀, _, _, ha0, _ => by
    simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add, Fin.last_zero, pow_zero,
      mul_one, add_zero]
    linarith
  | m + 1, a, δ, d₀, α, hα, hd₀, ha, hδ, ha0, hstep => by
    have hIH := forward_gronwall_sum_le (a := fun j : Fin (m + 1) ↦ a j.castSucc)
      (δ := fun k : Fin m ↦ δ k.castSucc) hα hd₀ (fun j ↦ ha j.castSucc)
      (fun k ↦ hδ k.castSucc) ha0 fun k ↦ by
        have hk : k.castSucc.succ = k.succ.castSucc := by ext; rfl
        simpa only [hk] using hstep k.castSucc
    have hlast_le : a (Fin.last m).castSucc ≤ ∑ j : Fin (m + 1), a j.castSucc :=
      Finset.single_le_sum (fun j _ ↦ ha j.castSucc) (Finset.mem_univ (Fin.last m))
    have hstep_last :
        a (Fin.last (m + 1)) ≤ α * a (Fin.last m).castSucc + 2 * δ (Fin.last m) := by
      simpa only [Fin.succ_last] using hstep (Fin.last m)
    have hpow : 1 ≤ (1 + α) ^ (m + 1) := one_le_pow₀ (by linarith)
    have hδ_last : 0 ≤ δ (Fin.last m) := hδ (Fin.last m)
    rw [Fin.sum_univ_castSucc (f := a), Fin.sum_univ_castSucc (f := δ), pow_succ']
    rw [pow_succ'] at hpow
    nlinarith

private lemma backward_gronwall_sum_le {M : ℕ} {b : Fin (M + 1) → ℝ} {δ : Fin M → ℝ} {d₀ α : ℝ}
    (hα : 0 ≤ α) (hd₀ : 0 ≤ d₀) (hb : ∀ j : Fin (M + 1), 0 ≤ b j) (hδ : ∀ k : Fin M, 0 ≤ δ k)
    (hlast : b (Fin.last M) ≤ d₀)
    (hstep : ∀ k : Fin M, b k.castSucc ≤ α * b k.succ + 2 * δ k) :
    ∑ j : Fin (M + 1), b j ≤ 2 * (1 + α) ^ M * (d₀ + ∑ k : Fin M, δ k) := by
  have hfg := forward_gronwall_sum_le (a := fun j ↦ b (Fin.revPerm j))
    (δ := fun k ↦ δ (Fin.revPerm k)) hα hd₀ (fun j ↦ hb j.rev) (fun k ↦ hδ k.rev)
    (by simpa only [Fin.revPerm_apply, Fin.rev_zero] using hlast)
    (fun k ↦ by simpa only [Fin.revPerm_apply, Fin.rev_succ, Fin.rev_castSucc] using hstep k.rev)
  rwa [Equiv.sum_comp Fin.revPerm b, Equiv.sum_comp Fin.revPerm δ] at hfg

end PrivateHelpers

/-! ### 2. Forward Stochastic Difference Equation ($\mathrm{S}\Delta\mathrm{E}$) -/

section ForwardSDE

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N n : ℕ}

/-- Regularity and uniform Lipschitz predicate for forward $\mathrm{S}\Delta\mathrm{E}$ drift and
diffusion drivers $(b, \sigma)$. -/
def IsLipschitzSDEDriver (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω)
    (b σ : Fin N → Ω → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (L : ℝ) : Prop :=
  0 < L ∧
  (∀ k : Fin N, ∀ x : EuclideanSpace ℝ (Fin n),
    AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] (fun ω ↦ b k ω x) P ∧
    AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] (fun ω ↦ σ k ω x) P) ∧
  (∀ k : Fin N, MemLp (fun ω ↦ b k ω 0) 2 P ∧ MemLp (fun ω ↦ σ k ω 0) 2 P) ∧
  (∀ k : Fin N, ∀ᵐ ω ∂P, ∀ x x_bar : EuclideanSpace ℝ (Fin n),
    ‖b k ω x - b k ω x_bar‖ ≤ L * ‖x - x_bar‖ ∧ ‖σ k ω x - σ k ω x_bar‖ ≤ L * ‖x - x_bar‖)

/-- Definitional equality for `IsLipschitzSDEDriver`. -/
theorem isLipschitzSDEDriver_def (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω)
    (b σ : Fin N → Ω → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (L : ℝ) :
    IsLipschitzSDEDriver ℱ P b σ L =
      (0 < L ∧
       (∀ k : Fin N, ∀ x : EuclideanSpace ℝ (Fin n),
         AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] (fun ω ↦ b k ω x) P ∧
         AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] (fun ω ↦ σ k ω x) P) ∧
       (∀ k : Fin N, MemLp (fun ω ↦ b k ω 0) 2 P ∧ MemLp (fun ω ↦ σ k ω 0) 2 P) ∧
       (∀ k : Fin N, ∀ᵐ ω ∂P, ∀ x x_bar : EuclideanSpace ℝ (Fin n),
         ‖b k ω x - b k ω x_bar‖ ≤ L * ‖x - x_bar‖ ∧
         ‖σ k ω x - σ k ω x_bar‖ ≤ L * ‖x - x_bar‖)) := by
  rfl

@[simp, grind =]
theorem isLipschitzSDEDriver_iff (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω)
    (b σ : Fin N → Ω → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (L : ℝ) :
    IsLipschitzSDEDriver ℱ P b σ L ↔
      0 < L ∧
      (∀ k : Fin N, ∀ x : EuclideanSpace ℝ (Fin n),
        AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] (fun ω ↦ b k ω x) P ∧
        AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] (fun ω ↦ σ k ω x) P) ∧
      (∀ k : Fin N, MemLp (fun ω ↦ b k ω 0) 2 P ∧ MemLp (fun ω ↦ σ k ω 0) 2 P) ∧
      (∀ k : Fin N, ∀ᵐ ω ∂P, ∀ x x_bar : EuclideanSpace ℝ (Fin n),
        ‖b k ω x - b k ω x_bar‖ ≤ L * ‖x - x_bar‖ ∧
        ‖σ k ω x - σ k ω x_bar‖ ≤ L * ‖x - x_bar‖) := by
  rfl

/-- The zero drift and diffusion pair `(0, 0)` satisfies `IsLipschitzSDEDriver` for `L > 0`. -/
theorem isLipschitzSDEDriver_zero (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω)
    {L : ℝ} (hL : 0 < L) :
    IsLipschitzSDEDriver ℱ P
      (0 : Fin N → Ω → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (0 : Fin N → Ω → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) L :=
  ⟨hL, fun _ _ ↦ ⟨stronglyMeasurable_zero.aestronglyMeasurable,
    stronglyMeasurable_zero.aestronglyMeasurable⟩,
   fun _ ↦ ⟨MemLp.zero, MemLp.zero⟩,
   fun _ ↦ ae_of_all P fun _ _ _ ↦ by
     simp only [Pi.zero_apply, sub_self, norm_zero]
     exact ⟨mul_nonneg hL.le (norm_nonneg _), mul_nonneg hL.le (norm_nonneg _)⟩⟩

/-- Solution predicate for the forward stochastic difference equation
$x_0 = \eta$, $x_{k+1} = b(k, x_k) + w_k \sigma(k, x_k)$ in `AdaptedPathL2`. -/
def IsSDESolution (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω) (w : Fin N → Ω → ℝ)
    (b σ : Fin N → Ω → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (η : EuclideanSpace ℝ (Fin n))
    (x : AdaptedPathL2 ℱ P (EuclideanSpace ℝ (Fin n))) : Prop :=
  (((x 0 : Lp (EuclideanSpace ℝ (Fin n)) 2 P) : Ω → EuclideanSpace ℝ (Fin n)) =ᵐ[P] fun _ ↦ η) ∧
  ∀ k : Fin N,
    (((x k.succ : Lp (EuclideanSpace ℝ (Fin n)) 2 P) : Ω → EuclideanSpace ℝ (Fin n)) =ᵐ[P]
      fun ω ↦ b k ω ((x k.castSucc : Lp (EuclideanSpace ℝ (Fin n)) 2 P) ω) +
        w k ω • σ k ω ((x k.castSucc : Lp (EuclideanSpace ℝ (Fin n)) 2 P) ω))

/-- Definitional equality for `IsSDESolution`. -/
theorem isSDESolution_def (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω) (w : Fin N → Ω → ℝ)
    (b σ : Fin N → Ω → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (η : EuclideanSpace ℝ (Fin n)) (x : AdaptedPathL2 ℱ P (EuclideanSpace ℝ (Fin n))) :
    IsSDESolution ℱ P w b σ η x =
      ((((x 0 : Lp (EuclideanSpace ℝ (Fin n)) 2 P) : Ω → _) =ᵐ[P] fun _ ↦ η) ∧
       ∀ k : Fin N, (((x k.succ : Lp (EuclideanSpace ℝ (Fin n)) 2 P) : Ω → _) =ᵐ[P]
         fun ω ↦ b k ω ((x k.castSucc : Lp (EuclideanSpace ℝ (Fin n)) 2 P) ω) +
           w k ω • σ k ω ((x k.castSucc : Lp (EuclideanSpace ℝ (Fin n)) 2 P) ω))) := by
  rfl

@[simp, grind =]
theorem isSDESolution_iff (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω) (w : Fin N → Ω → ℝ)
    (b σ : Fin N → Ω → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (η : EuclideanSpace ℝ (Fin n)) (x : AdaptedPathL2 ℱ P (EuclideanSpace ℝ (Fin n))) :
    IsSDESolution ℱ P w b σ η x ↔
      (((x 0 : Lp (EuclideanSpace ℝ (Fin n)) 2 P) : Ω → _) =ᵐ[P] fun _ ↦ η) ∧
      ∀ k : Fin N, (((x k.succ : Lp (EuclideanSpace ℝ (Fin n)) 2 P) : Ω → _) =ᵐ[P]
        fun ω ↦ b k ω ((x k.castSucc : Lp (EuclideanSpace ℝ (Fin n)) 2 P) ω) +
          w k ω • σ k ω ((x k.castSucc : Lp (EuclideanSpace ℝ (Fin n)) 2 P) ω)) := by
  rfl

private lemma isSDESolution_zero (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω)
    (w : Fin N → Ω → ℝ) :
    IsSDESolution ℱ P w
      (0 : Fin N → Ω → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (0 : Fin N → Ω → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 0 0 := by
  refine ⟨Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) 2 P, fun _ ↦ ?_⟩
  filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) 2 P] with ω h0
  simp only [Pi.zero_apply, smul_zero, add_zero] at h0 ⊢
  exact h0

section LiftedForward

variable {ℱ : Filtration (Fin N) mΩ} {P : Measure Ω}
  {b σ : Fin N → Ω → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L : ℝ}

/-- Superposition lift of the forward drift $b(k, \cdot)$ onto adapted $L^2$ slices. -/
noncomputable def sdeDriftSliceL2 (hb : IsLipschitzSDEDriver ℱ P b σ L) (k : Fin N)
    (u : SliceL2 ℱ P k.castSucc (EuclideanSpace ℝ (Fin n))) :
    SliceL2 ℱ P k.castSucc (EuclideanSpace ℝ (Fin n)) :=
  liftLipschitzLpMeas ((shiftedFiltration ℱ).le k.castSucc) (b k)
    (fun x ↦ (hb.2.1 k x).1) (hb.2.2.1 k).1
    ((hb.2.2.2 k).mono fun _ hω x x_bar ↦ (hω x x_bar).1) u

/-- Almost-everywhere evaluation of `sdeDriftSliceL2`. -/
theorem coeFn_sdeDriftSliceL2 (hb : IsLipschitzSDEDriver ℱ P b σ L) (k : Fin N)
    (u : SliceL2 ℱ P k.castSucc (EuclideanSpace ℝ (Fin n))) :
    ((sdeDriftSliceL2 hb k u : Lp (EuclideanSpace ℝ (Fin n)) 2 P) : Ω → _) =ᵐ[P]
      fun ω ↦ b k ω ((u : Lp (EuclideanSpace ℝ (Fin n)) 2 P) ω) :=
  coeFn_liftLipschitzLpMeas ((shiftedFiltration ℱ).le k.castSucc) (b k)
    (fun x ↦ (hb.2.1 k x).1) (hb.2.2.1 k).1
    ((hb.2.2.2 k).mono fun _ hω x x_bar ↦ (hω x x_bar).1) u

/-- Lipschitz continuity of `sdeDriftSliceL2` on `SliceL2`. -/
theorem norm_sdeDriftSliceL2_sub_le (hb : IsLipschitzSDEDriver ℱ P b σ L) (k : Fin N)
    (u₁ u₂ : SliceL2 ℱ P k.castSucc (EuclideanSpace ℝ (Fin n))) :
    ‖sdeDriftSliceL2 hb k u₁ - sdeDriftSliceL2 hb k u₂‖ ≤ L * ‖u₁ - u₂‖ :=
  norm_liftLipschitzLpMeas_sub_le ((shiftedFiltration ℱ).le k.castSucc) (b k)
    (fun x ↦ (hb.2.1 k x).1) (hb.2.2.1 k).1 hb.1.le
    ((hb.2.2.2 k).mono fun _ hω x x_bar ↦ (hω x x_bar).1) u₁ u₂

/-- Superposition lift of the forward diffusion $\sigma(k, \cdot)$ onto adapted $L^2$ slices. -/
noncomputable def sdeDiffSliceL2 (hb : IsLipschitzSDEDriver ℱ P b σ L) (k : Fin N)
    (u : SliceL2 ℱ P k.castSucc (EuclideanSpace ℝ (Fin n))) :
    SliceL2 ℱ P k.castSucc (EuclideanSpace ℝ (Fin n)) :=
  liftLipschitzLpMeas ((shiftedFiltration ℱ).le k.castSucc) (σ k)
    (fun x ↦ (hb.2.1 k x).2) (hb.2.2.1 k).2
    ((hb.2.2.2 k).mono fun _ hω x x_bar ↦ (hω x x_bar).2) u

/-- Almost-everywhere evaluation of `sdeDiffSliceL2`. -/
theorem coeFn_sdeDiffSliceL2 (hb : IsLipschitzSDEDriver ℱ P b σ L) (k : Fin N)
    (u : SliceL2 ℱ P k.castSucc (EuclideanSpace ℝ (Fin n))) :
    ((sdeDiffSliceL2 hb k u : Lp (EuclideanSpace ℝ (Fin n)) 2 P) : Ω → _) =ᵐ[P]
      fun ω ↦ σ k ω ((u : Lp (EuclideanSpace ℝ (Fin n)) 2 P) ω) :=
  coeFn_liftLipschitzLpMeas ((shiftedFiltration ℱ).le k.castSucc) (σ k)
    (fun x ↦ (hb.2.1 k x).2) (hb.2.2.1 k).2
    ((hb.2.2.2 k).mono fun _ hω x x_bar ↦ (hω x x_bar).2) u

/-- Lipschitz continuity of `sdeDiffSliceL2` on `SliceL2`. -/
theorem norm_sdeDiffSliceL2_sub_le (hb : IsLipschitzSDEDriver ℱ P b σ L) (k : Fin N)
    (u₁ u₂ : SliceL2 ℱ P k.castSucc (EuclideanSpace ℝ (Fin n))) :
    ‖sdeDiffSliceL2 hb k u₁ - sdeDiffSliceL2 hb k u₂‖ ≤ L * ‖u₁ - u₂‖ :=
  norm_liftLipschitzLpMeas_sub_le ((shiftedFiltration ℱ).le k.castSucc) (σ k)
    (fun x ↦ (hb.2.1 k x).2) (hb.2.2.1 k).2 hb.1.le
    ((hb.2.2.2 k).mono fun _ hω x x_bar ↦ (hω x x_bar).2) u₁ u₂

private lemma sdeDriftSliceL2_zero (hb0 : IsLipschitzSDEDriver ℱ P
    (0 : Fin N → Ω → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (0 : Fin N → Ω → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) L)
    (k : Fin N) (u : SliceL2 ℱ P k.castSucc (EuclideanSpace ℝ (Fin n))) :
    sdeDriftSliceL2 hb0 k u = 0 :=
  sliceL2_ext_ae.mpr <| (coeFn_sdeDriftSliceL2 hb0 k u).trans
    (Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) 2 P).symm

private lemma sdeDiffSliceL2_zero (hb0 : IsLipschitzSDEDriver ℱ P
    (0 : Fin N → Ω → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (0 : Fin N → Ω → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) L)
    (k : Fin N) (u : SliceL2 ℱ P k.castSucc (EuclideanSpace ℝ (Fin n))) :
    sdeDiffSliceL2 hb0 k u = 0 :=
  sliceL2_ext_ae.mpr <| (coeFn_sdeDiffSliceL2 hb0 k u).trans
    (Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) 2 P).symm

section Probability

variable [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}

/-- Equivalent `SliceL2` recursion characterization of `IsSDESolution` under a martingale
difference noise sequence and Lipschitz drivers. -/
theorem isSDESolution_iff_sliceL2 (hw : IsMartingaleDiffSeq ℱ P w)
    (hb : IsLipschitzSDEDriver ℱ P b σ L) (η : EuclideanSpace ℝ (Fin n))
    (x : AdaptedPathL2 ℱ P (EuclideanSpace ℝ (Fin n))) :
    IsSDESolution ℱ P w b σ η x ↔
      x 0 = constSliceL2 ℱ P 0 η ∧
      ∀ k : Fin N,
        x k.succ =
          castSliceL2 ℱ P k.castSucc_le_succ (sdeDriftSliceL2 hb k (x k.castSucc)) +
            mdsDiffusiveStepL2 ℱ P hw k (sdeDiffSliceL2 hb k (x k.castSucc)) := by
  rw [isSDESolution_iff]
  have h0 : (((x 0 : Lp (EuclideanSpace ℝ (Fin n)) 2 P) : Ω → _) =ᵐ[P] fun _ ↦ η) ↔
      x 0 = constSliceL2 ℱ P 0 η := by
    rw [sliceL2_ext_ae]
    exact ⟨fun h ↦ h.trans (coeFn_constSliceL2 ℱ P 0 η).symm,
      fun h ↦ h.trans (coeFn_constSliceL2 ℱ P 0 η)⟩
  have hstep : ∀ k : Fin N,
      (((castSliceL2 ℱ P k.castSucc_le_succ (sdeDriftSliceL2 hb k (x k.castSucc)) +
          mdsDiffusiveStepL2 ℱ P hw k (sdeDiffSliceL2 hb k (x k.castSucc)) :
            SliceL2 ℱ P k.succ (EuclideanSpace ℝ (Fin n))) :
          Lp (EuclideanSpace ℝ (Fin n)) 2 P) : Ω → _) =ᵐ[P]
        fun ω ↦ b k ω ((x k.castSucc : Lp (EuclideanSpace ℝ (Fin n)) 2 P) ω) +
          w k ω • σ k ω ((x k.castSucc : Lp (EuclideanSpace ℝ (Fin n)) 2 P) ω) := fun k ↦ by
    let u₁ : Lp (EuclideanSpace ℝ (Fin n)) 2 P :=
      castSliceL2 ℱ P k.castSucc_le_succ (sdeDriftSliceL2 hb k (x k.castSucc))
    let u₂ : Lp (EuclideanSpace ℝ (Fin n)) 2 P :=
      mdsDiffusiveStepL2 ℱ P hw k (sdeDiffSliceL2 hb k (x k.castSucc))
    filter_upwards [Lp.coeFn_add u₁ u₂, coeFn_sdeDriftSliceL2 hb k (x k.castSucc),
      coeFn_mdsDiffusiveStepL2 ℱ P hw k (sdeDiffSliceL2 hb k (x k.castSucc)),
      coeFn_sdeDiffSliceL2 hb k (x k.castSucc)] with ω hadd hbω hwω hσω
    simp only [u₁, u₂, Submodule.coe_add, coe_castSliceL2, Pi.add_apply] at hadd ⊢
    rw [hadd, hbω, hwω, hσω]
  exact and_congr h0 ⟨fun hk k ↦ sliceL2_ext_ae.mpr ((hk k).trans (hstep k).symm),
    fun hk k ↦ (sliceL2_ext_ae.mp (hk k)).trans (hstep k)⟩

/-- Explicit adapted $L^2$ path solving the forward $\mathrm{S}\Delta\mathrm{E}$, constructed
recursively over `Fin (N + 1)`. -/
noncomputable def sdeSolution (hw : IsMartingaleDiffSeq ℱ P w)
    (hb : IsLipschitzSDEDriver ℱ P b σ L) (η : EuclideanSpace ℝ (Fin n)) :
    AdaptedPathL2 ℱ P (EuclideanSpace ℝ (Fin n)) :=
  WithLp.toLp 2 <|
    Fin.induction (motive := fun k ↦ SliceL2 ℱ P k (EuclideanSpace ℝ (Fin n)))
      (constSliceL2 ℱ P 0 η) fun k xk ↦
        castSliceL2 ℱ P k.castSucc_le_succ (sdeDriftSliceL2 hb k xk) +
          mdsDiffusiveStepL2 ℱ P hw k (sdeDiffSliceL2 hb k xk)

/-- `sdeSolution hw hb η` satisfies `IsSDESolution`. -/
theorem sdeSolution_isSDESolution (hw : IsMartingaleDiffSeq ℱ P w)
    (hb : IsLipschitzSDEDriver ℱ P b σ L) (η : EuclideanSpace ℝ (Fin n)) :
    IsSDESolution ℱ P w b σ η (sdeSolution hw hb η) := by
  rw [isSDESolution_iff_sliceL2 hw hb]
  exact ⟨by simp [sdeSolution], fun k ↦ by simp [sdeSolution]⟩

/-- Any solution of `IsSDESolution` coincides with `sdeSolution hw hb η`. -/
theorem eq_sdeSolution_of_isSDESolution (hw : IsMartingaleDiffSeq ℱ P w)
    (hb : IsLipschitzSDEDriver ℱ P b σ L) {η : EuclideanSpace ℝ (Fin n)}
    {x : AdaptedPathL2 ℱ P (EuclideanSpace ℝ (Fin n))} (hx : IsSDESolution ℱ P w b σ η x) :
    x = sdeSolution hw hb η := by
  obtain ⟨hx0, hxk⟩ := (isSDESolution_iff_sliceL2 hw hb η x).mp hx
  obtain ⟨hs0, hsk⟩ := (isSDESolution_iff_sliceL2 hw hb η _).mp (sdeSolution_isSDESolution hw hb η)
  ext k : 1
  induction k using Fin.induction with
  | zero => rw [hx0, hs0]
  | succ k ih => rw [hxk k, hsk k, ih]

/-- Existence and uniqueness of an adapted $L^2$ solution to the forward
$\mathrm{S}\Delta\mathrm{E}$ under a unit-variance martingale difference sequence and Lipschitz
drivers. -/
theorem existsUnique_sde_solution (hw : IsMartingaleDiffSeq ℱ P w)
    (hb : IsLipschitzSDEDriver ℱ P b σ L) (η : EuclideanSpace ℝ (Fin n)) :
    ∃! x : AdaptedPathL2 ℱ P (EuclideanSpace ℝ (Fin n)), IsSDESolution ℱ P w b σ η x :=
  ⟨sdeSolution hw hb η, sdeSolution_isSDESolution hw hb η,
    fun _ hx ↦ eq_sdeSolution_of_isSDESolution hw hb hx⟩

end Probability

end LiftedForward

/-- Explicit positive constant $C(N, L) = 2 (1 + 4 L^2)^N$ for the forward
$\mathrm{S}\Delta\mathrm{E}$ stability and growth estimates, depending only on $N$ and $L$. -/
def sdeEstimateConst (N : ℕ) (L : ℝ) : ℝ := 2 * (1 + 4 * L ^ 2) ^ N

/-- Definitional formula for `sdeEstimateConst`. -/
theorem sdeEstimateConst_def (N : ℕ) (L : ℝ) :
    sdeEstimateConst N L = 2 * (1 + 4 * L ^ 2) ^ N := by rfl

/-- Strict positivity of `sdeEstimateConst N L`. -/
theorem sdeEstimateConst_pos (N : ℕ) (L : ℝ) : 0 < sdeEstimateConst N L := by
  rw [sdeEstimateConst_def]; positivity

section ForwardEstimates

variable {ℱ : Filtration (Fin N) mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
  {w : Fin N → Ω → ℝ}
  {b σ b_bar σ_bar : Fin N → Ω → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {L L_bar : ℝ}

/-- Slice-norm $L^2$ stability estimate for two forward $\mathrm{S}\Delta\mathrm{E}$ solutions,
with constant `sdeEstimateConst N L` depending only on `N` and `L`. -/
theorem sde_solution_sub_sq_le (hw : IsMartingaleDiffSeq ℱ P w)
    (hb : IsLipschitzSDEDriver ℱ P b σ L) (hb_bar : IsLipschitzSDEDriver ℱ P b_bar σ_bar L_bar)
    {η η_bar : EuclideanSpace ℝ (Fin n)}
    {x x_bar : AdaptedPathL2 ℱ P (EuclideanSpace ℝ (Fin n))}
    (hx : IsSDESolution ℱ P w b σ η x) (hx_bar : IsSDESolution ℱ P w b_bar σ_bar η_bar x_bar) :
    ‖x - x_bar‖ ^ 2 ≤
      sdeEstimateConst N L *
        (‖η - η_bar‖ ^ 2 +
          ∑ k : Fin N,
            (‖sdeDriftSliceL2 hb k (x_bar k.castSucc) -
                sdeDriftSliceL2 hb_bar k (x_bar k.castSucc)‖ ^ 2 +
             ‖sdeDiffSliceL2 hb k (x_bar k.castSucc) -
                sdeDiffSliceL2 hb_bar k (x_bar k.castSucc)‖ ^ 2)) := by
  obtain ⟨hx0, hxk⟩ := (isSDESolution_iff_sliceL2 hw hb η x).mp hx
  obtain ⟨hx_bar0, hx_bark⟩ := (isSDESolution_iff_sliceL2 hw hb_bar η_bar x_bar).mp hx_bar
  rw [norm_adaptedPathL2_sq]
  have ha0 : ‖(x - x_bar) 0‖ ^ 2 ≤ ‖η - η_bar‖ ^ 2 := by
    change ‖x 0 - x_bar 0‖ ^ 2 ≤ ‖η - η_bar‖ ^ 2
    rw [hx0, hx_bar0, ← sliceZeroIso_symm_apply, ← sliceZeroIso_symm_apply, ← map_sub,
      sliceZeroIso_symm_apply, norm_constSliceL2]
  have hstep : ∀ k : Fin N,
      ‖(x - x_bar) k.succ‖ ^ 2 ≤
        4 * L ^ 2 * ‖(x - x_bar) k.castSucc‖ ^ 2 +
          2 * (‖sdeDriftSliceL2 hb k (x_bar k.castSucc) -
                  sdeDriftSliceL2 hb_bar k (x_bar k.castSucc)‖ ^ 2 +
               ‖sdeDiffSliceL2 hb k (x_bar k.castSucc) -
                  sdeDiffSliceL2 hb_bar k (x_bar k.castSucc)‖ ^ 2) := fun k ↦ by
    let db := sdeDriftSliceL2 hb k (x k.castSucc) - sdeDriftSliceL2 hb_bar k (x_bar k.castSucc)
    let dσ := sdeDiffSliceL2 hb k (x k.castSucc) - sdeDiffSliceL2 hb_bar k (x_bar k.castSucc)
    have hdiff : x k.succ - x_bar k.succ =
        castSliceL2 ℱ P k.castSucc_le_succ db + mdsDiffusiveStepL2 ℱ P hw k dσ := by
      rw [hxk k, hx_bark k]; simp only [db, dσ, map_sub]; abel
    have hpyth : ‖(x - x_bar) k.succ‖ ^ 2 = ‖db‖ ^ 2 + ‖dσ‖ ^ 2 := by
      change ‖x k.succ - x_bar k.succ‖ ^ 2 = _
      rw [hdiff, norm_castSliceL2_add_mdsDiffusiveStepL2_sq]
    have hb_lip :
        ‖sdeDriftSliceL2 hb k (x k.castSucc) - sdeDriftSliceL2 hb k (x_bar k.castSucc)‖ ^ 2 ≤
          L ^ 2 * ‖x k.castSucc - x_bar k.castSucc‖ ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
        (norm_sdeDriftSliceL2_sub_le hb k (x k.castSucc) (x_bar k.castSucc)) 2
    have hσ_lip :
        ‖sdeDiffSliceL2 hb k (x k.castSucc) - sdeDiffSliceL2 hb k (x_bar k.castSucc)‖ ^ 2 ≤
          L ^ 2 * ‖x k.castSucc - x_bar k.castSucc‖ ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
        (norm_sdeDiffSliceL2_sub_le hb k (x k.castSucc) (x_bar k.castSucc)) 2
    have hb_sq := norm_sub_sq_le_of_mid (sdeDriftSliceL2 hb k (x k.castSucc))
      (sdeDriftSliceL2 hb k (x_bar k.castSucc)) (sdeDriftSliceL2 hb_bar k (x_bar k.castSucc))
      hb_lip
    have hσ_sq := norm_sub_sq_le_of_mid (sdeDiffSliceL2 hb k (x k.castSucc))
      (sdeDiffSliceL2 hb k (x_bar k.castSucc)) (sdeDiffSliceL2 hb_bar k (x_bar k.castSucc))
      hσ_lip
    change ‖(x - x_bar) k.succ‖ ^ 2 ≤ 4 * L ^ 2 * ‖x k.castSucc - x_bar k.castSucc‖ ^ 2 + _
    linarith
  rw [sdeEstimateConst_def]
  exact forward_gronwall_sum_le (by positivity) (sq_nonneg _) (fun _ ↦ sq_nonneg _)
    (fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) ha0 hstep

/-- Bochner-integral $L^2$ stability estimate for two forward $\mathrm{S}\Delta\mathrm{E}$
solutions, with constant `sdeEstimateConst N L` depending only on `N` and `L`. -/
theorem sde_solution_sub_sq_integral_le (hw : IsMartingaleDiffSeq ℱ P w)
    (hb : IsLipschitzSDEDriver ℱ P b σ L) (hb_bar : IsLipschitzSDEDriver ℱ P b_bar σ_bar L_bar)
    {η η_bar : EuclideanSpace ℝ (Fin n)}
    {x x_bar : AdaptedPathL2 ℱ P (EuclideanSpace ℝ (Fin n))}
    (hx : IsSDESolution ℱ P w b σ η x) (hx_bar : IsSDESolution ℱ P w b_bar σ_bar η_bar x_bar) :
    ∫ ω, ∑ k : Fin (N + 1),
        ‖((x k : MeasureTheory.Lp (EuclideanSpace ℝ (Fin n)) 2 P) :
            Ω → EuclideanSpace ℝ (Fin n)) ω -
          ((x_bar k : MeasureTheory.Lp (EuclideanSpace ℝ (Fin n)) 2 P) :
            Ω → EuclideanSpace ℝ (Fin n)) ω‖ ^ 2 ∂P ≤
      sdeEstimateConst N L *
        (‖η - η_bar‖ ^ 2 +
          ∫ ω, ∑ k : Fin N,
            (‖b k ω (((x_bar k.castSucc : MeasureTheory.Lp (EuclideanSpace ℝ (Fin n)) 2 P) :
                Ω → EuclideanSpace ℝ (Fin n)) ω) -
              b_bar k ω (((x_bar k.castSucc : MeasureTheory.Lp (EuclideanSpace ℝ (Fin n)) 2 P) :
                Ω → EuclideanSpace ℝ (Fin n)) ω)‖ ^ 2 +
             ‖σ k ω (((x_bar k.castSucc : MeasureTheory.Lp (EuclideanSpace ℝ (Fin n)) 2 P) :
                Ω → EuclideanSpace ℝ (Fin n)) ω) -
              σ_bar k ω (((x_bar k.castSucc : MeasureTheory.Lp (EuclideanSpace ℝ (Fin n)) 2 P) :
                Ω → EuclideanSpace ℝ (Fin n)) ω)‖ ^ 2) ∂P) := by
  have hmain := sde_solution_sub_sq_le hw hb hb_bar hx hx_bar
  rwa [norm_adaptedPathL2_sub_sq_eq_integral,
    sum_add_norm_sliceL2_sq_eq_integral
      (fun k ↦ sdeDriftSliceL2 hb k (x_bar k.castSucc) -
        sdeDriftSliceL2 hb_bar k (x_bar k.castSucc))
      (fun k ↦ sdeDiffSliceL2 hb k (x_bar k.castSucc) -
        sdeDiffSliceL2 hb_bar k (x_bar k.castSucc))
      (fun k ↦ sliceL2_sub_ae (coeFn_sdeDriftSliceL2 hb k _) (coeFn_sdeDriftSliceL2 hb_bar k _))
      (fun k ↦ sliceL2_sub_ae (coeFn_sdeDiffSliceL2 hb k _) (coeFn_sdeDiffSliceL2 hb_bar k _))]
    at hmain

/-- Slice-norm $L^2$ growth estimate for a forward $\mathrm{S}\Delta\mathrm{E}$ solution. -/
theorem sde_solution_sq_le (hw : IsMartingaleDiffSeq ℱ P w)
    (hb : IsLipschitzSDEDriver ℱ P b σ L) {η : EuclideanSpace ℝ (Fin n)}
    {x : AdaptedPathL2 ℱ P (EuclideanSpace ℝ (Fin n))} (hx : IsSDESolution ℱ P w b σ η x) :
    ‖x‖ ^ 2 ≤
      sdeEstimateConst N L *
        (‖η‖ ^ 2 + ∑ k : Fin N, (‖sdeDriftSliceL2 hb k 0‖ ^ 2 + ‖sdeDiffSliceL2 hb k 0‖ ^ 2)) := by
  have hb0 := isLipschitzSDEDriver_zero (n := n) ℱ P hb.1
  have hsub := sde_solution_sub_sq_le hw hb hb0 hx (isSDESolution_zero ℱ P w)
  have h1 : ∀ k, sdeDriftSliceL2 hb0 k ((0 : AdaptedPathL2 ℱ P _) k.castSucc) = 0 :=
    fun k ↦ sdeDriftSliceL2_zero hb0 k _
  have h2 : ∀ k, sdeDiffSliceL2 hb0 k ((0 : AdaptedPathL2 ℱ P _) k.castSucc) = 0 :=
    fun k ↦ sdeDiffSliceL2_zero hb0 k _
  simp_rw [h1, h2] at hsub
  simpa only [sub_zero, PiLp.zero_apply] using hsub

/-- Bochner-integral $L^2$ growth estimate for a forward $\mathrm{S}\Delta\mathrm{E}$ solution. -/
theorem sde_solution_sq_integral_le (hw : IsMartingaleDiffSeq ℱ P w)
    (hb : IsLipschitzSDEDriver ℱ P b σ L) {η : EuclideanSpace ℝ (Fin n)}
    {x : AdaptedPathL2 ℱ P (EuclideanSpace ℝ (Fin n))} (hx : IsSDESolution ℱ P w b σ η x) :
    ∫ ω, ∑ k : Fin (N + 1), ‖(x k : Lp (EuclideanSpace ℝ (Fin n)) 2 P) ω‖ ^ 2 ∂P ≤
      sdeEstimateConst N L *
        (‖η‖ ^ 2 + ∫ ω, ∑ k : Fin N, (‖b k ω 0‖ ^ 2 + ‖σ k ω 0‖ ^ 2) ∂P) := by
  have hmain := sde_solution_sq_le hw hb hx
  have hb0 : ∀ k : Fin N, ((sdeDriftSliceL2 hb k 0 : Lp (EuclideanSpace ℝ (Fin n)) 2 P) : Ω → _)
      =ᵐ[P] fun ω ↦ b k ω 0 := fun k ↦ by
    filter_upwards [coeFn_sdeDriftSliceL2 hb k 0,
      Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) 2 P] with ω h1 h0
    have h0' : (((0 : SliceL2 ℱ P k.castSucc (EuclideanSpace ℝ (Fin n))) :
        Lp (EuclideanSpace ℝ (Fin n)) 2 P) : Ω → _) ω = 0 := h0
    rw [h1, h0']
  have hσ0 : ∀ k : Fin N, ((sdeDiffSliceL2 hb k 0 : Lp (EuclideanSpace ℝ (Fin n)) 2 P) : Ω → _)
      =ᵐ[P] fun ω ↦ σ k ω 0 := fun k ↦ by
    filter_upwards [coeFn_sdeDiffSliceL2 hb k 0,
      Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) 2 P] with ω h1 h0
    have h0' : (((0 : SliceL2 ℱ P k.castSucc (EuclideanSpace ℝ (Fin n))) :
        Lp (EuclideanSpace ℝ (Fin n)) 2 P) : Ω → _) ω = 0 := h0
    rw [h1, h0']
  rwa [norm_adaptedPathL2_sq_eq_integral,
    sum_add_norm_sliceL2_sq_eq_integral (fun k ↦ sdeDriftSliceL2 hb k 0)
      (fun k ↦ sdeDiffSliceL2 hb k 0) hb0 hσ0] at hmain

end ForwardEstimates

end ForwardSDE

/-! ### 3. Backward Stochastic Difference Equation ($\mathrm{BS}\Delta\mathrm{E}$) -/

section BackwardBSDE

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N n : ℕ}

/-- Regularity and uniform Lipschitz predicate for backward $\mathrm{BS}\Delta\mathrm{E}$
drivers $f$. -/
def IsLipschitzBSDEDriver (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω)
    (f : Fin N → Ω → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n)) (L : ℝ) : Prop :=
  0 < L ∧
  (∀ k : Fin N, ∀ y' z' : EuclideanSpace ℝ (Fin n),
    AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] (fun ω ↦ f k ω y' z') P) ∧
  (∀ k : Fin N, MemLp (fun ω ↦ f k ω 0 0) 2 P) ∧
  (∀ k : Fin N, ∀ᵐ ω ∂P, ∀ y' y_bar' z' z_bar' : EuclideanSpace ℝ (Fin n),
    ‖f k ω y' z' - f k ω y_bar' z_bar'‖ ≤ L * (‖y' - y_bar'‖ + ‖z' - z_bar'‖))

/-- Definitional equality for `IsLipschitzBSDEDriver`. -/
theorem isLipschitzBSDEDriver_def (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω)
    (f : Fin N → Ω → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n)) (L : ℝ) :
    IsLipschitzBSDEDriver ℱ P f L =
      (0 < L ∧
       (∀ k : Fin N, ∀ y' z' : EuclideanSpace ℝ (Fin n),
         AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] (fun ω ↦ f k ω y' z') P) ∧
       (∀ k : Fin N, MemLp (fun ω ↦ f k ω 0 0) 2 P) ∧
       (∀ k : Fin N, ∀ᵐ ω ∂P, ∀ y' y_bar' z' z_bar' : EuclideanSpace ℝ (Fin n),
         ‖f k ω y' z' - f k ω y_bar' z_bar'‖ ≤ L * (‖y' - y_bar'‖ + ‖z' - z_bar'‖))) := by
  rfl

@[simp, grind =]
theorem isLipschitzBSDEDriver_iff (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω)
    (f : Fin N → Ω → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n)) (L : ℝ) :
    IsLipschitzBSDEDriver ℱ P f L ↔
      0 < L ∧
      (∀ k : Fin N, ∀ y' z' : EuclideanSpace ℝ (Fin n),
        AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] (fun ω ↦ f k ω y' z') P) ∧
      (∀ k : Fin N, MemLp (fun ω ↦ f k ω 0 0) 2 P) ∧
      (∀ k : Fin N, ∀ᵐ ω ∂P, ∀ y' y_bar' z' z_bar' : EuclideanSpace ℝ (Fin n),
        ‖f k ω y' z' - f k ω y_bar' z_bar'‖ ≤ L * (‖y' - y_bar'‖ + ‖z' - z_bar'‖)) := by
  rfl

/-- The zero backward driver satisfies `IsLipschitzBSDEDriver` for every `L > 0`. -/
theorem isLipschitzBSDEDriver_zero (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω)
    {L : ℝ} (hL : 0 < L) :
    IsLipschitzBSDEDriver ℱ P
      (0 : Fin N → Ω → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin n)) L :=
  ⟨hL, fun _ _ _ ↦ stronglyMeasurable_zero.aestronglyMeasurable, fun _ ↦ MemLp.zero,
   fun _ ↦ ae_of_all P fun _ _ _ _ _ ↦ by
     simp only [Pi.zero_apply, sub_self, norm_zero]
     exact mul_nonneg hL.le (add_nonneg (norm_nonneg _) (norm_nonneg _))⟩

section StepProjections

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Backward conditional expectation step
$y'_{k+1} = \mathbb{E}[y_{k+1} \mid \mathcal{F}_{k-1}]$ along an `AdaptedPathL2` process. -/
noncomputable def bsdeCondExp (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω)
    (y : AdaptedPathL2 ℱ P H) (k : Fin N) : SliceL2 ℱ P k.castSucc H :=
  condExpStepL2 ℱ P k (y k.succ)

/-- Definitional formula for `bsdeCondExp`. -/
theorem bsdeCondExp_def (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω) :
    bsdeCondExp (H := H) ℱ P = fun y k ↦ condExpStepL2 ℱ P k (y k.succ) := by rfl

@[simp, grind =]
theorem bsdeCondExp_apply (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω)
    (y : AdaptedPathL2 ℱ P H) (k : Fin N) :
    bsdeCondExp ℱ P y k = condExpStepL2 ℱ P k (y k.succ) := by rfl

/-- Backward conditional covariance step
$z'_{k+1} = \mathbb{E}[y_{k+1} w_k \mid \mathcal{F}_{k-1}]$ along an `AdaptedPathL2` process. -/
noncomputable def bsdeCondCov (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω)
    [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ} (hw : IsMartingaleDiffSeq ℱ P w)
    (y : AdaptedPathL2 ℱ P H) (k : Fin N) : SliceL2 ℱ P k.castSucc H :=
  mdsCondCovStepL2 ℱ P hw k (y k.succ)

/-- Definitional formula for `bsdeCondCov`. -/
theorem bsdeCondCov_def (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω)
    [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ} (hw : IsMartingaleDiffSeq ℱ P w) :
    bsdeCondCov (H := H) ℱ P hw = fun y k ↦ mdsCondCovStepL2 ℱ P hw k (y k.succ) := by rfl

@[simp, grind =]
theorem bsdeCondCov_apply (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω)
    [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ} (hw : IsMartingaleDiffSeq ℱ P w)
    (y : AdaptedPathL2 ℱ P H) (k : Fin N) :
    bsdeCondCov ℱ P hw y k = mdsCondCovStepL2 ℱ P hw k (y k.succ) := by rfl

end StepProjections

/-- Solution predicate for the backward stochastic difference equation
$y_N = \xi$, $y_k = f(k + 1, y'_{k+1}, z'_{k+1})$ in `AdaptedPathL2`. -/
def IsBSDESolution (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω) (w : Fin N → Ω → ℝ)
    (f : Fin N → Ω → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n))
    (ξ : TerminalL2 ℱ P (EuclideanSpace ℝ (Fin n)))
    (y : AdaptedPathL2 ℱ P (EuclideanSpace ℝ (Fin n))) : Prop :=
  y (Fin.last N) = ξ ∧
  ∀ k : Fin N,
    (((y k.castSucc : Lp (EuclideanSpace ℝ (Fin n)) 2 P) : Ω → _) =ᵐ[P]
      fun ω ↦ f k ω
        (P[((y k.succ : Lp (EuclideanSpace ℝ (Fin n)) 2 P) : Ω → _) |
          shiftedFiltration ℱ k.castSucc] ω)
        (P[fun ω' ↦ w k ω' • (y k.succ : Lp (EuclideanSpace ℝ (Fin n)) 2 P) ω' |
          shiftedFiltration ℱ k.castSucc] ω))

/-- Definitional equality for `IsBSDESolution`. -/
theorem isBSDESolution_def (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω) (w : Fin N → Ω → ℝ)
    (f : Fin N → Ω → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n))
    (ξ : TerminalL2 ℱ P (EuclideanSpace ℝ (Fin n)))
    (y : AdaptedPathL2 ℱ P (EuclideanSpace ℝ (Fin n))) :
    IsBSDESolution ℱ P w f ξ y =
      (y (Fin.last N) = ξ ∧
       ∀ k : Fin N, (((y k.castSucc : Lp (EuclideanSpace ℝ (Fin n)) 2 P) : Ω → _) =ᵐ[P]
         fun ω ↦ f k ω
           (P[((y k.succ : Lp (EuclideanSpace ℝ (Fin n)) 2 P) : Ω → _) |
             shiftedFiltration ℱ k.castSucc] ω)
           (P[fun ω' ↦ w k ω' • (y k.succ : Lp (EuclideanSpace ℝ (Fin n)) 2 P) ω' |
             shiftedFiltration ℱ k.castSucc] ω))) := by
  rfl

@[simp, grind =]
theorem isBSDESolution_iff (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω) (w : Fin N → Ω → ℝ)
    (f : Fin N → Ω → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n))
    (ξ : TerminalL2 ℱ P (EuclideanSpace ℝ (Fin n)))
    (y : AdaptedPathL2 ℱ P (EuclideanSpace ℝ (Fin n))) :
    IsBSDESolution ℱ P w f ξ y ↔
      y (Fin.last N) = ξ ∧
      ∀ k : Fin N, (((y k.castSucc : Lp (EuclideanSpace ℝ (Fin n)) 2 P) : Ω → _) =ᵐ[P]
        fun ω ↦ f k ω
          (P[((y k.succ : Lp (EuclideanSpace ℝ (Fin n)) 2 P) : Ω → _) |
            shiftedFiltration ℱ k.castSucc] ω)
          (P[fun ω' ↦ w k ω' • (y k.succ : Lp (EuclideanSpace ℝ (Fin n)) 2 P) ω' |
            shiftedFiltration ℱ k.castSucc] ω)) := by
  rfl

private lemma isBSDESolution_zero (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω)
    (w : Fin N → Ω → ℝ) :
    IsBSDESolution ℱ P w
      (0 : Fin N → Ω → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin n)) 0 0 :=
  ⟨rfl, fun _ ↦ Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) 2 P⟩

section LiftedBackward

variable {ℱ : Filtration (Fin N) mΩ} {P : Measure Ω}
  {f : Fin N → Ω → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n)} {L : ℝ}

private lemma bsde_uncurry_lip (hf : IsLipschitzBSDEDriver ℱ P f L) (k : Fin N) :
    ∀ᵐ ω ∂P, ∀ p₁ p₂ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      ‖f k ω p₁.1 p₁.2 - f k ω p₂.1 p₂.2‖ ≤ (2 * L) * ‖p₁ - p₂‖ := by
  filter_upwards [hf.2.2.2 k] with ω hω p₁ p₂
  calc
    ‖f k ω p₁.1 p₁.2 - f k ω p₂.1 p₂.2‖ ≤ L * (‖p₁.1 - p₂.1‖ + ‖p₁.2 - p₂.2‖) :=
      hω p₁.1 p₂.1 p₁.2 p₂.2
    _ ≤ L * (‖p₁ - p₂‖ + ‖p₁ - p₂‖) :=
      mul_le_mul_of_nonneg_left (add_le_add (norm_fst_le (p₁ - p₂)) (norm_snd_le (p₁ - p₂)))
        hf.1.le
    _ = (2 * L) * ‖p₁ - p₂‖ := by ring

private lemma memLp_two_prod_sliceL2 {j : Fin (N + 1)}
    (u v : SliceL2 ℱ P j (EuclideanSpace ℝ (Fin n))) :
    MemLp (fun ω ↦ ((u : Lp (EuclideanSpace ℝ (Fin n)) 2 P) ω,
      (v : Lp (EuclideanSpace ℝ (Fin n)) 2 P) ω)) 2 P := by
  let uLp : Lp (EuclideanSpace ℝ (Fin n)) 2 P := u
  let vLp : Lp (EuclideanSpace ℝ (Fin n)) 2 P := v
  refine ((Lp.memLp uLp).norm.add (Lp.memLp vLp).norm).mono'
    ((Lp.aestronglyMeasurable uLp).prodMk (Lp.aestronglyMeasurable vLp))
    (ae_of_all P fun _ ↦ max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Superposition lift of the backward driver $(y', z') \mapsto f(k + 1, y', z')$ onto pairs of
adapted $L^2$ slices in `SliceL2 ℱ P k.castSucc (EuclideanSpace ℝ (Fin n))`. -/
noncomputable def bsdeDriverSliceL2 (hf : IsLipschitzBSDEDriver ℱ P f L) (k : Fin N)
    (u v : SliceL2 ℱ P k.castSucc (EuclideanSpace ℝ (Fin n))) :
    SliceL2 ℱ P k.castSucc (EuclideanSpace ℝ (Fin n)) :=
  let hmeas := aestronglyMeasurable_comp_of_lipschitz
    (g := fun ω (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦ f k ω p.1 p.2)
    (fun p ↦ hf.2.1 k p.1 p.2) (bsde_uncurry_lip hf k)
    ((lpMeas.aestronglyMeasurable u).prodMk (lpMeas.aestronglyMeasurable v))
  let hLp := memLp_two_comp_of_lipschitz ((shiftedFiltration ℱ).le k.castSucc)
    (g := fun ω (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦ f k ω p.1 p.2)
    (fun p ↦ hf.2.1 k p.1 p.2) (hf.2.2.1 k) (bsde_uncurry_lip hf k)
    ((lpMeas.aestronglyMeasurable u).prodMk (lpMeas.aestronglyMeasurable v))
    (memLp_two_prod_sliceL2 u v)
  ⟨hLp.toLp (fun ω ↦ f k ω ((u : Lp (EuclideanSpace ℝ (Fin n)) 2 P) ω)
      ((v : Lp (EuclideanSpace ℝ (Fin n)) 2 P) ω)),
    mem_lpMeas_iff_aestronglyMeasurable.mpr (hmeas.congr hLp.coeFn_toLp.symm)⟩

/-- Almost-everywhere evaluation of `bsdeDriverSliceL2`. -/
theorem coeFn_bsdeDriverSliceL2 (hf : IsLipschitzBSDEDriver ℱ P f L) (k : Fin N)
    (u v : SliceL2 ℱ P k.castSucc (EuclideanSpace ℝ (Fin n))) :
    ((bsdeDriverSliceL2 hf k u v : Lp (EuclideanSpace ℝ (Fin n)) 2 P) : Ω → _) =ᵐ[P]
      fun ω ↦ f k ω ((u : Lp (EuclideanSpace ℝ (Fin n)) 2 P) ω)
        ((v : Lp (EuclideanSpace ℝ (Fin n)) 2 P) ω) :=
  (memLp_two_comp_of_lipschitz ((shiftedFiltration ℱ).le k.castSucc)
    (g := fun ω (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦ f k ω p.1 p.2)
    (fun p ↦ hf.2.1 k p.1 p.2) (hf.2.2.1 k) (bsde_uncurry_lip hf k)
    ((lpMeas.aestronglyMeasurable u).prodMk (lpMeas.aestronglyMeasurable v))
    (memLp_two_prod_sliceL2 u v)).coeFn_toLp

/-- Squared-norm Lipschitz bound for `bsdeDriverSliceL2` on `SliceL2`. -/
theorem norm_bsdeDriverSliceL2_sub_sq_le (hf : IsLipschitzBSDEDriver ℱ P f L) (k : Fin N)
    (u₁ u₂ v₁ v₂ : SliceL2 ℱ P k.castSucc (EuclideanSpace ℝ (Fin n))) :
    ‖bsdeDriverSliceL2 hf k u₁ v₁ - bsdeDriverSliceL2 hf k u₂ v₂‖ ^ 2 ≤
      2 * L ^ 2 * (‖u₁ - u₂‖ ^ 2 + ‖v₁ - v₂‖ ^ 2) := by
  have hd_ae := sliceL2_sub_ae (coeFn_bsdeDriverSliceL2 hf k u₁ v₁)
    (coeFn_bsdeDriverSliceL2 hf k u₂ v₂)
  have hu_ae : (((u₁ - u₂ : SliceL2 ℱ P k.castSucc (EuclideanSpace ℝ (Fin n))) :
      Lp (EuclideanSpace ℝ (Fin n)) 2 P) : Ω → _) =ᵐ[P]
        fun ω ↦ (u₁ : Lp (EuclideanSpace ℝ (Fin n)) 2 P) ω -
          (u₂ : Lp (EuclideanSpace ℝ (Fin n)) 2 P) ω :=
    sliceL2_sub_ae EventuallyEq.rfl EventuallyEq.rfl
  have hv_ae : (((v₁ - v₂ : SliceL2 ℱ P k.castSucc (EuclideanSpace ℝ (Fin n))) :
      Lp (EuclideanSpace ℝ (Fin n)) 2 P) : Ω → _) =ᵐ[P]
        fun ω ↦ (v₁ : Lp (EuclideanSpace ℝ (Fin n)) 2 P) ω -
          (v₂ : Lp (EuclideanSpace ℝ (Fin n)) 2 P) ω :=
    sliceL2_sub_ae EventuallyEq.rfl EventuallyEq.rfl
  rw [norm_sliceL2_sq_eq_integral_of_ae _ hd_ae, norm_sliceL2_sq_eq_integral_of_ae _ hu_ae,
    norm_sliceL2_sq_eq_integral_of_ae _ hv_ae,
    ← integral_add (integrable_sq_norm_of_sliceL2_ae _ hu_ae)
      (integrable_sq_norm_of_sliceL2_ae _ hv_ae),
    ← integral_const_mul]
  refine integral_mono_ae (integrable_sq_norm_of_sliceL2_ae _ hd_ae)
    (((integrable_sq_norm_of_sliceL2_ae _ hu_ae).add
      (integrable_sq_norm_of_sliceL2_ae _ hv_ae)).const_mul (2 * L ^ 2)) ?_
  filter_upwards [hf.2.2.2 k] with ω hlip
  have hsq := pow_le_pow_left₀ (norm_nonneg _)
    (hlip ((u₁ : Lp (EuclideanSpace ℝ (Fin n)) 2 P) ω)
      ((u₂ : Lp (EuclideanSpace ℝ (Fin n)) 2 P) ω)
      ((v₁ : Lp (EuclideanSpace ℝ (Fin n)) 2 P) ω)
      ((v₂ : Lp (EuclideanSpace ℝ (Fin n)) 2 P) ω)) 2
  rw [mul_pow] at hsq
  set a := ‖(u₁ : Lp (EuclideanSpace ℝ (Fin n)) 2 P) ω -
    (u₂ : Lp (EuclideanSpace ℝ (Fin n)) 2 P) ω‖
  set b := ‖(v₁ : Lp (EuclideanSpace ℝ (Fin n)) 2 P) ω -
    (v₂ : Lp (EuclideanSpace ℝ (Fin n)) 2 P) ω‖
  have hab : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
  linarith [mul_le_mul_of_nonneg_left hab (sq_nonneg L)]

private lemma bsdeDriverSliceL2_zero (hf0 : IsLipschitzBSDEDriver ℱ P
    (0 : Fin N → Ω → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n)) L)
    (k : Fin N) (u v : SliceL2 ℱ P k.castSucc (EuclideanSpace ℝ (Fin n))) :
    bsdeDriverSliceL2 hf0 k u v = 0 :=
  sliceL2_ext_ae.mpr <| (coeFn_bsdeDriverSliceL2 hf0 k u v).trans
    (Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) 2 P).symm

section Probability

variable [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}

/-- Equivalent `SliceL2` backward recursion characterization of `IsBSDESolution` under a
martingale difference noise sequence and Lipschitz driver. -/
theorem isBSDESolution_iff_sliceL2 (hw : IsMartingaleDiffSeq ℱ P w)
    (hf : IsLipschitzBSDEDriver ℱ P f L)
    (ξ : TerminalL2 ℱ P (EuclideanSpace ℝ (Fin n)))
    (y : AdaptedPathL2 ℱ P (EuclideanSpace ℝ (Fin n))) :
    IsBSDESolution ℱ P w f ξ y ↔
      y (Fin.last N) = ξ ∧
      ∀ k : Fin N,
        y k.castSucc = bsdeDriverSliceL2 hf k (bsdeCondExp ℱ P y k) (bsdeCondCov ℱ P hw y k) := by
  rw [isBSDESolution_iff]
  have hstep : ∀ k : Fin N,
      ((bsdeDriverSliceL2 hf k (bsdeCondExp ℱ P y k) (bsdeCondCov ℱ P hw y k) :
          Lp (EuclideanSpace ℝ (Fin n)) 2 P) : Ω → _) =ᵐ[P]
        fun ω ↦ f k ω
          (P[((y k.succ : Lp (EuclideanSpace ℝ (Fin n)) 2 P) : Ω → _) |
            shiftedFiltration ℱ k.castSucc] ω)
          (P[fun ω' ↦ w k ω' • (y k.succ : Lp (EuclideanSpace ℝ (Fin n)) 2 P) ω' |
            shiftedFiltration ℱ k.castSucc] ω) := fun k ↦ by
    filter_upwards [coeFn_bsdeDriverSliceL2 hf k (bsdeCondExp ℱ P y k) (bsdeCondCov ℱ P hw y k),
      coeFn_condExpStepL2 ℱ P k (y k.succ),
      coeFn_mdsCondCovStepL2 ℱ P hw k (y k.succ)] with ω hfω hyω hzω
    simp only [bsdeCondExp_apply, bsdeCondCov_apply] at hfω ⊢
    rw [hfω, hyω, hzω]
  exact and_congr Iff.rfl ⟨fun hk k ↦ sliceL2_ext_ae.mpr ((hk k).trans (hstep k).symm),
    fun hk k ↦ (sliceL2_ext_ae.mp (hk k)).trans (hstep k)⟩

/-- Explicit adapted $L^2$ path solving the backward $\mathrm{BS}\Delta\mathrm{E}$, constructed
by backward induction over `Fin (N + 1)` via `Fin.reverseInduction`. -/
noncomputable def bsdeSolution (hw : IsMartingaleDiffSeq ℱ P w)
    (hf : IsLipschitzBSDEDriver ℱ P f L)
    (ξ : TerminalL2 ℱ P (EuclideanSpace ℝ (Fin n))) :
    AdaptedPathL2 ℱ P (EuclideanSpace ℝ (Fin n)) :=
  WithLp.toLp 2 <|
    Fin.reverseInduction (motive := fun k ↦ SliceL2 ℱ P k (EuclideanSpace ℝ (Fin n))) ξ
      fun k yk1 ↦
        bsdeDriverSliceL2 hf k (condExpStepL2 ℱ P k yk1) (mdsCondCovStepL2 ℱ P hw k yk1)

/-- `bsdeSolution hw hf ξ` satisfies `IsBSDESolution`. -/
theorem bsdeSolution_isBSDESolution (hw : IsMartingaleDiffSeq ℱ P w)
    (hf : IsLipschitzBSDEDriver ℱ P f L)
    (ξ : TerminalL2 ℱ P (EuclideanSpace ℝ (Fin n))) :
    IsBSDESolution ℱ P w f ξ (bsdeSolution hw hf ξ) := by
  rw [isBSDESolution_iff_sliceL2 hw hf]
  exact ⟨by simp [bsdeSolution], fun k ↦ by simp [bsdeSolution]⟩

/-- Any solution of `IsBSDESolution` coincides with `bsdeSolution hw hf ξ`. -/
theorem eq_bsdeSolution_of_isBSDESolution (hw : IsMartingaleDiffSeq ℱ P w)
    (hf : IsLipschitzBSDEDriver ℱ P f L)
    {ξ : TerminalL2 ℱ P (EuclideanSpace ℝ (Fin n))}
    {y : AdaptedPathL2 ℱ P (EuclideanSpace ℝ (Fin n))}
    (hy : IsBSDESolution ℱ P w f ξ y) :
    y = bsdeSolution hw hf ξ := by
  obtain ⟨hyN, hyk⟩ := (isBSDESolution_iff_sliceL2 hw hf ξ y).mp hy
  obtain ⟨hsN, hsk⟩ :=
    (isBSDESolution_iff_sliceL2 hw hf ξ _).mp (bsdeSolution_isBSDESolution hw hf ξ)
  ext k : 1
  induction k using Fin.reverseInduction with
  | last => rw [hyN, hsN]
  | cast k ih =>
    rw [hyk k, hsk k]
    simp only [bsdeCondExp_apply, bsdeCondCov_apply, ih]

/-- Existence and uniqueness of an adapted $L^2$ solution to the backward
$\mathrm{BS}\Delta\mathrm{E}$ under a unit-variance martingale difference sequence and Lipschitz
driver. -/
theorem existsUnique_bsde_solution (hw : IsMartingaleDiffSeq ℱ P w)
    (hf : IsLipschitzBSDEDriver ℱ P f L)
    (ξ : TerminalL2 ℱ P (EuclideanSpace ℝ (Fin n))) :
    ∃! y : AdaptedPathL2 ℱ P (EuclideanSpace ℝ (Fin n)), IsBSDESolution ℱ P w f ξ y :=
  ⟨bsdeSolution hw hf ξ, bsdeSolution_isBSDESolution hw hf ξ,
    fun _ hy ↦ eq_bsdeSolution_of_isBSDESolution hw hf hy⟩

end Probability

end LiftedBackward

/-- Explicit positive constant $C(N, L) = 2 (1 + 8 L^2)^N$ for the backward
$\mathrm{BS}\Delta\mathrm{E}$ stability and growth estimates, depending only on $N$ and $L$. -/
def bsdeEstimateConst (N : ℕ) (L : ℝ) : ℝ := 2 * (1 + 8 * L ^ 2) ^ N

/-- Definitional formula for `bsdeEstimateConst`. -/
theorem bsdeEstimateConst_def (N : ℕ) (L : ℝ) :
    bsdeEstimateConst N L = 2 * (1 + 8 * L ^ 2) ^ N := by rfl

/-- Strict positivity of `bsdeEstimateConst N L`. -/
theorem bsdeEstimateConst_pos (N : ℕ) (L : ℝ) : 0 < bsdeEstimateConst N L := by
  rw [bsdeEstimateConst_def]; positivity

section BackwardEstimates

variable {ℱ : Filtration (Fin N) mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
  {w : Fin N → Ω → ℝ}
  {f f_bar : Fin N → Ω → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n)} {L L_bar : ℝ}

/-- Slice-norm $L^2$ stability estimate for two backward $\mathrm{BS}\Delta\mathrm{E}$ solutions,
with constant `bsdeEstimateConst N L` depending only on `N` and `L`. -/
theorem bsde_solution_sub_sq_le (hw : IsMartingaleDiffSeq ℱ P w)
    (hf : IsLipschitzBSDEDriver ℱ P f L) (hf_bar : IsLipschitzBSDEDriver ℱ P f_bar L_bar)
    {ξ ξ_bar : TerminalL2 ℱ P (EuclideanSpace ℝ (Fin n))}
    {y y_bar : AdaptedPathL2 ℱ P (EuclideanSpace ℝ (Fin n))}
    (hy : IsBSDESolution ℱ P w f ξ y) (hy_bar : IsBSDESolution ℱ P w f_bar ξ_bar y_bar) :
    ‖y - y_bar‖ ^ 2 ≤
      bsdeEstimateConst N L *
        (‖ξ - ξ_bar‖ ^ 2 +
          ∑ k : Fin N,
            ‖bsdeDriverSliceL2 hf k (bsdeCondExp ℱ P y_bar k) (bsdeCondCov ℱ P hw y_bar k) -
              bsdeDriverSliceL2 hf_bar k (bsdeCondExp ℱ P y_bar k)
                (bsdeCondCov ℱ P hw y_bar k)‖ ^ 2) := by
  obtain ⟨hyN, hyk⟩ := (isBSDESolution_iff_sliceL2 hw hf ξ y).mp hy
  obtain ⟨hy_barN, hy_bark⟩ := (isBSDESolution_iff_sliceL2 hw hf_bar ξ_bar y_bar).mp hy_bar
  rw [norm_adaptedPathL2_sq]
  have hlast : ‖(y - y_bar) (Fin.last N)‖ ^ 2 ≤ ‖ξ - ξ_bar‖ ^ 2 := by
    change ‖y (Fin.last N) - y_bar (Fin.last N)‖ ^ 2 ≤ ‖ξ - ξ_bar‖ ^ 2
    rw [hyN, hy_barN]
  have hstep : ∀ k : Fin N,
      ‖(y - y_bar) k.castSucc‖ ^ 2 ≤
        8 * L ^ 2 * ‖(y - y_bar) k.succ‖ ^ 2 +
          2 * ‖bsdeDriverSliceL2 hf k (bsdeCondExp ℱ P y_bar k) (bsdeCondCov ℱ P hw y_bar k) -
                bsdeDriverSliceL2 hf_bar k (bsdeCondExp ℱ P y_bar k)
                  (bsdeCondCov ℱ P hw y_bar k)‖ ^ 2 := fun k ↦ by
    let y' := bsdeCondExp ℱ P y k
    let y_bar' := bsdeCondExp ℱ P y_bar k
    let z' := bsdeCondCov ℱ P hw y k
    let z_bar' := bsdeCondCov ℱ P hw y_bar k
    have hy'_le : ‖y' - y_bar'‖ ^ 2 ≤ ‖y k.succ - y_bar k.succ‖ ^ 2 := by
      have h1 : y' - y_bar' = condExpStepL2 ℱ P k (y k.succ - y_bar k.succ) := by
        simp [y', y_bar', map_sub]
      rw [h1]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_condExpStepL2_le ℱ P k _) 2
    have hz'_le : ‖z' - z_bar'‖ ^ 2 ≤ ‖y k.succ - y_bar k.succ‖ ^ 2 := by
      have h1 : z' - z_bar' = mdsCondCovStepL2 ℱ P hw k (y k.succ - y_bar k.succ) := by
        simp [z', z_bar', map_sub]
      rw [h1]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_mdsCondCovStepL2_le ℱ P hw k _) 2
    have hlip :
        ‖bsdeDriverSliceL2 hf k y' z' - bsdeDriverSliceL2 hf k y_bar' z_bar'‖ ^ 2 ≤
          4 * L ^ 2 * ‖y k.succ - y_bar k.succ‖ ^ 2 :=
      (norm_bsdeDriverSliceL2_sub_sq_le hf k y' y_bar' z' z_bar').trans <| by
        have hsum : ‖y' - y_bar'‖ ^ 2 + ‖z' - z_bar'‖ ^ 2 ≤ 2 * ‖y k.succ - y_bar k.succ‖ ^ 2 :=
          by linarith
        linarith [mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2 * L ^ 2)]
    have hmid := norm_sub_sq_le_of_mid (bsdeDriverSliceL2 hf k y' z')
      (bsdeDriverSliceL2 hf k y_bar' z_bar') (bsdeDriverSliceL2 hf_bar k y_bar' z_bar') hlip
    change ‖y k.castSucc - y_bar k.castSucc‖ ^ 2 ≤ 8 * L ^ 2 * ‖y k.succ - y_bar k.succ‖ ^ 2 + _
    rw [hyk k, hy_bark k]
    linarith
  rw [bsdeEstimateConst_def]
  exact backward_gronwall_sum_le (by positivity) (sq_nonneg _) (fun _ ↦ sq_nonneg _)
    (fun _ ↦ sq_nonneg _) hlast hstep

/-- Bochner-integral $L^2$ stability estimate for two backward $\mathrm{BS}\Delta\mathrm{E}$
solutions, with constant `bsdeEstimateConst N L` depending only on `N` and `L`. -/
theorem bsde_solution_sub_sq_integral_le (hw : IsMartingaleDiffSeq ℱ P w)
    (hf : IsLipschitzBSDEDriver ℱ P f L) (hf_bar : IsLipschitzBSDEDriver ℱ P f_bar L_bar)
    {ξ ξ_bar : TerminalL2 ℱ P (EuclideanSpace ℝ (Fin n))}
    {y y_bar : AdaptedPathL2 ℱ P (EuclideanSpace ℝ (Fin n))}
    (hy : IsBSDESolution ℱ P w f ξ y) (hy_bar : IsBSDESolution ℱ P w f_bar ξ_bar y_bar) :
    ∫ ω, ∑ k : Fin (N + 1),
        ‖(y k : Lp (EuclideanSpace ℝ (Fin n)) 2 P) ω -
          (y_bar k : Lp (EuclideanSpace ℝ (Fin n)) 2 P) ω‖ ^ 2 ∂P ≤
      bsdeEstimateConst N L *
        ((∫ ω, ‖(ξ : Lp (EuclideanSpace ℝ (Fin n)) 2 P) ω -
            (ξ_bar : Lp (EuclideanSpace ℝ (Fin n)) 2 P) ω‖ ^ 2 ∂P) +
          ∫ ω, ∑ k : Fin N,
            ‖f k ω
                (P[((y_bar k.succ : Lp (EuclideanSpace ℝ (Fin n)) 2 P) : Ω → _) |
                  shiftedFiltration ℱ k.castSucc] ω)
                (P[fun ω' ↦ w k ω' • (y_bar k.succ : Lp (EuclideanSpace ℝ (Fin n)) 2 P) ω' |
                  shiftedFiltration ℱ k.castSucc] ω) -
              f_bar k ω
                (P[((y_bar k.succ : Lp (EuclideanSpace ℝ (Fin n)) 2 P) : Ω → _) |
                  shiftedFiltration ℱ k.castSucc] ω)
                (P[fun ω' ↦ w k ω' • (y_bar k.succ : Lp (EuclideanSpace ℝ (Fin n)) 2 P) ω' |
                  shiftedFiltration ℱ k.castSucc] ω)‖ ^ 2 ∂P) := by
  have hmain := bsde_solution_sub_sq_le hw hf hf_bar hy hy_bar
  have hf_ae : ∀ k : Fin N,
      (((bsdeDriverSliceL2 hf k (bsdeCondExp ℱ P y_bar k) (bsdeCondCov ℱ P hw y_bar k) -
          bsdeDriverSliceL2 hf_bar k (bsdeCondExp ℱ P y_bar k) (bsdeCondCov ℱ P hw y_bar k) :
            SliceL2 ℱ P k.castSucc (EuclideanSpace ℝ (Fin n))) :
          Lp (EuclideanSpace ℝ (Fin n)) 2 P) : Ω → _) =ᵐ[P]
        fun ω ↦
          f k ω
              (P[((y_bar k.succ : Lp (EuclideanSpace ℝ (Fin n)) 2 P) : Ω → _) |
                shiftedFiltration ℱ k.castSucc] ω)
              (P[fun ω' ↦ w k ω' • (y_bar k.succ : Lp (EuclideanSpace ℝ (Fin n)) 2 P) ω' |
                shiftedFiltration ℱ k.castSucc] ω) -
            f_bar k ω
              (P[((y_bar k.succ : Lp (EuclideanSpace ℝ (Fin n)) 2 P) : Ω → _) |
                shiftedFiltration ℱ k.castSucc] ω)
              (P[fun ω' ↦ w k ω' • (y_bar k.succ : Lp (EuclideanSpace ℝ (Fin n)) 2 P) ω' |
                shiftedFiltration ℱ k.castSucc] ω) := fun k ↦ by
    filter_upwards [sliceL2_sub_ae
        (coeFn_bsdeDriverSliceL2 hf k (bsdeCondExp ℱ P y_bar k) (bsdeCondCov ℱ P hw y_bar k))
        (coeFn_bsdeDriverSliceL2 hf_bar k (bsdeCondExp ℱ P y_bar k)
          (bsdeCondCov ℱ P hw y_bar k)),
      coeFn_condExpStepL2 ℱ P k (y_bar k.succ),
      coeFn_mdsCondCovStepL2 ℱ P hw k (y_bar k.succ)] with ω hsub hyω hzω
    simp only [bsdeCondExp_apply, bsdeCondCov_apply] at hsub ⊢
    rw [hsub, hyω, hzω]
  rwa [norm_adaptedPathL2_sub_sq_eq_integral,
    norm_sliceL2_sq_eq_integral_of_ae (ξ - ξ_bar)
      (sliceL2_sub_ae EventuallyEq.rfl EventuallyEq.rfl),
    sum_norm_sliceL2_sq_eq_integral _ hf_ae] at hmain

/-- Slice-norm $L^2$ growth estimate for a backward $\mathrm{BS}\Delta\mathrm{E}$ solution. -/
theorem bsde_solution_sq_le (hw : IsMartingaleDiffSeq ℱ P w)
    (hf : IsLipschitzBSDEDriver ℱ P f L)
    {ξ : TerminalL2 ℱ P (EuclideanSpace ℝ (Fin n))}
    {y : AdaptedPathL2 ℱ P (EuclideanSpace ℝ (Fin n))} (hy : IsBSDESolution ℱ P w f ξ y) :
    ‖y‖ ^ 2 ≤
      bsdeEstimateConst N L * (‖ξ‖ ^ 2 + ∑ k : Fin N, ‖bsdeDriverSliceL2 hf k 0 0‖ ^ 2) := by
  have hf0 := isLipschitzBSDEDriver_zero (n := n) ℱ P hf.1
  have hsub := bsde_solution_sub_sq_le hw hf hf0 hy (isBSDESolution_zero ℱ P w)
  have h0 : ∀ k, bsdeDriverSliceL2 hf0 k
      (bsdeCondExp ℱ P (0 : AdaptedPathL2 ℱ P _) k)
      (bsdeCondCov ℱ P hw (0 : AdaptedPathL2 ℱ P _) k) = 0 :=
    fun k ↦ bsdeDriverSliceL2_zero hf0 k _ _
  simp_rw [h0] at hsub
  simpa only [sub_zero, bsdeCondExp_apply, bsdeCondCov_apply, PiLp.zero_apply, map_zero] using hsub

/-- Bochner-integral $L^2$ growth estimate for a backward $\mathrm{BS}\Delta\mathrm{E}$ solution. -/
theorem bsde_solution_sq_integral_le (hw : IsMartingaleDiffSeq ℱ P w)
    (hf : IsLipschitzBSDEDriver ℱ P f L)
    {ξ : TerminalL2 ℱ P (EuclideanSpace ℝ (Fin n))}
    {y : AdaptedPathL2 ℱ P (EuclideanSpace ℝ (Fin n))} (hy : IsBSDESolution ℱ P w f ξ y) :
    ∫ ω, ∑ k : Fin (N + 1), ‖(y k : Lp (EuclideanSpace ℝ (Fin n)) 2 P) ω‖ ^ 2 ∂P ≤
      bsdeEstimateConst N L *
        ((∫ ω, ‖(ξ : Lp (EuclideanSpace ℝ (Fin n)) 2 P) ω‖ ^ 2 ∂P) +
          ∫ ω, ∑ k : Fin N, ‖f k ω 0 0‖ ^ 2 ∂P) := by
  have hmain := bsde_solution_sq_le hw hf hy
  have hf0 : ∀ k : Fin N,
      ((bsdeDriverSliceL2 hf k 0 0 : Lp (EuclideanSpace ℝ (Fin n)) 2 P) : Ω → _) =ᵐ[P]
        fun ω ↦ f k ω 0 0 := fun k ↦ by
    filter_upwards [coeFn_bsdeDriverSliceL2 hf k 0 0,
      Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) 2 P] with ω h1 h0
    have h0' : (((0 : SliceL2 ℱ P k.castSucc (EuclideanSpace ℝ (Fin n))) :
        Lp (EuclideanSpace ℝ (Fin n)) 2 P) : Ω → _) ω = 0 := h0
    rw [h1, h0']
  rwa [norm_adaptedPathL2_sq_eq_integral, norm_sliceL2_sq ξ,
    sum_norm_sliceL2_sq_eq_integral (fun k ↦ bsdeDriverSliceL2 hf k 0 0) hf0] at hmain

end BackwardEstimates

end BackwardBSDE

end Papers.arxiv_2410_01749
