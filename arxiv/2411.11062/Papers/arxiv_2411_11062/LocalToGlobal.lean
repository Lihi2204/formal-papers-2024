module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Stachurski, Jingni Yang, Ziyue Yang,
   "Dynamic Programming: From Local Optimality to Global Optimality", arXiv:2411.11062,
   https://arxiv.org/abs/2411.11062. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11062.MDP

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Measure.Count

/-!
# From Local to Global Optimality and Topological Irreducibility

Formalization of Sections 3 and 4 of Stachurski, Yang, and
Yang (`arXiv:2411.11062v3`):
- Pointwise local optimality `(E1)` and distributional local optimality `(E2)` of feasible
  policies, their equivalence, and almost-everywhere optimality from matching expected values.
- Dual positive-cone characterization of Banach-lattice irreducibility on $b\mathsf{X}$ via
  geometric Hahn–Banach separation, and equivalence of local and global optimality under strong
  irreducibility of $P_\sigma$.
- Continuity of $v_\sigma$ for continuous policies $\sigma$, propagation of optimality along
  $P_\sigma$-reachable states, and local-to-global equivalence under open set irreducibility and
  weak ($\pi$-)irreducibility.

## Main declarations

- `Papers.arxiv_2411_11062.StandardMDP.IsPointwiseLocallyOptimal`,
  `Papers.arxiv_2411_11062.StandardMDP.IsDistLocallyOptimal`: optimality conditions `(E1)` and
  `(E2)`.
- `Papers.arxiv_2411_11062.StandardMDP.isPointwiseLocallyOptimal_iff_isDistLocallyOptimal`:
  equivalence `(E1) ↔ (E2)`.
- `Papers.arxiv_2411_11062.StandardMDP.lifetimeValue_ae_eq_valueFunction_of_integral_eq`:
  $\rho$-almost-everywhere optimality when $\langle v_\sigma, \rho \rangle = \langle v^*, \rho
  \rangle$.
- `Papers.arxiv_2411_11062.isIrreducibleCLM_iff_dual_pos`,
  `Papers.arxiv_2411_11062.isStronglyIrreducible_iff_dual_pos`: Schaefer's dual characterization
  of operator irreducibility on $b\mathsf{X}$.
- `Papers.arxiv_2411_11062.StandardMDP.strong_irreducible_local_global_equiv`: local-to-global
  optimality under strong irreducibility.
- `Papers.arxiv_2411_11062.StandardMDP.lifetimeValue_mem_range_ofContinuous`,
  `Papers.arxiv_2411_11062.StandardMDP.lifetimeValue_eq_valueFunction_of_isReachable`:
  continuity of $v_\sigma$ and propagation of optimality to $P_\sigma$-reachable states.
- `Papers.arxiv_2411_11062.StandardMDP.openSet_irreducible_local_global_equiv`: local-to-global
  optimality under open set irreducibility and policy continuity.
- `Papers.arxiv_2411_11062.isWeaklyIrreducible_of_isStronglyIrreducible`,
  `Papers.arxiv_2411_11062.isOpenSetIrreducible_of_isWeaklyIrreducible`,
  `Papers.arxiv_2411_11062.StandardMDP.weak_irreducible_local_global_equiv`: hierarchy of
  irreducibility notions and local-to-global optimality under weak irreducibility.

## Source correspondence

Corresponds to `opt.tex` (`arXiv:2411.11062v3`), Sections 3 and 4:
- Conditions `(E1)`, `(E2)`, `(E3)`:
  `StandardMDP.IsPointwiseLocallyOptimal`, `StandardMDP.IsDistLocallyOptimal`,
  `StandardMDP.IsOptimalPolicy`.
- Lemma 3.1: `StandardMDP.isPointwiseLocallyOptimal_iff_isDistLocallyOptimal`.
- Lemma 3.2: `StandardMDP.lifetimeValue_ae_eq_valueFunction_of_integral_eq`.
- Proposition III.8.3(c) of Schaefer cited in Section 3.2:
  `isIrreducibleCLM_iff_dual_pos`, `isStronglyIrreducible_iff_dual_pos`.
- Theorem 3.3:
  `StandardMDP.isOptimalPolicy_of_isPointwiseLocallyOptimal_of_isStronglyIrreducible`,
  `StandardMDP.strong_irreducible_local_global_equiv`.
- Lemma 4.1: `StandardMDP.lifetimeValue_mem_range_ofContinuous`,
  `StandardMDP.lifetimeValue_eq_valueFunction_of_isReachable`.
- Theorem 4.2:
  `StandardMDP.isOptimalPolicy_of_isPointwiseLocallyOptimal_of_isOpenSetIrreducible`,
  `StandardMDP.openSet_irreducible_local_global_equiv`.
- Lemma 4.3: `isMeasureIrreducible_of_isStronglyIrreducible`,
  `isWeaklyIrreducible_of_isStronglyIrreducible`, `isOpenSetIrreducible_of_isWeaklyIrreducible`.
- Theorem 4.4:
  `StandardMDP.isOptimalPolicy_of_isPointwiseLocallyOptimal_of_isWeaklyIrreducible`,
  `StandardMDP.weak_irreducible_local_global_equiv`.

## Formalization Notes

Following Section 2.2 (see `MDP.lean`), the definitions and theorems on `StandardMDP` record the
implicit second-countability hypothesis `[SecondCountableTopologyEither X A]` (requiring neither
completeness/`PolishSpace A` nor separability of both spaces simultaneously). In addition, the
global-to-local direction `(E3) → (E1)` in the full equivalences of Theorems 3.3, 4.2, and 4.4
carries the explicit guard `[Nonempty X]`, since `(E3)` holds vacuously on an empty state space
while `(E1)` and `(E2)` are false there.
-/

public section
noncomputable section

open scoped BoundedContinuousFunction ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Set Filter

namespace Papers.arxiv_2411_11062

/-! ### Preliminary Local Optimality Results -/

namespace StandardMDP

section PreliminaryResults

variable {X A : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace A] [MeasurableSpace A] [BorelSpace A]

/-- Pointwise local optimality of a feasible policy: there exists an initial state
$x \in \mathsf{X}$ at which $\sigma$ maximizes lifetime value over all feasible policies. -/
def IsPointwiseLocallyOptimal [SecondCountableTopologyEither X A] (M : StandardMDP X A)
    (σ : FeasiblePolicy M) : Prop :=
  ∃ x : X, ∀ s : FeasiblePolicy M, M.lifetimeValue s x ≤ M.lifetimeValue σ x

lemma isPointwiseLocallyOptimal_def [SecondCountableTopologyEither X A] (M : StandardMDP X A)
    (σ : FeasiblePolicy M) :
    M.IsPointwiseLocallyOptimal σ ↔
      ∃ x : X, ∀ s : FeasiblePolicy M, M.lifetimeValue s x ≤ M.lifetimeValue σ x :=
  Iff.rfl

@[grind =]
lemma isPointwiseLocallyOptimal_iff [SecondCountableTopologyEither X A] {M : StandardMDP X A}
    {σ : FeasiblePolicy M} :
    M.IsPointwiseLocallyOptimal σ ↔
      ∃ x : X, ∀ s : FeasiblePolicy M, M.lifetimeValue s x ≤ M.lifetimeValue σ x :=
  Iff.rfl

/-- Distributional local optimality of a feasible policy: there exists a probability measure
$\rho \in \mathcal{D}(\mathsf{X})$ maximizing $\int v_s\,\mathrm{d}\rho$ over all feasible
policies at $\sigma$. -/
def IsDistLocallyOptimal [SecondCountableTopologyEither X A] (M : StandardMDP X A)
    (σ : FeasiblePolicy M) : Prop :=
  ∃ ρ : Measure X, IsProbabilityMeasure ρ ∧
    ∀ s : FeasiblePolicy M, ∫ x, M.lifetimeValue s x ∂ρ ≤ ∫ x, M.lifetimeValue σ x ∂ρ

lemma isDistLocallyOptimal_def [SecondCountableTopologyEither X A] (M : StandardMDP X A)
    (σ : FeasiblePolicy M) :
    M.IsDistLocallyOptimal σ ↔
      ∃ ρ : Measure X, IsProbabilityMeasure ρ ∧
        ∀ s : FeasiblePolicy M, ∫ x, M.lifetimeValue s x ∂ρ ≤ ∫ x, M.lifetimeValue σ x ∂ρ :=
  Iff.rfl

@[grind =]
lemma isDistLocallyOptimal_iff [SecondCountableTopologyEither X A] {M : StandardMDP X A}
    {σ : FeasiblePolicy M} :
    M.IsDistLocallyOptimal σ ↔
      ∃ ρ : Measure X, IsProbabilityMeasure ρ ∧
        ∀ s : FeasiblePolicy M, ∫ x, M.lifetimeValue s x ∂ρ ≤ ∫ x, M.lifetimeValue σ x ∂ρ :=
  Iff.rfl

/-- Every feasible policy is dominated pointwise by the optimal value function $v^*$. -/
theorem lifetimeValue_le_valueFunction [SecondCountableTopologyEither X A] (M : StandardMDP X A)
    (σ : FeasiblePolicy M) (x : X) :
    M.lifetimeValue σ x ≤ M.valueFunction x := by
  have hbdd : BddAbove (Set.range fun s : FeasiblePolicy M ↦ M.lifetimeValue s x) :=
    ⟨M.bellmanFixedPointCB x,
      by rintro _ ⟨s, rfl⟩; exact M.lifetimeValue_le_bellmanFixedPointCB s x⟩
  exact le_ciSup hbdd σ

/-- Pointwise local optimality is equivalent to attaining the optimal value function $v^*(x)$ at
some state $x \in \mathsf{X}$. -/
theorem isPointwiseLocallyOptimal_iff_exists_eq_valueFunction [SecondCountableTopologyEither X A]
    (M : StandardMDP X A) (σ : FeasiblePolicy M) :
    M.IsPointwiseLocallyOptimal σ ↔ ∃ x : X, M.lifetimeValue σ x = M.valueFunction x := by
  rw [isPointwiseLocallyOptimal_def]
  constructor
  · rintro ⟨x, hx⟩
    have : Nonempty (FeasiblePolicy M) := ⟨σ⟩
    exact ⟨x, le_antisymm (M.lifetimeValue_le_valueFunction σ x) (ciSup_le hx)⟩
  · rintro ⟨x, hx⟩
    refine ⟨x, fun s ↦ ?_⟩
    rw [hx]
    exact M.lifetimeValue_le_valueFunction s x

/-- On a nonempty state space, global optimality implies pointwise local optimality. -/
theorem isPointwiseLocallyOptimal_of_isOptimalPolicy [SecondCountableTopologyEither X A]
    [Nonempty X] (M : StandardMDP X A) {σ : FeasiblePolicy M} (hσ : M.IsOptimalPolicy σ) :
    M.IsPointwiseLocallyOptimal σ := by
  refine ⟨Classical.arbitrary X, fun s ↦ ?_⟩
  rw [(M.isOptimalPolicy_iff σ).mp hσ _]
  exact M.lifetimeValue_le_valueFunction s _

/-- Pointwise local optimality and distributional local optimality are equivalent for every
feasible policy. -/
theorem isPointwiseLocallyOptimal_iff_isDistLocallyOptimal [SecondCountableTopologyEither X A]
    (M : StandardMDP X A) (σ : FeasiblePolicy M) :
    M.IsPointwiseLocallyOptimal σ ↔ M.IsDistLocallyOptimal σ := by
  constructor
  · rw [isPointwiseLocallyOptimal_def, isDistLocallyOptimal_def]
    rintro ⟨x, hx⟩
    refine ⟨Measure.dirac x, inferInstance, fun s ↦ ?_⟩
    rw [integral_dirac' (M.lifetimeValue s).toFun x
          (M.lifetimeValue s).measurable.stronglyMeasurable,
        integral_dirac' (M.lifetimeValue σ).toFun x
          (M.lifetimeValue σ).measurable.stronglyMeasurable]
    exact hx s
  · rw [M.isPointwiseLocallyOptimal_iff_exists_eq_valueFunction, isDistLocallyOptimal_def]
    rintro ⟨ρ, hρ_prob, hρ⟩
    let _ : IsProbabilityMeasure ρ := hρ_prob
    by_contra h_none
    push Not at h_none
    obtain ⟨s_opt, hs_opt⟩ := M.exists_optimalPolicy
    let d : BoundedMeasurable X := M.lifetimeValue s_opt - M.lifetimeValue σ
    have hd_pos : ∀ x : X, 0 < d x := fun x ↦ by
      have heq := (M.isOptimalPolicy_iff s_opt).mp hs_opt x
      have hlt : M.lifetimeValue σ x < M.valueFunction x :=
        lt_of_le_of_ne (M.lifetimeValue_le_valueFunction σ x) (h_none x)
      simp only [d, BoundedMeasurable.sub_apply]
      linarith
    have hd_nonneg : 0 ≤ᵐ[ρ] (d : X → ℝ) :=
      Filter.Eventually.of_forall fun x ↦ (hd_pos x).le
    have hsupp : Function.support (d : X → ℝ) = Set.univ := by
      ext x
      simp [(hd_pos x).ne']
    have hint_pos : 0 < ∫ x, d x ∂ρ := by
      rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae hd_nonneg (d.integrable ρ),
        hsupp, measure_univ]
      exact zero_lt_one
    have hint_le : ∫ x, d x ∂ρ ≤ 0 := by
      have hsub : ∫ x, d x ∂ρ =
          ∫ x, M.lifetimeValue s_opt x ∂ρ - ∫ x, M.lifetimeValue σ x ∂ρ :=
        integral_sub ((M.lifetimeValue s_opt).integrable ρ) ((M.lifetimeValue σ).integrable ρ)
      linarith [hρ s_opt]
    exact absurd hint_pos (not_lt.mpr hint_le)

/-- If a feasible policy $\sigma$ matches the optimal value function in $\rho$-expectation for a
finite measure $\rho$, then $v_\sigma = v^*$ holds $\rho$-almost everywhere. -/
theorem lifetimeValue_ae_eq_valueFunction_of_integral_eq [SecondCountableTopologyEither X A]
    (M : StandardMDP X A) (σ : FeasiblePolicy M) (ρ : Measure X) [IsFiniteMeasure ρ]
    (hint : ∫ x, M.lifetimeValue σ x ∂ρ = ∫ x, M.valueFunction x ∂ρ) :
    (M.lifetimeValue σ : X → ℝ) =ᵐ[ρ] M.valueFunction := by
  let vstar : BoundedMeasurable X := BoundedMeasurable.ofContinuous M.bellmanFixedPointCB
  have hvstar : (vstar : X → ℝ) = M.valueFunction :=
    funext fun x ↦ (M.valueFunction_eq_bellmanFixedPointCB x).symm
  let d : BoundedMeasurable X := vstar - M.lifetimeValue σ
  have hd_nonneg : 0 ≤ᵐ[ρ] (d : X → ℝ) :=
    Filter.Eventually.of_forall fun x ↦ sub_nonneg.mpr (M.lifetimeValue_le_bellmanFixedPointCB σ x)
  have hd_int : ∫ x, d x ∂ρ = 0 := by
    have hsub : ∫ x, d x ∂ρ = ∫ x, vstar x ∂ρ - ∫ x, M.lifetimeValue σ x ∂ρ :=
      integral_sub (vstar.integrable ρ) ((M.lifetimeValue σ).integrable ρ)
    rw [hsub, hvstar, hint, sub_self]
  have hd_ae : (d : X → ℝ) =ᵐ[ρ] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hd_nonneg (d.integrable ρ)).mp hd_int
  filter_upwards [hd_ae] with x hx
  have hx' : M.valueFunction x - M.lifetimeValue σ x = 0 := by
    simpa [d, congr_fun hvstar x] using hx
  linarith

end PreliminaryResults

end StandardMDP

/-! ### Strong Irreducibility and Dual Positive-Cone Characterization -/

section StrongIrreducibility

private lemma BoundedMeasurable.sum_apply {X ι : Type*} [MeasurableSpace X] (s : Finset ι)
    (F : ι → BoundedMeasurable X) (x : X) :
    (∑ i ∈ s, F i) x = ∑ i ∈ s, F i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma isPositiveCLM_pow {X : Type*} [MeasurableSpace X]
    {K : BoundedMeasurable X →L[ℝ] BoundedMeasurable X} (hK : IsPositiveCLM K) (m : ℕ) :
    IsPositiveCLM (K ^ m) := by
  rw [isPositiveCLM_iff] at hK ⊢
  intro f hf
  induction m with
  | zero => simpa using hf
  | succ m ih =>
    rw [pow_succ']
    exact hK ih

private lemma isPositiveCLM_mono {X : Type*} [MeasurableSpace X]
    {K : BoundedMeasurable X →L[ℝ] BoundedMeasurable X} (hK : IsPositiveCLM K)
    {f g : BoundedMeasurable X} (hfg : f ≤ g) : K f ≤ K g := by
  have h0 : (0 : BoundedMeasurable X) ≤ g - f := fun x ↦ sub_nonneg.mpr (hfg x)
  have hK0 : 0 ≤ K (g - f) := isPositiveCLM_iff.mp hK h0
  intro x
  have hx := hK0 x
  rw [map_sub, BoundedMeasurable.sub_apply] at hx
  exact sub_nonneg.mp hx

private lemma abs_apply_le_of_isPositiveCLM {X : Type*} [MeasurableSpace X]
    {K : BoundedMeasurable X →L[ℝ] BoundedMeasurable X} (hK : IsPositiveCLM K)
    (g : BoundedMeasurable X) : (K g).abs ≤ K g.abs := by
  have hle1 : -g.abs ≤ g := fun x ↦ neg_abs_le (g x)
  have hle2 : g ≤ g.abs := fun x ↦ le_abs_self (g x)
  have hK1 : -(K g.abs) ≤ K g := by
    simpa [map_neg] using isPositiveCLM_mono hK hle1
  have hK2 : K g ≤ K g.abs := isPositiveCLM_mono hK hle2
  intro x
  exact abs_le.mpr ⟨hK1 x, hK2 x⟩

private lemma dual_mono_of_nonneg {X : Type*} [MeasurableSpace X]
    {μ : BoundedMeasurable X →L[ℝ] ℝ} (hμ : ∀ g : BoundedMeasurable X, 0 ≤ g → 0 ≤ μ g)
    {f g : BoundedMeasurable X} (hfg : f ≤ g) : μ f ≤ μ g := by
  have h0 : 0 ≤ μ (g - f) := hμ (g - f) fun x ↦ sub_nonneg.mpr (hfg x)
  rw [map_sub] at h0
  exact sub_nonneg.mp h0

private lemma abs_dual_le_dual_abs {X : Type*} [MeasurableSpace X]
    {μ : BoundedMeasurable X →L[ℝ] ℝ} (hμ : ∀ g : BoundedMeasurable X, 0 ≤ g → 0 ≤ μ g)
    (g : BoundedMeasurable X) : |μ g| ≤ μ g.abs := by
  have hle1 : -g.abs ≤ g := fun x ↦ neg_abs_le (g x)
  have hle2 : g ≤ g.abs := fun x ↦ le_abs_self (g x)
  have h1 : -(μ g.abs) ≤ μ g := by
    simpa [map_neg] using dual_mono_of_nonneg hμ hle1
  have h2 : μ g ≤ μ g.abs := dual_mono_of_nonneg hμ hle2
  exact abs_le.mpr ⟨h1, h2⟩

/-- Dual positive-cone characterization of Banach-lattice irreducibility on $b\mathsf{X}$: a
positive continuous linear operator $K$ is irreducible if and only if for every nonzero
$f \in b\mathsf{X}_+$ and every nonzero positive continuous linear functional
$\mu \in (b\mathsf{X})'_+$, there exists $m \in \mathbb{N}$ such that $\mu(K^m f) > 0$. -/
theorem isIrreducibleCLM_iff_dual_pos {X : Type*} [MeasurableSpace X]
    {K : BoundedMeasurable X →L[ℝ] BoundedMeasurable X} (hK : IsPositiveCLM K) :
    IsIrreducibleCLM K ↔
      ∀ f : BoundedMeasurable X, 0 ≤ f → f ≠ 0 →
        ∀ μ : BoundedMeasurable X →L[ℝ] ℝ,
          (∀ g : BoundedMeasurable X, 0 ≤ g → 0 ≤ μ g) → μ ≠ 0 →
            ∃ m : ℕ, 0 < μ ((K ^ m) f) := by
  by_cases hX : Nonempty X
  · constructor
    · intro hIrr f hf_nonneg hf_ne μ hμ_pos hμ_ne
      by_contra h_not
      push Not at h_not
      have hμ_zero_pow : ∀ m : ℕ, μ ((K ^ m) f) = 0 := fun m ↦
        le_antisymm (h_not m) (hμ_pos _ (isPositiveCLM_iff.mp (isPositiveCLM_pow hK m) hf_nonneg))
      let I : Submodule ℝ (BoundedMeasurable X) :=
        { carrier := {g : BoundedMeasurable X |
            ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ,
              ∀ x : X, |g x| ≤ C * ∑ m ∈ Finset.range N, ((K ^ m) f) x}
          zero_mem' := ⟨0, le_rfl, 0, fun _ ↦ by simp⟩
          add_mem' := by
            rintro g₁ g₂ ⟨C₁, hC₁, N₁, hN₁⟩ ⟨C₂, hC₂, N₂, hN₂⟩
            refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, max N₁ N₂, fun x ↦ ?_⟩
            have hterm_nonneg : ∀ m : ℕ, 0 ≤ ((K ^ m) f) x := fun m ↦
              isPositiveCLM_iff.mp (isPositiveCLM_pow hK m) hf_nonneg x
            have hsum₁ : ∑ m ∈ Finset.range N₁, ((K ^ m) f) x ≤
                ∑ m ∈ Finset.range (max N₁ N₂), ((K ^ m) f) x :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left N₁ N₂))
                fun m _ _ ↦ hterm_nonneg m
            have hsum₂ : ∑ m ∈ Finset.range N₂, ((K ^ m) f) x ≤
                ∑ m ∈ Finset.range (max N₁ N₂), ((K ^ m) f) x :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_right N₁ N₂))
                fun m _ _ ↦ hterm_nonneg m
            calc |(g₁ + g₂) x| ≤ |g₁ x| + |g₂ x| := abs_add_le _ _
              _ ≤ C₁ * ∑ m ∈ Finset.range N₁, ((K ^ m) f) x +
                    C₂ * ∑ m ∈ Finset.range N₂, ((K ^ m) f) x :=
                  add_le_add (hN₁ x) (hN₂ x)
              _ ≤ C₁ * ∑ m ∈ Finset.range (max N₁ N₂), ((K ^ m) f) x +
                    C₂ * ∑ m ∈ Finset.range (max N₁ N₂), ((K ^ m) f) x :=
                  add_le_add (mul_le_mul_of_nonneg_left hsum₁ hC₁)
                    (mul_le_mul_of_nonneg_left hsum₂ hC₂)
              _ = (C₁ + C₂) * ∑ m ∈ Finset.range (max N₁ N₂), ((K ^ m) f) x := by ring
          smul_mem' := by
            rintro c g ⟨C, hC, N, hN⟩
            refine ⟨|c| * C, mul_nonneg (abs_nonneg c) hC, N, fun x ↦ ?_⟩
            rw [BoundedMeasurable.smul_apply, abs_mul, mul_assoc]
            exact mul_le_mul_of_nonneg_left (hN x) (abs_nonneg c) }
      have hIdeal : IsLatticeIdeal I := by
        rw [isLatticeIdeal_iff]
        rintro g h ⟨C, hC, N, hN⟩ hle
        exact ⟨C, hC, N, fun x ↦ (hle x).trans (hN x)⟩
      have hInv : IsInvariantSubmodule K I := by
        rw [isInvariantSubmodule_iff]
        rintro g ⟨C, hC, N, hN⟩
        refine ⟨C, hC, N + 1, fun x ↦ ?_⟩
        have hg_le : g.abs ≤ C • ∑ m ∈ Finset.range N, (K ^ m) f := fun y ↦ by
          rw [BoundedMeasurable.abs_apply, BoundedMeasurable.smul_apply,
            BoundedMeasurable.sum_apply]
          exact hN y
        have hKg : (K g).abs x ≤ (K (C • ∑ m ∈ Finset.range N, (K ^ m) f)) x :=
          (abs_apply_le_of_isPositiveCLM hK g x).trans (isPositiveCLM_mono hK hg_le x)
        rw [BoundedMeasurable.abs_apply] at hKg
        have hmap : (K (C • ∑ m ∈ Finset.range N, (K ^ m) f)) x =
            C * ∑ m ∈ Finset.range N, ((K ^ (m + 1)) f) x := by
          rw [map_smul, map_sum, BoundedMeasurable.smul_apply, BoundedMeasurable.sum_apply]
          congr 1
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [pow_succ']
          rfl
        rw [hmap] at hKg
        refine hKg.trans (mul_le_mul_of_nonneg_left ?_ hC)
        rw [Finset.sum_range_succ']
        have hf0 : 0 ≤ ((K ^ 0) f) x := by simpa using hf_nonneg x
        linarith
      have hf_mem : f ∈ I := by
        refine ⟨1, zero_le_one, 1, fun x ↦ ?_⟩
        simp [abs_of_nonneg (hf_nonneg x)]
      have hI_ne_bot : I ≠ ⊥ := by
        intro hbot
        rw [hbot, Submodule.mem_bot] at hf_mem
        exact hf_ne hf_mem
      have hI_ne_top : I ≠ ⊤ := by
        intro htop
        apply hμ_ne
        ext g
        have hgI : g ∈ I := by rw [htop]; trivial
        obtain ⟨C, _, N, hN⟩ := hgI
        have hg_le : g.abs ≤ C • ∑ m ∈ Finset.range N, (K ^ m) f := fun x ↦ by
          rw [BoundedMeasurable.abs_apply, BoundedMeasurable.smul_apply,
            BoundedMeasurable.sum_apply]
          exact hN x
        have hμ_abs : |μ g| ≤ 0 := by
          calc |μ g| ≤ μ g.abs := abs_dual_le_dual_abs hμ_pos g
            _ ≤ μ (C • ∑ m ∈ Finset.range N, (K ^ m) f) := dual_mono_of_nonneg hμ_pos hg_le
            _ = C * ∑ m ∈ Finset.range N, μ ((K ^ m) f) := by rw [map_smul, map_sum, smul_eq_mul]
            _ = 0 := by simp [hμ_zero_pow]
        simpa using abs_nonpos_iff.mp hμ_abs
      rcases (isIrreducibleCLM_def K).mp hIrr |>.2 I hIdeal hInv with hbot | htop
      · exact hI_ne_bot hbot
      · exact hI_ne_top htop
    · intro hDual
      rw [isIrreducibleCLM_def]
      refine ⟨hK, fun I hIdeal hInv ↦ ?_⟩
      by_contra h_not
      push Not at h_not
      obtain ⟨hI_bot, hI_top⟩ := h_not
      have hex_f₀ : ∃ f₀ ∈ I, f₀ ≠ 0 := by
        by_contra h_all
        push Not at h_all
        apply hI_bot
        ext g
        simp only [Submodule.mem_bot]
        exact ⟨h_all g, fun hg ↦ hg ▸ I.zero_mem⟩
      obtain ⟨f₀, hf₀I, hf₀_ne⟩ := hex_f₀
      let f : BoundedMeasurable X := f₀.abs
      have hfI : f ∈ I := isLatticeIdeal_iff.mp hIdeal hf₀I fun x ↦ by simp [f]
      have hf_nonneg : 0 ≤ f := f₀.abs_nonneg
      have hf_ne : f ≠ 0 := by
        intro hf0
        apply hf₀_ne
        have hnorm : ‖f₀‖ = 0 := by rw [← f₀.norm_abs]; simp [f, hf0]
        exact norm_eq_zero.mp hnorm
      let intPos : Set (BoundedMeasurable X) :=
        {w : BoundedMeasurable X | ∃ ε : ℝ, 0 < ε ∧ ∀ x : X, ε ≤ w x}
      have hConv : Convex ℝ intPos := by
        rintro w₁ ⟨ε₁, hε₁, hw₁⟩ w₂ ⟨ε₂, hε₂, hw₂⟩ a b ha hb hab
        refine ⟨a * ε₁ + b * ε₂, ?_, fun x ↦ ?_⟩
        · rcases eq_or_lt_of_le ha with rfl | ha_pos
          · simp only [zero_add] at hab; subst hab; linarith
          · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hε₁) (mul_nonneg hb hε₂.le)
        · simp only [BoundedMeasurable.add_apply, BoundedMeasurable.smul_apply]
          exact add_le_add (mul_le_mul_of_nonneg_left (hw₁ x) ha)
            (mul_le_mul_of_nonneg_left (hw₂ x) hb)
      have hOpen : IsOpen intPos := by
        rw [Metric.isOpen_iff]
        rintro w ⟨ε, hε, hw⟩
        refine ⟨ε / 2, half_pos hε, fun w' hw' ↦ ⟨ε / 2, half_pos hε, fun x ↦ ?_⟩⟩
        rw [Metric.mem_ball, dist_eq_norm] at hw'
        have hdiff : |w' x - w x| < ε / 2 :=
          ((w' - w).abs_apply_le_norm x).trans_lt hw'
        have hwx := hw x
        linarith [abs_lt.mp hdiff]
      have hDisj : Disjoint intPos (I : Set (BoundedMeasurable X)) := by
        rw [Set.disjoint_left]
        rintro w ⟨ε, hε, hw⟩ hwI
        apply hI_top
        rw [eq_top_iff]
        intro g _
        have hcw_mem : (‖g‖ / ε) • w ∈ I := I.smul_mem (‖g‖ / ε) hwI
        refine isLatticeIdeal_iff.mp hIdeal hcw_mem fun x ↦ ?_
        rw [BoundedMeasurable.abs_apply, BoundedMeasurable.abs_apply,
          BoundedMeasurable.smul_apply]
        calc |g x| ≤ ‖g‖ := g.abs_apply_le_norm x
          _ = (‖g‖ / ε) * ε := (div_mul_cancel₀ ‖g‖ hε.ne').symm
          _ ≤ (‖g‖ / ε) * w x :=
            mul_le_mul_of_nonneg_left (hw x) (div_nonneg (norm_nonneg g) hε.le)
          _ ≤ |(‖g‖ / ε) * w x| := le_abs_self _
      obtain ⟨φ, u, hlt, hle⟩ := geometric_hahn_banach_open hConv hOpen I.convex hDisj
      have hφ_zero : ∀ b ∈ I, φ b = 0 := by
        intro b hbI
        by_contra hb0
        have hcI : ((u - 1) / φ b) • b ∈ I := I.smul_mem _ hbI
        have hub := hle _ hcI
        rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hb0] at hub
        linarith
      have hu_nonpos : u ≤ 0 := by
        simpa using hle 0 I.zero_mem
      let μ : BoundedMeasurable X →L[ℝ] ℝ := -φ
      have hμ_zero_I : ∀ b ∈ I, μ b = 0 := fun b hb ↦ by simp [μ, hφ_zero b hb]
      have hone_mem : (1 : BoundedMeasurable X) ∈ intPos :=
        ⟨1, zero_lt_one, fun _ ↦ le_rfl⟩
      have hμ_one_pos : 0 < μ 1 := by
        have hφ1 : φ 1 < u := hlt 1 hone_mem
        have hμ1 : μ 1 = -φ 1 := rfl
        linarith
      have hμ_ne : μ ≠ 0 := by
        intro h0
        have : μ 1 = 0 := by simp [h0]
        linarith
      have hμ_pos : ∀ g : BoundedMeasurable X, 0 ≤ g → 0 ≤ μ g := by
        intro g hg
        by_contra hg_neg
        push Not at hg_neg
        let δ : ℝ := (-μ g) / (2 * μ 1)
        have hδ_pos : 0 < δ := div_pos (neg_pos.mpr hg_neg) (by linarith)
        have hgδ_mem : g + δ • (1 : BoundedMeasurable X) ∈ intPos :=
          ⟨δ, hδ_pos, fun x ↦ by
            have hgx : 0 ≤ g x := hg x
            simp only [BoundedMeasurable.add_apply, BoundedMeasurable.smul_apply,
              BoundedMeasurable.one_apply, mul_one]
            linarith⟩
        have hφ_lt : φ (g + δ • (1 : BoundedMeasurable X)) < u := hlt _ hgδ_mem
        have hμ_gt : 0 < μ (g + δ • (1 : BoundedMeasurable X)) := by
          have hμ_eq : μ (g + δ • (1 : BoundedMeasurable X)) =
              -φ (g + δ • (1 : BoundedMeasurable X)) := rfl
          linarith
        rw [map_add, map_smul, smul_eq_mul] at hμ_gt
        have hδ_mul : δ * μ 1 = (-μ g) / 2 := by
          dsimp [δ]
          field_simp [hμ_one_pos.ne']
        linarith
      have hpow_mem : ∀ m : ℕ, (K ^ m) f ∈ I := by
        intro m
        induction m with
        | zero => simpa using hfI
        | succ m ih =>
          rw [pow_succ']
          exact isInvariantSubmodule_iff.mp hInv ih
      obtain ⟨m, hm⟩ := hDual f hf_nonneg hf_ne μ hμ_pos hμ_ne
      linarith [hμ_zero_I ((K ^ m) f) (hpow_mem m)]
  · have : IsEmpty X := not_nonempty_iff.mp hX
    constructor
    · intro _ f _ hf_ne
      exact False.elim (hf_ne (BoundedMeasurable.ext fun x ↦ isEmptyElim x))
    · intro _
      rw [isIrreducibleCLM_def]
      refine ⟨hK, fun I _ _ ↦ Or.inl ?_⟩
      ext g
      simp only [Submodule.mem_bot]
      exact ⟨fun _ ↦ BoundedMeasurable.ext fun x ↦ isEmptyElim x, fun hg ↦ hg ▸ I.zero_mem⟩

/-- Every Markov operator is a positive continuous linear operator on $b\mathsf{X}$. -/
theorem isPositiveCLM_markovOp {X : Type*} [MeasurableSpace X]
    (Q : Kernel X X) [IsMarkovKernel Q] :
    IsPositiveCLM (markovOp Q) :=
  isPositiveCLM_iff.mpr fun _ hf ↦ markovOp_nonneg Q hf

/-- Dual positive-cone characterization of strong irreducibility for a Markov transition kernel. -/
theorem isStronglyIrreducible_iff_dual_pos {X : Type*} [MeasurableSpace X]
    (Q : Kernel X X) [IsMarkovKernel Q] :
    IsStronglyIrreducible Q ↔
      ∀ f : BoundedMeasurable X, 0 ≤ f → f ≠ 0 →
        ∀ μ : BoundedMeasurable X →L[ℝ] ℝ,
          (∀ g : BoundedMeasurable X, 0 ≤ g → 0 ≤ μ g) → μ ≠ 0 →
            ∃ m : ℕ, 0 < μ ((markovOp Q ^ m) f) := by
  rw [isStronglyIrreducible_iff]
  exact isIrreducibleCLM_iff_dual_pos (isPositiveCLM_markovOp Q)

namespace StandardMDP

variable {X A : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace A] [MeasurableSpace A] [BorelSpace A]

/-- If $P_\sigma$ is strongly irreducible, then pointwise local optimality of $\sigma$ implies
global optimality of $\sigma$. -/
theorem isOptimalPolicy_of_isPointwiseLocallyOptimal_of_isStronglyIrreducible
    [SecondCountableTopologyEither X A] (M : StandardMDP X A) {σ : FeasiblePolicy M}
    (hStrong : IsStronglyIrreducible (M.kernelPolicy σ))
    (hLoc : M.IsPointwiseLocallyOptimal σ) :
    M.IsOptimalPolicy σ := by
  obtain ⟨x, hx⟩ := (M.isPointwiseLocallyOptimal_iff_exists_eq_valueFunction σ).mp hLoc
  let vstar : BoundedMeasurable X := BoundedMeasurable.ofContinuous M.bellmanFixedPointCB
  let h : BoundedMeasurable X := vstar - M.lifetimeValue σ
  have hh_nonneg : 0 ≤ h := fun y ↦ sub_nonneg.mpr (M.lifetimeValue_le_bellmanFixedPointCB σ y)
  have hh_zero : h = 0 := by
    by_contra hh_ne
    obtain ⟨m, hm⟩ := (isStronglyIrreducible_iff_dual_pos (M.kernelPolicy σ)).mp hStrong
      h hh_nonneg hh_ne (BoundedMeasurable.pointEval x)
      (fun _ hg ↦ BoundedMeasurable.pointEval_nonneg x hg)
      (BoundedMeasurable.pointEval_ne_zero x)
    rw [BoundedMeasurable.pointEval_apply, markovOp_pow_apply] at hm
    have heq : (fun x' : X ↦ h x') = fun x' : X ↦ M.valueFunction x' - M.lifetimeValue σ x' := by
      ext x'
      simp [h, vstar, M.valueFunction_eq_bellmanFixedPointCB]
    rw [heq, M.iter_integral_valueFunction_sub_eq_zero σ hx m] at hm
    exact lt_irrefl 0 hm
  rw [M.isOptimalPolicy_iff]
  intro y
  have hy : h y = 0 := by simp [hh_zero]
  simp only [h, vstar, BoundedMeasurable.sub_apply, BoundedMeasurable.ofContinuous_apply,
    ← M.valueFunction_eq_bellmanFixedPointCB] at hy
  linarith

/-- If $P_\sigma$ is strongly irreducible, then distributional local optimality of $\sigma$
implies global optimality of $\sigma$. -/
theorem isOptimalPolicy_of_isDistLocallyOptimal_of_isStronglyIrreducible
    [SecondCountableTopologyEither X A] (M : StandardMDP X A) {σ : FeasiblePolicy M}
    (hStrong : IsStronglyIrreducible (M.kernelPolicy σ))
    (hDist : M.IsDistLocallyOptimal σ) :
    M.IsOptimalPolicy σ :=
  M.isOptimalPolicy_of_isPointwiseLocallyOptimal_of_isStronglyIrreducible hStrong
    ((M.isPointwiseLocallyOptimal_iff_isDistLocallyOptimal σ).mpr hDist)

/-- Under strong irreducibility of $P_\sigma$ on a nonempty state space, pointwise local
optimality, distributional local optimality, and global optimality of $\sigma$ are pairwise
equivalent. -/
theorem strong_irreducible_local_global_equiv [SecondCountableTopologyEither X A] [Nonempty X]
    (M : StandardMDP X A) {σ : FeasiblePolicy M}
    (hStrong : IsStronglyIrreducible (M.kernelPolicy σ)) :
    (M.IsPointwiseLocallyOptimal σ ↔ M.IsDistLocallyOptimal σ) ∧
    (M.IsPointwiseLocallyOptimal σ ↔ M.IsOptimalPolicy σ) ∧
    (M.IsDistLocallyOptimal σ ↔ M.IsOptimalPolicy σ) := by
  have he12 := M.isPointwiseLocallyOptimal_iff_isDistLocallyOptimal σ
  have he13 : M.IsPointwiseLocallyOptimal σ ↔ M.IsOptimalPolicy σ :=
    ⟨M.isOptimalPolicy_of_isPointwiseLocallyOptimal_of_isStronglyIrreducible hStrong,
     M.isPointwiseLocallyOptimal_of_isOptimalPolicy⟩
  exact ⟨he12, he13, he12.symm.trans he13⟩

end StandardMDP

end StrongIrreducibility

/-! ### Topological Conditions: Reachability, Open Set Irreducibility, and Weak Irreducibility -/

namespace StandardMDP

section ReachableAndOpenSet

variable {X A : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace A] [MeasurableSpace A] [BorelSpace A]

/-- For a continuous feasible policy $\sigma$, the policy Bellman operator $T_\sigma$ maps
$cb\mathsf{X}$ into $cb\mathsf{X}$. -/
theorem policyOp_mapsTo_range_ofContinuous [SecondCountableTopologyEither X A]
    (M : StandardMDP X A) {σ : FeasiblePolicy M} (hσ : Continuous (σ : X → A)) :
    MapsTo (M.policyOp σ)
      (range (BoundedMeasurable.ofContinuous : (X →ᵇ ℝ) → BoundedMeasurable X))
      (range (BoundedMeasurable.ofContinuous : (X →ᵇ ℝ) → BoundedMeasurable X)) := by
  rintro _ ⟨v, rfl⟩
  have hgraph : ∀ x : X, (x, σ x) ∈ M.graph := fun x ↦ σ.mem x
  have hpair_cont : Continuous (fun x : X ↦ (x, σ x)) := continuous_id.prodMk hσ
  have hr_cont : Continuous (fun x : X ↦ M.r x (σ x)) :=
    M.hr_cont.comp_continuous hpair_cont hgraph
  have hint_cont : Continuous (fun x : X ↦ ∫ x', v x' ∂M.P x (σ x)) :=
    (M.hP_feller v).comp_continuous hpair_cont hgraph
  have hpol_cont : Continuous (M.policyOp σ (BoundedMeasurable.ofContinuous v) : X → ℝ) := by
    have heq : (M.policyOp σ (BoundedMeasurable.ofContinuous v) : X → ℝ) =
        fun x : X ↦ M.r x (σ x) + M.β * ∫ x', v x' ∂M.P x (σ x) := rfl
    rw [heq]
    exact hr_cont.add (continuous_const.mul hint_cont)
  let w : X →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (M.policyOp σ (BoundedMeasurable.ofContinuous v))
      hpol_cont
      ‖M.policyOp σ (BoundedMeasurable.ofContinuous v)‖
      fun x ↦ by
        simpa [Real.norm_eq_abs] using
          (M.policyOp σ (BoundedMeasurable.ofContinuous v)).abs_apply_le_norm x
  refine ⟨w, ?_⟩
  ext x
  rfl

/-- If $\sigma$ is a continuous feasible policy, then its lifetime value $v_\sigma$ lies in
$cb\mathsf{X}$. -/
theorem lifetimeValue_mem_range_ofContinuous [SecondCountableTopologyEither X A]
    (M : StandardMDP X A) {σ : FeasiblePolicy M} (hσ : Continuous (σ : X → A)) :
    M.lifetimeValue σ ∈
      range (BoundedMeasurable.ofContinuous : (X →ᵇ ℝ) → BoundedMeasurable X) := by
  have hiter_mem : ∀ n : ℕ, (M.policyOp σ)^[n] 0 ∈
      range (BoundedMeasurable.ofContinuous : (X →ᵇ ℝ) → BoundedMeasurable X) := by
    intro n
    induction n with
    | zero =>
      refine ⟨0, ?_⟩
      ext x
      rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact M.policyOp_mapsTo_range_ofContinuous hσ ih
  exact BoundedMeasurable.isClosed_range_ofContinuous.mem_of_tendsto
    (M.tendsto_policyOp_iterate σ 0)
    (Filter.Eventually.of_forall hiter_mem)

/-- If $\sigma$ is a continuous feasible policy, then $v_\sigma$ is continuous on $\mathsf{X}$. -/
theorem continuous_lifetimeValue [SecondCountableTopologyEither X A] (M : StandardMDP X A)
    {σ : FeasiblePolicy M} (hσ : Continuous (σ : X → A)) :
    Continuous (M.lifetimeValue σ : X → ℝ) := by
  obtain ⟨v, hv⟩ := M.lifetimeValue_mem_range_ofContinuous hσ
  have heq : (M.lifetimeValue σ : X → ℝ) = v := by
    ext x
    rw [← hv, BoundedMeasurable.ofContinuous_apply]
  rw [heq]
  exact v.continuous

/-- The optimal value function $v^*$ of a standard MDP is continuous on $\mathsf{X}$. -/
theorem continuous_valueFunction [SecondCountableTopologyEither X A] (M : StandardMDP X A) :
    Continuous M.valueFunction := by
  have heq : M.valueFunction = M.bellmanFixedPointCB :=
    funext M.valueFunction_eq_bellmanFixedPointCB
  rw [heq]
  exact M.bellmanFixedPointCB.continuous

/-- If $\sigma$ is a continuous feasible policy satisfying $v_\sigma(x) = v^*(x)$ and $y$ is
$P_\sigma$-reachable from $x$, then $v_\sigma(y) = v^*(y)$. -/
theorem lifetimeValue_eq_valueFunction_of_isReachable [SecondCountableTopologyEither X A]
    (M : StandardMDP X A) {σ : FeasiblePolicy M} (hσ : Continuous (σ : X → A)) {x y : X}
    (hx : M.lifetimeValue σ x = M.valueFunction x)
    (hreach : IsReachable (M.kernelPolicy σ) x y) :
    M.lifetimeValue σ y = M.valueFunction y := by
  refine le_antisymm (M.lifetimeValue_le_valueFunction σ y) ?_
  by_contra hlt
  push Not at hlt
  let vstar : BoundedMeasurable X := BoundedMeasurable.ofContinuous M.bellmanFixedPointCB
  let h : BoundedMeasurable X := vstar - M.lifetimeValue σ
  have hh_eq : ∀ z : X, h z = M.valueFunction z - M.lifetimeValue σ z := fun z ↦ by
    simp [h, vstar, M.valueFunction_eq_bellmanFixedPointCB]
  have hh_cont : Continuous (h : X → ℝ) := by
    have heq : (h : X → ℝ) = fun z ↦ M.valueFunction z - M.lifetimeValue σ z := funext hh_eq
    rw [heq]
    exact M.continuous_valueFunction.sub (M.continuous_lifetimeValue hσ)
  let G : Set X := {z : X | 0 < h z}
  have hG_open : IsOpen G := isOpen_lt continuous_const hh_cont
  have hyG : y ∈ G := by
    dsimp [G]
    rw [hh_eq y]
    linarith
  obtain ⟨n, hn⟩ := (isReachable_def (M.kernelPolicy σ) x y).mp hreach G hG_open hyG
  have hG_sub : G ⊆ Function.support (h : X → ℝ) := fun z hz ↦ ne_of_gt hz
  have hsupp_pos : 0 < ((M.kernelPolicy σ ^ n) x) (Function.support (h : X → ℝ)) :=
    hn.trans_le (measure_mono hG_sub)
  have hh_nonneg : 0 ≤ᵐ[(M.kernelPolicy σ ^ n) x] (h : X → ℝ) :=
    Filter.Eventually.of_forall fun z ↦ by
      rw [hh_eq z]
      exact sub_nonneg.mpr (M.lifetimeValue_le_valueFunction σ z)
  have : IsMarkovKernel (M.kernelPolicy σ ^ n) := isMarkovKernel_pow (M.kernelPolicy σ) n
  have hint_pos : 0 < ∫ x', h x' ∂((M.kernelPolicy σ ^ n) x) :=
    (MeasureTheory.integral_pos_iff_support_of_nonneg_ae hh_nonneg
      (h.integrable ((M.kernelPolicy σ ^ n) x))).mpr hsupp_pos
  have hint_zero : ∫ x', h x' ∂((M.kernelPolicy σ ^ n) x) = 0 := by
    have heq : (h : X → ℝ) = fun x' ↦ M.valueFunction x' - M.lifetimeValue σ x' := funext hh_eq
    rw [heq]
    exact M.iter_integral_valueFunction_sub_eq_zero σ hx n
  exact absurd hint_pos (by rw [hint_zero]; exact lt_irrefl 0)

/-- If $P_\sigma$ is open set irreducible and $\sigma$ is continuous, then pointwise local
optimality implies global optimality of $\sigma$. -/
theorem isOptimalPolicy_of_isPointwiseLocallyOptimal_of_isOpenSetIrreducible
    [SecondCountableTopologyEither X A] (M : StandardMDP X A) {σ : FeasiblePolicy M}
    (hOpen : IsOpenSetIrreducible (M.kernelPolicy σ)) (hσ : Continuous (σ : X → A))
    (hLoc : M.IsPointwiseLocallyOptimal σ) :
    M.IsOptimalPolicy σ := by
  obtain ⟨x, hx⟩ := (M.isPointwiseLocallyOptimal_iff_exists_eq_valueFunction σ).mp hLoc
  rw [M.isOptimalPolicy_iff]
  intro y
  exact M.lifetimeValue_eq_valueFunction_of_isReachable hσ hx
    (isOpenSetIrreducible_iff.mp hOpen x y)

/-- If $P_\sigma$ is open set irreducible and $\sigma$ is continuous, then distributional local
optimality implies global optimality of $\sigma$. -/
theorem isOptimalPolicy_of_isDistLocallyOptimal_of_isOpenSetIrreducible
    [SecondCountableTopologyEither X A] (M : StandardMDP X A) {σ : FeasiblePolicy M}
    (hOpen : IsOpenSetIrreducible (M.kernelPolicy σ)) (hσ : Continuous (σ : X → A))
    (hDist : M.IsDistLocallyOptimal σ) :
    M.IsOptimalPolicy σ :=
  M.isOptimalPolicy_of_isPointwiseLocallyOptimal_of_isOpenSetIrreducible hOpen hσ
    ((M.isPointwiseLocallyOptimal_iff_isDistLocallyOptimal σ).mpr hDist)

/-- Under open set irreducibility of $P_\sigma$ and continuity of $\sigma$ on a nonempty state
space, pointwise local optimality, distributional local optimality, and global optimality of
$\sigma$ are pairwise equivalent. -/
theorem openSet_irreducible_local_global_equiv [SecondCountableTopologyEither X A] [Nonempty X]
    (M : StandardMDP X A) {σ : FeasiblePolicy M}
    (hOpen : IsOpenSetIrreducible (M.kernelPolicy σ)) (hσ : Continuous (σ : X → A)) :
    (M.IsPointwiseLocallyOptimal σ ↔ M.IsDistLocallyOptimal σ) ∧
    (M.IsPointwiseLocallyOptimal σ ↔ M.IsOptimalPolicy σ) ∧
    (M.IsDistLocallyOptimal σ ↔ M.IsOptimalPolicy σ) := by
  have he12 := M.isPointwiseLocallyOptimal_iff_isDistLocallyOptimal σ
  have he13 : M.IsPointwiseLocallyOptimal σ ↔ M.IsOptimalPolicy σ :=
    ⟨M.isOptimalPolicy_of_isPointwiseLocallyOptimal_of_isOpenSetIrreducible hOpen hσ,
     M.isPointwiseLocallyOptimal_of_isOptimalPolicy⟩
  exact ⟨he12, he13, he12.symm.trans he13⟩

end ReachableAndOpenSet

end StandardMDP

/-! ### $\pi$-Irreducibility and Weak Irreducibility -/

section WeakIrreducibility

/-- Strong irreducibility of a Markov transition kernel implies $\pi$-irreducibility with respect
to every measure $\pi$ on $\mathsf{X}$. -/
theorem isMeasureIrreducible_of_isStronglyIrreducible {X : Type*} [MeasurableSpace X]
    {Q : Kernel X X} [IsMarkovKernel Q] (hStrong : IsStronglyIrreducible Q) (π : Measure X) :
    IsMeasureIrreducible Q π := by
  rw [isMeasureIrreducible_def]
  intro x B hB hπB
  have hB_nonempty : B.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    rintro rfl
    simp at hπB
  obtain ⟨y, hyB⟩ := hB_nonempty
  let f : BoundedMeasurable X := BoundedMeasurable.indicator B hB
  have hf_nonneg : 0 ≤ f := fun z ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z
  have hf_ne : f ≠ 0 := by
    intro hf0
    have hy0 : f y = 0 := by simp [hf0]
    simp [f, BoundedMeasurable.indicator_apply, hyB] at hy0
  obtain ⟨n, hn⟩ := (isStronglyIrreducible_iff_dual_pos Q).mp hStrong f hf_nonneg hf_ne
    (BoundedMeasurable.pointEval x)
    (fun _ hg ↦ BoundedMeasurable.pointEval_nonneg x hg)
    (BoundedMeasurable.pointEval_ne_zero x)
  rw [BoundedMeasurable.pointEval_apply, markovOp_pow_indicator_apply Q n hB x] at hn
  refine ⟨n, pos_iff_ne_zero.mpr fun h0 ↦ ?_⟩
  simp [Measure.real, h0] at hn

/-- Every strongly irreducible Markov transition kernel is weakly irreducible. -/
theorem isWeaklyIrreducible_of_isStronglyIrreducible {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {Q : Kernel X X} [IsMarkovKernel Q]
    (hStrong : IsStronglyIrreducible Q) :
    IsWeaklyIrreducible Q := by
  rw [isWeaklyIrreducible_def]
  refine ⟨Measure.count, fun G _ hG ↦ ?_, isMeasureIrreducible_of_isStronglyIrreducible hStrong _⟩
  exact pos_iff_ne_zero.mpr (Measure.count_ne_zero_iff.mpr hG)

/-- Every weakly irreducible transition kernel on a space with measurable open sets is open set
irreducible. -/
theorem isOpenSetIrreducible_of_isWeaklyIrreducible {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {Q : Kernel X X}
    (hWeak : IsWeaklyIrreducible Q) :
    IsOpenSetIrreducible Q := by
  obtain ⟨π, hπ_open, hπ_irr⟩ := (isWeaklyIrreducible_def Q).mp hWeak
  rw [isOpenSetIrreducible_iff]
  intro x y
  rw [isReachable_def]
  intro G hG hyG
  exact (isMeasureIrreducible_def Q π).mp hπ_irr x G hG.measurableSet (hπ_open G hG ⟨y, hyG⟩)

namespace StandardMDP

variable {X A : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace A] [MeasurableSpace A] [BorelSpace A]

/-- If $P_\sigma$ is weakly irreducible and $\sigma$ is continuous, then pointwise local
optimality implies global optimality of $\sigma$. -/
theorem isOptimalPolicy_of_isPointwiseLocallyOptimal_of_isWeaklyIrreducible
    [SecondCountableTopologyEither X A] (M : StandardMDP X A) {σ : FeasiblePolicy M}
    (hWeak : IsWeaklyIrreducible (M.kernelPolicy σ)) (hσ : Continuous (σ : X → A))
    (hLoc : M.IsPointwiseLocallyOptimal σ) :
    M.IsOptimalPolicy σ :=
  M.isOptimalPolicy_of_isPointwiseLocallyOptimal_of_isOpenSetIrreducible
    (isOpenSetIrreducible_of_isWeaklyIrreducible hWeak) hσ hLoc

/-- If $P_\sigma$ is weakly irreducible and $\sigma$ is continuous, then distributional local
optimality implies global optimality of $\sigma$. -/
theorem isOptimalPolicy_of_isDistLocallyOptimal_of_isWeaklyIrreducible
    [SecondCountableTopologyEither X A] (M : StandardMDP X A) {σ : FeasiblePolicy M}
    (hWeak : IsWeaklyIrreducible (M.kernelPolicy σ)) (hσ : Continuous (σ : X → A))
    (hDist : M.IsDistLocallyOptimal σ) :
    M.IsOptimalPolicy σ :=
  M.isOptimalPolicy_of_isDistLocallyOptimal_of_isOpenSetIrreducible
    (isOpenSetIrreducible_of_isWeaklyIrreducible hWeak) hσ hDist

/-- Under weak irreducibility of $P_\sigma$ and continuity of $\sigma$ on a nonempty state space,
pointwise local optimality, distributional local optimality, and global optimality of $\sigma$
are pairwise equivalent. -/
theorem weak_irreducible_local_global_equiv [SecondCountableTopologyEither X A] [Nonempty X]
    (M : StandardMDP X A) {σ : FeasiblePolicy M}
    (hWeak : IsWeaklyIrreducible (M.kernelPolicy σ)) (hσ : Continuous (σ : X → A)) :
    (M.IsPointwiseLocallyOptimal σ ↔ M.IsDistLocallyOptimal σ) ∧
    (M.IsPointwiseLocallyOptimal σ ↔ M.IsOptimalPolicy σ) ∧
    (M.IsDistLocallyOptimal σ ↔ M.IsOptimalPolicy σ) :=
  M.openSet_irreducible_local_global_equiv
    (isOpenSetIrreducible_of_isWeaklyIrreducible hWeak) hσ

end StandardMDP

end WeakIrreducibility

end Papers.arxiv_2411_11062
