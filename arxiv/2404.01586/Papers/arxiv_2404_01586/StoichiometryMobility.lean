module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Arjun Vijaywargiya, Guosheng Fu,
Stanley Osher, and Wuchen Li, "Efficient Computation of Mean field Control based
Barycenters from Reaction-Diffusion Systems", arXiv:2404.01586 (v1),
https://arxiv.org/abs/2404.01586v1. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.LogarithmicMean

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Reaction Stoichiometry, Cycle Incidence Algebra, and Onsager–Boltzmann Mobility

This module develops the algebraic and convex-analytic foundations for multi-species
reaction-diffusion optimal transport and mean-field control barycenters:

1. **General reaction stoichiometry and dissipation**: column-zero mass-conservation predicates
   on stoichiometry matrices $\Gamma \in \mathbb{R}^{N \times R}$, zero total net source for all
   reaction flux vectors, and the quadratic reaction-dissipation sum-of-squares identity.
2. **Cyclical stoichiometry and cycle incidence algebra**: forward and backward cyclic shifts on
   `Fin N`, the cyclical stoichiometry matrix $\Gamma_{i,p} = \delta_{p,i} - \delta_{p,i-1}$,
   forward cyclic differences, summation by parts around the cycle, the cycle second-difference
   identity against standard basis perturbations, and exact kernel/range characterizations.
3. **Quadratic-over-mobility perspective and concave-mobility convexity**: the guarded extended
   nonnegative perspective $(m^2, v) \mapsto m^2 / v$, the quadratic-over-linear Cauchy–Schwarz
   inequality with strict-inequality characterization on real inner product spaces, and joint
   convexity of $(\rho, m) \mapsto \|m\|^2 / V(\rho)$ for positive concave mobilities $V$.
4. **Onsager logarithmic-mean mobility, Boltzmann entropy potential, and proximal flux reduction**:
   the linear drift mobility $V_1(r) = r$, the logarithmic-mean reaction mobility
   $V_2(r_1, r_2) = \alpha \, \theta(r_1, r_2)$, the Boltzmann potential density
   $F(\beta, r) = -\beta r \log r$, joint convexity and joint strict convexity of the pointwise
   $N$-species Onsager–Boltzmann action density, and exact square-completion and global minimizer
   uniqueness for the proximal flux/source subproblem.

## Main declarations

* `IsMassConservingStoich`, `sum_mulVec_eq_zero_of_isMassConservingStoich`,
  `stoich_reaction_dissipation_eq_sum_sq`, `stoich_reaction_dissipation_nonneg`: column-sum mass
  conservation and nonnegative quadratic dissipation of multi-species reaction operators.
* `cycNext`, `cycPrev`, `cycNextEquiv`, `cyclicalStoich`, `cycDiff`, `cycPotential`: cyclic shifts,
  cyclical stoichiometry matrix, forward cyclic differences, and cumulative cycle potentials.
* `sum_sub_cycPrev_mul_eq_neg_sum_mul_cycDiff`, `sum_cycDiff_mul_cycDiff_single`,
  `cycDiff_eq_zero_iff_eq_const`, `exists_sub_cycPrev_eq_iff_sum_eq_zero`: summation by parts,
  discrete cycle Laplacian identity, constant kernel of `cycDiff`, and zero-mean range of backward
  differences.
* `quadOverMobility`, `norm_combo_sq_div_le`, `norm_combo_sq_div_lt_iff`,
  `convexOn_norm_sq_div_of_concaveOn`: guarded extended perspective and joint convexity of
  quadratic-over-concave-mobility functionals on inner product spaces.
* `onsagerDriftMobility`, `onsagerReactionMobility`, `boltzmannPotentialDensity`,
  `onsagerBoltzmannDensity`, `convexOn_onsagerBoltzmannDensity`,
  `strictConvexOn_onsagerBoltzmannDensity`: Onsager mobilities, Boltzmann potential density, and
  joint (strict) convexity of the multi-species action integrand.
* `proxFlux_complete_sq`, `proxFlux_min_le`, `proxFlux_eq_min_iff`, `isMinOn_proxFlux_iff`: proximal
  flux/source square completion and unique closed-form global minimizer.

## Source correspondence

* `arXiv:2404.01586v1`, Section 2.1.1 (scalar reactive-diffusive Wasserstein distance in flux-source
  variables and convexity under positive concave mobilities): `quadOverMobility`,
  `norm_combo_sq_div_le`, `norm_combo_sq_div_lt_iff`, `convexOn_norm_sq_div_of_concaveOn`.
* `arXiv:2404.01586v1`, Section 2.1.2: `IsMassConservingStoich`,
  `sum_mulVec_eq_zero_of_isMassConservingStoich`, `stoich_reaction_dissipation_eq_sum_sq`,
  `stoich_reaction_dissipation_nonneg`.
* `arXiv:2404.01586v1`, Sections 2.2–2.3 and 3.2.1: `cycNext`, `cycPrev`, `cycNextEquiv`,
  `cyclicalStoich`, `cyclicalStoich_eq_ite_of_two_le`, `isMassConservingStoich_cyclicalStoich`,
  `cycDiff`, `transpose_cyclicalStoich_mulVec_apply`,
  `sum_sub_cycPrev_mul_eq_neg_sum_mul_cycDiff`, `sum_cycDiff_mul_cycDiff_single`,
  `cycDiff_eq_zero_iff_eq_const`, `cycPotential`, `exists_sub_cycPrev_eq_iff_sum_eq_zero`.
* `arXiv:2404.01586v1`, Section 2.2: `onsagerDriftMobility`,
  `onsagerReactionMobility`, `onsagerReactionMobility_of_ne`, `concaveOn_onsagerReactionMobility`,
  `boltzmannPotentialDensity`, `convexOn_neg_boltzmannPotentialDensity`,
  `strictConvexOn_neg_boltzmannPotentialDensity`, `onsagerBoltzmannDensity`,
  `convexOn_onsagerBoltzmannDensity`, `strictConvexOn_onsagerBoltzmannDensity`.
* `arXiv:2404.01586v1`, Section 3.2.3:
  `proxFlux_complete_sq`, `proxFlux_min_le`, `proxFlux_eq_min_iff`, `isMinOn_proxFlux_iff`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_01586

open scoped ENNReal Matrix RealInnerProductSpace

/-! ### General reaction stoichiometry and quadratic dissipation -/

/-- A stoichiometry matrix `Γ ∈ ℝ^{N × R}` conserves total mass across species when every reaction
column sums to zero. -/
def IsMassConservingStoich {N R : ℕ} (Γ : Matrix (Fin N) (Fin R) ℝ) : Prop :=
  ∀ p : Fin R, ∑ i : Fin N, Γ i p = 0

theorem isMassConservingStoich_def {N R : ℕ} (Γ : Matrix (Fin N) (Fin R) ℝ) :
    IsMassConservingStoich Γ = ∀ p : Fin R, ∑ i : Fin N, Γ i p = 0 := by rfl

@[simp, grind =]
theorem isMassConservingStoich_iff {N R : ℕ} {Γ : Matrix (Fin N) (Fin R) ℝ} :
    IsMassConservingStoich Γ ↔ ∀ p : Fin R, ∑ i : Fin N, Γ i p = 0 := by rfl

/-- Under a mass-conserving stoichiometry matrix `Γ`, the net reaction source vector `Γ.mulVec s`
has zero total sum across all species for every reaction rate vector `s`. -/
theorem sum_mulVec_eq_zero_of_isMassConservingStoich {N R : ℕ} {Γ : Matrix (Fin N) (Fin R) ℝ}
    (hΓ : IsMassConservingStoich Γ) (s : Fin R → ℝ) : ∑ i : Fin N, (Γ.mulVec s) i = 0 := by
  simp only [Matrix.mulVec, dotProduct]; rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun p _ ↦ by rw [← Finset.sum_mul, hΓ p, zero_mul]

/-- Pairing a chemical-potential vector `μ` against the symmetric reaction operator weighted by
reaction mobilities `V₂` yields a weighted sum of squared stoichiometric affinities. -/
theorem stoich_reaction_dissipation_eq_sum_sq {N R : ℕ} (Γ : Matrix (Fin N) (Fin R) ℝ)
    (V₂ : Fin R → ℝ) (μ : Fin N → ℝ) :
    ∑ i : Fin N, μ i * (∑ p : Fin R, V₂ p * Γ i p * ∑ j : Fin N, Γ j p * μ j) =
      ∑ p : Fin R, V₂ p * (∑ j : Fin N, Γ j p * μ j) ^ 2 := by
  calc
    ∑ i : Fin N, μ i * (∑ p : Fin R, V₂ p * Γ i p * ∑ j : Fin N, Γ j p * μ j)
      = ∑ i : Fin N, ∑ p : Fin R, V₂ p * (Γ i p * μ i) * ∑ j : Fin N, Γ j p * μ j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ ↦ by ring
    _ = ∑ p : Fin R, ∑ i : Fin N, V₂ p * (Γ i p * μ i) * ∑ j : Fin N, Γ j p * μ j :=
          Finset.sum_comm
    _ = ∑ p : Fin R, V₂ p * (∑ j : Fin N, Γ j p * μ j) ^ 2 := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [← Finset.sum_mul, ← Finset.mul_sum, sq, mul_assoc]

/-- Nonnegativity of the quadratic reaction dissipation form whenever all reaction mobilities `V₂`
are nonnegative. -/
theorem stoich_reaction_dissipation_nonneg {N R : ℕ} (Γ : Matrix (Fin N) (Fin R) ℝ)
    {V₂ : Fin R → ℝ} (hV₂ : ∀ p : Fin R, 0 ≤ V₂ p) (μ : Fin N → ℝ) :
    0 ≤ ∑ i : Fin N, μ i * (∑ p : Fin R, V₂ p * Γ i p * ∑ j : Fin N, Γ j p * μ j) := by
  rw [stoich_reaction_dissipation_eq_sum_sq]
  exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (hV₂ p) (sq_nonneg _)

/-! ### Cyclical reaction stoichiometry and cycle incidence algebra -/

/-- Forward cyclic shift `i ↦ (i + 1) mod N` on `Fin N`. -/
def cycNext {N : ℕ} (i : Fin N) : Fin N := ⟨(i.val + 1) % N, Nat.mod_lt _ i.pos⟩

/-- Backward cyclic shift `i ↦ (i + N - 1) mod N` on `Fin N`. -/
def cycPrev {N : ℕ} (i : Fin N) : Fin N := ⟨(i.val + N - 1) % N, Nat.mod_lt _ i.pos⟩

theorem cycNext_def {N : ℕ} (i : Fin N) :
    cycNext i = ⟨(i.val + 1) % N, Nat.mod_lt _ i.pos⟩ := by rfl

theorem cycPrev_def {N : ℕ} (i : Fin N) :
    cycPrev i = ⟨(i.val + N - 1) % N, Nat.mod_lt _ i.pos⟩ := by rfl

@[simp, grind =]
theorem cycPrev_cycNext {N : ℕ} (i : Fin N) : cycPrev (cycNext i) = i := by
  ext; simp only [cycPrev, cycNext]
  by_cases h : i.val + 1 = N
  · rw [h, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (Nat.sub_lt i.pos zero_lt_one)]; omega
  · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < N),
      show i.val + 1 + N - 1 = i.val + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

@[simp, grind =]
theorem cycNext_cycPrev {N : ℕ} (i : Fin N) : cycNext (cycPrev i) = i := by
  ext; simp only [cycNext, cycPrev]
  by_cases h : i.val = 0
  · rw [h, zero_add, Nat.mod_eq_of_lt (Nat.sub_lt i.pos zero_lt_one),
      Nat.sub_add_cancel (by omega : 1 ≤ N), Nat.mod_self]
  · rw [show i.val + N - 1 = (i.val - 1) + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : i.val - 1 < N), Nat.sub_add_cancel (by omega : 1 ≤ i.val),
      Nat.mod_eq_of_lt i.isLt]

/-- The forward cyclic shift on `Fin N` bundled as a bijection with inverse `cycPrev`. -/
def cycNextEquiv (N : ℕ) : Fin N ≃ Fin N where
  toFun := cycNext
  invFun := cycPrev
  left_inv := cycPrev_cycNext
  right_inv := cycNext_cycPrev

@[simp, grind =]
theorem cycNextEquiv_apply {N : ℕ} (i : Fin N) : cycNextEquiv N i = cycNext i := by rfl

@[simp, grind =]
theorem cycNextEquiv_symm_apply {N : ℕ} (i : Fin N) : (cycNextEquiv N).symm i = cycPrev i := by rfl

/-- On a cycle of length `N ≥ 2`, `cycNext` has no fixed points. -/
theorem cycNext_ne_self {N : ℕ} (hN : 2 ≤ N) (i : Fin N) : cycNext i ≠ i := by
  intro h; have hval : (i.val + 1) % N = i.val := congrArg Fin.val h
  by_cases htop : i.val + 1 = N
  · rw [htop, Nat.mod_self] at hval; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega

/-- On a cycle of length `N ≥ 2`, `cycPrev` has no fixed points. -/
theorem cycPrev_ne_self {N : ℕ} (hN : 2 ≤ N) (i : Fin N) : cycPrev i ≠ i := fun h ↦
  cycNext_ne_self hN i ((cycNext_cycPrev i).symm.trans (congrArg cycNext h)).symm

/-- Stoichiometry matrix of the `N`-species closed reversible cycle with unit forward and backward
rates, having `(i, p)`-entry `1` at `p = i` minus `1` at `p = cycPrev i`. -/
def cyclicalStoich (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i p ↦ (if p = i then (1 : ℝ) else 0) - (if p = cycPrev i then 1 else 0)

theorem cyclicalStoich_def (N : ℕ) :
    cyclicalStoich N =
      Matrix.of fun i p ↦ (if p = i then (1 : ℝ) else 0) - (if p = cycPrev i then 1 else 0) := by
  rfl

@[simp, grind =]
theorem cyclicalStoich_apply {N : ℕ} (i p : Fin N) :
    cyclicalStoich N i p = (if p = i then (1 : ℝ) else 0) - (if p = cycPrev i then 1 else 0) := by
  rfl

/-- For `N ≥ 2` species, `i` and `cycPrev i` are distinct, so `cyclicalStoich N i p` takes the
three-branch values `1`, `-1`, and `0`. -/
theorem cyclicalStoich_eq_ite_of_two_le {N : ℕ} (hN : 2 ≤ N) (i p : Fin N) :
    cyclicalStoich N i p = if p = i then 1 else if p = cycPrev i then -1 else 0 := by
  rw [cyclicalStoich_apply]
  split_ifs with h1 h2
  · exact absurd (h2.symm.trans h1) (cycPrev_ne_self hN i)
  all_goals ring

/-- The cyclical stoichiometry matrix `cyclicalStoich N` conserves total mass for every `N`. -/
theorem isMassConservingStoich_cyclicalStoich (N : ℕ) :
    IsMassConservingStoich (cyclicalStoich N) := by
  intro p
  simp only [cyclicalStoich_apply, Finset.sum_sub_distrib]
  have hprev : (∑ i : Fin N, if p = cycPrev i then (1 : ℝ) else 0) =
      ∑ j : Fin N, if p = j then (1 : ℝ) else 0 := by
    simpa [cycNextEquiv_symm_apply] using
      (Equiv.sum_comp (cycNextEquiv N).symm (fun j : Fin N ↦ if p = j then (1 : ℝ) else 0))
  rw [hprev, sub_self]

@[simp, grind =]
theorem cyclicalStoich_mulVec_apply {N : ℕ} (s : Fin N → ℝ) (i : Fin N) :
    ((cyclicalStoich N).mulVec s) i = s i - s (cycPrev i) := by
  simp [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]

/-- Forward cyclic difference `(cycDiff φ) i = φ i - φ (cycNext i)` of a tuple `φ : Fin N → ℝ`. -/
def cycDiff {N : ℕ} (φ : Fin N → ℝ) (i : Fin N) : ℝ := φ i - φ (cycNext i)

theorem cycDiff_def {N : ℕ} (φ : Fin N → ℝ) (i : Fin N) : cycDiff φ i = φ i - φ (cycNext i) := by
  rfl

@[simp, grind =]
theorem cycDiff_apply {N : ℕ} (φ : Fin N → ℝ) (i : Fin N) : cycDiff φ i = φ i - φ (cycNext i) := by
  rfl

@[simp]
theorem transpose_cyclicalStoich_mulVec_apply {N : ℕ} (φ : Fin N → ℝ) (i : Fin N) :
    ((cyclicalStoich N)ᵀ.mulVec φ) i = cycDiff φ i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, cyclicalStoich_apply, sub_mul,
    ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, cycDiff_apply]
  congr 1
  have hshift : (∑ j : Fin N, if i = cycPrev j then φ j else 0) =
      ∑ k : Fin N, if i = k then φ (cycNext k) else 0 := by
    refine (Equiv.sum_comp (cycNextEquiv N)
      (fun j : Fin N ↦ if i = cycPrev j then φ j else 0)).symm.trans ?_
    simp [cycNextEquiv_apply]
  rw [hshift]
  simp

/-- Telescoping sum of forward cyclic differences around `Fin N` vanishes. -/
theorem sum_cycDiff_eq_zero {N : ℕ} (φ : Fin N → ℝ) :
    ∑ i : Fin N, cycDiff φ i = 0 := by
  simp only [cycDiff_apply, Finset.sum_sub_distrib]
  have hnext : (∑ i : Fin N, φ (cycNext i)) = ∑ i : Fin N, φ i :=
    Equiv.sum_comp (cycNextEquiv N) φ
  rw [hnext, sub_self]

/-- Discrete summation by parts around the cycle `Fin N`, pairing backward flux differences against
potentials `φ` via forward cyclic differences `cycDiff φ`. -/
theorem sum_sub_cycPrev_mul_eq_neg_sum_mul_cycDiff {N : ℕ} (s φ : Fin N → ℝ) :
    ∑ i : Fin N, (s (cycPrev i) - s i) * φ i = -∑ i : Fin N, s i * cycDiff φ i := by
  have hsplit : ∑ i : Fin N, (s (cycPrev i) - s i) * φ i =
      (∑ i : Fin N, s (cycPrev i) * φ i) - ∑ i : Fin N, s i * φ i := by
    simp only [sub_mul, Finset.sum_sub_distrib]
  have hshift : (∑ i : Fin N, s (cycPrev i) * φ i) = ∑ j : Fin N, s j * φ (cycNext j) := by
    refine (Equiv.sum_comp (cycNextEquiv N) (fun i : Fin N ↦ s (cycPrev i) * φ i)).symm.trans ?_
    simp [cycNextEquiv_apply]
  rw [hsplit, hshift, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [cycDiff_apply]
  ring

/-- Adjoint Green's identity for `cycDiff` on `Fin N`, expressing the inner product of two forward
cyclic differences in terms of the second-difference cycle Laplacian. -/
theorem sum_cycDiff_mul_cycDiff {N : ℕ} (δφ ψ : Fin N → ℝ) :
    ∑ p : Fin N, cycDiff δφ p * cycDiff ψ p =
      ∑ p : Fin N, (2 * δφ p - δφ (cycPrev p) - δφ (cycNext p)) * ψ p := by
  have split_rhs : ∑ p : Fin N, cycDiff δφ p * cycDiff ψ p =
      (∑ p : Fin N, cycDiff δφ p * ψ p) - ∑ p : Fin N, cycDiff δφ p * ψ (cycNext p) := by
    simp only [cycDiff_apply, mul_sub, Finset.sum_sub_distrib]
  have hshift : (∑ p : Fin N, cycDiff δφ p * ψ (cycNext p)) =
      ∑ q : Fin N, cycDiff δφ (cycPrev q) * ψ q := by
    refine (Equiv.sum_comp (cycNextEquiv N).symm
      (fun p : Fin N ↦ cycDiff δφ p * ψ (cycNext p))).symm.trans ?_
    simp [cycNextEquiv_symm_apply]
  rw [split_rhs, hshift, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [cycDiff_apply, cycNext_cycPrev]
  ring

/-- Second-difference cycle Laplacian identity obtained by testing `cycDiff δφ` against a single
component perturbation `Pi.single i c`. -/
theorem sum_cycDiff_mul_cycDiff_single {N : ℕ} [DecidableEq (Fin N)]
    (hN : 2 ≤ N) (δφ : Fin N → ℝ) (c : ℝ) (i : Fin N) :
    ∑ p : Fin N, cycDiff δφ p * cycDiff (Pi.single i c) p =
      (2 * δφ i - δφ (cycPrev i) - δφ (cycNext i)) * c := by
  have hne : cycPrev i ≠ i := cycPrev_ne_self hN i
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ (cycPrev i)⟩)]
  have hrest : ∑ p ∈ (Finset.univ.erase i).erase (cycPrev i),
      cycDiff δφ p * cycDiff (Pi.single i c) p = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rcases Finset.mem_erase.mp hp with ⟨hp_prev, hp'⟩
    rcases Finset.mem_erase.mp hp' with ⟨hp_i, _⟩
    have hp_next : cycNext p ≠ i := by
      intro hEq
      apply hp_prev
      simp [← hEq]
    simp [cycDiff_apply, Pi.single_eq_of_ne hp_i, Pi.single_eq_of_ne hp_next]
  have hnext_ne : cycNext i ≠ i := cycNext_ne_self hN i
  rw [hrest, add_zero]
  simp only [cycDiff_apply, cycNext_cycPrev, Pi.single_eq_same, Pi.single_eq_of_ne hnext_ne,
    Pi.single_eq_of_ne hne]
  ring

/-- Forward cyclic differences vanish identically on `Fin N` if and only if `φ` is constant across
all species indices. -/
theorem cycDiff_eq_zero_iff_eq_const {N : ℕ} {φ : Fin N → ℝ} :
    (∀ i : Fin N, cycDiff φ i = 0) ↔ ∀ i j : Fin N, φ i = φ j := by
  refine ⟨fun h i j ↦ ?_, fun h i ↦ sub_eq_zero.mpr (h i (cycNext i))⟩
  have h0 : 0 < N := i.pos
  have hconst : ∀ (k : ℕ) (hk : k < N), φ ⟨k, hk⟩ = φ ⟨0, h0⟩ := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk1
      have hk : k < N := Nat.lt_of_succ_lt hk1
      have hstep : φ ⟨k, hk⟩ = φ (cycNext ⟨k, hk⟩) := sub_eq_zero.mp (h ⟨k, hk⟩)
      have hnext : cycNext ⟨k, hk⟩ = ⟨k + 1, hk1⟩ := Fin.ext (Nat.mod_eq_of_lt hk1)
      exact (hnext ▸ hstep).symm.trans (ih hk)
  exact (hconst i.val i.isLt).trans (hconst j.val j.isLt).symm

/-- Cumulative partial-sum potential `i ↦ ∑_{k ≤ i} d_k` inverting backward cyclic differences on
zero-mean tuples. -/
def cycPotential {N : ℕ} (d : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ k ∈ Finset.univ.filter (· ≤ i), d k

theorem cycPotential_def {N : ℕ} (d : Fin N → ℝ) (i : Fin N) :
    cycPotential d i = ∑ k ∈ Finset.univ.filter (· ≤ i), d k := by rfl

@[simp, grind =]
theorem cycPotential_apply {N : ℕ} (d : Fin N → ℝ) (i : Fin N) :
    cycPotential d i = ∑ k ∈ Finset.univ.filter (· ≤ i), d k := by rfl

/-- When `d : Fin N → ℝ` sums to zero, the backward cyclic difference of `cycPotential d` recovers
`d` at every index `i`. -/
theorem cycPotential_sub_cycPrev {N : ℕ} {d : Fin N → ℝ} (hd : ∑ k : Fin N, d k = 0)
    (i : Fin N) : cycPotential d i - cycPotential d (cycPrev i) = d i := by
  simp only [cycPotential_apply]
  by_cases hi0 : i.val = 0
  · have hfilter_i : Finset.univ.filter (· ≤ i) = {i} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.le_def, hi0, Nat.le_zero]; rw [← hi0, Fin.ext_iff]
    have hprev_val : (cycPrev i).val = N - 1 := by
      simp [cycPrev, hi0, Nat.mod_eq_of_lt (Nat.sub_lt i.pos zero_lt_one)]
    have hfilter_prev : Finset.univ.filter (· ≤ cycPrev i) = Finset.univ := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def,
        hprev_val]; have hk := k.isLt; omega
    rw [hfilter_i, hfilter_prev, Finset.sum_singleton, hd, sub_zero]
  · have hprev_val : (cycPrev i).val = i.val - 1 := by
      simp [cycPrev, show i.val + N - 1 = (i.val - 1) + N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : i.val - 1 < N)]
    have hnot_mem : i ∉ Finset.univ.filter (· ≤ cycPrev i) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, hprev_val]; omega
    have hinsert : Finset.univ.filter (· ≤ i) =
        insert i (Finset.univ.filter (· ≤ cycPrev i)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.le_def, Fin.ext_iff, hprev_val]; omega
    rw [hinsert, Finset.sum_insert hnot_mem, add_sub_cancel_right]

/-- A tuple `d : Fin N → ℝ` lies in the range of the backward cyclic difference operator
`s ↦ (i ↦ s i - s (cycPrev i))` if and only if `∑ i, d i = 0`. -/
theorem exists_sub_cycPrev_eq_iff_sum_eq_zero {N : ℕ} {d : Fin N → ℝ} :
    (∃ s : Fin N → ℝ, ∀ i : Fin N, s i - s (cycPrev i) = d i) ↔ ∑ i : Fin N, d i = 0 := by
  refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun hd ↦ ⟨cycPotential d, cycPotential_sub_cycPrev hd⟩⟩
  have hprev : (∑ i : Fin N, s (cycPrev i)) = ∑ i : Fin N, s i :=
    Equiv.sum_comp (cycNextEquiv N).symm s
  rw [Finset.sum_congr rfl (fun i _ ↦ (hs i).symm), Finset.sum_sub_distrib, hprev, sub_self]

/-! ### Guarded quadratic-over-mobility perspective and concave-mobility convexity -/

/-- Extended-nonnegative quadratic-over-mobility perspective `(mSq, v) ↦ mSq / v`, taking the value
`0` when `mSq ≤ 0` and `0 ≤ v`, `ENNReal.ofReal (mSq / v)` when `mSq > 0` and `0 < v`, and `⊤`
otherwise. -/
def quadOverMobility (mSq v : ℝ) : ℝ≥0∞ :=
  if mSq ≤ 0 ∧ 0 ≤ v then 0 else if 0 < v then ENNReal.ofReal (mSq / v) else ⊤

theorem quadOverMobility_def (mSq v : ℝ) :
    quadOverMobility mSq v =
      if mSq ≤ 0 ∧ 0 ≤ v then 0 else if 0 < v then ENNReal.ofReal (mSq / v) else ⊤ := by rfl

@[simp]
theorem quadOverMobility_zero_left {v : ℝ} (hv : 0 ≤ v) : quadOverMobility 0 v = 0 := by
  simp [quadOverMobility, hv]

@[simp]
theorem quadOverMobility_of_pos {mSq v : ℝ} (hm : 0 ≤ mSq) (hv : 0 < v) :
    quadOverMobility mSq v = ENNReal.ofReal (mSq / v) := by
  rw [quadOverMobility_def]
  by_cases hm0 : mSq ≤ 0
  · rw [le_antisymm hm0 hm]; simp [hv.le]
  · simp [hm0, hv]

/-- At vanishing mobility `v = 0` and strictly positive `mSq > 0`, `quadOverMobility mSq 0 = ⊤`. -/
theorem quadOverMobility_zero_right_of_pos {mSq : ℝ} (hm : 0 < mSq) :
    quadOverMobility mSq 0 = ⊤ := by
  rw [quadOverMobility_def]; split_ifs with h1 h2
  · linarith [h1.1]
  · linarith
  · rfl

/-- At vanishing mobility `v = 0` and nonnegative `mSq`, `quadOverMobility mSq 0` vanishes if and
only if `mSq = 0`. -/
theorem quadOverMobility_zero_right_eq_zero_iff {mSq : ℝ} (hm : 0 ≤ mSq) :
    quadOverMobility mSq 0 = 0 ↔ mSq = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ quadOverMobility_zero_left le_rfl⟩
  by_contra hne
  rw [quadOverMobility_zero_right_of_pos (lt_of_le_of_ne hm (Ne.symm hne))] at h
  exact ENNReal.top_ne_zero h

private lemma pos_combo_of_pos {r₁ r₂ a b : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : 0 < a * r₁ + b * r₂ := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    rw [hb1]
    simpa using hr₂
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hr₁) (mul_nonneg hb hr₂.le)

section InnerProductPerspective

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_combo_sq_diff_ident (r₁ r₂ a b : ℝ) (m₁ m₂ : E) :
    (a * r₁ + b * r₂) * (a * r₂ * ‖m₁‖ ^ 2 + b * r₁ * ‖m₂‖ ^ 2) -
        r₁ * r₂ * ‖a • m₁ + b • m₂‖ ^ 2 =
      a * b * ‖r₂ • m₁ - r₁ • m₂‖ ^ 2 := by
  have hsmul_sq (c : ℝ) (x : E) : ‖c • x‖ ^ 2 = c ^ 2 * ‖x‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [norm_add_sq_real, norm_sub_sq_real, hsmul_sq a m₁, hsmul_sq b m₂, hsmul_sq r₂ m₁,
    hsmul_sq r₁ m₂, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
    real_inner_smul_right]
  ring

/-- Quadratic-over-linear convexity inequality on a real inner product space `E` for positive
denominators `r₁, r₂ > 0` and convex weights `a, b ≥ 0` with `a + b = 1`. -/
theorem norm_combo_sq_div_le {r₁ r₂ a b : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (m₁ m₂ : E) :
    ‖a • m₁ + b • m₂‖ ^ 2 / (a * r₁ + b * r₂) ≤
      a * (‖m₁‖ ^ 2 / r₁) + b * (‖m₂‖ ^ 2 / r₂) := by
  have hden : 0 < a * r₁ + b * r₂ := pos_combo_of_pos hr₁ hr₂ ha hb hab
  have hr12 : 0 < r₁ * r₂ := mul_pos hr₁ hr₂
  rw [div_le_iff₀ hden, ← mul_le_mul_iff_right₀ hr12]
  have hrhs : r₁ * r₂ * ((a * (‖m₁‖ ^ 2 / r₁) + b * (‖m₂‖ ^ 2 / r₂)) * (a * r₁ + b * r₂)) =
      (a * r₁ + b * r₂) * (a * r₂ * ‖m₁‖ ^ 2 + b * r₁ * ‖m₂‖ ^ 2) := by
    have h1 : r₁ ≠ 0 := hr₁.ne'
    have h2 : r₂ ≠ 0 := hr₂.ne'
    field_simp
  rw [hrhs]
  have hdiff := norm_combo_sq_diff_ident r₁ r₂ a b m₁ m₂
  have hnonneg : 0 ≤ a * b * ‖r₂ • m₁ - r₁ • m₂‖ ^ 2 :=
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  linarith

/-- Strict quadratic-over-linear inequality on a real inner product space `E` for positive
denominators `r₁, r₂ > 0` and strictly positive weights `a, b > 0`: strict inequality holds if and
only if `r₂ • m₁ ≠ r₁ • m₂`. -/
theorem norm_combo_sq_div_lt_iff {r₁ r₂ a b : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (ha : 0 < a) (hb : 0 < b) (m₁ m₂ : E) :
    ‖a • m₁ + b • m₂‖ ^ 2 / (a * r₁ + b * r₂) <
        a * (‖m₁‖ ^ 2 / r₁) + b * (‖m₂‖ ^ 2 / r₂) ↔
      r₂ • m₁ ≠ r₁ • m₂ := by
  have hden : 0 < a * r₁ + b * r₂ := add_pos (mul_pos ha hr₁) (mul_pos hb hr₂)
  have hr12 : 0 < r₁ * r₂ := mul_pos hr₁ hr₂
  rw [div_lt_iff₀ hden, ← mul_lt_mul_iff_right₀ hr12]
  have hrhs : r₁ * r₂ * ((a * (‖m₁‖ ^ 2 / r₁) + b * (‖m₂‖ ^ 2 / r₂)) * (a * r₁ + b * r₂)) =
      (a * r₁ + b * r₂) * (a * r₂ * ‖m₁‖ ^ 2 + b * r₁ * ‖m₂‖ ^ 2) := by
    have h1 : r₁ ≠ 0 := hr₁.ne'
    have h2 : r₂ ≠ 0 := hr₂.ne'
    field_simp
  rw [hrhs, ← sub_pos, norm_combo_sq_diff_ident, mul_pos_iff_of_pos_left (mul_pos ha hb),
    sq_pos_iff, norm_ne_zero_iff, sub_ne_zero]

/-- If `V : X → ℝ` is concave and strictly positive on `C ⊆ X`, then the quadratic-over-mobility
functional `(ρ, m) ↦ ‖m‖ ^ 2 / V ρ` is jointly convex on `C ×ˢ Set.univ`. -/
theorem convexOn_norm_sq_div_of_concaveOn
    {X : Type*} [AddCommMonoid X] [Module ℝ X]
    {C : Set X} {V : X → ℝ} (hV : ConcaveOn ℝ C V) (hVpos : ∀ ρ ∈ C, 0 < V ρ) :
    ConvexOn ℝ (C ×ˢ (Set.univ : Set E)) (fun p : X × E ↦ ‖p.2‖ ^ 2 / V p.1) := by
  refine ⟨hV.1.prod convex_univ, ?_⟩
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  have hr₁ : 0 < V p₁.1 := hVpos p₁.1 hp₁.1
  have hr₂ : 0 < V p₂.1 := hVpos p₂.1 hp₂.1
  have hcomb : 0 < a * V p₁.1 + b * V p₂.1 := pos_combo_of_pos hr₁ hr₂ ha hb hab
  have hconc : a * V p₁.1 + b * V p₂.1 ≤ V (a • p₁.1 + b • p₂.1) := by
    simpa [smul_eq_mul] using hV.2 hp₁.1 hp₂.1 ha hb hab
  have hstep1 : ‖a • p₁.2 + b • p₂.2‖ ^ 2 / V (a • p₁.1 + b • p₂.1) ≤
      ‖a • p₁.2 + b • p₂.2‖ ^ 2 / (a * V p₁.1 + b * V p₂.1) :=
    div_le_div_of_nonneg_left (sq_nonneg _) hcomb hconc
  have hstep2 := norm_combo_sq_div_le hr₁ hr₂ ha hb hab p₁.2 p₂.2
  simpa only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] using
    hstep1.trans hstep2

end InnerProductPerspective

/-! ### Onsager logarithmic-mean mobility and Boltzmann entropy potential -/

/-- Linear Onsager drift mobility `V₁(r) = r`. -/
def onsagerDriftMobility (r : ℝ) : ℝ := r

theorem onsagerDriftMobility_def (r : ℝ) : onsagerDriftMobility r = r := by rfl

@[simp, grind =]
theorem onsagerDriftMobility_apply (r : ℝ) : onsagerDriftMobility r = r := by rfl

/-- Onsager logarithmic-mean reaction mobility `V₂(r₁, r₂) = α * Real.logMean r₁ r₂` with rate
parameter `α : ℝ`. -/
def onsagerReactionMobility (α r₁ r₂ : ℝ) : ℝ := α * Real.logMean r₁ r₂

theorem onsagerReactionMobility_def (α r₁ r₂ : ℝ) :
    onsagerReactionMobility α r₁ r₂ = α * Real.logMean r₁ r₂ := by rfl

@[simp, grind =]
theorem onsagerReactionMobility_apply (α r₁ r₂ : ℝ) :
    onsagerReactionMobility α r₁ r₂ = α * Real.logMean r₁ r₂ := by rfl

/-- Off the diagonal `r₁ ≠ r₂`, `onsagerReactionMobility α r₁ r₂` equals
`α * ((r₁ - r₂) / (log r₁ - log r₂))`. -/
theorem onsagerReactionMobility_of_ne (α : ℝ) {r₁ r₂ : ℝ} (hne : r₁ ≠ r₂) :
    onsagerReactionMobility α r₁ r₂ = α * ((r₁ - r₂) / (Real.log r₁ - Real.log r₂)) := by
  rw [onsagerReactionMobility_apply, Real.logMean_of_ne hne]

/-- Diagonal evaluation `onsagerReactionMobility α r r = α * r`. -/
theorem onsagerReactionMobility_self (α r : ℝ) : onsagerReactionMobility α r r = α * r := by simp

/-- Symmetry of `onsagerReactionMobility` in its two density arguments. -/
theorem onsagerReactionMobility_comm (α r₁ r₂ : ℝ) :
    onsagerReactionMobility α r₁ r₂ = onsagerReactionMobility α r₂ r₁ := by
  rw [onsagerReactionMobility_apply, onsagerReactionMobility_apply, Real.logMean_comm]

/-- Strict positivity of `onsagerReactionMobility α r₁ r₂` for `α > 0` and `r₁, r₂ > 0`. -/
theorem onsagerReactionMobility_pos {α r₁ r₂ : ℝ} (hα : 0 < α) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    0 < onsagerReactionMobility α r₁ r₂ :=
  (onsagerReactionMobility_apply α r₁ r₂).symm ▸ mul_pos hα (Real.logMean_pos hr₁ hr₂)

/-- Nonnegativity of `onsagerReactionMobility α r₁ r₂` for `α ≥ 0` and `r₁, r₂ > 0`. -/
theorem onsagerReactionMobility_nonneg {α r₁ r₂ : ℝ} (hα : 0 ≤ α) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    0 ≤ onsagerReactionMobility α r₁ r₂ :=
  (onsagerReactionMobility_apply α r₁ r₂).symm ▸ mul_nonneg hα (Real.logMean_nonneg hr₁ hr₂)

/-- Joint concavity of `onsagerReactionMobility α` on the positive quadrant `(0, ∞)^2` for
`α ≥ 0`. -/
theorem concaveOn_onsagerReactionMobility {α : ℝ} (hα : 0 ≤ α) :
    ConcaveOn ℝ {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} (fun p ↦ onsagerReactionMobility α p.1 p.2) := by
  change ConcaveOn ℝ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) _
  simpa only [onsagerReactionMobility_apply, Pi.smul_apply, smul_eq_mul] using
    Real.concaveOn_logMean.smul hα

/-- Partial `HasDerivAt` of `onsagerReactionMobility α` with respect to its first density argument
on `(0, ∞)^2`. -/
theorem hasDerivAt_onsagerReactionMobility_left (α : ℝ) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    HasDerivAt (fun x ↦ onsagerReactionMobility α x r₂)
      (α * (Real.expDivSubOne (Real.log (r₂ / r₁)) -
        deriv Real.expDivSubOne (Real.log (r₂ / r₁)))) r₁ := by
  simpa only [onsagerReactionMobility_apply] using
    (Real.hasDerivAt_logMean_left hr₁ hr₂).const_mul α

/-- Partial `HasDerivAt` of `onsagerReactionMobility α` with respect to its second density argument
on `(0, ∞)^2`. -/
theorem hasDerivAt_onsagerReactionMobility_right (α : ℝ) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    HasDerivAt (fun y ↦ onsagerReactionMobility α r₁ y)
      (α * ((r₁ / r₂) * deriv Real.expDivSubOne (Real.log (r₂ / r₁)))) r₂ := by
  simpa only [onsagerReactionMobility_apply] using
    (Real.hasDerivAt_logMean_right hr₁ hr₂).const_mul α

/-- Boltzmann entropy potential density `F(β, r) = -β * (r * log r)` with weight `β : ℝ`. -/
def boltzmannPotentialDensity (β r : ℝ) : ℝ := -β * (r * Real.log r)

theorem boltzmannPotentialDensity_def (β r : ℝ) :
    boltzmannPotentialDensity β r = -β * (r * Real.log r) := by rfl

@[simp, grind =]
theorem boltzmannPotentialDensity_apply (β r : ℝ) :
    boltzmannPotentialDensity β r = -β * (r * Real.log r) := by rfl

/-- Vanishing of `boltzmannPotentialDensity` at zero density `r = 0`. -/
theorem boltzmannPotentialDensity_zero (β : ℝ) : boltzmannPotentialDensity β 0 = 0 := by simp

/-- Vanishing of `boltzmannPotentialDensity` at unit density `r = 1`. -/
theorem boltzmannPotentialDensity_one (β : ℝ) : boltzmannPotentialDensity β 1 = 0 := by simp

/-- Convexity of `-boltzmannPotentialDensity β` on `[0, ∞)` for `β ≥ 0`. -/
theorem convexOn_neg_boltzmannPotentialDensity {β : ℝ} (hβ : 0 ≤ β) :
    ConvexOn ℝ (Set.Ici 0) (fun r ↦ -boltzmannPotentialDensity β r) := by
  have heq : (fun r ↦ -boltzmannPotentialDensity β r) = fun r ↦ β • (r * Real.log r) := by
    ext r; simp [smul_eq_mul]
  exact heq ▸ Real.convexOn_mul_log.smul hβ

/-- Strict convexity of `-boltzmannPotentialDensity β` on `[0, ∞)` for `β > 0`. -/
theorem strictConvexOn_neg_boltzmannPotentialDensity {β : ℝ} (hβ : 0 < β) :
    StrictConvexOn ℝ (Set.Ici 0) (fun r ↦ -boltzmannPotentialDensity β r) := by
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hmul := mul_lt_mul_of_pos_left (Real.strictConvexOn_mul_log.2 hx hy hxy ha hb hab) hβ
  simp only [boltzmannPotentialDensity_apply, smul_eq_mul] at hmul ⊢; linarith

/-- Derivative of `boltzmannPotentialDensity β` at any nonzero `r ≠ 0`. -/
theorem hasDerivAt_boltzmannPotentialDensity (β : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (boltzmannPotentialDensity β) (-β * (Real.log r + 1)) r := by
  rw [show boltzmannPotentialDensity β = fun y ↦ -β * (y * Real.log y) from
    funext (boltzmannPotentialDensity_apply β)]
  exact (Real.hasDerivAt_mul_log hr).const_mul (-β)

/-! ### Joint convexity and strict convexity of the multi-species Onsager–Boltzmann density -/

/-- Pointwise `N`-species Onsager–Boltzmann action density in dimension `d` evaluated on a state
`z = (ρ, m, s)` consisting of species densities `ρ`, fluxes `m`, and cyclic reaction sources `s`. -/
def onsagerBoltzmannDensity {d N : ℕ} (α : ℝ) (β : Fin N → ℝ)
    (z : (Fin N → ℝ) × (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → ℝ)) : ℝ :=
  ∑ i : Fin N,
    (‖z.2.1 i‖ ^ 2 / (2 * onsagerDriftMobility (z.1 i)) +
      (z.2.2 i) ^ 2 / (2 * onsagerReactionMobility α (z.1 i) (z.1 (cycNext i))) -
      boltzmannPotentialDensity (β i) (z.1 i))

theorem onsagerBoltzmannDensity_def {d N : ℕ} (α : ℝ) (β : Fin N → ℝ)
    (z : (Fin N → ℝ) × (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → ℝ)) :
    onsagerBoltzmannDensity α β z = ∑ i : Fin N,
      (‖z.2.1 i‖ ^ 2 / (2 * onsagerDriftMobility (z.1 i)) +
        (z.2.2 i) ^ 2 / (2 * onsagerReactionMobility α (z.1 i) (z.1 (cycNext i))) -
        boltzmannPotentialDensity (β i) (z.1 i)) := by rfl

@[simp, grind =]
theorem onsagerBoltzmannDensity_apply {d N : ℕ} (α : ℝ) (β : Fin N → ℝ)
    (z : (Fin N → ℝ) × (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → ℝ)) :
    onsagerBoltzmannDensity α β z = ∑ i : Fin N,
      (‖z.2.1 i‖ ^ 2 / (2 * onsagerDriftMobility (z.1 i)) +
        (z.2.2 i) ^ 2 / (2 * onsagerReactionMobility α (z.1 i) (z.1 (cycNext i))) -
        boltzmannPotentialDensity (β i) (z.1 i)) := by rfl

section OnsagerBoltzmannConvexity

private abbrev OnsagerState (d N : ℕ) :=
  (Fin N → ℝ) × (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → ℝ)

private def driftTerm {d N : ℕ} (z : OnsagerState d N) (i : Fin N) : ℝ :=
  ‖z.2.1 i‖ ^ 2 / (2 * onsagerDriftMobility (z.1 i))

private def reactTerm {d N : ℕ} (α : ℝ) (z : OnsagerState d N) (i : Fin N) : ℝ :=
  (z.2.2 i) ^ 2 / (2 * onsagerReactionMobility α (z.1 i) (z.1 (cycNext i)))

private lemma convex_posDensityDomain {d N : ℕ} :
    Convex ℝ {z : OnsagerState d N | ∀ i : Fin N, 0 < z.1 i} :=
  fun _ hz₁ _ hz₂ _ _ ha hb hab i ↦ pos_combo_of_pos (hz₁ i) (hz₂ i) ha hb hab

private lemma driftTerm_combo_le {d N : ℕ} {z₁ z₂ : OnsagerState d N}
    (hz₁ : ∀ i, 0 < z₁.1 i) (hz₂ : ∀ i, 0 < z₂.1 i)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (i : Fin N) :
    driftTerm (a • z₁ + b • z₂) i ≤ a * driftTerm z₁ i + b * driftTerm z₂ i := by
  dsimp only [driftTerm]
  have hr₁ : 0 < 2 * onsagerDriftMobility (z₁.1 i) := by simp [hz₁ i]
  have hr₂ : 0 < 2 * onsagerDriftMobility (z₂.1 i) := by simp [hz₂ i]
  have hlin : 2 * onsagerDriftMobility ((a • z₁ + b • z₂).1 i) =
      a * (2 * onsagerDriftMobility (z₁.1 i)) + b * (2 * onsagerDriftMobility (z₂.1 i)) := by
    simp only [onsagerDriftMobility_apply, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]; ring
  rw [hlin]
  simpa only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, Pi.add_apply,
    Pi.smul_apply] using norm_combo_sq_div_le hr₁ hr₂ ha hb hab (z₁.2.1 i) (z₂.2.1 i)

private lemma reactTerm_combo_le {d N : ℕ} {α : ℝ} (hα : 0 < α) {z₁ z₂ : OnsagerState d N}
    (hz₁ : ∀ i, 0 < z₁.1 i) (hz₂ : ∀ i, 0 < z₂.1 i)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (i : Fin N) :
    reactTerm α (a • z₁ + b • z₂) i ≤ a * reactTerm α z₁ i + b * reactTerm α z₂ i := by
  dsimp only [reactTerm]
  set v₁ := 2 * onsagerReactionMobility α (z₁.1 i) (z₁.1 (cycNext i))
  set v₂ := 2 * onsagerReactionMobility α (z₂.1 i) (z₂.1 (cycNext i))
  have hv₁ : 0 < v₁ := mul_pos zero_lt_two (onsagerReactionMobility_pos hα (hz₁ i) (hz₁ _))
  have hv₂ : 0 < v₂ := mul_pos zero_lt_two (onsagerReactionMobility_pos hα (hz₂ i) (hz₂ _))
  have hcomb : 0 < a * v₁ + b * v₂ := pos_combo_of_pos hv₁ hv₂ ha hb hab
  have hp₁ : ((z₁.1 i, z₁.1 (cycNext i)) : ℝ × ℝ) ∈ {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
    ⟨hz₁ i, hz₁ (cycNext i)⟩
  have hp₂ : ((z₂.1 i, z₂.1 (cycNext i)) : ℝ × ℝ) ∈ {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
    ⟨hz₂ i, hz₂ (cycNext i)⟩
  have hconc : a * v₁ + b * v₂ ≤
      2 * onsagerReactionMobility α ((a • z₁ + b • z₂).1 i) ((a • z₁ + b • z₂).1 (cycNext i)) := by
    simpa only [v₁, v₂, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, mul_add, mul_left_comm] using
      mul_le_mul_of_nonneg_left
        ((concaveOn_onsagerReactionMobility hα.le).2 hp₁ hp₂ ha hb hab) zero_le_two
  have hstep1 := div_le_div_of_nonneg_left (sq_nonneg ((a • z₁ + b • z₂).2.2 i)) hcomb hconc
  have hstep2 := norm_combo_sq_div_le hv₁ hv₂ ha hb hab (z₁.2.2 i) (z₂.2.2 i)
  have hnorm_sq (x : ℝ) : ‖x‖ ^ 2 = x ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
  simp only [smul_eq_mul, hnorm_sq] at hstep2
  exact hstep1.trans (by simpa only [Prod.snd_add, Prod.smul_snd, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul] using hstep2)

private lemma neg_boltzmannTerm_combo_le {d N : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {z₁ z₂ : OnsagerState d N} (hz₁ : ∀ i, 0 < z₁.1 i) (hz₂ : ∀ i, 0 < z₂.1 i)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (i : Fin N) :
    -boltzmannPotentialDensity β ((a • z₁ + b • z₂).1 i) ≤
      a * (-boltzmannPotentialDensity β (z₁.1 i)) + b * (-boltzmannPotentialDensity β (z₂.1 i)) :=
  (convexOn_neg_boltzmannPotentialDensity hβ).2 (hz₁ i).le (hz₂ i).le ha hb hab

/-- Joint convexity of `onsagerBoltzmannDensity α β` on the positive-density cone
`{z | ∀ i, 0 < z.1 i}` when `0 < α` and `∀ i, 0 ≤ β i`. -/
theorem convexOn_onsagerBoltzmannDensity {d N : ℕ} {α : ℝ} (hα : 0 < α)
    {β : Fin N → ℝ} (hβ : ∀ i : Fin N, 0 ≤ β i) :
    ConvexOn ℝ
      {z : (Fin N → ℝ) × (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → ℝ) |
        ∀ i : Fin N, 0 < z.1 i}
      (onsagerBoltzmannDensity α β) := by
  refine ⟨convex_posDensityDomain, fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_⟩
  simp only [onsagerBoltzmannDensity_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hd := driftTerm_combo_le hz₁ hz₂ ha hb hab i
  have hr := reactTerm_combo_le hα hz₁ hz₂ ha hb hab i
  have hp := neg_boltzmannTerm_combo_le (hβ i) hz₁ hz₂ ha hb hab i
  dsimp only [driftTerm, reactTerm] at hd hr
  linarith

/-- Joint strict convexity of `onsagerBoltzmannDensity α β` on the positive-density cone
`{z | ∀ i, 0 < z.1 i}` when `0 < α` and `∀ i, 0 < β i`. -/
theorem strictConvexOn_onsagerBoltzmannDensity {d N : ℕ} {α : ℝ} (hα : 0 < α)
    {β : Fin N → ℝ} (hβ : ∀ i : Fin N, 0 < β i) :
    StrictConvexOn ℝ
      {z : (Fin N → ℝ) × (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → ℝ) |
        ∀ i : Fin N, 0 < z.1 i}
      (onsagerBoltzmannDensity α β) := by
  refine ⟨convex_posDensityDomain, fun z₁ hz₁ z₂ hz₂ hne a b ha hb hab ↦ ?_⟩
  simp only [onsagerBoltzmannDensity_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ?_
  · have hd := driftTerm_combo_le hz₁ hz₂ ha.le hb.le hab i
    have hr := reactTerm_combo_le hα hz₁ hz₂ ha.le hb.le hab i
    have hp := neg_boltzmannTerm_combo_le (hβ i).le hz₁ hz₂ ha.le hb.le hab i
    dsimp only [driftTerm, reactTerm] at hd hr; linarith
  by_cases hρ : z₁.1 ≠ z₂.1
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hρ
    refine ⟨i₀, Finset.mem_univ i₀, ?_⟩
    have hd := driftTerm_combo_le hz₁ hz₂ ha.le hb.le hab i₀
    have hr := reactTerm_combo_le hα hz₁ hz₂ ha.le hb.le hab i₀
    have hp : -boltzmannPotentialDensity (β i₀) ((a • z₁ + b • z₂).1 i₀) <
        a * (-boltzmannPotentialDensity (β i₀) (z₁.1 i₀)) +
          b * (-boltzmannPotentialDensity (β i₀) (z₂.1 i₀)) :=
      (strictConvexOn_neg_boltzmannPotentialDensity (hβ i₀)).2
        (hz₁ i₀).le (hz₂ i₀).le hi₀ ha hb hab
    dsimp only [driftTerm, reactTerm] at hd hr; linarith
  · push Not at hρ
    by_cases hm : z₁.2.1 ≠ z₂.2.1
    · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hm
      refine ⟨i₀, Finset.mem_univ i₀, ?_⟩
      let r := 2 * onsagerDriftMobility (z₁.1 i₀)
      have hr_pos : 0 < r := by simp [r, hz₁ i₀]
      have hcomb_r : 2 * onsagerDriftMobility ((a • z₁ + b • z₂).1 i₀) = a * r + b * r := by
        simp only [r, onsagerDriftMobility_apply, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, hρ]; ring
      have hsmul_ne : r • z₁.2.1 i₀ ≠ r • z₂.2.1 i₀ :=
        fun hEq ↦ hi₀ (smul_right_injective (EuclideanSpace ℝ (Fin d)) hr_pos.ne' hEq)
      have hd_lt : driftTerm (a • z₁ + b • z₂) i₀ < a * driftTerm z₁ i₀ + b * driftTerm z₂ i₀ := by
        dsimp only [driftTerm]; rw [hcomb_r]
        simpa only [r, hρ, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst,
          Pi.add_apply, Pi.smul_apply] using
          (norm_combo_sq_div_lt_iff hr_pos hr_pos ha hb (z₁.2.1 i₀) (z₂.2.1 i₀)).mpr hsmul_ne
      have hr := reactTerm_combo_le hα hz₁ hz₂ ha.le hb.le hab i₀
      have hp := neg_boltzmannTerm_combo_le (hβ i₀).le hz₁ hz₂ ha.le hb.le hab i₀
      dsimp only [driftTerm, reactTerm] at hd_lt hr; linarith
    · push Not at hm
      have hs : z₁.2.2 ≠ z₂.2.2 := fun hs_eq ↦ hne (by ext <;> simp [hρ, hm, hs_eq])
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hs
      refine ⟨i₀, Finset.mem_univ i₀, ?_⟩
      let v := 2 * onsagerReactionMobility α (z₁.1 i₀) (z₁.1 (cycNext i₀))
      have hv_pos : 0 < v :=
        mul_pos zero_lt_two (onsagerReactionMobility_pos hα (hz₁ i₀) (hz₁ (cycNext i₀)))
      have hcomb_ρ (j : Fin N) : (a • z₁ + b • z₂).1 j = z₁.1 j := by
        simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hρ]
        rw [← add_mul, hab, one_mul]
      have hcomb_v : a * v + b * v = v := by rw [← add_mul, hab, one_mul]
      have hsmul_ne : v • z₁.2.2 i₀ ≠ v • z₂.2.2 i₀ :=
        by simpa only [smul_eq_mul] using (mul_right_injective₀ hv_pos.ne').ne hi₀
      have hr_lt_norm :=
        (norm_combo_sq_div_lt_iff hv_pos hv_pos ha hb (z₁.2.2 i₀) (z₂.2.2 i₀)).mpr hsmul_ne
      have hnorm_sq (x : ℝ) : ‖x‖ ^ 2 = x ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
      simp only [smul_eq_mul, hnorm_sq, hcomb_v] at hr_lt_norm
      have hr_lt :
          reactTerm α (a • z₁ + b • z₂) i₀ < a * reactTerm α z₁ i₀ + b * reactTerm α z₂ i₀ := by
        dsimp only [reactTerm]; rw [hcomb_ρ i₀, hcomb_ρ (cycNext i₀)]
        simpa only [v, hρ, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul] using hr_lt_norm
      have hd := driftTerm_combo_le hz₁ hz₂ ha.le hb.le hab i₀
      have hp := neg_boltzmannTerm_combo_le (hβ i₀).le hz₁ hz₂ ha.le hb.le hab i₀
      dsimp only [driftTerm, reactTerm] at hd hr_lt; linarith

end OnsagerBoltzmannConvexity

/-! ### Proximal flux and source square-completion identity -/

section ProximalFlux

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exact completion of the square for the proximal kinetic/reaction flux objective on a real inner
product space `E` with positive step size `σ > 0` and mobility `v > 0`. -/
theorem proxFlux_complete_sq {σ v : ℝ} (hσ : 0 < σ) (hv : 0 < v) (m mBar : E) :
    ‖m‖ ^ 2 / (2 * v) + ‖m - mBar‖ ^ 2 / (2 * σ) =
      ‖mBar‖ ^ 2 / (2 * (σ + v)) +
        ((σ + v) / (2 * σ * v)) * ‖m - (v / (σ + v)) • mBar‖ ^ 2 := by
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have hv_ne : v ≠ 0 := hv.ne'
  have hsum_ne : σ + v ≠ 0 := (add_pos hσ hv).ne'
  have hsmul_sq : ‖(v / (σ + v)) • mBar‖ ^ 2 = (v / (σ + v)) ^ 2 * ‖mBar‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [norm_sub_sq_real m mBar, norm_sub_sq_real m ((v / (σ + v)) • mBar), hsmul_sq,
    real_inner_smul_right]
  field_simp
  ring

/-- Global lower bound `‖mBar‖ ^ 2 / (2 * (σ + v))` for the proximal flux/source objective. -/
theorem proxFlux_min_le {σ v : ℝ} (hσ : 0 < σ) (hv : 0 < v) (m mBar : E) :
    ‖mBar‖ ^ 2 / (2 * (σ + v)) ≤ ‖m‖ ^ 2 / (2 * v) + ‖m - mBar‖ ^ 2 / (2 * σ) := by
  rw [proxFlux_complete_sq hσ hv]
  have hcoeff : 0 ≤ (σ + v) / (2 * σ * v) :=
    div_nonneg (add_pos hσ hv).le (mul_pos (mul_pos zero_lt_two hσ) hv).le
  exact le_add_of_nonneg_right (mul_nonneg hcoeff (sq_nonneg _))

/-- Strict optimality gap of the proximal flux/source objective away from `(v / (σ + v)) • mBar`. -/
theorem proxFlux_lt_of_ne {σ v : ℝ} (hσ : 0 < σ) (hv : 0 < v) {m mBar : E}
    (hne : m ≠ (v / (σ + v)) • mBar) :
    ‖mBar‖ ^ 2 / (2 * (σ + v)) < ‖m‖ ^ 2 / (2 * v) + ‖m - mBar‖ ^ 2 / (2 * σ) := by
  rw [proxFlux_complete_sq hσ hv]
  have hcoeff : 0 < (σ + v) / (2 * σ * v) :=
    div_pos (add_pos hσ hv) (mul_pos (mul_pos zero_lt_two hσ) hv)
  have hsq : 0 < ‖m - (v / (σ + v)) • mBar‖ ^ 2 :=
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
  exact lt_add_of_pos_right _ (mul_pos hcoeff hsq)

/-- The proximal flux/source objective attains the minimum value `‖mBar‖ ^ 2 / (2 * (σ + v))` at
`m` if and only if `m = (v / (σ + v)) • mBar`. -/
theorem proxFlux_eq_min_iff {σ v : ℝ} (hσ : 0 < σ) (hv : 0 < v) (m mBar : E) :
    ‖m‖ ^ 2 / (2 * v) + ‖m - mBar‖ ^ 2 / (2 * σ) = ‖mBar‖ ^ 2 / (2 * (σ + v)) ↔
      m = (v / (σ + v)) • mBar := by
  constructor
  · intro hEq
    by_contra hne
    exact (proxFlux_lt_of_ne hσ hv hne).ne' hEq
  · rintro rfl
    simp [proxFlux_complete_sq hσ hv]

/-- Characterization of the unique global minimizer of the proximal flux/source objective on `E`:
`m₀` minimizes `m ↦ ‖m‖ ^ 2 / (2 * v) + ‖m - mBar‖ ^ 2 / (2 * σ)` over `Set.univ` if and only if
`m₀ = (v / (σ + v)) • mBar`. -/
theorem isMinOn_proxFlux_iff {σ v : ℝ} (hσ : 0 < σ) (hv : 0 < v) (m₀ mBar : E) :
    IsMinOn (fun m : E ↦ ‖m‖ ^ 2 / (2 * v) + ‖m - mBar‖ ^ 2 / (2 * σ)) Set.univ m₀ ↔
      m₀ = (v / (σ + v)) • mBar := by
  rw [isMinOn_univ_iff]
  constructor
  · intro hmin
    have hle := hmin ((v / (σ + v)) • mBar)
    rw [(proxFlux_eq_min_iff hσ hv ((v / (σ + v)) • mBar) mBar).mpr rfl] at hle
    exact (proxFlux_eq_min_iff hσ hv m₀ mBar).mp
      (le_antisymm hle (proxFlux_min_le hσ hv m₀ mBar))
  · rintro rfl m
    rw [(proxFlux_eq_min_iff hσ hv ((v / (σ + v)) • mBar) mBar).mpr rfl]
    exact proxFlux_min_le hσ hv m mBar

end ProximalFlux

end Papers.arxiv_2404_01586

end
end
