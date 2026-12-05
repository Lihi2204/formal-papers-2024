module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nour Jamoussi, Giuseppe Serra, Photios A.
   Stavrou, Marios Kountouris, "Information-Geometric Barycenters for Bayesian Federated
   Learning", arXiv:2412.11646 (v1), https://arxiv.org/abs/2412.11646. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11646.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Convergence of Barycentric Aggregation in Bayesian Federated Learning (`BA-BFL`)

This module formalizes Theorem 3.1 of Jamoussi, Serra, Stavrou, and
Kountouris (`arXiv:2412.11646v1`), establishing that `BA-BFL` under Reverse-KL Barycenter (`RKLB`)
or Squared 2-Wasserstein Barycenter (`WB`) aggregation is conjugate to weighted `FedAvg` on the
open convex natural/square-root coordinate cone $\hat{\Psi} = \mathbb{R}^\iota \times
(0, \infty)^\iota$ and therefore inherits non-convex $L$-smooth `FedAvg` stationarity bounds:

* `validNaturalCone_convex`, `validNaturalCone_isOpen`: convexity and openness (for finite $\iota$)
  of the reparameterized cone `ValidNaturalCone ι`.
* `fRKL_mem_validNaturalCone`, `fRKL_left_inv`, `fRKL_right_inv`, `fRKL_involution`,
  `fW2_mem_validNaturalCone`, `fW2_left_inv`, `fW2_right_inv`: bijective coordinate transforms
  $F_{\mathrm{RKL}}$ and $F_{W_2^2}$ between `MeanFieldGaussianParams ι` and `ValidNaturalCone ι`.
* `fRKL_rklBarycenter`, `rklBarycenter_eq_fRKLInv_sum`, `fW2_w2Barycenter`,
  `w2Barycenter_eq_fW2Inv_sum`: exact linearization of `RKLB` and `WB` aggregation in
  reparameterized coordinates.
* `local_objective_inf_eq`, `local_objective_minimizer_iff`: equivalence of local variational
  objective infima and global minimizers under reparameterization.
* `babflIterate_conjugate_fedAvgIterate`, `babflPartialIterate_conjugate_fedAvgPartialIterate`,
  `babflIterate_rklBarycenter_eq_fedAvg`, `babflIterate_w2Barycenter_eq_fedAvg`: multi-round
  dynamical conjugacy between `BA-BFL` (with full or partial client participation) and `FedAvg`.
* `fedAvg_nonconvex_stationarity`, `babfl_rkl_nonconvex_stationarity`,
  `babfl_w2_nonconvex_stationarity`: non-convex $L$-smooth `FedAvg` stationarity bound and its
  transfer to `BA-BFL` under `RKLB` and `WB`, together with a concrete non-vacuous witness
  `babfl_convergence_nonvacuous_witness`.

## Source correspondence

* `main.tex`:
  - Theorem 3.1 (`\label{th:convergence}`, lines 322–324): `fedAvg_nonconvex_stationarity`,
    `babfl_rkl_nonconvex_stationarity`, `babfl_w2_nonconvex_stationarity`.
  - Eq. (`\label{th:conv:eq1}`, lines 329–331): `local_objective_inf_eq`,
    `local_objective_minimizer_iff`.
  - Eq. (`\label{th:conv:eq2}`, lines 334–336): `fRKL_rklBarycenter`,
    `rklBarycenter_eq_fRKLInv_sum`, `fW2_w2Barycenter`, `w2Barycenter_eq_fW2Inv_sum`,
    `babflIterate_conjugate_fedAvgIterate`, `babflPartialIterate_conjugate_fedAvgPartialIterate`.
  - Coordinate bijections (lines 339–343): `fRKL_mem_validNaturalCone`, `fRKL_left_inv`,
    `fRKL_right_inv`, `fRKL_involution`, `fW2_mem_validNaturalCone`, `fW2_left_inv`,
    `fW2_right_inv`.
-/

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators

namespace Papers.arxiv_2412_11646

public section

/-! ### Geometry and Coordinate Bijections on `ValidNaturalCone` -/

/-- The natural/square-root parameter cone $\hat{\Psi} = \mathbb{R}^\iota \times
(0, \infty)^\iota$ is convex over $\mathbb{R}$. -/
theorem validNaturalCone_convex (ι : Type*) : Convex ℝ (ValidNaturalCone ι) := by
  intro η₁ h₁ η₂ h₂ a b ha hb hab j
  change 0 < a * η₁.2 j + b * η₂.2 j
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab
    rw [hab, zero_mul, zero_add, one_mul]
    exact h₂ j
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (h₁ j)) (mul_nonneg hb (h₂ j).le)

/-- Any simplex-weighted combination of elements in `ValidNaturalCone ι` lies in
`ValidNaturalCone ι`. -/
theorem ValidNaturalCone.sum_mem {ι κ : Type*} [Fintype κ] (w : SimplexWeights κ)
    {η : κ → MeanFieldNaturalParams ι} (hη : ∀ k, η k ∈ ValidNaturalCone ι) :
    (∑ k, w.weights k • η k) ∈ ValidNaturalCone ι := by
  intro j
  have hcoord : (∑ k, w.weights k • η k).2 j = ∑ k, w.weights k * (η k).2 j := by
    simp [Prod.snd_sum]
  rw [hcoord]
  exact w.sum_mul_pos fun k ↦ hη k j

/-- For a finite index set $\iota$, `ValidNaturalCone ι` is an open subset of
`MeanFieldNaturalParams ι`. -/
theorem validNaturalCone_isOpen (ι : Type*) [Finite ι] : IsOpen (ValidNaturalCone ι) := by
  have heq : ValidNaturalCone ι = ⋂ j : ι, {η : MeanFieldNaturalParams ι | 0 < η.2 j} := by
    ext η
    simp [mem_validNaturalCone_iff]
  rw [heq]
  exact isOpen_iInter_of_finite fun j ↦
    isOpen_lt continuous_const ((continuous_apply j).comp continuous_snd)

/-- The image of any mean-field Gaussian parameter under $F_{\mathrm{RKL}}$ lies in
`ValidNaturalCone ι`. -/
theorem fRKL_mem_validNaturalCone {ι : Type*} (ψ : MeanFieldGaussianParams ι) :
    fRKL ψ ∈ ValidNaturalCone ι :=
  fun j ↦ inv_pos.2 (ψ.var_pos j)

/-- Left inverse property $F_{\mathrm{RKL}}^{-1}(F_{\mathrm{RKL}}(\psi)) = \psi$. -/
@[simp]
theorem fRKL_left_inv {ι : Type*} (ψ : MeanFieldGaussianParams ι)
    (h : fRKL ψ ∈ ValidNaturalCone ι := fRKL_mem_validNaturalCone ψ) :
    fRKLInv (fRKL ψ) h = ψ := by
  ext j
  · simp [div_inv_eq_mul, div_mul_cancel₀ _ (ψ.var_pos j).ne']
  · simp

/-- Right inverse property $F_{\mathrm{RKL}}(F_{\mathrm{RKL}}^{-1}(\eta)) = \eta$ for
$\eta \in \hat{\Psi}$. -/
@[simp]
theorem fRKL_right_inv {ι : Type*} (η : MeanFieldNaturalParams ι)
    (hη : η ∈ ValidNaturalCone ι) :
    fRKL (fRKLInv η hη) = η := by
  ext j
  · simp [div_inv_eq_mul, div_mul_cancel₀ _ (hη j).ne']
  · simp

/-- Coordinatewise involution identity verifying $F_{\mathrm{RKL}}^{-1}(\nu, \psi) =
F_{\mathrm{RKL}}(\nu, \psi)$ (`main.tex:341`): applying the map $(a, b) \mapsto (a / b, b^{-1})$
twice to any $(\mu, \sigma^2)$ with $\sigma^2 > 0$ returns $(\mu, \sigma^2)$. -/
theorem fRKL_involution {ι : Type*} (ψ : MeanFieldGaussianParams ι) :
    (fun j ↦ (fRKL ψ).1 j / (fRKL ψ).2 j) = ψ.mean ∧
      (fun j ↦ ((fRKL ψ).2 j)⁻¹) = ψ.var := by
  refine ⟨funext fun j ↦ ?_, funext fun j ↦ ?_⟩
  · simp [div_inv_eq_mul, div_mul_cancel₀ _ (ψ.var_pos j).ne']
  · simp

/-- The image of any mean-field Gaussian parameter under $F_{W_2^2}$ lies in
`ValidNaturalCone ι`. -/
theorem fW2_mem_validNaturalCone {ι : Type*} (ψ : MeanFieldGaussianParams ι) :
    fW2 ψ ∈ ValidNaturalCone ι :=
  fun j ↦ Real.sqrt_pos.2 (ψ.var_pos j)

/-- Left inverse property $F_{W_2^2}^{-1}(F_{W_2^2}(\psi)) = \psi$. -/
@[simp]
theorem fW2_left_inv {ι : Type*} (ψ : MeanFieldGaussianParams ι)
    (h : fW2 ψ ∈ ValidNaturalCone ι := fW2_mem_validNaturalCone ψ) :
    fW2Inv (fW2 ψ) h = ψ := by
  ext j
  · rfl
  · exact Real.sq_sqrt (ψ.var_pos j).le

/-- Right inverse property $F_{W_2^2}(F_{W_2^2}^{-1}(\eta)) = \eta$ for
$\eta \in \hat{\Psi}$. -/
@[simp]
theorem fW2_right_inv {ι : Type*} (η : MeanFieldNaturalParams ι)
    (hη : η ∈ ValidNaturalCone ι) :
    fW2 (fW2Inv η hη) = η := by
  ext j
  · rfl
  · exact Real.sqrt_sq (hη j).le

/-! ### Linearization of `RKLB` and `WB` Aggregation -/

/-- Exact linearization of Reverse-KL Barycenter aggregation (`RKLB`) under $F_{\mathrm{RKL}}$:
$F_{\mathrm{RKL}}(\mathrm{RKLB}(w, p)) = \sum_k w_k F_{\mathrm{RKL}}(p_k)$. -/
theorem fRKL_rklBarycenter {ι κ : Type*} [Fintype κ] (w : SimplexWeights κ)
    (p : κ → MeanFieldGaussianParams ι) :
    fRKL (rklBarycenter w p) = ∑ k, w.weights k • fRKL (p k) := by
  ext j
  · have hvar : (rklBarycenter w p).var j ≠ 0 := ((rklBarycenter w p).var_pos j).ne'
    simp only [fRKL_fst, rklBarycenter_mean, Prod.fst_sum, Finset.sum_apply, Prod.smul_fst,
      Pi.smul_apply, smul_eq_mul]
    rw [mul_div_cancel_left₀ _ hvar]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  · simp [Prod.snd_sum]

/-- Closed-form `RKLB` aggregation equals $F_{\mathrm{RKL}}^{-1}\!\left(\sum_k w_k
F_{\mathrm{RKL}}(p_k)\right)$ (`\ref{th:conv:eq2}`). -/
theorem rklBarycenter_eq_fRKLInv_sum {ι κ : Type*} [Fintype κ] (w : SimplexWeights κ)
    (p : κ → MeanFieldGaussianParams ι) :
    rklBarycenter w p =
      fRKLInv (∑ k, w.weights k • fRKL (p k))
        (ValidNaturalCone.sum_mem w fun k ↦ fRKL_mem_validNaturalCone (p k)) := by
  calc
    rklBarycenter w p =
        fRKLInv (fRKL (rklBarycenter w p)) (fRKL_mem_validNaturalCone _) :=
      (fRKL_left_inv _).symm
    _ = fRKLInv (∑ k, w.weights k • fRKL (p k))
          (ValidNaturalCone.sum_mem w fun k ↦ fRKL_mem_validNaturalCone (p k)) := by
      congr 1
      exact fRKL_rklBarycenter w p

/-- Exact linearization of Squared 2-Wasserstein Barycenter aggregation (`WB`) under
$F_{W_2^2}$: $F_{W_2^2}(\mathrm{WB}(w, p)) = \sum_k w_k F_{W_2^2}(p_k)$. -/
theorem fW2_w2Barycenter {ι κ : Type*} [Fintype κ] (w : SimplexWeights κ)
    (p : κ → MeanFieldGaussianParams ι) :
    fW2 (w2Barycenter w p) = ∑ k, w.weights k • fW2 (p k) := by
  ext j
  · simp [Prod.fst_sum]
  · simp [Prod.snd_sum, Real.sqrt_sq (w.sum_mul_pos fun k ↦ Real.sqrt_pos.2 ((p k).var_pos j)).le]

/-- Closed-form `WB` aggregation equals $F_{W_2^2}^{-1}\!\left(\sum_k w_k
F_{W_2^2}(p_k)\right)$ (`\ref{th:conv:eq2}`). -/
theorem w2Barycenter_eq_fW2Inv_sum {ι κ : Type*} [Fintype κ] (w : SimplexWeights κ)
    (p : κ → MeanFieldGaussianParams ι) :
    w2Barycenter w p =
      fW2Inv (∑ k, w.weights k • fW2 (p k))
        (ValidNaturalCone.sum_mem w fun k ↦ fW2_mem_validNaturalCone (p k)) := by
  calc
    w2Barycenter w p =
        fW2Inv (fW2 (w2Barycenter w p)) (fW2_mem_validNaturalCone _) :=
      (fW2_left_inv _).symm
    _ = fW2Inv (∑ k, w.weights k • fW2 (p k))
          (ValidNaturalCone.sum_mem w fun k ↦ fW2_mem_validNaturalCone (p k)) := by
      congr 1
      exact fW2_w2Barycenter w p

/-! ### Local Objective Equivalence and `BA-BFL` $\leftrightarrow$ `FedAvg` Conjugacy -/

/-- Infimum equivalence (`\ref{th:conv:eq1}`): for any bijection $F : \Psi \to \hat{\Psi}$ onto
`ValidNaturalCone ι` with inverse $F^{-1}$, optimizing a client objective $f_i(\psi)$ over $\Psi$
has the exact same infimum as optimizing $f_i(F^{-1}(\hat{\psi}))$ over $\hat{\Psi}$. -/
theorem local_objective_inf_eq {Ψ κ ι : Type*} (F : Ψ → MeanFieldNaturalParams ι)
    (hF : ∀ ψ, F ψ ∈ ValidNaturalCone ι)
    (Finv : ∀ η ∈ ValidNaturalCone ι, Ψ)
    (hleft : ∀ ψ, Finv (F ψ) (hF ψ) = ψ)
    (f : κ → Ψ → ℝ) (i : κ) :
    sInf (Set.range (fun ψ ↦ f i ψ)) =
      sInf (Set.range (fun η : ValidNaturalCone ι ↦ f i (Finv η.1 η.2))) := by
  congr 1
  ext y
  constructor
  · rintro ⟨ψ, rfl⟩
    refine ⟨⟨F ψ, hF ψ⟩, ?_⟩
    dsimp only
    rw [hleft]
  · rintro ⟨η, rfl⟩
    exact ⟨Finv η.1 η.2, rfl⟩

/-- Global minimizer equivalence (`\ref{th:conv:eq1}`): $\psi^*$ is a global minimizer of $f_i$
on $\Psi$ if and only if $F(\psi^*)$ is a global minimizer of $\hat{\psi} \mapsto
f_i(F^{-1}(\hat{\psi}))$ on `ValidNaturalCone ι`. -/
theorem local_objective_minimizer_iff {Ψ κ ι : Type*} (F : Ψ → MeanFieldNaturalParams ι)
    (hF : ∀ ψ, F ψ ∈ ValidNaturalCone ι)
    (Finv : ∀ η ∈ ValidNaturalCone ι, Ψ)
    (hleft : ∀ ψ, Finv (F ψ) (hF ψ) = ψ)
    (f : κ → Ψ → ℝ) (i : κ) (ψStar : Ψ) :
    IsMinOn (f i) Set.univ ψStar ↔
      IsMinOn (fun η : ValidNaturalCone ι ↦ f i (Finv η.1 η.2)) Set.univ ⟨F ψStar, hF ψStar⟩ := by
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_univ, forall_true_left,
    hleft]
  constructor
  · intro hmin η
    exact hmin (Finv η.1 η.2)
  · intro hmin ψ
    have h := hmin ⟨F ψ, hF ψ⟩
    simpa [hleft] using h

/-- Single-round conjugacy between `BA-BFL` and `FedAvg` whenever `agg` linearizes under $F$
and client local updates are $F$-conjugate to `natUpdate`. -/
theorem babflRound_conjugate_fedAvgRound {Ψ κ ι : Type*} [Fintype κ]
    (F : Ψ → MeanFieldNaturalParams ι)
    (agg : (κ → Ψ) → Ψ) (w : SimplexWeights κ)
    (hagg : ∀ p : κ → Ψ, F (agg p) = ∑ k, w.weights k • F (p k))
    (localUpdate : ℕ → κ → Ψ → Ψ)
    (natUpdate : ℕ → κ → MeanFieldNaturalParams ι → MeanFieldNaturalParams ι)
    (hlocal : ∀ r k ψ, F (localUpdate r k ψ) = natUpdate r k (F ψ))
    (r : ℕ) (ψ : Ψ) :
    F (babflRound localUpdate agg r ψ) = fedAvgRound w natUpdate r (F ψ) := by
  rw [babflRound_def, hagg, fedAvgRound_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hlocal]

/-- Multi-round conjugacy (`\ref{th:conv:eq2}`): for every communication round $r \in \mathbb{N}$,
$F(\psi_g^r) = \hat{\psi}_g^r$ where $\hat{\psi}_g^r$ is the `FedAvg` trajectory initialized at
$F(\psi_g^0)$. -/
theorem babflIterate_conjugate_fedAvgIterate {Ψ κ ι : Type*} [Fintype κ]
    (F : Ψ → MeanFieldNaturalParams ι)
    (agg : (κ → Ψ) → Ψ) (w : SimplexWeights κ)
    (hagg : ∀ p : κ → Ψ, F (agg p) = ∑ k, w.weights k • F (p k))
    (localUpdate : ℕ → κ → Ψ → Ψ)
    (natUpdate : ℕ → κ → MeanFieldNaturalParams ι → MeanFieldNaturalParams ι)
    (hlocal : ∀ r k ψ, F (localUpdate r k ψ) = natUpdate r k (F ψ))
    (ψ₀ : Ψ) (r : ℕ) :
    F (babflIterate localUpdate agg ψ₀ r) = fedAvgIterate w natUpdate (F ψ₀) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [babflIterate_succ, fedAvgIterate_succ,
      babflRound_conjugate_fedAvgRound F agg w hagg localUpdate natUpdate hlocal, ih]

/-- Inverse-coordinate recovery of the `BA-BFL` trajectory from the conjugate `FedAvg`
trajectory for every round $r \in \mathbb{N}$. -/
theorem babflIterate_eq_finv_fedAvgIterate {Ψ κ ι : Type*} [Fintype κ]
    (F : Ψ → MeanFieldNaturalParams ι)
    (hF : ∀ ψ, F ψ ∈ ValidNaturalCone ι)
    (Finv : ∀ η ∈ ValidNaturalCone ι, Ψ)
    (hleft : ∀ ψ, Finv (F ψ) (hF ψ) = ψ)
    (agg : (κ → Ψ) → Ψ) (w : SimplexWeights κ)
    (hagg : ∀ p : κ → Ψ, F (agg p) = ∑ k, w.weights k • F (p k))
    (localUpdate : ℕ → κ → Ψ → Ψ)
    (natUpdate : ℕ → κ → MeanFieldNaturalParams ι → MeanFieldNaturalParams ι)
    (hlocal : ∀ r k ψ, F (localUpdate r k ψ) = natUpdate r k (F ψ))
    (ψ₀ : Ψ) (r : ℕ) :
    ∃ hmem : fedAvgIterate w natUpdate (F ψ₀) r ∈ ValidNaturalCone ι,
      babflIterate localUpdate agg ψ₀ r = Finv (fedAvgIterate w natUpdate (F ψ₀) r) hmem := by
  have hconj := babflIterate_conjugate_fedAvgIterate F agg w hagg localUpdate natUpdate hlocal ψ₀ r
  have hmem : fedAvgIterate w natUpdate (F ψ₀) r ∈ ValidNaturalCone ι := by
    rw [← hconj]
    exact hF _
  refine ⟨hmem, ?_⟩
  calc
    babflIterate localUpdate agg ψ₀ r =
        Finv (F (babflIterate localUpdate agg ψ₀ r)) (hF _) := (hleft _).symm
    _ = Finv (fedAvgIterate w natUpdate (F ψ₀) r) hmem := by congr 1

/-- One communication round of `FedAvg` with partial client participation $\mathcal{S}_r
\subseteq \kappa$ (Algorithm 1, line 2): active clients $k \in \mathcal{S}_r$ apply
`localUpdate r k x`, while inactive clients retain $x$. -/
def fedAvgPartialRound {V κ : Type*} [AddCommMonoid V] [Module ℝ V] [Fintype κ] [DecidableEq κ]
    (active : ℕ → Finset κ) (w : SimplexWeights κ)
    (localUpdate : ℕ → κ → V → V) (r : ℕ) (x : V) : V :=
  ∑ k, w.weights k • if k ∈ active r then localUpdate r k x else x

/-- Multi-round `FedAvg` iterate sequence under partial client participation $\mathcal{S}_r$. -/
def fedAvgPartialIterate {V κ : Type*} [AddCommMonoid V] [Module ℝ V] [Fintype κ] [DecidableEq κ]
    (active : ℕ → Finset κ) (w : SimplexWeights κ)
    (localUpdate : ℕ → κ → V → V) (x₀ : V) : ℕ → V
  | 0 => x₀
  | r + 1 => fedAvgPartialRound active w localUpdate r
      (fedAvgPartialIterate active w localUpdate x₀ r)

@[simp]
theorem fedAvgPartialIterate_zero {V κ : Type*} [AddCommMonoid V] [Module ℝ V] [Fintype κ]
    [DecidableEq κ] (active : ℕ → Finset κ) (w : SimplexWeights κ)
    (localUpdate : ℕ → κ → V → V) (x₀ : V) :
    fedAvgPartialIterate active w localUpdate x₀ 0 = x₀ := by
  simp [fedAvgPartialIterate]

@[simp]
theorem fedAvgPartialIterate_succ {V κ : Type*} [AddCommMonoid V] [Module ℝ V] [Fintype κ]
    [DecidableEq κ] (active : ℕ → Finset κ) (w : SimplexWeights κ)
    (localUpdate : ℕ → κ → V → V) (x₀ : V) (r : ℕ) :
    fedAvgPartialIterate active w localUpdate x₀ (r + 1) =
      fedAvgPartialRound active w localUpdate r
        (fedAvgPartialIterate active w localUpdate x₀ r) := by
  simp [fedAvgPartialIterate]

/-- Multi-round conjugacy between partial-participation `BA-BFL` (Algorithm 1, line 2) and
partial-participation `FedAvg`. -/
theorem babflPartialIterate_conjugate_fedAvgPartialIterate {Ψ κ ι : Type*} [Fintype κ]
    [DecidableEq κ] (active : ℕ → Finset κ)
    (F : Ψ → MeanFieldNaturalParams ι)
    (agg : (κ → Ψ) → Ψ) (w : SimplexWeights κ)
    (hagg : ∀ p : κ → Ψ, F (agg p) = ∑ k, w.weights k • F (p k))
    (localUpdate : ℕ → κ → Ψ → Ψ)
    (natUpdate : ℕ → κ → MeanFieldNaturalParams ι → MeanFieldNaturalParams ι)
    (hlocal : ∀ r k ψ, F (localUpdate r k ψ) = natUpdate r k (F ψ))
    (ψ₀ : Ψ) (r : ℕ) :
    F (babflPartialIterate active localUpdate agg ψ₀ r) =
      fedAvgPartialIterate active w natUpdate (F ψ₀) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [babflPartialIterate_succ, fedAvgPartialIterate_succ, babflPartialRound_def, hagg,
      fedAvgPartialRound]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    split_ifs <;> simp [hlocal, ih]

/-- Specialization of multi-round conjugacy to `BA-BFL` with Reverse-KL Barycenter (`RKLB`). -/
theorem babflIterate_rklBarycenter_eq_fedAvg {ι κ : Type*} [Fintype κ]
    (w : SimplexWeights κ)
    (localUpdate : ℕ → κ → MeanFieldGaussianParams ι → MeanFieldGaussianParams ι)
    (natUpdate : ℕ → κ → MeanFieldNaturalParams ι → MeanFieldNaturalParams ι)
    (hlocal : ∀ r k ψ, fRKL (localUpdate r k ψ) = natUpdate r k (fRKL ψ))
    (ψ₀ : MeanFieldGaussianParams ι) (r : ℕ) :
    fRKL (babflIterate localUpdate (rklBarycenter w) ψ₀ r) =
      fedAvgIterate w natUpdate (fRKL ψ₀) r :=
  babflIterate_conjugate_fedAvgIterate fRKL (rklBarycenter w) w (fRKL_rklBarycenter w)
    localUpdate natUpdate hlocal ψ₀ r

/-- Specialization of multi-round conjugacy to `BA-BFL` with Squared 2-Wasserstein Barycenter
(`WB`). -/
theorem babflIterate_w2Barycenter_eq_fedAvg {ι κ : Type*} [Fintype κ]
    (w : SimplexWeights κ)
    (localUpdate : ℕ → κ → MeanFieldGaussianParams ι → MeanFieldGaussianParams ι)
    (natUpdate : ℕ → κ → MeanFieldNaturalParams ι → MeanFieldNaturalParams ι)
    (hlocal : ∀ r k ψ, fW2 (localUpdate r k ψ) = natUpdate r k (fW2 ψ))
    (ψ₀ : MeanFieldGaussianParams ι) (r : ℕ) :
    fW2 (babflIterate localUpdate (w2Barycenter w) ψ₀ r) =
      fedAvgIterate w natUpdate (fW2 ψ₀) r :=
  babflIterate_conjugate_fedAvgIterate fW2 (w2Barycenter w) w (fW2_w2Barycenter w)
    localUpdate natUpdate hlocal ψ₀ r

/-! ### Non-Convex `FedAvg` Stationarity Bound and Transfer to `BA-BFL` (Theorem 3.1) -/

/-- Canonical linear equivalence identifying ambient reparameterized mean-field statistics
$(\iota \to \mathbb{R}) \times (\iota \to \mathbb{R})$ with the Hilbert space
`EuclideanSpace ℝ (ι ⊕ ι)`. -/
noncomputable def toNaturalEuclidean {ι : Type*} :
    MeanFieldNaturalParams ι ≃ₗ[ℝ] EuclideanSpace ℝ (ι ⊕ ι) where
  toFun η := WithLp.toLp 2 (Sum.elim η.1 η.2)
  invFun v := (fun j ↦ v.ofLp (Sum.inl j), fun j ↦ v.ofLp (Sum.inr j))
  left_inv η := by
    ext j <;> rfl
  right_inv v := by
    ext x
    cases x <;> rfl
  map_add' η₁ η₂ := by
    ext x
    cases x <;> rfl
  map_smul' c η := by
    ext x
    cases x <;> rfl

@[simp]
theorem toNaturalEuclidean_inl {ι : Type*} (η : MeanFieldNaturalParams ι) (j : ι) :
    (toNaturalEuclidean η).ofLp (Sum.inl j) = η.1 j := by
  simp [toNaturalEuclidean]

@[simp]
theorem toNaturalEuclidean_inr {ι : Type*} (η : MeanFieldNaturalParams ι) (j : ι) :
    (toNaturalEuclidean η).ofLp (Sum.inr j) = η.2 j := by
  simp [toNaturalEuclidean]

@[simp]
theorem toNaturalEuclidean_symm_fst {ι : Type*} (v : EuclideanSpace ℝ (ι ⊕ ι)) (j : ι) :
    (toNaturalEuclidean.symm v).1 j = v.ofLp (Sum.inl j) := by
  simp [toNaturalEuclidean]

@[simp]
theorem toNaturalEuclidean_symm_snd {ι : Type*} (v : EuclideanSpace ℝ (ι ⊕ ι)) (j : ι) :
    (toNaturalEuclidean.symm v).2 j = v.ofLp (Sum.inr j) := by
  simp [toNaturalEuclidean]

/-- Transport of `fedAvgIterate` along a linear equivalence. -/
theorem map_fedAvgIterate {V W κ : Type*} [AddCommMonoid V] [Module ℝ V]
    [AddCommMonoid W] [Module ℝ W] [Fintype κ] (e : V ≃ₗ[ℝ] W)
    (w : SimplexWeights κ) (natUpdate : ℕ → κ → V → V) (x₀ : V) (r : ℕ) :
    e (fedAvgIterate w natUpdate x₀ r) =
      fedAvgIterate w (fun r k y ↦ e (natUpdate r k (e.symm y))) (e x₀) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [fedAvgIterate_succ, fedAvgIterate_succ, fedAvgRound_def, fedAvgRound_def, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, ← ih, LinearEquiv.symm_apply_apply]

/-- Single-step $L$-smooth descent inequality on a real inner product space. -/
private theorem descent_step_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → ℝ} {grad : H → H} {L η c₁ c₂ δ σ : ℝ} {x xNext g : H}
    (hL : 0 ≤ L)
    (hsmooth : f xNext ≤ f x + inner ℝ (grad x) (xNext - x) + (L / 2) * ‖xNext - x‖ ^ 2)
    (hstep : xNext = x - η • g)
    (halign : c₁ * ‖grad x‖ ^ 2 - δ ≤ inner ℝ (grad x) g)
    (hsecond : ‖g‖ ^ 2 ≤ c₂ * ‖grad x‖ ^ 2 + σ ^ 2)
    (hη : 0 < η) :
    η * (c₁ - (L * η / 2) * c₂) * ‖grad x‖ ^ 2 ≤
      f x - f xNext + η * (δ + (L * η / 2) * σ ^ 2) := by
  have hdiff : xNext - x = -(η • g) := by
    rw [hstep]
    abel
  have hinner : inner ℝ (grad x) (xNext - x) = -(η * inner ℝ (grad x) g) := by
    rw [hdiff, inner_neg_right, inner_smul_right]
  have hnorm : ‖xNext - x‖ ^ 2 = η ^ 2 * ‖g‖ ^ 2 := by
    rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hinner, hnorm] at hsmooth
  have h1 : η * (c₁ * ‖grad x‖ ^ 2 - δ) ≤ η * inner ℝ (grad x) g :=
    mul_le_mul_of_nonneg_left halign hη.le
  have h2 : (L / 2) * (η ^ 2 * ‖g‖ ^ 2) ≤ (L / 2) * (η ^ 2 * (c₂ * ‖grad x‖ ^ 2 + σ ^ 2)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact mul_le_mul_of_nonneg_left hsecond (sq_nonneg η)
  linarith [show η * (c₁ - (L * η / 2) * c₂) * ‖grad x‖ ^ 2 -
      η * (δ + (L * η / 2) * σ ^ 2) =
      η * (c₁ * ‖grad x‖ ^ 2 - δ) -
        (L / 2) * (η ^ 2 * (c₂ * ‖grad x‖ ^ 2 + σ ^ 2)) by ring]

/-- Self-contained non-convex $L$-smooth `FedAvg` stationarity convergence bound (cf.
Karimireddy et al., 2020, cited in Theorem 3.1 of `arXiv:2412.11646v1`): under $L$-smoothness,
lower boundedness $f \ge f^*$, effective descent alignment
$\langle \nabla f(x_r), g_r \rangle \ge c_1 \|\nabla f(x_r)\|^2 - \delta_r$, and bounded update
second moment $\|g_r\|^2 \le c_2 \|\nabla f(x_r)\|^2 + \sigma_r^2$ with step size
$\eta > 0$ satisfying $c_1 - \frac{L\eta}{2} c_2 > 0$, the average squared gradient norm
after $R \ge 1$ rounds satisfies
$$\frac{1}{R} \sum_{r=0}^{R-1} \|\nabla f(x_r)\|^2 \le
\frac{f(x_0) - f^*}{(c_1 - \frac{L\eta}{2} c_2)\eta R} +
\frac{1}{(c_1 - \frac{L\eta}{2} c_2) R} \sum_{r=0}^{R-1}
\left(\delta_r + \frac{L\eta}{2}\sigma_r^2\right).$$ -/
theorem fedAvg_nonconvex_stationarity {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → ℝ) (grad : H → H) (fStar L η c₁ c₂ : ℝ)
    (x g : ℕ → H) (δ σ : ℕ → ℝ)
    (hL : 0 ≤ L)
    (hsmooth : ∀ u v, f v ≤ f u + inner ℝ (grad u) (v - u) + (L / 2) * ‖v - u‖ ^ 2)
    (hf_lb : ∀ u, fStar ≤ f u)
    (hstep : ∀ r, x (r + 1) = x r - η • g r)
    (halign : ∀ r, c₁ * ‖grad (x r)‖ ^ 2 - δ r ≤ inner ℝ (grad (x r)) (g r))
    (hsecond : ∀ r, ‖g r‖ ^ 2 ≤ c₂ * ‖grad (x r)‖ ^ 2 + (σ r) ^ 2)
    (hη : 0 < η)
    (hc : 0 < c₁ - (L * η / 2) * c₂)
    (R : ℕ) (hR : 1 ≤ R) :
    (∑ r ∈ Finset.range R, ‖grad (x r)‖ ^ 2) / (R : ℝ) ≤
      (f (x 0) - fStar) / ((c₁ - (L * η / 2) * c₂) * η * (R : ℝ)) +
        (∑ r ∈ Finset.range R, (δ r + (L * η / 2) * (σ r) ^ 2)) /
          ((c₁ - (L * η / 2) * c₂) * (R : ℝ)) := by
  set α := c₁ - (L * η / 2) * c₂
  have hα : 0 < α := hc
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.2 (Nat.succ_le_iff.1 hR)
  have hsum_step :
      ∑ r ∈ Finset.range R, η * α * ‖grad (x r)‖ ^ 2 ≤
        ∑ r ∈ Finset.range R, (f (x r) - f (x (r + 1)) + η * (δ r + (L * η / 2) * (σ r) ^ 2)) :=
    Finset.sum_le_sum fun r _ ↦
      descent_step_bound hL (hsmooth (x r) (x (r + 1))) (hstep r) (halign r) (hsecond r) hη
  rw [Finset.sum_add_distrib, Finset.sum_range_sub' (fun r ↦ f (x r)) R, ← Finset.mul_sum,
    ← Finset.mul_sum] at hsum_step
  have hbound :
      (η * α) * ∑ r ∈ Finset.range R, ‖grad (x r)‖ ^ 2 ≤
        (f (x 0) - fStar) + η * ∑ r ∈ Finset.range R, (δ r + (L * η / 2) * (σ r) ^ 2) := by
    linarith [hf_lb (x R)]
  have hdenom_pos : 0 < α * η * (R : ℝ) := by positivity
  rw [div_le_iff₀ hR_pos]
  calc
    ∑ r ∈ Finset.range R, ‖grad (x r)‖ ^ 2 =
        ((η * α) * ∑ r ∈ Finset.range R, ‖grad (x r)‖ ^ 2) / (α * η) := by
      field_simp [hη.ne', hα.ne']
    _ ≤ ((f (x 0) - fStar) + η * ∑ r ∈ Finset.range R, (δ r + (L * η / 2) * (σ r) ^ 2)) /
          (α * η) :=
      div_le_div_of_nonneg_right hbound (by positivity)
    _ = ((f (x 0) - fStar) / (α * η * (R : ℝ)) +
          (∑ r ∈ Finset.range R, (δ r + (L * η / 2) * (σ r) ^ 2)) / (α * (R : ℝ))) *
          (R : ℝ) := by
      rw [add_mul, add_div]
      congr 1
      · field_simp [hη.ne', hα.ne', hR_pos.ne']
      · field_simp [hη.ne', hα.ne', hR_pos.ne']
        refine Finset.sum_congr rfl fun r _ ↦ by ring

/-- **Theorem 3.1 (RKLB case)**: Under Assumption 2 (mean-field
Gaussian family) and `RKLB` aggregation, the reparameterized `BA-BFL` iterates
$x_r = F_{\mathrm{RKL}}(\psi_g^r)$ evolve as `FedAvg` on $\hat{\Psi}$ and therefore satisfy
the non-convex $L$-smooth `FedAvg` stationarity convergence rate. -/
theorem babfl_rkl_nonconvex_stationarity {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : SimplexWeights κ)
    (localUpdate : ℕ → κ → MeanFieldGaussianParams ι → MeanFieldGaussianParams ι)
    (natUpdate : ℕ → κ → MeanFieldNaturalParams ι → MeanFieldNaturalParams ι)
    (hlocal : ∀ r k ψ, fRKL (localUpdate r k ψ) = natUpdate r k (fRKL ψ))
    (ψ₀ : MeanFieldGaussianParams ι)
    (f : EuclideanSpace ℝ (ι ⊕ ι) → ℝ)
    (grad : EuclideanSpace ℝ (ι ⊕ ι) → EuclideanSpace ℝ (ι ⊕ ι))
    (fStar L η c₁ c₂ : ℝ)
    (g : ℕ → EuclideanSpace ℝ (ι ⊕ ι)) (δ σ : ℕ → ℝ)
    (hL : 0 ≤ L)
    (hsmooth : ∀ u v, f v ≤ f u + inner ℝ (grad u) (v - u) + (L / 2) * ‖v - u‖ ^ 2)
    (hf_lb : ∀ u, fStar ≤ f u)
    (hstep : ∀ r,
      let x := fun s ↦ toNaturalEuclidean (fRKL (babflIterate localUpdate (rklBarycenter w) ψ₀ s))
      fedAvgRound w
        (fun s k v ↦ toNaturalEuclidean (natUpdate s k (toNaturalEuclidean.symm v))) r (x r) =
        x r - η • g r)
    (halign : ∀ r,
      let x := fun s ↦ toNaturalEuclidean (fRKL (babflIterate localUpdate (rklBarycenter w) ψ₀ s))
      c₁ * ‖grad (x r)‖ ^ 2 - δ r ≤ inner ℝ (grad (x r)) (g r))
    (hsecond : ∀ r,
      let x := fun s ↦ toNaturalEuclidean (fRKL (babflIterate localUpdate (rklBarycenter w) ψ₀ s))
      ‖g r‖ ^ 2 ≤ c₂ * ‖grad (x r)‖ ^ 2 + (σ r) ^ 2)
    (hη : 0 < η)
    (hc : 0 < c₁ - (L * η / 2) * c₂)
    (R : ℕ) (hR : 1 ≤ R) :
    let x := fun s ↦ toNaturalEuclidean (fRKL (babflIterate localUpdate (rklBarycenter w) ψ₀ s))
    (∑ r ∈ Finset.range R, ‖grad (x r)‖ ^ 2) / (R : ℝ) ≤
      (f (x 0) - fStar) / ((c₁ - (L * η / 2) * c₂) * η * (R : ℝ)) +
        (∑ r ∈ Finset.range R, (δ r + (L * η / 2) * (σ r) ^ 2)) /
          ((c₁ - (L * η / 2) * c₂) * (R : ℝ)) := by
  dsimp only
  set x := fun s ↦ toNaturalEuclidean (fRKL (babflIterate localUpdate (rklBarycenter w) ψ₀ s))
  set eucNat := fun s k (v : EuclideanSpace ℝ (ι ⊕ ι)) ↦
    toNaturalEuclidean (natUpdate s k (toNaturalEuclidean.symm v))
  have hx_fedAvg : ∀ s, x s = fedAvgIterate w eucNat (x 0) s := by
    intro s
    dsimp only [x, eucNat]
    rw [babflIterate_rklBarycenter_eq_fedAvg w localUpdate natUpdate hlocal ψ₀ s,
      map_fedAvgIterate, babflIterate_zero]
  have hx_step : ∀ r, x (r + 1) = x r - η • g r := by
    intro r
    calc
      x (r + 1) = fedAvgIterate w eucNat (x 0) (r + 1) := hx_fedAvg (r + 1)
      _ = fedAvgRound w eucNat r (fedAvgIterate w eucNat (x 0) r) := rfl
      _ = fedAvgRound w eucNat r (x r) := by rw [← hx_fedAvg r]
      _ = x r - η • g r := hstep r
  exact fedAvg_nonconvex_stationarity f grad fStar L η c₁ c₂ x g δ σ
    hL hsmooth hf_lb hx_step halign hsecond hη hc R hR

/-- **Theorem 3.1 (`WB` case)**: Under Assumption 2 (mean-field
Gaussian family) and `WB` aggregation, the reparameterized `BA-BFL` iterates
$x_r = F_{W_2^2}(\psi_g^r)$ evolve as `FedAvg` on $\hat{\Psi}$ and therefore satisfy
the non-convex $L$-smooth `FedAvg` stationarity convergence rate. -/
theorem babfl_w2_nonconvex_stationarity {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : SimplexWeights κ)
    (localUpdate : ℕ → κ → MeanFieldGaussianParams ι → MeanFieldGaussianParams ι)
    (natUpdate : ℕ → κ → MeanFieldNaturalParams ι → MeanFieldNaturalParams ι)
    (hlocal : ∀ r k ψ, fW2 (localUpdate r k ψ) = natUpdate r k (fW2 ψ))
    (ψ₀ : MeanFieldGaussianParams ι)
    (f : EuclideanSpace ℝ (ι ⊕ ι) → ℝ)
    (grad : EuclideanSpace ℝ (ι ⊕ ι) → EuclideanSpace ℝ (ι ⊕ ι))
    (fStar L η c₁ c₂ : ℝ)
    (g : ℕ → EuclideanSpace ℝ (ι ⊕ ι)) (δ σ : ℕ → ℝ)
    (hL : 0 ≤ L)
    (hsmooth : ∀ u v, f v ≤ f u + inner ℝ (grad u) (v - u) + (L / 2) * ‖v - u‖ ^ 2)
    (hf_lb : ∀ u, fStar ≤ f u)
    (hstep : ∀ r,
      let x := fun s ↦ toNaturalEuclidean (fW2 (babflIterate localUpdate (w2Barycenter w) ψ₀ s))
      fedAvgRound w
        (fun s k v ↦ toNaturalEuclidean (natUpdate s k (toNaturalEuclidean.symm v))) r (x r) =
        x r - η • g r)
    (halign : ∀ r,
      let x := fun s ↦ toNaturalEuclidean (fW2 (babflIterate localUpdate (w2Barycenter w) ψ₀ s))
      c₁ * ‖grad (x r)‖ ^ 2 - δ r ≤ inner ℝ (grad (x r)) (g r))
    (hsecond : ∀ r,
      let x := fun s ↦ toNaturalEuclidean (fW2 (babflIterate localUpdate (w2Barycenter w) ψ₀ s))
      ‖g r‖ ^ 2 ≤ c₂ * ‖grad (x r)‖ ^ 2 + (σ r) ^ 2)
    (hη : 0 < η)
    (hc : 0 < c₁ - (L * η / 2) * c₂)
    (R : ℕ) (hR : 1 ≤ R) :
    let x := fun s ↦ toNaturalEuclidean (fW2 (babflIterate localUpdate (w2Barycenter w) ψ₀ s))
    (∑ r ∈ Finset.range R, ‖grad (x r)‖ ^ 2) / (R : ℝ) ≤
      (f (x 0) - fStar) / ((c₁ - (L * η / 2) * c₂) * η * (R : ℝ)) +
        (∑ r ∈ Finset.range R, (δ r + (L * η / 2) * (σ r) ^ 2)) /
          ((c₁ - (L * η / 2) * c₂) * (R : ℝ)) := by
  dsimp only
  set x := fun s ↦ toNaturalEuclidean (fW2 (babflIterate localUpdate (w2Barycenter w) ψ₀ s))
  set eucNat := fun s k (v : EuclideanSpace ℝ (ι ⊕ ι)) ↦
    toNaturalEuclidean (natUpdate s k (toNaturalEuclidean.symm v))
  have hx_fedAvg : ∀ s, x s = fedAvgIterate w eucNat (x 0) s := by
    intro s
    dsimp only [x, eucNat]
    rw [babflIterate_w2Barycenter_eq_fedAvg w localUpdate natUpdate hlocal ψ₀ s,
      map_fedAvgIterate, babflIterate_zero]
  have hx_step : ∀ r, x (r + 1) = x r - η • g r := by
    intro r
    calc
      x (r + 1) = fedAvgIterate w eucNat (x 0) (r + 1) := hx_fedAvg (r + 1)
      _ = fedAvgRound w eucNat r (fedAvgIterate w eucNat (x 0) r) := rfl
      _ = fedAvgRound w eucNat r (x r) := by rw [← hx_fedAvg r]
      _ = x r - η • g r := hstep r
  exact fedAvg_nonconvex_stationarity f grad fStar L η c₁ c₂ x g δ σ
    hL hsmooth hf_lb hx_step halign hsecond hη hc R hR

/-! ### Non-Vacuity Concrete Instantiation -/

/-- Two-client simplex weights $(1/3, 2/3)$ for the concrete non-vacuity witness. -/
noncomputable def witnessWeights : SimplexWeights (Fin 2) where
  weights k := if k = 0 then 1 / 3 else 2 / 3
  nonneg k := by
    fin_cases k <;> norm_num
  sum_eq_one := by
    rw [Fin.sum_univ_two]
    norm_num

/-- Distinct non-degenerate 1D Gaussian posteriors $p_0 = \mathcal{N}(-1, 1)$ and
$p_1 = \mathcal{N}(1, 4)$ for the concrete non-vacuity witness. -/
noncomputable def witnessPosteriors : Fin 2 → MeanFieldGaussianParams (Fin 1)
  | 0 => ⟨fun _ ↦ -1, fun _ ↦ 1, fun _ ↦ by norm_num⟩
  | 1 => ⟨fun _ ↦ 1, fun _ ↦ 4, fun _ ↦ by norm_num⟩

/-- Concrete non-vacuity witness on $\kappa = \mathrm{Fin}\,2$, $\iota = \mathrm{Fin}\,1$ with
distinct non-degenerate Gaussians $p_0 = \mathcal{N}(-1, 1)$ and $p_1 = \mathcal{N}(1, 4)$ and
simplex weights $(1/3, 2/3)$:
1. Closed-form `RKLB` gives $\mathcal{N}(-1/3, 2)$ and closed-form `WB` gives
   $\mathcal{N}(1/3, 25/9)$, matching the linear combinations in $F_{\mathrm{RKL}}$ and $F_{W_2^2}$.
2. All hypotheses of `babfl_rkl_nonconvex_stationarity` hold jointly on the smooth quadratic
   objective $f(v) = \frac{1}{2}\|v\|^2$ with initial iterate $\psi_g^0 = p_0$, yielding an
   explicit non-trivial stationarity bound. -/
theorem babfl_convergence_nonvacuous_witness :
    (rklBarycenter witnessWeights witnessPosteriors).mean 0 = -1 / 3 ∧
    (rklBarycenter witnessWeights witnessPosteriors).var 0 = 2 ∧
    (w2Barycenter witnessWeights witnessPosteriors).mean 0 = 1 / 3 ∧
    (w2Barycenter witnessWeights witnessPosteriors).var 0 = 25 / 9 ∧
    ∃ (localUpdate : ℕ → Fin 2 → MeanFieldGaussianParams (Fin 1) →
        MeanFieldGaussianParams (Fin 1))
      (natUpdate : ℕ → Fin 2 → MeanFieldNaturalParams (Fin 1) → MeanFieldNaturalParams (Fin 1))
      (f : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ)
      (grad : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
      (g : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)),
      (∀ r k ψ, fRKL (localUpdate r k ψ) = natUpdate r k (fRKL ψ)) ∧
      (∀ u v, f v ≤ f u + inner ℝ (grad u) (v - u) + (1 / 2) * ‖v - u‖ ^ 2) ∧
      (∀ u, (0 : ℝ) ≤ f u) ∧
      (∀ r,
        let x := fun s ↦ toNaturalEuclidean
          (fRKL (babflIterate localUpdate (rklBarycenter witnessWeights) (witnessPosteriors 0) s))
        inner ℝ (grad (x r)) (g r) = ‖grad (x r)‖ ^ 2) ∧
      ∀ R : ℕ, 1 ≤ R →
        let x := fun s ↦ toNaturalEuclidean
          (fRKL (babflIterate localUpdate (rklBarycenter witnessWeights) (witnessPosteriors 0) s))
        (∑ r ∈ Finset.range R, ‖grad (x r)‖ ^ 2) / (R : ℝ) ≤
          (f (x 0) - 0) / (((1 : ℝ) - (1 * (1 / 2) / 2) * 1) * (1 / 2) * (R : ℝ)) := by
  have hrkl_var : (rklBarycenter witnessWeights witnessPosteriors).var 0 = 2 := by
    simp only [rklBarycenter_var, Fin.sum_univ_two, witnessWeights, witnessPosteriors]
    norm_num
  have hrkl_mean : (rklBarycenter witnessWeights witnessPosteriors).mean 0 = -1 / 3 := by
    rw [rklBarycenter_mean, hrkl_var]
    simp only [Fin.sum_univ_two, witnessWeights, witnessPosteriors]
    norm_num
  have hw2_mean : (w2Barycenter witnessWeights witnessPosteriors).mean 0 = 1 / 3 := by
    simp only [w2Barycenter_mean, Fin.sum_univ_two, witnessWeights, witnessPosteriors]
    norm_num
  have hw2_var : (w2Barycenter witnessWeights witnessPosteriors).var 0 = 25 / 9 := by
    simp only [w2Barycenter_var, Fin.sum_univ_two, witnessWeights, witnessPosteriors]
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [Real.sqrt_one, h4]
    norm_num
  refine ⟨hrkl_mean, hrkl_var, hw2_mean, hw2_var, ?_⟩
  let natUpdate : ℕ → Fin 2 → MeanFieldNaturalParams (Fin 1) → MeanFieldNaturalParams (Fin 1) :=
    fun _ _ η ↦ (1 / 2 : ℝ) • η
  have hnat_mem : ∀ r k ψ, natUpdate r k (fRKL ψ) ∈ ValidNaturalCone (Fin 1) := by
    intro r k ψ j
    change 0 < (1 / 2 : ℝ) * (fRKL ψ).2 j
    exact mul_pos (by norm_num) (fRKL_mem_validNaturalCone ψ j)
  let localUpdate : ℕ → Fin 2 → MeanFieldGaussianParams (Fin 1) →
      MeanFieldGaussianParams (Fin 1) :=
    fun r k ψ ↦ fRKLInv (natUpdate r k (fRKL ψ)) (hnat_mem r k ψ)
  let f : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ := fun v ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2
  let grad : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := id
  let g : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := fun s ↦
    toNaturalEuclidean (fRKL (babflIterate localUpdate (rklBarycenter witnessWeights)
      (witnessPosteriors 0) s))
  have hlocal : ∀ r k ψ, fRKL (localUpdate r k ψ) = natUpdate r k (fRKL ψ) := by
    intro r k ψ
    exact fRKL_right_inv _ _
  have hsmooth : ∀ u v, f v ≤ f u + inner ℝ (grad u) (v - u) + (1 / 2) * ‖v - u‖ ^ 2 := by
    intro u v
    have hdecomp : v = u + (v - u) := by abel
    have hsq : ‖v‖ ^ 2 = ‖u‖ ^ 2 + 2 * inner ℝ u (v - u) + ‖v - u‖ ^ 2 := by
      conv_lhs => rw [hdecomp]
      exact norm_add_sq_real u (v - u)
    dsimp only [f, grad, id_eq]
    linarith
  have hf_lb : ∀ u, (0 : ℝ) ≤ f u := fun u ↦ mul_nonneg (by norm_num) (sq_nonneg _)
  have halign_eq : ∀ r,
      let x := fun s ↦ toNaturalEuclidean
        (fRKL (babflIterate localUpdate (rklBarycenter witnessWeights) (witnessPosteriors 0) s))
      inner ℝ (grad (x r)) (g r) = ‖grad (x r)‖ ^ 2 := fun r ↦ real_inner_self_eq_norm_sq _
  refine ⟨localUpdate, natUpdate, f, grad, g, hlocal, hsmooth, hf_lb, halign_eq, fun R hR ↦ ?_⟩
  have hbound := babfl_rkl_nonconvex_stationarity witnessWeights localUpdate natUpdate hlocal
    (witnessPosteriors 0) f grad 0 1 (1 / 2) 1 1 g (fun _ ↦ 0) (fun _ ↦ 0)
    zero_le_one hsmooth hf_lb
    (fun r ↦ by
      dsimp only
      rw [fedAvgRound_def]
      dsimp only [natUpdate, g]
      rw [Fin.sum_univ_two]
      simp only [witnessWeights, Fin.isValue, ↓reduceIte, one_ne_zero, map_smul,
        LinearEquiv.apply_symm_apply]
      module)
    (fun r ↦ by
      dsimp only [grad, id_eq, g]
      rw [real_inner_self_eq_norm_sq]
      linarith)
    (fun r ↦ by
      dsimp only [grad, id_eq, g]
      linarith)
    (by norm_num) (by norm_num) R hR
  simpa using hbound

end

end Papers.arxiv_2412_11646
