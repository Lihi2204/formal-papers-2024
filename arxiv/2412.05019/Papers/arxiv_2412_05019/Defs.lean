module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faezeh Khodabandehlou, Christian Maes,
   Karel Netočný, "Affine relationships between steady currents", arXiv:2412.05019 (v1),
   https://arxiv.org/abs/2412.05019, DOI: https://doi.org/10.1088/1751-8121/adc8ea. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.InteractingParticleSystem.JumpGenerator
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Markov Jump Processes on Multigraphs: Setup, Currents, and First-Passage Times

Formalizes the finite-state continuous-time Markov jump process setup on a directed multigraph,
forward and backward generators, duality, irreducibility, uniqueness of the stationary
distribution, steady channel and total currents, rate perturbations, and existence and
uniqueness of mean first-passage times solving the Poisson equation from `arXiv:2412.05019v1`.

## Main declarations

- `totalRate`, `forwardGenerator`, `sum_jumpGenerator_mul_eq_sum_mul_forwardGenerator`
- `IsStationaryDist`, `IsIrreducibleRate`, `const_of_jumpGenerator_eq_zero_of_isIrreducibleRate`,
  `IsStationaryDist.unique_of_isIrreducibleRate`
- `channelCurrent`, `totalCurrent`, `sum_channelCurrent_eq_totalCurrent`,
  `forwardGenerator_eq_neg_sum_totalCurrent`
- `ratePerturbation`, `totalRatePerturbation`, `perturbationCurrent`
- `IsMeanFirstPassageTime`, `IsMeanFirstPassageTime.jumpGenerator_eq_all`,
  `IsMeanFirstPassageTime.unique_of_isIrreducibleRate`,
  `existsUnique_isMeanFirstPassageTime_of_isIrreducibleRate`

## Source correspondence

`current_main.tex` (`arXiv:2412.05019v1`):
- Section 2 (`Setup`): `totalRate`, `forwardGenerator`, `IsStationaryDist`,
  `channelCurrent`, `totalCurrent`, `forwardGenerator_eq_neg_sum_totalCurrent`,
  `ratePerturbation`, `totalRatePerturbation`.
- Section 3: `perturbationCurrent`, `IsMeanFirstPassageTime`,
  `IsMeanFirstPassageTime.jumpGenerator_eq_all`,
  `existsUnique_isMeanFirstPassageTime_of_isIrreducibleRate`.

## Formalization Notes

None for this module.
-/

@[expose] public section

open scoped BigOperators
open Finset ProbabilityTheory

namespace Papers.arxiv_2412_05019

/-! ### 1. Multigraph Rates and Forward/Backward Generators -/

section Setup

variable {V I : Type*}

/-- Total transition rate $k(x,y) = \sum_i k_i(x,y)$ summed over all channels $i$. -/
def totalRate [Fintype I] (k : I → V → V → ℝ) (x y : V) : ℝ :=
  ∑ i : I, k i x y

theorem totalRate_def [Fintype I] (k : I → V → V → ℝ) (x y : V) :
    totalRate k x y = ∑ i : I, k i x y := rfl

@[simp, grind =]
theorem totalRate_apply [Fintype I] (k : I → V → V → ℝ) (x y : V) :
    totalRate k x y = ∑ i : I, k i x y := rfl

theorem totalRate_nonneg [Fintype I] {k : I → V → V → ℝ}
    (hk : ∀ i x y, 0 ≤ k i x y) (x y : V) :
    0 ≤ totalRate k x y :=
  Finset.sum_nonneg fun i _ ↦ hk i x y

/-- Forward generator $(L^\dagger \mu)(x) = \sum_y (k(y,x)\mu(y) - k(x,y)\mu(x))$ acting on
functions $\mu : V \to \mathbb{R}$. -/
def forwardGenerator [Fintype V] (k : V → V → ℝ) (μ : V → ℝ) (x : V) : ℝ :=
  ∑ y : V, (k y x * μ y - k x y * μ x)

theorem forwardGenerator_def [Fintype V] (k : V → V → ℝ) (μ : V → ℝ) :
    forwardGenerator k μ = fun x ↦ ∑ y : V, (k y x * μ y - k x y * μ x) := rfl

@[simp, grind =]
theorem forwardGenerator_apply [Fintype V] (k : V → V → ℝ) (μ : V → ℝ) (x : V) :
    forwardGenerator k μ x = ∑ y : V, (k y x * μ y - k x y * μ x) := rfl

theorem forwardGenerator_sub [Fintype V] (k : V → V → ℝ) (μ₁ μ₂ : V → ℝ) (x : V) :
    forwardGenerator k (fun y ↦ μ₁ y - μ₂ y) x =
      forwardGenerator k μ₁ x - forwardGenerator k μ₂ x := by
  simp only [forwardGenerator_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  ring

theorem forwardGenerator_add_left [Fintype V] (k₁ k₂ : V → V → ℝ) (μ : V → ℝ) (x : V) :
    forwardGenerator (fun u v ↦ k₁ u v + k₂ u v) μ x =
      forwardGenerator k₁ μ x + forwardGenerator k₂ μ x := by
  simp only [forwardGenerator_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  ring

theorem sum_forwardGenerator_eq_zero [Fintype V] (k : V → V → ℝ) (μ : V → ℝ) :
    ∑ x : V, forwardGenerator k μ x = 0 := by
  simp only [forwardGenerator_apply, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  exact sub_self _

/-- Duality between the backward generator `jumpGenerator k` and the forward generator
`forwardGenerator k`: $\sum_z (L f)(z)\mu(z) = \sum_z f(z)(L^\dagger \mu)(z)$. -/
theorem sum_jumpGenerator_mul_eq_sum_mul_forwardGenerator [Fintype V]
    (k : V → V → ℝ) (f μ : V → ℝ) :
    ∑ z : V, jumpGenerator k f z * μ z = ∑ z : V, f z * forwardGenerator k μ z := by
  simp only [jumpGenerator_apply, forwardGenerator_apply, Finset.sum_mul, Finset.mul_sum]
  have h1 :
      ∑ z : V, ∑ y : V, k z y * (f y - f z) * μ z =
        (∑ z : V, ∑ y : V, k z y * f y * μ z) -
          (∑ z : V, ∑ y : V, k z y * f z * μ z) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  have h2 :
      ∑ z : V, ∑ y : V, f z * (k y z * μ y - k z y * μ z) =
        (∑ z : V, ∑ y : V, f z * k y z * μ y) -
          (∑ z : V, ∑ y : V, f z * k z y * μ z) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  rw [h1, h2]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  · refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

/-! ### 2. Stationarity, Irreducibility, and Maximum Principle -/

/-- A strictly positive normalized stationary distribution $\rho : V \to \mathbb{R}$ solving the
stationary Master equation $L^\dagger \rho = 0$. -/
def IsStationaryDist [Fintype V] (k : V → V → ℝ) (ρ : V → ℝ) : Prop :=
  (∀ x : V, 0 < ρ x) ∧ ∑ x : V, ρ x = 1 ∧ ∀ x : V, forwardGenerator k ρ x = 0

theorem isStationaryDist_def [Fintype V] (k : V → V → ℝ) (ρ : V → ℝ) :
    IsStationaryDist k ρ =
      ((∀ x : V, 0 < ρ x) ∧ ∑ x : V, ρ x = 1 ∧ ∀ x : V, forwardGenerator k ρ x = 0) := rfl

@[simp, grind =]
theorem isStationaryDist_iff [Fintype V] (k : V → V → ℝ) (ρ : V → ℝ) :
    IsStationaryDist k ρ ↔
      (∀ x : V, 0 < ρ x) ∧ ∑ x : V, ρ x = 1 ∧ ∀ x : V, forwardGenerator k ρ x = 0 := Iff.rfl

theorem IsStationaryDist.pos [Fintype V] {k : V → V → ℝ} {ρ : V → ℝ}
    (hρ : IsStationaryDist k ρ) (x : V) : 0 < ρ x := hρ.1 x

theorem IsStationaryDist.ne_zero [Fintype V] {k : V → V → ℝ} {ρ : V → ℝ}
    (hρ : IsStationaryDist k ρ) (x : V) : ρ x ≠ 0 := (hρ.1 x).ne'

theorem IsStationaryDist.sum_eq_one [Fintype V] {k : V → V → ℝ} {ρ : V → ℝ}
    (hρ : IsStationaryDist k ρ) : ∑ x : V, ρ x = 1 := hρ.2.1

theorem IsStationaryDist.forwardGenerator_eq_zero [Fintype V] {k : V → V → ℝ} {ρ : V → ℝ}
    (hρ : IsStationaryDist k ρ) (x : V) : forwardGenerator k ρ x = 0 := hρ.2.2 x

theorem IsStationaryDist.sum_jumpGenerator_mul_eq_zero [Fintype V] {k : V → V → ℝ} {ρ : V → ℝ}
    (hρ : IsStationaryDist k ρ) (f : V → ℝ) :
    ∑ z : V, jumpGenerator k f z * ρ z = 0 := by
  rw [sum_jumpGenerator_mul_eq_sum_mul_forwardGenerator]
  exact Finset.sum_eq_zero fun z _ ↦ by rw [hρ.forwardGenerator_eq_zero z, mul_zero]

/-- Irreducibility (strong connectedness) of a nonnegative rate kernel $k : V \to V \to \mathbb{R}$
on a nonempty state space $V$. -/
def IsIrreducibleRate (k : V → V → ℝ) : Prop :=
  Nonempty V ∧ ∀ x y : V, Relation.ReflTransGen (fun u v ↦ 0 < k u v) x y

theorem isIrreducibleRate_def (k : V → V → ℝ) :
    IsIrreducibleRate k =
      (Nonempty V ∧ ∀ x y : V, Relation.ReflTransGen (fun u v ↦ 0 < k u v) x y) := rfl

@[simp, grind =]
theorem isIrreducibleRate_iff (k : V → V → ℝ) :
    IsIrreducibleRate k ↔
      Nonempty V ∧ ∀ x y : V, Relation.ReflTransGen (fun u v ↦ 0 < k u v) x y := Iff.rfl

theorem IsIrreducibleRate.mono {k₀ k : V → V → ℝ}
    (h₀ : IsIrreducibleRate k₀) (hle : ∀ x y, k₀ x y ≤ k x y) :
    IsIrreducibleRate k :=
  ⟨h₀.1, fun x y ↦ by
    induction h₀.2 x y with
    | refl => exact .refl
    | tail _ huv ih => exact ih.tail (lt_of_lt_of_le huv (hle _ _))⟩

/-- Harmonic functions for an irreducible nonnegative off-diagonal rate kernel on a finite state
space are constant (discrete maximum principle). -/
theorem const_of_jumpGenerator_eq_zero_of_isIrreducibleRate [Fintype V]
    {k : V → V → ℝ} (hk_nonneg : HasNonnegOffDiag k) (hIrr : IsIrreducibleRate k)
    {f : V → ℝ} (hf : ∀ z : V, jumpGenerator k f z = 0) (x y : V) :
    f x = f y := by
  have : Nonempty V := hIrr.1
  obtain ⟨z₀, _, hz₀_max⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have hmax_step : ∀ u v : V, f u = f z₀ → 0 < k u v → f v = f z₀ := by
    intro u v hu huv
    have hvu : f v ≤ f z₀ := hz₀_max v (Finset.mem_univ v)
    have hsum : ∑ w : V, k u w * (f z₀ - f w) = 0 := by
      have h0 : jumpGenerator k f u = 0 := hf u
      simp only [jumpGenerator_apply, hu] at h0
      have hneg : -(∑ w : V, k u w * (f w - f z₀)) = 0 := by rw [h0, neg_zero]
      convert hneg using 1
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ by ring
    have hterm_nonneg : ∀ w ∈ (Finset.univ : Finset V), 0 ≤ k u w * (f z₀ - f w) := by
      intro w _
      by_cases huw : u = w
      · subst huw
        rw [hu, sub_self, mul_zero]
      · exact mul_nonneg (hk_nonneg huw) (sub_nonneg.mpr (hz₀_max w (Finset.mem_univ w)))
    have hv_zero : k u v * (f z₀ - f v) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum v (Finset.mem_univ v)
    have hdiff : f z₀ - f v = 0 := (mul_eq_zero.mp hv_zero).resolve_left huv.ne'
    linarith
  have hall_eq : ∀ w : V, f w = f z₀ := by
    intro w
    induction hIrr.2 z₀ w with
    | refl => rfl
    | tail _ huv ih => exact hmax_step _ _ ih huv
  rw [hall_eq x, hall_eq y]

private lemma exists_jumpGenerator_eq_of_sum_mul_eq_zero [Fintype V]
    {k : V → V → ℝ} {ρ : V → ℝ} (hk_nonneg : HasNonnegOffDiag k) (hIrr : IsIrreducibleRate k)
    (hρ : IsStationaryDist k ρ) {g : V → ℝ} (hg : ∑ z : V, g z * ρ z = 0) :
    ∃ f : V → ℝ, ∀ z : V, jumpGenerator k f z = g z := by
  classical
  let L : (V → ℝ) →ₗ[ℝ] (V → ℝ) := jumpGeneratorCLM k
  have hker : ∀ f ∈ LinearMap.ker L, ∃ c : ℝ, f = fun _ ↦ c := by
    intro f hf
    rw [LinearMap.mem_ker] at hf
    obtain ⟨x₀⟩ := hIrr.1
    refine ⟨f x₀, funext fun y ↦ ?_⟩
    exact const_of_jumpGenerator_eq_zero_of_isIrreducibleRate hk_nonneg hIrr
      (fun z ↦ by simpa [L] using congr_fun hf z) y x₀
  have hker_dim : Module.finrank ℝ (LinearMap.ker L) ≤ 1 := by
    obtain ⟨x₀⟩ := hIrr.1
    let eval₀ : LinearMap.ker L →ₗ[ℝ] ℝ :=
      { toFun := fun f ↦ f.1 x₀, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hinj : Function.Injective eval₀ := by
      intro f g hfg
      ext y
      obtain ⟨cf, hcf⟩ := hker f.1 f.2
      obtain ⟨cg, hcg⟩ := hker g.1 g.2
      have h0 : cf = cg := by
        have h1 : f.1 x₀ = g.1 x₀ := hfg
        rw [hcf, hcg] at h1
        exact h1
      change f.1 y = g.1 y
      rw [hcf, hcg, h0]
    simpa using LinearMap.finrank_le_finrank_of_injective hinj
  let orth : Submodule ℝ (V → ℝ) :=
    { carrier := {h | ∑ z : V, h z * ρ z = 0}
      add_mem' := fun {a b} ha hb ↦ by
        simp only [Set.mem_ofPred_eq, Pi.add_apply, add_mul, Finset.sum_add_distrib] at *
        linarith
      zero_mem' := by simp
      smul_mem' := fun c {a} ha ↦ by
        simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at *
        rw [ha, mul_zero] }
  have hrange_le : LinearMap.range L ≤ orth := by
    rintro _ ⟨f, rfl⟩
    change ∑ z : V, jumpGeneratorCLM k f z * ρ z = 0
    simp only [jumpGeneratorCLM_apply]
    exact hρ.sum_jumpGenerator_mul_eq_zero f
  let phi : (V → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun h ↦ ∑ z : V, h z * ρ z
      map_add' := fun a b ↦ by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c a ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum] }
  have hphi_surj : Function.Surjective phi := by
    intro r
    refine ⟨fun _ ↦ r, ?_⟩
    simp only [phi, LinearMap.coe_mk, AddHom.coe_mk, ← Finset.mul_sum, hρ.sum_eq_one, mul_one]
  have horth_dim : Module.finrank ℝ orth + 1 = Fintype.card V := by
    have hker_phi : LinearMap.ker phi = orth := by ext h; rfl
    rw [← hker_phi]
    have h := LinearMap.finrank_range_add_finrank_ker phi
    rw [LinearMap.range_eq_top.mpr hphi_surj] at h
    simpa [add_comm] using h
  have hrange_ker := LinearMap.finrank_range_add_finrank_ker L
  rw [Module.finrank_pi] at hrange_ker
  have hle_finrank : Module.finrank ℝ (LinearMap.range L) ≤ Module.finrank ℝ orth :=
    Submodule.finrank_mono hrange_le
  have hrange_eq : LinearMap.range L = orth := by
    apply Submodule.eq_of_le_of_finrank_eq hrange_le
    omega
  have hg_mem : g ∈ orth := hg
  rw [← hrange_eq] at hg_mem
  obtain ⟨f, hf⟩ := hg_mem
  exact ⟨f, fun z ↦ by simpa [L] using congr_fun hf z⟩

/-- Uniqueness of the stationary distribution for an irreducible rate kernel. -/
theorem IsStationaryDist.unique_of_isIrreducibleRate [Fintype V]
    {k : V → V → ℝ} (hk_nonneg : HasNonnegOffDiag k) (hIrr : IsIrreducibleRate k)
    {ρ₁ ρ₂ : V → ℝ} (h₁ : IsStationaryDist k ρ₁) (h₂ : IsStationaryDist k ρ₂) :
    ρ₁ = ρ₂ := by
  classical
  ext x
  let gx : V → ℝ := fun z ↦ (if z = x then (ρ₁ x)⁻¹ else 0) - 1
  have hgx_orth : ∑ z : V, gx z * ρ₁ z = 0 := by
    simp only [gx, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, one_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, inv_mul_cancel₀ (h₁.ne_zero x),
      h₁.sum_eq_one, sub_self]
  obtain ⟨fx, hfx⟩ := exists_jumpGenerator_eq_of_sum_mul_eq_zero hk_nonneg hIrr h₁ hgx_orth
  have h2_zero : ∑ z : V, jumpGenerator k fx z * ρ₂ z = 0 :=
    h₂.sum_jumpGenerator_mul_eq_zero fx
  simp_rw [hfx] at h2_zero
  simp only [gx, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, one_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, h₂.sum_eq_one] at h2_zero
  have hdiv : (ρ₁ x)⁻¹ * ρ₂ x = 1 := sub_eq_zero.mp h2_zero
  calc ρ₁ x = ρ₁ x * ((ρ₁ x)⁻¹ * ρ₂ x) := by rw [hdiv, mul_one]
    _ = (ρ₁ x * (ρ₁ x)⁻¹) * ρ₂ x := by ring
    _ = ρ₂ x := by rw [mul_inv_cancel₀ (h₁.ne_zero x), one_mul]

/-! ### 3. Steady Currents and Rate Perturbations -/

/-- Steady current $j_i(x,y) = k_i(x,y)\rho(x) - k_i(y,x)\rho(y)$ over channel $i$ from $x$ to
$y$. -/
def channelCurrent (k : I → V → V → ℝ) (ρ : V → ℝ) (i : I) (x y : V) : ℝ :=
  k i x y * ρ x - k i y x * ρ y

theorem channelCurrent_def (k : I → V → V → ℝ) (ρ : V → ℝ) (i : I) (x y : V) :
    channelCurrent k ρ i x y = k i x y * ρ x - k i y x * ρ y := rfl

@[simp, grind =]
theorem channelCurrent_apply (k : I → V → V → ℝ) (ρ : V → ℝ) (i : I) (x y : V) :
    channelCurrent k ρ i x y = k i x y * ρ x - k i y x * ρ y := rfl

theorem channelCurrent_antisymm (k : I → V → V → ℝ) (ρ : V → ℝ) (i : I) (x y : V) :
    channelCurrent k ρ i y x = -channelCurrent k ρ i x y := by
  simp only [channelCurrent_apply]; ring

/-- Total steady current $j(x,y) = k(x,y)\rho(x) - k(y,x)\rho(y)$ between $x$ and $y$. -/
def totalCurrent (k : V → V → ℝ) (ρ : V → ℝ) (x y : V) : ℝ :=
  k x y * ρ x - k y x * ρ y

theorem totalCurrent_def (k : V → V → ℝ) (ρ : V → ℝ) (x y : V) :
    totalCurrent k ρ x y = k x y * ρ x - k y x * ρ y := rfl

@[simp, grind =]
theorem totalCurrent_apply (k : V → V → ℝ) (ρ : V → ℝ) (x y : V) :
    totalCurrent k ρ x y = k x y * ρ x - k y x * ρ y := rfl

theorem totalCurrent_antisymm (k : V → V → ℝ) (ρ : V → ℝ) (x y : V) :
    totalCurrent k ρ y x = -totalCurrent k ρ x y := by
  simp only [totalCurrent_apply]; ring

theorem sum_channelCurrent_eq_totalCurrent [Fintype I] (k : I → V → V → ℝ) (ρ : V → ℝ) (x y : V) :
    ∑ i : I, channelCurrent k ρ i x y = totalCurrent (totalRate k) ρ x y := by
  simp only [channelCurrent_apply, totalCurrent_apply, totalRate_apply, Finset.sum_sub_distrib,
    Finset.sum_mul]

/-- Relation $(L^\dagger \rho)(x) = -\sum_y j(x,y)$. -/
theorem forwardGenerator_eq_neg_sum_totalCurrent [Fintype V] (k : V → V → ℝ) (ρ : V → ℝ) (x : V) :
    forwardGenerator k ρ x = -∑ y : V, totalCurrent k ρ x y := by
  simp only [forwardGenerator_apply, totalCurrent_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ by ring

/-- Per-channel transition rate change $\Delta_i(x,y) = k_i(x,y) - k^0_i(x,y)$. -/
def ratePerturbation (k₀ k : I → V → V → ℝ) (i : I) (x y : V) : ℝ :=
  k i x y - k₀ i x y

theorem ratePerturbation_def (k₀ k : I → V → V → ℝ) (i : I) (x y : V) :
    ratePerturbation k₀ k i x y = k i x y - k₀ i x y := rfl

@[simp, grind =]
theorem ratePerturbation_apply (k₀ k : I → V → V → ℝ) (i : I) (x y : V) :
    ratePerturbation k₀ k i x y = k i x y - k₀ i x y := rfl

/-- Total transition rate change $\Delta(x,y) = k(x,y) - k^0(x,y)$. -/
def totalRatePerturbation (k₀ k : V → V → ℝ) (x y : V) : ℝ :=
  k x y - k₀ x y

theorem totalRatePerturbation_def (k₀ k : V → V → ℝ) (x y : V) :
    totalRatePerturbation k₀ k x y = k x y - k₀ x y := rfl

@[simp, grind =]
theorem totalRatePerturbation_apply (k₀ k : V → V → ℝ) (x y : V) :
    totalRatePerturbation k₀ k x y = k x y - k₀ x y := rfl

theorem sum_ratePerturbation_eq_totalRatePerturbation [Fintype I]
    (k₀ k : I → V → V → ℝ) (x y : V) :
    ∑ i : I, ratePerturbation k₀ k i x y =
      totalRatePerturbation (totalRate k₀) (totalRate k) x y := by
  simp only [ratePerturbation_apply, totalRatePerturbation_apply, totalRate_apply,
    Finset.sum_sub_distrib]

/-- Perturbation current $j_\Delta(z,z') = \Delta(z,z')\rho(z) - \Delta(z',z)\rho(z')$. -/
def perturbationCurrent (k₀ k : V → V → ℝ) (ρ : V → ℝ) (z z' : V) : ℝ :=
  totalRatePerturbation k₀ k z z' * ρ z - totalRatePerturbation k₀ k z' z * ρ z'

theorem perturbationCurrent_def (k₀ k : V → V → ℝ) (ρ : V → ℝ) (z z' : V) :
    perturbationCurrent k₀ k ρ z z' =
      totalRatePerturbation k₀ k z z' * ρ z - totalRatePerturbation k₀ k z' z * ρ z' := rfl

@[simp, grind =]
theorem perturbationCurrent_apply (k₀ k : V → V → ℝ) (ρ : V → ℝ) (z z' : V) :
    perturbationCurrent k₀ k ρ z z' =
      totalRatePerturbation k₀ k z z' * ρ z - totalRatePerturbation k₀ k z' z * ρ z' := rfl

theorem perturbationCurrent_antisymm (k₀ k : V → V → ℝ) (ρ : V → ℝ) (z z' : V) :
    perturbationCurrent k₀ k ρ z' z = -perturbationCurrent k₀ k ρ z z' := by
  simp only [perturbationCurrent_apply]; ring

/-! ### 4. Mean First-Passage Time Poisson Equation -/

/-- The mean first-passage times $\tau^0(z,x)$ (starting at $z$, hitting $x$) solve the Poisson
equation $L_0 \tau^0(\cdot, x)(z) = -1$ for $z \ne x$ with boundary condition $\tau^0(x,x) = 0$. -/
def IsMeanFirstPassageTime [Fintype V] (k₀ : V → V → ℝ) (τ₀ : V → V → ℝ) : Prop :=
  (∀ x : V, τ₀ x x = 0) ∧
    ∀ x z : V, z ≠ x → jumpGenerator k₀ (fun u ↦ τ₀ u x) z = -1

theorem isMeanFirstPassageTime_def [Fintype V] (k₀ : V → V → ℝ) (τ₀ : V → V → ℝ) :
    IsMeanFirstPassageTime k₀ τ₀ =
      ((∀ x : V, τ₀ x x = 0) ∧
        ∀ x z : V, z ≠ x → jumpGenerator k₀ (fun u ↦ τ₀ u x) z = -1) := rfl

@[simp, grind =]
theorem isMeanFirstPassageTime_iff [Fintype V] (k₀ : V → V → ℝ) (τ₀ : V → V → ℝ) :
    IsMeanFirstPassageTime k₀ τ₀ ↔
      (∀ x : V, τ₀ x x = 0) ∧
        ∀ x z : V, z ≠ x → jumpGenerator k₀ (fun u ↦ τ₀ u x) z = -1 := Iff.rfl

theorem IsMeanFirstPassageTime.diag [Fintype V] {k₀ : V → V → ℝ} {τ₀ : V → V → ℝ}
    (hτ : IsMeanFirstPassageTime k₀ τ₀) (x : V) : τ₀ x x = 0 := hτ.1 x

theorem IsMeanFirstPassageTime.offDiag [Fintype V] {k₀ : V → V → ℝ} {τ₀ : V → V → ℝ}
    (hτ : IsMeanFirstPassageTime k₀ τ₀) {x z : V} (hzx : z ≠ x) :
    jumpGenerator k₀ (fun u ↦ τ₀ u x) z = -1 := hτ.2 x z hzx

/-- By stationarity $L_0^\dagger \rho^0 = 0$ and normalization $\sum_z \rho^0(z) = 1$, the
off-diagonal equation $L_0 \tau^0(\cdot, x)(z) = -1$ ($z \ne x$) automatically determines the
diagonal value $L_0 \tau^0(\cdot, x)(x) = (\rho^0(x))^{-1} - 1$, yielding Eq. `\label{mf}`
everywhere on $V$. -/
theorem IsMeanFirstPassageTime.jumpGenerator_eq_all [Fintype V] [DecidableEq V]
    {k₀ : V → V → ℝ} {ρ₀ : V → ℝ} {τ₀ : V → V → ℝ}
    (hρ₀ : IsStationaryDist k₀ ρ₀) (hτ : IsMeanFirstPassageTime k₀ τ₀) (x z : V) :
    jumpGenerator k₀ (fun u ↦ τ₀ u x) z = (if z = x then (ρ₀ x)⁻¹ else 0) - 1 := by
  by_cases hzx : z = x
  · subst hzx
    simp only [↓reduceIte]
    have hsum0 := hρ₀.sum_jumpGenerator_mul_eq_zero (fun u ↦ τ₀ u z)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z)] at hsum0
    have herase :
        ∑ u ∈ Finset.univ.erase z, jumpGenerator k₀ (fun v ↦ τ₀ v z) u * ρ₀ u =
          -(1 - ρ₀ z) := by
      have hterm :
          ∑ u ∈ Finset.univ.erase z, jumpGenerator k₀ (fun v ↦ τ₀ v z) u * ρ₀ u =
            ∑ u ∈ Finset.univ.erase z, -ρ₀ u := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        rw [hτ.offDiag (Finset.ne_of_mem_erase hu), neg_one_mul]
      rw [hterm, Finset.sum_neg_distrib,
        Finset.sum_erase_eq_sub (Finset.mem_univ z), hρ₀.sum_eq_one]
    rw [herase] at hsum0
    have hmul : jumpGenerator k₀ (fun v ↦ τ₀ v z) z * ρ₀ z = 1 - ρ₀ z := by linarith
    calc jumpGenerator k₀ (fun v ↦ τ₀ v z) z
        = (jumpGenerator k₀ (fun v ↦ τ₀ v z) z * ρ₀ z) * (ρ₀ z)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ (hρ₀.ne_zero z), mul_one]
      _ = (1 - ρ₀ z) * (ρ₀ z)⁻¹ := by rw [hmul]
      _ = (ρ₀ z)⁻¹ - 1 := by
          rw [sub_mul, one_mul, mul_inv_cancel₀ (hρ₀.ne_zero z)]
  · simp only [hzx, ↓reduceIte, zero_sub]
    exact hτ.offDiag hzx

/-- Uniqueness of the solution to the mean first-passage Poisson equation for an irreducible
rate kernel admitting a stationary distribution. -/
theorem IsMeanFirstPassageTime.unique_of_isIrreducibleRate [Fintype V]
    {k₀ : V → V → ℝ} {ρ₀ : V → ℝ} (hk₀ : HasNonnegOffDiag k₀) (hIrr : IsIrreducibleRate k₀)
    (hρ₀ : IsStationaryDist k₀ ρ₀)
    {τ₁ τ₂ : V → V → ℝ} (h₁ : IsMeanFirstPassageTime k₀ τ₁) (h₂ : IsMeanFirstPassageTime k₀ τ₂) :
    τ₁ = τ₂ := by
  classical
  ext z x
  let d : V → ℝ := fun u ↦ τ₁ u x - τ₂ u x
  have hd_all : ∀ u : V, jumpGenerator k₀ d u = 0 := by
    intro u
    have hsub : jumpGenerator k₀ d u =
        jumpGenerator k₀ (fun v ↦ τ₁ v x) u - jumpGenerator k₀ (fun v ↦ τ₂ v x) u :=
      congr_fun (jumpGenerator_sub k₀ (fun v ↦ τ₁ v x) (fun v ↦ τ₂ v x)) u
    rw [hsub, h₁.jumpGenerator_eq_all hρ₀ x u, h₂.jumpGenerator_eq_all hρ₀ x u, sub_self]
  have hconst := const_of_jumpGenerator_eq_zero_of_isIrreducibleRate hk₀ hIrr hd_all z x
  have hdx : d x = 0 := sub_eq_zero.mpr (by rw [h₁.diag x, h₂.diag x])
  exact sub_eq_zero.mp (hconst.trans hdx)

/-- Existence and uniqueness of the mean first-passage time matrix $\tau^0(z,x)$ solving
Eq. `\label{mf}` for any irreducible finite rate kernel $k^0$ with stationary distribution
$\rho^0$. -/
theorem existsUnique_isMeanFirstPassageTime_of_isIrreducibleRate [Fintype V]
    {k₀ : V → V → ℝ} {ρ₀ : V → ℝ} (hk₀ : HasNonnegOffDiag k₀) (hIrr : IsIrreducibleRate k₀)
    (hρ₀ : IsStationaryDist k₀ ρ₀) :
    ∃! τ₀ : V → V → ℝ, IsMeanFirstPassageTime k₀ τ₀ := by
  classical
  have hex_x : ∀ x : V, ∃ f : V → ℝ, f x = 0 ∧
      ∀ z : V, z ≠ x → jumpGenerator k₀ f z = -1 := by
    intro x
    let gx : V → ℝ := fun z ↦ (if z = x then (ρ₀ x)⁻¹ else 0) - 1
    have hgx_orth : ∑ z : V, gx z * ρ₀ z = 0 := by
      simp only [gx, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, one_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, inv_mul_cancel₀ (hρ₀.ne_zero x),
        hρ₀.sum_eq_one, sub_self]
    obtain ⟨f₀, hf₀⟩ := exists_jumpGenerator_eq_of_sum_mul_eq_zero hk₀ hIrr hρ₀ hgx_orth
    refine ⟨fun u ↦ f₀ u - f₀ x, sub_self _, fun z hzx ↦ ?_⟩
    rw [jumpGenerator_sub_const, hf₀ z]
    simp [gx, hzx]
  let τ₀ : V → V → ℝ := fun z x ↦ (hex_x x).choose z
  have hτ₀ : IsMeanFirstPassageTime k₀ τ₀ :=
    ⟨fun x ↦ (hex_x x).choose_spec.1, fun x z hzx ↦ (hex_x x).choose_spec.2 z hzx⟩
  exact ⟨τ₀, hτ₀, fun τ' hτ' ↦
    IsMeanFirstPassageTime.unique_of_isIrreducibleRate hk₀ hIrr hρ₀ hτ' hτ₀⟩

end Setup

end Papers.arxiv_2412_05019
