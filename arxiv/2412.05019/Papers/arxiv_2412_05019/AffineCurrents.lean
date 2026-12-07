module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faezeh Khodabandehlou, Christian Maes,
   Karel Netočný, "Affine relationships between steady currents", arXiv:2412.05019 (v2),
   https://arxiv.org/abs/2412.05019, DOI: https://doi.org/10.1088/1751-8121/adc8ea. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05019.Defs

/-!
# Stationary Distribution Perturbation and Affine Current Relations

Formalizes the exact non-perturbative relation expressing the perturbed stationary distribution in
terms of the unperturbed stationary distribution, mean first-passage times, and the perturbation
current, together with the resulting affine relationship between steady channel currents, from
Sections 3 and 4 of `arXiv:2412.05019v2` under standard Lean axioms.

## Main declarations

- `forwardGenerator_totalRatePerturbation_eq_neg_sum`
- `forwardGenerator_sub_stationary_eq_sum_perturbationCurrent`
- `sum_jumpGenerator_mfpt_mul_stationary_sub`
- `sum_jumpGenerator_mfpt_mul_stationary_sub_eq_ratio`
- `stationaryDist_perturbation_eq`
- `stationaryDist_perturbation_eq_half_diff`
- `channelSusceptibility`, `channelSusceptibility_def`, `channelSusceptibility_apply`,
  `channelSusceptibility_antisymm_left`, `channelSusceptibility_antisymm_right`
- `channelCurrent_affine_relation`, `channelCurrent_affine_relation_of_ratePerturbation_eq_zero`
- `perturbationCurrent_eq_totalCurrent_sub`, `perturbationCurrent_eq_totalCurrent_sub_diff`

## Source correspondence

`current_main.tex` (`arXiv:2412.05019v2`):
- Section 3 (`\label{sdis}`, Change in stationary distribution):
  `forwardGenerator_totalRatePerturbation_eq_neg_sum`,
  `forwardGenerator_sub_stationary_eq_sum_perturbationCurrent`,
  `sum_jumpGenerator_mfpt_mul_stationary_sub`,
  `sum_jumpGenerator_mfpt_mul_stationary_sub_eq_ratio`,
  `stationaryDist_perturbation_eq` and `stationaryDist_perturbation_eq_half_diff`.
- Section 4 (`\label{affc}`, Affine current relation):
  `channelSusceptibility`,
  `channelCurrent_affine_relation`,
  `perturbationCurrent_eq_totalCurrent_sub` and `perturbationCurrent_eq_totalCurrent_sub_diff`
  (Eq. (4.4)).

## Formalization Notes

None for this module.
-/

public section

open scoped BigOperators
open Finset ProbabilityTheory

namespace Papers.arxiv_2412_05019

/-! ### 1. Change in Stationary Distribution -/

section StationaryPerturbation

variable {V : Type*}

/-- The forward generator of the total rate perturbation $\Delta = k - k^0$ acting on $\rho$
equals minus the outgoing sum of the perturbation current $j_\Delta$:
$(L_\Delta^\dagger \rho)(z) = -\sum_{z'} j_\Delta(z, z')$. -/
theorem forwardGenerator_totalRatePerturbation_eq_neg_sum [Fintype V]
    (k₀ k : V → V → ℝ) (ρ : V → ℝ) (z : V) :
    forwardGenerator (totalRatePerturbation k₀ k) ρ z =
      -∑ z' : V, perturbationCurrent k₀ k ρ z z' := by
  simp only [forwardGenerator_apply, perturbationCurrent_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun z' _ ↦ ?_
  ring

/-- Forward generator identity for the difference $\rho - \rho^0$ between two stationary
distributions:
$L_0^\dagger(\rho - \rho^0)(z) = \sum_{z'} j_\Delta(z, z')$. -/
theorem forwardGenerator_sub_stationary_eq_sum_perturbationCurrent [Fintype V]
    {k₀ k : V → V → ℝ} {ρ₀ ρ : V → ℝ}
    (hρ₀ : IsStationaryDist k₀ ρ₀) (hρ : IsStationaryDist k ρ) (z : V) :
    forwardGenerator k₀ (fun u ↦ ρ u - ρ₀ u) z =
      ∑ z' : V, perturbationCurrent k₀ k ρ z z' := by
  have hsplit :
      forwardGenerator k ρ z =
        forwardGenerator k₀ ρ z + forwardGenerator (totalRatePerturbation k₀ k) ρ z := by
    simp only [forwardGenerator_apply, totalRatePerturbation_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z' _ ↦ ?_
    ring
  rw [forwardGenerator_sub, hρ₀.forwardGenerator_eq_zero z, sub_zero]
  have hk : forwardGenerator k ρ z = 0 := hρ.forwardGenerator_eq_zero z
  rw [forwardGenerator_totalRatePerturbation_eq_neg_sum] at hsplit
  linarith

/-- Duality pairing of $L_0 \tau^0(\cdot, x)$ against $\rho - \rho^0$:
$\sum_z (L_0 \tau^0(\cdot, x))(z)\,(\rho(z) - \rho^0(z)) =
\sum_{z, z'} \tau^0(z, x) j_\Delta(z, z')$. -/
theorem sum_jumpGenerator_mfpt_mul_stationary_sub [Fintype V]
    {k₀ k : V → V → ℝ} {ρ₀ ρ : V → ℝ}
    (hρ₀ : IsStationaryDist k₀ ρ₀) (hρ : IsStationaryDist k ρ)
    (τ₀ : V → V → ℝ) (x : V) :
    ∑ z : V, jumpGenerator k₀ (fun u ↦ τ₀ u x) z * (ρ z - ρ₀ z) =
      ∑ z : V, ∑ z' : V, τ₀ z x * perturbationCurrent k₀ k ρ z z' := by
  rw [sum_jumpGenerator_mul_eq_sum_mul_forwardGenerator]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [forwardGenerator_sub_stationary_eq_sum_perturbationCurrent hρ₀ hρ z, Finset.mul_sum]

/-- Evaluation of the duality pairing using the Poisson equation for mean first-passage times:
$\sum_z (L_0 \tau^0(\cdot, x))(z)\,(\rho(z) - \rho^0(z)) = (\rho(x) - \rho^0(x)) / \rho^0(x)$. -/
theorem sum_jumpGenerator_mfpt_mul_stationary_sub_eq_ratio [Fintype V]
    {k₀ k : V → V → ℝ} {ρ₀ ρ : V → ℝ} {τ₀ : V → V → ℝ}
    (hρ₀ : IsStationaryDist k₀ ρ₀) (hρ : IsStationaryDist k ρ)
    (hτ₀ : IsMeanFirstPassageTime k₀ τ₀) (x : V) :
    ∑ z : V, jumpGenerator k₀ (fun u ↦ τ₀ u x) z * (ρ z - ρ₀ z) =
      (ρ x - ρ₀ x) / ρ₀ x := by
  classical
  calc ∑ z : V, jumpGenerator k₀ (fun u ↦ τ₀ u x) z * (ρ z - ρ₀ z)
      = ∑ z : V, ((if z = x then (ρ₀ x)⁻¹ else 0) - 1) * (ρ z - ρ₀ z) := by
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [hτ₀.jumpGenerator_eq_all hρ₀ x z]
    _ = (∑ z : V, (if z = x then (ρ₀ x)⁻¹ * (ρ z - ρ₀ z) else 0)) -
          ∑ z : V, (ρ z - ρ₀ z) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        split_ifs <;> ring
    _ = (ρ₀ x)⁻¹ * (ρ x - ρ₀ x) - ((∑ z : V, ρ z) - ∑ z : V, ρ₀ z) := by
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_sub_distrib]
    _ = (ρ x - ρ₀ x) / ρ₀ x := by
        rw [hρ.sum_eq_one, hρ₀.sum_eq_one, sub_self, sub_zero, inv_mul_eq_div]

private lemma sum_mul_antisymm_eq_half_diff [Fintype V]
    (f : V → ℝ) (j : V → V → ℝ) (hj : ∀ z z' : V, j z' z = -j z z') :
    ∑ z : V, ∑ z' : V, f z * j z z' =
      (1 / 2 : ℝ) * ∑ z : V, ∑ z' : V, (f z - f z') * j z z' := by
  have hswap :
      ∑ z : V, ∑ z' : V, f z * j z z' =
        -(∑ z : V, ∑ z' : V, f z' * j z z') := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun z' _ ↦ ?_
    rw [hj z z']
    ring
  have hdiff :
      ∑ z : V, ∑ z' : V, (f z - f z') * j z z' =
        (∑ z : V, ∑ z' : V, f z * j z z') -
          ∑ z : V, ∑ z' : V, f z' * j z z' := by
    simp only [sub_mul, Finset.sum_sub_distrib]
  linarith

/-- Exact expression for the modified stationary distribution $\rho(x)$ in terms of the
unperturbed stationary distribution $\rho^0(x)$, the unperturbed mean first-passage times
$\tau^0(z, x)$, and the perturbation current $j_\Delta(z, z')$ (`\label{rho}`, first form). -/
theorem stationaryDist_perturbation_eq [Fintype V]
    {k₀ k : V → V → ℝ} {ρ₀ ρ : V → ℝ} {τ₀ : V → V → ℝ}
    (hρ₀ : IsStationaryDist k₀ ρ₀) (hρ : IsStationaryDist k ρ)
    (hτ₀ : IsMeanFirstPassageTime k₀ τ₀) (x : V) :
    ρ x = ρ₀ x * (1 + ∑ z : V, ∑ z' : V, τ₀ z x * perturbationCurrent k₀ k ρ z z') := by
  have hratio :
      (ρ x - ρ₀ x) / ρ₀ x =
        ∑ z : V, ∑ z' : V, τ₀ z x * perturbationCurrent k₀ k ρ z z' := by
    rw [← sum_jumpGenerator_mfpt_mul_stationary_sub_eq_ratio hρ₀ hρ hτ₀ x,
      sum_jumpGenerator_mfpt_mul_stationary_sub hρ₀ hρ τ₀ x]
  have hdiff :
      ρ x - ρ₀ x =
        ρ₀ x * ∑ z : V, ∑ z' : V, τ₀ z x * perturbationCurrent k₀ k ρ z z' := by
    calc ρ x - ρ₀ x = ((ρ x - ρ₀ x) / ρ₀ x) * ρ₀ x := by
          rw [div_mul_cancel₀ _ (hρ₀.ne_zero x)]
      _ = ρ₀ x * ∑ z : V, ∑ z' : V, τ₀ z x * perturbationCurrent k₀ k ρ z z' := by
          rw [hratio, mul_comm]
  linarith

/-- Symmetrized expression for the modified stationary distribution $\rho(x)$ using the
antisymmetry $j_\Delta(z', z) = -j_\Delta(z, z')$ (`\label{rho}`, second form). -/
theorem stationaryDist_perturbation_eq_half_diff [Fintype V]
    {k₀ k : V → V → ℝ} {ρ₀ ρ : V → ℝ} {τ₀ : V → V → ℝ}
    (hρ₀ : IsStationaryDist k₀ ρ₀) (hρ : IsStationaryDist k ρ)
    (hτ₀ : IsMeanFirstPassageTime k₀ τ₀) (x : V) :
    ρ x =
      ρ₀ x *
        (1 +
          (1 / 2 : ℝ) *
            ∑ z : V, ∑ z' : V, (τ₀ z x - τ₀ z' x) * perturbationCurrent k₀ k ρ z z') := by
  rw [stationaryDist_perturbation_eq hρ₀ hρ hτ₀ x]
  congr 2
  exact sum_mul_antisymm_eq_half_diff (fun z ↦ τ₀ z x) (perturbationCurrent k₀ k ρ)
    (perturbationCurrent_antisymm k₀ k ρ)

end StationaryPerturbation

/-! ### 2. Affine Current Relation -/

section AffineCurrent

variable {V I : Type*}

/-- Current-current susceptibility $\lambda^0_i(zz', (x, y))$ of the unperturbed process,
measuring the linear response of channel current $j_i(x, y)$ to a perturbation current across
$(z, z')$. -/
@[expose] noncomputable def channelSusceptibility
    (k₀ : I → V → V → ℝ) (ρ₀ : V → ℝ) (τ₀ : V → V → ℝ)
    (i : I) (z z' x y : V) : ℝ :=
  (1 / 2 : ℝ) *
    (ρ₀ x * k₀ i x y * (τ₀ z x - τ₀ z' x) - ρ₀ y * k₀ i y x * (τ₀ z y - τ₀ z' y))

theorem channelSusceptibility_def (k₀ : I → V → V → ℝ) (ρ₀ : V → ℝ) (τ₀ : V → V → ℝ)
    (i : I) (z z' x y : V) :
    channelSusceptibility k₀ ρ₀ τ₀ i z z' x y =
      (1 / 2 : ℝ) *
        (ρ₀ x * k₀ i x y * (τ₀ z x - τ₀ z' x) - ρ₀ y * k₀ i y x * (τ₀ z y - τ₀ z' y)) := rfl

@[simp, grind =]
theorem channelSusceptibility_apply (k₀ : I → V → V → ℝ) (ρ₀ : V → ℝ) (τ₀ : V → V → ℝ)
    (i : I) (z z' x y : V) :
    channelSusceptibility k₀ ρ₀ τ₀ i z z' x y =
      (1 / 2 : ℝ) *
        (ρ₀ x * k₀ i x y * (τ₀ z x - τ₀ z' x) - ρ₀ y * k₀ i y x * (τ₀ z y - τ₀ z' y)) := rfl

theorem channelSusceptibility_antisymm_left (k₀ : I → V → V → ℝ) (ρ₀ : V → ℝ) (τ₀ : V → V → ℝ)
    (i : I) (z z' x y : V) :
    channelSusceptibility k₀ ρ₀ τ₀ i z' z x y =
      -channelSusceptibility k₀ ρ₀ τ₀ i z z' x y := by
  simp only [channelSusceptibility_apply]
  ring

theorem channelSusceptibility_antisymm_right (k₀ : I → V → V → ℝ) (ρ₀ : V → ℝ) (τ₀ : V → V → ℝ)
    (i : I) (z z' x y : V) :
    channelSusceptibility k₀ ρ₀ τ₀ i z z' y x =
      -channelSusceptibility k₀ ρ₀ τ₀ i z z' x y := by
  simp only [channelSusceptibility_apply]
  ring

/-- Main affine current relation: if transition rates on channel $i$ between $x$
and $y$ are unperturbed ($k_i(x, y) = k^0_i(x, y)$ and $k_i(y, x) = k^0_i(y, x)$), then the
perturbed steady channel current $j_i(x, y)$ is affine in the perturbation currents
$j_\Delta(z, z')$ with susceptibilities $\lambda^0_i(zz', (x, y))$ determined solely by the
unperturbed process. -/
theorem channelCurrent_affine_relation [Fintype V] [Fintype I]
    {k₀ k : I → V → V → ℝ} {ρ₀ ρ : V → ℝ} {τ₀ : V → V → ℝ}
    (hρ₀ : IsStationaryDist (totalRate k₀) ρ₀)
    (hρ : IsStationaryDist (totalRate k) ρ)
    (hτ₀ : IsMeanFirstPassageTime (totalRate k₀) τ₀)
    (i : I) (x y : V) (hxy : k i x y = k₀ i x y) (hyx : k i y x = k₀ i y x) :
    channelCurrent k ρ i x y =
      channelCurrent k₀ ρ₀ i x y +
        ∑ z : V, ∑ z' : V,
          channelSusceptibility k₀ ρ₀ τ₀ i z z' x y *
            perturbationCurrent (totalRate k₀) (totalRate k) ρ z z' := by
  rw [channelCurrent_apply, hxy, hyx,
    stationaryDist_perturbation_eq_half_diff hρ₀ hρ hτ₀ x,
    stationaryDist_perturbation_eq_half_diff hρ₀ hρ hτ₀ y,
    channelCurrent_apply]
  simp only [channelSusceptibility_apply, mul_add, mul_one, Finset.mul_sum]
  have hterm :
      ∑ z : V, ∑ z' : V,
          (k₀ i x y *
              (ρ₀ x *
                ((1 / 2 : ℝ) *
                  ((τ₀ z x - τ₀ z' x) *
                    perturbationCurrent (totalRate k₀) (totalRate k) ρ z z'))) -
            k₀ i y x *
              (ρ₀ y *
                ((1 / 2 : ℝ) *
                  ((τ₀ z y - τ₀ z' y) *
                    perturbationCurrent (totalRate k₀) (totalRate k) ρ z z')))) =
        ∑ z : V, ∑ z' : V,
          (1 / 2 : ℝ) *
            (ρ₀ x * k₀ i x y * (τ₀ z x - τ₀ z' x) -
              ρ₀ y * k₀ i y x * (τ₀ z y - τ₀ z' y)) *
            perturbationCurrent (totalRate k₀) (totalRate k) ρ z z' := by
    refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun z' _ ↦ ?_
    ring
  simp only [Finset.sum_sub_distrib] at hterm
  linarith

/-- Variant of `channelCurrent_affine_relation` stated directly in terms of vanishing rate
perturbations $\Delta_i(x, y) = 0$ and $\Delta_i(y, x) = 0$. -/
theorem channelCurrent_affine_relation_of_ratePerturbation_eq_zero [Fintype V] [Fintype I]
    {k₀ k : I → V → V → ℝ} {ρ₀ ρ : V → ℝ} {τ₀ : V → V → ℝ}
    (hρ₀ : IsStationaryDist (totalRate k₀) ρ₀)
    (hρ : IsStationaryDist (totalRate k) ρ)
    (hτ₀ : IsMeanFirstPassageTime (totalRate k₀) τ₀)
    (i : I) (x y : V)
    (hxy : ratePerturbation k₀ k i x y = 0) (hyx : ratePerturbation k₀ k i y x = 0) :
    channelCurrent k ρ i x y =
      channelCurrent k₀ ρ₀ i x y +
        ∑ z : V, ∑ z' : V,
          channelSusceptibility k₀ ρ₀ τ₀ i z z' x y *
            perturbationCurrent (totalRate k₀) (totalRate k) ρ z z' :=
  channelCurrent_affine_relation hρ₀ hρ hτ₀ i x y
    (sub_eq_zero.mp hxy) (sub_eq_zero.mp hyx)

/-- Expansion of the perturbation current $j_\Delta(z, z')$ in terms of the new total steady
current $j(z, z')$ and the unperturbed rates $k^0$ (Eq. (4.4), first identity). -/
theorem perturbationCurrent_eq_totalCurrent_sub
    (k₀ k : V → V → ℝ) (ρ : V → ℝ) (z z' : V) :
    perturbationCurrent k₀ k ρ z z' =
      totalCurrent k ρ z z' - k₀ z z' * ρ z + k₀ z' z * ρ z' := by
  simp only [perturbationCurrent_apply, totalRatePerturbation_apply, totalCurrent_apply]
  ring

/-- Expansion of the perturbation current $j_\Delta(z, z')$ in terms of the current difference
$j(z, z') - j^0(z, z')$ and stationary density shifts $\rho - \rho^0$ (Eq. (4.4), second
identity). -/
theorem perturbationCurrent_eq_totalCurrent_sub_diff
    (k₀ k : V → V → ℝ) (ρ₀ ρ : V → ℝ) (z z' : V) :
    perturbationCurrent k₀ k ρ z z' =
      totalCurrent k ρ z z' - totalCurrent k₀ ρ₀ z z' -
        (k₀ z z' * (ρ z - ρ₀ z) - k₀ z' z * (ρ z' - ρ₀ z')) := by
  simp only [perturbationCurrent_apply, totalRatePerturbation_apply, totalCurrent_apply]
  ring

/-- When the unperturbed rates vanish in both directions between $z$ and $z'$ ($k^0(z, z') = 0$
and $k^0(z', z) = 0$), the perturbation current coincides with the new total current
$j_\Delta(z, z') = j(z, z')$. -/
theorem perturbationCurrent_eq_totalCurrent_of_eq_zero
    {k₀ k : V → V → ℝ} (ρ : V → ℝ) {z z' : V}
    (h0 : k₀ z z' = 0) (h0' : k₀ z' z = 0) :
    perturbationCurrent k₀ k ρ z z' = totalCurrent k ρ z z' := by
  rw [perturbationCurrent_eq_totalCurrent_sub, h0, h0']
  ring

end AffineCurrent

end Papers.arxiv_2412_05019
