module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davor Dragičević, César M. Silva, Helder
   Vilarinho, "Admissibility and generalized nonuniform dichotomies for nonautonomous random
   dynamical systems", arXiv:2410.13697, https://arxiv.org/abs/2410.13697, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129441. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_13697.AdmissibilitySpaces

import Mathlib.LinearAlgebra.Projection
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Converse Direct-Sum Splitting and Measurability of Projections

Formalizes direct-sum splitting into stable and unstable subspaces, strong measurability of the
induced linear splitting projections, bijectivity of unstable-fiber restrictions, and strong
measurability of the backward unstable operators in Section 3 of `arXiv:2410.13697`
(`main.tex`, lines 777--943), proved under standard Lean axioms
on arbitrary measurable spaces $(\Omega, \mathcal{F})$ and Banach spaces $X$, plus
$Z_{(0, \omega)} = \ker \Pi(0, \omega)$ under `[MeasurableSingletonClass Ω]`.

## Main declarations

- `Papers.arxiv_2410_13697.stableSubspace`, `Papers.arxiv_2410_13697.effectiveUnstableZero`,
  `Papers.arxiv_2410_13697.effectiveUnstableZero_eq_ker`,
  `Papers.arxiv_2410_13697.unstableSubspace`: stable subspace $V_{(\ell, \omega)}$,
  effective initial unstable subspace $Z_{(0, \omega)}$, and transported unstable subspace
  $Z_{(\ell, \omega)}$.
- `Papers.arxiv_2410_13697.disjoint_stable_unstable`,
  `Papers.arxiv_2410_13697.codisjoint_stable_unstable`,
  `Papers.arxiv_2410_13697.isCompl_stable_unstable`: direct-sum splitting
  $X = V_{(\ell_0, \omega_0)} \oplus Z_{(\ell_0, \omega_0)}$ (`Lemma 3.4`).
- `Papers.arxiv_2410_13697.splittingProjLinear`,
  `Papers.arxiv_2410_13697.stronglyMeasurable_splittingProj_omega`,
  `Papers.arxiv_2410_13697.stronglyMeasurable_splittingProj`: linear splitting projections
  $P_{(\ell, \omega)}$ and joint strong measurability (`Lemma 3.5`).
- `Papers.arxiv_2410_13697.unstableCocycleRestrict`,
  `Papers.arxiv_2410_13697.bijective_unstable_step`,
  `Papers.arxiv_2410_13697.bijective_unstable_iter`,
  `Papers.arxiv_2410_13697.unstableCocycleLinearEquiv`: bijectivity of
  $\Phi(n, \ell, \omega)|_{Z_{(\ell, \omega)}} : Z_{(\ell, \omega)} \to Z_{\Theta^n(\ell, \omega)}$
  (`Lemma 3.6`).
- `Papers.arxiv_2410_13697.splittingBackLinear`,
  `Papers.arxiv_2410_13697.stronglyMeasurable_splittingBack_omega`,
  `Papers.arxiv_2410_13697.stronglyMeasurable_splittingBack`: algebraic backward unstable
  operators and joint strong measurability (`Lemma 3.7`).

## Source correspondence

- `main.tex`, lines 777--792: `stableSubspace`,
  `mapsTo_stableSubspace`, `effectiveUnstableZero`, `effectiveUnstableZero_eq_ker`,
  `unstableSubspace`, `unstableSubspace_zero`, `unstableSubspace_map_iter`.
- `main.tex`, lines 793--880:
  `disjoint_stable_unstable`, `codisjoint_stable_unstable`, `isCompl_stable_unstable`,
  `splittingProjLinear`.
- `main.tex`, lines 882--943:
  `stronglyMeasurable_splittingProj`, `bijective_unstable_step`, `bijective_unstable_iter`,
  `splittingBackLinear`, `stronglyMeasurable_splittingBack`.

## Formalization Notes

In `main.tex` line 777, Lemma 3.4 sets $Z_\omega = \ker \Pi(0, \omega)$ and uses single-fiber
indicator sequences at $\omega = \omega_0$, which fails when singletons are not measurable in
$(\Omega, \mathcal{F})$; `effectiveUnstableZero` removes that restriction unconditionally and
`effectiveUnstableZero_eq_ker` recovers $Z_{(0, \omega)} = \ker \Pi(0, \omega)$ under
`[MeasurableSingletonClass Ω]`. See `README.md#formalization-notes` and
`Papers/arxiv_2410_13697/Errata.lean`.
-/

public section

namespace Papers.arxiv_2410_13697

open Filter MeasureTheory Set TopologicalSpace Dynamics
open scoped Topology

variable {Ω X : Type*} [MeasurableSpace Ω] [NormedAddCommGroup X] [NormedSpace ℝ X]
  {θ : ℤ → Ω → Ω} {μ_meas : Measure Ω} {s : Set Ω} {Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)}

private noncomputable def mkSliceZero (hs : IsZActionInvariant θ s) (N : RandomNorm ℝ Ω X) (m : ℕ)
    (hm : 1 ≤ m) (g : ↥s → X) (hg : StronglyMeasurable g) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ ω : ↥s, N m (zActionRestrict hs (m : ℤ) ω).1 (g ω) ≤ B) : AdmissZeroSpace hs N :=
  ⟨⟨fun ℓ ω n ↦ if ℓ = 0 ∧ n = m then g ω else 0, StronglyMeasurable.ite
      (((measurable_fst.comp measurable_fst) (measurableSet_singleton 0)).inter
        (measurable_snd (measurableSet_singleton m)))
      (hg.comp_measurable (measurable_snd.comp measurable_fst)) stronglyMeasurable_const,
    ⟨B, fun ℓ ω n ↦ by
      by_cases h : ℓ = 0 ∧ n = m
      · rcases h with ⟨rfl, rfl⟩; rw [ite_eq_left ⟨rfl, rfl⟩, Nat.zero_add]; exact hB ω
      · rw [ite_eq_right h, N.norm_zero]; exact hB0⟩⟩,
    fun _ _ ↦ ite_eq_right (by rintro ⟨_, h⟩; omega)⟩

private noncomputable def scaleZero (hs : IsZActionInvariant θ s)
    (Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)) (N : RandomNorm ℝ Ω X) (v : X) (ω : ↥s) : ℝ :=
  (1 + N 0 ω.1 v + N 1 (zActionRestrict hs 1 ω).1 (Φ 1 0 ω.1 v))⁻¹

private lemma scaleZero_pos (hs : IsZActionInvariant θ s) (Φ : ℕ → ℕ → Ω → (X →L[ℝ] X))
    (N : RandomNorm ℝ Ω X) (v : X) (ω : ↥s) : 0 < scaleZero hs Φ N v ω :=
  inv_pos.mpr (by linarith [N.nonneg 0 ω.1 v, N.nonneg 1 (zActionRestrict hs 1 ω).1 (Φ 1 0 ω.1 v)])

private lemma measurable_scaleZero (hθ : IsMeasurePreservingZAction θ μ_meas)
    (hs : IsZActionInvariant θ s) (hΦ : IsLinearNRDS θ Φ) (N : RandomNorm ℝ Ω X) (v : X) :
    Measurable (scaleZero hs Φ N v) :=
  ((measurable_const.add ((N.measurable_omega 0 v).comp measurable_subtype_coe)).add
    (N.measurable_apply measurable_const
      (measurable_subtype_coe.comp (measurable_zActionRestrict hθ hs 1))
      ((hΦ.stronglyMeasurable_omega 1 0 v).comp_measurable measurable_subtype_coe))).inv

private noncomputable def testZeroInput (hθ : IsMeasurePreservingZAction θ μ_meas)
    (hs : IsZActionInvariant θ s) (hΦ : IsLinearNRDS θ Φ) (μ_rate : ℕ → ℝ)
    (N : RandomNorm ℝ Ω X) (v : X) : AdmissZeroSpace hs N :=
  mkSliceZero hs N 1 le_rfl (fun ω ↦ (-growthRatio μ_rate 1 * scaleZero hs Φ N v ω) • Φ 1 0 ω.1 v)
    ((measurable_const.mul (measurable_scaleZero hθ hs hΦ N v)).stronglyMeasurable.smul
      ((hΦ.stronglyMeasurable_omega 1 0 v).comp_measurable measurable_subtype_coe))
    |growthRatio μ_rate 1| (abs_nonneg _) fun ω ↦ by
      have h0 := N.nonneg 0 ω.1 v; have h1 := N.nonneg 1 (zActionRestrict hs 1 ω).1 (Φ 1 0 ω.1 v)
      have hle : scaleZero hs Φ N v ω * N 1 (zActionRestrict hs 1 ω).1 (Φ 1 0 ω.1 v) ≤ 1 := by
        dsimp [scaleZero]; exact (inv_mul_le_iff₀ (by linarith)).mpr (by linarith)
      rw [Int.natCast_one, N.map_smul, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_pos (scaleZero_pos hs Φ N v ω), mul_assoc]
      exact mul_le_of_le_one_right (abs_nonneg _) hle

private noncomputable def scalePos (hs : IsZActionInvariant θ s) (N : RandomNorm ℝ Ω X)
    (m : ℕ) (v : X) (ω : ↥s) : ℝ := (1 + N m (zActionRestrict hs (m : ℤ) ω).1 v)⁻¹

private lemma scalePos_pos (hs : IsZActionInvariant θ s) (N : RandomNorm ℝ Ω X) (m : ℕ) (v : X)
    (ω : ↥s) : 0 < scalePos hs N m v ω :=
  inv_pos.mpr (by linarith [N.nonneg m (zActionRestrict hs (m : ℤ) ω).1 v])

private lemma measurable_scalePos (hθ : IsMeasurePreservingZAction θ μ_meas)
    (hs : IsZActionInvariant θ s) (N : RandomNorm ℝ Ω X) (m : ℕ) (v : X) :
    Measurable (scalePos hs N m v) :=
  (measurable_const.add ((N.measurable_omega m v).comp
    (measurable_subtype_coe.comp (measurable_zActionRestrict hθ hs (m : ℤ))))).inv

private noncomputable def testPosInput (hθ : IsMeasurePreservingZAction θ μ_meas)
    (hs : IsZActionInvariant θ s) (μ_rate : ℕ → ℝ) (N : RandomNorm ℝ Ω X)
    (m : ℕ) (hm : 1 ≤ m) (v : X) : AdmissZeroSpace hs N :=
  mkSliceZero hs N m hm (fun ω ↦ (growthRatio μ_rate m * scalePos hs N m v ω) • v)
    ((measurable_const.mul (measurable_scalePos hθ hs N m v)).stronglyMeasurable.smul
      stronglyMeasurable_const)
    |growthRatio μ_rate m| (abs_nonneg _) fun ω ↦ by
      have hle : scalePos hs N m v ω * N m (zActionRestrict hs (m : ℤ) ω).1 v ≤ 1 :=
        (inv_mul_le_iff₀ (by linarith [N.nonneg m (zActionRestrict hs (m : ℤ) ω).1 v])).mpr
          (by linarith)
      rw [N.map_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (scalePos_pos hs N m v ω), mul_assoc]
      exact mul_le_of_le_one_right (abs_nonneg _) hle

/-! ### Stable and unstable subspaces -/

/-- Stable bounded-trajectory subspace `V_{(ℓ, ω)}` of vectors whose forward cocycle orbit is
uniformly bounded in the shifted random norm `N (ℓ + n) (θ^n ω)`. -/
def stableSubspace (hs : IsZActionInvariant θ s) (Φ : ℕ → ℕ → Ω → (X →L[ℝ] X))
    (N : RandomNorm ℝ Ω X) (ℓ : ℕ) (ω : ↥s) : Submodule ℝ X where
  carrier := {v : X | ∃ B : ℝ, ∀ n : ℕ,
    N (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 (Φ n ℓ ω.1 v) ≤ B}
  zero_mem' := ⟨0, fun _ ↦ by simp⟩
  add_mem' := fun ⟨Bu, hBu⟩ ⟨Bv, hBv⟩ ↦ ⟨Bu + Bv, fun n ↦ by
    rw [map_add]; exact (N.add_le _ _ _ _).trans (add_le_add (hBu n) (hBv n))⟩
  smul_mem' a := fun ⟨B, hB⟩ ↦ ⟨‖a‖ * max B 0, fun n ↦ by
    rw [map_smul, N.map_smul]
    exact mul_le_mul_of_nonneg_left ((hB n).trans (le_max_left B 0)) (norm_nonneg a)⟩

@[simp, grind =] lemma mem_stableSubspace {hs : IsZActionInvariant θ s}
    {Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)} {N : RandomNorm ℝ Ω X} {ℓ : ℕ} {ω : ↥s} {v : X} :
    v ∈ stableSubspace hs Φ N ℓ ω ↔
      ∃ B : ℝ, ∀ n : ℕ, N (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 (Φ n ℓ ω.1 v) ≤ B := Iff.rfl

/-- Forward cocycle invariance `Φ(n, ℓ, ω) V_{(ℓ, ω)} ⊆ V_{Θ^n(ℓ, ω)}`. -/
theorem mapsTo_stableSubspace (hθ : IsMeasurePreservingZAction θ μ_meas)
    {hs : IsZActionInvariant θ s} {Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)} (hΦ : IsLinearNRDS θ Φ)
    {N : RandomNorm ℝ Ω X} {ℓ : ℕ} {ω : ↥s} {v : X} (hv : v ∈ stableSubspace hs Φ N ℓ ω) (n : ℕ) :
    Φ n ℓ ω.1 v ∈ stableSubspace hs Φ N (ℓ + n) (zActionRestrict hs (n : ℤ) ω) := by
  obtain ⟨B, hB⟩ := hv; refine ⟨B, fun k ↦ ?_⟩
  have hsh : (zActionRestrict hs (k : ℤ) (zActionRestrict hs (n : ℤ) ω)).1 =
      (zActionRestrict hs ((k + n : ℕ) : ℤ) ω).1 := by rw [← zActionRestrict_add hθ]; push_cast; rfl
  rw [show (ℓ + n) + k = ℓ + (k + n) by omega, hsh, coe_zActionRestrict hs (n : ℤ) ω,
    ← hΦ.add_apply k n ℓ ω.1 v]
  exact hB (k + n)

/-- Step submodule inclusion `(V_{(ℓ, ω)}).map Φ(1, ℓ, ω) ≤ V_{Θ(ℓ, ω)}`. -/
theorem stableSubspace_map_le (hθ : IsMeasurePreservingZAction θ μ_meas)
    {hs : IsZActionInvariant θ s} {Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)} (hΦ : IsLinearNRDS θ Φ)
    (N : RandomNorm ℝ Ω X) (ℓ : ℕ) (ω : ↥s) :
    (stableSubspace hs Φ N ℓ ω).map (Φ 1 ℓ ω.1).toLinearMap ≤
      stableSubspace hs Φ N (ℓ + 1) (zActionRestrict hs 1 ω) := by
  rintro _ ⟨v, hv, rfl⟩; exact mapsTo_stableSubspace hθ hΦ hv 1

private lemma stronglyMeasurable_eval {hs : IsZActionInvariant θ s} {N : RandomNorm ℝ Ω X}
    {P : ℕ → ↥s → (X →L[ℝ] X)} {C : ℕ → ↥s → ℝ} {hC : ∀ (ℓ : ℕ) (ω : ↥s), 0 < C ℓ ω}
    (x : AdmissWeightedSpace hs N P C hC) {f : ↥s → ↥s} (hf : Measurable f) (n : ℕ) :
    StronglyMeasurable (fun ω : ↥s ↦ x 0 (f ω) n) :=
  x.stronglyMeasurable_toFun.comp_measurable
    ((measurable_const.prodMk hf).prodMk measurable_const)

section WithAdmissible

variable [CompleteSpace X] {hs : IsZActionInvariant θ s} {μ_rate : ℕ → ℝ} {N : RandomNorm ℝ Ω X}
  {P : ℕ → ↥s → (X →L[ℝ] X)} {C : ℕ → ↥s → ℝ} {hC : ∀ (ℓ : ℕ) (ω : ↥s), 0 < C ℓ ω}

/-- Effective initial unstable subspace `Z_{(0, ω)} = {(𝒯 y)(0, ω, 0) | y ∈ 𝒴^0(Ω̃)}`. -/
def effectiveUnstableZero (hadm : IsAdmissible hs Φ μ_rate N P C hC) (ω : ↥s) : Submodule ℝ X where
  carrier := {z : X | ∃ y : AdmissZeroSpace hs N, admissSolutionOp hadm y 0 ω 0 = z}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ ↦ ⟨y₁ + y₂, by
    rw [map_add, AdmissWeightedSpace.add_apply, hy₁, hy₂]⟩
  smul_mem' a := fun ⟨y, hy⟩ ↦ ⟨a • y, by rw [map_smul, AdmissWeightedSpace.smul_apply, hy]⟩

@[simp, grind =] lemma mem_effectiveUnstableZero {hadm : IsAdmissible hs Φ μ_rate N P C hC}
    {ω : ↥s} {z : X} :
    z ∈ effectiveUnstableZero hadm ω ↔
      ∃ y : AdmissZeroSpace hs N, admissSolutionOp hadm y 0 ω 0 = z := Iff.rfl

/-- Every vector in `effectiveUnstableZero hadm ω` lies in `ker (P 0 ω)`. -/
theorem effectiveUnstableZero_le_ker (hadm : IsAdmissible hs Φ μ_rate N P C hC) (ω : ↥s) :
    effectiveUnstableZero hadm ω ≤ LinearMap.ker (P 0 ω).toLinearMap := by
  rintro z ⟨y, rfl⟩; exact (admissSolutionOp hadm y).init_ker 0 ω

/-- Under `[MeasurableSingletonClass Ω]`, `effectiveUnstableZero hadm ω₀ = ker (P 0 ω₀)`. -/
theorem effectiveUnstableZero_eq_ker [MeasurableSingletonClass Ω]
    (hθ : IsMeasurePreservingZAction θ μ_meas) (hμ : IsGrowthRate μ_rate)
    (hadm : IsAdmissible hs Φ μ_rate N P C hC) (ω₀ : ↥s) :
    effectiveUnstableZero hadm ω₀ = LinearMap.ker (P 0 ω₀).toLinearMap := by
  refine le_antisymm (effectiveUnstableZero_le_ker hadm ω₀) fun z hz ↦ ?_
  classical
  have hsing : MeasurableSet ({ω₀} : Set ↥s) :=
    (show ({ω₀} : Set ↥s) = Subtype.val ⁻¹' ({ω₀.1} : Set Ω) by ext; simp [Subtype.ext_iff]) ▸
      measurable_subtype_coe (measurableSet_singleton ω₀.1)
  let w₁ : X := (-growthRatio μ_rate 1) • Φ 1 0 ω₀.1 z
  let y : AdmissZeroSpace hs N := mkSliceZero hs N 1 le_rfl (fun ω ↦ if ω = ω₀ then w₁ else 0)
    (StronglyMeasurable.ite hsing stronglyMeasurable_const stronglyMeasurable_const)
    (N 1 (zActionRestrict hs 1 ω₀).1 w₁) (N.nonneg _ _ _) fun ω ↦ by
      by_cases h : ω = ω₀
      · subst h; rw [ite_eq_left rfl, Int.natCast_one]
      · rw [ite_eq_right h, N.norm_zero]; exact N.nonneg _ _ _
  have hS0 : MeasurableSet {q : (ℕ × ↥s) × ℕ | q.1.1 = 0 ∧ q.1.2 = ω₀ ∧ q.2 = 0} :=
    ((measurable_fst.comp measurable_fst) (measurableSet_singleton 0)).inter
      (((measurable_snd.comp measurable_fst) hsing).inter
        (measurable_snd (measurableSet_singleton 0)))
  let x : AdmissWeightedSpace hs N P C hC :=
    ⟨fun ℓ ω n ↦ if ℓ = 0 ∧ ω = ω₀ ∧ n = 0 then z else 0,
      StronglyMeasurable.ite hS0 stronglyMeasurable_const stronglyMeasurable_const, fun ℓ ω ↦ by
        by_cases h : ℓ = 0 ∧ ω = ω₀ ∧ (0 : ℕ) = 0
        · rcases h with ⟨rfl, rfl, _⟩; rw [ite_eq_left ⟨rfl, rfl, rfl⟩]; exact hz
        · rw [ite_eq_right h, map_zero],
      ⟨C 0 ω₀ * N 0 (zActionRestrict hs 0 ω₀).1 z, fun ℓ ω n ↦ by
        by_cases h : ℓ = 0 ∧ ω = ω₀ ∧ n = 0
        · rcases h with ⟨rfl, rfl, rfl⟩
          rw [ite_eq_left ⟨rfl, rfl, rfl⟩, Nat.zero_add, Int.natCast_zero]
        · rw [ite_eq_right h, N.norm_zero, mul_zero]
          exact mul_nonneg (hC 0 ω₀).le (N.nonneg _ _ _)⟩⟩
  have hsol : SolvesAdmissEq hs Φ μ_rate x y := solvesAdmissEq_iff.mpr fun ℓ ω n ↦ by
    change (if ℓ = 0 ∧ ω = ω₀ ∧ n + 1 = 0 then z else 0) =
      Φ 1 (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 (if ℓ = 0 ∧ ω = ω₀ ∧ n = 0 then z else 0) +
        (growthRatio μ_rate (ℓ + n + 1))⁻¹ •
          (if ℓ = 0 ∧ n + 1 = 1 then if ω = ω₀ then w₁ else 0 else 0)
    rw [ite_eq_right (by rintro ⟨_, _, h⟩; omega : ¬(ℓ = 0 ∧ ω = ω₀ ∧ n + 1 = 0))]
    by_cases h : ℓ = 0 ∧ ω = ω₀ ∧ n = 0
    · rcases h with ⟨rfl, rfl, rfl⟩
      rw [ite_eq_left ⟨rfl, rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl, Nat.add_zero,
        Int.natCast_zero, coe_zActionRestrict, hθ.zero_apply, smul_smul, mul_neg,
        inv_mul_cancel₀ (hμ.growthRatio_ne_zero 1), neg_one_smul, add_neg_cancel]
    · have hy0 : (if ℓ = 0 ∧ n + 1 = 1 then if ω = ω₀ then w₁ else 0 else 0) = 0 := by
        split_ifs with h1 h2 <;> [exact (h ⟨h1.1, h2, by omega⟩).elim; rfl; rfl]
      rw [ite_eq_right h, hy0, map_zero, smul_zero, add_zero]
  exact ⟨y, by rw [← eq_admissSolutionOp_of_solves hadm hsol]; exact ite_eq_left ⟨rfl, rfl, rfl⟩⟩

/-- Transported unstable subspace `Z_{(ℓ, ω)} = Φ(ℓ, 0, θ^{-ℓ} ω) Z_{(0, θ^{-ℓ} ω)}`. -/
def unstableSubspace (hadm : IsAdmissible hs Φ μ_rate N P C hC) (ℓ : ℕ) (ω : ↥s) : Submodule ℝ X :=
  (effectiveUnstableZero hadm (zActionRestrict hs (-(ℓ : ℤ)) ω)).map
    (Φ ℓ 0 (zActionRestrict hs (-(ℓ : ℤ)) ω).1).toLinearMap

@[simp, grind =] lemma mem_unstableSubspace {hadm : IsAdmissible hs Φ μ_rate N P C hC} {ℓ : ℕ}
    {ω : ↥s} {v : X} : v ∈ unstableSubspace hadm ℓ ω ↔
      ∃ z ∈ effectiveUnstableZero hadm (zActionRestrict hs (-(ℓ : ℤ)) ω),
        Φ ℓ 0 (zActionRestrict hs (-(ℓ : ℤ)) ω).1 z = v := Submodule.mem_map

/-- At `ℓ = 0`, `unstableSubspace hadm 0 ω` coincides with `effectiveUnstableZero hadm ω`. -/
theorem unstableSubspace_zero (hθ : IsMeasurePreservingZAction θ μ_meas) (hΦ : IsLinearNRDS θ Φ)
    (hadm : IsAdmissible hs Φ μ_rate N P C hC) (ω : ↥s) :
    unstableSubspace hadm 0 ω = effectiveUnstableZero hadm ω := by
  rw [unstableSubspace, Int.natCast_zero, neg_zero, zActionRestrict_zero hθ]
  have h0 : (Φ 0 0 ω.1).toLinearMap = LinearMap.id := by rw [hΦ.zero_eq_id]; rfl
  rw [h0, Submodule.map_id]

/-- Multi-step cocycle image equality `(Z_{(ℓ, ω)}).map Φ(n, ℓ, ω) = Z_{Θ^n(ℓ, ω)}`. -/
theorem unstableSubspace_map_iter (hθ : IsMeasurePreservingZAction θ μ_meas)
    (hΦ : IsLinearNRDS θ Φ) (hadm : IsAdmissible hs Φ μ_rate N P C hC) (n ℓ : ℕ) (ω : ↥s) :
    (unstableSubspace hadm ℓ ω).map (Φ n ℓ ω.1).toLinearMap =
      unstableSubspace hadm (ℓ + n) (zActionRestrict hs (n : ℤ) ω) := by
  have hbase : zActionRestrict hs (-((ℓ + n : ℕ) : ℤ)) (zActionRestrict hs (n : ℤ) ω) =
      zActionRestrict hs (-(ℓ : ℤ)) ω := by rw [← zActionRestrict_add hθ]; congr 1; omega
  set ω₁ := zActionRestrict hs (-(ℓ : ℤ)) ω
  have hθ_inv : θ (ℓ : ℤ) ω₁.1 = ω.1 := by dsimp [ω₁]; rw [coe_zActionRestrict, hθ.apply_neg_self]
  have hcomp : (Φ (ℓ + n) 0 ω₁.1).toLinearMap =
      (Φ n ℓ ω.1).toLinearMap.comp (Φ ℓ 0 ω₁.1).toLinearMap := by
    rw [Nat.add_comm ℓ n, hΦ.add_eq_comp n ℓ 0 ω₁.1, Nat.zero_add, hθ_inv]; rfl
  rw [unstableSubspace, unstableSubspace, hbase, ← Submodule.map_comp, ← hcomp]

/-- One-step cocycle image equality `(Z_{(ℓ, ω)}).map Φ(1, ℓ, ω) = Z_{Θ(ℓ, ω)}`. -/
theorem unstableSubspace_map_step (hθ : IsMeasurePreservingZAction θ μ_meas)
    (hΦ : IsLinearNRDS θ Φ) (hadm : IsAdmissible hs Φ μ_rate N P C hC) (ℓ : ℕ) (ω : ↥s) :
    (unstableSubspace hadm ℓ ω).map (Φ 1 ℓ ω.1).toLinearMap =
      unstableSubspace hadm (ℓ + 1) (zActionRestrict hs 1 ω) := by
  simpa using unstableSubspace_map_iter hθ hΦ hadm 1 ℓ ω

private lemma testZeroInput_decomp (hθ : IsMeasurePreservingZAction θ μ_meas)
    (hΦ : IsLinearNRDS θ Φ) (hμ : IsGrowthRate μ_rate)
    (hadm : IsAdmissible hs Φ μ_rate N P C hC) (v : X) (ω : ↥s) :
    let xTilde := admissSolutionOp hadm (testZeroInput hθ hs hΦ μ_rate N v)
    let z₀ := (scaleZero hs Φ N v ω)⁻¹ • xTilde 0 ω 0
    v - z₀ ∈ stableSubspace hs Φ N 0 ω ∧ z₀ ∈ unstableSubspace hadm 0 ω := by
  intro xTilde z₀
  refine ⟨?_, by rw [unstableSubspace_zero hθ hΦ hadm]
                 exact (effectiveUnstableZero hadm ω).smul_mem _ ⟨_, rfl⟩⟩
  let w : ℕ → ↥s → ℕ → X := fun ℓ ω' n ↦
    (if ℓ = 0 ∧ n = 0 then v else 0) - (scaleZero hs Φ N v ω')⁻¹ • xTilde ℓ ω' n
  have hstep : ∀ k : ℕ, w 0 ω (k + 1) = Φ 1 (0 + k) (zActionRestrict hs (k : ℤ) ω).1 (w 0 ω k) :=
    fun k ↦ by
      have hsol := solvesAdmissEq_iff.mp
        (admissSolutionOp_solves hadm (testZeroInput hθ hs hΦ μ_rate N v)) 0 ω k
      change xTilde 0 ω (k + 1) = Φ 1 (0 + k) (zActionRestrict hs (k : ℤ) ω).1 (xTilde 0 ω k) +
        (growthRatio μ_rate (0 + k + 1))⁻¹ • testZeroInput hθ hs hΦ μ_rate N v 0 ω (k + 1) at hsol
      rcases eq_or_ne k 0 with rfl | hk
      · have hy1 : testZeroInput hθ hs hΦ μ_rate N v 0 ω 1 =
            (-growthRatio μ_rate 1 * scaleZero hs Φ N v ω) • Φ 1 0 ω.1 v := rfl
        have hc : (growthRatio μ_rate 1)⁻¹ * (-growthRatio μ_rate 1 * scaleZero hs Φ N v ω) =
            -scaleZero hs Φ N v ω := by field_simp [hμ.growthRatio_ne_zero 1]
        dsimp only [w]
        rw [ite_eq_right (by decide), ite_eq_left ⟨rfl, rfl⟩, zero_sub, Nat.add_zero,
          Int.natCast_zero, coe_zActionRestrict, hθ.zero_apply, hsol, Nat.add_zero,
          Int.natCast_zero, coe_zActionRestrict, hθ.zero_apply, hy1, smul_smul, hc, neg_smul,
          smul_add, smul_neg, smul_smul, inv_mul_cancel₀ (scaleZero_pos hs Φ N v ω).ne', one_smul,
          map_sub, map_smul]; abel
      · have hyk : testZeroInput hθ hs hΦ μ_rate N v 0 ω (k + 1) = 0 :=
          ite_eq_right (by rintro ⟨_, h⟩; omega)
        dsimp only [w]; rw [ite_eq_right (by rintro ⟨_, h⟩; omega), ite_eq_right (fun h ↦ hk h.2),
          zero_sub, zero_sub, hsol, hyk, smul_zero, add_zero, map_neg, map_smul]
  have hiter : ∀ n : ℕ, Φ n 0 ω.1 (v - z₀) = w 0 ω n := fun n ↦ by
    have hw0 : w 0 ω 0 = v - z₀ := by simp [w, z₀]
    rw [← hw0]; exact (solvesAdmissEq_homog_iterate hθ hΦ (hs := hs) 0 ω n fun k _ ↦ hstep k).symm
  refine ⟨max (N 0 (zActionRestrict hs 0 ω).1 (v - z₀))
    ((scaleZero hs Φ N v ω)⁻¹ * (‖xTilde‖ / C 0 ω)), fun n ↦ ?_⟩
  rw [hiter n]; rcases eq_or_ne n 0 with rfl | hn
  · simp only [w, z₀, and_self, ↓reduceIte, Nat.add_zero, Int.natCast_zero]; exact le_max_left _ _
  · dsimp only [w]; rw [ite_eq_right (fun h ↦ hn h.2), zero_sub, N.norm_neg, N.map_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (scaleZero_pos hs Φ N v ω))]
    exact (mul_le_mul_of_nonneg_left (xTilde.pointwise_randomNorm_le 0 ω n)
      (inv_nonneg.mpr (scaleZero_pos hs Φ N v ω).le)).trans (le_max_right _ _)

private lemma testPosInput_decomp (hθ : IsMeasurePreservingZAction θ μ_meas)
    (hΦ : IsLinearNRDS θ Φ) (hμ : IsGrowthRate μ_rate)
    (hadm : IsAdmissible hs Φ μ_rate N P C hC) (k n : ℕ) (hm : 1 ≤ k + n) (v : X) (ω₀ : ↥s) :
    let ω₁ := zActionRestrict hs (-(k : ℤ)) ω₀
    let xBar := admissSolutionOp hadm (testPosInput hθ hs μ_rate N (k + n) hm v)
    let u := (scalePos hs N (k + n) v ω₁)⁻¹ • xBar 0 ω₁ (k + n)
    let z := (-(scalePos hs N (k + n) v ω₁)⁻¹) • Φ k 0 ω₁.1 (xBar 0 ω₁ 0)
    u ∈ stableSubspace hs Φ N (k + n) (zActionRestrict hs (n : ℤ) ω₀) ∧
      z ∈ unstableSubspace hadm k ω₀ ∧ v - u = Φ n k ω₀.1 z ∧
      (1 ≤ n → z = (-(scalePos hs N (k + n) v ω₁)⁻¹) • xBar 0 ω₁ k) := by
  intro ω₁ xBar u z
  have hhom : ∀ {j : ℕ}, j + 1 ≠ k + n →
      xBar 0 ω₁ (j + 1) = Φ 1 (0 + j) (zActionRestrict hs (j : ℤ) ω₁).1 (xBar 0 ω₁ j) :=
    fun {j} hj ↦ by
      have hsol := solvesAdmissEq_iff.mp
        (admissSolutionOp_solves hadm (testPosInput hθ hs μ_rate N (k + n) hm v)) 0 ω₁ j
      have hyj : testPosInput hθ hs μ_rate N (k + n) hm v 0 ω₁ (j + 1) = 0 :=
        ite_eq_right (by rintro ⟨_, h⟩; exact hj h)
      rw [hsol, hyj, smul_zero, add_zero]
  have hbef : ∀ {j : ℕ}, j < k + n → xBar 0 ω₁ j = Φ j 0 ω₁.1 (xBar 0 ω₁ 0) := fun {j} hj ↦
    solvesAdmissEq_homog_iterate hθ hΦ (hs := hs) 0 ω₁ j fun r hr ↦ hhom (by omega)
  have hu : u ∈ stableSubspace hs Φ N (k + n) (zActionRestrict hs (n : ℤ) ω₀) := by
    refine (stableSubspace hs Φ N (k + n) (zActionRestrict hs (n : ℤ) ω₀)).smul_mem _
      ⟨‖xBar‖ / C 0 ω₁, fun p ↦ ?_⟩
    have hafter := solvesAdmissEq_homog_iterate_from hθ hΦ (hs := hs) (x := xBar) 0 ω₁ (k + n) p
      fun j hj _ ↦ hhom (by omega)
    have hω_mid : zActionRestrict hs ((k + n : ℕ) : ℤ) ω₁ = zActionRestrict hs (n : ℤ) ω₀ := by
      dsimp [ω₁]; rw [← zActionRestrict_add hθ]; congr 1; omega
    have hω_end : zActionRestrict hs (p : ℤ) (zActionRestrict hs (n : ℤ) ω₀) =
        zActionRestrict hs (((k + n) + p : ℕ) : ℤ) ω₁ := by
      dsimp [ω₁]; rw [← zActionRestrict_add hθ, ← zActionRestrict_add hθ]; congr 1; omega
    rw [Nat.zero_add, hω_mid] at hafter; rw [← hafter, hω_end]
    simpa using xBar.pointwise_randomNorm_le 0 ω₁ ((k + n) + p)
  have hz : z ∈ unstableSubspace hadm k ω₀ :=
    (unstableSubspace hadm k ω₀).smul_mem _ (mem_unstableSubspace.mpr ⟨_, ⟨_, rfl⟩, rfl⟩)
  refine ⟨hu, hz, ?_, fun hn ↦ by dsimp [z]; rw [← hbef (by omega)]⟩
  set m := k + n
  have hsol := solvesAdmissEq_iff.mp
    (admissSolutionOp_solves hadm (testPosInput hθ hs μ_rate N m hm v)) 0 ω₁ (m - 1)
  change xBar 0 ω₁ (m - 1 + 1) =
    Φ 1 (0 + (m - 1)) (zActionRestrict hs ((m - 1 : ℕ) : ℤ) ω₁).1 (xBar 0 ω₁ (m - 1)) +
      (growthRatio μ_rate (0 + (m - 1) + 1))⁻¹ •
        testPosInput hθ hs μ_rate N m hm v 0 ω₁ (m - 1 + 1) at hsol
  have hym : testPosInput hθ hs μ_rate N m hm v 0 ω₁ m =
      (growthRatio μ_rate m * scalePos hs N m v ω₁) • v := ite_eq_left ⟨rfl, rfl⟩
  rw [hbef (Nat.sub_lt hm Nat.zero_lt_one), coe_zActionRestrict,
    ← hΦ.succ_apply (m - 1) 0 ω₁.1, Nat.zero_add, Nat.sub_add_cancel hm, hym, smul_smul,
    inv_mul_cancel_left₀ (hμ.growthRatio_ne_zero m)] at hsol
  have hθ_inv : θ (k : ℤ) ω₁.1 = ω₀.1 := by dsimp [ω₁]; rw [coe_zActionRestrict, hθ.apply_neg_self]
  have hcoc : Φ m 0 ω₁.1 (xBar 0 ω₁ 0) = Φ n k ω₀.1 (Φ k 0 ω₁.1 (xBar 0 ω₁ 0)) := by
    dsimp [m]; rw [Nat.add_comm k n, hΦ.add_apply n k 0 ω₁.1, Nat.zero_add, hθ_inv]
  dsimp [u, z]; rw [hsol, hcoc, smul_add, smul_smul, inv_mul_cancel₀ (scalePos_pos hs N m v ω₁).ne',
    one_smul, neg_smul, map_neg, map_smul]; abel

/-! ### Direct-sum splitting, projections, bijectivity, and backward measurability -/

section SplittingAPI

variable (hθ : IsMeasurePreservingZAction θ μ_meas) (hΦ : IsLinearNRDS θ Φ)
  (hμ : IsGrowthRate μ_rate) (hC_rv : IsSkewShiftRV hs C)
  (hadm : IsAdmissible hs Φ μ_rate N P C hC)

include hθ hΦ hC_rv in
/-- Disjointness `V_{(ℓ₀, ω₀)} ⊓ Z_{(ℓ₀, ω₀)} = ⊥` of stable and unstable subspaces. -/
theorem disjoint_stable_unstable (ℓ₀ : ℕ) (ω₀ : ↥s) :
    Disjoint (stableSubspace hs Φ N ℓ₀ ω₀) (unstableSubspace hadm ℓ₀ ω₀) := by
  rw [Submodule.disjoint_def]; intro v ⟨Bv, hBv⟩ hv_un
  set ω₁ := zActionRestrict hs (-(ℓ₀ : ℤ)) ω₀
  obtain ⟨z₁, ⟨y₀, hy₀⟩, hv_eq⟩ := mem_unstableSubspace.mp hv_un
  let x₀ := admissSolutionOp hadm y₀; let z : ↥s → X := fun ω ↦ x₀ 0 ω 0
  have hv_z : Φ ℓ₀ 0 ω₁.1 (z ω₁) = v := by simpa [z, x₀, ω₁, hy₀] using hv_eq
  let f : ℕ → ℝ := fun n ↦ N n (zActionRestrict hs (n : ℤ) ω₁).1 (Φ n 0 ω₁.1 (z ω₁))
  have hf_sum : 0 ≤ ∑ j ∈ Finset.range ℓ₀, f j := Finset.sum_nonneg fun _ _ ↦ N.nonneg _ _ _
  let B : ℝ := |Bv| + C 0 ω₁ + ∑ j ∈ Finset.range ℓ₀, f j
  have hB0 : 0 ≤ B := by linarith [abs_nonneg Bv, hC 0 ω₁]
  have hBC : C 0 ω₁ ≤ B + 1 := by linarith [abs_nonneg Bv]
  have hBf : ∀ n : ℕ, f n ≤ B := fun n ↦ by
    by_cases hn : n < ℓ₀
    · have hs_le := Finset.single_le_sum (f := f) (fun _ _ ↦ N.nonneg _ _ _)
        (Finset.mem_range.mpr hn)
      linarith [abs_nonneg Bv, hC 0 ω₁]
    · set k := n - ℓ₀
      have hnk : n = ℓ₀ + k := (Nat.add_sub_of_le (Nat.le_of_not_lt hn)).symm
      have hωk : zActionRestrict hs (n : ℤ) ω₁ = zActionRestrict hs (k : ℤ) ω₀ := by
        dsimp [ω₁]; rw [hnk, ← zActionRestrict_add hθ]; congr 1; omega
      have hθ_inv : θ (ℓ₀ : ℤ) ω₁.1 = ω₀.1 := by
        dsimp [ω₁]; rw [coe_zActionRestrict, hθ.apply_neg_self]
      have hfn : f n = N (ℓ₀ + k) (zActionRestrict hs (k : ℤ) ω₀).1 (Φ k ℓ₀ ω₀.1 v) := by
        dsimp [f]; rw [hωk, hnk, Nat.add_comm ℓ₀ k, hΦ.add_apply k ℓ₀ 0 ω₁.1, Nat.zero_add,
          hθ_inv, hv_z, Nat.add_comm k ℓ₀]
      linarith [hfn ▸ hBv k, le_abs_self Bv, hC 0 ω₁]
  have hz_sm : StronglyMeasurable z := stronglyMeasurable_eval x₀ measurable_id 0
  let EB : Set (ℕ × ↥s) := {p | p.1 = 0 ∧ C 0 p.2 ≤ B + 1 ∧
    ∀ n : ℕ, N n (zActionRestrict hs (n : ℤ) p.2).1 (Φ n 0 p.2.1 (z p.2)) ≤ B}
  have hEB : MeasurableSet EB := by
    have heq : EB = ({p : ℕ × ↥s | p.1 = 0} ∩ {p : ℕ × ↥s | C 0 p.2 ≤ B + 1}) ∩
        ⋂ n : ℕ, {p : ℕ × ↥s |
          N n (zActionRestrict hs (n : ℤ) p.2).1 (Φ n 0 p.2.1 (z p.2)) ≤ B} := by
      ext p; simp [EB, and_assoc]
    rw [heq]; exact ((measurable_fst (measurableSet_singleton 0)).inter
      (((hC_rv.measurable_omega 0).comp measurable_snd) measurableSet_Iic)).inter
      (MeasurableSet.iInter fun n ↦ ((N.measurable_apply measurable_const
        (measurable_subtype_coe.comp (measurable_zActionRestrict hθ hs (n : ℤ)))
        (hΦ.stronglyMeasurable_comp_apply measurable_const measurable_const
          measurable_subtype_coe hz_sm)).comp measurable_snd) measurableSet_Iic)
  classical
  let xUnder : AdmissWeightedSpace hs N P C hC :=
    ⟨fun ℓ ω n ↦ if (ℓ, ω) ∈ EB then Φ n 0 ω.1 (z ω) else 0,
      StronglyMeasurable.ite (measurable_fst hEB)
        (hΦ.stronglyMeasurable_comp_apply measurable_snd measurable_const
          (measurable_subtype_coe.comp (measurable_snd.comp measurable_fst))
          (hz_sm.comp_measurable (measurable_snd.comp measurable_fst))) stronglyMeasurable_const,
      fun ℓ ω ↦ by
        by_cases h : (ℓ, ω) ∈ EB
        · rcases h.1 with rfl; rw [ite_eq_left h, hΦ.zero_apply]; exact x₀.init_ker 0 ω
        · rw [ite_eq_right h, map_zero],
      ⟨(B + 1) * B, fun ℓ ω n ↦ by
        by_cases h : (ℓ, ω) ∈ EB
        · rcases h.1 with rfl; rw [ite_eq_left h, Nat.zero_add]
          exact mul_le_mul h.2.1 (h.2.2 n) (N.nonneg _ _ _) (by linarith)
        · rw [ite_eq_right h, N.norm_zero, mul_zero]; exact mul_nonneg (by linarith) hB0⟩⟩
  have hsol : SolvesAdmissEq hs Φ μ_rate xUnder (0 : AdmissZeroSpace hs N) :=
    solvesAdmissEq_iff.mpr fun ℓ ω n ↦ by
      change (if (ℓ, ω) ∈ EB then Φ (n + 1) 0 ω.1 (z ω) else 0) =
        Φ 1 (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 (if (ℓ, ω) ∈ EB then Φ n 0 ω.1 (z ω) else 0) +
          (growthRatio μ_rate (ℓ + n + 1))⁻¹ • (0 : AdmissZeroSpace hs N) ℓ ω (n + 1)
      rw [AdmissZeroSpace.zero_apply, smul_zero, add_zero]
      by_cases h : (ℓ, ω) ∈ EB
      · rcases h.1 with rfl
        rw [ite_eq_left h, ite_eq_left h, coe_zActionRestrict, hΦ.succ_apply n 0 ω.1]
      · rw [ite_eq_right h, ite_eq_right h, map_zero]
  have hx0 : xUnder = 0 := by rw [eq_admissSolutionOp_of_solves hadm hsol, admissSolutionOp_zero]
  have hval : xUnder 0 ω₁ ℓ₀ = v := by
    change (if _ then _ else _) = v; rw [ite_eq_left ⟨rfl, hBC, hBf⟩, hv_z]
  rw [← hval, hx0, AdmissWeightedSpace.zero_apply]

include hθ hΦ hμ in
/-- Codisjointness `V_{(ℓ₀, ω₀)} ⊔ Z_{(ℓ₀, ω₀)} = ⊤` of stable and unstable subspaces. -/
theorem codisjoint_stable_unstable (ℓ₀ : ℕ) (ω₀ : ↥s) :
    Codisjoint (stableSubspace hs Φ N ℓ₀ ω₀) (unstableSubspace hadm ℓ₀ ω₀) := by
  rw [codisjoint_iff, eq_top_iff]; intro v _
  rcases eq_or_ne ℓ₀ 0 with rfl | hℓ₀
  · obtain ⟨hu, hz⟩ := testZeroInput_decomp hθ hΦ hμ hadm v ω₀
    exact (sub_add_cancel v _) ▸ Submodule.add_mem_sup hu hz
  · obtain ⟨hu, hz, hsub, _⟩ :=
      testPosInput_decomp hθ hΦ hμ hadm ℓ₀ 0 (Nat.pos_of_ne_zero hℓ₀) v ω₀
    rw [Int.natCast_zero, zActionRestrict_zero hθ] at hu; rw [hΦ.zero_apply] at hsub
    exact (add_sub_cancel _ v) ▸ Submodule.add_mem_sup hu (hsub.symm ▸ hz)

include hθ hΦ hμ hC_rv in
/-- Direct-sum splitting `X = V_{(ℓ₀, ω₀)} ⊕ Z_{(ℓ₀, ω₀)}` under admissibility of
`(𝒴_C^Π(s), 𝒴^0(s))`. -/
theorem isCompl_stable_unstable (ℓ₀ : ℕ) (ω₀ : ↥s) :
    IsCompl (stableSubspace hs Φ N ℓ₀ ω₀) (unstableSubspace hadm ℓ₀ ω₀) :=
  ⟨disjoint_stable_unstable hθ hΦ hC_rv hadm ℓ₀ ω₀,
    codisjoint_stable_unstable hθ hΦ hμ hadm ℓ₀ ω₀⟩

include hθ hΦ hμ hC_rv hadm in
/-- Linear projection `P_{(ℓ, ω)} : X →ₗ[ℝ] X` onto `V_{(ℓ, ω)}` along `Z_{(ℓ, ω)}`. -/
noncomputable def splittingProjLinear (ℓ : ℕ) (ω : ↥s) : X →ₗ[ℝ] X :=
  (stableSubspace hs Φ N ℓ ω).projection (unstableSubspace hadm ℓ ω)
    (isCompl_stable_unstable hθ hΦ hμ hC_rv hadm ℓ ω)

/-- Image values `splittingProjLinear ... ℓ ω v` lie in `stableSubspace hs Φ N ℓ ω`. -/
theorem splittingProjLinear_mem_stable (ℓ : ℕ) (ω : ↥s) (v : X) :
    splittingProjLinear hθ hΦ hμ hC_rv hadm ℓ ω v ∈ stableSubspace hs Φ N ℓ ω :=
  Submodule.projection_apply_mem (isCompl_stable_unstable hθ hΦ hμ hC_rv hadm ℓ ω) v

/-- Complementary values `v - splittingProjLinear ... ℓ ω v` lie in `unstableSubspace hadm ℓ ω`. -/
theorem sub_splittingProjLinear_mem_unstable (ℓ : ℕ) (ω : ↥s) (v : X) :
    v - splittingProjLinear hθ hΦ hμ hC_rv hadm ℓ ω v ∈ unstableSubspace hadm ℓ ω := by
  have hc := isCompl_stable_unstable hθ hΦ hμ hC_rv hadm ℓ ω
  change v - (stableSubspace hs Φ N ℓ ω).projection (unstableSubspace hadm ℓ ω) hc v ∈ _
  rw [← Submodule.projection_eq_self_sub_projection hc v]; exact Submodule.projection_apply_mem _ v

/-- Restriction of `splittingProjLinear` to `stableSubspace` is the identity. -/
theorem splittingProjLinear_eq_self {ℓ : ℕ} {ω : ↥s} {u : X} (hu : u ∈ stableSubspace hs Φ N ℓ ω) :
    splittingProjLinear hθ hΦ hμ hC_rv hadm ℓ ω u = u :=
  Submodule.projection_apply_of_mem_left _ hu

/-- Kernel characterization `splittingProjLinear ... ℓ ω v = 0 ↔ v ∈ unstableSubspace hadm ℓ ω`. -/
theorem splittingProjLinear_eq_zero_iff (ℓ : ℕ) (ω : ↥s) (v : X) :
    splittingProjLinear hθ hΦ hμ hC_rv hadm ℓ ω v = 0 ↔ v ∈ unstableSubspace hadm ℓ ω :=
  Submodule.projection_apply_eq_zero_iff _

/-- Unique characterization: `P_{(ℓ, ω)} v = u ↔ u ∈ V_{(ℓ, ω)} ∧ v - u ∈ Z_{(ℓ, ω)}`. -/
theorem splittingProjLinear_eq_iff (ℓ : ℕ) (ω : ↥s) {v u : X} :
    splittingProjLinear hθ hΦ hμ hC_rv hadm ℓ ω v = u ↔
      u ∈ stableSubspace hs Φ N ℓ ω ∧ v - u ∈ unstableSubspace hadm ℓ ω :=
  ⟨fun h ↦ h ▸ ⟨splittingProjLinear_mem_stable hθ hΦ hμ hC_rv hadm ℓ ω v,
    sub_splittingProjLinear_mem_unstable hθ hΦ hμ hC_rv hadm ℓ ω v⟩, fun ⟨hu, hvu⟩ ↦ by
    conv_lhs => rw [← add_sub_cancel u v, map_add,
      splittingProjLinear_eq_self hθ hΦ hμ hC_rv hadm hu,
      (splittingProjLinear_eq_zero_iff hθ hΦ hμ hC_rv hadm ℓ ω _).mpr hvu, add_zero]⟩

/-- Range of `splittingProjLinear` equals `stableSubspace hs Φ N ℓ ω`. -/
@[simp] theorem range_splittingProjLinear (ℓ : ℕ) (ω : ↥s) :
    LinearMap.range (splittingProjLinear hθ hΦ hμ hC_rv hadm ℓ ω) = stableSubspace hs Φ N ℓ ω :=
  Submodule.range_projection _

/-- Kernel of `splittingProjLinear` equals `unstableSubspace hadm ℓ ω`. -/
@[simp] theorem ker_splittingProjLinear (ℓ : ℕ) (ω : ↥s) :
    LinearMap.ker (splittingProjLinear hθ hΦ hμ hC_rv hadm ℓ ω) = unstableSubspace hadm ℓ ω :=
  Submodule.ker_projection _

/-- Idempotence of `splittingProjLinear`. -/
@[simp] theorem splittingProjLinear_idem (ℓ : ℕ) (ω : ↥s) (v : X) :
    splittingProjLinear hθ hΦ hμ hC_rv hadm ℓ ω (splittingProjLinear hθ hΦ hμ hC_rv hadm ℓ ω v) =
      splittingProjLinear hθ hΦ hμ hC_rv hadm ℓ ω v :=
  splittingProjLinear_eq_self hθ hΦ hμ hC_rv hadm
    (splittingProjLinear_mem_stable hθ hΦ hμ hC_rv hadm ℓ ω v)

/-- Cocycle commutation of the splitting projection family with `Φ n ℓ ω.1`. -/
theorem splittingProjLinear_comm_cocycle (n ℓ : ℕ) (ω : ↥s) (v : X) :
    splittingProjLinear hθ hΦ hμ hC_rv hadm (ℓ + n) (zActionRestrict hs (n : ℤ) ω) (Φ n ℓ ω.1 v) =
      Φ n ℓ ω.1 (splittingProjLinear hθ hΦ hμ hC_rv hadm ℓ ω v) :=
  (splittingProjLinear_eq_iff hθ hΦ hμ hC_rv hadm (ℓ + n) (zActionRestrict hs (n : ℤ) ω)).mpr
    ⟨mapsTo_stableSubspace hθ hΦ (splittingProjLinear_mem_stable hθ hΦ hμ hC_rv hadm ℓ ω v) n,
      by rw [← map_sub, ← unstableSubspace_map_iter hθ hΦ hadm n ℓ ω]
         exact Submodule.mem_map_of_mem
           (sub_splittingProjLinear_mem_unstable hθ hΦ hμ hC_rv hadm ℓ ω v)⟩

/-- Strong measurability of `ω ↦ P_{(ℓ, ω)} v` on `s` for each `ℓ : ℕ` and `v : X`. -/
theorem stronglyMeasurable_splittingProj_omega (ℓ : ℕ) (v : X) :
    StronglyMeasurable (fun ω : ↥s ↦ splittingProjLinear hθ hΦ hμ hC_rv hadm ℓ ω v) := by
  rcases eq_or_ne ℓ 0 with rfl | hℓ
  · let xTilde := admissSolutionOp hadm (testZeroInput hθ hs hΦ μ_rate N v)
    have heq : (fun ω : ↥s ↦ splittingProjLinear hθ hΦ hμ hC_rv hadm 0 ω v) =
        fun ω ↦ v - (scaleZero hs Φ N v ω)⁻¹ • xTilde 0 ω 0 := funext fun ω ↦ by
      obtain ⟨hu, hz⟩ := testZeroInput_decomp hθ hΦ hμ hadm v ω
      exact (splittingProjLinear_eq_iff hθ hΦ hμ hC_rv hadm 0 ω).mpr ⟨hu, by simpa using hz⟩
    rw [heq]; exact stronglyMeasurable_const.sub
      ((measurable_scaleZero hθ hs hΦ N v).inv.stronglyMeasurable.smul
        (stronglyMeasurable_eval xTilde measurable_id 0))
  · have hℓ_pos : 1 ≤ ℓ := Nat.pos_of_ne_zero hℓ
    let sh := zActionRestrict hs (-(ℓ : ℤ))
    let xBar := admissSolutionOp hadm (testPosInput hθ hs μ_rate N ℓ hℓ_pos v)
    have heq : (fun ω : ↥s ↦ splittingProjLinear hθ hΦ hμ hC_rv hadm ℓ ω v) =
        fun ω ↦ (scalePos hs N ℓ v (sh ω))⁻¹ • xBar 0 (sh ω) ℓ := funext fun ω ↦ by
      obtain ⟨hu, hz, hsub, _⟩ := testPosInput_decomp hθ hΦ hμ hadm ℓ 0 hℓ_pos v ω
      rw [Int.natCast_zero, zActionRestrict_zero hθ] at hu; rw [hΦ.zero_apply] at hsub
      exact (splittingProjLinear_eq_iff hθ hΦ hμ hC_rv hadm ℓ ω).mpr ⟨hu, hsub.symm ▸ hz⟩
    rw [heq]; have hm_sh := measurable_zActionRestrict hθ hs (-(ℓ : ℤ))
    exact (((measurable_scalePos hθ hs N ℓ v).comp hm_sh).inv.stronglyMeasurable).smul
      (stronglyMeasurable_eval xBar hm_sh ℓ)

/-- Joint strong measurability of `(ℓ, ω) ↦ P_{(ℓ, ω)} v` on `ℕ × ↥s`. -/
theorem stronglyMeasurable_splittingProj (v : X) :
    StronglyMeasurable (fun p : ℕ × ↥s ↦ splittingProjLinear hθ hΦ hμ hC_rv hadm p.1 p.2 v) :=
  stronglyMeasurable_uncurry_of_countable fun ℓ ↦
    stronglyMeasurable_splittingProj_omega hθ hΦ hμ hC_rv hadm ℓ v

include hθ hΦ in
/-- Linear restriction of `Φ(n, ℓ, ω)` from `Z_{(ℓ, ω)}` into `Z_{Θ^n(ℓ, ω)}`. -/
noncomputable def unstableCocycleRestrict (n ℓ : ℕ) (ω : ↥s) :
    unstableSubspace hadm ℓ ω →ₗ[ℝ]
      unstableSubspace hadm (ℓ + n) (zActionRestrict hs (n : ℤ) ω) :=
  (((Φ n ℓ ω.1).toLinearMap).domRestrict (unstableSubspace hadm ℓ ω)).codRestrict
    (unstableSubspace hadm (ℓ + n) (zActionRestrict hs (n : ℤ) ω))
    (fun z ↦ (unstableSubspace_map_iter hθ hΦ hadm n ℓ ω) ▸ Submodule.mem_map_of_mem z.2)

@[simp, grind =] lemma coe_unstableCocycleRestrict_apply (n ℓ : ℕ) (ω : ↥s)
    (z : unstableSubspace hadm ℓ ω) :
    (unstableCocycleRestrict hθ hΦ hadm n ℓ ω z : X) = Φ n ℓ ω.1 z.1 := by rfl

include hθ hΦ in
/-- Surjectivity of `Φ(n, ℓ, ω)` from `unstableSubspace hadm ℓ ω` onto
`unstableSubspace hadm (ℓ + n) (θ^n ω)`. -/
theorem unstable_surj_iter (n ℓ : ℕ) (ω : ↥s) {w : X}
    (hw : w ∈ unstableSubspace hadm (ℓ + n) (zActionRestrict hs (n : ℤ) ω)) :
    ∃ z ∈ unstableSubspace hadm ℓ ω, Φ n ℓ ω.1 z = w := by
  rw [← unstableSubspace_map_iter hθ hΦ hadm n ℓ ω] at hw; exact Submodule.mem_map.mp hw

include hC_rv in
/-- One-step bijectivity of `Φ(1, ℓ, ω)|_{Z_{(ℓ, ω)}} : Z_{(ℓ, ω)} → Z_{(ℓ+1, θω)}`. -/
theorem bijective_unstable_step (ℓ : ℕ) (ω : ↥s) :
    Function.Bijective (unstableCocycleRestrict hθ hΦ hadm 1 ℓ ω) := by
  refine ⟨?_, fun w ↦ let ⟨z, hz, hzw⟩ := unstable_surj_iter hθ hΦ hadm 1 ℓ ω w.2
    ⟨⟨z, hz⟩, Subtype.ext hzw⟩⟩
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro z hz
  have hΦ1 : Φ 1 ℓ ω.1 z.1 = 0 := by
    rw [← coe_unstableCocycleRestrict_apply hθ hΦ hadm 1 ℓ ω z, LinearMap.mem_ker.mp hz,
      Submodule.coe_zero]
  have hst : z.1 ∈ stableSubspace hs Φ N ℓ ω := ⟨N ℓ (zActionRestrict hs 0 ω).1 z.1, fun n ↦ by
    rcases n with _ | m
    · simp [hΦ.zero_apply]
    · rw [hΦ.add_apply m 1 ℓ ω.1 z.1, hΦ1, map_zero, N.norm_zero]; exact N.nonneg _ _ _⟩
  exact Subtype.ext ((Submodule.disjoint_def.mp
    (disjoint_stable_unstable hθ hΦ hC_rv hadm ℓ ω)) z.1 hst z.2)

include hC_rv in
/-- Multi-step bijectivity of `Φ(n, ℓ, ω)|_{Z_{(ℓ, ω)}} : Z_{(ℓ, ω)} → Z_{Θ^n(ℓ, ω)}`. -/
theorem bijective_unstable_iter (n ℓ : ℕ) (ω : ↥s) :
    Function.Bijective (unstableCocycleRestrict hθ hΦ hadm n ℓ ω) := by
  refine ⟨?_, fun w ↦ let ⟨z, hz, hzw⟩ := unstable_surj_iter hθ hΦ hadm n ℓ ω w.2
    ⟨⟨z, hz⟩, Subtype.ext hzw⟩⟩
  induction n with
  | zero =>
    intro z₁ z₂ hEq; have hval : Φ 0 ℓ ω.1 z₁.1 = Φ 0 ℓ ω.1 z₂.1 := congrArg Subtype.val hEq
    rw [hΦ.zero_apply, hΦ.zero_apply] at hval; exact Subtype.ext hval
  | succ m ih =>
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro z hz
    have hΦsucc : Φ (m + 1) ℓ ω.1 z.1 = 0 := by
      rw [← coe_unstableCocycleRestrict_apply hθ hΦ hadm (m + 1) ℓ ω z,
        LinearMap.mem_ker.mp hz, Submodule.coe_zero]
    rw [hΦ.succ_apply m ℓ ω.1 z.1, ← coe_zActionRestrict hs (m : ℤ) ω] at hΦsucc
    have hstep : unstableCocycleRestrict hθ hΦ hadm 1 (ℓ + m) (zActionRestrict hs (m : ℤ) ω)
        (unstableCocycleRestrict hθ hΦ hadm m ℓ ω z) = 0 := Subtype.ext hΦsucc
    exact ih (((bijective_unstable_step hθ hΦ hC_rv hadm (ℓ + m)
      (zActionRestrict hs (m : ℤ) ω)).1 (hstep.trans (map_zero _).symm)).trans (map_zero _).symm)

include hθ hΦ hC_rv in
/-- Injectivity of `Φ(n, ℓ, ω)` on `unstableSubspace hadm ℓ ω`. -/
theorem unstable_inj_iter (n ℓ : ℕ) (ω : ↥s) {z : X}
    (hz : z ∈ unstableSubspace hadm ℓ ω) (h0 : Φ n ℓ ω.1 z = 0) : z = 0 :=
  congrArg Subtype.val ((bijective_unstable_iter hθ hΦ hC_rv hadm n ℓ ω).1 (a₁ := ⟨z, hz⟩) (a₂ := 0)
    (Subtype.ext (by rw [coe_unstableCocycleRestrict_apply, h0, map_zero, Submodule.coe_zero])))

include hθ hΦ hC_rv in
/-- Linear equivalence `Z_{(ℓ, ω)} ≃ₗ[ℝ] Z_{Θ^n(ℓ, ω)}` induced by `Φ(n, ℓ, ω)`. -/
noncomputable def unstableCocycleLinearEquiv (n ℓ : ℕ) (ω : ↥s) :
    unstableSubspace hadm ℓ ω ≃ₗ[ℝ]
      unstableSubspace hadm (ℓ + n) (zActionRestrict hs (n : ℤ) ω) :=
  LinearEquiv.ofBijective (unstableCocycleRestrict hθ hΦ hadm n ℓ ω)
    (bijective_unstable_iter hθ hΦ hC_rv hadm n ℓ ω)

@[simp] lemma coe_unstableCocycleLinearEquiv_apply (n ℓ : ℕ) (ω : ↥s)
    (z : unstableSubspace hadm ℓ ω) :
    (unstableCocycleLinearEquiv hθ hΦ hC_rv hadm n ℓ ω z : X) = Φ n ℓ ω.1 z.1 := by rfl

include hθ hΦ hμ hC_rv hadm in
/-- Algebraic backward unstable operator `Φ(-n, ℓ+n, θ^n ω) Q_{Θ^n(ℓ, ω)} : X →ₗ[ℝ] X`. -/
noncomputable def splittingBackLinear (n ℓ : ℕ) (ω : ↥s) : X →ₗ[ℝ] X :=
  let Psh := splittingProjLinear hθ hΦ hμ hC_rv hadm (ℓ + n) (zActionRestrict hs (n : ℤ) ω)
  (unstableSubspace hadm ℓ ω).subtype.comp
    ((unstableCocycleLinearEquiv hθ hΦ hC_rv hadm n ℓ ω).symm.toLinearMap.comp
      ((LinearMap.id - Psh).codRestrict
        (unstableSubspace hadm (ℓ + n) (zActionRestrict hs (n : ℤ) ω))
        (sub_splittingProjLinear_mem_unstable hθ hΦ hμ hC_rv hadm
          (ℓ + n) (zActionRestrict hs (n : ℤ) ω))))

/-- Image values `splittingBackLinear ... n ℓ ω v` lie in `unstableSubspace hadm ℓ ω`. -/
theorem splittingBackLinear_mem_unstable (n ℓ : ℕ) (ω : ↥s) (v : X) :
    splittingBackLinear hθ hΦ hμ hC_rv hadm n ℓ ω v ∈ unstableSubspace hadm ℓ ω :=
  (((unstableCocycleLinearEquiv hθ hΦ hC_rv hadm n ℓ ω).symm _)).2

/-- Right-inverse identity `Φ(n, ℓ, ω) (splittingBackLinear ... n ℓ ω v) = Q_{Θ^n(ℓ, ω)} v`. -/
@[simp] theorem apply_splittingBackLinear (n ℓ : ℕ) (ω : ↥s) (v : X) :
    Φ n ℓ ω.1 (splittingBackLinear hθ hΦ hμ hC_rv hadm n ℓ ω v) =
      v - splittingProjLinear hθ hΦ hμ hC_rv hadm (ℓ + n) (zActionRestrict hs (n : ℤ) ω) v := by
  let e := unstableCocycleLinearEquiv hθ hΦ hC_rv hadm n ℓ ω
  set qv : unstableSubspace hadm (ℓ + n) (zActionRestrict hs (n : ℤ) ω) :=
    ⟨v - splittingProjLinear hθ hΦ hμ hC_rv hadm (ℓ + n) (zActionRestrict hs (n : ℤ) ω) v,
      sub_splittingProjLinear_mem_unstable hθ hΦ hμ hC_rv hadm
        (ℓ + n) (zActionRestrict hs (n : ℤ) ω) v⟩
  change (e (e.symm qv) : X) = qv.1; rw [e.apply_symm_apply]

/-- Unique characterization: `z = Φ(-n, ℓ+n, θ^n ω) Q_{Θ^n(ℓ, ω)} v` iff `z ∈ Z_{(ℓ, ω)}` and
`Φ(n, ℓ, ω) z = v - P_{Θ^n(ℓ, ω)} v`. -/
theorem eq_splittingBackLinear_iff (n ℓ : ℕ) (ω : ↥s) {v z : X} :
    z = splittingBackLinear hθ hΦ hμ hC_rv hadm n ℓ ω v ↔
      z ∈ unstableSubspace hadm ℓ ω ∧
        Φ n ℓ ω.1 z =
          v - splittingProjLinear hθ hΦ hμ hC_rv hadm (ℓ + n) (zActionRestrict hs (n : ℤ) ω) v := by
  let b := splittingBackLinear hθ hΦ hμ hC_rv hadm n ℓ ω v
  refine ⟨fun h ↦ h ▸ ⟨splittingBackLinear_mem_unstable hθ hΦ hμ hC_rv hadm n ℓ ω v,
    apply_splittingBackLinear hθ hΦ hμ hC_rv hadm n ℓ ω v⟩, fun ⟨hz, hΦz⟩ ↦ ?_⟩
  have hmem := (unstableSubspace hadm ℓ ω).sub_mem hz
    (splittingBackLinear_mem_unstable hθ hΦ hμ hC_rv hadm n ℓ ω v)
  have hzero : Φ n ℓ ω.1 (z - b) = 0 := by rw [map_sub, hΦz, apply_splittingBackLinear, sub_self]
  exact sub_eq_zero.mp (unstable_inj_iter hθ hΦ hC_rv hadm n ℓ ω hmem hzero)

/-- Zero-step evaluation `splittingBackLinear ... 0 ℓ ω v = v - P_{(ℓ, ω)} v`. -/
theorem splittingBackLinear_zero (ℓ : ℕ) (ω : ↥s) (v : X) :
    splittingBackLinear hθ hΦ hμ hC_rv hadm 0 ℓ ω v =
      v - splittingProjLinear hθ hΦ hμ hC_rv hadm ℓ ω v :=
  ((eq_splittingBackLinear_iff hθ hΦ hμ hC_rv hadm 0 ℓ ω).mpr
    ⟨sub_splittingProjLinear_mem_unstable hθ hΦ hμ hC_rv hadm ℓ ω v,
      by simp [hΦ.zero_apply, zActionRestrict_zero hθ]⟩).symm

/-- Left-inverse identity for `z ∈ unstableSubspace hadm ℓ ω`. -/
theorem splittingBackLinear_of_mem_unstable (n ℓ : ℕ) (ω : ↥s) {z : X}
    (hz : z ∈ unstableSubspace hadm ℓ ω) :
    splittingBackLinear hθ hΦ hμ hC_rv hadm n ℓ ω (Φ n ℓ ω.1 z) = z := by
  have hw : Φ n ℓ ω.1 z ∈ unstableSubspace hadm (ℓ + n) (zActionRestrict hs (n : ℤ) ω) :=
    (unstableSubspace_map_iter hθ hΦ hadm n ℓ ω) ▸ Submodule.mem_map_of_mem hz
  exact ((eq_splittingBackLinear_iff hθ hΦ hμ hC_rv hadm n ℓ ω).mpr
    ⟨hz, by rw [(splittingProjLinear_eq_zero_iff hθ hΦ hμ hC_rv hadm
      (ℓ + n) (zActionRestrict hs (n : ℤ) ω) _).mpr hw, sub_zero]⟩).symm

/-- Strong measurability of `ω ↦ Φ(-n, ℓ+n, θ^n ω) Q_{Θ^n(ℓ, ω)} v` on `s` for each `n, ℓ : ℕ`. -/
theorem stronglyMeasurable_splittingBack_omega (n ℓ : ℕ) (v : X) :
    StronglyMeasurable (fun ω : ↥s ↦ splittingBackLinear hθ hΦ hμ hC_rv hadm n ℓ ω v) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have heq : (fun ω : ↥s ↦ splittingBackLinear hθ hΦ hμ hC_rv hadm 0 ℓ ω v) =
        fun ω ↦ v - splittingProjLinear hθ hΦ hμ hC_rv hadm ℓ ω v :=
      funext fun ω ↦ splittingBackLinear_zero hθ hΦ hμ hC_rv hadm ℓ ω v
    rw [heq]; exact stronglyMeasurable_const.sub
      (stronglyMeasurable_splittingProj_omega hθ hΦ hμ hC_rv hadm ℓ v)
  · have hm : 1 ≤ ℓ + n := by omega
    let sh := zActionRestrict hs (-(ℓ : ℤ))
    let xBar := admissSolutionOp hadm (testPosInput hθ hs μ_rate N (ℓ + n) hm v)
    have heq : (fun ω : ↥s ↦ splittingBackLinear hθ hΦ hμ hC_rv hadm n ℓ ω v) =
        fun ω ↦ (-(scalePos hs N (ℓ + n) v (sh ω))⁻¹) • xBar 0 (sh ω) ℓ := funext fun ω ↦ by
      obtain ⟨hu, hz, hsub, hz_eq⟩ := testPosInput_decomp hθ hΦ hμ hadm ℓ n hm v ω
      have hproj : splittingProjLinear hθ hΦ hμ hC_rv hadm (ℓ + n) (zActionRestrict hs (n : ℤ) ω)
          v = (scalePos hs N (ℓ + n) v (sh ω))⁻¹ • xBar 0 (sh ω) (ℓ + n) :=
        (splittingProjLinear_eq_iff hθ hΦ hμ hC_rv hadm
          (ℓ + n) (zActionRestrict hs (n : ℤ) ω)).mpr
          ⟨hu, hsub ▸ (unstableSubspace_map_iter hθ hΦ hadm n ℓ ω) ▸ Submodule.mem_map_of_mem hz⟩
      rw [← hz_eq (Nat.pos_of_ne_zero hn)]
      exact ((eq_splittingBackLinear_iff hθ hΦ hμ hC_rv hadm n ℓ ω).mpr
        ⟨hz, by rw [hproj]; exact hsub.symm⟩).symm
    rw [heq]; have hm_sh := measurable_zActionRestrict hθ hs (-(ℓ : ℤ))
    exact (((measurable_scalePos hθ hs N (ℓ + n) v).comp hm_sh).inv.neg.stronglyMeasurable).smul
      (stronglyMeasurable_eval xBar hm_sh ℓ)

/-- Joint strong measurability of `(ℓ, ω) ↦ Φ(-n, ℓ+n, θ^n ω) Q_{Θ^n(ℓ, ω)} v` on `ℕ × ↥s`. -/
theorem stronglyMeasurable_splittingBack (n : ℕ) (v : X) :
    StronglyMeasurable
      (fun p : ℕ × ↥s ↦ splittingBackLinear hθ hΦ hμ hC_rv hadm n p.1 p.2 v) :=
  stronglyMeasurable_uncurry_of_countable fun ℓ ↦
    stronglyMeasurable_splittingBack_omega hθ hΦ hμ hC_rv hadm n ℓ v

end SplittingAPI

end WithAdmissible

end Papers.arxiv_2410_13697
