module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ananya Chakraborty, Sahil Gopalkrishna
   Naik, Samrat Sen, Ram Krishna Patra, Pratik Ghosal, Mir Alimuddin, Manik Banik, "Asymptotic
   Birkhoff-Violation in Operational Theories: Thermodynamic Implications and Information
   Processing", arXiv:2406.08803 (v1), https://arxiv.org/abs/2406.08803. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Extreme
public import Papers.arxiv_2406_08803.GPTFramework

import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.MetricSpace.Bounded

/-!
# The Square-Bit Model: State Space, Effect Space, and Fiducial Incompatibility

This module formalizes the square-bit operational theory (`S_□`, `E_□`), its sub-normalized state
polytope, its four extreme states `ω₁, ω₂, ω₃, ω₄`, its six extreme effects `e₀, ..., e₅`, the
resulting general probabilistic theory `squareBitGPT`, and the incompatibility of its two
dichotomic fiducial measurements `M₁₃` and `M₂₄`.

## Main declarations

- `Papers.«arxiv-2406.08803».squareBitState`, `squareBitVertex`, `squareBitMixedState`,
  `squareBitStates`, `squareBitSubnormalizedStates`: state space and sub-normalized state polytope
  of the square-bit in `ℝ³`.
- `Papers.«arxiv-2406.08803».squareBitExtremeEffect`, `squareBitUnitEffect`, `squareBitEffects`,
  `mem_squareBitEffects_iff`: effect polytope `E_□` and its no-restriction characterization.
- `Papers.«arxiv-2406.08803».squareBitGPT`, `squareBitGPT_isNoRestriction`,
  `squareBitGPT_span_states`: the square-bit GPT instance.
- `Papers.«arxiv-2406.08803».squareBitM13`, `squareBitM24`, `squareBit_fiducial_incompatible`:
  incompatibility of the two dichotomic fiducial measurements.

## Source correspondence

- `Manuscript.tex` (`arXiv:2406.08803v1`), Section "Square-bit
  model" (lines 71--78, Figure `fig1`) and Appendix B (lines 1062--1076).
-/

public noncomputable section

namespace Papers.arxiv_2406_08803

/-- Linear functional on `Fin 3 → ℝ` given by Euclidean dot product `ω ↦ v ⬝ᵥ ω`. -/
def dotEffect (v : Fin 3 → ℝ) : Module.Dual ℝ (Fin 3 → ℝ) where
  toFun ω := v ⬝ᵥ ω
  map_add' x y := dotProduct_add v x y
  map_smul' c x := by simp [dotProduct_smul]

@[simp]
lemma dotEffect_apply (v ω : Fin 3 → ℝ) : dotEffect v ω = v ⬝ᵥ ω := by
  rfl

/-- Equivalence between `Module.Dual ℝ (Fin 3 → ℝ)` and `Fin 3 → ℝ` via `dotEffect`. -/
def dualFin3Equiv : (Fin 3 → ℝ) ≃ₗ[ℝ] Module.Dual ℝ (Fin 3 → ℝ) where
  toFun := dotEffect
  map_add' u v := by
    apply LinearMap.ext; intro ω
    simp [add_dotProduct]
  map_smul' c u := by
    apply LinearMap.ext; intro ω
    simp [smul_dotProduct]
  invFun φ := fun i ↦ φ (Pi.single i 1)
  left_inv v := by
    ext i
    fin_cases i <;> simp [dotEffect, dotProduct, Fin.sum_univ_three]
  right_inv φ := by
    apply LinearMap.ext; intro ω
    have hω : ω = ω 0 • Pi.single 0 1 + ω 1 • Pi.single 1 1 + ω 2 • Pi.single 2 1 := by
      ext i; fin_cases i <;> simp
    conv_rhs => rw [hω]
    simp [dotEffect, dotProduct, Fin.sum_univ_three, mul_comm]

@[simp]
lemma dualFin3Equiv_apply (v : Fin 3 → ℝ) : dualFin3Equiv v = dotEffect v := by
  rfl

@[simp]
lemma dualFin3Equiv_symm_apply (φ : Module.Dual ℝ (Fin 3 → ℝ)) (i : Fin 3) :
    dualFin3Equiv.symm φ i = φ (Pi.single i 1) := by
  rfl

/-- Parameterized square-bit state `ω(p, q) = (2p - 1, 2q - 1, 1)` in `ℝ³`. -/
def squareBitState (p q : ℝ) : Fin 3 → ℝ :=
  ![2 * p - 1, 2 * q - 1, 1]

@[simp]
lemma squareBitState_zero (p q : ℝ) : squareBitState p q 0 = 2 * p - 1 := by
  rfl

@[simp]
lemma squareBitState_one (p q : ℝ) : squareBitState p q 1 = 2 * q - 1 := by
  rfl

@[simp]
lemma squareBitState_two (p q : ℝ) : squareBitState p q 2 = 1 := by
  rfl

/-- The four extreme states `ω₁, ω₂, ω₃, ω₄` of the square-bit state space (0-indexed). -/
def squareBitVertex : Fin 4 → (Fin 3 → ℝ)
  | 0 => ![1, 1, 1]
  | 1 => ![1, -1, 1]
  | 2 => ![-1, -1, 1]
  | 3 => ![-1, 1, 1]

@[simp]
lemma squareBitVertex_zero : squareBitVertex 0 = ![1, 1, 1] := by rfl

@[simp]
lemma squareBitVertex_one : squareBitVertex 1 = ![1, -1, 1] := by rfl

@[simp]
lemma squareBitVertex_two : squareBitVertex 2 = ![-1, -1, 1] := by rfl

@[simp]
lemma squareBitVertex_three : squareBitVertex 3 = ![-1, 1, 1] := by rfl

@[simp]
lemma squareBitVertex_coord_two (i : Fin 4) : squareBitVertex i 2 = 1 := by
  fin_cases i <;> rfl

/-- The completely mixed state `ωₘ = (0, 0, 1)` of the square-bit model. -/
def squareBitMixedState : Fin 3 → ℝ :=
  ![0, 0, 1]

@[simp]
lemma squareBitMixedState_zero : squareBitMixedState 0 = 0 := by rfl

@[simp]
lemma squareBitMixedState_one : squareBitMixedState 1 = 0 := by rfl

@[simp]
lemma squareBitMixedState_two : squareBitMixedState 2 = 1 := by rfl

/-- The completely mixed state equals the uniform average of the four extreme states. -/
theorem squareBitMixedState_eq_avg :
    squareBitMixedState = (1 / 4 : ℝ) • ∑ i : Fin 4, squareBitVertex i := by
  ext j
  fin_cases j
  · simp [Fin.sum_univ_four]
  · simp [Fin.sum_univ_four]
  · simp [Fin.sum_univ_four]; norm_num

/-- Normalized state space `S_□ = conv {ω₁, ω₂, ω₃, ω₄}` of the square-bit model. -/
def squareBitStates : Set (Fin 3 → ℝ) :=
  convexHull ℝ (Set.range squareBitVertex)

/-- Unfolding equation for `squareBitStates`. -/
theorem squareBitStates_def : squareBitStates = convexHull ℝ (Set.range squareBitVertex) := by
  rfl

/-- Coordinate characterization of `S_□`: `ω ∈ S_□` iff `ω₀, ω₁ ∈ [-1, 1]` and `ω₂ = 1`. -/
theorem mem_squareBitStates_iff {ω : Fin 3 → ℝ} :
    ω ∈ squareBitStates ↔
      ω 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ ω 1 ∈ Set.Icc (-1 : ℝ) 1 ∧ ω 2 = 1 := by
  constructor
  · intro hω
    let B : Set (Fin 3 → ℝ) :=
      {v | v 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ v 1 ∈ Set.Icc (-1 : ℝ) 1 ∧ v 2 = 1}
    have hconv : Convex ℝ B := by
      intro x hx y hy a b ha hb hab
      refine ⟨⟨by dsimp; nlinarith [hx.1.1, hy.1.1], by dsimp; nlinarith [hx.1.2, hy.1.2]⟩,
        ⟨by dsimp; nlinarith [hx.2.1.1, hy.2.1.1], by dsimp; nlinarith [hx.2.1.2, hy.2.1.2]⟩, ?_⟩
      change a * x 2 + b * y 2 = 1
      rw [hx.2.2, hy.2.2]; linarith
    have hsub : Set.range squareBitVertex ⊆ B := by
      rintro _ ⟨i, rfl⟩
      fin_cases i <;> simp [B]
    exact convexHull_min hsub hconv hω
  · rintro ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩, hz⟩
    let p := (1 + ω 0) / 2
    let q := (1 + ω 1) / 2
    have hp0 : 0 ≤ p := by dsimp [p]; linarith
    have hp1 : 0 ≤ 1 - p := by dsimp [p]; linarith
    have hq0 : 0 ≤ q := by dsimp [q]; linarith
    have hq1 : 0 ≤ 1 - q := by dsimp [q]; linarith
    let w : Fin 4 → ℝ := fun
      | 0 => p * q
      | 1 => p * (1 - q)
      | 2 => (1 - p) * (1 - q)
      | 3 => (1 - p) * q
    have hw_sum : ∑ i : Fin 4, w i = 1 := by
      rw [Fin.sum_univ_four]; dsimp [w]; ring
    rw [squareBitStates_def, convexHull_eq]
    refine ⟨Fin 4, Finset.univ, w, squareBitVertex, ?_, hw_sum, fun i _ ↦ ⟨i, rfl⟩, ?_⟩
    · intro i _
      fin_cases i <;> dsimp [w] <;> positivity
    · rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum]
      ext j
      fin_cases j
      · simp [w, p, Fin.sum_univ_four]; ring
      · simp [w, q, Fin.sum_univ_four]; ring
      · simp [w, hz, Fin.sum_univ_four]; ring

/-- Probability-parameter characterization of `S_□`: `ω ∈ S_□` iff `ω = squareBitState p q` for
some `p, q ∈ [0, 1]`. -/
theorem mem_squareBitStates_iff_exists_prob {ω : Fin 3 → ℝ} :
    ω ∈ squareBitStates ↔
      ∃ p ∈ Set.Icc (0 : ℝ) 1, ∃ q ∈ Set.Icc (0 : ℝ) 1, ω = squareBitState p q := by
  rw [mem_squareBitStates_iff]
  constructor
  · rintro ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩, hz⟩
    refine ⟨(1 + ω 0) / 2, ⟨by linarith, by linarith⟩,
      (1 + ω 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    ext j
    fin_cases j <;> simp [hz] <;> ring
  · rintro ⟨p, ⟨hp0, hp1⟩, q, ⟨hq0, hq1⟩, rfl⟩
    exact ⟨⟨by simp; linarith, by simp; linarith⟩,
      ⟨by simp; linarith, by simp; linarith⟩, by simp⟩

lemma squareBitState_mem_states {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) : squareBitState p q ∈ squareBitStates :=
  mem_squareBitStates_iff_exists_prob.mpr ⟨p, hp, q, hq, rfl⟩

lemma squareBitVertex_mem_states (i : Fin 4) : squareBitVertex i ∈ squareBitStates :=
  subset_convexHull ℝ _ ⟨i, rfl⟩

lemma squareBitMixedState_mem_states : squareBitMixedState ∈ squareBitStates := by
  rw [mem_squareBitStates_iff]
  simp

/-- Sub-normalized square-bit state polytope `S_□^SN = conv {0, ω₁, ω₂, ω₃, ω₄}` (Appendix B). -/
def squareBitSubnormalizedStates : Set (Fin 3 → ℝ) :=
  convexHull ℝ (insert (0 : Fin 3 → ℝ) (Set.range squareBitVertex))

/-- Coordinate characterization of sub-normalized square-bit states. -/
theorem mem_squareBitSubnormalizedStates_iff {ω : Fin 3 → ℝ} :
    ω ∈ squareBitSubnormalizedStates ↔
      0 ≤ ω 2 ∧ ω 2 ≤ 1 ∧ |ω 0| ≤ ω 2 ∧ |ω 1| ≤ ω 2 := by
  constructor
  · intro hω
    let B : Set (Fin 3 → ℝ) := {v | 0 ≤ v 2 ∧ v 2 ≤ 1 ∧ |v 0| ≤ v 2 ∧ |v 1| ≤ v 2}
    have hconv : Convex ℝ B := by
      intro x hx y hy a b ha hb hab
      refine ⟨by dsimp; nlinarith [hx.1, hy.1], by dsimp; nlinarith [hx.2.1, hy.2.1], ?_, ?_⟩
      · dsimp
        rw [abs_le]
        have hx' := abs_le.mp hx.2.2.1
        have hy' := abs_le.mp hy.2.2.1
        exact ⟨by nlinarith, by nlinarith⟩
      · dsimp
        rw [abs_le]
        have hx' := abs_le.mp hx.2.2.2
        have hy' := abs_le.mp hy.2.2.2
        exact ⟨by nlinarith, by nlinarith⟩
    have hsub : insert (0 : Fin 3 → ℝ) (Set.range squareBitVertex) ⊆ B := by
      rintro v (rfl | ⟨i, rfl⟩)
      · simp [B]
      · fin_cases i <;> simp [B]
    exact convexHull_min hsub hconv hω
  · rintro ⟨hz0, hz1, hx, hy⟩
    by_cases h0 : ω 2 = 0
    · have hx0 : ω 0 = 0 := abs_nonpos_iff.mp (h0 ▸ hx)
      have hy0 : ω 1 = 0 := abs_nonpos_iff.mp (h0 ▸ hy)
      have hω0 : ω = 0 := by ext j; fin_cases j <;> simp [hx0, hy0, h0]
      rw [hω0]
      exact subset_convexHull ℝ _ (Or.inl rfl)
    · have hzpos : 0 < ω 2 := lt_of_le_of_ne hz0 (Ne.symm h0)
      let σ : Fin 3 → ℝ := (ω 2)⁻¹ • ω
      have hσ : σ ∈ squareBitStates := by
        rw [mem_squareBitStates_iff]
        have hx' := abs_le.mp hx
        have hy' := abs_le.mp hy
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
        · simp only [σ, Pi.smul_apply, smul_eq_mul]
          rw [inv_mul_eq_div, le_div_iff₀ hzpos]; linarith
        · simp only [σ, Pi.smul_apply, smul_eq_mul]
          rw [inv_mul_eq_div, div_le_iff₀ hzpos]; linarith
        · simp only [σ, Pi.smul_apply, smul_eq_mul]
          rw [inv_mul_eq_div, le_div_iff₀ hzpos]; linarith
        · simp only [σ, Pi.smul_apply, smul_eq_mul]
          rw [inv_mul_eq_div, div_le_iff₀ hzpos]; linarith
        · simp [σ, ne_of_gt hzpos]
      have hσ_sub : σ ∈ squareBitSubnormalizedStates :=
        convexHull_mono (Set.subset_insert _ _) hσ
      have h0_sub : (0 : Fin 3 → ℝ) ∈ squareBitSubnormalizedStates :=
        subset_convexHull ℝ _ (Or.inl rfl)
      have hconv : ω 2 • σ + (1 - ω 2) • (0 : Fin 3 → ℝ) ∈ squareBitSubnormalizedStates :=
        (convex_convexHull ℝ _) hσ_sub h0_sub hz0 (by linarith) (by ring)
      have heq : ω 2 • σ + (1 - ω 2) • (0 : Fin 3 → ℝ) = ω := by
        ext j; simp [σ, ne_of_gt hzpos]
      rwa [heq] at hconv

/-- The extreme points of `S_□` are precisely the four vertices `ω₁, ω₂, ω₃, ω₄`. -/
theorem squareBitStates_extremePoints :
    squareBitStates.extremePoints ℝ = Set.range squareBitVertex := by
  apply Set.Subset.antisymm
  · exact extremePoints_convexHull_subset
  · rintro _ ⟨i, rfl⟩
    rw [mem_extremePoints_iff_left]
    refine ⟨squareBitVertex_mem_states i, fun u hu v hv hseg ↦ ?_⟩
    rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
    have hu' := mem_squareBitStates_iff.mp hu
    have hv' := mem_squareBitStates_iff.mp hv
    have h0 := congrFun hcomb 0
    have h1 := congrFun hcomb 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0 h1
    ext j
    fin_cases i <;> fin_cases j <;> dsimp at h0 h1 ⊢
    all_goals first
      | exact hu'.2.2
      | (simp only [squareBitVertex_zero, squareBitVertex_one, squareBitVertex_two,
          squareBitVertex_three, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 ⊢;
         nlinarith [hu'.1.1, hu'.1.2, hv'.1.1, hv'.1.2, hu'.2.1.1, hu'.2.1.2, hv'.2.1.1,
           hv'.2.1.2])

/-- The six extreme effects `e₀, e₁, e₂, e₃, e₄, e₅ = u` of the square-bit model. -/
def squareBitExtremeEffect : Fin 6 → Module.Dual ℝ (Fin 3 → ℝ)
  | 0 => dotEffect ![0, 0, 0]
  | 1 => dotEffect ![0, 1 / 2, 1 / 2]
  | 2 => dotEffect ![1 / 2, 0, 1 / 2]
  | 3 => dotEffect ![0, -(1 / 2), 1 / 2]
  | 4 => dotEffect ![-(1 / 2), 0, 1 / 2]
  | 5 => dotEffect ![0, 0, 1]

@[simp]
lemma squareBitExtremeEffect_zero_apply (ω : Fin 3 → ℝ) :
    squareBitExtremeEffect 0 ω = 0 := by
  simp [squareBitExtremeEffect, dotEffect, dotProduct, Fin.sum_univ_three]

@[simp]
lemma squareBitExtremeEffect_one_apply (ω : Fin 3 → ℝ) :
    squareBitExtremeEffect 1 ω = (1 / 2) * ω 1 + (1 / 2) * ω 2 := by
  simp [squareBitExtremeEffect, dotEffect, dotProduct, Fin.sum_univ_three]

@[simp]
lemma squareBitExtremeEffect_two_apply (ω : Fin 3 → ℝ) :
    squareBitExtremeEffect 2 ω = (1 / 2) * ω 0 + (1 / 2) * ω 2 := by
  simp [squareBitExtremeEffect, dotEffect, dotProduct, Fin.sum_univ_three]

@[simp]
lemma squareBitExtremeEffect_three_apply (ω : Fin 3 → ℝ) :
    squareBitExtremeEffect 3 ω = -(1 / 2) * ω 1 + (1 / 2) * ω 2 := by
  simp [squareBitExtremeEffect, dotEffect, dotProduct, Fin.sum_univ_three]

@[simp]
lemma squareBitExtremeEffect_four_apply (ω : Fin 3 → ℝ) :
    squareBitExtremeEffect 4 ω = -(1 / 2) * ω 0 + (1 / 2) * ω 2 := by
  simp [squareBitExtremeEffect, dotEffect, dotProduct, Fin.sum_univ_three]

@[simp]
lemma squareBitExtremeEffect_five_apply (ω : Fin 3 → ℝ) :
    squareBitExtremeEffect 5 ω = ω 2 := by
  simp [squareBitExtremeEffect, dotEffect, dotProduct, Fin.sum_univ_three]

/-- Unit effect `u = e₅ = (0, 0, 1)` of the square-bit model. -/
def squareBitUnitEffect : Module.Dual ℝ (Fin 3 → ℝ) :=
  dotEffect ![0, 0, 1]

@[simp]
lemma squareBitUnitEffect_apply (ω : Fin 3 → ℝ) : squareBitUnitEffect ω = ω 2 := by
  simp [squareBitUnitEffect, dotEffect, dotProduct, Fin.sum_univ_three]

/-- Effect space `E_□ = conv {e₀, e₁, e₂, e₃, e₄, e₅}` of the square-bit model. -/
def squareBitEffects : Set (Module.Dual ℝ (Fin 3 → ℝ)) :=
  convexHull ℝ (Set.range squareBitExtremeEffect)

lemma dotEffect_vertex_zero (v : Fin 3 → ℝ) :
    dotEffect v (squareBitVertex 0) = v 0 + v 1 + v 2 := by
  simp [dotEffect, dotProduct, Fin.sum_univ_three]

lemma dotEffect_vertex_one (v : Fin 3 → ℝ) :
    dotEffect v (squareBitVertex 1) = v 0 - v 1 + v 2 := by
  simp [dotEffect, dotProduct, Fin.sum_univ_three]; ring

lemma dotEffect_vertex_two (v : Fin 3 → ℝ) :
    dotEffect v (squareBitVertex 2) = -v 0 - v 1 + v 2 := by
  simp [dotEffect, dotProduct, Fin.sum_univ_three]; ring

lemma dotEffect_vertex_three (v : Fin 3 → ℝ) :
    dotEffect v (squareBitVertex 3) = -v 0 + v 1 + v 2 := by
  simp [dotEffect, dotProduct, Fin.sum_univ_three]

/-- Identity of `E_□` with the full no-restriction effect space on `S_□`. -/
theorem mem_squareBitEffects_iff {e : Module.Dual ℝ (Fin 3 → ℝ)} :
    e ∈ squareBitEffects ↔ ∀ ω ∈ squareBitStates, e ω ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · intro he
    have hconv : Convex ℝ {φ : Module.Dual ℝ (Fin 3 → ℝ) |
        ∀ ω ∈ squareBitStates, φ ω ∈ Set.Icc (0 : ℝ) 1} := by
      intro φ₁ hφ₁ φ₂ hφ₂ a b ha hb hab ω hω
      have h1 := hφ₁ ω hω
      have h2 := hφ₂ ω hω
      exact ⟨by dsimp; nlinarith [h1.1, h2.1], by dsimp; nlinarith [h1.2, h2.2]⟩
    have hsub : Set.range squareBitExtremeEffect ⊆
        {φ | ∀ ω ∈ squareBitStates, φ ω ∈ Set.Icc (0 : ℝ) 1} := by
      rintro _ ⟨i, rfl⟩ ω hω
      obtain ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩, hz⟩ := mem_squareBitStates_iff.mp hω
      fin_cases i <;> dsimp
      · simp
      · rw [squareBitExtremeEffect_one_apply, hz]; exact ⟨by linarith, by linarith⟩
      · rw [squareBitExtremeEffect_two_apply, hz]; exact ⟨by linarith, by linarith⟩
      · rw [squareBitExtremeEffect_three_apply, hz]; exact ⟨by linarith, by linarith⟩
      · rw [squareBitExtremeEffect_four_apply, hz]; exact ⟨by linarith, by linarith⟩
      · rw [squareBitExtremeEffect_five_apply, hz]; exact ⟨zero_le_one, le_rfl⟩
    exact convexHull_min hsub hconv he
  · intro hall
    let v := dualFin3Equiv.symm e
    have he_eq : e = dotEffect v := (dualFin3Equiv.apply_symm_apply e).symm
    have hv : ∀ i : Fin 4, (dotEffect v) (squareBitVertex i) ∈ Set.Icc (0 : ℝ) 1 := by
      intro i; rw [← he_eq]; exact hall _ (squareBitVertex_mem_states i)
    have h0 := hv 0; rw [dotEffect_vertex_zero] at h0
    have h1 := hv 1; rw [dotEffect_vertex_one] at h1
    have h2 := hv 2; rw [dotEffect_vertex_two] at h2
    have h3 := hv 3; rw [dotEffect_vertex_three] at h3
    have hsum_lo : |v 0| + |v 1| ≤ v 2 := by
      rcases le_total 0 (v 0) with ha | ha <;> rcases le_total 0 (v 1) with hb | hb
      · rw [abs_of_nonneg ha, abs_of_nonneg hb]; linarith [h2.1]
      · rw [abs_of_nonneg ha, abs_of_nonpos hb]; linarith [h3.1]
      · rw [abs_of_nonpos ha, abs_of_nonneg hb]; linarith [h1.1]
      · rw [abs_of_nonpos ha, abs_of_nonpos hb]; linarith [h0.1]
    have hsum_hi : v 2 + |v 0| + |v 1| ≤ 1 := by
      rcases le_total 0 (v 0) with ha | ha <;> rcases le_total 0 (v 1) with hb | hb
      · rw [abs_of_nonneg ha, abs_of_nonneg hb]; linarith [h0.2]
      · rw [abs_of_nonneg ha, abs_of_nonpos hb]; linarith [h1.2]
      · rw [abs_of_nonpos ha, abs_of_nonneg hb]; linarith [h3.2]
      · rw [abs_of_nonpos ha, abs_of_nonpos hb]; linarith [h2.2]
    let w : Fin 6 → ℝ := fun
      | 0 => 1 - v 2 - |v 0| - |v 1|
      | 1 => 2 * max (v 1) 0
      | 2 => 2 * max (v 0) 0
      | 3 => 2 * max (-v 1) 0
      | 4 => 2 * max (-v 0) 0
      | 5 => v 2 - |v 0| - |v 1|
    have hw_nn : ∀ i : Fin 6, 0 ≤ w i := by
      intro i
      fin_cases i <;> dsimp [w] <;> first | positivity | linarith
    have ha_add : max (v 0) 0 + max (-v 0) 0 = |v 0| := by
      rcases le_total 0 (v 0) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
      · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
    have hb_add : max (v 1) 0 + max (-v 1) 0 = |v 1| := by
      rcases le_total 0 (v 1) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
      · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
    have ha_sub : max (v 0) 0 - max (-v 0) 0 = v 0 := by
      rcases le_total 0 (v 0) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    have hb_sub : max (v 1) 0 - max (-v 1) 0 = v 1 := by
      rcases le_total 0 (v 1) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    have hw_sum : ∑ i : Fin 6, w i = 1 := by
      rw [Fin.sum_univ_six]
      dsimp [w]
      linarith
    rw [squareBitEffects, convexHull_eq]
    refine ⟨Fin 6, Finset.univ, w, squareBitExtremeEffect,
      fun i _ ↦ hw_nn i, hw_sum, fun i _ ↦ ⟨i, rfl⟩, ?_⟩
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum, he_eq]
    apply LinearMap.ext; intro ω
    have hsum_app : (∑ i : Fin 6, w i • squareBitExtremeEffect i) ω =
        ∑ i : Fin 6, w i * squareBitExtremeEffect i ω := by simp
    rw [hsum_app, Fin.sum_univ_six]
    simp only [w, squareBitExtremeEffect_zero_apply, squareBitExtremeEffect_one_apply,
      squareBitExtremeEffect_two_apply, squareBitExtremeEffect_three_apply,
      squareBitExtremeEffect_four_apply, squareBitExtremeEffect_five_apply,
      dotEffect_apply, dotProduct, Fin.sum_univ_three]
    linear_combination ω 0 * ha_sub + ω 1 * hb_sub + ω 2 * ha_add + ω 2 * hb_add

/-- Every effect `e = dotEffect v ∈ E_□` satisfies the `ℓ¹` bound `|v 0| + |v 1| ≤ 1 / 2`. -/
lemma dotEffect_l1_le_half_of_mem_squareBitEffects {v : Fin 3 → ℝ}
    (hv : dotEffect v ∈ squareBitEffects) : |v 0| + |v 1| ≤ 1 / 2 := by
  have hall := mem_squareBitEffects_iff.mp hv
  have h0 := hall _ (squareBitVertex_mem_states 0); rw [dotEffect_vertex_zero] at h0
  have h1 := hall _ (squareBitVertex_mem_states 1); rw [dotEffect_vertex_one] at h1
  have h2 := hall _ (squareBitVertex_mem_states 2); rw [dotEffect_vertex_two] at h2
  have h3 := hall _ (squareBitVertex_mem_states 3); rw [dotEffect_vertex_three] at h3
  rcases le_total 0 (v 0) with ha | ha <;> rcases le_total 0 (v 1) with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb]; linarith [h0.2, h2.1]
  · rw [abs_of_nonneg ha, abs_of_nonpos hb]; linarith [h1.2, h3.1]
  · rw [abs_of_nonpos ha, abs_of_nonneg hb]; linarith [h3.2, h1.1]
  · rw [abs_of_nonpos ha, abs_of_nonpos hb]; linarith [h2.2, h0.1]

/-- The square-bit GPT `(S_□, E_□, T_□)` embedded in `Fin 3 → ℝ`. -/
def squareBitGPT : GPT (Fin 3 → ℝ) where
  states := squareBitStates
  convex_states := convex_convexHull ℝ _
  compact_states := (Set.finite_range squareBitVertex).isCompact_convexHull (𝕜 := ℝ)
  nonempty_states := ⟨squareBitMixedState, squareBitMixedState_mem_states⟩
  unitEffect := squareBitUnitEffect
  unitEffect_eq_one ω hω := by
    rw [squareBitUnitEffect_apply]
    exact (mem_squareBitStates_iff.mp hω).2.2
  effects := squareBitEffects
  convex_effects := convex_convexHull ℝ _
  zero_mem_effects := by
    have h0 : (0 : Module.Dual ℝ (Fin 3 → ℝ)) = squareBitExtremeEffect 0 := by
      apply LinearMap.ext; intro ω
      simp [squareBitExtremeEffect, dotEffect, dotProduct, Fin.sum_univ_three]
    rw [h0]
    exact subset_convexHull ℝ _ ⟨0, rfl⟩
  unitEffect_mem_effects := subset_convexHull ℝ _ ⟨5, rfl⟩
  effect_mem_Icc e he := mem_squareBitEffects_iff.mp he
  sub_mem_effects e he := by
    rw [mem_squareBitEffects_iff]
    intro ω hω
    have h := mem_squareBitEffects_iff.mp he ω hω
    have hu : squareBitUnitEffect ω = 1 := by
      rw [squareBitUnitEffect_apply]
      exact (mem_squareBitStates_iff.mp hω).2.2
    change squareBitUnitEffect ω - e ω ∈ Set.Icc (0 : ℝ) 1
    rw [hu]
    exact ⟨by linarith [h.2], by linarith [h.1]⟩

@[simp]
lemma squareBitGPT_states : squareBitGPT.states = squareBitStates := by rfl

@[simp]
lemma squareBitGPT_effects : squareBitGPT.effects = squareBitEffects := by rfl

@[simp]
lemma squareBitGPT_unitEffect : squareBitGPT.unitEffect = squareBitUnitEffect := by rfl

/-- The square-bit GPT satisfies the no-restriction hypothesis. -/
theorem squareBitGPT_isNoRestriction : squareBitGPT.IsNoRestriction := by
  rw [GPT.isNoRestriction_iff]
  intro e
  exact mem_squareBitEffects_iff

/-- The square-bit normalized state space spans `Fin 3 → ℝ`. -/
theorem squareBitGPT_span_states : Submodule.span ℝ squareBitGPT.states = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hmem : ∀ i : Fin 4, squareBitVertex i ∈ Submodule.span ℝ squareBitGPT.states :=
    fun i ↦ Submodule.subset_span (squareBitVertex_mem_states i)
  have hv : v = (v 0 / 2) • (squareBitVertex 0 - squareBitVertex 3) +
      (v 1 / 2) • (squareBitVertex 0 - squareBitVertex 1) +
      (v 2 / 2) • (squareBitVertex 0 + squareBitVertex 2) := by
    ext j; fin_cases j <;> simp <;> ring
  rw [hv]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (hmem 0) (hmem 3))
  · exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (hmem 0) (hmem 1))
  · exact Submodule.smul_mem _ _ (Submodule.add_mem _ (hmem 0) (hmem 2))

/-- First fiducial dichotomic measurement `M₁₃ = {e₁, e₃}` on the square-bit. -/
def squareBitM13 : Fin 2 → Module.Dual ℝ (Fin 3 → ℝ)
  | 0 => squareBitExtremeEffect 1
  | 1 => squareBitExtremeEffect 3

@[simp]
lemma squareBitM13_zero : squareBitM13 0 = squareBitExtremeEffect 1 := by rfl

@[simp]
lemma squareBitM13_one : squareBitM13 1 = squareBitExtremeEffect 3 := by rfl

/-- Second fiducial dichotomic measurement `M₂₄ = {e₂, e₄}` on the square-bit. -/
def squareBitM24 : Fin 2 → Module.Dual ℝ (Fin 3 → ℝ)
  | 0 => squareBitExtremeEffect 2
  | 1 => squareBitExtremeEffect 4

@[simp]
lemma squareBitM24_zero : squareBitM24 0 = squareBitExtremeEffect 2 := by rfl

@[simp]
lemma squareBitM24_one : squareBitM24 1 = squareBitExtremeEffect 4 := by rfl

/-- Unfolding equation for `squareBitEffects`. -/
theorem squareBitEffects_def :
    squareBitEffects = convexHull ℝ (Set.range squareBitExtremeEffect) := by rfl

lemma squareBitM13_isMeasurement : squareBitGPT.IsMeasurement squareBitM13 := by
  rw [GPT.isMeasurement_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact subset_convexHull ℝ _ ⟨1, rfl⟩
    · exact subset_convexHull ℝ _ ⟨3, rfl⟩
  · apply LinearMap.ext; intro ω
    simp [Fin.sum_univ_two, squareBitM13, squareBitExtremeEffect, dotEffect, dotProduct,
      Fin.sum_univ_three]
    ring

lemma squareBitM24_isMeasurement : squareBitGPT.IsMeasurement squareBitM24 := by
  rw [GPT.isMeasurement_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact subset_convexHull ℝ _ ⟨2, rfl⟩
    · exact subset_convexHull ℝ _ ⟨4, rfl⟩
  · apply LinearMap.ext; intro ω
    simp [Fin.sum_univ_two, squareBitM24, squareBitExtremeEffect, dotEffect, dotProduct,
      Fin.sum_univ_three]
    ring

/-- The two fiducial measurements `M₁₃` and `M₂₄` of the square-bit are incompatible: no
four-outcome joint measurement in `squareBitGPT` has `M₁₃` and `M₂₄` as its marginals. -/
theorem squareBit_fiducial_incompatible :
    ¬ ∃ J : Fin 2 × Fin 2 → Module.Dual ℝ (Fin 3 → ℝ),
      squareBitGPT.IsMeasurement J ∧
      (∀ a : Fin 2, J (a, 0) + J (a, 1) = squareBitM13 a) ∧
      (∀ b : Fin 2, J (0, b) + J (1, b) = squareBitM24 b) := by
  rintro ⟨J, hJ, hmarg1, hmarg2⟩
  rw [GPT.isMeasurement_iff] at hJ
  rcases hJ with ⟨hJ_eff, hJ_sum⟩
  have hnn : ∀ p : Fin 2 × Fin 2, ∀ k : Fin 4, 0 ≤ J p (squareBitVertex k) :=
    fun p k ↦ (squareBitGPT.effect_mem_Icc (J p) (hJ_eff p) _ (squareBitVertex_mem_states k)).1
  have hrel : ∀ φ : Module.Dual ℝ (Fin 3 → ℝ),
      φ (squareBitVertex 0) + φ (squareBitVertex 2) =
      φ (squareBitVertex 1) + φ (squareBitVertex 3) := by
    intro φ
    have hvec : squareBitVertex 0 + squareBitVertex 2 =
        squareBitVertex 1 + squareBitVertex 3 := by
      ext j; fin_cases j <;> simp
    have h := congrArg φ hvec
    rwa [map_add, map_add] at h
  have he1_1 : squareBitM13 0 (squareBitVertex 1) = 0 := by
    simp [squareBitM13, squareBitExtremeEffect, dotEffect, dotProduct, Fin.sum_univ_three]
  have he1_2 : squareBitM13 0 (squareBitVertex 2) = 0 := by
    simp [squareBitM13, squareBitExtremeEffect, dotEffect, dotProduct, Fin.sum_univ_three]
  have he3_0 : squareBitM13 1 (squareBitVertex 0) = 0 := by
    simp [squareBitM13, squareBitExtremeEffect, dotEffect, dotProduct, Fin.sum_univ_three]
  have he3_3 : squareBitM13 1 (squareBitVertex 3) = 0 := by
    simp [squareBitM13, squareBitExtremeEffect, dotEffect, dotProduct, Fin.sum_univ_three]
  have he2_2 : squareBitM24 0 (squareBitVertex 2) = 0 := by
    simp [squareBitM24, squareBitExtremeEffect, dotEffect, dotProduct, Fin.sum_univ_three]
  have he2_3 : squareBitM24 0 (squareBitVertex 3) = 0 := by
    simp [squareBitM24, squareBitExtremeEffect, dotEffect, dotProduct, Fin.sum_univ_three]
  have he4_0 : squareBitM24 1 (squareBitVertex 0) = 0 := by
    simp [squareBitM24, squareBitExtremeEffect, dotEffect, dotProduct, Fin.sum_univ_three]
  have he4_1 : squareBitM24 1 (squareBitVertex 1) = 0 := by
    simp [squareBitM24, squareBitExtremeEffect, dotEffect, dotProduct, Fin.sum_univ_three]
  have hm0_1 := congrArg (fun φ ↦ φ (squareBitVertex 1)) (hmarg1 0)
  have hm0_2 := congrArg (fun φ ↦ φ (squareBitVertex 2)) (hmarg1 0)
  have hm1_0 := congrArg (fun φ ↦ φ (squareBitVertex 0)) (hmarg1 1)
  have hm1_3 := congrArg (fun φ ↦ φ (squareBitVertex 3)) (hmarg1 1)
  have hn0_2 := congrArg (fun φ ↦ φ (squareBitVertex 2)) (hmarg2 0)
  have hn0_3 := congrArg (fun φ ↦ φ (squareBitVertex 3)) (hmarg2 0)
  have hn1_0 := congrArg (fun φ ↦ φ (squareBitVertex 0)) (hmarg2 1)
  have hn1_1 := congrArg (fun φ ↦ φ (squareBitVertex 1)) (hmarg2 1)
  simp only [LinearMap.add_apply, he1_1, he1_2, he3_0, he3_3, he2_2, he2_3, he4_0, he4_1]
    at hm0_1 hm0_2 hm1_0 hm1_3 hn0_2 hn0_3 hn1_0 hn1_1
  have hsum1 : (∑ p : Fin 2 × Fin 2, J p) (squareBitVertex 0) = 1 := by
    rw [hJ_sum]; simp
  have hexp : (∑ p : Fin 2 × Fin 2, J p) (squareBitVertex 0) =
      J (0, 0) (squareBitVertex 0) + J (0, 1) (squareBitVertex 0) +
      J (1, 0) (squareBitVertex 0) + J (1, 1) (squareBitVertex 0) := by
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, add_assoc]
  linarith [hrel (J (0, 0)), hrel (J (0, 1)), hrel (J (1, 0)), hrel (J (1, 1)),
    hnn (0, 0) 0, hnn (0, 0) 1, hnn (0, 0) 2, hnn (0, 0) 3,
    hnn (0, 1) 0, hnn (0, 1) 1, hnn (0, 1) 2, hnn (0, 1) 3,
    hnn (1, 0) 0, hnn (1, 0) 1, hnn (1, 0) 2, hnn (1, 0) 3,
    hnn (1, 1) 0, hnn (1, 1) 1, hnn (1, 1) 2, hnn (1, 1) 3,
    hsum1, hexp]


end Papers.arxiv_2406_08803
