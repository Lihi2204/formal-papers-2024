module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Le Van Hien, Nguyen Viet Quan, "On the
   Coderivative of the Projection Operator onto the Positive Cone in Hilbert spaces",
   arXiv:2407.08007, https://arxiv.org/abs/2407.08007. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.Coderivative
public import PaperLib.Optimization.VariationalAnalysis.MordukhovichSubdiff

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Algebra.Module.PerfectSpace

/-!
# Preliminaries on Gâteaux Differentiability and Coderivatives

Formalizes the Section 2 variational-analysis preliminaries of Le Van Hien and Nguyen Viet Quan,
"On the Coderivative of the Projection Operator onto the Positive Cone in Hilbert spaces"
(`arXiv:2407.08007`):

1. **Gâteaux directional differentiability**: `HasGateauxDirDerivAt`, implication from Fréchet
   differentiability (`hasGateauxDirDerivAt_of_hasFDerivAt`), and non-differentiability via
   non-additivity (`not_differentiableAt_of_hasGateauxDirDerivAt_add_ne`).
2. **Weak-* / Hilbert-weak Mordukhovich coderivative**: `innerMordukhovichCoderivative`, inclusions
   from `VariationalAnalysis.innerRegularCoderivative` and
   `VariationalAnalysis.innerLimitingCoderivative`, and the weak sequential evaluation unpacking
   for single-valued mappings between Hilbert spaces
   (`innerMordukhovichCoderivative_singleton_seq_eval`).
3. **Lipschitz regular-coderivative characterizations**: positive-`ε` neighborhood and punctured
   `limsup` characterizations of `VariationalAnalysis.innerRegularCoderivative` for globally
   Lipschitz single-valued mappings (`mem_innerRegularCoderivative_singleton_iff_forall_pos` and
   `mem_innerRegularCoderivative_singleton_iff_limsup_le_zero`).

## Main declarations

- `Papers.arxiv_2407_08007.HasGateauxDirDerivAt`,
  `Papers.arxiv_2407_08007.hasGateauxDirDerivAt_of_hasFDerivAt`,
  `Papers.arxiv_2407_08007.not_differentiableAt_of_hasGateauxDirDerivAt_add_ne`.
- `Papers.arxiv_2407_08007.innerMordukhovichCoderivative`,
  `Papers.arxiv_2407_08007.innerRegularCoderivative_subset_innerMordukhovichCoderivative`,
  `Papers.arxiv_2407_08007.innerLimitingCoderivative_subset_innerMordukhovichCoderivative`,
  `Papers.arxiv_2407_08007.innerMordukhovichCoderivative_singleton_seq_eval`.
- `Papers.arxiv_2407_08007.mem_innerRegularCoderivative_singleton_iff_forall_pos`,
  `Papers.arxiv_2407_08007.mem_innerRegularCoderivative_singleton_iff_limsup_le_zero`.

## Source correspondence

Anchored to `main.tex` (Section 2, Preliminaries):

- Gâteaux directional differentiability and Fréchet differentiability: `HasGateauxDirDerivAt`,
  `hasGateauxDirDerivAt_def`, `hasGateauxDirDerivAt_iff`, `hasGateauxDirDerivAt_of_hasFDerivAt`,
  `not_differentiableAt_of_hasGateauxDirDerivAt_add_ne`.
- Regular and Mordukhovich coderivatives in Hilbert spaces: `innerMordukhovichCoderivative`,
  `innerMordukhovichCoderivative_def`, `mem_innerMordukhovichCoderivative_iff`,
  `innerRegularCoderivative_subset_innerMordukhovichCoderivative`,
  `innerLimitingCoderivative_subset_innerMordukhovichCoderivative`,
  `innerMordukhovichCoderivative_singleton_seq_eval`.
- Regular coderivative characterization of Lipschitz maps (Lemma 2.3):
  `mem_innerRegularCoderivative_singleton_iff_forall_pos`,
  `mem_innerRegularCoderivative_singleton_iff_limsup_le_zero`.

All results are proved under standard Lean axioms.
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal InnerProductSpace

namespace Papers.arxiv_2407_08007

/-! ### Gâteaux Directional Differentiability -/

section Gateaux

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
  [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]

/-- Gâteaux directional differentiability of `f : H₁ → H₂` at `x` along direction `w` with
directional derivative `d`: `t⁻¹ • (f (x + t • w) - f x) → d` as `t → 0⁺`. -/
def HasGateauxDirDerivAt (f : H₁ → H₂) (x w : H₁) (d : H₂) : Prop :=
  Tendsto (fun t : ℝ ↦ t⁻¹ • (f (x + t • w) - f x)) (𝓝[>] (0 : ℝ)) (𝓝 d)

/-- Definitional unfolding of `HasGateauxDirDerivAt`. -/
theorem hasGateauxDirDerivAt_def (f : H₁ → H₂) (x w : H₁) (d : H₂) :
    HasGateauxDirDerivAt f x w d =
      Tendsto (fun t : ℝ ↦ t⁻¹ • (f (x + t • w) - f x)) (𝓝[>] (0 : ℝ)) (𝓝 d) := rfl

/-- Logical characterization of `HasGateauxDirDerivAt`. -/
@[simp, grind =]
theorem hasGateauxDirDerivAt_iff {f : H₁ → H₂} {x w : H₁} {d : H₂} :
    HasGateauxDirDerivAt f x w d ↔
      Tendsto (fun t : ℝ ↦ t⁻¹ • (f (x + t • w) - f x)) (𝓝[>] (0 : ℝ)) (𝓝 d) := Iff.rfl

/-- If `f` has Fréchet derivative `L` at `x`, then `f` has Gâteaux directional derivative `L w`
at `x` along every direction `w`. -/
theorem hasGateauxDirDerivAt_of_hasFDerivAt {f : H₁ → H₂} {L : H₁ →L[ℝ] H₂} {x w : H₁}
    (hf : HasFDerivAt f L x) : HasGateauxDirDerivAt f x w (L w) := by
  have hcurve : HasDerivAt (fun t : ℝ ↦ x + t • w) w 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x).congr_deriv (one_smul ℝ w)
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (x + t • w)) (L w) 0 :=
    hf.comp_hasDerivAt_of_eq 0 hcurve (by simp)
  simpa [hasGateauxDirDerivAt_iff] using hcomp.tendsto_slope_zero_right

/-- If the Gâteaux directional derivatives of `f` at `x` along `w₁`, `w₂`, and `w₁ + w₂` fail
additivity (`d₁ + d₂ ≠ d₁₂`), then `f` is not Fréchet differentiable at `x`. -/
theorem not_differentiableAt_of_hasGateauxDirDerivAt_add_ne {f : H₁ → H₂} {x w₁ w₂ : H₁}
    {d₁ d₂ d₁₂ : H₂} (h₁ : HasGateauxDirDerivAt f x w₁ d₁)
    (h₂ : HasGateauxDirDerivAt f x w₂ d₂) (h₁₂ : HasGateauxDirDerivAt f x (w₁ + w₂) d₁₂)
    (hne : d₁ + d₂ ≠ d₁₂) : ¬ DifferentiableAt ℝ f x := by
  intro hdiff
  let L : H₁ →L[ℝ] H₂ := fderiv ℝ f x
  have hL : HasFDerivAt f L x := hdiff.hasFDerivAt
  have hd₁ : d₁ = L w₁ :=
    tendsto_nhds_unique (hasGateauxDirDerivAt_iff.1 h₁)
      (hasGateauxDirDerivAt_iff.1 (hasGateauxDirDerivAt_of_hasFDerivAt hL))
  have hd₂ : d₂ = L w₂ :=
    tendsto_nhds_unique (hasGateauxDirDerivAt_iff.1 h₂)
      (hasGateauxDirDerivAt_iff.1 (hasGateauxDirDerivAt_of_hasFDerivAt hL))
  have hd₁₂ : d₁₂ = L (w₁ + w₂) :=
    tendsto_nhds_unique (hasGateauxDirDerivAt_iff.1 h₁₂)
      (hasGateauxDirDerivAt_iff.1 (hasGateauxDirDerivAt_of_hasFDerivAt hL))
  apply hne
  rw [hd₁, hd₂, hd₁₂, map_add]

end Gateaux

/-! ### Weak-* / Hilbert-Weak Mordukhovich Coderivative -/

section InnerMordukhovich

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- The Hilbert-space weak-* Mordukhovich coderivative of `F : H₁ → Set H₂` at `(x, y)`
evaluated at `d : H₂`. -/
def innerMordukhovichCoderivative (F : H₁ → Set H₂) (x : H₁) (y : H₂) (d : H₂) : Set H₁ :=
  {u | (innerSL ℝ u).comp (.fst ℝ H₁ H₂) - (innerSL ℝ d).comp (.snd ℝ H₁ H₂) ∈
    VariationalAnalysis.mordukhovichNormalCone (SetValuedMap.graph F) (x, y)}

/-- Definitional unfolding of `innerMordukhovichCoderivative`. -/
theorem innerMordukhovichCoderivative_def (F : H₁ → Set H₂) (x : H₁) (y : H₂) (d : H₂) :
    innerMordukhovichCoderivative F x y d =
      {u | (innerSL ℝ u).comp (.fst ℝ H₁ H₂) - (innerSL ℝ d).comp (.snd ℝ H₁ H₂) ∈
        VariationalAnalysis.mordukhovichNormalCone (SetValuedMap.graph F) (x, y)} := rfl

/-- Membership characterization for `innerMordukhovichCoderivative`. -/
@[simp, grind =]
theorem mem_innerMordukhovichCoderivative_iff {F : H₁ → Set H₂} {x u : H₁} {y d : H₂} :
    u ∈ innerMordukhovichCoderivative F x y d ↔
      (innerSL ℝ u).comp (.fst ℝ H₁ H₂) - (innerSL ℝ d).comp (.snd ℝ H₁ H₂) ∈
        VariationalAnalysis.mordukhovichNormalCone (SetValuedMap.graph F) (x, y) := Iff.rfl

/-- Every element of `VariationalAnalysis.innerRegularCoderivative` belongs to
`innerMordukhovichCoderivative`. -/
theorem innerRegularCoderivative_subset_innerMordukhovichCoderivative (F : H₁ → Set H₂) (x : H₁)
    (y : H₂) (d : H₂) :
    VariationalAnalysis.innerRegularCoderivative F x y d ⊆
      innerMordukhovichCoderivative F x y d := by
  intro u hu
  rw [VariationalAnalysis.mem_innerRegularCoderivative_iff,
    VariationalAnalysis.mem_regularCoderivative_iff] at hu
  rw [mem_innerMordukhovichCoderivative_iff]
  exact VariationalAnalysis.frechetNormalCone_subset_mordukhovichNormalCone _ _ hu

/-- At any `(x, y)` in the graph of `F`, every element of
`VariationalAnalysis.innerLimitingCoderivative` belongs to `innerMordukhovichCoderivative`. -/
theorem innerLimitingCoderivative_subset_innerMordukhovichCoderivative {F : H₁ → Set H₂}
    {x : H₁} {y : H₂} (hy : y ∈ F x) (d : H₂) :
    VariationalAnalysis.innerLimitingCoderivative F x y d ⊆
      innerMordukhovichCoderivative F x y d := by
  intro u hu
  rw [VariationalAnalysis.mem_innerLimitingCoderivative_iff,
    VariationalAnalysis.mem_limitingCoderivative_iff] at hu
  rw [mem_innerMordukhovichCoderivative_iff]
  have hxy : (x, y) ∈ SetValuedMap.graph F := SetValuedMap.mem_graph_iff.2 hy
  exact VariationalAnalysis.limitingNormalCone_subset_mordukhovichNormalCone hxy hu

private lemma inner_toDual_symm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (ξ : StrongDual ℝ H) (v : H) :
    ⟪(InnerProductSpace.toDual ℝ H).symm ξ, v⟫_ℝ = ξ v := by
  have h1 : InnerProductSpace.toDual ℝ H ((InnerProductSpace.toDual ℝ H).symm ξ) = ξ :=
    (InnerProductSpace.toDual ℝ H).apply_symm_apply ξ
  exact DFunLike.congr_fun h1 v

/-- Weak sequential evaluation unpacking of `innerMordukhovichCoderivative` for a single-valued
mapping between Hilbert spaces. -/
theorem innerMordukhovichCoderivative_singleton_seq_eval [CompleteSpace H₁] [CompleteSpace H₂]
    {f : H₁ → H₂} {x u : H₁} {d : H₂}
    (hu : u ∈ innerMordukhovichCoderivative (fun z ↦ {f z}) x (f x) d) :
    ∃ (xn : ℕ → H₁) (ε : ℕ → ℝ) (un : ℕ → H₁) (dn : ℕ → H₂),
      (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧ Tendsto xn atTop (𝓝 x) ∧
      (∀ v₁ : H₁, Tendsto (fun n ↦ ⟪un n, v₁⟫_ℝ) atTop (𝓝 ⟪u, v₁⟫_ℝ)) ∧
      (∀ v₂ : H₂, Tendsto (fun n ↦ ⟪dn n, v₂⟫_ℝ) atTop (𝓝 ⟪d, v₂⟫_ℝ)) ∧
      ∀ n, ∀ η > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ z, ‖z - xn n‖ < δ → ‖f z - f (xn n)‖ < δ →
        ⟪un n, z - xn n⟫_ℝ - ⟪dn n, f z - f (xn n)⟫_ℝ ≤
          (ε n + η) * max ‖z - xn n‖ ‖f z - f (xn n)‖ := by
  rw [mem_innerMordukhovichCoderivative_iff, VariationalAnalysis.mem_mordukhovichNormalCone_iff]
    at hu
  rcases hu with ⟨_, p, ε, ξ, hε0, hε_lim, hp_mem, hp_lim, hξ_mem, hweak⟩
  let Φ₁ := (InnerProductSpace.toDual ℝ H₁).symm
  let Φ₂ := (InnerProductSpace.toDual ℝ H₂).symm
  let xn : ℕ → H₁ := fun n ↦ (p n).1
  let un : ℕ → H₁ := fun n ↦ Φ₁ ((ξ n).comp (.inl ℝ H₁ H₂))
  let dn : ℕ → H₂ := fun n ↦ Φ₂ (-((ξ n).comp (.inr ℝ H₁ H₂)))
  have hpn_eq : ∀ n, (p n).2 = f (xn n) := fun n ↦ by
    have hmem := SetValuedMap.mem_graph_iff.1 (hp_mem n)
    exact Set.mem_singleton_iff.1 hmem
  have hun_eval : ∀ n (v₁ : H₁), ⟪un n, v₁⟫_ℝ = ξ n (v₁, 0) := fun n v₁ ↦ by
    dsimp [un, Φ₁]
    rw [inner_toDual_symm]
    rfl
  have hdn_eval : ∀ n (v₂ : H₂), ⟪dn n, v₂⟫_ℝ = -ξ n (0, v₂) := fun n v₂ ↦ by
    dsimp [dn, Φ₂]
    rw [inner_toDual_symm]
    rfl
  refine ⟨xn, ε, un, dn, hε0, hε_lim, (continuous_fst.tendsto (x, f x)).comp hp_lim,
    fun v₁ ↦ ?_, fun v₂ ↦ ?_, fun n η hη ↦ ?_⟩
  · let ζ := (innerSL ℝ u).comp (.fst ℝ H₁ H₂) - (innerSL ℝ d).comp (.snd ℝ H₁ H₂)
    have hev : Tendsto (fun n ↦ ξ n (v₁, (0 : H₂))) atTop (𝓝 (ζ (v₁, (0 : H₂)))) :=
      ((WeakDual.eval_continuous (v₁, (0 : H₂))).tendsto _).comp hweak
    have hlim_eq : ζ (v₁, (0 : H₂)) = ⟪u, v₁⟫_ℝ := by
      change ⟪u, v₁⟫_ℝ - ⟪d, (0 : H₂)⟫_ℝ = ⟪u, v₁⟫_ℝ
      rw [inner_zero_right, sub_zero]
    rw [hlim_eq] at hev
    exact hev.congr fun n ↦ (hun_eval n v₁).symm
  · let ζ := (innerSL ℝ u).comp (.fst ℝ H₁ H₂) - (innerSL ℝ d).comp (.snd ℝ H₁ H₂)
    have hev : Tendsto (fun n ↦ -(ξ n ((0 : H₁), v₂))) atTop (𝓝 (-(ζ ((0 : H₁), v₂)))) :=
      (((WeakDual.eval_continuous ((0 : H₁), v₂)).tendsto _).comp hweak).neg
    have hlim_eq : -(ζ ((0 : H₁), v₂)) = ⟪d, v₂⟫_ℝ := by
      change -(⟪u, (0 : H₁)⟫_ℝ - ⟪d, v₂⟫_ℝ) = ⟪d, v₂⟫_ℝ
      rw [inner_zero_right, zero_sub, neg_neg]
    rw [hlim_eq] at hev
    exact hev.congr fun n ↦ (hdn_eval n v₂).symm
  · obtain ⟨_, _, hball⟩ := VariationalAnalysis.mem_epsNormalSet_iff_exists_pos.1 (hξ_mem n)
    obtain ⟨δ, hδ, hδ_ineq⟩ := hball η hη
    refine ⟨δ, hδ, fun z hz₁ hz₂ ↦ ?_⟩
    have hq_mem : (z, f z) ∈ SetValuedMap.graph (fun w ↦ {f w}) :=
      SetValuedMap.mem_graph_iff.2 (Set.mem_singleton _)
    have hp_eq : p n = (xn n, f (xn n)) := Prod.ext rfl (hpn_eq n)
    have hq_norm : ‖(z, f z) - p n‖ = max ‖z - xn n‖ ‖f z - f (xn n)‖ := by
      rw [hp_eq, Prod.norm_def]; rfl
    have hq_lt : ‖(z, f z) - p n‖ < δ := by
      rw [hq_norm]; exact max_lt hz₁ hz₂
    have hineq := hδ_ineq (z, f z) hq_mem hq_lt
    have heval : ξ n ((z, f z) - p n) = ⟪un n, z - xn n⟫_ℝ - ⟪dn n, f z - f (xn n)⟫_ℝ := by
      rw [hp_eq]
      have hsplit : (z, f z) - (xn n, f (xn n)) =
          (z - xn n, (0 : H₂)) + ((0 : H₁), f z - f (xn n)) := by
        ext <;> simp
      rw [hsplit, map_add, hun_eval, hdn_eval, sub_neg_eq_add]
    rw [heval, hq_norm] at hineq
    exact hineq

end InnerMordukhovich

/-! ### Lipschitz Characterizations of the Regular Coderivative -/

section RegularLipschitz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- For a globally Lipschitz mapping `f : H → H`, `z` belongs to the regular coderivative of `f`
at `(xBar, f xBar)` evaluated at `y` iff for every `ε > 0`,
`⟪z, u - xBar⟫_ℝ - ⟪y, f u - f xBar⟫_ℝ ≤ ε * ‖u - xBar‖` holds near `xBar`. -/
theorem mem_innerRegularCoderivative_singleton_iff_forall_pos {f : H → H} {K : ℝ≥0}
    {xBar y z : H} (hf : LipschitzWith K f) :
    z ∈ VariationalAnalysis.innerRegularCoderivative (fun u ↦ {f u}) xBar (f xBar) y ↔
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ u, ‖u - xBar‖ < δ →
        ⟪z, u - xBar⟫_ℝ - ⟪y, f u - f xBar⟫_ℝ ≤ ε * ‖u - xBar‖ := by
  rw [VariationalAnalysis.mem_innerRegularCoderivative_iff,
    VariationalAnalysis.mem_regularCoderivative_iff,
    VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos]
  have hmem : (xBar, f xBar) ∈ SetValuedMap.graph (fun u ↦ {f u}) :=
    SetValuedMap.mem_graph_iff.2 (Set.mem_singleton _)
  simp only [hmem, true_and]
  constructor
  · intro h ε hε
    let M : ℝ := 1 + (K : ℝ)
    have hM_pos : 0 < M := by positivity
    have hM_ge1 : 1 ≤ M := by dsimp [M]; linarith [K.coe_nonneg]
    have hε' : 0 < ε / M := div_pos hε hM_pos
    obtain ⟨δ₁, hδ₁, hball⟩ := h (ε / M) hε'
    refine ⟨δ₁ / M, div_pos hδ₁ hM_pos, fun u hu ↦ ?_⟩
    have hfu_le : ‖f u - f xBar‖ ≤ (K : ℝ) * ‖u - xBar‖ := by
      simpa [dist_eq_norm] using hf.dist_le_mul u xBar
    have hprod_le : ‖(u, f u) - (xBar, f xBar)‖ ≤ M * ‖u - xBar‖ := by
      rw [Prod.norm_def]
      refine max_le ?_ ?_
      · change ‖u - xBar‖ ≤ M * ‖u - xBar‖
        exact le_mul_of_one_le_left (norm_nonneg _) hM_ge1
      · change ‖f u - f xBar‖ ≤ M * ‖u - xBar‖
        exact hfu_le.trans (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (norm_nonneg _))
    have hprod_lt : ‖(u, f u) - (xBar, f xBar)‖ < δ₁ :=
      hprod_le.trans_lt (by rwa [lt_div_iff₀ hM_pos, mul_comm] at hu)
    have hq_mem : (u, f u) ∈ SetValuedMap.graph (fun w ↦ {f w}) :=
      SetValuedMap.mem_graph_iff.2 (Set.mem_singleton _)
    have hineq := hball (u, f u) hq_mem hprod_lt
    have hev : ((innerSL ℝ z).comp (.fst ℝ H H) - (innerSL ℝ y).comp (.snd ℝ H H))
        ((u, f u) - (xBar, f xBar)) = ⟪z, u - xBar⟫_ℝ - ⟪y, f u - f xBar⟫_ℝ := rfl
    rw [hev] at hineq
    refine hineq.trans ((mul_le_mul_of_nonneg_left hprod_le hε'.le).trans_eq ?_)
    field_simp [hM_pos.ne']
  · intro h ε hε
    obtain ⟨δ, hδ, hball⟩ := h ε hε
    refine ⟨δ, hδ, fun p hp hnorm ↦ ?_⟩
    have hp_eq : p.2 = f p.1 := Set.mem_singleton_iff.1 (SetValuedMap.mem_graph_iff.1 hp)
    have hfst_le : ‖p.1 - xBar‖ ≤ ‖p - (xBar, f xBar)‖ := by
      rw [Prod.norm_def]; exact le_max_left _ _
    have hineq := hball p.1 (hfst_le.trans_lt hnorm)
    have hev : ((innerSL ℝ z).comp (.fst ℝ H H) - (innerSL ℝ y).comp (.snd ℝ H H))
        (p - (xBar, f xBar)) = ⟪z, p.1 - xBar⟫_ℝ - ⟪y, f p.1 - f xBar⟫_ℝ := by
      change ⟪z, p.1 - xBar⟫_ℝ - ⟪y, p.2 - f xBar⟫_ℝ = _
      rw [hp_eq]
    rw [hev]
    exact hineq.trans (mul_le_mul_of_nonneg_left hfst_le hε.le)

/-- For a globally Lipschitz mapping `f : H → H`, `z` belongs to the regular coderivative of `f`
at `(xBar, f xBar)` evaluated at `y` iff the punctured `limsup` of
`(⟪z, u - xBar⟫_ℝ - ⟪y, f u - f xBar⟫_ℝ) / ‖u - xBar‖` as `u → xBar` (`u ≠ xBar`) is at most
`0`. -/
theorem mem_innerRegularCoderivative_singleton_iff_limsup_le_zero {f : H → H} {K : ℝ≥0}
    {xBar y z : H} (hf : LipschitzWith K f) :
    z ∈ VariationalAnalysis.innerRegularCoderivative (fun u ↦ {f u}) xBar (f xBar) y ↔
      Filter.limsup (fun u ↦ (⟪z, u - xBar⟫_ℝ - ⟪y, f u - f xBar⟫_ℝ) / ‖u - xBar‖)
        (𝓝[≠] xBar) ≤ 0 := by
  rw [mem_innerRegularCoderivative_singleton_iff_forall_pos hf]
  let g : H → ℝ := fun u ↦ (⟪z, u - xBar⟫_ℝ - ⟪y, f u - f xBar⟫_ℝ) / ‖u - xBar‖
  rcases subsingleton_or_nontrivial H with hsub | hnt
  · have hempty : ({xBar}ᶜ : Set H) = ∅ :=
      Set.ext fun u ↦ ⟨fun h ↦ h (Subsingleton.elim u xBar), False.elim⟩
    have hbot : (𝓝[≠] xBar : Filter H) = ⊥ := by
      rw [hempty, nhdsWithin_empty]
    have hlhs : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ u, ‖u - xBar‖ < δ →
        ⟪z, u - xBar⟫_ℝ - ⟪y, f u - f xBar⟫_ℝ ≤ ε * ‖u - xBar‖ := fun ε _ ↦
      ⟨1, zero_lt_one, fun u _ ↦ by rw [Subsingleton.elim u xBar]; simp⟩
    have hrhs : Filter.limsup g (𝓝[≠] xBar) ≤ 0 := by
      rw [hbot, Filter.limsup_eq]
      have huniv : {a : ℝ | ∀ᶠ u in (⊥ : Filter H), g u ≤ a} = Set.univ := by
        ext a; simp
      rw [huniv, Real.sInf_univ]
    exact iff_of_true hlhs hrhs
  · have hperf : PerfectSpace H := perfectSpace_of_module ℝ H
    have hneBot : (𝓝[≠] xBar).NeBot := by
      rw [Set.compl_eq_univ_sdiff]
      exact accPt_principal_iff_nhdsWithin.1 (hperf.univ_preperfect xBar (Set.mem_univ xBar))
    let B : ℝ := ‖z‖ + ‖y‖ * (K : ℝ)
    have hbound : ∀ u : H, u ≠ xBar → |g u| ≤ B := fun u hu ↦ by
      have hnorm_pos : 0 < ‖u - xBar‖ := norm_pos_iff.2 (sub_ne_zero.2 hu)
      have hfu : ‖f u - f xBar‖ ≤ (K : ℝ) * ‖u - xBar‖ := by
        simpa [dist_eq_norm] using hf.dist_le_mul u xBar
      have hnum : |⟪z, u - xBar⟫_ℝ - ⟪y, f u - f xBar⟫_ℝ| ≤ B * ‖u - xBar‖ := by
        calc |⟪z, u - xBar⟫_ℝ - ⟪y, f u - f xBar⟫_ℝ|
            ≤ |⟪z, u - xBar⟫_ℝ| + |⟪y, f u - f xBar⟫_ℝ| := abs_sub _ _
          _ ≤ ‖z‖ * ‖u - xBar‖ + ‖y‖ * ‖f u - f xBar‖ :=
              add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
          _ ≤ ‖z‖ * ‖u - xBar‖ + ‖y‖ * ((K : ℝ) * ‖u - xBar‖) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hfu (norm_nonneg y))
          _ = B * ‖u - xBar‖ := by dsimp [B]; ring
      rw [show |g u| = |⟪z, u - xBar⟫_ℝ - ⟪y, f u - f xBar⟫_ℝ| / ‖u - xBar‖ by
        dsimp [g]; rw [abs_div, abs_of_pos hnorm_pos]]
      exact (div_le_iff₀ hnorm_pos).2 hnum
    have hbdd_le : (𝓝[≠] xBar).IsBoundedUnder (· ≤ ·) g :=
      ⟨B, eventually_nhdsWithin_of_forall fun u hu ↦ (abs_le.1 (hbound u hu)).2⟩
    have hbdd_ge : (𝓝[≠] xBar).IsBoundedUnder (· ≥ ·) g :=
      ⟨-B, eventually_nhdsWithin_of_forall fun u hu ↦ (abs_le.1 (hbound u hu)).1⟩
    have hcobdd_le : (𝓝[≠] xBar).IsCoboundedUnder (· ≤ ·) g :=
      @Filter.IsBoundedUnder.isCoboundedUnder_le _ _ _ _ _ hneBot hbdd_ge
    rw [Filter.limsup_le_iff' hcobdd_le hbdd_le]
    constructor
    · intro h ε hε
      obtain ⟨δ, hδ, hball⟩ := h ε hε
      refine Metric.nhdsWithin_basis_ball.eventually_iff.2 ⟨δ, hδ, fun u hu ↦ ?_⟩
      have hnorm_pos : 0 < ‖u - xBar‖ := norm_pos_iff.2 (sub_ne_zero.2 hu.2)
      have hu_lt : ‖u - xBar‖ < δ := by simpa [dist_eq_norm] using hu.1
      exact (div_le_iff₀ hnorm_pos).2 (hball u hu_lt)
    · intro h ε hε
      obtain ⟨δ, hδ, hball⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.1 (h ε hε)
      refine ⟨δ, hδ, fun u hu ↦ ?_⟩
      by_cases hux : u = xBar
      · subst hux; simp
      · have hnorm_pos : 0 < ‖u - xBar‖ := norm_pos_iff.2 (sub_ne_zero.2 hux)
        have hu_mem : u ∈ Metric.ball xBar δ ∩ ({xBar}ᶜ : Set H) :=
          ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hu, hux⟩
        exact (div_le_iff₀ hnorm_pos).1 (hball hu_mem)

end RegularLipschitz

end Papers.arxiv_2407_08007
