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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Papers.arxiv_2406_08803.SquareBitChannels

import Mathlib.Analysis.Convex.Topology

/-!
# Multipartite GPT Compositions, Remark 3, and Square-Bit Asymptotic Birkhoff Violation

Bipartite and `n`-partite tensor compositions of GPTs (`⊗_min` to `⊗_max`), entanglement-breaking
and complete positivity of the `36` square-bit extreme channels (`Appendix B, Remark 3`),
extreme-point preservation up to `⊗_max`, and square-bit asymptotic Birkhoff violation
(`Theorem 2`).

## Main declarations
- `Papers.«arxiv-2406.08803».tmulEffect`, `squareBitMinBipartiteStates`,
  `squareBitMaxBipartiteStates`, `squareBitPRState`,
  `squareBitExtremeChannel_nonReversible_measure_and_prepare`,
  `squareBitExtremeChannel_completelyPositive_bipartite`: `Appendix B, Remark 3`.
- `Papers.«arxiv-2406.08803».tprodState`, `tprodEffect`, `minTensorStates`, `maxTensorEffects`,
  `maxTensorStates`, `IsBonaFideNPartiteGPT`, `GPT.minTensorGPTOfPolytope`,
  `extreme_tprod_in_maxTensorStates`, `GPT.nPartite_birkhoff_violation`: `n`-partite compositions.
- `Papers.«arxiv-2406.08803».squareBitMinTensorGPT`,
  `squareBitBirkhoffWitness_asymptotic_violation`, `squareBit_asymptotic_birkhoff_violation`:
  `Theorem 2` across all bona-fide `n`-partite square-bit compositions.

## Source correspondence & errata
- `Manuscript.tex` (`arXiv:2406.08803v1`), `Theorem 2`
  (lines 120--127), `Appendix B, Remark 3` (lines 1145--1152), `Appendix C` (lines 1221--1234).
- Errata: None (`[γ₁⁺, γ₁⁺]` measures `M₂₄ = {e₂, e₄}` under Figure `fig1` conventions).
-/

public noncomputable section

namespace Papers.arxiv_2406_08803

open scoped TensorProduct

/-! ### Bipartite Tensor Compositions and Appendix B Remark 3 -/

/-- Euclidean topology on `(Fin 3 → ℝ) ⊗[ℝ] (Fin 3 → ℝ)` induced by the tensor-product basis. -/
scoped instance instTopologicalSpaceBipartiteFin3 :
    TopologicalSpace ((Fin 3 → ℝ) ⊗[ℝ] (Fin 3 → ℝ)) :=
  TopologicalSpace.induced
    ((Module.Basis.tensorProduct (Pi.basisFun ℝ (Fin 3)) (Pi.basisFun ℝ (Fin 3))).equivFun)
    inferInstance

/-- Bipartite product effect `e₁ ⊗ e₂` on `V ⊗[ℝ] W`. -/
def tmulEffect {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (e₁ : Module.Dual ℝ V) (e₂ : Module.Dual ℝ W) : Module.Dual ℝ (V ⊗[ℝ] W) :=
  (TensorProduct.lid ℝ ℝ).toLinearMap.comp (TensorProduct.map e₁ e₂)
@[simp] lemma tmulEffect_tmul {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] (e₁ : Module.Dual ℝ V) (e₂ : Module.Dual ℝ W) (v : V) (w : W) :
    tmulEffect e₁ e₂ (v ⊗ₜ[ℝ] w) = e₁ v * e₂ w := by simp [tmulEffect]

/-- Minimal bipartite square-bit state space `S^min_[2] = conv {ω_A ⊗ ω_B | ω_A, ω_B ∈ S_□}`. -/
def squareBitMinBipartiteStates : Set ((Fin 3 → ℝ) ⊗[ℝ] (Fin 3 → ℝ)) :=
  convexHull ℝ {Ω | ∃ ω₁ ∈ squareBitStates, ∃ ω₂ ∈ squareBitStates, Ω = ω₁ ⊗ₜ[ℝ] ω₂}
/-- Maximal bipartite square-bit product-effect convex hull `conv {e_A ⊗ e_B | e_A, e_B ∈ E_□}`. -/
def squareBitMaxBipartiteEffects : Set (Module.Dual ℝ ((Fin 3 → ℝ) ⊗[ℝ] (Fin 3 → ℝ))) :=
  convexHull ℝ {Φ | ∃ e₁ ∈ squareBitEffects, ∃ e₂ ∈ squareBitEffects, Φ = tmulEffect e₁ e₂}
/-- Maximal bipartite square-bit state space `S^max_[2]`, consisting of normalized tensors
assigning probabilities in `[0, 1]` to all product effects `e_A ⊗ e_B`. -/
def squareBitMaxBipartiteStates : Set ((Fin 3 → ℝ) ⊗[ℝ] (Fin 3 → ℝ)) :=
  {Ω | tmulEffect squareBitUnitEffect squareBitUnitEffect Ω = 1 ∧
    ∀ e₁ ∈ squareBitEffects, ∀ e₂ ∈ squareBitEffects, tmulEffect e₁ e₂ Ω ∈ Set.Icc (0 : ℝ) 1}

lemma convex_squareBitMaxBipartiteStates : Convex ℝ squareBitMaxBipartiteStates := by
  intro Ω₁ h₁ Ω₂ h₂ a b ha hb hab
  refine ⟨by simp [map_add, map_smul, h₁.1, h₂.1, hab], fun e₁ he₁ e₂ he₂ ↦ ?_⟩
  have ha1 := h₁.2 e₁ he₁ e₂ he₂; have hb1 := h₂.2 e₁ he₁ e₂ he₂
  simp only [Set.mem_Icc, map_add, map_smul, smul_eq_mul]
  exact ⟨by nlinarith [ha1.1, hb1.1], by nlinarith [ha1.2, hb1.2]⟩

lemma squareBitMinBipartiteStates_subset_max :
    squareBitMinBipartiteStates ⊆ squareBitMaxBipartiteStates := by
  refine convexHull_min ?_ convex_squareBitMaxBipartiteStates
  rintro _ ⟨ω₁, hω₁, ω₂, hω₂, rfl⟩
  refine ⟨by simp [(mem_squareBitStates_iff.mp hω₁).2.2, (mem_squareBitStates_iff.mp hω₂).2.2],
    fun e₁ he₁ e₂ he₂ ↦ ?_⟩
  have p₁ := mem_squareBitEffects_iff.mp he₁ ω₁ hω₁
  have p₂ := mem_squareBitEffects_iff.mp he₂ ω₂ hω₂
  rw [tmulEffect_tmul]; exact ⟨mul_nonneg p₁.1 p₂.1, by nlinarith [p₁.1, p₁.2, p₂.1, p₂.2]⟩

/-- Janotta's PR-box bipartite entangled state
`ω^{ent}_{AB} = (1/2)(ω₁ ⊗ ω₂ - ω₂ ⊗ ω₂ + ω₂ ⊗ ω₃ + ω₃ ⊗ ω₁)`. -/
def squareBitPRState : (Fin 3 → ℝ) ⊗[ℝ] (Fin 3 → ℝ) :=
  (1 / 2 : ℝ) • (squareBitVertex 0 ⊗ₜ[ℝ] squareBitVertex 1 -
    squareBitVertex 1 ⊗ₜ[ℝ] squareBitVertex 1 +
    squareBitVertex 1 ⊗ₜ[ℝ] squareBitVertex 2 + squareBitVertex 2 ⊗ₜ[ℝ] squareBitVertex 0)
private lemma squareBitExtremeEffect_mem_effects (i : Fin 6) :
    squareBitExtremeEffect i ∈ squareBitEffects := by
  rw [squareBitEffects_def]; exact subset_convexHull ℝ _ ⟨i, rfl⟩

/-- `squareBitPRState` is a valid normalized state in the maximal bipartite composition. -/
theorem squareBitPRState_mem_maxBipartiteStates :
    squareBitPRState ∈ squareBitMaxBipartiteStates := by
  refine ⟨by simp [squareBitPRState]; norm_num, fun e₁ he₁ e₂ he₂ ↦ ?_⟩
  rw [squareBitEffects_def] at he₁ he₂
  have h₁ (j : Fin 6) :
      tmulEffect e₁ (squareBitExtremeEffect j) squareBitPRState ∈ Set.Icc (0 : ℝ) 1 := by
    let L₁ : Module.Dual ℝ (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun φ ↦ tmulEffect φ (squareBitExtremeEffect j) squareBitPRState
        map_add' := fun φ₁ φ₂ ↦ by simp [tmulEffect, TensorProduct.map_add_left]
        map_smul' := fun c φ ↦ by simp [tmulEffect, TensorProduct.map_smul_left] }
    refine convexHull_min ?_ ((convex_Icc (0 : ℝ) 1).linear_preimage L₁) he₁
    rintro _ ⟨i, rfl⟩; fin_cases i <;> fin_cases j <;> simp [L₁, squareBitPRState] <;> norm_num
  let L₂ : Module.Dual ℝ (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun ψ ↦ tmulEffect e₁ ψ squareBitPRState
      map_add' := fun ψ₁ ψ₂ ↦ by simp [tmulEffect, TensorProduct.map_add_right]
      map_smul' := fun c ψ ↦ by simp [tmulEffect, TensorProduct.map_smul_right] }
  exact convexHull_min (by rintro _ ⟨j, rfl⟩; exact h₁ j)
    ((convex_Icc (0 : ℝ) 1).linear_preimage L₂) he₂

/-- `squareBitPRState` is genuinely entangled: it violates the separable CHSH bound `≤ 2`
(attaining `4`) and therefore does not belong to `squareBitMinBipartiteStates`. -/
theorem squareBitPRState_not_mem_minBipartiteStates :
    squareBitPRState ∉ squareBitMinBipartiteStates := by
  let p0 : Module.Dual ℝ (Fin 3 → ℝ) := LinearMap.proj (R := ℝ) 0
  let p1 : Module.Dual ℝ (Fin 3 → ℝ) := LinearMap.proj (R := ℝ) 1
  let chsh : Module.Dual ℝ ((Fin 3 → ℝ) ⊗[ℝ] (Fin 3 → ℝ)) :=
    -tmulEffect p0 p0 - tmulEffect p0 p1 + tmulEffect p1 p0 - tmulEffect p1 p1
  have hbound : squareBitMinBipartiteStates ⊆ chsh ⁻¹' Set.Iic 2 := by
    refine convexHull_min ?_ ((convex_Iic (2 : ℝ)).linear_preimage chsh)
    rintro _ ⟨ω₁, hω₁, ω₂, hω₂, rfl⟩
    obtain ⟨⟨_, _⟩, ⟨_, _⟩, _⟩ := mem_squareBitStates_iff.mp hω₁
    obtain ⟨⟨_, _⟩, ⟨_, _⟩, _⟩ := mem_squareBitStates_iff.mp hω₂
    change chsh (ω₁ ⊗ₜ[ℝ] ω₂) ≤ 2
    simp only [chsh, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.neg_apply,
      tmulEffect_tmul, p0, p1, LinearMap.proj_apply]
    rcases le_total 0 (ω₂ 0 + ω₂ 1) with _ | _ <;>
      rcases le_total 0 (ω₂ 0 - ω₂ 1) with _ | _ <;> nlinarith
  intro hmem
  have hle : chsh squareBitPRState ≤ 2 := hbound hmem
  have hval : chsh squareBitPRState = 4 := by simp [chsh, squareBitPRState, p0, p1]; norm_num
  linarith

/-- Action of `[γ₁⁺, γ₁⁺] ⊗ id` on `squareBitPRState` yields `(1/2)(ω₁ ⊗ ω₃ + ω₃ ⊗ ω₁)`. -/
theorem squareBitBirkhoffWitness_map_prState :
    (TensorProduct.map squareBitBirkhoffWitness LinearMap.id) squareBitPRState =
      (1 / 2 : ℝ) • (squareBitVertex 0 ⊗ₜ[ℝ] squareBitVertex 2 +
        squareBitVertex 2 ⊗ₜ[ℝ] squareBitVertex 0) := by
  have hv0 : squareBitBirkhoffWitness (squareBitVertex 0) = squareBitVertex 0 := by
    ext j; fin_cases j <;> simp
  have hv1 : squareBitBirkhoffWitness (squareBitVertex 1) = squareBitVertex 0 := by
    ext j; fin_cases j <;> simp
  have hv2 : squareBitBirkhoffWitness (squareBitVertex 2) = squareBitVertex 2 := by
    ext j; fin_cases j <;> simp
  simp only [squareBitPRState, map_smul, map_add, map_sub, TensorProduct.map_tmul,
    LinearMap.id_coe, id_eq, hv0, hv1, hv2, sub_self, zero_add]

/-- The output of `[γ₁⁺, γ₁⁺] ⊗ id` on `squareBitPRState` is separable. -/
theorem squareBitBirkhoffWitness_map_prState_separable :
    (TensorProduct.map squareBitBirkhoffWitness LinearMap.id) squareBitPRState ∈
      squareBitMinBipartiteStates := by
  rw [squareBitBirkhoffWitness_map_prState, smul_add]
  refine (convex_convexHull ℝ _) ?_ ?_ (by positivity) (by positivity) (by norm_num)
  · exact subset_convexHull ℝ _
      ⟨_, squareBitVertex_mem_states 0, _, squareBitVertex_mem_states 2, rfl⟩
  · exact subset_convexHull ℝ _
      ⟨_, squareBitVertex_mem_states 2, _, squareBitVertex_mem_states 0, rfl⟩

/-- Measure-and-prepare decomposition of `squareBitBirkhoffWitness = [γ₁⁺, γ₁⁺]`. -/
theorem squareBitBirkhoffWitness_measure_and_prepare (ω : Fin 3 → ℝ) :
    squareBitBirkhoffWitness ω =
      (squareBitM24 0 ω) • squareBitVertex 0 + (squareBitM24 1 ω) • squareBitVertex 2 := by
  ext j; fin_cases j <;> simp <;> ring

private def vertexOfSigns : Bool → Bool → Fin 4
  | true, true => 0 | true, false => 1 | false, false => 2 | false, true => 3

private lemma squareBitVertex_vertexOfSigns (b₁ b₂ : Bool) :
    squareBitVertex (vertexOfSigns b₁ b₂) =
      ![if b₁ then (1 : ℝ) else -1, if b₂ then (1 : ℝ) else -1, 1] := by
  cases b₁ <;> cases b₂ <;> simp [vertexOfSigns]

private lemma measurePrepare_entanglementBreaking
    {M : Fin 2 → Module.Dual ℝ (Fin 3 → ℝ)} {v : Fin 2 → Fin 3 → ℝ}
    {Φ : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)}
    (hM : squareBitGPT.IsMeasurement M) (hv : ∀ a, v a ∈ squareBitStates)
    (hΦ : ∀ ω, Φ ω = (M 0 ω) • v 0 + (M 1 ω) • v 1)
    {Ω : (Fin 3 → ℝ) ⊗[ℝ] (Fin 3 → ℝ)} (hΩ : Ω ∈ squareBitMaxBipartiteStates) :
    (TensorProduct.map Φ LinearMap.id) Ω ∈ squareBitMinBipartiteStates := by
  rw [GPT.isMeasurement_iff] at hM; rcases hM with ⟨hM_eff, hM_sum⟩
  let slice (e : Module.Dual ℝ (Fin 3 → ℝ)) :=
    (TensorProduct.lid ℝ (Fin 3 → ℝ)).toLinearMap.comp (TensorProduct.map e LinearMap.id)
  have hslice_eval (e f : Module.Dual ℝ (Fin 3 → ℝ)) (X : (Fin 3 → ℝ) ⊗[ℝ] (Fin 3 → ℝ)) :
      f (slice e X) = tmulEffect e f X := by
    have hlin : f.comp (slice e) = tmulEffect e f :=
      TensorProduct.ext' fun x y ↦ by simp [slice, tmulEffect, map_smul, smul_eq_mul]
    exact LinearMap.congr_fun hlin X
  have hdecomp : (TensorProduct.map Φ LinearMap.id) Ω =
      v 0 ⊗ₜ[ℝ] slice (M 0) Ω + v 1 ⊗ₜ[ℝ] slice (M 1) Ω := by
    let rhs := (TensorProduct.mk ℝ _ _ (v 0)).comp (slice (M 0)) +
      (TensorProduct.mk ℝ _ _ (v 1)).comp (slice (M 1))
    have hlin : TensorProduct.map Φ LinearMap.id = rhs :=
      TensorProduct.ext' fun x y ↦ by
        simp [rhs, slice, hΦ x, TensorProduct.add_tmul, TensorProduct.smul_tmul]
    exact LinearMap.congr_fun hlin Ω
  let σ (a : Fin 2) : Fin 3 → ℝ := slice (M a) Ω
  let p (a : Fin 2) : ℝ := σ a 2
  have hp_eq (a : Fin 2) : p a = tmulEffect (M a) squareBitUnitEffect Ω := by
    simpa [p, σ] using hslice_eval (M a) squareBitUnitEffect Ω
  have hMa (a : Fin 2) : M a ∈ squareBitEffects := by simpa [squareBitGPT_effects] using hM_eff a
  have humem : squareBitUnitEffect ∈ squareBitEffects := by
    simpa [squareBitGPT_effects] using squareBitGPT.unitEffect_mem_effects
  have hp_nn (a : Fin 2) : 0 ≤ p a := hp_eq a ▸ (hΩ.2 (M a) (hMa a) _ humem).1
  have hp_sum : p 0 + p 1 = 1 := by
    have hM01 : M 0 + M 1 = squareBitUnitEffect := by simpa [Fin.sum_univ_two] using hM_sum
    have hadd : tmulEffect (M 0) squareBitUnitEffect Ω + tmulEffect (M 1) squareBitUnitEffect Ω =
        tmulEffect (M 0 + M 1) squareBitUnitEffect Ω := by
      simp [tmulEffect, TensorProduct.map_add_left]
    rw [hp_eq 0, hp_eq 1, hadd, hM01, hΩ.1]
  have hsub_norm (a : Fin 2) : |σ a 0| ≤ p a ∧ |σ a 1| ≤ p a := by
    have h2 := (hΩ.2 (M a) (hMa a) _ (squareBitExtremeEffect_mem_effects 2)).1
    have h4 := (hΩ.2 (M a) (hMa a) _ (squareBitExtremeEffect_mem_effects 4)).1
    have h1 := (hΩ.2 (M a) (hMa a) _ (squareBitExtremeEffect_mem_effects 1)).1
    have h3 := (hΩ.2 (M a) (hMa a) _ (squareBitExtremeEffect_mem_effects 3)).1
    rw [← hslice_eval] at h2 h4 h1 h3
    simp only [squareBitExtremeEffect_two_apply, squareBitExtremeEffect_four_apply,
      squareBitExtremeEffect_one_apply, squareBitExtremeEffect_three_apply] at h2 h4 h1 h3
    exact ⟨abs_le.mpr ⟨by dsimp [p]; linarith, by dsimp [p]; linarith⟩,
      abs_le.mpr ⟨by dsimp [p]; linarith, by dsimp [p]; linarith⟩⟩
  let τ (a : Fin 2) : Fin 3 → ℝ := if p a = 0 then squareBitMixedState else (p a)⁻¹ • σ a
  have hτ_mem (a : Fin 2) : τ a ∈ squareBitStates := by
    dsimp [τ]; split_ifs with h0
    · exact squareBitMixedState_mem_states
    · have hpos : 0 < p a := lt_of_le_of_ne (hp_nn a) (Ne.symm h0)
      obtain ⟨hb0, hb1⟩ := hsub_norm a
      rw [mem_squareBitStates_iff]; simp only [Pi.smul_apply, smul_eq_mul, inv_mul_eq_div]
      exact ⟨abs_le.mp ((abs_div _ _).trans_le <| by
          rw [abs_of_pos hpos]; exact div_le_one_of_le₀ hb0 (hp_nn a)),
        abs_le.mp ((abs_div _ _).trans_le <| by
          rw [abs_of_pos hpos]; exact div_le_one_of_le₀ hb1 (hp_nn a)), div_self h0⟩
  have hσ_eq (a : Fin 2) : σ a = p a • τ a := by
    dsimp [τ]; split_ifs with h0
    · obtain ⟨hb0, hb1⟩ := hsub_norm a
      ext j; fin_cases j <;>
        simp [p, h0, abs_nonpos_iff.mp (h0 ▸ hb0), abs_nonpos_iff.mp (h0 ▸ hb1)]
    · simp [h0]
  rw [hdecomp]; change v 0 ⊗ₜ[ℝ] σ 0 + v 1 ⊗ₜ[ℝ] σ 1 ∈ squareBitMinBipartiteStates
  rw [hσ_eq 0, hσ_eq 1, TensorProduct.tmul_smul, TensorProduct.tmul_smul]
  refine (convex_convexHull ℝ _) ?_ ?_ (hp_nn 0) (hp_nn 1) hp_sum
  · exact subset_convexHull ℝ _ ⟨v 0, hv 0, τ 0, hτ_mem 0, rfl⟩
  · exact subset_convexHull ℝ _ ⟨v 1, hv 1, τ 1, hτ_mem 1, rfl⟩

/-- Every non-reversible extreme square-bit channel admits a two-outcome measure-and-prepare
realization and is entanglement-breaking on `squareBitMaxBipartiteStates`. -/
theorem squareBitExtremeChannel_nonReversible_measure_and_prepare
    (p : (Fin 3 × Bool) × (Fin 3 × Bool)) (h : ¬ IsReversibleChannelIdx p) :
    (∃ (M : Fin 2 → Module.Dual ℝ (Fin 3 → ℝ)) (v : Fin 2 → Fin 3 → ℝ),
      squareBitGPT.IsMeasurement M ∧ (∀ a, v a ∈ squareBitStates) ∧
      ∀ ω, squareBitExtremeChannel p ω = (M 0 ω) • v 0 + (M 1 ω) • v 1) ∧
    ∀ Ω ∈ squareBitMaxBipartiteStates,
      (TensorProduct.map (squareBitExtremeChannel p) LinearMap.id) Ω ∈
        squareBitMinBipartiteStates := by
  rcases p with ⟨⟨i, b₁⟩, ⟨j, b₂⟩⟩
  let M : Fin 2 → Module.Dual ℝ (Fin 3 → ℝ) :=
    if i = 0 ∨ (i = 2 ∧ j = 0) then squareBitM24 else squareBitM13
  let v : Fin 2 → Fin 3 → ℝ :=
    ![squareBitVertex (vertexOfSigns b₁ b₂),
      squareBitVertex (vertexOfSigns (if i = 2 then b₁ else !b₁) (if j = 2 then b₂ else !b₂))]
  have hM : squareBitGPT.IsMeasurement M := by
    dsimp [M]; split_ifs
    · exact squareBitM24_isMeasurement
    · exact squareBitM13_isMeasurement
  have hv (a : Fin 2) : v a ∈ squareBitStates := by
    fin_cases a <;> exact squareBitVertex_mem_states _
  have hdecomp (ω : Fin 3 → ℝ) :
      squareBitExtremeChannel ((i, b₁), (j, b₂)) ω = (M 0 ω) • v 0 + (M 1 ω) • v 1 := by
    rw [isReversibleChannelIdx_iff] at h; rw [squareBitExtremeChannel_def]
    fin_cases i <;> fin_cases j <;> dsimp [M, v] at h ⊢ <;>
      first | exact absurd (by decide) h | (ext m; fin_cases m <;> cases b₁ <;> cases b₂ <;>
        simp [dotProduct, squareBitVertex_vertexOfSigns] <;> ring)
  exact ⟨⟨M, v, hM, hv, hdecomp⟩, fun Ω hΩ ↦ measurePrepare_entanglementBreaking hM hv hdecomp hΩ⟩

/-- Every extreme square-bit channel acts completely positively on `squareBitMaxBipartiteStates`. -/
theorem squareBitExtremeChannel_completelyPositive_bipartite
    (p : (Fin 3 × Bool) × (Fin 3 × Bool)) :
    Set.MapsTo (TensorProduct.map (squareBitExtremeChannel p) LinearMap.id)
      squareBitMaxBipartiteStates squareBitMaxBipartiteStates := by
  have hT : squareBitExtremeChannel p ∈ squareBitGPT.channels := by
    rw [squareBit_channels_eq_convexHull]; exact subset_convexHull ℝ _ ⟨p, rfl⟩
  have hu : squareBitUnitEffect.comp (squareBitExtremeChannel p) = squareBitUnitEffect := by
    simpa using squareBitGPT.unitEffect_comp_channel_eq squareBitGPT_span_states hT
  have hT_maps : Set.MapsTo (squareBitExtremeChannel p) squareBitStates squareBitStates := by
    simpa [GPT.mem_channels_iff] using hT
  have hpull (e₁ e₂ : Module.Dual ℝ (Fin 3 → ℝ)) (Ω : (Fin 3 → ℝ) ⊗[ℝ] (Fin 3 → ℝ)) :
      tmulEffect e₁ e₂ ((TensorProduct.map (squareBitExtremeChannel p) LinearMap.id) Ω) =
        tmulEffect (e₁.comp (squareBitExtremeChannel p)) e₂ Ω := by
    have hlin : (tmulEffect e₁ e₂).comp
        (TensorProduct.map (squareBitExtremeChannel p) LinearMap.id) =
        tmulEffect (e₁.comp (squareBitExtremeChannel p)) e₂ :=
      TensorProduct.ext' fun x y ↦ by simp [tmulEffect]
    exact LinearMap.congr_fun hlin Ω
  refine fun Ω hΩ ↦ ⟨by rw [hpull, hu, hΩ.1], fun e₁ he₁ e₂ he₂ ↦ ?_⟩
  rw [hpull]
  exact hΩ.2 _ (mem_squareBitEffects_iff.mpr fun ω hω ↦
    mem_squareBitEffects_iff.mp he₁ (squareBitExtremeChannel p ω) (hT_maps hω)) e₂ he₂

/-! ### `n`-Partite GPT Tensor Compositions and Extreme-Point Preservation -/

/-- Euclidean topology on `⨂[ℝ] (_ : Fin n), Fin 3 → ℝ` induced by the tensor-product basis. -/
scoped instance instTopologicalSpacePiTensorFin3 (n : ℕ) :
    TopologicalSpace (⨂[ℝ] (_ : Fin n), Fin 3 → ℝ) :=
  TopologicalSpace.induced
    ((Basis.piTensorProduct (fun _ : Fin n ↦ Pi.basisFun ℝ (Fin 3))).equivFun) inferInstance

lemma isInducing_piTensorFin3_equivFun (n : ℕ) :
    Topology.IsInducing
      ((Basis.piTensorProduct (fun _ : Fin n ↦ Pi.basisFun ℝ (Fin 3))).equivFun) := ⟨rfl⟩

section NPartite
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Pure `n`-partite product state `f 0 ⊗ ⋯ ⊗ f (n - 1)` in `⨂[ℝ] (_ : Fin n), V`. -/
def tprodState {n : ℕ} (f : Fin n → V) : ⨂[ℝ] (_ : Fin n), V := PiTensorProduct.tprod ℝ f
lemma tprodState_def {n : ℕ} (f : Fin n → V) : tprodState f = PiTensorProduct.tprod ℝ f := by rfl

/-- `n`-partite product effect `e 0 ⊗ ⋯ ⊗ e (n - 1)` on `⨂[ℝ] (_ : Fin n), V`. -/
def tprodEffect {n : ℕ} (e : Fin n → Module.Dual ℝ V) : Module.Dual ℝ (⨂[ℝ] (_ : Fin n), V) :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℝ (Fin n) ℝ).compLinearMap e)

@[simp] lemma tprodEffect_tprod {n : ℕ} (e : Fin n → Module.Dual ℝ V) (f : Fin n → V) :
    tprodEffect e (PiTensorProduct.tprod ℝ f) = ∏ k : Fin n, e k (f k) := by simp [tprodEffect]
@[simp] lemma tprodEffect_tprodState {n : ℕ} (e : Fin n → Module.Dual ℝ V) (f : Fin n → V) :
    tprodEffect e (tprodState f) = ∏ k : Fin n, e k (f k) := by simp [tprodState]

/-- Multilinear assembly of `n` single-system linear functionals into `tprodEffect`. -/
def tprodEffectMultilinear (n : ℕ) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin n ↦ Module.Dual ℝ V)
      (Module.Dual ℝ (⨂[ℝ] (_ : Fin n), V)) where
  toFun := tprodEffect
  map_update_add' e i φ ψ := PiTensorProduct.ext <| MultilinearMap.ext fun f ↦ by
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.add_apply, tprodEffect_tprod]
    have h (g : Module.Dual ℝ V) : (fun k ↦ Function.update e i g k (f k)) =
        Function.update (fun k ↦ e k (f k)) i (g (f i)) := by
      ext k; by_cases hk : k = i <;> simp [hk]
    rw [h (φ + ψ), h φ, h ψ, LinearMap.add_apply]
    exact (MultilinearMap.mkPiAlgebra ℝ (Fin n) ℝ).map_update_add _ i _ _
  map_update_smul' e i c φ := PiTensorProduct.ext <| MultilinearMap.ext fun f ↦ by
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.smul_apply, tprodEffect_tprod]
    have h (g : Module.Dual ℝ V) : (fun k ↦ Function.update e i g k (f k)) =
        Function.update (fun k ↦ e k (f k)) i (g (f i)) := by
      ext k; by_cases hk : k = i <;> simp [hk]
    rw [h (c • φ), h φ, LinearMap.smul_apply]
    exact (MultilinearMap.mkPiAlgebra ℝ (Fin n) ℝ).map_update_smul _ i c _
@[simp] lemma tprodEffectMultilinear_apply {n : ℕ} (e : Fin n → Module.Dual ℝ V) :
    tprodEffectMultilinear n e = tprodEffect e := by rfl

variable [TopologicalSpace V]

/-- Minimal `n`-partite state space `S^min_[n] = conv {f_0 ⊗ ⋯ ⊗ f_{n-1} | ∀ k, f_k ∈ G.states}`. -/
def minTensorStates (G : GPT V) (n : ℕ) : Set (⨂[ℝ] (_ : Fin n), V) :=
  convexHull ℝ {Ω | ∃ f : Fin n → V, (∀ k, f k ∈ G.states) ∧ Ω = tprodState f}
lemma minTensorStates_def (G : GPT V) (n : ℕ) : minTensorStates G n =
    convexHull ℝ {Ω | ∃ f : Fin n → V, (∀ k, f k ∈ G.states) ∧ Ω = tprodState f} := by rfl
/-- Maximal `n`-partite product-effect convex hull `conv {e_0 ⊗ ⋯ ⊗ e_{n-1} | e_k ∈ G.effects}`. -/
def maxTensorEffects (G : GPT V) (n : ℕ) : Set (Module.Dual ℝ (⨂[ℝ] (_ : Fin n), V)) :=
  convexHull ℝ {Φ | ∃ e : Fin n → Module.Dual ℝ V, (∀ k, e k ∈ G.effects) ∧ Φ = tprodEffect e}
lemma maxTensorEffects_def (G : GPT V) (n : ℕ) : maxTensorEffects G n = convexHull ℝ
    {Φ | ∃ e : Fin n → Module.Dual ℝ V, (∀ k, e k ∈ G.effects) ∧ Φ = tprodEffect e} := by rfl
/-- Maximal `n`-partite state space `S^max_[n]` consisting of unit-normalized tensors assigning
probabilities in `[0, 1]` to all product effects. -/
def maxTensorStates (G : GPT V) (n : ℕ) : Set (⨂[ℝ] (_ : Fin n), V) :=
  {Ω | tprodEffect (fun _ ↦ G.unitEffect) Ω = 1 ∧
    ∀ e : Fin n → Module.Dual ℝ V, (∀ k, e k ∈ G.effects) → tprodEffect e Ω ∈ Set.Icc (0 : ℝ) 1}
@[simp] lemma mem_maxTensorStates_iff {G : GPT V} {n : ℕ} {Ω : ⨂[ℝ] (_ : Fin n), V} :
    Ω ∈ maxTensorStates G n ↔ tprodEffect (fun _ ↦ G.unitEffect) Ω = 1 ∧
      ∀ e : Fin n → Module.Dual ℝ V, (∀ k, e k ∈ G.effects) →
        tprodEffect e Ω ∈ Set.Icc (0 : ℝ) 1 := by rfl
/-- Predicate asserting that `Gn` is a bona-fide `n`-partite composition of `G` lying between
the minimal (`⊗_min`) and maximal (`⊗_max`) tensor products. -/
def IsBonaFideNPartiteGPT (G : GPT V) (n : ℕ) [TopologicalSpace (⨂[ℝ] (_ : Fin n), V)]
    (Gn : GPT (⨂[ℝ] (_ : Fin n), V)) : Prop :=
  Gn.unitEffect = tprodEffect (fun _ ↦ G.unitEffect) ∧ minTensorStates G n ⊆ Gn.states ∧
    Gn.states ⊆ maxTensorStates G n ∧ maxTensorEffects G n ⊆ Gn.effects
@[simp] lemma isBonaFideNPartiteGPT_iff {G : GPT V} {n : ℕ}
    [TopologicalSpace (⨂[ℝ] (_ : Fin n), V)] {Gn : GPT (⨂[ℝ] (_ : Fin n), V)} :
    IsBonaFideNPartiteGPT G n Gn ↔
      Gn.unitEffect = tprodEffect (fun _ ↦ G.unitEffect) ∧ minTensorStates G n ⊆ Gn.states ∧
        Gn.states ⊆ maxTensorStates G n ∧ maxTensorEffects G n ⊆ Gn.effects := by rfl

lemma convex_maxTensorStates (G : GPT V) (n : ℕ) : Convex ℝ (maxTensorStates G n) := by
  intro Ω₁ h₁ Ω₂ h₂ a b ha hb hab
  refine ⟨by simp [map_add, map_smul, h₁.1, h₂.1, hab], fun e he ↦ ?_⟩
  have p₁ := h₁.2 e he; have p₂ := h₂.2 e he
  simp only [Set.mem_Icc, map_add, map_smul, smul_eq_mul]
  exact ⟨by nlinarith [p₁.1, p₂.1], by nlinarith [p₁.2, p₂.2]⟩

lemma minTensorStates_subset_maxTensorStates (G : GPT V) (n : ℕ) :
    minTensorStates G n ⊆ maxTensorStates G n := by
  refine convexHull_min ?_ (convex_maxTensorStates G n)
  rintro _ ⟨f, hf, rfl⟩
  refine ⟨by simp [fun k ↦ G.unitEffect_eq_one (f k) (hf k)], fun e he ↦ ?_⟩
  rw [tprodEffect_tprodState]
  suffices ∀ s : Finset (Fin n), (∏ k ∈ s, e k (f k)) ∈ Set.Icc (0 : ℝ) 1 from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
      rw [Finset.prod_insert hi]; have p := G.effect_mem_Icc (e i) (he i) (f i) (hf i)
      exact ⟨mul_nonneg p.1 ih.1, by nlinarith [p.1, p.2, ih.1, ih.2]⟩

end NPartite

lemma multilinear_mem_subspace_of_span {W E : Type*} [AddCommGroup W] [Module ℝ W]
    [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (Φ : MultilinearMap (RingHom.id ℝ) (fun _ : Fin n ↦ W) E)
    {S : Set W} (hspan : Submodule.span ℝ S = ⊤) (P : Submodule ℝ E)
    (hbase : ∀ f : Fin n → W, (∀ k, f k ∈ S) → Φ f ∈ P) (f : Fin n → W) : Φ f ∈ P := by
  suffices ∀ (s : Finset (Fin n)) (g : Fin n → W), (∀ k ∉ s, g k ∈ S) → Φ g ∈ P from
    this Finset.univ f fun k hk ↦ absurd (Finset.mem_univ k) hk
  intro s; induction s using Finset.induction_on with
  | empty => exact fun g hg ↦ hbase g fun k ↦ hg k (Finset.notMem_empty k)
  | @insert i t hi ih =>
      intro g hg; have hgi : g i ∈ Submodule.span ℝ S := by rw [hspan]; trivial
      have hupd : Φ (Function.update g i (g i)) ∈ P := by
        refine Submodule.span_induction (fun x hx ↦ ih (Function.update g i x) fun k hk ↦ ?_)
          (by simp) (fun x y _ _ hx hy ↦ by rw [Φ.map_update_add]; exact P.add_mem hx hy)
          (fun c x _ hx ↦ by rw [Φ.map_update_smul]; exact P.smul_mem c hx) hgi
        obtain rfl | hki := eq_or_ne k i
        · simpa using hx
        · simpa [hki] using hg k fun hm ↦ hk ((Finset.mem_insert.mp hm).resolve_left hki)
      simpa using hupd

/-- Minimal `n`-partite tensor-product GPT `G^{⊗_min n}` for a polytope state space in `ℝ³`. -/
def GPT.minTensorGPTOfPolytope (G : GPT (Fin 3 → ℝ)) {m : ℕ} (v : Fin m → Fin 3 → ℝ)
    (hv : G.states = convexHull ℝ (Set.range v)) (n : ℕ) :
    GPT (⨂[ℝ] (_ : Fin n), Fin 3 → ℝ) where
  states := minTensorStates G n
  convex_states := convex_convexHull ℝ _
  compact_states := by
    let Vn : (Fin n → Fin m) → ⨂[ℝ] (_ : Fin n), Fin 3 → ℝ :=
      fun r ↦ tprodState (fun k ↦ v (r k))
    have heq : minTensorStates G n = convexHull ℝ (Set.range Vn) := by
      apply Set.Subset.antisymm
      · refine convexHull_min ?_ (convex_convexHull ℝ _)
        rintro _ ⟨f, hf, rfl⟩
        suffices ∀ (s : Finset (Fin n)) (g : Fin n → Fin 3 → ℝ),
            (∀ k, g k ∈ G.states) → (∀ k ∉ s, g k ∈ Set.range v) →
            tprodState g ∈ convexHull ℝ (Set.range Vn) from
          this Finset.univ f hf fun k hk ↦ absurd (Finset.mem_univ k) hk
        intro s; induction s using Finset.induction_on with
        | empty =>
            intro g _ hg; choose r hr using fun k ↦ hg k (Finset.notMem_empty k)
            exact subset_convexHull ℝ _ ⟨r, by simp [Vn, tprodState, hr]⟩
        | @insert i t hi ih =>
            intro g hg_st hg_out
            let L : (Fin 3 → ℝ) →ₗ[ℝ] ⨂[ℝ] (_ : Fin n), Fin 3 → ℝ :=
              (PiTensorProduct.tprod ℝ).toLinearMap g i
            have hsub : Set.range v ⊆ L ⁻¹' convexHull ℝ (Set.range Vn) := by
              rintro _ ⟨a, rfl⟩
              refine ih (Function.update g i (v a)) (fun k ↦ ?_) (fun k hk ↦ ?_)
              · obtain rfl | hki := eq_or_ne k i
                · rw [Function.update_self, hv]; exact subset_convexHull ℝ _ ⟨a, rfl⟩
                · simpa [hki] using hg_st k
              · obtain rfl | hki := eq_or_ne k i
                · simp
                · simpa [hki] using
                    hg_out k fun hm ↦ hk ((Finset.mem_insert.mp hm).resolve_left hki)
            have hmem :=
              convexHull_min hsub ((convex_convexHull ℝ _).linear_preimage L) (hv ▸ hg_st i)
            simpa [L, tprodState] using hmem
      · refine convexHull_min ?_ (convex_convexHull ℝ _)
        rintro _ ⟨r, rfl⟩
        exact subset_convexHull ℝ _ ⟨fun k ↦ v (r k),
          fun k ↦ hv ▸ subset_convexHull ℝ _ ⟨r k, rfl⟩, rfl⟩
    let b := Basis.piTensorProduct (fun _ : Fin n ↦ Pi.basisFun ℝ (Fin 3))
    rw [heq, (isInducing_piTensorFin3_equivFun n).isCompact_iff]
    change IsCompact (b.equivFun.toLinearMap '' convexHull ℝ (Set.range Vn))
    rw [LinearMap.image_convexHull, ← Set.range_comp]
    exact (Set.finite_range _).isCompact_convexHull (𝕜 := ℝ)
  nonempty_states := let ⟨ω₀, hω₀⟩ := G.nonempty_states
    ⟨tprodState (fun _ ↦ ω₀), subset_convexHull ℝ _ ⟨fun _ ↦ ω₀, fun _ ↦ hω₀, rfl⟩⟩
  unitEffect := tprodEffect (fun _ ↦ G.unitEffect)
  unitEffect_eq_one Ω hΩ := (minTensorStates_subset_maxTensorStates G n hΩ).1
  effects := {Φ | ∀ Ω ∈ minTensorStates G n, Φ Ω ∈ Set.Icc (0 : ℝ) 1}
  convex_effects Φ₁ h₁ Φ₂ h₂ a b ha hb hab Ω hΩ := by
    have p₁ := h₁ Ω hΩ; have p₂ := h₂ Ω hΩ
    exact ⟨by dsimp; nlinarith [p₁.1, p₂.1], by dsimp; nlinarith [p₁.2, p₂.2]⟩
  zero_mem_effects _ _ := ⟨le_rfl, zero_le_one⟩
  unitEffect_mem_effects Ω hΩ := by
    rw [(minTensorStates_subset_maxTensorStates G n hΩ).1]; exact ⟨zero_le_one, le_rfl⟩
  effect_mem_Icc _ hΦ Ω hΩ := hΦ Ω hΩ
  sub_mem_effects Φ hΦ Ω hΩ := by
    have p := hΦ Ω hΩ; change tprodEffect (fun _ ↦ G.unitEffect) Ω - Φ Ω ∈ Set.Icc (0 : ℝ) 1
    rw [(minTensorStates_subset_maxTensorStates G n hΩ).1]
    exact ⟨by linarith [p.2], by linarith [p.1]⟩

/-- `G.minTensorGPTOfPolytope v hv n` is a bona-fide `n`-partite composition of `G`. -/
theorem GPT.minTensorGPTOfPolytope_bonaFide (G : GPT (Fin 3 → ℝ)) {m : ℕ}
    (v : Fin m → Fin 3 → ℝ) (hv : G.states = convexHull ℝ (Set.range v)) (n : ℕ) :
    IsBonaFideNPartiteGPT G n (G.minTensorGPTOfPolytope v hv n) :=
  ⟨rfl, Set.Subset.rfl, minTensorStates_subset_maxTensorStates G n,
    convexHull_min (by rintro _ ⟨e, he, rfl⟩ Ω hΩ; exact
      (minTensorStates_subset_maxTensorStates G n hΩ).2 e he)
      (G.minTensorGPTOfPolytope v hv n).convex_effects⟩

/-- A channel `T : V →ₗ[ℝ] V` is a finite measure-and-prepare channel in `G` if there exist a
measurement `M` and normalized states `v` such that `T ω = ∑ a, (M a ω) • v a`. -/
def GPT.IsMeasurePrepare {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (G : GPT V) (T : V →ₗ[ℝ] V) : Prop :=
  ∃ (m : ℕ) (M : Fin m → Module.Dual ℝ V) (v : Fin m → V),
    G.IsMeasurement M ∧ (∀ a, v a ∈ G.states) ∧ ∀ ω, T ω = ∑ a, (M a ω) • v a
@[simp] lemma GPT.isMeasurePrepare_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] (G : GPT V) {T : V →ₗ[ℝ] V} :
    G.IsMeasurePrepare T ↔ ∃ (m : ℕ) (M : Fin m → Module.Dual ℝ V) (v : Fin m → V),
      G.IsMeasurement M ∧ (∀ a, v a ∈ G.states) ∧ ∀ ω, T ω = ∑ a, (M a ω) • v a := by rfl

/-- The `n`-fold tensor power of a measure-and-prepare channel maps `maxTensorStates G n` into
`minTensorStates G n`, hence lies in `Gn.channels` for every bona-fide `n`-partite `Gn`. -/
theorem GPT.IsMeasurePrepare.piTensorMap_mem_channels
    {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] {G : GPT V} {T : V →ₗ[ℝ] V}
    (hmp : G.IsMeasurePrepare T) (n : ℕ) [TopologicalSpace (⨂[ℝ] (_ : Fin n), V)]
    {Gn : GPT (⨂[ℝ] (_ : Fin n), V)} (hGn : IsBonaFideNPartiteGPT G n Gn) :
    PiTensorProduct.map (fun _ : Fin n ↦ T) ∈ Gn.channels := by
  rcases hmp with ⟨m, M, v, hM, hv, hT⟩
  rw [GPT.isMeasurement_iff] at hM; rcases hM with ⟨hM_eff, hM_sum⟩
  have hlin : PiTensorProduct.map (fun _ : Fin n ↦ T) = ∑ r : Fin n → Fin m,
      (tprodEffect (fun k ↦ M (r k))).smulRight (tprodState (fun k ↦ v (r k))) := by
    apply PiTensorProduct.ext; ext f
    simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod, LinearMap.sum_apply,
      LinearMap.smulRight_apply, tprodEffect_tprod, tprodState]
    have h1 : (PiTensorProduct.tprod ℝ fun k : Fin n ↦ T (f k)) =
        PiTensorProduct.tprod ℝ fun k : Fin n ↦ ∑ a : Fin m, (M a (f k)) • v a := by
      congr 1; ext k; exact hT (f k)
    rw [h1, MultilinearMap.map_sum]; exact Finset.sum_congr rfl fun r _ ↦ by
      simpa using (PiTensorProduct.tprod ℝ).map_smul_univ (fun k ↦ M (r k) (f k)) (fun k ↦ v (r k))
  rw [GPT.mem_channels_iff]; intro Ω hΩ
  have hΩ_max : Ω ∈ maxTensorStates G n := hGn.2.2.1 hΩ
  refine hGn.2.1 ?_; rw [hlin, LinearMap.sum_apply]
  have hsum_fn : ∑ r : Fin n → Fin m, tprodEffect (fun k ↦ M (r k)) =
      tprodEffect (fun _ : Fin n ↦ G.unitEffect) := by
    have hm := (tprodEffectMultilinear (V := V) n).map_sum (fun _ : Fin n ↦ M)
    simpa only [tprodEffectMultilinear_apply, hM_sum] using hm.symm
  have hw_sum : ∑ r : Fin n → Fin m, tprodEffect (fun k ↦ M (r k)) Ω = 1 := by
    rw [← LinearMap.sum_apply, hsum_fn, hΩ_max.1]
  exact (convex_convexHull ℝ
      {Ω | ∃ f : Fin n → V, (∀ k, f k ∈ G.states) ∧ Ω = tprodState f}).sum_mem
    (fun r _ ↦ (hΩ_max.2 _ fun k ↦ hM_eff (r k)).1) hw_sum fun r _ ↦
      subset_convexHull ℝ _ ⟨fun k ↦ v (r k), fun k ↦ hv (r k), rfl⟩

/-- If the effects taking value `1` on a state `ω ∈ G.states` span `V*`, then `ω^{⊗ n}` is an
extreme point of `maxTensorStates G n` (and hence of every bona-fide `n`-partite state space). -/
theorem extreme_tprod_in_maxTensorStates
    {V κ : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (b : Module.Basis κ ℝ V) (G : GPT V) {ω : V} (hω : ω ∈ G.states)
    (hspan : Submodule.span ℝ {e ∈ G.effects | e ω = 1} = ⊤) (n : ℕ) :
    tprodState (fun _ : Fin n ↦ ω) ∈ (maxTensorStates G n).extremePoints ℝ := by
  let Ω₀ := tprodState (fun _ : Fin n ↦ ω)
  have hΩ₀_mem : Ω₀ ∈ maxTensorStates G n :=
    minTensorStates_subset_maxTensorStates G n (subset_convexHull ℝ _ ⟨_, fun _ ↦ hω, rfl⟩)
  rw [mem_extremePoints_iff_left]
  refine ⟨hΩ₀_mem, fun Ω₁ hΩ₁ Ω₂ hΩ₂ ⟨c, d, hc, hd, hcd, hcomb⟩ ↦ ?_⟩
  let evalDiff : MultilinearMap (RingHom.id ℝ) (fun _ : Fin n ↦ Module.Dual ℝ V) ℝ :=
    (LinearMap.applyₗ (Ω₁ - Ω₀)).compMultilinearMap (tprodEffectMultilinear n)
  have hbase (e : Fin n → Module.Dual ℝ V) (he : ∀ k, e k ∈ {φ ∈ G.effects | φ ω = 1}) :
      evalDiff e = 0 := by
    have h0 : tprodEffect e Ω₀ = 1 := by simp [Ω₀, fun k ↦ (he k).2]
    have h1 := (hΩ₁.2 e fun k ↦ (he k).1).2; have h2 := (hΩ₂.2 e fun k ↦ (he k).1).2
    have hlin : c * tprodEffect e Ω₁ + d * tprodEffect e Ω₂ = 1 := by
      have := congrArg (tprodEffect e) hcomb; simpa [map_add, map_smul, fun k ↦ (he k).2] using this
    have heq1 : tprodEffect e Ω₁ = 1 := by nlinarith
    simp [evalDiff, map_sub, heq1, h0]
  have hall_zero (e : Fin n → Module.Dual ℝ V) : evalDiff e = 0 :=
    (Submodule.mem_bot ℝ).mp <| multilinear_mem_subspace_of_span evalDiff hspan
      (⊥ : Submodule ℝ ℝ) (fun f hf ↦ (Submodule.mem_bot ℝ).mpr (hbase f hf)) e
  let bn := Basis.piTensorProduct (fun _ : Fin n ↦ b)
  have hrepr : bn.repr (Ω₁ - Ω₀) = 0 := by
    ext p; have hcoord : bn.coord p = tprodEffect (fun k ↦ b.coord (p k)) :=
      PiTensorProduct.ext <| MultilinearMap.ext fun f ↦ by
        simp [bn, Module.Basis.coord_apply, Basis.piTensorProduct_repr_tprod_apply]
    change bn.coord p (Ω₁ - Ω₀) = 0; rw [hcoord]; exact hall_zero _
  exact sub_eq_zero.mp (bn.repr.map_eq_zero_iff.mp hrepr)

private lemma eq_of_convex_comb_mem_extremePoints {W ι : Type*} [AddCommGroup W] [Module ℝ W]
    {S : Set W} (hconv : Convex ℝ S) {x : W} (hx : x ∈ S.extremePoints ℝ)
    {t : Finset ι} {w : ι → ℝ} {z : ι → W}
    (hw_nn : ∀ i ∈ t, 0 ≤ w i) (hw_sum : ∑ i ∈ t, w i = 1) (hz : ∀ i ∈ t, z i ∈ S)
    (hcomb : ∑ i ∈ t, w i • z i = x) {i₀ : ι} (hi₀ : i₀ ∈ t) (hw_pos : 0 < w i₀) :
    z i₀ = x := by
  classical
  let b := ∑ j ∈ t.erase i₀, w j
  have hrem_eq : w i₀ + b = 1 := by dsimp [b]; rwa [Finset.add_sum_erase _ _ hi₀]
  have hrem_nn : 0 ≤ b := Finset.sum_nonneg fun j hj ↦ hw_nn j (Finset.mem_of_mem_erase hj)
  by_cases hrem0 : b = 0
  · have hw1 : w i₀ = 1 := by linarith
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦
      hw_nn j (Finset.mem_of_mem_erase hj)).mp hrem0
    rw [← Finset.add_sum_erase _ _ hi₀, hw1, one_smul,
      Finset.sum_eq_zero (fun j hj ↦ by rw [hall0 j hj, zero_smul]), add_zero] at hcomb
    exact hcomb
  · have hb_pos : 0 < b := lt_of_le_of_ne hrem_nn (Ne.symm hrem0)
    let y := ∑ j ∈ t.erase i₀, (w j / b) • z j
    have hdiv_sum : ∑ j ∈ t.erase i₀, w j / b = 1 := by
      simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul, mul_inv_cancel₀ hrem0]
    have hy_mem : y ∈ S := hconv.sum_mem
      (fun j hj ↦ div_nonneg (hw_nn j (Finset.mem_of_mem_erase hj)) (le_of_lt hb_pos))
      hdiv_sum (fun j hj ↦ hz j (Finset.mem_of_mem_erase hj))
    have hseg_eq : w i₀ • z i₀ + b • y = x := by
      dsimp [y]; rw [Finset.smul_sum]
      rw [Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, mul_div_cancel₀ _ hrem0],
        Finset.add_sum_erase t (fun j ↦ w j • z j) hi₀, hcomb]
    exact (mem_extremePoints_iff_left.mp hx).2 (z i₀) (hz i₀ hi₀) y hy_mem
      ⟨w i₀, b, hw_pos, hb_pos, hrem_eq, hseg_eq⟩

/-- General `n`-partite asymptotic Birkhoff-violation criterion: if a measure-and-prepare channel
`T` fixes `ωm` and merges two distinct extreme-determined states `ω₁ ≠ ω₂` onto `ω₁`, then for
every `n ≥ 1` and every bona-fide `n`-partite composition `Gn`, `T^{⊗ n}` is bistochastic on
`ωm^{⊗ n}` yet does not belong to `Gn.raReChannels`. -/
theorem GPT.nPartite_birkhoff_violation
    {G : GPT (Fin 3 → ℝ)} {ωm ω₁ ω₂ : Fin 3 → ℝ} {T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)}
    (hω₁ : ω₁ ∈ G.states) (hω₂ : ω₂ ∈ G.states) (hne : ω₁ ≠ ω₂)
    (hspan₁ : Submodule.span ℝ {e ∈ G.effects | e ω₁ = 1} = ⊤)
    (hmp : G.IsMeasurePrepare T) (hfix : T ωm = ωm) (hT₁ : T ω₁ = ω₁) (hT₂ : T ω₂ = ω₁)
    (n : ℕ) [NeZero n] [TopologicalSpace (⨂[ℝ] (_ : Fin n), Fin 3 → ℝ)]
    {Gn : GPT (⨂[ℝ] (_ : Fin n), Fin 3 → ℝ)} (hGn : IsBonaFideNPartiteGPT G n Gn) :
    PiTensorProduct.map (fun _ : Fin n ↦ T) ∈
      Gn.biStoChannels (tprodState (fun _ : Fin n ↦ ωm)) ∧
    PiTensorProduct.map (fun _ : Fin n ↦ T) ∉ Gn.raReChannels := by
  let Tn := PiTensorProduct.map (fun _ : Fin n ↦ T)
  refine ⟨(GPT.mem_biStoChannels_iff _).mpr ⟨hmp.piTensorMap_mem_channels n hGn,
    by simp [tprodState, hfix]⟩, fun hraRe ↦ ?_⟩
  let Ω₁ := tprodState (fun _ : Fin n ↦ ω₁); let Ω₂ := tprodState (fun _ : Fin n ↦ ω₂)
  have hΩ_ne : Ω₁ ≠ Ω₂ := fun heq ↦ by
    obtain ⟨c, hc⟩ : ∃ c : Fin 3, ω₁ c ≠ ω₂ c := Function.ne_iff.mp hne
    let φ : Fin n → Module.Dual ℝ (Fin 3 → ℝ) :=
      Function.update (fun _ ↦ G.unitEffect) (0 : Fin n) (LinearMap.proj (R := ℝ) c)
    have hev (ω : Fin 3 → ℝ) (hω : ω ∈ G.states) :
        tprodEffect φ (tprodState fun _ ↦ ω) = ω c := by
      rw [tprodEffect_tprodState, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin n))]
      have hrest : ∏ k ∈ Finset.univ.erase (0 : Fin n), φ k ω = 1 :=
        Finset.prod_eq_one fun k hk ↦ by
          simp [φ, Finset.ne_of_mem_erase hk, G.unitEffect_eq_one ω hω]
      simp [φ, hrest]
    exact hc ((hev ω₁ hω₁).symm.trans ((congrArg (tprodEffect φ) heq).trans (hev ω₂ hω₂)))
  have hΩ₁_mem : Ω₁ ∈ Gn.states := hGn.2.1 (subset_convexHull ℝ _ ⟨fun _ ↦ ω₁, fun _ ↦ hω₁, rfl⟩)
  have hΩ₂_mem : Ω₂ ∈ Gn.states := hGn.2.1 (subset_convexHull ℝ _ ⟨fun _ ↦ ω₂, fun _ ↦ hω₂, rfl⟩)
  have hΩ₁_max_ext := extreme_tprod_in_maxTensorStates (Pi.basisFun ℝ (Fin 3)) G hω₁ hspan₁ n
  have hΩ₁_ext : Ω₁ ∈ Gn.states.extremePoints ℝ := by
    rw [mem_extremePoints_iff_left] at hΩ₁_max_ext ⊢
    exact ⟨hΩ₁_mem, fun u hu v hv hseg ↦ hΩ₁_max_ext.2 u (hGn.2.2.1 hu) v (hGn.2.2.1 hv) hseg⟩
  rw [GPT.raReChannels_def] at hraRe
  have hmem_ch := Set.ext_iff.mp (convexHull_eq (R := ℝ) (s := Gn.reversibleChannels))
    (PiTensorProduct.map fun _ : Fin n ↦ T)
  rw [hmem_ch] at hraRe
  rcases hraRe with ⟨ι, t, w, R, hw_nn, hw_sum, hR_rev, hcm⟩
  rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum] at hcm
  have hex_pos : ∃ i₀ ∈ t, 0 < w i₀ := by
    by_contra! hall; linarith [Finset.sum_eq_zero fun i hi ↦ le_antisymm (hall i hi) (hw_nn i hi)]
  obtain ⟨i₀, hi₀, hw_pos⟩ := hex_pos
  have happ {ω : Fin 3 → ℝ} (hT : T ω = ω₁) :
      ∑ i ∈ t, w i • (R i (tprodState fun _ ↦ ω)) = Ω₁ := by
    simpa [Tn, Ω₁, tprodState, hT] using LinearMap.congr_fun hcm (tprodState fun _ ↦ ω)
  have hR_ch (i : ι) (hi : i ∈ t) : Set.MapsTo (R i) Gn.states Gn.states :=
    (GPT.mem_channels_iff _).mp (Gn.reversibleChannels_subset_channels (hR_rev i hi))
  have hR₁ : R i₀ Ω₁ = Ω₁ := eq_of_convex_comb_mem_extremePoints Gn.convex_states hΩ₁_ext
    hw_nn hw_sum (fun i hi ↦ hR_ch i hi hΩ₁_mem) (happ hT₁) hi₀ hw_pos
  have hR₂ : R i₀ Ω₂ = Ω₁ := eq_of_convex_comb_mem_extremePoints Gn.convex_states hΩ₁_ext
    hw_nn hw_sum (fun i hi ↦ hR_ch i hi hΩ₂_mem) (happ hT₂) hi₀ hw_pos
  exact hΩ_ne ((Gn.injective_of_mem_reversibleChannels (hR_rev i₀ hi₀)) (hR₁.trans hR₂.symm))

/-! ### Theorem 2: Asymptotic Birkhoff Violation in the Square-Bit Model -/

lemma squareBit_span_vertex_zero_effects :
    Submodule.span ℝ {e ∈ squareBitGPT.effects | e (squareBitVertex 0) = 1} = ⊤ := by
  rw [eq_top_iff]; intro φ _
  have he (i : Fin 6) (hi : squareBitExtremeEffect i (squareBitVertex 0) = 1) :
      squareBitExtremeEffect i ∈
        Submodule.span ℝ {e ∈ squareBitGPT.effects | e (squareBitVertex 0) = 1} :=
    Submodule.subset_span
      ⟨by simpa [squareBitGPT_effects] using squareBitExtremeEffect_mem_effects i, hi⟩
  have hφ : φ = (2 * φ (Pi.single 0 1)) • squareBitExtremeEffect 2 +
      (2 * φ (Pi.single 1 1)) • squareBitExtremeEffect 1 +
      (φ (Pi.single 2 1) - φ (Pi.single 0 1) - φ (Pi.single 1 1)) • squareBitExtremeEffect 5 := by
    apply LinearMap.ext; intro ω
    have hω : ω = ω 0 • Pi.single 0 1 + ω 1 • Pi.single 1 1 + ω 2 • Pi.single 2 1 := by
      ext k; fin_cases k <;> simp
    (conv_lhs => rw [hω]); simp; ring
  rw [hφ]
  exact Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (he 2 (by simp; norm_num)))
    (Submodule.smul_mem _ _ (he 1 (by simp; norm_num))))
    (Submodule.smul_mem _ _ (he 5 (by simp)))

/-- Concrete minimal `n`-partite tensor-product GPT `S_□^{⊗_min n}` of the square-bit model. -/
def squareBitMinTensorGPT (n : ℕ) : GPT (⨂[ℝ] (_ : Fin n), Fin 3 → ℝ) :=
  squareBitGPT.minTensorGPTOfPolytope squareBitVertex
    (squareBitGPT_states.trans squareBitStates_def) n
/-- `squareBitMinTensorGPT n` is a bona-fide `n`-partite composition of `squareBitGPT`. -/
theorem squareBitMinTensorGPT_bonaFide (n : ℕ) :
    IsBonaFideNPartiteGPT squareBitGPT n (squareBitMinTensorGPT n) :=
  squareBitGPT.minTensorGPTOfPolytope_bonaFide squareBitVertex
    (squareBitGPT_states.trans squareBitStates_def) n
/-- For every `n ≥ 1` and every bona-fide `n`-partite composition `Gn` of `squareBitGPT`, the
`n`-fold tensor power `squareBitBirkhoffWitness^{⊗ n}` is bistochastic on `ωₘ^{⊗ n}` yet does not
belong to `Gn.raReChannels`. -/
theorem squareBitBirkhoffWitness_asymptotic_violation (n : ℕ) [NeZero n]
    [TopologicalSpace (⨂[ℝ] (_ : Fin n), Fin 3 → ℝ)] (Gn : GPT (⨂[ℝ] (_ : Fin n), Fin 3 → ℝ))
    (hGn : IsBonaFideNPartiteGPT squareBitGPT n Gn) :
    PiTensorProduct.map (fun _ : Fin n ↦ squareBitBirkhoffWitness) ∈
      Gn.biStoChannels (tprodState (fun _ : Fin n ↦ squareBitMixedState)) ∧
    PiTensorProduct.map (fun _ : Fin n ↦ squareBitBirkhoffWitness) ∉ Gn.raReChannels :=
  GPT.nPartite_birkhoff_violation (ω₁ := squareBitVertex 0) (ω₂ := squareBitVertex 1)
    (by rw [squareBitGPT_states]; exact squareBitVertex_mem_states 0)
    (by rw [squareBitGPT_states]; exact squareBitVertex_mem_states 1)
    (by intro h; have := congrFun h 1; norm_num at this) squareBit_span_vertex_zero_effects
    ⟨2, squareBitM24, ![squareBitVertex 0, squareBitVertex 2], squareBitM24_isMeasurement,
      fun a ↦ by
        fin_cases a <;> (dsimp; rw [squareBitGPT_states]; exact squareBitVertex_mem_states _),
      fun ω ↦ by rw [Fin.sum_univ_two, squareBitBirkhoffWitness_measure_and_prepare]; rfl⟩
    (((GPT.mem_biStoChannels_iff _).mp squareBitBirkhoffWitness_mem_biSto).2)
    (by ext j; fin_cases j <;> simp) (by ext j; fin_cases j <;> simp) n hGn

/-- Asymptotic Birkhoff violation in `squareBitGPT`: there exists a bistochastic channel `T` whose
`n`-fold tensor power is bistochastic yet outside `Gn.raReChannels` for every `n ≥ 1` and every
bona-fide `n`-partite composition `Gn` (including `squareBitMinTensorGPT n`). -/
theorem squareBit_asymptotic_birkhoff_violation :
    ∃ T ∈ squareBitGPT.biStoChannels squareBitMixedState,
      ∀ (n : ℕ) [NeZero n],
        (∀ [TopologicalSpace (⨂[ℝ] (_ : Fin n), Fin 3 → ℝ)]
          (Gn : GPT (⨂[ℝ] (_ : Fin n), Fin 3 → ℝ)),
          IsBonaFideNPartiteGPT squareBitGPT n Gn →
          PiTensorProduct.map (fun _ : Fin n ↦ T) ∈
            Gn.biStoChannels (tprodState (fun _ : Fin n ↦ squareBitMixedState)) ∧
          PiTensorProduct.map (fun _ : Fin n ↦ T) ∉ Gn.raReChannels) ∧
        PiTensorProduct.map (fun _ : Fin n ↦ T) ∉ (squareBitMinTensorGPT n).raReChannels :=
  ⟨squareBitBirkhoffWitness, squareBitBirkhoffWitness_mem_biSto, fun n _ ↦
    ⟨fun Gn hGn ↦ squareBitBirkhoffWitness_asymptotic_violation n Gn hGn,
      (squareBitBirkhoffWitness_asymptotic_violation n _ (squareBitMinTensorGPT_bonaFide n)).2⟩⟩

end Papers.arxiv_2406_08803
