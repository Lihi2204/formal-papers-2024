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
public import Papers.arxiv_2406_08803.AsymptoticBirkhoff

import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Maximal Tensor GPTs and Evengon Asymptotic Birkhoff Violation (`Appendix C`)

This module formalizes the maximal `n`-partite tensor-product GPT construction `G^{⊗_max n}`
(`Appendix C`), its instantiation `squareBitMaxTensorGPT` for `Theorem 2`, and the family of
symmetric evengon general probabilistic theories `S_{2k}` (`k ≥ 2`) in `ℝ³` together with their
asymptotic Birkhoff violation across all bona-fide multipartite compositions (`Appendix C,
Theorem`).

## Main declarations

- `Papers.«arxiv-2406.08803».sepEffectCone`, `maxTensorEffectInterval`,
  `GPT.maxTensorGPTOfSpanningEffects`, `squareBitMaxTensorGPT`,
  `squareBitMaxTensorGPT_asymptotic_birkhoff_violation`: concrete maximal `n`-partite GPT
  composition (`⊗_max`) and maximal square-bit instantiation of `Theorem 2`.
- `Papers.«arxiv-2406.08803».evengonAngle`, `evengonVertex`, `evengonMixedState`, `evengonStates`,
  `evengonAntipode`, `evengonMixedState_eq_antipodal_avg`, `evengonMixedState_eq_avg`:
  extreme points, antipodal pairs, and completely mixed state of `S_{2k}`.
- `Papers.«arxiv-2406.08803».evengonGPT`, `evengonGPT_isNoRestriction`, `evengonFacetEffect`,
  `evengonFacetEffect_mem_effects`, `evengonGPT_span_states`: no-restriction GPT instance and facet
  effects of `S_{2k}` (`k ≥ 2`).
- `Papers.«arxiv-2406.08803».evengonBirkhoffWitness`, `evengonBirkhoffWitness_mem_biSto`,
  `evengonMinTensorGPT`, `evengonMaxTensorGPT`, `evengonBirkhoffWitness_asymptotic_violation`,
  `evengon_asymptotic_birkhoff_violation`: `Appendix C` asymptotic Birkhoff-violation theorem.

## Source correspondence & errata

- `Manuscript.tex` (`arXiv:2406.08803v1`), `Appendix C`
  (lines 1221--1268 and Figure `fig4`).
- Errata: None.
-/

public noncomputable section

namespace Papers.arxiv_2406_08803

open scoped TensorProduct NNReal

/-! ### Maximal `n`-Partite Tensor-Product GPT Construction (`⊗_max`, Appendix C) -/

section MaxTensor

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

/-- Positive separable effect cone generated over `ℝ≥0` by `n`-partite product effects. -/
def sepEffectCone (G : GPT V) (n : ℕ) : Submodule ℝ≥0 (Module.Dual ℝ (⨂[ℝ] (_ : Fin n), V)) :=
  Submodule.span ℝ≥0 {Φ | ∃ e : Fin n → Module.Dual ℝ V, (∀ k, e k ∈ G.effects) ∧ Φ = tprodEffect e}

/-- Separable effect interval `[0, u^{⊗ n}]` in `sepEffectCone`, forming the effect space of the
maximal tensor product `⊗_max` without entangled effects. -/
def maxTensorEffectInterval (G : GPT V) (n : ℕ) : Set (Module.Dual ℝ (⨂[ℝ] (_ : Fin n), V)) :=
  {Φ | Φ ∈ sepEffectCone G n ∧ tprodEffect (fun _ ↦ G.unitEffect) - Φ ∈ sepEffectCone G n}

private lemma tprodEffect_mem_maxTensorEffectInterval {G : GPT V} {n : ℕ}
    {e : Fin n → Module.Dual ℝ V} (he : ∀ k, e k ∈ G.effects) :
    tprodEffect e ∈ maxTensorEffectInterval G n := by
  refine ⟨Submodule.subset_span ⟨e, he, rfl⟩, ?_⟩
  suffices ∀ s : Finset (Fin n),
      tprodEffect (fun k ↦ if k ∈ s then G.unitEffect else e k) - tprodEffect e ∈
        sepEffectCone G n by simpa using this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
      let g : Fin n → Module.Dual ℝ V := fun k ↦ if k ∈ t then G.unitEffect else e k
      have hg1 : (fun k ↦ if k ∈ insert i t then G.unitEffect else e k) =
          Function.update g i G.unitEffect := by ext k; by_cases hk : k = i <;> simp [g, hk]
      have hg2 : g = Function.update g i (e i) := by
        ext k; obtain rfl | hk := eq_or_ne k i
        · simp [g, hi]
        · simp [g, hk]
      have hsub : tprodEffect (Function.update g i G.unitEffect) - tprodEffect g =
          tprodEffect (Function.update g i (G.unitEffect - e i)) := by
        conv_lhs => rhs; rw [hg2]
        simp_rw [← tprodEffectMultilinear_apply]
        exact ((tprodEffectMultilinear n).map_update_sub g i G.unitEffect (e i)).symm
      have heq : tprodEffect (fun k ↦ if k ∈ insert i t then G.unitEffect else e k) -
          tprodEffect e = tprodEffect (Function.update g i (G.unitEffect - e i)) +
            (tprodEffect g - tprodEffect e) := by rw [hg1, ← hsub]; abel
      rw [heq]
      refine (sepEffectCone G n).add_mem (Submodule.subset_span ⟨_, fun k ↦ ?_, rfl⟩) ih
      obtain rfl | hk := eq_or_ne k i
      · simpa using G.sub_mem_effects (e k) (he k)
      · simp only [Function.update_of_ne hk, g]; split_ifs
        · exact G.unitEffect_mem_effects
        · exact he k

end MaxTensor

/-- Maximal `n`-partite tensor-product GPT `G^{⊗_max n}` when `G.effects` spans `V*`. -/
def GPT.maxTensorGPTOfSpanningEffects (G : GPT (Fin 3 → ℝ))
    (hspan : Submodule.span ℝ G.effects = ⊤) (n : ℕ) :
    GPT (⨂[ℝ] (_ : Fin n), Fin 3 → ℝ) where
  states := maxTensorStates G n
  convex_states := convex_maxTensorStates G n
  compact_states := by
    let b := Basis.piTensorProduct (fun _ : Fin n ↦ Pi.basisFun ℝ (Fin 3))
    rw [(isInducing_piTensorFin3_equivFun n).isCompact_iff]
    change IsCompact (b.equivFun.toEquiv '' maxTensorStates G n)
    rw [b.equivFun.toEquiv.image_eq_preimage_symm]
    have hclosed : IsClosed (b.equivFun.symm ⁻¹' maxTensorStates G n) := by
      have hset : b.equivFun.symm ⁻¹' maxTensorStates G n =
          {x | (tprodEffect (fun _ ↦ G.unitEffect) ∘ₗ b.equivFun.symm.toLinearMap) x = 1} ∩
          ⋂ (e : Fin n → Module.Dual ℝ (Fin 3 → ℝ)) (_ : ∀ k, e k ∈ G.effects),
            (tprodEffect e ∘ₗ b.equivFun.symm.toLinearMap) ⁻¹' Set.Icc (0 : ℝ) 1 := by
        ext x; simp
      rw [hset]
      exact (isClosed_eq (LinearMap.continuous_of_finiteDimensional _) continuous_const).inter <|
        isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
          isClosed_Icc.preimage (LinearMap.continuous_of_finiteDimensional _)
    let Eprod : Set (Module.Dual ℝ (⨂[ℝ] (_ : Fin n), Fin 3 → ℝ)) :=
      {Φ | ∃ e : Fin n → Module.Dual ℝ (Fin 3 → ℝ), (∀ k, e k ∈ G.effects) ∧ Φ = tprodEffect e}
    have hbdd_span {Ψ} (hΨ : Ψ ∈ Submodule.span ℝ Eprod) :
        ∃ B : ℝ, ∀ Ω ∈ maxTensorStates G n, |Ψ Ω| ≤ B := by
      refine Submodule.span_induction ?_ ⟨0, fun _ _ ↦ by simp⟩ ?_ ?_ hΨ
      · rintro _ ⟨e, he, rfl⟩
        exact ⟨1, fun Ω hΩ ↦ abs_le.mpr
          ⟨by linarith [((mem_maxTensorStates_iff.mp hΩ).2 e he).1],
            ((mem_maxTensorStates_iff.mp hΩ).2 e he).2⟩⟩
      · rintro _ _ _ _ ⟨B₁, h₁⟩ ⟨B₂, h₂⟩
        exact ⟨B₁ + B₂, fun Ω hΩ ↦ (abs_add_le _ _).trans (add_le_add (h₁ Ω hΩ) (h₂ Ω hΩ))⟩
      · rintro c _ _ ⟨B, hB⟩
        exact ⟨|c| * B, fun Ω hΩ ↦ by
          simpa [abs_mul] using mul_le_mul_of_nonneg_left (hB Ω hΩ) (abs_nonneg c)⟩
    have hcoord_bdd (p : Fin n → Fin 3) :
        ∃ B : ℝ, ∀ Ω ∈ maxTensorStates G n, |b.equivFun Ω p| ≤ B := by
      have hcoord_eq : b.coord p = tprodEffect (fun k ↦ LinearMap.proj (R := ℝ) (p k)) := by
        apply PiTensorProduct.ext; ext f
        simp [b, Module.Basis.coord_apply, Basis.piTensorProduct_repr_tprod_apply]
      have hmem_span : b.coord p ∈ Submodule.span ℝ Eprod := by
        rw [hcoord_eq, ← tprodEffectMultilinear_apply]
        exact multilinear_mem_subspace_of_span (tprodEffectMultilinear n) hspan
          (Submodule.span ℝ Eprod)
          (fun e he ↦ Submodule.subset_span ⟨e, he, tprodEffectMultilinear_apply e⟩) _
      exact hbdd_span hmem_span
    choose B hB using hcoord_bdd
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun p ↦ isCompact_Icc (a := -B p) (b := B p)) hclosed fun x hx p _ ↦ ?_
    have h := abs_le.mp (hB p (b.equivFun.symm x) hx)
    rwa [b.equivFun.apply_symm_apply] at h
  nonempty_states :=
    let ⟨ω₀, hω₀⟩ := G.nonempty_states
    ⟨tprodState (fun _ ↦ ω₀), minTensorStates_subset_maxTensorStates G n <| by
      rw [minTensorStates_def]; exact subset_convexHull ℝ _ ⟨fun _ ↦ ω₀, fun _ ↦ hω₀, rfl⟩⟩
  unitEffect := tprodEffect (fun _ ↦ G.unitEffect)
  unitEffect_eq_one _ hΩ := (mem_maxTensorStates_iff.mp hΩ).1
  effects := maxTensorEffectInterval G n
  convex_effects Φ₁ h₁ Φ₂ h₂ a b ha hb hab := by
    let a' : ℝ≥0 := ⟨a, ha⟩; let b' : ℝ≥0 := ⟨b, hb⟩
    refine ⟨(sepEffectCone G n).add_mem ((sepEffectCone G n).smul_mem a' h₁.1)
      ((sepEffectCone G n).smul_mem b' h₂.1), ?_⟩
    have hsub : tprodEffect (fun _ ↦ G.unitEffect) - (a • Φ₁ + b • Φ₂) =
        a' • (tprodEffect (fun _ ↦ G.unitEffect) - Φ₁) +
        b' • (tprodEffect (fun _ ↦ G.unitEffect) - Φ₂) := by
      apply LinearMap.ext; intro Ω
      have ha' : (a' : ℝ) = a := rfl; have hb' : (b' : ℝ) = b := rfl
      simp only [NNReal.smul_def, ha', hb', LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul]
      linear_combination -tprodEffect (fun _ ↦ G.unitEffect) Ω * hab
    rw [hsub]
    exact (sepEffectCone G n).add_mem ((sepEffectCone G n).smul_mem a' h₁.2)
      ((sepEffectCone G n).smul_mem b' h₂.2)
  zero_mem_effects := ⟨(sepEffectCone G n).zero_mem, by
    simpa using (tprodEffect_mem_maxTensorEffectInterval (n := n)
      fun _ ↦ G.unitEffect_mem_effects).1⟩
  unitEffect_mem_effects := tprodEffect_mem_maxTensorEffectInterval fun _ ↦ G.unitEffect_mem_effects
  effect_mem_Icc Φ hΦ Ω hΩ := by
    have hΩ' := mem_maxTensorStates_iff.mp hΩ
    have hcone_nn {Ψ} (hΨ : Ψ ∈ sepEffectCone G n) : 0 ≤ Ψ Ω :=
      Submodule.span_induction (fun _ ⟨e, he, hEq⟩ ↦ hEq ▸ (hΩ'.2 e he).1) (by simp)
        (fun _ _ _ _ h1 h2 ↦ by simp only [LinearMap.add_apply]; linarith)
        (fun c _ _ h1 ↦ mul_nonneg c.2 h1) hΨ
    have h2 := hcone_nn hΦ.2; simp only [LinearMap.sub_apply, hΩ'.1] at h2
    exact ⟨hcone_nn hΦ.1, by linarith⟩
  sub_mem_effects Φ hΦ := ⟨hΦ.2, by simpa using hΦ.1⟩

/-- `G.maxTensorGPTOfSpanningEffects hspan n` is a bona-fide `n`-partite composition of `G`. -/
theorem GPT.maxTensorGPTOfSpanningEffects_bonaFide (G : GPT (Fin 3 → ℝ))
    (hspan : Submodule.span ℝ G.effects = ⊤) (n : ℕ) :
    IsBonaFideNPartiteGPT G n (G.maxTensorGPTOfSpanningEffects hspan n) := by
  rw [isBonaFideNPartiteGPT_iff, maxTensorEffects_def]
  exact ⟨rfl, minTensorStates_subset_maxTensorStates G n, Set.Subset.rfl,
    convexHull_min (by rintro _ ⟨e, he, rfl⟩; exact tprodEffect_mem_maxTensorEffectInterval he)
      (G.maxTensorGPTOfSpanningEffects hspan n).convex_effects⟩

private lemma squareBit_span_effects_eq_top : Submodule.span ℝ squareBitGPT.effects = ⊤ :=
  eq_top_iff.mpr <| (eq_top_iff.mp squareBit_span_vertex_zero_effects).trans
    (Submodule.span_mono fun _ h ↦ h.1)

/-- Concrete maximal `n`-partite tensor-product GPT `S_□^{⊗_max n}` of the square-bit model. -/
def squareBitMaxTensorGPT (n : ℕ) : GPT (⨂[ℝ] (_ : Fin n), Fin 3 → ℝ) :=
  squareBitGPT.maxTensorGPTOfSpanningEffects squareBit_span_effects_eq_top n

/-- `squareBitMaxTensorGPT n` is a bona-fide `n`-partite composition of `squareBitGPT`. -/
theorem squareBitMaxTensorGPT_bonaFide (n : ℕ) :
    IsBonaFideNPartiteGPT squareBitGPT n (squareBitMaxTensorGPT n) :=
  squareBitGPT.maxTensorGPTOfSpanningEffects_bonaFide squareBit_span_effects_eq_top n

/-- Asymptotic Birkhoff violation on the maximal tensor-product GPT `S_□^{⊗_max n}`. -/
theorem squareBitMaxTensorGPT_asymptotic_birkhoff_violation (n : ℕ) [NeZero n] :
    PiTensorProduct.map (fun _ : Fin n ↦ squareBitBirkhoffWitness) ∈
      (squareBitMaxTensorGPT n).biStoChannels
        (tprodState (fun _ : Fin n ↦ squareBitMixedState)) ∧
    PiTensorProduct.map (fun _ : Fin n ↦ squareBitBirkhoffWitness) ∉
      (squareBitMaxTensorGPT n).raReChannels :=
  squareBitBirkhoffWitness_asymptotic_violation n _ (squareBitMaxTensorGPT_bonaFide n)

/-! ### Symmetric Evengon Models `S_{2k}` (`k ≥ 2`) and Asymptotic Birkhoff Violation -/

/-- Polar angle `θ_i = π (i + 1) / k` of the `i`-th extreme state of `S_{2k}` (0-indexed). -/
def evengonAngle (k : ℕ) (i : Fin (2 * k)) : ℝ :=
  Real.pi * ((i : ℝ) + 1) / k

/-- The `i`-th extreme state `ω_{i+1} = (cos(π(i+1)/k), sin(π(i+1)/k), 1)^T` of `S_{2k}`. -/
def evengonVertex (k : ℕ) (i : Fin (2 * k)) : Fin 3 → ℝ :=
  ![Real.cos (evengonAngle k i), Real.sin (evengonAngle k i), 1]

@[simp] lemma evengonVertex_apply_zero (k : ℕ) (i : Fin (2 * k)) :
    evengonVertex k i 0 = Real.cos (evengonAngle k i) := by rfl

@[simp] lemma evengonVertex_apply_one (k : ℕ) (i : Fin (2 * k)) :
    evengonVertex k i 1 = Real.sin (evengonAngle k i) := by rfl

@[simp] lemma evengonVertex_apply_two (k : ℕ) (i : Fin (2 * k)) :
    evengonVertex k i 2 = 1 := by rfl

/-- Completely mixed state `ω_m = (0, 0, 1)^T` of `S_{2k}`. -/
def evengonMixedState : Fin 3 → ℝ := ![0, 0, 1]

@[simp] lemma evengonMixedState_apply_zero : evengonMixedState 0 = 0 := by rfl
@[simp] lemma evengonMixedState_apply_one : evengonMixedState 1 = 0 := by rfl
@[simp] lemma evengonMixedState_apply_two : evengonMixedState 2 = 1 := by rfl

/-- Normalized state space `S_{2k} = conv {ω_1, ..., ω_{2k}}`. -/
def evengonStates (k : ℕ) : Set (Fin 3 → ℝ) :=
  convexHull ℝ (Set.range (evengonVertex k))

lemma evengonStates_def (k : ℕ) :
    evengonStates k = convexHull ℝ (Set.range (evengonVertex k)) := by rfl

lemma evengonVertex_mem_states {k : ℕ} (i : Fin (2 * k)) :
    evengonVertex k i ∈ evengonStates k :=
  subset_convexHull ℝ _ ⟨i, rfl⟩

/-- Antipodal vertex index `i ± k` in `Fin (2 * k)`. -/
def evengonAntipode {k : ℕ} (i : Fin (2 * k)) : Fin (2 * k) :=
  ⟨if i.val < k then i.val + k else i.val - k, by have := i.isLt; split_ifs <;> omega⟩

lemma evengonAntipode_involutive {k : ℕ} : Function.Involutive (@evengonAntipode k) := by
  intro i; have := i.isLt; ext; dsimp [evengonAntipode]; split_ifs <;> omega

/-- Antipodal mixture identity `ω_m = (1/2)(ω_i + ω_{i+k})` in `S_{2k}`. -/
theorem evengonMixedState_eq_antipodal_avg {k : ℕ} (i : Fin (2 * k)) :
    (1 / 2 : ℝ) • (evengonVertex k i + evengonVertex k (evengonAntipode i)) =
      evengonMixedState := by
  have hi_lt := i.isLt
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hi : i.val < k
  · have hang : evengonAngle k (evengonAntipode i) = evengonAngle k i + Real.pi := by
      simp only [evengonAngle, evengonAntipode, hi, ↓reduceIte, Nat.cast_add]; field_simp; ring
    ext j
    (fin_cases j <;>
      simp [evengonVertex, evengonMixedState, hang, Real.cos_add_pi, Real.sin_add_pi])
    norm_num
  · have hang : evengonAngle k i = evengonAngle k (evengonAntipode i) + Real.pi := by
      simp only [evengonAngle, evengonAntipode, hi, ↓reduceIte, Nat.cast_sub (Nat.le_of_not_lt hi)]
      field_simp; ring
    ext j
    (fin_cases j <;>
      simp [evengonVertex, evengonMixedState, hang, Real.cos_add_pi, Real.sin_add_pi])
    norm_num

/-- `evengonMixedState` equals the uniform average `(1/(2k)) ∑_i ω_i` of all `2k` extreme points. -/
theorem evengonMixedState_eq_avg {k : ℕ} (hk : 1 ≤ k) :
    (1 / (2 * k : ℝ)) • ∑ i : Fin (2 * k), evengonVertex k i = evengonMixedState := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext j
  have hperm : ∑ i : Fin (2 * k), evengonVertex k (evengonAntipode i) j =
      ∑ i : Fin (2 * k), evengonVertex k i j :=
    (evengonAntipode_involutive.toPerm _).sum_comp _ (fun i ↦ evengonVertex k i j) (by simp)
  have hpair (i : Fin (2 * k)) :
      evengonVertex k i j + evengonVertex k (evengonAntipode i) j = 2 * evengonMixedState j := by
    have h := congrFun (evengonMixedState_eq_antipodal_avg i) j
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h; linarith
  have h2S : 2 * ∑ i : Fin (2 * k), evengonVertex k i j = 4 * (k : ℝ) * evengonMixedState j := by
    calc 2 * ∑ i : Fin (2 * k), evengonVertex k i j
        = ∑ i : Fin (2 * k), evengonVertex k i j +
            ∑ i : Fin (2 * k), evengonVertex k (evengonAntipode i) j := by rw [hperm]; ring
      _ = ∑ i : Fin (2 * k), (evengonVertex k i j + evengonVertex k (evengonAntipode i) j) :=
          Finset.sum_add_distrib.symm
      _ = ∑ _ : Fin (2 * k), 2 * evengonMixedState j := by simp_rw [hpair]
      _ = 4 * (k : ℝ) * evengonMixedState j := by simp [Finset.sum_const]; ring
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  field_simp; linarith

lemma evengonMixedState_mem_states {k : ℕ} (hk : 1 ≤ k) :
    evengonMixedState ∈ evengonStates k := by
  let i₀ : Fin (2 * k) := ⟨0, by omega⟩
  rw [← evengonMixedState_eq_antipodal_avg i₀, smul_add]
  refine (convex_convexHull ℝ _) (evengonVertex_mem_states i₀)
    (evengonVertex_mem_states (evengonAntipode i₀)) (by positivity) (by positivity) (by norm_num)

private lemma unitEffect_eq_one_of_mem_evengonStates {k : ℕ} {ω : Fin 3 → ℝ}
    (hω : ω ∈ evengonStates k) : squareBitUnitEffect ω = 1 :=
  convexHull_min (by rintro _ ⟨i, rfl⟩; simp [evengonVertex])
    ((convex_singleton (1 : ℝ)).linear_preimage squareBitUnitEffect) hω

/-- No-restriction GPT instance `evengonGPT k hk` on `ℝ³` for the symmetric evengon state space
`S_{2k}` (`k ≥ 2`). -/
def evengonGPT (k : ℕ) (hk : 2 ≤ k) : GPT (Fin 3 → ℝ) where
  states := evengonStates k
  convex_states := convex_convexHull ℝ _
  compact_states := (Set.finite_range (evengonVertex k)).isCompact_convexHull (𝕜 := ℝ)
  nonempty_states := ⟨evengonVertex k ⟨0, by omega⟩, evengonVertex_mem_states _⟩
  unitEffect := squareBitUnitEffect
  unitEffect_eq_one _ hω := unitEffect_eq_one_of_mem_evengonStates hω
  effects := {e | ∀ ω ∈ evengonStates k, e ω ∈ Set.Icc (0 : ℝ) 1}
  convex_effects e₁ h₁ e₂ h₂ a b ha hb hab ω hω := by
    have p₁ := h₁ ω hω; have p₂ := h₂ ω hω
    exact ⟨by dsimp; nlinarith [p₁.1, p₂.1], by dsimp; nlinarith [p₁.2, p₂.2]⟩
  zero_mem_effects _ _ := ⟨le_rfl, zero_le_one⟩
  unitEffect_mem_effects _ hω := by
    rw [unitEffect_eq_one_of_mem_evengonStates hω]; exact ⟨zero_le_one, le_rfl⟩
  effect_mem_Icc _ he _ hω := he _ hω
  sub_mem_effects e he ω hω := by
    have p := he ω hω
    change squareBitUnitEffect ω - e ω ∈ Set.Icc (0 : ℝ) 1
    rw [unitEffect_eq_one_of_mem_evengonStates hω]; exact ⟨by linarith [p.2], by linarith [p.1]⟩

@[simp] lemma evengonGPT_states (k : ℕ) (hk : 2 ≤ k) :
    (evengonGPT k hk).states = evengonStates k := by rfl

@[simp] lemma evengonGPT_unitEffect (k : ℕ) (hk : 2 ≤ k) :
    (evengonGPT k hk).unitEffect = squareBitUnitEffect := by rfl

/-- `evengonGPT k hk` satisfies the no-restriction hypothesis. -/
theorem evengonGPT_isNoRestriction (k : ℕ) (hk : 2 ≤ k) : (evengonGPT k hk).IsNoRestriction := by
  rw [GPT.isNoRestriction_iff]; exact fun _ ↦ Iff.rfl

private lemma cos_pi_div_two_mul_pos {k : ℕ} (hk : 2 ≤ k) :
    0 < Real.cos (Real.pi / (2 * k)) := by
  have hpos : 0 < Real.pi / (2 * (k : ℝ)) := by positivity
  have hk4 : (4 : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (by omega : 4 ≤ 2 * k)
  have hhi := div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by positivity : (0 : ℝ) < 4) hk4
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private lemma abs_cos_odd_le {k : ℕ} (hk : 2 ≤ k) (n : ℤ) (hodd : n % 2 = 1) :
    |Real.cos ((n : ℝ) * Real.pi / (2 * k))| ≤ Real.cos (Real.pi / (2 * k)) := by
  have hk_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
  have hx_nn : 0 ≤ Real.pi / (2 * (k : ℝ)) := by positivity
  have hbase (s : ℤ) (hs1 : 1 ≤ s) (hs2 : s ≤ 2 * (k : ℤ) - 1) :
      |Real.cos ((s : ℝ) * Real.pi / (2 * k))| ≤ Real.cos (Real.pi / (2 * k)) := by
    have hs1' : (1 : ℝ) ≤ s := by exact_mod_cast hs1
    have hs2' : (s : ℝ) ≤ 2 * (k : ℝ) - 1 := by exact_mod_cast hs2
    have hx_le : Real.pi / (2 * k) ≤ (s : ℝ) * Real.pi / (2 * k) :=
      div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) (le_of_lt hk_pos)
    have hy_le : (s : ℝ) * Real.pi / (2 * k) ≤ Real.pi - Real.pi / (2 * k) := by
      have heq : Real.pi - Real.pi / (2 * k) = (2 * (k : ℝ) - 1) * Real.pi / (2 * k) := by
        field_simp
      rw [heq]; exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) (le_of_lt hk_pos)
    exact abs_le.mpr ⟨by
      rw [← Real.cos_pi_sub]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hy_le,
      Real.cos_le_cos_of_nonneg_of_le_pi hx_nn (by linarith) hx_le⟩
  let K : ℤ := k
  have hK : 2 ≤ K := by dsimp [K]; exact_mod_cast hk
  let M : ℤ := 4 * K
  have hM : 0 < M := by omega
  let q : ℤ := n / M; let r : ℤ := n % M
  have hdiv : r + M * q = n := Int.emod_add_mul_ediv n M
  have hr0 : 0 ≤ r := Int.emod_nonneg n (ne_of_gt hM)
  have hrM : r < M := Int.emod_lt_of_pos n hM
  have hr_odd : r % 2 = 1 := by
    have hmod : (r + 2 * ((2 * K) * q)) % 2 = n % 2 := by congr 1; dsimp [M] at hdiv; linarith
    rwa [Int.add_mul_emod_self_left, hodd] at hmod
  by_cases hr2 : r < 2 * K
  · have hang : (n : ℝ) * Real.pi / (2 * k) =
        (r : ℝ) * Real.pi / (2 * k) + (q : ℝ) * (2 * Real.pi) := by
      have hn : (n : ℝ) = (r : ℝ) + 4 * (k : ℝ) * (q : ℝ) := by
        simpa [M, K, mul_assoc] using congrArg (Int.cast (R := ℝ)) hdiv.symm
      rw [hn]; field_simp; ring
    rw [hang, Real.cos_add_int_mul_two_pi]
    exact hbase r (by omega) (by dsimp [K] at hr2; omega)
  · let s : ℤ := 4 * K - r
    have hang : (n : ℝ) * Real.pi / (2 * k) =
        -((s : ℝ) * Real.pi / (2 * k)) + ((q + 1 : ℤ) : ℝ) * (2 * Real.pi) := by
      have h1 : n = -s + 4 * K * (q + 1) := by dsimp [s, M] at hdiv ⊢; linarith
      have hn : (n : ℝ) = -(s : ℝ) + 4 * (k : ℝ) * ((q : ℝ) + 1) := by
        simpa [K, mul_assoc] using congrArg (Int.cast (R := ℝ)) h1
      rw [hn]; push_cast; field_simp; ring
    rw [hang, Real.cos_add_int_mul_two_pi, Real.cos_neg]
    exact hbase s (by omega) (by dsimp [K, s] at *; omega)

/-- Facet effect `e_m` of the evengon model `S_{2k}` centered at midpoint angle
`φ_m = (2m + 1)π / (2k)`. -/
def evengonFacetEffect (k : ℕ) (m : ℤ) : Module.Dual ℝ (Fin 3 → ℝ) :=
  dotEffect
    ![Real.cos ((2 * (m : ℝ) + 1) * Real.pi / (2 * k)) / (2 * Real.cos (Real.pi / (2 * k))),
      Real.sin ((2 * (m : ℝ) + 1) * Real.pi / (2 * k)) / (2 * Real.cos (Real.pi / (2 * k))),
      1 / 2]

lemma evengonFacetEffect_vertex_eq {k : ℕ} (m : ℤ) (i : Fin (2 * k)) :
    evengonFacetEffect k m (evengonVertex k i) =
      (Real.cos (((2 * ((i : ℤ) + 1 - m) - 1 : ℤ) : ℝ) * Real.pi / (2 * k)) /
        Real.cos (Real.pi / (2 * k)) + 1) / 2 := by
  have := i.isLt
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [evengonFacetEffect, evengonVertex, dotEffect_apply, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have hcos : Real.cos (evengonAngle k i) *
        Real.cos ((2 * (m : ℝ) + 1) * Real.pi / (2 * k)) +
      Real.sin (evengonAngle k i) *
        Real.sin ((2 * (m : ℝ) + 1) * Real.pi / (2 * k)) =
      Real.cos (((2 * ((i : ℤ) + 1 - m) - 1 : ℤ) : ℝ) * Real.pi / (2 * k)) := by
    rw [← Real.cos_sub]; congr 1; dsimp [evengonAngle]; push_cast; field_simp; ring
  calc Real.cos ((2 * (m : ℝ) + 1) * Real.pi / (2 * k)) /
          (2 * Real.cos (Real.pi / (2 * k))) * Real.cos (evengonAngle k i) +
        Real.sin ((2 * (m : ℝ) + 1) * Real.pi / (2 * k)) /
          (2 * Real.cos (Real.pi / (2 * k))) * Real.sin (evengonAngle k i) + 1 / 2 * 1
      = ((Real.cos (evengonAngle k i) * Real.cos ((2 * (m : ℝ) + 1) * Real.pi / (2 * k)) +
          Real.sin (evengonAngle k i) * Real.sin ((2 * (m : ℝ) + 1) * Real.pi / (2 * k))) /
          Real.cos (Real.pi / (2 * k)) + 1) / 2 := by ring
    _ = _ := by rw [hcos]

/-- Every facet functional `evengonFacetEffect k m` is a valid effect of `evengonGPT k hk`. -/
theorem evengonFacetEffect_mem_effects {k : ℕ} (hk : 2 ≤ k) (m : ℤ) :
    evengonFacetEffect k m ∈ (evengonGPT k hk).effects := by
  have hc_pos := cos_pi_div_two_mul_pos hk
  refine convexHull_min ?_ ((convex_Icc (0 : ℝ) 1).linear_preimage (evengonFacetEffect k m))
  rintro _ ⟨i, rfl⟩
  change evengonFacetEffect k m (evengonVertex k i) ∈ Set.Icc (0 : ℝ) 1
  rw [evengonFacetEffect_vertex_eq]
  let N : ℤ := 2 * ((i : ℤ) + 1 - m) - 1
  have hdiv : |Real.cos ((N : ℝ) * Real.pi / (2 * k)) / Real.cos (Real.pi / (2 * k))| ≤ 1 := by
    rw [abs_div, abs_of_pos hc_pos]
    exact div_le_one_of_le₀ (abs_cos_odd_le hk N (by dsimp [N]; omega)) (le_of_lt hc_pos)
  obtain ⟨hlo, hhi⟩ := abs_le.mp hdiv
  exact ⟨by linarith, by linarith⟩

private lemma evengonFacetEffect_zero_vertex_zero {k : ℕ} (hk : 2 ≤ k) :
    evengonFacetEffect k 0 (evengonVertex k ⟨0, by omega⟩) = 1 := by
  rw [evengonFacetEffect_vertex_eq]; simp [div_self (ne_of_gt (cos_pi_div_two_mul_pos hk))]

private lemma evengonFacetEffect_one_vertex_zero {k : ℕ} (hk : 2 ≤ k) :
    evengonFacetEffect k 1 (evengonVertex k ⟨0, by omega⟩) = 1 := by
  rw [evengonFacetEffect_vertex_eq]
  have harg : (((2 * (((0 : ℕ) : ℤ) + 1 - 1) - 1 : ℤ) : ℝ) * Real.pi / (2 * k)) =
      -(Real.pi / (2 * k)) := by push_cast; ring
  rw [harg, Real.cos_neg, div_self (ne_of_gt (cos_pi_div_two_mul_pos hk))]; norm_num

private lemma evengonFacetEffect_one_vertex_one {k : ℕ} (hk : 2 ≤ k) :
    evengonFacetEffect k 1 (evengonVertex k ⟨1, by omega⟩) = 1 := by
  rw [evengonFacetEffect_vertex_eq]; simp [div_self (ne_of_gt (cos_pi_div_two_mul_pos hk))]

private lemma evengonFacetEffect_one_vertex_k {k : ℕ} (hk : 2 ≤ k) :
    evengonFacetEffect k 1 (evengonVertex k ⟨k, by omega⟩) = 0 := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [evengonFacetEffect_vertex_eq]
  have harg : (((2 * ((k : ℤ) + 1 - 1) - 1 : ℤ) : ℝ) * Real.pi / (2 * k)) =
      Real.pi - Real.pi / (2 * k) := by push_cast; field_simp; ring
  rw [harg, Real.cos_pi_sub, neg_div, div_self (ne_of_gt (cos_pi_div_two_mul_pos hk))]; norm_num

private lemma evengonFacetEffect_one_vertex_k_succ {k : ℕ} (hk : 2 ≤ k) :
    evengonFacetEffect k 1 (evengonVertex k ⟨k + 1, by omega⟩) = 0 := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [evengonFacetEffect_vertex_eq]
  have harg : (((2 * (((k + 1 : ℕ) : ℤ) + 1 - 1) - 1 : ℤ) : ℝ) * Real.pi / (2 * k)) =
      Real.pi / (2 * k) + Real.pi := by push_cast; field_simp; ring
  rw [harg, Real.cos_add_pi, neg_div, div_self (ne_of_gt (cos_pi_div_two_mul_pos hk))]; norm_num

private lemma evengon_span_vertex_zero_effects {k : ℕ} (hk : 2 ≤ k) :
    Submodule.span ℝ
      {e ∈ (evengonGPT k hk).effects | e (evengonVertex k ⟨0, by omega⟩) = 1} = ⊤ := by
  let S := Submodule.span ℝ
    {e ∈ (evengonGPT k hk).effects | e (evengonVertex k ⟨0, by omega⟩) = 1}
  have he0 : evengonFacetEffect k 0 ∈ S :=
    Submodule.subset_span ⟨evengonFacetEffect_mem_effects hk 0,
      evengonFacetEffect_zero_vertex_zero hk⟩
  have he1 : evengonFacetEffect k 1 ∈ S :=
    Submodule.subset_span ⟨evengonFacetEffect_mem_effects hk 1,
      evengonFacetEffect_one_vertex_zero hk⟩
  have hu : squareBitUnitEffect ∈ S :=
    Submodule.subset_span ⟨(evengonGPT k hk).unitEffect_mem_effects, by simp⟩
  let φ (m : ℤ) : ℝ := (2 * (m : ℝ) + 1) * Real.pi / (2 * k)
  let ck : ℝ := Real.cos (Real.pi / (2 * k))
  let f (m : ℤ) : Module.Dual ℝ (Fin 3 → ℝ) :=
    (2 * ck) • (evengonFacetEffect k m - (1 / 2 : ℝ) • squareBitUnitEffect)
  have hf₀_mem : f 0 ∈ S := S.smul_mem _ (S.sub_mem he0 (S.smul_mem _ hu))
  have hf₁_mem : f 1 ∈ S := S.smul_mem _ (S.sub_mem he1 (S.smul_mem _ hu))
  have hck_ne : ck ≠ 0 := ne_of_gt (cos_pi_div_two_mul_pos hk)
  have hf_eq (m : ℤ) (ω : Fin 3 → ℝ) :
      f m ω = Real.cos (φ m) * ω 0 + Real.sin (φ m) * ω 1 := by
    simp only [f, φ, evengonFacetEffect, LinearMap.smul_apply, LinearMap.sub_apply,
      dotEffect_apply, squareBitUnitEffect_apply, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, smul_eq_mul]
    change (2 * ck) * (Real.cos (φ m) / (2 * ck) * ω 0 + Real.sin (φ m) / (2 * ck) * ω 1 +
      1 / 2 * ω 2 - 1 / 2 * ω 2) = _
    field_simp [hck_ne]; ring
  let Δ : ℝ := Real.sin (Real.pi / k)
  have hΔ_pos : 0 < Δ := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith [Real.pi_pos, div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) zero_lt_two hk2]
  have hΔ_ne : Δ ≠ 0 := ne_of_gt hΔ_pos
  have hdet : Real.cos (φ 0) * Real.sin (φ 1) - Real.sin (φ 0) * Real.cos (φ 1) = Δ := by
    have hsub : φ 1 - φ 0 = Real.pi / k := by
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp [φ]; push_cast; field_simp; ring
    dsimp [Δ]; rw [← hsub, Real.sin_sub]; ring
  have hp0 : LinearMap.proj (R := ℝ) (0 : Fin 3) ∈ S := by
    have hlin : LinearMap.proj (R := ℝ) (0 : Fin 3) =
        Δ⁻¹ • (Real.sin (φ 1) • f 0 - Real.sin (φ 0) • f 1) := by
      apply LinearMap.ext; intro ω
      simp only [LinearMap.proj_apply, LinearMap.smul_apply, LinearMap.sub_apply, hf_eq,
        smul_eq_mul]
      have : Real.sin (φ 1) * (Real.cos (φ 0) * ω 0 + Real.sin (φ 0) * ω 1) -
          Real.sin (φ 0) * (Real.cos (φ 1) * ω 0 + Real.sin (φ 1) * ω 1) = Δ * ω 0 := by
        rw [← hdet]; ring
      rw [this, inv_mul_cancel_left₀ hΔ_ne]
    rw [hlin]; exact S.smul_mem _ (S.sub_mem (S.smul_mem _ hf₀_mem) (S.smul_mem _ hf₁_mem))
  have hp1 : LinearMap.proj (R := ℝ) (1 : Fin 3) ∈ S := by
    have hlin : LinearMap.proj (R := ℝ) (1 : Fin 3) =
        Δ⁻¹ • (Real.cos (φ 0) • f 1 - Real.cos (φ 1) • f 0) := by
      apply LinearMap.ext; intro ω
      simp only [LinearMap.proj_apply, LinearMap.smul_apply, LinearMap.sub_apply, hf_eq,
        smul_eq_mul]
      have : Real.cos (φ 0) * (Real.cos (φ 1) * ω 0 + Real.sin (φ 1) * ω 1) -
          Real.cos (φ 1) * (Real.cos (φ 0) * ω 0 + Real.sin (φ 0) * ω 1) = Δ * ω 1 := by
        rw [← hdet]; ring
      rw [this, inv_mul_cancel_left₀ hΔ_ne]
    rw [hlin]; exact S.smul_mem _ (S.sub_mem (S.smul_mem _ hf₁_mem) (S.smul_mem _ hf₀_mem))
  have hp2 : LinearMap.proj (R := ℝ) (2 : Fin 3) ∈ S := by
    have hlin : LinearMap.proj (R := ℝ) (2 : Fin 3) = squareBitUnitEffect := by
      apply LinearMap.ext; intro ω; simp
    rwa [hlin]
  rw [eq_top_iff]; intro ψ _
  have hψ : ψ = ψ (Pi.single 0 1) • LinearMap.proj 0 + ψ (Pi.single 1 1) • LinearMap.proj 1 +
      ψ (Pi.single 2 1) • LinearMap.proj 2 := by
    apply LinearMap.ext; intro ω
    have hω : ω = ω 0 • Pi.single 0 1 + ω 1 • Pi.single 1 1 + ω 2 • Pi.single 2 1 := by
      ext j; fin_cases j <;> simp
    (conv_lhs => rw [hω]); simp; ring
  rw [hψ]; exact S.add_mem (S.add_mem (S.smul_mem _ hp0) (S.smul_mem _ hp1)) (S.smul_mem _ hp2)

private lemma evengon_span_effects_eq_top {k : ℕ} (hk : 2 ≤ k) :
    Submodule.span ℝ (evengonGPT k hk).effects = ⊤ :=
  eq_top_iff.mpr <| (eq_top_iff.mp (evengon_span_vertex_zero_effects hk)).trans
    (Submodule.span_mono fun _ h ↦ h.1)

/-- The states of `evengonGPT k hk` linearly span `ℝ³`. -/
theorem evengonGPT_span_states (k : ℕ) (hk : 2 ≤ k) :
    Submodule.span ℝ (evengonGPT k hk).states = ⊤ := by
  let S := Submodule.span ℝ (evengonGPT k hk).states
  have hm : evengonMixedState ∈ S :=
    Submodule.subset_span (evengonMixedState_mem_states (by omega))
  have hv_last : evengonVertex k ⟨2 * k - 1, by omega⟩ = ![1, 0, 1] := by
    have hang : evengonAngle k ⟨2 * k - 1, by omega⟩ = 2 * Real.pi := by
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp [evengonAngle]; rw [Nat.cast_sub (by omega)]; push_cast; field_simp; ring
    ext j; fin_cases j <;> simp [evengonVertex, hang]
  have he0 : (![1, 0, 0] : Fin 3 → ℝ) ∈ S := by
    have heq : (![1, 0, 0] : Fin 3 → ℝ) =
        evengonVertex k ⟨2 * k - 1, by omega⟩ - evengonMixedState := by
      rw [hv_last]; ext j; fin_cases j <;> simp [evengonMixedState]
    rw [heq]; exact S.sub_mem (Submodule.subset_span (evengonVertex_mem_states _)) hm
  have he1 : (![0, 1, 0] : Fin 3 → ℝ) ∈ S := by
    let θ := evengonAngle k ⟨0, by omega⟩
    have hsin_pos : 0 < Real.sin θ := by
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have hθ : θ = Real.pi / k := by simp [θ, evengonAngle]
      rw [hθ]; refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
      linarith [Real.pi_pos, div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) zero_lt_two hk2]
    have heq : (![0, 1, 0] : Fin 3 → ℝ) = (Real.sin θ)⁻¹ •
        (evengonVertex k ⟨0, by omega⟩ - Real.cos θ • ![1, 0, 0] - evengonMixedState) := by
      ext j; fin_cases j <;> simp [evengonVertex, evengonMixedState, θ, ne_of_gt hsin_pos]
    rw [heq]
    exact S.smul_mem _ (S.sub_mem (S.sub_mem
      (Submodule.subset_span (evengonVertex_mem_states _)) (S.smul_mem _ he0)) hm)
  rw [eq_top_iff]; intro ω _
  have hω : ω = ω 0 • ![1, 0, 0] + ω 1 • ![0, 1, 0] + ω 2 • evengonMixedState := by
    ext j; fin_cases j <;> simp [evengonMixedState]
  rw [hω]; exact S.add_mem (S.add_mem (S.smul_mem _ he0) (S.smul_mem _ he1)) (S.smul_mem _ hm)

/-- Measure-and-prepare bistochastic witness channel `T` on the evengon model `S_{2k}`. -/
def evengonBirkhoffWitness (k : ℕ) (hk : 2 ≤ k) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
  (evengonFacetEffect k 1).smulRight (evengonVertex k ⟨0, by omega⟩) +
    (squareBitUnitEffect - evengonFacetEffect k 1).smulRight (evengonVertex k ⟨k, by omega⟩)

/-- `evengonBirkhoffWitness` fixes the extreme state `ω₁`. -/
theorem evengonBirkhoffWitness_vertex_zero {k : ℕ} (hk : 2 ≤ k) :
    evengonBirkhoffWitness k hk (evengonVertex k ⟨0, by omega⟩) =
      evengonVertex k ⟨0, by omega⟩ := by
  simp [evengonBirkhoffWitness, evengonFacetEffect_one_vertex_zero hk]

/-- `evengonBirkhoffWitness` maps the extreme state `ω₂` onto `ω₁`. -/
theorem evengonBirkhoffWitness_vertex_one {k : ℕ} (hk : 2 ≤ k) :
    evengonBirkhoffWitness k hk (evengonVertex k ⟨1, by omega⟩) =
      evengonVertex k ⟨0, by omega⟩ := by
  simp [evengonBirkhoffWitness, evengonFacetEffect_one_vertex_one hk]

/-- `evengonBirkhoffWitness` fixes the antipodal extreme state `ω_{k+1}`. -/
theorem evengonBirkhoffWitness_vertex_k {k : ℕ} (hk : 2 ≤ k) :
    evengonBirkhoffWitness k hk (evengonVertex k ⟨k, by omega⟩) =
      evengonVertex k ⟨k, by omega⟩ := by
  simp [evengonBirkhoffWitness, evengonFacetEffect_one_vertex_k hk]

/-- `evengonBirkhoffWitness` maps the extreme state `ω_{k+2}` onto `ω_{k+1}`. -/
theorem evengonBirkhoffWitness_vertex_k_succ {k : ℕ} (hk : 2 ≤ k) :
    evengonBirkhoffWitness k hk (evengonVertex k ⟨k + 1, by omega⟩) =
      evengonVertex k ⟨k, by omega⟩ := by
  simp [evengonBirkhoffWitness, evengonFacetEffect_one_vertex_k_succ hk]

/-- Distinctness of the extreme states `ω₁` and `ω₂` in `S_{2k}` for `k ≥ 2`. -/
theorem evengonVertex_zero_ne_one {k : ℕ} (hk : 2 ≤ k) :
    evengonVertex k ⟨0, by omega⟩ ≠ evengonVertex k ⟨1, by omega⟩ := by
  intro heq
  have h0 := congrFun heq 0
  simp only [evengonVertex_apply_zero, evengonAngle, Nat.cast_zero, zero_add, Nat.cast_one] at h0
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < k := by positivity
  have hlt : Real.pi * 1 / k < Real.pi * (1 + 1) / k :=
    div_lt_div_of_pos_right (by linarith [Real.pi_pos]) hk_pos
  have hle_pi : Real.pi * (1 + 1) / k ≤ Real.pi := by
    rw [div_le_iff₀ hk_pos]; nlinarith [Real.pi_pos]
  linarith [Real.strictAntiOn_cos ⟨by positivity, by linarith⟩ ⟨by positivity, hle_pi⟩ hlt]

lemma evengonBirkhoffWitness_isMeasurePrepare {k : ℕ} (hk : 2 ≤ k) :
    (evengonGPT k hk).IsMeasurePrepare (evengonBirkhoffWitness k hk) := by
  rw [GPT.isMeasurePrepare_iff]
  refine ⟨2, ![evengonFacetEffect k 1, squareBitUnitEffect - evengonFacetEffect k 1],
    ![evengonVertex k ⟨0, by omega⟩, evengonVertex k ⟨k, by omega⟩], ?_, ?_, ?_⟩
  · rw [GPT.isMeasurement_iff]
    refine ⟨fun a ↦ ?_, by rw [Fin.sum_univ_two]; simp⟩
    fin_cases a
    · exact evengonFacetEffect_mem_effects hk 1
    · exact (evengonGPT k hk).sub_mem_effects _ (evengonFacetEffect_mem_effects hk 1)
  · intro a; fin_cases a <;> exact evengonVertex_mem_states _
  · intro ω; rw [Fin.sum_univ_two]; simp [evengonBirkhoffWitness]

/-- `evengonBirkhoffWitness` preserves the completely mixed state `evengonMixedState`. -/
theorem evengonBirkhoffWitness_mixedState {k : ℕ} (hk : 2 ≤ k) :
    evengonBirkhoffWitness k hk evengonMixedState = evengonMixedState := by
  let i₀ : Fin (2 * k) := ⟨0, by omega⟩
  have hant : evengonAntipode i₀ = ⟨k, by omega⟩ := by
    ext; simp [evengonAntipode, i₀, show 0 < k by omega]
  rw [← evengonMixedState_eq_antipodal_avg i₀, hant, map_smul, map_add,
    evengonBirkhoffWitness_vertex_zero hk, evengonBirkhoffWitness_vertex_k hk]

/-- `evengonBirkhoffWitness k hk` is a bistochastic channel on `evengonGPT k hk`. -/
theorem evengonBirkhoffWitness_mem_biSto {k : ℕ} (hk : 2 ≤ k) :
    evengonBirkhoffWitness k hk ∈ (evengonGPT k hk).biStoChannels evengonMixedState := by
  rw [GPT.mem_biStoChannels_iff]
  refine ⟨(GPT.mem_channels_iff _).mpr fun ω hω ↦ ?_, evengonBirkhoffWitness_mixedState hk⟩
  obtain ⟨m, M, v, hM, hv, hT⟩ :=
    (GPT.isMeasurePrepare_iff _).mp (evengonBirkhoffWitness_isMeasurePrepare hk)
  rw [GPT.isMeasurement_iff] at hM; rcases hM with ⟨hM_eff, hM_sum⟩; rw [hT ω]
  have hsum : ∑ a : Fin m, M a ω = 1 := by
    rw [← LinearMap.sum_apply, hM_sum, (evengonGPT k hk).unitEffect_eq_one ω hω]
  exact (evengonGPT k hk).convex_states.sum_mem
    (fun a _ ↦ ((evengonGPT k hk).effect_mem_Icc (M a) (hM_eff a) ω hω).1) hsum fun a _ ↦ hv a

/-- Concrete minimal `n`-partite tensor-product GPT `S_{2k}^{⊗_min n}` of the evengon model. -/
def evengonMinTensorGPT (k : ℕ) (hk : 2 ≤ k) (n : ℕ) : GPT (⨂[ℝ] (_ : Fin n), Fin 3 → ℝ) :=
  (evengonGPT k hk).minTensorGPTOfPolytope (evengonVertex k) rfl n

/-- Concrete maximal `n`-partite tensor-product GPT `S_{2k}^{⊗_max n}` of the evengon model. -/
def evengonMaxTensorGPT (k : ℕ) (hk : 2 ≤ k) (n : ℕ) : GPT (⨂[ℝ] (_ : Fin n), Fin 3 → ℝ) :=
  (evengonGPT k hk).maxTensorGPTOfSpanningEffects (evengon_span_effects_eq_top hk) n

/-- `evengonMinTensorGPT k hk n` is a bona-fide `n`-partite composition of `evengonGPT k hk`. -/
theorem evengonMinTensorGPT_bonaFide (k : ℕ) (hk : 2 ≤ k) (n : ℕ) :
    IsBonaFideNPartiteGPT (evengonGPT k hk) n (evengonMinTensorGPT k hk n) :=
  (evengonGPT k hk).minTensorGPTOfPolytope_bonaFide (evengonVertex k) rfl n

/-- `evengonMaxTensorGPT k hk n` is a bona-fide `n`-partite composition of `evengonGPT k hk`. -/
theorem evengonMaxTensorGPT_bonaFide (k : ℕ) (hk : 2 ≤ k) (n : ℕ) :
    IsBonaFideNPartiteGPT (evengonGPT k hk) n (evengonMaxTensorGPT k hk n) :=
  (evengonGPT k hk).maxTensorGPTOfSpanningEffects_bonaFide (evengon_span_effects_eq_top hk) n

/-- For every `k ≥ 2`, `n ≥ 1`, and every bona-fide `n`-partite composition `Gn` of
`evengonGPT k hk`, the `n`-fold tensor power `(evengonBirkhoffWitness k hk)^{⊗ n}` is bistochastic
on `ω_m^{⊗ n}` yet does not belong to `Gn.raReChannels`. -/
theorem evengonBirkhoffWitness_asymptotic_violation
    (k : ℕ) (hk : 2 ≤ k) (n : ℕ) [NeZero n]
    [TopologicalSpace (⨂[ℝ] (_ : Fin n), Fin 3 → ℝ)]
    (Gn : GPT (⨂[ℝ] (_ : Fin n), Fin 3 → ℝ))
    (hGn : IsBonaFideNPartiteGPT (evengonGPT k hk) n Gn) :
    PiTensorProduct.map (fun _ : Fin n ↦ evengonBirkhoffWitness k hk) ∈
      Gn.biStoChannels (tprodState (fun _ : Fin n ↦ evengonMixedState)) ∧
    PiTensorProduct.map (fun _ : Fin n ↦ evengonBirkhoffWitness k hk) ∉ Gn.raReChannels :=
  GPT.nPartite_birkhoff_violation
    (evengonVertex_mem_states ⟨0, by omega⟩) (evengonVertex_mem_states ⟨1, by omega⟩)
    (evengonVertex_zero_ne_one hk) (evengon_span_vertex_zero_effects hk)
    (evengonBirkhoffWitness_isMeasurePrepare hk) (evengonBirkhoffWitness_mixedState hk)
    (evengonBirkhoffWitness_vertex_zero hk) (evengonBirkhoffWitness_vertex_one hk) n hGn

/-- For all `k ≥ 2`, there exists a bistochastic channel `T ∈ BiSto_{2k}` whose `n`-fold tensor
power `T^{⊗ n}` violates the Birkhoff property (`T^{⊗ n} ∉ RaRe_{2k^{⊗ n}}`) for every `n ≥ 1`
across all bona-fide multipartite compositions (including `evengonMinTensorGPT` and
`evengonMaxTensorGPT`). -/
theorem evengon_asymptotic_birkhoff_violation (k : ℕ) (hk : 2 ≤ k) :
    ∃ T ∈ (evengonGPT k hk).biStoChannels evengonMixedState,
      ∀ (n : ℕ) [NeZero n],
        (∀ [TopologicalSpace (⨂[ℝ] (_ : Fin n), Fin 3 → ℝ)]
          (Gn : GPT (⨂[ℝ] (_ : Fin n), Fin 3 → ℝ)),
          IsBonaFideNPartiteGPT (evengonGPT k hk) n Gn →
          PiTensorProduct.map (fun _ : Fin n ↦ T) ∈
            Gn.biStoChannels (tprodState (fun _ : Fin n ↦ evengonMixedState)) ∧
          PiTensorProduct.map (fun _ : Fin n ↦ T) ∉ Gn.raReChannels) ∧
        PiTensorProduct.map (fun _ : Fin n ↦ T) ∉ (evengonMinTensorGPT k hk n).raReChannels ∧
        PiTensorProduct.map (fun _ : Fin n ↦ T) ∉ (evengonMaxTensorGPT k hk n).raReChannels :=
  ⟨evengonBirkhoffWitness k hk, evengonBirkhoffWitness_mem_biSto hk, fun n _ ↦
    ⟨fun Gn hGn ↦ evengonBirkhoffWitness_asymptotic_violation k hk n Gn hGn,
      (evengonBirkhoffWitness_asymptotic_violation k hk n _
        (evengonMinTensorGPT_bonaFide k hk n)).2,
      (evengonBirkhoffWitness_asymptotic_violation k hk n _
        (evengonMaxTensorGPT_bonaFide k hk n)).2⟩⟩

end Papers.arxiv_2406_08803
