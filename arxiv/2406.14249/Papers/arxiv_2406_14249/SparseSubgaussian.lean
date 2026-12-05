module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monse Guedes-Ayala, Pierre-Louis Poirion,
   Lars Schewe, Akiko Takeda, "Sparse Sub-gaussian Random Projections for Semidefinite
   Programming Relaxations", arXiv:2406.14249v1, https://arxiv.org/abs/2406.14249v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.HansonWright.Basic
public import PaperLib.Probability.Concentration.HansonWright.Decoupling
public import PaperLib.Probability.Concentration.HansonWright.Hutchinson
public import Papers.arxiv_2406_14249.Defs

import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Vector Concentration of Sparse Sub-Gaussian Random Projections

Formalizes the entrywise moments, row/entry independence, squared-norm preservation,
Johnson–Lindenstrauss lemma, and vector inner-product concentration of Section 3 of
`arXiv:2406.14249` in Lean with standard axioms:

1. **Entrywise sub-Gaussian MGF, zero mean, and second moments**: for `B ~ Ber(1, 0, γ)` and
   `G ~ N(0, v)` independent, `B * G` satisfies `HasSubgaussianMGF (B * G) v μ`, has expectation
   `0`, and has second moment `γ * v`. Applied to `IsSparseSubgaussianProjector μ k n γ P` (with
   `v = (k γ)⁻¹`), all entries are sub-Gaussian with mutually independent entries and rows.
2. **Squared-norm and Johnson–Lindenstrauss concentration**: via `HansonWright` on the `k`
   independent rows of `P`, every `x : Fin n → ℝ` satisfies
   `(1 - ε) ‖x‖_2^2 ≤ ‖P x‖_2^2 ≤ (1 + ε) ‖x‖_2^2` with probability at least
   `1 - 2 * exp (-sparseSubgaussianConst * ε^2 * k * γ^2)` (`sparseSubgaussianConst = 1 / 1040`),
   yielding the sparse sub-Gaussian Johnson–Lindenstrauss lemma and inner-product preservation.

## Main declarations

- `hasSubgaussianMGF_bernoulli_mul_gaussianReal`, `integral_bernoulli_mul_gaussianReal`,
  `integral_sq_bernoulli_mul_gaussianReal`.
- `IsSparseSubgaussianProjector.hasSubgaussianMGF_entry`,
  `IsSparseSubgaussianProjector.iIndepFun_entries`,
  `IsSparseSubgaussianProjector.iIndepFun_rows`,
  `IsSparseSubgaussianProjector.integral_entry_sq`.
- `sparseSubgaussianConst`, `lemma_squared_result`, `lemma_jll_subgaussian`,
  `lemma_subgaussian_vector_inner_product`.

## Source correspondence

Corresponds to `main.tex`, Section 3
(`\label{sec: properties sub-gaussian RPs}`, lines 291–512):
- Lines 327–348: `hasSubgaussianMGF_bernoulli_mul_gaussianReal`,
  `IsSparseSubgaussianProjector.hasSubgaussianMGF_entry`.
- `\label{lemma: squared result}`: `lemma_squared_result`.
- `\label{lemma: jll sub-gaussian}`: `lemma_jll_subgaussian`.
- `\label{lemma: sub-gaussian vector inner product}`: `lemma_subgaussian_vector_inner_product`.

## Formalization notes

See `README.md#formalization-notes` for discrepancies in the double `1/√k` normalization of
Lemma 2 / Lemma 3 and the `k^5 γ^4` exponent across Section 3.
-/

@[expose] public section

namespace Papers.arxiv_2406_14249

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Matrix NNReal unitInterval

/-! ### 1. Bernoulli–Gaussian Product Sub-Gaussian MGF and Moments -/

section EntrywiseMoments

private lemma integrable_bernoulli_mul_gaussian_exp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {B G : Ω → ℝ} {q : I} {v : ℝ≥0}
    (hBG : B ⟂ᵢ[μ] G) (hB : HasLaw B Ber((1 : ℝ), 0, q) μ)
    (hG : HasLaw G (gaussianReal 0 v) μ) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * (B ω * G ω))) μ ∧
      ∫ ω, Real.exp (t * (B ω * G ω)) ∂μ =
        (1 - (q : ℝ)) + (q : ℝ) * Real.exp ((v : ℝ) * t ^ 2 / 2) := by
  let ν : Measure (ℝ × ℝ) := Ber((1 : ℝ), 0, q).prod (gaussianReal 0 v)
  have hmap : μ.map (fun ω ↦ (B ω, G ω)) = ν := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hB.aemeasurable hG.aemeasurable).mp hBG,
      hB.map_eq, hG.map_eq]
  have hf_meas : Measurable (fun p : ℝ × ℝ ↦ Real.exp (t * (p.1 * p.2))) := by fun_prop
  have hf_int_ν : Integrable (fun p : ℝ × ℝ ↦ Real.exp (t * (p.1 * p.2))) ν := by
    rw [integrable_prod_iff hf_meas.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun b ↦ ?_, ?_⟩
    · simpa [mul_assoc] using integrable_exp_mul_gaussianReal (μ := 0) (v := v) (t * b)
    · refine integrable_bernoulliMeasure (1 : ℝ) 0 q _
  have hω_meas : AEMeasurable (fun ω ↦ (B ω, G ω)) μ := hB.aemeasurable.prodMk hG.aemeasurable
  have hint : Integrable (fun ω ↦ Real.exp (t * (B ω * G ω))) μ := by
    have h1 : Integrable (fun p : ℝ × ℝ ↦ Real.exp (t * (p.1 * p.2)))
        (μ.map (fun ω ↦ (B ω, G ω))) := by
      rwa [hmap]
    exact (integrable_map_measure h1.aestronglyMeasurable hω_meas).mp h1
  refine ⟨hint, ?_⟩
  have heq : ∫ ω, Real.exp (t * (B ω * G ω)) ∂μ =
      ∫ p : ℝ × ℝ, Real.exp (t * (p.1 * p.2)) ∂ν := by
    rw [← hmap, integral_map hω_meas hf_meas.aestronglyMeasurable]
  rw [heq, integral_prod _ hf_int_ν]
  have hinner (b : ℝ) : ∫ g : ℝ, Real.exp (t * (b * g)) ∂gaussianReal 0 v =
      Real.exp ((v : ℝ) * (t * b) ^ 2 / 2) := by
    simpa [mgf, mul_assoc] using congr_fun (mgf_fun_id_gaussianReal (μ := 0) (v := v)) (t * b)
  simp_rw [hinner]
  rw [integral_bernoulliMeasure]
  simp only [smul_eq_mul, mul_one, mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div,
    Real.exp_zero]
  ring

/-- The product `B * G` of independent `Ber(1, 0, q)` and `gaussianReal 0 v` random variables
has sub-Gaussian MGF with parameter `v`. -/
theorem hasSubgaussianMGF_bernoulli_mul_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {B G : Ω → ℝ} {q : I} {v : ℝ≥0}
    (hBG : B ⟂ᵢ[μ] G) (hB : HasLaw B Ber((1 : ℝ), 0, q) μ)
    (hG : HasLaw G (gaussianReal 0 v) μ) :
    HasSubgaussianMGF (fun ω ↦ B ω * G ω) v μ where
  integrable_exp_mul t := (integrable_bernoulli_mul_gaussian_exp hBG hB hG t).1
  mgf_le t := by
    rw [mgf, (integrable_bernoulli_mul_gaussian_exp hBG hB hG t).2]
    have hexp : 1 ≤ Real.exp ((v : ℝ) * t ^ 2 / 2) :=
      Real.one_le_exp (by positivity)
    have hq0 : (0 : ℝ) ≤ q := q.2.1
    have hq1 : (0 : ℝ) ≤ 1 - (q : ℝ) := sub_nonneg.mpr q.2.2
    nlinarith

/-- The product `B * G` of independent `Ber(1, 0, q)` and `gaussianReal 0 v` random variables
is integrable with expectation `0`. -/
theorem integral_bernoulli_mul_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {B G : Ω → ℝ} {q : I} {v : ℝ≥0}
    (hBG : B ⟂ᵢ[μ] G) (hB : HasLaw B Ber((1 : ℝ), 0, q) μ)
    (hG : HasLaw G (gaussianReal 0 v) μ) :
    Integrable (fun ω ↦ B ω * G ω) μ ∧ ∫ ω, B ω * G ω ∂μ = 0 := by
  have hsg := hasSubgaussianMGF_bernoulli_mul_gaussianReal hBG hB hG
  exact ⟨hsg.integrable, hsg.integral_eq_zero⟩

/-- The squared product `(B * G)^2` of independent `Ber(1, 0, q)` and `gaussianReal 0 v`
random variables is integrable with expectation `q * v`. -/
theorem integral_sq_bernoulli_mul_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {B G : Ω → ℝ} {q : I} {v : ℝ≥0}
    (hBG : B ⟂ᵢ[μ] G) (hB : HasLaw B Ber((1 : ℝ), 0, q) μ)
    (hG : HasLaw G (gaussianReal 0 v) μ) :
    Integrable (fun ω ↦ (B ω * G ω) ^ 2) μ ∧ ∫ ω, (B ω * G ω) ^ 2 ∂μ = (q : ℝ) * (v : ℝ) := by
  have hsg := hasSubgaussianMGF_bernoulli_mul_gaussianReal hBG hB hG
  have hint : Integrable (fun ω ↦ (B ω * G ω) ^ 2) μ := (hsg.memLp 2).integrable_sq
  refine ⟨hint, ?_⟩
  let ν : Measure (ℝ × ℝ) := Ber((1 : ℝ), 0, q).prod (gaussianReal 0 v)
  have hmap : μ.map (fun ω ↦ (B ω, G ω)) = ν := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hB.aemeasurable hG.aemeasurable).mp hBG,
      hB.map_eq, hG.map_eq]
  have hω_meas : AEMeasurable (fun ω ↦ (B ω, G ω)) μ := hB.aemeasurable.prodMk hG.aemeasurable
  have hf_meas : Measurable (fun p : ℝ × ℝ ↦ (p.1 * p.2) ^ 2) := by fun_prop
  have hf_int_ν : Integrable (fun p : ℝ × ℝ ↦ (p.1 * p.2) ^ 2) ν := by
    rw [← hmap]
    exact (integrable_map_measure hf_meas.aestronglyMeasurable hω_meas).mpr hint
  have heq : ∫ ω, (B ω * G ω) ^ 2 ∂μ = ∫ p : ℝ × ℝ, (p.1 * p.2) ^ 2 ∂ν := by
    rw [← hmap, integral_map hω_meas hf_meas.aestronglyMeasurable]
  rw [heq, integral_prod _ hf_int_ν]
  have hvar : ∫ g : ℝ, g ^ 2 ∂gaussianReal 0 v = (v : ℝ) := by
    have hv := variance_fun_id_gaussianReal (μ := 0) (v := v)
    rw [variance_eq_integral measurable_id'.aemeasurable] at hv
    simpa [integral_id_gaussianReal] using hv
  have hinner (b : ℝ) : ∫ g : ℝ, (b * g) ^ 2 ∂gaussianReal 0 v = b ^ 2 * (v : ℝ) := by
    simp_rw [mul_pow, integral_const_mul, hvar]
  simp_rw [hinner]
  rw [integral_bernoulliMeasure]
  simp

end EntrywiseMoments

/-! ### 2. Independence and Entrywise Sub-Gaussianity of Sparse Projectors -/

section SparseProjectorAPI

/-- The background measure of any `IsSparseSubgaussianProjector` is a probability measure. -/
lemma isProbabilityMeasure_of_isSparseSubgaussianProjector {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {k n : ℕ} {γ : ℝ}
    {P : Ω → Matrix (Fin k) (Fin n) ℝ} (hP : IsSparseSubgaussianProjector μ k n γ P) :
    IsProbabilityMeasure μ := by
  obtain ⟨_, _, _, _, _, _, _, _, hindep, _, _⟩ := hP
  exact hindep.isProbabilityMeasure

private lemma hasSubgaussianMGF_entry_of_isSparseSubgaussianProjector {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {k n : ℕ} {γ : ℝ}
    {P : Ω → Matrix (Fin k) (Fin n) ℝ} (hP : IsSparseSubgaussianProjector μ k n γ P)
    (i : Fin k) (j : Fin n) :
    HasSubgaussianMGF (fun ω ↦ P ω i j) (Real.toNNReal ((k : ℝ) * γ)⁻¹) μ := by
  have := isProbabilityMeasure_of_isSparseSubgaussianProjector hP
  obtain ⟨hk, hγ0, hγ1, B, G, q, hq, hPeq, hindep, hB, hG⟩ := hP
  have hBG : B i j ⟂ᵢ[μ] G i j :=
    hindep.indepFun (i := Sum.inl (i, j)) (j := Sum.inr (i, j)) (by simp)
  have hsg := hasSubgaussianMGF_bernoulli_mul_gaussianReal hBG (hB i j) (hG i j)
  exact hsg.congr (ae_of_all _ fun ω ↦ (hPeq i j ω).symm)

/-- For any sparse sub-Gaussian projector `P`, each entry `P ω i j` is sub-Gaussian with parameter
`((k : ℝ) * γ)⁻¹`, zero mean, and second moment `k⁻¹`. -/
theorem IsSparseSubgaussianProjector.hasSubgaussianMGF_entry {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {k n : ℕ} {γ : ℝ} {P : Ω → Matrix (Fin k) (Fin n) ℝ}
    (hP : IsSparseSubgaussianProjector μ k n γ P) (i : Fin k) (j : Fin n) :
    HasSubgaussianMGF (fun ω ↦ P ω i j) (Real.toNNReal ((k : ℝ) * γ)⁻¹) μ :=
  hasSubgaussianMGF_entry_of_isSparseSubgaussianProjector hP i j

/-- Each entry `P ω i j` of a sparse sub-Gaussian projector has second moment `k⁻¹`. -/
theorem IsSparseSubgaussianProjector.integral_entry_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {k n : ℕ} {γ : ℝ} {P : Ω → Matrix (Fin k) (Fin n) ℝ}
    (hP : IsSparseSubgaussianProjector μ k n γ P) (i : Fin k) (j : Fin n) :
    Integrable (fun ω ↦ (P ω i j) ^ 2) μ ∧ ∫ ω, (P ω i j) ^ 2 ∂μ = (k : ℝ)⁻¹ := by
  have := isProbabilityMeasure_of_isSparseSubgaussianProjector hP
  obtain ⟨hk, hγ0, _, B, G, q, hq, hPeq, hindep, hB, hG⟩ := hP
  have hBG : B i j ⟂ᵢ[μ] G i j :=
    hindep.indepFun (i := Sum.inl (i, j)) (j := Sum.inr (i, j)) (by simp)
  have hsq := integral_sq_bernoulli_mul_gaussianReal hBG (hB i j) (hG i j)
  have heq : (fun ω ↦ (B i j ω * G i j ω) ^ 2) = fun ω ↦ (P ω i j) ^ 2 := by
    ext ω; rw [hPeq i j ω]
  rw [heq] at hsq
  refine ⟨hsq.1, hsq.2.trans ?_⟩
  rw [hq, Real.coe_toNNReal _ (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg k) hγ0.le))]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  field_simp [hk_ne, hγ0.ne']

/-- The entries `(i, j)` of `P` are mutually independent across `Fin k × Fin n`. -/
theorem IsSparseSubgaussianProjector.iIndepFun_entries {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {k n : ℕ} {γ : ℝ} {P : Ω → Matrix (Fin k) (Fin n) ℝ}
    (hP : IsSparseSubgaussianProjector μ k n γ P) :
    iIndepFun (fun (p : Fin k × Fin n) (ω : Ω) ↦ P ω p.1 p.2) μ := by
  have := isProbabilityMeasure_of_isSparseSubgaussianProjector hP
  obtain ⟨_, _, _, B, G, q, _, hPeq, hindep, hB, hG⟩ := hP
  have hmeas_all : ∀ idx : (Fin k × Fin n) ⊕ (Fin k × Fin n),
      AEMeasurable (Sum.elim (Function.uncurry B) (Function.uncurry G) idx) μ := by
    rintro (⟨i, j⟩ | ⟨i, j⟩)
    · exact (hB i j).aemeasurable
    · exact (hG i j).aemeasurable
  have hpi := hindep.map_fun_eq_pi_map hmeas_all
  let f : (Fin k × Fin n) ⊕ (Fin k × Fin n) → Fin k × Fin n := Sum.elim id id
  let g : ∀ p : Fin k × Fin n,
      (∀ _ : {idx // f idx = p}, ℝ) → ℝ := fun p x ↦
    x ⟨Sum.inl p, rfl⟩ * x ⟨Sum.inr p, rfl⟩
  let ν : (Fin k × Fin n) → Measure ℝ := fun p ↦ μ.map (fun ω ↦ P ω p.1 p.2)
  have hg : ∀ p : Fin k × Fin n, MeasurePreserving (g p)
      (Measure.pi fun i : {idx // f idx = p} ↦
        μ.map (Sum.elim (Function.uncurry B) (Function.uncurry G) i.1)) (ν p) := by
    intro p
    let sInl : {idx // f idx = p} := ⟨Sum.inl p, rfl⟩
    let sInr : {idx // f idx = p} := ⟨Sum.inr p, rfl⟩
    have hne : sInl ≠ sInr := by
      intro h
      have h' := congrArg Subtype.val h
      simp [sInl, sInr] at h'
    have hcomp_meas : Measurable (g p) :=
      (measurable_pi_apply sInl).mul (measurable_pi_apply sInr)
    refine ⟨hcomp_meas, ?_⟩
    have hBG : B p.1 p.2 ⟂ᵢ[μ] G p.1 p.2 :=
      hindep.indepFun (i := Sum.inl p) (j := Sum.inr p) (by simp)
    have hpair : μ.map (fun ω ↦ (B p.1 p.2 ω, G p.1 p.2 ω)) =
        (μ.map (B p.1 p.2)).prod (μ.map (G p.1 p.2)) :=
      (indepFun_iff_map_prod_eq_prod_map_map (hB p.1 p.2).aemeasurable
        (hG p.1 p.2).aemeasurable).mp hBG
    have hpi_pair : (Measure.pi fun i : {idx // f idx = p} ↦
        μ.map (Sum.elim (Function.uncurry B) (Function.uncurry G) i.1)).map
        (fun x ↦ (x sInl, x sInr)) =
        (μ.map (B p.1 p.2)).prod (μ.map (G p.1 p.2)) := by
      have hind_sub := iIndepFun_pi (μ := fun i : {idx // f idx = p} ↦
        μ.map (Sum.elim (Function.uncurry B) (Function.uncurry G) i.1))
        (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
      have h2 : (fun ω : ∀ i : {idx // f idx = p}, ℝ ↦ ω sInl) ⟂ᵢ[
          Measure.pi fun i : {idx // f idx = p} ↦
            μ.map (Sum.elim (Function.uncurry B) (Function.uncurry G) i.1)]
          (fun ω : ∀ i : {idx // f idx = p}, ℝ ↦ ω sInr) :=
        hind_sub.indepFun hne
      rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply sInl).aemeasurable
        (measurable_pi_apply sInr).aemeasurable] at h2
      rw [h2, (measurePreserving_eval _ sInl).map_eq, (measurePreserving_eval _ sInr).map_eq]
      rfl
    have heq_map : (Measure.pi fun i : {idx // f idx = p} ↦
        μ.map (Sum.elim (Function.uncurry B) (Function.uncurry G) i.1)).map (g p) =
        ((Measure.pi fun i : {idx // f idx = p} ↦
          μ.map (Sum.elim (Function.uncurry B) (Function.uncurry G) i.1)).map
          (fun x ↦ (x sInl, x sInr))).map (fun q : ℝ × ℝ ↦ q.1 * q.2) := by
      have hm1 : Measurable (fun q : ℝ × ℝ ↦ q.1 * q.2) := measurable_fst.mul measurable_snd
      have hm2 : Measurable (fun x : (∀ _ : {idx // f idx = p}, ℝ) ↦ (x sInl, x sInr)) :=
        (measurable_pi_apply sInl).prodMk (measurable_pi_apply sInr)
      rw [Measure.map_map hm1 hm2]
      rfl
    have hω_meas : AEMeasurable (fun ω ↦ (B p.1 p.2 ω, G p.1 p.2 ω)) μ :=
      (hB p.1 p.2).aemeasurable.prodMk (hG p.1 p.2).aemeasurable
    have hm_mul : Measurable (fun q : ℝ × ℝ ↦ q.1 * q.2) := measurable_fst.mul measurable_snd
    rw [heq_map, hpi_pair, ← hpair, hm_mul.aemeasurable.map_map_of_aemeasurable hω_meas]
    congr 1
    ext ω
    exact (hPeq p.1 p.2 ω).symm
  have hfib := TauCeti.measurePreserving_pi_fiberwise f
    (fun idx ↦ μ.map (Sum.elim (Function.uncurry B) (Function.uncurry G) idx)) ν hg
  have hmeasP : ∀ p : Fin k × Fin n, AEMeasurable (fun ω ↦ P ω p.1 p.2) μ := fun p ↦ by
    have heq : (fun ω ↦ P ω p.1 p.2) = fun ω ↦ B p.1 p.2 ω * G p.1 p.2 ω :=
      funext (hPeq p.1 p.2)
    rw [heq]
    exact (hB p.1 p.2).aemeasurable.mul (hG p.1 p.2).aemeasurable
  refine (iIndepFun_iff_map_fun_eq_pi_map hmeasP).mpr ?_
  have hcomp_eq : (fun ω (p : Fin k × Fin n) ↦ P ω p.1 p.2) =
      (fun x p ↦ g p fun i ↦ x i.1) ∘
        (fun ω idx ↦ Sum.elim (Function.uncurry B) (Function.uncurry G) idx ω) := by
    ext ω p
    exact hPeq p.1 p.2 ω
  have hmeas_fib : Measurable (fun x : ∀ _ : (Fin k × Fin n) ⊕ (Fin k × Fin n), ℝ ↦
      fun p : Fin k × Fin n ↦ g p fun i ↦ x i.1) := by
    refine measurable_pi_iff.mpr fun p ↦ ?_
    exact (measurable_pi_apply (Sum.inl p)).mul (measurable_pi_apply (Sum.inr p))
  rw [hcomp_eq, ← hmeas_fib.aemeasurable.map_map_of_aemeasurable
    (AEMeasurable.of_eval hmeas_all), hpi]
  exact hfib.map_eq

/-- Any family of row-wise measurable functionals `φ i (P ω i)` of a sparse sub-Gaussian
projector is mutually independent across rows `i : Fin k`. -/
theorem IsSparseSubgaussianProjector.iIndepFun_rows {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {k n : ℕ} {γ : ℝ} {P : Ω → Matrix (Fin k) (Fin n) ℝ}
    (hP : IsSparseSubgaussianProjector μ k n γ P)
    (φ : Fin k → (Fin n → ℝ) → ℝ) (hφ : ∀ i, Measurable (φ i)) :
    iIndepFun (fun i ω ↦ φ i (fun j ↦ P ω i j)) μ := by
  have := isProbabilityMeasure_of_isSparseSubgaussianProjector hP
  have hent := hP.iIndepFun_entries
  have hmeas_ent : ∀ p : Fin k × Fin n, AEMeasurable (fun ω ↦ P ω p.1 p.2) μ := fun p ↦ by
    obtain ⟨_, _, _, B, G, _, _, hPeq, _, hB, hG⟩ := hP
    have heq : (fun ω ↦ P ω p.1 p.2) = fun ω ↦ B p.1 p.2 ω * G p.1 p.2 ω :=
      funext (hPeq p.1 p.2)
    rw [heq]
    exact (hB p.1 p.2).aemeasurable.mul (hG p.1 p.2).aemeasurable
  have hpi := hent.map_fun_eq_pi_map hmeas_ent
  let ν : Fin k → Measure ℝ := fun i ↦ μ.map (fun ω ↦ φ i (fun j ↦ P ω i j))
  let g : ∀ i : Fin k, (∀ _ : {p : Fin k × Fin n // p.1 = i}, ℝ) → ℝ :=
    fun i x ↦ φ i (fun j ↦ x ⟨(i, j), rfl⟩)
  have hg : ∀ i : Fin k, MeasurePreserving (g i)
      (Measure.pi fun p : {p : Fin k × Fin n // p.1 = i} ↦
        μ.map (fun ω ↦ P ω p.1.1 p.1.2))
      (ν i) := by
    intro i
    have hmeas_gi : Measurable (g i) :=
      (hφ i).comp (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (⟨(i, j), rfl⟩ :
        {p : Fin k × Fin n // p.1 = i}))
    refine ⟨hmeas_gi, ?_⟩
    let emb : Fin n ↪ Fin k × Fin n := ⟨fun j ↦ (i, j), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩
    have hrow_map : μ.map (fun ω j ↦ P ω i j) =
        Measure.pi fun j : Fin n ↦ μ.map (fun ω ↦ P ω i j) := by
      have hrow_ind := hent.precomp emb.injective
      exact hrow_ind.map_fun_eq_pi_map fun j ↦ hmeas_ent (i, j)
    have heqv : (Measure.pi fun p : {p : Fin k × Fin n // p.1 = i} ↦
          μ.map (fun ω ↦ P ω p.1.1 p.1.2)).map (fun x j ↦ x ⟨(i, j), rfl⟩) =
        Measure.pi fun j : Fin n ↦ μ.map (fun ω ↦ P ω i j) := by
      let eqv : {p : Fin k × Fin n // p.1 = i} ≃ Fin n :=
        { toFun := fun p ↦ p.1.2
          invFun := fun j ↦ ⟨(i, j), rfl⟩
          left_inv := by rintro ⟨⟨a, b⟩, rfl⟩; rfl
          right_inv := fun _ ↦ rfl }
      have hmp : MeasurePreserving (fun x j ↦ x ⟨(i, j), rfl⟩)
          (Measure.pi fun p : {p : Fin k × Fin n // p.1 = i} ↦
            μ.map (fun ω ↦ P ω p.1.1 p.1.2))
          (Measure.pi fun j : Fin n ↦ μ.map (fun ω ↦ P ω i j)) := by
        have h1 := TauCeti.measurePreserving_pi_comp_embedding
          (fun p : {p : Fin k × Fin n // p.1 = i} ↦ μ.map (fun ω ↦ P ω p.1.1 p.1.2))
          (eqv.symm.toEmbedding)
        have hpi_eq : (fun j : Fin n ↦
              μ.map (fun ω ↦ P ω (eqv.symm j).1.1 (eqv.symm j).1.2)) =
            (fun j : Fin n ↦ μ.map (fun ω ↦ P ω i j)) := rfl
        simpa [eqv, hpi_eq] using h1
      exact hmp.map_eq
    have heq_g : (Measure.pi fun p : {p : Fin k × Fin n // p.1 = i} ↦
          μ.map (fun ω ↦ P ω p.1.1 p.1.2)).map (g i) =
        ((Measure.pi fun p : {p : Fin k × Fin n // p.1 = i} ↦
          μ.map (fun ω ↦ P ω p.1.1 p.1.2)).map (fun x j ↦ x ⟨(i, j), rfl⟩)).map (φ i) := by
      rw [Measure.map_map (hφ i) (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _)]
      rfl
    rw [heq_g, heqv, ← hrow_map, (hφ i).aemeasurable.map_map_of_aemeasurable
      (AEMeasurable.of_eval fun j ↦ hmeas_ent (i, j))]
    rfl
  have hfib := TauCeti.measurePreserving_pi_fiberwise Prod.fst
    (fun p : Fin k × Fin n ↦ μ.map (fun ω ↦ P ω p.1 p.2)) ν hg
  have hmeas_row : ∀ i : Fin k, AEMeasurable (fun ω ↦ φ i (fun j ↦ P ω i j)) μ := fun i ↦
    (hφ i).comp_aemeasurable (AEMeasurable.of_eval fun j ↦ hmeas_ent (i, j))
  refine (iIndepFun_iff_map_fun_eq_pi_map hmeas_row).mpr ?_
  have hcomp_eq : (fun ω i ↦ φ i (fun j ↦ P ω i j)) =
      (fun x i ↦ g i fun p ↦ x p.1) ∘ (fun ω (p : Fin k × Fin n) ↦ P ω p.1 p.2) := rfl
  have hmeas_fib : Measurable (fun x : (Fin k × Fin n → ℝ) ↦
      fun i : Fin k ↦ g i fun p ↦ x p.1) := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    exact (hφ i).comp (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (i, j))
  rw [hcomp_eq, ← hmeas_fib.aemeasurable.map_map_of_aemeasurable
    (AEMeasurable.of_eval hmeas_ent), hpi]
  exact hfib.map_eq

end SparseProjectorAPI

/-! ### 3. Squared-Norm, JLL, and Inner-Product Concentration -/

section VectorConcentration

/-- Explicit universal concentration constant `1 / 1040` derived from Hanson–Wright. -/
noncomputable def sparseSubgaussianConst : ℝ := 1 / 1040

/-- Definitional formula for `sparseSubgaussianConst`. -/
lemma sparseSubgaussianConst_def : sparseSubgaussianConst = 1 / 1040 := rfl

/-- Positivity of `sparseSubgaussianConst`. -/
lemma sparseSubgaussianConst_pos : 0 < sparseSubgaussianConst := by
  unfold sparseSubgaussianConst; norm_num

private lemma l2Norm_sq_eq_sum_sq {p : ℕ} (v : Fin p → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = ∑ i : Fin p, v i ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs]

private lemma measureReal_compl_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : Set Ω} {δ : ℝ} (hs : NullMeasurableSet s μ)
    (hcompl : μ.real sᶜ ≤ δ) : 1 - δ ≤ μ.real s := by
  linarith [probReal_compl_eq_one_sub₀ hs]

private lemma aemeasurable_entry_of_isSparseSubgaussianProjector {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {k n : ℕ} {γ : ℝ} {P : Ω → Matrix (Fin k) (Fin n) ℝ}
    (hP : IsSparseSubgaussianProjector μ k n γ P) (i : Fin k) (j : Fin n) :
    AEMeasurable (fun ω ↦ P ω i j) μ := by
  obtain ⟨_, _, _, B, G, _, _, hPeq, _, hB, hG⟩ := hP
  have heq : (fun ω ↦ P ω i j) = fun ω ↦ B i j ω * G i j ω := funext (hPeq i j)
  rw [heq]
  exact (hB i j).aemeasurable.mul (hG i j).aemeasurable

/-- For any sparse sub-Gaussian projector `P` and vector `x`, `ω ↦ P ω *ᵥ x` is a.e.
measurable. -/
lemma aemeasurable_mulVec_of_isSparseSubgaussianProjector {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {k n : ℕ} {γ : ℝ} {P : Ω → Matrix (Fin k) (Fin n) ℝ}
    (hP : IsSparseSubgaussianProjector μ k n γ P) (x : Fin n → ℝ) :
    AEMeasurable (fun ω ↦ P ω *ᵥ x) μ :=
  AEMeasurable.of_eval fun i ↦ by
    simpa only [Matrix.mulVec, dotProduct] using
      Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
        (aemeasurable_entry_of_isSparseSubgaussianProjector hP i j).mul_const (x j)

private lemma aemeasurable_l2NormSq_mulVec {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {k n : ℕ} {γ : ℝ} {P : Ω → Matrix (Fin k) (Fin n) ℝ}
    (hP : IsSparseSubgaussianProjector μ k n γ P) (x : Fin n → ℝ) :
    AEMeasurable (fun ω ↦ ‖WithLp.toLp 2 (P ω *ᵥ x)‖ ^ 2) μ := by
  simp_rw [l2Norm_sq_eq_sum_sq]
  exact Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
    ((measurable_pi_apply i).comp_aemeasurable
      (aemeasurable_mulVec_of_isSparseSubgaussianProjector hP x)).pow_const 2

/-- Two-sided strict squared-norm deviation tail bound for a sparse sub-Gaussian projector:
`μ.real {ω | ε * ‖x‖_2^2 < |‖P ω *ᵥ x‖_2^2 - ‖x‖_2^2|} ≤ 2 * exp (-c * ε^2 * k * γ^2)`.
Note: strict inequality avoids the vacuous `0 ≤ 0` boundary when `x = 0` or `ε = 0`. -/
theorem measureReal_normSq_mulVec_sub_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {k n : ℕ} {γ : ℝ} {P : Ω → Matrix (Fin k) (Fin n) ℝ}
    (hP : IsSparseSubgaussianProjector μ k n γ P) (x : Fin n → ℝ)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    μ.real {ω | ε * ‖WithLp.toLp 2 x‖ ^ 2 <
        |‖WithLp.toLp 2 (P ω *ᵥ x)‖ ^ 2 - ‖WithLp.toLp 2 x‖ ^ 2|} ≤
      2 * Real.exp (-sparseSubgaussianConst * ε ^ 2 * k * γ ^ 2) := by
  have := isProbabilityMeasure_of_isSparseSubgaussianProjector hP
  have hk_pos : 0 < k := hP.1
  have hγ0 : 0 < γ := hP.2.1
  have hγ1 : γ < 1 := hP.2.2.1
  by_cases hx : x = 0
  · subst hx
    have hempty : {ω | ε * ‖WithLp.toLp 2 (0 : Fin n → ℝ)‖ ^ 2 <
        |‖WithLp.toLp 2 (P ω *ᵥ 0)‖ ^ 2 - ‖WithLp.toLp 2 (0 : Fin n → ℝ)‖ ^ 2|} = ∅ := by
      ext ω; simp [Matrix.mulVec_zero]
    rw [hempty, measureReal_empty]
    positivity
  · have hx_norm_pos : 0 < ‖WithLp.toLp 2 x‖ := by
      rw [norm_pos_iff]
      intro h0
      exact hx (funext fun j ↦ congrFun (congrArg WithLp.ofLp h0) j)
    let u : Fin n → ℝ := fun j ↦ (‖WithLp.toLp 2 x‖)⁻¹ * x j
    have hu_sq : ∑ j : Fin n, u j ^ 2 = 1 := by
      have h := l2Norm_sq_eq_sum_sq u
      have hu_norm : ‖WithLp.toLp 2 u‖ = 1 := by
        have hu_eq : WithLp.toLp 2 u = (‖WithLp.toLp 2 x‖)⁻¹ • WithLp.toLp 2 x := by
          ext j; rfl
        rw [hu_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_norm_pos.le),
          inv_mul_cancel₀ hx_norm_pos.ne']
      rw [hu_norm, one_pow] at h
      exact h.symm
    let Z : Fin k → Ω → ℝ := fun i ω ↦ √(k : ℝ) * ∑ j : Fin n, u j * P ω i j
    have hZ_indep : iIndepFun Z μ := by
      refine hP.iIndepFun_rows (fun _ row ↦ √(k : ℝ) * ∑ j : Fin n, u j * row j) fun _ ↦ ?_
      fun_prop
    have hZ_sg : ∀ i : Fin k, HasSubgaussianMGF (Z i) (Real.toNNReal γ⁻¹) μ := by
      intro i
      have hent_indep : iIndepFun (fun j ω ↦ P ω i j) μ := by
        let emb : Fin n ↪ Fin k × Fin n := ⟨fun j ↦ (i, j), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩
        exact hP.iIndepFun_entries.precomp emb.injective
      let c : Fin n → ℝ≥0 := fun j ↦ ⟨(u j * √(k : ℝ)) ^ 2, sq_nonneg _⟩
      have hrow_sum : HasSubgaussianMGF (fun ω ↦ ∑ j : Fin n, (u j * √(k : ℝ)) * P ω i j)
          (∑ j : Fin n, c j * Real.toNNReal ((k : ℝ) * γ)⁻¹) μ := by
        refine HasSubgaussianMGF.sum_of_iIndepFun
          (hent_indep.comp (fun j y ↦ (u j * √(k : ℝ)) * y) fun _ ↦ by fun_prop)
          fun j _ ↦ (hP.hasSubgaussianMGF_entry i j).const_mul (u j * √(k : ℝ))
      have hZ_eq : Z i = fun ω ↦ ∑ j : Fin n, (u j * √(k : ℝ)) * P ω i j := by
        ext ω
        simp only [Z, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hK_eq : (∑ j : Fin n, c j * Real.toNNReal ((k : ℝ) * γ)⁻¹) = Real.toNNReal γ⁻¹ := by
        apply NNReal.eq
        rw [NNReal.coe_sum]
        simp_rw [NNReal.coe_mul]
        rw [← Finset.sum_mul]
        simp only [c, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k),
          Real.coe_toNNReal _ (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg k) hγ0.le)),
          Real.coe_toNNReal _ (inv_nonneg.mpr hγ0.le)]
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
        calc (∑ j : Fin n, u j ^ 2 * k) * ((k : ℝ) * γ)⁻¹
            = ((∑ j : Fin n, u j ^ 2) * k) * ((k : ℝ)⁻¹ * γ⁻¹) := by
              rw [← Finset.sum_mul, mul_inv_rev, mul_comm γ⁻¹ _]
          _ = (1 * k) * ((k : ℝ)⁻¹ * γ⁻¹) := by rw [hu_sq]
          _ = γ⁻¹ := by field_simp [hk_ne]
      rw [← hK_eq, hZ_eq]
      exact hrow_sum
    have hZ_int_sq : ∀ i : Fin k, ∫ ω, Z i ω ^ 2 ∂μ = 1 := by
      intro i
      have hent_indep : iIndepFun (fun j ω ↦ P ω i j) μ := by
        let emb : Fin n ↪ Fin k × Fin n := ⟨fun j ↦ (i, j), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩
        exact hP.iIndepFun_entries.precomp emb.injective
      have hint_P (j : Fin n) := hP.hasSubgaussianMGF_entry i j
      have hint_scaled_indep : iIndepFun (fun j ω ↦ u j * √(k : ℝ) * P ω i j) μ :=
        hent_indep.comp (fun j y ↦ u j * √(k : ℝ) * y) fun _ ↦ by fun_prop
      let allOnes : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ ↦ 1
      have hquad_int := integral_quadForm_eq_sum_diag allOnes
        hint_scaled_indep (fun j ↦ (hint_P j).integrable.const_mul _)
        (fun j ↦ by
          have hsq := ((hP.integral_entry_sq i j).1).const_mul ((u j * √(k : ℝ)) ^ 2)
          convert hsq using 1; ext ω; ring)
        (fun j ↦ by
          rw [integral_const_mul, HasSubgaussianMGF.integral_eq_zero (hint_P j), mul_zero])
      have hZ_eq_qf : (fun ω ↦ Z i ω ^ 2) =
          quadForm allOnes (fun j ω ↦ u j * √(k : ℝ) * P ω i j) := by
        ext ω
        rw [quadForm_def]
        simp only [allOnes, Matrix.of_apply, one_mul, Z, sq, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
        ring
      rw [hZ_eq_qf, hquad_int]
      simp only [allOnes, Matrix.of_apply, one_mul]
      have hsum : ∑ j : Fin n, ∫ ω, (u j * √(k : ℝ) * P ω i j) ^ 2 ∂μ =
          ∑ j : Fin n, (u j * √(k : ℝ)) ^ 2 * (k : ℝ)⁻¹ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp_rw [mul_pow, integral_const_mul, (hP.integral_entry_sq i j).2]
      rw [hsum, ← Finset.sum_mul]
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
      calc (∑ j : Fin n, (u j * √(k : ℝ)) ^ 2) * (k : ℝ)⁻¹
          = (∑ j : Fin n, u j ^ 2 * k) * (k : ℝ)⁻¹ := by
            congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
        _ = ((∑ j : Fin n, u j ^ 2) * k) * (k : ℝ)⁻¹ := by rw [← Finset.sum_mul]
        _ = 1 := by rw [hu_sq, one_mul, mul_inv_cancel₀ hk_ne]
    have hhw := hZ_indep.measureReal_abs_quadForm_sub_integral_ge_le hZ_sg
      (1 : Matrix (Fin k) (Fin k) ℝ) (t := (k : ℝ) * ε) (mul_nonneg (Nat.cast_nonneg k) hε0)
    have hqf_eq : ∀ ω, quadForm (1 : Matrix (Fin k) (Fin k) ℝ) Z ω =
        (k : ℝ) * (‖WithLp.toLp 2 x‖ ^ 2)⁻¹ * ‖WithLp.toLp 2 (P ω *ᵥ x)‖ ^ 2 := by
      intro ω
      rw [quadForm_def]
      simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, Z]
      have hrow_eq (i : Fin k) :
          √(k : ℝ) * (∑ j : Fin n, u j * P ω i j) *
            (√(k : ℝ) * (∑ j : Fin n, u j * P ω i j)) =
          (k : ℝ) * (‖WithLp.toLp 2 x‖ ^ 2)⁻¹ * ((P ω *ᵥ x) i) ^ 2 := by
        have hdot : ∑ j : Fin n, u j * P ω i j = (‖WithLp.toLp 2 x‖)⁻¹ * (P ω *ᵥ x) i := by
          simp only [u, Matrix.mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hdot]
        calc √(k : ℝ) * ((‖WithLp.toLp 2 x‖)⁻¹ * (P ω *ᵥ x) i) *
              (√(k : ℝ) * ((‖WithLp.toLp 2 x‖)⁻¹ * (P ω *ᵥ x) i))
            = (√(k : ℝ) * √(k : ℝ)) * ((‖WithLp.toLp 2 x‖)⁻¹ ^ 2) * ((P ω *ᵥ x) i) ^ 2 := by ring
          _ = (k : ℝ) * (‖WithLp.toLp 2 x‖ ^ 2)⁻¹ * ((P ω *ᵥ x) i) ^ 2 := by
              rw [Real.mul_self_sqrt (Nat.cast_nonneg k), inv_pow]
      simp_rw [hrow_eq]
      rw [← Finset.mul_sum, ← l2Norm_sq_eq_sum_sq (P ω *ᵥ x)]
    have hint_qf : ∫ ω', quadForm (1 : Matrix (Fin k) (Fin k) ℝ) Z ω' ∂μ = (k : ℝ) := by
      rw [integral_quadForm_eq_sum_diag (1 : Matrix (Fin k) (Fin k) ℝ) hZ_indep
        (fun i ↦ (hZ_sg i).integrable) (fun i ↦ ((hZ_sg i).memLp 2).integrable_sq)
        (fun i ↦ HasSubgaussianMGF.integral_eq_zero (hZ_sg i))]
      simp [hZ_int_sq]
    have hset_sub : {ω | ε * ‖WithLp.toLp 2 x‖ ^ 2 <
          |‖WithLp.toLp 2 (P ω *ᵥ x)‖ ^ 2 - ‖WithLp.toLp 2 x‖ ^ 2|} ⊆
        {ω | (k : ℝ) * ε ≤ |quadForm (1 : Matrix (Fin k) (Fin k) ℝ) Z ω -
          ∫ ω', quadForm (1 : Matrix (Fin k) (Fin k) ℝ) Z ω' ∂μ|} := by
      intro ω hω
      rw [Set.mem_ofPred_eq] at hω ⊢
      rw [hqf_eq ω, hint_qf]
      have hden : 0 < ‖WithLp.toLp 2 x‖ ^ 2 := sq_pos_of_pos hx_norm_pos
      have hk_pos_r : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
      have habs : |k * (‖WithLp.toLp 2 x‖ ^ 2)⁻¹ * ‖WithLp.toLp 2 (P ω *ᵥ x)‖ ^ 2 - k| =
          (k : ℝ) * (‖WithLp.toLp 2 x‖ ^ 2)⁻¹ *
            |‖WithLp.toLp 2 (P ω *ᵥ x)‖ ^ 2 - ‖WithLp.toLp 2 x‖ ^ 2| := by
        rw [show (k : ℝ) * (‖WithLp.toLp 2 x‖ ^ 2)⁻¹ * ‖WithLp.toLp 2 (P ω *ᵥ x)‖ ^ 2 - k =
            ((k : ℝ) * (‖WithLp.toLp 2 x‖ ^ 2)⁻¹) *
              (‖WithLp.toLp 2 (P ω *ᵥ x)‖ ^ 2 - ‖WithLp.toLp 2 x‖ ^ 2) by
            field_simp [hden.ne'],
          abs_mul, abs_of_pos (mul_pos hk_pos_r (inv_pos.mpr hden))]
      rw [habs]
      calc (k : ℝ) * ε
          = (k : ℝ) * (‖WithLp.toLp 2 x‖ ^ 2)⁻¹ * (ε * ‖WithLp.toLp 2 x‖ ^ 2) := by
            field_simp [hden.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hω.le (by positivity)
    refine (measureReal_mono hset_sub).trans (hhw.trans ?_)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
    open scoped Matrix.Norms.L2Operator in
    have hnorm1 : ‖(1 : Matrix (Fin k) (Fin k) ℝ)‖ = 1 := by
      have : Nonempty (Fin k) := ⟨⟨0, hk_pos⟩⟩
      rw [show (1 : Matrix (Fin k) (Fin k) ℝ) = Matrix.diagonal (fun _ ↦ (1 : ℝ)) by
          ext a b; simp [Matrix.one_apply, Matrix.diagonal_apply],
        Matrix.l2_opNorm_diagonal]
      simp
    have hsum1 : (∑ i : Fin k, ∑ j : Fin k, (1 : Matrix (Fin k) (Fin k) ℝ) i j ^ 2) = k := by
      simp [Matrix.one_apply]
    have hK_val : ((Real.toNNReal γ⁻¹ : ℝ≥0) : ℝ) = γ⁻¹ :=
      Real.coe_toNNReal _ (inv_nonneg.mpr hγ0.le)
    rw [hnorm1, hsum1, hK_val]
    have hden_le : 2 * (512 * (γ⁻¹) ^ 2 * (k : ℝ) + 8 * γ⁻¹ * 1 * ((k : ℝ) * ε)) ≤
        1040 * (k : ℝ) / γ ^ 2 := by
      have h1 : γ⁻¹ ≤ γ⁻¹ ^ 2 := by
        rw [sq]
        exact le_mul_of_one_le_right (inv_nonneg.mpr hγ0.le) ((one_le_inv₀ hγ0).mpr hγ1.le)
      have h_eps_k : γ⁻¹ * ((k : ℝ) * ε) ≤ γ⁻¹ ^ 2 * (k : ℝ) := by
        have hk_le : (k : ℝ) * ε ≤ (k : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hε1.le (Nat.cast_nonneg k)
        calc γ⁻¹ * ((k : ℝ) * ε)
            ≤ γ⁻¹ * ((k : ℝ) * 1) := mul_le_mul_of_nonneg_left hk_le (inv_nonneg.mpr hγ0.le)
          _ = γ⁻¹ * (k : ℝ) := by rw [mul_one]
          _ ≤ γ⁻¹ ^ 2 * (k : ℝ) := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg k)
      calc 2 * (512 * γ⁻¹ ^ 2 * (k : ℝ) + 8 * γ⁻¹ * 1 * ((k : ℝ) * ε))
          = 1024 * γ⁻¹ ^ 2 * (k : ℝ) + 16 * (γ⁻¹ * ((k : ℝ) * ε)) := by ring
        _ ≤ 1024 * γ⁻¹ ^ 2 * (k : ℝ) + 16 * (γ⁻¹ ^ 2 * (k : ℝ)) := by gcongr
        _ = 1040 * (k : ℝ) / γ ^ 2 := by rw [inv_pow]; ring
    have hden_pos : 0 < 2 * (512 * (γ⁻¹) ^ 2 * (k : ℝ) + 8 * γ⁻¹ * 1 * ((k : ℝ) * ε)) := by
      have hk_r : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
      positivity
    have hdiv : ((k : ℝ) * ε) ^ 2 / (1040 * (k : ℝ) / γ ^ 2) ≤
        ((k : ℝ) * ε) ^ 2 /
          (2 * (512 * (γ⁻¹) ^ 2 * (k : ℝ) + 8 * γ⁻¹ * 1 * ((k : ℝ) * ε))) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden_le
    have hsimp : ((k : ℝ) * ε) ^ 2 / (1040 * (k : ℝ) / γ ^ 2) =
        sparseSubgaussianConst * ε ^ 2 * k * γ ^ 2 := by
      unfold sparseSubgaussianConst
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
      field_simp [hk_ne, hγ0.ne']
    rw [neg_div]
    calc -((↑k * ε) ^ 2 / (2 * (512 * γ⁻¹ ^ 2 * ↑k + 8 * γ⁻¹ * 1 * (↑k * ε))))
        ≤ -((↑k * ε) ^ 2 / (1040 * ↑k / γ ^ 2)) := neg_le_neg hdiv
      _ = -sparseSubgaussianConst * ε ^ 2 * ↑k * γ ^ 2 := by
          rw [hsimp]
          ring

/-- Repaired sparse sub-Gaussian squared-norm preservation (`\label{lemma: squared result}`):
for any `x : Fin n → ℝ` and `0 ≤ ε < 1`,
`(1 - ε) ‖x‖_2^2 ≤ ‖P x‖_2^2 ≤ (1 + ε) ‖x‖_2^2` holds with probability at least
`1 - 2 * exp (-sparseSubgaussianConst * ε^2 * k * γ^2)`. -/
theorem lemma_squared_result {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k n : ℕ} {γ : ℝ} {P : Ω → Matrix (Fin k) (Fin n) ℝ}
    (hP : IsSparseSubgaussianProjector μ k n γ P) (x : Fin n → ℝ)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    1 - 2 * Real.exp (-sparseSubgaussianConst * ε ^ 2 * k * γ ^ 2) ≤
      μ.real {ω | (1 - ε) * ‖WithLp.toLp 2 x‖ ^ 2 ≤ ‖WithLp.toLp 2 (P ω *ᵥ x)‖ ^ 2 ∧
        ‖WithLp.toLp 2 (P ω *ᵥ x)‖ ^ 2 ≤ (1 + ε) * ‖WithLp.toLp 2 x‖ ^ 2} := by
  have := isProbabilityMeasure_of_isSparseSubgaussianProjector hP
  have hmeas : NullMeasurableSet {ω | (1 - ε) * ‖WithLp.toLp 2 x‖ ^ 2 ≤
      ‖WithLp.toLp 2 (P ω *ᵥ x)‖ ^ 2 ∧
      ‖WithLp.toLp 2 (P ω *ᵥ x)‖ ^ 2 ≤ (1 + ε) * ‖WithLp.toLp 2 x‖ ^ 2} μ := by
    have hm := aemeasurable_l2NormSq_mulVec hP x
    exact (hm.nullMeasurable measurableSet_Ici).inter (hm.nullMeasurable measurableSet_Iic)
  refine measureReal_compl_le hmeas ?_
  have hsub : {ω | (1 - ε) * ‖WithLp.toLp 2 x‖ ^ 2 ≤ ‖WithLp.toLp 2 (P ω *ᵥ x)‖ ^ 2 ∧
      ‖WithLp.toLp 2 (P ω *ᵥ x)‖ ^ 2 ≤ (1 + ε) * ‖WithLp.toLp 2 x‖ ^ 2}ᶜ ⊆
      {ω | ε * ‖WithLp.toLp 2 x‖ ^ 2 <
        |‖WithLp.toLp 2 (P ω *ᵥ x)‖ ^ 2 - ‖WithLp.toLp 2 x‖ ^ 2|} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le] at hω ⊢
    rcases hω with hlt | hgt
    · exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
    · exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  exact (measureReal_mono hsub).trans (measureReal_normSq_mulVec_sub_gt_le hP x hε0 hε1)

/-- Sparse sub-Gaussian Johnson–Lindenstrauss lemma (`\label{lemma: jll sub-gaussian}`):
for any finite set `T : Finset (Fin n → ℝ)` and `0 ≤ ε < 1`,
`(1 - ε) ‖x - y‖_2 ≤ ‖P x - P y‖_2 ≤ (1 + ε) ‖x - y‖_2` holds simultaneously for all
`x, y ∈ T` with probability at least
`1 - (T.card * (T.card - 1) : ℝ) * exp (-sparseSubgaussianConst * ε^2 * k * γ^2)`. -/
theorem lemma_jll_subgaussian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k n : ℕ} {γ : ℝ} {P : Ω → Matrix (Fin k) (Fin n) ℝ}
    (hP : IsSparseSubgaussianProjector μ k n γ P) (T : Finset (Fin n → ℝ))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    1 - (T.card * (T.card - 1) : ℝ) *
        Real.exp (-sparseSubgaussianConst * ε ^ 2 * k * γ ^ 2) ≤
      μ.real {ω | ∀ x ∈ T, ∀ y ∈ T,
        (1 - ε) * ‖WithLp.toLp 2 (x - y)‖ ≤
            ‖WithLp.toLp 2 (P ω *ᵥ x - P ω *ᵥ y)‖ ∧
          ‖WithLp.toLp 2 (P ω *ᵥ x - P ω *ᵥ y)‖ ≤
            (1 + ε) * ‖WithLp.toLp 2 (x - y)‖} := by
  have := isProbabilityMeasure_of_isSparseSubgaussianProjector hP
  let goodPair (x y : Fin n → ℝ) : Set Ω :=
    {ω | (1 - ε) * ‖WithLp.toLp 2 (x - y)‖ ^ 2 ≤ ‖WithLp.toLp 2 (P ω *ᵥ (x - y))‖ ^ 2 ∧
      ‖WithLp.toLp 2 (P ω *ᵥ (x - y))‖ ^ 2 ≤ (1 + ε) * ‖WithLp.toLp 2 (x - y)‖ ^ 2}
  let badPair (x y : Fin n → ℝ) : Set Ω := (goodPair x y)ᶜ
  have hbad_symm (x y : Fin n → ℝ) : badPair x y = badPair y x := by
    have hgood : goodPair x y = goodPair y x := by
      ext ω
      have h1 : ‖WithLp.toLp 2 (x - y)‖ = ‖WithLp.toLp 2 (y - x)‖ := by
        have hneg : WithLp.toLp 2 (x - y) = -WithLp.toLp 2 (y - x) := by
          ext j; simp
        rw [hneg, norm_neg]
      have h2 : ‖WithLp.toLp 2 (P ω *ᵥ (x - y))‖ = ‖WithLp.toLp 2 (P ω *ᵥ (y - x))‖ := by
        have hneg : WithLp.toLp 2 (P ω *ᵥ (x - y)) = -WithLp.toLp 2 (P ω *ᵥ (y - x)) := by
          ext i
          simp [Matrix.mulVec_sub]
        rw [hneg, norm_neg]
      simp only [goodPair, Set.mem_ofPred_eq, h1, h2]
    simp only [badPair, hgood]
  have hmeas_pair (x y : Fin n → ℝ) : NullMeasurableSet (goodPair x y) μ := by
    have hm := aemeasurable_l2NormSq_mulVec hP (x - y)
    exact ((hm.nullMeasurable measurableSet_Ici).inter (hm.nullMeasurable measurableSet_Iic))
  let e : {x // x ∈ T} ≃ Fin T.card := Fintype.equivFinOfCardEq (by simp)
  let pairs : Finset (Fin T.card × Fin T.card) :=
    Finset.univ.filter fun p : Fin T.card × Fin T.card ↦ p.1 < p.2
  let pairGood (p : Fin T.card × Fin T.card) : Set Ω :=
    goodPair (e.symm p.1).1 (e.symm p.2).1
  let pairBad (p : Fin T.card × Fin T.card) : Set Ω := (pairGood p)ᶜ
  let S : Set Ω := {ω | ∀ x ∈ T, ∀ y ∈ T,
    (1 - ε) * ‖WithLp.toLp 2 (x - y)‖ ≤ ‖WithLp.toLp 2 (P ω *ᵥ x - P ω *ᵥ y)‖ ∧
      ‖WithLp.toLp 2 (P ω *ᵥ x - P ω *ᵥ y)‖ ≤ (1 + ε) * ‖WithLp.toLp 2 (x - y)‖}
  let S_sq : Set Ω := ⋂ p ∈ pairs, pairGood p
  have hS_sq_meas : NullMeasurableSet S_sq μ :=
    pairs.nullMeasurableSet_biInter fun p _ ↦
      hmeas_pair (e.symm p.1).1 (e.symm p.2).1
  have hsub_sq : S_sq ⊆ S := by
    intro ω hω x hx y hy
    simp only [S_sq, Set.mem_iInter, pairGood, goodPair, Set.mem_ofPred_eq] at hω
    by_cases hxy : x = y
    · subst hxy; simp
    · let i := e ⟨x, hx⟩
      let j := e ⟨y, hy⟩
      have hij : i ≠ j := by
        intro heq
        exact hxy (congrArg Subtype.val (e.injective heq))
      have hlo_hi : (1 - ε) * ‖WithLp.toLp 2 (x - y)‖ ^ 2 ≤
            ‖WithLp.toLp 2 (P ω *ᵥ (x - y))‖ ^ 2 ∧
          ‖WithLp.toLp 2 (P ω *ᵥ (x - y))‖ ^ 2 ≤
            (1 + ε) * ‖WithLp.toLp 2 (x - y)‖ ^ 2 := by
        rcases lt_trichotomy i j with hlt | heq | hgt
        · have hp : (i, j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
          simpa [i, j] using hω (i, j) hp
        · exact absurd heq hij
        · have hp : (j, i) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
          have hji := hω (j, i) hp
          simp only [i, j, Equiv.symm_apply_apply] at hji
          have hgood : goodPair y x = goodPair x y := (compl_inj_iff.mp (hbad_symm x y)).symm
          have hji' : ω ∈ goodPair x y := hgood ▸ (show ω ∈ goodPair y x from hji)
          simpa [goodPair, Set.mem_ofPred_eq] using hji'
      have hmul : P ω *ᵥ x - P ω *ᵥ y = P ω *ᵥ (x - y) := (Matrix.mulVec_sub _ _ _).symm
      rw [hmul]
      have h1sub : 0 ≤ 1 - ε := by linarith
      have h1add : 0 ≤ 1 + ε := by linarith
      have hle_sq : (1 - ε) ^ 2 ≤ 1 - ε := by nlinarith
      have hge_sq : 1 + ε ≤ (1 + ε) ^ 2 := by nlinarith
      have hlo' : ((1 - ε) * ‖WithLp.toLp 2 (x - y)‖) ^ 2 ≤
          ‖WithLp.toLp 2 (P ω *ᵥ (x - y))‖ ^ 2 := by
        calc ((1 - ε) * ‖WithLp.toLp 2 (x - y)‖) ^ 2
            = (1 - ε) ^ 2 * ‖WithLp.toLp 2 (x - y)‖ ^ 2 := by ring
          _ ≤ (1 - ε) * ‖WithLp.toLp 2 (x - y)‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hle_sq (sq_nonneg _)
          _ ≤ ‖WithLp.toLp 2 (P ω *ᵥ (x - y))‖ ^ 2 := hlo_hi.1
      have hhi' : ‖WithLp.toLp 2 (P ω *ᵥ (x - y))‖ ^ 2 ≤
          ((1 + ε) * ‖WithLp.toLp 2 (x - y)‖) ^ 2 := by
        calc ‖WithLp.toLp 2 (P ω *ᵥ (x - y))‖ ^ 2
            ≤ (1 + ε) * ‖WithLp.toLp 2 (x - y)‖ ^ 2 := hlo_hi.2
          _ ≤ (1 + ε) ^ 2 * ‖WithLp.toLp 2 (x - y)‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hge_sq (sq_nonneg _)
          _ = ((1 + ε) * ‖WithLp.toLp 2 (x - y)‖) ^ 2 := by ring
      exact ⟨(sq_le_sq₀ (mul_nonneg h1sub (norm_nonneg _)) (norm_nonneg _)).mp hlo',
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg h1add (norm_nonneg _))).mp hhi'⟩
  have hS_sq_bound : 1 - (T.card * (T.card - 1) : ℝ) *
      Real.exp (-sparseSubgaussianConst * ε ^ 2 * k * γ ^ 2) ≤ μ.real S_sq := by
    refine measureReal_compl_le hS_sq_meas ?_
    have hcompl_eq : S_sqᶜ = ⋃ p ∈ pairs, pairBad p := by
      simp only [S_sq, pairBad, Set.compl_iInter]
    rw [hcompl_eq]
    have hbad_le (p : Fin T.card × Fin T.card) :
        μ.real (pairBad p) ≤ 2 * Real.exp (-sparseSubgaussianConst * ε ^ 2 * k * γ ^ 2) := by
      have h1 := lemma_squared_result hP ((e.symm p.1).1 - (e.symm p.2).1) hε0 hε1
      have hcompl_id : μ.real (pairGood p) + μ.real (pairBad p) = 1 := by
        have h := measure_add_measure_compl₀
          (hmeas_pair (e.symm p.1).1 (e.symm p.2).1) (μ := μ)
        have h' := congrArg ENNReal.toReal h
        rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h'
        simpa [Measure.real, pairGood, pairBad] using h'
      linarith
    have hunion : μ.real (⋃ p ∈ pairs, pairBad p) ≤ ∑ p ∈ pairs, μ.real (pairBad p) :=
      measureReal_biUnion_finset_le pairs pairBad
    refine hunion.trans ?_
    have hsum_le : ∑ p ∈ pairs, μ.real (pairBad p) ≤
        ∑ _p ∈ pairs, (2 * Real.exp (-sparseSubgaussianConst * ε ^ 2 * k * γ ^ 2)) :=
      Finset.sum_le_sum fun p _ ↦ hbad_le p
    refine hsum_le.trans ?_
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hpairs_card : 2 * pairs.card = T.card * (T.card - 1) := by
      let opp : Finset (Fin T.card × Fin T.card) :=
        Finset.univ.filter fun p : Fin T.card × Fin T.card ↦ p.2 < p.1
      have hdisj : Disjoint pairs opp := by
        rw [Finset.disjoint_left]
        intro ⟨a, b⟩ ha hb
        simp only [pairs, opp, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        omega
      have hopp_card : opp.card = pairs.card := by
        refine Finset.card_bij (fun p _ ↦ (p.2, p.1))
          (fun p hp ↦ by simpa [pairs, opp] using hp)
          (fun p q _ _ hpq ↦ Prod.ext (congrArg Prod.snd hpq) (congrArg Prod.fst hpq))
          (fun p hp ↦ ⟨(p.2, p.1), by simpa [pairs, opp] using hp, rfl⟩)
      have hunion_eq : pairs ∪ opp = Finset.univ.offDiag := by
        ext ⟨a, b⟩
        simp only [Finset.mem_union, pairs, opp, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_offDiag]
        omega
      have hoff : (Finset.univ.offDiag : Finset (Fin T.card × Fin T.card)).card =
          T.card * (T.card - 1) := by
        rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
        cases T.card with
        | zero => simp
        | succ m => simp [Nat.mul_succ, Nat.succ_mul]
      rw [← hoff, ← hunion_eq, Finset.card_union_of_disjoint hdisj, hopp_card]
      ring
    have hcard_real : (pairs.card : ℝ) * 2 = (T.card : ℝ) * ((T.card : ℝ) - 1) := by
      by_cases hT0 : T.card = 0
      · have hp0 : pairs.card = 0 := by
          have h2 : 2 * pairs.card = 0 := by rw [hpairs_card, hT0, zero_mul]
          omega
        simp [hp0, hT0]
      · have hsub : ((T.card - 1 : ℕ) : ℝ) = (T.card : ℝ) - 1 :=
          Nat.cast_pred (Nat.pos_of_ne_zero hT0)
        have hr : ((2 * pairs.card : ℕ) : ℝ) = ((T.card * (T.card - 1) : ℕ) : ℝ) :=
          congrArg Nat.cast hpairs_card
        push_cast at hr
        rw [hsub] at hr
        linarith
    have hgoal : (pairs.card : ℝ) * (2 * Real.exp (-sparseSubgaussianConst * ε ^ 2 * k * γ ^ 2)) =
        (T.card * (T.card - 1) : ℝ) *
          Real.exp (-sparseSubgaussianConst * ε ^ 2 * k * γ ^ 2) := by
      calc (pairs.card : ℝ) * (2 * Real.exp (-sparseSubgaussianConst * ε ^ 2 * k * γ ^ 2))
          = ((pairs.card : ℝ) * 2) *
              Real.exp (-sparseSubgaussianConst * ε ^ 2 * k * γ ^ 2) := by ring
        _ = ((T.card : ℝ) * ((T.card : ℝ) - 1)) *
              Real.exp (-sparseSubgaussianConst * ε ^ 2 * k * γ ^ 2) := by rw [hcard_real]
        _ = (T.card * (T.card - 1) : ℝ) *
              Real.exp (-sparseSubgaussianConst * ε ^ 2 * k * γ ^ 2) := by ring
    exact hgoal.le
  exact hS_sq_bound.trans (measureReal_mono hsub_sq)

/-- Sparse sub-Gaussian vector inner-product preservation
(`\label{lemma: sub-gaussian vector inner product}`):
for any `x y : Fin n → ℝ` and `0 ≤ ε < 1`,
`|⟪P x, P y⟫ - ⟪x, y⟫| ≤ ε * ‖x‖_2 * ‖y‖_2` holds with probability at least
`1 - 4 * exp (-sparseSubgaussianConst * ε^2 * k * γ^2)`. -/
theorem lemma_subgaussian_vector_inner_product {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k n : ℕ} {γ : ℝ} {P : Ω → Matrix (Fin k) (Fin n) ℝ}
    (hP : IsSparseSubgaussianProjector μ k n γ P) (x y : Fin n → ℝ)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    1 - 4 * Real.exp (-sparseSubgaussianConst * ε ^ 2 * k * γ ^ 2) ≤
      μ.real {ω |
        (x ⬝ᵥ y) - ε * ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ ≤
          (P ω *ᵥ x) ⬝ᵥ (P ω *ᵥ y) ∧
        (P ω *ᵥ x) ⬝ᵥ (P ω *ᵥ y) ≤
          (x ⬝ᵥ y) + ε * ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖} := by
  have := isProbabilityMeasure_of_isSparseSubgaussianProjector hP
  let S : Set Ω := {ω |
    (x ⬝ᵥ y) - ε * ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ ≤
      (P ω *ᵥ x) ⬝ᵥ (P ω *ᵥ y) ∧
    (P ω *ᵥ x) ⬝ᵥ (P ω *ᵥ y) ≤
      (x ⬝ᵥ y) + ε * ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖}
  by_cases hxy : x = 0 ∨ y = 0
  · have huniv : S = Set.univ := by
      ext ω
      rcases hxy with rfl | rfl <;> simp [S, Matrix.mulVec_zero, dotProduct_zero, zero_dotProduct]
    change 1 - 4 * Real.exp (-sparseSubgaussianConst * ε ^ 2 * k * γ ^ 2) ≤ μ.real S
    rw [huniv]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one]
    have hexp : 0 ≤ 4 * Real.exp (-sparseSubgaussianConst * ε ^ 2 * k * γ ^ 2) := by positivity
    linarith
  · push Not at hxy
    rcases hxy with ⟨hx0, hy0⟩
    have hx_pos : 0 < ‖WithLp.toLp 2 x‖ := by
      rw [norm_pos_iff]
      intro h; exact hx0 (funext fun j ↦ congrFun (congrArg WithLp.ofLp h) j)
    have hy_pos : 0 < ‖WithLp.toLp 2 y‖ := by
      rw [norm_pos_iff]
      intro h; exact hy0 (funext fun j ↦ congrFun (congrArg WithLp.ofLp h) j)
    let u : Fin n → ℝ := fun j ↦ (‖WithLp.toLp 2 x‖)⁻¹ * x j
    let v : Fin n → ℝ := fun j ↦ (‖WithLp.toLp 2 y‖)⁻¹ * y j
    have hu_norm : ‖WithLp.toLp 2 u‖ ^ 2 = 1 := by
      have hu_eq : WithLp.toLp 2 u = (‖WithLp.toLp 2 x‖)⁻¹ • WithLp.toLp 2 x := rfl
      rw [hu_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
        inv_mul_cancel₀ hx_pos.ne', one_pow]
    have hv_norm : ‖WithLp.toLp 2 v‖ ^ 2 = 1 := by
      have hv_eq : WithLp.toLp 2 v = (‖WithLp.toLp 2 y‖)⁻¹ • WithLp.toLp 2 y := rfl
      rw [hv_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le),
        inv_mul_cancel₀ hy_pos.ne', one_pow]
    let goodPlus : Set Ω :=
      {ω | (1 - ε) * ‖WithLp.toLp 2 (u + v)‖ ^ 2 ≤ ‖WithLp.toLp 2 (P ω *ᵥ (u + v))‖ ^ 2 ∧
        ‖WithLp.toLp 2 (P ω *ᵥ (u + v))‖ ^ 2 ≤ (1 + ε) * ‖WithLp.toLp 2 (u + v)‖ ^ 2}
    let goodMinus : Set Ω :=
      {ω | (1 - ε) * ‖WithLp.toLp 2 (u - v)‖ ^ 2 ≤ ‖WithLp.toLp 2 (P ω *ᵥ (u - v))‖ ^ 2 ∧
        ‖WithLp.toLp 2 (P ω *ᵥ (u - v))‖ ^ 2 ≤ (1 + ε) * ‖WithLp.toLp 2 (u - v)‖ ^ 2}
    have hmeasP : NullMeasurableSet goodPlus μ := by
      have hm := aemeasurable_l2NormSq_mulVec hP (u + v)
      exact (hm.nullMeasurable measurableSet_Ici).inter (hm.nullMeasurable measurableSet_Iic)
    have hmeasM : NullMeasurableSet goodMinus μ := by
      have hm := aemeasurable_l2NormSq_mulVec hP (u - v)
      exact (hm.nullMeasurable measurableSet_Ici).inter (hm.nullMeasurable measurableSet_Iic)
    have hsub : goodPlus ∩ goodMinus ⊆ S := by
      intro ω ⟨hp, hm⟩
      simp only [goodPlus, goodMinus, Set.mem_ofPred_eq] at hp hm
      have hdot_norm (a b : Fin n → ℝ) :
          ‖WithLp.toLp 2 (a + b)‖ ^ 2 - ‖WithLp.toLp 2 (a - b)‖ ^ 2 = 4 * (a ⬝ᵥ b) := by
        rw [l2Norm_sq_eq_sum_sq, l2Norm_sq_eq_sum_sq]
        simp only [Pi.add_apply, Pi.sub_apply, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hdot_Pnorm (a b : Fin n → ℝ) :
          ‖WithLp.toLp 2 (P ω *ᵥ (a + b))‖ ^ 2 - ‖WithLp.toLp 2 (P ω *ᵥ (a - b))‖ ^ 2 =
            4 * ((P ω *ᵥ a) ⬝ᵥ (P ω *ᵥ b)) := by
        rw [Matrix.mulVec_add, Matrix.mulVec_sub, l2Norm_sq_eq_sum_sq, l2Norm_sq_eq_sum_sq]
        simp only [Pi.add_apply, Pi.sub_apply, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hsum_norm :
          ‖WithLp.toLp 2 (u + v)‖ ^ 2 + ‖WithLp.toLp 2 (u - v)‖ ^ 2 = 4 := by
        rw [l2Norm_sq_eq_sum_sq, l2Norm_sq_eq_sum_sq]
        have hu' : ∑ j : Fin n, u j ^ 2 = 1 := by rw [← l2Norm_sq_eq_sum_sq u, hu_norm]
        have hv' : ∑ j : Fin n, v j ^ 2 = 1 := by rw [← l2Norm_sq_eq_sum_sq v, hv_norm]
        simp only [Pi.add_apply, Pi.sub_apply, ← Finset.sum_add_distrib]
        calc ∑ j : Fin n, ((u j + v j) ^ 2 + (u j - v j) ^ 2)
            = ∑ j : Fin n, (2 * u j ^ 2 + 2 * v j ^ 2) :=
              Finset.sum_congr rfl fun j _ ↦ by ring
          _ = 2 * ∑ j : Fin n, u j ^ 2 + 2 * ∑ j : Fin n, v j ^ 2 := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ = 4 := by rw [hu', hv']; norm_num
      have huv_lo : (u ⬝ᵥ v) - ε ≤ (P ω *ᵥ u) ⬝ᵥ (P ω *ᵥ v) := by
        have hp1 := hp.1
        have hm2 := hm.2
        have hdn := hdot_norm u v
        have hdp := hdot_Pnorm u v
        have hsum : ‖WithLp.toLp 2 (u + v)‖ ^ 2 + ‖WithLp.toLp 2 (u - v)‖ ^ 2 = 4 := hsum_norm
        have hdiff : (‖WithLp.toLp 2 (u + v)‖ ^ 2 - ‖WithLp.toLp 2 (u - v)‖ ^ 2) -
            ε * (‖WithLp.toLp 2 (u + v)‖ ^ 2 + ‖WithLp.toLp 2 (u - v)‖ ^ 2) ≤
            ‖WithLp.toLp 2 (P ω *ᵥ (u + v))‖ ^ 2 - ‖WithLp.toLp 2 (P ω *ᵥ (u - v))‖ ^ 2 := by
          nlinarith
        rw [hdn, hsum, hdp] at hdiff
        linarith
      have huv_hi : (P ω *ᵥ u) ⬝ᵥ (P ω *ᵥ v) ≤ (u ⬝ᵥ v) + ε := by
        have hp2 := hp.2
        have hm1 := hm.1
        have hdn := hdot_norm u v
        have hdp := hdot_Pnorm u v
        have hsum : ‖WithLp.toLp 2 (u + v)‖ ^ 2 + ‖WithLp.toLp 2 (u - v)‖ ^ 2 = 4 := hsum_norm
        have hdiff : ‖WithLp.toLp 2 (P ω *ᵥ (u + v))‖ ^ 2 - ‖WithLp.toLp 2 (P ω *ᵥ (u - v))‖ ^ 2 ≤
            (‖WithLp.toLp 2 (u + v)‖ ^ 2 - ‖WithLp.toLp 2 (u - v)‖ ^ 2) +
              ε * (‖WithLp.toLp 2 (u + v)‖ ^ 2 + ‖WithLp.toLp 2 (u - v)‖ ^ 2) := by
          nlinarith
        rw [hdn, hsum, hdp] at hdiff
        linarith
      have hscale_orig : u ⬝ᵥ v =
          (‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖)⁻¹ * (x ⬝ᵥ y) := by
        simp only [u, v, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hscale_proj : (P ω *ᵥ u) ⬝ᵥ (P ω *ᵥ v) =
          (‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖)⁻¹ * ((P ω *ᵥ x) ⬝ᵥ (P ω *ᵥ y)) := by
        have hPu : P ω *ᵥ u = (‖WithLp.toLp 2 x‖)⁻¹ • (P ω *ᵥ x) := by
          ext i; simp [u, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
        have hPv : P ω *ᵥ v = (‖WithLp.toLp 2 y‖)⁻¹ • (P ω *ᵥ y) := by
          ext i; simp [v, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
        rw [hPu, hPv, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        ring
      have hxy_norm : 0 < ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ := mul_pos hx_pos hy_pos
      rw [hscale_orig, hscale_proj] at huv_lo huv_hi
      have hlo_mul := mul_le_mul_of_nonneg_left huv_lo hxy_norm.le
      have hhi_mul := mul_le_mul_of_nonneg_left huv_hi hxy_norm.le
      simp only [S, Set.mem_ofPred_eq]
      constructor <;> nlinarith [mul_inv_cancel₀ hxy_norm.ne']
    have hprob_inter : 1 - 4 * Real.exp (-sparseSubgaussianConst * ε ^ 2 * k * γ ^ 2) ≤
        μ.real (goodPlus ∩ goodMinus) := by
      refine measureReal_compl_le (hmeasP.inter hmeasM) ?_
      rw [Set.compl_inter]
      have h1 := lemma_squared_result hP (u + v) hε0 hε1
      have h2 := lemma_squared_result hP (u - v) hε0 hε1
      have hc1 : μ.real goodPlus + μ.real goodPlusᶜ = 1 := by
        have h := measure_add_measure_compl₀ hmeasP (μ := μ)
        have h' := congrArg ENNReal.toReal h
        rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h'
        simpa [Measure.real] using h'
      have hc2 : μ.real goodMinus + μ.real goodMinusᶜ = 1 := by
        have h := measure_add_measure_compl₀ hmeasM (μ := μ)
        have h' := congrArg ENNReal.toReal h
        rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h'
        simpa [Measure.real] using h'
      have hunion := measureReal_union_le goodPlusᶜ goodMinusᶜ (μ := μ)
      linarith
    exact hprob_inter.trans (measureReal_mono hsub)

end VectorConcentration

end Papers.arxiv_2406_14249
