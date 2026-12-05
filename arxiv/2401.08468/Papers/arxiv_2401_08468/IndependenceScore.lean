module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syamantak Kumar, Purnamrita Sarkar, Peter
   Bickel, Derek Bean, "Nonparametric Evaluation of Noisy ICA Solutions", arXiv:2401.08468,
   https://arxiv.org/abs/2401.08468, DOI: https://doi.org/10.52202/079017-4217. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08468.ScoreFunctional

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration

/-!
# Corrected Independence Score Identifiability

Population identifiability of the corrected characteristic-function independence score for noisy
Independent Component Analysis
(`arXiv:2401.08468`), proved under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2401_08468.IsNoisyICAModel.contDiff_two_charFun_source`,
  `Papers.arxiv_2401_08468.IsNoisyICAModel.contDiff_two_jointCharFun_source`.
- `Papers.arxiv_2401_08468.IsNoisyICAModel.icaJointCharFun_and_prod_obs_eq`.
- `Papers.arxiv_2401_08468.IsNoisyICAModel.independenceScore_eq_zero_iff`,
  `Papers.arxiv_2401_08468.IsNoisyICAModel.expectedIndependenceScore_eq_zero_iff`,
  `Papers.arxiv_2401_08468.rademacher_shear_independenceScore_ne_zero`,
  `Papers.arxiv_2401_08468.independenceScore_eq_zero_of_one_gaussian_shear`.

## Source correspondence
- `main_neurips.tex` (`arXiv:2401.08468`):
  - `\label{theorem:independence_score_correctness}` (lines 253, 391–399 & proof `§A.1`
    lines 1124–1185):
    `IsNoisyICAModel.contDiff_two_charFun_source`,
    `IsNoisyICAModel.contDiff_two_jointCharFun_source`,
    `IsNoisyICAModel.icaJointCharFun_and_prod_obs_eq`,
    `IsNoisyICAModel.independenceScore_eq_zero_iff`,
    `IsNoisyICAModel.expectedIndependenceScore_eq_zero_iff`,
    `rademacher_shear_independenceScore_ne_zero`,
    `independenceScore_eq_zero_of_one_gaussian_shear`.

## Source correspondence notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2401_08468

open Filter MeasureTheory ProbabilityTheory Complex
open scoped ENNReal NNReal Matrix RealInnerProductSpace Topology

section SourceCharFunRegularity

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {k : ℕ}
  {B : Matrix (Fin k) (Fin k) ℝ} {z g x : Ω → Fin k → ℝ} {V : Matrix (Fin k) (Fin k) ℝ}

/-- Under `IsNoisyICAModel`, every latent source coordinate `z_i` has a `C^2` characteristic
function on `ℝ`. -/
theorem IsNoisyICAModel.contDiff_two_charFun_source (h : IsNoisyICAModel P B z g x V)
    (i : Fin k) : ContDiff ℝ 2 (charFun (P.map (fun ω ↦ z ω i))) := by
  obtain ⟨hP, -, hmz, -, -, hmem, -⟩ := isNoisyICAModel_iff.mp h
  have hzi : Measurable (fun ω ↦ z ω i) := (measurable_pi_apply i).comp hmz
  have hmem_map : MemLp id (2 : ℕ) (P.map (fun ω ↦ z ω i)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hzi.aemeasurable).mpr (by simpa using hmem i)
  simpa using contDiff_charFun hmem_map

/-- Under `IsNoisyICAModel`, the latent source vector `z` in `EuclideanSpace ℝ (Fin k)` has a
`C^2` joint characteristic function. -/
theorem IsNoisyICAModel.contDiff_two_jointCharFun_source (h : IsNoisyICAModel P B z g x V) :
    ContDiff ℝ 2 (charFun (P.map (fun ω ↦ WithLp.toLp 2 (z ω)))) := by
  obtain ⟨hP, -, hmz, -, -, hmem, -⟩ := isNoisyICAModel_iff.mp h
  have hzLp : Measurable (fun ω ↦ WithLp.toLp 2 (z ω)) :=
    (WithLp.measurable_toLp 2 (Fin k → ℝ)).comp hmz
  have hmem_vec : MemLp (fun ω ↦ WithLp.toLp 2 (z ω)) (2 : ℕ) P := by
    rw [Nat.cast_ofNat, memLp_two_iff_integrable_sq_norm hzLp.aestronglyMeasurable]
    simp_rw [EuclideanSpace.real_norm_sq_eq]
    exact integrable_finsetSum Finset.univ fun i _ ↦ (hmem i).integrable_sq
  have hmem_map : MemLp id (2 : ℕ) (P.map (fun ω ↦ WithLp.toLp 2 (z ω))) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hzLp.aemeasurable).mpr hmem_vec
  simpa using contDiff_charFun hmem_map

end SourceCharFunRegularity

section Correctness

private lemma mul_cexp_eq_mul_cexp_sub {a b u v : ℂ} (h : a * Complex.exp u = b * Complex.exp v) :
    a = b * Complex.exp (v - u) := by
  calc a = a * Complex.exp u * Complex.exp (-u) := by
        rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    _ = b * Complex.exp (v - u) := by rw [h, mul_assoc, ← Complex.exp_add, sub_eq_add_neg]

private lemma hasDerivAt_finset_prod_div {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {f' : ι → ℂ}
    {x₀ : ℝ} (hf : ∀ a ∈ s, HasDerivAt (f a) (f' a) x₀) (hne : ∀ a ∈ s, f a x₀ ≠ 0) :
    HasDerivAt (fun x ↦ ∏ a ∈ s, f a x) ((∏ a ∈ s, f a x₀) * ∑ a ∈ s, f' a / f a x₀) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x₀ (1 : ℂ)
  | @insert a s has ih =>
    have ha := hf a (Finset.mem_insert_self a s); have ha_ne := hne a (Finset.mem_insert_self a s)
    have hs := ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
      (fun b hb ↦ hne b (Finset.mem_insert_of_mem hb))
    rw [show (fun x ↦ ∏ b ∈ insert a s, f b x) = fun x ↦ f a x * ∏ b ∈ s, f b x from
      funext fun _ ↦ Finset.prod_insert has]
    refine (ha.mul hs).congr_deriv ?_; rw [Finset.prod_insert has, Finset.sum_insert has]
    field_simp [ha_ne]

private lemma eventually_small_freq {α : Type*} [TopologicalSpace α] {k : ℕ}
    (M : Matrix (Fin k) (Fin k) ℝ) {ε : ℝ} {f : α → Fin k → ℝ} {x₀ : α}
    (hf : ContinuousAt f x₀) (hMT : ∀ l, |(Mᵀ *ᵥ f x₀) l| < ε)
    (hprod : ∀ j l, |f x₀ j * M j l| < ε) :
    ∀ᶠ x in 𝓝 x₀, (∀ l, |(Mᵀ *ᵥ f x) l| < ε) ∧ ∀ j l, |f x j * M j l| < ε := by
  refine Eventually.and (eventually_all.mpr fun l ↦ ?_)
    (eventually_all.mpr fun j ↦ eventually_all.mpr fun l ↦ ?_)
  · have hc : Continuous (fun w : Fin k → ℝ ↦ |(Mᵀ *ᵥ w) l|) := by
      simp only [Matrix.mulVec, dotProduct]; fun_prop
    exact (hc.continuousAt.comp hf).tendsto.eventually_lt_const (hMT l)
  · have hc : Continuous (fun w : Fin k → ℝ ↦ |w j * M j l|) := by fun_prop
    exact (hc.continuousAt.comp hf).tendsto.eventually_lt_const (hprod j l)

private lemma first_partial_logDeriv_eq {k : ℕ} (M Q : Matrix (Fin k) (Fin k) ℝ)
    (ψ : Fin k → ℝ → ℂ) (hψ_diff : ∀ l, Differentiable ℝ (ψ l)) {ε : ℝ}
    (hψ_ne : ∀ l, ∀ {u : ℝ}, |u| < ε → ψ l u ≠ 0)
    (hident : ∀ t : Fin k → ℝ, ∏ l : Fin k, ψ l ((Mᵀ *ᵥ t) l) =
      (∏ j : Fin k, ∏ l : Fin k, ψ l (t j * M j l)) * Complex.exp (↑(t ⬝ᵥ (Q *ᵥ t)) / 2))
    (r : Fin k) {t : Fin k → ℝ} (hMT : ∀ l, |(Mᵀ *ᵥ t) l| < ε)
    (hprod : ∀ j l, |t j * M j l| < ε) :
    let φ : Fin k → ℝ → ℂ := fun l u ↦ deriv (ψ l) u / ψ l u
    let er : Fin k → ℝ := Pi.single r 1
    ∑ l : Fin k, ↑(M r l) * φ l ((Mᵀ *ᵥ t) l) =
      (∑ l : Fin k, ↑(M r l) * φ l (t r * M r l)) +
        ↑((er ⬝ᵥ (Q *ᵥ t) + t ⬝ᵥ (Q *ᵥ er)) / 2) := by
  intro φ er; let γ : ℝ → Fin k → ℝ := fun s ↦ t + s • er; have hγ0 : γ 0 = t := by simp [γ]
  have hMT_γ : ∀ s l, (Mᵀ *ᵥ γ s) l = (Mᵀ *ᵥ t) l + s * M r l := fun s l ↦ by
    simp only [γ, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp [er, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hLHS_deriv : HasDerivAt (fun s ↦ ∏ l : Fin k, ψ l ((Mᵀ *ᵥ γ s) l))
      ((∏ l : Fin k, ψ l ((Mᵀ *ᵥ t) l)) * ∑ l : Fin k, ↑(M r l) * φ l ((Mᵀ *ᵥ t) l)) 0 := by
    have hd := hasDerivAt_finset_prod_div Finset.univ (f := fun l s ↦ ψ l ((Mᵀ *ᵥ γ s) l))
      (f' := fun l ↦ ↑(M r l) * deriv (ψ l) ((Mᵀ *ᵥ t) l)) (x₀ := 0) (fun l _ ↦ by
        rw [show (fun s ↦ ψ l ((Mᵀ *ᵥ γ s) l)) = fun s ↦ ψ l ((Mᵀ *ᵥ t) l + s * M r l) from
          funext fun s ↦ congr_arg (ψ l) (hMT_γ s l)]
        have hin : HasDerivAt (fun s : ℝ ↦ (Mᵀ *ᵥ t) l + s * M r l) (M r l) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (M r l)).const_add ((Mᵀ *ᵥ t) l)
        exact ((hψ_diff l ((Mᵀ *ᵥ t) l + 0 * M r l)).hasDerivAt.scomp 0 hin).congr_deriv
          (by simp [Complex.real_smul])) (fun l _ ↦ by rw [hγ0]; exact hψ_ne l (hMT l))
    simpa [hγ0, φ, mul_div_assoc] using hd
  have hp' : HasDerivAt (fun s ↦ ∏ j : Fin k, ∏ l : Fin k, ψ l ((γ s) j * M j l))
      ((∏ j : Fin k, ∏ l : Fin k, ψ l (t j * M j l)) *
        ∑ l : Fin k, ↑(M r l) * φ l (t r * M r l)) 0 := by
    let C : ℂ := ∏ j ∈ Finset.univ.erase r, ∏ l : Fin k, ψ l (t j * M j l)
    rw [show (fun s : ℝ ↦ ∏ j : Fin k, ∏ l : Fin k, ψ l ((γ s) j * M j l)) =
        fun s ↦ (∏ l : Fin k, ψ l ((t r * M r l) + s * M r l)) * C from funext fun s ↦ by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]; congr 1
      · exact Finset.prod_congr rfl fun l _ ↦ by simp [γ, er, add_mul]
      · exact Finset.prod_congr rfl fun j hj ↦ Finset.prod_congr rfl fun l _ ↦ by
          simp [γ, er, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]]
    have hdr := hasDerivAt_finset_prod_div Finset.univ
      (f := fun l (s : ℝ) ↦ ψ l (t r * M r l + s * M r l))
      (f' := fun l ↦ ↑(M r l) * deriv (ψ l) (t r * M r l)) (x₀ := 0) (fun l _ ↦ by
        have hin : HasDerivAt (fun s : ℝ ↦ t r * M r l + s * M r l) (M r l) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (M r l)).const_add (t r * M r l)
        exact ((hψ_diff l (t r * M r l + 0 * M r l)).hasDerivAt.scomp 0 hin).congr_deriv
          (by simp [Complex.real_smul]))
      (fun l _ ↦ by simp only [zero_mul, add_zero]; exact hψ_ne l (hprod r l))
    refine (hdr.mul_const C).congr_deriv ?_; simp only [zero_mul, add_zero, φ, mul_div_assoc]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun j ↦ ∏ l : Fin k, ψ l (t j * M j l)) (Finset.mem_univ r)]; ring
  have hQ_deriv : HasDerivAt (fun s ↦ Complex.exp (↑(γ s ⬝ᵥ (Q *ᵥ γ s)) / 2))
      (Complex.exp (↑(t ⬝ᵥ (Q *ᵥ t)) / 2) * ↑((er ⬝ᵥ (Q *ᵥ t) + t ⬝ᵥ (Q *ᵥ er)) / 2)) 0 := by
    rw [show (fun s : ℝ ↦ Complex.exp ((↑(γ s ⬝ᵥ (Q *ᵥ γ s)) : ℂ) / 2)) =
        fun s : ℝ ↦ Complex.exp ((↑(t ⬝ᵥ (Q *ᵥ t) / 2) : ℂ) +
          (s : ℂ) * (↑((er ⬝ᵥ (Q *ᵥ t) + t ⬝ᵥ (Q *ᵥ er)) / 2) : ℂ) +
          (s : ℂ) ^ 2 * (↑((er ⬝ᵥ (Q *ᵥ er)) / 2) : ℂ)) from
        funext fun s ↦ congr_arg Complex.exp <| by
      rw [show γ s ⬝ᵥ (Q *ᵥ γ s) = t ⬝ᵥ (Q *ᵥ t) + s * (er ⬝ᵥ (Q *ᵥ t) + t ⬝ᵥ (Q *ᵥ er)) +
          s ^ 2 * (er ⬝ᵥ (Q *ᵥ er)) by
        simp only [γ, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
          smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring]; push_cast; ring]
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
    have hlin : HasDerivAt (fun s : ℝ ↦ (↑(t ⬝ᵥ (Q *ᵥ t) / 2) : ℂ) +
          (s : ℂ) * (↑((er ⬝ᵥ (Q *ᵥ t) + t ⬝ᵥ (Q *ᵥ er)) / 2) : ℂ) +
          (s : ℂ) ^ 2 * (↑((er ⬝ᵥ (Q *ᵥ er)) / 2) : ℂ))
        (↑((er ⬝ᵥ (Q *ᵥ t) + t ⬝ᵥ (Q *ᵥ er)) / 2)) 0 :=
      ((((hasDerivAt_const (0 : ℝ) (↑(t ⬝ᵥ (Q *ᵥ t) / 2) : ℂ)).add
        (h1.mul_const (↑((er ⬝ᵥ (Q *ᵥ t) + t ⬝ᵥ (Q *ᵥ er)) / 2) : ℂ))).add
        ((h1.pow 2).mul_const (↑((er ⬝ᵥ (Q *ᵥ er)) / 2) : ℂ))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
    refine hlin.cexp.congr_deriv ?_; congr 2; simp
  have hRHS_deriv : HasDerivAt
      (fun s ↦ (∏ j : Fin k, ∏ l : Fin k, ψ l ((γ s) j * M j l)) *
        Complex.exp (↑(γ s ⬝ᵥ (Q *ᵥ γ s)) / 2))
      (((∏ j : Fin k, ∏ l : Fin k, ψ l (t j * M j l)) * Complex.exp (↑(t ⬝ᵥ (Q *ᵥ t)) / 2)) *
        ((∑ l : Fin k, ↑(M r l) * φ l (t r * M r l)) +
          ↑((er ⬝ᵥ (Q *ᵥ t) + t ⬝ᵥ (Q *ᵥ er)) / 2))) 0 :=
    (hp'.mul hQ_deriv).congr_deriv (by rw [hγ0]; ring)
  rw [show (fun s ↦ ∏ l : Fin k, ψ l ((Mᵀ *ᵥ γ s) l)) =
      fun s ↦ (∏ j : Fin k, ∏ l : Fin k, ψ l ((γ s) j * M j l)) *
        Complex.exp (↑(γ s ⬝ᵥ (Q *ᵥ γ s)) / 2) from funext fun s ↦ hident (γ s),
    hident t] at hLHS_deriv
  have hprod_ne : (∏ j : Fin k, ∏ l : Fin k, ψ l (t j * M j l)) *
      Complex.exp (↑(t ⬝ᵥ (Q *ᵥ t)) / 2) ≠ 0 := by
    rw [← hident t]; exact Finset.prod_ne_zero_iff.mpr fun l _ ↦ hψ_ne l (hMT l)
  exact mul_left_cancel₀ hprod_ne (hLHS_deriv.unique hRHS_deriv)

private lemma mixed_partial_logDeriv_eq_const {k : ℕ} (M Q : Matrix (Fin k) (Fin k) ℝ)
    (ψ : Fin k → ℝ → ℂ) (hψ_diff : ∀ l, Differentiable ℝ (ψ l))
    (hψ'_diff : ∀ l, Differentiable ℝ (deriv (ψ l))) {ε : ℝ}
    (hψ_ne : ∀ l, ∀ {u : ℝ}, |u| < ε → ψ l u ≠ 0)
    (hident : ∀ t : Fin k → ℝ, ∏ l : Fin k, ψ l ((Mᵀ *ᵥ t) l) =
      (∏ j : Fin k, ∏ l : Fin k, ψ l (t j * M j l)) * Complex.exp (↑(t ⬝ᵥ (Q *ᵥ t)) / 2))
    {r r' : Fin k} (hrr' : r ≠ r') (t : Fin k → ℝ)
    (hMT : ∀ l, |(Mᵀ *ᵥ t) l| < ε) (hprod : ∀ j l, |t j * M j l| < ε) :
    ∑ l : Fin k, ↑(M r l * M r' l) * deriv (fun u ↦ deriv (ψ l) u / ψ l u) ((Mᵀ *ᵥ t) l) =
      ↑((Pi.single r (1 : ℝ) ⬝ᵥ (Q *ᵥ Pi.single r' 1) +
        Pi.single r' 1 ⬝ᵥ (Q *ᵥ Pi.single r 1)) / 2) := by
  let φ : Fin k → ℝ → ℂ := fun l u ↦ deriv (ψ l) u / ψ l u
  let er : Fin k → ℝ := Pi.single r 1; let er' : Fin k → ℝ := Pi.single r' 1
  let κ : ℂ := ↑((er ⬝ᵥ (Q *ᵥ er') + er' ⬝ᵥ (Q *ᵥ er)) / 2)
  let γ' : ℝ → Fin k → ℝ := fun s ↦ t + s • er'; have hγ'0 : γ' 0 = t := by simp [γ']
  have hγ'_ev := eventually_small_freq M (f := γ') (x₀ := (0 : ℝ))
    (by fun_prop : Continuous γ').continuousAt (by rwa [hγ'0]) (by rwa [hγ'0])
  have hev_eq : (fun s ↦ ∑ l : Fin k, ↑(M r l) * φ l ((Mᵀ *ᵥ γ' s) l)) =ᶠ[𝓝 0]
      fun s ↦ (∑ l : Fin k, ↑(M r l) * φ l (t r * M r l)) +
        ↑((er ⬝ᵥ (Q *ᵥ t) + t ⬝ᵥ (Q *ᵥ er)) / 2) + ↑s * κ := by
    filter_upwards [hγ'_ev] with s hs
    rw [first_partial_logDeriv_eq M Q ψ hψ_diff hψ_ne hident r hs.1 hs.2,
      show γ' s r = t r by simp [γ', er', Pi.single_eq_of_ne hrr']]
    simp only [γ', κ, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      smul_dotProduct, dotProduct_smul, smul_eq_mul]; push_cast; ring
  have hd_lhs : HasDerivAt (fun s ↦ ∑ l : Fin k, ↑(M r l) * φ l ((Mᵀ *ᵥ γ' s) l))
      (∑ l : Fin k, ↑(M r l * M r' l) * deriv (φ l) ((Mᵀ *ᵥ t) l)) 0 := by
    have hterm : ∀ l ∈ (Finset.univ : Finset (Fin k)),
        HasDerivAt (fun s ↦ ↑(M r l) * φ l ((Mᵀ *ᵥ γ' s) l))
          (↑(M r l * M r' l) * deriv (φ l) ((Mᵀ *ᵥ t) l)) 0 := fun l _ ↦ by
      rw [show (fun s : ℝ ↦ ↑(M r l) * φ l ((Mᵀ *ᵥ γ' s) l)) =
          fun s ↦ ↑(M r l) * φ l ((Mᵀ *ᵥ t) l + s * M r' l) by
        ext s; congr 2
        simp only [γ', Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul]
        simp [er', Matrix.mulVec, dotProduct, Pi.single_apply]]
      have hin : HasDerivAt (fun s : ℝ ↦ (Mᵀ *ᵥ t) l + s * M r' l) (M r' l) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (M r' l)).const_add ((Mᵀ *ᵥ t) l)
      have hφ_d : DifferentiableAt ℝ (φ l) ((Mᵀ *ᵥ t) l + 0 * M r' l) := by
        have hu := hMT l; simp only [zero_mul, add_zero]
        exact (hψ'_diff l _).div (hψ_diff l _) (hψ_ne l hu)
      refine ((hφ_d.hasDerivAt.scomp 0 hin).const_mul (↑(M r l) : ℂ)).congr_deriv ?_
      simp only [add_zero, zero_mul, Complex.real_smul, Complex.ofReal_mul]; ring
    exact HasDerivAt.fun_sum hterm
  have hd_rhs : HasDerivAt (fun s : ℝ ↦ (∑ l : Fin k, ↑(M r l) * φ l (t r * M r l)) +
        ↑((er ⬝ᵥ (Q *ᵥ t) + t ⬝ᵥ (Q *ᵥ er)) / 2) + ↑s * κ) κ 0 :=
    (((hasDerivAt_const (0 : ℝ) _).add
      (Complex.ofRealCLM.hasDerivAt.mul_const κ)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
  rw [← hd_lhs.deriv, hev_eq.deriv_eq, hd_rhs.deriv]

private lemma charFun_eventuallyEq_gaussian_of_const_logDeriv {ψ : ℝ → ℂ} {a δ : ℝ}
    (hδ_pos : 0 < δ) (ha_pos : 0 < a) (hψ_diff : Differentiable ℝ ψ)
    (hψ'_diff : Differentiable ℝ (deriv ψ)) (hψ0 : ψ 0 = 1) (hψ'0 : deriv ψ 0 = 0)
    (hψ''0 : deriv (deriv ψ) 0 = -↑a) (hψ_ne : ∀ {u : ℝ}, |u| < δ → ψ u ≠ 0)
    (hφ'_const : ∀ {u : ℝ}, |u| < δ →
      deriv (fun x ↦ deriv ψ x / ψ x) u = deriv (fun x ↦ deriv ψ x / ψ x) 0) :
    ψ =ᶠ[𝓝 0] charFun (gaussianReal 0 a.toNNReal) := by
  let φ : ℝ → ℂ := fun x ↦ deriv ψ x / ψ x
  have hφ_diffAt : ∀ {u : ℝ}, |u| < δ → DifferentiableAt ℝ φ u :=
    fun {u} hu ↦ (hψ'_diff u).div (hψ_diff u) (hψ_ne hu)
  have hφ0 : φ 0 = 0 := by simp [φ, hψ'0, hψ0]
  have hφ'0 : deriv φ 0 = -↑a := by
    have hd_quot := ((hψ'_diff 0).hasDerivAt.div (hψ_diff 0).hasDerivAt
      (by rw [hψ0]; exact one_ne_zero)).deriv
    change deriv φ 0 = _ at hd_quot; rw [hd_quot, hψ0, hψ'0, hψ''0]; ring
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ_pos, hδ_pos⟩
  have hφ_linear : ∀ u ∈ Set.Ioo (-δ) δ, φ u = -↑a * ↑u := by
    let Φ : ℝ → ℂ := fun u ↦ φ u + ↑a * ↑u
    have hΦ_hasDeriv : ∀ u ∈ Set.Ioo (-δ) δ, HasDerivAt Φ 0 u := fun u hu ↦ by
      have hd1 : HasDerivAt φ (deriv φ u) u := (hφ_diffAt (abs_lt.mpr hu)).hasDerivAt
      have hd2 : HasDerivAt (fun x : ℝ ↦ (↑a : ℂ) * ↑x) (↑a) u :=
        (Complex.ofRealCLM.hasDerivAt.const_mul (↑a : ℂ)).congr_deriv (by simp)
      refine ((hd1.add hd2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      rw [hφ'_const (abs_lt.mpr hu), hφ'0]; ring
    intro u hu
    have hc := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun v hv ↦ (hΦ_hasDeriv v hv).differentiableAt.differentiableWithinAt)
      (fun v hv ↦ (hΦ_hasDeriv v hv).deriv) hu h0_mem
    rw [show Φ 0 = 0 by simp [Φ, hφ0]] at hc; dsimp only [Φ] at hc; linear_combination hc
  have hW_const : ∀ u ∈ Set.Ioo (-δ) δ, ψ u * Complex.exp ((↑a : ℂ) * (↑u) ^ 2 / 2) = 1 := by
    let W : ℝ → ℂ := fun u ↦ ψ u * Complex.exp ((↑a : ℂ) * (↑u) ^ 2 / 2)
    have hW_hasDeriv : ∀ u ∈ Set.Ioo (-δ) δ, HasDerivAt W 0 u := fun u hu ↦ by
      have hq : HasDerivAt (fun x : ℝ ↦ (↑a : ℂ) * (↑x) ^ 2 / (2 : ℂ)) ((↑a : ℂ) * ↑u) u :=
        (((((Complex.ofRealCLM.hasDerivAt).pow 2).const_mul (↑a : ℂ)).div_const
          (2 : ℂ)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
          (by simp; ring)
      have hE := hq.cexp.congr_deriv
        (show Complex.exp _ * _ = (↑a : ℂ) * ↑u * Complex.exp ((↑a : ℂ) * (↑u) ^ 2 / 2) by ring)
      have hψ'_eq := (div_eq_iff (hψ_ne (abs_lt.mpr hu))).mp (hφ_linear u hu)
      exact ((hψ_diff u).hasDerivAt.mul hE).congr_deriv (by rw [hψ'_eq]; ring)
    intro u hu
    have hc := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun v hv ↦ (hW_hasDeriv v hv).differentiableAt.differentiableWithinAt)
      (fun v hv ↦ (hW_hasDeriv v hv).deriv) hu h0_mem
    exact hc.trans (by simp [W, hψ0])
  filter_upwards [isOpen_Ioo.mem_nhds h0_mem] with u hu
  have heq := mul_cexp_eq_mul_cexp_sub (b := 1) (v := 0) (by simpa using hW_const u hu)
  rw [one_mul, zero_sub] at heq
  rw [heq, charFun_gaussianReal, Real.coe_toNNReal a ha_pos.le]; congr 1; push_cast; ring

section ModelIdentifiability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {k : ℕ}
  {B : Matrix (Fin k) (Fin k) ℝ} {z g x : Ω → Fin k → ℝ} {V : Matrix (Fin k) (Fin k) ℝ}

private lemma icaSource_charFun_eq (h : IsNoisyICAModel P B z g x V) (l : Fin k) (u : ℝ) :
    ∫ ω, Complex.exp (Complex.I * ↑(u * z ω l)) ∂P = charFun (P.map (fun ω ↦ z ω l)) u := by
  obtain ⟨-, -, hmz, -⟩ := isNoisyICAModel_iff.mp h
  have hzl : Measurable (fun ω ↦ z ω l) := (measurable_pi_apply l).comp hmz
  rw [charFun_apply_real, integral_map hzl.aemeasurable
    (by fun_prop : Continuous fun s : ℝ ↦ cexp (↑u * ↑s * I)).aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all P fun _ ↦ by dsimp only; congr 1; push_cast; ring)

/-- Joint and marginal-product characteristic function factorizations of `F *ᵥ x` under
`IsNoisyICAModel`. -/
theorem IsNoisyICAModel.icaJointCharFun_and_prod_obs_eq (h : IsNoisyICAModel P B z g x V)
    (F : Matrix (Fin k) (Fin k) ℝ) (t : Fin k → ℝ) :
    icaJointCharFun (P.map x) F t =
        (∏ l : Fin k, charFun (P.map (fun ω ↦ z ω l)) (((F * B)ᵀ *ᵥ t) l)) *
          Complex.exp (-↑(t ⬝ᵥ ((F * V * Fᵀ) *ᵥ t)) / 2) ∧
      icaProdMarginalCharFun (P.map x) F t =
        (∏ j : Fin k, ∏ l : Fin k, charFun (P.map (fun ω ↦ z ω l)) (t j * (F * B) j l)) *
          Complex.exp (-↑(t ⬝ᵥ (Matrix.diagonal (Matrix.diag (F * V * Fᵀ)) *ᵥ t)) / 2) := by
  have hx_aem : AEMeasurable x P := h.measurable_obs.aemeasurable; constructor
  · rw [icaJointCharFun_map hx_aem]
    simp_rw [show ∀ ω, t ⬝ᵥ (F *ᵥ x ω) = (Fᵀ *ᵥ t) ⬝ᵥ x ω from fun _ ↦ by
      rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]]
    rw [h.charFun_obs_eq (Fᵀ *ᵥ t)]; congr 1
    · exact Finset.prod_congr rfl fun l _ ↦ by
        rw [icaSource_charFun_eq h l, Matrix.mulVec_mulVec, ← Matrix.transpose_mul]
    · congr 3; congr 1
      calc (Fᵀ *ᵥ t) ⬝ᵥ (V *ᵥ (Fᵀ *ᵥ t))
        _ = (t ᵥ* F) ⬝ᵥ (V *ᵥ (Fᵀ *ᵥ t)) := by rw [Matrix.mulVec_transpose]
        _ = t ⬝ᵥ (F *ᵥ (V *ᵥ (Fᵀ *ᵥ t))) := (Matrix.dotProduct_mulVec t F _).symm
        _ = t ⬝ᵥ ((F * V * Fᵀ) *ᵥ t) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  · rw [icaProdMarginalCharFun_map hx_aem]
    have hterm : ∀ j : Fin k, ∫ ω, Complex.exp (Complex.I * ↑(t j * (F *ᵥ x ω) j)) ∂P =
        (∏ l : Fin k, charFun (P.map (fun ω ↦ z ω l)) (t j * (F * B) j l)) *
          Complex.exp (-↑((t j) ^ 2 * (F * V * Fᵀ) j j) / 2) := fun j ↦ by
      let vj : Fin k → ℝ := Fᵀ *ᵥ Pi.single j (t j)
      simp_rw [show ∀ ω, t j * (F *ᵥ x ω) j = vj ⬝ᵥ x ω from fun ω ↦ by
        simp only [vj]
        rw [← single_dotProduct (v := F *ᵥ x ω), Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]]
      rw [h.charFun_obs_eq vj]; congr 1
      · refine Finset.prod_congr rfl fun l _ ↦ ?_; rw [icaSource_charFun_eq h l]; congr 1
        simp only [vj, Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.transpose_apply,
          mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · congr 3; congr 1
        calc vj ⬝ᵥ (V *ᵥ vj)
          _ = (Pi.single j (t j) ᵥ* F) ⬝ᵥ (V *ᵥ vj) := by simp [vj]
          _ = Pi.single j (t j) ⬝ᵥ (F *ᵥ (V *ᵥ vj)) := (Matrix.dotProduct_mulVec _ F _).symm
          _ = Pi.single j (t j) ⬝ᵥ ((F * V * Fᵀ) *ᵥ Pi.single j (t j)) := by
            simp only [vj, Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = (t j) ^ 2 * (F * V * Fᵀ) j j := by
            simp [Matrix.mulVec, dotProduct, Pi.single_apply]; ring
    simp_rw [hterm, Finset.prod_mul_distrib, ← Complex.exp_sum]; congr 2; rw [dotProduct]
    simp only [Matrix.mulVec_diagonal, Matrix.diag_apply, Complex.ofReal_sum,
      ← Finset.sum_div, ← Finset.sum_neg_distrib]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring

private lemma independenceScore_eq_zero_of_isPermutedDiag (h : IsNoisyICAModel P B z g x V)
    {F D : Matrix (Fin k) (Fin k) ℝ} (hF : IsUnit F) (hD : IsPermutedDiag D) (hFD : F = D * B⁻¹)
    (t : Fin k → ℝ) : independenceScore (P.map x) F t = 0 := by
  obtain ⟨hP, hB, -⟩ := isNoisyICAModel_iff.mp h
  have hB_det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  have hFB : F * B = D := by
    rw [hFD, Matrix.mul_assoc, Matrix.nonsing_inv_mul B hB_det, Matrix.mul_one]
  have hx_aem : AEMeasurable x P := h.measurable_obs.aemeasurable
  obtain ⟨hjoint, hprod⟩ := h.icaJointCharFun_and_prod_obs_eq F t
  rw [independenceScore_def, icaSecondMoment_map_id hx_aem, h.secondMoment_eq]
  dsimp only; rw [hjoint, hprod, hFB]
  set Az := D * Matrix.diagonal (icaSourceVar P z) * Dᵀ; set Ag := F * V * Fᵀ
  have hΛ : F * (B * Matrix.diagonal (icaSourceVar P z) * Bᵀ + V) * Fᵀ = Az + Ag := by
    rw [Matrix.mul_add, Matrix.add_mul]; congr 1
    simp only [Az, ← hFB, Matrix.transpose_mul, Matrix.mul_assoc]
  have hAz_diag : Matrix.diagonal (Matrix.diag Az) = Az := by
    obtain ⟨b, hb⟩ := hD.exists_mul_diagonal_mul_transpose_eq_diagonal (icaSourceVar P z)
    rw [show Az = D * Matrix.diagonal (icaSourceVar P z) * Dᵀ from rfl, hb]
    ext i j; by_cases hij : i = j; · subst hij; simp
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hprod_eq : (∏ l : Fin k, charFun (P.map (fun ω ↦ z ω l)) ((Dᵀ *ᵥ t) l)) =
      ∏ j : Fin k, ∏ l : Fin k, charFun (P.map (fun ω ↦ z ω l)) (t j * D j l) := by
    obtain ⟨π, d, -, hDeq⟩ := hD.exists_nonzero_weights (hFB ▸ hF.mul hB)
    rw [diagonal_mul_permMatrix] at hDeq
    have hinner : ∀ j : Fin k, (∏ l : Fin k, charFun (P.map (fun ω ↦ z ω l)) (t j * D j l)) =
        charFun (P.map (fun ω ↦ z ω (π j))) (t j * d j) := fun j ↦ by
      rw [Finset.prod_eq_single (π j)]
      · rw [hDeq, Matrix.of_apply, ite_eq_left_iff.mpr fun h' ↦ (h' rfl).elim]
      · intro l _ hl
        rw [hDeq, Matrix.of_apply, ite_eq_right_iff.mpr fun h' ↦ (hl h').elim, mul_zero,
          charFun_zero, probReal_univ, Complex.ofReal_one]
      · exact fun hmem ↦ (hmem (Finset.mem_univ _)).elim
    simp_rw [hinner]; refine (Fintype.prod_equiv π _ _ fun j ↦ ?_).symm; congr 1
    rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single j]
    · rw [Matrix.transpose_apply, hDeq, Matrix.of_apply,
        ite_eq_left_iff.mpr fun h' ↦ (h' rfl).elim, mul_comm]
    · intro r hr; have hπ : π j ≠ π r := fun h' ↦ hr (π.injective h').symm
      rw [Matrix.transpose_apply, hDeq, Matrix.of_apply,
        ite_eq_right_iff.mpr fun h' ↦ (hπ h').elim, zero_mul]
  have hdiag_add : Matrix.diagonal (Matrix.diag (Az + Ag)) =
      Matrix.diagonal (Matrix.diag Az) + Matrix.diagonal (Matrix.diag Ag) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hΛ, hprod_eq, hdiag_add, hAz_diag, norm_eq_zero, sub_eq_zero, mul_assoc, mul_assoc,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 2; simp only [Matrix.add_mulVec, dotProduct_add]; push_cast; ring

private lemma prod_source_charFun_eq_of_independenceScore_eq_zero
    (h : IsNoisyICAModel P B z g x V) {F : Matrix (Fin k) (Fin k) ℝ}
    (hzero : ∀ t : Fin k → ℝ, independenceScore (P.map x) F t = 0) (t : Fin k → ℝ) :
    let M := F * B
    let Az := M * Matrix.diagonal (icaSourceVar P z) * Mᵀ
    let Q := Matrix.diagonal (Matrix.diag Az) - Az
    let ψ : Fin k → ℝ → ℂ := fun l ↦ charFun (P.map (fun ω ↦ z ω l))
    ∏ l : Fin k, ψ l ((Mᵀ *ᵥ t) l) =
      (∏ j : Fin k, ∏ l : Fin k, ψ l (t j * M j l)) * Complex.exp (↑(t ⬝ᵥ (Q *ᵥ t)) / 2) := by
  intro M Az Q ψ; have hz := hzero t
  have hx_aem : AEMeasurable x P := h.measurable_obs.aemeasurable
  obtain ⟨hjoint, hprod⟩ := h.icaJointCharFun_and_prod_obs_eq F t
  rw [independenceScore_def, icaSecondMoment_map_id hx_aem, h.secondMoment_eq] at hz
  dsimp only at hz; rw [hjoint, hprod, norm_eq_zero, sub_eq_zero] at hz
  set Ag := F * V * Fᵀ
  have hΛ : F * (B * Matrix.diagonal (icaSourceVar P z) * Bᵀ + V) * Fᵀ = Az + Ag := by
    rw [Matrix.mul_add, Matrix.add_mul]; congr 1
    simp only [Az, M, Matrix.transpose_mul, Matrix.mul_assoc]
  have hdiag_add : Matrix.diagonal (Matrix.diag (Az + Ag)) =
      Matrix.diagonal (Matrix.diag Az) + Matrix.diagonal (Matrix.diag Ag) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hΛ, hdiag_add, mul_assoc, mul_assoc, ← Complex.exp_add, ← Complex.exp_add] at hz
  rw [mul_cexp_eq_mul_cexp_sub hz]; congr 2
  simp only [Q, Matrix.add_mulVec, Matrix.sub_mulVec, dotProduct_add, dotProduct_sub]
  push_cast; ring

private lemma col_mul_eq_zero_of_independenceScore_eq_zero (h : IsNoisyICAModel P B z g x V)
    {F : Matrix (Fin k) (Fin k) ℝ} (hF : IsUnit F)
    (hzero : ∀ t : Fin k → ℝ, independenceScore (P.map x) F t = 0)
    (m r r' : Fin k) (hrr' : r ≠ r') : (F * B) r m * (F * B) r' m = 0 := by
  by_contra hm_ne
  obtain ⟨hP, hB, hmz, -, -, hmem_z, hmean_z, hng, -⟩ := isNoisyICAModel_iff.mp h
  set M := F * B; have hM : IsUnit M := hF.mul hB
  let ψ : Fin k → ℝ → ℂ := fun l ↦ charFun (P.map (fun ω ↦ z ω l))
  set Az := M * Matrix.diagonal (icaSourceVar P z) * Mᵀ
  set Q := Matrix.diagonal (Matrix.diag Az) - Az
  have hident := prod_source_charFun_eq_of_independenceScore_eq_zero h hzero
  have hψ_cd : ∀ l : Fin k, ContDiff ℝ 2 (ψ l) := fun l ↦ h.contDiff_two_charFun_source l
  have hψ_diff : ∀ l : Fin k, Differentiable ℝ (ψ l) :=
    fun l ↦ (hψ_cd l).differentiable (by norm_num)
  have hψ'_diff : ∀ l : Fin k, Differentiable ℝ (deriv (ψ l)) :=
    fun l ↦ (hψ_cd l).differentiable_deriv_two
  have hψ_zero : ∀ l : Fin k, ψ l 0 = 1 := fun l ↦ by simp [ψ, charFun_zero]
  have hnhds_ne : ∀ᶠ u : ℝ in 𝓝 0, ∀ l : Fin k, ψ l u ≠ 0 :=
    eventually_all.mpr fun l ↦ (hψ_cd l).continuous.continuousAt.eventually_ne
      (by rw [hψ_zero l]; exact one_ne_zero)
  obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.eventually_nhds_iff.mp hnhds_ne
  have hψ_ne : ∀ l : Fin k, ∀ {u : ℝ}, |u| < ε → ψ l u ≠ 0 := fun l {u} hu ↦
    hε_ball (by simpa [Real.dist_eq] using hu) l
  have hMT_det : IsUnit Mᵀ.det := by
    rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det M).mp hM
  let vm : Fin k → ℝ := (Mᵀ)⁻¹ *ᵥ Pi.single m 1
  have hMT_vm : Mᵀ *ᵥ vm = Pi.single m 1 := by
    simp only [vm, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Mᵀ hMT_det, Matrix.one_mulVec]
  have hvm_ev := eventually_small_freq M (f := fun u : ℝ ↦ u • vm) (x₀ := 0)
    (by fun_prop : Continuous fun u : ℝ ↦ u • vm).continuousAt
    (fun _ ↦ by simpa using hε_pos) (fun _ _ ↦ by simpa using hε_pos)
  obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ := Metric.eventually_nhds_iff.mp hvm_ev
  let δ : ℝ := min ε δ₀; have hδ_pos : 0 < δ := lt_min hε_pos hδ₀_pos
  have hu_small : ∀ {u : ℝ}, |u| < δ →
      (∀ l, |(Mᵀ *ᵥ (u • vm)) l| < ε) ∧ ∀ j l, |(u • vm) j * M j l| < ε := fun {u} hu ↦
    hδ₀_ball (by simpa [Real.dist_eq] using lt_of_lt_of_le hu (min_le_right _ _))
  let φ : Fin k → ℝ → ℂ := fun l u ↦ deriv (ψ l) u / ψ l u
  have hφ'_const : ∀ {u : ℝ}, |u| < δ → deriv (φ m) u = deriv (φ m) 0 := fun {u} hu ↦ by
    have heq_u := mixed_partial_logDeriv_eq_const M Q ψ hψ_diff hψ'_diff hψ_ne hident hrr'
      (u • vm) (hu_small hu).1 (hu_small hu).2
    have h0_s := hu_small (by simpa using hδ_pos : |(0 : ℝ)| < δ)
    have heq_0 := mixed_partial_logDeriv_eq_const M Q ψ hψ_diff hψ'_diff hψ_ne hident hrr'
      ((0 : ℝ) • vm) h0_s.1 h0_s.2
    have hMT_u : ∀ v : ℝ, Mᵀ *ᵥ (v • vm) = v • Pi.single m 1 := fun v ↦ by
      rw [Matrix.mulVec_smul, hMT_vm]
    rw [hMT_u u] at heq_u; rw [hMT_u 0] at heq_0
    have hsplit : ∀ v : ℝ, ∑ l : Fin k, ↑(M r l * M r' l) * deriv (φ l) ((v • Pi.single m 1) l) =
        ↑(M r m * M r' m) * deriv (φ m) v +
          ∑ l ∈ Finset.univ.erase m, ↑(M r l * M r' l) * deriv (φ l) 0 := fun v ↦ by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)]; congr 1; · simp
      · exact Finset.sum_congr rfl fun l hl ↦ by
          rw [Pi.smul_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hl), smul_zero]
    change ∑ l : Fin k, ↑(M r l * M r' l) * deriv (φ l) ((u • Pi.single m (1 : ℝ)) l) = _ at heq_u
    change ∑ l : Fin k, ↑(M r l * M r' l) * deriv (φ l) (((0 : ℝ) • Pi.single m 1) l) = _ at heq_0
    rw [hsplit u] at heq_u; rw [hsplit 0] at heq_0
    have hdiff : ↑(M r m * M r' m) * (deriv (φ m) u - deriv (φ m) 0) = 0 := by
      linear_combination heq_u - heq_0
    exact sub_eq_zero.mp (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hm_ne)
      (by simpa using hdiff))
  have hzm_meas : Measurable (fun ω ↦ z ω m) := (measurable_pi_apply m).comp hmz
  have hzm_mem2 : MemLp id (2 : ℕ) (P.map (fun ω ↦ z ω m)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hzm_meas.aemeasurable).mpr
      (by simpa using hmem_z m)
  have hψm_d1 : deriv (ψ m) 0 = 0 := by
    rw [← iteratedDeriv_one, iteratedDeriv_charFun_zero (hzm_mem2.mono_exponent (by norm_cast)),
      pow_one]
    simp_rw [pow_one]
    rw [integral_map hzm_meas.aemeasurable (f := fun x : ℝ ↦ x) measurable_id.aestronglyMeasurable]
    simp [hmean_z m]
  have hψm_d2 : deriv (deriv (ψ m)) 0 = -↑(icaSourceVar P z m) := by
    nth_rw 2 [← iteratedDeriv_one]
    rw [← iteratedDeriv_succ, iteratedDeriv_charFun_zero hzm_mem2, Complex.I_sq,
      integral_map hzm_meas.aemeasurable
        (by fun_prop : Continuous fun s : ℝ ↦ s ^ 2).aestronglyMeasurable, ← icaSourceVar_apply]
    ring
  have hcf_ev := charFun_eventuallyEq_gaussian_of_const_logDeriv hδ_pos (h.sourceVar_pos m)
    (hψ_diff m) (hψ'_diff m) (hψ_zero m) hψm_d1 hψm_d2
    (fun hu ↦ hψ_ne m (lt_of_lt_of_le hu (min_le_left _ _))) hφ'_const
  exact hng m 0 (icaSourceVar P z m).toNNReal (eq_gaussianReal_of_charFun_eventuallyEq hcf_ev)

/-- Exact identifiability of the corrected independence score: under `IsNoisyICAModel P B z g x V`,
an invertible candidate demixing matrix `F` satisfies `independenceScore (P.map x) F t = 0` for
all `t : Fin k → ℝ` if and only if `F = D * B⁻¹` for some permuted-diagonal matrix `D`. -/
theorem IsNoisyICAModel.independenceScore_eq_zero_iff (h : IsNoisyICAModel P B z g x V)
    {F : Matrix (Fin k) (Fin k) ℝ} (hF : IsUnit F) :
    (∀ t : Fin k → ℝ, independenceScore (P.map x) F t = 0) ↔
      ∃ D : Matrix (Fin k) (Fin k) ℝ, IsPermutedDiag D ∧ F = D * B⁻¹ := by
  refine ⟨fun hzero ↦ ?_, fun ⟨D, hD, hFD⟩ t ↦
    independenceScore_eq_zero_of_isPermutedDiag h hF hD hFD t⟩
  obtain ⟨-, hB, -⟩ := isNoisyICAModel_iff.mp h
  have hB_det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  refine ⟨F * B, isPermutedDiag_of_isUnit_of_col_mul_eq_zero (hF.mul hB)
    (col_mul_eq_zero_of_independenceScore_eq_zero h hF hzero), ?_⟩
  rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv B hB_det, Matrix.mul_one]

/-- Gaussian-averaged identifiability: under `IsNoisyICAModel P B z g x V`, an invertible matrix
`F` satisfies `expectedIndependenceScore (P.map x) F = 0` if and only if `F = D * B⁻¹` for some
permuted-diagonal matrix `D`. -/
theorem IsNoisyICAModel.expectedIndependenceScore_eq_zero_iff (h : IsNoisyICAModel P B z g x V)
    {F : Matrix (Fin k) (Fin k) ℝ} (hF : IsUnit F) :
    expectedIndependenceScore (P.map x) F = 0 ↔
      ∃ D : Matrix (Fin k) (Fin k) ℝ, IsPermutedDiag D ∧ F = D * B⁻¹ := by
  obtain ⟨hP, -⟩ := isNoisyICAModel_iff.mp h
  have hx_aem : AEMeasurable x P := h.measurable_obs.aemeasurable
  have hmem_map : ∀ i : Fin k, MemLp (fun y : Fin k → ℝ ↦ y i) 2 (P.map x) := fun i ↦
    (memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable hx_aem).mpr (h.memLp_obs i)
  rw [expectedIndependenceScore_eq_zero_iff_forall hmem_map F, h.independenceScore_eq_zero_iff hF]

/-- Concrete `k = 2` non-vacuity witness on the noisy Rademacher ICA model: the invertible upper
unitriangular shear matrix `F` (`F 0 0 = F 0 1 = F 1 1 = 1`, `F 1 0 = 0`) is not permuted-diagonal,
hence achieves a strictly positive independence score at some frequency `t` and a strictly positive
Gaussian-averaged independence score for every positive semidefinite noise covariance `V`. -/
theorem rademacher_shear_independenceScore_ne_zero {V : Matrix (Fin 2) (Fin 2) ℝ}
    (hV : V.PosSemidef) :
    let F : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else if i = j then 1 else 0
    let μ := (noisyICAMeasure (fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure) V).map
      (noisyICAObs (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (∃ t : Fin 2 → ℝ, independenceScore μ F t ≠ 0) ∧ 0 < expectedIndependenceScore μ F := by
  intro F μ
  have hmodel := isNoisyICAModel_rademacher (B := (1 : Matrix (Fin 2) (Fin 2) ℝ)) isUnit_one hV
  have hF_unit : IsUnit F := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]; dsimp [F]; norm_num
  have hnot_perm : ¬ ∃ D : Matrix (Fin 2) (Fin 2) ℝ,
      IsPermutedDiag D ∧ F = D * (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ := by
    rintro ⟨D, hD, hFD⟩
    rw [Matrix.inv_eq_right_inv (Matrix.one_mul (1 : Matrix (Fin 2) (Fin 2) ℝ)),
      Matrix.mul_one] at hFD
    subst hFD; obtain ⟨π, d, hDeq⟩ := isPermutedDiag_iff.mp hD
    have h00 : F 0 0 = 1 := by dsimp [F]
    have h01 : F 0 1 = 1 := by dsimp [F]
    rw [hDeq, Matrix.of_apply] at h00 h01
    have hp0 : (0 : Fin 2) = π 0 := by by_contra hne; simp [hne] at h00
    have hp1 : (1 : Fin 2) = π 0 := by by_contra hne; simp [hne] at h01
    exact Fin.zero_ne_one (hp0.trans hp1.symm)
  have hnot_all : ¬ ∀ t : Fin 2 → ℝ, independenceScore μ F t = 0 :=
    mt (hmodel.independenceScore_eq_zero_iff hF_unit).mp hnot_perm
  have hexp_ne : expectedIndependenceScore μ F ≠ 0 :=
    mt (hmodel.expectedIndependenceScore_eq_zero_iff hF_unit).mp hnot_perm
  push Not at hnot_all
  exact ⟨hnot_all, lt_of_le_of_ne (expectedIndependenceScore_nonneg μ F) hexp_ne.symm⟩

private noncomputable def oneGaussianSourceLaw : Fin 2 → Measure ℝ :=
  ![TauCeti.Probability.rademacherMeasure, gaussianReal 0 1]

private instance instIsProbabilityMeasure_oneGaussianSourceLaw (i : Fin 2) :
    IsProbabilityMeasure (oneGaussianSourceLaw i) := by
  fin_cases i <;> dsimp [oneGaussianSourceLaw] <;> infer_instance

private lemma memLp_oneGaussianSourceLaw (i : Fin 2) : MemLp id 2 (oneGaussianSourceLaw i) := by
  fin_cases i
  · exact (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr
      (TauCeti.Probability.integrable_rademacherMeasure _)
  · dsimp [oneGaussianSourceLaw]; exact IsGaussian.memLp_two_id

private lemma integral_oneGaussianSourceLaw (i : Fin 2) :
    ∫ s, s ∂(oneGaussianSourceLaw i) = 0 := by
  fin_cases i
  · exact TauCeti.Probability.integral_id_rademacherMeasure
  · exact integral_id_gaussianReal

private lemma integral_sq_oneGaussianSourceLaw (i : Fin 2) :
    ∫ s, s ^ 2 ∂(oneGaussianSourceLaw i) = 1 := by
  fin_cases i
  · simp [oneGaussianSourceLaw]
  · have hvar := variance_eq_sub (IsGaussian.memLp_two_id (μ := gaussianReal 0 1))
    rw [variance_id_gaussianReal] at hvar
    simp only [id_eq, NNReal.coe_one] at hvar
    rw [integral_id_gaussianReal] at hvar
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at hvar
    exact hvar.symm

private lemma charFun_oneGaussianSourceLaw_zero (u : ℝ) :
    charFun (oneGaussianSourceLaw 0) u = ↑(Real.cos u) :=
  TauCeti.Probability.charFun_rademacherMeasure u

private lemma charFun_oneGaussianSourceLaw_one (u : ℝ) :
    charFun (oneGaussianSourceLaw 1) u = Complex.exp (-↑(u ^ 2) / 2) := by
  dsimp [oneGaussianSourceLaw]
  rw [charFun_gaussianReal]
  simp [neg_div]

private lemma secondMoment_oneGaussian_eq {V : Matrix (Fin 2) (Fin 2) ℝ} (hV : V.PosSemidef) :
    icaSecondMoment (noisyICAMeasure oneGaussianSourceLaw V)
      (noisyICAObs (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 + V := by
  set P := noisyICAMeasure oneGaussianSourceLaw V
  have hP : IsProbabilityMeasure P := by
    dsimp [P]; rw [noisyICAMeasure_def]; infer_instance
  have hzi : ∀ i : Fin 2, AEMeasurable (fun ω ↦ noisyICASource ω i) P :=
    fun i ↦ ((measurable_pi_apply i).comp measurable_fst).aemeasurable
  have hind_z : iIndepFun (fun i ω ↦ noisyICASource ω i) P := by
    rw [iIndepFun_iff_map_fun_eq_pi_map hzi]
    have hfst : P.map (fun ω i ↦ noisyICASource ω i) = Measure.pi oneGaussianSourceLaw := by
      dsimp [P]; rw [noisyICAMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]
    rw [hfst]; congr 1; funext i
    exact (map_noisyICASource_eval oneGaussianSourceLaw V i).symm
  have hind_zg : IndepFun noisyICASource noisyICANoise P := by
    dsimp [P]; rw [noisyICAMeasure_def, noisyICASource_def, noisyICANoise_def]
    exact indepFun_prod measurable_id (WithLp.measurable_ofLp 2 (Fin 2 → ℝ))
  have hmem_z : ∀ i : Fin 2, MemLp (fun ω ↦ noisyICASource ω i) 2 P := fun i ↦
    (memLp_map_measure_iff aestronglyMeasurable_id (hzi i)).mp
      (by rw [map_noisyICASource_eval]; exact memLp_oneGaussianSourceLaw i)
  have hmean_z : ∀ i : Fin 2, ∫ ω, noisyICASource ω i ∂P = 0 := fun i ↦ by
    have hint := integral_map (hzi i) (f := fun s : ℝ ↦ s) measurable_id.aestronglyMeasurable
    rw [map_noisyICASource_eval, integral_oneGaussianSourceLaw i] at hint
    exact hint.symm
  have hsq_z : ∀ i : Fin 2, ∫ ω, (noisyICASource ω i) ^ 2 ∂P = 1 := fun i ↦ by
    have hint := integral_map (hzi i) (f := fun s : ℝ ↦ s ^ 2)
      (by fun_prop : Continuous fun s : ℝ ↦ s ^ 2).aestronglyMeasurable
    rw [map_noisyICASource_eval, integral_sq_oneGaussianSourceLaw i] at hint
    exact hint.symm
  have hmap_g : P.map Prod.snd = multivariateGaussian 0 V := by
    dsimp [P]; rw [noisyICAMeasure_def, Measure.map_snd_prod, measure_univ, one_smul]
  have hmg : ∀ i : Fin 2, AEMeasurable (fun ω ↦ noisyICANoise ω i) P := fun i ↦
    ((measurable_pi_apply i).comp
      ((WithLp.measurable_ofLp 2 (Fin 2 → ℝ)).comp measurable_snd)).aemeasurable
  have hmem_g : ∀ i : Fin 2, MemLp (fun ω ↦ noisyICANoise ω i) 2 P := fun i ↦ by
    refine (memLp_map_measure_iff aestronglyMeasurable_id (hmg i)).mp ?_
    have hcomp : (fun ω ↦ noisyICANoise ω i) =
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i) ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) measurable_snd, hmap_g,
      (measurePreserving_eval_multivariateGaussian (μ := 0) hV (i := i)).map_eq]
    exact IsGaussian.memLp_two_id
  have hmean_g : ∀ i : Fin 2, ∫ ω, noisyICANoise ω i ∂P = 0 := fun i ↦ by
    have hint := integral_map (hmg i) (f := fun s : ℝ ↦ s) measurable_id.aestronglyMeasurable
    have hcomp : (fun ω ↦ noisyICANoise ω i) =
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i) ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) measurable_snd, hmap_g,
      (measurePreserving_eval_multivariateGaussian (μ := 0) hV (i := i)).map_eq,
      integral_id_gaussianReal] at hint
    exact hint.symm
  have hcov_g : ∀ i j : Fin 2, ∫ ω, noisyICANoise ω i * noisyICANoise ω j ∂P = V i j := fun i j ↦ by
    have hcov := covariance_map (X := fun y : EuclideanSpace ℝ (Fin 2) ↦ y i)
      (Y := fun y : EuclideanSpace ℝ (Fin 2) ↦ y j) (μ := P)
      (by fun_prop) (by fun_prop) measurable_snd.aemeasurable
    rw [hmap_g, covariance_eval_multivariateGaussian hV i j] at hcov
    change V i j = cov[fun ω ↦ noisyICANoise ω i, fun ω ↦ noisyICANoise ω j; P] at hcov
    have hsub := covariance_eq_sub (hmem_g i) (hmem_g j)
    change cov[fun ω ↦ noisyICANoise ω i, fun ω ↦ noisyICANoise ω j; P] =
      (∫ ω, noisyICANoise ω i * noisyICANoise ω j ∂P) -
        (∫ ω, noisyICANoise ω i ∂P) * (∫ ω, noisyICANoise ω j ∂P) at hsub
    rw [← hcov, hmean_g i, hmean_g j, mul_zero, sub_zero] at hsub
    exact hsub.symm
  ext i j
  rw [icaSecondMoment_apply, Matrix.add_apply]
  have hcross : ∀ a b : Fin 2, ∫ ω, noisyICASource ω a * noisyICANoise ω b ∂P = 0 := fun a b ↦ by
    have hind : IndepFun (fun ω ↦ noisyICASource ω a) (fun ω ↦ noisyICANoise ω b) P :=
      hind_zg.comp (measurable_pi_apply a) (measurable_pi_apply b)
    rw [hind.integral_fun_mul_eq_mul_integral
      (hmem_z a).aestronglyMeasurable (hmem_g b).aestronglyMeasurable, hmean_z a, zero_mul]
  have hcross' : ∫ ω, noisyICANoise ω i * noisyICASource ω j ∂P = 0 := by
    rw [show (fun ω ↦ noisyICANoise ω i * noisyICASource ω j) =
      fun ω ↦ noisyICASource ω j * noisyICANoise ω i from funext fun _ ↦ mul_comm _ _, hcross j i]
  have hint1 : Integrable (fun ω ↦ noisyICASource ω i * noisyICASource ω j) P :=
    (hmem_z i).integrable_mul (hmem_z j)
  have hint2 : Integrable (fun ω ↦ noisyICASource ω i * noisyICANoise ω j) P :=
    (hmem_z i).integrable_mul (hmem_g j)
  have hint3 : Integrable (fun ω ↦ noisyICANoise ω i * noisyICASource ω j) P :=
    (hmem_g i).integrable_mul (hmem_z j)
  have hint4 : Integrable (fun ω ↦ noisyICANoise ω i * noisyICANoise ω j) P :=
    (hmem_g i).integrable_mul (hmem_g j)
  have hint12 : Integrable (fun ω ↦ noisyICASource ω i * noisyICASource ω j +
      noisyICASource ω i * noisyICANoise ω j) P := hint1.add hint2
  have hint34 : Integrable (fun ω ↦ noisyICANoise ω i * noisyICASource ω j +
      noisyICANoise ω i * noisyICANoise ω j) P := hint3.add hint4
  rw [show (fun ω ↦ noisyICAObs (1 : Matrix (Fin 2) (Fin 2) ℝ) ω i *
        noisyICAObs (1 : Matrix (Fin 2) (Fin 2) ℝ) ω j) =
      fun ω ↦ (noisyICASource ω i * noisyICASource ω j + noisyICASource ω i * noisyICANoise ω j) +
        (noisyICANoise ω i * noisyICASource ω j + noisyICANoise ω i * noisyICANoise ω j) by
      ext ω; simp [noisyICAObs_apply]; ring,
    integral_add hint12 hint34, integral_add hint1 hint2,
    integral_add hint3 hint4, hcross i j, hcross', hcov_g i j, add_zero, zero_add]
  congr 1
  by_cases hij : i = j
  · subst hij; simp only [Matrix.one_apply_eq, ← sq]; exact hsq_z i
  · rw [Matrix.one_apply_ne hij, (hind_z.indepFun hij).integral_fun_mul_eq_mul_integral
      (hmem_z i).aestronglyMeasurable (hmem_z j).aestronglyMeasurable, hmean_z i, zero_mul]

private lemma charFun_obs_oneGaussian_eq {V : Matrix (Fin 2) (Fin 2) ℝ} (hV : V.PosSemidef)
    (v : Fin 2 → ℝ) :
    ∫ ω, Complex.exp (Complex.I * ↑(v ⬝ᵥ noisyICAObs (1 : Matrix (Fin 2) (Fin 2) ℝ) ω))
      ∂(noisyICAMeasure oneGaussianSourceLaw V) =
      ↑(Real.cos (v 0)) * Complex.exp (-↑((v 1) ^ 2 + v ⬝ᵥ (V *ᵥ v)) / 2) := by
  set P := noisyICAMeasure oneGaussianSourceLaw V
  have hP : IsProbabilityMeasure P := by
    dsimp [P]; rw [noisyICAMeasure_def]; infer_instance
  have hzi : ∀ j : Fin 2, AEMeasurable (fun ω ↦ noisyICASource ω j) P :=
    fun j ↦ ((measurable_pi_apply j).comp measurable_fst).aemeasurable
  have hind_z : iIndepFun (fun j ω ↦ noisyICASource ω j) P := by
    rw [iIndepFun_iff_map_fun_eq_pi_map hzi]
    have hfst : P.map (fun ω i ↦ noisyICASource ω i) = Measure.pi oneGaussianSourceLaw := by
      dsimp [P]; rw [noisyICAMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]
    rw [hfst]; congr 1; funext j
    exact (map_noisyICASource_eval oneGaussianSourceLaw V j).symm
  have hind_zg : IndepFun noisyICASource noisyICANoise P := by
    dsimp [P]; rw [noisyICAMeasure_def, noisyICASource_def, noisyICANoise_def]
    exact indepFun_prod measurable_id (WithLp.measurable_ofLp 2 (Fin 2 → ℝ))
  let ez : (Fin 2 → ℝ) × EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun ω ↦ Complex.exp (Complex.I * ↑(v ⬝ᵥ noisyICASource ω))
  let eg : (Fin 2 → ℝ) × EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun ω ↦ Complex.exp (Complex.I * ↑(v ⬝ᵥ noisyICANoise ω))
  have hexp_split :
      (fun ω ↦ Complex.exp (Complex.I * ↑(v ⬝ᵥ noisyICAObs (1 : Matrix (Fin 2) (Fin 2) ℝ) ω))) =
      fun ω ↦ ez ω * eg ω := by
    ext ω; simp [ez, eg, noisyICAObs_apply, dotProduct_add, mul_add, Complex.exp_add]
  have hφ : Measurable (fun y : Fin 2 → ℝ ↦ Complex.exp (Complex.I * ↑(v ⬝ᵥ y))) := by
    simp only [dotProduct]; fun_prop
  have hmg : Measurable (noisyICANoise (k := 2)) :=
    (WithLp.measurable_ofLp 2 (Fin 2 → ℝ)).comp measurable_snd
  have hind : IndepFun ez eg P := hind_zg.comp hφ hφ
  rw [hexp_split, hind.integral_fun_mul_eq_mul_integral
    (hφ.comp measurable_fst).aestronglyMeasurable (hφ.comp hmg).aestronglyMeasurable]
  have hz_prod : ∫ ω, ez ω ∂P =
      ↑(Real.cos (v 0)) * Complex.exp (-↑((v 1) ^ 2) / 2) := by
    rw [show ez = fun ω ↦ ∏ j : Fin 2, Complex.exp (Complex.I * ↑(v j * noisyICASource ω j)) by
        ext ω; simp only [ez, dotProduct, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum],
      hind_z.integral_fun_prod_comp hzi
        (fun j ↦ (by fun_prop : Continuous fun s : ℝ ↦
          Complex.exp (Complex.I * ↑(v j * s))).aestronglyMeasurable),
      Fin.prod_univ_two]
    have hterm : ∀ j : Fin 2,
        ∫ ω, Complex.exp (Complex.I * ↑(v j * noisyICASource ω j)) ∂P =
          charFun (oneGaussianSourceLaw j) (v j) := fun j ↦ by
      rw [← map_noisyICASource_eval oneGaussianSourceLaw V j, charFun_apply_real,
        integral_map (hzi j)
          (by fun_prop : Continuous fun s : ℝ ↦ cexp (↑(v j) * ↑s * I)).aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all P fun _ ↦ by dsimp only; congr 1; push_cast; ring)
    rw [hterm 0, hterm 1, charFun_oneGaussianSourceLaw_zero, charFun_oneGaussianSourceLaw_one]
  have hg_cf : ∫ ω, eg ω ∂P = Complex.exp (-↑(v ⬝ᵥ (V *ᵥ v)) / 2) := by
    have hmap_g : P.map Prod.snd = multivariateGaussian 0 V := by
      dsimp [P]; rw [noisyICAMeasure_def, Measure.map_snd_prod, measure_univ, one_smul]
    have hcf := charFun_multivariateGaussian (μ := 0) hV (WithLp.toLp 2 v)
    rw [← hmap_g, charFun_apply, integral_map measurable_snd.aemeasurable (by fun_prop)] at hcf
    rw [show eg = fun ω ↦ Complex.exp (↑⟪ω.2, WithLp.toLp 2 v⟫ * Complex.I) by
      ext ω; simp [eg, noisyICANoise_apply, PiLp.inner_apply, dotProduct, mul_comm], hcf]
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
    congr 1; ring
  rw [hz_prod, hg_cf, mul_assoc, ← Complex.exp_add]
  simp only [neg_div]
  congr 2; push_cast; ring

/-- When one latent source component is Gaussian (`ν = ![rademacherMeasure, gaussianReal 0 1]`),
identifiability of the demixing matrix fails even for the second-moment-corrected independence
score: for `B = 1` and any positive semidefinite noise covariance `V`, the invertible upper
unitriangular shear `F = !![1, 1; 0, 1]` is not permuted-diagonal yet satisfies
`independenceScore (P.map x) F t = 0` for every frequency `t : Fin 2 → ℝ` and
`expectedIndependenceScore (P.map x) F = 0`. -/
theorem independenceScore_eq_zero_of_one_gaussian_shear {V : Matrix (Fin 2) (Fin 2) ℝ}
    (hV : V.PosSemidef) :
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let ν : Fin 2 → Measure ℝ := ![TauCeti.Probability.rademacherMeasure, gaussianReal 0 1]
    let P := noisyICAMeasure ν V
    let x := noisyICAObs B
    let F : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![0, 1]]
    IsUnit F ∧
      (¬ ∃ D : Matrix (Fin 2) (Fin 2) ℝ, IsPermutedDiag D ∧ F = D * B⁻¹) ∧
      (∀ t : Fin 2 → ℝ, independenceScore (P.map x) F t = 0) ∧
      expectedIndependenceScore (P.map x) F = 0 := by
  intro B ν P x F
  have hF_unit : IsUnit F := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]; dsimp [F]; norm_num
  have hnot_perm : ¬ ∃ D : Matrix (Fin 2) (Fin 2) ℝ, IsPermutedDiag D ∧ F = D * B⁻¹ := by
    rintro ⟨D, hD, hFD⟩
    have hBinv : B⁻¹ = 1 :=
      Matrix.inv_eq_right_inv (Matrix.one_mul (1 : Matrix (Fin 2) (Fin 2) ℝ))
    rw [hBinv, Matrix.mul_one] at hFD
    subst hFD; obtain ⟨π, d, hDeq⟩ := isPermutedDiag_iff.mp hD
    have h00 : F 0 0 = 1 := by dsimp [F]
    have h01 : F 0 1 = 1 := by dsimp [F]
    rw [hDeq, Matrix.of_apply] at h00 h01
    have hp0 : (0 : Fin 2) = π 0 := by by_contra hne; simp [hne] at h00
    have hp1 : (1 : Fin 2) = π 0 := by by_contra hne; simp [hne] at h01
    exact Fin.zero_ne_one (hp0.trans hp1.symm)
  have hx_aem : AEMeasurable x P := by
    have hmeas : Measurable x := by
      rw [measurable_pi_iff]
      intro i
      simp only [x, noisyICAObs_apply]
      fun_prop
    exact hmeas.aemeasurable
  have hindep_zero : ∀ t : Fin 2 → ℝ, independenceScore (P.map x) F t = 0 := by
    intro t
    rw [independenceScore_map hx_aem F t]
    dsimp only
    have hS : icaSecondMoment P x = 1 + V := secondMoment_oneGaussian_eq hV
    rw [hS]
    set Λ := F * (1 + V) * Fᵀ
    have hjoint_vec : ∀ ω, t ⬝ᵥ (F *ᵥ x ω) = (Fᵀ *ᵥ t) ⬝ᵥ x ω := fun _ ↦ by
      rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    simp_rw [hjoint_vec]
    have hjoint_cf : ∫ ω, Complex.exp (Complex.I * ↑((Fᵀ *ᵥ t) ⬝ᵥ x ω)) ∂P =
        ↑(Real.cos ((Fᵀ *ᵥ t) 0)) *
          Complex.exp (-↑(((Fᵀ *ᵥ t) 1) ^ 2 + (Fᵀ *ᵥ t) ⬝ᵥ (V *ᵥ (Fᵀ *ᵥ t))) / 2) :=
      charFun_obs_oneGaussian_eq hV (Fᵀ *ᵥ t)
    have hprod_split :
        (∏ j : Fin 2, ∫ ω, Complex.exp (Complex.I * ↑(t j * (F *ᵥ x ω) j)) ∂P) =
        (∫ ω, Complex.exp (Complex.I * ↑(t 0 * (F *ᵥ x ω) 0)) ∂P) *
          (∫ ω, Complex.exp (Complex.I * ↑(t 1 * (F *ᵥ x ω) 1)) ∂P) :=
      Fin.prod_univ_two _
    have hm0_vec : ∀ ω, t 0 * (F *ᵥ x ω) 0 = (Fᵀ *ᵥ Pi.single 0 (t 0)) ⬝ᵥ x ω := fun ω ↦ by
      rw [← single_dotProduct (v := F *ᵥ x ω), Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    have hm1_vec : ∀ ω, t 1 * (F *ᵥ x ω) 1 = (Fᵀ *ᵥ Pi.single 1 (t 1)) ⬝ᵥ x ω := fun ω ↦ by
      rw [← single_dotProduct (v := F *ᵥ x ω), Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    rw [hjoint_cf, hprod_split]
    simp_rw [hm0_vec, hm1_vec]
    have hm0_cf := charFun_obs_oneGaussian_eq hV (Fᵀ *ᵥ Pi.single 0 (t 0))
    have hm1_cf := charFun_obs_oneGaussian_eq hV (Fᵀ *ᵥ Pi.single 1 (t 1))
    dsimp only [oneGaussianSourceLaw] at hm0_cf hm1_cf
    dsimp only [x, P, B, ν]
    rw [hm0_cf, hm1_cf, norm_eq_zero, sub_eq_zero]
    have hcos_eq : Real.cos ((Fᵀ *ᵥ Pi.single 0 (t 0)) 0) *
        Real.cos ((Fᵀ *ᵥ Pi.single 1 (t 1)) 0) = Real.cos ((Fᵀ *ᵥ t) 0) := by
      have h0 : (Fᵀ *ᵥ Pi.single 0 (t 0)) 0 = t 0 := by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
          F, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Pi.single_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
        ring
      have h1 : (Fᵀ *ᵥ Pi.single 1 (t 1)) 0 = 0 := by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
          F, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Pi.single_apply, Fin.isValue, ↓reduceIte, zero_ne_one]
        ring
      have ht : (Fᵀ *ᵥ t) 0 = t 0 := by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
          F, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Fin.isValue]
        ring
      rw [h0, h1, ht, Real.cos_zero, mul_one]
    have hexp_eq :
        (((Fᵀ *ᵥ t) 1) ^ 2 + (Fᵀ *ᵥ t) ⬝ᵥ (V *ᵥ (Fᵀ *ᵥ t))) +
          t ⬝ᵥ (Matrix.diagonal (Matrix.diag Λ) *ᵥ t) =
        (((Fᵀ *ᵥ Pi.single 0 (t 0)) 1) ^ 2 +
            (Fᵀ *ᵥ Pi.single 0 (t 0)) ⬝ᵥ (V *ᵥ (Fᵀ *ᵥ Pi.single 0 (t 0)))) +
          (((Fᵀ *ᵥ Pi.single 1 (t 1)) 1) ^ 2 +
            (Fᵀ *ᵥ Pi.single 1 (t 1)) ⬝ᵥ (V *ᵥ (Fᵀ *ᵥ Pi.single 1 (t 1)))) +
          t ⬝ᵥ (Λ *ᵥ t) := by
      simp only [Λ, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
        Matrix.add_apply, Matrix.one_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
        Matrix.diag_apply]
      simp only [F, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Pi.single_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
      ring
    have hcexp_eq :
        Complex.exp (-↑((((Fᵀ *ᵥ Pi.single 0 (t 0)) 1) ^ 2 +
            (Fᵀ *ᵥ Pi.single 0 (t 0)) ⬝ᵥ (V *ᵥ (Fᵀ *ᵥ Pi.single 0 (t 0)))) +
          (((Fᵀ *ᵥ Pi.single 1 (t 1)) 1) ^ 2 +
            (Fᵀ *ᵥ Pi.single 1 (t 1)) ⬝ᵥ (V *ᵥ (Fᵀ *ᵥ Pi.single 1 (t 1)))) +
          t ⬝ᵥ (Λ *ᵥ t)) / 2) =
        Complex.exp (-↑(((Fᵀ *ᵥ Pi.single 0 (t 0)) 1) ^ 2 +
            (Fᵀ *ᵥ Pi.single 0 (t 0)) ⬝ᵥ (V *ᵥ (Fᵀ *ᵥ Pi.single 0 (t 0)))) / 2) *
          Complex.exp (-↑(((Fᵀ *ᵥ Pi.single 1 (t 1)) 1) ^ 2 +
            (Fᵀ *ᵥ Pi.single 1 (t 1)) ⬝ᵥ (V *ᵥ (Fᵀ *ᵥ Pi.single 1 (t 1)))) / 2) *
          Complex.exp (-↑(t ⬝ᵥ (Λ *ᵥ t)) / 2) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    calc ↑(Real.cos ((Fᵀ *ᵥ t) 0)) *
            Complex.exp (-↑(((Fᵀ *ᵥ t) 1) ^ 2 + (Fᵀ *ᵥ t) ⬝ᵥ (V *ᵥ (Fᵀ *ᵥ t))) / 2) *
            Complex.exp (-↑(t ⬝ᵥ (Matrix.diagonal (Matrix.diag Λ) *ᵥ t)) / 2)
      _ = ↑(Real.cos ((Fᵀ *ᵥ t) 0)) *
            Complex.exp (-↑((((Fᵀ *ᵥ t) 1) ^ 2 + (Fᵀ *ᵥ t) ⬝ᵥ (V *ᵥ (Fᵀ *ᵥ t))) +
              t ⬝ᵥ (Matrix.diagonal (Matrix.diag Λ) *ᵥ t)) / 2) := by
          rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
      _ = (↑(Real.cos ((Fᵀ *ᵥ Pi.single 0 (t 0)) 0)) *
            Complex.exp (-↑(((Fᵀ *ᵥ Pi.single 0 (t 0)) 1) ^ 2 +
              (Fᵀ *ᵥ Pi.single 0 (t 0)) ⬝ᵥ (V *ᵥ (Fᵀ *ᵥ Pi.single 0 (t 0)))) / 2)) *
            (↑(Real.cos ((Fᵀ *ᵥ Pi.single 1 (t 1)) 0)) *
              Complex.exp (-↑(((Fᵀ *ᵥ Pi.single 1 (t 1)) 1) ^ 2 +
                (Fᵀ *ᵥ Pi.single 1 (t 1)) ⬝ᵥ (V *ᵥ (Fᵀ *ᵥ Pi.single 1 (t 1)))) / 2)) *
            Complex.exp (-↑(t ⬝ᵥ (Λ *ᵥ t)) / 2) := by
          rw [hexp_eq, ← hcos_eq, Complex.ofReal_mul, hcexp_eq]; ring
  have hexp_zero : expectedIndependenceScore (P.map x) F = 0 := by
    simp [expectedIndependenceScore_def, hindep_zero]
  exact ⟨hF_unit, hnot_perm, hindep_zero, hexp_zero⟩

end ModelIdentifiability

end Correctness

end Papers.arxiv_2401_08468
