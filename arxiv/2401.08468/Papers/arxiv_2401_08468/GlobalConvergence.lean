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
public import Papers.arxiv_2401_08468.ContrastFunctions
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-!
# Pseudo-Euclidean Landscape, Global Convergence, and Even-Cumulant Specialization
Population contrast landscape on the pseudo-Euclidean quadric for noisy ICA (`arXiv:2401.08468`),
proved under standard Lean axioms: strict local extrema, observation/latent quadrics and Lagrange
stationarity, half-line third-derivative sign propagation and `D⁻¹ H` signature, indefinite-`D`
counterexample, definite regimes (`d_i > 0`, `d_i < 0`), and `2m`-cumulant corollaries (`k = 3`).
## Main declarations
- `Papers.arxiv_2401_08468.IsStrictLocalMaxOn`, `Papers.arxiv_2401_08468.IsStrictLocalMinOn`,
  `Papers.arxiv_2401_08468.pseudoQuadric`, `Papers.arxiv_2401_08468.latentQuadric`,
  `Papers.arxiv_2401_08468.IsPseudoLagrangeStationary`,
  `Papers.arxiv_2401_08468.HasStrictHalfLineThirdDerivSign`,
  `Papers.arxiv_2401_08468.stationary_lam_pos_and_inv_diag_hessian_sign`,
  `Papers.arxiv_2401_08468.global_convergence_indefinite_counterexample`,
  `Papers.arxiv_2401_08468.IsNoisyICAModel.stationary_landscape_pos`,
  `Papers.arxiv_2401_08468.IsNoisyICAModel.global_convergence_pos`,
  `Papers.arxiv_2401_08468.IsNoisyICAModel.stationary_trichotomy_pos`,
  `Papers.arxiv_2401_08468.IsNoisyICAModel.global_convergence_neg`,
  `Papers.arxiv_2401_08468.IsNoisyICAModel.stationary_landscape_neg`,
  `Papers.arxiv_2401_08468.IsNoisyICAModel.evenCumulant_global_convergence`,
  `Papers.arxiv_2401_08468.rademacher_three_source_global_convergence_witness`.
## Source correspondence
- `main_neurips.tex` (`arXiv:2401.08468`): `§4.1` (`\eqref{eq:powerobj}`,
  `\eqref{eq:transformed_objective}`, Corollary 3.1) and
  `§A.1` (`\eqref{original_optimization_problem}`–`\eqref{eq:dihii}`).
## Source correspondence notes
- In `\label{theorem:global_convergence}` (lines 746–749) and `§A.1` (lines 1274–1308), at `α_j = 0`
  `H_{jj} = -λ / d_j` (`λ > 0`) is positive when `d_j < 0` despite `(D⁻¹ H)_{jj} < 0`; for
  indefinite `D` a corner in `S_+` can fail (`global_convergence_indefinite_counterexample`), and
  corners satisfy `B⁻¹ u = ±√(d_i) e_i`.
-/
@[expose] public section
namespace Papers.arxiv_2401_08468
open Filter MeasureTheory ProbabilityTheory Set Asymptotics TauCeti.Probability
open Real (sq_sqrt sqrt_pos_of_pos)
open Matrix (diagonal mulVec_mulVec mulVec_smul one_mulVec dotProduct_mulVec transpose_nonsing_inv
  isUnit_iff_isUnit_det mulVec_diagonal mulVec_transpose transpose_transpose transpose_mul
  diagonal_transpose mul_nonsing_inv nonsing_inv_mul cons_val_zero cons_val_one PosDef PosSemidef)
open Finset (sum_congr mul_sum sum_add_distrib sum_sub_distrib sum_neg_distrib mem_filter
  add_sum_erase sum_eq_single sum_eq_add sum_eq_zero single_le_sum sum_le_sum sum_nonneg sum_nonpos
  abs_sum_le_sum_abs ne_of_mem_erase mem_erase one_lt_card card_univ)
open scoped ENNReal NNReal Matrix Topology
section StrictExtrema
variable {α β : Type*} [TopologicalSpace α] [Preorder β]
/-- Strict local maximum of `f` on `s` at `a`: eventually `f x < f a` on `s \ {a}` near `a`. -/
def IsStrictLocalMaxOn (f : α → β) (s : Set α) (a : α) : Prop := ∀ᶠ x in 𝓝[s \ {a}] a, f x < f a
@[simp, grind =] theorem isStrictLocalMaxOn_iff {f : α → β} {s : Set α} {a : α} : IsStrictLocalMaxOn
    f s a ↔ ∀ᶠ x in 𝓝[s \ {a}] a, f x < f a := Iff.rfl
/-- Strict local minimum of `f` on `s` at `a`: eventually `f a < f x` on `s \ {a}` near `a`. -/
def IsStrictLocalMinOn (f : α → β) (s : Set α) (a : α) : Prop := ∀ᶠ x in 𝓝[s \ {a}] a, f a < f x
@[simp, grind =] theorem isStrictLocalMinOn_iff {f : α → β} {s : Set α} {a : α} : IsStrictLocalMinOn
    f s a ↔ ∀ᶠ x in 𝓝[s \ {a}] a, f a < f x := Iff.rfl
private lemma strictMax_isLocalMax {f : α → β} {s : Set α} {a : α} (h : IsStrictLocalMaxOn f s a) :
    IsLocalMaxOn f s a := by
  rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff]; filter_upwards
    [eventually_nhdsWithin_iff.mp h] with x hx hxs
  exact (eq_or_ne x a).elim (fun e ↦ e ▸ le_rfl) fun hne ↦ (hx ⟨hxs, hne⟩).le
private lemma strictMin_isLocalMin {f : α → β} {s : Set α} {a : α} (h : IsStrictLocalMinOn f s a) :
    IsLocalMinOn f s a := strictMax_isLocalMax (β := βᵒᵈ) h
end StrictExtrema
variable {k : ℕ}
/-- Observation-space pseudo-Euclidean constraint quadric `{u | u ⬝ᵥ (C⁻¹ *ᵥ u) = 1}`. -/
noncomputable def pseudoQuadric (C : Matrix (Fin k) (Fin k) ℝ) : Set (Fin k → ℝ) :=
  {u | u ⬝ᵥ (C⁻¹ *ᵥ u) = 1}
theorem pseudoQuadric_def (C : Matrix (Fin k) (Fin k) ℝ) :
    pseudoQuadric C = {u | u ⬝ᵥ (C⁻¹ *ᵥ u) = 1} := rfl
@[simp, grind =] theorem mem_pseudoQuadric_iff {C : Matrix (Fin k) (Fin k) ℝ} {u : Fin k → ℝ} : u ∈
    pseudoQuadric C ↔ u ⬝ᵥ (C⁻¹ *ᵥ u) = 1 := Iff.rfl
/-- Latent diagonal pseudo-Euclidean constraint quadric `{α | ∑ i, (α i)^2 / d i = 1}`. -/
noncomputable def latentQuadric (d : Fin k → ℝ) : Set (Fin k → ℝ) := {α | ∑ i, (α i) ^ 2 / d i = 1}
theorem latentQuadric_def (d : Fin k → ℝ) : latentQuadric d = {α | ∑ i, (α i) ^ 2 / d i = 1} := rfl
@[simp, grind =] theorem mem_latentQuadric_iff {d α : Fin k → ℝ} : α ∈ latentQuadric d ↔ ∑ i, (α i)
    ^ 2 / d i = 1 := Iff.rfl
private lemma mul_inv_v {B : Matrix (Fin k) (Fin k) ℝ} (hB : IsUnit B) (v) : B *ᵥ (B⁻¹ *ᵥ v) = v :=
  by rw [mulVec_mulVec, mul_nonsing_inv B ((isUnit_iff_isUnit_det B).mp hB), one_mulVec]
private lemma inv_mul_v {B : Matrix (Fin k) (Fin k) ℝ} (hB : IsUnit B) (v) : B⁻¹ *ᵥ (B *ᵥ v) = v :=
  by rw [mulVec_mulVec, nonsing_inv_mul B ((isUnit_iff_isUnit_det B).mp hB), one_mulVec]
/-- For `d_i ≠ 0`, `u ∈ pseudoQuadric (B * diagonal d * Bᵀ)` iff `B⁻¹ *ᵥ u ∈ latentQuadric d`. -/
theorem mem_pseudoQuadric_iff_mem_latentQuadric (B : Matrix (Fin k) (Fin k) ℝ) {d : Fin k → ℝ} (hd :
  ∀ i, d i ≠ 0) (u : Fin k → ℝ) : u ∈ pseudoQuadric (B * diagonal d * Bᵀ) ↔ B⁻¹ *ᵥ u ∈ latentQuadric
  d := by rw [mem_pseudoQuadric_iff, mem_latentQuadric_iff, mul_diagonal_mul_transpose_inv B hd,
          Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
          transpose_nonsing_inv, transpose_transpose, ← mulVec_mulVec]; simp only [dotProduct,
          mulVec_diagonal, sq, div_eq_mul_inv]; rw [show (∑ i, (B⁻¹ *ᵥ u) i * ((d i)⁻¹ * (B⁻¹ *ᵥ u)
          i)) = ∑ i, (B⁻¹ *ᵥ u) i * (B⁻¹ *ᵥ u) i * (d i)⁻¹ from sum_congr rfl fun _ _ ↦ by ring]
private lemma ev_mulVec_iff {B : Matrix (Fin k) (Fin k) ℝ} (hB : IsUnit B) {S T : Set (Fin k → ℝ)}
  (hST : ∀ w, w ∈ S ↔ B⁻¹ *ᵥ w ∈ T) {u : Fin k → ℝ} {P : (Fin k → ℝ) → Prop} : (∀ᶠ w in 𝓝[S] u, P w)
  ↔ ∀ᶠ β in 𝓝[T] (B⁻¹ *ᵥ u), P (B *ᵥ β) := by
  have htm {M : Matrix (Fin k) (Fin k) ℝ} {A B' : Set (Fin k → ℝ)} {x : Fin k → ℝ} (h : ∀ v ∈ A, M
    *ᵥ v ∈ B') : Tendsto (M *ᵥ ·) (𝓝[A] x) (𝓝[B'] (M *ᵥ x)) := tendsto_nhdsWithin_iff.mpr
    ⟨((continuous_pi fun _ ↦ by
      simp only [Matrix.mulVec, dotProduct]; fun_prop : Continuous (M *ᵥ ·)).continuousAt).tendsto
        |>.mono_left nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall h⟩
  exact ⟨fun hw ↦ by
    have ht := htm (x := B⁻¹ *ᵥ u) fun β hβ ↦ by rwa [hST, inv_mul_v hB]
    rw [mul_inv_v hB] at ht; exact ht.eventually hw, fun hβ ↦ ((htm fun w ↦ (hST w).mp).eventually
      hβ).mono fun w hw ↦ by simpa only [mul_inv_v hB] using hw⟩
/-- Observation-space Lagrange stationarity `C⁻¹ ∇F((C⁻¹)ᵀ u) = ν C⁻¹ u` on `pseudoQuadric C`. -/
def IsPseudoLagrangeStationary (F : (Fin k → ℝ) → ℝ) (C : Matrix (Fin k) (Fin k) ℝ) (u : Fin k → ℝ)
    (ν : ℝ) : Prop := u ∈ pseudoQuadric C ∧ C⁻¹ *ᵥ gradVec F ((C⁻¹)ᵀ *ᵥ u) = ν • (C⁻¹ *ᵥ u)
@[simp, grind =] theorem isPseudoLagrangeStationary_iff {F : (Fin k → ℝ) → ℝ} {C : Matrix (Fin k)
    (Fin k) ℝ} {u : Fin k → ℝ} {ν : ℝ} : IsPseudoLagrangeStationary F C u ν ↔ u ∈ pseudoQuadric C ∧
    C⁻¹ *ᵥ gradVec F ((C⁻¹)ᵀ *ᵥ u) = ν • (C⁻¹ *ᵥ u) := Iff.rfl
/-- Latent-space Lagrange stationarity `h_i'(α_i / d_i) = λ α_i` on `latentQuadric d`. -/
def IsLatentLagrangeStationary (h : Fin k → ℝ → ℝ) (d α : Fin k → ℝ) (lam : ℝ) : Prop := α ∈
    latentQuadric d ∧ ∀ i, deriv (h i) (α i / d i) = lam * α i
@[simp, grind =] theorem isLatentLagrangeStationary_iff {h : Fin k → ℝ → ℝ} {d α : Fin k → ℝ} {lam :
    ℝ} : IsLatentLagrangeStationary h d α lam ↔ α ∈ latentQuadric d ∧ ∀ i, deriv (h i) (α i / d i) =
    lam * α i := Iff.rfl
private noncomputable def qCurve (d α w : Fin k → ℝ) (t : ℝ) (i : Fin k) : ℝ := √(1 - (∑ j, (w j) ^
    2 / d j) * t ^ 2) * α i + t * w i
private lemma qCurve_zero (d α w : Fin k → ℝ) : qCurve d α w 0 = α := by ext; simp [qCurve]
private lemma qCurve_tendsto {d α w : Fin k → ℝ} (hα : α ∈ latentQuadric d) (horth : ∑ i, α i * w i
  / d i = 0) : Tendsto (qCurve d α w) (𝓝 0) (𝓝[latentQuadric d] α) := by
  let q := ∑ j, (w j) ^ 2 / d j
  refine tendsto_nhdsWithin_iff.mpr ⟨by
    simpa only [qCurve_zero] using ((continuous_pi fun _ ↦ by unfold qCurve; fun_prop :
      Continuous (qCurve d α w)).continuousAt (x := 0)).tendsto,
        (((by fun_prop : Continuous fun t : ℝ ↦ 1 - q * t ^ 2).continuousAt (x := 0)).eventually
        (lt_mem_nhds (by simp : (0 : ℝ) < _))).mono fun t hqt ↦ ?_⟩
  have hpw (i) : (qCurve d α w t i) ^ 2 / d i = (1 - q * t ^ 2) * ((α i) ^ 2 / d i) + (2 * t * √(1 -
    q * t ^ 2)) * (α i * w i / d i) + t ^ 2 * ((w i) ^ 2 / d i) := by
    dsimp only [qCurve, q] at hqt ⊢; rw [add_sq, mul_pow, sq_sqrt hqt.le]; simp only
      [div_eq_mul_inv]; ring
  rw [mem_latentQuadric_iff]; simp_rw [hpw, sum_add_distrib, ← mul_sum, mem_latentQuadric_iff.mp hα,
    horth]; dsimp only [q]; ring
private lemma qCurve_deriv (d α w : Fin k → ℝ) (i : Fin k) : HasDerivAt (fun t ↦ qCurve d α w t i)
  (w i) 0 := by
  have hp : HasDerivAt (fun t : ℝ ↦ 1 - (∑ j, (w j) ^ 2 / d j) * t ^ 2) 0 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 (0 : ℝ)).const_mul _)
  simpa [qCurve, Function.comp_def] using (((Real.hasDerivAt_sqrt (by norm_num)).comp 0
    hp).mul_const (α i)).fun_add ((hasDerivAt_id' (0 : ℝ)).mul_const (w i))
private def tan2 (d α : Fin k → ℝ) (i₁ i₂ l : Fin k) : ℝ := if l = i₁ then α i₂ * d i₁ else if l =
    i₂ then -(α i₁ * d i₂) else 0
private lemma tan2_orth {d : Fin k → ℝ} (hd : ∀ i, d i ≠ 0) (α : Fin k → ℝ) {i₁ i₂ : Fin k} (hne :
  i₁ ≠ i₂) : ∑ l, α l * tan2 d α i₁ i₂ l / d l = 0 := by
  rw [sum_eq_add i₁ i₂ hne (fun l _ ⟨h1, h2⟩ ↦ by simp [tan2, h1, h2]) (by simp) (by simp)]; simp
    only [tan2, ↓reduceIte, hne.symm]; have := hd i₁; have := hd i₂; field_simp; ring
private lemma exists_ne_zero_quad {d α : Fin k → ℝ} (hα : α ∈ latentQuadric d) :
    ∃ i, α i ≠ 0 := by by_contra! h0; rw [mem_latentQuadric_iff] at hα; simp [h0] at hα
/-- First-order Lagrange multiplier necessity for local extrema on `latentQuadric d`. -/
theorem exists_isLatentLagrangeStationary_of_isLocalExtrOn {h : Fin k → ℝ → ℝ} {d : Fin k → ℝ} (hd :
  ∀ i, d i ≠ 0) {α : Fin k → ℝ} (hα : α ∈ latentQuadric d) (hdiff : ∀ i, DifferentiableAt ℝ (h i) (α
  i / d i)) (hextr : IsLocalExtrOn (fun β ↦ ∑ i, h i (β i / d i)) (latentQuadric d) α) : ∃ lam : ℝ,
  IsLatentLagrangeStationary h d α lam := by
  classical obtain ⟨i₀, hi₀⟩ := exists_ne_zero_quad hα; refine ⟨deriv (h i₀) (α i₀ / d i₀) / α i₀,
    hα, fun j ↦ ?_⟩; by_cases hji : j = i₀
  · rw [hji]; exact (div_mul_cancel₀ _ hi₀).symm
  · let w := tan2 d α i₀ j; have htend := qCurve_tendsto hα (tan2_orth hd α (Ne.symm hji)); have
      hloc : IsLocalExtr (fun t ↦ ∑ l, h l (qCurve d α w t l / d l)) 0 := hextr.imp
      (fun hm ↦ (htend.eventually hm).mono fun _ ht ↦ by simpa [qCurve_zero] using ht)
      (fun hm ↦ (htend.eventually hm).mono fun _ ht ↦ by simpa [qCurve_zero] using ht)
    have hzero := hloc.hasDerivAt_eq_zero <| HasDerivAt.fun_sum (u := Finset.univ) fun l _ ↦ by
      simpa [Function.comp_def] using HasDerivAt.comp (h₂ := h l) (h := fun t ↦ qCurve d α w t l / d
        l) 0 (by rw [qCurve_zero]; exact (hdiff l).hasDerivAt) ((qCurve_deriv d α w l).div_const (d
        l))
    rw [sum_eq_add i₀ j (Ne.symm hji) (fun l _ ⟨h1, h2⟩ ↦ by simp [w, tan2, h1, h2]) (by simp)
      (by simp)] at hzero; simp only [w, tan2, ↓reduceIte, hji] at hzero; have := hd i₀; have := hd
      j; field_simp at hzero ⊢; linarith
section WithModel
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B V : Matrix (Fin k) (Fin k) ℝ} {z g x : Ω
  → Fin k → ℝ} {Φ : Measure ℝ → ℝ} {𝓜 : Set (Measure ℝ)}
private lemma mem_quad_diff_iff (hB : IsUnit B) {d : Fin k → ℝ} (hd : ∀ i, d i ≠ 0) (u w : Fin k →
  ℝ) : w ∈ pseudoQuadric (B * diagonal d * Bᵀ) \ {u} ↔ B⁻¹ *ᵥ w ∈ latentQuadric d \ {B⁻¹ *ᵥ u} :=
  and_congr (mem_pseudoQuadric_iff_mem_latentQuadric B hd w) <| not_congr ⟨fun heq ↦ by
    rw [mem_singleton_iff] at heq ⊢; rw [heq], fun heq ↦ by
    rw [mem_singleton_iff] at heq ⊢; simpa [mul_inv_v hB] using congrArg (B *ᵥ ·) heq⟩
variable (hm : IsNoisyICAModel P B z g x V) (hΦ : HasContrastProperties Φ 𝓜)
  (hz𝓜 : ∀ i, P.map (z · i) ∈ 𝓜)
include hm hΦ hz𝓜
/-- Equivalence between observation-space and latent-space Lagrange stationarity (`ν = lam`). -/
theorem IsNoisyICAModel.isPseudoLagrangeStationary_iff_isLatentLagrangeStationary {d : Fin k → ℝ}
  (hd : ∀ i, d i ≠ 0) {u : Fin k → ℝ} {ν : ℝ} (hdiff : ∀ i, DifferentiableAt ℝ (scalarContrast Φ
  (P.map (z · i))) ((B⁻¹ *ᵥ u) i / d i)) : IsPseudoLagrangeStationary (vecContrast Φ P x) (B *
  diagonal d * Bᵀ) u ν ↔ IsLatentLagrangeStationary (fun i ↦ scalarContrast Φ (P.map (z · i))) d
  (B⁻¹ *ᵥ u) ν := by
  set C := B * diagonal d * Bᵀ
  rw [isPseudoLagrangeStationary_iff, isLatentLagrangeStationary_iff,
    mem_pseudoQuadric_iff_mem_latentQuadric B hd u, show (C⁻¹)ᵀ = C⁻¹ by
      rw [transpose_nonsing_inv]; simp [C, transpose_mul, diagonal_transpose, Matrix.mul_assoc],
    hm.gradVec_vecContrast_quasiOrth_inv_eq hΦ hz𝓜 hd hdiff]
  refine and_congr_right fun _ ↦ ⟨fun heq i ↦ ?_, fun hlat ↦ ?_⟩
  · have hBC (v) : Bᵀ *ᵥ (C⁻¹ *ᵥ v) = diagonal (fun i ↦ (d i)⁻¹) *ᵥ (B⁻¹ *ᵥ v) := by
      rw [mulVec_mulVec, transpose_mul_mul_diagonal_mul_transpose_inv hm.2.1 hd, ← mulVec_mulVec]
    have h1 := congrArg (fun v ↦ (Bᵀ *ᵥ v) i) heq
    rw [mulVec_smul, hBC, hBC, inv_mul_v hm.2.1] at h1
    simp only [Pi.smul_apply, mulVec_diagonal, smul_eq_mul] at h1
    exact mul_left_cancel₀ (inv_ne_zero (hd i)) (by linarith)
  · rw [show (fun l ↦ deriv (scalarContrast Φ (P.map (z · l))) ((B⁻¹ *ᵥ u) l / d l)) = ν • (B⁻¹ *ᵥ
      u) from funext hlat, mulVec_smul, mul_inv_v hm.2.1, mulVec_smul]
private lemma obs_rel_iff {d : Fin k → ℝ} (hd : ∀ i, d i ≠ 0) {S T : Set (Fin k → ℝ)} (hST : ∀ w, w
  ∈ S ↔ B⁻¹ *ᵥ w ∈ T) (u : Fin k → ℝ) (R : ℝ → ℝ → Prop) : (∀ᶠ w in 𝓝[S] u, R (vecContrast Φ P x ((B
  * diagonal d * Bᵀ)⁻¹ *ᵥ w)) (vecContrast Φ P x ((B * diagonal d * Bᵀ)⁻¹ *ᵥ u))) ↔ ∀ᶠ β in 𝓝[T]
  (B⁻¹ *ᵥ u), R (∑ i, scalarContrast Φ (P.map (z · i)) (β i / d i)) (∑ i, scalarContrast Φ (P.map (z
  · i)) ((B⁻¹ *ᵥ u) i / d i)) := by
  simp only [ev_mulVec_iff hm.2.1 hST, hm.vecContrast_quasiOrth_inv_eq_sum_scalarContrast hΦ hz𝓜 hd,
    inv_mul_v hm.2.1]
/-- First-order Lagrange multiplier necessity on `pseudoQuadric C` under `IsNoisyICAModel`. -/
theorem IsNoisyICAModel.exists_isPseudoLagrangeStationary_of_isLocalExtrOn {d : Fin k → ℝ} (hd : ∀
  i, d i ≠ 0) {u : Fin k → ℝ} (hu : u ∈ pseudoQuadric (B * diagonal d * Bᵀ)) (hdiff : ∀ i,
  DifferentiableAt ℝ (scalarContrast Φ (P.map (z · i))) ((B⁻¹ *ᵥ u) i / d i)) (hextr : IsLocalExtrOn
  (fun w ↦ vecContrast Φ P x ((B * diagonal d * Bᵀ)⁻¹ *ᵥ w)) (pseudoQuadric (B * diagonal d * Bᵀ))
  u) : ∃ ν : ℝ, IsPseudoLagrangeStationary (vecContrast Φ P x) (B * diagonal d * Bᵀ) u ν := by
  have hmem := mem_pseudoQuadric_iff_mem_latentQuadric B hd; obtain ⟨lam, hstat⟩ :=
    exists_isLatentLagrangeStationary_of_isLocalExtrOn hd ((hmem u).mp hu) hdiff (hextr.imp
    (obs_rel_iff hm hΦ hz𝓜 hd hmem u fun a b ↦ b ≤ a).mp (obs_rel_iff hm hΦ hz𝓜 hd hmem u (· ≤
    ·)).mp); exact ⟨lam, (hm.isPseudoLagrangeStationary_iff_isLatentLagrangeStationary hΦ hz𝓜 hd
    hdiff).mpr hstat⟩
end WithModel
/-- Even `C³` curve vanishing to order `2` at `0` with strict constant `g'''` sign on `(0, ∞)`. -/
def HasStrictHalfLineThirdDerivSign (g : ℝ → ℝ) : Prop := ContDiff ℝ 3 g ∧ (∀ x, g (-x) = g x) ∧ g 0
    = 0 ∧ deriv g 0 = 0 ∧ iteratedDeriv 2 g 0 = 0 ∧ ((∀ x, 0 < x → 0 < iteratedDeriv 3 g x) ∨ (∀ x,
    0 < x → iteratedDeriv 3 g x < 0))
@[simp, grind =] theorem hasStrictHalfLineThirdDerivSign_iff {g : ℝ → ℝ} :
    HasStrictHalfLineThirdDerivSign g ↔ ContDiff ℝ 3 g ∧ (∀ x, g (-x) = g x) ∧ g 0 = 0 ∧ deriv g 0 =
    0 ∧ iteratedDeriv 2 g 0 = 0 ∧ ((∀ x, 0 < x → 0 < iteratedDeriv 3 g x) ∨ (∀ x, 0 < x →
    iteratedDeriv 3 g x < 0)) := Iff.rfl
private lemma deriv_neg_even {f : ℝ → ℝ} (hf : Differentiable ℝ f) (he : ∀ x, f (-x) = f x) (x : ℝ)
  : deriv f (-x) = -deriv f x := by
  have hd : HasDerivAt (fun t ↦ f (-t)) (deriv f (-x) * -1) x := (hf (-x)).hasDerivAt.comp x
    (hasDerivAt_id' x).neg; rw [funext he] at hd; linarith [hd.unique (hf x).hasDerivAt]
private lemma even_deriv_parity {g : ℝ → ℝ} (hcd : ContDiff ℝ 3 g) (he : ∀ x, g (-x) = g x) : (∀ x,
  deriv g (-x) = -deriv g x) ∧ (∀ x, iteratedDeriv 2 g (-x) = iteratedDeriv 2 g x) ∧ (∀ x,
  iteratedDeriv 3 g (-x) = -iteratedDeriv 3 g x) := by
  have hd1 : Differentiable ℝ (deriv g) :=
    (by simpa [iteratedDeriv_one] using hcd.differentiable_iteratedDeriv 1 (by norm_num)); have h1
    := deriv_neg_even (hcd.differentiable (by decide)) he
  have h2 (x) : iteratedDeriv 2 g (-x) = iteratedDeriv 2 g x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; have hd : HasDerivAt (fun t ↦ deriv g (-t)) (deriv
      (deriv g) (-x) * -1) x := (hd1 (-x)).hasDerivAt.comp x (hasDerivAt_id' x).neg; rw [funext h1]
      at hd; linarith [hd.unique (hd1 x).hasDerivAt.neg]
  exact ⟨h1, h2, fun x ↦ by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ]; exact deriv_neg_even
      (hcd.differentiable_iteratedDeriv 2 (by norm_num)) h2 x⟩
/-- Negating a curve preserves `HasStrictHalfLineThirdDerivSign` while flipping the sign branch. -/
theorem HasStrictHalfLineThirdDerivSign.neg {g : ℝ → ℝ} (hg : HasStrictHalfLineThirdDerivSign g) :
  HasStrictHalfLineThirdDerivSign (fun x ↦ -g x) := by
  rcases hg with ⟨hcd, he, h0, hd1, hd2, h3⟩; have hn_eq : (fun x ↦ -g x) = -g := rfl
  exact ⟨hcd.neg, fun x ↦ by simp [he x], by simp [h0], by rw [hn_eq, deriv.neg, hd1, neg_zero],
    by rw [hn_eq, iteratedDeriv_neg, hd2, neg_zero], h3.elim
      (fun hp ↦ Or.inr fun x hx ↦ by rw [hn_eq, iteratedDeriv_neg]; exact neg_lt_zero.mpr (hp x hx))
      (fun hn ↦ Or.inl fun x hx ↦ by rw [hn_eq, iteratedDeriv_neg]; exact neg_pos.mpr (hn x hx))⟩
/-- On `(-∞, 0)`, `iteratedDeriv 3 g` has the opposite strict constant sign to `(0, ∞)`. -/
theorem HasStrictHalfLineThirdDerivSign.neg_halfLine_sign {g : ℝ → ℝ} (hg :
  HasStrictHalfLineThirdDerivSign g) : (∀ x, x < 0 → iteratedDeriv 3 g x < 0) ∨ (∀ x, x < 0 → 0 <
  iteratedDeriv 3 g x) := by
  obtain ⟨_, _, h3_odd⟩ := even_deriv_parity hg.1 hg.2.1; exact hg.2.2.2.2.2.elim
    (fun hp ↦ Or.inl fun x hx ↦ by linarith [hp (-x) (neg_pos.mpr hx), h3_odd x])
    (fun hn ↦ Or.inr fun x hx ↦ by linarith [hn (-x) (neg_pos.mpr hx), h3_odd x])
private lemma pos_of_even_Ioi {φ : ℝ → ℝ} (he : ∀ x, φ (-x) = φ x) (hp : ∀ x > 0, 0 < φ x) {x : ℝ}
    (hx : x ≠ 0) : 0 < φ x := (lt_or_gt_of_ne hx).elim (fun hlt ↦ he x ▸ hp (-x) (neg_pos.mpr hlt))
    (hp x)
private lemma pos_Ioi_of_deriv {φ : ℝ → ℝ} (hc : Continuous φ) (h0 : φ 0 = 0) (hd : ∀ x > 0, 0 <
  deriv φ x) {x : ℝ} (hx : 0 < x) : 0 < φ x := by
  simpa [h0] using strictMonoOn_of_deriv_pos (convex_Ici 0) hc.continuousOn (fun y hy ↦ hd y
    (by rwa [interior_Ici] at hy)) (le_refl 0) hx.le hx
/-- Sign propagation for `d = iteratedDeriv 2 g u₀` (`u₀ ≠ 0`) across `g`, `g'`, `g''`, and gap. -/
theorem HasStrictHalfLineThirdDerivSign.sign_propagation {g : ℝ → ℝ} (hg :
  HasStrictHalfLineThirdDerivSign g) {u₀ : ℝ} (hu₀ : u₀ ≠ 0) : let d := iteratedDeriv 2 g u₀; d ≠ 0
  ∧ (∀ x ≠ 0, 0 < d * g x) ∧ (∀ x ≠ 0, 0 < d * (x * deriv g x)) ∧ (∀ x ≠ 0, 0 < d * iteratedDeriv 2
  g x) ∧ (∀ x ≠ 0, 0 < d * (x * (x * iteratedDeriv 2 g x - deriv g x))) := by
  have hpos {f : ℝ → ℝ} (hf : HasStrictHalfLineThirdDerivSign f) (hp : ∀ x > 0, 0 < iteratedDeriv 3
    f x) := by
    rcases hf with ⟨hcd, he, h0, hd1, hd2, _⟩; obtain ⟨h1_odd, h2_even, _⟩ := even_deriv_parity hcd
      he; have hd1_diff : Differentiable ℝ (deriv f) :=
      (by simpa [iteratedDeriv_one] using hcd.differentiable_iteratedDeriv 1 (by norm_num)); have
      h2_mono := strictMonoOn_of_deriv_pos (convex_Ici 0) (hcd.continuous_iteratedDeriv 2
      (by norm_num)).continuousOn fun x hx ↦
      (by rw [interior_Ici] at hx; rw [← iteratedDeriv_succ]; exact hp x hx); have h2_Ioi (x) (hx :
      0 < x) : 0 < iteratedDeriv 2 f x := (by simpa [hd2] using h2_mono (le_refl 0) hx.le hx); have
      h1_Ioi (x) (hx : 0 < x) : 0 < deriv f x := pos_Ioi_of_deriv hd1_diff.continuous hd1
      (fun y hy ↦ by simpa [iteratedDeriv_succ, iteratedDeriv_one] using h2_Ioi y hy) hx; have
      h0_Ioi (x) (hx : 0 < x) : 0 < f x := pos_Ioi_of_deriv hcd.continuous h0 h1_Ioi hx
    have hgap_Ioi (x) (hx : 0 < x) : 0 < x * iteratedDeriv 2 f x - deriv f x := (by
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (deriv f) hx hd1_diff.continuous.continuousOn
        hd1_diff.differentiableOn
      have : iteratedDeriv 2 f c * x = deriv f x := (by
        rw [iteratedDeriv_succ, iteratedDeriv_one, hslope, hd1, sub_zero, sub_zero, div_mul_cancel₀
          _ hx.ne'])
      linarith [mul_lt_mul_of_pos_right (h2_mono hc.1.le hx.le hc.2) hx])
    have hd_pos := pos_of_even_Ioi h2_even h2_Ioi hu₀; have pe {φ : ℝ → ℝ} (heφ : ∀ x, φ (-x) = φ x)
      (hpφ : ∀ x > 0, 0 < φ x) (x : ℝ) (hx : x ≠ 0) := mul_pos hd_pos (pos_of_even_Ioi heφ hpφ hx);
      exact And.intro hd_pos.ne' <| And.intro (pe he h0_Ioi) <| And.intro (pe
      (fun y ↦ by rw [h1_odd]; ring) fun y hy ↦ mul_pos hy (h1_Ioi y hy)) <| And.intro (pe h2_even
      h2_Ioi) (pe (fun y ↦ by rw [h2_even, h1_odd]; ring) fun y hy ↦ mul_pos hy (hgap_Ioi y hy))
  intro d; rcases hg.2.2.2.2.2 with hp | hn
  · exact hpos hg hp
  · obtain ⟨hd_ne, h0, h1, h2, hgap⟩ := hpos hg.neg fun x hx ↦
      (by change 0 < iteratedDeriv 3 (-g) x; rw [iteratedDeriv_neg]; exact neg_pos.mpr (hn x hx));
      simp only [show (fun x ↦ -g x) = -g from rfl, iteratedDeriv_neg, deriv.neg, neg_ne_zero,
      mul_neg, neg_mul, neg_neg] at hd_ne h0 h1 h2 hgap; exact
      ⟨hd_ne, h0, h1, h2, fun x hx ↦ by convert hgap x hx using 1; ring⟩
/-- Diagonal entry `H_{ii} = h_i''(α_i / d_i) / d_i^2 - λ / d_i` of the Lagrangian Hessian. -/
noncomputable def lagrangeHessDiag (h : Fin k → ℝ → ℝ) (d α : Fin k → ℝ) (lam : ℝ) (i : Fin k) : ℝ
    := iteratedDeriv 2 (h i) (α i / d i) / (d i) ^ 2 - lam / d i
@[simp, grind =] theorem lagrangeHessDiag_apply {k : ℕ} (h : Fin k → ℝ → ℝ) (d α : Fin k → ℝ) (lam :
    ℝ) (i : Fin k) : lagrangeHessDiag h d α lam i = iteratedDeriv 2 (h i) (α i / d i) / (d i) ^ 2 -
    lam / d i := rfl
/-- Positivity of `lam` and `(D⁻¹ H)_{ii}` signs for arbitrary invertible `D = diagonal d`. -/
theorem stationary_lam_pos_and_inv_diag_hessian_sign {k : ℕ} {h : Fin k → ℝ → ℝ} (hh : ∀ i,
  HasStrictHalfLineThirdDerivSign (h i)) {u₀ d : Fin k → ℝ} (hu₀ : ∀ i, u₀ i ≠ 0) (hd_eq : ∀ i, d i
  = iteratedDeriv 2 (h i) (u₀ i)) {α : Fin k → ℝ} {lam : ℝ} (hstat : IsLatentLagrangeStationary h d
  α lam) : (∀ i, d i ≠ 0) ∧ 0 < lam ∧ (∀ i, α i = 0 → lagrangeHessDiag h d α lam i / d i = -lam / (d
  i) ^ 2 ∧ lagrangeHessDiag h d α lam i / d i < 0) ∧ (∀ i, α i ≠ 0 → 0 < lagrangeHessDiag h d α lam
  i / d i) := by
  have hprop (i) := hd_eq i ▸ (hh i).sign_propagation (hu₀ i); have hd_ne (i) : d i ≠ 0 := (hprop
    i).1; obtain ⟨j₀, hj₀⟩ := exists_ne_zero_quad hstat.1
  have hlam_pos : 0 < lam := by
    have hmul := (hprop j₀).2.2.1 (α j₀ / d j₀) (div_ne_zero hj₀ (hd_ne j₀))
    rw [hstat.2 j₀, show d j₀ * (α j₀ / d j₀ * (lam * α j₀)) = lam * (α j₀) ^ 2 by
      have := hd_ne j₀; field_simp] at hmul; exact pos_of_mul_pos_left hmul (sq_nonneg (α j₀))
  refine ⟨hd_ne, hlam_pos, fun i hai ↦ ?_, fun i hai ↦ ?_⟩
  · have hv : lagrangeHessDiag h d α lam i / d i = -lam / (d i) ^ 2 := by
      rw [lagrangeHessDiag_apply, hai, zero_div, (hh i).2.2.2.2.1, zero_div, zero_sub]
      have := hd_ne i; field_simp
    exact ⟨hv, hv ▸ div_neg_of_neg_of_pos (neg_neg_of_pos hlam_pos) (sq_pos_of_ne_zero (hd_ne i))⟩
  · let t := α i / d i
    rw [show lagrangeHessDiag h d α lam i / d i = (d i * (t * (t * iteratedDeriv 2 (h i) t - deriv
      (h i) t))) / ((d i) ^ 2 * (α i) ^ 2) by
        rw [lagrangeHessDiag_apply, eq_div_of_mul_eq hai (hstat.2 i).symm]; dsimp only [t]; have :=
          hd_ne i; field_simp]
    exact div_pos ((hprop i).2.2.2.2 t (div_ne_zero hai (hd_ne i))) (mul_pos (sq_pos_of_ne_zero
      (hd_ne i)) (sq_pos_of_ne_zero hai))
private lemma deriv2_pow_mul (n : ℕ) (κ : ℝ) : iteratedDeriv 2 (fun u : ℝ ↦ u ^ (n + 2) * κ) = fun u
  ↦ ((n + 2 : ℝ) * (n + 1 : ℝ)) * κ * u ^ n := by
  have p1 : deriv (fun u : ℝ ↦ u ^ (n + 2) * κ) = fun u ↦ ((n + 2 : ℝ) * κ) * u ^ (n + 1) :=
    funext fun u ↦ by rw [((hasDerivAt_pow (n + 2) u).mul_const κ).deriv]; push_cast; ring
  ext u; rw [iteratedDeriv_succ, iteratedDeriv_one, p1, ((hasDerivAt_pow (n + 1) u).const_mul
    _).deriv]; push_cast; ring
/-- Nonzero `2m`-th cumulant (`2 ≤ m`) contrasts satisfy `HasStrictHalfLineThirdDerivSign`. -/
theorem hasStrictHalfLineThirdDerivSign_evenCumulantFunctional {m : ℕ} (hm : 2 ≤ m) {μ : Measure ℝ}
  (hμ : μ ∈ evenCumulantDomain m) (hκ : evenCumulantFunctional m μ ≠ 0) :
  HasStrictHalfLineThirdDerivSign (scalarContrast (evenCumulantFunctional m) μ) := by
  have hcp := hasContrastProperties_evenCumulantFunctional hm; obtain ⟨h0, hd1, hd2⟩ := hcp.2.2.1 μ
    hμ; have he := hcp.2.2.2.2 μ hμ; rcases hμ with ⟨_, _, hint0, _⟩; let κ := cumulant id (2 * m)
    μ; let r := 2 * m - 3
  have hκ_ne : κ ≠ 0 := by simpa [κ, evenCumulantFunctional_def] using hκ
  have hfn : scalarContrast (evenCumulantFunctional m) μ = fun u ↦ u ^ (r + 1 + 2) * κ := funext
    fun u ↦ by rw [scalarContrast_evenCumulantFunctional m hint0 u]; congr 2; omega
  have hd3 (x) : iteratedDeriv 3 (fun u : ℝ ↦ u ^ (r + 1 + 2) * κ) x = κ * (((r + 3 : ℝ) * (r + 2 :
    ℝ) * (r + 1 : ℝ)) * x ^ r) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, deriv2_pow_mul (r + 1) κ,
      ((hasDerivAt_pow (r + 1) x).const_mul _).deriv]; push_cast; ring
  have hp (x) (hx : 0 < x) : 0 < ((r + 3 : ℝ) * (r + 2 : ℝ) * (r + 1 : ℝ)) * x ^ r :=
    mul_pos (by positivity) (pow_pos hx r)
  exact ⟨hfn ▸ by fun_prop, he, h0, hd1, hd2, (lt_or_gt_of_ne hκ_ne).elim
    (fun h ↦ Or.inr fun x hx ↦ by rw [hfn, hd3]; exact mul_neg_of_neg_of_pos h (hp x hx))
    (fun h ↦ Or.inl fun x hx ↦ by rw [hfn, hd3]; exact mul_pos h (hp x hx))⟩
private lemma exists_nhds_ne_zero {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝[≠] 0, P t) : ∃ t, t ≠ 0 ∧ P t := by
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  exact ⟨δ / 2, (half_pos hδ).ne', hb (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
                                          exact half_lt_self hδ) (half_pos hδ).ne'⟩
private noncomputable def νPos : Measure ℝ := (1 / 12 : ℝ≥0) • .dirac (-2) + (5 / 6 : ℝ≥0) • .dirac
    0 + (1 / 12 : ℝ≥0) • .dirac 2
private lemma isProb_νPos : IsProbabilityMeasure νPos := ⟨by
  simp only [νPos, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, ENNReal.smul_def, smul_eq_mul, mul_one, ← ENNReal.coe_add];
    exact congrArg ENNReal.ofNNReal (by ext; push_cast; norm_num)⟩
private lemma int_smul_dirac (f : ℝ → ℝ) (c : ℝ≥0) (a : ℝ) : Integrable f (c • .dirac a) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
private lemma int_νPos (f : ℝ → ℝ) : Integrable f νPos := ((int_smul_dirac f _ _).add_measure
    (int_smul_dirac f _ _)).add_measure (int_smul_dirac f _ _)
private lemma integral_νPos (f : ℝ → ℝ) : ∫ s, f s ∂νPos = (1 / 12 : ℝ) * f (-2) + (5 / 6 : ℝ) * f 0
  + (1 / 12 : ℝ) * f 2 := by
  simp [νPos, integral_add_measure ((int_smul_dirac f _ _).add_measure (int_smul_dirac f _ _))
    (int_smul_dirac f _ _), integral_add_measure (int_smul_dirac f _ _) (int_smul_dirac f _ _),
    integral_smul_nnreal_measure, NNReal.smul_def]
private lemma zero_mem_νPos : (0 : ℝ) ∈ interior (integrableExpSet id νPos) := by
  simp [show integrableExpSet id νPos = univ by ext; simp [integrableExpSet, int_νPos]]
private lemma cum4_νPos : cumulant id 4 νPos = 4 / 3 := by
  have : IsProbabilityMeasure νPos := isProb_νPos; have hm1 : ∫ s : ℝ, s ∂νPos = 0 :=
    (by rw [integral_νPos]; norm_num); rw [cumulant_four_eq_centralMoment zero_mem_νPos]; simp only
    [centralMoment, id_eq, hm1, Pi.pow_apply, Pi.sub_apply, sub_zero]; rw [integral_νPos,
    integral_νPos]; norm_num
private lemma sc_rad_four : scalarContrast (evenCumulantFunctional 2) rademacherMeasure =
    fun t ↦ t ^ 4 * (-2) := funext fun t ↦ (scalarContrast_evenCumulantFunctional 2
  zero_mem_interior_integrableExpSet_rademacherMeasure t).trans
  (by rw [show 2 * 2 = 4 from rfl, cumulant_id_rademacherMeasure_four])
/-- Indefinite-`D` counterexample (`d = ![1, -1]`): `e₀` (`d 0 > 0`) is not a local maximum. -/
theorem global_convergence_indefinite_counterexample :
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1; let u₀ : Fin 2 → ℝ := ![1 / 4, 1 / √24]
    let d : Fin 2 → ℝ := ![1, -1]; let Φ := evenCumulantFunctional 2
    let C := B * diagonal d * Bᵀ; let e₀ : Fin 2 → ℝ := Pi.single 0 1
    ∃ P : Measure ((Fin 2 → ℝ) × EuclideanSpace ℝ (Fin 2)), IsNoisyICAModel P B noisyICASource
      noisyICANoise (noisyICAObs B) 0 ∧ HasContrastProperties Φ (evenCumulantDomain 2) ∧ (∀ i, P.map
      (noisyICASource · i) ∈ evenCumulantDomain 2) ∧ (∀ i, HasStrictHalfLineThirdDerivSign
      (scalarContrast Φ (P.map (noisyICASource · i)))) ∧ (∀ i, u₀ i ≠ 0 ∧ d i = iteratedDeriv 2
      (scalarContrast Φ (P.map (noisyICASource · i))) (u₀ i)) ∧ 0 < d 0 ∧ d 1 < 0 ∧ e₀ ∈
      pseudoQuadric C ∧ B⁻¹ *ᵥ e₀ = e₀ ∧ ¬ IsLocalMaxOn (fun w ↦ vecContrast Φ P (noisyICAObs B)
      (C⁻¹ *ᵥ w)) (pseudoQuadric C) e₀ := by
  intro B u₀ d Φ C e₀; have : IsProbabilityMeasure νPos := isProb_νPos
  let ν : Fin 2 → Measure ℝ := ![νPos, rademacherMeasure]; let P := noisyICAMeasure ν 0
  have : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦ by fin_cases i <;> dsimp [ν] <;> infer_instance
  have hmodel := isNoisyICAModel_noisyICAMeasure (B := B) ν isUnit_one PosSemidef.zero
    (fun i ↦ (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr
      (by fin_cases i; exacts [int_νPos _, integrable_rademacherMeasure _]))
    (fun i ↦ by fin_cases i; · change ∫ s, s ∂νPos = 0; rw [integral_νPos]; norm_num
                · exact integral_id_rademacherMeasure)
    (fun i μ v ↦ by fin_cases i
                    · intro (heq : νPos = gaussianReal μ v); have h1 := cum4_νPos; rw [heq,
                        cumulant_id_gaussianReal_of_three_le μ v (by decide)] at h1; norm_num at h1
                    · exact rademacherMeasure_ne_gaussianReal μ v)
  have hΦ := hasContrastProperties_evenCumulantFunctional (m := 2) (by decide); have hdom0 :=
    mem_evenCumulantDomain_of_zero_mem_interior (m := 2) zero_mem_νPos
    (by rw [integral_νPos]; norm_num)
  have hz_dom (i) : P.map (noisyICASource · i) ∈ evenCumulantDomain 2 := by
    rw [map_noisyICASource_eval ν 0 i]; fin_cases i; exacts [hdom0,
      (rademacherMeasure_mem_evenCumulantDomain 2).1]
  have hsc0 : scalarContrast (evenCumulantFunctional 2) νPos = fun t ↦ t ^ 4 * (4 / 3) := funext fun
    t ↦ (scalarContrast_evenCumulantFunctional 2 zero_mem_νPos t).trans
    (by rw [show 2 * 2 = 4 from rfl, cum4_νPos]); have hd_ne (i) : d i ≠ 0 :=
    (by fin_cases i <;> simp [d]); have hBinv : B⁻¹ = 1 := (by simp [B]); let γ : ℝ → Fin 2 → ℝ :=
    fun ε ↦ ![√(1 + ε ^ 2), ε]; have hγ0 : γ 0 = e₀ := funext fun i ↦
    (by fin_cases i <;> simp [γ, e₀])
  have hγ_mem (ε : ℝ) : γ ε ∈ pseudoQuadric C := (by
    rw [mem_pseudoQuadric_iff_mem_latentQuadric B hd_ne, hBinv, one_mulVec, mem_latentQuadric_iff,
      Fin.sum_univ_two]; simp only [γ, d, Fin.isValue, cons_val_zero, cons_val_one, sq_sqrt
      (by positivity : 0 ≤ 1 + ε ^ 2)]; ring)
  refine ⟨P, hmodel, hΦ, hz_dom, fun i ↦ ?_, fun i ↦ ?_, by simp [d], by simp [d], hγ0 ▸ hγ_mem 0,
    by rw [hBinv, one_mulVec], fun hmax ↦ ?_⟩
  · rw [map_noisyICASource_eval ν 0 i]; fin_cases i <;> dsimp [ν] <;> refine
      hasStrictHalfLineThirdDerivSign_evenCumulantFunctional (by decide) ?_ ?_
    exacts [hdom0, by rw [evenCumulantFunctional_def, show 2 * 2 = 4 from rfl, cum4_νPos]; norm_num,
      (rademacherMeasure_mem_evenCumulantDomain 2).1, by rw
        [(rademacherMeasure_mem_evenCumulantDomain 2).2]; norm_num]
  · rw [map_noisyICASource_eval ν 0 i]; fin_cases i <;> dsimp [u₀, d, ν]
    · rw [hsc0, deriv2_pow_mul 2]; norm_num
    · refine ⟨one_div_ne_zero (sqrt_pos_of_pos (by norm_num : (0 : ℝ) < 24)).ne', ?_⟩; rw
        [sc_rad_four, deriv2_pow_mul 2]; dsimp only; rw [one_div, inv_pow, sq_sqrt
        (by norm_num : (0 : ℝ) ≤ 24)]; norm_num
  · have htend : Tendsto γ (𝓝 0) (𝓝[pseudoQuadric C] e₀) := tendsto_nhdsWithin_iff.mpr ⟨hγ0 ▸
      (continuous_pi fun i ↦ by
        fin_cases i <;> dsimp [γ] <;> fun_prop : Continuous γ).continuousAt.tendsto,
          Eventually.of_forall hγ_mem⟩
    have hobj (ε : ℝ) : vecContrast Φ P (noisyICAObs B) (C⁻¹ *ᵥ γ ε) = 4 / 3 + (8 / 3) * ε ^ 2 - (2
      / 3) * ε ^ 4 := by
      rw [hmodel.vecContrast_quasiOrth_inv_eq_sum_scalarContrast hΦ hz_dom hd_ne, hBinv, one_mulVec,
        Fin.sum_univ_two, map_noisyICASource_eval ν 0 0, map_noisyICASource_eval ν 0 1]; dsimp only
        [ν, γ, d]; simp only [Fin.isValue, cons_val_zero, cons_val_one, div_one, div_neg, hsc0,
        sc_rad_four]; rw [show √(1 + ε ^ 2) ^ 4 = (√(1 + ε ^ 2) ^ 2) ^ 2 from (by ring), sq_sqrt
        (by positivity : 0 ≤ 1 + ε ^ 2)]; ring
    obtain ⟨ε, hε, hlt1, hle⟩ := exists_nhds_ne_zero <| nhdsWithin_le_nhds <|
      ((by fun_prop : Continuous fun t : ℝ ↦ t ^ 2).continuousAt.eventually (gt_mem_nhds
      (by norm_num : (0 : ℝ) ^ 2 < 1))).and (htend.eventually hmax); have hle' : vecContrast Φ P
      (noisyICAObs B) (C⁻¹ *ᵥ γ ε) ≤ vecContrast Φ P (noisyICAObs B) (C⁻¹ *ᵥ e₀) := hle; rw [hobj ε,
      ← hγ0, hobj 0] at hle'; nlinarith [(hlt1 : ε ^ 2 < 1), sq_pos_of_ne_zero hε]
private lemma latent_taylor_ident {k : ℕ} {h : Fin k → ℝ → ℝ} {d α : Fin k → ℝ} {lam : ℝ} (hstat :
  IsLatentLagrangeStationary h d α lam) {β : Fin k → ℝ} (hβ : β ∈ latentQuadric d) : (∑ i, h i (β i
  / d i)) - (∑ i, h i (α i / d i)) - (1 / 2) * ∑ i, lagrangeHessDiag h d α lam i * (β i - α i) ^ 2 =
  ∑ i, (h i (β i / d i) - taylorWithinEval (h i) 2 univ (α i / d i) (β i / d i)) := by
  have hlin : ∑ i, α i * ((β i - α i) / d i) = -(1 / 2) * ∑ i, (β i - α i) ^ 2 / d i := by
    have hsub : ∑ i, ((β i) ^ 2 / d i - (α i) ^ 2 / d i) = 0 := by
      rw [sum_sub_distrib, mem_latentQuadric_iff.mp hβ, mem_latentQuadric_iff.mp hstat.1, sub_self]
    have hpw (i) : (β i) ^ 2 / d i - (α i) ^ 2 / d i = 2 * (α i * ((β i - α i) / d i)) + (β i - α i)
      ^ 2 / d i := (by simp only [div_eq_mul_inv]; ring); simp_rw [hpw, sum_add_distrib, ← mul_sum]
      at hsub; linarith
  have hte (i) : taylorWithinEval (h i) 2 univ (α i / d i) (β i / d i) = h i (α i / d i) + lam * (α
    i * ((β i - α i) / d i)) + (1 / 2) * ((iteratedDeriv 2 (h i) (α i / d i) / (d i) ^ 2) * (β i - α
    i) ^ 2) := by
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval]; simp only [zero_add,
      Nat.reduceAdd, Nat.factorial, Nat.cast_one, iteratedDerivWithin_univ, iteratedDeriv_one,
      smul_eq_mul, hstat.2 i]; simp only [div_eq_mul_inv]; ring
  simp_rw [hte, sum_sub_distrib, sum_add_distrib, ← mul_sum, hlin]
  have hsum_eq : (1 / 2 : ℝ) * ∑ i, lagrangeHessDiag h d α lam i * (β i - α i) ^ 2 = lam * (-(1 / 2)
    * ∑ i, (β i - α i) ^ 2 / d i) + (1 / 2) * ∑ i, (iteratedDeriv 2 (h i) (α i / d i) / (d i) ^ 2) *
    (β i - α i) ^ 2 := by
    rw [← mul_assoc, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by rw [lagrangeHessDiag_apply]; simp only [div_eq_mul_inv]; ring
  linarith
private lemma latent_diff_bound {k : ℕ} {h : Fin k → ℝ → ℝ} (hh : ∀ i, ContDiff ℝ 2 (h i)) {d : Fin
  k → ℝ} (hd : ∀ i, d i ≠ 0) {α : Fin k → ℝ} {lam : ℝ} (hstat : IsLatentLagrangeStationary h d α
  lam) {ε : Fin k → ℝ} (hε : ∀ i, 0 < ε i) : ∀ᶠ β in 𝓝 α, β ∈ latentQuadric d → |(∑ i, h i (β i / d
  i)) - (∑ i, h i (α i / d i)) - (1 / 2) * ∑ i, lagrangeHessDiag h d α lam i * (β i - α i) ^ 2| ≤ (1
  / 2) * ∑ i, ε i * (β i - α i) ^ 2 := by
  refine (Filter.eventually_all.mpr fun i ↦ ?_).mono fun β hβ hβ_mem ↦ by
    rw [latent_taylor_ident hstat hβ_mem, mul_sum]; exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum
      fun i _ ↦ hβ i)
  refine ((by fun_prop : Continuous fun β : Fin k → ℝ ↦ β i / d i).continuousAt.eventually
    ((taylor_isLittleO_univ (n := 2) (x₀ := α i / d i) (hh i)).bound (mul_pos (half_pos (hε i))
    (sq_pos_of_ne_zero (hd i))))).mono fun β hβ ↦ ?_; simp only [Real.norm_eq_abs, norm_pow, sq_abs]
    at hβ; refine hβ.trans_eq ?_; rw [← sub_div, div_pow]; have := hd i; field_simp
private lemma ascent_curve_of_pos_var2 {h : Fin k → ℝ → ℝ} (hh : ∀ i, ContDiff ℝ 2 (h i))
    {d : Fin k → ℝ} (hd : ∀ i, d i ≠ 0) {α w : Fin k → ℝ} {lam : ℝ}
    (hstat : IsLatentLagrangeStationary h d α lam) (horth : ∑ i, α i * w i / d i = 0)
    (hpos : 0 < ∑ i, lagrangeHessDiag h d α lam i * (w i) ^ 2) :
    Continuous (qCurve d α w) ∧ qCurve d α w 0 = α ∧
      (∀ᶠ t in 𝓝 0, qCurve d α w t ∈ latentQuadric d) ∧
      (∀ᶠ t in 𝓝[≠] 0, qCurve d α w t ≠ α ∧
        (∑ i, h i (α i / d i)) < ∑ i, h i (qCurve d α w t i / d i)) := by
  let H := lagrangeHessDiag h d α lam; let S := ∑ i, H i * (w i) ^ 2
  let c := S / (1 + ∑ i, (w i) ^ 2); have hc : 0 < c := div_pos hpos (by positivity)
  have htend := qCurve_tendsto hstat.1 horth
  have hw_ne : ∃ i₀, w i₀ ≠ 0 := by
    by_contra! h0; have : S = 0 := Finset.sum_eq_zero fun i _ ↦ by simp [h0 i]
    linarith [hpos]
  obtain ⟨i₀, hi₀⟩ := hw_ne
  have hne_ev : ∀ᶠ t in 𝓝[≠] 0, qCurve d α w t ≠ α := by
    have hslope := (qCurve_deriv d α w i₀).tendsto_slope_zero
    filter_upwards [hslope.eventually_ne hi₀] with t ht h_eq
    apply ht; simp [qCurve_zero, h_eq]
  have hlim : Tendsto (fun t : ℝ ↦ ∑ i, (H i - c) * ((qCurve d α w t i - α i) / t) ^ 2)
      (𝓝[≠] 0) (𝓝 (∑ i, (H i - c) * (w i) ^ 2)) :=
    tendsto_finsetSum Finset.univ fun i _ ↦ by
      simpa [qCurve_zero, div_eq_inv_mul] using
        ((qCurve_deriv d α w i).tendsto_slope_zero.pow 2).const_mul (H i - c)
  have hlim_pos : 0 < ∑ i, (H i - c) * (w i) ^ 2 := by
    have hcS : c * (1 + ∑ i, (w i) ^ 2) = S := div_mul_cancel₀ S (by positivity)
    simp_rw [sub_mul, sum_sub_distrib, ← mul_sum]; dsimp only [S] at hcS; linarith
  have hbd_ev : ∀ᶠ t in 𝓝[≠] 0,
      |(∑ i, h i (qCurve d α w t i / d i)) - (∑ i, h i (α i / d i)) -
        (1 / 2) * ∑ i, H i * (qCurve d α w t i - α i) ^ 2| ≤
      (1 / 2) * ∑ i, c * (qCurve d α w t i - α i) ^ 2 :=
    (htend.mono_left nhdsWithin_le_nhds).eventually
      (eventually_nhdsWithin_iff.mpr (latent_diff_bound hh hd hstat fun _ ↦ hc))
  refine ⟨continuous_pi fun _ ↦ by unfold qCurve; fun_prop, qCurve_zero d α w,
    (tendsto_nhdsWithin_iff.mp htend).2, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hne_ev, hlim.eventually (lt_mem_nhds hlim_pos),
    hbd_ev] with t ht hne hpos_t hbd_t
  refine ⟨hne, ?_⟩
  have hp := mul_pos hpos_t (sq_pos_of_ne_zero ht)
  rw [Finset.sum_mul, show (∑ i, (H i - c) * ((qCurve d α w t i - α i) / t) ^ 2 * t ^ 2) =
      ∑ i, (H i - c) * (qCurve d α w t i - α i) ^ 2 from sum_congr rfl fun i _ ↦ by
        rw [div_pow, mul_assoc, div_mul_cancel₀ _ (sq_pos_of_ne_zero ht).ne']] at hp
  have hlow := (abs_sub_le_iff.mp hbd_t).2
  simp_rw [sub_mul, sum_sub_distrib] at hp; linarith
private lemma not_max_of_pos_var2 {h : Fin k → ℝ → ℝ} (hh : ∀ i, ContDiff ℝ 2 (h i)) {d : Fin k → ℝ}
  (hd : ∀ i, d i ≠ 0) {α w : Fin k → ℝ} {lam : ℝ} (hstat : IsLatentLagrangeStationary h d α lam)
  (horth : ∑ i, α i * w i / d i = 0) (hpos : 0 < ∑ i, lagrangeHessDiag h d α lam i * (w i) ^ 2) : ¬
  IsLocalMaxOn (fun β ↦ ∑ i, h i (β i / d i)) (latentQuadric d) α := fun hmax ↦ by
  have hasc := (ascent_curve_of_pos_var2 hh hd hstat horth hpos).2.2.2
  have htend : Tendsto (qCurve d α w) (𝓝[≠] 0) (𝓝[latentQuadric d] α) :=
    (qCurve_tendsto hstat.1 horth).mono_left nhdsWithin_le_nhds
  obtain ⟨_, _, hne_lt, hle⟩ := exists_nhds_ne_zero <| hasc.and (htend.eventually hmax)
  exact hne_lt.2.not_ge hle
private lemma not_max_of_two_supp {h : Fin k → ℝ → ℝ} (hh : ∀ i, HasStrictHalfLineThirdDerivSign (h
  i)) {u₀ d : Fin k → ℝ} (hu₀ : ∀ i, u₀ i ≠ 0) (hd_eq : ∀ i, d i = iteratedDeriv 2 (h i) (u₀ i))
  (hd_pos : ∀ i, 0 < d i) {α : Fin k → ℝ} {lam : ℝ} (hstat : IsLatentLagrangeStationary h d α lam)
  {i₁ i₂ : Fin k} (hi₁₂ : i₁ ≠ i₂) (ha₁ : α i₁ ≠ 0) (ha₂ : α i₂ ≠ 0) : ¬ IsLocalMaxOn (fun β ↦ ∑ i,
  h i (β i / d i)) (latentQuadric d) α := by
  obtain ⟨hd_ne, _, _, hH_div⟩ := stationary_lam_pos_and_inv_diag_hessian_sign hh hu₀ hd_eq hstat;
    let w := tan2 d α i₁ i₂; let H := lagrangeHessDiag h d α lam; have hH_pos (i) (hai : α i ≠ 0) :
    0 < H i :=
    (by have := mul_pos (hH_div i hai) (hd_pos i); rwa [div_mul_cancel₀ _ (hd_ne i)] at this)
  have hnn (i) : 0 ≤ H i * (w i) ^ 2 := by
    by_cases hai : α i ≠ 0; · exact mul_nonneg (hH_pos i hai).le (sq_nonneg _)
    · push Not at hai; simp [w, tan2, show i ≠ i₁ from fun h ↦ ha₁ (h ▸ hai), show i ≠ i₂ from fun h
        ↦ ha₂ (h ▸ hai)]
  exact not_max_of_pos_var2 (w := w) (fun i ↦ (hh i).1.of_le (by decide)) hd_ne hstat (tan2_orth
    hd_ne α hi₁₂) (lt_of_lt_of_le (mul_pos (hH_pos i₁ ha₁) (sq_pos_of_ne_zero
    (by simp [w, tan2, mul_ne_zero ha₂ (hd_ne i₁)]))) (single_le_sum (fun i _ ↦ hnn i)
    (Finset.mem_univ i₁)))
/-- Negating a contrast functional preserves `HasContrastProperties` on the same law domain `𝓜`. -/
theorem HasContrastProperties.neg {Φ : Measure ℝ → ℝ} {𝓜 : Set (Measure ℝ)} (hΦ :
  HasContrastProperties Φ 𝓜) : HasContrastProperties (fun μ ↦ -Φ μ) 𝓜 := by
  have hsc (μ) : scalarContrast (fun ν ↦ -Φ ν) μ = -scalarContrast Φ μ := rfl; refine ⟨hΦ.1, fun {_
    _} P₁ _ _ _ hXY hX hY hX𝓜 hY𝓜 ↦ ⟨(hΦ.2.1 P₁ hXY hX hY hX𝓜 hY𝓜).1, fun u ↦ ?_⟩, fun μ hμ ↦ ?_,
    fun u ↦ ?_, fun μ hμ u ↦ ?_⟩
  · have hadd := (hΦ.2.1 P₁ hXY hX hY hX𝓜 hY𝓜).2 u; change -scalarContrast Φ _ u = -scalarContrast Φ
      _ u + -scalarContrast Φ _ u; linarith
  · obtain ⟨h0, hd1, hd2⟩ := hΦ.2.2.1 μ hμ
    exact ⟨by simp [hsc μ, h0], by rw [hsc μ, deriv.neg, hd1, neg_zero],
      by rw [hsc μ, iteratedDeriv_neg, hd2, neg_zero]⟩
  · change -scalarContrast Φ (gaussianReal 0 1) u = 0; rw [hΦ.2.2.2.1 u, neg_zero]
  · change -scalarContrast Φ μ (-u) = -scalarContrast Φ μ u; rw [hΦ.2.2.2.2 μ hμ u]
private lemma quasiOrth_neg_eq (B : Matrix (Fin k) (Fin k) ℝ) (d : Fin k → ℝ) : -(B * diagonal d *
  Bᵀ) = B * diagonal (-d) * Bᵀ := by
  rw [show diagonal (-d) = -diagonal d from (by ext i j; by_cases hij : i = j <;> simp [hij]),
    Matrix.mul_neg, Matrix.neg_mul]
section ModelDefiniteRegimes
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B V : Matrix (Fin k) (Fin k) ℝ} {z g x : Ω
  → Fin k → ℝ} {Φ : Measure ℝ → ℝ} {𝓜 : Set (Measure ℝ)} (hm : IsNoisyICAModel P B z g x V) (hΦ :
  HasContrastProperties Φ 𝓜) (hz𝓜 : ∀ i, P.map (z · i) ∈ 𝓜) (hh : ∀ i,
  HasStrictHalfLineThirdDerivSign (scalarContrast Φ (P.map (z · i))))
include hm hΦ hz𝓜 hh
private lemma obs_stat_iff {d : Fin k → ℝ} (hd : ∀ i, d i ≠ 0) {u : Fin k → ℝ} {ν : ℝ} :
    IsPseudoLagrangeStationary (vecContrast Φ P x) (B * diagonal d * Bᵀ) u ν ↔
    IsLatentLagrangeStationary (fun i ↦ scalarContrast Φ (P.map (z · i))) d (B⁻¹ *ᵥ u) ν :=
    hm.isPseudoLagrangeStationary_iff_isLatentLagrangeStationary hΦ hz𝓜 hd fun i ↦ ((hh
    i).1.differentiable (by decide)).differentiableAt
variable {u₀ d : Fin k → ℝ} (hu₀ : ∀ i, u₀ i ≠ 0) (hd_eq : ∀ i, d i = iteratedDeriv 2
  (scalarContrast Φ (P.map (z · i))) (u₀ i))
include hu₀ hd_eq
/-- Positive-definite (`0 < d_i`) stationary landscape: saddles (`1 < card < k`) and minima. -/
theorem IsNoisyICAModel.stationary_landscape_pos (hd_pos : ∀ i, 0 < d i) {u : Fin k → ℝ} {ν : ℝ}
    (hstat_obs : IsPseudoLagrangeStationary (vecContrast Φ P x) (B * diagonal d * Bᵀ) u ν) :
    let C := B * diagonal d * Bᵀ; let F := fun w ↦ vecContrast Φ P x (C⁻¹ *ᵥ w)
    let card := (Finset.univ.filter fun i ↦ (B⁻¹ *ᵥ u) i ≠ 0).card
    (1 < card → card < k → ¬ IsLocalMaxOn F (pseudoQuadric C) u ∧ ¬ IsLocalMinOn F (pseudoQuadric C)
      u) ∧ ((∀ i, (B⁻¹ *ᵥ u) i ≠ 0) → IsStrictLocalMinOn F (pseudoQuadric C) u ∧ IsLocalMinOn F
      (pseudoQuadric C) u) := by
  classical intro C F card; let h (i) := scalarContrast Φ (P.map (z · i)); let α := B⁻¹ *ᵥ u
  have hd_ne (i) : d i ≠ 0 := (hd_pos i).ne'; have hmem := mem_pseudoQuadric_iff_mem_latentQuadric B
    hd_ne; have hstat := (obs_stat_iff hm hΦ hz𝓜 hh hd_ne).mp hstat_obs; obtain ⟨_, hν_pos, _,
    hH_div⟩ := stationary_lam_pos_and_inv_diag_hessian_sign hh hu₀ hd_eq hstat; refine ⟨fun hgt1
    hltk ↦ ⟨fun hmax ↦ ?_, fun hmin_obs ↦ ?_⟩, fun hfull ↦ ?_⟩
  · obtain ⟨i₁, hi₁, i₂, hi₂, hi₁₂⟩ := one_lt_card.mp hgt1; exact not_max_of_two_supp hh hu₀ hd_eq
      hd_pos hstat hi₁₂ (mem_filter.mp hi₁).2 (mem_filter.mp hi₂).2 ((obs_rel_iff hm hΦ hz𝓜 hd_ne
      hmem u (· ≤ ·)).mp hmax)
  · have hmin := (obs_rel_iff hm hΦ hz𝓜 hd_ne hmem u fun a b ↦ b ≤ a).mp hmin_obs
    have ⟨j₀, hj₀⟩ : ∃ j₀, α j₀ = 0 := by
      by_contra! hall; exact hltk.ne (by
        dsimp only [card]; rw [Finset.filter_true_of_mem fun i _ ↦ hall i, card_univ,
          Fintype.card_fin])
    let hn (i) := -(h i); let w : Fin k → ℝ := Pi.single j₀ 1
    have hstat_n : IsLatentLagrangeStationary hn d α (-ν) := ⟨hstat.1, fun i ↦
      (by dsimp only [hn]; rw [deriv.neg, hstat.2 i]; ring)⟩
    exact not_max_of_pos_var2 (w := w) (fun i ↦ ((hh i).1.of_le (by decide)).neg) hd_ne hstat_n
      ((sum_eq_single j₀ (fun i _ hi ↦ by simp [w, hi]) (by simp)).trans (by simp [w, hj₀]))
      (by rw [sum_eq_single j₀ (fun i _ hi ↦ by simp [w, hi]) (by simp)]
          simp only [w, Pi.single_eq_same, one_pow, mul_one, lagrangeHessDiag_apply, hj₀, zero_div]
          change 0 < iteratedDeriv 2 (-h j₀) 0 / (d j₀) ^ 2 - -ν / d j₀; rw [iteratedDeriv_neg,
            (hh j₀).2.2.2.2.1, neg_zero, zero_div, zero_sub, neg_div, neg_neg]; exact div_pos hν_pos
            (hd_pos j₀))
      (hmin.mono fun β hβ ↦ by dsimp only [hn, Pi.neg_apply]; simp_rw [sum_neg_distrib]; linarith)
  · let H := lagrangeHessDiag h d α ν; have hH_pos (i) : 0 < H i := by
      have := mul_pos (hH_div i (hfull i)) (hd_pos i); rwa [div_mul_cancel₀ _ (hd_ne i)] at this
    have hstrict_lat : IsStrictLocalMinOn (fun β ↦ ∑ i, h i (β i / d i)) (latentQuadric d) α := by
      rw [isStrictLocalMinOn_iff, eventually_nhdsWithin_iff]; filter_upwards [latent_diff_bound (fun
        i ↦ (hh i).1.of_le (by decide)) hd_ne hstat fun i ↦ half_pos (hH_pos i)] with β hbd ⟨hβ_mem,
        hβ_ne⟩; have h1 := (abs_sub_le_iff.mp (hbd hβ_mem)).2
      rw [show (1 / 2 : ℝ) * ∑ i, (H i / 2) * (β i - α i) ^ 2 = (1 / 4) * ∑ i, H i * (β i - α i) ^ 2
        by rw [mul_sum, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring] at h1
      have ⟨i₀, hi₀⟩ : ∃ i₀, β i₀ - α i₀ ≠ 0 :=
        (by by_contra! hall; exact hβ_ne (funext fun i ↦ sub_eq_zero.mp (hall i))); linarith
        [lt_of_lt_of_le (mul_pos (hH_pos i₀) (sq_pos_of_ne_zero hi₀)) (single_le_sum (fun i _ ↦
        mul_nonneg (hH_pos i).le (sq_nonneg (β i - α i))) (Finset.mem_univ i₀))]
    have hstrict_obs := (obs_rel_iff hm hΦ hz𝓜 hd_ne (mem_quad_diff_iff hm.2.1 hd_ne u) u fun a b ↦
      b < a).mpr hstrict_lat; exact ⟨hstrict_obs, strictMin_isLocalMin hstrict_obs⟩
/-- Positive-definite (`0 < d_i`) global convergence: corners `±√(d i) e_i` are local maxima. -/
theorem IsNoisyICAModel.global_convergence_pos (hd_pos : ∀ i, 0 < d i) :
    let C := B * diagonal d * Bᵀ; let F := fun w ↦ vecContrast Φ P x (C⁻¹ *ᵥ w)
    (∀ (i₀ : Fin k) (s : ℝ), (s = 1 ∨ s = -1) → ∀ u, B⁻¹ *ᵥ u = (s * √(d i₀)) • Pi.single i₀ 1 → u ∈
      pseudoQuadric C ∧ (∃ ν : ℝ, IsPseudoLagrangeStationary (vecContrast Φ P x) C u ν) ∧
      IsStrictLocalMaxOn F (pseudoQuadric C) u ∧ IsLocalMaxOn F (pseudoQuadric C) u) ∧ ∀ u, (u ∈
      pseudoQuadric C ∧ IsLocalMaxOn F (pseudoQuadric C) u) ↔ ∃ (i : Fin k) (s : ℝ), (s = 1 ∨ s =
      -1) ∧ B⁻¹ *ᵥ u = (s * √(d i)) • Pi.single i 1 := by
  classical intro C F; let h (i) := scalarContrast Φ (P.map (z · i))
  have hd_ne (i) : d i ≠ 0 := (hd_pos i).ne'; have hmem := mem_pseudoQuadric_iff_mem_latentQuadric B
    hd_ne
  have hcorner_max (i₀ : Fin k) (s : ℝ) (hs : s = 1 ∨ s = -1) (u : Fin k → ℝ) (hu_corner : B⁻¹ *ᵥ u
    = (s * √(d i₀)) • Pi.single i₀ 1) := by
    let α := B⁻¹ *ᵥ u; have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hα_i₀ : α i₀ = s * √(d i₀) := by simp [α, hu_corner]
    have hα_sq : (α i₀) ^ 2 = d i₀ := by rw [hα_i₀, mul_pow, hs_sq, one_mul, sq_sqrt (hd_pos i₀).le]
    have hα_other (j) (hj : j ≠ i₀) : α j = 0 := by simp [α, hu_corner, hj]
    have hα_mem : α ∈ latentQuadric d := (by
      rw [mem_latentQuadric_iff, sum_eq_single i₀ (fun j _ hj ↦ by simp [hα_other j hj]) (by simp),
        hα_sq, div_self (hd_ne i₀)])
    have hα_ne : α i₀ ≠ 0 := fun h0 ↦ (hd_ne i₀) (by rw [← hα_sq, h0]; norm_num); let lam := deriv
      (h i₀) (α i₀ / d i₀) / α i₀
    have hstat : IsLatentLagrangeStationary h d α lam := ⟨hα_mem, fun j ↦ by
      by_cases hj : j = i₀; · rw [hj]; exact (div_mul_cancel₀ _ hα_ne).symm
      · rw [hα_other j hj, zero_div, (hh j).2.2.2.1, mul_zero]⟩
    obtain ⟨_, hlam_pos, _, _⟩ := stationary_lam_pos_and_inv_diag_hessian_sign hh hu₀ hd_eq hstat;
      let H := lagrangeHessDiag h d α lam; let ε (j) := lam / (2 * d j); have hε_pos (j) : 0 < ε j
      := div_pos hlam_pos (mul_pos two_pos (hd_pos j)); let q (β : Fin k → ℝ) := 1 - (β i₀) ^ 2 / d
      i₀; let c₀ := (|H i₀| + ε i₀) * d i₀; have hev : ∀ᶠ β in 𝓝 α, c₀ * q β < lam / 4 ∧ d i₀ < (β
      i₀ + α i₀) ^ 2 := ((by fun_prop : Continuous fun β : Fin k → ℝ ↦ c₀ * (1 - (β i₀) ^ 2 / d i₀))
      |>.continuousAt.eventually (gt_mem_nhds
      (by dsimp only; rw [hα_sq, div_self (hd_ne i₀), sub_self, mul_zero]; positivity))).and
      ((by fun_prop : Continuous fun β : Fin k → ℝ ↦ (β i₀ + α i₀) ^ 2).continuousAt.eventually
      (lt_mem_nhds (by dsimp only; nlinarith [hd_pos i₀, hα_sq])))
    have hstrict_lat : IsStrictLocalMaxOn (fun β ↦ ∑ j, h j (β j / d j)) (latentQuadric d) α := by
      rw [isStrictLocalMaxOn_iff, eventually_nhdsWithin_iff]; filter_upwards [latent_diff_bound (fun
        j ↦ (hh j).1.of_le (by decide)) hd_ne hstat hε_pos, hev] with β hbd ⟨hQb, hvb⟩ ⟨hβ_mem,
        hβ_ne⟩
      have hupper : (∑ j, h j (β j / d j)) - (∑ j, h j (α j / d j)) ≤ (1 / 2) * ∑ j, (H j + ε j) *
        (β j - α j) ^ 2 := (by
        have := (abs_sub_le_iff.mp (hbd hβ_mem)).1; simp_rw [add_mul, sum_add_distrib, mul_add];
          linarith)
      have hq_sum : (∑ j ∈ Finset.univ.erase i₀, (β j) ^ 2 / d j) = q β := (by
        linarith [add_sum_erase Finset.univ (fun j ↦ (β j) ^ 2 / d j) (Finset.mem_univ i₀),
          mem_latentQuadric_iff.mp hβ_mem])
      have hqr : (β i₀ + α i₀) * (β i₀ - α i₀) = -(d i₀ * q β) := (by
        dsimp only [q]; rw [mul_sub (d i₀), mul_one, mul_div_cancel₀ _ (hd_ne i₀), ← hα_sq]; ring)
      have hv₀_sq : (β i₀ - α i₀) ^ 2 ≤ d i₀ * (q β) ^ 2 := le_of_mul_le_mul_left
        ((mul_le_mul_of_nonneg_right hvb.le (sq_nonneg _)).trans_eq (by rw [← mul_pow, hqr]; ring))
        (hd_pos i₀)
      have hQ_pos : 0 < q β := lt_of_le_of_ne (hq_sum ▸ sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg
        _) (hd_pos _).le) fun hq0 ↦ hβ_ne <| funext fun j ↦ by
          by_cases hj : j = i₀
          · rw [hj]; rw [← hq0] at hv₀_sq; nlinarith [sq_nonneg (β i₀ - α i₀)]
          · have h0j := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ ↦ div_nonneg (sq_nonneg _)
              (hd_pos l).le)).mp (hq_sum.trans hq0.symm) j (mem_erase.mpr ⟨hj, Finset.mem_univ j⟩);
              rw [hα_other j hj]; exact sq_eq_zero_iff.mp ((div_eq_zero_iff.mp h0j).resolve_right
              (hd_ne j))
      have hsum_er : (∑ j ∈ Finset.univ.erase i₀, (H j + ε j) * (β j - α j) ^ 2) = -(lam / 2) * q β
        := by rw [← hq_sum, mul_sum]; refine sum_congr rfl fun j hj ↦ ?_; dsimp only [H, ε]; rw
              [lagrangeHessDiag_apply, hα_other j (ne_of_mem_erase hj), zero_div, (hh j).2.2.2.2.1];
              have := hd_ne j; field_simp; ring
      rw [← add_sum_erase Finset.univ (fun j ↦ (H j + ε j) * (β j - α j) ^ 2) (Finset.mem_univ i₀),
        hsum_er] at hupper
      linarith [mul_pos hlam_pos hQ_pos, lt_of_le_of_lt ((mul_le_mul_of_nonneg_right
        (add_le_add (le_abs_self (H i₀)) (le_refl (ε i₀))) (sq_nonneg (β i₀ - α i₀))).trans
        (mul_le_mul_of_nonneg_left hv₀_sq (add_nonneg (abs_nonneg _) (hε_pos i₀).le)))
        (by rw [show (|H i₀| + ε i₀) * (d i₀ * (q β) ^ 2) = (c₀ * q β) * q β from
              (by dsimp only [c₀]; ring)]; exact mul_lt_mul_of_pos_right hQb hQ_pos)]
    have hstrict_obs := (obs_rel_iff hm hΦ hz𝓜 hd_ne (mem_quad_diff_iff hm.2.1 hd_ne u) u (· <
      ·)).mpr hstrict_lat; exact And.intro ((hmem u).mpr hα_mem) (And.intro (Exists.intro lam
      ((obs_stat_iff hm hΦ hz𝓜 hh hd_ne).mpr hstat)) (And.intro hstrict_obs (strictMax_isLocalMax
      hstrict_obs)))
  refine ⟨hcorner_max, fun u ↦ ⟨fun ⟨hu, hmax⟩ ↦ ?_, fun ⟨i, s, hs, hc⟩ ↦ ⟨(hcorner_max i s hs u
    hc).1, (hcorner_max i s hs u hc).2.2.2⟩⟩⟩; obtain ⟨ν, hstat_obs⟩ :=
    hm.exists_isPseudoLagrangeStationary_of_isLocalExtrOn hΦ hz𝓜 hd_ne hu (fun i ↦ ((hh
    i).1.differentiable (by decide)).differentiableAt) (Or.inr hmax); have hstat := (obs_stat_iff hm
    hΦ hz𝓜 hh hd_ne).mp hstat_obs; have hmax_lat := (obs_rel_iff hm hΦ hz𝓜 hd_ne hmem u (· ≤ ·)).mp
    hmax; obtain ⟨i₀, hi₀⟩ := exists_ne_zero_quad hstat.1
  have hzero_other (j) (hj : j ≠ i₀) : (B⁻¹ *ᵥ u) j = 0 := (by
    by_contra hj_ne; exact not_max_of_two_supp hh hu₀ hd_eq hd_pos hstat hj.symm hi₀ hj_ne hmax_lat)
  have hsq_eq : ((B⁻¹ *ᵥ u) i₀) ^ 2 = (√(d i₀)) ^ 2 := (by
    have h1 := mem_latentQuadric_iff.mp hstat.1; rw [sum_eq_single i₀
      (fun j _ hj ↦ by simp [hzero_other j hj]) (by simp), div_eq_one_iff_eq (hd_ne i₀)] at h1; rw
      [h1, sq_sqrt (hd_pos i₀).le])
  refine (sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq).elim (fun hp ↦ ⟨i₀, 1, Or.inl rfl, ?_⟩)
    (fun hn ↦ ⟨i₀, -1, Or.inr rfl, ?_⟩) <;> (ext j; rcases eq_or_ne j i₀ with rfl | hj <;> simp [*])
omit hu₀ hd_eq in
private lemma obs_curve_of_lat_ascent {d : Fin k → ℝ} (hd_ne : ∀ i, d i ≠ 0)
    {u w : Fin k → ℝ} {ν : ℝ}
    (hstat : IsLatentLagrangeStationary (fun i ↦ scalarContrast Φ (P.map (z · i))) d (B⁻¹ *ᵥ u) ν)
    (horth : ∑ i, (B⁻¹ *ᵥ u) i * w i / d i = 0)
    (hpos : 0 < ∑ i, lagrangeHessDiag (fun i ↦ scalarContrast Φ (P.map (z · i))) d (B⁻¹ *ᵥ u) ν i
      * (w i) ^ 2) :
    let C := B * diagonal d * Bᵀ; let F := fun v ↦ vecContrast Φ P x (C⁻¹ *ᵥ v)
    ∃ γ : ℝ → Fin k → ℝ, γ 0 = u ∧ Continuous γ ∧ (∀ᶠ t in 𝓝 0, γ t ∈ pseudoQuadric C) ∧
      (∀ᶠ t in 𝓝[≠] 0, γ t ≠ u ∧ F u < F (γ t)) := by
  intro C F
  obtain ⟨hc, hz, hmem, hasc⟩ := ascent_curve_of_pos_var2
    (fun i ↦ (hh i).1.of_le (by decide)) hd_ne hstat horth hpos
  let γ : ℝ → Fin k → ℝ := fun t ↦ B *ᵥ qCurve d (B⁻¹ *ᵥ u) w t
  refine ⟨γ, by simp [γ, hz, mul_inv_v hm.2.1],
    continuous_pi fun i ↦ by
      dsimp only [γ]; simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum Finset.univ fun j _ ↦
        (continuous_const (y := B i j)).mul ((continuous_apply j).comp hc),
    hmem.mono fun t ht ↦ (mem_pseudoQuadric_iff_mem_latentQuadric B hd_ne (γ t)).mpr
      (by simpa [γ, inv_mul_v hm.2.1] using ht), ?_⟩
  filter_upwards [hasc] with t ⟨hne, hlt⟩
  refine ⟨fun heq ↦ hne (by simpa [γ, inv_mul_v hm.2.1] using congrArg (B⁻¹ *ᵥ ·) heq), ?_⟩
  rw [show F u = _ from hm.vecContrast_quasiOrth_inv_eq_sum_scalarContrast hΦ hz𝓜 hd_ne u,
    show F (γ t) = _ from hm.vecContrast_quasiOrth_inv_eq_sum_scalarContrast hΦ hz𝓜 hd_ne (γ t)]
  simpa [γ, inv_mul_v hm.2.1] using hlt
private lemma obs_saddle_curves (hd_pos : ∀ i, 0 < d i) {u : Fin k → ℝ} {ν : ℝ}
    (hstat_obs : IsPseudoLagrangeStationary (vecContrast Φ P x) (B * diagonal d * Bᵀ) u ν)
    (hgt1 : 1 < (Finset.univ.filter fun i ↦ (B⁻¹ *ᵥ u) i ≠ 0).card)
    (hltk : (Finset.univ.filter fun i ↦ (B⁻¹ *ᵥ u) i ≠ 0).card < k) :
    let C := B * diagonal d * Bᵀ; let F := fun w ↦ vecContrast Φ P x (C⁻¹ *ᵥ w)
    ¬ IsLocalMaxOn F (pseudoQuadric C) u ∧ ¬ IsLocalMinOn F (pseudoQuadric C) u ∧
      (∃ γ : ℝ → Fin k → ℝ, γ 0 = u ∧ Continuous γ ∧ (∀ᶠ t in 𝓝 0, γ t ∈ pseudoQuadric C) ∧
        (∀ᶠ t in 𝓝[≠] 0, γ t ≠ u ∧ F u < F (γ t))) ∧
      (∃ γ : ℝ → Fin k → ℝ, γ 0 = u ∧ Continuous γ ∧ (∀ᶠ t in 𝓝 0, γ t ∈ pseudoQuadric C) ∧
        (∀ᶠ t in 𝓝[≠] 0, γ t ≠ u ∧ F (γ t) < F u)) := by
  classical intro C F; let h (i) := scalarContrast Φ (P.map (z · i)); let α := B⁻¹ *ᵥ u
  have hd_ne (i) : d i ≠ 0 := (hd_pos i).ne'
  have hstat := (obs_stat_iff hm hΦ hz𝓜 hh hd_ne).mp hstat_obs
  obtain ⟨_, hν_pos, _, hH_div⟩ := stationary_lam_pos_and_inv_diag_hessian_sign hh hu₀ hd_eq hstat
  obtain ⟨hnmax, hnmin⟩ :=
    (hm.stationary_landscape_pos hΦ hz𝓜 hh hu₀ hd_eq hd_pos hstat_obs).1 hgt1 hltk
  refine ⟨hnmax, hnmin, ?_, ?_⟩
  · obtain ⟨i₁, hi₁, i₂, hi₂, hi₁₂⟩ := one_lt_card.mp hgt1
    have ha₁ := (mem_filter.mp hi₁).2; have ha₂ := (mem_filter.mp hi₂).2
    let w := tan2 d α i₁ i₂; let H := lagrangeHessDiag h d α ν
    have hH_pos (i) (hai : α i ≠ 0) : 0 < H i := by
      have := mul_pos (hH_div i hai) (hd_pos i); rwa [div_mul_cancel₀ _ (hd_ne i)] at this
    have hnn (i) : 0 ≤ H i * (w i) ^ 2 := by
      by_cases hai : α i ≠ 0
      · exact mul_nonneg (hH_pos i hai).le (sq_nonneg _)
      · push Not at hai
        simp [w, tan2, show i ≠ i₁ from fun e ↦ ha₁ (e ▸ hai),
          show i ≠ i₂ from fun e ↦ ha₂ (e ▸ hai)]
    exact obs_curve_of_lat_ascent hm hΦ hz𝓜 hh hd_ne hstat (tan2_orth hd_ne α hi₁₂)
      (lt_of_lt_of_le (mul_pos (hH_pos i₁ ha₁) (sq_pos_of_ne_zero
        (by dsimp only [w, tan2]; simp only [↓reduceIte]; exact mul_ne_zero ha₂ (hd_ne i₁))))
        (single_le_sum (fun i _ ↦ hnn i) (Finset.mem_univ i₁)))
  · have ⟨j₀, hj₀⟩ : ∃ j₀, α j₀ = 0 := by
      by_contra! hall; exact hltk.ne (by
        rw [Finset.filter_true_of_mem fun i _ ↦ hall i, card_univ, Fintype.card_fin])
    let w : Fin k → ℝ := Pi.single j₀ 1
    have hstat_n : IsLatentLagrangeStationary
        (fun i ↦ scalarContrast (fun μ ↦ -Φ μ) (P.map (z · i))) d (B⁻¹ *ᵥ u) (-ν) :=
      ⟨hstat.1, fun i ↦ by
        change deriv (-h i) ((B⁻¹ *ᵥ u) i / d i) = -ν * (B⁻¹ *ᵥ u) i
        rw [deriv.neg, hstat.2 i]; ring⟩
    have horth_n : ∑ i, (B⁻¹ *ᵥ u) i * w i / d i = 0 := by
      rw [sum_eq_single j₀ (fun i _ hi ↦ by simp [w, hi]) (by simp)]
      simp [w, show (B⁻¹ *ᵥ u) j₀ = 0 from hj₀]
    have hpos_n : 0 < ∑ i, lagrangeHessDiag
        (fun i ↦ scalarContrast (fun μ ↦ -Φ μ) (P.map (z · i))) d (B⁻¹ *ᵥ u)
          (-ν) i * (w i) ^ 2 := by
      rw [sum_eq_single j₀ (fun i _ hi ↦ by simp [w, hi]) (by simp)]
      simp only [w, Pi.single_eq_same, one_pow, mul_one, lagrangeHessDiag_apply,
        show (B⁻¹ *ᵥ u) j₀ = 0 from hj₀, zero_div]
      change 0 < iteratedDeriv 2 (-h j₀) 0 / (d j₀) ^ 2 - -ν / d j₀
      rw [iteratedDeriv_neg, (hh j₀).2.2.2.2.1, neg_zero, zero_div, zero_sub, neg_div, neg_neg]
      exact div_pos hν_pos (hd_pos j₀)
    obtain ⟨γ, hγ0, hγc, hγm, hγd⟩ := obs_curve_of_lat_ascent hm hΦ.neg hz𝓜 (fun i ↦ (hh i).neg)
      hd_ne hstat_n horth_n hpos_n
    exact ⟨γ, hγ0, hγc, hγm, hγd.mono fun t ⟨hne, hlt⟩ ↦ ⟨hne, lt_of_neg_lt_neg hlt⟩⟩
private lemma corner_card_eq (hd_pos : ∀ i, 0 < d i) :
    let C := B * diagonal d * Bᵀ
    let supp := fun u : Fin k → ℝ ↦ Finset.univ.filter fun i ↦ (B⁻¹ *ᵥ u) i ≠ 0
    let stat := fun u : Fin k → ℝ ↦ ∃ ν : ℝ, IsPseudoLagrangeStationary (vecContrast Φ P x) C u ν
    Nat.card {u : Fin k → ℝ | stat u ∧ (supp u).card = 1} = 2 * k := by
  classical intro C supp stat
  let f : Fin k × Bool → {u : Fin k → ℝ | stat u ∧ (supp u).card = 1} := fun ⟨i, b⟩ ↦
    let s : ℝ := if b then 1 else -1
    let u := (s * √(d i)) • (B *ᵥ Pi.single i 1)
    have hbu : B⁻¹ *ᵥ u = (s * √(d i)) • Pi.single i 1 := by
      dsimp only [u]; rw [mulVec_smul, inv_mul_v hm.2.1]
    have hgc := (hm.global_convergence_pos hΦ hz𝓜 hh hu₀ hd_eq hd_pos).1 i s
      (by cases b <;> simp [s]) u hbu
    have hs_ne : s * √(d i) ≠ 0 :=
      mul_ne_zero (by cases b <;> norm_num [s]) (sqrt_pos_of_pos (hd_pos i)).ne'
    have hsupp : supp u = {i} := by
      ext j; simp only [supp, mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hbu,
        Pi.smul_apply, smul_eq_mul]
      by_cases hj : j = i <;> simp [hj, hs_ne]
    ⟨u, hgc.2.1, by simp [hsupp]⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ heq ↦ ?_, fun ⟨u, hst, hcard⟩ ↦ ?_⟩
    · have h1 := congrArg (fun x ↦ (B⁻¹ *ᵥ x.1) i₁) heq
      dsimp only [f] at h1
      simp only [mulVec_smul, inv_mul_v hm.2.1, Pi.smul_apply, smul_eq_mul] at h1
      have hi : i₁ = i₂ := by
        by_contra hne
        simp only [Pi.single_eq_same, mul_one, Pi.single_eq_of_ne hne, mul_zero] at h1
        rcases mul_eq_zero.mp h1 with hb0 | hsq0
        · cases b₁ <;> norm_num at hb0
        · exact (sqrt_pos_of_pos (hd_pos i₁)).ne' hsq0
      subst hi; simp only [Pi.single_eq_same, mul_one] at h1
      have hb : b₁ = b₂ := by
        have h_mul := mul_right_cancel₀ (sqrt_pos_of_pos (hd_pos i₁)).ne' h1
        cases b₁ <;> cases b₂
        · rfl
        · simp only [Bool.false_eq_true, ↓reduceIte] at h_mul; linarith
        · simp only [Bool.false_eq_true, ↓reduceIte] at h_mul; linarith
        · rfl
      cases hb; rfl
    · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard
      have hd_ne (i) : d i ≠ 0 := (hd_pos i).ne'
      rcases hst with ⟨ν, hst⟩
      have hlat := ((obs_stat_iff hm hΦ hz𝓜 hh hd_ne).mp hst).1
      have hother (j) (hj : j ≠ i₀) : (B⁻¹ *ᵥ u) j = 0 := by
        by_contra hne
        have : j ∈ supp u := mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
        rw [hi₀, Finset.mem_singleton] at this; exact hj this
      have hsq : ((B⁻¹ *ᵥ u) i₀) ^ 2 = (√(d i₀)) ^ 2 := by
        have hq := mem_latentQuadric_iff.mp hlat
        rw [sum_eq_single i₀ (fun j _ hj ↦ by simp [hother j hj]) (by simp),
          div_eq_one_iff_eq (hd_ne i₀)] at hq
        rw [hq, sq_sqrt (hd_pos i₀).le]
      have hB_inj {v₁ v₂ : Fin k → ℝ} (hv : B⁻¹ *ᵥ v₁ = B⁻¹ *ᵥ v₂) : v₁ = v₂ := by
        simpa [mul_inv_v hm.2.1] using congrArg (B *ᵥ ·) hv
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hp | hn
      · refine ⟨⟨i₀, true⟩, Subtype.ext (hB_inj ?_)⟩; dsimp only [f]
        rw [mulVec_smul, inv_mul_v hm.2.1]
        ext j; rcases eq_or_ne j i₀ with rfl | hj
        · simp [hp]
        · simp [hother j hj, hj]
      · refine ⟨⟨i₀, false⟩, Subtype.ext (hB_inj ?_)⟩; dsimp only [f]
        rw [mulVec_smul, inv_mul_v hm.2.1]
        ext j; rcases eq_or_ne j i₀ with rfl | hj
        · simp [hn]
        · simp [hother j hj, hj]
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_prod, Nat.card_fin,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm]
private lemma interior_stat_existsUnique_and_card (hk : 2 ≤ k) (hd_pos : ∀ i, 0 < d i) :
    let C := B * diagonal d * Bᵀ
    let supp := fun u : Fin k → ℝ ↦ Finset.univ.filter fun i ↦ (B⁻¹ *ᵥ u) i ≠ 0
    let stat := fun u : Fin k → ℝ ↦ ∃ ν : ℝ, IsPseudoLagrangeStationary (vecContrast Φ P x) C u ν
    (∀ σ : Fin k → Bool, ∃! u : Fin k → ℝ,
      stat u ∧ ∀ i, 0 < (if σ i then (1 : ℝ) else -1) * (B⁻¹ *ᵥ u) i) ∧
    Nat.card {u : Fin k → ℝ | stat u ∧ (supp u).card = k} = 2 ^ k := by
  classical intro C supp stat
  let h (i) := scalarContrast Φ (P.map (z · i))
  have hd_ne (i) : d i ≠ 0 := (hd_pos i).ne'
  let φ (i : Fin k) (t : ℝ) : ℝ := deriv (h i) (t / d i) / t
  have hφ_pos (i) {t : ℝ} (ht : 0 < t) : 0 < φ i t := by
    have hm1 := ((hh i).sign_propagation (hu₀ i)).2.2.1 (t / d i) (div_ne_zero ht.ne' (hd_ne i))
    rw [← hd_eq i] at hm1
    have hdt : 0 < deriv (h i) (t / d i) :=
      pos_of_mul_pos_left (by dsimp only [h]; convert hm1 using 1; field_simp [hd_ne i]) ht.le
    exact div_pos hdt ht
  have hφ_cont (i) : ContinuousOn (φ i) (Set.Ioi 0) := by
    have hd1 : Continuous (deriv (h i)) := by
      simpa [iteratedDeriv_one] using
        ((hh i).1.differentiable_iteratedDeriv 1 (by norm_num)).continuous
    exact (hd1.comp (continuous_id.div_const (d i))).continuousOn.div continuousOn_id
      fun _ ht ↦ ne_of_gt ht
  have hφ_mono (i) : StrictMonoOn (φ i) (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (hφ_cont i) fun t ht ↦ ?_
    rw [interior_Ioi] at ht
    have hd1 : Differentiable ℝ (deriv (h i)) := by
      simpa [iteratedDeriv_one] using (hh i).1.differentiable_iteratedDeriv 1 (by norm_num)
    have hder : HasDerivAt (φ i)
        ((iteratedDeriv 2 (h i) (t / d i) * (1 / d i) * t - deriv (h i) (t / d i) * 1) /
          t ^ 2) t := by
      have h1 : HasDerivAt (fun s ↦ deriv (h i) (s / d i))
          (iteratedDeriv 2 (h i) (t / d i) * (1 / d i)) t := by
        have hd2 := (hd1 (t / d i)).hasDerivAt
        rw [show deriv (deriv (h i)) (t / d i) = iteratedDeriv 2 (h i) (t / d i) by
          rw [iteratedDeriv_succ, iteratedDeriv_one]] at hd2
        exact hd2.comp t ((hasDerivAt_id' t).div_const (d i))
      exact h1.div (hasDerivAt_id' t) ht.ne'
    rw [hder.deriv]
    have hgap := ((hh i).sign_propagation (hu₀ i)).2.2.2.2 (t / d i)
      (div_ne_zero ht.ne' (hd_ne i))
    rw [← hd_eq i] at hgap
    have hgap' : 0 < (t / d i) * iteratedDeriv 2 (h i) (t / d i) - deriv (h i) (t / d i) :=
      pos_of_mul_pos_left (by dsimp only [h]; convert hgap using 1; field_simp [hd_ne i]) ht.le
    refine div_pos ?_ (sq_pos_of_ne_zero ht.ne')
    convert hgap' using 1; ring
  have hφ_tend (i) : Tendsto (φ i) (𝓝[>] 0) (𝓝 0) := by
    have hd1 : Differentiable ℝ (deriv (h i)) := by
      simpa [iteratedDeriv_one] using (hh i).1.differentiable_iteratedDeriv 1 (by norm_num)
    have hda : HasDerivAt (deriv (h i)) 0 0 := by
      have h2 := (hd1 0).hasDerivAt
      have hz2 : deriv (deriv (h i)) 0 = 0 := by
        rw [← iteratedDeriv_one (f := h i), ← iteratedDeriv_succ]
        exact (hh i).2.2.2.2.1
      rwa [hz2] at h2
    have hsl := hda.tendsto_slope_zero
    have hz1 : deriv (h i) 0 = 0 := (hh i).2.2.2.1
    simp only [zero_add, hz1, sub_zero, smul_eq_mul] at hsl
    have hdiv : Tendsto (fun t ↦ t / d i) (𝓝[>] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨((continuous_id.div_const (d i)).continuousAt (x := 0)).tendsto.mono_left
            nhdsWithin_le_nhds |>.trans (by simp),
          eventually_nhdsWithin_of_forall fun t ht ↦ div_ne_zero (ne_of_gt ht) (hd_ne i)⟩
    have hc : Tendsto (φ i) (𝓝[>] 0) (𝓝 (0 / d i)) := ((hsl.comp hdiv).div_const (d i)).congr'
      (eventually_nhdsWithin_of_forall fun t ht ↦ by
        simp only [Function.comp_def, φ]; field_simp [ht.ne', hd_ne i])
    simpa using hc
  have hne_k : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let Λ := Finset.univ.inf' hne_k fun i ↦ φ i (√(d i))
  have hΛ_pos : 0 < Λ :=
    (Finset.lt_inf'_iff hne_k).mpr fun i _ ↦ hφ_pos i (sqrt_pos_of_pos (hd_pos i))
  have hex (i : Fin k) (lam : ℝ) (hlam : lam ∈ Set.Ioc 0 Λ) :
      ∃ t ∈ Set.Ioi (0 : ℝ), φ i t = lam := by
    have hev : ∀ᶠ t in 𝓝[>] 0, φ i t < lam ∧ t < √(d i) :=
      ((hφ_tend i).eventually (gt_mem_nhds hlam.1)).and
        (nhdsWithin_le_nhds (gt_mem_nhds (sqrt_pos_of_pos (hd_pos i))))
    obtain ⟨a, ⟨ha_lt, ha_sq⟩, ha0⟩ := (hev.and self_mem_nhdsWithin).exists
    have hsub : Set.Icc a (√(d i)) ⊆ Set.Ioi 0 := fun x hx ↦ lt_of_lt_of_le ha0 hx.1
    have hlam_mem : lam ∈ Set.Icc (φ i a) (φ i (√(d i))) :=
      ⟨ha_lt.le, hlam.2.trans (Finset.inf'_le _ (Finset.mem_univ i))⟩
    obtain ⟨t, ht_mem, ht_eq⟩ :=
      intermediate_value_Icc ha_sq.le ((hφ_cont i).mono hsub) hlam_mem
    exact ⟨t, hsub ht_mem, ht_eq⟩
  let ψ (i : Fin k) (lam : ℝ) : ℝ :=
    if hlam : lam ∈ Set.Ioc 0 Λ then Classical.choose (hex i lam hlam) else 0
  have hψ_pos {i lam} (hlam : lam ∈ Set.Ioc 0 Λ) : 0 < ψ i lam := by
    simp only [ψ, dite_eq_left hlam]; exact (Classical.choose_spec (hex i lam hlam)).1
  have hψ_eq {i lam} (hlam : lam ∈ Set.Ioc 0 Λ) : φ i (ψ i lam) = lam := by
    simp only [ψ, dite_eq_left hlam]; exact (Classical.choose_spec (hex i lam hlam)).2
  have hψ_le {i lam} (hlam : lam ∈ Set.Ioc 0 Λ) : ψ i lam ≤ √(d i) := by
    by_contra! hgt
    have hlt := (hφ_mono i) (sqrt_pos_of_pos (hd_pos i)) (hψ_pos hlam) hgt
    rw [hψ_eq hlam] at hlt
    exact (hlam.2.trans (Finset.inf'_le _ (Finset.mem_univ i))).not_gt hlt
  have hψ_cont (i : Fin k) : ContinuousOn (ψ i) (Set.Ioc 0 Λ) := by
    rw [Metric.continuousOn_iff]
    intro lam₀ hlam₀ ε hε
    let t₀ := ψ i lam₀
    have ht₀_pos : 0 < t₀ := hψ_pos hlam₀
    let t₁ := max (t₀ / 2) (t₀ - ε)
    have ht₁_pos : 0 < t₁ := lt_of_lt_of_le (half_pos ht₀_pos) (le_max_left _ _)
    have ht₁_lt : t₁ < t₀ := max_lt (half_lt_self ht₀_pos) (sub_lt_self t₀ hε)
    have hφ₁ : φ i t₁ < lam₀ := by
      rw [← hψ_eq hlam₀]; exact (hφ_mono i) ht₁_pos ht₀_pos ht₁_lt
    rcases lt_or_eq_of_le (hψ_le hlam₀) with ht₀_lt | ht₀_eq
    · let t₂ := min (√(d i)) (t₀ + ε)
      have ht₂_lt : t₀ < t₂ := lt_min ht₀_lt (lt_add_of_pos_right t₀ hε)
      have hφ₂ : lam₀ < φ i t₂ := by
        rw [← hψ_eq hlam₀]; exact (hφ_mono i) ht₀_pos (ht₀_pos.trans ht₂_lt) ht₂_lt
      refine ⟨min (lam₀ - φ i t₁) (φ i t₂ - lam₀), lt_min (sub_pos.mpr hφ₁) (sub_pos.mpr hφ₂),
        fun lam hlam hdist ↦ ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      have hbd := abs_lt.mp hdist
      have hlt₁ : t₁ < ψ i lam := by
        by_contra! hle
        have hm' := (hφ_mono i).monotoneOn (hψ_pos hlam) ht₁_pos hle
        rw [hψ_eq hlam] at hm'
        linarith [min_le_left (lam₀ - φ i t₁) (φ i t₂ - lam₀), hbd.1]
      have hlt₂ : ψ i lam < t₂ := by
        by_contra! hle
        have hm' := (hφ_mono i).monotoneOn (ht₀_pos.trans ht₂_lt) (hψ_pos hlam) hle
        rw [hψ_eq hlam] at hm'
        linarith [(lt_min_iff.mp hbd.2).2]
      exact abs_lt.mpr ⟨by linarith [le_max_right (t₀ / 2) (t₀ - ε)],
        by linarith [min_le_right (√(d i)) (t₀ + ε)]⟩
    · refine ⟨lam₀ - φ i t₁, sub_pos.mpr hφ₁, fun lam hlam hdist ↦ ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      have hlt₁ : t₁ < ψ i lam := by
        by_contra! hle
        have hm' := (hφ_mono i).monotoneOn (hψ_pos hlam) ht₁_pos hle
        rw [hψ_eq hlam] at hm'; linarith [(abs_lt.mp hdist).1]
      have hle₂ : ψ i lam ≤ t₀ := (hψ_le hlam).trans_eq ht₀_eq.symm
      exact abs_lt.mpr ⟨by linarith [le_max_right (t₀ / 2) (t₀ - ε)], by linarith⟩
  let G (lam : ℝ) : ℝ := ∑ i : Fin k, (ψ i lam) ^ 2 / d i
  have hG_cont : ContinuousOn G (Set.Ioc 0 Λ) :=
    continuousOn_finsetSum Finset.univ fun i _ ↦ ((hψ_cont i).pow 2).div_const (d i)
  have hG_hi : 1 < G Λ := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' hne_k (fun i ↦ φ i (√(d i)))
    have hΛ_mem : Λ ∈ Set.Ioc 0 Λ := ⟨hΛ_pos, le_rfl⟩
    have hψ_i₀ : ψ i₀ Λ = √(d i₀) :=
      (hφ_mono i₀).injOn (hψ_pos hΛ_mem) (sqrt_pos_of_pos (hd_pos i₀))
        (by rw [hψ_eq hΛ_mem]; exact hi₀)
    have hi₁_ex : ∃ i₁ : Fin k, i₁ ≠ i₀ := by
      by_cases h0 : i₀ = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by simp [h0, Fin.ext_iff]⟩
      · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
    obtain ⟨i₁, hi₁⟩ := hi₁_ex
    have hterm₀ : (ψ i₀ Λ) ^ 2 / d i₀ = 1 := by
      rw [hψ_i₀, sq_sqrt (hd_pos i₀).le, div_self (hd_ne i₀)]
    have hterm₁ : 0 < (ψ i₁ Λ) ^ 2 / d i₁ :=
      div_pos (sq_pos_of_ne_zero (hψ_pos hΛ_mem).ne') (hd_pos i₁)
    have hsum_le : (ψ i₀ Λ) ^ 2 / d i₀ + (ψ i₁ Λ) ^ 2 / d i₁ ≤ G Λ := by
      dsimp only [G]
      rw [← add_sum_erase Finset.univ (fun i ↦ (ψ i Λ) ^ 2 / d i) (Finset.mem_univ i₀)]
      exact add_le_add le_rfl (single_le_sum (fun i _ ↦ div_nonneg (sq_nonneg (ψ i Λ))
        (hd_pos i).le) (mem_erase.mpr ⟨hi₁, Finset.mem_univ i₁⟩))
    linarith
  let r (i : Fin k) : ℝ := √(d i / (2 * k))
  have hr_pos (i) : 0 < r i := sqrt_pos_of_pos (div_pos (hd_pos i) (by positivity))
  let lam_lo := min (Λ / 2) (Finset.univ.inf' hne_k fun i ↦ φ i (r i))
  have hlo_pos : 0 < lam_lo :=
    lt_min (half_pos hΛ_pos) ((Finset.lt_inf'_iff hne_k).mpr fun i _ ↦ hφ_pos i (hr_pos i))
  have hlo_le : lam_lo ≤ Λ := (min_le_left _ _).trans (half_le_self hΛ_pos.le)
  have hG_lo : G lam_lo < 1 := by
    have hlo_mem : lam_lo ∈ Set.Ioc 0 Λ := ⟨hlo_pos, hlo_le⟩
    have hψ_le_r (i) : ψ i lam_lo ≤ r i := by
      by_contra! hgt
      have := (hφ_mono i) (hr_pos i) (hψ_pos hlo_mem) hgt
      rw [hψ_eq hlo_mem] at this
      exact (min_le_right _ _ |>.trans (Finset.inf'_le _ (Finset.mem_univ i))).not_gt this
    calc
      G lam_lo ≤ ∑ i : Fin k, (r i) ^ 2 / d i :=
        sum_le_sum fun i _ ↦ div_le_div_of_nonneg_right
          (sq_le_sq' (by linarith [hψ_pos (i := i) hlo_mem, hr_pos i]) (hψ_le_r i)) (hd_pos i).le
      _ = ∑ _i : Fin k, (1 : ℝ) / (2 * k) := sum_congr rfl fun i _ ↦ by
        rw [sq_sqrt (div_pos (hd_pos i) (by positivity)).le, div_div, mul_comm (2 * (k : ℝ)),
          ← div_div, div_self (hd_ne i)]
      _ = 1 / 2 := by
        have hk0 : (k : ℝ) ≠ 0 := by positivity
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
      _ < 1 := by norm_num
  obtain ⟨lamStar, hlam_icc, hG_eq⟩ := intermediate_value_Icc hlo_le
    (hG_cont.mono fun x hx ↦ ⟨lt_of_lt_of_le hlo_pos hx.1, hx.2⟩) ⟨hG_lo.le, hG_hi.le⟩
  have hlamStar : lamStar ∈ Set.Ioc 0 Λ := ⟨lt_of_lt_of_le hlo_pos hlam_icc.1, hlam_icc.2⟩
  have hstat_sol (σ : Fin k → Bool) :
      let s : Fin k → ℝ := fun i ↦ if σ i then 1 else -1
      let u := B *ᵥ fun i ↦ s i * ψ i lamStar
      stat u ∧ (∀ i, 0 < s i * (B⁻¹ *ᵥ u) i) ∧ (supp u).card = k := by
    intro s u
    have hbu : B⁻¹ *ᵥ u = fun i ↦ s i * ψ i lamStar := inv_mul_v hm.2.1 _
    have hs_sq (i) : (s i) ^ 2 = 1 := by cases σ i <;> norm_num [s]
    have hquad : (B⁻¹ *ᵥ u) ∈ latentQuadric d := by
      rw [mem_latentQuadric_iff, hbu]
      calc
        ∑ i, (s i * ψ i lamStar) ^ 2 / d i = ∑ i, (ψ i lamStar) ^ 2 / d i :=
          sum_congr rfl fun i _ ↦ by rw [mul_pow, hs_sq, one_mul]
        _ = 1 := hG_eq
    have hder (i) : deriv (h i) ((B⁻¹ *ᵥ u) i / d i) = lamStar * (B⁻¹ *ᵥ u) i := by
      rw [hbu]; dsimp only
      have hpos_i := hψ_pos (i := i) hlamStar; have heq_i := hψ_eq (i := i) hlamStar
      dsimp only [φ] at heq_i
      have hmul : deriv (h i) (ψ i lamStar / d i) = lamStar * ψ i lamStar :=
        (div_eq_iff hpos_i.ne').mp heq_i
      cases hσ : σ i
      · simp only [s, hσ, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, neg_div,
          deriv_neg_even (f := h i) ((hh i).1.differentiable (by decide)) (hh i).2.1, hmul]; ring
      · simp only [s, hσ, ↓reduceIte, one_mul, hmul]
    refine ⟨⟨lamStar, (obs_stat_iff hm hΦ hz𝓜 hh hd_ne).mpr ⟨hquad, hder⟩⟩, fun i ↦ ?_, ?_⟩
    · rw [hbu]; dsimp only; rw [← mul_assoc, ← sq, hs_sq, one_mul]; exact hψ_pos hlamStar
    · have hall : ∀ i, (B⁻¹ *ᵥ u) i ≠ 0 := fun i ↦ by
        rw [hbu]
        exact mul_ne_zero (by dsimp only [s]; cases σ i <;> norm_num) (hψ_pos hlamStar).ne'
      rw [show supp u = Finset.univ from Finset.filter_true_of_mem fun i _ ↦ hall i,
        card_univ, Fintype.card_fin]
  have huniq (σ : Fin k → Bool) {u₁ u₂ : Fin k → ℝ} (h1 : stat u₁) (h2 : stat u₂)
      (hs1 : ∀ i, 0 < (if σ i then (1 : ℝ) else -1) * (B⁻¹ *ᵥ u₁) i)
      (hs2 : ∀ i, 0 < (if σ i then (1 : ℝ) else -1) * (B⁻¹ *ᵥ u₂) i) : u₁ = u₂ := by
    rcases h1 with ⟨ν₁, h1⟩; rcases h2 with ⟨ν₂, h2⟩
    have hl1 := (obs_stat_iff hm hΦ hz𝓜 hh hd_ne).mp h1
    have hl2 := (obs_stat_iff hm hΦ hz𝓜 hh hd_ne).mp h2
    let t₁ (i) := (if σ i then (1 : ℝ) else -1) * (B⁻¹ *ᵥ u₁) i
    let t₂ (i) := (if σ i then (1 : ℝ) else -1) * (B⁻¹ *ᵥ u₂) i
    have ht_eq (t : Fin k → ℝ) (u : Fin k → ℝ)
        (ht : ∀ i, t i = (if σ i then (1 : ℝ) else -1) * (B⁻¹ *ᵥ u) i)
        (htp : ∀ i, 0 < t i) {ν : ℝ} (hl : IsLatentLagrangeStationary h d (B⁻¹ *ᵥ u) ν)
        (i : Fin k) : φ i (t i) = ν := by
      have hd_i := hl.2 i
      have hev := deriv_neg_even ((hh i).1.differentiable (by decide)) (hh i).2.1
      dsimp only [φ]
      cases hσ : σ i
      · have hti : t i = -((B⁻¹ *ᵥ u) i) := by simpa [hσ] using ht i
        have hbu : (B⁻¹ *ᵥ u) i = -t i := by linarith
        rw [hbu, neg_div, hev] at hd_i
        exact (div_eq_iff (htp i).ne').mpr (by linarith)
      · have hti : t i = (B⁻¹ *ᵥ u) i := by simpa [hσ] using ht i
        rw [← hti] at hd_i
        exact (div_eq_iff (htp i).ne').mpr hd_i
    have ht_sq (t : Fin k → ℝ) (u : Fin k → ℝ)
        (ht : ∀ i, t i = (if σ i then (1 : ℝ) else -1) * (B⁻¹ *ᵥ u) i)
        (hlq : B⁻¹ *ᵥ u ∈ latentQuadric d) : ∑ i, (t i) ^ 2 / d i = 1 := by
      rw [← mem_latentQuadric_iff.mp hlq]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [ht i, mul_pow, show ((if σ i then (1 : ℝ) else -1) ^ 2) = 1 by cases σ i <;> norm_num,
        one_mul]
    have hν_eq : ν₁ = ν₂ := by
      have hq1 := ht_sq t₁ u₁ (fun _ ↦ rfl) hl1.1
      have hq2 := ht_sq t₂ u₂ (fun _ ↦ rfl) hl2.1
      rcases lt_trichotomy ν₁ ν₂ with hlt | heq | hgt
      · have hlt_i (i : Fin k) : t₁ i < t₂ i := by
          by_contra! hle
          have hm' := (hφ_mono i).monotoneOn (hs2 i) (hs1 i) hle
          rw [ht_eq t₁ u₁ (fun _ ↦ rfl) hs1 hl1 i, ht_eq t₂ u₂ (fun _ ↦ rfl) hs2 hl2 i] at hm'
          linarith
        have hsum_lt : ∑ i, (t₁ i) ^ 2 / d i < ∑ i, (t₂ i) ^ 2 / d i :=
          Finset.sum_lt_sum (fun i _ ↦ (div_lt_div_iff_of_pos_right (hd_pos i)).mpr
            (sq_lt_sq' (by linarith [hs1 i, hs2 i]) (hlt_i i)) |>.le)
            ⟨⟨0, by omega⟩, Finset.mem_univ _, (div_lt_div_iff_of_pos_right (hd_pos _)).mpr
              (sq_lt_sq' (by linarith [hs1 ⟨0, by omega⟩, hs2 ⟨0, by omega⟩]) (hlt_i _))⟩
        linarith
      · exact heq
      · have hlt_i (i : Fin k) : t₂ i < t₁ i := by
          by_contra! hle
          have hm' := (hφ_mono i).monotoneOn (hs1 i) (hs2 i) hle
          rw [ht_eq t₁ u₁ (fun _ ↦ rfl) hs1 hl1 i, ht_eq t₂ u₂ (fun _ ↦ rfl) hs2 hl2 i] at hm'
          linarith
        have hsum_lt : ∑ i, (t₂ i) ^ 2 / d i < ∑ i, (t₁ i) ^ 2 / d i :=
          Finset.sum_lt_sum (fun i _ ↦ (div_lt_div_iff_of_pos_right (hd_pos i)).mpr
            (sq_lt_sq' (by linarith [hs1 i, hs2 i]) (hlt_i i)) |>.le)
            ⟨⟨0, by omega⟩, Finset.mem_univ _, (div_lt_div_iff_of_pos_right (hd_pos _)).mpr
              (sq_lt_sq' (by linarith [hs1 ⟨0, by omega⟩, hs2 ⟨0, by omega⟩]) (hlt_i _))⟩
        linarith
    have hbu_eq : B⁻¹ *ᵥ u₁ = B⁻¹ *ᵥ u₂ := by
      ext i
      have ht_eq_i : t₁ i = t₂ i := (hφ_mono i).injOn (hs1 i) (hs2 i)
        (by rw [ht_eq t₁ u₁ (fun _ ↦ rfl) hs1 hl1 i, ht_eq t₂ u₂ (fun _ ↦ rfl) hs2 hl2 i, hν_eq])
      dsimp only [t₁, t₂] at ht_eq_i
      have hs_sq : (if σ i then (1 : ℝ) else -1) ≠ 0 := by cases σ i <;> norm_num
      exact mul_left_cancel₀ hs_sq ht_eq_i
    simpa [mul_inv_v hm.2.1] using congrArg (B *ᵥ ·) hbu_eq
  refine ⟨fun σ ↦ ⟨_, ⟨(hstat_sol σ).1, (hstat_sol σ).2.1⟩, fun u' ⟨hu', hs'⟩ ↦ ?_⟩, ?_⟩
  · exact huniq σ hu' (hstat_sol σ).1 hs' (hstat_sol σ).2.1
  · let g : (Fin k → Bool) → {u : Fin k → ℝ | stat u ∧ (supp u).card = k} :=
      fun σ ↦ ⟨_, (hstat_sol σ).1, (hstat_sol σ).2.2⟩
    have hbij : Function.Bijective g := by
      refine ⟨fun σ₁ σ₂ heq ↦ ?_, fun ⟨u, hu, hcard⟩ ↦ ?_⟩
      · ext i
        have hpos1 := (hstat_sol σ₁).2.1 i
        have hpos2 := (hstat_sol σ₂).2.1 i
        have hval : (B *ᵥ fun j ↦ (if σ₁ j then (1 : ℝ) else -1) * ψ j lamStar) =
            (B *ᵥ fun j ↦ (if σ₂ j then (1 : ℝ) else -1) * ψ j lamStar) :=
          congrArg Subtype.val heq
        dsimp only at hpos1 hpos2
        rw [hval] at hpos1
        by_contra hne
        cases h1 : σ₁ i <;> cases h2 : σ₂ i <;> simp_all <;> linarith
      · have hall : ∀ i, (B⁻¹ *ᵥ u) i ≠ 0 := by
          have hsub : supp u = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hcard)
          intro i
          have hi : i ∈ supp u := hsub ▸ Finset.mem_univ i
          exact (mem_filter.mp hi).2
        let σ : Fin k → Bool := fun i ↦ decide (0 < (B⁻¹ *ᵥ u) i)
        have hσ_pos (i) : 0 < (if σ i then (1 : ℝ) else -1) * (B⁻¹ *ᵥ u) i := by
          by_cases hp : 0 < (B⁻¹ *ᵥ u) i
          · simp [σ, hp]
          · have hlt : (B⁻¹ *ᵥ u) i < 0 := lt_of_le_of_ne (not_lt.mp hp) (hall i)
            simp [σ, hp, hlt]
        exact ⟨σ, Subtype.ext (huniq σ (hstat_sol σ).1 hu (hstat_sol σ).2.1 hσ_pos)⟩
    rw [← Nat.card_congr (Equiv.ofBijective g hbij), Nat.card_fun,
      Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, Nat.card_fin]
/-- Complete positive-definite (`0 < d_i`) stationary-point trichotomy on `pseudoQuadric C`:
every stationary point has active latent support `S` of size `1` (the `2k` signed column targets
`±√(d_i) • B e_i`, strict local maxima), `1 < S.card < k` (strict saddle points with ascent and
descent curves in `pseudoQuadric C`), or `S.card = k` when `2 ≤ k` (the `2^k` interior stationary
points, strict local minima). -/
theorem IsNoisyICAModel.stationary_trichotomy_pos (hd_pos : ∀ i, 0 < d i) :
    let C := B * diagonal d * Bᵀ; let F := fun w ↦ vecContrast Φ P x (C⁻¹ *ᵥ w)
    let supp := fun u : Fin k → ℝ ↦ Finset.univ.filter fun i ↦ (B⁻¹ *ᵥ u) i ≠ 0
    let stat := fun u : Fin k → ℝ ↦ ∃ ν : ℝ, IsPseudoLagrangeStationary (vecContrast Φ P x) C u ν
    (∀ u, stat u →
      (supp u).card = 1 ∨ (1 < (supp u).card ∧ (supp u).card < k) ∨
        (2 ≤ k ∧ (supp u).card = k)) ∧
    (∀ u, stat u → (supp u).card = 1 →
      (∃ (i : Fin k) (s : ℝ), (s = 1 ∨ s = -1) ∧
        B⁻¹ *ᵥ u = (s * √(d i)) • Pi.single i 1 ∧ u = (s * √(d i)) • (B *ᵥ Pi.single i 1)) ∧
        IsStrictLocalMaxOn F (pseudoQuadric C) u ∧ IsLocalMaxOn F (pseudoQuadric C) u) ∧
    (∀ u, stat u → 1 < (supp u).card → (supp u).card < k →
      ¬ IsLocalMaxOn F (pseudoQuadric C) u ∧ ¬ IsLocalMinOn F (pseudoQuadric C) u ∧
        (∃ γ : ℝ → Fin k → ℝ, γ 0 = u ∧ Continuous γ ∧
          (∀ᶠ t in 𝓝 0, γ t ∈ pseudoQuadric C) ∧
          (∀ᶠ t in 𝓝[≠] 0, γ t ≠ u ∧ F u < F (γ t))) ∧
        (∃ γ : ℝ → Fin k → ℝ, γ 0 = u ∧ Continuous γ ∧
          (∀ᶠ t in 𝓝 0, γ t ∈ pseudoQuadric C) ∧
          (∀ᶠ t in 𝓝[≠] 0, γ t ≠ u ∧ F (γ t) < F u))) ∧
    (2 ≤ k → ∀ u, stat u → (supp u).card = k →
      IsStrictLocalMinOn F (pseudoQuadric C) u ∧ IsLocalMinOn F (pseudoQuadric C) u) ∧
    (Nat.card {u : Fin k → ℝ | stat u ∧ (supp u).card = 1} = 2 * k) ∧
    (2 ≤ k → (∀ σ : Fin k → Bool, ∃! u : Fin k → ℝ,
        stat u ∧ ∀ i, 0 < (if σ i then (1 : ℝ) else -1) * (B⁻¹ *ᵥ u) i) ∧
      Nat.card {u : Fin k → ℝ | stat u ∧ (supp u).card = k} = 2 ^ k) := by
  classical intro C F supp stat
  have hd_ne (i) : d i ≠ 0 := (hd_pos i).ne'
  have htrich (u : Fin k → ℝ) (hu : stat u) :
      (supp u).card = 1 ∨ (1 < (supp u).card ∧ (supp u).card < k) ∨
        (2 ≤ k ∧ (supp u).card = k) := by
    rcases hu with ⟨ν, hu⟩
    have hlat := ((obs_stat_iff hm hΦ hz𝓜 hh hd_ne).mp hu).1
    obtain ⟨i₀, hi₀⟩ := exists_ne_zero_quad hlat
    have hpos_card : 1 ≤ (supp u).card :=
      Finset.card_pos.mpr ⟨i₀, mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
    have hle_k : (supp u).card ≤ k :=
      (Finset.card_filter_le _ _).trans (by simp)
    omega
  refine ⟨htrich, fun u ⟨ν, hst⟩ h1 ↦ ?_, fun u ⟨ν, hst⟩ hgt1 hltk ↦
      obs_saddle_curves hm hΦ hz𝓜 hh hu₀ hd_eq hd_pos hst hgt1 hltk,
    fun hk u ⟨ν, hst⟩ hk_card ↦ ?_,
    corner_card_eq hm hΦ hz𝓜 hh hu₀ hd_eq hd_pos,
    fun hk ↦ interior_stat_existsUnique_and_card hm hΦ hz𝓜 hh hu₀ hd_eq hk hd_pos⟩
  · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
    have hlat := ((obs_stat_iff hm hΦ hz𝓜 hh hd_ne).mp hst).1
    have hother (j) (hj : j ≠ i₀) : (B⁻¹ *ᵥ u) j = 0 := by
      by_contra hne
      have : j ∈ supp u := mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
      rw [hi₀, Finset.mem_singleton] at this; exact hj this
    have hsq : ((B⁻¹ *ᵥ u) i₀) ^ 2 = (√(d i₀)) ^ 2 := by
      have hq := mem_latentQuadric_iff.mp hlat
      rw [sum_eq_single i₀ (fun j _ hj ↦ by simp [hother j hj]) (by simp),
        div_eq_one_iff_eq (hd_ne i₀)] at hq
      rw [hq, sq_sqrt (hd_pos i₀).le]
    have hcorner : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
        B⁻¹ *ᵥ u = (s * √(d i₀)) • Pi.single i₀ 1 ∧
        u = (s * √(d i₀)) • (B *ᵥ Pi.single i₀ 1) := by
      have hB_inj {v₁ v₂ : Fin k → ℝ} (hv : B⁻¹ *ᵥ v₁ = B⁻¹ *ᵥ v₂) : v₁ = v₂ := by
        simpa [mul_inv_v hm.2.1] using congrArg (B *ᵥ ·) hv
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hp | hn
      · have hbu : B⁻¹ *ᵥ u = (1 * √(d i₀)) • Pi.single i₀ 1 := by
          ext j; rcases eq_or_ne j i₀ with rfl | hj
          · simp [hp]
          · simp [hother j hj, hj]
        refine ⟨1, Or.inl rfl, hbu, hB_inj (by rw [hbu, mulVec_smul, inv_mul_v hm.2.1])⟩
      · have hbu : B⁻¹ *ᵥ u = (-1 * √(d i₀)) • Pi.single i₀ 1 := by
          ext j; rcases eq_or_ne j i₀ with rfl | hj
          · simp [hn]
          · simp [hother j hj, hj]
        refine ⟨-1, Or.inr rfl, hbu, hB_inj (by rw [hbu, mulVec_smul, inv_mul_v hm.2.1])⟩
    obtain ⟨s, hs, hbu, hu_eq⟩ := hcorner
    have hgc := (hm.global_convergence_pos hΦ hz𝓜 hh hu₀ hd_eq hd_pos).1 i₀ s hs u hbu
    exact ⟨⟨i₀, s, hs, hbu, hu_eq⟩, hgc.2.2.1, hgc.2.2.2⟩
  · have hall : ∀ i, (B⁻¹ *ᵥ u) i ≠ 0 := by
      have hsub : supp u = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hk_card)
      intro i
      have hi : i ∈ supp u := hsub ▸ Finset.mem_univ i
      exact (mem_filter.mp hi).2
    exact (hm.stationary_landscape_pos hΦ hz𝓜 hh hu₀ hd_eq hd_pos hst).2 hall
private lemma abs_vecContrast_neg (hd_neg : ∀ i, d i < 0) (w : Fin k → ℝ) : |vecContrast Φ P x w| =
  -vecContrast Φ P x w := abs_of_nonpos <| by
  rw [hm.vecContrast_eq_sum_scalarContrast hΦ hz𝓜 w]; refine sum_nonpos fun i _ ↦ ?_; by_cases ht :
    (Bᵀ *ᵥ w) i = 0; · rw [ht, (hh i).2.2.1]
  · have hmul := ((hh i).sign_propagation (hu₀ i)).2.1 ((Bᵀ *ᵥ w) i) ht; rw [← hd_eq i] at hmul
    exact (neg_of_mul_pos_right hmul (hd_neg i).le).le
/-- Negative-definite (`d_i < 0`) global convergence on `pseudoQuadric (-C)` via `-F` and `|F|`. -/
theorem IsNoisyICAModel.global_convergence_neg (hd_neg : ∀ i, d i < 0) :
    let C := B * diagonal d * Bᵀ; let F := fun w ↦ vecContrast Φ P x ((-C)⁻¹ *ᵥ w)
    (∀ (i₀ : Fin k) (s : ℝ), (s = 1 ∨ s = -1) → ∀ u, B⁻¹ *ᵥ u = (s * √(-d i₀)) • Pi.single i₀ 1 →
      u ∈ pseudoQuadric (-C) ∧ IsStrictLocalMinOn F (pseudoQuadric (-C)) u ∧
      IsStrictLocalMaxOn (fun w ↦ -F w) (pseudoQuadric (-C)) u ∧
      IsStrictLocalMaxOn (fun w ↦ |F w|) (pseudoQuadric (-C)) u) ∧
    ∀ u, (u ∈ pseudoQuadric (-C) ∧ IsLocalMaxOn (fun w ↦ |F w|) (pseudoQuadric (-C)) u) ↔
      ∃ (i : Fin k) (s : ℝ), (s = 1 ∨ s = -1) ∧ B⁻¹ *ᵥ u = (s * √(-d i)) • Pi.single i 1 := by
  intro C F; have hpos := hm.global_convergence_pos hΦ.neg hz𝓜 (fun i ↦ (hh i).neg) (d := -d) hu₀
    (fun i ↦ by change -d i = iteratedDeriv 2 (-scalarContrast Φ (P.map (z · i))) (u₀ i)
                rw [iteratedDeriv_neg, hd_eq i]) (fun i ↦ neg_pos.mpr (hd_neg i))
  rw [← quasiOrth_neg_eq B d] at hpos; have habs_fn : (fun w ↦ |F w|) = fun w ↦ -F w := funext fun w
    ↦ abs_vecContrast_neg hm hΦ hz𝓜 hh hu₀ hd_eq hd_neg ((-C)⁻¹ *ᵥ w)
  refine ⟨fun i₀ s hs u hc ↦ ?_, fun u ↦ by rw [habs_fn]; exact hpos.2 u⟩
  have hmax_neg : IsStrictLocalMaxOn (fun w ↦ -F w) _ u := (hpos.1 i₀ s hs u hc).2.2.1
  exact ⟨(hpos.1 i₀ s hs u hc).1, hmax_neg.mono fun _ h ↦ lt_of_neg_lt_neg h, hmax_neg,
    habs_fn ▸ hmax_neg⟩
/-- Complete negative-definite (`d_i < 0`) stationary-point landscape on `pseudoQuadric (-C)`:
every stationary point has active latent support `S` of size `1` (the `2k` signed column targets
`±√(-d_i) • B e_i`, strict local minima of `F` and strict local maxima of `|F|` and `-F`),
`1 < S.card < k` (strict saddle points with ascent and descent curves in `pseudoQuadric (-C)`), or
`S.card = k` when `2 ≤ k` (the `2^k` interior stationary points, strict local maxima of `F` and
strict local minima of `|F|` and `-F`). -/
theorem IsNoisyICAModel.stationary_landscape_neg (hd_neg : ∀ i, d i < 0) :
    let C := B * diagonal d * Bᵀ; let F := fun w ↦ vecContrast Φ P x ((-C)⁻¹ *ᵥ w)
    let supp := fun u : Fin k → ℝ ↦ Finset.univ.filter fun i ↦ (B⁻¹ *ᵥ u) i ≠ 0
    let stat := fun u : Fin k → ℝ ↦ ∃ ν : ℝ, IsPseudoLagrangeStationary (vecContrast Φ P x) (-C) u ν
    (∀ u, stat u →
      (supp u).card = 1 ∨ (1 < (supp u).card ∧ (supp u).card < k) ∨
        (2 ≤ k ∧ (supp u).card = k)) ∧
    (∀ u, stat u → (supp u).card = 1 →
      (∃ (i : Fin k) (s : ℝ), (s = 1 ∨ s = -1) ∧
        B⁻¹ *ᵥ u = (s * √(-d i)) • Pi.single i 1 ∧ u = (s * √(-d i)) • (B *ᵥ Pi.single i 1)) ∧
        IsStrictLocalMinOn F (pseudoQuadric (-C)) u ∧ IsLocalMinOn F (pseudoQuadric (-C)) u ∧
        IsStrictLocalMaxOn (fun w ↦ -F w) (pseudoQuadric (-C)) u ∧
        IsStrictLocalMaxOn (fun w ↦ |F w|) (pseudoQuadric (-C)) u) ∧
    (∀ u, stat u → 1 < (supp u).card → (supp u).card < k →
      ¬ IsLocalMaxOn F (pseudoQuadric (-C)) u ∧ ¬ IsLocalMinOn F (pseudoQuadric (-C)) u ∧
        ¬ IsLocalMaxOn (fun w ↦ |F w|) (pseudoQuadric (-C)) u ∧
        ¬ IsLocalMinOn (fun w ↦ |F w|) (pseudoQuadric (-C)) u ∧
        (∃ γ : ℝ → Fin k → ℝ, γ 0 = u ∧ Continuous γ ∧
          (∀ᶠ t in 𝓝 0, γ t ∈ pseudoQuadric (-C)) ∧
          (∀ᶠ t in 𝓝[≠] 0, γ t ≠ u ∧ F u < F (γ t))) ∧
        (∃ γ : ℝ → Fin k → ℝ, γ 0 = u ∧ Continuous γ ∧
          (∀ᶠ t in 𝓝 0, γ t ∈ pseudoQuadric (-C)) ∧
          (∀ᶠ t in 𝓝[≠] 0, γ t ≠ u ∧ F (γ t) < F u))) ∧
    (2 ≤ k → ∀ u, stat u → (supp u).card = k →
      IsStrictLocalMaxOn F (pseudoQuadric (-C)) u ∧ IsLocalMaxOn F (pseudoQuadric (-C)) u ∧
      IsStrictLocalMinOn (fun w ↦ -F w) (pseudoQuadric (-C)) u ∧
      IsStrictLocalMinOn (fun w ↦ |F w|) (pseudoQuadric (-C)) u) ∧
    (Nat.card {u : Fin k → ℝ | stat u ∧ (supp u).card = 1} = 2 * k) ∧
    (2 ≤ k → (∀ σ : Fin k → Bool, ∃! u : Fin k → ℝ,
        stat u ∧ ∀ i, 0 < (if σ i then (1 : ℝ) else -1) * (B⁻¹ *ᵥ u) i) ∧
      Nat.card {u : Fin k → ℝ | stat u ∧ (supp u).card = k} = 2 ^ k) := by
  classical intro C F supp stat
  have hpos := hm.stationary_trichotomy_pos hΦ.neg hz𝓜 (fun i ↦ (hh i).neg) (d := -d) hu₀
    (fun i ↦ by change -d i = iteratedDeriv 2 (-scalarContrast Φ (P.map (z · i))) (u₀ i)
                rw [iteratedDeriv_neg, hd_eq i]) (fun i ↦ neg_pos.mpr (hd_neg i))
  rw [← quasiOrth_neg_eq B d] at hpos
  have habs_fn : (fun w ↦ |F w|) = fun w ↦ -F w :=
    funext fun w ↦ abs_vecContrast_neg hm hΦ hz𝓜 hh hu₀ hd_eq hd_neg ((-C)⁻¹ *ᵥ w)
  have hstat_iff (u : Fin k → ℝ) :
      (∃ ν : ℝ, IsPseudoLagrangeStationary (vecContrast (fun μ ↦ -Φ μ) P x) (-C) u ν) ↔
        stat u := by
    have hgrad (v : Fin k → ℝ) :
        gradVec (vecContrast (fun μ ↦ -Φ μ) P x) v = -gradVec (vecContrast Φ P x) v := by
      ext i; simp only [gradVec_apply, Pi.neg_apply]
      change fderiv ℝ (-vecContrast Φ P x) v (Pi.single i 1) = _
      rw [fderiv_neg]; rfl
    refine ⟨fun ⟨ν, hmem, hst⟩ ↦ ⟨-ν, hmem, ?_⟩, fun ⟨ν, hmem, hst⟩ ↦ ⟨-ν, hmem, ?_⟩⟩
    · rw [hgrad, Matrix.mulVec_neg] at hst
      exact neg_injective (by simpa [neg_smul] using hst)
    · rw [hgrad, Matrix.mulVec_neg, hst, ← neg_smul]
  have hset1 : {u : Fin k → ℝ | (∃ ν : ℝ, IsPseudoLagrangeStationary
      (vecContrast (fun μ ↦ -Φ μ) P x) (-C) u ν) ∧ (supp u).card = 1} =
      {u : Fin k → ℝ | stat u ∧ (supp u).card = 1} := by
    ext u; exact and_congr_left fun _ ↦ hstat_iff u
  have hsetk : {u : Fin k → ℝ | (∃ ν : ℝ, IsPseudoLagrangeStationary
      (vecContrast (fun μ ↦ -Φ μ) P x) (-C) u ν) ∧ (supp u).card = k} =
      {u : Fin k → ℝ | stat u ∧ (supp u).card = k} := by
    ext u; exact and_congr_left fun _ ↦ hstat_iff u
  have hneg_F : (fun w ↦ vecContrast (fun μ ↦ -Φ μ) P x ((-(B * diagonal d * Bᵀ))⁻¹ *ᵥ w)) =
      fun w ↦ -F w := by
    ext w
    change vecContrast (fun μ ↦ -Φ μ) P x ((-C)⁻¹ *ᵥ w) = -vecContrast Φ P x ((-C)⁻¹ *ᵥ w)
    rfl
  refine ⟨fun u hu ↦ hpos.1 u ((hstat_iff u).mpr hu), fun u hu h1 ↦ ?_,
    fun u hu hgt1 hltk ↦ ?_, fun hk u hu hk_card ↦ ?_, ?_, fun hk ↦ ?_⟩
  · obtain ⟨hc, hmax_s, hmax⟩ := hpos.2.1 u ((hstat_iff u).mpr hu) h1
    have hmax_neg : IsStrictLocalMaxOn (fun w ↦ -F w) (pseudoQuadric (-C)) u := hneg_F ▸ hmax_s
    have hmax_n : IsLocalMaxOn (fun w ↦ -F w) (pseudoQuadric (-C)) u := hneg_F ▸ hmax
    have hmin : IsLocalMinOn F (pseudoQuadric (-C)) u := by
      have h := hmax_n.neg
      simpa only [neg_neg] using h
    refine ⟨hc, hmax_neg.mono fun _ h ↦ lt_of_neg_lt_neg h, hmin, hmax_neg, habs_fn ▸ hmax_neg⟩
  · obtain ⟨hnmax_n, hnmin_n, hasc_n, hdesc_n⟩ :=
      hpos.2.2.1 u ((hstat_iff u).mpr hu) hgt1 hltk
    rw [hneg_F] at hnmax_n hnmin_n hasc_n hdesc_n
    have hnmax : ¬ IsLocalMaxOn F (pseudoQuadric (-C)) u := fun h ↦
      hnmin_n (by simpa only [neg_neg] using h.neg)
    have hnmin : ¬ IsLocalMinOn F (pseudoQuadric (-C)) u := fun h ↦
      hnmax_n (by simpa only [neg_neg] using h.neg)
    obtain ⟨γ₁, hγ₁0, hγ₁c, hγ₁m, hγ₁lt⟩ := hdesc_n
    obtain ⟨γ₂, hγ₂0, hγ₂c, hγ₂m, hγ₂lt⟩ := hasc_n
    exact ⟨hnmax, hnmin, habs_fn ▸ hnmax_n, habs_fn ▸ hnmin_n,
      ⟨γ₁, hγ₁0, hγ₁c, hγ₁m, hγ₁lt.mono fun t ⟨hne, hlt⟩ ↦ ⟨hne, lt_of_neg_lt_neg hlt⟩⟩,
      ⟨γ₂, hγ₂0, hγ₂c, hγ₂m, hγ₂lt.mono fun t ⟨hne, hlt⟩ ↦ ⟨hne, lt_of_neg_lt_neg hlt⟩⟩⟩
  · obtain ⟨hmin_s, hmin⟩ := hpos.2.2.2.1 hk u ((hstat_iff u).mpr hu) hk_card
    have hmin_neg : IsStrictLocalMinOn (fun w ↦ -F w) (pseudoQuadric (-C)) u := hneg_F ▸ hmin_s
    have hmin_n : IsLocalMinOn (fun w ↦ -F w) (pseudoQuadric (-C)) u := hneg_F ▸ hmin
    have hmax : IsLocalMaxOn F (pseudoQuadric (-C)) u := by
      have h := hmin_n.neg
      simpa only [neg_neg] using h
    exact ⟨hmin_neg.mono fun _ h ↦ lt_of_neg_lt_neg h, hmax, hmin_neg, habs_fn ▸ hmin_neg⟩
  · rw [← hset1]; exact hpos.2.2.2.2.1
  · refine ⟨fun σ ↦ ?_, ?_⟩
    · obtain ⟨u, ⟨hu, hs⟩, huniq⟩ := (hpos.2.2.2.2.2 hk).1 σ
      exact ⟨u, ⟨(hstat_iff u).mp hu, hs⟩, fun u' ⟨hu', hs'⟩ ↦ huniq u' ⟨(hstat_iff u').mpr hu',
        hs'⟩⟩
    · rw [← hsetk]; exact (hpos.2.2.2.2.2 hk).2
end ModelDefiniteRegimes
section EvenCumulantModel
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ} {B V : Matrix (Fin k) (Fin k) ℝ} {z
  g x : Ω → Fin k → ℝ} (hm_ge : 2 ≤ m) (hm : IsNoisyICAModel P B z g x V) (hz𝓜 : ∀ i, P.map (z · i)
  ∈ evenCumulantDomain m) {u₀ d : Fin k → ℝ} (hu₀ : ∀ i, u₀ i ≠ 0) (hd_eq : ∀ i, d i = iteratedDeriv
  2 (scalarContrast (evenCumulantFunctional m) (P.map (z · i))) (u₀ i))
include hm_ge hz𝓜 hu₀ hd_eq
private lemma d_mul_cum_pos (i : Fin k) (hκ : evenCumulantFunctional m (P.map (z · i)) ≠ 0) : 0 < d
  i * evenCumulantFunctional m (P.map (z · i)) := by
  simpa [← hd_eq i, scalarContrast_one] using
    ((hasStrictHalfLineThirdDerivSign_evenCumulantFunctional hm_ge (hz𝓜 i) hκ).sign_propagation (hu₀
    i)).2.1 1 one_ne_zero
include hm
/-- Algebraic stationary-point signature for `2m`-th cumulant contrast (`2 ≤ m`). -/
theorem IsNoisyICAModel.evenCumulant_stationary_signature
    (hκ : ∀ i, evenCumulantFunctional m (P.map (z · i)) ≠ 0) {u : Fin k → ℝ} {ν : ℝ}
    (hstat : IsPseudoLagrangeStationary (vecContrast (evenCumulantFunctional m) P x)
      (B * diagonal d * Bᵀ) u ν) :
    let h := fun i ↦ scalarContrast (evenCumulantFunctional m) (P.map (z · i))
    (∀ i, d i ≠ 0) ∧ 0 < ν ∧ (∀ i, (B⁻¹ *ᵥ u) i = 0 → lagrangeHessDiag h d (B⁻¹ *ᵥ u) ν i /
      d i = -ν / (d i) ^ 2 ∧ lagrangeHessDiag h d (B⁻¹ *ᵥ u) ν i / d i < 0) ∧
    (∀ i, (B⁻¹ *ᵥ u) i ≠ 0 → 0 < lagrangeHessDiag h d (B⁻¹ *ᵥ u) ν i / d i) := by
  intro h; have hh (i) := hasStrictHalfLineThirdDerivSign_evenCumulantFunctional hm_ge (hz𝓜 i)
    (hκ i)
  have hd_ne (i) : d i ≠ 0 := fun h0 ↦
    (d_mul_cum_pos hm_ge hz𝓜 hu₀ hd_eq i (hκ i)).ne' (by rw [h0, zero_mul])
  exact stationary_lam_pos_and_inv_diag_hessian_sign hh hu₀ hd_eq ((obs_stat_iff hm
    (hasContrastProperties_evenCumulantFunctional hm_ge) hz𝓜 hh hd_ne).mp hstat)
/-- Global convergence for positive (`0 < κ_{2m}`) and negative (`κ_{2m} < 0`) `2m`-cumulants. -/
theorem IsNoisyICAModel.evenCumulant_global_convergence :
    let Φ := evenCumulantFunctional m; let C := B * diagonal d * Bᵀ
    let F := fun w ↦ vecContrast Φ P x (C⁻¹ *ᵥ w); let Fn := fun w ↦ vecContrast Φ P x ((-C)⁻¹ *ᵥ w)
    ((∀ i, 0 < Φ (P.map (z · i))) → (∀ i, 0 < d i) ∧ (∀ (i : Fin k) (s : ℝ), (s = 1 ∨ s = -1) →
      ∀ u, B⁻¹ *ᵥ u = (s * √(d i)) • Pi.single i 1 → u ∈ pseudoQuadric C ∧
      IsStrictLocalMaxOn F (pseudoQuadric C) u) ∧ ∀ u, (u ∈ pseudoQuadric C ∧
      IsLocalMaxOn F (pseudoQuadric C) u) ↔ ∃ (i : Fin k) (s : ℝ), (s = 1 ∨ s = -1) ∧
      B⁻¹ *ᵥ u = (s * √(d i)) • Pi.single i 1) ∧
    ((∀ i, Φ (P.map (z · i)) < 0) → (∀ i, d i < 0) ∧ (∀ (i : Fin k) (s : ℝ), (s = 1 ∨ s = -1) →
      ∀ u, B⁻¹ *ᵥ u = (s * √(-d i)) • Pi.single i 1 → u ∈ pseudoQuadric (-C) ∧
      IsStrictLocalMaxOn (fun w ↦ |Fn w|) (pseudoQuadric (-C)) u ∧
      IsStrictLocalMinOn Fn (pseudoQuadric (-C)) u) ∧ ∀ u, (u ∈ pseudoQuadric (-C) ∧
      IsLocalMaxOn (fun w ↦ |Fn w|) (pseudoQuadric (-C)) u) ↔ ∃ (i : Fin k) (s : ℝ),
      (s = 1 ∨ s = -1) ∧ B⁻¹ *ᵥ u = (s * √(-d i)) • Pi.single i 1) := by
  intro Φ C F Fn; have hΦ := hasContrastProperties_evenCumulantFunctional hm_ge
  refine ⟨fun hκ ↦ ?_, fun hκ ↦ ?_⟩
  · have hd (i) := pos_of_mul_pos_left (d_mul_cum_pos hm_ge hz𝓜 hu₀ hd_eq i (hκ i).ne') (hκ i).le
    have hgc := hm.global_convergence_pos hΦ hz𝓜 (fun i ↦
      hasStrictHalfLineThirdDerivSign_evenCumulantFunctional hm_ge (hz𝓜 i) (hκ i).ne') hu₀ hd_eq hd
    exact ⟨hd, fun i s hs u hc ↦ ⟨(hgc.1 i s hs u hc).1, (hgc.1 i s hs u hc).2.2.1⟩, hgc.2⟩
  · have hd (i) := neg_of_mul_pos_left (d_mul_cum_pos hm_ge hz𝓜 hu₀ hd_eq i (hκ i).ne) (hκ i).le
    have hgc := hm.global_convergence_neg hΦ hz𝓜 (fun i ↦
      hasStrictHalfLineThirdDerivSign_evenCumulantFunctional hm_ge (hz𝓜 i) (hκ i).ne) hu₀ hd_eq hd
    exact ⟨hd, fun i s hs u hc ↦ ⟨(hgc.1 i s hs u hc).1, (hgc.1 i s hs u hc).2.2.2,
      (hgc.1 i s hs u hc).2.1⟩, hgc.2⟩
end EvenCumulantModel
/-- Concrete `k = 3` noisy Rademacher ICA witness (`V = 1`, non-diagonal `B`, `κ₄ = -2`). -/
theorem rademacher_three_source_global_convergence_witness :
    let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
      if i = j then 1 else if i = 0 ∧ j = 1 then 1 else 0
    let V : Matrix (Fin 3) (Fin 3) ℝ := 1; let d : Fin 3 → ℝ := fun _ ↦ -24
    let P := noisyICAMeasure (fun _ : Fin 3 ↦ rademacherMeasure) V
    let Φ := evenCumulantFunctional 2; let C := B * diagonal d * Bᵀ
    let F := fun w ↦ |vecContrast Φ P (noisyICAObs B) ((-C)⁻¹ *ᵥ w)|
    IsNoisyICAModel P B noisyICASource noisyICANoise (noisyICAObs B) V ∧ V.PosDef ∧ B 0 1 ≠ 0 ∧
    (∀ i, P.map (noisyICASource · i) ∈ evenCumulantDomain 2) ∧
    (∀ i, evenCumulantFunctional 2 (P.map (noisyICASource · i)) = -2) ∧
    (∀ i, d i = iteratedDeriv 2 (scalarContrast Φ (P.map (noisyICASource · i))) 1) ∧
    (∀ i : Fin 3, √24 • (B *ᵥ Pi.single i 1) ∈ pseudoQuadric (-C) ∧
      IsStrictLocalMaxOn F (pseudoQuadric (-C)) (√24 • (B *ᵥ Pi.single i 1))) ∧
    ∀ u, (u ∈ pseudoQuadric (-C) ∧ IsLocalMaxOn F (pseudoQuadric (-C)) u) ↔
      ∃ (i : Fin 3) (s : ℝ), (s = 1 ∨ s = -1) ∧ B⁻¹ *ᵥ u = (s * √24) • Pi.single i 1 := by
  intro B V d P Φ C F; let rm := rademacherMeasure_mem_evenCumulantDomain 2
  have hB : IsUnit B := (isUnit_iff_isUnit_det B).mpr (by simp [B, Matrix.det_fin_three])
  have hmodel : IsNoisyICAModel P B _ _ _ V := isNoisyICAModel_rademacher hB PosDef.one.posSemidef
  have hz_dom (i) : P.map (noisyICASource · i) ∈ evenCumulantDomain 2 := by
    rw [map_noisyICASource_eval]; exact rm.1
  have hκ_eq (i) : evenCumulantFunctional 2 (P.map (noisyICASource · i)) = -2 := by
    rw [map_noisyICASource_eval]; exact rm.2
  have hd_eq (i) : d i = iteratedDeriv 2 (scalarContrast Φ (P.map (noisyICASource · i))) 1 := by
    rw [map_noisyICASource_eval, sc_rad_four, deriv2_pow_mul 2]; norm_num
  have hcor := (hmodel.evenCumulant_global_convergence (m := 2) (by decide) hz_dom
    (fun _ ↦ one_ne_zero) hd_eq).2 fun i ↦ by rw [hκ_eq i]; norm_num
  refine ⟨hmodel, PosDef.one, by simp [B], hz_dom, hκ_eq, hd_eq, fun i ↦ ?_,
    fun u ↦ by simpa [d] using hcor.2.2 u⟩
  have hc := hcor.2.1 i 1 (Or.inl rfl) (√24 • (B *ᵥ Pi.single i 1))
    (by rw [mulVec_smul, inv_mul_v hB]; simp [d]); exact ⟨hc.1, hc.2.1⟩
end Papers.arxiv_2401_08468
