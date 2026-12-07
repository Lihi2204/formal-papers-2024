module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Deep ReLU networks --
   injectivity capacity upper bounds", arXiv:2412.19677 (v1), https://arxiv.org/abs/2412.19677v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19677.SubspaceInjectivity
public import Papers.arxiv_2412_19677.GaussianCoordinates
public import Papers.arxiv_2412_19677.SaddlePoint

import Mathlib.MeasureTheory.Constructions.Pi
import Papers.arxiv_2412_19677.SaddlePointBridge2Layer
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Single-Layer Gaussian ReLU Network Global Injectivity and Admissibility

Proves constructively under standard Lean axioms that 1-layer Gaussian ReLU networks are typically
globally injective whenever the expansion ratio `α₁` exceeds `6 / (1 + f_{q,2}(1))`, establishing
the existence of injectively admissible single-layer expansion profiles `![α₁]` for arbitrary
thresholds `M`.

## Main declarations

- `one_add_fq2_one_pos`: strict positivity `0 < 1 + fq2 1`.
- `ae_submatrix_mulVec_injective_stdGaussianMatrix`: almost-sure full column rank of every
  `n × n` row submatrix of an `m × n` standard Gaussian matrix.
- `injective_reluVec_mulVec_of_activeSupportCard_ge`: deterministic criterion for global
  injectivity of `x ↦ reluVec (A.mulVec x)` from row-submatrix injectivity and active-support
  cardinality `≥ n` on the unit sphere.
- `fRp1Ball`, `fRd1Ball`: ball-regularized 1-layer primal and dual minimax objectives.
- `tendsto_measureReal_forall_activeSupportCard_ge`: high-probability unit-sphere active-support
  lower bound via continuum Gordon comparison and `1 + fq2 1 > 0`.
- `tendsto_isInjective_oneLayer`: typical global injectivity of 1-layer Gaussian ReLU networks for
  `6 / (1 + fq2 1) < α₁`.
- `exists_isInjectivelyAdmissible_singleton_ge`: genuine non-vacuity of `IsInjectivelyAdmissible`
  at depth `1` above any bound `M`.

## Source correspondence

- Single-layer admissibility prerequisite for Theorem 1 (`thm:thm1`), Theorem 2 (`thm:3laythm1`),
  Theorem 3 (`thm:thm2`), and Section 2 (`(eq:ex1a3)`–`(eq:ex1a4a0a4)`) in Mihailo Stojnic,
  *"Deep ReLU networks -- injectivity capacity upper bounds"*, `arXiv:2412.19677v1`.
-/

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2412_19677

/-! ### Part 1: Strict Positivity of `1 + fq2 1` and Deterministic/A.E. Injectivity -/

public section

/-- Strict positivity `0 < 1 + fq2 1` via the Gaussian expectation representation
`1 + fq2 1 = ∫ g, (1 + g ^ 2 + fq2Bar g 1) ∂N(0, 1)`. -/
theorem one_add_fq2_one_pos : 0 < 1 + fq2 1 := by
  have hint_c : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (gaussianReal 0 1) := integrable_const 1
  have hint_f := integrable_sq_add_fq2Bar zero_le_one
  have hint_sum : Integrable (fun g : ℝ ↦ 1 + (g ^ 2 + fq2Bar g 1)) (gaussianReal 0 1) :=
    hint_c.add hint_f
  have heq : 1 + fq2 1 = ∫ g : ℝ, (1 + (g ^ 2 + fq2Bar g 1)) ∂(gaussianReal 0 1) := by
    rw [integral_add hint_c hint_f, integral_const, probReal_univ, one_smul,
      integral_sq_add_fq2Bar_gaussianReal zero_le_one]
  have hnn : ∀ g : ℝ, 0 ≤ 1 + (g ^ 2 + fq2Bar g 1) := fun g ↦ by
    rcases le_or_gt g 0 with hg | hg
    · rw [fq2Bar_of_nonpos hg 1]; linarith
    · rcases le_or_gt g √(2 * 1) with hle | hgt
      · rw [fq2Bar_of_pos_of_le hg hle]; nlinarith [sq_nonneg g]
      · rw [fq2Bar_of_gt hg hgt]; nlinarith [sq_nonneg g]
  have hind_le : ∀ g : ℝ,
      (Set.Ioi √2).indicator (fun _ ↦ (2 : ℝ)) g ≤ 1 + (g ^ 2 + fq2Bar g 1) := fun g ↦ by
    by_cases hg : √2 < g
    · have hg_pos : 0 < g := lt_of_le_of_lt (Real.sqrt_nonneg _) hg
      have hg_gt : √(2 * 1) < g := by simpa only [mul_one] using hg
      rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hg), fq2Bar_of_gt hg_pos hg_gt]; linarith
    · rw [Set.indicator_of_notMem (mt Set.mem_Ioi.mp hg)]; exact hnn g
  have hval : ∫ g : ℝ, (Set.Ioi √2).indicator (fun _ ↦ (2 : ℝ)) g ∂(gaussianReal 0 1) =
      2 * (gaussianReal 0 1).real (Set.Ioi √2) := by
    rw [integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_comm]
  have hpos : 0 < (gaussianReal 0 1).real (Set.Ioi √2) := by
    rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero √2]
    exact TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _
  have hmono := integral_mono ((integrable_const (2 : ℝ)).indicator measurableSet_Ioi)
    hint_sum hind_le
  rw [hval, ← heq] at hmono
  linarith

/-- Almost every `m × n` standard Gaussian matrix has full column rank on every `n`-element row
subset `S`. -/
theorem ae_submatrix_mulVec_injective_stdGaussianMatrix (m n : ℕ) :
    ∀ᵐ A ∂stdGaussianMatrix m n, ∀ S : Finset (Fin m), S.card = n →
      Function.Injective (fun x : Fin n → ℝ ↦ fun i : S ↦ (A.mulVec x) i.val) := by
  rw [ae_all_iff]
  intro S
  by_cases hS : S.card = n
  · let e : Fin n ↪ Fin m := (S.orderEmbOfFin hS).toEmbedding
    have htop : Module.finrank ℝ (⊤ : Submodule ℝ (Fin n → ℝ)) ≤ n := by simp
    have hinj : ∀ᵐ B ∂stdGaussianMatrix n n,
        Set.InjOn B.mulVec ((⊤ : Submodule ℝ (Fin n → ℝ)) : Set (Fin n → ℝ)) := by
      simpa [scaledGaussianMatrix_one] using
        ae_injOn_mulVec_of_finrank_le (⊤ : Submodule ℝ (Fin n → ℝ)) htop (one_ne_zero : (1 : ℝ) ≠ 0)
    have hpull :=
      (measurePreserving_rowSelect_stdGaussianMatrix e n).quasiMeasurePreserving.ae hinj
    filter_upwards [hpull] with A hA _ x₁ x₂ heq
    refine hA Submodule.mem_top Submodule.mem_top ?_
    rw [transpose_mul_rowSelectMatrix_mulVec, transpose_mul_rowSelectMatrix_mulVec]
    ext j
    exact congrFun heq ⟨e j, S.orderEmbOfFin_mem hS j⟩
  · exact ae_of_all _ fun _ h ↦ absurd h hS

/-- Deterministic global injectivity of `x ↦ reluVec (A.mulVec x)` when `1 ≤ n`, every
`n`-element row submatrix of `A` is injective, and every unit vector activates at least `n`
coordinates of `A.mulVec x`. -/
theorem injective_reluVec_mulVec_of_activeSupportCard_ge {m n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ)
    (hfull : ∀ S : Finset (Fin m), S.card = n →
      Function.Injective (fun x : Fin n → ℝ ↦ fun i : S ↦ (A.mulVec x) i.val))
    (hsup : ∀ x : Fin n → ℝ, euclNorm x = 1 → n ≤ activeSupportCard (A.mulVec x)) :
    Function.Injective (fun x ↦ reluVec (A.mulVec x)) := by
  intro x₁ x₂ heq
  by_cases hx₁ : x₁ = 0
  · subst hx₁
    have hrelu2 : reluVec (A.mulVec x₂) = 0 := by
      have h0 : reluVec (A.mulVec (0 : Fin n → ℝ)) = 0 := by
        ext i; simp [reluVec_apply, relu_zero]
      exact heq.symm.trans h0
    by_contra hx₂
    have hnx : 0 < euclNorm x₂ :=
      lt_of_le_of_ne (euclNorm_nonneg x₂) fun h ↦ hx₂ ((euclNorm_eq_zero_iff x₂).mp h.symm).symm
    let u : Fin n → ℝ := (euclNorm x₂)⁻¹ • x₂
    have hu : euclNorm u = 1 := by
      rw [euclNorm_smul, abs_of_pos (inv_pos.mpr hnx), inv_mul_cancel₀ hnx.ne']
    have hcard := hsup u hu
    rw [Matrix.mulVec_smul, activeSupportCard_smul_of_pos (inv_pos.mpr hnx),
      ← activeSupportCard_reluVec, hrelu2] at hcard
    have hzero : activeSupportCard (0 : Fin m → ℝ) = 0 := by simp [activeSupportCard_def]
    omega
  · have hnx : 0 < euclNorm x₁ :=
      lt_of_le_of_ne (euclNorm_nonneg x₁) (Ne.symm (mt (euclNorm_eq_zero_iff x₁).mp hx₁))
    let u : Fin n → ℝ := (euclNorm x₁)⁻¹ • x₁
    have hu : euclNorm u = 1 := by
      rw [euclNorm_smul, abs_of_pos (inv_pos.mpr hnx), inv_mul_cancel₀ hnx.ne']
    have hcard : n ≤ activeSupportCard (A.mulVec x₁) := by
      have h1 := hsup u hu
      rwa [Matrix.mulVec_smul, activeSupportCard_smul_of_pos (inv_pos.mpr hnx)] at h1
    rw [activeSupportCard_def] at hcard
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hcard
    refine hfull S hS_card ?_
    ext ⟨i, hiS⟩
    have hi_pos : 0 < A.mulVec x₁ i := (Finset.mem_filter.mp (hS_sub hiS)).2
    have h1 : relu (A.mulVec x₁ i) = A.mulVec x₁ i := relu_of_nonneg hi_pos.le
    have h2 : relu (A.mulVec x₂ i) = A.mulVec x₁ i := by
      have hci : reluVec (A.mulVec x₂) i = reluVec (A.mulVec x₁) i := congrFun heq.symm i
      rwa [reluVec_apply, reluVec_apply, h1] at hci
    by_cases hv₂ : 0 ≤ A.mulVec x₂ i
    · rw [relu_of_nonneg hv₂] at h2; exact h2.symm
    · rw [relu_of_nonpos (le_of_not_ge hv₂)] at h2; linarith

end

/-! ### Part 2: 1-Layer Primal/Dual Minimax Programs, Gordon Comparison, and Concentration -/

public section

/-- Ball-regularized 1-layer primal minimax value `f_{rp}^{ball}(A)`. -/
noncomputable def fRp1Ball (R : ℝ) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  (√(n : ℝ))⁻¹ *
    sInf {v : ℝ | ∃ (x : Fin n → ℝ) (t : Fin m → ℝ),
      euclNorm x = 1 ∧ euclNorm t ≤ R * √(n : ℝ) ∧ activeSupportCard t < n ∧
      v = sSup {w : ℝ | ∃ y : Fin m → ℝ, euclNorm y = 1 ∧
        w = ∑ i : Fin m, y i * (A.mulVec x i - t i)}}

/-- Definitional unfolding of `fRp1Ball`. -/
theorem fRp1Ball_def (R : ℝ) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    fRp1Ball R A = (√(n : ℝ))⁻¹ *
      sInf {v : ℝ | ∃ (x : Fin n → ℝ) (t : Fin m → ℝ),
        euclNorm x = 1 ∧ euclNorm t ≤ R * √(n : ℝ) ∧ activeSupportCard t < n ∧
        v = sSup {w : ℝ | ∃ y : Fin m → ℝ, euclNorm y = 1 ∧
          w = ∑ i : Fin m, y i * (A.mulVec x i - t i)}} := by
  unfold fRp1Ball; rfl

/-- Ball-regularized 1-layer random dual minimax value `f_{rd}^{ball}(g, h)`. -/
noncomputable def fRd1Ball (R : ℝ) {m n : ℕ} (G : (Fin m → ℝ) × (Fin n → ℝ)) : ℝ :=
  (√(n : ℝ))⁻¹ *
    sInf {v : ℝ | ∃ (x : Fin n → ℝ) (t : Fin m → ℝ),
      euclNorm x = 1 ∧ euclNorm t ≤ R * √(n : ℝ) ∧ activeSupportCard t < n ∧
      v = sSup {w : ℝ | ∃ y : Fin m → ℝ, euclNorm y = 1 ∧
        w = (∑ i : Fin m, y i * (G.1 i - t i)) + ∑ a : Fin n, x a * G.2 a}}

/-- Definitional unfolding of `fRd1Ball`. -/
theorem fRd1Ball_def (R : ℝ) {m n : ℕ} (G : (Fin m → ℝ) × (Fin n → ℝ)) :
    fRd1Ball R G = (√(n : ℝ))⁻¹ *
      sInf {v : ℝ | ∃ (x : Fin n → ℝ) (t : Fin m → ℝ),
        euclNorm x = 1 ∧ euclNorm t ≤ R * √(n : ℝ) ∧ activeSupportCard t < n ∧
        v = sSup {w : ℝ | ∃ y : Fin m → ℝ, euclNorm y = 1 ∧
          w = (∑ i : Fin m, y i * (G.1 i - t i)) + ∑ a : Fin n, x a * G.2 a}} := by
  unfold fRd1Ball; rfl

end

private def outerSet1 (R : ℝ) (n m : ℕ) : Set ((Fin n → ℝ) × (Fin m → ℝ)) :=
  {p | euclNorm p.1 = 1 ∧ euclNorm p.2 ≤ R * √(n : ℝ) ∧ activeSupportCard p.2 < n}

private def innerSet1 (m : ℕ) : Set (Fin m → ℝ) :=
  {y | euclNorm y = 1}

private lemma outer1_compact_nonempty {R : ℝ} (hR : 0 ≤ R) (n m : ℕ) [NeZero n] [NeZero m] :
    CompactSpace ↥(outerSet1 R n m) ∧ Nonempty ↥(outerSet1 R n m) ∧
      CompactSpace ↥(innerSet1 m) ∧ Nonempty ↥(innerSet1 m) := by
  have hclosed_act : IsClosed {t : Fin m → ℝ | activeSupportCard t < n} := by
    have heq : {t : Fin m → ℝ | activeSupportCard t < n} =
        {t : Fin m → ℝ | fInj .weak n t < 0} := by
      ext t; simp
    rw [heq]; exact isClosed_setOf_fInj_lt_zero .weak n m
  have hcomp_out : IsCompact (outerSet1 R n m) := by
    refine ((isCompact_euclNorm_eq n 1).prod (isCompact_euclNorm_le m _)).of_isClosed_subset
      ?_ fun p hp ↦ ⟨hp.1, hp.2.1⟩
    rw [show outerSet1 R n m =
        ({x | euclNorm x = 1} ×ˢ {t | euclNorm t ≤ R * √(n : ℝ)}) ∩
          {p : (Fin n → ℝ) × (Fin m → ℝ) | activeSupportCard p.2 < n} by
      ext p; simp [outerSet1, and_assoc]]
    exact ((isCompact_euclNorm_eq n 1).isClosed.prod
      (isCompact_euclNorm_le m _).isClosed).inter (hclosed_act.preimage continuous_snd)
  have hne_out : (outerSet1 R n m).Nonempty :=
    ⟨((1 : ℝ) • Pi.single 0 1, 0), euclNorm_single_eq zero_le_one,
      by rw [euclNorm_zero]; positivity, by simp [activeSupportCard_def, NeZero.pos n]⟩
  exact ⟨isCompact_iff_compactSpace.mp hcomp_out, hne_out.to_subtype,
    isCompact_iff_compactSpace.mp (isCompact_euclNorm_eq m 1),
    ⟨(1 : ℝ) • Pi.single 0 1, euclNorm_single_eq zero_le_one⟩⟩

private lemma sSup_inner_add_const {m : ℕ} [NeZero m] (v : Fin m → ℝ) (c : ℝ) :
    sSup {w : ℝ | ∃ y : Fin m → ℝ, euclNorm y = 1 ∧ w = (∑ i : Fin m, y i * v i) + c} =
      euclNorm v + c := by
  let S₀ : Set ℝ := {w : ℝ | ∃ y : Fin m → ℝ, euclNorm y = 1 ∧ w = ∑ i : Fin m, y i * v i}
  let S : Set ℝ :=
    {w : ℝ | ∃ y : Fin m → ℝ, euclNorm y = 1 ∧ w = (∑ i : Fin m, y i * v i) + c}
  let y₀ : Fin m → ℝ := (1 : ℝ) • Pi.single 0 1
  have hy₀ : euclNorm y₀ = 1 := euclNorm_single_eq zero_le_one
  have hSne : S.Nonempty := ⟨_, y₀, hy₀, rfl⟩
  have hSbdd : BddAbove S := ⟨euclNorm v + c, fun _ hw ↦ by
    rcases hw with ⟨y, hy, rfl⟩
    have h := (le_abs_self _).trans (abs_sum_mul_le_euclNorm y v)
    rw [hy, one_mul] at h; linarith⟩
  have hs0 : sSup S₀ = euclNorm v := by
    simpa [S₀] using sSup_inner_eq_mul_euclNorm zero_le_one v
  refine le_antisymm (csSup_le hSne fun _ hw ↦ ?_) ?_
  · rcases hw with ⟨y, hy, rfl⟩
    have h := (le_abs_self _).trans (abs_sum_mul_le_euclNorm y v)
    rw [hy, one_mul] at h; linarith
  · have hle : sSup S₀ ≤ sSup S - c := csSup_le ⟨_, y₀, hy₀, rfl⟩ fun _ hw ↦ by
      rcases hw with ⟨y, hy, rfl⟩
      exact le_sub_iff_add_le.mpr (le_csSup hSbdd ⟨y, hy, rfl⟩)
    linarith

private lemma fRp1Ball_eq_sInf_norm (R : ℝ) {m n : ℕ} [NeZero m]
    (A : Matrix (Fin m) (Fin n) ℝ) :
    fRp1Ball R A = (√(n : ℝ))⁻¹ *
      sInf {v : ℝ | ∃ (x : Fin n → ℝ) (t : Fin m → ℝ),
        euclNorm x = 1 ∧ euclNorm t ≤ R * √(n : ℝ) ∧ activeSupportCard t < n ∧
        v = euclNorm (A.mulVec x - t)} := by
  rw [fRp1Ball_def]; congr 2; ext v
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun x ↦ exists_congr fun t ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hs := sSup_inner_eq_mul_euclNorm zero_le_one (A.mulVec x - t)
  rw [one_mul] at hs
  simpa [Pi.sub_apply] using Eq.congr_right hs

private lemma fRd1Ball_eq_sInf_norm (R : ℝ) {m n : ℕ} [NeZero m]
    (G : (Fin m → ℝ) × (Fin n → ℝ)) :
    fRd1Ball R G = (√(n : ℝ))⁻¹ *
      sInf {v : ℝ | ∃ (x : Fin n → ℝ) (t : Fin m → ℝ),
        euclNorm x = 1 ∧ euclNorm t ≤ R * √(n : ℝ) ∧ activeSupportCard t < n ∧
        v = euclNorm (G.1 - t) + ∑ a : Fin n, x a * G.2 a} := by
  rw [fRd1Ball_def]; congr 2; ext v
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun x ↦ exists_congr fun t ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  simpa [Pi.sub_apply] using
    Eq.congr_right (sSup_inner_add_const (G.1 - t) (∑ a : Fin n, x a * G.2 a))

private def flatMatrixEquiv (m n : ℕ) :
    (Fin m × Fin n → ℝ) ≃ᵐ Matrix (Fin m) (Fin n) ℝ where
  toFun g := Matrix.of fun i j ↦ g (i, j)
  invFun M p := M p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by
    change Measurable fun g : Fin m × Fin n → ℝ ↦ fun i j ↦ g (i, j)
    rw [measurable_pi_iff]; intro i; rw [measurable_pi_iff]; intro j
    exact measurable_pi_apply (i, j)
  measurable_invFun := by
    rw [measurable_pi_iff]; intro p
    exact (measurable_pi_apply p.2 : Measurable fun v : Fin n → ℝ ↦ v p.2).comp
      (measurable_pi_apply p.1 : Measurable fun M : Fin m → Fin n → ℝ ↦ M p.1)

private lemma fRp1Ball_flat_eq (R : ℝ) {m n : ℕ} (g : Fin m × Fin n → ℝ) :
    fRp1Ball R (flatMatrixEquiv m n g) = (√(n : ℝ))⁻¹ *
      ⨅ p : ↥(outerSet1 R n m), ⨆ y : ↥(innerSet1 m),
        ((∑ a : Fin m × Fin n, layer1PrimalCoeff p.1.1 y.1 a * g a) +
          (-∑ i : Fin m, y.1 i * p.1.2 i)) := by
  have hs : sInf {v : ℝ | ∃ (x : Fin n → ℝ) (t : Fin m → ℝ),
      euclNorm x = 1 ∧ euclNorm t ≤ R * √(n : ℝ) ∧ activeSupportCard t < n ∧
      v = sSup {w : ℝ | ∃ y : Fin m → ℝ, euclNorm y = 1 ∧
        w = ∑ i : Fin m, y i * ((flatMatrixEquiv m n g).mulVec x i - t i)}} =
      ⨅ p : ↥(outerSet1 R n m), ⨆ y : ↥(innerSet1 m),
        ∑ i : Fin m, y.1 i * ((flatMatrixEquiv m n g).mulVec p.1.1 i - p.1.2 i) := by
    refine Eq.trans ?_ (sInf_sSup_subtype_eq (outerSet1 R n m) (innerSet1 m)
      (fun p y ↦ ∑ i : Fin m, y i * ((flatMatrixEquiv m n g).mulVec p.1 i - p.2 i)))
    congr 1; ext v; simp only [Set.mem_ofPred_eq, Prod.exists, outerSet1, innerSet1, and_assoc]
  rw [fRp1Ball_def, hs]; congr 1
  refine iInf_congr fun p ↦ iSup_congr fun y ↦ ?_
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [matrix_inner_eq_sum_prod]
  have hmat : ∀ i a, flatMatrixEquiv m n g i a = g (i, a) := fun _ _ ↦ rfl
  simp_rw [hmat, layer1PrimalCoeff_apply]; ring

private lemma fRd1Ball_sumPiEquiv_eq (R : ℝ) {m n : ℕ} (h : Fin m ⊕ Fin n → ℝ) :
    fRd1Ball R (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n ↦ ℝ) h) =
      (√(n : ℝ))⁻¹ * ⨅ p : ↥(outerSet1 R n m), ⨆ y : ↥(innerSet1 m),
        ((∑ b : Fin m ⊕ Fin n, layer1DualCoeff p.1.1 y.1 b * h b) +
          (-∑ i : Fin m, y.1 i * p.1.2 i)) := by
  have hs : sInf {v : ℝ | ∃ (x : Fin n → ℝ) (t : Fin m → ℝ),
      euclNorm x = 1 ∧ euclNorm t ≤ R * √(n : ℝ) ∧ activeSupportCard t < n ∧
      v = sSup {w : ℝ | ∃ y : Fin m → ℝ, euclNorm y = 1 ∧
        w = (∑ i : Fin m, y i *
            ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n ↦ ℝ) h).1 i - t i)) +
          ∑ a : Fin n,
            x a * (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n ↦ ℝ) h).2 a}} =
      ⨅ p : ↥(outerSet1 R n m), ⨆ y : ↥(innerSet1 m),
        (∑ i : Fin m, y.1 i * (h (.inl i) - p.1.2 i)) + ∑ a : Fin n, p.1.1 a * h (.inr a) := by
    refine Eq.trans ?_ (sInf_sSup_subtype_eq (outerSet1 R n m) (innerSet1 m)
      (fun p y ↦ (∑ i : Fin m, y i * (h (.inl i) - p.2 i)) + ∑ a : Fin n, p.1 a * h (.inr a)))
    congr 1; ext v
    simp only [Set.mem_ofPred_eq, Prod.exists, outerSet1, innerSet1, and_assoc,
      MeasurableEquiv.coe_sumPiEquivProdPi, Equiv.sumPiEquivProdPi_apply]
  rw [fRd1Ball_def, hs]; congr 1
  refine iInf_congr fun p ↦ iSup_congr fun y ↦ ?_
  rw [Fintype.sum_sum_type]; simp_rw [mul_sub, Finset.sum_sub_distrib]
  simp only [layer1DualCoeff_def, Sum.elim_inl, Sum.elim_inr]; ring

private lemma gordon_hypotheses_1layer (R : ℝ) (n m : ℕ) :
    let X := ↥(outerSet1 R n m)
    let Y := ↥(innerSet1 m)
    let A : X → Y → Fin m × Fin n → ℝ := fun p y ↦ layer1PrimalCoeff p.1.1 y.1
    let B : X → Y → Fin m ⊕ Fin n → ℝ := fun p y ↦ layer1DualCoeff p.1.1 y.1
    let d : X → Y → ℝ := fun p y ↦ -∑ i : Fin m, y.1 i * p.1.2 i
    (∀ a, Continuous (Function.uncurry fun p y ↦ A p y a)) ∧
      (∀ b, Continuous (Function.uncurry fun p y ↦ B p y b)) ∧
      Continuous (Function.uncurry d) ∧
      (∀ p : X, ∀ y : Y, ∑ a, A p y a ^ 2 ≤ ∑ b, B p y b ^ 2) ∧
      (∀ p p' : X, ∀ y y' : Y, ∑ a, (A p y a - A p' y' a) ^ 2 ≤ ∑ b, (B p y b - B p' y' b) ^ 2) ∧
      (∀ p : X, ∀ y y' : Y, ∑ b, (B p y b - B p y' b) ^ 2 ≤ ∑ a, (A p y a - A p y' a) ^ 2) := by
  intro X Y A B d
  have hp1 : Continuous (fun py : X × Y ↦ py.1.1.1) :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
  have hp2 : Continuous (fun py : X × Y ↦ py.1.1.2) :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_fst)
  have hq : Continuous (fun py : X × Y ↦ py.2.1) := continuous_subtype_val.comp continuous_snd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i, a⟩; simp only [A, Function.uncurry_def, layer1PrimalCoeff_apply]
    exact ((continuous_apply i).comp hq).mul ((continuous_apply a).comp hp1)
  · rintro (i | a)
    · simp only [B, Function.uncurry_def, layer1DualCoeff_def, Sum.elim_inl]
      exact (continuous_apply i).comp hq
    · simp only [B, Function.uncurry_def, layer1DualCoeff_def, Sum.elim_inr]
      exact (continuous_apply a).comp hp1
  · exact (continuous_finsetSum _ fun i _ ↦
      ((continuous_apply i).comp hq).mul ((continuous_apply i).comp hp2)).neg
  · intro p y; rw [layer1_primal_var_eq p.2.1 y.2, layer1_dual_var_eq p.2.1 y.2]; norm_num
  · intro p p' y y'; linarith [layer1_increment_sub_nonneg p.2.1 p'.2.1 y.2 y'.2]
  · intro p y y'; linarith [layer1_increment_sub_eq_zero_of_eq p.2.1 y.2 y'.2]

private lemma lipschitzWith_fRd1Ball {R : ℝ} (hR : 0 ≤ R) (m n : ℕ) [NeZero m] [NeZero n] :
    LipschitzWith (⟨√2 / √(n : ℝ), by positivity⟩ : ℝ≥0)
      (fun u : EuclideanSpace ℝ (Fin m ⊕ Fin n) ↦
        fRd1Ball R (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n ↦ ℝ) u.ofLp)) := by
  obtain ⟨_, _, _, _⟩ := outer1_compact_nonempty hR n m
  obtain ⟨_, _, hdc, _, _, _⟩ := gordon_hypotheses_1layer R n m
  have hbnd : ∀ (p : ↥(outerSet1 R n m)) (y : ↥(innerSet1 m)),
      ∑ b : Fin m ⊕ Fin n, layer1DualCoeff p.1.1 y.1 b ^ 2 ≤ 2 := fun p y ↦ by
    rw [layer1_dual_var_eq p.2.1 y.2]
  have hlip := lipschitzWith_iInf_iSup_linear
    (fun (p : ↥(outerSet1 R n m)) (y : ↥(innerSet1 m)) ↦ layer1DualCoeff p.1.1 y.1)
    (fun p y ↦ -∑ i : Fin m, y.1 i * p.1.2 i)
    hdc (inv_nonneg.mpr (Real.sqrt_nonneg n)) (by positivity) hbnd
  have hconst : (⟨(√(n : ℝ))⁻¹ * √2, by positivity⟩ : ℝ≥0) =
      ⟨√2 / √(n : ℝ), by positivity⟩ := by ext; simp [div_eq_inv_mul]
  have hfn : (fun u : EuclideanSpace ℝ (Fin m ⊕ Fin n) ↦
      fRd1Ball R (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n ↦ ℝ) u.ofLp)) =
      fun u ↦ (√(n : ℝ))⁻¹ *
        ⨅ p : ↥(outerSet1 R n m), ⨆ y : ↥(innerSet1 m),
          ((∑ b : Fin m ⊕ Fin n, layer1DualCoeff p.1.1 y.1 b * u.ofLp b) +
            (-∑ i : Fin m, y.1 i * p.1.2 i)) :=
    funext fun u ↦ fRd1Ball_sumPiEquiv_eq R u.ofLp
  rw [hfn, ← hconst]; exact hlip

private lemma measurable_fRp1Ball {R : ℝ} (hR : 0 ≤ R) (m n : ℕ) [NeZero m] [NeZero n] :
    Measurable (fun A : Matrix (Fin m) (Fin n) ℝ ↦ fRp1Ball R A) := by
  obtain ⟨_, _, _, _⟩ := outer1_compact_nonempty hR n m
  obtain ⟨_, _, hdc, _, _, _⟩ := gordon_hypotheses_1layer R n m
  refine measurable_of_flat_equiv (flatMatrixEquiv m n) ?_
  have hbnd : ∀ (p : ↥(outerSet1 R n m)) (y : ↥(innerSet1 m)),
      ∑ a : Fin m × Fin n, layer1PrimalCoeff p.1.1 y.1 a ^ 2 ≤ 1 := fun p y ↦ by
    rw [layer1_primal_var_eq p.2.1 y.2]
  have hc := continuous_scaled_iInf_iSup_flat
    (fun (p : ↥(outerSet1 R n m)) (y : ↥(innerSet1 m)) ↦ layer1PrimalCoeff p.1.1 y.1)
    (fun p y ↦ -∑ i : Fin m, y.1 i * p.1.2 i)
    hdc (inv_nonneg.mpr (Real.sqrt_nonneg n)) zero_le_one hbnd
  have hfn : ((fun A : Matrix (Fin m) (Fin n) ℝ ↦ fRp1Ball R A) ∘ ⇑(flatMatrixEquiv m n)) =
      fun g : Fin m × Fin n → ℝ ↦ (√(n : ℝ))⁻¹ *
        ⨅ p : ↥(outerSet1 R n m), ⨆ y : ↥(innerSet1 m),
          ((∑ a : Fin m × Fin n, layer1PrimalCoeff p.1.1 y.1 a * g a) +
            (-∑ i : Fin m, y.1 i * p.1.2 i)) :=
    funext fun g ↦ fRp1Ball_flat_eq R g
  rw [hfn]; exact hc

private lemma measureReal_fRp1Ball_le_sub_le {R : ℝ} (hR : 0 ≤ R) (m n : ℕ)
    [NeZero m] [NeZero n] (lam : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (stdGaussianMatrix m n).real {A | fRp1Ball R A ≤ lam - ε} ≤
      ε⁻¹ * ∫ G, max 0 (lam - fRd1Ball R G)
        ∂((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)) := by
  obtain ⟨_, _, _, _⟩ := outer1_compact_nonempty hR n m
  obtain ⟨hAc, hBc, hdc, hdiag, hcross, hrow⟩ := gordon_hypotheses_1layer R n m
  have hn_pos : 0 < (√(n : ℝ))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast NeZero.pos n))
  have hmpP : MeasurePreserving (⇑(flatMatrixEquiv m n))
      (Measure.pi fun _ : Fin m × Fin n ↦ gaussianReal 0 1) (stdGaussianMatrix m n) :=
    measurePreserving_of_pi_stdGaussianMatrix m n
  have hmpD : MeasurePreserving
      (⇑(MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n ↦ ℝ)))
      (Measure.pi fun _ : Fin m ⊕ Fin n ↦ gaussianReal 0 1)
      ((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)) :=
    MeasureTheory.measurePreserving_sumPiEquivProdPi fun _ ↦ gaussianReal 0 1
  exact measureReal_scaled_le_sub_le_of_gordon
    (flatMatrixEquiv m n) (MeasurableEquiv.sumPiEquivProdPi _) hmpP hmpD
    _ _ _ hn_pos _ _ (fRp1Ball_flat_eq R) (fRd1Ball_sumPiEquiv_eq R)
    (measurable_fRp1Ball hR m n) lam hε hAc hBc hdc hdiag hcross hrow

private lemma dual1_box_lower {R : ℝ} (hR : 0 ≤ R) {m₁ n : ℕ} [NeZero m₁] [NeZero n]
    {b εh : ℝ} (hb4 : 4 < b) (hεh : εh = (√b - 2) / 2)
    (G : (Fin m₁ → ℝ) × (Fin n → ℝ))
    (h_h : euclNorm G.2 ≤ (1 + εh) * √(n : ℝ))
    (h_fq2 : b ≤ (m₁ : ℝ) / (n : ℝ) *
      ((∑ j : Fin m₁, (G.1 j ^ 2 + fq2Bar (G.1 j) 1)) / (m₁ : ℝ) + 1) - 2) :
    1 ≤ fRd1Ball R G := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hm₁_pos : (0 : ℝ) < m₁ := Nat.cast_pos.mpr (NeZero.pos m₁)
  have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsb : 2 < √b := by rw [Real.lt_sqrt (by norm_num)]; linarith
  have hsb_mul : 1 ≤ √b - (1 + εh) := by rw [hεh]; linarith
  rw [fRd1Ball_eq_sInf_norm]
  let S : Set ℝ := {v : ℝ | ∃ (x : Fin n → ℝ) (t : Fin m₁ → ℝ),
    euclNorm x = 1 ∧ euclNorm t ≤ R * √(n : ℝ) ∧ activeSupportCard t < n ∧
    v = euclNorm (G.1 - t) + ∑ a : Fin n, x a * G.2 a}
  have hSne : S.Nonempty := ⟨_, (1 : ℝ) • Pi.single 0 1, 0,
    euclNorm_single_eq zero_le_one, by rw [euclNorm_zero]; positivity,
    by simp [activeSupportCard_def, NeZero.pos n], rfl⟩
  have hS_ge : √(n : ℝ) ≤ sInf S := by
    refine le_csInf hSne ?_
    rintro v ⟨x, t, hx, _, hcard, rfl⟩
    have hcs : -euclNorm G.2 ≤ ∑ a : Fin n, x a * G.2 a := by
      have h1 := neg_le_of_abs_le (abs_sum_mul_le_euclNorm x G.2)
      rwa [hx, one_mul] at h1
    have hsum_fq2 : ∑ j : Fin m₁, (G.1 j ^ 2 + fq2Bar (G.1 j) 1) ≤
        (∑ j : Fin m₁, (G.1 j - t j) ^ 2) + ∑ j : Fin m₁, posSignInd (t j) := by
      calc ∑ j : Fin m₁, (G.1 j ^ 2 + fq2Bar (G.1 j) 1)
          ≤ ∑ j : Fin m₁, ((G.1 j - t j) ^ 2 + 1 * posSignInd (t j)) :=
            Finset.sum_le_sum fun j _ ↦
              add_fq2Bar_le_sq_add_mul_posSignInd (G.1 j) zero_le_one (t j)
        _ = (∑ j : Fin m₁, (G.1 j - t j) ^ 2) + ∑ j : Fin m₁, posSignInd (t j) := by
            rw [Finset.sum_add_distrib]; simp
    have hcard_id := activeSupportCard_eq_half_sum_one_add_posSignInd t one_pos
    have hpos_sum : ∑ j : Fin m₁, posSignInd (t j) ≤ 2 * (n : ℝ) - (m₁ : ℝ) := by
      have hcard_le : (activeSupportCard t : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcard.le
      have hsum1 : ∑ j : Fin m₁, (1 + posSignInd (t j / 1)) =
          (m₁ : ℝ) + ∑ j : Fin m₁, posSignInd (t j) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
        simp [div_one]
      linarith
    have hnorm_sq : (m₁ : ℝ) / (n : ℝ) *
        ((∑ j : Fin m₁, (G.1 j ^ 2 + fq2Bar (G.1 j) 1)) / (m₁ : ℝ) + 1) - 2 ≤
        (euclNorm (G.1 - t) / √(n : ℝ)) ^ 2 := by
      have hlhs : (m₁ : ℝ) / (n : ℝ) *
          ((∑ j : Fin m₁, (G.1 j ^ 2 + fq2Bar (G.1 j) 1)) / (m₁ : ℝ) + 1) - 2 =
          ((∑ j : Fin m₁, (G.1 j ^ 2 + fq2Bar (G.1 j) 1)) + (m₁ : ℝ) - 2 * (n : ℝ)) / (n : ℝ) := by
        field_simp [hn_pos.ne', hm₁_pos.ne']
      have hrhs : (euclNorm (G.1 - t) / √(n : ℝ)) ^ 2 =
          (∑ j : Fin m₁, (G.1 j - t j) ^ 2) / (n : ℝ) := by
        rw [div_pow, euclNorm_sq, Real.sq_sqrt hn_pos.le]; rfl
      rw [hlhs, hrhs]
      exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
    have hu_ge : √b ≤ euclNorm (G.1 - t) / √(n : ℝ) := by
      have hsq : (√b) ^ 2 ≤ (euclNorm (G.1 - t) / √(n : ℝ)) ^ 2 := by
        rw [Real.sq_sqrt (by linarith)]; exact h_fq2.trans hnorm_sq
      exact le_of_pow_le_pow_left₀ two_ne_zero (div_nonneg (euclNorm_nonneg _) hsn_pos.le) hsq
    have hdiff : √b * √(n : ℝ) ≤ euclNorm (G.1 - t) := (le_div_iff₀ hsn_pos).mp hu_ge
    calc √(n : ℝ) = 1 * √(n : ℝ) := (one_mul _).symm
      _ ≤ (√b - (1 + εh)) * √(n : ℝ) := mul_le_mul_of_nonneg_right hsb_mul hsn_pos.le
      _ = √b * √(n : ℝ) - (1 + εh) * √(n : ℝ) := by ring
      _ ≤ euclNorm (G.1 - t) - euclNorm G.2 := by linarith
      _ ≤ euclNorm (G.1 - t) + ∑ a : Fin n, x a * G.2 a := by linarith
  calc 1 = (√(n : ℝ))⁻¹ * √(n : ℝ) := (inv_mul_cancel₀ hsn_pos.ne').symm
    _ ≤ (√(n : ℝ))⁻¹ * sInf S := mul_le_mul_of_nonneg_left hS_ge (inv_nonneg.mpr hsn_pos.le)

private lemma tendsto_measureReal_fRd1Ball_ge_one (α₁ : ℝ) (hα₁ : 6 / (1 + fq2 1) < α₁)
    {m₀ m₁ : ℕ → ℕ} (hm₀ : ∀ n, m₀ n = n)
    (hm₁ : Tendsto (fun n ↦ (m₁ n : ℝ) / (n : ℝ)) atTop (nhds α₁)) :
    let R := √α₁ + 2
    Tendsto (fun n ↦ ((Measure.pi fun _ : Fin (m₁ n) ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin (m₀ n) ↦ gaussianReal 0 1)).real
        {G | 1 ≤ fRd1Ball R G})
      atTop (nhds 1) := by
  intro R
  have h1fq2 : 0 < 1 + fq2 1 := one_add_fq2_one_pos
  have hα₁_pos : 0 < α₁ := lt_trans (div_pos (by norm_num) h1fq2) hα₁
  let c₂ : ℝ := α₁ * (1 + fq2 1) - 2
  have hc₂ : 4 < c₂ := by
    have hmul : 6 < α₁ * (1 + fq2 1) := (div_lt_iff₀ h1fq2).mp hα₁
    dsimp [c₂]; linarith
  let b : ℝ := (4 + c₂) / 2
  have hb4 : 4 < b := by dsimp [b]; linarith
  have hsb : 2 < √b := by rw [Real.lt_sqrt (by norm_num)]; linarith
  let εh : ℝ := (√b - 2) / 2
  have hεh : 0 < εh := by dsimp [εh]; linarith
  let tol : ℝ := (c₂ - b) / (2 * (α₁ + 1))
  have htol : 0 < tol := div_pos (by dsimp [b]; linarith) (by positivity)
  have hm0_lim : Tendsto (fun n : ℕ ↦ (m₀ n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.congr fun n ↦ (hm₀ n).symm ▸ rfl
  have hm1_lim : Tendsto (fun n : ℕ ↦ (m₁ n : ℝ)) atTop atTop :=
    tendsto_atTop_of_div_tendsto_pos hα₁_pos hm₁
  let μ := fun n ↦ (Measure.pi fun _ : Fin (m₁ n) ↦ gaussianReal 0 1).prod
    (Measure.pi fun _ : Fin (m₀ n) ↦ gaussianReal 0 1)
  let E_h : ∀ n, Set ((Fin (m₁ n) → ℝ) × (Fin (m₀ n) → ℝ)) := fun n ↦
    {G | |(∑ a : Fin (m₀ n), G.2 a ^ 2) / (m₀ n : ℝ) - 1| < εh}
  let E_fq2 : ∀ n, Set ((Fin (m₁ n) → ℝ) × (Fin (m₀ n) → ℝ)) := fun n ↦
    {G | |(∑ j : Fin (m₁ n), (G.1 j ^ 2 + fq2Bar (G.1 j) 1)) / (m₁ n : ℝ) - fq2 1| < tol}
  have hcont_fq2 : ∀ k, Continuous (fun g : Fin k → ℝ ↦ ∑ j, (g j ^ 2 + fq2Bar (g j) 1)) :=
    fun k ↦ continuous_finsetSum _ fun j _ ↦
      ((continuous_apply j).pow 2).add ((continuous_fq2Bar zero_le_one).comp (continuous_apply j))
  have hEh_m : ∀ n, MeasurableSet (E_h n) := fun n ↦
    measurableSet_lt (by fun_prop) measurable_const
  have hEfq2_m : ∀ n, MeasurableSet (E_fq2 n) := fun n ↦
    measurableSet_lt ((((hcont_fq2 (m₁ n)).comp continuous_fst).div_const _).sub
      continuous_const).abs.measurable measurable_const
  have hEh_t : Tendsto (fun n ↦ (μ n).real (E_h n)) atTop (nhds 1) := by
    refine (tendsto_measureReal_pi_sq_div_sub_one_lt hm0_lim hεh).congr fun n ↦ ?_
    have hm_s : MeasurableSet {x : Fin (m₀ n) → ℝ |
        |(∑ a, x a ^ 2) / (m₀ n : ℝ) - 1| < εh} :=
      measurableSet_lt (by fun_prop) measurable_const
    exact ((measurePreserving_snd).measureReal_preimage hm_s.nullMeasurableSet).symm
  have hEfq2_t : Tendsto (fun n ↦ (μ n).real (E_fq2 n)) atTop (nhds 1) := by
    refine (tendsto_measureReal_pi_fq2_lt hm1_lim zero_le_one htol).congr fun n ↦ ?_
    have hm_s : MeasurableSet {g : Fin (m₁ n) → ℝ |
        |(∑ j, (g j ^ 2 + fq2Bar (g j) 1)) / (m₁ n : ℝ) - fq2 1| < tol} :=
      measurableSet_lt (((hcont_fq2 (m₁ n)).div_const _).sub
        continuous_const).abs.measurable measurable_const
    exact ((measurePreserving_fst).measureReal_preimage hm_s.nullMeasurableSet).symm
  have hinter := tendsto_measureReal_inter_one μ E_h E_fq2 hEh_m hEfq2_m hEh_t hEfq2_t
  have hdrift_t : Tendsto (fun n ↦ (m₁ n : ℝ) / (n : ℝ) * (1 + fq2 1) - 2) atTop (nhds c₂) :=
    ((hm₁.mul_const (1 + fq2 1)).sub_const 2).congr fun _ ↦ rfl
  have hdrift_ev : ∀ᶠ n : ℕ in atTop, (b + c₂) / 2 ≤ (m₁ n : ℝ) / (n : ℝ) * (1 + fq2 1) - 2 :=
    (hdrift_t.eventually (lt_mem_nhds (by dsimp [b]; linarith : (b + c₂) / 2 < c₂))).mono
      fun _ h ↦ h.le
  have hm1_le : ∀ᶠ n : ℕ in atTop, (m₁ n : ℝ) / (n : ℝ) ≤ α₁ + 1 :=
    (hm₁.eventually (gt_mem_nhds (by linarith : α₁ < α₁ + 1))).mono fun _ h ↦ h.le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinter tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [Filter.eventually_ge_atTop 1, eventually_pos_of_div_tendsto_pos hα₁_pos hm₁,
    hdrift_ev, hm1_le] with n hn1 hm1p hdrift hm1u
  have : NeZero (m₀ n) := ⟨by rw [hm₀ n]; exact Nat.pos_iff_ne_zero.mp hn1⟩
  have : NeZero (m₁ n) := ⟨hm1p.ne'⟩
  have hR_nn : 0 ≤ R := by dsimp [R]; positivity
  have hm0_pos : (0 : ℝ) < m₀ n := Nat.cast_pos.mpr (NeZero.pos (m₀ n))
  have hm0_cast : (m₀ n : ℝ) = (n : ℝ) := by rw [hm₀ n]
  refine measureReal_mono fun G ⟨hGh, hGfq2⟩ ↦ ?_
  dsimp only [E_h, E_fq2] at hGh hGfq2
  simp only [Set.mem_ofPred_eq] at hGh hGfq2 ⊢
  have h_h_norm : euclNorm G.2 ≤ (1 + εh) * √(m₀ n : ℝ) := by
    have h1 : (∑ a : Fin (m₀ n), G.2 a ^ 2) ≤ (1 + εh) * (m₀ n : ℝ) := by
      have := (abs_lt.mp hGh).2
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hm0_pos] at this; linarith
    have h2 : (1 + εh) * (m₀ n : ℝ) ≤ ((1 + εh) * √(m₀ n : ℝ)) ^ 2 := by
      have h1le : 1 + εh ≤ (1 + εh) ^ 2 := by nlinarith
      rw [mul_pow, Real.sq_sqrt hm0_pos.le]
      exact mul_le_mul_of_nonneg_right h1le hm0_pos.le
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by rw [euclNorm_sq]; linarith)
  have h_fq2_lb : b ≤ (m₁ n : ℝ) / (m₀ n : ℝ) *
      ((∑ j : Fin (m₁ n), (G.1 j ^ 2 + fq2Bar (G.1 j) 1)) / (m₁ n : ℝ) + 1) - 2 := by
    let S := (∑ j : Fin (m₁ n), (G.1 j ^ 2 + fq2Bar (G.1 j) 1)) / (m₁ n : ℝ)
    have hΔ : -tol ≤ S - fq2 1 := (abs_lt.mp hGfq2).1.le
    have hmul : -((α₁ + 1) * tol) ≤ (m₁ n : ℝ) / (n : ℝ) * (S - fq2 1) := by
      have h1 : -tol * ((m₁ n : ℝ) / (n : ℝ)) ≤ (S - fq2 1) * ((m₁ n : ℝ) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hΔ (by positivity)
      have h2 : (m₁ n : ℝ) / (n : ℝ) * tol ≤ (α₁ + 1) * tol :=
        mul_le_mul_of_nonneg_right hm1u htol.le
      linarith
    have htol_eq : (α₁ + 1) * tol = (c₂ - b) / 2 := by
      dsimp [tol]; field_simp [(by positivity : α₁ + 1 ≠ 0)]
    have hid : (m₁ n : ℝ) / (m₀ n : ℝ) * (S + 1) - 2 =
        ((m₁ n : ℝ) / (n : ℝ) * (1 + fq2 1) - 2) + (m₁ n : ℝ) / (n : ℝ) * (S - fq2 1) := by
      rw [hm0_cast]; ring
    linarith
  exact dual1_box_lower hR_nn hb4 rfl G h_h_norm h_fq2_lb

private lemma tendsto_measureReal_good1 (α₁ : ℝ) (hα₁ : 6 / (1 + fq2 1) < α₁)
    {m₀ m₁ : ℕ → ℕ} (hm₀ : ∀ n, m₀ n = n)
    (hm₁ : Tendsto (fun n ↦ (m₁ n : ℝ) / (n : ℝ)) atTop (nhds α₁)) :
    let R := √α₁ + 2
    Tendsto (fun n ↦ (stdGaussianMatrix (m₁ n) (m₀ n)).real
        ({A : Matrix (Fin (m₁ n)) (Fin (m₀ n)) ℝ | 1 / 4 < fRp1Ball R A} ∩
          {A | ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ R * √(m₀ n : ℝ)}))
      atTop (nhds 1) := by
  intro R
  have h1fq2 : 0 < 1 + fq2 1 := one_add_fq2_one_pos
  have hα₁_pos : 0 < α₁ := lt_trans (div_pos (by norm_num) h1fq2) hα₁
  have hR_nn : 0 ≤ R := by dsimp [R]; positivity
  have hdual_ev := tendsto_measureReal_fRd1Ball_ge_one α₁ hα₁ hm₀ hm₁
  let eD : ∀ n, (Fin (m₁ n) ⊕ Fin (m₀ n) → ℝ) ≃ᵐ ((Fin (m₁ n) → ℝ) × (Fin (m₀ n) → ℝ)) :=
    fun n ↦ MeasurableEquiv.sumPiEquivProdPi _
  let μD : ∀ n, Measure ((Fin (m₁ n) → ℝ) × (Fin (m₀ n) → ℝ)) := fun n ↦
    (Measure.pi fun _ : Fin (m₁ n) ↦ gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin (m₀ n) ↦ gaussianReal 0 1)
  have hmpD : ∀ n, MeasurePreserving (⇑(eD n))
      (Measure.pi fun _ : Fin (m₁ n) ⊕ Fin (m₀ n) ↦ gaussianReal 0 1) (μD n) :=
    fun n ↦ MeasureTheory.measurePreserving_sumPiEquivProdPi fun _ ↦ gaussianReal 0 1
  have hconc_lim : Tendsto (fun n : ℕ ↦ 2 * Real.exp (-(1 / 64 : ℝ) * (n : ℝ)))
      atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg
      (by norm_num : -(1 / 64 : ℝ) < 0) tendsto_natCast_atTop_atTop)).const_mul (2 : ℝ)
  have hmean_ev : ∀ᶠ n : ℕ in atTop, 1 / 2 + 1 / 4 ≤ ∫ G, fRd1Ball R G ∂(μD n) := by
    filter_upwards [Filter.eventually_ge_atTop 1, eventually_pos_of_div_tendsto_pos hα₁_pos hm₁,
      hdual_ev.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      hconc_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with n hn1 hm1p hP_dual hP_conc
    have : NeZero (m₀ n) := ⟨by rw [hm₀ n]; exact Nat.pos_iff_ne_zero.mp hn1⟩
    have : NeZero (m₁ n) := ⟨hm1p.ne'⟩
    have hconc : (μD n).real
        {G | 1 / 4 ≤ |fRd1Ball R G - ∫ G', fRd1Ball R G' ∂(μD n)|} ≤
        2 * Real.exp (-(1 / 64 : ℝ) * (n : ℝ)) := by
      refine (measureReal_abs_sub_integral_ge_le_of_flat
        (eD n) (hmpD n) (NeZero.pos (m₀ n)) two_pos (fRd1Ball R)
        (measurable_of_flat_equiv (eD n)
          ((lipschitzWith_fRd1Ball hR_nn (m₁ n) (m₀ n)).continuous.comp
            (PiLp.continuous_toLp 2 _)))
        (lipschitzWith_fRd1Ball hR_nn (m₁ n) (m₀ n)) (ε := 1 / 4) (by norm_num)).trans_eq ?_
      rw [hm₀ n]; ring_nf
    let A : Set ((Fin (m₁ n) → ℝ) × (Fin (m₀ n) → ℝ)) := {G | 1 ≤ fRd1Ball R G}
    let B : Set ((Fin (m₁ n) → ℝ) × (Fin (m₀ n) → ℝ)) :=
      {G | 1 / 4 ≤ |fRd1Ball R G - ∫ G', fRd1Ball R G' ∂(μD n)|}
    have hnot_sub : ¬ (A ⊆ B) := fun hsub ↦ by
      have h1 := (measureReal_mono (μ := μD n) hsub).trans (hconc.trans hP_conc.le)
      linarith
    rw [Set.not_subset] at hnot_sub
    obtain ⟨G₀, hG₀_A, hG₀_nB⟩ := hnot_sub
    simp only [A, B, Set.mem_ofPred_eq, not_le] at hG₀_A hG₀_nB
    linarith [(abs_lt.mp hG₀_nB).2]
  have hfRp_t : Tendsto (fun n ↦ (stdGaussianMatrix (m₁ n) (m₀ n)).real
      {A | 1 / 4 < fRp1Ball R A}) atTop (nhds 1) := by
    refine tendsto_measureReal_one_of_one_sub_le
      (fun n ↦ stdGaussianMatrix (m₁ n) (m₀ n))
      (fun n ↦ {A | 1 / 4 < fRp1Ball R A})
      (fun n ↦ 32 * Real.exp (-(1 / 64 : ℝ) * (n : ℝ)))
      (by simpa using (Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg
        (by norm_num : -(1 / 64 : ℝ) < 0) tendsto_natCast_atTop_atTop)).const_mul (32 : ℝ)) ?_
    filter_upwards [Filter.eventually_ge_atTop 1, eventually_pos_of_div_tendsto_pos hα₁_pos hm₁,
      hmean_ev] with n hn1 hm1p hmean
    have : NeZero (m₀ n) := ⟨by rw [hm₀ n]; exact Nat.pos_iff_ne_zero.mp hn1⟩
    have : NeZero (m₁ n) := ⟨hm1p.ne'⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have htail := measureReal_fRp1Ball_le_sub_le hR_nn (m₁ n) (m₀ n) (1 / 2) (ε := 1 / 4)
      (by norm_num)
    have hmean_flat : 1 / 2 + 1 / 4 ≤
        ∫ h, fRd1Ball R (eD n h)
          ∂Measure.pi fun _ : Fin (m₁ n) ⊕ Fin (m₀ n) ↦ gaussianReal 0 1 := by
      have := (hmpD n).integral_comp' (fRd1Ball R); linarith
    have hKpos : (0 : ℝ) < (⟨√2 / √(m₀ n : ℝ), by positivity⟩ : ℝ≥0) := by
      change 0 < √2 / √(m₀ n : ℝ); rw [hm₀ n]; positivity
    have hmgf := integral_max_zero_sub_le_of_lipschitzWith
      (lipschitzWith_fRd1Ball hR_nn (m₁ n) (m₀ n)) hKpos (by norm_num : (0 : ℝ) < 1 / 4) hmean_flat
    have hKsq : (√2 / √(m₀ n : ℝ)) ^ 2 = 2 / (n : ℝ) := by
      rw [div_pow, Real.sq_sqrt two_pos.le, hm₀ n, Real.sq_sqrt hn_pos.le]
    have hmgf' : (1 / 4 : ℝ)⁻¹ * ∫ G, max 0 (1 / 2 - fRd1Ball R G) ∂(μD n) ≤
        32 * Real.exp (-(1 / 64 : ℝ) * (n : ℝ)) := by
      rw [← (hmpD n).integral_comp' (fun G ↦ max 0 (1 / 2 - fRd1Ball R G))]
      have hmul := mul_le_mul_of_nonneg_left hmgf (by norm_num : (0 : ℝ) ≤ (1 / 4 : ℝ)⁻¹)
      have hn_inv : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn_ge
      have hsimp : (1 / 4 : ℝ)⁻¹ * (((√2 / √(m₀ n : ℝ)) ^ 2 / (1 / 4)) *
            Real.exp (-(1 / 4 : ℝ) ^ 2 / (2 * (√2 / √(m₀ n : ℝ)) ^ 2))) =
          ((n : ℝ)⁻¹ * 32) * Real.exp (-(1 / 64 : ℝ) * (n : ℝ)) := by
        rw [hKsq]
        have hexp : -(1 / 4 : ℝ) ^ 2 / (2 * (2 / (n : ℝ))) = -(1 / 64 : ℝ) * (n : ℝ) := by
          field_simp [hn_pos.ne']; ring
        rw [hexp]; field_simp [hn_pos.ne']; ring
      exact (hmul.trans_eq hsimp).trans (mul_le_mul_of_nonneg_right
        (by nlinarith : (n : ℝ)⁻¹ * 32 ≤ 32) (Real.exp_pos _).le)
    have hmeas_le : MeasurableSet
        {A : Matrix (Fin (m₁ n)) (Fin (m₀ n)) ℝ | fRp1Ball R A ≤ 1 / 4} :=
      measurableSet_le (measurable_fRp1Ball hR_nn (m₁ n) (m₀ n)) measurable_const
    have hcompl_eq := probReal_compl_eq_one_sub (μ := stdGaussianMatrix (m₁ n) (m₀ n)) hmeas_le
    rw [show {A : Matrix (Fin (m₁ n)) (Fin (m₀ n)) ℝ | fRp1Ball R A ≤ 1 / 4}ᶜ =
        {A | 1 / 4 < fRp1Ball R A} by ext A; simp [not_le]] at hcompl_eq
    linarith [((show (1 / 2 : ℝ) - 1 / 4 = 1 / 4 by ring) ▸ htail).trans hmgf']
  have hm0_div : Tendsto (fun n ↦ (m₀ n : ℝ) / (n : ℝ)) atTop (nhds 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
    rw [hm₀ n, div_self (Nat.cast_ne_zero.mpr (by omega))]
  have hop_t : Tendsto (fun n ↦ (stdGaussianMatrix (m₁ n) (m₀ n)).real
      {A | ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ R * √(m₀ n : ℝ)}) atTop (nhds 1) := by
    have h1 := tendsto_measureReal_opNorm_le hm₁ hm0_div (C := R) (by dsimp [R]; simp)
    exact h1.congr fun n ↦ by simp_rw [hm₀ n]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (hfRp_t.add hop_t).sub (tendsto_const_nhds (x := (1 : ℝ))))
    tendsto_const_nhds ?_ (Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [Filter.eventually_ge_atTop 1, eventually_pos_of_div_tendsto_pos hα₁_pos hm₁]
    with n hn1 hm1p
  have : NeZero (m₀ n) := ⟨by rw [hm₀ n]; exact Nat.pos_iff_ne_zero.mp hn1⟩
  have : NeZero (m₁ n) := ⟨hm1p.ne'⟩
  have hS₁ : MeasurableSet {A : Matrix (Fin (m₁ n)) (Fin (m₀ n)) ℝ | 1 / 4 < fRp1Ball R A} :=
    measurableSet_lt measurable_const (measurable_fRp1Ball hR_nn (m₁ n) (m₀ n))
  have hS₂ : MeasurableSet {A : Matrix (Fin (m₁ n)) (Fin (m₀ n)) ℝ |
      ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ R * √(m₀ n : ℝ)} :=
    measurableSet_opNorm_le (m₁ n) (m₀ n) _
  have hle := measureReal_union_le (μ := stdGaussianMatrix (m₁ n) (m₀ n))
    {A | 1 / 4 < fRp1Ball R A}ᶜ
    {A | ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ R * √(m₀ n : ℝ)}ᶜ
  rw [← Set.compl_inter, probReal_compl_eq_one_sub (hS₁.inter hS₂),
    probReal_compl_eq_one_sub hS₁, probReal_compl_eq_one_sub hS₂] at hle
  linarith

private lemma good1_subset_forall_activeSupportCard_ge {R : ℝ} {m₀ m₁ : ℕ} [NeZero m₁]
    {A : Matrix (Fin m₁) (Fin m₀) ℝ} (h1 : 1 / 4 < fRp1Ball R A)
    (h2 : ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ R * √(m₀ : ℝ)) :
    ∀ x : Fin m₀ → ℝ, euclNorm x = 1 → m₀ ≤ activeSupportCard (A.mulVec x) := by
  intro x hx
  by_contra hlt
  push Not at hlt
  let t : Fin m₁ → ℝ := A.mulVec x
  have ht_norm : euclNorm t ≤ R * √(m₀ : ℝ) := by
    calc euclNorm t ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ * euclNorm x :=
          euclNorm_mulVec_le_of_opNorm A x
      _ = ‖A.toEuclideanLin.toContinuousLinearMap‖ := by rw [hx, mul_one]
      _ ≤ R * √(m₀ : ℝ) := h2
  have h0_mem : (0 : ℝ) ∈ {v : ℝ | ∃ (x' : Fin m₀ → ℝ) (t' : Fin m₁ → ℝ),
      euclNorm x' = 1 ∧ euclNorm t' ≤ R * √(m₀ : ℝ) ∧ activeSupportCard t' < m₀ ∧
      v = euclNorm (A.mulVec x' - t')} :=
    ⟨x, t, hx, ht_norm, hlt, by simp [t]⟩
  have hbdd : BddBelow {v : ℝ | ∃ (x' : Fin m₀ → ℝ) (t' : Fin m₁ → ℝ),
      euclNorm x' = 1 ∧ euclNorm t' ≤ R * √(m₀ : ℝ) ∧ activeSupportCard t' < m₀ ∧
      v = euclNorm (A.mulVec x' - t')} :=
    ⟨0, fun _ ⟨_, _, _, _, _, hv⟩ ↦ by rw [hv]; exact euclNorm_nonneg _⟩
  have hle : fRp1Ball R A ≤ 0 := by
    rw [fRp1Ball_eq_sInf_norm]
    exact mul_nonpos_of_nonneg_of_nonpos
      (inv_nonneg.mpr (Real.sqrt_nonneg _)) (csInf_le hbdd h0_mem)
  linarith

/-! ### Part 3: Typical 1-Layer Global Injectivity and Admissibility Existence -/

public section

/-- **1-layer Gordon + `fq2 1` active-support lower bound:** whenever `6 / (1 + fq2 1) < α₁` and
`m₁ n / n → α₁`, with high probability every unit vector `x ∈ ℝⁿ` activates at least `n`
coordinates of `A.mulVec x` under `A ~ stdGaussianMatrix (m₁ n) n`. -/
theorem tendsto_measureReal_forall_activeSupportCard_ge {α₁ : ℝ} (hα₁ : 6 / (1 + fq2 1) < α₁)
    {m₁ : ℕ → ℕ} (hm₁ : Tendsto (fun n ↦ (m₁ n : ℝ) / (n : ℝ)) atTop (nhds α₁)) :
    Tendsto (fun n ↦ (stdGaussianMatrix (m₁ n) n).real
        {A | ∀ x : Fin n → ℝ, euclNorm x = 1 → n ≤ activeSupportCard (A.mulVec x)})
      atTop (nhds 1) := by
  have h1fq2 : 0 < 1 + fq2 1 := one_add_fq2_one_pos
  have hα₁_pos : 0 < α₁ := lt_trans (div_pos (by norm_num) h1fq2) hα₁
  let R : ℝ := √α₁ + 2
  have hgood := tendsto_measureReal_good1 α₁ hα₁ (m₀ := fun n ↦ n) (fun _ ↦ rfl) hm₁
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hgood tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [Filter.eventually_ge_atTop 1, eventually_pos_of_div_tendsto_pos hα₁_pos hm₁]
    with n hn1 hm1p
  have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn1⟩
  have : NeZero (m₁ n) := ⟨hm1p.ne'⟩
  exact measureReal_mono fun A ⟨hA1, hA2⟩ ↦ good1_subset_forall_activeSupportCard_ge hA1 hA2

/-- **Typical global injectivity of 1-layer Gaussian ReLU networks:** if `6 / (1 + fq2 1) < α₁`
and `m` is a proportional regime with profile `![1, α₁]`, then `IsTypicallyInjective m`. -/
theorem tendsto_isInjective_oneLayer (α₁ : ℝ) (hα₁ : 6 / (1 + fq2 1) < α₁)
    {m : ℕ → Fin 2 → ℕ} (hprop : IsProportionalRegime m ![1, α₁]) :
    IsTypicallyInjective m := by
  obtain ⟨hm0, _, hlim⟩ := (isProportionalRegime_iff m ![1, α₁]).mp hprop
  have hm1_div : Tendsto (fun n ↦ (m n 1 : ℝ) / (n : ℝ)) atTop (nhds α₁) := by simpa using hlim 1
  have h1fq2 : 0 < 1 + fq2 1 := one_add_fq2_one_pos
  have hα₁_pos : 0 < α₁ := lt_trans (div_pos (by norm_num) h1fq2) hα₁
  let R : ℝ := √α₁ + 2
  have hR_nn : 0 ≤ R := by dsimp [R]; positivity
  have hgood := tendsto_measureReal_good1 α₁ hα₁ hm0 hm1_div
  rw [isTypicallyInjective_iff]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hgood tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [Filter.eventually_ge_atTop 1, eventually_pos_of_div_tendsto_pos hα₁_pos hm1_div]
    with n hn1 hm1p
  have : NeZero (m n 0) := ⟨by rw [hm0 n]; exact Nat.pos_iff_ne_zero.mp hn1⟩
  have : NeZero (m n 1) := ⟨hm1p.ne'⟩
  let Φ : ((l : Fin 1) → Matrix (Fin (m n l.succ)) (Fin (m n l.castSucc)) ℝ) →
      Matrix (Fin (m n 1)) (Fin (m n 0)) ℝ := fun W ↦ W 0
  have hmp : MeasurePreserving Φ (matrixChainMeasure (m n) (fun _ ↦ 1))
      (stdGaussianMatrix (m n 1) (m n 0)) := by
    change MeasurePreserving (fun W : (l : Fin 1) →
        Matrix (Fin (m n l.succ)) (Fin (m n l.castSucc)) ℝ ↦ W 0)
      (matrixChainMeasure (m n) (fun _ ↦ 1))
      (stdGaussianMatrix (m n (0 : Fin 1).succ) (m n (0 : Fin 1).castSucc))
    rw [matrixChainMeasure_def, ← scaledGaussianMatrix_one (m n (0 : Fin 1).succ)
      (m n (0 : Fin 1).castSucc)]
    exact MeasureTheory.measurePreserving_eval
      (fun l : Fin 1 ↦ scaledGaussianMatrix (m n l.succ) (m n l.castSucc) 1) 0
  let Good : Set (Matrix (Fin (m n 1)) (Fin (m n 0)) ℝ) :=
    {A | 1 / 4 < fRp1Ball R A} ∩ {A | ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ R * √(m n 0 : ℝ)}
  have hGood_m : MeasurableSet Good :=
    (measurableSet_lt measurable_const (measurable_fRp1Ball hR_nn (m n 1) (m n 0))).inter
      (measurableSet_opNorm_le (m n 1) (m n 0) _)
  have hPre_real : (matrixChainMeasure (m n) (fun _ ↦ 1)).real (Φ ⁻¹' Good) =
      (stdGaussianMatrix (m n 1) (m n 0)).real Good :=
    hmp.measureReal_preimage hGood_m.nullMeasurableSet
  let Full : Set (Matrix (Fin (m n 1)) (Fin (m n 0)) ℝ) :=
    {A | ∀ S : Finset (Fin (m n 1)), S.card = m n 0 →
      Function.Injective (fun x : Fin (m n 0) → ℝ ↦ fun i : S ↦ (A.mulVec x) i.val)}
  have hFull_ae : ∀ᵐ W ∂matrixChainMeasure (m n) (fun _ ↦ 1), W ∈ Φ ⁻¹' Full :=
    hmp.quasiMeasurePreserving.ae (ae_submatrix_mulVec_injective_stdGaussianMatrix (m n 1) (m n 0))
  have hNull : (matrixChainMeasure (m n) (fun _ ↦ 1)) (Φ ⁻¹' Full)ᶜ = 0 :=
    ae_iff.mp hFull_ae
  have hInter_eq : (matrixChainMeasure (m n) (fun _ ↦ 1)).real (Φ ⁻¹' Good) =
      (matrixChainMeasure (m n) (fun _ ↦ 1)).real (Φ ⁻¹' Good ∩ Φ ⁻¹' Full) := by
    refine le_antisymm ?_ (measureReal_mono Set.inter_subset_left)
    have hsub : Φ ⁻¹' Good ⊆ (Φ ⁻¹' Good ∩ Φ ⁻¹' Full) ∪ (Φ ⁻¹' Full)ᶜ := fun W hW ↦ by
      by_cases hF : W ∈ Φ ⁻¹' Full <;> [exact Or.inl ⟨hW, hF⟩; exact Or.inr hF]
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (((measure_mono hsub).trans (measure_union_le _ _)).trans_eq (by rw [hNull, add_zero]))
  have hsub_inj : Φ ⁻¹' Good ∩ Φ ⁻¹' Full ⊆ {W | Function.Injective (reluNet (m n) W)} := by
    rintro W ⟨⟨hG1, hG2⟩, hF⟩ x₁ x₂ heq
    have hm0_ge : 1 ≤ m n 0 := by rw [hm0 n]; exact hn1
    have hsup := good1_subset_forall_activeSupportCard_ge hG1 hG2
    refine injective_reluVec_mulVec_of_activeSupportCard_ge hm0_ge (W 0) hF hsup ?_
    have hnet (x : Fin (m n 0) → ℝ) : reluNet (m n) W x = reluVec ((W 0).mulVec x) := by
      rw [reluNet_succ, reluNet_zero]; rfl
    rw [hnet x₁, hnet x₂] at heq
    exact heq
  rw [← hPre_real, hInter_eq]
  exact measureReal_mono hsub_inj

/-- For every `M : ℝ`, there exists `α₁ ≥ M` with `0 < α₁` such that the single-layer profile
`![α₁]` is injectively admissible. -/
theorem exists_isInjectivelyAdmissible_singleton_ge (M : ℝ) :
    ∃ α₁ : ℝ, M ≤ α₁ ∧ 0 < α₁ ∧ IsInjectivelyAdmissible ![α₁] := by
  have h1fq2 : 0 < 1 + fq2 1 := one_add_fq2_one_pos
  let α₁ : ℝ := max M (6 / (1 + fq2 1) + 1)
  have hM : M ≤ α₁ := le_max_left _ _
  have hgt : 6 / (1 + fq2 1) < α₁ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hα₁ : 0 < α₁ := lt_trans (div_pos (by norm_num) h1fq2) hgt
  refine ⟨α₁, hM, hα₁, ?_⟩
  rw [isInjectivelyAdmissible_iff]
  intro k
  have hk : k = 0 := Fin.eq_zero k
  subst hk
  let m : ℕ → Fin 2 → ℕ := fun n ↦ ![n, ⌈α₁ * (n : ℝ)⌉₊]
  have hprof : prefixProfile ![α₁] 0 = ![1, α₁] := by
    ext i; fin_cases i
    · simp
    · simpa using prefixProfile_succ ![α₁] 0 0
  have hceil : Tendsto (fun n : ℕ ↦ (⌈α₁ * (n : ℝ)⌉₊ : ℝ) / (n : ℝ)) atTop (nhds α₁) := by
    have hinv : Tendsto (fun n : ℕ ↦ α₁ + (n : ℝ)⁻¹) atTop (nhds α₁) := by
      simpa using tendsto_const_nhds.add
        ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [le_div_iff₀ hn_pos]; exact Nat.le_ceil _
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [div_le_iff₀ hn_pos, add_mul, inv_mul_cancel₀ hn_pos.ne']
      exact (Nat.ceil_lt_add_one (mul_nonneg hα₁.le hn_pos.le)).le
  have hprop : IsProportionalRegime m ![1, α₁] := by
    rw [isProportionalRegime_iff]
    refine ⟨fun _ ↦ rfl, rfl, fun i ↦ ?_⟩
    fin_cases i
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      dsimp [m]; rw [div_self (Nat.cast_ne_zero.mpr (by omega))]
    · simpa [m] using hceil
  refine ⟨m, ?_, tendsto_isInjective_oneLayer α₁ hgt hprop⟩
  simpa [hprof] using hprop

end

end Papers.arxiv_2412_19677
