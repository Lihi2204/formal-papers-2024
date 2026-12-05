module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gargi Ghosh, Włodzimierz Zwonek,
   "Holomorphic retracts in the Lie ball and the tetrablock", arXiv:2406.18396 (v1),
   https://arxiv.org/abs/2406.18396. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_18396.IndicatrixUniqueness
public import Papers.arxiv_2406_18396.LieBallProperties

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Analysis.Complex.Sqrt

/-!
# Classification of Holomorphic Retracts in the Three-Dimensional Lie Ball $L_3$

This module completes Section 2 (*"Retracts in the Lie ball"*) and Theorem 1.1 of
Gargi Ghosh and Włodzimierz Zwonek, *"Holomorphic retracts in the Lie ball and the tetrablock"*
(`arXiv:2406.18396v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_18396.IsHolomorphicRetract.image_of_isBiholomorphicOn`,
  `Papers.arxiv_2406_18396.IsHolomorphicRetract.isComplexSubmanifold_image_of_isBiholomorphicOn`.
* `Papers.arxiv_2406_18396.bidiscLinearRetraction`,
  `Papers.arxiv_2406_18396.bidiscCircleLinearRetraction`,
  `Papers.arxiv_2406_18396.bidisc_rank_one_linearRetraction_classification`.
* `Papers.arxiv_2406_18396.exists_lieBallLinearIso_twoSlice_of_isLinearRetractOn`,
  `Papers.arxiv_2406_18396.lieBall_three_two_dim_retract_eq_automorphism_image`,
  `Papers.arxiv_2406_18396.lieBall_three_two_dim_retract_biholomorphic`,
  `Papers.arxiv_2406_18396.lieBall_three_retract_classification`.

## Source correspondence

* `main.tex`: Theorem 1.1 (`\label{l3re}`, lines 369–373),
  Remark 2.2 (`\label{eqna1}`, lines 542–549), and Theorem 2.3 (`\label{l3retract2dim}`,
  lines 553–573).

## Formalization Notes

None in this module.
-/

public section

open Filter Function Metric Set Topology
open scoped ComplexConjugate InnerProductSpace Matrix

namespace Papers.arxiv_2406_18396

/-! ### 1. Biholomorphic Transport of Holomorphic Retracts and Submanifolds -/

section BiholomorphicTransport

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]

/-- Transport of a holomorphic retract along a biholomorphism `Φ : D₁ → D₂`. -/
theorem IsHolomorphicRetract.image_of_isBiholomorphicOn {D₁ M : Set E₁} {D₂ : Set E₂}
    {Φ : E₁ → E₂} (hΦ : Complex.IsBiholomorphicOn Φ D₁ D₂)
    (hM : IsHolomorphicRetract D₁ M) :
    IsHolomorphicRetract D₂ (Φ '' M) := by
  obtain ⟨R, hR, rfl⟩ := hM
  obtain ⟨Ψ, hΨ, hleft, hright⟩ := hΦ.exists_symm
  obtain ⟨hΦ_diff, hΦ_bij, -⟩ := Complex.isBiholomorphicOn_iff.mp hΦ
  obtain ⟨hΨ_diff, hΨ_bij, -⟩ := Complex.isBiholomorphicOn_iff.mp hΨ
  let R' : E₂ → E₂ := Φ ∘ R ∘ Ψ
  refine ⟨R', ⟨hΦ_diff.comp (hR.1.comp hΨ_diff hΨ_bij.mapsTo) (hR.2.1.comp hΨ_bij.mapsTo),
    hΦ_bij.mapsTo.comp (hR.2.1.comp hΨ_bij.mapsTo), fun y hy ↦ ?_⟩, Subset.antisymm ?_ ?_⟩
  · have hΨy : Ψ y ∈ D₁ := hΨ_bij.mapsTo hy
    dsimp [R']; rw [hleft (hR.2.1 hΨy), hR.2.2 (Ψ y) hΨy]
  · rintro _ ⟨y, hy, rfl⟩; exact ⟨R (Ψ y), mem_image_of_mem R (hΨ_bij.mapsTo hy), rfl⟩
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨Φ x, hΦ_bij.mapsTo hx, by dsimp [R']; rw [hleft hx]⟩

/-- Transport of `IsComplexSubmanifold k` for a holomorphic retract along a biholomorphism between
open connected domains (with finite-dimensional codomain). -/
theorem IsHolomorphicRetract.isComplexSubmanifold_image_of_isBiholomorphicOn
    [FiniteDimensional ℂ E₂]
    {k : ℕ} {D₁ M : Set E₁} {D₂ : Set E₂} {Φ : E₁ → E₂}
    (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂) (hD₂_conn : IsConnected D₂)
    (hΦ : Complex.IsBiholomorphicOn Φ D₁ D₂)
    (hM : IsHolomorphicRetract D₁ M) (hM_sub : IsComplexSubmanifold k M) :
    IsComplexSubmanifold k (Φ '' M) := by
  obtain ⟨R, hR, rfl⟩ := hM
  obtain ⟨Ψ, hΨ, hleft, hright⟩ := hΦ.exists_symm
  obtain ⟨hΦ_diff, hΦ_bij, -⟩ := Complex.isBiholomorphicOn_iff.mp hΦ
  obtain ⟨hΨ_diff, hΨ_bij, -⟩ := Complex.isBiholomorphicOn_iff.mp hΨ
  let R' : E₂ → E₂ := Φ ∘ R ∘ Ψ
  have hR' : IsHolomorphicRetraction D₂ R' :=
    ⟨hΦ_diff.comp (hR.1.comp hΨ_diff hΨ_bij.mapsTo) (hR.2.1.comp hΨ_bij.mapsTo),
      hΦ_bij.mapsTo.comp (hR.2.1.comp hΨ_bij.mapsTo), fun y hy ↦ by
        dsimp [R']; rw [hleft (hR.2.1 (hΨ_bij.mapsTo hy)), hR.2.2 _ (hΨ_bij.mapsTo hy)]⟩
  have himg_eq : R' '' D₂ = Φ '' (R '' D₁) := Subset.antisymm
    (by rintro _ ⟨y, hy, rfl⟩; exact ⟨R (Ψ y), mem_image_of_mem R (hΨ_bij.mapsTo hy), rfl⟩)
    (by rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨Φ x, hΦ_bij.mapsTo hx, by dsimp [R']; rw [hleft hx]⟩)
  obtain ⟨k', -, hsub'⟩ :=
    IsHolomorphicRetract.exists_isComplexSubmanifold hD₂ hD₂_conn ⟨R', hR', himg_eq⟩
  obtain ⟨w, hw⟩ := hM_sub.1.nonempty
  obtain ⟨-, hMD₁, hid⟩ := hR.image_eq_fixedPointsOn
  have hwD₁ : w ∈ D₁ := hMD₁ hw
  have hΦw_D₂ : Φ w ∈ D₂ := hΦ_bij.mapsTo hwD₁
  have hΦw_im : Φ w ∈ R' '' D₂ := himg_eq ▸ mem_image_of_mem Φ hw
  have hBA_id : fderiv ℂ (Ψ ∘ Φ) w = ContinuousLinearMap.id ℂ E₁ :=
    ((hasFDerivAt_id w).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hD₁.mem_nhds hwD₁) fun x hx ↦ hleft hx)).fderiv
  have hAB_id : fderiv ℂ (Φ ∘ Ψ) (Φ w) = ContinuousLinearMap.id ℂ E₂ :=
    ((hasFDerivAt_id (Φ w)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hD₂.mem_nhds hΦw_D₂) fun y hy ↦ hright hy)).fderiv
  have hΦ_at : HasFDerivAt Φ (fderiv ℂ Φ w) w :=
    (hΦ_diff.differentiableAt (hD₁.mem_nhds hwD₁)).hasFDerivAt
  have hΨ_at : HasFDerivAt Ψ (fderiv ℂ Ψ (Φ w)) (Φ w) :=
    (hΨ_diff.differentiableAt (hD₂.mem_nhds hΦw_D₂)).hasFDerivAt
  have hBA : (fderiv ℂ Ψ (Φ w)).comp (fderiv ℂ Φ w) = ContinuousLinearMap.id ℂ E₁ := by
    rw [← (hΨ_at.comp w hΦ_at).fderiv, hBA_id]
  have hAB : (fderiv ℂ Φ w).comp (fderiv ℂ Ψ (Φ w)) = ContinuousLinearMap.id ℂ E₂ := by
    have hΦ_at' : HasFDerivAt Φ (fderiv ℂ Φ w) (Ψ (Φ w)) := by rwa [hleft hwD₁]
    rw [← (hΦ_at'.comp (Φ w) hΨ_at).fderiv, hAB_id]
  have hR'_at : HasFDerivAt R'
      ((fderiv ℂ Φ w).comp ((fderiv ℂ R w).comp (fderiv ℂ Ψ (Φ w)))) (Φ w) := by
    have hR_at : HasFDerivAt R (fderiv ℂ R w) (Ψ (Φ w)) := by
      rw [hleft hwD₁]; exact (hR.1.differentiableAt (hD₁.mem_nhds hwD₁)).hasFDerivAt
    have hΦ_at' : HasFDerivAt Φ (fderiv ℂ Φ w) (R (Ψ (Φ w))) := by
      rw [hleft hwD₁, hid hw]; exact hΦ_at
    exact hΦ_at'.comp (Φ w) (hR_at.comp (Φ w) hΨ_at)
  have hrng_eq : LinearMap.range (fderiv ℂ R' (Φ w) : E₂ →ₗ[ℂ] E₂) =
      Submodule.map (fderiv ℂ Φ w : E₁ →ₗ[ℂ] E₂)
        (LinearMap.range (fderiv ℂ R w : E₁ →ₗ[ℂ] E₁)) := by
    rw [hR'_at.fderiv]
    ext y
    simp only [LinearMap.mem_range, Submodule.mem_map, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.comp_apply]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, rfl⟩
      exact ⟨fderiv ℂ R w (fderiv ℂ Ψ (Φ w) u), ⟨fderiv ℂ Ψ (Φ w) u, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨fderiv ℂ Φ w x, ?_⟩
      have hBx : fderiv ℂ Ψ (Φ w) (fderiv ℂ Φ w x) = x := DFunLike.congr_fun hBA x
      rw [hBx]
  have hA_inj : Injective (fderiv ℂ Φ w : E₁ →ₗ[ℂ] E₂) := fun x₁ x₂ h ↦ by
    have h1 := DFunLike.congr_fun hBA x₁
    have h2 := DFunLike.congr_fun hBA x₂
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    rw [← h1, ← h2]
    exact congrArg (fderiv ℂ Ψ (Φ w)) h
  have hk_eq : k' = k := by
    rw [← hsub'.finrank_tangentSpaceAt (mem_image_of_mem Φ hw), ← himg_eq,
      hR'.tangentSpaceAt_eq_range_fderiv hD₂ hΦw_im, hrng_eq,
      ← (Submodule.equivMapOfInjective (fderiv ℂ Φ w : E₁ →ₗ[ℂ] E₂) hA_inj _).finrank_eq,
      ← hR.tangentSpaceAt_eq_range_fderiv hD₁ hw, hM_sub.finrank_tangentSpaceAt hw]
  exact hk_eq ▸ hsub'

end BiholomorphicTransport

/-! ### 2. Linear Retracts and Retractions of the Bidisc $\mathbb{D}^2$ (Remark 2.2) -/

section BidiscLinearRetracts

/-- The canonical linear retraction $R_a(z_1, z_2) = (z_1, a z_1)$ on $\mathbb{D}^2$
(`main.tex:543`). -/
noncomputable def bidiscLinearRetraction (a : ℂ) : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ ![z 0, a * z 0]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp; ring }

@[simp, grind =]
lemma bidiscLinearRetraction_apply (a : ℂ) (z : Fin 2 → ℂ) :
    bidiscLinearRetraction a z = ![z 0, a * z 0] := by rfl

/-- The boundary family of linear retractions
$R_{(a, t)}(z_1, z_2) = (t z_1 + (1 - t) \overline{a} z_2)(1, a)$ on $\mathbb{D}^2$ for $|a| = 1$
and $t \in [0, 1]$ (`\label{eqna1}`, `main.tex:545`). -/
noncomputable def bidiscCircleLinearRetraction (a : ℂ) (t : ℝ) : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦
        let w := (t : ℂ) * z 0 + (1 - (t : ℂ)) * conj a * z 1
        ![w, a * w]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> (simp; ring)
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> (simp; ring) }

@[simp, grind =]
lemma bidiscCircleLinearRetraction_apply (a : ℂ) (t : ℝ) (z : Fin 2 → ℂ) :
    bidiscCircleLinearRetraction a t z =
      ![(t : ℂ) * z 0 + (1 - (t : ℂ)) * conj a * z 1,
        a * ((t : ℂ) * z 0 + (1 - (t : ℂ)) * conj a * z 1)] := by rfl

/-- For $\|a\| \le 1$, `bidiscLinearRetraction a` is a linear retraction on $\mathbb{D}^2$. -/
theorem isLinearRetractionOn_bidiscLinearRetraction {a : ℂ} (ha : ‖a‖ ≤ 1) :
    IsLinearRetractionOn (ball (0 : Fin 2 → ℂ) 1) (bidiscLinearRetraction a) := by
  refine ⟨fun z hz ↦ ?_, fun z _ ↦ by ext i; fin_cases i <;> simp⟩
  rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one] at hz ⊢
  intro i; fin_cases i
  · simpa using hz 0
  · change ‖a * z 0‖ < 1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans_lt (hz 0)

/-- For $\|a\| = 1$ and $t \in [0, 1]$, `bidiscCircleLinearRetraction a t` is a linear retraction
on $\mathbb{D}^2$ with the same image as `bidiscLinearRetraction a`. -/
theorem isLinearRetractionOn_bidiscCircleLinearRetraction {a : ℂ} (ha : ‖a‖ = 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsLinearRetractionOn (ball (0 : Fin 2 → ℂ) 1) (bidiscCircleLinearRetraction a t) ∧
      bidiscCircleLinearRetraction a t '' ball (0 : Fin 2 → ℂ) 1 =
        bidiscLinearRetraction a '' ball (0 : Fin 2 → ℂ) 1 := by
  have hconj_mul : conj a * a = 1 := by
    rw [Complex.conj_mul', ha]; norm_num
  have hmaps : MapsTo (bidiscCircleLinearRetraction a t) (ball (0 : Fin 2 → ℂ) 1)
      (ball (0 : Fin 2 → ℂ) 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one] at hz ⊢
    have hw_lt : ‖(t : ℂ) * z 0 + (1 - (t : ℂ)) * conj a * z 1‖ < 1 := by
      have h1 : ‖(t : ℂ) * z 0‖ ≤ t * ‖z 0‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      have h2 : ‖(1 - (t : ℂ)) * conj a * z 1‖ ≤ (1 - t) * ‖z 1‖ := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [ht.2]), Complex.norm_conj, ha, mul_one]
      have hz0 := hz 0; have hz1 := hz 1
      rcases ht.1.eq_or_lt with rfl | ht_pos
      · simp only [Complex.ofReal_zero, zero_mul, sub_zero, one_mul, zero_add, norm_mul,
          Complex.norm_conj, ha, one_mul]
        exact hz1
      · have ha1 : t * ‖z 0‖ < t := by nlinarith
        have ha2 : (1 - t) * ‖z 1‖ ≤ 1 - t :=
          mul_le_of_le_one_right (sub_nonneg.mpr ht.2) hz1.le
        exact (norm_add_le _ _).trans_lt (by linarith)
    intro i; fin_cases i
    · simpa using hw_lt
    · simpa [norm_mul, ha] using hw_lt
  have hidem : ∀ z : Fin 2 → ℂ,
      bidiscCircleLinearRetraction a t (bidiscCircleLinearRetraction a t z) =
        bidiscCircleLinearRetraction a t z := fun z ↦ by
    ext i; fin_cases i
    · change (t : ℂ) * ((t : ℂ) * z 0 + (1 - (t : ℂ)) * conj a * z 1) +
        (1 - (t : ℂ)) * conj a * (a * ((t : ℂ) * z 0 + (1 - (t : ℂ)) * conj a * z 1)) =
        (t : ℂ) * z 0 + (1 - (t : ℂ)) * conj a * z 1
      linear_combination ((1 - (t : ℂ)) * ((t : ℂ) * z 0 + (1 - (t : ℂ)) * conj a * z 1)) *
        hconj_mul
    · change a * ((t : ℂ) * ((t : ℂ) * z 0 + (1 - (t : ℂ)) * conj a * z 1) +
        (1 - (t : ℂ)) * conj a * (a * ((t : ℂ) * z 0 + (1 - (t : ℂ)) * conj a * z 1))) =
        a * ((t : ℂ) * z 0 + (1 - (t : ℂ)) * conj a * z 1)
      linear_combination (a * (1 - (t : ℂ)) * ((t : ℂ) * z 0 + (1 - (t : ℂ)) * conj a * z 1)) *
        hconj_mul
  refine ⟨⟨hmaps, fun z _ ↦ hidem z⟩, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    have hw := hmaps hz
    rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one] at hw
    let u := (t : ℂ) * z 0 + (1 - (t : ℂ)) * conj a * z 1
    refine ⟨![u, 0], ?_, by ext i; fin_cases i <;> simp [u]⟩
    rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]
    intro i; fin_cases i
    · simpa [u] using hw 0
    · simp
  · rintro _ ⟨z, hz, rfl⟩
    rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one] at hz
    refine ⟨![z 0, a * z 0], ?_, ?_⟩
    · rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]
      intro i; fin_cases i
      · exact hz 0
      · simpa [norm_mul, ha] using hz 0
    · ext i; fin_cases i
      · change (t : ℂ) * z 0 + (1 - (t : ℂ)) * conj a * (a * z 0) = z 0
        linear_combination ((1 - (t : ℂ)) * z 0) * hconj_mul
      · change a * ((t : ℂ) * z 0 + (1 - (t : ℂ)) * conj a * (a * z 0)) = a * z 0
        linear_combination (a * (1 - (t : ℂ)) * z 0) * hconj_mul

private lemma norm_le_of_mapsTo_ball_clm {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    [SeminormedAddCommGroup F] [NormedSpace ℂ F] (P : E →L[ℂ] F)
    (hmaps : MapsTo P (ball (0 : E) 1) (ball (0 : F) 1)) (z : E) :
    ‖P z‖ ≤ ‖z‖ := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let r : ℝ := ‖z‖ + ε
  have hr_pos : 0 < r := add_pos_of_nonneg_of_pos (norm_nonneg z) hε
  have hz_mem : ((r : ℂ)⁻¹ • z) ∈ ball (0 : E) 1 := by
    rw [mem_ball_zero_iff, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
      inv_mul_lt_iff₀ hr_pos, mul_one]
    dsimp [r]; linarith
  have hPz := mem_ball_zero_iff.mp (hmaps hz_mem)
  rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
    inv_mul_lt_iff₀ hr_pos, mul_one] at hPz
  exact hPz

private lemma idem_of_isLinearRetractionOn_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {P : E →L[ℂ] E} (hP : IsLinearRetractionOn (ball (0 : E) 1) P) (z : E) :
    P (P z) = P z := by
  let r : ℝ := ‖z‖ + 1
  have hr_pos : 0 < r := by positivity
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have hz_mem : ((r : ℂ)⁻¹ • z) ∈ ball (0 : E) 1 := by
    rw [mem_ball_zero_iff, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
      inv_mul_lt_iff₀ hr_pos, mul_one]
    dsimp [r]; linarith
  have hid := hP.2 _ hz_mem
  rw [map_smul, map_smul] at hid
  exact smul_right_injective E (inv_ne_zero hr_ne) hid

/-- **Remark 2.2 (`\label{eqna1}`, `main.tex:542–549`)**: let $P : \mathbb{C}^2 \to_L[\mathbb{C}]
\mathbb{C}^2$ be a linear retraction on $\mathbb{D}^2$ whose range is spanned by $(1, a)$ with
$\|a\| \le 1$.
1. If $\|a\| < 1$, then $P = R_a$ (`bidiscLinearRetraction a`) is uniquely determined.
2. If $\|a\| = 1$, then $P = R_{(a, t)}$ (`bidiscCircleLinearRetraction a t`) for some
   $t \in [0, 1]$. -/
theorem bidisc_rank_one_linearRetraction_classification {a : ℂ} (ha : ‖a‖ ≤ 1)
    {P : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)}
    (hP : IsLinearRetractionOn (ball (0 : Fin 2 → ℂ) 1) P)
    (hrange : LinearMap.range (P : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) = ℂ ∙ (![(1 : ℂ), a])) :
    (‖a‖ < 1 → P = bidiscLinearRetraction a) ∧
      (‖a‖ = 1 → ∃ t ∈ Icc (0 : ℝ) 1, P = bidiscCircleLinearRetraction a t) ∧
      (P = bidiscLinearRetraction a ∨
        ∃ t ∈ Icc (0 : ℝ) 1, P = bidiscCircleLinearRetraction a t) := by
  have hidem : ∀ z, P (P z) = P z := idem_of_isLinearRetractionOn_ball hP
  have hcontr : ∀ z, ‖P z‖ ≤ ‖z‖ := norm_le_of_mapsTo_ball_clm P hP.1
  have he₀_mem : P ![1, 0] ∈ (ℂ ∙ (![(1 : ℂ), a])) := by
    rw [← hrange]; exact LinearMap.mem_range_self _ _
  have he₁_mem : P ![0, 1] ∈ (ℂ ∙ (![(1 : ℂ), a])) := by
    rw [← hrange]; exact LinearMap.mem_range_self _ _
  obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp he₀_mem
  obtain ⟨β, hβ⟩ := Submodule.mem_span_singleton.mp he₁_mem
  have hP_formula : ∀ z : Fin 2 → ℂ, P z = (α * z 0 + β * z 1) • ![(1 : ℂ), a] := fun z ↦ by
    have hz_decomp : z = z 0 • ![(1 : ℂ), 0] + z 1 • ![(0 : ℂ), 1] := by
      ext i; fin_cases i <;> simp
    conv_lhs => rw [hz_decomp]
    rw [map_add, map_smul, map_smul, ← hα, ← hβ, smul_smul, smul_smul, ← add_smul, mul_comm (z 0),
      mul_comm (z 1)]
  have hva_fix : P ![(1 : ℂ), a] = ![(1 : ℂ), a] := by
    have hmem : (![(1 : ℂ), a] : Fin 2 → ℂ) ∈ LinearMap.range P.toLinearMap := by
      rw [hrange]; exact Submodule.mem_span_singleton_self _
    rcases hmem with ⟨u, hu⟩
    change P u = ![(1 : ℂ), a] at hu
    rw [← hu, hidem u]
  have hsum_one : α + β * a = 1 := by
    have h0 := congrFun (hP_formula ![(1 : ℂ), a] |>.symm.trans hva_fix) 0
    simpa [mul_comm] using h0
  have hnorm_sum_le : ‖α‖ + ‖β‖ ≤ 1 := by
    let uα : ℂ := if α = 0 then 0 else conj α / (‖α‖ : ℂ)
    let uβ : ℂ := if β = 0 then 0 else conj β / (‖β‖ : ℂ)
    have huα_le : ‖uα‖ ≤ 1 := by
      dsimp [uα]; split_ifs with h0
      · simp
      · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_norm,
          div_self (norm_ne_zero_iff.mpr h0)]
    have huβ_le : ‖uβ‖ ≤ 1 := by
      dsimp [uβ]; split_ifs with h0
      · simp
      · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_norm,
          div_self (norm_ne_zero_iff.mpr h0)]
    have hα_prod : α * uα = (‖α‖ : ℂ) := by
      dsimp [uα]; split_ifs with h0
      · simp [h0]
      · rw [mul_div_assoc', Complex.mul_conj', sq,
          mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0))]
    have hβ_prod : β * uβ = (‖β‖ : ℂ) := by
      dsimp [uβ]; split_ifs with h0
      · simp [h0]
      · rw [mul_div_assoc', Complex.mul_conj', sq,
          mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0))]
    let z : Fin 2 → ℂ := ![uα, uβ]
    have hz_norm : ‖z‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
      fin_cases i; exacts [huα_le, huβ_le]
    have h0 : ‖(P z) 0‖ ≤ 1 := (norm_le_pi_norm (P z) 0).trans ((hcontr z).trans hz_norm)
    rw [hP_formula z] at h0
    simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, mul_one,
      hα_prod, hβ_prod, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_of_nonneg (add_nonneg (norm_nonneg α) (norm_nonneg β))] at h0
    exact h0
  have hlt_imp : ‖a‖ < 1 → P = bidiscLinearRetraction a := fun ha_lt ↦ by
    have htri : 1 ≤ ‖α‖ + ‖β‖ * ‖a‖ := by
      calc (1 : ℝ) = ‖α + β * a‖ := by rw [hsum_one, norm_one]
        _ ≤ ‖α‖ + ‖β * a‖ := norm_add_le _ _
        _ = ‖α‖ + ‖β‖ * ‖a‖ := by rw [norm_mul]
    have hβ0 : β = 0 := by
      by_contra hβ_ne
      have hβ_pos : 0 < ‖β‖ := norm_pos_iff.mpr hβ_ne
      nlinarith [mul_lt_mul_of_pos_left ha_lt hβ_pos]
    have hα1 : α = 1 := by simpa [hβ0] using hsum_one
    ext z i; fin_cases i <;> simp [hP_formula z, hα1, hβ0, mul_comm]
  have heq_imp : ‖a‖ = 1 → ∃ t ∈ Icc (0 : ℝ) 1, P = bidiscCircleLinearRetraction a t :=
    fun ha_eq ↦ by
      let s : ℂ := β * a
      have hαs_one : α + s = 1 := hsum_one
      have hnorm_s : ‖s‖ = ‖β‖ := by simp [s, ha_eq]
      have hnorm_eq_one : ‖α‖ + ‖s‖ = 1 := le_antisymm (hnorm_s ▸ hnorm_sum_le) <| by
        calc (1 : ℝ) = ‖α + s‖ := by rw [hαs_one, norm_one]
          _ ≤ ‖α‖ + ‖s‖ := norm_add_le _ _
      have hre_sum : α.re + s.re = 1 := by
        have h := congrArg Complex.re hαs_one
        simpa using h
      have hα_re_le : α.re ≤ ‖α‖ := Complex.re_le_norm α
      have hs_re_le : s.re ≤ ‖s‖ := Complex.re_le_norm s
      have hα_re_eq : α.re = ‖α‖ := by linarith
      have hα_im_zero : α.im = 0 := by
        have hsq : α.re ^ 2 + α.im ^ 2 = ‖α‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        rw [← hα_re_eq] at hsq
        nlinarith [sq_nonneg α.im]
      let t : ℝ := α.re
      have ht_mem : t ∈ Icc (0 : ℝ) 1 := ⟨by dsimp [t]; rw [hα_re_eq]; exact norm_nonneg α, by
        dsimp [t]; rw [hα_re_eq]; linarith [norm_nonneg s]⟩
      have hα_eq : α = (t : ℂ) := Complex.ext rfl hα_im_zero
      have hβ_eq : β = (1 - (t : ℂ)) * conj a := by
        have hs_eq : s = 1 - (t : ℂ) := by linear_combination hαs_one - hα_eq
        have ha_conj : a * conj a = 1 := by
          rw [Complex.mul_conj', ha_eq]; norm_num
        calc β = β * (a * conj a) := by rw [ha_conj, mul_one]
          _ = s * conj a := by dsimp [s]; ring
          _ = (1 - (t : ℂ)) * conj a := by rw [hs_eq]
      refine ⟨t, ht_mem, ?_⟩
      apply ContinuousLinearMap.ext; intro z
      rw [hP_formula z, bidiscCircleLinearRetraction_apply, hα_eq, hβ_eq]
      ext i; fin_cases i <;> (dsimp; ring)
  exact ⟨hlt_imp, heq_imp, ha.lt_or_eq.imp hlt_imp heq_imp⟩

end BidiscLinearRetracts

/-! ### 3. Two-Dimensional Linear and Holomorphic Retracts of $L_3$ (Theorems 2.3 and 1.1) -/

section LieBallThreeRetracts

private lemma lieNorm_le_of_isLinearRetractionOn {n : ℕ}
    {R : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)}
    (hR : IsLinearRetractionOn (lieBall n) R) (z : EuclideanSpace ℂ (Fin n)) :
    lieNorm (R z) ≤ lieNorm z := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let r : ℝ := lieNorm z + ε
  have hr_pos : 0 < r := add_pos_of_nonneg_of_pos (lieNorm_nonneg z) hε
  have hz_mem : ((r : ℂ)⁻¹ • z) ∈ lieBall n := by
    rw [mem_lieBall_iff_lieNorm, lieNorm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hr_pos.le, inv_mul_lt_iff₀ hr_pos, mul_one]
    dsimp [r]; linarith
  have hRz := mem_lieBall_iff_lieNorm.mp (hR.1 hz_mem)
  rw [map_smul, lieNorm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
    inv_mul_lt_iff₀ hr_pos, mul_one] at hRz
  exact hRz

private lemma idem_of_isLinearRetractionOn_lieBall {n : ℕ}
    {R : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)}
    (hR : IsLinearRetractionOn (lieBall n) R) (z : EuclideanSpace ℂ (Fin n)) :
    R (R z) = R z := by
  let r : ℝ := lieNorm z + 1
  have hr_pos : 0 < r := add_pos_of_nonneg_of_pos (lieNorm_nonneg z) zero_lt_one
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have hz_mem : ((r : ℂ)⁻¹ • z) ∈ lieBall n := by
    rw [mem_lieBall_iff_lieNorm, lieNorm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hr_pos.le, inv_mul_lt_iff₀ hr_pos, mul_one]
    dsimp [r]; linarith
  have hid := hR.2 _ hz_mem
  rw [map_smul, map_smul] at hid
  exact smul_right_injective _ (inv_ne_zero hr_ne) hid

private lemma lieBallLinearIso_trans_apply {n : ℕ}
    (O₁ O₂ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℂ (Fin n)) :
    lieBallLinearIso (O₁.trans O₂) 1 norm_one z =
      lieBallLinearIso O₂ 1 norm_one (lieBallLinearIso O₁ 1 norm_one z) := by
  have hr : reVec (lieBallLinearIso O₁ 1 norm_one z) = O₁ (reVec z) := by
    ext i; simp [lieBallLinearIso_apply_ofLp]
  have hi : imVec (lieBallLinearIso O₁ 1 norm_one z) = O₁ (imVec z) := by
    ext i; simp [lieBallLinearIso_apply_ofLp]
  ext j; simp [lieBallLinearIso_apply_ofLp, hr, hi]

private lemma lieBallLinearIso_symm_apply {n : ℕ}
    (O : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℂ (Fin n)) :
    (lieBallLinearIso O 1 norm_one).symm z = lieBallLinearIso O.symm 1 norm_one z := by
  apply (lieBallLinearIso O 1 norm_one).injective
  rw [(lieBallLinearIso O 1 norm_one).apply_symm_apply, ← lieBallLinearIso_trans_apply]
  ext j; apply Complex.ext <;> simp [lieBallLinearIso_apply_ofLp]

private lemma exists_ortho_last_coord_zero (v : EuclideanSpace ℂ (Fin 3)) :
    ∃ O : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      (lieBallLinearIso O 1 norm_one v).ofLp 2 = 0 := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := Submodule.span ℝ {reVec v, imVec v}
  have hfin_S : Module.finrank ℝ S ≤ 2 := by
    classical
    refine (finrank_span_le_card ({reVec v, imVec v} : Set (EuclideanSpace ℝ (Fin 3)))).trans ?_
    simpa using Finset.card_insert_le (reVec v) {imVec v}
  have hfin_orth : 1 ≤ Module.finrank ℝ Sᗮ := by
    have hsum := Submodule.finrank_add_finrank_orthogonal S
    rw [finrank_euclideanSpace, Fintype.card_fin] at hsum
    omega
  have horth_ne : Sᗮ ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hfin_orth; omega
  obtain ⟨u₃, hu₃_mem, hu₃_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
  let e₃ : EuclideanSpace ℝ (Fin 3) := (‖u₃‖⁻¹ : ℝ) • u₃
  have he₃_mem : e₃ ∈ Sᗮ := Submodule.smul_mem Sᗮ _ hu₃_mem
  have he₃_norm : ‖e₃‖ = 1 := by
    dsimp [e₃]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₃_ne)]
  have hon : Orthonormal ℝ (({2} : Set (Fin 3)).domRestrict fun _ : Fin 3 ↦ e₃) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hi2 : i = 2 := mem_singleton_iff.mp hi
    have hj2 : j = 2 := mem_singleton_iff.mp hj
    subst hi2 hj2
    simp [he₃_norm]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3)) (ι := Fin 3)
    (by simp [finrank_euclideanSpace]) hon
  have hb2 : b 2 = e₃ := hb 2 (mem_singleton 2)
  refine ⟨b.repr, ?_⟩
  have hre0 : (b.repr (reVec v)).ofLp 2 = 0 := by
    rw [OrthonormalBasis.repr_apply_apply, hb2, real_inner_comm]
    exact (Submodule.mem_orthogonal S e₃).mp he₃_mem (reVec v)
      (Submodule.subset_span (mem_insert _ _))
  have him0 : (b.repr (imVec v)).ofLp 2 = 0 := by
    rw [OrthonormalBasis.repr_apply_apply, hb2, real_inner_comm]
    exact (Submodule.mem_orthogonal S e₃).mp he₃_mem (imVec v)
      (Submodule.subset_span (mem_insert_of_mem _ (mem_singleton _)))
  rw [lieBallLinearIso_apply_ofLp, hre0, him0]
  simp

private noncomputable def orthoFlipFirst :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  { toFun := fun x ↦ WithLp.toLp 2 ![-x.ofLp 0, x.ofLp 1, x.ofLp 2]
    invFun := fun x ↦ WithLp.toLp 2 ![-x.ofLp 0, x.ofLp 1, x.ofLp 2]
    map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp; ring
    map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp
    left_inv := fun x ↦ by ext i; fin_cases i <;> simp
    right_inv := fun x ↦ by ext i; fin_cases i <;> simp
    norm_map' := fun x ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
      simp }

private noncomputable def orthoRotFirstTwo {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  { toFun := fun x ↦ WithLp.toLp 2
      ![c * x.ofLp 0 - s * x.ofLp 1, s * x.ofLp 0 + c * x.ofLp 1, x.ofLp 2]
    invFun := fun x ↦ WithLp.toLp 2
      ![c * x.ofLp 0 + s * x.ofLp 1, -s * x.ofLp 0 + c * x.ofLp 1, x.ofLp 2]
    map_add' := fun _ _ ↦ by
      ext i; fin_cases i
      · simp; ring
      · simp; ring
      · simp
    map_smul' := fun _ _ ↦ by
      ext i; fin_cases i
      · simp; ring
      · simp; ring
      · simp
    left_inv := fun x ↦ by
      ext i; fin_cases i
      · dsimp; linear_combination x.ofLp 0 * hcs
      · dsimp; linear_combination x.ofLp 1 * hcs
      · rfl
    right_inv := fun x ↦ by
      ext i; fin_cases i
      · dsimp; linear_combination x.ofLp 0 * hcs
      · dsimp; linear_combination x.ofLp 1 * hcs
      · rfl
    norm_map' := fun x ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
      dsimp
      simp only [sq_abs]
      linear_combination (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) * hcs }

private noncomputable def orthoCyclePerm :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  { toFun := fun x ↦ WithLp.toLp 2 ![x.ofLp 2, x.ofLp 0, x.ofLp 1]
    invFun := fun x ↦ WithLp.toLp 2 ![x.ofLp 1, x.ofLp 2, x.ofLp 0]
    map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
    map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp
    left_inv := fun x ↦ by ext i; fin_cases i <;> simp
    right_inv := fun x ↦ by ext i; fin_cases i <;> simp
    norm_map' := fun x ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
      dsimp; ring }

private noncomputable def truncTwoCLM :
    EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 ![z.ofLp 0, z.ofLp 1]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }

private noncomputable def embedTwoCLM :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ WithLp.toLp 2 ![w.ofLp 0, w.ofLp 1, 0]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }

private lemma range_eq_of_isLinearRetractionOn_lieBall {n : ℕ}
    {V : Submodule ℂ (EuclideanSpace ℂ (Fin n))}
    {R : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)}
    (hR : IsLinearRetractionOn (lieBall n) R)
    (hR_im : R '' lieBall n = (V : Set (EuclideanSpace ℂ (Fin n))) ∩ lieBall n) :
    LinearMap.range (R : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) = V ∧
      ∀ v ∈ V, R v = v := by
  have hidem := idem_of_isLinearRetractionOn_lieBall hR
  have hrange : LinearMap.range R.toLinearMap = V := by
    apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      let r : ℝ := lieNorm z + 1
      have hr_pos : 0 < r := add_pos_of_nonneg_of_pos (lieNorm_nonneg z) zero_lt_one
      have hz_mem : ((r : ℂ)⁻¹ • z) ∈ lieBall n := by
        rw [mem_lieBall_iff_lieNorm, lieNorm_smul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hr_pos.le, inv_mul_lt_iff₀ hr_pos, mul_one]
        dsimp [r]; linarith
      have hRz : R ((r : ℂ)⁻¹ • z) ∈ (V : Set _) ∩ lieBall n :=
        hR_im ▸ mem_image_of_mem R hz_mem
      have hV_mem : (r : ℂ)⁻¹ • R z ∈ V := by rw [← map_smul]; exact hRz.1
      simpa [smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne')] using
        Submodule.smul_mem V (r : ℂ) hV_mem
    · intro v hv
      let r : ℝ := lieNorm v + 1
      have hr_pos : 0 < r := add_pos_of_nonneg_of_pos (lieNorm_nonneg v) zero_lt_one
      have hv_mem : ((r : ℂ)⁻¹ • v) ∈ (V : Set _) ∩ lieBall n := by
        refine ⟨Submodule.smul_mem V _ hv, ?_⟩
        rw [mem_lieBall_iff_lieNorm, lieNorm_smul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hr_pos.le, inv_mul_lt_iff₀ hr_pos, mul_one]
        dsimp [r]; linarith
      have hv_im : ((r : ℂ)⁻¹ • v) ∈ R '' lieBall n := by rw [hR_im]; exact hv_mem
      rcases hv_im with ⟨u, -, hu_eq⟩
      exact ⟨(r : ℂ) • u, (map_smul R _ _).trans (hu_eq ▸ smul_inv_smul₀
        (Complex.ofReal_ne_zero.mpr hr_pos.ne') v)⟩
  exact ⟨hrange, fun v hv ↦ by rcases hrange ▸ hv with ⟨u, rfl⟩; exact hidem u⟩

private lemma conj_isLinearRetractionOn_lieBall {n : ℕ}
    (O : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {V : Submodule ℂ (EuclideanSpace ℂ (Fin n))}
    {R : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)}
    (hR : IsLinearRetractionOn (lieBall n) R)
    (hR_im : R '' lieBall n = (V : Set (EuclideanSpace ℂ (Fin n))) ∩ lieBall n) :
    let U := lieBallLinearIso O 1 norm_one
    let R' := (U : _ →L[ℂ] _).comp (R.comp (U.symm : _ →L[ℂ] _))
    let V' := Submodule.map U.toLinearEquiv.toLinearMap V
    Module.finrank ℂ V' = Module.finrank ℂ V ∧
      IsLinearRetractionOn (lieBall n) R' ∧
      R' '' lieBall n = (V' : Set (EuclideanSpace ℂ (Fin n))) ∩ lieBall n := by
  intro U R' V'
  have hU_mem : ∀ z, U z ∈ lieBall n ↔ z ∈ lieBall n := fun z ↦ by
    rw [mem_lieBall_iff_lieNorm, lieNorm_lieBallLinearIso, ← mem_lieBall_iff_lieNorm]
  have hUsym_mem : ∀ z, U.symm z ∈ lieBall n ↔ z ∈ lieBall n := fun z ↦ by
    rw [← hU_mem (U.symm z), U.apply_symm_apply]
  refine ⟨LinearEquiv.finrank_map_eq U.toLinearEquiv V, ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩,
    Subset.antisymm ?_ ?_⟩
  · exact (hU_mem _).mpr (hR.1 ((hUsym_mem z).mpr hz))
  · dsimp [R']
    rw [U.symm_apply_apply, hR.2 _ ((hUsym_mem z).mpr hz)]
  · rintro _ ⟨z, hz, rfl⟩
    have hRz : R (U.symm z) ∈ (V : Set _) ∩ lieBall n :=
      hR_im ▸ mem_image_of_mem R ((hUsym_mem z).mpr hz)
    exact ⟨⟨R (U.symm z), hRz.1, rfl⟩, (hU_mem _).mpr hRz.2⟩
  · rintro _ ⟨⟨v, hv, rfl⟩, hUv⟩
    have hv_ball : v ∈ lieBall n := (hU_mem v).mp hUv
    have hv_im : v ∈ R '' lieBall n := by rw [hR_im]; exact ⟨hv, hv_ball⟩
    rcases hv_im with ⟨w, hw, rfl⟩
    refine ⟨U w, (hU_mem w).mpr hw, ?_⟩
    dsimp [R']
    rw [U.symm_apply_apply]

private lemma apply_e₃_eq_self_of_ker_snd_eq_zero
    {R : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)}
    {W : Submodule ℂ (EuclideanSpace ℂ (Fin 3))} {k : EuclideanSpace ℂ (Fin 3)}
    (hR_ret : IsLinearRetractionOn (lieBall 3) R) (hW_dim : Module.finrank ℂ W = 2)
    (hrng : LinearMap.range R.toLinearMap = W) (hk_ne : k ≠ 0) (hRk : R k = 0)
    (hk2 : k.ofLp 2 = 0) :
    R (WithLp.toLp 2 ![0, 0, 1]) = WithLp.toLp 2 ![0, 0, 1] := by
  have hker_dim : Module.finrank ℂ (LinearMap.ker R.toLinearMap) = 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker R.toLinearMap
    rw [hrng, hW_dim, finrank_euclideanSpace (𝕜 := ℂ), Fintype.card_fin] at h; omega
  let e₃ : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  have hker_eq : LinearMap.ker R.toLinearMap = ℂ ∙ k :=
    (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (singleton_subset_iff.mpr (LinearMap.mem_ker.mpr hRk)))
      (by rw [finrank_span_singleton hk_ne, hker_dim])).symm
  have hdiff_ker : e₃ - R e₃ ∈ LinearMap.ker R.toLinearMap := by
    rw [LinearMap.mem_ker]; change R (e₃ - R e₃) = 0; rw [map_sub]
    exact sub_eq_zero.mpr (idem_of_isLinearRetractionOn_lieBall hR_ret e₃).symm
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hker_eq ▸ hdiff_ker)
  have hRe₃_2 : (R e₃).ofLp 2 = 1 := by
    have h2 := congrArg (fun z : EuclideanSpace ℂ (Fin 3) ↦ z.ofLp 2) hc
    simp only [PiLp.smul_apply, PiLp.sub_apply, hk2, smul_zero, e₃] at h2
    exact (sub_eq_zero.mp (by simpa using h2.symm)).symm
  have he₃_shilov : e₃ ∈ lieBallShilovBoundary 3 :=
    ⟨1, WithLp.toLp 2 ![0, 0, 1], norm_one, by
      have hsq : ‖(WithLp.toLp 2 ![0, 0, 1] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; norm_num
      nlinarith [norm_nonneg (WithLp.toLp 2 ![0, 0, 1] : EuclideanSpace ℝ (Fin 3))],
      fun j ↦ by fin_cases j <;> simp [e₃]⟩
  have hle_one : ‖R e₃‖ ≤ 1 := (norm_le_lieNorm (R e₃)).trans <|
    (lieNorm_le_of_isLinearRetractionOn hR_ret e₃).trans_eq
      (lieNorm_eq_one_of_mem_lieBallShilovBoundary he₃_shilov).2.2
  have hsq_le : ‖(R e₃).ofLp 0‖ ^ 2 + ‖(R e₃).ofLp 1‖ ^ 2 + 1 ≤ 1 := by
    have h1 : ‖R e₃‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (R e₃)]
    rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hRe₃_2, norm_one, one_pow] at h1
  have h0 : (R e₃).ofLp 0 = 0 := norm_eq_zero.mp (by
    nlinarith [sq_nonneg ‖(R e₃).ofLp 0‖, sq_nonneg ‖(R e₃).ofLp 1‖, norm_nonneg ((R e₃).ofLp 0)])
  have h1 : (R e₃).ofLp 1 = 0 := norm_eq_zero.mp (by
    nlinarith [sq_nonneg ‖(R e₃).ofLp 0‖, sq_nonneg ‖(R e₃).ofLp 1‖, norm_nonneg ((R e₃).ofLp 1)])
  ext j; fin_cases j <;> simp [e₃, h0, h1, hRe₃_2]

private lemma not_norm_lt_one_of_bidiscLinearRetraction
    {R₂ : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)}
    {V₂ : Submodule ℂ (EuclideanSpace ℂ (Fin 3))} {a : ℂ} (ha_lt : ‖a‖ < 1)
    (hR₂ : IsLinearRetractionOn (lieBall 3) R₂) (hdim₂ : Module.finrank ℂ V₂ = 2)
    (hrng₂ : LinearMap.range R₂.toLinearMap = V₂)
    (hR₂_on_S : ∀ z : EuclideanSpace ℂ (Fin 3), z.ofLp 2 = 0 →
      R₂ z = embedTwoCLM (lieBallTwoToBidiscCLE.symm
        (bidiscLinearRetraction a (lieBallTwoToBidiscCLE (truncTwoCLM z))))) :
    False := by
  let k₁ : EuclideanSpace ℂ (Fin 3) := embedTwoCLM (lieBallTwoToBidiscCLE.symm ![(0 : ℂ), 1])
  have hk₁_ne : k₁ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℂ (Fin 3) ↦ z.ofLp 0) h
    simp [k₁, embedTwoCLM, lieBallTwoToBidiscCLE_symm_apply] at h0
  have hR₂_k₁ : R₂ k₁ = 0 := by
    rw [hR₂_on_S k₁ rfl]; dsimp [k₁]
    have htr : truncTwoCLM (embedTwoCLM (lieBallTwoToBidiscCLE.symm ![(0 : ℂ), 1])) =
        lieBallTwoToBidiscCLE.symm ![(0 : ℂ), 1] := by ext i; fin_cases i <;> rfl
    have hp0 : bidiscLinearRetraction a ![0, 1] = 0 := by
      ext i; fin_cases i <;> simp [bidiscLinearRetraction_apply]
    rw [htr, lieBallTwoToBidiscCLE.apply_symm_apply, hp0, map_zero, map_zero]
  have hR₂_e₃ := apply_e₃_eq_self_of_ker_snd_eq_zero hR₂ hdim₂ hrng₂ hk₁_ne hR₂_k₁ rfl
  obtain ⟨u, hu_sq, hu_norm⟩ : ∃ u : ℂ, a * u ^ 2 = -(‖a‖ : ℂ) ∧ ‖u‖ = 1 := by
    by_cases ha0 : a = 0
    · exact ⟨1, by simp [ha0], norm_one⟩
    · refine ⟨Complex.sqrt (-conj a / (‖a‖ : ℂ)), ?_, ?_⟩
      · rw [Complex.sq_sqrt, mul_div_assoc', mul_neg, Complex.mul_conj', sq, neg_div,
          mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha0))]
      · have hsq : ‖Complex.sqrt (-conj a / (‖a‖ : ℂ))‖ ^ 2 = 1 := by
          rw [← norm_pow, Complex.sq_sqrt, norm_div, norm_neg, Complex.norm_conj,
            Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self (norm_ne_zero_iff.mpr ha0)]
        nlinarith [norm_nonneg (Complex.sqrt (-conj a / (‖a‖ : ℂ)))]
  obtain ⟨r, hr_sq⟩ : ∃ r : ℝ, r ^ 2 = 1 / 2 := ⟨Real.sqrt (1 / 2), Real.sq_sqrt (by norm_num)⟩
  let xR : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![r * u.re, r * u.im, r]
  have hxR_norm : ‖xR‖ = 1 := by
    have hu_re_im : u.re ^ 2 + u.im ^ 2 = 1 := by
      have h := Complex.normSq_eq_norm_sq u; rw [hu_norm, one_pow, Complex.normSq_apply] at h
      nlinarith
    have hsq : ‖xR‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; dsimp [xR]; simp only [sq_abs]
      calc (r * u.re) ^ 2 + (r * u.im) ^ 2 + r ^ 2
          = r ^ 2 * (u.re ^ 2 + u.im ^ 2) + r ^ 2 := by ring
        _ = 1 := by rw [hu_re_im, hr_sq]; norm_num
    nlinarith [norm_nonneg xR]
  let x : EuclideanSpace ℂ (Fin 3) :=
    WithLp.toLp 2 ![(xR.ofLp 0 : ℂ), (xR.ofLp 1 : ℂ), (xR.ofLp 2 : ℂ)]
  have hx_shilov : x ∈ lieBallShilovBoundary 3 :=
    ⟨1, xR, norm_one, hxR_norm, fun j ↦ by fin_cases j <;> simp [x]⟩
  have hRx_cl : R₂ x ∈ closure (lieBall 3) := by
    rw [closure_lieBall, Set.mem_ofPred_eq]
    exact (lieNorm_le_of_isLinearRetractionOn hR₂ x).trans_eq
      (lieNorm_eq_one_of_mem_lieBallShilovBoundary hx_shilov).2.2
  have hineq := (mem_closure_lieBall_iff.mp hRx_cl).2
  let x₁₂ : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 ![(r * u.re : ℂ), (r * u.im : ℂ), 0]
  have hx_split : x = x₁₂ + (r : ℂ) • WithLp.toLp 2 ![0, 0, 1] := by
    ext j; fin_cases j <;> simp [x, xR, x₁₂]
  have hx₁₂_phi : lieBallTwoToBidiscCLE (truncTwoCLM x₁₂) = ![(r : ℂ) * u, -(r : ℂ) * conj u] := by
    ext i; fin_cases i
    · simp only [lieBallTwoToBidiscCLE_apply, lieBallTwoToBidisc_def, truncTwoCLM, x₁₂]
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    · simp only [lieBallTwoToBidiscCLE_apply, lieBallTwoToBidisc_def, truncTwoCLM, x₁₂]
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  have hRx_eq : R₂ x = WithLp.toLp 2
      ![(r : ℂ) * u * (1 - a) / 2, -Complex.I * (r : ℂ) * u * (1 + a) / 2, (r : ℂ)] := by
    rw [hx_split, map_add, map_smul, hR₂_e₃, hR₂_on_S x₁₂ rfl, hx₁₂_phi]
    ext j; fin_cases j
    · simp [embedTwoCLM, lieBallTwoToBidiscCLE_symm_apply, bidiscLinearRetraction_apply]; ring
    · simp [embedTwoCLM, lieBallTwoToBidiscCLE_symm_apply, bidiscLinearRetraction_apply]; ring
    · simp [embedTwoCLM]
  have hnorm_Rx : ‖R₂ x‖ ^ 2 = (3 + ‖a‖ ^ 2) / 4 := by
    rw [hRx_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have hpara : ‖(1 - a) / 2‖ ^ 2 + ‖(1 + a) / 2‖ ^ 2 = (1 + ‖a‖ ^ 2) / 2 := by
      simp only [← Complex.normSq_eq_norm_sq, map_div₀, Complex.normSq_apply, Complex.sub_re,
        Complex.sub_im, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
      norm_num; ring
    have h0 : ‖(r : ℂ) * u * (1 - a) / 2‖ ^ 2 = r ^ 2 * ‖(1 - a) / 2‖ ^ 2 := by
      rw [mul_div_assoc, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hu_norm,
        mul_one, mul_pow, sq_abs]
    have h1 : ‖-Complex.I * (r : ℂ) * u * (1 + a) / 2‖ ^ 2 = r ^ 2 * ‖(1 + a) / 2‖ ^ 2 := by
      rw [mul_div_assoc, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, hu_norm, mul_one, mul_pow, sq_abs]
    have h2 : ‖(r : ℂ)‖ ^ 2 = r ^ 2 := by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    rw [h0, h1, h2]
    calc r ^ 2 * ‖(1 - a) / 2‖ ^ 2 + r ^ 2 * ‖(1 + a) / 2‖ ^ 2 + r ^ 2
        = r ^ 2 * (‖(1 - a) / 2‖ ^ 2 + ‖(1 + a) / 2‖ ^ 2) + r ^ 2 := by ring
      _ = (3 + ‖a‖ ^ 2) / 4 := by rw [hpara, hr_sq]; ring
  have hquad_Rx : complexQuadForm (R₂ x) = (((1 + ‖a‖) / 2 : ℝ) : ℂ) := by
    rw [hRx_eq, complexQuadForm_def, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    have hr_c : (r : ℂ) ^ 2 = ((1 / 2 : ℝ) : ℂ) := by rw [← Complex.ofReal_pow, hr_sq]
    calc ((r : ℂ) * u * (1 - a) / 2) ^ 2 + (-Complex.I * (r : ℂ) * u * (1 + a) / 2) ^ 2 +
          (r : ℂ) ^ 2
        = (r : ℂ) ^ 2 * (-(a * u ^ 2) + 1) +
            ((r : ℂ) * u * (1 + a) / 2) ^ 2 * (Complex.I ^ 2 + 1) := by ring
      _ = (((1 + ‖a‖) / 2 : ℝ) : ℂ) := by rw [Complex.I_sq, hr_c, hu_sq]; push_cast; ring
  have hpos : 0 ≤ (1 + ‖a‖) / 2 := by linarith [norm_nonneg a]
  rw [hnorm_Rx, hquad_Rx, Complex.norm_real, Real.norm_of_nonneg hpos] at hineq
  have hgt : 1 < 2 * ((3 + ‖a‖ ^ 2) / 4) - ((1 + ‖a‖) / 2) ^ 2 := by
    linarith [sq_pos_of_pos (sub_pos.mpr ha_lt)]
  linarith

/-- **Classification of two-dimensional linear retracts of $L_3$ (`main.tex:560–573`)**: every
$2$-dimensional complex linear subspace $V \subseteq \mathbb{C}^3$ such that $V \cap L_3$ is a
linear retract of $L_3$ satisfies $\Psi(L_2 \times \{0\}) = V \cap L_3$ for a real-orthogonal
linear automorphism $\Psi = \mathrm{lieBallLinearIso}\,O\,1\,\mathrm{norm\_one}$ of $L_3$. -/
theorem exists_lieBallLinearIso_twoSlice_of_isLinearRetractOn
    {V : Submodule ℂ (EuclideanSpace ℂ (Fin 3))} (hdim : Module.finrank ℂ V = 2)
    (hlin : IsLinearRetractOn (lieBall 3) ((V : Set (EuclideanSpace ℂ (Fin 3))) ∩ lieBall 3)) :
    ∃ O : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      lieBallLinearIso O 1 norm_one '' lieBallTwoSlice =
        (V : Set (EuclideanSpace ℂ (Fin 3))) ∩ lieBall 3 := by
  obtain ⟨R₀, hR₀, hR₀_im⟩ := hlin
  obtain ⟨hrng₀, -⟩ := range_eq_of_isLinearRetractionOn_lieBall hR₀ hR₀_im
  have hker₀_dim : Module.finrank ℂ
      (LinearMap.ker (R₀ : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3))) = 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker
      (R₀ : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3))
    rw [hrng₀, hdim, finrank_euclideanSpace, Fintype.card_fin] at h
    omega
  obtain ⟨v₀, hv₀_ker, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun (hb : LinearMap.ker R₀.toLinearMap = ⊥) ↦ by rw [hb, finrank_bot] at hker₀_dim; omega)
  obtain ⟨O₁, hO₁_zero⟩ := exists_ortho_last_coord_zero v₀
  obtain ⟨hdim₁_raw, hR₁_raw, hR₁_im_raw⟩ := conj_isLinearRetractionOn_lieBall O₁ hR₀ hR₀_im
  let U₁ := lieBallLinearIso O₁ 1 norm_one
  obtain ⟨R₁, hR₁_def⟩ : ∃ R₁ : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3),
      R₁ = U₁.toContinuousLinearMap.comp (R₀.comp U₁.symm.toContinuousLinearMap) := ⟨_, rfl⟩
  let V₁ := Submodule.map U₁.toLinearEquiv.toLinearMap V
  have hdim₁ : Module.finrank ℂ V₁ = Module.finrank ℂ V := hdim₁_raw
  have hR₁ : IsLinearRetractionOn (lieBall 3) R₁ := hR₁_def ▸ hR₁_raw
  have hR₁_im : R₁ '' lieBall 3 = (V₁ : Set _) ∩ lieBall 3 := hR₁_def ▸ hR₁_im_raw
  obtain ⟨hrng₁, hfix₁⟩ := range_eq_of_isLinearRetractionOn_lieBall hR₁ hR₁_im
  let u₁ : EuclideanSpace ℂ (Fin 3) := U₁ v₀
  have hu₁_ne : u₁ ≠ 0 := fun h ↦ hv₀_ne (U₁.injective (by simpa [u₁] using h))
  have hu₁_2 : u₁.ofLp 2 = 0 := hO₁_zero
  have hR₁_u₁ : R₁ u₁ = 0 := by
    have hv₀_zero : R₀ v₀ = 0 := hv₀_ker
    rw [hR₁_def]; dsimp [u₁]; rw [U₁.symm_apply_apply, hv₀_zero, map_zero]
  let π₂ : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] ℂ :=
    { toFun := fun z ↦ z.ofLp 2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let S₁₂ : Submodule ℂ (EuclideanSpace ℂ (Fin 3)) := LinearMap.ker π₂
  have hmem_S₁₂ : ∀ z : EuclideanSpace ℂ (Fin 3), z ∈ S₁₂ ↔ z.ofLp 2 = 0 := fun _ ↦ Iff.rfl
  have hS₁₂_dim : Module.finrank ℂ S₁₂ = 2 := by
    let e : S₁₂ ≃ₗ[ℂ] (Fin 2 → ℂ) :=
      { toFun := fun x ↦ ![x.1.ofLp 0, x.1.ofLp 1]
        invFun := fun w ↦ ⟨WithLp.toLp 2 ![w 0, w 1, 0], rfl⟩
        map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
        map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
        left_inv := fun x ↦ Subtype.ext (by ext i; fin_cases i <;> [rfl; rfl; exact x.2.symm])
        right_inv := fun w ↦ by ext i; fin_cases i <;> rfl }
    exact e.finrank_eq.trans (Module.finrank_fin_fun ℂ)
  have hinf_pos : 1 ≤ Module.finrank ℂ ↥(V₁ ⊓ S₁₂) := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq V₁ S₁₂
    have hle : Module.finrank ℂ ↥(V₁ ⊔ S₁₂) ≤ 3 :=
      (Submodule.finrank_le _).trans_eq (by simp [finrank_euclideanSpace (𝕜 := ℂ)])
    omega
  obtain ⟨u₂, hu₂_mem, hu₂_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun (hb : V₁ ⊓ S₁₂ = ⊥) ↦ by rw [hb, finrank_bot] at hinf_pos; omega)
  have hu₁_S : u₁ ∈ S₁₂ := (hmem_S₁₂ u₁).mpr hu₁_2
  have hu₂_V : u₂ ∈ V₁ := hu₂_mem.1
  have hu₂_S : u₂ ∈ S₁₂ := hu₂_mem.2
  have hdisj_u : Disjoint (ℂ ∙ u₁) (ℂ ∙ u₂) := by
    rw [Submodule.disjoint_def]
    intro x hx₁ hx₂
    obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hx₁
    obtain ⟨c₂, hc₂⟩ := Submodule.mem_span_singleton.mp hx₂
    have hRx : R₁ (c₁ • u₁) = c₁ • u₁ := by
      rw [← hc₂]; exact hfix₁ _ (Submodule.smul_mem V₁ c₂ hu₂_V)
    rw [map_smul, hR₁_u₁, smul_zero] at hRx
    exact hRx.symm
  have hS_eq_sup : (ℂ ∙ u₁) ⊔ (ℂ ∙ u₂) = S₁₂ := by
    apply Submodule.eq_of_le_of_finrank_eq
      (sup_le (Submodule.span_le.mpr (singleton_subset_iff.mpr hu₁_S))
        (Submodule.span_le.mpr (singleton_subset_iff.mpr hu₂_S)))
    have h := Submodule.finrank_sup_add_finrank_inf_eq (ℂ ∙ u₁) (ℂ ∙ u₂)
    rw [hdisj_u.eq_bot, finrank_bot, add_zero, finrank_span_singleton hu₁_ne,
      finrank_span_singleton hu₂_ne] at h
    rw [hS₁₂_dim]; exact h
  have hR₁_maps_S : ∀ z ∈ S₁₂, R₁ z ∈ (ℂ ∙ u₂) := fun z hz ↦ by
    rw [← hS_eq_sup] at hz
    rcases Submodule.mem_sup.mp hz with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hx₁
    obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hx₂
    rw [map_add, map_smul, hR₁_u₁, smul_zero, zero_add, map_smul, hfix₁ u₂ hu₂_V]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u₂)
  let w₂ : Fin 2 → ℂ := lieBallTwoToBidiscCLE (truncTwoCLM u₂)
  have hw₂_ne : w₂ ≠ 0 := fun h ↦ hu₂_ne <| by
    have ht0 : truncTwoCLM u₂ = 0 := lieBallTwoToBidiscCLE.map_eq_zero_iff.mp h
    ext i; fin_cases i
    · exact congrArg (fun q : EuclideanSpace ℂ (Fin 2) ↦ q.ofLp 0) ht0
    · exact congrArg (fun q : EuclideanSpace ℂ (Fin 2) ↦ q.ofLp 1) ht0
    · exact (hmem_S₁₂ u₂).mp hu₂_S
  obtain ⟨O₂, hU₂_S, hw₂'_eq_raw⟩ :
      ∃ O₂ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
        (∀ z : EuclideanSpace ℂ (Fin 3), z ∈ S₁₂ ↔ lieBallLinearIso O₂ 1 norm_one z ∈ S₁₂) ∧
        lieBallTwoToBidiscCLE (truncTwoCLM (lieBallLinearIso O₂ 1 norm_one u₂)) =
          if ‖w₂ 1‖ ≤ ‖w₂ 0‖ then w₂ else ![w₂ 1, w₂ 0] := by
    by_cases hle : ‖w₂ 1‖ ≤ ‖w₂ 0‖
    · refine ⟨LinearIsometryEquiv.refl ℝ _, fun z ↦ ?_, ?_⟩
      · rw [hmem_S₁₂, hmem_S₁₂, lieBallLinearIso_apply_ofLp]; simp [Complex.ext_iff]
      · simp only [hle, ↓reduceIte]; dsimp [w₂]
        congr 2; ext i; apply Complex.ext <;> simp [lieBallLinearIso_apply_ofLp]
    · refine ⟨orthoFlipFirst, fun z ↦ ?_, ?_⟩
      · rw [hmem_S₁₂, hmem_S₁₂, lieBallLinearIso_apply_ofLp]
        simp [orthoFlipFirst, Complex.ext_iff]
      · simp only [hle, ↓reduceIte]; dsimp [w₂]
        ext i; fin_cases i <;> apply Complex.ext <;>
          simp [lieBallTwoToBidiscCLE_apply, lieBallTwoToBidisc_def, truncTwoCLM,
            lieBallLinearIso_apply_ofLp, orthoFlipFirst]
  obtain ⟨hdim₂_raw, hR₂_raw, hR₂_im_raw⟩ := conj_isLinearRetractionOn_lieBall O₂ hR₁ hR₁_im
  let U₂ := lieBallLinearIso O₂ 1 norm_one
  obtain ⟨R₂, hR₂_def⟩ : ∃ R₂ : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3),
      R₂ = U₂.toContinuousLinearMap.comp (R₁.comp U₂.symm.toContinuousLinearMap) := ⟨_, rfl⟩
  let V₂ := Submodule.map U₂.toLinearEquiv.toLinearMap V₁
  have hdim₂ : Module.finrank ℂ V₂ = 2 := hdim₂_raw.trans (hdim₁.trans hdim)
  have hR₂ : IsLinearRetractionOn (lieBall 3) R₂ := hR₂_def ▸ hR₂_raw
  have hR₂_im : R₂ '' lieBall 3 = (V₂ : Set _) ∩ lieBall 3 := hR₂_def ▸ hR₂_im_raw
  obtain ⟨hrng₂, hfix₂⟩ := range_eq_of_isLinearRetractionOn_lieBall hR₂ hR₂_im
  have hU₂sym_S : ∀ z : EuclideanSpace ℂ (Fin 3), z ∈ S₁₂ → U₂.symm z ∈ S₁₂ := fun z hz ↦
    (hU₂_S (U₂.symm z)).mpr (by change U₂ (U₂.symm z) ∈ S₁₂; rwa [U₂.apply_symm_apply])
  let u₂' : EuclideanSpace ℂ (Fin 3) := U₂ u₂
  have hu₂'_V : u₂' ∈ V₂ := ⟨u₂, hu₂_V, rfl⟩
  have hu₂'_S : u₂' ∈ S₁₂ := (hU₂_S u₂).mp hu₂_S
  have hR₂_maps_S : ∀ z ∈ S₁₂, R₂ z ∈ (ℂ ∙ u₂') := fun z hz ↦ by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hR₁_maps_S (U₂.symm z) (hU₂sym_S z hz))
    refine Submodule.mem_span_singleton.mpr ⟨c, ?_⟩
    rw [hR₂_def]; dsimp [u₂']
    rw [← hc, map_smul]
  let w₂' : Fin 2 → ℂ := lieBallTwoToBidiscCLE (truncTwoCLM u₂')
  have hw₂'_rel : ‖w₂' 1‖ ≤ ‖w₂' 0‖ ∧ w₂' 0 ≠ 0 := by
    have hw₂'_eq : w₂' = if ‖w₂ 1‖ ≤ ‖w₂ 0‖ then w₂ else ![w₂ 1, w₂ 0] := hw₂'_eq_raw
    rw [hw₂'_eq]
    split_ifs with hle
    · refine ⟨hle, fun h0 ↦ hw₂_ne ?_⟩
      have h1 : w₂ 1 = 0 := norm_le_zero_iff.mp (hle.trans (by simp [h0]))
      ext i; fin_cases i <;> assumption
    · push Not at hle
      refine ⟨hle.le, fun h1 ↦ ?_⟩
      simp only [Matrix.cons_val_zero] at h1
      rw [h1, norm_zero] at hle
      linarith [norm_nonneg (w₂ 0)]
  let a : ℂ := w₂' 1 / w₂' 0
  have ha_le : ‖a‖ ≤ 1 := by
    dsimp [a]; rw [norm_div]
    exact (div_le_one (norm_pos_iff.mpr hw₂'_rel.2)).mpr hw₂'_rel.1
  have hw₂'_span : (ℂ ∙ w₂') = (ℂ ∙ ![(1 : ℂ), a]) := by
    apply le_antisymm
    · rw [Submodule.span_le, singleton_subset_iff, SetLike.mem_coe, Submodule.mem_span_singleton]
      refine ⟨w₂' 0, ?_⟩
      ext i; fin_cases i <;> [simp; simp [a, mul_div_cancel₀ _ hw₂'_rel.2]]
    · rw [Submodule.span_le, singleton_subset_iff, SetLike.mem_coe, Submodule.mem_span_singleton]
      refine ⟨(w₂' 0)⁻¹, ?_⟩
      ext i; fin_cases i <;> [simp [inv_mul_cancel₀ hw₂'_rel.2]; simp [a, div_eq_inv_mul]]
  let P₂ : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
    lieBallTwoToBidiscCLE.toContinuousLinearMap.comp
      (truncTwoCLM.comp (R₂.comp
        (embedTwoCLM.comp lieBallTwoToBidiscCLE.symm.toContinuousLinearMap)))
  have hembed_S : ∀ q : EuclideanSpace ℂ (Fin 2), embedTwoCLM q ∈ S₁₂ := fun _ ↦ rfl
  have hembed_trunc : ∀ z ∈ S₁₂, embedTwoCLM (truncTwoCLM z) = z := fun z hz ↦ by
    ext i; fin_cases i <;> [rfl; rfl; exact ((hmem_S₁₂ z).mp hz).symm]
  have htrunc_embed : ∀ q : EuclideanSpace ℂ (Fin 2), truncTwoCLM (embedTwoCLM q) = q := fun q ↦ by
    ext i; fin_cases i <;> rfl
  have hembed_lieNorm : ∀ q : EuclideanSpace ℂ (Fin 2), lieNorm (embedTwoCLM q) = lieNorm q := by
    intro q
    have hn : ‖embedTwoCLM q‖ ^ 2 = ‖q‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
        Fin.sum_univ_two]
      simp [embedTwoCLM]
    have hq : complexQuadForm (embedTwoCLM q) = complexQuadForm q := by
      rw [complexQuadForm_def, complexQuadForm_def, Fin.sum_univ_three, Fin.sum_univ_two]
      simp [embedTwoCLM]
    have hn' : ‖embedTwoCLM q‖ = ‖q‖ := by nlinarith [norm_nonneg (embedTwoCLM q), norm_nonneg q]
    rw [lieNorm_def, lieNorm_def, hn', hq]
  have hP₂_ret : IsLinearRetractionOn (ball (0 : Fin 2 → ℂ) 1) P₂ := by
    refine ⟨fun w hw ↦ ?_, fun w _ ↦ ?_⟩
    · let q := lieBallTwoToBidiscCLE.symm w
      have hq_ball : q ∈ lieBall 2 := by
        rw [← mem_ball_lieBallTwoToBidisc_iff, ← lieBallTwoToBidiscCLE_apply,
          lieBallTwoToBidiscCLE.apply_symm_apply]
        exact hw
      have heq_ball : embedTwoCLM q ∈ lieBall 3 := by
        rw [mem_lieBall_iff_lieNorm, hembed_lieNorm]
        exact mem_lieBall_iff_lieNorm.mp hq_ball
      have hR_mem : R₂ (embedTwoCLM q) ∈ lieBall 3 := hR₂.1 heq_ball
      have hR_S : R₂ (embedTwoCLM q) ∈ S₁₂ :=
        (Submodule.span_le.mpr (singleton_subset_iff.mpr hu₂'_S)) (hR₂_maps_S _ (hembed_S q))
      have htr_ball : truncTwoCLM (R₂ (embedTwoCLM q)) ∈ lieBall 2 := by
        rw [mem_lieBall_iff_lieNorm, ← hembed_lieNorm, hembed_trunc _ hR_S]
        exact mem_lieBall_iff_lieNorm.mp hR_mem
      dsimp [P₂, q] at htr_ball ⊢; rw [lieBallTwoToBidiscCLE_apply]
      exact mem_ball_lieBallTwoToBidisc_iff.mpr htr_ball
    · let z := embedTwoCLM (lieBallTwoToBidiscCLE.symm w)
      have hRz_S : R₂ z ∈ S₁₂ :=
        (Submodule.span_le.mpr (singleton_subset_iff.mpr hu₂'_S)) (hR₂_maps_S z (hembed_S _))
      dsimp [P₂]
      rw [lieBallTwoToBidiscCLE.symm_apply_apply, hembed_trunc (R₂ z) hRz_S,
        idem_of_isLinearRetractionOn_lieBall hR₂ z]
  have hP₂_range : LinearMap.range (P₂ : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) = ℂ ∙ ![(1 : ℂ), a] := by
    rw [← hw₂'_span]
    apply le_antisymm
    · rintro _ ⟨w, rfl⟩
      obtain ⟨c, hc⟩ :=
        Submodule.mem_span_singleton.mp (hR₂_maps_S _ (hembed_S (lieBallTwoToBidiscCLE.symm w)))
      refine Submodule.mem_span_singleton.mpr ⟨c, ?_⟩
      dsimp [P₂, w₂']
      rw [← hc, map_smul, map_smul]
    · rw [Submodule.span_le, singleton_subset_iff, SetLike.mem_coe]
      refine ⟨w₂', ?_⟩
      dsimp [P₂, w₂']
      rw [lieBallTwoToBidiscCLE.symm_apply_apply, hembed_trunc u₂' hu₂'_S, hfix₂ u₂' hu₂'_V]
  have hR₂_on_S : ∀ z ∈ S₁₂, R₂ z =
      embedTwoCLM (lieBallTwoToBidiscCLE.symm (P₂ (lieBallTwoToBidiscCLE (truncTwoCLM z)))) :=
    fun z hz ↦ by
      have hRz_S : R₂ z ∈ S₁₂ :=
        (Submodule.span_le.mpr (singleton_subset_iff.mpr hu₂'_S)) (hR₂_maps_S z hz)
      dsimp [P₂]
      rw [lieBallTwoToBidiscCLE.symm_apply_apply, lieBallTwoToBidiscCLE.symm_apply_apply,
        hembed_trunc z hz, hembed_trunc (R₂ z) hRz_S]
  obtain ⟨hcase_lt, hcase_eq, -⟩ :=
    bidisc_rank_one_linearRetraction_classification ha_le hP₂_ret hP₂_range
  rcases ha_le.lt_or_eq with ha_lt | ha_eq
  · exfalso
    have hP₂_eq := hcase_lt ha_lt
    exact not_norm_lt_one_of_bidiscLinearRetraction ha_lt hR₂ hdim₂ hrng₂ fun z hz ↦ by
      rw [hR₂_on_S z ((hmem_S₁₂ z).mpr hz), hP₂_eq]
  · obtain ⟨t, -, hP₂_eq⟩ := hcase_eq ha_eq
    obtain ⟨μ, hμ_sq⟩ : ∃ μ : ℂ, μ ^ 2 = a := ⟨Complex.sqrt a, Complex.sq_sqrt a⟩
    have hμ_norm : ‖μ‖ = 1 := by
      have hsq : ‖μ‖ ^ 2 = 1 := by rw [← norm_pow, hμ_sq, ha_eq]
      nlinarith [norm_nonneg μ]
    have hcs : μ.re ^ 2 + μ.im ^ 2 = 1 := by
      have h := Complex.normSq_eq_norm_sq μ
      rw [hμ_norm, one_pow, Complex.normSq_apply] at h
      nlinarith
    obtain ⟨O₃', hU₃_phi⟩ : ∃ O₃' : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
        ∀ q : EuclideanSpace ℂ (Fin 2),
          lieBallLinearIso O₃' 1 norm_one (embedTwoCLM q) ∈ S₁₂ ∧
          lieBallTwoToBidiscCLE (truncTwoCLM (lieBallLinearIso O₃' 1 norm_one (embedTwoCLM q))) =
            ![μ * lieBallTwoToBidiscCLE q 0, conj μ * lieBallTwoToBidiscCLE q 1] := by
      refine ⟨orthoRotFirstTwo hcs, fun q ↦ ⟨by simp [hmem_S₁₂, lieBallLinearIso_apply_ofLp,
        orthoRotFirstTwo, embedTwoCLM], ?_⟩⟩
      ext i; fin_cases i <;>
      · simp only [lieBallTwoToBidiscCLE_apply, lieBallTwoToBidisc_def, truncTwoCLM,
          orthoRotFirstTwo, embedTwoCLM, Matrix.cons_val_zero, Matrix.cons_val_one]
        apply Complex.ext <;>
          simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im] <;> ring
    obtain ⟨hdim₃_raw, hR₃_raw, hR₃_im_raw⟩ := conj_isLinearRetractionOn_lieBall O₃' hR₂ hR₂_im
    let U₃ := lieBallLinearIso O₃' 1 norm_one
    obtain ⟨R₃, hR₃_def⟩ : ∃ R₃ : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3),
        R₃ = U₃.toContinuousLinearMap.comp (R₂.comp U₃.symm.toContinuousLinearMap) := ⟨_, rfl⟩
    let V₃ := Submodule.map U₃.toLinearEquiv.toLinearMap V₂
    have hdim₃ : Module.finrank ℂ V₃ = 2 := hdim₃_raw.trans hdim₂
    have hR₃ : IsLinearRetractionOn (lieBall 3) R₃ := hR₃_def ▸ hR₃_raw
    have hR₃_im : R₃ '' lieBall 3 = (V₃ : Set _) ∩ lieBall 3 := hR₃_def ▸ hR₃_im_raw
    obtain ⟨hrng₃, -⟩ := range_eq_of_isLinearRetractionOn_lieBall hR₃ hR₃_im
    have hμ_conj : conj μ * μ = 1 := by
      rw [Complex.conj_mul', hμ_norm]; norm_num
    let v_diag := U₃ (embedTwoCLM (lieBallTwoToBidiscCLE.symm ![(1 : ℂ), a]))
    have hv_diag_V₃ : v_diag ∈ V₃ := by
      have hmem_sp : (![(1 : ℂ), a] : Fin 2 → ℂ) ∈ (ℂ ∙ w₂') :=
        hw₂'_span ▸ Submodule.mem_span_singleton_self _
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem_sp
      have heq : embedTwoCLM (lieBallTwoToBidiscCLE.symm ![(1 : ℂ), a]) = c • u₂' := by
        rw [← hc, map_smul, map_smul]; dsimp [w₂']
        rw [lieBallTwoToBidiscCLE.symm_apply_apply, hembed_trunc u₂' hu₂'_S]
      exact ⟨_, heq ▸ Submodule.smul_mem V₂ c hu₂'_V, rfl⟩
    have hv_diag_eq : v_diag = μ • WithLp.toLp 2 ![0, -Complex.I, 0] := by
      obtain ⟨hv_S, hv_phi⟩ := hU₃_phi (lieBallTwoToBidiscCLE.symm ![(1 : ℂ), a])
      rw [lieBallTwoToBidiscCLE.apply_symm_apply] at hv_phi
      have hv_phi' : lieBallTwoToBidiscCLE (truncTwoCLM v_diag) = ![μ, μ] := by
        rw [hv_phi, ← hμ_sq]; ext i; fin_cases i <;> [simp; simp [sq, ← mul_assoc, hμ_conj]]
      have htr : truncTwoCLM v_diag = lieBallTwoToBidiscCLE.symm ![μ, μ] :=
        lieBallTwoToBidiscCLE.injective (by rw [hv_phi', lieBallTwoToBidiscCLE.apply_symm_apply])
      rw [← hembed_trunc v_diag hv_S, htr]
      ext j; fin_cases j <;> simp [embedTwoCLM, lieBallTwoToBidiscCLE_symm_apply]; ring
    have hv_e₁_V₃ : (WithLp.toLp 2 ![0, 1, 0] : EuclideanSpace ℂ (Fin 3)) ∈ V₃ := by
      have hμ_ne : μ ≠ 0 := norm_pos_iff.mp (hμ_norm ▸ zero_lt_one)
      have hmem := Submodule.smul_mem V₃ (Complex.I * μ⁻¹) hv_diag_V₃
      have hc : Complex.I * μ⁻¹ * μ * (-Complex.I) = 1 := by
        rw [mul_assoc Complex.I, inv_mul_cancel₀ hμ_ne, mul_one, mul_neg, ← sq, Complex.I_sq,
          neg_neg]
      have hsc : (Complex.I * μ⁻¹) • v_diag = WithLp.toLp 2 ![0, 1, 0] := by
        rw [hv_diag_eq, smul_smul]; ext j; fin_cases j <;> simp [hc]
      rwa [hsc] at hmem
    let k₂ : EuclideanSpace ℂ (Fin 3) :=
      U₃ (embedTwoCLM (lieBallTwoToBidiscCLE.symm ![1 - (t : ℂ), -((t : ℂ) * a)]))
    have hk₂_ne : k₂ ≠ 0 := fun h ↦ by
      have h0 : (lieBallTwoToBidiscCLE.symm ![1 - (t : ℂ), -((t : ℂ) * a)] : _) = 0 := by
        have he0 : embedTwoCLM (lieBallTwoToBidiscCLE.symm ![1 - (t : ℂ), -((t : ℂ) * a)]) = 0 :=
          U₃.injective (by simpa [k₂] using h)
        simpa [htrunc_embed] using congrArg truncTwoCLM he0
      have hp0 : (![1 - (t : ℂ), -((t : ℂ) * a)] : Fin 2 → ℂ) = 0 :=
        lieBallTwoToBidiscCLE.symm.injective (by simpa using h0)
      have ht1 : (t : ℂ) = 1 := (sub_eq_zero.mp (by simpa using congrFun hp0 0)).symm
      have ht0' : -((t : ℂ) * a) = 0 := congrFun hp0 1
      rw [ht1, one_mul, neg_eq_zero] at ht0'
      simp [ht0'] at ha_eq
    have hR₃_k₂ : R₃ k₂ = 0 := by
      rw [hR₃_def]; dsimp [k₂]
      rw [U₃.symm_apply_apply, hR₂_on_S _ (hembed_S _), htrunc_embed,
        lieBallTwoToBidiscCLE.apply_symm_apply, hP₂_eq]
      have hconj_a : conj a * a = 1 := by rw [Complex.conj_mul', ha_eq]; norm_num
      have hp_zero : bidiscCircleLinearRetraction a t ![1 - (t : ℂ), -((t : ℂ) * a)] = 0 := by
        have hw0 : (t : ℂ) * (1 - (t : ℂ)) + (1 - (t : ℂ)) * conj a * -((t : ℂ) * a) = 0 := by
          linear_combination (-(1 - (t : ℂ)) * (t : ℂ)) * hconj_a
        ext i; fin_cases i
        · exact hw0
        · change a * ((t : ℂ) * (1 - (t : ℂ)) + (1 - (t : ℂ)) * conj a * -((t : ℂ) * a)) = 0
          rw [hw0, mul_zero]
      rw [hp_zero, map_zero, map_zero, map_zero]
    have hk₂_2 : k₂.ofLp 2 = 0 := (hmem_S₁₂ k₂).mp (hU₃_phi _).1
    have hR₃_e₃ := apply_e₃_eq_self_of_ker_snd_eq_zero hR₃ hdim₃ hrng₃ hk₂_ne hR₃_k₂ hk₂_2
    have hv_e₂_V₃ : (WithLp.toLp 2 ![0, 0, 1] : EuclideanSpace ℂ (Fin 3)) ∈ V₃ := by
      rw [← hrng₃]; exact ⟨WithLp.toLp 2 ![0, 0, 1], hR₃_e₃⟩
    let π₀ : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] ℂ :=
      { toFun := fun z ↦ z.ofLp 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let S₀ : Submodule ℂ (EuclideanSpace ℂ (Fin 3)) := LinearMap.ker π₀
    have hS₀_le : S₀ ≤ V₃ := fun z hz ↦ by
      have hz0 : z.ofLp 0 = 0 := hz
      have hdecomp : z = z.ofLp 1 • WithLp.toLp 2 ![0, 1, 0] +
          z.ofLp 2 • WithLp.toLp 2 ![0, 0, 1] := by
        ext j; fin_cases j <;> simp [hz0]
      rw [hdecomp]
      exact Submodule.add_mem V₃ (Submodule.smul_mem V₃ _ hv_e₁_V₃)
        (Submodule.smul_mem V₃ _ hv_e₂_V₃)
    have hS₀_dim : Module.finrank ℂ S₀ = 2 := by
      let e : S₀ ≃ₗ[ℂ] (Fin 2 → ℂ) :=
        { toFun := fun x ↦ ![x.1.ofLp 1, x.1.ofLp 2]
          invFun := fun w ↦ ⟨WithLp.toLp 2 ![0, w 0, w 1], rfl⟩
          map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
          map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
          left_inv := fun x ↦ Subtype.ext (by ext i; fin_cases i <;> [exact x.2.symm; rfl; rfl])
          right_inv := fun w ↦ by ext i; fin_cases i <;> rfl }
      exact e.finrank_eq.trans (Module.finrank_fin_fun ℂ)
    have hV₃_eq : V₃ = S₀ :=
      (Submodule.eq_of_le_of_finrank_eq hS₀_le (hS₀_dim.trans hdim₃.symm)).symm
    let U_perm := lieBallLinearIso orthoCyclePerm 1 norm_one
    have hperm_slice : U_perm '' lieBallTwoSlice =
        (S₀ : Set (EuclideanSpace ℂ (Fin 3))) ∩ lieBall 3 := by
      have hslice_iff : ∀ z : EuclideanSpace ℂ (Fin 3),
          z ∈ lieBallTwoSlice ↔ z ∈ lieBall 3 ∧ z.ofLp 2 = 0 := fun z ↦ by
        rw [lieBallTwoSlice_def, Set.mem_ofPred_eq]
        refine and_congr_left fun hz0 ↦ ?_
        have hnorm_eq : lieNorm (WithLp.toLp 2
            (fun i : Fin 2 ↦ z.ofLp ⟨i.val, by omega⟩)) = lieNorm z := by
          have hn : ‖(WithLp.toLp 2 (fun i : Fin 2 ↦ z.ofLp ⟨i.val, by omega⟩) :
              EuclideanSpace ℂ (Fin 2))‖ ^ 2 = ‖z‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
              Fin.sum_univ_three, hz0]
            simp
          have hq : complexQuadForm (WithLp.toLp 2
              (fun i : Fin 2 ↦ z.ofLp ⟨i.val, by omega⟩)) = complexQuadForm z := by
            rw [complexQuadForm_def, complexQuadForm_def, Fin.sum_univ_two, Fin.sum_univ_three,
              hz0]
            simp
          have hn' : ‖(WithLp.toLp 2 (fun i : Fin 2 ↦ z.ofLp ⟨i.val, by omega⟩) :
              EuclideanSpace ℂ (Fin 2))‖ = ‖z‖ := by
            nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin 2 ↦ z.ofLp ⟨i.val, by omega⟩) :
              EuclideanSpace ℂ (Fin 2)), norm_nonneg z]
          rw [lieNorm_def, lieNorm_def, hn', hq]
        rw [mem_lieBall_iff_lieNorm, mem_lieBall_iff_lieNorm, hnorm_eq]
      ext z
      refine ⟨?_, fun ⟨hz0, hz_ball⟩ ↦ ?_⟩
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨hw_ball, hw2⟩ := (hslice_iff w).mp hw
        refine ⟨?_, ?_⟩
        · change (U_perm w).ofLp 0 = 0
          simp [U_perm, lieBallLinearIso_apply_ofLp, orthoCyclePerm, hw2]
        · rw [mem_lieBall_iff_lieNorm, lieNorm_lieBallLinearIso]
          exact mem_lieBall_iff_lieNorm.mp hw_ball
      · refine ⟨U_perm.symm z, (hslice_iff _).mpr ⟨?_, ?_⟩, U_perm.apply_symm_apply z⟩
        · rw [mem_lieBall_iff_lieNorm, ← lieNorm_lieBallLinearIso orthoCyclePerm 1 norm_one,
            U_perm.apply_symm_apply]
          exact mem_lieBall_iff_lieNorm.mp hz_ball
        · have hz0' : z.ofLp 0 = 0 := hz0
          have hsym (x : _) : (orthoCyclePerm.symm x).ofLp 2 = x.ofLp 0 := rfl
          dsimp only [U_perm]
          rw [lieBallLinearIso_symm_apply, lieBallLinearIso_apply_ofLp, hsym, hsym]
          simp [hz0']
    let O_tot : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      orthoCyclePerm.trans (O₃'.symm.trans (O₂.symm.trans O₁.symm))
    refine ⟨O_tot, ?_⟩
    have hcomp_iso : (lieBallLinearIso O_tot 1 norm_one :
        EuclideanSpace ℂ (Fin 3) → EuclideanSpace ℂ (Fin 3)) =
        U₁.symm ∘ U₂.symm ∘ U₃.symm ∘ U_perm := by
      funext z
      dsimp only [Function.comp_apply, O_tot, U₁, U₂, U₃, U_perm]
      rw [lieBallLinearIso_symm_apply, lieBallLinearIso_symm_apply, lieBallLinearIso_symm_apply,
        ← lieBallLinearIso_trans_apply, ← lieBallLinearIso_trans_apply,
        ← lieBallLinearIso_trans_apply]
    rw [hcomp_iso, image_comp, image_comp, image_comp, hperm_slice, ← hV₃_eq]
    have himg_step : ∀ {L : EuclideanSpace ℂ (Fin 3) ≃L[ℂ] EuclideanSpace ℂ (Fin 3)}
        {W : Submodule ℂ (EuclideanSpace ℂ (Fin 3))},
        (∀ z, L z ∈ lieBall 3 ↔ z ∈ lieBall 3) →
        L.symm '' ((Submodule.map L.toLinearEquiv.toLinearMap W : Set _) ∩ lieBall 3) =
          (W : Set _) ∩ lieBall 3 := fun {L W} hL ↦ by
      ext z
      refine ⟨?_, fun ⟨hzW, hzB⟩ ↦ ⟨L z, ⟨⟨z, hzW, rfl⟩, (hL z).mpr hzB⟩, L.symm_apply_apply z⟩⟩
      rintro ⟨_, ⟨⟨w, hw, rfl⟩, hLw⟩, rfl⟩
      change L.symm (L w) ∈ (W : Set _) ∩ lieBall 3
      rw [L.symm_apply_apply]
      exact ⟨hw, (hL w).mp hLw⟩
    have hL_ball : ∀ O : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
        ∀ z, lieBallLinearIso O 1 norm_one z ∈ lieBall 3 ↔ z ∈ lieBall 3 := fun O z ↦ by
      rw [mem_lieBall_iff_lieNorm, lieNorm_lieBallLinearIso, ← mem_lieBall_iff_lieNorm]
    rw [himg_step (hL_ball O₃'), himg_step (hL_ball O₂), himg_step (hL_ball O₁)]

/-- **Theorem 2.3 (`\label{l3retract2dim}`, precise automorphism form, `main.tex:372, 553–555`)**:
every two-dimensional holomorphic retract $M$ of $L_3$ equals $\Phi(L_2 \times \{0\})$ for some
holomorphic automorphism $\Phi$ of $L_3$. -/
theorem lieBall_three_two_dim_retract_eq_automorphism_image
    {M : Set (EuclideanSpace ℂ (Fin 3))}
    (hM : IsHolomorphicRetract (lieBall 3) M) (hM_sub : IsComplexSubmanifold 2 M) :
    ∃ Φ : EuclideanSpace ℂ (Fin 3) → EuclideanSpace ℂ (Fin 3),
      Complex.IsBiholomorphicOn Φ (lieBall 3) (lieBall 3) ∧ Φ '' lieBallTwoSlice = M := by
  obtain ⟨w₀, hw₀⟩ := hM_sub.1.nonempty
  have hw₀_D : w₀ ∈ lieBall 3 := hM.subset hw₀
  let Ψ := lieBallThreeMobius w₀
  have hΨ_bihol : Complex.IsBiholomorphicOn Ψ (lieBall 3) (lieBall 3) :=
    isBiholomorphicOn_lieBallThreeMobius hw₀_D
  let M₀ := Ψ '' M
  have hM₀_ret : IsHolomorphicRetract (lieBall 3) M₀ := hM.image_of_isBiholomorphicOn hΨ_bihol
  have hM₀_sub : IsComplexSubmanifold 2 M₀ :=
    hM.isComplexSubmanifold_image_of_isBiholomorphicOn (isOpen_lieBall 3) (isOpen_lieBall 3)
      (isConnected_lieBall 3) hΨ_bihol hM_sub
  have h0_M₀ : (0 : EuclideanSpace ℂ (Fin 3)) ∈ M₀ := ⟨w₀, hw₀, lieBallThreeMobius_self w₀⟩
  have hlin_V₀ : IsLinearRetractOn (lieBall 3)
      ((tangentSpaceAt M₀ 0 : Set _) ∩ lieBall 3) := by
    have hind := kobayashiIndicatrix_zero_eq_self_of_balanced_convex (isOpen_lieBall 3)
      (balanced_lieBall 3) (convex_lieBall 3) (zero_mem_lieBall 3)
    simpa [hind] using
      hM₀_ret.isLinearRetractOn_kobayashiIndicatrix isLempertDomain_lieBall_three h0_M₀
  obtain ⟨O, hO_slice⟩ := exists_lieBallLinearIso_twoSlice_of_isLinearRetractOn
    (hM₀_sub.finrank_tangentSpaceAt h0_M₀) hlin_V₀
  let U := lieBallLinearIso O 1 norm_one
  have hU_mem : ∀ z, U z ∈ lieBall 3 ↔ z ∈ lieBall 3 := fun z ↦ by
    rw [mem_lieBall_iff_lieNorm, lieNorm_lieBallLinearIso, ← mem_lieBall_iff_lieNorm]
  have hU_symm_bihol : Complex.IsBiholomorphicOn U.symm (lieBall 3) (lieBall 3) :=
    Complex.IsBiholomorphicOn.of_inv U.symm.differentiable.differentiableOn
      U.differentiable.differentiableOn
      (fun y hy ↦ by rw [← hU_mem, U.apply_symm_apply]; exact hy)
      (fun z hz ↦ (hU_mem z).mpr hz)
      (fun y _ ↦ U.apply_symm_apply y) (fun z _ ↦ U.symm_apply_apply z)
  let M' := U.symm '' M₀
  have hM'_ret : IsHolomorphicRetract (lieBall 3) M' :=
    hM₀_ret.image_of_isBiholomorphicOn hU_symm_bihol
  have hM'_sub : M' ⊆ lieBall 3 := hM'_ret.subset
  have h0_M' : (0 : EuclideanSpace ℂ (Fin 3)) ∈ M' := ⟨0, h0_M₀, map_zero U.symm⟩
  obtain ⟨F', hF', hF'_eq⟩ := hM'_ret
  have htan_M' : (tangentSpaceAt M' 0 : Set _) ∩ lieBall 3 = lieBallTwoSlice := by
    obtain ⟨R_V₀, hR_V₀, hR_V₀_im⟩ := hlin_V₀
    let R' : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
      U.symm.toContinuousLinearMap.comp (R_V₀.comp U.toContinuousLinearMap)
    have hR'_im : R' '' lieBall 3 = lieBallTwoSlice := by
      ext z
      refine ⟨?_, fun hz ↦ ?_⟩
      · rintro ⟨w, hw, rfl⟩
        have hRw : R_V₀ (U w) ∈ (tangentSpaceAt M₀ 0 : Set _) ∩ lieBall 3 :=
          hR_V₀_im ▸ mem_image_of_mem R_V₀ ((hU_mem w).mpr hw)
        rw [← hO_slice] at hRw
        rcases hRw with ⟨s, hs, hs_eq⟩
        dsimp [R']
        rw [← hs_eq, U.symm_apply_apply]
        exact hs
      · have hUz : U z ∈ R_V₀ '' lieBall 3 := by
          rw [hR_V₀_im, ← hO_slice]; exact mem_image_of_mem U hz
        rcases hUz with ⟨w, hw, hw_eq⟩
        refine ⟨U.symm w, ?_, ?_⟩
        · rw [← hU_mem, U.apply_symm_apply]; exact hw
        · dsimp [R']
          rw [U.apply_symm_apply, hw_eq, U.symm_apply_apply]
    obtain ⟨F₀, hF₀, hF₀_eq⟩ := hM₀_ret
    have hF'_alt_eq : (U.symm ∘ F₀ ∘ U) '' lieBall 3 = M' := by
      ext z
      refine ⟨?_, ?_⟩
      · rintro ⟨w, hw, rfl⟩
        exact mem_image_of_mem U.symm (hF₀_eq ▸ mem_image_of_mem F₀ ((hU_mem w).mpr hw))
      · rintro ⟨_, hwM₀, rfl⟩
        rw [← hF₀_eq] at hwM₀
        rcases hwM₀ with ⟨w, hw, rfl⟩
        exact ⟨U.symm w, by rw [← hU_mem, U.apply_symm_apply]; exact hw,
          by simp [U.apply_symm_apply]⟩
    have hF'_alt : IsHolomorphicRetraction (lieBall 3) (U.symm ∘ F₀ ∘ U) :=
      ⟨U.symm.differentiable.differentiableOn.comp
        (hF₀.1.comp U.differentiable.differentiableOn fun w hw ↦ (hU_mem w).mpr hw)
        (mapsTo_univ _ _),
        fun w hw ↦ by
          change U.symm (F₀ (U w)) ∈ lieBall 3
          rw [← hU_mem, U.apply_symm_apply]
          exact hF₀.2.1 ((hU_mem w).mpr hw),
        fun w hw ↦ by
          dsimp
          rw [U.apply_symm_apply, hF₀.2.2 _ ((hU_mem w).mpr hw)]⟩
    have htan_map : tangentSpaceAt M' 0 =
        Submodule.map U.symm.toLinearEquiv.toLinearMap (tangentSpaceAt M₀ 0) := by
      have h0_im' : (0 : EuclideanSpace ℂ (Fin 3)) ∈ (U.symm ∘ F₀ ∘ U) '' lieBall 3 :=
        hF'_alt_eq.symm ▸ h0_M'
      have h0_im₀ : (0 : EuclideanSpace ℂ (Fin 3)) ∈ F₀ '' lieBall 3 := hF₀_eq.symm ▸ h0_M₀
      rw [← hF'_alt_eq, ← hF₀_eq, hF'_alt.tangentSpaceAt_eq_range_fderiv (isOpen_lieBall 3) h0_im',
        hF₀.tangentSpaceAt_eq_range_fderiv (isOpen_lieBall 3) h0_im₀]
      have hder : fderiv ℂ (U.symm ∘ F₀ ∘ U) 0 =
          U.symm.toContinuousLinearMap.comp ((fderiv ℂ F₀ 0).comp U.toContinuousLinearMap) := by
        have h1 : HasFDerivAt U U.toContinuousLinearMap 0 := U.hasFDerivAt
        have h2 : HasFDerivAt F₀ (fderiv ℂ F₀ 0) (U 0) := by
          rw [map_zero]; exact (hF₀.1.differentiableAt
            ((isOpen_lieBall 3).mem_nhds (zero_mem_lieBall 3))).hasFDerivAt
        have h3 : HasFDerivAt U.symm U.symm.toContinuousLinearMap (F₀ (U 0)) := U.symm.hasFDerivAt
        exact (h3.comp 0 (h2.comp 0 h1)).fderiv
      rw [hder]
      ext y
      simp only [LinearMap.mem_range, Submodule.mem_map, ContinuousLinearMap.coe_coe,
        ContinuousLinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        ContinuousLinearEquiv.coe_toLinearEquiv]
      constructor
      · rintro ⟨x, rfl⟩; exact ⟨fderiv ℂ F₀ 0 (U x), ⟨U x, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        refine ⟨U.symm x, ?_⟩
        change U.symm ((fderiv ℂ F₀ 0) (U (U.symm x))) = U.symm ((fderiv ℂ F₀ 0) x)
        rw [U.apply_symm_apply]
    ext z
    rw [mem_inter_iff, SetLike.mem_coe, htan_map, Submodule.mem_map]
    refine ⟨?_, fun hz ↦ ?_⟩
    · rintro ⟨⟨v, hv, rfl⟩, hz_ball⟩
      have hv_ball : v ∈ lieBall 3 := by
        have h := (hU_mem (U.symm v)).mpr hz_ball
        rwa [U.apply_symm_apply] at h
      have hv_in : v ∈ U '' lieBallTwoSlice := by rw [hO_slice]; exact ⟨hv, hv_ball⟩
      rcases hv_in with ⟨s, hs, rfl⟩
      simpa using hs
    · have hUz : U z ∈ (tangentSpaceAt M₀ 0 : Set _) ∩ lieBall 3 := by
        rw [← hO_slice]; exact mem_image_of_mem U hz
      exact ⟨⟨U z, hUz.1, U.symm_apply_apply z⟩, (hU_mem z).mp hUz.2⟩
  let π₁₂ := lieBallSliceProj 2 3 (by omega)
  have hπ₁₂_ret : IsLinearRetractionOn (lieBall 3) π₁₂ :=
    isLinearRetractionOn_lieBallSliceProj 2 3 (by omega)
  have hπ₁₂_im : π₁₂ '' lieBall 3 = (tangentSpaceAt M' 0 : Set _) ∩ lieBall 3 := by
    rw [image_lieBallSliceProj, lieBallSlice_two_three, htan_M']
  obtain ⟨hleft_F, hright_F, hbij_π, -, -, -⟩ :=
    isBiholomorphicOn_linearRetraction_of_balanced_convex (isOpen_lieBall 3) (isBounded_lieBall 3)
      (balanced_lieBall 3) (convex_lieBall 3) hF' hF'_eq h0_M' hπ₁₂_ret hπ₁₂_im
  rw [htan_M'] at hright_F hbij_π
  let f : EuclideanSpace ℂ (Fin 2) → ℂ := fun q ↦ (F' (embedTwoCLM q)).ofLp 2
  have hembed_slice : ∀ q ∈ lieBall 2, embedTwoCLM q ∈ lieBallTwoSlice := fun q hq ↦ by
    rw [lieBallTwoSlice_def, Set.mem_ofPred_eq]
    refine ⟨?_, rfl⟩
    convert hq using 1
    ext i; fin_cases i <;> rfl
  have hf_diff : DifferentiableOn ℂ f (lieBall 2) :=
    ((EuclideanSpace.proj (𝕜 := ℂ) (2 : Fin 3)).differentiable.comp_differentiableOn
      (hF'.1.comp embedTwoCLM.differentiable.differentiableOn fun q hq ↦
        (isHolomorphicRetract_lieBallSlice 2 3 (by omega)).subset
          (lieBallSlice_two_three.symm ▸ hembed_slice q hq)))
  have hM'_eq_graph : M' = lieBallGraph f := by
    ext z
    rw [mem_lieBallGraph_iff]
    refine ⟨fun hzM' ↦ ?_, fun ⟨hz2, hz_eq⟩ ↦ ?_⟩
    · have hπz : π₁₂ z ∈ lieBallTwoSlice := hbij_π.mapsTo hzM'
      have hz_rec : F' (π₁₂ z) = z := hleft_F hzM'
      let q : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![z.ofLp 0, z.ofLp 1]
      have hπ_eq_emb : π₁₂ z = embedTwoCLM q := by
        ext j; fin_cases j <;> simp [π₁₂, ofLp_lieBallSliceProj, embedTwoCLM, q]
      have hq_ball : q ∈ lieBall 2 := by
        convert hπz.1 using 1
        ext i; fin_cases i <;> simp [π₁₂, ofLp_lieBallSliceProj, q]
      have hz2_eq : z.ofLp 2 = f q := by
        have h2 := congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u.ofLp 2) hz_rec.symm
        rwa [hπ_eq_emb] at h2
      exact ⟨hq_ball, hz2_eq⟩
    · let q : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![z.ofLp 0, z.ofLp 1]
      have hFz_slice : π₁₂ (F' (embedTwoCLM q)) = embedTwoCLM q :=
        hright_F (hembed_slice q hz2)
      have hz_eq_F : z = F' (embedTwoCLM q) := by
        ext j; fin_cases j
        · have h0 := congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u.ofLp 0) hFz_slice
          simpa [π₁₂, ofLp_lieBallSliceProj, embedTwoCLM, q] using h0.symm
        · have h1 := congrArg (fun u : EuclideanSpace ℂ (Fin 3) ↦ u.ofLp 1) hFz_slice
          simpa [π₁₂, ofLp_lieBallSliceProj, embedTwoCLM, q] using h1.symm
        · exact hz_eq
      rw [hz_eq_F, ← hF'_eq]
      exact mem_image_of_mem F' ((isHolomorphicRetract_lieBallSlice 2 3 (by omega)).subset
        (lieBallSlice_two_three.symm ▸ hembed_slice q hz2))
  have hM'_slice : M' = lieBallTwoSlice := by
    have hgraph_sub : lieBallGraph f ⊆ lieBall 3 := hM'_eq_graph ▸ hM'_sub
    rw [hM'_eq_graph, lieBallGraph_eq_lieBallTwoSlice hf_diff hgraph_sub]
  refine ⟨Ψ ∘ U, hΨ_bihol.comp (isBiholomorphicOn_lieBallLinearIso O 1 norm_one), ?_⟩
  have hU_M' : U '' M' = M₀ := by
    dsimp [M']; rw [← image_comp, show U ∘ U.symm = id from funext U.apply_symm_apply, image_id]
  rw [image_comp, ← hM'_slice, hU_M']; dsimp [M₀, Ψ]; ext z
  refine ⟨?_, fun hzM ↦ ⟨lieBallThreeMobius w₀ z, mem_image_of_mem _ hzM,
    lieBallThreeMobius_lieBallThreeMobius hw₀_D (hM.subset hzM)⟩⟩
  rintro ⟨_, ⟨y, hyM, rfl⟩, rfl⟩
  rwa [lieBallThreeMobius_lieBallThreeMobius hw₀_D (hM.subset hyM)]

/-- **Theorem 2.3 (`\label{l3retract2dim}`, `main.tex:553–554`)**: every two-dimensional
holomorphic retract $M$ of $L_3$ is biholomorphic to $L_2 \times \{0\}$ (and hence also to $L_2$
and $\mathbb{D}^2$). -/
theorem lieBall_three_two_dim_retract_biholomorphic {M : Set (EuclideanSpace ℂ (Fin 3))}
    (hM : IsHolomorphicRetract (lieBall 3) M) (hM_sub : IsComplexSubmanifold 2 M) :
    Complex.IsBiholomorphicEquiv M lieBallTwoSlice ∧
      Complex.IsBiholomorphicEquiv M (lieBall 2) ∧
      Complex.IsBiholomorphicEquiv M (ball (0 : Fin 2 → ℂ) 1) := by
  obtain ⟨Φ, hΦ, hΦ_im⟩ := lieBall_three_two_dim_retract_eq_automorphism_image hM hM_sub
  obtain ⟨Ψ, hΨ, hleft, hright⟩ := hΦ.exists_symm
  obtain ⟨hΦ_diff, -, -⟩ := Complex.isBiholomorphicOn_iff.mp hΦ
  obtain ⟨hΨ_diff, -, -⟩ := Complex.isBiholomorphicOn_iff.mp hΨ
  have hslice_sub : lieBallTwoSlice ⊆ lieBall 3 :=
    lieBallSlice_two_three ▸ (isHolomorphicRetract_lieBallSlice 2 3 (by omega)).subset
  have hbihol_slice : Complex.IsBiholomorphicEquiv M lieBallTwoSlice :=
    (Complex.IsBiholomorphicOn.of_inv (hΨ_diff.mono hM.subset) (hΦ_diff.mono hslice_sub)
      (by rintro _ hx; rw [← hΦ_im] at hx; rcases hx with ⟨s, hs, rfl⟩; rwa [hleft (hslice_sub hs)])
      (fun s hs ↦ hΦ_im ▸ mem_image_of_mem Φ hs) (fun x hx ↦ hright (hM.subset hx))
      (fun s hs ↦ hleft (hslice_sub hs))).isBiholomorphicEquiv
  have hslice_l2 : Complex.IsBiholomorphicEquiv lieBallTwoSlice (lieBall 2) :=
    lieBallSlice_two_three ▸ isBiholomorphicEquiv_lieBallSlice 2 3 (by omega)
  exact ⟨hbihol_slice, hbihol_slice.trans hslice_l2,
    (hbihol_slice.trans hslice_l2).trans isBiholomorphicOn_lieBallTwoToBidisc.isBiholomorphicEquiv⟩

/-- **Theorem 1.1 (`\label{l3re}`, `main.tex:369–370`)**: let $M$ be a holomorphic retract of $L_3$.
If $M$ is two-dimensional, then $M$ equals $\Phi(L_2 \times \{0\})$ for a holomorphic automorphism
$\Phi$ of $L_3$ and is biholomorphic to $L_2 \times \{0\}$. Otherwise, $M$ is a point, the image
of a complex geodesic in $L_3$, or $L_3$ itself. -/
theorem lieBall_three_retract_classification {M : Set (EuclideanSpace ℂ (Fin 3))}
    (hM : IsHolomorphicRetract (lieBall 3) M) :
    (IsComplexSubmanifold 2 M ∧
      (∃ Φ : EuclideanSpace ℂ (Fin 3) → EuclideanSpace ℂ (Fin 3),
        Complex.IsBiholomorphicOn Φ (lieBall 3) (lieBall 3) ∧ Φ '' lieBallTwoSlice = M) ∧
      Complex.IsBiholomorphicEquiv M lieBallTwoSlice) ∨
    (¬ IsComplexSubmanifold 2 M ∧
      ((∃ w₀ ∈ lieBall 3, M = {w₀}) ∨
        (∃ f : ℂ → EuclideanSpace ℂ (Fin 3),
          IsComplexGeodesic (lieBall 3) f ∧ f '' ball (0 : ℂ) 1 = M) ∨
        M = lieBall 3)) := by
  obtain ⟨k, hk_le, hM_sub⟩ :=
    hM.exists_isComplexSubmanifold (isOpen_lieBall 3) (isConnected_lieBall 3)
  have hk_le3 : k ≤ 3 := by simpa [finrank_euclideanSpace (𝕜 := ℂ)] using hk_le
  by_cases hk2 : k = 2
  · subst hk2
    exact Or.inl ⟨hM_sub, lieBall_three_two_dim_retract_eq_automorphism_image hM hM_sub,
      (lieBall_three_two_dim_retract_biholomorphic hM hM_sub).1⟩
  · refine Or.inr ⟨fun h2 ↦ hk2 (hM_sub.dim_unique h2), ?_⟩
    have hcases : k = 0 ∨ k = 1 ∨ k = 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · obtain ⟨w₀, rfl⟩ := hM_sub.eq_singleton_of_zero
      exact Or.inl ⟨w₀, hM.subset (mem_singleton w₀), rfl⟩
    · exact Or.inr (Or.inl (hM.exists_isComplexGeodesic_eq isLempertDomain_lieBall_three hM_sub))
    · refine Or.inr (Or.inr (hM.eq_self_of_finrank_eq (isConnected_lieBall 3) ?_))
      simpa [finrank_euclideanSpace (𝕜 := ℂ)] using hM_sub

end LieBallThreeRetracts

end Papers.arxiv_2406_18396
