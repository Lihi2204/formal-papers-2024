module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott McCullough, Georgios Tsikalas, "The
   complete Pick property for pairs of kernels and Shimorin's factorization", arXiv:2405.16319,
   https://arxiv.org/abs/2405.16319v3, DOI: https://doi.org/10.1112/jlms.70325. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16319.Defs

import Papers.arxiv_2405_16319.Caratheodory.FeatureSpace
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.SpecificLimits.Normed

/-!
# Complete Carathéodory Pairs: Equivalence of Function-Theoretic and Matrix Formulations

Equivalence between the function-theoretic complete Carathéodory interpolation property
(`IsCompleteCaratheodoryPair`) and the purely matrix-theoretic complete Carathéodory extension
property (`HasMatrixCompleteCaratheodory`), together with the resulting coefficient dominance
bound `kc a ≤ ℓc a` for normalized positive sequences, for McCullough and Tsikalas, *"The complete
Pick property for pairs of kernels and Shimorin's factorization"* (`arXiv:2405.16319v3`).

## Main declarations
* `caratheodoryBlockMatrix_contractive_of_posSemidef_multiplierDefect`.
* `isCompleteCaratheodoryPair_iff_hasMatrixCompleteCaratheodory`.
* `coeff_le_of_hasMatrixCompleteCaratheodory`.

## Source correspondence
Cites `The_complete_Pick_property_for_pairs_of_kernels_and_`
`Shimorins_factorization.tex`:
* Proposition 2.15 (d:ccp): `isCompleteCaratheodoryPair_iff_hasMatrixCompleteCaratheodory`,
  `caratheodoryBlockMatrix_contractive_of_posSemidef_multiplierDefect`.
* Remark 2.16 (r:ka<=la): `coeff_le_of_hasMatrixCompleteCaratheodory`.

## Formalization Notes
None.
-/

public section
noncomputable section
namespace Papers.arxiv_2405_16319

open Complex Filter Matrix Metric RKHS Set Topology
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace MatrixOrder

section CaratheodoryEquivalence
variable {g : ℕ}

private lemma not_dvd_sub_of_lt {M a b : ℕ} (ha : a < M) (hb : b < M) (hne : a ≠ b) :
    ¬ (M : ℤ) ∣ ((a : ℤ) - (b : ℤ)) := by
  rintro ⟨q, hq⟩; have hq0 : q = 0 := by nlinarith
  subst hq0; omega

private lemma tendsto_fourier_doubleSeries_caratheodory {kc : (Fin g → ℕ) → ℝ}
    (hk_pos : ∀ a, 0 < kc a) {ρ B : ℝ} (hρpos : 0 < ρ) (hB0 : 0 ≤ B)
    (hk_dom : Summable fun v : Fin g → ℕ ↦ kc v * ∏ r : Fin g, ρ ^ (2 * v r))
    {d : (Fin g → ℕ) → ℂ} (hB : ∀ u : Fin g → ℕ, ‖d u‖ * ∏ r : Fin g, ρ ^ u r ≤
      B * ∏ r : Fin g, (1 / 2 : ℝ) ^ u r) (a b : Fin g → ℕ) :
    Tendsto (fun M ↦ ∑' p : (Fin g → ℕ) × (Fin g → ℕ), (kc p.1 : ℂ) * d p.2 *
        (∑ m₁ : Fin g → Fin M, star (rootWeight M a m₁) *
          ∏ r : Fin g, (rootGrid ρ M m₁ r) ^ p.1 r) *
        star (∑ m₂ : Fin g → Fin M, star (rootWeight M b m₂) *
          ∏ r : Fin g, (rootGrid ρ M m₂ r) ^ (p.1 + p.2) r))
      atTop (𝓝 (if a ≤ b then (kc a : ℂ) * (∏ r : Fin g, (ρ : ℂ) ^ a r) *
        (∏ r : Fin g, (ρ : ℂ) ^ b r) * d (b - a) else 0)) := by
  have hgeom_half : Summable fun u : Fin g → ℕ ↦ ∏ r : Fin g, (1 / 2 : ℝ) ^ u r :=
    (TauCeti.hasSum_prod_geometric_of_norm_lt_one (fun _ : Fin g ↦ by norm_num :
      ∀ _ : Fin g, ‖(1 / 2 : ℝ)‖ < 1)).summable
  have hdom : Summable fun p : (Fin g → ℕ) × (Fin g → ℕ) ↦
      (kc p.1 * ∏ r : Fin g, ρ ^ (2 * p.1 r)) * (B * ∏ r : Fin g, (1 / 2 : ℝ) ^ p.2 r) :=
    hk_dom.mul_of_nonneg (hgeom_half.mul_left B)
      (fun _ ↦ mul_nonneg (hk_pos _).le (Finset.prod_nonneg fun _ _ ↦ pow_nonneg hρpos.le _))
      (fun _ ↦ mul_nonneg hB0 (Finset.prod_nonneg fun _ _ ↦ by positivity))
  let box (M : ℕ) : Finset (Fin g → ℕ) := Fintype.piFinset fun _ : Fin g ↦ Finset.range M
  let box2 (M : ℕ) : Finset ((Fin g → ℕ) × (Fin g → ℕ)) := box M ×ˢ box (M / 2)
  have hcov2 : Tendsto box2 atTop atTop := Filter.tendsto_atTop_atTop.mpr fun S ↦
    ⟨2 * S.sup (fun p ↦ max (multiLen p.1) (multiLen p.2)) + 2, fun M hM p hp ↦ by
      have h1 := Finset.le_sup (f := fun p : (Fin g → ℕ) × (Fin g → ℕ) ↦
        max (multiLen p.1) (multiLen p.2)) hp
      simp only [box2, box, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_range]
      refine ⟨fun r ↦ ?_, fun r ↦ ?_⟩
      · have h1r := apply_le_multiLen p.1 r; have h2 := le_trans (le_max_left _ _) h1; omega
      · have h2r := apply_le_multiLen p.2 r; have h2 := le_trans (le_max_right _ _) h1; omega⟩
  have hbox_lim : Tendsto (fun M ↦
      (∑' p : (Fin g → ℕ) × (Fin g → ℕ), (kc p.1 * ∏ r : Fin g, ρ ^ (2 * p.1 r)) *
        (B * ∏ r : Fin g, (1 / 2 : ℝ) ^ p.2 r)) -
      ∑ p ∈ box2 M, (kc p.1 * ∏ r : Fin g, ρ ^ (2 * p.1 r)) *
        (B * ∏ r : Fin g, (1 / 2 : ℝ) ^ p.2 r)) atTop (𝓝 0) := by
    have hsub0 := (tendsto_const_nhds (x := ∑' p : (Fin g → ℕ) × (Fin g → ℕ),
      (kc p.1 * ∏ r : Fin g, ρ ^ (2 * p.1 r)) *
        (B * ∏ r : Fin g, (1 / 2 : ℝ) ^ p.2 r))).sub (hdom.hasSum.comp hcov2)
    rwa [sub_self] at hsub0
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hbox_lim) ε hε
  refine ⟨max N₀ (2 * (multiLen a + multiLen b) + 2), fun M hM ↦ ?_⟩
  have hMpos : 0 < M := by omega
  let gM (p : (Fin g → ℕ) × (Fin g → ℕ)) : ℂ :=
    if (∀ r, (M : ℤ) ∣ ((p.1 r : ℤ) - (a r : ℤ))) ∧
        (∀ r, (M : ℤ) ∣ (((p.1 + p.2) r : ℤ) - (b r : ℤ))) then
      (kc p.1 : ℂ) * d p.2 * (∏ r : Fin g, (ρ : ℂ) ^ p.1 r) *
        (∏ r : Fin g, (ρ : ℂ) ^ (p.1 + p.2) r) else 0
  have hfg (p : (Fin g → ℕ) × (Fin g → ℕ)) :
      (kc p.1 : ℂ) * d p.2 *
        (∑ m₁ : Fin g → Fin M, star (rootWeight M a m₁) *
          ∏ r : Fin g, (rootGrid ρ M m₁ r) ^ p.1 r) *
        star (∑ m₂ : Fin g → Fin M, star (rootWeight M b m₂) *
          ∏ r : Fin g, (rootGrid ρ M m₂ r) ^ (p.1 + p.2) r) = gM p := by
    rw [sum_star_rootWeight_mul_monomial hMpos a p.1,
      sum_star_rootWeight_mul_monomial hMpos b (p.1 + p.2)]
    dsimp only [gM]
    by_cases h1 : ∀ r : Fin g, (M : ℤ) ∣ ((p.1 r : ℤ) - (a r : ℤ))
    · by_cases h2 : ∀ r : Fin g, (M : ℤ) ∣ (((p.1 + p.2) r : ℤ) - (b r : ℤ))
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1, h2⟩, star_prod]
        simp only [star_pow, Complex.star_def, Complex.conj_ofReal]
      · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun h ↦ h2 h.2), star_zero, mul_zero]
    · rw [ite_eq_right h1,
        ite_eq_right (fun h : (∀ r : Fin g, (M : ℤ) ∣ ((p.1 r : ℤ) - (a r : ℤ))) ∧
          (∀ r : Fin g, (M : ℤ) ∣ (((p.1 + p.2) r : ℤ) - (b r : ℤ))) ↦ h1 h.1),
        mul_zero, zero_mul]
  rw [tsum_congr hfg, dist_eq_norm]
  have hg_bound (p : (Fin g → ℕ) × (Fin g → ℕ)) :
      ‖gM p‖ ≤ (kc p.1 * ∏ r : Fin g, ρ ^ (2 * p.1 r)) *
        (B * ∏ r : Fin g, (1 / 2 : ℝ) ^ p.2 r) := by
    dsimp only [gM]; split_ifs
    · simp only [norm_mul, norm_prod, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (hk_pos _).le, Real.norm_of_nonneg hρpos.le, Pi.add_apply,
        pow_add, Finset.prod_mul_distrib]
      have h1 : (∏ r : Fin g, ρ ^ p.1 r) * ((∏ r : Fin g, ρ ^ p.1 r) * ∏ r : Fin g, ρ ^ p.2 r) =
          (∏ r : Fin g, ρ ^ (2 * p.1 r)) * ∏ r : Fin g, ρ ^ p.2 r := by
        rw [← mul_assoc, ← Finset.prod_mul_distrib]; congr 1
        exact Finset.prod_congr rfl fun r _ ↦ by rw [← pow_add, two_mul]
      calc kc p.1 * ‖d p.2‖ * (∏ r, ρ ^ p.1 r) * ((∏ r, ρ ^ p.1 r) * ∏ r, ρ ^ p.2 r)
          = kc p.1 * ‖d p.2‖ * ((∏ r, ρ ^ p.1 r) * ((∏ r, ρ ^ p.1 r) * ∏ r, ρ ^ p.2 r)) := by ring
        _ = (kc p.1 * ∏ r, ρ ^ (2 * p.1 r)) * (‖d p.2‖ * ∏ r, ρ ^ p.2 r) := by rw [h1]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hB p.2) (mul_nonneg (hk_pos _).le
            (Finset.prod_nonneg fun _ _ ↦ pow_nonneg hρpos.le _))
    · rw [norm_zero]; exact mul_nonneg (mul_nonneg (hk_pos _).le
        (Finset.prod_nonneg fun _ _ ↦ pow_nonneg hρpos.le _))
        (mul_nonneg hB0 (Finset.prod_nonneg fun _ _ ↦ by positivity))
  have hbox_eq : ∑ p ∈ box2 M, gM p = if a ≤ b then
      (kc a : ℂ) * (∏ r : Fin g, (ρ : ℂ) ^ a r) *
        (∏ r : Fin g, (ρ : ℂ) ^ b r) * d (b - a) else 0 := by
    have ha_box : a ∈ box M := by
      simp only [box, Fintype.mem_piFinset, Finset.mem_range]; intro r
      have := apply_le_multiLen a r; omega
    have huniq_coord (p : (Fin g → ℕ) × (Fin g → ℕ)) (hp : p ∈ box2 M)
        (h1 : ∀ r, (M : ℤ) ∣ ((p.1 r : ℤ) - (a r : ℤ)))
        (h2 : ∀ r, (M : ℤ) ∣ (((p.1 + p.2) r : ℤ) - (b r : ℤ))) (r : Fin g) :
        p.1 r = a r ∧ a r + p.2 r = b r := by
      have hp1m : p.1 r < M :=
        Finset.mem_range.mp ((Fintype.mem_piFinset.mp (Finset.mem_product.mp hp).1) r)
      have hp2m : p.2 r < M / 2 :=
        Finset.mem_range.mp ((Fintype.mem_piFinset.mp (Finset.mem_product.mp hp).2) r)
      have ham : a r < M := Finset.mem_range.mp ((Fintype.mem_piFinset.mp ha_box) r)
      have hp1 : p.1 r = a r := by_contra fun hne1 ↦ not_dvd_sub_of_lt hp1m ham hne1 (h1 r)
      have har := apply_le_multiLen a r; have hbr := apply_le_multiLen b r
      have hsum_lt : a r + p.2 r < M := by omega
      have hb_lt : b r < M := by omega
      obtain ⟨q, hq⟩ := h2 r; simp only [Pi.add_apply, Nat.cast_add, hp1] at hq
      have hq0 : q = 0 := by nlinarith
      subst hq0; exact ⟨hp1, by omega⟩
    by_cases hab : a ≤ b
    · rw [ite_eq_left hab]
      have hsub_box : (a, b - a) ∈ box2 M := by
        simp only [box2, box, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_range]
        refine ⟨fun r ↦ Finset.mem_range.mp ((Fintype.mem_piFinset.mp ha_box) r), fun r ↦ ?_⟩
        have h1 := apply_le_multiLen b r; have h2 : (b - a) r ≤ b r := Nat.sub_le (b r) (a r)
        omega
      have hadd : a + (b - a) = b := funext fun r ↦ Nat.add_sub_of_le (hab r)
      rw [Finset.sum_eq_single (a, b - a)]
      · dsimp only [gM]
        rw [ite_eq_left ⟨fun _ ↦ by simp,
            fun r ↦ by simp [Pi.add_apply, Nat.add_sub_of_le (hab r)]⟩, hadd]; ring
      · intro p hp hne; dsimp only [gM]
        refine ite_eq_right fun ⟨h1, h2⟩ ↦ hne (Prod.ext
          (funext fun r ↦ (huniq_coord p hp h1 h2 r).1) (funext fun r ↦ ?_))
        have hsum := (huniq_coord p hp h1 h2 r).2; change p.2 r = b r - a r; omega
      · intro hn; exact (hn hsub_box).elim
    · rw [ite_eq_right hab]
      refine Finset.sum_eq_zero fun p hp ↦ ite_eq_right fun ⟨h1, h2⟩ ↦ hab fun r ↦ ?_
      have hsum := (huniq_coord p hp h1 h2 r).2; change a r ≤ b r; omega
  have hdist := hN₀ M (le_trans (le_max_left _ _) hM)
  have hdom_nn (p : (Fin g → ℕ) × (Fin g → ℕ)) :
      0 ≤ (kc p.1 * ∏ r : Fin g, ρ ^ (2 * p.1 r)) * (B * ∏ r : Fin g, (1 / 2 : ℝ) ^ p.2 r) :=
    mul_nonneg (mul_nonneg (hk_pos _).le (Finset.prod_nonneg fun _ _ ↦ pow_nonneg hρpos.le _))
      (mul_nonneg hB0 (Finset.prod_nonneg fun _ _ ↦ by positivity))
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (sub_nonneg.mpr (hdom.sum_le_tsum (box2 M) fun p _ ↦ hdom_nn p))] at hdist
  exact (hbox_eq ▸ norm_tsum_sub_finset_sum_le hdom hg_bound (box2 M)).trans_lt hdist

private lemma bessel_sum_sq_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι → H) (α : ι → ℂ) (y : H)
    (hnorm_sum : ∑ i : ι, ‖α i‖ ^ 2 = (⟪∑ i : ι, α i • z i, y⟫_ℂ).re) :
    ∑ i : ι, ‖α i‖ ^ 2 ≤
      (1 + ∑ p : ι, ∑ q : ι, ‖⟪z p, z q⟫_ℂ - if p = q then (1 : ℂ) else 0‖) * ‖y‖ ^ 2 := by
  let u : H := ∑ i : ι, α i • z i
  let ε : ℝ := 1 + ∑ p : ι, ∑ q : ι, ‖⟪z p, z q⟫_ℂ - if p = q then (1 : ℂ) else 0‖
  have hu_sq : ‖u‖ ^ 2 ≤ ε * ∑ i : ι, ‖α i‖ ^ 2 := by
    have h1 : ‖u‖ ^ 2 = ∑ p : ι, ∑ q : ι, (star (α p) * α q * ⟪z p, z q⟫_ℂ).re := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]; dsimp only [u]; rw [sum_inner]
      change (∑ p : ι, ⟪α p • z p, ∑ q : ι, α q • z q⟫_ℂ).re = _; rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [inner_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [inner_smul_left, inner_smul_right]; congr 1; simp only [Complex.star_def]; ring
    have hsplit (p q : ι) : (star (α p) * α q * ⟪z p, z q⟫_ℂ).re =
        (star (α p) * α q * (if p = q then (1 : ℂ) else 0)).re +
          (star (α p) * α q * (⟪z p, z q⟫_ℂ - if p = q then (1 : ℂ) else 0)).re := by
      rw [← Complex.add_re]; congr 1; ring
    rw [h1]; simp_rw [hsplit, Finset.sum_add_distrib]
    have hdiag : (∑ p : ι, ∑ q : ι,
        (star (α p) * α q * (if p = q then (1 : ℂ) else 0)).re) = ∑ i : ι, ‖α i‖ ^ 2 := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [Finset.sum_eq_single p]
      · simp only [↓reduceIte, mul_one]
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      · intro q _ hqp; simp [Ne.symm hqp]
      · simp
    have hoff : (∑ p : ι, ∑ q : ι,
        (star (α p) * α q * (⟪z p, z q⟫_ℂ - if p = q then (1 : ℂ) else 0)).re) ≤
        (∑ p : ι, ∑ q : ι, ‖⟪z p, z q⟫_ℂ - if p = q then (1 : ℂ) else 0‖) *
          ∑ i : ι, ‖α i‖ ^ 2 := by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun p _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun q _ ↦ ?_
      have hre : (star (α p) * α q * (⟪z p, z q⟫_ℂ - if p = q then (1 : ℂ) else 0)).re ≤
          ‖α p‖ * ‖α q‖ * ‖⟪z p, z q⟫_ℂ - if p = q then (1 : ℂ) else 0‖ :=
        (Complex.re_le_norm _).trans_eq (by simp)
      have h2ab : 2 * (‖α p‖ * ‖α q‖) ≤ ‖α p‖ ^ 2 + ‖α q‖ ^ 2 := by
        nlinarith [sq_nonneg (‖α p‖ - ‖α q‖)]
      have hle_sum : ‖α p‖ * ‖α q‖ ≤ ∑ i : ι, ‖α i‖ ^ 2 := by
        by_cases hpq : p = q
        · subst hpq; rw [← sq]
          exact Finset.single_le_sum (f := fun i : ι ↦ ‖α i‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ p)
        · have h1 : ‖α p‖ ^ 2 + ‖α q‖ ^ 2 ≤ ∑ i : ι, ‖α i‖ ^ 2 := by
            have hsplit1 := Finset.add_sum_erase (Finset.univ : Finset ι)
              (fun i ↦ ‖α i‖ ^ 2) (Finset.mem_univ p)
            have hsplit2 := Finset.add_sum_erase (Finset.univ.erase p)
              (fun i ↦ ‖α i‖ ^ 2) (Finset.mem_erase.mpr ⟨Ne.symm hpq, Finset.mem_univ q⟩)
            have hrest : 0 ≤ ∑ i ∈ (Finset.univ.erase p).erase q, ‖α i‖ ^ 2 :=
              Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
            linarith
          have hsum0 : 0 ≤ ∑ i : ι, ‖α i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          linarith
      exact hre.trans (by
        rw [mul_comm (‖α p‖ * ‖α q‖)]
        exact mul_le_mul_of_nonneg_left hle_sum (norm_nonneg _))
    rw [hdiag, add_mul, one_mul]; exact add_le_add_right hoff _
  have hcs : (∑ i : ι, ‖α i‖ ^ 2) ^ 2 ≤ ‖u‖ ^ 2 * ‖y‖ ^ 2 := by
    have h1 : (∑ i : ι, ‖α i‖ ^ 2) ≤ ‖u‖ * ‖y‖ :=
      hnorm_sum ▸ (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    have h2 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) h1 2
    rwa [mul_pow] at h2
  by_cases h0 : ∑ i : ι, ‖α i‖ ^ 2 = 0
  · rw [h0]; exact mul_nonneg (by positivity) (sq_nonneg _)
  · have hpos : 0 < ∑ i : ι, ‖α i‖ ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm h0)
    have hstep1 : (∑ i : ι, ‖α i‖ ^ 2) ^ 2 ≤ (ε * ∑ i : ι, ‖α i‖ ^ 2) * ‖y‖ ^ 2 :=
      hcs.trans (mul_le_mul_of_nonneg_right hu_sq (sq_nonneg _))
    have hstep2 : (∑ i : ι, ‖α i‖ ^ 2) ^ 2 ≤ (ε * ‖y‖ ^ 2) * ∑ i : ι, ‖α i‖ ^ 2 := by linarith
    exact le_of_mul_le_mul_right (by simpa [sq] using hstep2) hpos

/-- If `Φ(z) = ∑' a, z^a • (cExt a)ᴴ` converges on `Ω` and defines a contractive matrix-valued
multiplier from `k` to `ℓ` on `Ω`, then `caratheodoryBlockMatrix kc ℓc cExt` is a contraction on
every finite index set `G : Finset (Fin g → ℕ)`. -/
theorem caratheodoryBlockMatrix_contractive_of_posSemidef_multiplierDefect
    {Ω : Set (Fin g → ℂ)} {k ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc ℓc : (Fin g → ℕ) → ℝ}
    (hk : IsDiagHolomorphicKernelOn Ω k kc) (hℓ : IsDiagHolomorphicKernelOn Ω ℓ ℓc)
    {J : ℕ} {cExt : (Fin g → ℕ) → Matrix (Fin J) (Fin J) ℂ}
    (hsum : ∀ z ∈ Ω, Summable fun a : Fin g → ℕ ↦ (∏ j : Fin g, z j ^ a j) • (cExt a)ᴴ)
    (hpsd : (matrixMultiplierDefect (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1)
      (fun z ↦ ∑' a : Fin g → ℕ, (∏ j : Fin g, z.1 j ^ a j) • (cExt a)ᴴ)).PosSemidef)
    (G : Finset (Fin g → ℕ)) :
    ‖(caratheodoryBlockMatrix kc ℓc (F := G) cExt).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
  classical
  set Φ : Ω → Matrix (Fin J) (Fin J) ℂ :=
    fun z ↦ ∑' a : Fin g → ℕ, (∏ j : Fin g, z.1 j ^ a j) • (cExt a)ᴴ
  let Kk : Matrix Ω Ω (EuclideanSpace ℂ (Fin J) →L[ℂ] EuclideanSpace ℂ (Fin J)) :=
    scalarOpKernel (fun z w : Ω ↦ k z.1 w.1) (EuclideanSpace ℂ (Fin J))
  let Kℓ : Matrix Ω Ω (EuclideanSpace ℂ (Fin J) →L[ℂ] EuclideanSpace ℂ (Fin J)) :=
    scalarOpKernel (fun z w : Ω ↦ ℓ z.1 w.1) (EuclideanSpace ℂ (Fin J))
  let : Fact Kk.PosSemidef := ⟨posSemidef_scalarOpKernel hk.posSemidef⟩
  let : Fact Kℓ.PosSemidef := ⟨posSemidef_scalarOpKernel hℓ.posSemidef⟩
  have hk_ker : RKHS.kernel (RKHS.OfKernel Kk) = Kk := RKHS.OfKernel.kernel_ofKernel
  have hℓ_ker : RKHS.kernel (RKHS.OfKernel Kℓ) = Kℓ := RKHS.OfKernel.kernel_ofKernel
  have hpsd_op : (multiplierDefectKernel (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1)
      (fun z ↦ (Φ z).toEuclideanLin.toContinuousLinearMap)).PosSemidef :=
    (posSemidef_matrixMultiplierDefect_iff (fun z w : Ω ↦ k z.1 w.1)
      (fun z w : Ω ↦ ℓ z.1 w.1) Φ).mp hpsd
  obtain ⟨T, hT_norm, hT_ker⟩ :=
    (isContractiveMultiplier_iff_exists_adjoint hk_ker hℓ_ker
      (fun z ↦ (Φ z).toEuclideanLin.toContinuousLinearMap)).mp
      ((isContractiveMultiplier_iff_posSemidef hk_ker hℓ_ker _).mpr hpsd_op)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hk.isOpen 0 hk.zero_mem
  set ρ : ℝ := r / 4 with hρ_def; set R : ℝ := r / 2 with hR_def
  have hρpos : 0 < ρ := by positivity
  have hρr : ρ < r := by rw [hρ_def]; linarith
  have hRΩ : (fun _ : Fin g ↦ (R : ℂ)) ∈ Ω := hball <| by
    rw [mem_ball_zero_iff, pi_norm_lt_iff hr]; intro _
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), hR_def]; linarith
  have hρΩ : (fun _ : Fin g ↦ (ρ : ℂ)) ∈ Ω := hball <| by
    rw [mem_ball_zero_iff, pi_norm_lt_iff hr]; intro _
    rwa [Complex.norm_real, Real.norm_of_nonneg hρpos.le]
  have hbound_entry (j i : Fin J) : ∃ B : ℝ, 0 ≤ B ∧ ∀ u : Fin g → ℕ,
      ‖cExt u i j‖ * ∏ r : Fin g, ρ ^ u r ≤ B * ∏ r : Fin g, (1 / 2 : ℝ) ^ u r := by
    have hs := (Pi.summable.mp (Pi.summable.mp (hsum _ hRΩ) j) i).norm
    obtain ⟨B, hB⟩ := hs.tendsto_cofinite_zero.bddAbove_range_of_cofinite
    refine ⟨max B 0, le_max_right _ _, fun u ↦ ?_⟩
    have h1 : ‖((∏ r : Fin g, (R : ℂ) ^ u r) • (cExt u)ᴴ) j i‖ ≤ B := hB ⟨u, rfl⟩
    have hR0 : 0 < R := by positivity
    have h2 : (∏ r : Fin g, R ^ u r) * ‖cExt u i j‖ ≤ B := by
      simpa only [Matrix.smul_apply, smul_eq_mul, Matrix.conjTranspose_apply, norm_mul, norm_prod,
        norm_pow, norm_star, Complex.norm_real, Real.norm_of_nonneg hR0.le] using h1
    have hρR : (∏ r : Fin g, ρ ^ u r) =
        (∏ r : Fin g, (1 / 2 : ℝ) ^ u r) * (∏ r : Fin g, R ^ u r) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [← mul_pow, show (1 / 2 : ℝ) * R = ρ by rw [hρ_def, hR_def]; ring]
    rw [hρR]
    calc ‖cExt u i j‖ * ((∏ r, (1 / 2 : ℝ) ^ u r) * ∏ r, R ^ u r)
        = ((∏ r, R ^ u r) * ‖cExt u i j‖) * ∏ r, (1 / 2 : ℝ) ^ u r := by ring
      _ ≤ max B 0 * ∏ r, (1 / 2 : ℝ) ^ u r := mul_le_mul_of_nonneg_right
          (h2.trans (le_max_left _ _)) (Finset.prod_nonneg fun _ _ ↦ by positivity)
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  let e_j (j : Fin J) : EuclideanSpace ℂ (Fin J) := WithLp.toLp 2 (Pi.single j 1)
  have hinner_ej (i j : Fin J) : ⟪e_j i, e_j j⟫_ℂ = (1 : Matrix (Fin J) (Fin J) ℂ) i j := by
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · by_cases hij : i = j <;> simp [e_j, hij, Matrix.one_apply]
    · intro k _ hk'; simp [e_j, Pi.single_apply, hk']
    · simp
  let pM (M : ℕ) (m : Fin g → Fin M) : Ω :=
    ⟨rootGrid ρ M m, hball (rootGrid_mem_ball r hρpos.le hρr M m)⟩
  let scale (c : (Fin g → ℕ) → ℝ) (a : Fin g → ℕ) : ℂ :=
    ((Real.sqrt (c a) : ℝ) : ℂ) * ∏ r : Fin g, (ρ : ℂ) ^ a r
  have hscale_ne {c : (Fin g → ℕ) → ℝ} (hc : ∀ a, 0 < c a) (a : Fin g → ℕ) : scale c a ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hc a)).ne')
      (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hρpos.ne'))
  let z_k (M : ℕ) (ai : G × Fin J) : RKHS.OfKernel Kk :=
    (scale kc ai.1.1)⁻¹ • ∑ m : Fin g → Fin M,
      rootWeight M ai.1.1 m • RKHS.kerFun (RKHS.OfKernel Kk) (pM M m) (e_j ai.2)
  let x_ℓ (M : ℕ) : RKHS.OfKernel Kℓ :=
    ∑ bj : G × Fin J, (x.ofLp bj / scale ℓc bj.1.1) • ∑ m : Fin g → Fin M,
      rootWeight M bj.1.1 m • RKHS.kerFun (RKHS.OfKernel Kℓ) (pM M m) (e_j bj.2)
  have hgram_lim {c : (Fin g → ℕ) → ℝ} {f : (Fin g → ℂ) → (Fin g → ℂ) → ℂ}
      (hf : IsDiagHolomorphicKernelOn Ω f c)
      (K : Matrix Ω Ω (EuclideanSpace ℂ (Fin J) →L[ℂ] EuclideanSpace ℂ (Fin J)))
      [Fact K.PosSemidef] (hK : ∀ z w : Ω, RKHS.kernel (RKHS.OfKernel K) z w =
        f z.1 w.1 • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin J))) (p q : G × Fin J) :
      Tendsto (fun M ↦ ⟪(scale c p.1.1)⁻¹ • ∑ m₁ : Fin g → Fin M,
          rootWeight M p.1.1 m₁ • RKHS.kerFun (RKHS.OfKernel K) (pM M m₁) (e_j p.2),
        (scale c q.1.1)⁻¹ • ∑ m₂ : Fin g → Fin M,
          rootWeight M q.1.1 m₂ • RKHS.kerFun (RKHS.OfKernel K) (pM M m₂) (e_j q.2)⟫_ℂ)
        atTop (𝓝 (if p = q then (1 : ℂ) else 0)) := by
    have heq (M : ℕ) : ⟪(scale c p.1.1)⁻¹ • ∑ m₁ : Fin g → Fin M,
          rootWeight M p.1.1 m₁ • RKHS.kerFun (RKHS.OfKernel K) (pM M m₁) (e_j p.2),
        (scale c q.1.1)⁻¹ • ∑ m₂ : Fin g → Fin M,
          rootWeight M q.1.1 m₂ • RKHS.kerFun (RKHS.OfKernel K) (pM M m₂) (e_j q.2)⟫_ℂ =
        star (scale c p.1.1)⁻¹ * (scale c q.1.1)⁻¹ * (1 : Matrix (Fin J) (Fin J) ℂ) p.2 q.2 *
          ∑ m₁ : Fin g → Fin M, ∑ m₂ : Fin g → Fin M, star (rootWeight M p.1.1 m₁) *
            Complex.diagSeriesKernel c (rootGrid ρ M m₁) (rootGrid ρ M m₂) *
            rootWeight M q.1.1 m₂ := by
      rw [inner_smul_left, inner_smul_right, sum_inner]
      have hinner_m (m₁ : Fin g → Fin M) :
          ⟪rootWeight M p.1.1 m₁ • RKHS.kerFun (RKHS.OfKernel K) (pM M m₁) (e_j p.2),
            ∑ m₂ : Fin g → Fin M,
              rootWeight M q.1.1 m₂ • RKHS.kerFun (RKHS.OfKernel K) (pM M m₂) (e_j q.2)⟫_ℂ =
          ∑ m₂ : Fin g → Fin M, star (rootWeight M p.1.1 m₁) *
            Complex.diagSeriesKernel c (rootGrid ρ M m₁) (rootGrid ρ M m₂) *
            rootWeight M q.1.1 m₂ * (1 : Matrix (Fin J) (Fin J) ℂ) p.2 q.2 := by
        rw [inner_sum]; refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
        rw [inner_smul_left, inner_smul_right, RKHS.kerFun_inner, RKHS.kerFun_apply, hK,
          smul_apply, ContinuousLinearMap.id_apply, inner_smul_right,
          hinner_ej p.2 q.2, hf.eq_diagSeriesKernel (pM M m₁).2 (pM M m₂).2]
        simp only [pM, Complex.star_def]; ring
      rw [Finset.sum_congr rfl fun m₁ _ ↦ hinner_m m₁]; simp only [Finset.mul_sum, Complex.star_def]
      exact Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ by ring
    simp_rw [heq]
    have hlim := (tendsto_const_nhds (x := star (scale c p.1.1)⁻¹ * (scale c q.1.1)⁻¹ *
        (1 : Matrix (Fin J) (Fin J) ℂ) p.2 q.2)).mul
      (tendsto_fourierCross_diagSeriesKernel hρpos.le (hf.subset_diagConvDomain hρΩ) p.1.1 q.1.1)
    have hval : star (scale c p.1.1)⁻¹ * (scale c q.1.1)⁻¹ *
        (1 : Matrix (Fin J) (Fin J) ℂ) p.2 q.2 *
        (if p.1.1 = q.1.1 then (c p.1.1 : ℂ) * ∏ j : Fin g, (ρ : ℂ) ^ (2 * p.1.1 j) else 0) =
        if p = q then (1 : ℂ) else 0 := by
      by_cases hpq : p = q
      · subst hpq; simp only [↓reduceIte, Matrix.one_apply_eq, mul_one]
        have hsq : ((Real.sqrt (c p.1.1) : ℝ) : ℂ) * ((Real.sqrt (c p.1.1) : ℝ) : ℂ) =
            (c p.1.1 : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hf.coeff_pos p.1.1).le]
        have hpr : (∏ r : Fin g, (ρ : ℂ) ^ p.1.1 r) * (∏ r : Fin g, (ρ : ℂ) ^ p.1.1 r) =
            ∏ r : Fin g, (ρ : ℂ) ^ (2 * p.1.1 r) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun _ _ ↦ by rw [← pow_add, two_mul]
        have hst : star (scale c p.1.1) = scale c p.1.1 := by simp [scale, Complex.conj_ofReal]
        rw [star_inv₀, hst, ← mul_inv]
        have hss : scale c p.1.1 * scale c p.1.1 =
            (c p.1.1 : ℂ) * ∏ j : Fin g, (ρ : ℂ) ^ (2 * p.1.1 j) := by
          dsimp only [scale]
          rw [show (((Real.sqrt (c p.1.1) : ℝ) : ℂ) * ∏ r, (ρ : ℂ) ^ p.1.1 r) *
              (((Real.sqrt (c p.1.1) : ℝ) : ℂ) * ∏ r, (ρ : ℂ) ^ p.1.1 r) =
              (((Real.sqrt (c p.1.1) : ℝ) : ℂ) * ((Real.sqrt (c p.1.1) : ℝ) : ℂ)) *
                ((∏ r, (ρ : ℂ) ^ p.1.1 r) * (∏ r, (ρ : ℂ) ^ p.1.1 r)) by ring, hsq, hpr]
        rw [hss, inv_mul_cancel₀]
        rw [← hss]; exact mul_ne_zero (hscale_ne hf.coeff_pos p.1.1) (hscale_ne hf.coeff_pos p.1.1)
      · rw [ite_eq_right hpq]
        by_cases h1 : p.1.1 = q.1.1
        · have h2 : p.2 ≠ q.2 := fun h ↦ hpq (Prod.ext (Subtype.ext h1) h)
          rw [Matrix.one_apply_ne h2, mul_zero, zero_mul]
        · simp [h1]
    exact hval ▸ hlim
  have hxℓ_lim : Tendsto (fun M ↦ ‖x_ℓ M‖ ^ 2) atTop (𝓝 (‖x‖ ^ 2)) := by
    have h1 (M : ℕ) : ‖x_ℓ M‖ ^ 2 = (∑ p : G × Fin J, ∑ q : G × Fin J,
        star (x.ofLp p) * x.ofLp q * ⟪(scale ℓc p.1.1)⁻¹ • ∑ m₁ : Fin g → Fin M,
          rootWeight M p.1.1 m₁ • RKHS.kerFun (RKHS.OfKernel Kℓ) (pM M m₁) (e_j p.2),
        (scale ℓc q.1.1)⁻¹ • ∑ m₂ : Fin g → Fin M,
          rootWeight M q.1.1 m₂ • RKHS.kerFun (RKHS.OfKernel Kℓ) (pM M m₂) (e_j q.2)⟫_ℂ).re := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]; dsimp only [x_ℓ]; rw [sum_inner]
      refine congrArg Complex.re (Finset.sum_congr rfl fun p _ ↦ ?_); rw [inner_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
      have hst : starRingEnd ℂ (scale ℓc p.1.1) = scale ℓc p.1.1 := by
        simp [scale, Complex.conj_ofReal]
      simp only [Complex.star_def, div_eq_mul_inv, map_mul, map_inv₀, hst]; ring
    simp_rw [h1]
    have hlim_sum := tendsto_finsetSum (Finset.univ : Finset (G × Fin J)) fun p _ ↦
      tendsto_finsetSum (Finset.univ : Finset (G × Fin J)) fun q _ ↦
        (tendsto_const_nhds (x := star (x.ofLp p) * x.ofLp q)).mul (hgram_lim hℓ Kℓ (fun z w ↦ by
          rw [hℓ_ker]; dsimp only [Kℓ]; rw [scalarOpKernel_def, Matrix.of_apply]) p q)
    have hval : (∑ p : G × Fin J, ∑ q : G × Fin J, star (x.ofLp p) * x.ofLp q *
        if p = q then (1 : ℂ) else 0).re = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Complex.re_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [Finset.sum_eq_single p]
      · simp only [↓reduceIte, mul_one]
        change (star (x.ofLp p) * x.ofLp p).re = ‖x.ofLp p‖ ^ 2
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      · intro q _ hqp; simp [Ne.symm hqp]
      · simp
    exact hval ▸ Complex.continuous_re.continuousAt.tendsto.comp hlim_sum
  have hTx_entry (ai bj : G × Fin J) :
      Tendsto (fun M ↦ ⟪z_k M ai, (scale ℓc bj.1.1)⁻¹ • T (∑ m : Fin g → Fin M,
        rootWeight M bj.1.1 m • RKHS.kerFun (RKHS.OfKernel Kℓ) (pM M m) (e_j bj.2))⟫_ℂ)
        atTop (𝓝 (caratheodoryBlockMatrix kc ℓc (F := G) cExt ai bj)) := by
    have hTsum (M : ℕ) : T (∑ m₂ : Fin g → Fin M, rootWeight M bj.1.1 m₂ •
          RKHS.kerFun (RKHS.OfKernel Kℓ) (pM M m₂) (e_j bj.2)) =
        ∑ m₂ : Fin g → Fin M, rootWeight M bj.1.1 m₂ •
          RKHS.kerFun (RKHS.OfKernel Kk) (pM M m₂)
            (((Φ (pM M m₂)).toEuclideanLin.toContinuousLinearMap).adjoint (e_j bj.2)) := by
      simp only [map_sum, map_smul, hT_ker]
    have hadj (z : Ω) : ⟪e_j ai.2,
        ((Φ z).toEuclideanLin.toContinuousLinearMap).adjoint (e_j bj.2)⟫_ℂ = (Φ z)ᴴ ai.2 bj.2 := by
      rw [ContinuousLinearMap.adjoint_inner_right]
      change ⟪(Φ z).toEuclideanLin (e_j ai.2), e_j bj.2⟫_ℂ = _
      rw [PiLp.inner_apply, Finset.sum_eq_single bj.2]
      · simp [e_j, Matrix.toLpLin_apply, Matrix.conjTranspose_apply]
      · intro l _ hl; simp [e_j, Ne.symm hl]
      · simp
    have hΦadj_eq (z : Ω) := conjTranspose_powerSeries_entry (hsum z.1 z.2) ai.2 bj.2
    have hΦadj_sum (z : Ω) := summable_conjTranspose_powerSeries_entry (hsum z.1 z.2) ai.2 bj.2
    have h_entry_eq (M : ℕ) :
        ⟪z_k M ai, (scale ℓc bj.1.1)⁻¹ • T (∑ m : Fin g → Fin M,
          rootWeight M bj.1.1 m • RKHS.kerFun (RKHS.OfKernel Kℓ) (pM M m) (e_j bj.2))⟫_ℂ =
        (scale kc ai.1.1)⁻¹ * (scale ℓc bj.1.1)⁻¹ *
          ∑' p : (Fin g → ℕ) × (Fin g → ℕ), (kc p.1 : ℂ) * cExt p.2 ai.2 bj.2 *
            (∑ m₁ : Fin g → Fin M, star (rootWeight M ai.1.1 m₁) *
              ∏ r : Fin g, (rootGrid ρ M m₁ r) ^ p.1 r) *
            star (∑ m₂ : Fin g → Fin M, star (rootWeight M bj.1.1 m₂) *
              ∏ r : Fin g, (rootGrid ρ M m₂ r) ^ (p.1 + p.2) r) := by
      rw [inner_smul_right, hTsum]; dsimp only [z_k]; rw [inner_smul_left, sum_inner]
      have hst1 : starRingEnd ℂ (scale kc ai.1.1)⁻¹ = (scale kc ai.1.1)⁻¹ := by
        simp [scale, Complex.conj_ofReal]
      have h_lhs_m :
          ∑ m₁ : Fin g → Fin M,
            ⟪rootWeight M ai.1.1 m₁ • RKHS.kerFun (RKHS.OfKernel Kk) (pM M m₁) (e_j ai.2),
              ∑ m₂ : Fin g → Fin M, rootWeight M bj.1.1 m₂ • RKHS.kerFun (RKHS.OfKernel Kk)
                (pM M m₂) (((Φ (pM M m₂)).toEuclideanLin.toContinuousLinearMap).adjoint
                  (e_j bj.2))⟫_ℂ =
          ∑ m₁ : Fin g → Fin M, star (rootWeight M ai.1.1 m₁) *
            ∑ m₂ : Fin g → Fin M, rootWeight M bj.1.1 m₂ * ⟪e_j ai.2, Kk (pM M m₁) (pM M m₂)
              (((Φ (pM M m₂)).toEuclideanLin.toContinuousLinearMap).adjoint (e_j bj.2))⟫_ℂ := by
        refine Finset.sum_congr rfl fun m₁ _ ↦ ?_; rw [inner_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
        rw [inner_smul_left, inner_smul_right, RKHS.kerFun_inner, RKHS.kerFun_apply, hk_ker]
        simp only [Complex.star_def]
      rw [hst1, h_lhs_m, ← mul_assoc, mul_comm (scale ℓc bj.1.1)⁻¹ (scale kc ai.1.1)⁻¹]; congr 1
      have hterm_m (m₁ m₂ : Fin g → Fin M) :
          ⟪e_j ai.2, Kk (pM M m₁) (pM M m₂)
              (((Φ (pM M m₂)).toEuclideanLin.toContinuousLinearMap).adjoint (e_j bj.2))⟫_ℂ =
            k (pM M m₁).1 (pM M m₂).1 * (Φ (pM M m₂))ᴴ ai.2 bj.2 := by
        rw [show Kk (pM M m₁) (pM M m₂) = k (pM M m₁).1 (pM M m₂).1 •
            ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin J)) from by
              dsimp only [Kk]; rw [scalarOpKernel_def, Matrix.of_apply],
          smul_apply, ContinuousLinearMap.id_apply, inner_smul_right, hadj (pM M m₂)]
      have h_pair_sum (m₁ m₂ : Fin g → Fin M) :
          Summable fun p : (Fin g → ℕ) × (Fin g → ℕ) ↦
            star (rootWeight M ai.1.1 m₁) * rootWeight M bj.1.1 m₂ *
              ((kc p.1 : ℂ) * ∏ r : Fin g, (rootGrid ρ M m₁ r * star (rootGrid ρ M m₂ r)) ^ p.1 r) *
              ((∏ r : Fin g, star (rootGrid ρ M m₂ r) ^ p.2 r) * cExt p.2 ai.2 bj.2) := by
        have hk_s := (Complex.summable_diagSeriesKernel_of_mem_diagConvDomain
          (hk.subset_diagConvDomain (pM M m₁).2) (hk.subset_diagConvDomain (pM M m₂).2)).norm
        have h_prod := hk_s.mul_of_nonneg (hΦadj_sum (pM M m₂)).norm (fun _ ↦ norm_nonneg _)
          (fun _ ↦ norm_nonneg _)
        exact Summable.of_norm_bounded (h_prod.mul_left ‖star (rootWeight M ai.1.1 m₁) *
            rootWeight M bj.1.1 m₂‖) fun p ↦ by
          dsimp only [pM, Complex.star_def]; rw [mul_assoc, norm_mul, norm_mul, norm_mul]
      have h_inner_m (m₁ m₂ : Fin g → Fin M) :
          star (rootWeight M ai.1.1 m₁) * rootWeight M bj.1.1 m₂ *
            ⟪e_j ai.2, Kk (pM M m₁) (pM M m₂)
              (((Φ (pM M m₂)).toEuclideanLin.toContinuousLinearMap).adjoint (e_j bj.2))⟫_ℂ =
          ∑' p : (Fin g → ℕ) × (Fin g → ℕ),
            star (rootWeight M ai.1.1 m₁) * rootWeight M bj.1.1 m₂ *
              ((kc p.1 : ℂ) * ∏ r : Fin g, (rootGrid ρ M m₁ r * star (rootGrid ρ M m₂ r)) ^ p.1 r) *
              ((∏ r : Fin g, star (rootGrid ρ M m₂ r) ^ p.2 r) * cExt p.2 ai.2 bj.2) := by
        rw [hterm_m m₁ m₂, hk.eq_diagSeriesKernel (pM M m₁).2 (pM M m₂).2,
          Complex.diagSeriesKernel_def, hΦadj_eq (pM M m₂)]
        have hk_s := Complex.summable_diagSeriesKernel_of_mem_diagConvDomain
          (hk.subset_diagConvDomain (pM M m₁).2) (hk.subset_diagConvDomain (pM M m₂).2)
        rw [tsum_mul_tsum_of_summable_norm hk_s.norm (hΦadj_sum (pM M m₂)).norm, ← tsum_mul_left]
        exact tsum_congr fun p ↦ by dsimp only [pM]; simp only [Complex.star_def]; ring
      have heq_m :
          (∑ m₁ : Fin g → Fin M, star (rootWeight M ai.1.1 m₁) *
            ∑ m₂ : Fin g → Fin M, rootWeight M bj.1.1 m₂ * ⟪e_j ai.2, Kk (pM M m₁) (pM M m₂)
              (((Φ (pM M m₂)).toEuclideanLin.toContinuousLinearMap).adjoint (e_j bj.2))⟫_ℂ) =
          ∑ m₁ : Fin g → Fin M, ∑ m₂ : Fin g → Fin M, ∑' p : (Fin g → ℕ) × (Fin g → ℕ),
            star (rootWeight M ai.1.1 m₁) * rootWeight M bj.1.1 m₂ *
              ((kc p.1 : ℂ) * ∏ r : Fin g, (rootGrid ρ M m₁ r * star (rootGrid ρ M m₂ r)) ^ p.1 r) *
              ((∏ r : Fin g, star (rootGrid ρ M m₂ r) ^ p.2 r) * cExt p.2 ai.2 bj.2) := by
        refine Finset.sum_congr rfl fun m₁ _ ↦ ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m₂ _ ↦ ?_; rw [← h_inner_m m₁ m₂]; ring
      have hswap_inner (m₁ : Fin g → Fin M) :
          (∑ m₂ : Fin g → Fin M, ∑' p : (Fin g → ℕ) × (Fin g → ℕ),
            star (rootWeight M ai.1.1 m₁) * rootWeight M bj.1.1 m₂ *
              ((kc p.1 : ℂ) * ∏ r : Fin g, (rootGrid ρ M m₁ r * star (rootGrid ρ M m₂ r)) ^ p.1 r) *
              ((∏ r : Fin g, star (rootGrid ρ M m₂ r) ^ p.2 r) * cExt p.2 ai.2 bj.2)) =
          ∑' p : (Fin g → ℕ) × (Fin g → ℕ), ∑ m₂ : Fin g → Fin M,
            star (rootWeight M ai.1.1 m₁) * rootWeight M bj.1.1 m₂ *
              ((kc p.1 : ℂ) * ∏ r : Fin g, (rootGrid ρ M m₁ r * star (rootGrid ρ M m₂ r)) ^ p.1 r) *
              ((∏ r : Fin g, star (rootGrid ρ M m₂ r) ^ p.2 r) * cExt p.2 ai.2 bj.2) :=
        (Summable.tsum_finsetSum fun m₂ _ ↦ h_pair_sum m₁ m₂).symm
      rw [heq_m]; simp_rw [hswap_inner]
      rw [← Summable.tsum_finsetSum fun m₁ _ ↦ summable_sum fun m₂ _ ↦ h_pair_sum m₁ m₂]
      refine tsum_congr fun p ↦ ?_
      trans ∑ m₁ : Fin g → Fin M, ∑ m₂ : Fin g → Fin M,
          (kc p.1 : ℂ) * cExt p.2 ai.2 bj.2 *
            (star (rootWeight M ai.1.1 m₁) * ∏ r : Fin g, (rootGrid ρ M m₁ r) ^ p.1 r) *
            star (star (rootWeight M bj.1.1 m₂) *
              ∏ r : Fin g, (rootGrid ρ M m₂ r) ^ (p.1 + p.2) r)
      · refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ ?_
        simp only [star_mul', star_prod, star_pow, mul_pow, Finset.prod_mul_distrib,
          Pi.add_apply, pow_add, Complex.star_def, starRingEnd_self_apply]; ring
      · rw [star_sum]
        have hfac1 (m₁ : Fin g → Fin M) :
            (∑ m₂ : Fin g → Fin M, (kc p.1 : ℂ) * cExt p.2 ai.2 bj.2 *
              (star (rootWeight M ai.1.1 m₁) * ∏ r : Fin g, (rootGrid ρ M m₁ r) ^ p.1 r) *
              star (star (rootWeight M bj.1.1 m₂) *
                ∏ r : Fin g, (rootGrid ρ M m₂ r) ^ (p.1 + p.2) r)) =
            ((kc p.1 : ℂ) * cExt p.2 ai.2 bj.2 *
              (star (rootWeight M ai.1.1 m₁) * ∏ r : Fin g, (rootGrid ρ M m₁ r) ^ p.1 r)) *
              ∑ m₂ : Fin g → Fin M, star (star (rootWeight M bj.1.1 m₂) *
                ∏ r : Fin g, (rootGrid ρ M m₂ r) ^ (p.1 + p.2) r) := by rw [← Finset.mul_sum]
        rw [Finset.sum_congr rfl fun m₁ _ ↦ hfac1 m₁, ← Finset.sum_mul, ← Finset.mul_sum]
    obtain ⟨B, hB0, hB⟩ := hbound_entry bj.2 ai.2
    have hk_dom : Summable fun v : Fin g → ℕ ↦ kc v * ∏ r : Fin g, ρ ^ (2 * v r) := by
      have h1 := Complex.summable_diagSeriesKernel_of_mem_diagConvDomain
        (hk.subset_diagConvDomain hρΩ) (hk.subset_diagConvDomain hρΩ)
      exact (Complex.reCLM.summable h1).congr fun v ↦ by
        change ((kc v : ℂ) * ∏ r : Fin g, ((ρ : ℂ) * starRingEnd ℂ (ρ : ℂ)) ^ v r).re = _
        have hp : (∏ r : Fin g, ((ρ : ℂ) * starRingEnd ℂ (ρ : ℂ)) ^ v r) =
            ((∏ r : Fin g, ρ ^ (2 * v r) : ℝ) : ℂ) := by
          push_cast; refine Finset.prod_congr rfl fun r _ ↦ ?_
          rw [Complex.conj_ofReal, ← pow_two, ← pow_mul, mul_comm]
        rw [hp, ← Complex.ofReal_mul, Complex.ofReal_re]
    have htsum_lim := tendsto_fourier_doubleSeries_caratheodory hk.coeff_pos hρpos hB0 hk_dom hB
      ai.1.1 bj.1.1
    simp_rw [h_entry_eq]
    have hval : (scale kc ai.1.1)⁻¹ * (scale ℓc bj.1.1)⁻¹ *
        (if ai.1.1 ≤ bj.1.1 then (kc ai.1.1 : ℂ) * (∏ r : Fin g, (ρ : ℂ) ^ ai.1.1 r) *
          (∏ r : Fin g, (ρ : ℂ) ^ bj.1.1 r) * cExt (bj.1.1 - ai.1.1) ai.2 bj.2 else 0) =
        caratheodoryBlockMatrix kc ℓc (F := G) cExt ai bj := by
      rw [caratheodoryBlockMatrix_apply]; by_cases hab : ai.1.1 ≤ bj.1.1
      · simp only [hab, ↓reduceIte]
        have hsqrt : ((Real.sqrt (kc ai.1.1) : ℝ) : ℂ) * ((Real.sqrt (kc ai.1.1) : ℝ) : ℂ) =
            (kc ai.1.1 : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hk.coeff_pos ai.1.1).le]
        have hdiv : ((Real.sqrt (kc ai.1.1 / ℓc bj.1.1) : ℝ) : ℂ) =
            ((Real.sqrt (kc ai.1.1) : ℝ) : ℂ) / ((Real.sqrt (ℓc bj.1.1) : ℝ) : ℂ) := by
          rw [Real.sqrt_div (hk.coeff_pos ai.1.1).le, Complex.ofReal_div]
        have hne_s1 : ((Real.sqrt (kc ai.1.1) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hk.coeff_pos ai.1.1)).ne'
        have hne_s2 : ((Real.sqrt (ℓc bj.1.1) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hℓ.coeff_pos bj.1.1)).ne'
        have hne_p1 : (∏ r : Fin g, (ρ : ℂ) ^ ai.1.1 r) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hρpos.ne')
        have hne_p2 : (∏ r : Fin g, (ρ : ℂ) ^ bj.1.1 r) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hρpos.ne')
        dsimp only [scale]; rw [hdiv, ← hsqrt]; field_simp [hne_s1, hne_s2, hne_p1, hne_p2]
      · simp [hab]
    exact hval ▸ tendsto_const_nhds.mul htsum_lim
  let α (M : ℕ) (ai : G × Fin J) : ℂ := ⟪z_k M ai, T (x_ℓ M)⟫_ℂ
  have hα_lim (ai : G × Fin J) : Tendsto (fun M ↦ α M ai) atTop
      (𝓝 (((caratheodoryBlockMatrix kc ℓc (F := G) cExt).mulVec x.ofLp) ai)) := by
    have hα_eq (M : ℕ) : α M ai = ∑ bj : G × Fin J, x.ofLp bj *
        ⟪z_k M ai, (scale ℓc bj.1.1)⁻¹ • T (∑ m : Fin g → Fin M,
          rootWeight M bj.1.1 m • RKHS.kerFun (RKHS.OfKernel Kℓ) (pM M m) (e_j bj.2))⟫_ℂ := by
      simp only [α, x_ℓ, map_sum, map_smul, inner_sum, inner_smul_right]
      exact Finset.sum_congr rfl fun bj _ ↦ by rw [div_eq_mul_inv]; ring
    simp_rw [hα_eq, Matrix.mulVec, dotProduct]
    exact tendsto_finsetSum Finset.univ fun bj _ ↦
      ((hTx_entry ai bj).mul tendsto_const_nhds).congr fun _ ↦ mul_comm _ _
  let ε_gram (M : ℕ) : ℝ := 1 + ∑ p : G × Fin J, ∑ q : G × Fin J,
    ‖⟪z_k M p, z_k M q⟫_ℂ - if p = q then (1 : ℂ) else 0‖
  have hε_lim : Tendsto ε_gram atTop (𝓝 1) := by
    have h0 : Tendsto (fun M ↦ ∑ p : G × Fin J, ∑ q : G × Fin J,
        ‖⟪z_k M p, z_k M q⟫_ℂ - if p = q then (1 : ℂ) else 0‖) atTop (𝓝 0) := by
      have hterm (p q : G × Fin J) :
          Tendsto (fun M ↦ ‖⟪z_k M p, z_k M q⟫_ℂ - if p = q then (1 : ℂ) else 0‖) atTop
            (𝓝 0) := by
        have h1 := ((hgram_lim hk Kk (fun z w ↦ by
          rw [hk_ker]; dsimp only [Kk]; rw [scalarOpKernel_def, Matrix.of_apply]) p q).sub
            (tendsto_const_nhds (x := if p = q then (1 : ℂ) else 0))).norm
        simpa [sub_self] using h1
      simpa using tendsto_finsetSum (Finset.univ : Finset (G × Fin J)) fun p _ ↦
        tendsto_finsetSum (Finset.univ : Finset (G × Fin J)) fun q _ ↦ hterm p q
    simpa using tendsto_const_nhds.add h0
  have hbessel (M : ℕ) : ∑ ai : G × Fin J, ‖α M ai‖ ^ 2 ≤ ε_gram M * ‖x_ℓ M‖ ^ 2 := by
    have hnorm_sum : ∑ ai : G × Fin J, ‖α M ai‖ ^ 2 =
        (⟪∑ ai : G × Fin J, α M ai • z_k M ai, T (x_ℓ M)⟫_ℂ).re := by
      have h1 : (∑ ai : G × Fin J, ((‖α M ai‖ ^ 2 : ℝ) : ℂ)) =
          ⟪∑ ai : G × Fin J, α M ai • z_k M ai, T (x_ℓ M)⟫_ℂ := by
        rw [sum_inner]; refine Finset.sum_congr rfl fun ai _ ↦ ?_; rw [inner_smul_left]
        change ((‖α M ai‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ (α M ai) * α M ai
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
      rw [← h1, Complex.re_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Complex.ofReal_re _
    have hTx_le : ‖T (x_ℓ M)‖ ^ 2 ≤ ‖x_ℓ M‖ ^ 2 := by
      have h1 : ‖T (x_ℓ M)‖ ≤ ‖x_ℓ M‖ := by
        simpa only [one_mul] using T.le_of_opNorm_le hT_norm (x_ℓ M)
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    exact (bessel_sum_sq_le (z_k M) (α M) (T (x_ℓ M)) hnorm_sum).trans
      (mul_le_mul_of_nonneg_left hTx_le (by positivity))
  have hlhs_lim : Tendsto (fun M ↦ ∑ ai : G × Fin J, ‖α M ai‖ ^ 2) atTop
      (𝓝 (‖(caratheodoryBlockMatrix kc ℓc (F := G) cExt).toEuclideanLin.toContinuousLinearMap x‖ ^
        2)) := by
    rw [EuclideanSpace.norm_sq_eq]
    exact tendsto_finsetSum Finset.univ fun ai _ ↦ ((hα_lim ai).norm).pow 2
  have hrhs_lim : Tendsto (fun M ↦ ε_gram M * ‖x_ℓ M‖ ^ 2) atTop (𝓝 (‖x‖ ^ 2)) := by
    simpa using hε_lim.mul hxℓ_lim
  exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim (Eventually.of_forall hbessel)

/-- A pair `(k, ℓ)` of diagonal holomorphic kernels on `Ω` with coefficient sequences `(kc, ℓc)`
is a complete Carathéodory pair if and only if `(kc, ℓc)` satisfies the matrix-theoretic complete
Carathéodory extension property `HasMatrixCompleteCaratheodory kc ℓc`. -/
theorem isCompleteCaratheodoryPair_iff_hasMatrixCompleteCaratheodory {Ω : Set (Fin g → ℂ)}
    {k ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc ℓc : (Fin g → ℕ) → ℝ}
    (hk : IsDiagHolomorphicKernelOn Ω k kc) (hℓ : IsDiagHolomorphicKernelOn Ω ℓ ℓc) :
    IsCompleteCaratheodoryPair (Ω := Ω) k ℓ kc ℓc ↔ HasMatrixCompleteCaratheodory kc ℓc := by
  rw [isCompleteCaratheodoryPair_def, hasMatrixCompleteCaratheodory_def]
  constructor
  · intro hCC J hJ F hF c hC
    obtain ⟨cExt, hagree, hsum, hpsd⟩ := (hCC J hJ F hF c).mp hC
    exact ⟨cExt, hagree, fun G ↦
      caratheodoryBlockMatrix_contractive_of_posSemidef_multiplierDefect hk hℓ hsum hpsd G⟩
  · intro hM J hJ F hF c
    constructor
    · intro hC
      obtain ⟨cExt, hagree, hG⟩ := hM J hJ F hF c hC
      exact ⟨cExt, hagree,
        fun z hz ↦ summable_phi_of_contractive_caratheodory hk.coeff_pos hℓ.coeff_pos
          hℓ.subset_diagConvDomain hG hz,
        posSemidef_matrixMultiplierDefect_of_contractive_caratheodory hk hℓ hG⟩
    · intro ⟨cExt, hagree, hsum, hpsd⟩
      have hG :=
        caratheodoryBlockMatrix_contractive_of_posSemidef_multiplierDefect hk hℓ hsum hpsd F
      have heq : caratheodoryBlockMatrix kc ℓc (F := F) cExt =
          caratheodoryBlockMatrix kc ℓc (F := F) c := by
        ext ⟨a, i⟩ ⟨b, j⟩; simp only [caratheodoryBlockMatrix_apply]
        split_ifs with hab
        · rw [hagree _ (hF.sub_mem b.2 a.1)]
        · rfl
      rwa [heq] at hG

/-- If `(kc, ℓc)` are normalized positive multi-sequences satisfying
`HasMatrixCompleteCaratheodory kc ℓc`, then `kc a ≤ ℓc a` for every multi-index `a : Fin g → ℕ`. -/
theorem coeff_le_of_hasMatrixCompleteCaratheodory {kc ℓc : (Fin g → ℕ) → ℝ}
    (hk_pos : ∀ a, 0 < kc a) (hℓ_pos : ∀ a, 0 < ℓc a) (hk0 : kc 0 = 1) (hℓ0 : ℓc 0 = 1)
    (hCC : HasMatrixCompleteCaratheodory kc ℓc) : ∀ a : Fin g → ℕ, kc a ≤ ℓc a := by
  classical
  rw [hasMatrixCompleteCaratheodory_def] at hCC
  have hF : IsCoinvariant (({0} : Finset (Fin g → ℕ)) : Set (Fin g → ℕ)) :=
    isCoinvariant_iff.mpr ⟨⟨0, by simp⟩, fun b hb a hab ↦ by
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hb ⊢
      subst hb; exact le_antisymm hab fun _ ↦ Nat.zero_le _⟩
  let c : (Fin g → ℕ) → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
  have hC : ‖(caratheodoryBlockMatrix kc ℓc (F := ({0} : Finset (Fin g → ℕ)))
      c).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    have hval : (caratheodoryBlockMatrix kc ℓc (F := ({0} : Finset (Fin g → ℕ))) c).mulVec x.ofLp =
        x.ofLp := by
      ext ⟨a, i⟩
      have ha : a.1 = 0 := Finset.mem_singleton.mp a.2
      have hi : i = 0 := Fin.eq_zero i
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a]
      · simp only [caratheodoryBlockMatrix_apply, ha, le_refl, ↓reduceIte, hk0, hℓ0, div_one,
          Real.sqrt_one, Complex.ofReal_one, one_mul, c]
        rw [Finset.sum_eq_single i]
        · simp [hi]
        · intro j _ hji; exact (hji (by rw [Fin.eq_zero j, hi])).elim
        · intro hni; exact (hni (Finset.mem_univ i)).elim
      · intro b _ hba; exact (hba (Subtype.ext ((Finset.mem_singleton.mp b.2).trans ha.symm))).elim
      · intro hna; exact (hna (Finset.mem_univ a)).elim
    change ∑ p, ‖((caratheodoryBlockMatrix kc ℓc (F := ({0} : Finset (Fin g → ℕ))) c).mulVec
      x.ofLp) p‖ ^ 2 ≤ _
    rw [hval]
  obtain ⟨cExt, hagree, hG⟩ := hCC 1 le_rfl {0} hF c hC
  intro a
  let v : EuclideanSpace ℂ (({a} : Finset (Fin g → ℕ)) × Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℂ)
  have huniq : (Finset.univ : Finset (({a} : Finset (Fin g → ℕ)) × Fin 1)) =
      {(⟨a, Finset.mem_singleton_self a⟩, 0)} := by
    ext ⟨⟨b, hb⟩, j⟩; simp [Finset.mem_singleton.mp hb, Fin.eq_zero j]
  have hv_norm : ‖v‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
    simp [v, huniq]
  have hsq : ∑ p : ({a} : Finset (Fin g → ℕ)) × Fin 1,
      ‖((caratheodoryBlockMatrix kc ℓc (F := ({a} : Finset (Fin g → ℕ))) cExt).mulVec v.ofLp) p‖ ^ 2
      ≤ 1 := by
    have h1 := ContinuousLinearMap.le_of_opNorm_le _ (hG {a}) v; rw [hv_norm, mul_one] at h1
    have h2 := (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (one_pow 2)
    rwa [EuclideanSpace.norm_sq_eq] at h2
  have hsingle : ∑ p : ({a} : Finset (Fin g → ℕ)) × Fin 1,
      ‖((caratheodoryBlockMatrix kc ℓc (F := ({a} : Finset (Fin g → ℕ))) cExt).mulVec v.ofLp) p‖ ^ 2
      = kc a / ℓc a := by
    rw [huniq, Finset.sum_singleton]
    have hmul :
        ((caratheodoryBlockMatrix kc ℓc (F := ({a} : Finset (Fin g → ℕ))) cExt).mulVec v.ofLp)
          (⟨a, Finset.mem_singleton_self a⟩, 0) = ((Real.sqrt (kc a / ℓc a) : ℝ) : ℂ) := by
      simp only [Matrix.mulVec, dotProduct, huniq, Finset.sum_singleton,
        caratheodoryBlockMatrix_apply, le_refl, ↓reduceIte]
      have haa : a - a = 0 := funext fun _ ↦ Nat.sub_self _
      change ((Real.sqrt (kc a / ℓc a) : ℝ) : ℂ) * cExt (a - a) 0 0 * 1 = _
      rw [haa, hagree 0 (Finset.mem_singleton_self 0)]; simp [c]
    rw [hmul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (div_nonneg (hk_pos a).le (hℓ_pos a).le)]
  rw [hsingle, div_le_one (hℓ_pos a)] at hsq; exact hsq

end CaratheodoryEquivalence
end Papers.arxiv_2405_16319
