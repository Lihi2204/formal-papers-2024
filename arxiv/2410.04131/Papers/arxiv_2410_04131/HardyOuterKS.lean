module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaikishan, Sneh Lata, Dinesh Singh, "A
   several variables Kowalski-S\lodkowski theorem for topological spaces", arXiv:2410.04131,
   https://arxiv.org/abs/2410.04131. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachAlgebra.KowalskiSlodkowski.Main
public import Papers.arxiv_2410_04131.HardyOuterTools

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Kowalski–Słodkowski Theorem for One-Variable Hardy Spaces (`arXiv:2410.04131`)

This module formalizes the one-variable Hardy-space Kowalski–Słodkowski results of Jaikishan,
Sneh Lata, and Dinesh Singh, *"A several variables Kowalski-Słodkowski theorem for topological
spaces"* (`arXiv:2410.04131`, `KS-several-variables-3.tex`), strictly under standard Lean axioms,
covering all exponents $0 < p \le \infty$ (`PolydiscHardy p 1` for $0 < p < \infty$,
`Complex.DiskHardySpace p` for $1 \le p < \infty$, and
`Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)` for $p = \infty$):

1. **Theorem 2.1 (`\label{SD-improved}`, lines 232–242)**:
   `hardy_ks_polydiscHardyOne`, `hardy_ks_diskHardySpace`, `hardy_ks_hInfty`.
2. **Theorem 1.7 (`\label{SD-h}`, lines 182–192; Sebastian–Daniel [2021, Theorem 3.1])**:
   `sebastian_daniel_hardy`, `sebastian_daniel_hInfty`.
3. **Theorem 1.3 (`\label{MR1}`, lines 107–111; Mashreghi–Ransford [2015, Theorem 2.1])**:
   `mashreghi_ransford_hardy`, `mashreghi_ransford_diskHardySpace`,
   `mashreghi_ransford_hInfty`.
4. **Theorem 2.2 (`\label{SD-pre1}`, lines 256–270)**:
   `hardy_weighted_composition_polydiscHardyOne`, `hardy_weighted_composition_diskHardySpace`,
   `hardy_weighted_composition_hInfty`.
-/

public section

open Filter Function Metric Set Topology
open Complex (HInftyBanachAlg IsOuterElement bcfZeroExtend)
open Complex.DiskHardySpace (ofPolydisc)

namespace Papers.arxiv_2410_04131

/-! ### 1. $H^\infty(\mathbb{D})$ Embedding and Action on `Complex.DiskHardySpace p` -/

private lemma ofPolydisc_zero {p : ℝ} [Fact (1 ≤ p)] [Fact (0 < p)] :
    ofPolydisc (0 : PolydiscHardy p 1) = (0 : Complex.DiskHardySpace p) := by
  refine Complex.DiskHardySpace.ext fun z _ ↦ ?_
  rw [Complex.DiskHardySpace.ofPolydisc_apply, PolydiscHardy.zero_apply,
    Complex.DiskHardySpace.zero_apply]

private lemma ofPolydisc_add {p : ℝ} [Fact (1 ≤ p)] [Fact (0 < p)]
    (f g : PolydiscHardy p 1) :
    ofPolydisc (f + g) = ofPolydisc f + ofPolydisc g := by
  refine Complex.DiskHardySpace.ext fun z _ ↦ ?_
  rw [Complex.DiskHardySpace.add_apply, Complex.DiskHardySpace.ofPolydisc_apply,
    Complex.DiskHardySpace.ofPolydisc_apply, Complex.DiskHardySpace.ofPolydisc_apply,
    PolydiscHardy.add_apply]

private lemma ofPolydisc_sub {p : ℝ} [Fact (1 ≤ p)] [Fact (0 < p)]
    (f g : PolydiscHardy p 1) :
    ofPolydisc (f - g) = ofPolydisc f - ofPolydisc g := by
  refine Complex.DiskHardySpace.ext fun z _ ↦ ?_
  rw [Complex.DiskHardySpace.sub_apply, Complex.DiskHardySpace.ofPolydisc_apply,
    Complex.DiskHardySpace.ofPolydisc_apply, Complex.DiskHardySpace.ofPolydisc_apply,
    PolydiscHardy.sub_apply]

private lemma ofPolydisc_smul {p : ℝ}
    (c : ℂ) (f : PolydiscHardy p 1) :
    ofPolydisc (c • f) = c • ofPolydisc f := by
  refine Complex.DiskHardySpace.ext fun z _ ↦ ?_
  rw [Complex.DiskHardySpace.smul_apply, Complex.DiskHardySpace.ofPolydisc_apply,
    Complex.DiskHardySpace.ofPolydisc_apply, PolydiscHardy.smul_apply]

/-- The canonical $\mathbb{C}$-linear embedding
$H^\infty(\mathbb{D}) \hookrightarrow H^p(\mathbb{D})$ into `Complex.DiskHardySpace p`. -/
noncomputable def hInftyToDiskHardySpace (p : ℝ) [Fact (1 ≤ p)] :
    HInftyBanachAlg (ball (0 : ℂ) 1) →ₗ[ℂ] Complex.DiskHardySpace p where
  toFun a :=
    have _ : Fact (0 < p) := ⟨lt_of_lt_of_le zero_lt_one Fact.out⟩
    ofPolydisc (hInftyToPolydiscHardy p a)
  map_add' a b := by
    have _ : Fact (0 < p) := ⟨lt_of_lt_of_le zero_lt_one Fact.out⟩
    simp only [map_add, ofPolydisc_add]
  map_smul' c a := by
    have _ : Fact (0 < p) := ⟨lt_of_lt_of_le zero_lt_one Fact.out⟩
    simp only [RingHom.id_apply, map_smul, ofPolydisc_smul]

@[simp, grind =]
theorem hInftyToDiskHardySpace_apply_of_mem (p : ℝ) [Fact (1 ≤ p)]
    (a : HInftyBanachAlg (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    hInftyToDiskHardySpace p a z = a.1 ⟨z, hz⟩ := by
  have _ : Fact (0 < p) := ⟨lt_of_lt_of_le zero_lt_one Fact.out⟩
  change ofPolydisc (hInftyToPolydiscHardy p a) z = a.1 ⟨z, hz⟩
  rw [Complex.DiskHardySpace.ofPolydisc_apply,
    hInftyToPolydiscHardy_apply_of_mem p a (Complex.DiskHardySpace.mem_unitPolydisc_one_iff.mpr hz)]

/-- Pointwise multiplier action of $H^\infty(\mathbb{D})$ on `Complex.DiskHardySpace p`,
sending `(a, f)` to $z \mapsto a(z) f(z)$. -/
noncomputable def hInftyMulDiskHardySpace (p : ℝ) [Fact (1 ≤ p)]
    (a : HInftyBanachAlg (ball (0 : ℂ) 1)) (f : Complex.DiskHardySpace p) :
    Complex.DiskHardySpace p :=
  have _ : Fact (0 < p) := ⟨lt_of_lt_of_le zero_lt_one Fact.out⟩
  ofPolydisc (hInftyMulPolydiscHardy p a f.toPolydisc)

@[simp, grind =]
theorem hInftyMulDiskHardySpace_apply_of_mem (p : ℝ) [Fact (1 ≤ p)]
    (a : HInftyBanachAlg (ball (0 : ℂ) 1)) (f : Complex.DiskHardySpace p)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    hInftyMulDiskHardySpace p a f z = a.1 ⟨z, hz⟩ * f z := by
  have _ : Fact (0 < p) := ⟨lt_of_lt_of_le zero_lt_one Fact.out⟩
  change ofPolydisc (hInftyMulPolydiscHardy p a f.toPolydisc) z = a.1 ⟨z, hz⟩ * f z
  rw [Complex.DiskHardySpace.ofPolydisc_apply,
    hInftyMulPolydiscHardy_apply_of_mem p a f.toPolydisc
      (Complex.DiskHardySpace.mem_unitPolydisc_one_iff.mpr hz),
    Complex.DiskHardySpace.apply_eq_toPolydisc]

/-! ### 2. Kowalski–Słodkowski Theorem on $H^\infty(\mathbb{D})$ -/

private lemma hardy_ks_hInfty_normalized
    {G : HInftyBanachAlg (ball (0 : ℂ) 1) → ℂ} (h0 : G 0 = 0)
    (hks : ∀ f₁ f₂ : HInftyBanachAlg (ball (0 : ℂ) 1),
      ¬ IsOuterElement (algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (G f₁ - G f₂) -
        (f₁ - f₂))) :
    ∃ (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1),
      ∀ f : HInftyBanachAlg (ball (0 : ℂ) 1), G f = f.1 ⟨w, hw⟩ := by
  have hspec : NormedAlgebra.IsAdditiveSpectral G :=
    (NormedAlgebra.isAdditiveSpectral_iff G).mpr ⟨h0, fun x y ↦
      spectrum.mem_iff.mpr fun hu ↦ hks x y (Complex.isOuterElement_of_isUnit hu)⟩
  let χ : HInftyBanachAlg (ball (0 : ℂ) 1) →ₐ[ℂ] ℂ := hspec.toAlgHom
  have hχ : ∀ f, χ f = G f := hspec.toAlgHom_apply
  set w : ℂ := χ hInftyCoord
  have hw_le : ‖w‖ ≤ 1 := by
    have h1 : ‖G hInftyCoord - G 0‖ ≤ ‖hInftyCoord - 0‖ := hspec.norm_sub_le hInftyCoord 0
    rw [h0, sub_zero, sub_zero, ← hχ hInftyCoord] at h1
    exact h1.trans norm_hInftyCoord_le_one
  have hw_ne : ‖w‖ ≠ 1 := by
    intro hw1
    let u : HInftyBanachAlg (ball (0 : ℂ) 1) :=
      hInftyCoord - algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) w
    have hGu : G u = 0 := by
      rw [← hχ u, map_sub, AlgHom.commutes]; exact sub_self w
    have hneg : algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (G u - G 0) - (u - 0) =
        (-1 : ℂ) • u := by
      rw [hGu, h0, sub_self, map_zero, zero_sub, sub_zero, neg_one_smul]
    exact hks u 0 (hneg ▸ isOuterElement_smul_of_ne_zero (by norm_num : (-1 : ℂ) ≠ 0)
      (isOuterElement_coord_sub_of_norm_eq_one hw1))
  have hw : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (lt_of_le_of_ne hw_le hw_ne)
  refine ⟨w, hw, fun f ↦ ?_⟩
  obtain ⟨b, hb⟩ := exists_hInfty_sub_const_eq_coord_sub_mul f hw
  have hmap := congrArg χ hb
  simp only [map_sub, map_mul, AlgHom.commutes] at hmap
  change χ f - f.1 ⟨w, hw⟩ = (χ hInftyCoord - w) * χ b at hmap
  rw [← hχ f]
  exact sub_eq_zero.mp (by rw [hmap, sub_self, zero_mul])

/-- Every non-zero functional on $H^\infty(\mathbb{D})$ vanishing at $0$ and satisfying the
outer-function Kowalski–Słodkowski non-containment condition is a non-zero scalar multiple of a
point evaluation on the open unit disc. -/
theorem hardy_ks_hInfty
    {F : HInftyBanachAlg (ball (0 : ℂ) 1) → ℂ} (hne : ∃ f, F f ≠ 0) (h0 : F 0 = 0)
    (hks : ∀ f₁ f₂ : HInftyBanachAlg (ball (0 : ℂ) 1),
      ¬ IsOuterElement (algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (F f₁ - F f₂) -
        F 1 • (f₁ - f₂))) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1),
      ∀ f : HInftyBanachAlg (ball (0 : ℂ) 1), F f = c * f.1 ⟨w, hw⟩ := by
  have hF1 : F 1 ≠ 0 := by
    intro h1
    obtain ⟨f₁, hf₁⟩ := hne
    have h := hks f₁ 0
    rw [h0, h1, sub_zero, zero_smul, sub_zero] at h
    exact h (isOuterElement_const_of_ne_zero hf₁)
  let G : HInftyBanachAlg (ball (0 : ℂ) 1) → ℂ := fun f ↦ F f / F 1
  have hGks : ∀ f₁ f₂ : HInftyBanachAlg (ball (0 : ℂ) 1),
      ¬ IsOuterElement (algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (G f₁ - G f₂) -
        (f₁ - f₂)) := fun f₁ f₂ hout ↦ by
    have heq : F 1 • (algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (G f₁ - G f₂) - (f₁ - f₂)) =
        algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (F f₁ - F f₂) - F 1 • (f₁ - f₂) := by
      rw [smul_sub, Algebra.smul_def, ← map_mul]; congr 2; dsimp only [G]
      rw [← sub_div, mul_div_cancel₀ _ hF1]
    exact hks f₁ f₂ (heq ▸ isOuterElement_smul_of_ne_zero hF1 hout)
  obtain ⟨w, hw, hGw⟩ := hardy_ks_hInfty_normalized (by simp [G, h0]) hGks
  refine ⟨F 1, hF1, w, hw, fun f ↦ ?_⟩
  have hf := hGw f; dsimp only [G] at hf; rw [← hf, mul_div_cancel₀ _ hF1]

/-! ### 3. Kowalski–Słodkowski Theorem on $H^p(\mathbb{D})$ ($0 < p < \infty$) -/

private lemma exists_eval_on_hInfty {p : ℝ} [Fact (0 < p)]
    {G : PolydiscHardy p 1 → ℂ} (h0 : G 0 = 0)
    (hks : ∀ f₁ f₂ : PolydiscHardy p 1,
      ¬ IsOuterPolydiscHardyOne ((G f₁ - G f₂) • hInftyToPolydiscHardy p 1 - (f₁ - f₂))) :
    ∃ (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1),
      ∀ a : HInftyBanachAlg (ball (0 : ℂ) 1), G (hInftyToPolydiscHardy p a) = a.1 ⟨w, hw⟩ := by
  let g : HInftyBanachAlg (ball (0 : ℂ) 1) → ℂ := fun a ↦ G (hInftyToPolydiscHardy p a)
  have hgks : ∀ a₁ a₂ : HInftyBanachAlg (ball (0 : ℂ) 1),
      ¬ IsOuterElement (algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (g a₁ - g a₂) -
        (a₁ - a₂)) := fun a₁ a₂ hout ↦ by
    have heq : hInftyToPolydiscHardy p
        (algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (g a₁ - g a₂) - (a₁ - a₂)) =
        (G (hInftyToPolydiscHardy p a₁) - G (hInftyToPolydiscHardy p a₂)) •
          hInftyToPolydiscHardy p 1 -
          (hInftyToPolydiscHardy p a₁ - hInftyToPolydiscHardy p a₂) := by
      rw [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, map_sub]
    exact hks _ _ (heq ▸ isOuterPolydiscHardyOne_of_isOuterElement p hout)
  exact hardy_ks_hInfty_normalized (by simp [h0]) hgks

private lemma shift_eval_on_hInfty_of_isOuter {p : ℝ} [Fact (0 < p)]
    {G : PolydiscHardy p 1 → ℂ}
    (hks : ∀ f₁ f₂ : PolydiscHardy p 1,
      ¬ IsOuterPolydiscHardyOne ((G f₁ - G f₂) • hInftyToPolydiscHardy p 1 - (f₁ - f₂)))
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (hGw : ∀ a : HInftyBanachAlg (ball (0 : ℂ) 1), G (hInftyToPolydiscHardy p a) = a.1 ⟨w, hw⟩)
    {O : PolydiscHardy p 1} (hO : IsOuterPolydiscHardyOne O) :
    ∀ a : HInftyBanachAlg (ball (0 : ℂ) 1),
      G (O + hInftyToPolydiscHardy p a) = G O + a.1 ⟨w, hw⟩ := by
  let H : PolydiscHardy p 1 → ℂ := fun g ↦ G (O + g) - G O
  have hHks : ∀ g₁ g₂ : PolydiscHardy p 1,
      ¬ IsOuterPolydiscHardyOne ((H g₁ - H g₂) • hInftyToPolydiscHardy p 1 - (g₁ - g₂)) :=
    fun g₁ g₂ ↦ by
      have heq : (H g₁ - H g₂) • hInftyToPolydiscHardy p 1 - (g₁ - g₂) =
          (G (O + g₁) - G (O + g₂)) • hInftyToPolydiscHardy p 1 - ((O + g₁) - (O + g₂)) := by
        simp only [H, sub_sub_sub_cancel_right, add_sub_add_left_eq_sub]
      rw [heq]; exact hks (O + g₁) (O + g₂)
  obtain ⟨wO, hwO, hHwO⟩ := exists_eval_on_hInfty (by simp [H]) hHks
  have hw_eq : wO = w := by
    by_contra hne
    let c : ℂ := -G O / (wO - w)
    let a : HInftyBanachAlg (ball (0 : ℂ) 1) := c • hInftyCoord
    let f₁ : PolydiscHardy p 1 := O + hInftyToPolydiscHardy p a
    let f₂ : PolydiscHardy p 1 := hInftyToPolydiscHardy p a
    have hGf₁ : G f₁ = G O + c * wO := by
      have h1 := hHwO a; dsimp only [H] at h1
      have ha_val : a.1 ⟨wO, hwO⟩ = c * wO := by
        change c * hInftyCoord.1 ⟨wO, hwO⟩ = c * wO; rw [hInftyCoord_apply]
      rw [ha_val] at h1; exact eq_add_of_sub_eq' h1
    have hGf₂ : G f₂ = c * w := by
      rw [hGw a]; change c * hInftyCoord.1 ⟨w, hw⟩ = c * w; rw [hInftyCoord_apply]
    have hdiff : G f₁ - G f₂ = 0 := by
      rw [hGf₁, hGf₂]
      calc G O + c * wO - c * w = G O + c * (wO - w) := by ring
        _ = G O + (-G O) := by rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hne)]
        _ = 0 := by ring
    have heq : (G f₁ - G f₂) • hInftyToPolydiscHardy p 1 - (f₁ - f₂) = (-1 : ℂ) • O := by
      rw [hdiff, zero_smul, zero_sub, show f₁ - f₂ = O by simp [f₁, f₂], neg_one_smul]
    exact hks f₁ f₂ (heq ▸ isOuterPolydiscHardyOne_smul_of_ne_zero (by norm_num : (-1 : ℂ) ≠ 0) hO)
  subst hw_eq
  exact fun a ↦ eq_add_of_sub_eq' (hHwO a)

private lemma eval_eq_of_isOuter {p : ℝ} [Fact (0 < p)]
    {G : PolydiscHardy p 1 → ℂ} (h0 : G 0 = 0)
    (hks : ∀ f₁ f₂ : PolydiscHardy p 1,
      ¬ IsOuterPolydiscHardyOne ((G f₁ - G f₂) • hInftyToPolydiscHardy p 1 - (f₁ - f₂)))
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (hGw : ∀ a : HInftyBanachAlg (ball (0 : ℂ) 1), G (hInftyToPolydiscHardy p a) = a.1 ⟨w, hw⟩)
    {O : PolydiscHardy p 1} (hO : IsOuterPolydiscHardyOne O) :
    G O = O (fun _ ↦ w) := by
  by_contra hneq
  obtain ⟨O₂, g, hO₂, hfac⟩ := exists_hInfty_outer_mul_eq_hInfty p O
  have hOw : O (fun _ ↦ w) ≠ 0 := by
    simpa only [Complex.DiskHardySpace.ofPolydisc_apply] using
      (isOuterPolydiscHardyOne_iff.mp hO).apply_ne_zero hw
  have hO₂w : O₂.1 ⟨w, hw⟩ ≠ 0 := hO₂.1 ⟨w, hw⟩
  set β : ℂ := 1 - G O / O (fun _ ↦ w)
  have hβ : β ≠ 0 := fun hβ0 ↦ hneq <|
    (div_eq_one_iff_eq hOw).mp (sub_eq_zero.mp hβ0).symm
  set c : ℂ := Complex.log β / O₂.1 ⟨w, hw⟩
  have hexp_w : Complex.exp (c * O₂.1 ⟨w, hw⟩) = β := by
    rw [div_mul_cancel₀ _ hO₂w, Complex.exp_log hβ]
  let ψ : ℂ → ℂ := fun t ↦ -dslope (fun u : ℂ ↦ Complex.exp (c * u)) 0 t
  have hψ_diff : Differentiable ℂ ψ :=
    (differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
      (((differentiable_const c).mul differentiable_id).cexp.differentiableOn))).neg
  have hψ_mul : ∀ t : ℂ, t * ψ t = 1 - Complex.exp (c * t) := fun t ↦ by
    have hs := sub_smul_dslope (fun u : ℂ ↦ Complex.exp (c * u)) 0 t
    simp only [sub_zero, smul_eq_mul, mul_zero, Complex.exp_zero] at hs
    dsimp only [ψ]; rw [mul_neg, hs, neg_sub]
  have hψO₂_hol : Complex.IsBoundedHolomorphicOn (ball (0 : ℂ) 1)
      (fun z ↦ ψ (bcfZeroExtend O₂.1 z)) := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) ‖O₂‖).exists_bound_of_continuousOn
      hψ_diff.continuous.continuousOn
    refine Complex.isBoundedHolomorphicOn_iff.mpr
      ⟨hψ_diff.differentiableOn.comp O₂.2 (mapsTo_univ _ _), max M 0, le_max_right _ _,
        fun z _ ↦ (hM _ (mem_closedBall_zero_iff.mpr
          (Complex.norm_bcfZeroExtend_le_norm O₂ z))).trans (le_max_left _ _)⟩
  let ψO₂ : HInftyBanachAlg (ball (0 : ℂ) 1) := Complex.toHInftyBanachAlg hψO₂_hol
  let v : HInftyBanachAlg (ball (0 : ℂ) 1) := g * ψO₂
  have hv_val : ∀ z : ball (0 : ℂ) 1,
      v.1 z = O (fun _ ↦ z.1) * (1 - Complex.exp (c * O₂.1 z)) := fun z ↦ by
    have hgz := congrArg (fun h : PolydiscHardy p 1 ↦ h (fun _ ↦ z.1)) hfac
    have hz_poly : (fun _ : Fin 1 ↦ z.1) ∈ unitPolydisc 1 :=
      Complex.DiskHardySpace.mem_unitPolydisc_one_iff.mpr z.2
    rw [hInftyMulPolydiscHardy_apply_of_mem p O₂ O hz_poly,
      hInftyToPolydiscHardy_apply_of_mem p g hz_poly] at hgz
    have hψz : ψO₂.1 z = ψ (O₂.1 z) := by
      rw [Complex.coe_toHInftyBanachAlg_apply hψO₂_hol, Complex.bcfZeroExtend_of_mem O₂.1 z.2]
    calc v.1 z = g.1 z * ψO₂.1 z := rfl
      _ = (O₂.1 z * O (fun _ ↦ z.1)) * ψ (O₂.1 z) := by rw [← hgz, hψz]
      _ = O (fun _ ↦ z.1) * (O₂.1 z * ψ (O₂.1 z)) := by ring
      _ = O (fun _ ↦ z.1) * (1 - Complex.exp (c * O₂.1 z)) := by rw [hψ_mul]
  have hv_w : v.1 ⟨w, hw⟩ = G O := by
    rw [hv_val ⟨w, hw⟩, hexp_w]; dsimp only [β]; rw [sub_sub_cancel, mul_div_cancel₀ _ hOw]
  let a : HInftyBanachAlg (ball (0 : ℂ) 1) :=
    algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (G O) - v
  have ha_w : a.1 ⟨w, hw⟩ = 0 := by change G O - v.1 ⟨w, hw⟩ = 0; rw [hv_w, sub_self]
  have hG_shift : G (O + hInftyToPolydiscHardy p a) = G O := by
    rw [shift_eval_on_hInfty_of_isOuter hks hw hGw hO a, ha_w, add_zero]
  have hexp_hol : Complex.IsBoundedHolomorphicOn (ball (0 : ℂ) 1)
      (fun z ↦ -Complex.exp (c * bcfZeroExtend O₂.1 z)) := by
    refine Complex.isBoundedHolomorphicOn_iff.mpr
      ⟨(((differentiableOn_const c).mul O₂.2).cexp).neg, Real.exp (‖c‖ * ‖O₂‖),
        (Real.exp_pos _).le, fun z _ ↦ ?_⟩
    rw [norm_neg, Complex.norm_exp]
    refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (Complex.norm_bcfZeroExtend_le_norm O₂ z) (norm_nonneg c)
  let expTerm : HInftyBanachAlg (ball (0 : ℂ) 1) := Complex.toHInftyBanachAlg hexp_hol
  have hexp_unit : IsUnit expTerm := by
    refine (Complex.isUnit_hInftyBanachAlg_iff_exists_pos_lower_bound expTerm).mpr
      ⟨Real.exp (-(‖c‖ * ‖O₂‖)), Real.exp_pos _, fun z ↦ ?_⟩
    rw [Complex.coe_toHInftyBanachAlg_apply hexp_hol, Complex.bcfZeroExtend_of_mem O₂.1 z.2,
      norm_neg, Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have hre : -(‖c * O₂.1 z‖) ≤ (c * O₂.1 z).re := by
      linarith [(abs_le.mp (Complex.abs_re_le_norm (c * O₂.1 z))).1]
    have hbd : ‖c * O₂.1 z‖ ≤ ‖c‖ * ‖O₂‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm O₂.1 z)
        (norm_nonneg c)
    linarith
  have heq : (G (O + hInftyToPolydiscHardy p a) - G 0) • hInftyToPolydiscHardy p 1 -
      ((O + hInftyToPolydiscHardy p a) - 0) = hInftyMulPolydiscHardy p expTerm O := by
    refine PolydiscHardy.ext fun z hz ↦ ?_
    have hz_ball : z 0 ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0)
    have hz_eq : (fun _ : Fin 1 ↦ z 0) = z := by ext i; fin_cases i; rfl
    rw [hG_shift, h0, sub_zero, sub_zero, PolydiscHardy.sub_apply, PolydiscHardy.smul_apply,
      PolydiscHardy.add_apply, hInftyToPolydiscHardy_one_apply p hz,
      hInftyToPolydiscHardy_apply_of_mem p a hz, hInftyMulPolydiscHardy_apply_of_mem p expTerm O hz]
    have ha_z : a.1 ⟨z 0, hz_ball⟩ = G O - v.1 ⟨z 0, hz_ball⟩ := rfl
    have hexp_z : expTerm.1 ⟨z 0, hz_ball⟩ = -Complex.exp (c * O₂.1 ⟨z 0, hz_ball⟩) := by
      rw [Complex.coe_toHInftyBanachAlg_apply hexp_hol, Complex.bcfZeroExtend_of_mem O₂.1 hz_ball]
    rw [ha_z, hexp_z, hv_val ⟨z 0, hz_ball⟩, hz_eq]; ring
  exact hks (O + hInftyToPolydiscHardy p a) 0
    (heq ▸ isOuterPolydiscHardyOne_hInftyMul_of_isUnit p hexp_unit hO)

private lemma hardy_ks_polydiscHardyOne_normalized {p : ℝ} [Fact (0 < p)]
    {G : PolydiscHardy p 1 → ℂ} (h0 : G 0 = 0)
    (hks : ∀ f₁ f₂ : PolydiscHardy p 1,
      ¬ IsOuterPolydiscHardyOne ((G f₁ - G f₂) • hInftyToPolydiscHardy p 1 - (f₁ - f₂))) :
    ∃ w ∈ ball (0 : ℂ) 1, ∀ f : PolydiscHardy p 1, G f = f (fun _ ↦ w) := by
  obtain ⟨w, hw, hGw⟩ := exists_eval_on_hInfty h0 hks
  refine ⟨w, hw, fun f ↦ ?_⟩
  by_cases hf : f = 0
  · subst hf; rw [h0, PolydiscHardy.zero_apply]
  obtain ⟨I, O, _, hI_norm, hO_outer, hf_eq⟩ := exists_inner_outer_polydiscHardyOne p hf
  let f₂ : PolydiscHardy p 1 := (-2 : ℂ) • O
  have hf₂_outer : IsOuterPolydiscHardyOne f₂ :=
    isOuterPolydiscHardyOne_smul_of_ne_zero (by norm_num : (-2 : ℂ) ≠ 0) hO_outer
  have hGf₂ : G f₂ = (-2 : ℂ) * O (fun _ ↦ w) := by
    rw [eval_eq_of_isOuter h0 hks hw hGw hf₂_outer, PolydiscHardy.smul_apply]
  let G' : PolydiscHardy p 1 → ℂ := fun g ↦ G (f₂ + g) - G f₂
  have hG'0 : G' 0 = 0 := by simp [G']
  have hG'ks : ∀ g₁ g₂ : PolydiscHardy p 1,
      ¬ IsOuterPolydiscHardyOne ((G' g₁ - G' g₂) • hInftyToPolydiscHardy p 1 - (g₁ - g₂)) := by
    intro g₁ g₂
    have heq : (G' g₁ - G' g₂) • hInftyToPolydiscHardy p 1 - (g₁ - g₂) =
        (G (f₂ + g₁) - G (f₂ + g₂)) • hInftyToPolydiscHardy p 1 - ((f₂ + g₁) - (f₂ + g₂)) := by
      simp only [G', sub_sub_sub_cancel_right, add_sub_add_left_eq_sub]
    rw [heq]
    exact hks (f₂ + g₁) (f₂ + g₂)
  have hG'w : ∀ a : HInftyBanachAlg (ball (0 : ℂ) 1),
      G' (hInftyToPolydiscHardy p a) = a.1 ⟨w, hw⟩ := fun a ↦ by
    dsimp only [G']
    rw [shift_eval_on_hInfty_of_isOuter hks hw hGw hf₂_outer a, add_sub_cancel_left]
  let g₀ : PolydiscHardy p 1 :=
    hInftyMulPolydiscHardy p (I + algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) 2) O
  have hg₀_outer : IsOuterPolydiscHardyOne g₀ :=
    isOuterPolydiscHardyOne_hInftyMul_of_isUnit p (isUnit_add_two_of_norm_le_one hI_norm) hO_outer
  have hf_add : f₂ + g₀ = f := by
    refine PolydiscHardy.ext fun z hz ↦ ?_
    rw [hf_eq, PolydiscHardy.add_apply, PolydiscHardy.smul_apply,
      hInftyMulPolydiscHardy_apply_of_mem p _ O hz,
      hInftyMulPolydiscHardy_apply_of_mem p I O hz]
    change (-2 : ℂ) * O z + (I.1 _ + 2) * O z = I.1 _ * O z
    ring
  have hG'g₀ : G' g₀ = g₀ (fun _ ↦ w) := eval_eq_of_isOuter hG'0 hG'ks hw hG'w hg₀_outer
  have hg₀_val : g₀ (fun _ ↦ w) = f (fun _ ↦ w) + 2 * O (fun _ ↦ w) := by
    have hw_poly : (fun _ : Fin 1 ↦ w) ∈ unitPolydisc 1 :=
      Complex.DiskHardySpace.mem_unitPolydisc_one_iff.mpr hw
    rw [hf_eq, hInftyMulPolydiscHardy_apply_of_mem p _ O hw_poly,
      hInftyMulPolydiscHardy_apply_of_mem p I O hw_poly]
    change (I.1 ⟨w, hw⟩ + 2) * O (fun _ ↦ w) = I.1 ⟨w, hw⟩ * O (fun _ ↦ w) + 2 * O (fun _ ↦ w)
    ring
  dsimp only [G'] at hG'g₀
  rw [hf_add, hGf₂, hg₀_val] at hG'g₀
  linear_combination hG'g₀

/-- Every non-zero functional on $H^p(\mathbb{D})$ ($0 < p < \infty$, represented as
`PolydiscHardy p 1`) vanishing at $0$ and satisfying the outer-function Kowalski–Słodkowski
non-containment condition is a non-zero scalar multiple of a point evaluation on the open unit
disc. -/
theorem hardy_ks_polydiscHardyOne {p : ℝ} [Fact (0 < p)]
    {F : PolydiscHardy p 1 → ℂ}
    (hne : ∃ f, F f ≠ 0) (h0 : F 0 = 0)
    (hks : ∀ f₁ f₂ : PolydiscHardy p 1,
      ¬ IsOuterPolydiscHardyOne ((F f₁ - F f₂) • hInftyToPolydiscHardy p 1 -
        F (hInftyToPolydiscHardy p 1) • (f₁ - f₂))) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ w ∈ ball (0 : ℂ) 1,
      ∀ f : PolydiscHardy p 1, F f = c * f (fun _ ↦ w) := by
  have hF1 : F (hInftyToPolydiscHardy p 1) ≠ 0 := by
    intro h1
    obtain ⟨f₁, hf₁⟩ := hne
    have h := hks f₁ 0
    rw [h0, h1, sub_zero, zero_smul, sub_zero] at h
    have hconst : F f₁ • hInftyToPolydiscHardy p 1 =
        hInftyToPolydiscHardy p (algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (F f₁)) := by
      rw [Algebra.algebraMap_eq_smul_one, map_smul]
    exact h (hconst ▸ isOuterPolydiscHardyOne_const_of_ne_zero p hf₁)
  let G : PolydiscHardy p 1 → ℂ := fun f ↦ F f / F (hInftyToPolydiscHardy p 1)
  have hG0 : G 0 = 0 := by simp [G, h0]
  have hGks : ∀ f₁ f₂ : PolydiscHardy p 1,
      ¬ IsOuterPolydiscHardyOne ((G f₁ - G f₂) • hInftyToPolydiscHardy p 1 - (f₁ - f₂)) := by
    intro f₁ f₂ hout
    have hsmul := isOuterPolydiscHardyOne_smul_of_ne_zero hF1 hout
    have heq : F (hInftyToPolydiscHardy p 1) •
        ((G f₁ - G f₂) • hInftyToPolydiscHardy p 1 - (f₁ - f₂)) =
        (F f₁ - F f₂) • hInftyToPolydiscHardy p 1 -
          F (hInftyToPolydiscHardy p 1) • (f₁ - f₂) := by
      rw [smul_sub, smul_smul]
      congr 2
      dsimp only [G]
      rw [← sub_div, mul_div_cancel₀ _ hF1]
    exact hks f₁ f₂ (heq ▸ hsmul)
  obtain ⟨w, hw, hGw⟩ := hardy_ks_polydiscHardyOne_normalized hG0 hGks
  refine ⟨F (hInftyToPolydiscHardy p 1), hF1, w, hw, fun f ↦ ?_⟩
  have hf := hGw f
  dsimp only [G] at hf
  rw [← hf, mul_div_cancel₀ _ hF1]

/-- Every non-zero functional on the Banach Hardy space `Complex.DiskHardySpace p`
($1 \le p < \infty$) vanishing at $0$ and satisfying the outer-function Kowalski–Słodkowski
non-containment condition is a non-zero scalar multiple of a point evaluation on the open unit
disc. -/
theorem hardy_ks_diskHardySpace {p : ℝ} [Fact (1 ≤ p)]
    {F : Complex.DiskHardySpace p → ℂ}
    (hne : ∃ f, F f ≠ 0) (h0 : F 0 = 0)
    (hks : ∀ f₁ f₂ : Complex.DiskHardySpace p,
      ¬ IsOuterDiskHardy ((F f₁ - F f₂) • hInftyToDiskHardySpace p 1 -
        F (hInftyToDiskHardySpace p 1) • (f₁ - f₂))) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ w ∈ ball (0 : ℂ) 1,
      ∀ f : Complex.DiskHardySpace p, F f = c * f w := by
  have _ : Fact (0 < p) := ⟨lt_of_lt_of_le zero_lt_one Fact.out⟩
  let F' : PolydiscHardy p 1 → ℂ := fun f ↦ F (ofPolydisc f)
  have hne' : ∃ f : PolydiscHardy p 1, F' f ≠ 0 := by
    obtain ⟨f, hf⟩ := hne
    exact ⟨f.toPolydisc, by simpa only [F', Complex.DiskHardySpace.ofPolydisc_toPolydisc] using hf⟩
  have h0' : F' 0 = 0 := by
    dsimp only [F']
    rw [ofPolydisc_zero, h0]
  have h1_eq : ofPolydisc (hInftyToPolydiscHardy p 1) = hInftyToDiskHardySpace p 1 := rfl
  have hks' : ∀ f₁ f₂ : PolydiscHardy p 1,
      ¬ IsOuterPolydiscHardyOne ((F' f₁ - F' f₂) • hInftyToPolydiscHardy p 1 -
        F' (hInftyToPolydiscHardy p 1) • (f₁ - f₂)) := by
    intro f₁ f₂ hout
    rw [isOuterPolydiscHardyOne_iff, ofPolydisc_sub, ofPolydisc_smul, ofPolydisc_smul,
      ofPolydisc_sub, h1_eq] at hout
    exact hks (ofPolydisc f₁) (ofPolydisc f₂) hout
  obtain ⟨c, hc, w, hw, hF'⟩ := hardy_ks_polydiscHardyOne hne' h0' hks'
  refine ⟨c, hc, w, hw, fun f ↦ ?_⟩
  have hf := hF' f.toPolydisc
  simpa only [F', Complex.DiskHardySpace.ofPolydisc_toPolydisc,
    ← Complex.DiskHardySpace.apply_eq_toPolydisc] using hf

/-! ### 4. Sebastian–Daniel Theorem on Hardy Spaces -/

private def evalAlgHom {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    HInftyBanachAlg (ball (0 : ℂ) 1) →ₐ[ℂ] ℂ where
  toFun a := a.1 ⟨w, hw⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- A functional on `Complex.DiskHardySpace p` ($1 \le p < \infty$) vanishing at $0$, non-zero at
$1$, and satisfying the outer-function Kowalski–Słodkowski condition is equivariant with respect
to a unique character of $H^\infty(\mathbb{D})$ and acts on $H^\infty(\mathbb{D})$ as a non-zero
scalar multiple of a point evaluation on the open unit disc. -/
theorem sebastian_daniel_hardy {p : ℝ} [Fact (1 ≤ p)]
    {F : Complex.DiskHardySpace p → ℂ}
    (h0 : F 0 = 0) (h1 : F (hInftyToDiskHardySpace p 1) ≠ 0)
    (hks : ∀ f₁ f₂ : Complex.DiskHardySpace p,
      ¬ IsOuterDiskHardy ((F f₁ - F f₂) • hInftyToDiskHardySpace p 1 -
        F (hInftyToDiskHardySpace p 1) • (f₁ - f₂))) :
    (∃! χ : HInftyBanachAlg (ball (0 : ℂ) 1) →ₐ[ℂ] ℂ,
      ∀ (f : HInftyBanachAlg (ball (0 : ℂ) 1)) (g : Complex.DiskHardySpace p),
        F (hInftyMulDiskHardySpace p f g) = χ f * F g) ∧
    (∃ c : ℂ, c ≠ 0 ∧ ∃ (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1),
      ∀ g : HInftyBanachAlg (ball (0 : ℂ) 1),
        F (hInftyToDiskHardySpace p g) = c * g.1 ⟨w, hw⟩) := by
  obtain ⟨c, hc, w, hw, hF⟩ :=
    hardy_ks_diskHardySpace ⟨hInftyToDiskHardySpace p 1, h1⟩ h0 hks
  have hχ : ∀ (f : HInftyBanachAlg (ball (0 : ℂ) 1)) (g : Complex.DiskHardySpace p),
      F (hInftyMulDiskHardySpace p f g) = evalAlgHom hw f * F g := fun f g ↦ by
    rw [hF _, hInftyMulDiskHardySpace_apply_of_mem p f g hw, hF g]
    change c * (evalAlgHom hw f * g w) = evalAlgHom hw f * (c * g w); ring
  refine ⟨⟨evalAlgHom hw, hχ, fun χ' hχ' ↦ AlgHom.ext fun f ↦ mul_right_cancel₀ h1 ?_⟩,
    ⟨c, hc, w, hw, fun g ↦ by rw [hF _, hInftyToDiskHardySpace_apply_of_mem p g hw]⟩⟩
  rw [← hχ' f (hInftyToDiskHardySpace p 1), ← hχ f (hInftyToDiskHardySpace p 1)]

/-- A functional on $H^\infty(\mathbb{D})$ vanishing at $0$, non-zero at $1$, and satisfying the
outer-function Kowalski–Słodkowski condition is equivariant with respect to a unique character of
$H^\infty(\mathbb{D})$ and is a non-zero scalar multiple of a point evaluation on the open unit
disc. -/
theorem sebastian_daniel_hInfty
    {F : HInftyBanachAlg (ball (0 : ℂ) 1) → ℂ} (h0 : F 0 = 0) (h1 : F 1 ≠ 0)
    (hks : ∀ f₁ f₂ : HInftyBanachAlg (ball (0 : ℂ) 1),
      ¬ IsOuterElement (algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (F f₁ - F f₂) -
        F 1 • (f₁ - f₂))) :
    (∃! χ : HInftyBanachAlg (ball (0 : ℂ) 1) →ₐ[ℂ] ℂ,
      ∀ f g : HInftyBanachAlg (ball (0 : ℂ) 1), F (f * g) = χ f * F g) ∧
    (∃ c : ℂ, c ≠ 0 ∧ ∃ (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1),
      ∀ g : HInftyBanachAlg (ball (0 : ℂ) 1), F g = c * g.1 ⟨w, hw⟩) := by
  obtain ⟨c, hc, w, hw, hF⟩ := hardy_ks_hInfty ⟨1, h1⟩ h0 hks
  have hχ : ∀ f g : HInftyBanachAlg (ball (0 : ℂ) 1), F (f * g) = evalAlgHom hw f * F g :=
    fun f g ↦ by
      rw [hF (f * g), hF g]
      change c * (evalAlgHom hw f * g.1 ⟨w, hw⟩) = evalAlgHom hw f * (c * g.1 ⟨w, hw⟩); ring
  refine ⟨⟨evalAlgHom hw, hχ, fun χ' hχ' ↦ AlgHom.ext fun f ↦ mul_right_cancel₀ h1 ?_⟩,
    ⟨c, hc, w, hw, hF⟩⟩
  rw [← hχ' f 1, ← hχ f 1]

/-! ### 5. Mashreghi–Ransford Theorem on Hardy Spaces -/

/-- Every linear functional on $H^p(\mathbb{D})$ ($0 < p < \infty$, represented as
`PolydiscHardy p 1`) mapping $1$ to $1$ and never vanishing on outer functions is a point
evaluation on the open unit disc. -/
theorem mashreghi_ransford_hardy {p : ℝ} [Fact (0 < p)]
    {F : PolydiscHardy p 1 →ₗ[ℂ] ℂ}
    (h1 : F (hInftyToPolydiscHardy p 1) = 1)
    (houter : ∀ g : PolydiscHardy p 1, IsOuterPolydiscHardyOne g → F g ≠ 0) :
    ∃ w ∈ ball (0 : ℂ) 1, ∀ f : PolydiscHardy p 1, F f = f (fun _ ↦ w) := by
  have hks : ∀ f₁ f₂ : PolydiscHardy p 1,
      ¬ IsOuterPolydiscHardyOne ((F f₁ - F f₂) • hInftyToPolydiscHardy p 1 -
        F (hInftyToPolydiscHardy p 1) • (f₁ - f₂)) := fun f₁ f₂ hout ↦ by
    apply houter _ hout; simp [h1]
  obtain ⟨c, _, w, hw, hF⟩ :=
    hardy_ks_polydiscHardyOne ⟨hInftyToPolydiscHardy p 1, by rw [h1]; exact one_ne_zero⟩
      (map_zero F) hks
  have hc1 : c = 1 := by
    have h := hF (hInftyToPolydiscHardy p 1)
    rw [h1, hInftyToPolydiscHardy_one_apply p
      (Complex.DiskHardySpace.mem_unitPolydisc_one_iff.mpr hw), mul_one] at h
    exact h.symm
  exact ⟨w, hw, fun f ↦ by rw [hF f, hc1, one_mul]⟩

/-- Every linear functional on `Complex.DiskHardySpace p` ($1 \le p < \infty$) mapping $1$ to $1$
and never vanishing on outer functions is a point evaluation on the open unit disc. -/
theorem mashreghi_ransford_diskHardySpace {p : ℝ} [Fact (1 ≤ p)]
    {F : Complex.DiskHardySpace p →ₗ[ℂ] ℂ}
    (h1 : F (hInftyToDiskHardySpace p 1) = 1)
    (houter : ∀ g : Complex.DiskHardySpace p, IsOuterDiskHardy g → F g ≠ 0) :
    ∃ w ∈ ball (0 : ℂ) 1, ∀ f : Complex.DiskHardySpace p, F f = f w := by
  have hks : ∀ f₁ f₂ : Complex.DiskHardySpace p,
      ¬ IsOuterDiskHardy ((F f₁ - F f₂) • hInftyToDiskHardySpace p 1 -
        F (hInftyToDiskHardySpace p 1) • (f₁ - f₂)) := fun f₁ f₂ hout ↦ by
    apply houter _ hout; simp [h1]
  obtain ⟨c, _, w, hw, hF⟩ :=
    hardy_ks_diskHardySpace ⟨hInftyToDiskHardySpace p 1, by rw [h1]; exact one_ne_zero⟩
      (map_zero F) hks
  have hc1 : c = 1 := by
    have h := hF (hInftyToDiskHardySpace p 1)
    rw [h1, hInftyToDiskHardySpace_apply_of_mem p 1 hw] at h
    change (1 : ℂ) = c * 1 at h; simpa using h.symm
  exact ⟨w, hw, fun f ↦ by rw [hF f, hc1, one_mul]⟩

/-- Every linear functional on $H^\infty(\mathbb{D})$ mapping $1$ to $1$ and never vanishing on
outer functions is a point evaluation on the open unit disc. -/
theorem mashreghi_ransford_hInfty
    {F : HInftyBanachAlg (ball (0 : ℂ) 1) →ₗ[ℂ] ℂ} (h1 : F 1 = 1)
    (houter : ∀ g : HInftyBanachAlg (ball (0 : ℂ) 1), IsOuterElement g → F g ≠ 0) :
    ∃ (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1),
      ∀ f : HInftyBanachAlg (ball (0 : ℂ) 1), F f = f.1 ⟨w, hw⟩ := by
  have hks : ∀ f₁ f₂ : HInftyBanachAlg (ball (0 : ℂ) 1),
      ¬ IsOuterElement (algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (F f₁ - F f₂) -
        F 1 • (f₁ - f₂)) := fun f₁ f₂ hout ↦ by
    apply houter _ hout; rw [Algebra.algebraMap_eq_smul_one]; simp [h1]
  obtain ⟨c, _, w, hw, hF⟩ := hardy_ks_hInfty ⟨1, by rw [h1]; exact one_ne_zero⟩ (map_zero F) hks
  have hc1 : c = 1 := by
    have h := hF 1; rw [h1] at h; change (1 : ℂ) = c * 1 at h; simpa using h.symm
  exact ⟨w, hw, fun f ↦ by rw [hF f, hc1, one_mul]⟩

/-! ### 6. Weighted Composition Operator Characterization on Hardy Spaces -/

/-- A map from $H^p(\mathbb{D})$ ($0 < p < \infty$, represented as `PolydiscHardy p 1`) into
holomorphic functions on the open unit disc that vanishes at $0$, sends $1$ to a non-vanishing
function, and satisfies the pointwise outer-function Kowalski–Słodkowski condition is a weighted
composition operator $T f = \psi \cdot (f \circ \varphi)$ with $\varphi : \mathbb{D} \to \mathbb{D}$
and $\psi : \mathbb{D} \to \mathbb{C} \setminus \{0\}$ holomorphic. -/
theorem hardy_weighted_composition_polydiscHardyOne {p : ℝ} [Fact (0 < p)]
    {T : PolydiscHardy p 1 → ℂ → ℂ}
    (hhol : ∀ f : PolydiscHardy p 1, DifferentiableOn ℂ (T f) (ball (0 : ℂ) 1))
    (h0 : ∀ z ∈ ball (0 : ℂ) 1, T 0 z = 0)
    (h1 : ∀ z ∈ ball (0 : ℂ) 1, T (hInftyToPolydiscHardy p 1) z ≠ 0)
    (hks : ∀ f g : PolydiscHardy p 1, ∀ z ∈ ball (0 : ℂ) 1,
      ¬ IsOuterPolydiscHardyOne ((T f z - T g z) • hInftyToPolydiscHardy p 1 -
        T (hInftyToPolydiscHardy p 1) z • (f - g))) :
    ∃ φ ψ : ℂ → ℂ,
      DifferentiableOn ℂ φ (ball (0 : ℂ) 1) ∧
      DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, φ z ∈ ball (0 : ℂ) 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ψ z ≠ 0) ∧
      ∀ f : PolydiscHardy p 1, ∀ z ∈ ball (0 : ℂ) 1, T f z = ψ z * f (fun _ ↦ φ z) := by
  let ψ : ℂ → ℂ := T (hInftyToPolydiscHardy p 1)
  let φ : ℂ → ℂ := fun z ↦ T (hInftyToPolydiscHardy p hInftyCoord) z / ψ z
  have hpt : ∀ z ∈ ball (0 : ℂ) 1,
      φ z ∈ ball (0 : ℂ) 1 ∧ ∀ f : PolydiscHardy p 1, T f z = ψ z * f (fun _ ↦ φ z) := by
    intro z hz
    obtain ⟨c, _, a, ha, hTz⟩ := hardy_ks_polydiscHardyOne (F := fun f ↦ T f z)
      ⟨hInftyToPolydiscHardy p 1, h1 z hz⟩ (h0 z hz) (fun f₁ f₂ ↦ hks f₁ f₂ z hz)
    have ha_poly : (fun _ : Fin 1 ↦ a) ∈ unitPolydisc 1 :=
      Complex.DiskHardySpace.mem_unitPolydisc_one_iff.mpr ha
    have hc_eq : c = ψ z := by
      have h := hTz (hInftyToPolydiscHardy p 1)
      rw [hInftyToPolydiscHardy_one_apply p ha_poly, mul_one] at h
      exact h.symm
    have hφ_eq : φ z = a := by
      have h := hTz (hInftyToPolydiscHardy p hInftyCoord)
      rw [hInftyToPolydiscHardy_apply_of_mem p hInftyCoord ha_poly, hInftyCoord_apply, hc_eq] at h
      dsimp only [φ]
      rw [h, mul_div_cancel_left₀ _ (h1 z hz)]
    refine ⟨hφ_eq.symm ▸ ha, fun f ↦ ?_⟩
    rw [hTz f, hc_eq, hφ_eq]
  exact ⟨φ, ψ, (hhol _).div (hhol _) h1, hhol _, fun z hz ↦ (hpt z hz).1, h1,
    fun f z hz ↦ (hpt z hz).2 f⟩

/-- A map from `Complex.DiskHardySpace p` ($1 \le p < \infty$) into holomorphic functions on the
open unit disc that vanishes at $0$, sends $1$ to a non-vanishing function, and satisfies the
pointwise outer-function Kowalski–Słodkowski condition is a weighted composition operator
$T f = \psi \cdot (f \circ \varphi)$ with $\varphi : \mathbb{D} \to \mathbb{D}$ and
$\psi : \mathbb{D} \to \mathbb{C} \setminus \{0\}$ holomorphic. -/
theorem hardy_weighted_composition_diskHardySpace {p : ℝ} [Fact (1 ≤ p)]
    {T : Complex.DiskHardySpace p → ℂ → ℂ}
    (hhol : ∀ f : Complex.DiskHardySpace p, DifferentiableOn ℂ (T f) (ball (0 : ℂ) 1))
    (h0 : ∀ z ∈ ball (0 : ℂ) 1, T 0 z = 0)
    (h1 : ∀ z ∈ ball (0 : ℂ) 1, T (hInftyToDiskHardySpace p 1) z ≠ 0)
    (hks : ∀ f g : Complex.DiskHardySpace p, ∀ z ∈ ball (0 : ℂ) 1,
      ¬ IsOuterDiskHardy ((T f z - T g z) • hInftyToDiskHardySpace p 1 -
        T (hInftyToDiskHardySpace p 1) z • (f - g))) :
    ∃ φ ψ : ℂ → ℂ,
      DifferentiableOn ℂ φ (ball (0 : ℂ) 1) ∧
      DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, φ z ∈ ball (0 : ℂ) 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ψ z ≠ 0) ∧
      ∀ f : Complex.DiskHardySpace p, ∀ z ∈ ball (0 : ℂ) 1, T f z = ψ z * f (φ z) := by
  let ψ : ℂ → ℂ := T (hInftyToDiskHardySpace p 1)
  let φ : ℂ → ℂ := fun z ↦ T (hInftyToDiskHardySpace p hInftyCoord) z / ψ z
  have hpt : ∀ z ∈ ball (0 : ℂ) 1,
      φ z ∈ ball (0 : ℂ) 1 ∧ ∀ f : Complex.DiskHardySpace p, T f z = ψ z * f (φ z) := by
    intro z hz
    obtain ⟨c, _, a, ha, hTz⟩ := hardy_ks_diskHardySpace (F := fun f ↦ T f z)
      ⟨hInftyToDiskHardySpace p 1, h1 z hz⟩ (h0 z hz) (fun f₁ f₂ ↦ hks f₁ f₂ z hz)
    have hc_eq : c = ψ z := by
      have h := hTz (hInftyToDiskHardySpace p 1)
      rw [hInftyToDiskHardySpace_apply_of_mem p 1 ha] at h
      change ψ z = c * 1 at h
      simpa using h.symm
    have hφ_eq : φ z = a := by
      have h := hTz (hInftyToDiskHardySpace p hInftyCoord)
      rw [hInftyToDiskHardySpace_apply_of_mem p hInftyCoord ha, hInftyCoord_apply, hc_eq] at h
      dsimp only [φ]
      rw [h, mul_div_cancel_left₀ _ (h1 z hz)]
    refine ⟨hφ_eq.symm ▸ ha, fun f ↦ ?_⟩
    rw [hTz f, hc_eq, hφ_eq]
  exact ⟨φ, ψ, (hhol _).div (hhol _) h1, hhol _, fun z hz ↦ (hpt z hz).1, h1,
    fun f z hz ↦ (hpt z hz).2 f⟩

/-- A map from $H^\infty(\mathbb{D})$ into holomorphic functions on the open unit disc that vanishes
at $0$, sends $1$ to a non-vanishing function, and satisfies the pointwise outer-function
Kowalski–Słodkowski condition is a weighted composition operator
$T f = \psi \cdot (f \circ \varphi)$ with $\varphi : \mathbb{D} \to \mathbb{D}$ and
$\psi : \mathbb{D} \to \mathbb{C} \setminus \{0\}$ holomorphic. -/
theorem hardy_weighted_composition_hInfty
    {T : HInftyBanachAlg (ball (0 : ℂ) 1) → ℂ → ℂ}
    (hhol : ∀ f : HInftyBanachAlg (ball (0 : ℂ) 1), DifferentiableOn ℂ (T f) (ball (0 : ℂ) 1))
    (h0 : ∀ z ∈ ball (0 : ℂ) 1, T 0 z = 0)
    (h1 : ∀ z ∈ ball (0 : ℂ) 1, T 1 z ≠ 0)
    (hks : ∀ f g : HInftyBanachAlg (ball (0 : ℂ) 1), ∀ z ∈ ball (0 : ℂ) 1,
      ¬ IsOuterElement (algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (T f z - T g z) -
        T 1 z • (f - g))) :
    ∃ (φ ψ : ℂ → ℂ) (hφ : ∀ z ∈ ball (0 : ℂ) 1, φ z ∈ ball (0 : ℂ) 1),
      DifferentiableOn ℂ φ (ball (0 : ℂ) 1) ∧
      DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ψ z ≠ 0) ∧
      ∀ f : HInftyBanachAlg (ball (0 : ℂ) 1), ∀ (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1),
        T f z = ψ z * f.1 ⟨φ z, hφ z hz⟩ := by
  let ψ : ℂ → ℂ := T 1
  let φ : ℂ → ℂ := fun z ↦ T hInftyCoord z / ψ z
  have hpt : ∀ z ∈ ball (0 : ℂ) 1,
      ∃ hφz : φ z ∈ ball (0 : ℂ) 1,
        ∀ f : HInftyBanachAlg (ball (0 : ℂ) 1), T f z = ψ z * f.1 ⟨φ z, hφz⟩ := by
    intro z hz
    obtain ⟨c, _, a, ha, hTz⟩ := hardy_ks_hInfty (F := fun f ↦ T f z)
      ⟨1, h1 z hz⟩ (h0 z hz) (fun f₁ f₂ ↦ hks f₁ f₂ z hz)
    have hc_eq : c = ψ z := by
      have h := hTz 1
      change ψ z = c * 1 at h
      simpa using h.symm
    have hφ_eq : φ z = a := by
      have h := hTz hInftyCoord
      rw [hInftyCoord_apply, hc_eq] at h
      dsimp only [φ]
      rw [h, mul_div_cancel_left₀ _ (h1 z hz)]
    refine ⟨hφ_eq.symm ▸ ha, fun f ↦ ?_⟩
    rw [hTz f, hc_eq]
    congr 2
    exact Subtype.ext hφ_eq.symm
  refine ⟨φ, ψ, fun z hz ↦ (hpt z hz).1, (hhol _).div (hhol _) h1, hhol _, h1,
    fun f z hz ↦ (hpt z hz).2 f⟩

/-- Unconditional non-degenerate joint-hypothesis witness for `hardy_ks_polydiscHardyOne`
with `p = 2` and `F f = 2 * f (1/2)`. -/
theorem nonvacuity_hardy_ks_polydiscHardyOne :
    have : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
    let F : PolydiscHardy (2 : ℝ) 1 → ℂ := fun f ↦ (2 : ℂ) * f (fun _ ↦ (1 / 2 : ℂ))
    (∃ f : PolydiscHardy (2 : ℝ) 1, F f ≠ 0) ∧
      F 0 = 0 ∧
      (∀ f₁ f₂ : PolydiscHardy (2 : ℝ) 1,
        ¬ IsOuterPolydiscHardyOne ((F f₁ - F f₂) • hInftyToPolydiscHardy (2 : ℝ) 1 -
          F (hInftyToPolydiscHardy (2 : ℝ) 1) • (f₁ - f₂))) := by
  have : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
  have hw_ball : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
    simp only [Metric.mem_ball, dist_zero_right]
    norm_num
  have hw_poly : (fun _ : Fin 1 ↦ (1 / 2 : ℂ)) ∈ unitPolydisc 1 :=
    Complex.DiskHardySpace.mem_unitPolydisc_one_iff.mpr hw_ball
  refine ⟨⟨hInftyToPolydiscHardy (2 : ℝ) 1, by
      dsimp only
      rw [hInftyToPolydiscHardy_one_apply (2 : ℝ) hw_poly]
      norm_num⟩,
    by simp, fun f₁ f₂ houter ↦ ?_⟩
  have hne : ((ofPolydisc (((2 : ℂ) * f₁ (fun _ ↦ (1 / 2 : ℂ)) -
      (2 : ℂ) * f₂ (fun _ ↦ (1 / 2 : ℂ))) • hInftyToPolydiscHardy (2 : ℝ) 1 -
      ((2 : ℂ) * hInftyToPolydiscHardy (2 : ℝ) 1 (fun _ ↦ (1 / 2 : ℂ))) • (f₁ - f₂)))
      (1 / 2 : ℂ)) ≠ 0 :=
    (isOuterPolydiscHardyOne_iff.mp houter).apply_ne_zero hw_ball
  apply hne
  rw [Complex.DiskHardySpace.apply_eq_toPolydisc]
  simp only [Complex.DiskHardySpace.toPolydisc_ofPolydisc, PolydiscHardy.sub_apply,
    PolydiscHardy.smul_apply, hInftyToPolydiscHardy_one_apply (2 : ℝ) hw_poly]
  ring

/-- Unconditional non-degenerate joint-hypothesis witness for `hardy_ks_diskHardySpace`
with `p = 2` and `F f = 2 * f (1/2)`. -/
theorem nonvacuity_hardy_ks_diskHardySpace :
    let F : Complex.DiskHardySpace (2 : ℝ) → ℂ := fun f ↦ (2 : ℂ) * f (1 / 2 : ℂ)
    (∃ f : Complex.DiskHardySpace (2 : ℝ), F f ≠ 0) ∧
      F 0 = 0 ∧
      (∀ f₁ f₂ : Complex.DiskHardySpace (2 : ℝ),
        ¬ IsOuterDiskHardy ((F f₁ - F f₂) • hInftyToDiskHardySpace (2 : ℝ) 1 -
          F (hInftyToDiskHardySpace (2 : ℝ) 1) • (f₁ - f₂))) := by
  have hw_ball : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
    simp only [Metric.mem_ball, dist_zero_right]
    norm_num
  refine ⟨⟨hInftyToDiskHardySpace (2 : ℝ) 1, by
      dsimp only
      rw [hInftyToDiskHardySpace_apply_of_mem (2 : ℝ) 1 hw_ball]
      change (2 : ℂ) * (1 : ℂ) ≠ 0
      norm_num⟩,
    by simp, fun f₁ f₂ houter ↦ ?_⟩
  have hne := houter.apply_ne_zero hw_ball
  apply hne
  simp only [Complex.DiskHardySpace.sub_apply, Complex.DiskHardySpace.smul_apply,
    hInftyToDiskHardySpace_apply_of_mem (2 : ℝ) 1 hw_ball]
  change ((2 : ℂ) * f₁ (1 / 2 : ℂ) - (2 : ℂ) * f₂ (1 / 2 : ℂ)) * 1 -
    (2 : ℂ) * 1 * (f₁ (1 / 2 : ℂ) - f₂ (1 / 2 : ℂ)) = 0
  ring

end Papers.arxiv_2410_04131
