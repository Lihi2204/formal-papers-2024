module

/- Source paper attribution (adapted work):
Adapted from Stephen Simons, "Faces of quasidensity", arXiv:2407.00479
(staged source `FacesArx07.tex`, 2025-10-06), https://arxiv.org/abs/2407.00479.
Copyright © 2024–2025 Stephen Simons, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
(legal code: https://creativecommons.org/licenses/by/4.0/legalcode), provided without
warranties (Section 5, Disclaimer of Warranties and Limitation of Liability).
Modifications: AI-generated Lean 4 formalization adapted from the LaTeX preprint;
nothing in this adaptation implies endorsement by the original author or licensor. -/

public import PaperLib.Optimization.Convex.FenchelRockafellar
public import PaperLib.Analysis.Variational.InfimalConvolution
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import TauCeti.Analysis.Normed.Module.DualitySet

import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Primal–Dual Product Spaces, Quadratic Pairings, and Quasidensity

Foundational primal–dual Banach space infrastructure and monotone-set preliminaries for Stephen
Simons, *Faces of quasidensity* (`arXiv:2407.00479`, Sections 2, 3, 4, and 6).

For a real seminormed space `E`, we model $B = E \times E^*$ with the Euclidean product norm
$\|(x, x^*)\| = \sqrt{\|x\|^2 + \|x^*\|^2}$ as `PrimalDualProd E`, which
is
`WithLp 2 (E × StrongDual ℝ E)`. Iterating `PrimalDualProd` on `StrongDual ℝ E` and
`StrongDual ℝ (StrongDual ℝ E)` gives $B^* = E^* \times E^{**}$ and $B^{**} = E^{**} \times E^{***}$
with the exact same $\ell_2$ product norm, so the quadratic forms $q, \widetilde{q}$, canonical
linear isometries $L, \widetilde{L}$, and nonnegative functionals $r, \widetilde{r}$ are unified
in single polymorphic declarations `simonsQ`, `simonsL`, and `simonsR`.

## Main declarations

* `PrimalDualProd`, `norm_sq_primalDualProd`,
  `norm_primalDualProd`: the $\ell_2$ primal–dual product space $E \times
  E^*$
  and its norm formulas.
* `primalDualPairing`, `primalDualDualEquiv`,
  `fenchelConjugate_primalDualPairing_eq`,
  `mem_subdifferential_primalDualPairing_iff`: canonical bilinear pairing
  $\langle (x, x^*), (z^*, z^{**}) \rangle = z^*(x) + z^{**}(x^*)$, linear isometric identification
  $E^* \times E^{**} \simeq_{\mathrm{li}} (E \times E^*)^*$, and Fenchel conjugate /
  subdifferential transport.
* `IsPC`, `IsPCLSC`,
  `simonsConj`,
  `simonsBiconj`, `fenchel_moreau_bidual`:
  proper convex and
  proper convex lower semicontinuous function classes, primal–dual Fenchel conjugate and
  biconjugate, and the Fenchel–Moreau theorem on the canonical bidual embedding.
* `simonsQ`, `simonsL`,
  `simonsR`,
  `simonsBiconj_simonsL_simonsL`,
  `dualIdentEquiv`: quadratic
  pairing $q$, canonical linear isometry $L \colon B \to B^*$, quadratic functional
  $r = q + \frac{1}{2}\|\cdot\|^2$, algebraic and parallelogram identities, continuity, duality-map
  characterization, and isometric dual-space identification transport.
* `IsMonotoneSubset`, `IsMaximalMonotoneSubset`,
  `IsQuasidense`, `IsCMQd`,
  `IsCMQd.isMaximalMonotoneSubset`: monotone, maximally monotone,
  quasidense, and
  closed monotone quasidense (`CMQd`) subsets of $E \times E^*$, and the theorem that every `CMQd`
  subset is maximally monotone.

## Source correspondence

Read against `FacesArx07.tex`:

* `\label{SNsec}`, `\eqref{FSTAR}`: `IsPC`,
  `IsPCLSC`, `isPC_erealIndicator_iff`,
  `isPCLSC_erealIndicator_iff`, `simonsConj`,
  `simonsBiconj`.
* `\label{FMthm}`: `fenchel_moreau_bidual`,
  `simonsBiconj_simonsL_simonsL`.
* `\label{RLsec}`, `\eqref{not1}`, `\eqref{not2}`, `\eqref{not2U}`, `\eqref{rdef}`, `\eqref{rpos}`,
  `\eqref{not8}`, `\eqref{not8R}`, `\eqref{qcont}`: `PrimalDualProd`,
  `primalDualPairing`, `primalDualDualEquiv`,
  `simonsQ`, `simonsL`,
  `simonsR`,
  `simonsQ_smul_sub_smul`,
  `simonsQ_weighted_parallelogram`,
  `simonsQ_parallelogram`, `simonsR_nonneg`,
  `simonsR_le_norm_sq`, `simonsQ_add`,
  `simonsQ_add_le`, `simonsR_add_le`,
  `simonsR_add_le_norm_sq`,
  `abs_simonsQ_sub_le`,
  `continuous_simonsQ`, `continuous_simonsR`.
* `\label{QDsec}`, `\eqref{QD1}`, `\eqref{QD2}`, `\label{RLMAXthm}`:
  `IsMonotoneSubset`, `IsMaximalMonotoneSubset`,
  `IsQuasidense`, `isQuasidense_iff_expanded`,
  `IsCMQd`, `IsCMQd.isMaximalMonotoneSubset`.
* `\label{RLTsec}`, `\eqref{not3}`, `\eqref{not10}`, `\eqref{not4}`, `\eqref{not6}`,
  `\eqref{rtdef}`, `\eqref{not7}`, `\eqref{not9}`: polymorphic instantiation of
  `simonsQ`, `simonsL`, and
  `simonsR` on
  `StrongDual ℝ E`, together with `simonsQ_simonsL_sub_combo`,
  `primalDualPairing_simonsL_simonsL`,
  `primalDualPairing_right_simonsL_simonsL`,
  `simonsQ_simonsL`,
  `simonsR_simonsL`, `simonsQ_simonsL_sub`, and
  `simonsQ_sub_simonsL`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Set Topology
namespace Papers.arxiv_2407_00479

/-! ### Canonical primal–dual `ℓ₂`-product space and dual isometric identification -/

section PrimalDualSpace

/-- The canonical primal–dual `ℓ₂`-product space $B = E \times E^*$, modeled as
`WithLp 2 (E × StrongDual ℝ E)` with seminorm $\|(x, x^*)\| = \sqrt{\|x\|^2 + \|x^*\|^2}$. -/
abbrev PrimalDualProd (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] : Type _ :=
  WithLp 2 (E × StrongDual ℝ E)

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private lemma primalDualProd_ext {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {b c : PrimalDualProd X} (h₁ : b.fst = c.fst) (h₂ : b.snd = c.snd) : b = c :=
  (WithLp.ext_iff 2).mpr (Prod.ext h₁ h₂)

/-- The squared norm on `PrimalDualProd E` is the sum of the squared component norms. -/
theorem norm_sq_primalDualProd (b : PrimalDualProd E) : ‖b‖ ^ 2 = ‖b.fst‖ ^ 2 + ‖b.snd‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 b

/-- The norm on `PrimalDualProd E` is `√(‖b.fst‖² + ‖b.snd‖²)`. -/
theorem norm_primalDualProd (b : PrimalDualProd E) :
    ‖b‖ = Real.sqrt (‖b.fst‖ ^ 2 + ‖b.snd‖ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg b), norm_sq_primalDualProd]

variable (E) in
/-- The canonical bilinear pairing `(E × E*) × (E* × E**) → ℝ` sending `(x, x*)` and `(z*, z**)`
to `z*(x) + z**(x*)`. -/
def primalDualPairing : PrimalDualProd E →ₗ[ℝ] PrimalDualProd (StrongDual ℝ E) →ₗ[ℝ] ℝ where
  toFun b :=
    { toFun := fun bStar ↦ bStar.fst b.fst + bStar.snd b.snd
      map_add' := fun bStar₁ bStar₂ ↦ by simp [add_add_add_comm]
      map_smul' := fun c bStar ↦ by simp [mul_add] }
  map_add' b₁ b₂ := by ext bStar; simp [add_add_add_comm]
  map_smul' c b := by ext bStar; simp [mul_add]

theorem primalDualPairing_def (b : PrimalDualProd E) (bStar : PrimalDualProd (StrongDual ℝ E)) :
    primalDualPairing E b bStar = bStar.fst b.fst + bStar.snd b.snd := (rfl)

@[simp, grind =]
theorem primalDualPairing_apply (b : PrimalDualProd E) (bStar : PrimalDualProd (StrongDual ℝ E)) :
    primalDualPairing E b bStar = bStar.fst b.fst + bStar.snd b.snd := (rfl)

private lemma exists_norm_le_one_and_sub_le_apply {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] (f : StrongDual ℝ X) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u : X, ‖u‖ ≤ 1 ∧ ‖f‖ - δ ≤ f u := by
  by_cases hf : ‖f‖ ≤ δ
  · exact ⟨0, by simp, by simpa using sub_nonpos.mpr hf⟩
  · push Not at hf
    have hr_pos : 0 < ‖f‖ - δ := sub_pos.mpr hf
    have hnot_le : ¬ ‖f‖ ≤ ‖f‖ - δ := by linarith
    obtain ⟨v, hv⟩ : ∃ v : X, (‖f‖ - δ) * ‖v‖ < ‖f v‖ := by
      by_contra! hall; exact hnot_le (f.opNorm_le_bound hr_pos.le hall)
    have hv_pos : 0 < ‖v‖ := by
      by_contra! hv0
      have hv_eq : ‖v‖ = 0 := le_antisymm hv0 (norm_nonneg v)
      have hfv0 : ‖f v‖ ≤ 0 := by simpa [hv_eq] using f.le_opNorm v
      linarith [(mul_nonneg hr_pos.le (norm_nonneg v)).trans_lt hv]
    set s : ℝ := if 0 ≤ f v then (‖v‖)⁻¹ else -(‖v‖)⁻¹
    refine ⟨s • v, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs]
      have habs : |s| = (‖v‖)⁻¹ := by
        simp only [s]; split_ifs <;> simp [abs_of_pos (inv_pos.mpr hv_pos)]
      rw [habs, inv_mul_cancel₀ hv_pos.ne']
    · have hs_eq : f (s • v) = ‖f v‖ / ‖v‖ := by
        rw [map_smul, smul_eq_mul, Real.norm_eq_abs]; simp only [s]
        split_ifs with hfv
        · rw [abs_of_nonneg hfv, inv_mul_eq_div]
        · push Not at hfv; rw [abs_of_neg hfv, neg_mul, ← mul_neg, inv_mul_eq_div]
      rw [hs_eq, le_div_iff₀ hv_pos]; exact hv.le

private def primalDualToStrongDual (bStar : PrimalDualProd (StrongDual ℝ E)) :
    StrongDual ℝ (PrimalDualProd E) :=
  bStar.fst.comp (WithLp.fstL 2 ℝ E (StrongDual ℝ E)) +
    bStar.snd.comp (WithLp.sndL 2 ℝ E (StrongDual ℝ E))

private lemma primalDualToStrongDual_apply (bStar : PrimalDualProd (StrongDual ℝ E))
    (b : PrimalDualProd E) : primalDualToStrongDual bStar b = primalDualPairing E b bStar := rfl

private lemma norm_primalDualToStrongDual (bStar : PrimalDualProd (StrongDual ℝ E)) :
    ‖primalDualToStrongDual bStar‖ = ‖bStar‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg bStar) fun b ↦ ?_
    rw [Real.norm_eq_abs, primalDualToStrongDual_apply, primalDualPairing_apply]
    have h1 : |bStar.fst b.fst + bStar.snd b.snd| ≤
        ‖bStar.fst‖ * ‖b.fst‖ + ‖bStar.snd‖ * ‖b.snd‖ :=
      (abs_add_le _ _).trans (add_le_add (bStar.fst.le_opNorm b.fst) (bStar.snd.le_opNorm b.snd))
    have hcs : (‖bStar.fst‖ * ‖b.fst‖ + ‖bStar.snd‖ * ‖b.snd‖) ^ 2 ≤ (‖bStar‖ * ‖b‖) ^ 2 := by
      rw [mul_pow, norm_sq_primalDualProd bStar, norm_sq_primalDualProd b]
      nlinarith [sq_nonneg (‖bStar.fst‖ * ‖b.snd‖ - ‖bStar.snd‖ * ‖b.fst‖)]
    exact h1.trans (by
      have hnn : 0 ≤ ‖bStar‖ * ‖b‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      nlinarith [sq_abs (‖bStar.fst‖ * ‖b.fst‖ + ‖bStar.snd‖ * ‖b.snd‖)])
  · by_cases hb0 : ‖bStar‖ = 0
    · rw [hb0]; exact norm_nonneg _
    · have hb_pos : 0 < ‖bStar‖ := lt_of_le_of_ne (norm_nonneg bStar) (Ne.symm hb0)
      have hsq_le : ‖bStar‖ ^ 2 ≤ ‖primalDualToStrongDual bStar‖ * ‖bStar‖ := by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        have hsum_pos : 0 < ‖bStar.fst‖ + ‖bStar.snd‖ + 1 := by positivity
        set δ : ℝ := ε / (‖bStar.fst‖ + ‖bStar.snd‖ + 1)
        have hδ : 0 < δ := div_pos hε hsum_pos
        obtain ⟨u, hu_norm, hu_val⟩ := exists_norm_le_one_and_sub_le_apply bStar.fst hδ
        obtain ⟨v, hv_norm, hv_val⟩ := exists_norm_le_one_and_sub_le_apply bStar.snd hδ
        set b : PrimalDualProd E := WithLp.toLp 2 (‖bStar.fst‖ • u, ‖bStar.snd‖ • v)
        have hb_norm : ‖b‖ ≤ ‖bStar‖ := by
          have hfst : ‖b.fst‖ ≤ ‖bStar.fst‖ := by
            simpa [b, norm_smul] using mul_le_of_le_one_right (norm_nonneg bStar.fst) hu_norm
          have hsnd : ‖b.snd‖ ≤ ‖bStar.snd‖ := by
            simpa [b, norm_smul] using mul_le_of_le_one_right (norm_nonneg bStar.snd) hv_norm
          have hsq : ‖b‖ ^ 2 ≤ ‖bStar‖ ^ 2 := by
            rw [norm_sq_primalDualProd b, norm_sq_primalDualProd bStar]
            nlinarith [norm_nonneg b.fst, norm_nonneg b.snd]
          nlinarith [norm_nonneg b, norm_nonneg bStar]
        have hval_ge : ‖bStar‖ ^ 2 - δ * (‖bStar.fst‖ + ‖bStar.snd‖) ≤
            primalDualToStrongDual bStar b := by
          rw [primalDualToStrongDual_apply, primalDualPairing_apply, norm_sq_primalDualProd bStar]
          simp only [b, WithLp.toLp_fst, WithLp.toLp_snd, map_smul, smul_eq_mul]
          nlinarith [norm_nonneg bStar.fst, norm_nonneg bStar.snd]
        have hval_le : primalDualToStrongDual bStar b ≤
            ‖primalDualToStrongDual bStar‖ * ‖bStar‖ :=
          (le_abs_self _).trans (((primalDualToStrongDual bStar).le_opNorm b).trans
            (mul_le_mul_of_nonneg_left hb_norm (norm_nonneg _)))
        have hδ_bound : δ * (‖bStar.fst‖ + ‖bStar.snd‖) ≤ ε := by
          have hle1 : ‖bStar.fst‖ + ‖bStar.snd‖ ≤ ‖bStar.fst‖ + ‖bStar.snd‖ + 1 := by linarith
          exact (mul_le_mul_of_nonneg_left hle1 hδ.le).trans_eq (div_mul_cancel₀ ε hsum_pos.ne')
        linarith
      nlinarith

variable (E) in
/-- Canonical linear isometric equivalence `(E* × E**) ≃ₗᵢ[ℝ] (E × E*)*` representing the
topological dual of `PrimalDualProd E` via `primalDualPairing E`. -/
def primalDualDualEquiv :
    PrimalDualProd (StrongDual ℝ E) ≃ₗᵢ[ℝ] StrongDual ℝ (PrimalDualProd E) where
  toFun := primalDualToStrongDual
  map_add' x y := by ext b; simp [primalDualToStrongDual_apply, add_add_add_comm]
  map_smul' c x := by ext b; simp [primalDualToStrongDual_apply, mul_add]
  invFun φ := WithLp.toLp 2
    (φ.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ E
        (StrongDual ℝ E)).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.inl ℝ E (StrongDual ℝ E))),
     φ.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ E
        (StrongDual ℝ E)).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.inr ℝ E (StrongDual ℝ E))))
  left_inv bStar :=
    primalDualProd_ext (by ext x; simp [primalDualToStrongDual_apply])
      (by ext xStar; simp [primalDualToStrongDual_apply])
  right_inv φ := by
    ext b
    simp only [primalDualToStrongDual_apply, primalDualPairing_apply, WithLp.toLp_fst,
      WithLp.toLp_snd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply, ContinuousLinearEquiv.coe_coe,
      WithLp.prodContinuousLinearEquiv_symm_apply]
    rw [← map_add]; congr 1
    exact primalDualProd_ext (by simp) (by simp)
  norm_map' := norm_primalDualToStrongDual

theorem primalDualDualEquiv_def (bStar : PrimalDualProd (StrongDual ℝ E)) (b : PrimalDualProd E) :
    primalDualDualEquiv E bStar b = primalDualPairing E b bStar := (rfl)

@[simp, grind =]
theorem primalDualDualEquiv_apply (bStar : PrimalDualProd (StrongDual ℝ E)) (b : PrimalDualProd E) :
    primalDualDualEquiv E bStar b = primalDualPairing E b bStar := (rfl)

@[simp, grind =]
theorem primalDualDualEquiv_symm_fst (φ : StrongDual ℝ (PrimalDualProd E)) (x : E) :
    ((primalDualDualEquiv E).symm φ).fst x = φ (WithLp.toLp 2 (x, 0)) := (rfl)

@[simp, grind =]
theorem primalDualDualEquiv_symm_snd (φ : StrongDual ℝ (PrimalDualProd E))
    (xStar : StrongDual ℝ E) :
    ((primalDualDualEquiv E).symm φ).snd xStar = φ (WithLp.toLp 2 (0, xStar)) := (rfl)

/-- Pairing `b` against `(primalDualDualEquiv E).symm φ` evaluates `φ` at `b`. -/
@[grind =]
theorem primalDualPairing_symm_primalDualDualEquiv (b : PrimalDualProd E)
    (φ : StrongDual ℝ (PrimalDualProd E)) :
    primalDualPairing E b ((primalDualDualEquiv E).symm φ) = φ b := by
  rw [← primalDualDualEquiv_apply, LinearIsometryEquiv.apply_symm_apply]

/-- Sharp Cauchy–Schwarz inequality for `primalDualPairing E`. -/
theorem abs_primalDualPairing_le (b : PrimalDualProd E)
    (bStar : PrimalDualProd (StrongDual ℝ E)) :
    |primalDualPairing E b bStar| ≤ ‖b‖ * ‖bStar‖ := by
  have h := (primalDualDualEquiv E bStar).le_opNorm b
  rwa [primalDualDualEquiv_apply, Real.norm_eq_abs, LinearIsometryEquiv.norm_map, mul_comm] at h

/-- Bridge between `TauCeti.fenchelConjugate` for `primalDualPairing E` and for
`TauCeti.strongDualPairing` along `primalDualDualEquiv E`. -/
theorem fenchelConjugate_primalDualPairing_eq (f : PrimalDualProd E → EReal)
    (bStar : PrimalDualProd (StrongDual ℝ E)) :
    TauCeti.fenchelConjugate (primalDualPairing E) f bStar =
      TauCeti.fenchelConjugate TauCeti.strongDualPairing f (primalDualDualEquiv E bStar) := by
  rw [TauCeti.fenchelConjugate_apply, TauCeti.fenchelConjugate_apply]
  exact iSup_congr fun b ↦ by rw [TauCeti.strongDualPairing_apply, primalDualDualEquiv_apply]

/-- Bridge between `TauCeti.subdifferential` for `primalDualPairing E` and for
`TauCeti.strongDualPairing` along `primalDualDualEquiv E`. -/
theorem mem_subdifferential_primalDualPairing_iff {f : PrimalDualProd E → EReal}
    {b : PrimalDualProd E} {bStar : PrimalDualProd (StrongDual ℝ E)} :
    bStar ∈ TauCeti.subdifferential (primalDualPairing E) f b ↔
      primalDualDualEquiv E bStar ∈ TauCeti.subdifferential TauCeti.strongDualPairing f b := by
  simp only [TauCeti.mem_subdifferential_iff, TauCeti.strongDualPairing_apply,
    primalDualDualEquiv_apply]

/-- Inverse bridge between `TauCeti.subdifferential` for `TauCeti.strongDualPairing` and for
`primalDualPairing E` along `(primalDualDualEquiv E).symm`. -/
theorem mem_subdifferential_primalDualPairing_symm_iff {f : PrimalDualProd E → EReal}
    {b : PrimalDualProd E} {φ : StrongDual ℝ (PrimalDualProd E)} :
    (primalDualDualEquiv E).symm φ ∈ TauCeti.subdifferential (primalDualPairing E) f b ↔
      φ ∈ TauCeti.subdifferential TauCeti.strongDualPairing f b := by
  rw [mem_subdifferential_primalDualPairing_iff, LinearIsometryEquiv.apply_symm_apply]

end PrimalDualSpace

/-! ### Section 2: Proper convex lower semicontinuous functionals and Fenchel–Moreau -/

section PC

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- An extended-real functional `f : X → EReal` belongs to $\mathcal{PC}(X)$ if `f` is proper
(`∀ x, f x ≠ ⊥` and `∃ x₀, f x₀ ≠ ⊤`) and has convex real epigraph `{(x, r) | f x ≤ r}`. -/
def IsPC (f : X → EReal) : Prop :=
  TauCeti.IsProper f ∧ Convex ℝ {p : X × ℝ | f p.1 ≤ p.2}

theorem isPC_def (f : X → EReal) :
    IsPC f ↔ TauCeti.IsProper f ∧ Convex ℝ {p : X × ℝ | f p.1 ≤ p.2} := (Iff.rfl)

@[simp, grind =]
theorem isPC_iff {f : X → EReal} :
    IsPC f ↔ TauCeti.IsProper f ∧ Convex ℝ {p : X × ℝ | f p.1 ≤ p.2} := (Iff.rfl)

/-- Every `IsPC` functional is proper. -/
theorem IsPC.isProper {f : X → EReal} (hf : IsPC f) : TauCeti.IsProper f := hf.1

/-- Every `IsPC` functional has convex real epigraph. -/
theorem IsPC.convex_epigraph {f : X → EReal} (hf : IsPC f) :
    Convex ℝ {p : X × ℝ | f p.1 ≤ p.2} := hf.2

/-- Every `IsPC` functional avoids the value `⊥`. -/
theorem IsPC.ne_bot {f : X → EReal} (hf : IsPC f) (x : X) : f x ≠ ⊥ := hf.1.ne_bot x

/-- Every `IsPC` functional is finite at some point. -/
theorem IsPC.exists_ne_top {f : X → EReal} (hf : IsPC f) : ∃ x₀, f x₀ ≠ ⊤ := hf.1.exists_ne_top

/-- An indicator functional `TauCeti.erealIndicator s` belongs to $\mathcal{PC}(X)$ if and only if
`s` is nonempty and convex. -/
theorem isPC_erealIndicator_iff {s : Set X} :
    IsPC (TauCeti.erealIndicator s) ↔ s.Nonempty ∧ Convex ℝ s := by
  rw [isPC_iff, TauCeti.isProper_erealIndicator_iff, TauCeti.convex_epigraph_erealIndicator_iff]

end PC

section PCLSC

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]

/-- An extended-real functional `f : X → EReal` belongs to $\mathcal{PCLSC}(X)$ if `f` is proper,
has convex real epigraph, and is lower semicontinuous. -/
def IsPCLSC (f : X → EReal) : Prop :=
  TauCeti.IsProper f ∧ Convex ℝ {p : X × ℝ | f p.1 ≤ p.2} ∧ LowerSemicontinuous f

theorem isPCLSC_def (f : X → EReal) :
    IsPCLSC f ↔
      TauCeti.IsProper f ∧ Convex ℝ {p : X × ℝ | f p.1 ≤ p.2} ∧ LowerSemicontinuous f :=
  (Iff.rfl)

@[simp, grind =]
theorem isPCLSC_iff {f : X → EReal} :
    IsPCLSC f ↔
      TauCeti.IsProper f ∧ Convex ℝ {p : X × ℝ | f p.1 ≤ p.2} ∧ LowerSemicontinuous f :=
  (Iff.rfl)

/-- Every `IsPCLSC` functional belongs to `IsPC`. -/
theorem IsPCLSC.isPC {f : X → EReal} (hf : IsPCLSC f) : IsPC f := ⟨hf.1, hf.2.1⟩

/-- Every `IsPCLSC` functional is proper. -/
theorem IsPCLSC.isProper {f : X → EReal} (hf : IsPCLSC f) : TauCeti.IsProper f := hf.1

/-- Every `IsPCLSC` functional has convex real epigraph. -/
theorem IsPCLSC.convex_epigraph {f : X → EReal} (hf : IsPCLSC f) :
    Convex ℝ {p : X × ℝ | f p.1 ≤ p.2} := hf.2.1

/-- Every `IsPCLSC` functional is lower semicontinuous. -/
theorem IsPCLSC.lowerSemicontinuous {f : X → EReal} (hf : IsPCLSC f) : LowerSemicontinuous f :=
  hf.2.2

/-- Every `IsPCLSC` functional avoids the value `⊥`. -/
theorem IsPCLSC.ne_bot {f : X → EReal} (hf : IsPCLSC f) (x : X) : f x ≠ ⊥ := hf.1.ne_bot x

/-- Every `IsPCLSC` functional is finite at some point. -/
theorem IsPCLSC.exists_ne_top {f : X → EReal} (hf : IsPCLSC f) : ∃ x₀, f x₀ ≠ ⊤ :=
  hf.1.exists_ne_top

/-- An indicator functional `TauCeti.erealIndicator s` belongs to $\mathcal{PCLSC}(X)$ if and only
if `s` is nonempty, convex, and closed. -/
theorem isPCLSC_erealIndicator_iff {s : Set X} :
    IsPCLSC (TauCeti.erealIndicator s) ↔ s.Nonempty ∧ Convex ℝ s ∧ IsClosed s := by
  rw [isPCLSC_iff, TauCeti.isProper_erealIndicator_iff,
    TauCeti.convex_epigraph_erealIndicator_iff, TauCeti.lowerSemicontinuous_erealIndicator_iff]

end PCLSC

section SimonsConjugate

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Fenchel conjugate $f^* \colon B^* \to [-\infty, \infty]$ of `f : PrimalDualProd E → EReal`
with respect to `primalDualPairing E`, given by $f^*(b^*) = \sup_{b \in B} (\langle b, b^* \rangle
- f(b))$. -/
def simonsConj (f : PrimalDualProd E → EReal) : PrimalDualProd (StrongDual ℝ E) → EReal :=
  TauCeti.fenchelConjugate (primalDualPairing E) f

theorem simonsConj_def (f : PrimalDualProd E → EReal) :
    simonsConj f = TauCeti.fenchelConjugate (primalDualPairing E) f := (rfl)

theorem simonsConj_apply (f : PrimalDualProd E → EReal)
    (bStar : PrimalDualProd (StrongDual ℝ E)) :
    simonsConj f bStar =
      ⨆ b : PrimalDualProd E, ((primalDualPairing E b bStar : EReal) - f b) := by
  rw [simonsConj_def, TauCeti.fenchelConjugate_apply]

/-- Representation of `simonsConj` via `TauCeti.strongDualPairing` and `primalDualDualEquiv E`. -/
theorem simonsConj_eq_fenchelConjugate_strongDualPairing (f : PrimalDualProd E → EReal)
    (bStar : PrimalDualProd (StrongDual ℝ E)) :
    simonsConj f bStar =
      TauCeti.fenchelConjugate TauCeti.strongDualPairing f (primalDualDualEquiv E bStar) :=
  fenchelConjugate_primalDualPairing_eq f bStar

/-- Fenchel–Young lower bound for `simonsConj`. -/
theorem sub_le_simonsConj (f : PrimalDualProd E → EReal) (b : PrimalDualProd E)
    (bStar : PrimalDualProd (StrongDual ℝ E)) :
    (primalDualPairing E b bStar : EReal) - f b ≤ simonsConj f bStar :=
  TauCeti.sub_le_fenchelConjugate (primalDualPairing E) f b bStar

/-- Upper-bound characterization of `simonsConj`. -/
theorem simonsConj_le_iff {f : PrimalDualProd E → EReal}
    {bStar : PrimalDualProd (StrongDual ℝ E)} {a : EReal} :
    simonsConj f bStar ≤ a ↔
      ∀ b : PrimalDualProd E, (primalDualPairing E b bStar : EReal) - f b ≤ a :=
  TauCeti.fenchelConjugate_le_iff (primalDualPairing E)

@[simp]
theorem simonsConj_add_const (f : PrimalDualProd E → EReal) (r : ℝ)
    (bStar : PrimalDualProd (StrongDual ℝ E)) :
    simonsConj (fun b ↦ f b + (r : EReal)) bStar = simonsConj f bStar - (r : EReal) :=
  TauCeti.fenchelConjugate_add_const (primalDualPairing E) f r bStar

/-- The real epigraph of `simonsConj f` is always convex. -/
theorem convex_epigraph_simonsConj (f : PrimalDualProd E → EReal) :
    Convex ℝ {p : PrimalDualProd (StrongDual ℝ E) × ℝ | simonsConj f p.1 ≤ p.2} :=
  TauCeti.convex_epigraph_fenchelConjugate (primalDualPairing E) f

/-- Every functional `bStar ↦ primalDualPairing E b bStar` is norm-continuous on
`PrimalDualProd (StrongDual ℝ E)`. -/
theorem continuous_primalDualPairing_right (b : PrimalDualProd E) :
    Continuous (primalDualPairing E b) := by
  have h1 : Continuous fun bStar : PrimalDualProd (StrongDual ℝ E) ↦ bStar.fst b.fst :=
    (ContinuousLinearMap.apply ℝ ℝ b.fst).continuous.comp
      (WithLp.fstL 2 ℝ (StrongDual ℝ E) (StrongDual ℝ (StrongDual ℝ E))).continuous
  have h2 : Continuous fun bStar : PrimalDualProd (StrongDual ℝ E) ↦ bStar.snd b.snd :=
    (ContinuousLinearMap.apply ℝ ℝ b.snd).continuous.comp
      (WithLp.sndL 2 ℝ (StrongDual ℝ E) (StrongDual ℝ (StrongDual ℝ E))).continuous
  exact h1.add h2

/-- `simonsConj f` is always norm-lower-semicontinuous on `PrimalDualProd (StrongDual ℝ E)`. -/
theorem lowerSemicontinuous_simonsConj (f : PrimalDualProd E → EReal) :
    LowerSemicontinuous (simonsConj f) :=
  TauCeti.lowerSemicontinuous_fenchelConjugate (primalDualPairing E)
    continuous_primalDualPairing_right f

/-- Fenchel biconjugate $f^{**} \colon B^{**} \to [-\infty, \infty]$ of
`f : PrimalDualProd E → EReal`, defined as the Fenchel conjugate of `simonsConj f` with respect to
`primalDualPairing (StrongDual ℝ E)`. -/
def simonsBiconj (f : PrimalDualProd E → EReal) :
    PrimalDualProd (StrongDual ℝ (StrongDual ℝ E)) → EReal :=
  TauCeti.fenchelConjugate (primalDualPairing (StrongDual ℝ E)) (simonsConj f)

theorem simonsBiconj_def (f : PrimalDualProd E → EReal) :
    simonsBiconj f =
      TauCeti.fenchelConjugate (primalDualPairing (StrongDual ℝ E)) (simonsConj f) := (rfl)

theorem simonsBiconj_apply (f : PrimalDualProd E → EReal)
    (bBidual : PrimalDualProd (StrongDual ℝ (StrongDual ℝ E))) :
    simonsBiconj f bBidual =
      ⨆ bStar : PrimalDualProd (StrongDual ℝ E),
        ((primalDualPairing (StrongDual ℝ E) bStar bBidual : EReal) - simonsConj f bStar) := by
  rw [simonsBiconj_def, TauCeti.fenchelConjugate_apply]

@[simp]
theorem simonsBiconj_add_const (f : PrimalDualProd E → EReal) (r : ℝ)
    (bBidual : PrimalDualProd (StrongDual ℝ (StrongDual ℝ E))) :
    simonsBiconj (fun b ↦ f b + (r : EReal)) bBidual = simonsBiconj f bBidual + (r : EReal) := by
  have hconj : simonsConj (fun b ↦ f b + (r : EReal)) =
      fun bStar ↦ simonsConj f bStar + ((-r : ℝ) : EReal) := by
    ext bStar; rw [simonsConj_add_const, EReal.coe_neg, sub_eq_add_neg]
  rw [simonsBiconj_def, hconj,
    TauCeti.fenchelConjugate_add_const (primalDualPairing (StrongDual ℝ E)) (simonsConj f) (-r)
      bBidual,
    EReal.coe_neg, sub_eq_add_neg, neg_neg, ← simonsBiconj_def]

end SimonsConjugate

section FenchelMoreauBidual

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Fenchel–Moreau theorem on the canonical bidual embedding.** For any proper, convex, lower
semicontinuous functional `f : X → EReal` on a real seminormed space `X` and any `x : X`, the
biconjugate evaluated at `NormedSpace.inclusionInDoubleDual ℝ X x` equals `f x`, i.e.,
`f x = ⨆ xStar : StrongDual ℝ X, ((xStar x : EReal) - f*(xStar))`. -/
theorem fenchel_moreau_bidual {f : X → EReal} (hf : IsPCLSC f) (x : X) :
    TauCeti.fenchelConjugate TauCeti.strongDualPairing
        (TauCeti.fenchelConjugate TauCeti.strongDualPairing f)
        (NormedSpace.inclusionInDoubleDual ℝ X x) = f x ∧
      f x = ⨆ xStar : StrongDual ℝ X,
        ((xStar x : EReal) - TauCeti.fenchelConjugate TauCeti.strongDualPairing f xStar) := by
  have hflip : TauCeti.fenchelConjugate TauCeti.strongDualPairing.flip
      (TauCeti.fenchelConjugate TauCeti.strongDualPairing f) = f :=
    TauCeti.fenchelConjugate_flip_fenchelConjugate_eq
      (fun ℓ ↦ ⟨ℓ, fun z ↦ TauCeti.strongDualPairing_apply z ℓ⟩)
      hf.convex_epigraph hf.lowerSemicontinuous hf.ne_bot
  have hval := congr_fun hflip x
  have hbidual :
      TauCeti.fenchelConjugate TauCeti.strongDualPairing
          (TauCeti.fenchelConjugate TauCeti.strongDualPairing f)
          (NormedSpace.inclusionInDoubleDual ℝ X x) =
        ⨆ xStar : StrongDual ℝ X,
          ((xStar x : EReal) - TauCeti.fenchelConjugate TauCeti.strongDualPairing f xStar) := by
    rw [TauCeti.fenchelConjugate_apply]
    exact iSup_congr fun xStar ↦ by rw [TauCeti.strongDualPairing_apply, NormedSpace.dual_def]
  have hflip_val :
      TauCeti.fenchelConjugate TauCeti.strongDualPairing.flip
          (TauCeti.fenchelConjugate TauCeti.strongDualPairing f) x =
        ⨆ xStar : StrongDual ℝ X,
          ((xStar x : EReal) - TauCeti.fenchelConjugate TauCeti.strongDualPairing f xStar) := by
    rw [TauCeti.fenchelConjugate_apply]
    exact iSup_congr fun xStar ↦ by rw [LinearMap.flip_apply, TauCeti.strongDualPairing_apply]
  exact ⟨hbidual.trans (hflip_val.symm.trans hval), hval.symm.trans hflip_val⟩

end FenchelMoreauBidual

/-! ### Sections 3 & 6: The mappings `q`, `L`, `r` and `q̃`, `L̃`, `r̃` -/

section SimonsQLR

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The quadratic pairing functional `q : PrimalDualProd E → ℝ` sending `b = (x, x*)` to `x*(x)`.
Instantiated on `StrongDual ℝ E`, this is `q̃ : B* → ℝ` (`(y*, y**) ↦ y**(y*)`). -/
def simonsQ (b : PrimalDualProd E) : ℝ := b.snd b.fst

theorem simonsQ_def (b : PrimalDualProd E) : simonsQ b = b.snd b.fst := (rfl)

@[simp, grind =]
theorem simonsQ_apply (x : E) (xStar : StrongDual ℝ E) :
    simonsQ (WithLp.toLp 2 (x, xStar)) = xStar x := (rfl)

@[simp, grind =]
theorem simonsQ_zero : simonsQ (0 : PrimalDualProd E) = 0 := by simp [simonsQ_def]

@[simp, grind =]
theorem simonsQ_neg (b : PrimalDualProd E) : simonsQ (-b) = simonsQ b := by simp [simonsQ_def]

/-- Quadratic homogeneity of `simonsQ` under scalar multiplication. -/
theorem simonsQ_smul (t : ℝ) (b : PrimalDualProd E) :
    simonsQ (t • b) = t ^ 2 * simonsQ b := by
  simp only [simonsQ_def, WithLp.smul_fst, WithLp.smul_snd, FunLike.coe_smul, Pi.smul_apply,
    map_smul, smul_eq_mul]
  ring

/-- Symmetry of `simonsQ` on differences: `q(b - c) = q(c - b)`. -/
theorem simonsQ_sub_comm (b c : PrimalDualProd E) : simonsQ (b - c) = simonsQ (c - b) := by
  rw [← neg_sub c b, simonsQ_neg]

/-- The canonical linear isometry `L : PrimalDualProd E →ₗᵢ[ℝ] PrimalDualProd (StrongDual ℝ E)`
sending `(y, y*)` to `(y*, ŷ)`. Instantiated on `StrongDual ℝ E`, this is `L̃ : B* →ₗᵢ[ℝ] B**`. -/
def simonsL : PrimalDualProd E →ₗᵢ[ℝ] PrimalDualProd (StrongDual ℝ E) where
  toFun b := WithLp.toLp 2 (b.snd, NormedSpace.inclusionInDoubleDual ℝ E b.fst)
  map_add' b c := primalDualProd_ext (by simp) (by simp)
  map_smul' t b := primalDualProd_ext (by simp) (by simp)
  norm_map' b := by
    change ‖WithLp.toLp 2 (b.snd, NormedSpace.inclusionInDoubleDual ℝ E b.fst)‖ = ‖b‖
    have hnorm : ‖NormedSpace.inclusionInDoubleDual ℝ E b.fst‖ = ‖b.fst‖ :=
      (NormedSpace.inclusionInDoubleDualLi (E := E) ℝ).norm_map b.fst
    rw [norm_primalDualProd, norm_primalDualProd]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd]
    rw [hnorm, add_comm]

theorem simonsL_def (b : PrimalDualProd E) :
    simonsL b = WithLp.toLp 2 (b.snd, NormedSpace.inclusionInDoubleDual ℝ E b.fst) := (rfl)

@[simp, grind =]
theorem simonsL_fst (b : PrimalDualProd E) : (simonsL b).fst = b.snd := (rfl)

@[simp, grind =]
theorem simonsL_snd (b : PrimalDualProd E) :
    (simonsL b).snd = NormedSpace.inclusionInDoubleDual ℝ E b.fst := (rfl)

/-- The operator norm of `simonsL` as a continuous linear map is at most `1`. -/
theorem norm_simonsL_le_one : ‖(simonsL (E := E)).toContinuousLinearMap‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun b ↦ by simp

/-- Explicit coordinate formula for `⟨b, L c⟩ = c.snd b.fst + b.snd c.fst`. -/
theorem primalDualPairing_simonsL (b c : PrimalDualProd E) :
    primalDualPairing E b (simonsL c) = c.snd b.fst + b.snd c.fst := by
  rw [primalDualPairing_apply, simonsL_fst, simonsL_snd, NormedSpace.dual_def]

/-- Symmetry of `primalDualPairing E` against `simonsL`: `⟨b, L c⟩ = ⟨c, L b⟩`. -/
theorem primalDualPairing_simonsL_comm (b c : PrimalDualProd E) :
    primalDualPairing E b (simonsL c) = primalDualPairing E c (simonsL b) := by
  rw [primalDualPairing_simonsL, primalDualPairing_simonsL, add_comm]

/-- Diagonal identity `⟨b, L b⟩ = 2 q(b)`. -/
theorem primalDualPairing_simonsL_self (b : PrimalDualProd E) :
    primalDualPairing E b (simonsL b) = 2 * simonsQ b := by
  rw [primalDualPairing_simonsL, simonsQ_def]; ring

/-- Norm bound `|⟨b, L c⟩| ≤ ‖b‖ * ‖c‖`. -/
theorem abs_primalDualPairing_simonsL_le (b c : PrimalDualProd E) :
    |primalDualPairing E b (simonsL c)| ≤ ‖b‖ * ‖c‖ := by
  simpa using abs_primalDualPairing_le b (simonsL c)

/-- Quadratic norm bound `|q(b)| ≤ (1 / 2) * ‖b‖ ^ 2`. -/
theorem abs_simonsQ_le_half_norm_sq (b : PrimalDualProd E) :
    |simonsQ b| ≤ (1 / 2 : ℝ) * ‖b‖ ^ 2 := by
  have h := abs_primalDualPairing_simonsL_le b b
  rw [primalDualPairing_simonsL_self, abs_mul, abs_of_pos (zero_lt_two' ℝ), ← sq] at h
  linarith

/-- If `NormedSpace.inclusionInDoubleDual ℝ E` is surjective (i.e. `E` is reflexive when normed),
then `simonsL` is surjective. -/
theorem surjective_simonsL_of_surjective_inclusionInDoubleDual
    (h : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) :
    Function.Surjective (simonsL (E := E)) := fun bStar ↦
  let ⟨x, hx⟩ := h bStar.snd
  ⟨WithLp.toLp 2 (x, bStar.fst), primalDualProd_ext (by simp) (by simp [hx])⟩

/-- The quadratic functional `r : PrimalDualProd E → ℝ` given by `r(b) = q(b) + (1 / 2) * ‖b‖ ^ 2`.
Instantiated on `StrongDual ℝ E`, this is `r̃ : B* → ℝ`. -/
def simonsR (b : PrimalDualProd E) : ℝ := simonsQ b + (1 / 2 : ℝ) * ‖b‖ ^ 2

theorem simonsR_def : simonsR (E := E) = fun b ↦ simonsQ b + (1 / 2 : ℝ) * ‖b‖ ^ 2 := (rfl)

theorem simonsR_apply (b : PrimalDualProd E) : simonsR b = simonsQ b + (1 / 2 : ℝ) * ‖b‖ ^ 2 :=
  (rfl)

@[simp, grind =]
theorem simonsR_toLp (x : E) (xStar : StrongDual ℝ E) :
    simonsR (WithLp.toLp 2 (x, xStar)) = xStar x + (1 / 2 : ℝ) * (‖x‖ ^ 2 + ‖xStar‖ ^ 2) := by
  rw [simonsR_apply, simonsQ_apply, norm_sq_primalDualProd]; rfl

@[simp, grind =]
theorem simonsR_zero : simonsR (0 : PrimalDualProd E) = 0 := by simp [simonsR_apply]

@[simp, grind =]
theorem simonsR_neg (b : PrimalDualProd E) : simonsR (-b) = simonsR b := by simp [simonsR_apply]

/-- Symmetry of `simonsR` on differences: `r(b - c) = r(c - b)`. -/
theorem simonsR_sub_comm (b c : PrimalDualProd E) : simonsR (b - c) = simonsR (c - b) := by
  rw [← neg_sub c b, simonsR_neg]

/-- Nonnegativity `0 ≤ r(b)` on `PrimalDualProd E`. -/
theorem simonsR_nonneg (b : PrimalDualProd E) : 0 ≤ simonsR b := by
  rw [simonsR_apply]; linarith [neg_abs_le (simonsQ b), abs_simonsQ_le_half_norm_sq b]

/-- Upper bound `r(b) ≤ ‖b‖ ^ 2` on `PrimalDualProd E`. -/
theorem simonsR_le_norm_sq (b : PrimalDualProd E) : simonsR b ≤ ‖b‖ ^ 2 := by
  rw [simonsR_apply]; linarith [le_abs_self (simonsQ b), abs_simonsQ_le_half_norm_sq b]

/-- Characterization of `r(-x, x*) = 0` via the normalized duality map `TauCeti.dualitySet ℝ x`. -/
theorem simonsR_neg_fst_eq_zero_iff (x : E) (xStar : StrongDual ℝ E) :
    simonsR (WithLp.toLp 2 (-x, xStar)) = 0 ↔ xStar ∈ TauCeti.dualitySet ℝ x := by
  rw [simonsR_toLp, map_neg, norm_neg, TauCeti.mem_dualitySet_iff]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  constructor
  · intro h
    have hop : xStar x ≤ ‖xStar‖ * ‖x‖ := (le_abs_self (xStar x)).trans (xStar.le_opNorm x)
    have hdiff : (1 / 2 : ℝ) * (‖x‖ - ‖xStar‖) ^ 2 + (‖xStar‖ * ‖x‖ - xStar x) = 0 := by
      linarith
    have hsq_nonneg : 0 ≤ (1 / 2 : ℝ) * (‖x‖ - ‖xStar‖) ^ 2 := by positivity
    have hnorm_eq : ‖xStar‖ = ‖x‖ := by
      have hsq0 : (‖x‖ - ‖xStar‖) ^ 2 = 0 := by linarith
      linarith [sq_eq_zero_iff.mp hsq0]
    have hx_eq : xStar x = ‖x‖ ^ 2 := by
      have hprod : xStar x = ‖xStar‖ * ‖x‖ := by linarith
      rw [hprod, hnorm_eq, sq]
    exact ⟨hx_eq, hnorm_eq⟩
  · rintro ⟨hx, hnorm⟩; rw [hx, hnorm]; ring

/-- Characterization of `r(x, -x*) = 0` via the normalized duality map `TauCeti.dualitySet ℝ x`. -/
theorem simonsR_neg_snd_eq_zero_iff (x : E) (xStar : StrongDual ℝ E) :
    simonsR (WithLp.toLp 2 (x, -xStar)) = 0 ↔ xStar ∈ TauCeti.dualitySet ℝ x := by
  have hneg : WithLp.toLp 2 (x, -xStar) = -WithLp.toLp 2 (-x, xStar) :=
    primalDualProd_ext (by simp) (by simp)
  rw [hneg, simonsR_neg, simonsR_neg_fst_eq_zero_iff]

/-- Bilinear expansion `q(λ d - μ e) = λ² q(d) - λ μ ⟨d, L e⟩ + μ² q(e)`. -/
theorem simonsQ_smul_sub_smul (lam mu : ℝ) (d e : PrimalDualProd E) :
    simonsQ (lam • d - mu • e) =
      lam ^ 2 * simonsQ d - lam * mu * primalDualPairing E d (simonsL e) + mu ^ 2 * simonsQ e := by
  simp_rw [simonsQ_def]; rw [primalDualPairing_simonsL]
  simp only [WithLp.sub_fst, WithLp.sub_snd, WithLp.smul_fst, WithLp.smul_snd,
    FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, map_sub, map_smul, smul_eq_mul]
  ring

/-- Bilinear expansion `q(λ d + μ e) = λ² q(d) + λ μ ⟨d, L e⟩ + μ² q(e)`. -/
theorem simonsQ_smul_add_smul (lam mu : ℝ) (d e : PrimalDualProd E) :
    simonsQ (lam • d + mu • e) =
      lam ^ 2 * simonsQ d + lam * mu * primalDualPairing E d (simonsL e) + mu ^ 2 * simonsQ e := by
  simpa [sub_eq_add_neg] using simonsQ_smul_sub_smul lam (-mu) d e

/-- Expansion of `q(d - e) = q(d) - ⟨d, L e⟩ + q(e)`. -/
theorem simonsQ_sub (d e : PrimalDualProd E) :
    simonsQ (d - e) = simonsQ d - primalDualPairing E d (simonsL e) + simonsQ e := by
  simpa using simonsQ_smul_sub_smul 1 1 d e

/-- Expansion of `q(d + e) = q(d) + ⟨d, L e⟩ + q(e)`. -/
theorem simonsQ_add (d e : PrimalDualProd E) :
    simonsQ (d + e) = simonsQ d + primalDualPairing E d (simonsL e) + simonsQ e := by
  simpa using simonsQ_smul_add_smul 1 1 d e

/-- Upper bound `q(d + e) ≤ q(d) + ‖d‖ * ‖e‖ + q(e)`. -/
theorem simonsQ_add_le (d e : PrimalDualProd E) :
    simonsQ (d + e) ≤ simonsQ d + ‖d‖ * ‖e‖ + simonsQ e := by
  rw [simonsQ_add]
  linarith [le_abs_self (primalDualPairing E d (simonsL e)), abs_primalDualPairing_simonsL_le d e]

/-- **Weighted parallelogram law** for `simonsQ`: when `λ + μ = 1`,
`q(λ d + μ e) + λ μ q(d - e) = λ q(d) + μ q(e)`. -/
theorem simonsQ_weighted_parallelogram {lam mu : ℝ} (h : lam + mu = 1) (d e : PrimalDualProd E) :
    simonsQ (lam • d + mu • e) + lam * mu * simonsQ (d - e) =
      lam * simonsQ d + mu * simonsQ e := by
  rw [simonsQ_smul_add_smul, simonsQ_sub]
  calc lam ^ 2 * simonsQ d + lam * mu * primalDualPairing E d (simonsL e) + mu ^ 2 * simonsQ e +
        lam * mu * (simonsQ d - primalDualPairing E d (simonsL e) + simonsQ e)
      = lam * (lam + mu) * simonsQ d + mu * (lam + mu) * simonsQ e := by ring
    _ = lam * simonsQ d + mu * simonsQ e := by rw [h, mul_one, mul_one]

/-- **Parallelogram law** for `simonsQ`: `q(d + e) + q(d - e) = 2 q(d) + 2 q(e)`. -/
theorem simonsQ_parallelogram (d e : PrimalDualProd E) :
    simonsQ (d + e) + simonsQ (d - e) = 2 * simonsQ d + 2 * simonsQ e := by
  linarith [simonsQ_add d e, simonsQ_sub d e]

/-- Subadditivity bound `r(d + e) ≤ r(d) + 2 * ‖d‖ * ‖e‖ + r(e)`. -/
theorem simonsR_add_le (d e : PrimalDualProd E) :
    simonsR (d + e) ≤ simonsR d + 2 * ‖d‖ * ‖e‖ + simonsR e := by
  rw [simonsR_apply, simonsR_apply, simonsR_apply]
  have hnorm : ‖d + e‖ ^ 2 ≤ (‖d‖ + ‖e‖) ^ 2 := by
    nlinarith [norm_add_le d e, norm_nonneg (d + e)]
  linarith [simonsQ_add_le d e]

/-- Norm-squared bound `r(d + e) ≤ ‖d‖ ^ 2 + 2 * ‖d‖ * ‖e‖ + r(e)`. -/
theorem simonsR_add_le_norm_sq (d e : PrimalDualProd E) :
    simonsR (d + e) ≤ ‖d‖ ^ 2 + 2 * ‖d‖ * ‖e‖ + simonsR e :=
  (simonsR_add_le d e).trans (by linarith [simonsR_le_norm_sq d])

/-- Locally Lipschitz difference bound `|q(b) - q(c)| ≤ (1 / 2) * ‖b + c‖ * ‖b - c‖`. -/
theorem abs_simonsQ_sub_le (b c : PrimalDualProd E) :
    |simonsQ b - simonsQ c| ≤ (1 / 2 : ℝ) * ‖b + c‖ * ‖b - c‖ := by
  have hid : 2 * (simonsQ b - simonsQ c) = primalDualPairing E (b - c) (simonsL (b + c)) := by
    rw [map_sub, LinearMap.sub_apply, map_add, map_add, map_add,
      primalDualPairing_simonsL_self, primalDualPairing_simonsL_self,
      primalDualPairing_simonsL_comm c b]
    ring
  have hbound := abs_primalDualPairing_simonsL_le (b - c) (b + c)
  rw [← hid, abs_mul, abs_of_pos (zero_lt_two' ℝ)] at hbound
  linarith

/-- Joint norm continuity of `simonsQ : PrimalDualProd E → ℝ`. -/
theorem continuous_simonsQ : Continuous (simonsQ (E := E)) := by
  rw [continuous_iff_continuousAt]
  intro b₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hcont : Continuous fun b : PrimalDualProd E ↦ (1 / 2 : ℝ) * ‖b + b₀‖ * ‖b - b₀‖ :=
    (continuous_const.mul ((continuous_id.add continuous_const).norm)).mul
      (continuous_id.sub continuous_const).norm
  have hzero : (1 / 2 : ℝ) * ‖b₀ + b₀‖ * ‖b₀ - b₀‖ = 0 := by simp
  have hev : ∀ᶠ b in 𝓝 b₀, (1 / 2 : ℝ) * ‖b + b₀‖ * ‖b - b₀‖ < ε :=
    hcont.continuousAt.tendsto (hzero.symm ▸ gt_mem_nhds hε)
  exact hev.mono fun b hb ↦ by rw [Real.dist_eq]; exact (abs_simonsQ_sub_le b b₀).trans_lt hb

/-- Joint norm continuity of `simonsR : PrimalDualProd E → ℝ`. -/
theorem continuous_simonsR : Continuous (simonsR (E := E)) :=
  continuous_simonsQ.add (continuous_const.mul (continuous_norm.pow 2))

/-- Shifted weighted parallelogram identity on the dual product space: when `λ + μ = 1`,
`q̃(L b - λ d* - μ e*) + λ μ q̃(e* - d*) = λ q̃(L b - d*) + μ q̃(L b - e*)`. -/
theorem simonsQ_simonsL_sub_combo {lam mu : ℝ} (h : lam + mu = 1) (b : PrimalDualProd E)
    (dStar eStar : PrimalDualProd (StrongDual ℝ E)) :
    simonsQ (simonsL b - lam • dStar - mu • eStar) + lam * mu * simonsQ (eStar - dStar) =
      lam * simonsQ (simonsL b - dStar) + mu * simonsQ (simonsL b - eStar) := by
  have hcomb : lam • (simonsL b - dStar) + mu • (simonsL b - eStar) =
      simonsL b - lam • dStar - mu • eStar := by
    calc lam • (simonsL b - dStar) + mu • (simonsL b - eStar)
        = (lam + mu) • simonsL b - lam • dStar - mu • eStar := by
            rw [add_smul]; simp only [smul_sub]; abel
      _ = simonsL b - lam • dStar - mu • eStar := by rw [h, one_smul]
  have hdiff : (simonsL b - dStar) - (simonsL b - eStar) = eStar - dStar := by abel
  simpa only [hcomb, hdiff] using
    simonsQ_weighted_parallelogram h (simonsL b - dStar) (simonsL b - eStar)

/-- Compatibility of `primalDualPairing` with `simonsL` on both factors:
`⟨L b, L̃ b*⟩ = ⟨b, b*⟩`. -/
theorem primalDualPairing_simonsL_simonsL (b : PrimalDualProd E)
    (bStar : PrimalDualProd (StrongDual ℝ E)) :
    primalDualPairing (StrongDual ℝ E) (simonsL b) (simonsL bStar) =
      primalDualPairing E b bStar := by
  rw [primalDualPairing_apply, primalDualPairing_apply, simonsL_fst, simonsL_snd, simonsL_fst,
    simonsL_snd, NormedSpace.dual_def, NormedSpace.dual_def, add_comm]

/-- Compatibility of `primalDualPairing` with `L̃ (L b) = b̂`: `⟨b*, L̃ (L b)⟩ = ⟨b, b*⟩`. -/
theorem primalDualPairing_right_simonsL_simonsL (bStar : PrimalDualProd (StrongDual ℝ E))
    (b : PrimalDualProd E) :
    primalDualPairing (StrongDual ℝ E) bStar (simonsL (simonsL b)) =
      primalDualPairing E b bStar := by
  rw [← primalDualPairing_simonsL_comm, primalDualPairing_simonsL_simonsL]

@[simp, grind =]
theorem simonsQ_simonsL (b : PrimalDualProd E) : simonsQ (simonsL b) = simonsQ b := by
  simp [simonsQ_def]

@[simp, grind =]
theorem simonsR_simonsL (b : PrimalDualProd E) : simonsR (simonsL b) = simonsR b := by
  rw [simonsR_apply, simonsR_apply, simonsQ_simonsL, LinearIsometry.norm_map]

/-- Expansion of `q̃(L b - b*) = q(b) - ⟨b, b*⟩ + q̃(b*)`. -/
theorem simonsQ_simonsL_sub (b : PrimalDualProd E) (bStar : PrimalDualProd (StrongDual ℝ E)) :
    simonsQ (simonsL b - bStar) = simonsQ b - primalDualPairing E b bStar + simonsQ bStar := by
  rw [simonsQ_sub, simonsQ_simonsL, primalDualPairing_simonsL_simonsL]

/-- Expansion of `q̃(b* - L b) = q(b) - ⟨b, b*⟩ + q̃(b*)`. -/
theorem simonsQ_sub_simonsL (bStar : PrimalDualProd (StrongDual ℝ E)) (b : PrimalDualProd E) :
    simonsQ (bStar - simonsL b) = simonsQ b - primalDualPairing E b bStar + simonsQ bStar := by
  rw [simonsQ_sub_comm, simonsQ_simonsL_sub]

/-- **Fenchel–Moreau theorem on `PrimalDualProd E`.** For any `f : PrimalDualProd E → EReal` in
$\mathcal{PCLSC}(B)$ and any `b : PrimalDualProd E`, `f**(L̃ (L b)) = f(b)` and
`f(b) = ⨆ b* : B*, (⟨b, b*⟩ - f*(b*))`. -/
theorem simonsBiconj_simonsL_simonsL {f : PrimalDualProd E → EReal} (hf : IsPCLSC f)
    (b : PrimalDualProd E) :
    simonsBiconj f (simonsL (simonsL b)) = f b ∧
      f b = ⨆ bStar : PrimalDualProd (StrongDual ℝ E),
        ((primalDualPairing E b bStar : EReal) - simonsConj f bStar) := by
  have hfm := (fenchel_moreau_bidual hf b).2
  have hsup :
      (⨆ bStar : PrimalDualProd (StrongDual ℝ E),
          ((primalDualPairing E b bStar : EReal) - simonsConj f bStar)) = f b := by
    calc (⨆ bStar : PrimalDualProd (StrongDual ℝ E),
            ((primalDualPairing E b bStar : EReal) - simonsConj f bStar))
        = ⨆ bStar : PrimalDualProd (StrongDual ℝ E),
            ((primalDualDualEquiv E bStar b : EReal) -
              TauCeti.fenchelConjugate TauCeti.strongDualPairing f
                (primalDualDualEquiv E bStar)) :=
            iSup_congr fun bStar ↦ by
              rw [primalDualDualEquiv_apply, simonsConj_eq_fenchelConjugate_strongDualPairing]
      _ = ⨆ φ : StrongDual ℝ (PrimalDualProd E),
            ((φ b : EReal) - TauCeti.fenchelConjugate TauCeti.strongDualPairing f φ) :=
            (primalDualDualEquiv E).toEquiv.iSup_comp
              (g := fun φ ↦ (φ b : EReal) -
                TauCeti.fenchelConjugate TauCeti.strongDualPairing f φ)
      _ = f b := hfm.symm
  have hbiconj :
      simonsBiconj f (simonsL (simonsL b)) =
        ⨆ bStar : PrimalDualProd (StrongDual ℝ E),
          ((primalDualPairing E b bStar : EReal) - simonsConj f bStar) := by
    rw [simonsBiconj_apply]
    exact iSup_congr fun bStar ↦ by rw [primalDualPairing_right_simonsL_simonsL]
  exact ⟨hbiconj.trans hsup, hsup.symm⟩

end SimonsQLR

/-! ### Isometric dual-space identification transport -/

section DualIdentification

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

private lemma norm_comp_linearIsometryEquiv {X Y : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : X ≃ₗᵢ[ℝ] Y) (φ : StrongDual ℝ Y) :
    ‖φ.comp e.toLinearIsometry.toContinuousLinearMap‖ = ‖φ‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) fun x ↦ ?_
    exact (φ.le_opNorm (e x)).trans_eq (by rw [e.norm_map])
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
    have hy : y = e (e.symm y) := (e.apply_symm_apply y).symm
    calc ‖φ y‖ = ‖(φ.comp e.toLinearIsometry.toContinuousLinearMap) (e.symm y)‖ := by
          rw [ContinuousLinearMap.comp_apply]; congr 2
      _ ≤ ‖φ.comp e.toLinearIsometry.toContinuousLinearMap‖ * ‖e.symm y‖ :=
          (φ.comp e.toLinearIsometry.toContinuousLinearMap).le_opNorm (e.symm y)
      _ = ‖φ.comp e.toLinearIsometry.toContinuousLinearMap‖ * ‖y‖ := by rw [e.symm.norm_map]

/-- Given a linear isometric equivalence `e : F ≃ₗᵢ[ℝ] StrongDual ℝ E` identifying `E*` with a
concrete Banach space `F` (such as `ℓ_∞ ≃ₗᵢ (ℓ_1)*` or `ℓ_1 ≃ₗᵢ (c_0)*`), `dualIdentEquiv e`
transports `B* = E* × E**` isometrically onto `F × F*`. -/
def dualIdentEquiv (e : F ≃ₗᵢ[ℝ] StrongDual ℝ E) :
    PrimalDualProd (StrongDual ℝ E) ≃ₗᵢ[ℝ] PrimalDualProd F where
  toFun bStar :=
    WithLp.toLp 2 (e.symm bStar.fst, bStar.snd.comp e.toLinearIsometry.toContinuousLinearMap)
  map_add' x y := primalDualProd_ext (by simp) (by ext w; simp)
  map_smul' c x := primalDualProd_ext (by simp) (by ext w; simp)
  invFun y := WithLp.toLp 2 (e y.fst, y.snd.comp e.symm.toLinearIsometry.toContinuousLinearMap)
  left_inv bStar := primalDualProd_ext (by simp) (by ext xStar; simp)
  right_inv y := primalDualProd_ext (by simp) (by ext w; simp)
  norm_map' bStar := by
    rw [norm_primalDualProd, norm_primalDualProd]; simp [norm_comp_linearIsometryEquiv]

theorem dualIdentEquiv_def (e : F ≃ₗᵢ[ℝ] StrongDual ℝ E)
    (bStar : PrimalDualProd (StrongDual ℝ E)) :
    dualIdentEquiv e bStar =
      WithLp.toLp 2 (e.symm bStar.fst, bStar.snd.comp e.toLinearIsometry.toContinuousLinearMap) :=
  (rfl)

@[simp, grind =]
theorem dualIdentEquiv_fst (e : F ≃ₗᵢ[ℝ] StrongDual ℝ E)
    (bStar : PrimalDualProd (StrongDual ℝ E)) :
    (dualIdentEquiv e bStar).fst = e.symm bStar.fst := (rfl)

@[simp, grind =]
theorem dualIdentEquiv_snd (e : F ≃ₗᵢ[ℝ] StrongDual ℝ E)
    (bStar : PrimalDualProd (StrongDual ℝ E)) :
    (dualIdentEquiv e bStar).snd = bStar.snd.comp e.toLinearIsometry.toContinuousLinearMap := (rfl)

@[simp, grind =]
theorem dualIdentEquiv_symm_fst (e : F ≃ₗᵢ[ℝ] StrongDual ℝ E) (y : PrimalDualProd F) :
    ((dualIdentEquiv e).symm y).fst = e y.fst := (rfl)

@[simp, grind =]
theorem dualIdentEquiv_symm_snd (e : F ≃ₗᵢ[ℝ] StrongDual ℝ E) (y : PrimalDualProd F) :
    ((dualIdentEquiv e).symm y).snd =
      y.snd.comp e.symm.toLinearIsometry.toContinuousLinearMap := (rfl)

@[simp, grind =]
theorem simonsQ_dualIdentEquiv (e : F ≃ₗᵢ[ℝ] StrongDual ℝ E)
    (bStar : PrimalDualProd (StrongDual ℝ E)) :
    simonsQ (dualIdentEquiv e bStar) = simonsQ bStar := by simp [simonsQ_def]

@[simp, grind =]
theorem simonsQ_dualIdentEquiv_symm (e : F ≃ₗᵢ[ℝ] StrongDual ℝ E) (y : PrimalDualProd F) :
    simonsQ ((dualIdentEquiv e).symm y) = simonsQ y := by simp [simonsQ_def]

@[simp, grind =]
theorem simonsR_dualIdentEquiv (e : F ≃ₗᵢ[ℝ] StrongDual ℝ E)
    (bStar : PrimalDualProd (StrongDual ℝ E)) :
    simonsR (dualIdentEquiv e bStar) = simonsR bStar := by
  rw [simonsR_apply, simonsR_apply, simonsQ_dualIdentEquiv, LinearIsometryEquiv.norm_map]

@[simp, grind =]
theorem simonsR_dualIdentEquiv_symm (e : F ≃ₗᵢ[ℝ] StrongDual ℝ E) (y : PrimalDualProd F) :
    simonsR ((dualIdentEquiv e).symm y) = simonsR y := by
  rw [simonsR_apply, simonsR_apply, simonsQ_dualIdentEquiv_symm, LinearIsometryEquiv.norm_map]

end DualIdentification

/-! ### Section 4: Monotone, maximally monotone, quasidense, and `CMQd` subsets -/

section MonotoneAndQuasidense

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- A subset `A` of `PrimalDualProd E` is *monotone* if `0 ≤ q(d - e)` for all `d, e ∈ A`.
Instantiated on `StrongDual ℝ E`, this also models monotone subsets of `B*`. -/
def IsMonotoneSubset (A : Set (PrimalDualProd E)) : Prop :=
  ∀ ⦃d⦄, d ∈ A → ∀ ⦃e⦄, e ∈ A → 0 ≤ simonsQ (d - e)

theorem isMonotoneSubset_def (A : Set (PrimalDualProd E)) :
    IsMonotoneSubset A ↔ ∀ ⦃d⦄, d ∈ A → ∀ ⦃e⦄, e ∈ A → 0 ≤ simonsQ (d - e) := (Iff.rfl)

@[grind =]
theorem isMonotoneSubset_iff {A : Set (PrimalDualProd E)} :
    IsMonotoneSubset A ↔ ∀ ⦃d⦄, d ∈ A → ∀ ⦃e⦄, e ∈ A → 0 ≤ simonsQ (d - e) := (Iff.rfl)

/-- Coordinate pairing characterization of `IsMonotoneSubset`:
`∀ d ∈ A, ∀ e ∈ A, 0 ≤ (d.snd - e.snd) (d.fst - e.fst)`. -/
theorem isMonotoneSubset_iff_pairing {A : Set (PrimalDualProd E)} :
    IsMonotoneSubset A ↔
      ∀ ⦃d⦄, d ∈ A → ∀ ⦃e⦄, e ∈ A → 0 ≤ (d.snd - e.snd) (d.fst - e.fst) := (Iff.rfl)

/-- Subsets of a monotone set are monotone. -/
theorem IsMonotoneSubset.anti {A B : Set (PrimalDualProd E)} (hAB : A ⊆ B)
    (hB : IsMonotoneSubset B) : IsMonotoneSubset A := fun _ hd _ he ↦ hB (hAB hd) (hAB he)

@[simp]
theorem isMonotoneSubset_empty : IsMonotoneSubset (∅ : Set (PrimalDualProd E)) :=
  fun _ hd ↦ False.elim hd

@[simp]
theorem isMonotoneSubset_singleton (b : PrimalDualProd E) :
    IsMonotoneSubset ({b} : Set (PrimalDualProd E)) := by
  intro d hd e he; rw [mem_singleton_iff.mp hd, mem_singleton_iff.mp he, sub_self, simonsQ_zero]

@[simp, grind =]
theorem isMonotoneSubset_image_simonsL {A : Set (PrimalDualProd E)} :
    IsMonotoneSubset (simonsL '' A) ↔ IsMonotoneSubset A := by
  refine ⟨fun h d hd e he ↦ ?_, ?_⟩
  · have h1 := h (mem_image_of_mem simonsL hd) (mem_image_of_mem simonsL he)
    rwa [← map_sub, simonsQ_simonsL] at h1
  · rintro h _ ⟨d, hd, rfl⟩ _ ⟨e, he, rfl⟩; rw [← map_sub, simonsQ_simonsL]; exact h hd he

/-- A subset `M` of `PrimalDualProd E` is *maximally monotone* if `M` is monotone and every
`b : PrimalDualProd E` satisfying `∀ m ∈ M, 0 ≤ q(m - b)` already belongs to `M`. -/
def IsMaximalMonotoneSubset (M : Set (PrimalDualProd E)) : Prop :=
  IsMonotoneSubset M ∧ ∀ ⦃b : PrimalDualProd E⦄, (∀ ⦃m⦄, m ∈ M → 0 ≤ simonsQ (m - b)) → b ∈ M

theorem isMaximalMonotoneSubset_def (M : Set (PrimalDualProd E)) :
    IsMaximalMonotoneSubset M ↔
      IsMonotoneSubset M ∧
        ∀ ⦃b : PrimalDualProd E⦄, (∀ ⦃m⦄, m ∈ M → 0 ≤ simonsQ (m - b)) → b ∈ M := (Iff.rfl)

@[grind =]
theorem isMaximalMonotoneSubset_iff {M : Set (PrimalDualProd E)} :
    IsMaximalMonotoneSubset M ↔
      IsMonotoneSubset M ∧
        ∀ ⦃b : PrimalDualProd E⦄, (∀ ⦃m⦄, m ∈ M → 0 ≤ simonsQ (m - b)) → b ∈ M := (Iff.rfl)

/-- Every maximally monotone subset is monotone. -/
theorem IsMaximalMonotoneSubset.isMonotoneSubset {M : Set (PrimalDualProd E)}
    (hM : IsMaximalMonotoneSubset M) : IsMonotoneSubset M := hM.1

/-- Membership in a maximally monotone subset `M` from monotonicity against all elements of `M`. -/
theorem IsMaximalMonotoneSubset.mem_of_forall_simonsQ_nonneg {M : Set (PrimalDualProd E)}
    (hM : IsMaximalMonotoneSubset M) {b : PrimalDualProd E}
    (hb : ∀ ⦃m⦄, m ∈ M → 0 ≤ simonsQ (m - b)) : b ∈ M := hM.2 hb

/-- Exact membership characterization for a maximally monotone subset `M`:
`b ∈ M ↔ ∀ m ∈ M, 0 ≤ q(m - b)`. -/
theorem IsMaximalMonotoneSubset.mem_iff {M : Set (PrimalDualProd E)}
    (hM : IsMaximalMonotoneSubset M) {b : PrimalDualProd E} :
    b ∈ M ↔ ∀ ⦃m⦄, m ∈ M → 0 ≤ simonsQ (m - b) :=
  ⟨fun hb _ hm ↦ hM.1 hm hb, fun hb ↦ hM.2 hb⟩

/-- Equivalence between the elementwise definition of `IsMaximalMonotoneSubset` and maximality
with respect to set inclusion among monotone subsets of `PrimalDualProd E`. -/
theorem isMaximalMonotoneSubset_iff_maximal {M : Set (PrimalDualProd E)} :
    IsMaximalMonotoneSubset M ↔
      IsMonotoneSubset M ∧ ∀ ⦃N : Set (PrimalDualProd E)⦄, IsMonotoneSubset N → M ⊆ N → N = M := by
  rw [isMaximalMonotoneSubset_iff]
  refine and_congr_right fun hM ↦ ⟨fun hmax N hN hMN ↦
    Subset.antisymm (fun b hbN ↦ hmax fun m hmM ↦ hN (hMN hmM) hbN) hMN, fun hmax b hb ↦ ?_⟩
  have hmono : IsMonotoneSubset (insert b M) := by
    intro d hd e he
    rcases mem_insert_iff.mp hd with rfl | hdM <;> rcases mem_insert_iff.mp he with rfl | heM
    · simp
    · rw [simonsQ_sub_comm]; exact hb heM
    · exact hb hdM
    · exact hM hdM heM
  exact hmax hmono (subset_insert b M) ▸ mem_insert b M

/-- Every maximally monotone subset of `PrimalDualProd E` is nonempty. -/
theorem IsMaximalMonotoneSubset.nonempty {M : Set (PrimalDualProd E)}
    (hM : IsMaximalMonotoneSubset M) : M.Nonempty := by
  rcases M.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, hM.2 fun _ hm ↦ False.elim hm⟩
  · exact hne

@[simp]
theorem not_isMaximalMonotoneSubset_empty :
    ¬ IsMaximalMonotoneSubset (∅ : Set (PrimalDualProd E)) := fun h ↦ h.nonempty.ne_empty rfl

/-- Every maximally monotone subset of `PrimalDualProd E` is norm-closed. -/
theorem IsMaximalMonotoneSubset.isClosed {M : Set (PrimalDualProd E)}
    (hM : IsMaximalMonotoneSubset M) : IsClosed M := by
  have hset : M = ⋂ m ∈ M, {b : PrimalDualProd E | 0 ≤ simonsQ (m - b)} := by
    ext b; simp only [mem_iInter, mem_ofPred_eq]; exact hM.mem_iff
  rw [hset]
  exact isClosed_biInter fun m _ ↦
    isClosed_le continuous_const (continuous_simonsQ.comp (continuous_const.sub continuous_id))

/-- A subset `A` of `PrimalDualProd E` is *quasidense* if for every `b : PrimalDualProd E`,
`⨅ a ∈ A, (r(a - b) : EReal) = 0`. Working in `EReal` avoids totalized empty-set infima in `ℝ`. -/
def IsQuasidense (A : Set (PrimalDualProd E)) : Prop :=
  ∀ b : PrimalDualProd E, (⨅ a ∈ A, ((simonsR (a - b) : ℝ) : EReal)) = 0

theorem isQuasidense_def (A : Set (PrimalDualProd E)) :
    IsQuasidense A ↔ ∀ b : PrimalDualProd E, (⨅ a ∈ A, ((simonsR (a - b) : ℝ) : EReal)) = 0 :=
  (Iff.rfl)

@[grind =]
theorem isQuasidense_iff {A : Set (PrimalDualProd E)} :
    IsQuasidense A ↔ ∀ b : PrimalDualProd E, (⨅ a ∈ A, ((simonsR (a - b) : ℝ) : EReal)) = 0 :=
  (Iff.rfl)

/-- Every quasidense subset of `PrimalDualProd E` is nonempty. -/
theorem IsQuasidense.nonempty {A : Set (PrimalDualProd E)} (hA : IsQuasidense A) :
    A.Nonempty := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · have h0 := hA 0; simp at h0
  · exact hne

@[simp]
theorem not_isQuasidense_empty : ¬ IsQuasidense (∅ : Set (PrimalDualProd E)) :=
  fun h ↦ h.nonempty.ne_empty rfl

/-- Expanded coordinate form of quasidensity: for all `(x, x*) ∈ E × E*`,
`⨅ (s, s*) ∈ A, ((1/2) ‖s - x‖² + (1/2) ‖s* - x*‖² + ⟨s - x, s* - x*⟩ : EReal) = 0`. -/
theorem isQuasidense_iff_expanded {A : Set (PrimalDualProd E)} :
    IsQuasidense A ↔
      ∀ (x : E) (xStar : StrongDual ℝ E),
        (⨅ a ∈ A,
          ((((1 / 2 : ℝ) * ‖a.fst - x‖ ^ 2 + (1 / 2 : ℝ) * ‖a.snd - xStar‖ ^ 2 +
            (a.snd - xStar) (a.fst - x) : ℝ) : EReal))) = 0 := by
  rw [isQuasidense_iff]
  have hterm (a : PrimalDualProd E) (x : E) (xStar : StrongDual ℝ E) :
      simonsR (a - WithLp.toLp 2 (x, xStar)) =
        (1 / 2 : ℝ) * ‖a.fst - x‖ ^ 2 + (1 / 2 : ℝ) * ‖a.snd - xStar‖ ^ 2 +
          (a.snd - xStar) (a.fst - x) := by
    rw [simonsR_apply, simonsQ_def, norm_sq_primalDualProd]
    simp only [WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd]; ring
  refine ⟨fun h x xStar ↦ by simpa only [hterm] using h (WithLp.toLp 2 (x, xStar)), fun h b ↦ ?_⟩
  have hb : b = WithLp.toLp 2 (b.fst, b.snd) := rfl
  rw [hb]; simpa only [hterm] using h b.fst b.snd

/-- `ε`-approximation characterization of `IsQuasidense`: for every `b : PrimalDualProd E` and
`ε > 0`, there exists `a ∈ A` with `r(a - b) < ε`. -/
theorem isQuasidense_iff_forall_pos {A : Set (PrimalDualProd E)} :
    IsQuasidense A ↔
      ∀ (b : PrimalDualProd E) {ε : ℝ}, 0 < ε → ∃ a ∈ A, simonsR (a - b) < ε := by
  rw [isQuasidense_iff]
  constructor
  · intro h b ε hε
    have hlt : (⨅ a ∈ A, ((simonsR (a - b) : ℝ) : EReal)) < (ε : EReal) :=
      (h b).trans_lt (EReal.coe_pos.mpr hε)
    simp only [iInf_lt_iff, exists_prop] at hlt
    obtain ⟨a, ha, ha_lt⟩ := hlt
    exact ⟨a, ha, EReal.coe_lt_coe_iff.mp ha_lt⟩
  · intro h b
    refine le_antisymm ?_ (le_iInf₂ fun a _ ↦ EReal.coe_nonneg.mpr (simonsR_nonneg (a - b)))
    refine EReal.le_of_forall_lt_iff_le.mp fun z hz ↦ ?_
    obtain ⟨ε, hε0, hεz⟩ := EReal.exists_between_coe_real hz
    obtain ⟨a, ha, ha_lt⟩ := h b (EReal.coe_pos.mp hε0)
    exact ((iInf₂_le a ha).trans (EReal.coe_lt_coe_iff.mpr ha_lt).le).trans hεz.le

/-- Real `sInf` characterization of `IsQuasidense`: `A` is nonempty and
`sInf ((fun a ↦ r(a - b)) '' A) = 0` for all `b : PrimalDualProd E`. -/
theorem isQuasidense_iff_nonempty_sInf {A : Set (PrimalDualProd E)} :
    IsQuasidense A ↔
      A.Nonempty ∧ ∀ b : PrimalDualProd E, sInf ((fun a ↦ simonsR (a - b)) '' A) = 0 := by
  have hbdd (b : PrimalDualProd E) : BddBelow ((fun a ↦ simonsR (a - b)) '' A) := by
    refine ⟨0, ?_⟩; rintro _ ⟨a, -, rfl⟩; exact simonsR_nonneg (a - b)
  constructor
  · intro hA
    refine ⟨hA.nonempty, fun b ↦ le_antisymm ?_ ?_⟩
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨a, ha, ha_lt⟩ := isQuasidense_iff_forall_pos.mp hA b hε
      rw [zero_add]; exact (csInf_le (hbdd b) (mem_image_of_mem _ ha)).trans ha_lt.le
    · refine le_csInf (hA.nonempty.image _) ?_
      rintro _ ⟨a, -, rfl⟩; exact simonsR_nonneg (a - b)
  · rintro ⟨hne, hsInf⟩
    refine isQuasidense_iff_forall_pos.mpr fun b {ε} hε ↦ ?_
    have hlt : sInf ((fun a ↦ simonsR (a - b)) '' A) < ε := (hsInf b).trans_lt hε
    obtain ⟨_, ⟨a, ha, rfl⟩, ha_lt⟩ := (csInf_lt_iff (hbdd b) (hne.image _)).mp hlt
    exact ⟨a, ha, ha_lt⟩

/-- A subset `A` of `PrimalDualProd E` is *CMQd* if it is closed, monotone, and quasidense. -/
def IsCMQd (A : Set (PrimalDualProd E)) : Prop :=
  IsClosed A ∧ IsMonotoneSubset A ∧ IsQuasidense A

theorem isCMQd_def (A : Set (PrimalDualProd E)) :
    IsCMQd A ↔ IsClosed A ∧ IsMonotoneSubset A ∧ IsQuasidense A := (Iff.rfl)

@[simp, grind =]
theorem isCMQd_iff {A : Set (PrimalDualProd E)} :
    IsCMQd A ↔ IsClosed A ∧ IsMonotoneSubset A ∧ IsQuasidense A := (Iff.rfl)

/-- Every `CMQd` subset is closed. -/
theorem IsCMQd.isClosed {A : Set (PrimalDualProd E)} (hA : IsCMQd A) : IsClosed A := hA.1

/-- Every `CMQd` subset is monotone. -/
theorem IsCMQd.isMonotoneSubset {A : Set (PrimalDualProd E)} (hA : IsCMQd A) :
    IsMonotoneSubset A := hA.2.1

/-- Every `CMQd` subset is quasidense. -/
theorem IsCMQd.isQuasidense {A : Set (PrimalDualProd E)} (hA : IsCMQd A) : IsQuasidense A := hA.2.2

/-- Every `CMQd` subset is nonempty. -/
theorem IsCMQd.nonempty {A : Set (PrimalDualProd E)} (hA : IsCMQd A) : A.Nonempty :=
  hA.isQuasidense.nonempty

/-- **Quasidensity and maximality.** Every closed, monotone, quasidense (`CMQd`) subset `A` of
`PrimalDualProd E` is maximally monotone. -/
theorem IsCMQd.isMaximalMonotoneSubset {A : Set (PrimalDualProd E)} (hA : IsCMQd A) :
    IsMaximalMonotoneSubset A := by
  refine ⟨hA.isMonotoneSubset, fun b hb ↦ ?_⟩
  rw [← hA.isClosed.closure_eq, Metric.mem_closure_iff]
  intro δ hδ
  obtain ⟨a, ha, ha_lt⟩ :=
    isQuasidense_iff_forall_pos.mp hA.isQuasidense b (show 0 < (1 / 2 : ℝ) * δ ^ 2 by positivity)
  have hq : 0 ≤ simonsQ (a - b) := hb ha
  have hnorm_sq : ‖a - b‖ ^ 2 < δ ^ 2 := by rw [simonsR_apply] at ha_lt; linarith
  have hnorm_lt : ‖a - b‖ < δ := by nlinarith [norm_nonneg (a - b)]
  exact ⟨a, ha, by rwa [dist_comm, dist_eq_norm]⟩

end MonotoneAndQuasidense

section DualIdentMonotoneTransport

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

@[simp, grind =]
theorem isMonotoneSubset_image_dualIdentEquiv (e : F ≃ₗᵢ[ℝ] StrongDual ℝ E)
    {N : Set (PrimalDualProd (StrongDual ℝ E))} :
    IsMonotoneSubset (dualIdentEquiv e '' N) ↔ IsMonotoneSubset N := by
  refine ⟨fun h d hd d' hd' ↦ ?_, ?_⟩
  · have h1 := h (mem_image_of_mem (dualIdentEquiv e) hd) (mem_image_of_mem (dualIdentEquiv e) hd')
    rwa [← map_sub, simonsQ_dualIdentEquiv] at h1
  · rintro h _ ⟨d, hd, rfl⟩ _ ⟨d', hd', rfl⟩
    rw [← map_sub, simonsQ_dualIdentEquiv]; exact h hd hd'

@[simp, grind =]
theorem isMonotoneSubset_preimage_dualIdentEquiv (e : F ≃ₗᵢ[ℝ] StrongDual ℝ E)
    {K : Set (PrimalDualProd F)} :
    IsMonotoneSubset (dualIdentEquiv e ⁻¹' K) ↔ IsMonotoneSubset K := by
  refine ⟨fun h x hx y hy ↦ ?_, fun h d hd d' hd' ↦ ?_⟩
  · have h1 := h (show (dualIdentEquiv e).symm x ∈ dualIdentEquiv e ⁻¹' K by simp [hx])
      (show (dualIdentEquiv e).symm y ∈ dualIdentEquiv e ⁻¹' K by simp [hy])
    rwa [← map_sub, simonsQ_dualIdentEquiv_symm] at h1
  · have h1 := h hd hd'; rwa [← map_sub, simonsQ_dualIdentEquiv] at h1

@[simp, grind =]
theorem isMaximalMonotoneSubset_image_dualIdentEquiv (e : F ≃ₗᵢ[ℝ] StrongDual ℝ E)
    {N : Set (PrimalDualProd (StrongDual ℝ E))} :
    IsMaximalMonotoneSubset (dualIdentEquiv e '' N) ↔ IsMaximalMonotoneSubset N := by
  rw [isMaximalMonotoneSubset_iff, isMaximalMonotoneSubset_iff,
    isMonotoneSubset_image_dualIdentEquiv]
  refine and_congr_right fun _ ↦ ⟨fun hmax bStar hb ↦ ?_, fun hmax y hy ↦ ?_⟩
  · have hy : dualIdentEquiv e bStar ∈ dualIdentEquiv e '' N := by
      refine hmax ?_
      rintro _ ⟨mStar, hm, rfl⟩
      rw [← map_sub, simonsQ_dualIdentEquiv]; exact hb hm
    exact (dualIdentEquiv e).injective.mem_set_image.mp hy
  · refine ⟨(dualIdentEquiv e).symm y, hmax fun mStar hm ↦ ?_,
      (dualIdentEquiv e).apply_symm_apply y⟩
    have h1 := hy (mem_image_of_mem (dualIdentEquiv e) hm)
    have hsub : dualIdentEquiv e mStar - y =
        dualIdentEquiv e (mStar - (dualIdentEquiv e).symm y) := by
      rw [map_sub, LinearIsometryEquiv.apply_symm_apply]
    rwa [hsub, simonsQ_dualIdentEquiv] at h1

@[simp, grind =]
theorem isMaximalMonotoneSubset_preimage_dualIdentEquiv (e : F ≃ₗᵢ[ℝ] StrongDual ℝ E)
    {K : Set (PrimalDualProd F)} :
    IsMaximalMonotoneSubset (dualIdentEquiv e ⁻¹' K) ↔ IsMaximalMonotoneSubset K := by
  conv_rhs => rw [← (dualIdentEquiv e).toEquiv.image_preimage K]
  exact (isMaximalMonotoneSubset_image_dualIdentEquiv e).symm

@[simp, grind =]
theorem isQuasidense_image_dualIdentEquiv (e : F ≃ₗᵢ[ℝ] StrongDual ℝ E)
    {N : Set (PrimalDualProd (StrongDual ℝ E))} :
    IsQuasidense (dualIdentEquiv e '' N) ↔ IsQuasidense N := by
  simp only [isQuasidense_iff_forall_pos]
  constructor
  · intro h bStar ε hε
    obtain ⟨_, ⟨aStar, ha, rfl⟩, ha_lt⟩ := h (dualIdentEquiv e bStar) hε
    rw [← map_sub, simonsR_dualIdentEquiv] at ha_lt
    exact ⟨aStar, ha, ha_lt⟩
  · intro h y ε hε
    obtain ⟨aStar, ha, ha_lt⟩ := h ((dualIdentEquiv e).symm y) hε
    refine ⟨dualIdentEquiv e aStar, mem_image_of_mem _ ha, ?_⟩
    have hsub : dualIdentEquiv e aStar - y =
        dualIdentEquiv e (aStar - (dualIdentEquiv e).symm y) := by
      rw [map_sub, LinearIsometryEquiv.apply_symm_apply]
    rwa [hsub, simonsR_dualIdentEquiv]

/-- Invariance of `IsCMQd` under `dualIdentEquiv e`. -/
theorem isCMQd_image_dualIdentEquiv (e : F ≃ₗᵢ[ℝ] StrongDual ℝ E)
    {N : Set (PrimalDualProd (StrongDual ℝ E))} :
    IsCMQd (dualIdentEquiv e '' N) ↔ IsCMQd N := by
  have hclosed : IsClosed (dualIdentEquiv e '' N) ↔ IsClosed N := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [← preimage_image_eq N (dualIdentEquiv e).injective]
      exact h.preimage (dualIdentEquiv e).continuous
    · have himg : dualIdentEquiv e '' N = (dualIdentEquiv e).symm ⁻¹' N :=
        (dualIdentEquiv e).toEquiv.image_eq_preimage_symm N
      rw [himg]
      exact h.preimage (dualIdentEquiv e).symm.continuous
  rw [isCMQd_iff, isCMQd_iff, hclosed, isMonotoneSubset_image_dualIdentEquiv,
    isQuasidense_image_dualIdentEquiv]

end DualIdentMonotoneTransport

end Papers.arxiv_2407_00479
end
end
