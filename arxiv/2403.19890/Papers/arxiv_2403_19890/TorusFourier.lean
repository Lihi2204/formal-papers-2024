module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin D. Stubbs, Simon Becker, Lin Lin, "On
   the Hartree-Fock Ground State Manifold in Magic Angle Twisted Graphene Systems",
   arXiv:2403.19890 (v1), https://arxiv.org/abs/2403.19890. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2403_19890.Defs
public import TauCeti.Analysis.Fourier.AddCircle

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 2-Torus Fourier Analysis, Real-Space Pair Products, and Chiral Symmetries

This module develops the real-space 2-torus Fourier framework for Section 5.1 of
`arXiv:2403.19890v1`. It defines the unit 2-torus `Torus2 = AddCircle 1 × AddCircle 1` with its
normalized Haar probability measure `torus2Measure`, proves 2D Fourier uniqueness for continuous
functions on `Torus2`, constructs the unitary reciprocal-lattice shift `torusShift` on
`BlochSpace d = L²(Torus2, ℂ^d)`, upgrades continuous periodic Bloch systems
`ContinuousBlochSystem` to `FlatBandSystem` instances, proves the real-space commutator
equivalence `eq:commutator-q0-real` via the pair-product matrix `pairProduct`, and proves the
algebraic and norm identities for the chiral TBG-2 symmetries `symQ` and `symL` (`eq:symmetries`,
`eq:pair-product-tbg2`).

## Main declarations

- `Papers.arxiv_2403_19890.Torus2`, `Papers.arxiv_2403_19890.torus2Measure`,
  `Papers.arxiv_2403_19890.fourier2`, `Papers.arxiv_2403_19890.fourierCoeff2`,
  `Papers.arxiv_2403_19890.eq_zero_of_forall_fourierCoeff2_eq_zero`:
  2-torus Haar measure, 2D Fourier monomials, Fourier coefficients, and 2D Fourier uniqueness.
- `Papers.arxiv_2403_19890.BlochSpace`, `Papers.arxiv_2403_19890.torusShift`,
  `Papers.arxiv_2403_19890.ContinuousBlochSystem`,
  `Papers.arxiv_2403_19890.ContinuousBlochSystem.toFlatBandSystem`:
  concrete `L²(Torus2, ℂ^d)` realization of `FlatBandSystem`.
- `Papers.arxiv_2403_19890.ContinuousBlochSystem.pairProduct`,
  `Papers.arxiv_2403_19890.ContinuousBlochSystem.fourierCoeff2_pairProduct`,
  `Papers.arxiv_2403_19890.ContinuousBlochSystem.comm_pairProduct_iff_comm_formFactorRecip`:
  real-space pair-product matrix and equivalence `eq:commutator-q0-real`.
- `Papers.arxiv_2403_19890.symQ`, `Papers.arxiv_2403_19890.symL`,
  `Papers.arxiv_2403_19890.symL2`, `Papers.arxiv_2403_19890.lowerSpinor`,
  `Papers.arxiv_2403_19890.symQ_symL_comm`, `Papers.arxiv_2403_19890.symQ_involutive`,
  `Papers.arxiv_2403_19890.symL_comp_symL`, `Papers.arxiv_2403_19890.norm_symL2`,
  `Papers.arxiv_2403_19890.pairProduct_qPaired`:
  chiral TBG-2 symmetries `𝒬, ℒ` and the diagonal pair-product structure `eq:pair-product-tbg2`.

## Source correspondence

Formalizes Section 5.1 (`sec:application-to-spinl`, equations `eq:rho-fourier-transform`,
`eq:commutator-q0-real`, `eq:symmetries`, `eq:pair-product-tbg2`, and the `ℒ`-symmetry norm
identity) of `arXiv:2403.19890v1`.

## Formalization Notes

None. Note that the display equation defining `ρ_{k, k'}(r)` in Section 5.1 of
`arXiv:2403.19890v1` prints `u_{n, k}(r)` instead of `u_{n, k'}(r)`; the surrounding discussion
(`eq:rho-fourier-transform`) clarifies the intended definition
`[ρ_{k, k'}(r)]_{mn} = ⟪u_{m, k}(r), u_{n, k'}(r)⟫`, formalized in `pairProduct`.
-/

public section

open MeasureTheory AddCircle
open scoped ComplexOrder InnerProductSpace Matrix BigOperators ENNReal

namespace Papers.arxiv_2403_19890

section Torus2Fourier

/-- The real-space moiré unit cell modeled as the 2-torus `ℝ/ℤ × ℝ/ℤ`. -/
abbrev Torus2 : Type := AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

/-- Normalized Haar probability measure on `Torus2`. -/
noncomputable def torus2Measure : Measure Torus2 :=
  AddCircle.haarAddCircle.prod AddCircle.haarAddCircle

lemma torus2Measure_def :
    torus2Measure = AddCircle.haarAddCircle.prod AddCircle.haarAddCircle := by rfl

instance instIsProbabilityMeasureTorus2Measure : IsProbabilityMeasure torus2Measure :=
  inferInstanceAs (IsProbabilityMeasure (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle))

/-- Inversion `r ↦ -r` preserves `torus2Measure`. -/
theorem measurePreserving_neg_torus2 :
    MeasurePreserving (fun r : Torus2 ↦ -r) torus2Measure torus2Measure :=
  (Measure.measurePreserving_neg AddCircle.haarAddCircle).prod
    (Measure.measurePreserving_neg AddCircle.haarAddCircle)

/-- Right translation `r ↦ r + r₀` preserves `torus2Measure`. -/
theorem measurePreserving_add_right_torus2 (r₀ : Torus2) :
    MeasurePreserving (fun r : Torus2 ↦ r + r₀) torus2Measure torus2Measure :=
  (measurePreserving_add_right AddCircle.haarAddCircle r₀.1).prod
    (measurePreserving_add_right AddCircle.haarAddCircle r₀.2)

/-- The 2D Fourier monomial `e_G(r₁, r₂) = exp(2π i (G₁ r₁ + G₂ r₂))` in `C(Torus2, ℂ)`. -/
noncomputable def fourier2 (G : ℤ × ℤ) : C(Torus2, ℂ) where
  toFun r := fourier G.1 r.1 * fourier G.2 r.2
  continuous_toFun :=
    ((fourier G.1).continuous.comp continuous_fst).mul
      ((fourier G.2).continuous.comp continuous_snd)

lemma fourier2_apply (G : ℤ × ℤ) (r : Torus2) :
    fourier2 G r = fourier G.1 r.1 * fourier G.2 r.2 := by rfl

@[simp]
lemma fourier2_zero (r : Torus2) : fourier2 0 r = 1 := by
  simp only [fourier2_apply, Prod.fst_zero, Prod.snd_zero, fourier_zero, mul_one]

lemma fourier2_add (G₁ G₂ : ℤ × ℤ) (r : Torus2) :
    fourier2 (G₁ + G₂) r = fourier2 G₁ r * fourier2 G₂ r := by
  simp only [fourier2_apply, Prod.fst_add, Prod.snd_add, fourier_add]
  ring

lemma fourier2_neg (G : ℤ × ℤ) (r : Torus2) :
    fourier2 (-G) r = starRingEnd ℂ (fourier2 G r) := by
  simp only [fourier2_apply, Prod.fst_neg, Prod.snd_neg, fourier_neg, map_mul]

@[simp]
lemma norm_fourier2 (G : ℤ × ℤ) (r : Torus2) : ‖fourier2 G r‖ = 1 := by
  rw [fourier2_apply, norm_mul, fourier_apply, fourier_apply, Circle.norm_coe, Circle.norm_coe,
    mul_one]

@[simp]
lemma star_fourier2 (G : ℤ × ℤ) (r : Torus2) : star (fourier2 G r) = fourier2 (-G) r := by
  rw [fourier2_neg, RCLike.star_def]

/-- The `G`-th 2D Fourier coefficient `∫ r, e_{-G}(r) f(r) ∂torus2Measure`. -/
noncomputable def fourierCoeff2 (f : Torus2 → ℂ) (G : ℤ × ℤ) : ℂ :=
  ∫ r, fourier2 (-G) r * f r ∂torus2Measure

lemma fourierCoeff2_def (f : Torus2 → ℂ) (G : ℤ × ℤ) :
    fourierCoeff2 f G = ∫ r, fourier2 (-G) r * f r ∂torus2Measure := by rfl

private lemma integrable_fourier2_mul {f : Torus2 → ℂ} (hf : Integrable f torus2Measure)
    (G : ℤ × ℤ) : Integrable (fun r ↦ fourier2 G r * f r) torus2Measure :=
  hf.bdd_mul (fourier2 G).continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun r ↦ by rw [norm_fourier2])

@[simp]
lemma fourierCoeff2_zero (G : ℤ × ℤ) : fourierCoeff2 (0 : Torus2 → ℂ) G = 0 := by
  simp [fourierCoeff2_def]

lemma fourierCoeff2_add {f g : Torus2 → ℂ} (hf : Integrable f torus2Measure)
    (hg : Integrable g torus2Measure) (G : ℤ × ℤ) :
    fourierCoeff2 (f + g) G = fourierCoeff2 f G + fourierCoeff2 g G := by
  simp only [fourierCoeff2_def, Pi.add_apply, mul_add]
  exact integral_add (integrable_fourier2_mul hf (-G)) (integrable_fourier2_mul hg (-G))

lemma fourierCoeff2_sub {f g : Torus2 → ℂ} (hf : Integrable f torus2Measure)
    (hg : Integrable g torus2Measure) (G : ℤ × ℤ) :
    fourierCoeff2 (f - g) G = fourierCoeff2 f G - fourierCoeff2 g G := by
  simp only [fourierCoeff2_def, Pi.sub_apply, mul_sub]
  exact integral_sub (integrable_fourier2_mul hf (-G)) (integrable_fourier2_mul hg (-G))

lemma fourierCoeff2_smul (c : ℂ) (f : Torus2 → ℂ) (G : ℤ × ℤ) :
    fourierCoeff2 (c • f) G = c * fourierCoeff2 f G := by
  simp only [fourierCoeff2_def, Pi.smul_apply, smul_eq_mul, mul_left_comm (fourier2 (-G) _),
    integral_const_mul]

lemma fourierCoeff2_sum {ι : Type*} (s : Finset ι) {f : ι → Torus2 → ℂ}
    (hf : ∀ i ∈ s, Integrable (f i) torus2Measure) (G : ℤ × ℤ) :
    fourierCoeff2 (fun r ↦ ∑ i ∈ s, f i r) G = ∑ i ∈ s, fourierCoeff2 (f i) G := by
  simp only [fourierCoeff2_def, Finset.mul_sum]
  exact integral_finsetSum s fun i hi ↦ integrable_fourier2_mul (hf i hi) (-G)

/-- **2D Fourier uniqueness on `Torus2`**: a continuous function on `Torus2` with all vanishing
2D Fourier coefficients is identically zero. -/
theorem eq_zero_of_forall_fourierCoeff2_eq_zero (F : C(Torus2, ℂ))
    (h : ∀ G : ℤ × ℤ, fourierCoeff2 F G = 0) : F = 0 := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn F.continuous.continuousOn
  have h1 : ∀ (n₁ : ℤ) (y : AddCircle (1 : ℝ)),
      fourierCoeff (fun x : AddCircle (1 : ℝ) ↦ F (x, y)) n₁ = 0 := by
    intro n₁
    have hcont_g : Continuous fun y : AddCircle (1 : ℝ) ↦
        fourierCoeff (fun x : AddCircle (1 : ℝ) ↦ F (x, y)) n₁ := by
      simp only [fourierCoeff, smul_eq_mul]
      refine continuous_of_dominated (bound := fun _ ↦ C) (fun y ↦ ?_) (fun y ↦ ?_)
        (integrable_const C) (Filter.Eventually.of_forall fun x ↦ ?_)
      · exact ((fourier (-n₁)).continuous.mul
          (F.continuous.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun x ↦ ?_
        rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul]
        exact hC (x, y) (Set.mem_univ _)
      · exact continuous_const.mul (F.continuous.comp (continuous_const.prodMk continuous_id))
    let g : C(AddCircle (1 : ℝ), ℂ) := ⟨_, hcont_g⟩
    have hg0 : g = 0 := by
      refine ContinuousMap.eq_zero_of_forall_fourierCoeff_eq_zero g fun n₂ ↦ ?_
      have hint : Integrable (fun r : Torus2 ↦ fourier2 (-(n₁, n₂)) r * F r) torus2Measure :=
        ((fourier2 (-(n₁, n₂))).continuous.mul F.continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hfub : fourierCoeff2 F (n₁, n₂) = fourierCoeff (⇑g) n₂ := by
        rw [fourierCoeff2_def, torus2Measure_def, integral_prod_symm _ hint]
        simp only [g, fourierCoeff, ContinuousMap.coe_mk, smul_eq_mul, fourier2_apply,
          Prod.fst_neg, Prod.snd_neg]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
      rw [← hfub]
      exact h (n₁, n₂)
    exact fun y ↦ congrFun (congrArg DFunLike.coe hg0) y
  ext ⟨x, y⟩
  let fy : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨fun x' ↦ F (x', y), F.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hfy0 : fy = 0 :=
    ContinuousMap.eq_zero_of_forall_fourierCoeff_eq_zero fy fun n₁ ↦ h1 n₁ y
  exact congrFun (congrArg DFunLike.coe hfy0) x

end Torus2Fourier

section ContinuousBlochSpace

/-- Hilbert space `L²(Torus2, ℂ^d)` of periodic Bloch functions with `d` internal components. -/
abbrev BlochSpace (d : ℕ) : Type :=
  Lp (EuclideanSpace ℂ (Fin d)) 2 torus2Measure

private lemma memLp_fourier2_smul {d : ℕ} (G : ℤ × ℤ) (f : BlochSpace d) :
    MemLp (fun r ↦ fourier2 (-G) r • f r) 2 torus2Measure := by
  refine (Lp.memLp f).mono ((fourier2 (-G)).continuous.aestronglyMeasurable.smul
    (Lp.aestronglyMeasurable f)) (Filter.Eventually.of_forall fun r ↦ ?_)
  rw [norm_smul, norm_fourier2, one_mul]

/-- Unitary reciprocal-lattice shift operator `(T_G f)(r) = e_{-G}(r) f(r)` on
`L²(Torus2, ℂ^d)`. -/
noncomputable def torusShift (d : ℕ) (G : ℤ × ℤ) : BlochSpace d ≃ₗᵢ[ℂ] BlochSpace d where
  toFun f := (memLp_fourier2_smul G f).toLp (fun r ↦ fourier2 (-G) r • f r)
  invFun f := (memLp_fourier2_smul (-G) f).toLp (fun r ↦ fourier2 (- -G) r • f r)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_fourier2_smul G (f + g)),
      MemLp.coeFn_toLp (memLp_fourier2_smul G f), MemLp.coeFn_toLp (memLp_fourier2_smul G g),
      Lp.coeFn_add f g, Lp.coeFn_add ((memLp_fourier2_smul G f).toLp _)
        ((memLp_fourier2_smul G g).toLp _)] with r hfg hf hg hadd1 hadd2
    simp only [hfg, hadd2, Pi.add_apply, hf, hg, hadd1, smul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_fourier2_smul G (c • f)),
      MemLp.coeFn_toLp (memLp_fourier2_smul G f), Lp.coeFn_smul c f,
      Lp.coeFn_smul c ((memLp_fourier2_smul G f).toLp _)] with r hcf hf hsm1 hsm2
    simp only [RingHom.id_apply, hcf, hsm2, Pi.smul_apply, hf, hsm1, smul_comm c]
  left_inv f := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_fourier2_smul (-G) _),
      MemLp.coeFn_toLp (memLp_fourier2_smul G f)] with r h1 h2
    rw [h1, h2, smul_smul, ← fourier2_add, neg_neg, add_neg_cancel, fourier2_zero, one_smul]
  right_inv f := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_fourier2_smul G _),
      MemLp.coeFn_toLp (memLp_fourier2_smul (-G) f)] with r h1 h2
    rw [h1, h2, smul_smul, ← fourier2_add, neg_neg, neg_add_cancel, fourier2_zero, one_smul]
  norm_map' f := by
    simp only [Lp.norm_def]
    congr 1
    rw [← eLpNorm_norm, ← eLpNorm_norm (f := ⇑f)]
    · refine eLpNorm_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp (memLp_fourier2_smul G f)] with r hr
      change ‖((memLp_fourier2_smul G f).toLp (fun r ↦ fourier2 (-G) r • f r)) r‖ = ‖f r‖
      rw [hr, norm_smul, norm_fourier2, one_mul]
    · exact Lp.aestronglyMeasurable f
    · exact Lp.aestronglyMeasurable _

lemma coeFn_torusShift {d : ℕ} (G : ℤ × ℤ) (f : BlochSpace d) :
    (torusShift d G f : Torus2 → EuclideanSpace ℂ (Fin d)) =ᵐ[torus2Measure]
      fun r ↦ fourier2 (-G) r • f r :=
  MemLp.coeFn_toLp (memLp_fourier2_smul G f)

@[simp]
lemma torusShift_zero (d : ℕ) :
    torusShift d 0 = LinearIsometryEquiv.refl ℂ (BlochSpace d) := by
  ext f
  filter_upwards [coeFn_torusShift 0 f] with r hr
  rw [hr, neg_zero, fourier2_zero, one_smul]
  rfl

lemma torusShift_add (d : ℕ) (G₁ G₂ : ℤ × ℤ) :
    torusShift d (G₁ + G₂) = (torusShift d G₂).trans (torusShift d G₁) := by
  ext f
  filter_upwards [coeFn_torusShift (G₁ + G₂) f,
    coeFn_torusShift G₁ (torusShift d G₂ f), coeFn_torusShift G₂ f] with r h12 h1 h2
  change (torusShift d (G₁ + G₂) f) r = (torusShift d G₁ (torusShift d G₂ f)) r
  rw [h12, h1, h2, smul_smul, ← fourier2_add, neg_add]

/-- Inner product of two continuous Bloch functions shifted by `torusShift d G` equals the `G`-th
2D Fourier coefficient of their pointwise inner product. -/
theorem inner_toLp_torusShift_toLp {d : ℕ} (G : ℤ × ℤ)
    (f g : C(Torus2, EuclideanSpace ℂ (Fin d))) :
    ⟪ContinuousMap.toLp 2 torus2Measure ℂ f,
      torusShift d G (ContinuousMap.toLp 2 torus2Measure ℂ g)⟫_ℂ =
      fourierCoeff2 (fun r ↦ ⟪f r, g r⟫_ℂ) G := by
  rw [L2.inner_def, fourierCoeff2_def]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := torus2Measure) (𝕜 := ℂ) f,
    coeFn_torusShift G (ContinuousMap.toLp 2 torus2Measure ℂ g),
    ContinuousMap.coeFn_toLp (p := 2) (μ := torus2Measure) (𝕜 := ℂ) g] with r hf hTg hg
  rw [hf, hTg, hg, inner_smul_right]

/-- Reciprocal-lattice coordinate `G ∈ ℤ × ℤ` satisfying
`p = liftKGrid nkx nky (toKGrid nkx nky p) + recipLift nkx nky G`. -/
def recipCoord (nkx nky : ℕ) (p : ℤ × ℤ) : ℤ × ℤ :=
  ((p.1 - ((toKGrid nkx nky p).1.val : ℤ)) / (nkx : ℤ),
   (p.2 - ((toKGrid nkx nky p).2.val : ℤ)) / (nky : ℤ))

lemma recipCoord_def (nkx nky : ℕ) (p : ℤ × ℤ) :
    recipCoord nkx nky p =
      ((p.1 - ((toKGrid nkx nky p).1.val : ℤ)) / (nkx : ℤ),
       (p.2 - ((toKGrid nkx nky p).2.val : ℤ)) / (nky : ℤ)) := by rfl

@[simp]
lemma recipCoord_liftKGrid (nkx nky : ℕ) [NeZero nkx] [NeZero nky] (k : KGrid nkx nky) :
    recipCoord nkx nky (liftKGrid nkx nky k) = 0 := by
  rw [recipCoord_def, toKGrid_liftKGrid]
  ext <;> simp [liftKGrid_def]

private lemma sub_zmod_add_mul_ediv {n : ℕ} [NeZero n] (a b : ℤ) :
    (a + b * (n : ℤ) - ((a : ZMod n).val : ℤ)) / (n : ℤ) =
      (a - ((a : ZMod n).val : ℤ)) / (n : ℤ) + b := by
  rw [show a + b * (n : ℤ) - ((a : ZMod n).val : ℤ) =
    (a - ((a : ZMod n).val : ℤ)) + b * (n : ℤ) by ring]
  exact Int.add_mul_ediv_right _ _ (Int.natCast_ne_zero.mpr (NeZero.ne n))

lemma recipCoord_add_recipLift (nkx nky : ℕ) [NeZero nkx] [NeZero nky] (p G : ℤ × ℤ) :
    recipCoord nkx nky (p + recipLift nkx nky G) = recipCoord nkx nky p + G := by
  rw [recipCoord_def, map_add, toKGrid_recipLift, add_zero]
  ext
  · simpa [recipCoord_def, recipLift_apply, toKGrid_apply] using
      sub_zmod_add_mul_ediv (n := nkx) p.1 G.1
  · simpa [recipCoord_def, recipLift_apply, toKGrid_apply] using
      sub_zmod_add_mul_ediv (n := nky) p.2 G.2

private lemma zmod_val_add_ediv_mul {n : ℕ} [NeZero n] (a : ℤ) :
    ((a : ZMod n).val : ℤ) + (a - ((a : ZMod n).val : ℤ)) / (n : ℤ) * (n : ℤ) = a := by
  have hdvd : (n : ℤ) ∣ a - ((a : ZMod n).val : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  rw [Int.ediv_mul_cancel hdvd]
  ring

lemma liftKGrid_add_recipLift_recipCoord (nkx nky : ℕ) [NeZero nkx] [NeZero nky] (p : ℤ × ℤ) :
    liftKGrid nkx nky (toKGrid nkx nky p) + recipLift nkx nky (recipCoord nkx nky p) = p := by
  ext
  · simpa [liftKGrid_def, recipLift_apply, recipCoord_def, toKGrid_apply] using
      zmod_val_add_ediv_mul (n := nkx) p.1
  · simpa [liftKGrid_def, recipLift_apply, recipCoord_def, toKGrid_apply] using
      zmod_val_add_ediv_mul (n := nky) p.2

/-- A continuous periodic flat-band Bloch system on `Torus2` with `2M` bands, `d` internal
components, and `L²(Torus2, ℂ^d)`-orthonormal Bloch functions at every grid momentum `k ∈ K`. -/
structure ContinuousBlochSystem (M nkx nky d : ℕ) where
  /-- Continuous periodic Bloch functions `u_{n, k} ∈ C(Torus2, ℂ^d)`. -/
  u : Fin (2 * M) → KGrid nkx nky → C(Torus2, EuclideanSpace ℂ (Fin d))
  /-- `L²(Torus2, ℂ^d)` orthonormality at each momentum `k ∈ K`. -/
  orthonormal : ∀ k : KGrid nkx nky,
    Orthonormal ℂ (fun n ↦ ContinuousMap.toLp 2 torus2Measure ℂ (u n k))

namespace ContinuousBlochSystem

variable {M nkx nky d : ℕ}

/-- Upgrade a `ContinuousBlochSystem` to a `FlatBandSystem` on `BlochSpace d = L²(Torus2, ℂ^d)`
via the periodic gauge `u_{n, k + G} = T_G u_{n, k}`. -/
noncomputable def toFlatBandSystem [NeZero nkx] [NeZero nky]
    (C : ContinuousBlochSystem M nkx nky d) : FlatBandSystem M nkx nky (BlochSpace d) where
  shift := torusShift d
  shift_zero := torusShift_zero d
  shift_add := torusShift_add d
  bloch n p :=
    torusShift d (recipCoord nkx nky p)
      (ContinuousMap.toLp 2 torus2Measure ℂ (C.u n (toKGrid nkx nky p)))
  bloch_orthonormal p := by
    rw [orthonormal_iff_ite]
    intro m n
    rw [LinearIsometryEquiv.inner_map_map]
    exact (orthonormal_iff_ite.mp (C.orthonormal (toKGrid nkx nky p))) m n
  bloch_gauge n p G := by
    rw [recipCoord_add_recipLift, add_comm (recipCoord nkx nky p) G, torusShift_add]
    simp only [LinearIsometryEquiv.trans_apply, map_add, toKGrid_recipLift, add_zero]

lemma toFlatBandSystem_bloch_liftKGrid [NeZero nkx] [NeZero nky]
    (C : ContinuousBlochSystem M nkx nky d) (n : Fin (2 * M)) (k : KGrid nkx nky) :
    C.toFlatBandSystem.bloch n (liftKGrid nkx nky k) =
      ContinuousMap.toLp 2 torus2Measure ℂ (C.u n k) := by
  change torusShift d (recipCoord nkx nky (liftKGrid nkx nky k))
    (ContinuousMap.toLp 2 torus2Measure ℂ (C.u n (toKGrid nkx nky (liftKGrid nkx nky k)))) = _
  rw [recipCoord_liftKGrid, toKGrid_liftKGrid, torusShift_zero]
  rfl

/-- Form factor at a reciprocal lattice vector `G ∈ Γ*` expressed as the `G`-th 2D Fourier
coefficient of `r ↦ ⟪u_{m, k}(r), u_{n, k}(r)⟫`. -/
theorem formFactorGrid_recipLift_eq_fourierCoeff2 [NeZero nkx] [NeZero nky]
    (C : ContinuousBlochSystem M nkx nky d) (k : KGrid nkx nky) (G : ℤ × ℤ)
    (m n : Fin (2 * M)) :
    C.toFlatBandSystem.formFactorGrid k (recipLift nkx nky G) m n =
      fourierCoeff2 (fun r ↦ ⟪C.u m k r, C.u n k r⟫_ℂ) G := by
  rw [FlatBandSystem.formFactorGrid_def, FlatBandSystem.formFactor_apply,
    C.toFlatBandSystem.bloch_gauge n (liftKGrid nkx nky k) G,
    C.toFlatBandSystem_bloch_liftKGrid m k, C.toFlatBandSystem_bloch_liftKGrid n k]
  exact inner_toLp_torusShift_toLp G (C.u m k) (C.u n k)

/-- The real-space pair-product matrix `[ρ_{k, k'}(r)]_{mn} = ⟪u_{m, k}(r), u_{n, k'}(r)⟫`. -/
noncomputable def pairProduct (C : ContinuousBlochSystem M nkx nky d)
    (k k' : KGrid nkx nky) (r : Torus2) : Matrix (Fin (2 * M)) (Fin (2 * M)) ℂ :=
  Matrix.of fun m n ↦ ⟪C.u m k r, C.u n k' r⟫_ℂ

lemma pairProduct_def (C : ContinuousBlochSystem M nkx nky d)
    (k k' : KGrid nkx nky) (r : Torus2) :
    C.pairProduct k k' r = Matrix.of fun m n ↦ ⟪C.u m k r, C.u n k' r⟫_ℂ := by rfl

@[simp]
lemma pairProduct_apply (C : ContinuousBlochSystem M nkx nky d)
    (k k' : KGrid nkx nky) (r : Torus2) (m n : Fin (2 * M)) :
    C.pairProduct k k' r m n = ⟪C.u m k r, C.u n k' r⟫_ℂ := by rfl

lemma pairProduct_conjTranspose (C : ContinuousBlochSystem M nkx nky d)
    (k k' : KGrid nkx nky) (r : Torus2) :
    (C.pairProduct k k' r)ᴴ = C.pairProduct k' k r := by
  ext m n
  simp only [Matrix.conjTranspose_apply, pairProduct_apply, RCLike.star_def, inner_conj_symm]

lemma continuous_pairProduct_entry (C : ContinuousBlochSystem M nkx nky d)
    (k k' : KGrid nkx nky) (m n : Fin (2 * M)) :
    Continuous fun r : Torus2 ↦ C.pairProduct k k' r m n :=
  (C.u m k).continuous.inner (C.u n k').continuous

/-- Fourier coefficients of the diagonal pair-product matrix `ρ_{k, k}(r)` recover the reciprocal
form factor `Λ_k(G)`. -/
theorem fourierCoeff2_pairProduct [NeZero nkx] [NeZero nky]
    (C : ContinuousBlochSystem M nkx nky d) (k : KGrid nkx nky) (G : ℤ × ℤ)
    (m n : Fin (2 * M)) :
    fourierCoeff2 (fun r ↦ C.pairProduct k k r m n) G =
      C.toFlatBandSystem.formFactorGrid k (recipLift nkx nky G) m n :=
  (C.formFactorGrid_recipLift_eq_fourierCoeff2 k G m n).symm

/-- Off-diagonal Fourier relation: the `G`-th Fourier coefficient of `[ρ_{k, k'}(r)]_{mn}` equals
`[Λ_k(k' - k + G)]_{mn}`. -/
theorem fourierCoeff2_pairProduct_offdiag [NeZero nkx] [NeZero nky]
    (C : ContinuousBlochSystem M nkx nky d) (k k' : KGrid nkx nky) (G : ℤ × ℤ)
    (m n : Fin (2 * M)) :
    fourierCoeff2 (fun r ↦ C.pairProduct k k' r m n) G =
      C.toFlatBandSystem.formFactorGrid k
        (liftKGrid nkx nky k' - liftKGrid nkx nky k + recipLift nkx nky G) m n := by
  rw [FlatBandSystem.formFactorGrid_def, FlatBandSystem.formFactor_apply]
  have hadd : liftKGrid nkx nky k +
      (liftKGrid nkx nky k' - liftKGrid nkx nky k + recipLift nkx nky G) =
      liftKGrid nkx nky k' + recipLift nkx nky G := by abel
  rw [hadd, C.toFlatBandSystem.bloch_gauge n (liftKGrid nkx nky k') G,
    C.toFlatBandSystem_bloch_liftKGrid m k, C.toFlatBandSystem_bloch_liftKGrid n k']
  exact (inner_toLp_torusShift_toLp G (C.u m k) (C.u n k')).symm

private lemma fourierCoeff2_comm_pairProduct [NeZero nkx] [NeZero nky]
    (C : ContinuousBlochSystem M nkx nky d) (k k' : KGrid nkx nky)
    (X : Matrix (Fin (2 * M)) (Fin (2 * M)) ℂ) (G : ℤ × ℤ) (m n : Fin (2 * M)) :
    fourierCoeff2
      (fun r ↦ (X * C.pairProduct k' k' r - C.pairProduct k k r * X) m n) G =
      (X * C.toFlatBandSystem.formFactorGrid k' (recipLift nkx nky G) -
        C.toFlatBandSystem.formFactorGrid k (recipLift nkx nky G) * X) m n := by
  have hint_l : ∀ l : Fin (2 * M),
      Integrable (fun r ↦ X m l * C.pairProduct k' k' r l n) torus2Measure := fun l ↦
    (continuous_const.mul
      (C.continuous_pairProduct_entry k' k' l n)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_r : ∀ l : Fin (2 * M),
      Integrable (fun r ↦ C.pairProduct k k r m l * X l n) torus2Measure := fun l ↦
    ((C.continuous_pairProduct_entry k k m l).mul
      continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [Matrix.sub_apply, Matrix.mul_apply]
  change fourierCoeff2
      ((fun r ↦ ∑ l, X m l * C.pairProduct k' k' r l n) -
       (fun r ↦ ∑ l, C.pairProduct k k r m l * X l n)) G = _
  rw [fourierCoeff2_sub (integrable_finsetSum _ fun l _ ↦ hint_l l)
      (integrable_finsetSum _ fun l _ ↦ hint_r l),
    fourierCoeff2_sum Finset.univ (fun l _ ↦ hint_l l),
    fourierCoeff2_sum Finset.univ (fun l _ ↦ hint_r l)]
  congr 1
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    change fourierCoeff2 (X m l • fun r ↦ C.pairProduct k' k' r l n) G = _
    rw [fourierCoeff2_smul, C.fourierCoeff2_pairProduct]
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hcomm : (fun r ↦ C.pairProduct k k r m l * X l n) =
        X l n • fun r ↦ C.pairProduct k k r m l := by
      ext r; simp [mul_comm]
    rw [hcomm, fourierCoeff2_smul, C.fourierCoeff2_pairProduct, mul_comm]

/-- Real-space commutator equivalence: `X Λ_{k'}(G) - Λ_k(G) X = 0` for all `G ∈ Γ*` if and only
if `X ρ_{k', k'}(r) - ρ_{k, k}(r) X = 0` for all `r ∈ Torus2`. -/
theorem comm_pairProduct_iff_comm_formFactorRecip [NeZero nkx] [NeZero nky]
    (C : ContinuousBlochSystem M nkx nky d) (k k' : KGrid nkx nky)
    (X : Matrix (Fin (2 * M)) (Fin (2 * M)) ℂ) :
    (∀ G : ℤ × ℤ,
      X * C.toFlatBandSystem.formFactorGrid k' (recipLift nkx nky G) -
        C.toFlatBandSystem.formFactorGrid k (recipLift nkx nky G) * X = 0) ↔
      (∀ r : Torus2, X * C.pairProduct k' k' r - C.pairProduct k k r * X = 0) := by
  constructor
  · intro hG r
    ext m n
    have hcont : Continuous fun r' : Torus2 ↦
        (X * C.pairProduct k' k' r' - C.pairProduct k k r' * X) m n := by
      simp only [Matrix.sub_apply, Matrix.mul_apply]
      exact (continuous_finsetSum _ fun l _ ↦
        continuous_const.mul (C.continuous_pairProduct_entry k' k' l n)).sub
        (continuous_finsetSum _ fun l _ ↦
          (C.continuous_pairProduct_entry k k m l).mul continuous_const)
    let F : C(Torus2, ℂ) := ⟨_, hcont⟩
    have hF0 : F = 0 := by
      refine eq_zero_of_forall_fourierCoeff2_eq_zero F fun G ↦ ?_
      change fourierCoeff2
        (fun r' ↦ (X * C.pairProduct k' k' r' - C.pairProduct k k r' * X) m n) G = 0
      rw [C.fourierCoeff2_comm_pairProduct, hG G]
      rfl
    exact congrFun (congrArg DFunLike.coe hF0) r
  · intro hr G
    ext m n
    rw [← C.fourierCoeff2_comm_pairProduct]
    have hfun : (fun r ↦ (X * C.pairProduct k' k' r - C.pairProduct k k r * X) m n) = 0 := by
      ext r; rw [hr r]; rfl
    rw [hfun, fourierCoeff2_zero]
    rfl

end ContinuousBlochSystem

end ContinuousBlochSpace

section ChiralSymmetries

/-- The chiral TBG-2 antilinear symmetry `𝒬`:
`(𝒬 u)(r) = (conj(u₂(-r)), conj(u₃(-r)), conj(u₀(-r)), conj(u₁(-r)))`. -/
def symQ (u : Torus2 → EuclideanSpace ℂ (Fin 4)) (r : Torus2) :
    EuclideanSpace ℂ (Fin 4) :=
  WithLp.toLp 2 ![starRingEnd ℂ (u (-r) 2), starRingEnd ℂ (u (-r) 3),
    starRingEnd ℂ (u (-r) 0), starRingEnd ℂ (u (-r) 1)]

lemma symQ_def (u : Torus2 → EuclideanSpace ℂ (Fin 4)) (r : Torus2) :
    symQ u r = WithLp.toLp 2 ![starRingEnd ℂ (u (-r) 2), starRingEnd ℂ (u (-r) 3),
      starRingEnd ℂ (u (-r) 0), starRingEnd ℂ (u (-r) 1)] := by rfl

/-- The chiral TBG-2 antilinear symmetry `ℒ`:
`(ℒ u)(r) = (conj(u₁(-r)), -conj(u₀(-r)), conj(u₃(-r)), -conj(u₂(-r)))`. -/
def symL (u : Torus2 → EuclideanSpace ℂ (Fin 4)) (r : Torus2) :
    EuclideanSpace ℂ (Fin 4) :=
  WithLp.toLp 2 ![starRingEnd ℂ (u (-r) 1), -starRingEnd ℂ (u (-r) 0),
    starRingEnd ℂ (u (-r) 3), -starRingEnd ℂ (u (-r) 2)]

lemma symL_def (u : Torus2 → EuclideanSpace ℂ (Fin 4)) (r : Torus2) :
    symL u r = WithLp.toLp 2 ![starRingEnd ℂ (u (-r) 1), -starRingEnd ℂ (u (-r) 0),
      starRingEnd ℂ (u (-r) 3), -starRingEnd ℂ (u (-r) 2)] := by rfl

/-- Upper `2 × 2` block of the symmetry `ℒ` acting on 2-component spinors:
`(ℒ₂ v)(r) = (conj(v₁(-r)), -conj(v₀(-r)))`. -/
def symL2 (v : Torus2 → EuclideanSpace ℂ (Fin 2)) (r : Torus2) :
    EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![starRingEnd ℂ (v (-r) 1), -starRingEnd ℂ (v (-r) 0)]

lemma symL2_def (v : Torus2 → EuclideanSpace ℂ (Fin 2)) (r : Torus2) :
    symL2 v r = WithLp.toLp 2 ![starRingEnd ℂ (v (-r) 1), -starRingEnd ℂ (v (-r) 0)] := by rfl

/-- Embed a 2-component spinor `v(r)` into `(0, 0, v₀(r), v₁(r))`. -/
def lowerSpinor (v : Torus2 → EuclideanSpace ℂ (Fin 2)) (r : Torus2) :
    EuclideanSpace ℂ (Fin 4) :=
  WithLp.toLp 2 ![0, 0, v r 0, v r 1]

lemma lowerSpinor_def (v : Torus2 → EuclideanSpace ℂ (Fin 2)) (r : Torus2) :
    lowerSpinor v r = WithLp.toLp 2 ![0, 0, v r 0, v r 1] := by rfl

/-- The symmetries `𝒬` and `ℒ` commute: `[𝒬, ℒ] = 0`. -/
theorem symQ_symL_comm (u : Torus2 → EuclideanSpace ℂ (Fin 4)) :
    symQ (symL u) = symL (symQ u) := by
  funext r; ext i; fin_cases i <;> simp [symQ_def, symL_def]

/-- `𝒬` is an involution: `𝒬² = id`. -/
theorem symQ_involutive (u : Torus2 → EuclideanSpace ℂ (Fin 4)) :
    symQ (symQ u) = u := by
  funext r; ext i; fin_cases i <;> simp [symQ_def]

/-- `ℒ` squares to `-id`: `ℒ² u = -u`. -/
theorem symL_comp_symL (u : Torus2 → EuclideanSpace ℂ (Fin 4)) :
    symL (symL u) = fun r ↦ -(u r) := by
  funext r; ext i; fin_cases i <;> simp [symL_def]

/-- The 2-component block `ℒ₂` squares to `-id`. -/
theorem symL2_comp_symL2 (v : Torus2 → EuclideanSpace ℂ (Fin 2)) :
    symL2 (symL2 v) = fun r ↦ -(v r) := by
  funext r; ext i; fin_cases i <;> simp [symL2_def]

/-- Pointwise norm identity `‖ℒ₂ v(r)‖ = ‖v(-r)‖`. -/
theorem norm_symL2 (v : Torus2 → EuclideanSpace ℂ (Fin 2)) (r : Torus2) :
    ‖symL2 v r‖ = ‖v (-r)‖ := by
  have hsq : ‖symL2 v r‖ ^ 2 = ‖v (-r)‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, symL2_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, norm_neg, RCLike.norm_conj]
    ring
  nlinarith [norm_nonneg (symL2 v r), norm_nonneg (v (-r))]

/-- Any unimodular eigenfunction of `ℒ₂` satisfies `‖v(-r)‖ = ‖v(r)‖` for all `r ∈ Torus2`. -/
theorem norm_neg_eq_of_symL2_eigen {v : Torus2 → EuclideanSpace ℂ (Fin 2)} {c : ℂ}
    (hc : ‖c‖ = 1) (h : ∀ r : Torus2, symL2 v r = c • v r) (r : Torus2) :
    ‖v (-r)‖ = ‖v r‖ := by
  rw [← norm_symL2 v r, h r, norm_smul, hc, one_mul]

/-- Pointwise norm identity `‖𝒬 u(r)‖ = ‖u(-r)‖`. -/
theorem norm_symQ (u : Torus2 → EuclideanSpace ℂ (Fin 4)) (r : Torus2) :
    ‖symQ u r‖ = ‖u (-r)‖ := by
  have hsq : ‖symQ u r‖ ^ 2 = ‖u (-r)‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, symQ_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, RCLike.norm_conj]
    ring
  nlinarith [norm_nonneg (symQ u r), norm_nonneg (u (-r))]

/-- Pointwise norm identity `‖lowerSpinor v r‖ = ‖v r‖`. -/
theorem norm_lowerSpinor (v : Torus2 → EuclideanSpace ℂ (Fin 2)) (r : Torus2) :
    ‖lowerSpinor v r‖ = ‖v r‖ := by
  have hsq : ‖lowerSpinor v r‖ ^ 2 = ‖v r‖ ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two, lowerSpinor_def]
  nlinarith [norm_nonneg (lowerSpinor v r), norm_nonneg (v r)]

/-- Diagonal pair-product entries for a `𝒬`-paired chiral TBG-2 spinor basis
`w₀(r) = (0, 0, v₀(r), v₁(r))` and `w₁(r) = (𝒬 w₀)(r) = (conj(v₀(-r)), conj(v₁(-r)), 0, 0)`. -/
theorem pairProduct_qPaired (v : Torus2 → EuclideanSpace ℂ (Fin 2)) (r : Torus2) :
    let w₀ := lowerSpinor v
    let w₁ := symQ w₀
    ⟪w₀ r, w₀ r⟫_ℂ = ((‖v r‖ ^ 2 : ℝ) : ℂ) ∧
    ⟪w₁ r, w₁ r⟫_ℂ = ((‖v (-r)‖ ^ 2 : ℝ) : ℂ) ∧
    ⟪w₀ r, w₁ r⟫_ℂ = 0 ∧
    ⟪w₁ r, w₀ r⟫_ℂ = 0 := by
  dsimp only
  have h00 : ⟪lowerSpinor v r, lowerSpinor v r⟫_ℂ = ((‖v r‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, norm_lowerSpinor]; norm_cast
  have h11 : ⟪symQ (lowerSpinor v) r, symQ (lowerSpinor v) r⟫_ℂ = ((‖v (-r)‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, norm_symQ, norm_lowerSpinor]; norm_cast
  have h01 : ⟪lowerSpinor v r, symQ (lowerSpinor v) r⟫_ℂ = 0 := by
    simp [PiLp.inner_apply, Fin.sum_univ_four, symQ_def, lowerSpinor_def]
  have h10 : ⟪symQ (lowerSpinor v) r, lowerSpinor v r⟫_ℂ = 0 := by
    rw [← inner_conj_symm, h01, map_zero]
  exact ⟨h00, h11, h01, h10⟩

/-- When the two Bloch bands at momentum `k` are given by `lowerSpinor v` and
`symQ (lowerSpinor v)`, the diagonal pair-product matrix satisfies
`ρ_{k, k}(r) = diag(‖v(r)‖², ‖v(-r)‖²)`. -/
theorem pairProduct_eq_diagonal_of_qPaired {nkx nky : ℕ}
    (C : ContinuousBlochSystem 1 nkx nky 4) (k : KGrid nkx nky)
    (v : Torus2 → EuclideanSpace ℂ (Fin 2))
    (h0 : ∀ r, C.u 0 k r = lowerSpinor v r)
    (h1 : ∀ r, C.u 1 k r = symQ (lowerSpinor v) r) (r : Torus2) :
    C.pairProduct k k r =
      Matrix.diagonal ![((‖v r‖ ^ 2 : ℝ) : ℂ), ((‖v (-r)‖ ^ 2 : ℝ) : ℂ)] := by
  obtain ⟨h00, h11, h01, h10⟩ := pairProduct_qPaired v r
  ext m n
  fin_cases m <;> fin_cases n
  · change ⟪C.u 0 k r, C.u 0 k r⟫_ℂ = _
    rw [h0, h00]; simp
  · change ⟪C.u 0 k r, C.u 1 k r⟫_ℂ = _
    rw [h0, h1, h01]; simp
  · change ⟪C.u 1 k r, C.u 0 k r⟫_ℂ = _
    rw [h0, h1, h10]; simp
  · change ⟪C.u 1 k r, C.u 1 k r⟫_ℂ = _
    rw [h1, h11]; simp

end ChiralSymmetries

end Papers.arxiv_2403_19890
