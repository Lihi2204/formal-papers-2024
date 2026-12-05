module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emil Dare, Markus Kiderlen, Christoph
   Thäle, "A Blaschke–Petkantschin formula for linear and affine subspaces with application to
   intersection probabilities", arXiv:2404.14253, https://arxiv.org/abs/2404.14253, DOI:
   https://doi.org/10.1016/j.na.2024.113672. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14253.Defs
public import Papers.arxiv_2404_14253.RotationalReduction
public import Papers.arxiv_2404_14253.MainFormula
public import Papers.arxiv_2404_14253.MainFormulaBochner
public import PaperLib.Geometry.BlaschkePetkantschin.PolarBlaschkePetkantschin

/-!
# Sections 4.5 & 7.3: Fixed Subspace Formula and Equivalence

Formalization of Theorem 4.5 (`\label{ThmGeneral1}`) and Section 7.3 (equivalence between
Theorem 4.1 and Theorem 4.5) of Emil Dare, Markus Kiderlen, and Christoph Thäle
(`arXiv:2404.14253`), under standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2404_14253

open MeasureTheory EuclideanSpace ProbabilityTheory
open scoped ENNReal InnerProductSpace MeasureTheory EuclideanSpace.AffineGrassmannian

private abbrev dist0 (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) E

/-! ### Theorem 4.5 (`\label{ThmGeneral1}`) and Equivalence Theorem 4.1 ↔ Theorem 4.5 -/
section FixedSubspaceAndEquivalence

private noncomputable def stdIsoL {n q : ℕ} (L₀ : Grassmannian n q) :
    EuclideanSpace ℝ (Fin q) ≃ₗᵢ[ℝ] L₀.toSubmodule :=
  ((stdOrthonormalBasis ℝ L₀.toSubmodule).reindex (finCongr L₀.finrank_eq)).repr.symm

/-- Totalized affine-linear intersection $E \cap L_0 \in A(L_0, \gamma)$. -/
@[irreducible]
def interLinearContainedIn {n p q γ : ℕ} (hγ : γ ≤ q) (hq : q ≤ n) (_hp : p ≤ n)
    (hsum : p + q = n + γ) (L₀ : Grassmannian n q) (E : AffineGrassmannian n p) :
    AffineGrassmannian.ContainedIn L₀ γ :=
  let _ := Classical.propDecidable
  if h : E.toAffineSubspace.direction ⊔ L₀.toSubmodule = ⊤ then
    ⟨AffineGrassmannian.interLinear (hγ.trans hq) E L₀, by
      rw [AffineGrassmannian.coe_interLinear_of_sup_eq_top (hγ.trans hq) hsum h]
      exact Set.inter_subset_right⟩
  else
    AffineGrassmannian.embedContainedIn
      (((stdOrthonormalBasis ℝ L₀.toSubmodule).reindex (finCongr L₀.finrank_eq)).repr.symm)
      (AffineGrassmannian.mkOfPoint (Grassmannian.stdCoord q γ hγ) 0)

/-- Definitional unfolding of `interLinearContainedIn`. -/
theorem interLinearContainedIn_def {n p q γ : ℕ} (hγ : γ ≤ q) (hq : q ≤ n) (hp : p ≤ n)
    (hsum : p + q = n + γ) (L₀ : Grassmannian n q) (E : AffineGrassmannian n p) :
    interLinearContainedIn hγ hq hp hsum L₀ E =
      let _ := Classical.propDecidable
      if h : E.toAffineSubspace.direction ⊔ L₀.toSubmodule = ⊤ then
        ⟨AffineGrassmannian.interLinear (hγ.trans hq) E L₀, by
          rw [AffineGrassmannian.coe_interLinear_of_sup_eq_top (hγ.trans hq) hsum h]
          exact Set.inter_subset_right⟩
      else
        AffineGrassmannian.embedContainedIn
          (((stdOrthonormalBasis ℝ L₀.toSubmodule).reindex (finCongr L₀.finrank_eq)).repr.symm)
          (AffineGrassmannian.mkOfPoint (Grassmannian.stdCoord q γ hγ) 0) := by
  rw [interLinearContainedIn]

/-- On `E.direction ⊔ L₀ = ⊤`, `interLinearContainedIn` agrees with `interLinear`. -/
@[simp, grind =]
theorem coe_interLinearContainedIn_of_sup_eq_top {n p q γ : ℕ} (hγ : γ ≤ q) (hq : q ≤ n)
    (hp : p ≤ n) (hsum : p + q = n + γ) (L₀ : Grassmannian n q) {E : AffineGrassmannian n p}
    (hsup : E.toAffineSubspace.direction ⊔ L₀.toSubmodule = ⊤) :
    (interLinearContainedIn hγ hq hp hsum L₀ E).1 =
      AffineGrassmannian.interLinear (hγ.trans hq) E L₀ := by
  rw [interLinearContainedIn_def]; dsimp only; rw [dite_eq_left_of_eq_true (eq_true hsup)]

/-- Borel measurability of `E ↦ interLinearContainedIn ... L₀ E`. -/
theorem measurable_interLinearContainedIn {n p q γ : ℕ} (hγ : γ ≤ q) (hq : q ≤ n) (hp : p ≤ n)
    (hsum : p + q = n + γ) (L₀ : Grassmannian n q) :
    Measurable (interLinearContainedIn hγ hq hp hsum L₀) := by
  let _ := Classical.propDecidable
  let U : Set (AffineGrassmannian n p) := {E | E.toAffineSubspace.direction ⊔ L₀.toSubmodule = ⊤}
  have hU : IsOpen U := (AffineGrassmannian.isOpen_transverseLinear n p q
    (Nat.le_add_right n γ |>.trans_eq hsum.symm)).preimage (continuous_id.prodMk continuous_const)
  have hm_inter : Measurable fun E : AffineGrassmannian n p ↦
      AffineGrassmannian.interLinear (hγ.trans hq) E L₀ :=
    (AffineGrassmannian.measurable_interLinear (p := p) (q := q) (hγ.trans hq) hsum).comp
      (measurable_id.prodMk measurable_const)
  let c := (AffineGrassmannian.embedContainedIn (stdIsoL L₀)
    (AffineGrassmannian.mkOfPoint (Grassmannian.stdCoord q γ hγ) 0)).1
  have heq : (fun E ↦ (interLinearContainedIn hγ hq hp hsum L₀ E).1) =
      U.piecewise (fun E ↦ AffineGrassmannian.interLinear (hγ.trans hq) E L₀) (fun _ ↦ c) := by
    funext E; by_cases hE : E ∈ U
    · simp only [Set.piecewise_eq_of_mem _ _ _ hE]
      exact coe_interLinearContainedIn_of_sup_eq_top hγ hq hp hsum L₀ hE
    · simp only [Set.piecewise_eq_of_notMem _ _ _ hE]
      rw [interLinearContainedIn_def]; dsimp only
      rw [dite_eq_right_of_eq_false (show (E.toAffineSubspace.direction ⊔ L₀.toSubmodule = ⊤) =
        False from eq_false hE)]; rfl
  refine Measurable.subtype_mk ?_; rw [heq]
  exact Measurable.piecewise hU.measurableSet hm_inter measurable_const

/-- Almost-everywhere transversality `E.direction ⊔ L₀ = ⊤` for `measure n p hp` and fixed `L₀`. -/
theorem ae_transverse_measure_fixed {n p q : ℕ} (hp : p ≤ n) (hq : q ≤ n) (hpq : n ≤ p + q)
    (L₀ : Grassmannian n q) :
    ∀ᵐ E : AffineGrassmannian n p ∂AffineGrassmannian.measure n p hp,
      E.toAffineSubspace.direction ⊔ L₀.toSubmodule = ⊤ := by
  let S : Set (AffineGrassmannian n p) := {E | ¬ E.toAffineSubspace.direction ⊔ L₀.toSubmodule = ⊤}
  have hS : MeasurableSet S := (((AffineGrassmannian.isOpen_transverseLinear n p q
    hpq).measurableSet).preimage (measurable_id.prodMk measurable_const)).compl
  rw [ae_iff]; change AffineGrassmannian.measure n p hp S = 0
  rw [← lintegral_indicator_one hS,
    show (fun a ↦ S.indicator 1 a) = S.indicator (fun _ ↦ (1 : ℝ≥0∞)) from rfl,
    AffineGrassmannian.lintegral_measure hp (measurable_const.indicator hS)]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [Grassmannian.ae_transverse_probMeasure hq hp (by omega : n ≤ q + p) L₀]
    with M hM
  have hcongr : ∀ x : M.toSubmoduleᗮ,
      S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (AffineGrassmannian.mkOfPoint M x.1) = 0 := fun x ↦
    Set.indicator_of_notMem (fun (hx : _ ∈ S) ↦ hx <| by
      rw [← AffineGrassmannian.toSubmodule_directionGrassmannian,
        AffineGrassmannian.directionGrassmannian_mkOfPoint, sup_comm]; exact hM) _
  simp [hcongr]

private lemma bpConst_mul_sphereArea_ratio_eq_fixedSubspaceConst {n q γ : ℕ}
    (hqn : q < n) (hγq : γ < q) :
    bpConst n q γ * (sphereArea (n - γ) / sphereArea (q - γ)) = fixedSubspaceConst n q γ := by
  rw [bpConst_def, fixedSubspaceConst_def]
  field_simp [sphereArea_ne_zero (Nat.sub_pos_of_lt hγq),
    sphereArea_ne_zero (by omega : 0 < n - γ), sphereArea_ne_zero (Nat.succ_pos (n - (q - γ)))]

private lemma lintegral_containedIn_polar_cancel {n q γ : ℕ} (_hqn : q < n) (hγq : γ < q)
    {H_I : ℝ → ℝ≥0∞} {φ : AffineGrassmannian n γ → ℝ≥0∞} (L : Grassmannian n q) :
    (∫⁻ E : AffineGrassmannian.ContainedIn L γ,
      ENNReal.ofReal (dist0 n (E.1 : Set _) ^ (n - q)) * (φ E.1 *
        ENNReal.ofReal (dist0 n (E.1 : Set _) ^ (-((n - q : ℕ) : ℝ))) *
        jhWeightENNReal n q H_I (dist0 n (E.1 : Set _)))
      ∂AffineGrassmannian.containedInMeasure L γ hγq.le) =
    ∫⁻ E : AffineGrassmannian.ContainedIn L γ,
      φ E.1 * jhWeightENNReal n q H_I (dist0 n (E.1 : Set _))
      ∂AffineGrassmannian.containedInMeasure L γ hγq.le := by
  have hae : ∀ᵐ E : AffineGrassmannian.ContainedIn L γ
      ∂AffineGrassmannian.containedInMeasure L γ hγq.le, 0 < dist0 n (E.1 : Set _) := by
    have hm : MeasurableSet {E : AffineGrassmannian.ContainedIn L γ | 0 < dist0 n (E.1 : Set _)} :=
      (isOpen_lt continuous_const ((AffineGrassmannian.continuous_infDist_zero n γ).comp
        continuous_subtype_val)).measurableSet
    rw [AffineGrassmannian.containedInMeasure_eq_map_embedContainedIn (stdIsoL L) hγq.le,
      MeasureTheory.ae_map_iff
        (AffineGrassmannian.embedContainedIn (stdIsoL L)).continuous.measurable.aemeasurable hm]
    filter_upwards [AffineGrassmannian.ae_infDist_pos hγq] with F hF
    dsimp only [dist0]; rwa [AffineGrassmannian.infDist_zero_embedContainedIn (stdIsoL L) F]
  refine lintegral_congr_ae (hae.mono fun E hE ↦ ?_)
  have hpow : ENNReal.ofReal (dist0 n (E.1 : Set _) ^ (n - q)) *
      ENNReal.ofReal (dist0 n (E.1 : Set _) ^ (-((n - q : ℕ) : ℝ))) = 1 := by
    rw [← ENNReal.ofReal_mul (pow_nonneg hE.le _), ← Real.rpow_natCast _ (n - q),
      ← Real.rpow_add hE, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]
  calc ENNReal.ofReal (dist0 n (E.1 : Set _) ^ (n - q)) * (φ E.1 *
        ENNReal.ofReal (dist0 n (E.1 : Set _) ^ (-((n - q : ℕ) : ℝ))) *
        jhWeightENNReal n q H_I _)
      = φ E.1 * (ENNReal.ofReal (dist0 n (E.1 : Set _) ^ (n - q)) *
        ENNReal.ofReal (dist0 n (E.1 : Set _) ^ (-((n - q : ℕ) : ℝ)))) *
        jhWeightENNReal n q H_I _ := by ring
    _ = φ E.1 * jhWeightENNReal n q H_I _ := by rw [hpow, mul_one]

@[irreducible]
private noncomputable def extendOrthIsom {n q : ℕ} (L₀ : Grassmannian n q)
    (e₀ : EuclideanSpace ℝ (Fin q) ≃ₗᵢ[ℝ] L₀.toSubmodule)
    (Q : Matrix.orthogonalGroup (Fin q) ℝ) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  let U_L := e₀.symm.trans ((MeasureTheory.orthToLinearIsometryEquiv Q).trans e₀)
  let e_mid : WithLp 2 (L₀.toSubmodule × L₀.toSubmoduleᗮ) ≃ₗᵢ[ℝ]
      WithLp 2 (L₀.toSubmodule × L₀.toSubmoduleᗮ) :=
    { toLinearEquiv := (WithLp.linearEquiv 2 ℝ _).trans
        ((LinearEquiv.prodCongr U_L.toLinearEquiv (LinearEquiv.refl ℝ _)).trans
          (WithLp.linearEquiv 2 ℝ _).symm)
      norm_map' := fun p ↦ by
        change ‖WithLp.toLp 2 (U_L p.ofLp.1, p.ofLp.2)‖ = ‖p‖
        rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]; simp }
  L₀.toSubmodule.orthogonalDecomposition.trans
    (e_mid.trans L₀.toSubmodule.orthogonalDecomposition.symm)

private lemma extendOrthIsom_apply {n q : ℕ} (L₀ : Grassmannian n q)
    (e₀ : EuclideanSpace ℝ (Fin q) ≃ₗᵢ[ℝ] L₀.toSubmodule)
    (Q : Matrix.orthogonalGroup (Fin q) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    extendOrthIsom L₀ e₀ Q x = L₀.toSubmodule.orthogonalDecomposition.symm (WithLp.toLp 2
      ((e₀.symm.trans ((MeasureTheory.orthToLinearIsometryEquiv Q).trans e₀))
        (L₀.toSubmodule.orthogonalDecomposition x).ofLp.1,
      (L₀.toSubmodule.orthogonalDecomposition x).ofLp.2)) := by
  rw [extendOrthIsom]; rfl

private lemma extendOrthIsom_apply_mem {n q : ℕ} (L₀ : Grassmannian n q)
    (e₀ : EuclideanSpace ℝ (Fin q) ≃ₗᵢ[ℝ] L₀.toSubmodule)
    (Q : Matrix.orthogonalGroup (Fin q) ℝ) (x : EuclideanSpace ℝ (Fin q)) :
    extendOrthIsom L₀ e₀ Q (e₀ x : EuclideanSpace ℝ (Fin n)) =
      (e₀ (MeasureTheory.orthToLinearIsometryEquiv Q x) : EuclideanSpace ℝ (Fin n)) := by
  have hx : L₀.toSubmodule.orthogonalDecomposition (e₀ x : EuclideanSpace ℝ (Fin n)) =
      WithLp.toLp 2 (e₀ x, (0 : L₀.toSubmoduleᗮ)) := by
    apply L₀.toSubmodule.orthogonalDecomposition.symm.injective
    rw [L₀.toSubmodule.orthogonalDecomposition.symm_apply_apply,
      Submodule.orthogonalDecomposition_symm_apply]; simp
  rw [extendOrthIsom_apply, hx]; simp [Submodule.orthogonalDecomposition_symm_apply]

@[irreducible]
private noncomputable def embedOrthGroup {n q : ℕ} (L₀ : Grassmannian n q)
    (e₀ : EuclideanSpace ℝ (Fin q) ≃ₗᵢ[ℝ] L₀.toSubmodule)
    (Q : Matrix.orthogonalGroup (Fin q) ℝ) : Matrix.orthogonalGroup (Fin n) ℝ :=
  Classical.choose (MeasureTheory.orthToLinearIsometryEquiv_surjective n (extendOrthIsom L₀ e₀ Q))

private lemma orthToLinearIsometryEquiv_embedOrthGroup {n q : ℕ} (L₀ : Grassmannian n q)
    (e₀ : EuclideanSpace ℝ (Fin q) ≃ₗᵢ[ℝ] L₀.toSubmodule)
    (Q : Matrix.orthogonalGroup (Fin q) ℝ) :
    MeasureTheory.orthToLinearIsometryEquiv (embedOrthGroup L₀ e₀ Q) = extendOrthIsom L₀ e₀ Q := by
  rw [embedOrthGroup]
  exact Classical.choose_spec
    (MeasureTheory.orthToLinearIsometryEquiv_surjective n (extendOrthIsom L₀ e₀ Q))

private lemma embedOrthGroup_mul {n q : ℕ} (L₀ : Grassmannian n q)
    (e₀ : EuclideanSpace ℝ (Fin q) ≃ₗᵢ[ℝ] L₀.toSubmodule)
    (Q₁ Q₂ : Matrix.orthogonalGroup (Fin q) ℝ) :
    embedOrthGroup L₀ e₀ (Q₁ * Q₂) = embedOrthGroup L₀ e₀ Q₁ * embedOrthGroup L₀ e₀ Q₂ := by
  apply MeasureTheory.orthToLinearIsometryEquiv_injective n
  rw [map_mul, orthToLinearIsometryEquiv_embedOrthGroup, orthToLinearIsometryEquiv_embedOrthGroup,
    orthToLinearIsometryEquiv_embedOrthGroup]
  refine LinearIsometryEquiv.ext fun x ↦ ?_
  change extendOrthIsom L₀ e₀ (Q₁ * Q₂) x = extendOrthIsom L₀ e₀ Q₁ (extendOrthIsom L₀ e₀ Q₂ x)
  rw [extendOrthIsom_apply, extendOrthIsom_apply, extendOrthIsom_apply,
    L₀.toSubmodule.orthogonalDecomposition.apply_symm_apply]
  congr 1; refine WithLp.ofLp_injective 2 (Prod.ext ?_ rfl); simp [map_mul]

private lemma continuous_embedOrthGroup {n q : ℕ} (L₀ : Grassmannian n q)
    (e₀ : EuclideanSpace ℝ (Fin q) ≃ₗᵢ[ℝ] L₀.toSubmodule) : Continuous (embedOrthGroup L₀ e₀) := by
  have h1 : ∀ Q, Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (embedOrthGroup L₀ e₀ Q).1 =
      (extendOrthIsom L₀ e₀ Q).toContinuousLinearMap := fun Q ↦ by
    ext x i
    simpa [MeasureTheory.orthToLinearIsometryEquiv_apply, Matrix.toEuclideanCLM_apply] using
      congrArg (fun T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) ↦
        (T x).ofLp i) (orthToLinearIsometryEquiv_embedOrthGroup L₀ e₀ Q)
  have hmem : ∀ Q, (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm
      (extendOrthIsom L₀ e₀ Q).toContinuousLinearMap ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    fun Q ↦ by rw [← h1 Q, StarAlgEquiv.symm_apply_apply]; exact (embedOrthGroup L₀ e₀ Q).2
  rw [show embedOrthGroup L₀ e₀ = fun Q ↦ ⟨(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm
      (extendOrthIsom L₀ e₀ Q).toContinuousLinearMap, hmem Q⟩ from funext fun Q ↦
    Subtype.ext (by dsimp only; rw [← h1 Q, StarAlgEquiv.symm_apply_apply])]
  refine continuous_induced_rng.2 (Matrix.continuous_toEuclideanCLM_symm.comp ?_)
  have hdec : ∀ Q : Matrix.orthogonalGroup (Fin q) ℝ,
      (extendOrthIsom L₀ e₀ Q).toContinuousLinearMap =
        (L₀.toSubmodule.subtypeL.comp e₀.toLinearIsometry.toContinuousLinearMap).comp
          ((MeasureTheory.orthToLinearIsometryEquiv Q).toContinuousLinearMap.comp
            (e₀.symm.toLinearIsometry.toContinuousLinearMap.comp
              L₀.toSubmodule.orthogonalProjectionOnto)) + L₀.toSubmoduleᗮ.starProjection :=
                fun Q ↦ by
    refine ContinuousLinearMap.ext fun x ↦ ?_; rw [extendOrthIsom]
    change L₀.toSubmodule.orthogonalDecomposition.symm (WithLp.toLp 2
      ((e₀.symm.trans ((MeasureTheory.orthToLinearIsometryEquiv Q).trans e₀))
        (L₀.toSubmodule.orthogonalDecomposition x).ofLp.1,
      (L₀.toSubmodule.orthogonalDecomposition x).ofLp.2)) = _
    rw [Submodule.orthogonalDecomposition_symm_apply, Submodule.orthogonalDecomposition_apply]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, add_apply, ContinuousLinearMap.comp_apply,
      Submodule.coe_subtypeL, Submodule.coe_subtype, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.trans_apply]
    change _ + (L₀.toSubmoduleᗮ.orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin n)) = _
    rw [Submodule.orthogonalProjectionOnto_apply_eq_projectionOnto]; rfl
  simp_rw [hdec]
  exact ((continuous_const.clm_comp (((MeasureTheory.continuous_orthToLinearIsometryEquiv q).comp
    continuous_id).clm_comp continuous_const))).add continuous_const

@[irreducible]
private noncomputable def orthActContainedIn {n q γ : ℕ} (L₀ : Grassmannian n q)
    (e₀ : EuclideanSpace ℝ (Fin q) ≃ₗᵢ[ℝ] L₀.toSubmodule)
    (Q : Matrix.orthogonalGroup (Fin q) ℝ) (E : AffineGrassmannian.ContainedIn L₀ γ) :
    AffineGrassmannian.ContainedIn L₀ γ :=
  ⟨AffineGrassmannian.orthAct (embedOrthGroup L₀ e₀ Q) E.1, by
    rw [AffineGrassmannian.coe_orthAct]; rintro _ ⟨x, hx, rfl⟩
    change MeasureTheory.orthToLinearIsometryEquiv (embedOrthGroup L₀ e₀ Q) x ∈ L₀.toSubmodule
    rw [orthToLinearIsometryEquiv_embedOrthGroup,
      show x = (e₀ (e₀.symm ⟨x, E.2 hx⟩) : EuclideanSpace ℝ (Fin n)) by rw [e₀.apply_symm_apply],
      extendOrthIsom_apply_mem]
    exact (e₀ _).2⟩

private lemma orthActContainedIn_coe {n q γ : ℕ} (L₀ : Grassmannian n q)
    (e₀ : EuclideanSpace ℝ (Fin q) ≃ₗᵢ[ℝ] L₀.toSubmodule)
    (Q : Matrix.orthogonalGroup (Fin q) ℝ) (E : AffineGrassmannian.ContainedIn L₀ γ) :
    (orthActContainedIn L₀ e₀ Q E).1 = AffineGrassmannian.orthAct (embedOrthGroup L₀ e₀ Q) E.1 := by
  rw [orthActContainedIn]

private lemma orthActContainedIn_embedContainedIn {n q γ : ℕ} (L₀ : Grassmannian n q)
    (e₀ : EuclideanSpace ℝ (Fin q) ≃ₗᵢ[ℝ] L₀.toSubmodule)
    (Q : Matrix.orthogonalGroup (Fin q) ℝ) (F : AffineGrassmannian q γ) :
    orthActContainedIn L₀ e₀ Q (AffineGrassmannian.embedContainedIn e₀ F) =
      AffineGrassmannian.embedContainedIn e₀ (AffineGrassmannian.orthAct Q F) := by
  apply Subtype.ext; apply SetLike.coe_injective
  rw [orthActContainedIn_coe, AffineGrassmannian.coe_orthAct,
    AffineGrassmannian.coe_embedContainedIn, AffineGrassmannian.coe_embedContainedIn,
    AffineGrassmannian.coe_orthAct, Set.image_image, Set.image_image]
  exact Set.image_congr fun x _ ↦ by
    rw [orthToLinearIsometryEquiv_embedOrthGroup, extendOrthIsom_apply_mem]

private lemma measurable_orthActContainedIn_inv {n q γ : ℕ} (L₀ : Grassmannian n q)
    (e₀ : EuclideanSpace ℝ (Fin q) ≃ₗᵢ[ℝ] L₀.toSubmodule) :
    Measurable fun p : Matrix.orthogonalGroup (Fin q) ℝ × AffineGrassmannian.ContainedIn L₀ γ ↦
      orthActContainedIn L₀ e₀ p.1⁻¹ p.2 := by
  refine Measurable.subtype_mk ?_
  rw [show (fun p : Matrix.orthogonalGroup (Fin q) ℝ × AffineGrassmannian.ContainedIn L₀ γ ↦
        (orthActContainedIn L₀ e₀ p.1⁻¹ p.2).1) = fun p ↦
        AffineGrassmannian.orthAct (embedOrthGroup L₀ e₀ p.1⁻¹) p.2.1 from
      funext fun p ↦ orthActContainedIn_coe L₀ e₀ p.1⁻¹ p.2]
  exact (AffineGrassmannian.measurable_orthAct n γ).comp
    ((((continuous_embedOrthGroup L₀ e₀).comp continuous_inv).comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).measurable

private lemma fixedSubspace_implies_general {n q γ : ℕ}
    (_hn : 2 ≤ n) (_hq1 : 1 ≤ q) (hqn : q < n) (hγq : γ < q)
    {H : AffineGrassmannian n (n - q + γ) → ℝ≥0∞} {H_I : ℝ → ℝ≥0∞} (hH_meas : Measurable H_I)
    (_hH_eq : ∀ E : AffineGrassmannian n (n - q + γ), H E = H_I (dist0 n (E : Set _)))
    (hFixed : ∀ (L₀ : Grassmannian n q) (f : AffineGrassmannian.ContainedIn L₀ γ → ℝ≥0∞),
      Measurable f →
        (∫⁻ E : AffineGrassmannian n (n - q + γ),
          f (interLinearContainedIn (by omega : γ ≤ q) hqn.le (by omega : n - q + γ ≤ n)
            (by omega : (n - q + γ) + q = n + γ) L₀ E) * H E
          ∂AffineGrassmannian.measure n (n - q + γ) (by omega)) =
        ENNReal.ofReal (fixedSubspaceConst n q γ) * ∫⁻ E : AffineGrassmannian.ContainedIn L₀ γ,
            f E * jhWeightENNReal n q H_I (dist0 n (E.1 : Set _))
            ∂AffineGrassmannian.containedInMeasure L₀ γ (by omega)) :
    ∀ f : AffineGrassmannian n γ → ℝ≥0∞, Measurable f →
      (∫⁻ L : Grassmannian n q, ∫⁻ E : AffineGrassmannian n (n - q + γ),
          f (AffineGrassmannian.interLinear (by omega : γ ≤ n) E L) * H E
          ∂AffineGrassmannian.measure n (n - q + γ) (by omega)
        ∂Grassmannian.probMeasure n q hqn.le) =
      ENNReal.ofReal (bpConst n q γ) * ∫⁻ E : AffineGrassmannian n γ, f E *
          ENNReal.ofReal (dist0 n (E : Set _) ^ (-((n - q : ℕ) : ℝ))) *
          jhWeightENNReal n q H_I (dist0 n (E : Set _))
        ∂AffineGrassmannian.measure n γ (by omega) := fun f hf ↦ by
  have hγn : γ ≤ n := by omega
  have hpn : n - q + γ ≤ n := by omega
  have hsum : (n - q + γ) + q = n + γ := by omega
  have hL_eq : ∀ L₀ : Grassmannian n q,
      (∫⁻ E : AffineGrassmannian n (n - q + γ), f (AffineGrassmannian.interLinear hγn E L₀) * H E
        ∂AffineGrassmannian.measure n (n - q + γ) hpn) =
      ENNReal.ofReal (fixedSubspaceConst n q γ) * ∫⁻ E : AffineGrassmannian.ContainedIn L₀ γ,
          f E.1 * jhWeightENNReal n q H_I (dist0 n (E.1 : Set _))
          ∂AffineGrassmannian.containedInMeasure L₀ γ hγq.le := fun L₀ ↦ by
    rw [lintegral_congr_ae ((ae_transverse_measure_fixed hpn hqn.le (by omega) L₀).mono fun E hE ↦
      by rw [← coe_interLinearContainedIn_of_sup_eq_top hγq.le hqn.le hpn hsum L₀ hE])]
    exact hFixed L₀ (fun E ↦ f E.1) (hf.comp measurable_subtype_coe)
  simp_rw [hL_eq]
  let g_pol : AffineGrassmannian n γ → ℝ≥0∞ := fun E ↦ f E *
    ENNReal.ofReal (dist0 n (E : Set _) ^ (-((n - q : ℕ) : ℝ))) *
    jhWeightENNReal n q H_I (dist0 n (E : Set _))
  have hg_pol : Measurable g_pol :=
    (hf.mul (((AffineGrassmannian.continuous_infDist_zero n γ).measurable.pow_const
      (-((n - q : ℕ) : ℝ))).ennreal_ofReal)).mul ((measurable_jhWeightENNReal n q hH_meas).comp
        (AffineGrassmannian.continuous_infDist_zero n γ).measurable)
  have heq_out : (fun L₀ : Grassmannian n q ↦ ∫⁻ E : AffineGrassmannian.ContainedIn L₀ γ,
      f E.1 * jhWeightENNReal n q H_I (dist0 n (E.1 : Set _))
      ∂AffineGrassmannian.containedInMeasure L₀ γ hγq.le) = fun L₀ ↦ ∫⁻ E,
        ENNReal.ofReal (dist0 n (E.1 : Set _) ^ (n - q)) * g_pol E.1
        ∂AffineGrassmannian.containedInMeasure L₀ γ hγq.le :=
    funext fun L₀ ↦ (lintegral_containedIn_polar_cancel hqn hγq L₀).symm
  rw [lintegral_const_mul _ (by
      rw [heq_out]; exact AffineGrassmannian.measurable_lintegral_containedIn_infDist_mul
        hγq.le hqn.le hg_pol), heq_out,
    ← bpConst_mul_sphereArea_ratio_eq_fixedSubspaceConst hqn hγq,
    ENNReal.ofReal_mul (bpConst_pos hqn hγq).le, mul_assoc,
    ← AffineGrassmannian.lintegral_polar_blaschke_petkantschin hγq hqn.le hg_pol]

private lemma lintegral_eq_lintegral_orthAvg {q : ℕ} {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SFinite μ] {g w : α → ℝ≥0∞}
    {φ : Matrix.orthogonalGroup (Fin q) ℝ → α → ℝ≥0∞}
    (hφ : Measurable (Function.uncurry φ)) (hw : Measurable w)
    (hg : ∀ Q, ∫⁻ x, g x * w x ∂μ = ∫⁻ x, φ Q x * w x ∂μ) :
    ∫⁻ x, g x * w x ∂μ =
      ∫⁻ x, (∫⁻ Q, φ Q x ∂MeasureTheory.orthogonalHaarProbMeasure q) * w x ∂μ := by
  have hc : ∫⁻ x, g x * w x ∂μ = ∫⁻ _ : Matrix.orthogonalGroup (Fin q) ℝ, ∫⁻ x, g x * w x ∂μ
      ∂MeasureTheory.orthogonalHaarProbMeasure q := by simp
  have hm : Measurable (Function.uncurry fun Q x ↦ φ Q x * w x) := hφ.mul (hw.comp measurable_snd)
  rw [hc, lintegral_congr hg, lintegral_lintegral_swap hm.aemeasurable]
  exact lintegral_congr fun x ↦
    lintegral_mul_const (w x) (hφ.comp (measurable_id.prodMk measurable_const))

private lemma general_implies_fixedSubspace {n q γ : ℕ}
    (hn : 2 ≤ n) (hq1 : 1 ≤ q) (hqn : q < n) (hγq : γ < q)
    {H : AffineGrassmannian n (n - q + γ) → ℝ≥0∞} {H_I : ℝ → ℝ≥0∞}
    (hH_meas : Measurable H_I) (hH_eq : ∀ E, H E = H_I (dist0 n (E : Set _)))
    (hGen : ∀ f : AffineGrassmannian n γ → ℝ≥0∞, Measurable f →
      (∫⁻ L : Grassmannian n q, ∫⁻ E : AffineGrassmannian n (n - q + γ),
          f (AffineGrassmannian.interLinear (by omega : γ ≤ n) E L) * H E
          ∂AffineGrassmannian.measure n (n - q + γ) (by omega)
        ∂Grassmannian.probMeasure n q hqn.le) =
      ENNReal.ofReal (bpConst n q γ) * ∫⁻ E : AffineGrassmannian n γ, f E *
          ENNReal.ofReal (dist0 n (E : Set _) ^ (-((n - q : ℕ) : ℝ))) *
          jhWeightENNReal n q H_I (dist0 n (E : Set _))
        ∂AffineGrassmannian.measure n γ (by omega)) :
    ∀ (L₀ : Grassmannian n q) (f : AffineGrassmannian.ContainedIn L₀ γ → ℝ≥0∞), Measurable f →
      (∫⁻ E : AffineGrassmannian n (n - q + γ),
        f (interLinearContainedIn (by omega : γ ≤ q) hqn.le (by omega : n - q + γ ≤ n)
          (by omega : (n - q + γ) + q = n + γ) L₀ E) * H E
        ∂AffineGrassmannian.measure n (n - q + γ) (by omega)) =
      ENNReal.ofReal (fixedSubspaceConst n q γ) * ∫⁻ E : AffineGrassmannian.ContainedIn L₀ γ,
          f E * jhWeightENNReal n q H_I (dist0 n (E.1 : Set _))
          ∂AffineGrassmannian.containedInMeasure L₀ γ (by omega) := fun L₀ f hf ↦ by
  have hγn : γ ≤ n := by omega
  have hpn : n - q + γ ≤ n := by omega
  have hsum : (n - q + γ) + q = n + γ := by omega
  let e₀ := stdIsoL L₀; let φ := interLinearContainedIn hγq.le hqn.le hpn hsum L₀
  have hm_φ : Measurable φ := measurable_interLinearContainedIn hγq.le hqn.le hpn hsum L₀
  have hH_m : Measurable H := by
    rw [show H = fun E : AffineGrassmannian n (n - q + γ) ↦ H_I (dist0 n (E : Set _)) from
      funext hH_eq]
    exact hH_meas.comp (AffineGrassmannian.continuous_infDist_zero n (n - q + γ)).measurable
  have hm_pair : Measurable fun p : Matrix.orthogonalGroup (Fin q) ℝ ×
      AffineGrassmannian.ContainedIn L₀ γ ↦ f (orthActContainedIn L₀ e₀ p.1⁻¹ p.2) :=
    hf.comp (measurable_orthActContainedIn_inv L₀ e₀)
  let f_orth : AffineGrassmannian.ContainedIn L₀ γ → ℝ≥0∞ := fun E ↦
    ∫⁻ Q : Matrix.orthogonalGroup (Fin q) ℝ, f (orthActContainedIn L₀ e₀ Q⁻¹ E)
      ∂MeasureTheory.orthogonalHaarProbMeasure q
  let g_q : AffineGrassmannian q γ → ℝ≥0∞ := fun F ↦
    ∫⁻ R : Matrix.orthogonalGroup (Fin q) ℝ,
      f (orthActContainedIn L₀ e₀ R⁻¹ (AffineGrassmannian.embedContainedIn e₀ F))
      ∂MeasureTheory.orthogonalHaarProbMeasure q
  have hg_q_m : Measurable g_q := hm_pair.lintegral_prod_left'.comp
    (AffineGrassmannian.embedContainedIn e₀).continuous.measurable
  have hg_q_inv : ∀ (Q : Matrix.orthogonalGroup (Fin q) ℝ) (F : AffineGrassmannian q γ),
      g_q (AffineGrassmannian.orthAct Q F) = g_q F := fun Q F ↦ by
    dsimp only [g_q]; rw [← orthActContainedIn_embedContainedIn L₀ e₀ Q F]
    have hrew : (fun R : Matrix.orthogonalGroup (Fin q) ℝ ↦ f (orthActContainedIn L₀ e₀ R⁻¹
          (orthActContainedIn L₀ e₀ Q (AffineGrassmannian.embedContainedIn e₀ F)))) =
        fun R ↦ f (orthActContainedIn L₀ e₀ (Q⁻¹ * R)⁻¹
          (AffineGrassmannian.embedContainedIn e₀ F)) := funext fun R ↦ by
      congr 1; apply Subtype.ext; rw [orthActContainedIn_coe, orthActContainedIn_coe,
        orthActContainedIn_coe, ← AffineGrassmannian.orthAct_mul, ← embedOrthGroup_mul,
        mul_inv_rev, inv_inv]
    rw [hrew]
    exact lintegral_mul_left_eq_self (μ := MeasureTheory.orthogonalHaarProbMeasure q)
      (fun R ↦ f (orthActContainedIn L₀ e₀ R⁻¹ (AffineGrassmannian.embedContainedIn e₀ F))) Q⁻¹
  obtain ⟨f_I, hf_I_m, hf_I_eq⟩ : ∃ f_I : ℝ → ℝ≥0∞, Measurable f_I ∧
      ∀ F : AffineGrassmannian q γ, g_q F =
        f_I (Metric.infDist (0 : EuclideanSpace ℝ (Fin q)) (F : Set _)) := by
    by_cases hq2 : 2 ≤ q
    · refine exists_measurable_radialProfile hq2 hγq hg_q_m ?_
      rw [isRotationInvariant_iff]; intro g_so F
      rw [AffineGrassmannian.rotAct_def]; exact hg_q_inv _ F
    · have hq_eq : q = 1 := by omega
      have hγ_eq : γ = 0 := by omega
      subst hq_eq; subst hγ_eq; let _ := Grassmannian.subsingleton_zero 1
      let u₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
      refine ⟨fun r ↦ g_q (AffineGrassmannian.mkOfPoint (Grassmannian.stdCoord 1 0 (by omega))
          (|r| • u₀)),
        hg_q_m.comp ((AffineGrassmannian.continuous_mkOfPoint 1 0).measurable.comp
          (measurable_const.prodMk (continuous_abs.measurable.smul_const u₀))), fun F ↦ ?_⟩
      have hF_mk : F = AffineGrassmannian.mkOfPoint (Grassmannian.stdCoord 1 0 (by omega))
          F.orthBasepoint := by
        rw [← Subsingleton.elim F.directionGrassmannian (Grassmannian.stdCoord 1 0 (by omega)),
          AffineGrassmannian.mkOfPoint_directionGrassmannian_orthBasepoint]
      let t : ℝ := F.orthBasepoint 0
      have hbase : F.orthBasepoint = t • u₀ := by ext i; rw [Fin.eq_zero i]; simp [t, u₀]
      rw [AffineGrassmannian.infDist_zero_eq_norm_orthBasepoint, hbase, norm_smul,
        show ‖u₀‖ = 1 by simp [u₀], mul_one, Real.norm_eq_abs]; dsimp only
      by_cases ht : 0 ≤ t
      · rw [abs_abs, abs_of_nonneg ht, ← hbase, ← hF_mk]
      · let Q_neg : Matrix.orthogonalGroup (Fin 1) ℝ :=
          ⟨(-1 : Matrix (Fin 1) (Fin 1) ℝ), by rw [Matrix.mem_orthogonalGroup_iff]; simp⟩
        have hQ : AffineGrassmannian.orthAct Q_neg F =
            AffineGrassmannian.mkOfPoint (Grassmannian.stdCoord 1 0 (by omega)) (|t| • u₀) := by
          conv_lhs => rw [hF_mk, hbase]
          rw [AffineGrassmannian.orthAct_mkOfPoint, Subsingleton.elim (Grassmannian.orthAct _ _) _]
          congr 1; ext i; rw [Fin.eq_zero i]
          simp [MeasureTheory.orthToLinearIsometryEquiv_apply, Q_neg, u₀, abs_of_neg (not_le.mp ht)]
        rw [abs_abs, ← hQ, hg_q_inv]
  have hf_orth_rad : ∀ E : AffineGrassmannian.ContainedIn L₀ γ,
      f_orth E = f_I (dist0 n (E.1 : Set _)) := fun E ↦ by
    have h0 := hf_I_eq ((AffineGrassmannian.embedContainedIn e₀).symm E)
    dsimp only [g_q] at h0; rw [(AffineGrassmannian.embedContainedIn e₀).apply_symm_apply E] at h0
    dsimp only [dist0]
    rw [← (AffineGrassmannian.embedContainedIn e₀).apply_symm_apply E,
      AffineGrassmannian.infDist_zero_embedContainedIn,
      (AffineGrassmannian.embedContainedIn e₀).apply_symm_apply E]
    exact h0
  have hL_inv : ∀ Q : Matrix.orthogonalGroup (Fin q) ℝ,
      Grassmannian.orthAct (embedOrthGroup L₀ e₀ Q) L₀ = L₀ := fun Q ↦ by
    apply Grassmannian.ext; rw [Grassmannian.toSubmodule_orthAct]
    refine Submodule.eq_of_le_of_finrank_eq ?_ (LinearEquiv.finrank_map_eq
      (MeasureTheory.orthToLinearIsometryEquiv (embedOrthGroup L₀ e₀ Q)).toLinearEquiv _)
    rintro _ ⟨v, hv, rfl⟩
    change MeasureTheory.orthToLinearIsometryEquiv (embedOrthGroup L₀ e₀ Q) v ∈ L₀.toSubmodule
    rw [orthToLinearIsometryEquiv_embedOrthGroup,
      show v = (e₀ (e₀.symm ⟨v, hv⟩) : EuclideanSpace ℝ (Fin n)) by rw [e₀.apply_symm_apply],
      extendOrthIsom_apply_mem]
    exact (e₀ _).2
  have hlhs_avg := lintegral_eq_lintegral_orthAvg
    (μ := AffineGrassmannian.measure n (n - q + γ) hpn) (g := fun E ↦ f (φ E))
    (φ := fun Q E ↦ f (orthActContainedIn L₀ e₀ Q⁻¹ (φ E)))
    (hm_pair.comp (measurable_fst.prodMk (hm_φ.comp measurable_snd))) hH_m fun Q ↦ by
      let Q_n := embedOrthGroup L₀ e₀ Q⁻¹
      have hmp := AffineGrassmannian.measurePreserving_orthAct hpn Q_n
      conv_lhs => rw [← hmp.map_eq, lintegral_map (f := fun E ↦ f (φ E) * H E)
        ((hf.comp hm_φ).mul hH_m) hmp.measurable]
      refine lintegral_congr_ae ((ae_transverse_measure_fixed hpn hqn.le (by omega) L₀).mono
        fun E hE ↦ ?_)
      have hE_Q : (AffineGrassmannian.orthAct Q_n E).toAffineSubspace.direction ⊔ L₀.toSubmodule =
          ⊤ := by
        rw [← AffineGrassmannian.toSubmodule_directionGrassmannian,
          AffineGrassmannian.directionGrassmannian_orthAct, ← congrArg Grassmannian.toSubmodule
            (hL_inv Q⁻¹), Grassmannian.toSubmodule_orthAct, Grassmannian.toSubmodule_orthAct,
          ← Submodule.map_sup, show E.directionGrassmannian.toSubmodule ⊔ L₀.toSubmodule = ⊤ by
            simpa [AffineGrassmannian.toSubmodule_directionGrassmannian] using hE,
          Submodule.map_top, LinearEquiv.range]
      have hcomm : φ (AffineGrassmannian.orthAct Q_n E) = orthActContainedIn L₀ e₀ Q⁻¹ (φ E) := by
        apply Subtype.ext; dsimp only [φ]
        rw [coe_interLinearContainedIn_of_sup_eq_top hγq.le hqn.le hpn hsum L₀ hE_Q,
          orthActContainedIn_coe, coe_interLinearContainedIn_of_sup_eq_top hγq.le hqn.le hpn hsum
            L₀ hE]
        have h_act := AffineGrassmannian.orthAct_interLinear_of_sup_eq_top hγn hsum Q_n hE
        rw [hL_inv Q⁻¹] at h_act; exact h_act.symm
      dsimp only
      rw [hcomm, hH_eq (AffineGrassmannian.orthAct Q_n E), hH_eq E]; dsimp only [dist0]
      rw [AffineGrassmannian.infDist_zero_orthAct]
  let w_r : AffineGrassmannian.ContainedIn L₀ γ → ℝ≥0∞ :=
    fun E ↦ jhWeightENNReal n q H_I (dist0 n (E.1 : Set _))
  have hm_w : Measurable w_r := (measurable_jhWeightENNReal n q hH_meas).comp
    ((AffineGrassmannian.continuous_infDist_zero n γ).measurable.comp measurable_subtype_coe)
  have hrhs_avg := lintegral_eq_lintegral_orthAvg
    (μ := AffineGrassmannian.containedInMeasure L₀ γ hγq.le) (g := f)
    (φ := fun Q E ↦ f (orthActContainedIn L₀ e₀ Q⁻¹ E)) hm_pair hm_w fun Q ↦ by
      have hm_Q : Measurable (orthActContainedIn (γ := γ) L₀ e₀ Q⁻¹) :=
        (measurable_orthActContainedIn_inv L₀ e₀).comp (measurable_const.prodMk measurable_id)
      have hmp : MeasurePreserving (orthActContainedIn (γ := γ) L₀ e₀ Q⁻¹)
          (AffineGrassmannian.containedInMeasure L₀ γ hγq.le)
          (AffineGrassmannian.containedInMeasure L₀ γ hγq.le) := ⟨hm_Q, by
        have hm_orthQ : Measurable (fun F : AffineGrassmannian q γ ↦
            AffineGrassmannian.orthAct Q⁻¹ F) :=
          (AffineGrassmannian.continuous_orthAct q γ).measurable.comp
            (measurable_const.prodMk measurable_id)
        rw [AffineGrassmannian.containedInMeasure_eq_map_embedContainedIn e₀ hγq.le,
          Measure.map_map hm_Q (AffineGrassmannian.embedContainedIn e₀).continuous.measurable,
          show orthActContainedIn (γ := γ) L₀ e₀ Q⁻¹ ∘ AffineGrassmannian.embedContainedIn e₀ =
            AffineGrassmannian.embedContainedIn e₀ ∘ (fun F ↦ AffineGrassmannian.orthAct Q⁻¹ F)
            from funext (orthActContainedIn_embedContainedIn L₀ e₀ Q⁻¹),
          ← Measure.map_map (AffineGrassmannian.embedContainedIn e₀).continuous.measurable hm_orthQ,
          (AffineGrassmannian.measurePreserving_orthAct hγq.le Q⁻¹).map_eq]⟩
      conv_lhs =>
        rw [← hmp.map_eq, lintegral_map (f := fun E ↦ f E * w_r E) (hf.mul hm_w) hmp.measurable]
      exact lintegral_congr fun E ↦ congrArg (f _ * ·) (by
        dsimp only [w_r, dist0]; rw [orthActContainedIn_coe,
          AffineGrassmannian.infDist_zero_orthAct])
  let f_tilde : AffineGrassmannian n γ → ℝ≥0∞ := fun E ↦ f_I (dist0 n (E : Set _))
  have hf_tilde_m : Measurable f_tilde :=
    hf_I_m.comp (AffineGrassmannian.continuous_infDist_zero n γ).measurable
  let g_pol : AffineGrassmannian n γ → ℝ≥0∞ := fun E ↦ f_tilde E *
    ENNReal.ofReal (dist0 n (E : Set _) ^ (-((n - q : ℕ) : ℝ))) *
    jhWeightENNReal n q H_I (dist0 n (E : Set _))
  have hg_pol : Measurable g_pol :=
    (hf_tilde_m.mul (((AffineGrassmannian.continuous_infDist_zero n γ).measurable.pow_const
      (-((n - q : ℕ) : ℝ))).ennreal_ofReal)).mul
      ((measurable_jhWeightENNReal n q hH_meas).comp
        (AffineGrassmannian.continuous_infDist_zero n γ).measurable)
  have hrot : (∫⁻ L : Grassmannian n q, ∫⁻ E : AffineGrassmannian n (n - q + γ),
        f_tilde (AffineGrassmannian.interLinear hγn E L) * H E
        ∂AffineGrassmannian.measure n (n - q + γ) hpn ∂Grassmannian.probMeasure n q hqn.le) =
      ∫⁻ E : AffineGrassmannian n (n - q + γ), f_orth (φ E) * H E
        ∂AffineGrassmannian.measure n (n - q + γ) hpn := by
    have hm_L : Measurable fun L : Grassmannian n q ↦ ∫⁻ E : AffineGrassmannian n (n - q + γ),
        f_tilde (AffineGrassmannian.interLinear hγn E L) * H E
        ∂AffineGrassmannian.measure n (n - q + γ) hpn :=
      ((hf_tilde_m.comp ((AffineGrassmannian.measurable_interLinear hγn hsum).comp
        measurable_swap)).mul (hH_m.comp measurable_snd)).lintegral_prod_right'
    have h_each_g : ∀ g : Matrix.specialOrthogonalGroup (Fin n) ℝ,
        (∫⁻ E : AffineGrassmannian n (n - q + γ),
          f_tilde (AffineGrassmannian.interLinear hγn E (Grassmannian.rotAct g L₀)) * H E
          ∂AffineGrassmannian.measure n (n - q + γ) hpn) =
        ∫⁻ E : AffineGrassmannian n (n - q + γ), f_orth (φ E) * H E
          ∂AffineGrassmannian.measure n (n - q + γ) hpn := fun g ↦ by
      have hmp := AffineGrassmannian.measurePreserving_rotAct hpn g
      have hm_g : Measurable fun E : AffineGrassmannian n (n - q + γ) ↦
          f_tilde (AffineGrassmannian.interLinear hγn E (Grassmannian.rotAct g L₀)) * H E :=
        (hf_tilde_m.comp ((AffineGrassmannian.measurable_interLinear hγn hsum).comp
          (measurable_id.prodMk measurable_const))).mul hH_m
      conv_lhs => rw [← hmp.map_eq, lintegral_map hm_g hmp.measurable]
      refine lintegral_congr_ae ((ae_transverse_measure_fixed hpn hqn.le (by omega) L₀).mono
        fun E hE ↦ ?_)
      dsimp only
      rw [← AffineGrassmannian.rotAct_interLinear_of_sup_eq_top hγn hsum g hE, hH_eq _, hH_eq E]
      dsimp only [f_tilde, dist0]
      rw [AffineGrassmannian.infDist_zero_rotAct, AffineGrassmannian.infDist_zero_rotAct,
        ← coe_interLinearContainedIn_of_sup_eq_top hγq.le hqn.le hpn hsum L₀ hE, ← hf_orth_rad]
    have hmap_L : (∫⁻ L : Grassmannian n q, ∫⁻ E : AffineGrassmannian n (n - q + γ),
          f_tilde (AffineGrassmannian.interLinear hγn E L) * H E
          ∂AffineGrassmannian.measure n (n - q + γ) hpn ∂Grassmannian.probMeasure n q hqn.le) =
        ∫⁻ g : Matrix.specialOrthogonalGroup (Fin n) ℝ,
          ∫⁻ E : AffineGrassmannian n (n - q + γ),
            f_tilde (AffineGrassmannian.interLinear hγn E (Grassmannian.rotAct g L₀)) * H E
            ∂AffineGrassmannian.measure n (n - q + γ) hpn
          ∂MeasureTheory.specialOrthogonalHaarProbMeasure n := by
      rw [Grassmannian.probMeasure_eq_map_specialOrthogonalHaarProbMeasure hn hqn.le L₀]
      exact lintegral_map hm_L ((Grassmannian.continuous_rotAct n q).measurable.comp
        (measurable_id.prodMk measurable_const))
    rw [hmap_L]; simp_rw [h_each_g, lintegral_const, measure_univ, mul_one]
  have hinner_pol : (fun L : Grassmannian n q ↦ ∫⁻ E : AffineGrassmannian.ContainedIn L γ,
      ENNReal.ofReal (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E.1 : Set _) ^ (n - q)) *
        g_pol E.1 ∂AffineGrassmannian.containedInMeasure L γ hγq.le) =
      fun _ ↦ ∫⁻ E : AffineGrassmannian.ContainedIn L₀ γ, f_orth E * w_r E
        ∂AffineGrassmannian.containedInMeasure L₀ γ hγq.le := funext fun L ↦ by
    rw [lintegral_containedIn_polar_cancel (φ := f_tilde) hqn hγq L]
    let ψ : ℝ → ℝ≥0∞ := fun r ↦ f_I r * jhWeightENNReal n q H_I r
    have hψ : Measurable ψ := hf_I_m.mul (measurable_jhWeightENNReal n q hH_meas)
    have hmap : ∀ L' : Grassmannian n q, (∫⁻ E : AffineGrassmannian.ContainedIn L' γ,
          ψ (dist0 n (E.1 : Set _)) ∂AffineGrassmannian.containedInMeasure L' γ hγq.le) =
        ∫⁻ F : AffineGrassmannian q γ, ψ (Metric.infDist (0 : EuclideanSpace ℝ (Fin q)) (F : Set _))
          ∂AffineGrassmannian.measure q γ hγq.le := fun L' ↦ by
      have hmψ : Measurable fun E : AffineGrassmannian.ContainedIn L' γ ↦
          ψ (dist0 n (E.1 : Set _)) := hψ.comp
        ((AffineGrassmannian.continuous_infDist_zero n γ).measurable.comp measurable_subtype_coe)
      rw [AffineGrassmannian.containedInMeasure_eq_map_embedContainedIn (stdIsoL L') hγq.le,
        lintegral_map hmψ (AffineGrassmannian.embedContainedIn (stdIsoL L')).continuous.measurable]
      exact lintegral_congr fun F ↦ by
        dsimp only [dist0]; rw [AffineGrassmannian.infDist_zero_embedContainedIn]
    change (∫⁻ E : AffineGrassmannian.ContainedIn L γ, ψ (dist0 n (E.1 : Set _))
        ∂AffineGrassmannian.containedInMeasure L γ hγq.le) = _
    rw [hmap L, ← hmap L₀]; exact lintegral_congr fun E ↦ by simp [ψ, w_r, hf_orth_rad]
  rw [hlhs_avg, hrhs_avg, ← hrot, hGen f_tilde hf_tilde_m,
    AffineGrassmannian.lintegral_polar_blaschke_petkantschin hγq hqn.le hg_pol, hinner_pol,
    lintegral_const, measure_univ, mul_one, ← mul_assoc,
      ← ENNReal.ofReal_mul (bpConst_pos hqn hγq).le,
    bpConst_mul_sphereArea_ratio_eq_fixedSubspaceConst hqn hγq]

/-- **Theorem 4.5 (`\label{ThmGeneral1}`, `\eqref{eq:new}`, `EmilMarkusChristoph.tex:509–522`) —
`ℝ≥0∞` Formulation**. -/
theorem theorem_general_fixedSubspace_lintegral {n q γ : ℕ}
    (hn : 2 ≤ n) (hq1 : 1 ≤ q) (hqn : q < n) (hγq : γ < q) (L₀ : Grassmannian n q)
    {H : AffineGrassmannian n (n - q + γ) → ℝ≥0∞} {H_I : ℝ → ℝ≥0∞} (hH_meas : Measurable H_I)
    (hH_eq : ∀ E : AffineGrassmannian n (n - q + γ),
      H E = H_I (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _)))
    {f : AffineGrassmannian.ContainedIn L₀ γ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ E : AffineGrassmannian n (n - q + γ),
      f (interLinearContainedIn (by omega : γ ≤ q) hqn.le (by omega : n - q + γ ≤ n)
        (by omega : (n - q + γ) + q = n + γ) L₀ E) * H E
      ∂AffineGrassmannian.measure n (n - q + γ) (by omega)) =
    ENNReal.ofReal (fixedSubspaceConst n q γ) * ∫⁻ E : AffineGrassmannian.ContainedIn L₀ γ,
        f E * jhWeightENNReal n q H_I
          (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E.1 : Set _))
        ∂AffineGrassmannian.containedInMeasure L₀ γ (by omega) :=
  general_implies_fixedSubspace hn hq1 hqn hγq hH_meas hH_eq
    (fun _ hfm ↦ theorem_general_lintegral hn hq1 hqn hγq hH_meas hH_eq hfm) L₀ f hf

/-- **Section 7.3 Equivalence (`EmilMarkusChristoph.tex:1337–1380`)**. -/
theorem theorem_general_iff_fixedSubspace {n q γ : ℕ}
    (hn : 2 ≤ n) (hq1 : 1 ≤ q) (hqn : q < n) (hγq : γ < q)
    {H : AffineGrassmannian n (n - q + γ) → ℝ≥0∞} {H_I : ℝ → ℝ≥0∞} (hH_meas : Measurable H_I)
    (hH_eq : ∀ E : AffineGrassmannian n (n - q + γ),
      H E = H_I (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _))) :
    (∀ f : AffineGrassmannian n γ → ℝ≥0∞, Measurable f →
      (∫⁻ L : Grassmannian n q, ∫⁻ E : AffineGrassmannian n (n - q + γ),
          f (AffineGrassmannian.interLinear (by omega : γ ≤ n) E L) * H E
          ∂AffineGrassmannian.measure n (n - q + γ) (by omega)
        ∂Grassmannian.probMeasure n q hqn.le) =
      ENNReal.ofReal (bpConst n q γ) * ∫⁻ E : AffineGrassmannian n γ, f E *
          ENNReal.ofReal (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _) ^
            (-((n - q : ℕ) : ℝ))) *
          jhWeightENNReal n q H_I (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _))
        ∂AffineGrassmannian.measure n γ (by omega)) ↔
    (∀ (L₀ : Grassmannian n q) (f : AffineGrassmannian.ContainedIn L₀ γ → ℝ≥0∞),
      Measurable f →
        (∫⁻ E : AffineGrassmannian n (n - q + γ),
          f (interLinearContainedIn (by omega : γ ≤ q) hqn.le (by omega : n - q + γ ≤ n)
            (by omega : (n - q + γ) + q = n + γ) L₀ E) * H E
          ∂AffineGrassmannian.measure n (n - q + γ) (by omega)) =
        ENNReal.ofReal (fixedSubspaceConst n q γ) * ∫⁻ E : AffineGrassmannian.ContainedIn L₀ γ,
            f E * jhWeightENNReal n q H_I
              (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E.1 : Set _))
            ∂AffineGrassmannian.containedInMeasure L₀ γ (by omega)) :=
  ⟨general_implies_fixedSubspace hn hq1 hqn hγq hH_meas hH_eq,
   fixedSubspace_implies_general hn hq1 hqn hγq hH_meas hH_eq⟩

private lemma jhWeightENNReal_ofReal_eq_local {n q : ℕ} {H_I : ℝ → ℝ} (hH_I : Measurable H_I)
    (hH_nn : ∀ r, 0 ≤ H_I r) {r : ℝ}
    (hlt : jhWeightENNReal n q (fun x ↦ ENNReal.ofReal (H_I x)) r < ⊤) :
    IntegrableOn
      (fun z : ℝ ↦ H_I (r * z) * z ^ q * (1 - z ^ 2) ^ (((n - q : ℕ) : ℝ) / 2 - 1))
      (Set.Ioo 0 1) ∧
    jhWeightENNReal n q (fun x ↦ ENNReal.ofReal (H_I x)) r =
      ENNReal.ofReal (jhWeight n q H_I r) := by
  let φ : ℝ → ℝ := fun z ↦ H_I (r * z) * z ^ q * (1 - z ^ 2) ^ (((n - q : ℕ) : ℝ) / 2 - 1)
  have hφ_nn : ∀ z ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ φ z := fun z hz ↦
    mul_nonneg (mul_nonneg (hH_nn _) (pow_nonneg hz.1.le q))
      (Real.rpow_nonneg (sub_nonneg.mpr (by nlinarith [hz.1, hz.2])) _)
  have hφ_en : ∀ z ∈ Set.Ioo (0 : ℝ) 1, (‖φ z‖ₑ : ℝ≥0∞) = ENNReal.ofReal (H_I (r * z)) *
      ENNReal.ofReal (z ^ q * (1 - z ^ 2) ^ (((n - q : ℕ) : ℝ) / 2 - 1)) := fun z hz ↦ by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hφ_nn z hz)]
    dsimp only [φ]; rw [mul_assoc, ENNReal.ofReal_mul (hH_nn _)]
  have hint : IntegrableOn φ (Set.Ioo 0 1) :=
    ⟨(((hH_I.comp (measurable_const.mul measurable_id)).mul (measurable_id.pow_const q)).mul
      ((measurable_const.sub (measurable_id.pow_const 2)).pow_const _)).aestronglyMeasurable,
      by rw [HasFiniteIntegral, setLIntegral_congr_fun measurableSet_Ioo hφ_en]
         rwa [jhWeightENNReal_apply] at hlt⟩
  refine ⟨hint, ?_⟩
  rw [jhWeightENNReal_apply, jhWeight_apply, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Ioo hφ_nn)]
  exact setLIntegral_congr_fun measurableSet_Ioo fun z _ ↦ by
    dsimp only [φ]; rw [mul_assoc, ENNReal.ofReal_mul (hH_nn _)]

private lemma measurable_jhWeight_local (n q : ℕ) {H_I : ℝ → ℝ} (hH_I : Measurable H_I) :
    Measurable (jhWeight n q H_I) := by
  have heq : jhWeight n q H_I = fun r : ℝ ↦ ∫ z : ℝ,
      H_I (r * z) * z ^ q * (1 - z ^ 2) ^ (((n - q : ℕ) : ℝ) / 2 - 1)
      ∂(volume.restrict (Set.Ioc 0 1)) :=
    funext fun r ↦ by rw [jhWeight_apply, intervalIntegral.integral_of_le zero_le_one]
  have : Fact (volume (Set.Ioc (0 : ℝ) 1) < ⊤) := ⟨by rw [Real.volume_Ioc]; norm_num⟩
  rw [heq]
  exact (((hH_I.comp (measurable_fst.mul measurable_snd)).mul (measurable_snd.pow_const q)).mul
    ((measurable_const.sub (measurable_snd.pow_const 2)).pow_const
      _)).stronglyMeasurable.integral_prod_right'.measurable

private lemma theorem_general_fixedSubspace_of_H_nonneg {n q γ : ℕ}
    (hn : 2 ≤ n) (hq1 : 1 ≤ q) (hqn : q < n) (hγq : γ < q) (L₀ : Grassmannian n q)
    {H_I : ℝ → ℝ} (hH_meas : Measurable H_I) (hH_nn : ∀ r, 0 ≤ H_I r)
    {f : AffineGrassmannian.ContainedIn L₀ γ → ℝ} (hf : Measurable f)
    (h_int : Integrable (fun E : AffineGrassmannian n (n - q + γ) ↦
        f (interLinearContainedIn (by omega : γ ≤ q) hqn.le (by omega : n - q + γ ≤ n)
          (by omega : (n - q + γ) + q = n + γ) L₀ E) * H_I (dist0 n (E : Set _)))
      (AffineGrassmannian.measure n (n - q + γ) (by omega))) :
    Integrable (fun E : AffineGrassmannian.ContainedIn L₀ γ ↦
        f E * jhWeight n q H_I (dist0 n (E.1 : Set _)))
      (AffineGrassmannian.containedInMeasure L₀ γ (by omega)) ∧
    (∫ E : AffineGrassmannian n (n - q + γ),
      f (interLinearContainedIn (by omega : γ ≤ q) hqn.le (by omega : n - q + γ ≤ n)
        (by omega : (n - q + γ) + q = n + γ) L₀ E) * H_I (dist0 n (E : Set _))
      ∂AffineGrassmannian.measure n (n - q + γ) (by omega)) =
    fixedSubspaceConst n q γ * ∫ E : AffineGrassmannian.ContainedIn L₀ γ,
        f E * jhWeight n q H_I (dist0 n (E.1 : Set _))
        ∂AffineGrassmannian.containedInMeasure L₀ γ (by omega) := by
  have hγq' : γ ≤ q := hγq.le
  have hpn : n - q + γ ≤ n := by omega
  have hsum : (n - q + γ) + q = n + γ := by omega
  let μp := AffineGrassmannian.measure n (n - q + γ) hpn
  let μL := AffineGrassmannian.containedInMeasure L₀ γ hγq'
  let φ := interLinearContainedIn hγq' hqn.le hpn hsum L₀
  have hnonneg : ∀ (g : AffineGrassmannian.ContainedIn L₀ γ → ℝ),
      Measurable g → (∀ E, 0 ≤ g E) →
      Integrable (fun E ↦ g (φ E) * H_I (dist0 n (E : Set _))) μp →
      Integrable (fun E ↦ g E * jhWeight n q H_I (dist0 n (E.1 : Set _))) μL ∧
      (∫ E, g (φ E) * H_I (dist0 n (E : Set _)) ∂μp) =
        fixedSubspaceConst n q γ * ∫ E, g E * jhWeight n q H_I (dist0 n (E.1 : Set _)) ∂μL := by
    intro g hg hg_nn hg_int
    let HI_e : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (H_I r)
    let H_e : AffineGrassmannian n (n - q + γ) → ℝ≥0∞ := fun E ↦ HI_e (dist0 n (E : Set _))
    let g_e : AffineGrassmannian.ContainedIn L₀ γ → ℝ≥0∞ := fun E ↦ ENNReal.ofReal (g E)
    have h_lin := theorem_general_fixedSubspace_lintegral hn hq1 hqn hγq L₀
      (H := H_e) (H_I := HI_e) (ENNReal.measurable_ofReal.comp hH_meas) (fun _ ↦ rfl)
      (f := g_e) (ENNReal.measurable_ofReal.comp hg)
    have h_lhs_en : (∫⁻ E, g_e (φ E) * H_e E ∂μp) =
        ∫⁻ E, (‖g (φ E) * H_I (dist0 n (E : Set _))‖ₑ : ℝ≥0∞) ∂μp := lintegral_congr fun E ↦ by
      dsimp only [g_e, H_e, HI_e]
      rw [← ENNReal.ofReal_mul (hg_nn _), Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (mul_nonneg (hg_nn _) (hH_nn _))]
    have h_rhs_lt : (∫⁻ E, g_e E * jhWeightENNReal n q HI_e (dist0 n (E.1 : Set _)) ∂μL) < ⊤ := by
      have h_lhs_lt : (∫⁻ E, g_e (φ E) * H_e E ∂μp) < ⊤ := h_lhs_en ▸ hg_int.2
      rw [h_lin] at h_lhs_lt; by_contra h_not; rw [not_lt, top_le_iff] at h_not
      have h_not' : (∫⁻ E : AffineGrassmannian.ContainedIn L₀ γ,
          g_e E * jhWeightENNReal n q HI_e (dist0 n (E.1 : Set _)) ∂μL) = ⊤ := h_not
      rw [h_not', ENNReal.mul_top (ENNReal.ofReal_pos.mpr (fixedSubspaceConst_pos hqn)).ne']
        at h_lhs_lt
      exact (lt_irrefl ⊤) h_lhs_lt
    let rhsF : AffineGrassmannian.ContainedIn L₀ γ → ℝ :=
      fun E ↦ g E * jhWeight n q H_I (dist0 n (E.1 : Set _))
    have hrhs_nn : ∀ E, 0 ≤ rhsF E := fun E ↦ mul_nonneg (hg_nn E) <| by
      rw [jhWeight_apply]; exact intervalIntegral.integral_nonneg zero_le_one fun z hz ↦
        mul_nonneg (mul_nonneg (hH_nn _) (pow_nonneg hz.1 q))
          (Real.rpow_nonneg (sub_nonneg.mpr (by nlinarith [hz.1, hz.2])) _)
    have hae_fin := ae_lt_top (μ := μL) ((ENNReal.measurable_ofReal.comp hg).mul
      ((measurable_jhWeightENNReal n q (ENNReal.measurable_ofReal.comp hH_meas)).comp
        ((AffineGrassmannian.continuous_infDist_zero n γ).measurable.comp measurable_subtype_coe)))
      h_rhs_lt.ne
    have hae_eq : (fun E ↦ g_e E * jhWeightENNReal n q HI_e (dist0 n (E.1 : Set _))) =ᵐ[μL]
        fun E ↦ (‖rhsF E‖ₑ : ℝ≥0∞) := by
      filter_upwards [hae_fin] with E hE_lt
      dsimp only [Pi.mul_apply, Function.comp_apply] at hE_lt
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hrhs_nn E)]
      by_cases hg0 : g E = 0
      · simp [g_e, rhsF, hg0]
      · have hjh_lt : jhWeightENNReal n q HI_e (dist0 n (E.1 : Set _)) < ⊤ := by
          by_contra h_not; rw [not_lt, top_le_iff] at h_not
          have h_not' : jhWeightENNReal n q (ENNReal.ofReal ∘ H_I) (dist0 n (E.1 : Set _)) = ⊤ :=
            h_not
          rw [h_not', ENNReal.mul_top (ENNReal.ofReal_pos.mpr
            (lt_of_le_of_ne (hg_nn E) (Ne.symm hg0))).ne'] at hE_lt
          exact (lt_irrefl ⊤) hE_lt
        rw [(jhWeightENNReal_ofReal_eq_local hH_meas hH_nn hjh_lt).2]
        dsimp only [g_e, rhsF]; rw [ENNReal.ofReal_mul (hg_nn E)]
    have hint_r : Integrable rhsF μL :=
      ⟨(hg.mul ((measurable_jhWeight_local n q hH_meas).comp
        ((AffineGrassmannian.continuous_infDist_zero n γ).measurable.comp
          measurable_subtype_coe))).aestronglyMeasurable,
        by rw [HasFiniteIntegral, ← lintegral_congr_ae hae_eq]; exact h_rhs_lt⟩
    refine ⟨hint_r, (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun E ↦ mul_nonneg (hg_nn _) (hH_nn _))
      (mul_nonneg (fixedSubspaceConst_nonneg n q γ) (integral_nonneg hrhs_nn))).mp ?_⟩
    have h_lhs_b : ENNReal.ofReal (∫ E, g (φ E) * H_I (dist0 n (E : Set _)) ∂μp) =
        ∫⁻ E, g_e (φ E) * H_e E ∂μp := by
      rw [ofReal_integral_eq_lintegral_ofReal hg_int
        (Filter.Eventually.of_forall fun E ↦ mul_nonneg (hg_nn _) (hH_nn _)), h_lhs_en]
      exact lintegral_congr fun E ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (hg_nn _) (hH_nn _))]
    have h_rhs_b : ENNReal.ofReal (fixedSubspaceConst n q γ * ∫ E, rhsF E ∂μL) =
        ENNReal.ofReal (fixedSubspaceConst n q γ) *
          ∫⁻ E, g_e E * jhWeightENNReal n q HI_e (dist0 n (E.1 : Set _)) ∂μL := by
      rw [ENNReal.ofReal_mul (fixedSubspaceConst_nonneg n q γ),
        ofReal_integral_eq_lintegral_ofReal hint_r (Filter.Eventually.of_forall hrhs_nn),
        lintegral_congr_ae hae_eq]
      congr 1; exact lintegral_congr fun E ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hrhs_nn E)]
    rw [h_lhs_b, h_rhs_b, h_lin]
  let fP : AffineGrassmannian.ContainedIn L₀ γ → ℝ := fun E ↦ max (f E) 0
  let fN : AffineGrassmannian.ContainedIn L₀ γ → ℝ := fun E ↦ max (-f E) 0
  have mk_int : ∀ (g : AffineGrassmannian.ContainedIn L₀ γ → ℝ), Measurable g →
      (∀ E, |g E| ≤ |f E|) →
      Integrable (fun E ↦ g (φ E) * H_I (dist0 n (E : Set _))) μp := fun g hg hbg ↦ h_int.mono
    ((hg.comp (measurable_interLinearContainedIn hγq' hqn.le hpn hsum L₀)).mul
      (hH_meas.comp (AffineGrassmannian.continuous_infDist_zero n (n - q +
        γ)).measurable)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun E ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right (hbg _) (abs_nonneg _))
  have hiP := mk_int fP (hf.max measurable_const) fun E ↦ by
    rw [abs_of_nonneg (le_max_right _ _)]; exact max_le (le_abs_self _) (abs_nonneg _)
  have hiN := mk_int fN (hf.neg.max measurable_const) fun E ↦ by
    rw [abs_of_nonneg (le_max_right _ _)]; exact max_le (neg_le_abs _) (abs_nonneg _)
  have hP := hnonneg fP (hf.max measurable_const) (fun _ ↦ le_max_right _ _) hiP
  have hN := hnonneg fN (hf.neg.max measurable_const) (fun _ ↦ le_max_right _ _) hiN
  have heq_r : (fun E : AffineGrassmannian.ContainedIn L₀ γ ↦
      f E * jhWeight n q H_I (dist0 n (E.1 : Set _))) =
      fun E ↦ fP E * jhWeight n q H_I (dist0 n (E.1 : Set _)) -
        fN E * jhWeight n q H_I (dist0 n (E.1 : Set _)) := funext fun E ↦ by
    dsimp only [fP, fN]; rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]
  have heq_l : (fun E : AffineGrassmannian n (n - q + γ) ↦ f (φ E) * H_I (dist0 n (E : Set _))) =
      fun E ↦ fP (φ E) * H_I (dist0 n (E : Set _)) - fN (φ E) * H_I (dist0 n (E : Set _)) :=
    funext fun E ↦ by dsimp only [fP, fN]; rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]
  refine ⟨heq_r ▸ hP.1.sub hN.1, ?_⟩
  rw [heq_l, integral_sub hiP hiN, hP.2, hN.2, heq_r, integral_sub hP.1 hN.1]; ring

/-- **Theorem 4.5 (`\label{ThmGeneral1}`, `\eqref{eq:new}`, `EmilMarkusChristoph.tex:509–522`) —
Bochner**. -/
theorem theorem_general_fixedSubspace {n q γ : ℕ}
    (hn : 2 ≤ n) (hq1 : 1 ≤ q) (hqn : q < n) (hγq : γ < q) (L₀ : Grassmannian n q)
    {H : AffineGrassmannian n (n - q + γ) → ℝ} {H_I : ℝ → ℝ} (hH_meas : Measurable H_I)
    (hH_eq : ∀ E : AffineGrassmannian n (n - q + γ),
      H E = H_I (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _)))
    {f : AffineGrassmannian.ContainedIn L₀ γ → ℝ} (hf : Measurable f)
    (h_int : Integrable (fun E : AffineGrassmannian n (n - q + γ) ↦
        f (interLinearContainedIn (by omega : γ ≤ q) hqn.le (by omega : n - q + γ ≤ n)
          (by omega : (n - q + γ) + q = n + γ) L₀ E) * H E)
      (AffineGrassmannian.measure n (n - q + γ) (by omega))) :
    Integrable (fun E : AffineGrassmannian.ContainedIn L₀ γ ↦
        f E * jhWeight n q H_I (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E.1 : Set _)))
      (AffineGrassmannian.containedInMeasure L₀ γ (by omega)) ∧
    (∫ E : AffineGrassmannian n (n - q + γ),
      f (interLinearContainedIn (by omega : γ ≤ q) hqn.le (by omega : n - q + γ ≤ n)
        (by omega : (n - q + γ) + q = n + γ) L₀ E) * H E
      ∂AffineGrassmannian.measure n (n - q + γ) (by omega)) =
    fixedSubspaceConst n q γ * ∫ E : AffineGrassmannian.ContainedIn L₀ γ,
        f E * jhWeight n q H_I (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E.1 : Set _))
        ∂AffineGrassmannian.containedInMeasure L₀ γ (by omega) := by
  have hγq' : γ ≤ q := hγq.le
  have hpn : n - q + γ ≤ n := by omega
  have hsum : (n - q + γ) + q = n + γ := by omega
  let μp := AffineGrassmannian.measure n (n - q + γ) hpn
  let μL := AffineGrassmannian.containedInMeasure L₀ γ hγq'
  let φ := interLinearContainedIn hγq' hqn.le hpn hsum L₀
  let HIP : ℝ → ℝ := fun r ↦ max (H_I r) 0
  let HIN : ℝ → ℝ := fun r ↦ max (-H_I r) 0
  have hHIP_m : Measurable HIP := hH_meas.max measurable_const
  have hHIN_m : Measurable HIN := hH_meas.neg.max measurable_const
  have hbHP : ∀ r, |HIP r| ≤ |H_I r| := fun r ↦ by
    rw [abs_of_nonneg (le_max_right _ _)]; exact max_le (le_abs_self _) (abs_nonneg _)
  have hbHN : ∀ r, |HIN r| ≤ |H_I r| := fun r ↦ by
    rw [abs_of_nonneg (le_max_right _ _)]; exact max_le (neg_le_abs _) (abs_nonneg _)
  have mk_int : ∀ (H₀_I : ℝ → ℝ), Measurable H₀_I → (∀ r, |H₀_I r| ≤ |H_I r|) →
      Integrable (fun E ↦ f (φ E) * H₀_I (dist0 n (E : Set _))) μp := fun H₀_I hH₀_I hbH ↦
    h_int.mono ((hf.comp (measurable_interLinearContainedIn hγq' hqn.le hpn hsum L₀)).mul
      (hH₀_I.comp (AffineGrassmannian.continuous_infDist_zero n (n - q +
        γ)).measurable)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun E ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, hH_eq E]
        exact mul_le_mul_of_nonneg_left (hbH _) (abs_nonneg _))
  have hiP := mk_int HIP hHIP_m hbHP; have hiN := mk_int HIN hHIN_m hbHN
  have hP := theorem_general_fixedSubspace_of_H_nonneg hn hq1 hqn hγq L₀ hHIP_m
    (fun _ ↦ le_max_right _ _) hf hiP
  have hN := theorem_general_fixedSubspace_of_H_nonneg hn hq1 hqn hγq L₀ hHIN_m
    (fun _ ↦ le_max_right _ _) hf hiN
  have ha_lin := theorem_general_fixedSubspace_lintegral hn hq1 hqn hγq L₀
    (H := fun E ↦ ENNReal.ofReal |H E|) (H_I := fun r ↦ ENNReal.ofReal |H_I r|)
    (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hH_meas))
    (fun E ↦ congrArg (fun x ↦ ENNReal.ofReal |x|) (hH_eq E))
    (f := fun E ↦ ENNReal.ofReal |f E|)
    (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hf))
  have ha_rhs_lt : (∫⁻ E : AffineGrassmannian.ContainedIn L₀ γ,
      ENNReal.ofReal |f E| * jhWeightENNReal n q (fun x ↦ ENNReal.ofReal |H_I x|)
        (dist0 n (E.1 : Set _)) ∂μL) < ⊤ := by
    have ha_lhs_lt : (∫⁻ E, ENNReal.ofReal |f (φ E)| * ENNReal.ofReal |H E| ∂μp) < ⊤ := by
      rw [show (fun E ↦ ENNReal.ofReal |f (φ E)| * ENNReal.ofReal |H E|) =
          fun E ↦ (‖f (φ E) * H E‖ₑ : ℝ≥0∞) from
        funext fun E ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]]
      exact h_int.2
    rw [ha_lin] at ha_lhs_lt; by_contra h_not; rw [not_lt, top_le_iff] at h_not
    have h_not' : (∫⁻ E : AffineGrassmannian.ContainedIn L₀ γ,
        ENNReal.ofReal |f E| * jhWeightENNReal n q (fun r ↦ ENNReal.ofReal |H_I r|)
          (dist0 n (E.1 : Set _)) ∂μL) = ⊤ := h_not
    rw [h_not', ENNReal.mul_top (ENNReal.ofReal_pos.mpr (fixedSubspaceConst_pos hqn)).ne']
      at ha_lhs_lt
    exact (lt_irrefl ⊤) ha_lhs_lt
  have hae_fin := ae_lt_top (μ := μL)
    ((ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hf)).mul
      ((measurable_jhWeightENNReal n q (ENNReal.measurable_ofReal.comp
        (continuous_abs.measurable.comp hH_meas))).comp
        ((AffineGrassmannian.continuous_infDist_zero n γ).measurable.comp measurable_subtype_coe)))
    ha_rhs_lt.ne
  have hae_eq : (fun E : AffineGrassmannian.ContainedIn L₀ γ ↦
      f E * jhWeight n q H_I (dist0 n (E.1 : Set _))) =ᵐ[μL]
      fun E ↦ f E * jhWeight n q HIP (dist0 n (E.1 : Set _)) -
        f E * jhWeight n q HIN (dist0 n (E.1 : Set _)) := by
    filter_upwards [hae_fin] with E hE_lt
    dsimp only [Pi.mul_apply, Function.comp_apply] at hE_lt
    by_cases hf0 : f E = 0
    · simp [hf0]
    · let r := dist0 n (E.1 : Set _)
      let w : ℝ → ℝ := fun z ↦ z ^ q * (1 - z ^ 2) ^ (((n - q : ℕ) : ℝ) / 2 - 1)
      have hw_nn : ∀ z ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ w z := fun z hz ↦
        mul_nonneg (pow_nonneg hz.1.le q)
          (Real.rpow_nonneg (sub_nonneg.mpr (by nlinarith [hz.1, hz.2])) _)
      have hjh_lt : jhWeightENNReal n q (fun x ↦ ENNReal.ofReal |H_I x|) r < ⊤ := by
        by_contra h_not; rw [not_lt, top_le_iff] at h_not
        have h_not' : jhWeightENNReal n q (ENNReal.ofReal ∘ abs ∘ H_I)
            (dist0 n (E.1 : Set _)) = ⊤ := h_not
        rw [h_not', ENNReal.mul_top (ENNReal.ofReal_pos.mpr (abs_pos.mpr hf0)).ne'] at hE_lt
        exact (lt_irrefl ⊤) hE_lt
      have hint_Ioc := (((jhWeightENNReal_ofReal_eq_local (continuous_abs.measurable.comp hH_meas)
        (fun _ ↦ abs_nonneg _) hjh_lt).1).congr_fun (fun z _ ↦ mul_assoc _ _ _)
          measurableSet_Ioo).congr_set_ae Ioo_ae_eq_Ioc.symm
      have mk_ii : ∀ (G : ℝ → ℝ), Measurable G → (∀ x, |G x| ≤ |H_I x|) →
          IntervalIntegrable (fun z : ℝ ↦ G (r * z) * z ^ q *
            (1 - z ^ 2) ^ (((n - q : ℕ) : ℝ) / 2 - 1)) volume 0 1 := fun G hG hbG ↦
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
          (hint_Ioc.mono' (((hG.comp (measurable_const.mul measurable_id)).mul
            (measurable_id.pow_const q)).mul ((measurable_const.sub
              (measurable_id.pow_const 2)).pow_const _)).aestronglyMeasurable
            (ae_restrict_of_forall_mem measurableSet_Ioc fun z hz ↦ by
              rw [mul_assoc (G (r * z)), Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn z hz)]
              exact mul_le_mul_of_nonneg_right (hbG _) (hw_nn z hz)))
      have hjh_eq : jhWeight n q H_I r = jhWeight n q HIP r - jhWeight n q HIN r := by
        simp only [jhWeight_apply,
          ← intervalIntegral.integral_sub (mk_ii HIP hHIP_m hbHP) (mk_ii HIN hHIN_m hbHN)]
        exact intervalIntegral.integral_congr fun z _ ↦ by
          rw [← sub_mul, ← sub_mul, max_zero_sub_max_neg_zero_eq_self]
      change f E * jhWeight n q H_I r = _; rw [hjh_eq, mul_sub]
  refine ⟨(hP.1.sub hN.1).congr hae_eq.symm, ?_⟩
  have heq_l : (fun E : AffineGrassmannian n (n - q + γ) ↦ f (φ E) * H E) =
      fun E ↦ f (φ E) * HIP (dist0 n (E : Set _)) - f (φ E) * HIN (dist0 n (E : Set _)) :=
    funext fun E ↦ by
      dsimp only [HIP, HIN]; rw [← mul_sub, hH_eq E, max_zero_sub_max_neg_zero_eq_self]
  rw [heq_l, integral_sub hiP hiN, hP.2, hN.2, integral_congr_ae hae_eq, integral_sub hP.1 hN.1]
  ring

end FixedSubspaceAndEquivalence

end Papers.arxiv_2404_14253
