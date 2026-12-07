module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz-Jürgen Schmidt, "Species of structure
   and physical dimensions", arXiv:2404.19305 (v3), https://arxiv.org/abs/2404.19305v3. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Papers.arxiv_2404_19305.NewtonianGravity
public import Papers.arxiv_2404_19305.PositiveRanges
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
/-!
# Force Law, Universal Line `𝒢`, and Spatial/Temporal Euclidean Symmetries of `TN`
Formalization of `eom1`/`eom2`, `N = 2` nonvanishing force, Figure `FIGG` (`eomnorm`), and
Euclidean symmetries (`sec:NGIA`) from `SSPDRevision.tex` under standard Lean axioms; dilations
are in `Papers.arxiv_2404_19305.GravityDilations` and `ΣN` is in
`Papers.arxiv_2404_19305.GravitySpecies`. Formalization notes: None.
-/
public section
namespace Papers.arxiv_2404_19305
universe u
open Module TensorProduct FiniteDimensional Filter Topology
open scoped Pointwise
/-- Scalar multiplication by nonzero `c : ℝ` as an `ℝ`-linear equivalence `W ≃ₗ[ℝ] W`. -/
@[expose] noncomputable def smulLinearEquiv {W : Type*} [AddCommGroup W] [Module ℝ W]
    {c : ℝ} (hc : c ≠ 0) : W ≃ₗ[ℝ] W where
  toFun := (c • ·)
  invFun := (c⁻¹ • ·)
  map_add' := smul_add c
  map_smul' d w := by simp [smul_comm c d w]
  left_inv w := by simp [smul_smul, hc]
  right_inv w := by simp [smul_smul, hc]
@[simp] theorem smulLinearEquiv_apply {W : Type*} [AddCommGroup W] [Module ℝ W]
    {c : ℝ} (hc : c ≠ 0) (w : W) : smulLinearEquiv hc w = c • w := rfl
theorem affineEquiv_vsub {V₁ P₁ V₂ P₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddTorsor V₁ P₁] [AddCommGroup V₂] [Module ℝ V₂] [AddTorsor V₂ P₂] (Φ : P₁ ≃ᵃ[ℝ] P₂)
    (a b : P₁) : Φ a -ᵥ Φ b = Φ.linear (a -ᵥ b) := by
  conv_lhs => rw [← vsub_vadd a b, AffineEquiv.map_vadd, vadd_vsub]
/-! ### Force equation `eom1 ↔ eom2`, `N = 2` nonvanishing, and `eomnorm` -/
section ForceAndNorms
variable {ℒ 𝒯 ℳ : Type u} [AddCommGroup ℒ] [Module ℝ ℒ] [AddCommGroup 𝒯] [Module ℝ 𝒯]
  [AddCommGroup ℳ] [Module ℝ ℳ] {Pℒ : Set ℒ} {P𝒯 : Set 𝒯} {Pℳ : Set ℳ}
  {V A T mathsfT Particles : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
  [AddCommGroup T] [Module ℝ T] [AddTorsor T mathsfT]
/-- Dimensional exponent vector `(0, 0, 1)` of fundamental mass quantities. -/
abbrev massDim : Fin 3 → ℤ := ![(0 : ℤ), 0, 1]
/-- Dimensional exponent vector `(-3, 0, 2)` of the force-sum factor `m_i m_j / |x_j - x_i|³`. -/
abbrev forceSumDim : Fin 3 → ℤ := gravSumDim + massDim
section ForceContract
variable (hPℒ : IsOneDimPosRay Pℒ) (hP𝒯 : IsOneDimPosRay P𝒯) (hPℳ : IsOneDimPosRay Pℳ)
private lemma force_derivedMul_add_right {n m : Fin 3 → ℤ}
    (q₁ : derivedRange (mechRanges ℒ 𝒯 ℳ) n) (q₂ q₃ : derivedRange (mechRanges ℒ 𝒯 ℳ) m) :
    derivedMul (finrank_mechRanges hPℒ hP𝒯 hPℳ) q₁ (q₂ + q₃) =
      derivedMul (finrank_mechRanges hPℒ hP𝒯 hPℳ) q₁ q₂ +
        derivedMul (finrank_mechRanges hPℒ hP𝒯 hPℳ) q₁ q₃ := by
  let bm := basisDerivedRange (finrank_mechRanges hPℒ hP𝒯 hPℳ)
    (mechTriple hPℒ.nonempty.some hP𝒯.nonempty.some hPℳ.nonempty.some) (mechTriple_ne_zero
    (hPℒ.ne_zero_of_mem hPℒ.nonempty.some_mem) (hP𝒯.ne_zero_of_mem hP𝒯.nonempty.some_mem)
    (hPℳ.ne_zero_of_mem hPℳ.nonempty.some_mem)) m
  have h2 : q₂ = bm.repr q₂ () • bm () := by simpa using (bm.sum_repr q₂).symm
  have h3 : q₃ = bm.repr q₃ () • bm () := by simpa using (bm.sum_repr q₃).symm
  conv_lhs => rw [h2, h3, ← add_smul]
  rw [derivedMul_smul_right, add_smul, ← derivedMul_smul_right, ← derivedMul_smul_right, ← h2,
    ← h3]
/-- Canonical isomorphism `derivedRange (mechRanges ℒ 𝒯 ℳ) (0, -2, 1) ≃ₗ[ℝ] 𝒯^(-2) ⊗[ℝ] ℳ`. -/
noncomputable def forceDimEquiv :
    derivedRange (mechRanges ℒ 𝒯 ℳ) (gammaDim + forceSumDim) ≃ₗ[ℝ]
      (intTensorPow 𝒯 (-2) ⊗[ℝ] ℳ) :=
  let hdim := finrank_mechRanges hPℒ hP𝒯 hPℳ; let huℒ := hPℒ.ne_zero_of_mem hPℒ.nonempty.some_mem
  let hu𝒯 := hP𝒯.ne_zero_of_mem hP𝒯.nonempty.some_mem
  let huℳ := hPℳ.ne_zero_of_mem hPℳ.nonempty.some_mem
  have : FiniteDimensional ℝ ℳ := hPℳ.finiteDimensional
  (basisDerivedRange hdim _ (mechTriple_ne_zero huℒ hu𝒯 huℳ) (gammaDim + forceSumDim)).equiv
    ((basisIntTensorPow hP𝒯.finrank_eq_one hu𝒯 (-2)).tensorProduct
      (FiniteDimensional.basisSingleton Unit hPℳ.finrank_eq_one hPℳ.nonempty.some huℳ))
    (Equiv.punitProd PUnit).symm
@[simp] theorem forceDimEquiv_derivedMonomial (vℒ : ℒ) (hvℒ : vℒ ≠ 0) (v𝒯 : 𝒯) (hv𝒯 : v𝒯 ≠ 0)
    (vℳ : ℳ) (hvℳ : vℳ ≠ 0) :
    forceDimEquiv hPℒ hP𝒯 hPℳ (derivedMonomial (finrank_mechRanges hPℒ hP𝒯 hPℳ)
      (mechTriple vℒ v𝒯 vℳ) (mechTriple_ne_zero hvℒ hv𝒯 hvℳ) (gammaDim + forceSumDim)) =
      zpowQuantity hP𝒯.finrank_eq_one v𝒯 hv𝒯 (-2) ⊗ₜ[ℝ] vℳ := by
  unfold forceDimEquiv; have huℒ := hPℒ.ne_zero_of_mem hPℒ.nonempty.some_mem
  have hu𝒯 := hP𝒯.ne_zero_of_mem hP𝒯.nonempty.some_mem
  have huℳ := hPℳ.ne_zero_of_mem hPℳ.nonempty.some_mem
  obtain ⟨cℒ, rfl⟩ := exists_smul_eq_of_finrank_eq_one hPℒ.finrank_eq_one huℒ vℒ
  obtain ⟨c𝒯, rfl⟩ := exists_smul_eq_of_finrank_eq_one hP𝒯.finrank_eq_one hu𝒯 v𝒯
  obtain ⟨cℳ, rfl⟩ := exists_smul_eq_of_finrank_eq_one hPℳ.finrank_eq_one huℳ vℳ
  rw [derivedMonomial_mechTriple_smul hPℒ hP𝒯 hPℳ huℒ hu𝒯 huℳ (left_ne_zero_of_smul hvℒ)
      (left_ne_zero_of_smul hv𝒯) (left_ne_zero_of_smul hvℳ),
    zpowQuantity_smul hP𝒯.finrank_eq_one hu𝒯 (left_ne_zero_of_smul hv𝒯) (-2), smul_tmul_smul,
    map_smul, show cℒ ^ (gammaDim + forceSumDim) 0 * c𝒯 ^ (gammaDim + forceSumDim) 1 *
      cℳ ^ (gammaDim + forceSumDim) 2 = c𝒯 ^ (-2 : ℤ) * cℳ by
        rw [show (gammaDim + forceSumDim) 0 = 0 from rfl,
          show (gammaDim + forceSumDim) 1 = -2 from rfl,
          show (gammaDim + forceSumDim) 2 = 1 from rfl]; simp]
  congr 1; rw [← basisDerivedRange_apply (finrank_mechRanges hPℒ hP𝒯 hPℳ) _ _ _, Basis.equiv_apply]
  simp [FiniteDimensional.basisSingleton_apply]
/-- Contraction of a `Γ`-quantity with a `forceSumDim`-quantity into `𝒯^(-2) ⊗[ℝ] ℳ`. -/
noncomputable def contractGammaForce (Γ : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim) :
    derivedRange (mechRanges ℒ 𝒯 ℳ) forceSumDim →ₗ[ℝ] (intTensorPow 𝒯 (-2) ⊗[ℝ] ℳ) where
  toFun q := forceDimEquiv hPℒ hP𝒯 hPℳ (derivedMul (finrank_mechRanges hPℒ hP𝒯 hPℳ) Γ q)
  map_add' _ _ := by rw [force_derivedMul_add_right hPℒ hP𝒯 hPℳ, map_add]
  map_smul' _ _ := by rw [derivedMul_smul_right, map_smul, RingHom.id_apply]
theorem contractGammaForce_derivedMul_mass (Γ : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim)
    {uℒ : ℒ} (huℒ : uℒ ∈ Pℒ) {u𝒯 : 𝒯} (hu𝒯 : u𝒯 ∈ P𝒯) {uℳ : ℳ} (huℳ : uℳ ∈ Pℳ)
    {m : ℳ} (hm : m ∈ Pℳ) (q : derivedRange (mechRanges ℒ 𝒯 ℳ) gravSumDim) :
    contractGammaForce hPℒ hP𝒯 hPℳ Γ (derivedMul (finrank_mechRanges hPℒ hP𝒯 hPℳ) q
      (mechUnitMonomial hPℒ hP𝒯 hPℳ huℒ hu𝒯 hm massDim)) =
      contractGammaScalar hPℒ hP𝒯 hPℳ Γ q ⊗ₜ[ℝ] m := by
  have huℒ0 := hPℒ.ne_zero_of_mem huℒ; have hu𝒯0 := hP𝒯.ne_zero_of_mem hu𝒯
  have huℳ0 := hPℳ.ne_zero_of_mem huℳ
  let bγ := basisDerivedRange (finrank_mechRanges hPℒ hP𝒯 hPℳ) (mechTriple uℒ u𝒯 uℳ)
    (mechTriple_ne_zero huℒ0 hu𝒯0 huℳ0) gammaDim
  let bq := basisDerivedRange (finrank_mechRanges hPℒ hP𝒯 hPℳ) (mechTriple uℒ u𝒯 uℳ)
    (mechTriple_ne_zero huℒ0 hu𝒯0 huℳ0) gravSumDim
  have hΓ : Γ = bγ.repr Γ () • bγ () := by simpa using (bγ.sum_repr Γ).symm
  have hq : q = bq.repr q () • bq () := by simpa using (bq.sum_repr q).symm
  have hm_eq : m = rayRatio hPℳ huℳ m • uℳ := (rayRatio_smul_right hPℳ huℳ m).symm
  have hm_mono : mechUnitMonomial hPℒ hP𝒯 hPℳ huℒ hu𝒯 hm massDim =
      rayRatio hPℳ huℳ m • derivedMonomial (finrank_mechRanges hPℒ hP𝒯 hPℳ)
        (mechTriple uℒ u𝒯 uℳ) (mechTriple_ne_zero huℒ0 hu𝒯0 huℳ0) massDim := by
    simpa [massDim, ← hm_eq, one_smul] using derivedMonomial_mechTriple_smul hPℒ hP𝒯 hPℳ
      huℒ0 hu𝒯0 huℳ0 one_ne_zero one_ne_zero (rayRatio_pos hPℳ hm huℳ).ne' massDim
  change forceDimEquiv hPℒ hP𝒯 hPℳ (derivedMul _ Γ _) = _; conv_rhs => rw [hm_eq, tmul_smul]
  rw [hΓ, hq, hm_mono]; simp only [bγ, bq, basisDerivedRange_apply, derivedMul_smul_left,
    derivedMul_smul_right, derivedMul_derivedMonomial, map_smul, contractGammaScalar_smul_gamma,
    LinearMap.smul_apply, forceDimEquiv_derivedMonomial hPℒ hP𝒯 hPℳ uℒ huℒ0 u𝒯 hu𝒯0 uℳ huℳ0,
    contractGammaScalar_derivedMonomial hPℒ hP𝒯 hPℳ uℒ huℒ0 u𝒯 hu𝒯0 uℳ huℳ0, smul_tmul']
end ForceContract
variable (EV : ThreeDimEuclideanSpace Pℒ V) (hP𝒯 : IsOneDimPosRay P𝒯) (hPℳ : IsOneDimPosRay Pℳ)
  (mass : Particles → {m : ℳ // m ∈ Pℳ})
/-- Gravitational force-per-`Γ` sum `∑_{j ≠ i} m_i m_j (x_j(t) - x_i(t)) / |x_j(t) - x_i(t)|³`. -/
noncomputable def gravForceSum {N : ℕ} (P : Fin N → Particles) (x : Fin N → mathsfT → A)
    (t : mathsfT) (i : Fin N) : V ⊗[ℝ] derivedRange (mechRanges ℒ 𝒯 ℳ) forceSumDim := by
  classical exact ∑ j ∈ Finset.univ.erase i, if h : x j t = x i t then 0 else
    (x j t -ᵥ x i t) ⊗ₜ (derivedMul (finrank_mechRanges EV.posRay_𝒱 hP𝒯 hPℳ)
      (mechUnitMonomial EV.posRay_𝒱 hP𝒯 hPℳ (EV.dimNorm_mem_pos (vsub_ne_zero.mpr h))
        hP𝒯.nonempty.some_mem (mass (P j)).2 gravSumDim)
      (mechUnitMonomial EV.posRay_𝒱 hP𝒯 hPℳ EV.posRay_𝒱.nonempty.some_mem
        hP𝒯.nonempty.some_mem (mass (P i)).2 massDim))
/-- Gravitational force `Γ · gravForceSum` on particle `i` at time `t` in
`(V ⊗[ℝ] 𝒯^(-2)) ⊗[ℝ] ℳ`. -/
noncomputable def gravForce (Γ : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim) {N : ℕ}
    (P : Fin N → Particles) (x : Fin N → mathsfT → A) (t : mathsfT) (i : Fin N) :
    (V ⊗[ℝ] intTensorPow 𝒯 (-2)) ⊗[ℝ] ℳ :=
  (TensorProduct.assoc ℝ V (intTensorPow 𝒯 (-2)) ℳ).symm
    (TensorProduct.map LinearMap.id (contractGammaForce EV.posRay_𝒱 hP𝒯 hPℳ Γ)
      (gravForceSum EV hP𝒯 hPℳ mass P x t i))
/-- `gravForce` factors as `gravAcc ⊗ₜ m_i`. -/
theorem gravForce_eq_gravAcc_tmul (Γ : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim) {N : ℕ}
    (P : Fin N → Particles) (x : Fin N → mathsfT → A) (t : mathsfT) (i : Fin N) :
    gravForce EV hP𝒯 hPℳ mass Γ P x t i =
      gravAcc EV hP𝒯 hPℳ mass Γ P x t i ⊗ₜ[ℝ] (mass (P i)).1 := by
  classical unfold gravForce gravForceSum
  have huℒ := EV.posRay_𝒱.nonempty.some_mem; have hu𝒯 := hP𝒯.nonempty.some_mem
  have huℳ := hPℳ.nonempty.some_mem
  rw [gravAcc_def, gravSum_eq_sum_units EV hP𝒯 hPℳ mass huℒ hu𝒯 huℳ P x t i,
    TensorProduct.map_tmul, LinearMap.id_apply, map_sum, map_sum, sum_tmul, sum_tmul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs with hne; · simp
  have hnorm := EV.dimNorm_mem_pos (vsub_ne_zero.mpr hne)
  rw [TensorProduct.map_tmul, LinearMap.id_apply,
    contractGammaForce_derivedMul_mass EV.posRay_𝒱 hP𝒯 hPℳ Γ huℒ hu𝒯 huℳ (mass (P i)).2,
    TensorProduct.assoc_symm_tmul]
  have htr : mechTriple (EV.dimNorm (x j t -ᵥ x i t)) hP𝒯.nonempty.some (mass (P j)).1 =
      mechTriple (rayRatio EV.posRay_𝒱 huℒ (EV.dimNorm (x j t -ᵥ x i t)) •
        EV.posRay_𝒱.nonempty.some) (rayRatio hP𝒯 hu𝒯 hP𝒯.nonempty.some • hP𝒯.nonempty.some)
        (rayRatio hPℳ huℳ (mass (P j)).1 • hPℳ.nonempty.some) := by
    ext k; fin_cases k; exacts [(rayRatio_smul_right EV.posRay_𝒱 huℒ _).symm,
      (rayRatio_smul_right hP𝒯 hu𝒯 _).symm, (rayRatio_smul_right hPℳ huℳ _).symm]
  have hmono : mechUnitMonomial EV.posRay_𝒱 hP𝒯 hPℳ hnorm hu𝒯 (mass (P j)).2 gravSumDim =
      (rayRatio hPℳ huℳ (mass (P j)).1 *
        (rayRatio EV.posRay_𝒱 huℒ (EV.dimNorm (x j t -ᵥ x i t))) ^ (-3 : ℤ)) •
        mechUnitMonomial EV.posRay_𝒱 hP𝒯 hPℳ huℒ hu𝒯 huℳ gravSumDim := by
    have hsm := derivedMonomial_mechTriple_smul EV.posRay_𝒱 hP𝒯 hPℳ
      (EV.posRay_𝒱.ne_zero_of_mem huℒ) (hP𝒯.ne_zero_of_mem hu𝒯) (hPℳ.ne_zero_of_mem huℳ)
      (rayRatio_pos EV.posRay_𝒱 hnorm huℒ).ne' (rayRatio_pos hP𝒯 hu𝒯 hu𝒯).ne'
      (rayRatio_pos hPℳ (mass (P j)).2 huℳ).ne' gravSumDim
    rw [mechUnitMonomial_def, mechUnitMonomial_def, (dm_congr _ _ _ htr gravSumDim).trans hsm]
    congr 1
    rw [show gravSumDim 0 = -3 from rfl, show gravSumDim 1 = 0 from rfl,
      show gravSumDim 2 = 1 from rfl]; simp [mul_comm]
  simp only [hmono, map_smul, tmul_smul, smul_tmul']
/-- **Equivalence `eom1 ↔ eom2`** (`L1241–1254`): canceling nonzero mass `m_i ∈ Pℳ` on both
sides of `eom1` yields `eom2`. -/
theorem eom1_iff_eom2 (ET : OneDimEuclideanSpace P𝒯 T)
    (Γ : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim) {N : ℕ} (P : Fin N → Particles)
    (x : Fin N → mathsfT → A) (t : mathsfT) (i : Fin N) :
    accelerationOf ET (x i) t ⊗ₜ[ℝ] (mass (P i)).1 =
        gravForce EV ET.posRay_𝒱 hPℳ mass Γ P x t i ↔
      accelerationOf ET (x i) t = gravAcc EV ET.posRay_𝒱 hPℳ mass Γ P x t i := by
  rw [gravForce_eq_gravAcc_tmul]
  let eqv := rTensorUnitEquiv (V ⊗[ℝ] intTensorPow 𝒯 (-2)) hPℳ.finrank_eq_one
    (hPℳ.ne_zero_of_mem (mass (P i)).2)
  rw [← rTensorUnitEquiv_apply (V ⊗[ℝ] intTensorPow 𝒯 (-2)) hPℳ.finrank_eq_one
    (hPℳ.ne_zero_of_mem (mass (P i)).2), ← rTensorUnitEquiv_apply]
  exact eqv.injective.eq_iff
/-- **`N = 2` nonvanishing gravitational force** (`L1387–1389`): for collision-free two-body
configurations and positive `Γ`, `gravAcc` is nonzero. -/
theorem gravAcc_ne_zero_of_numParticles_two {Γ : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim}
    (hΓ : Γ ∈ derivedPos (mechPos Pℒ P𝒯 Pℳ) gammaDim) (P : Fin 2 → Particles)
    (x : Fin 2 → mathsfT → A) (t : mathsfT) (hcoll : x 0 t ≠ x 1 t) (i : Fin 2) :
    gravAcc EV hP𝒯 hPℳ mass Γ P x t i ≠ 0 := by
  have huℒ := EV.posRay_𝒱.nonempty.some_mem; have hu𝒯 := hP𝒯.nonempty.some_mem
  have huℳ := hPℳ.nonempty.some_mem
  have hP := isOneDimPosRay_derivedPos (isOneDimPosRay_mechPos EV.posRay_𝒱 hP𝒯 hPℳ) gammaDim
  have hu := mechUnitMonomial_mem EV.posRay_𝒱 hP𝒯 hPℳ huℒ hu𝒯 huℳ gammaDim
  have hcoll_i : ∀ j, j ≠ i → x j t ≠ x i t := fun j hj ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hj | exact hcoll | exact hcoll.symm
  rw [(rayRatio_smul_right hP hu Γ).symm,
    gravAcc_eq_with_units EV hP𝒯 hPℳ mass huℒ hu𝒯 huℳ _ P x t i hcoll_i,
    show Finset.univ.erase i = {1 - i} by fin_cases i <;> decide, Finset.sum_singleton]
  have hv_ne : x (1 - i) t -ᵥ x i t ≠ 0 :=
    vsub_ne_zero.mpr (hcoll_i (1 - i) (by fin_cases i <;> decide))
  have hc : mechRayRatio EV.posRay_𝒱 hP𝒯 hPℳ huℒ hu𝒯 huℳ Γ *
      (rayRatio hPℳ huℳ (mass (P (1 - i))).1 *
        (rayRatio EV.posRay_𝒱 huℒ (EV.dimNorm (x (1 - i) t -ᵥ x i t))) ^ (-3 : ℤ)) ≠ 0 :=
    mul_ne_zero (rayRatio_pos hP hΓ hu).ne' (mul_ne_zero (rayRatio_pos hPℳ (mass (P (1 - i))).2
      huℳ).ne' (zpow_ne_zero (-3) (rayRatio_pos EV.posRay_𝒱 (EV.dimNorm_mem_pos hv_ne) huℒ).ne'))
  let eqv := rTensorUnitEquiv V (finrank_intTensorPow hP𝒯.finrank_eq_one (-2))
    (zpowQuantity_ne_zero hP𝒯.finrank_eq_one (hP𝒯.ne_zero_of_mem hu𝒯) (-2))
  rw [smul_smul, ← rTensorUnitEquiv_apply V (finrank_intTensorPow hP𝒯.finrank_eq_one (-2))
    (zpowQuantity_ne_zero hP𝒯.finrank_eq_one (hP𝒯.ne_zero_of_mem hu𝒯) (-2))]
  exact fun h0 ↦ smul_ne_zero hc hv_ne (eqv.injective (h0.trans (map_zero eqv).symm))
/-- In any `N = 2` solution of `SatisfiesGravAxiom`, acceleration is everywhere nonzero. -/
theorem accelerationOf_ne_zero_of_satisfiesGravAxiom_numParticles_two
    (ET : OneDimEuclideanSpace P𝒯 T) {Γ : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim}
    (hΓ : Γ ∈ derivedPos (mechPos Pℒ P𝒯 Pℳ) gammaDim)
    {exp : GravitationalExperiment Particles mathsfT A} (hN : exp.numParticles = 2)
    (hsat : SatisfiesGravAxiom EV ET hPℳ mass Γ exp) {t : mathsfT} (ht : t ∈ exp.timeDomain)
    (i : Fin exp.numParticles) : accelerationOf ET (exp.trajectory i) t ≠ 0 := by
  revert hN hsat ht i; rcases exp with ⟨N, P, I, x⟩; dsimp only; rintro rfl hsat ht i
  rw [satisfiesGravAxiom_def] at hsat; rw [hsat.2.2.2.2.1 t ht i]; exact
    gravAcc_ne_zero_of_numParticles_two EV ET.posRay_𝒱 hPℳ mass hΓ P x t (hsat.2.2.2.1 t ht 0 1
      zero_ne_one) i
/-- Dimensional norm `ℓ_i(t) = ‖d²x_i/dt²‖` in `ℒ ⊗[ℝ] 𝒯^(-2)` (`L1448`). -/
noncomputable def accNorm (ET : OneDimEuclideanSpace P𝒯 T) {N : ℕ} (x : Fin N → mathsfT → A)
    (t : mathsfT) (i : Fin N) : ℒ ⊗[ℝ] intTensorPow 𝒯 (-2) :=
  (EV.tensorScalar (isOneDimPosRay_intPowPos ET.posRay_𝒱 (-2))).dimNorm
    (accelerationOf ET (x i) t)
theorem accNorm_def (ET : OneDimEuclideanSpace P𝒯 T) {N : ℕ} (x : Fin N → mathsfT → A)
    (t : mathsfT) (i : Fin N) :
    accNorm EV ET x t i =
      (EV.tensorScalar (isOneDimPosRay_intPowPos ET.posRay_𝒱 (-2))).dimNorm
        (accelerationOf ET (x i) t) := by
  unfold accNorm; rfl
/-- Dimensional norm `r_i(t) = ‖gravSum_i(t)‖` in `ℒ ⊗[ℝ] derivedRange gravSumDim` (`L1450`). -/
noncomputable def gravSumNorm {N : ℕ} (P : Fin N → Particles) (x : Fin N → mathsfT → A)
    (t : mathsfT) (i : Fin N) : ℒ ⊗[ℝ] derivedRange (mechRanges ℒ 𝒯 ℳ) gravSumDim :=
  (EV.tensorScalar (isOneDimPosRay_derivedPos (isOneDimPosRay_mechPos EV.posRay_𝒱 hP𝒯 hPℳ)
    gravSumDim)).dimNorm (gravSum EV hP𝒯 hPℳ mass P x t i)
theorem gravSumNorm_def {N : ℕ} (P : Fin N → Particles) (x : Fin N → mathsfT → A)
    (t : mathsfT) (i : Fin N) :
    gravSumNorm EV hP𝒯 hPℳ mass P x t i =
      (EV.tensorScalar (isOneDimPosRay_derivedPos (isOneDimPosRay_mechPos EV.posRay_𝒱 hP𝒯 hPℳ)
        gravSumDim)).dimNorm (gravSum EV hP𝒯 hPℳ mass P x t i) := by
  unfold gravSumNorm; rfl
/-- The universal line `𝒢` of slope `Γ` in Figure `FIGG` (`L1406–1421`). -/
def gravUniversalLine (Γ : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim) :
    Set ((ℒ ⊗[ℝ] derivedRange (mechRanges ℒ 𝒯 ℳ) gravSumDim) ×
      (ℒ ⊗[ℝ] intTensorPow 𝒯 (-2))) :=
  {pt | pt.2 = TensorProduct.map LinearMap.id (contractGammaScalar EV.posRay_𝒱 hP𝒯 hPℳ Γ) pt.1}
/-- The origin `(0, 0)` lies on the universal line `𝒢` of Figure `FIGG` (`L1417–1418`). -/
theorem zero_mem_gravUniversalLine (Γ : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim) :
    (0, 0) ∈ gravUniversalLine EV hP𝒯 hPℳ Γ := by simp [gravUniversalLine]
/-- Dimensional norm of `gravAcc` equals `Γ` acting on `gravSumNorm` when `Γ > 0`. -/
theorem dimNorm_gravAcc {Γ : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim}
    (hΓ : Γ ∈ derivedPos (mechPos Pℒ P𝒯 Pℳ) gammaDim) {N : ℕ} (P : Fin N → Particles)
    (x : Fin N → mathsfT → A) (t : mathsfT) (i : Fin N) :
    (EV.tensorScalar (isOneDimPosRay_intPowPos hP𝒯 (-2))).dimNorm
        (gravAcc EV hP𝒯 hPℳ mass Γ P x t i) =
      TensorProduct.map LinearMap.id (contractGammaScalar EV.posRay_𝒱 hP𝒯 hPℳ Γ)
        (gravSumNorm EV hP𝒯 hPℳ mass P x t i) := by
  classical have huℒ := EV.posRay_𝒱.nonempty.some_mem; have hu𝒯 := hP𝒯.nonempty.some_mem
  have huℳ := hPℳ.nonempty.some_mem
  have hPγ := isOneDimPosRay_derivedPos (isOneDimPosRay_mechPos EV.posRay_𝒱 hP𝒯 hPℳ) gammaDim
  have huγ := mechUnitMonomial_mem EV.posRay_𝒱 hP𝒯 hPℳ huℒ hu𝒯 huℳ gammaDim
  let γ := mechRayRatio EV.posRay_𝒱 hP𝒯 hPℳ huℒ hu𝒯 huℳ Γ; have hγ : 0 < γ := rayRatio_pos hPγ hΓ _
  let u_sum := mechUnitMonomial EV.posRay_𝒱 hP𝒯 hPℳ huℒ hu𝒯 huℳ gravSumDim
  let u_t2 := zpowQuantity hP𝒯.finrank_eq_one hP𝒯.nonempty.some (hP𝒯.ne_zero_of_mem hu𝒯) (-2)
  have hsum := gravSum_eq_sum_units EV hP𝒯 hPℳ mass huℒ hu𝒯 huℳ P x t i
  have hcon : contractGammaScalar EV.posRay_𝒱 hP𝒯 hPℳ Γ u_sum = γ • u_t2 := by
    rw [(rayRatio_smul_right hPγ huγ Γ).symm, contractGammaScalar_smul_gamma, LinearMap.smul_apply]
    congr 1; exact contractGammaScalar_derivedMonomial EV.posRay_𝒱 hP𝒯 hPℳ _
      (EV.posRay_𝒱.ne_zero_of_mem huℒ) _ (hP𝒯.ne_zero_of_mem hu𝒯) _ (hPℳ.ne_zero_of_mem huℳ)
  rw [gravAcc_def, hsum, TensorProduct.map_tmul, LinearMap.id_apply, hcon, tmul_smul, smul_tmul',
    gravSumNorm, hsum, EV.tensorScalar_dimNorm_tmul (isOneDimPosRay_intPowPos hP𝒯 (-2)) _
      (zpowQuantity_mem_intPowPos hP𝒯 hu𝒯 (-2)),
    EV.tensorScalar_dimNorm_tmul (isOneDimPosRay_derivedPos
      (isOneDimPosRay_mechPos EV.posRay_𝒱 hP𝒯 hPℳ) gravSumDim) _
      (mechUnitMonomial_mem EV.posRay_𝒱 hP𝒯 hPℳ huℒ hu𝒯 huℳ gravSumDim),
    EV.dimNorm_smul γ _, abs_of_pos hγ, TensorProduct.map_tmul, LinearMap.id_apply, hcon,
    smul_tmul, tmul_smul]
/-- **Equation `eomnorm`** (`L1448–1452`): equality of dimensional norms `ℓ_i(t) = Γ r_i(t)`
along every gravitational trajectory, placing `(r_i(t), ℓ_i(t))` on the universal line `𝒢`. -/
theorem eomnorm (ET : OneDimEuclideanSpace P𝒯 T)
    {Γ : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim}
    (hΓ : Γ ∈ derivedPos (mechPos Pℒ P𝒯 Pℳ) gammaDim) {N : ℕ} (P : Fin N → Particles)
    (x : Fin N → mathsfT → A) (t : mathsfT) (i : Fin N)
    (heom : accelerationOf ET (x i) t = gravAcc EV ET.posRay_𝒱 hPℳ mass Γ P x t i) :
    accNorm EV ET x t i =
      TensorProduct.map LinearMap.id (contractGammaScalar EV.posRay_𝒱 ET.posRay_𝒱 hPℳ Γ)
        (gravSumNorm EV ET.posRay_𝒱 hPℳ mass P x t i) := by
  unfold accNorm; rw [heom]; exact dimNorm_gravAcc EV ET.posRay_𝒱 hPℳ mass hΓ P x t i
/-- Every `SatisfiesGravAxiom` trajectory lies on the universal line `𝒢` of Figure `FIGG`. -/
theorem mem_gravUniversalLine_of_satisfiesGravAxiom (ET : OneDimEuclideanSpace P𝒯 T)
    {Γ : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim}
    (hΓ : Γ ∈ derivedPos (mechPos Pℒ P𝒯 Pℳ) gammaDim)
    {exp : GravitationalExperiment Particles mathsfT A}
    (hsat : SatisfiesGravAxiom EV ET hPℳ mass Γ exp) {t : mathsfT} (ht : t ∈ exp.timeDomain)
    (i : Fin exp.numParticles) :
    (gravSumNorm EV ET.posRay_𝒱 hPℳ mass exp.particles exp.trajectory t i,
      accNorm EV ET exp.trajectory t i) ∈ gravUniversalLine EV ET.posRay_𝒱 hPℳ Γ := by
  rw [satisfiesGravAxiom_def] at hsat
  exact eomnorm EV hPℳ mass ET hΓ exp.particles exp.trajectory t i (hsat.2.2.2.2.1 t ht i)
/-- Coordinate form of `eomnorm` relative to positive units `(uℒ, u𝒯, uℳ)`: `ℓ_coord = γ * r_coord`
(Fig. `FIGG`). -/
theorem eomnorm_coord (ET : OneDimEuclideanSpace P𝒯 T) {uℒ : ℒ} (huℒ : uℒ ∈ Pℒ) {u𝒯 : 𝒯}
    (hu𝒯 : u𝒯 ∈ P𝒯) {uℳ : ℳ} (huℳ : uℳ ∈ Pℳ) {Γ : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim}
    (hΓ : Γ ∈ derivedPos (mechPos Pℒ P𝒯 Pℳ) gammaDim) {N : ℕ} (P : Fin N → Particles)
    (x : Fin N → mathsfT → A) (t : mathsfT) (i : Fin N)
    (heom : accelerationOf ET (x i) t = gravAcc EV ET.posRay_𝒱 hPℳ mass Γ P x t i) :
    let hu_y := tmul_mem_tensorPos huℒ (zpowQuantity_mem_intPowPos ET.posRay_𝒱 hu𝒯 (-2))
    let hu_x := tmul_mem_tensorPos huℒ
      (mechUnitMonomial_mem EV.posRay_𝒱 ET.posRay_𝒱 hPℳ huℒ hu𝒯 huℳ gravSumDim)
    rayRatio (isOneDimPosRay_tensorPos EV.posRay_𝒱 (isOneDimPosRay_intPowPos ET.posRay_𝒱 (-2)))
        hu_y (accNorm EV ET x t i) =
      mechRayRatio EV.posRay_𝒱 ET.posRay_𝒱 hPℳ huℒ hu𝒯 huℳ Γ *
        rayRatio (isOneDimPosRay_tensorPos EV.posRay_𝒱 (isOneDimPosRay_derivedPos
          (isOneDimPosRay_mechPos EV.posRay_𝒱 ET.posRay_𝒱 hPℳ) gravSumDim)) hu_x
          (gravSumNorm EV ET.posRay_𝒱 hPℳ mass P x t i) := by
  intro hu_y hu_x; have hPγ := isOneDimPosRay_derivedPos
    (isOneDimPosRay_mechPos EV.posRay_𝒱 ET.posRay_𝒱 hPℳ) gammaDim
  have huγ := mechUnitMonomial_mem EV.posRay_𝒱 ET.posRay_𝒱 hPℳ huℒ hu𝒯 huℳ gammaDim
  have hPx := isOneDimPosRay_tensorPos EV.posRay_𝒱 (isOneDimPosRay_derivedPos
    (isOneDimPosRay_mechPos EV.posRay_𝒱 ET.posRay_𝒱 hPℳ) gravSumDim)
  rw [eomnorm EV hPℳ mass ET hΓ P x t i heom]
  conv_lhs => rw [(rayRatio_smul_right hPx hu_x
      (gravSumNorm EV ET.posRay_𝒱 hPℳ mass P x t i)).symm, (rayRatio_smul_right hPγ huγ Γ).symm]
  rw [map_smul, TensorProduct.map_tmul, LinearMap.id_apply, contractGammaScalar_smul_gamma,
    LinearMap.smul_apply, contractGammaScalar_derivedMonomial EV.posRay_𝒱 ET.posRay_𝒱 hPℳ _
      (EV.posRay_𝒱.ne_zero_of_mem huℒ) _ (ET.posRay_𝒱.ne_zero_of_mem hu𝒯) _
      (hPℳ.ne_zero_of_mem huℳ), tmul_smul, smul_smul, rayRatio_smul_left, rayRatio_self, mul_one,
    mul_comm]
end ForceAndNorms
/-! ### Spatial and temporal Euclidean symmetries -/
section EuclideanSymmetries
variable {ℒ 𝒯 ℳ : Type u} [AddCommGroup ℒ] [Module ℝ ℒ] [AddCommGroup 𝒯] [Module ℝ 𝒯]
  [AddCommGroup ℳ] [Module ℝ ℳ] {Pℒ : Set ℒ} {P𝒯 : Set 𝒯} {Pℳ : Set ℳ}
  {V A T mathsfT Particles : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
  [AddCommGroup T] [Module ℝ T] [AddTorsor T mathsfT]
private lemma velUnitEquiv_symm_map_left {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup W₂] [Module ℝ W₂] (hP𝒯 : IsOneDimPosRay P𝒯) {u𝒯 : 𝒯} (hu𝒯 : u𝒯 ∈ P𝒯)
    (f : W₁ →ₗ[ℝ] W₂) (v : W₁ ⊗[ℝ] Dual ℝ 𝒯) :
    (velUnitEquiv W₂ hP𝒯 hu𝒯).symm (TensorProduct.map f LinearMap.id v) =
      f ((velUnitEquiv W₁ hP𝒯 hu𝒯).symm v) := by
  conv_lhs => rw [← (velUnitEquiv W₁ hP𝒯 hu𝒯).apply_symm_apply v]
  rw [velUnitEquiv_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    ← velUnitEquiv_apply W₂ hP𝒯 hu𝒯, LinearEquiv.symm_apply_apply]
private lemma hasVelocityAt_map_affineEquiv {W₁ P₁ W₂ P₂ : Type*} [AddCommGroup W₁] [Module ℝ W₁]
    [AddTorsor W₁ P₁] [AddCommGroup W₂] [Module ℝ W₂] [AddTorsor W₂ P₂]
    (ET : OneDimEuclideanSpace P𝒯 T) {PT : Set T} (hPT : IsOneDimPosRay PT)
    (Φ : P₁ ≃ᵃ[ℝ] P₂) (x : mathsfT → P₁) (t : mathsfT) (v : W₁ ⊗[ℝ] Dual ℝ 𝒯) :
    HasVelocityAt ET hPT (fun s ↦ Φ (x s)) t (TensorProduct.map Φ.linear.toLinearMap .id v) ↔
      HasVelocityAt ET hPT x t v := by
  simp only [hasVelocityAt_def, velUnitEquiv_symm_map_left]
  refine ⟨fun h u𝒯 hu𝒯 ψ ↦ ?_, fun h u𝒯 hu𝒯 ψ ↦ ?_⟩
  · convert h hu𝒯 (ψ.comp Φ.linear.symm.toLinearMap) using 1
    · ext s; simp [affineEquiv_vsub]
    · simp
  · convert h hu𝒯 (ψ.comp Φ.linear.toLinearMap) using 1; ext s; simp [affineEquiv_vsub]
private lemma velocity_map_affineEquiv {W₁ P₁ W₂ P₂ : Type*} [AddCommGroup W₁] [Module ℝ W₁]
    [AddTorsor W₁ P₁] [AddCommGroup W₂] [Module ℝ W₂] [AddTorsor W₂ P₂]
    (ET : OneDimEuclideanSpace P𝒯 T) {PT : Set T} (hPT : IsOneDimPosRay PT)
    (Φ : P₁ ≃ᵃ[ℝ] P₂) (x : mathsfT → P₁) (t : mathsfT) :
    velocity ET hPT (fun s ↦ Φ (x s)) t =
      TensorProduct.map Φ.linear.toLinearMap LinearMap.id (velocity ET hPT x t) := by
  classical let eqv := TensorProduct.congr Φ.linear (LinearEquiv.refl ℝ (Dual ℝ 𝒯))
  by_cases hex : ∃ v, HasVelocityAt ET hPT x t v
  · obtain ⟨v, hv⟩ := hex; rw [hv.velocity_eq]
    exact ((hasVelocityAt_map_affineEquiv ET hPT Φ x t v).mpr hv).velocity_eq
  · rw [velocity_eq_zero_of_not_exists hex, map_zero, velocity_eq_zero_of_not_exists]
    rintro ⟨v', hv'⟩; have heqv : TensorProduct.map Φ.linear.toLinearMap LinearMap.id
      (eqv.symm v') = v' := eqv.apply_symm_apply v'
    exact hex ⟨eqv.symm v', (hasVelocityAt_map_affineEquiv ET hPT Φ x t (eqv.symm v')).mp
      (heqv.symm ▸ hv')⟩
theorem velocity_smul {W : Type*} [AddCommGroup W] [Module ℝ W]
    (ET : OneDimEuclideanSpace P𝒯 T) {PT : Set T} (hPT : IsOneDimPosRay PT)
    {c : ℝ} (hc : c ≠ 0) (f : mathsfT → W) (t : mathsfT) :
    velocity ET hPT (fun s ↦ c • f s) t = c • velocity ET hPT f t := by
  let Φ : W ≃ᵃ[ℝ] W := (smulLinearEquiv hc).toAffineEquiv
  have hm := velocity_map_affineEquiv ET hPT Φ f t
  have hsm : TensorProduct.map Φ.linear.toLinearMap (LinearMap.id : Dual ℝ 𝒯 →ₗ[ℝ] Dual ℝ 𝒯) =
      c • LinearMap.id := TensorProduct.ext' fun w g ↦ by
    change (c • w) ⊗ₜ[ℝ] g = c • (w ⊗ₜ[ℝ] g); exact smul_tmul' c w g
  simpa [Φ, hsm] using hm
/-- Behavior of `accelerationOf` under any spatial affine equivalence `φ : A ≃ᵃ[ℝ] A`. -/
theorem accelerationOf_map_spaceEquiv (ET : OneDimEuclideanSpace P𝒯 T) (φ : A ≃ᵃ[ℝ] A)
    (x : mathsfT → A) (t : mathsfT) :
    accelerationOf ET (fun s ↦ φ (x s)) t =
      TensorProduct.map φ.linear.toLinearMap LinearMap.id (accelerationOf ET x t) := by
  obtain ⟨PT, hPT⟩ := exists_timeOrientation ET
  rw [← acceleration_eq_accelerationOf ET hPT, ← acceleration_eq_accelerationOf ET hPT,
    acceleration_def, acceleration_def]
  let e := TensorProduct.congr φ.linear (LinearEquiv.refl ℝ (Dual ℝ 𝒯))
  have hvel : velocity ET hPT (fun s ↦ φ (x s)) = fun s ↦ e.toAffineEquiv (velocity ET hPT x s) :=
    funext fun s ↦ velocity_map_affineEquiv ET hPT φ x s
  have hlin : e.toAffineEquiv.linear = e := rfl
  rw [hvel, velocity_map_affineEquiv ET hPT e.toAffineEquiv, hlin]
  refine TensorProduct.inductionOn
      (velocity (P_sp := V ⊗[ℝ] Dual ℝ 𝒯) ET hPT (velocity ET hPT x) t) ?_ ?_
  · intro w f; refine TensorProduct.inductionOn w ?_ (fun x₁ x₂ hx₁ hx₂ ↦ ?_)
    · intro v g; simp [e, dualSquareToIntPowNegTwo_tmul]
    · simp only [add_tmul, map_add, TensorProduct.map_tmul, LinearMap.id_apply] at hx₁ hx₂ ⊢
      rw [hx₁, hx₂]
  · intro z₁ z₂ hz₁ hz₂; simp [map_add, hz₁, hz₂]
private lemma dimNorm_linearEquiv_of_inner_eq (EV : ThreeDimEuclideanSpace Pℒ V)
    (L : V ≃ₗ[ℝ] V) (hL : ∀ v₁ v₂ : V, EV.inner (L v₁) (L v₂) = EV.inner v₁ v₂) (v : V) :
    EV.dimNorm (L v) = EV.dimNorm v := by
  by_cases hv : v = 0; · simp [hv]
  have hLv : L v ≠ 0 := fun h0 ↦ hv (L.injective (h0.trans (map_zero L).symm))
  rw [EV.dimNorm_of_ne_zero hLv]
  exact sqrtQuantity_eq_of_tmul_self EV.posRay_𝒱 (EV.inner_self_mem (L v) hLv)
    (EV.dimNorm_mem_pos hv) (by rw [EV.dimNorm_tmul_self, hL v v])
private lemma gravAcc_map_spaceEquiv (EV : ThreeDimEuclideanSpace Pℒ V) (hP𝒯 : IsOneDimPosRay P𝒯)
    (hPℳ : IsOneDimPosRay Pℳ) (mass : Particles → {m : ℳ // m ∈ Pℳ}) (φ : A ≃ᵃ[ℝ] A)
    (hφ : ∀ v₁ v₂ : V, EV.inner (φ.linear v₁) (φ.linear v₂) = EV.inner v₁ v₂)
    (Γ : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim) {N : ℕ} (P : Fin N → Particles)
    (x : Fin N → mathsfT → A) (t : mathsfT) (i : Fin N) :
    gravAcc EV hP𝒯 hPℳ mass Γ P (fun j s ↦ φ (x j s)) t i =
      TensorProduct.map φ.linear.toLinearMap LinearMap.id
        (gravAcc EV hP𝒯 hPℳ mass Γ P x t i) := by
  classical
  have huℒ := EV.posRay_𝒱.nonempty.some_mem; have hu𝒯 := hP𝒯.nonempty.some_mem
  have huℳ := hPℳ.nonempty.some_mem
  have hsum : gravSum EV hP𝒯 hPℳ mass P (fun j s ↦ φ (x j s)) t i =
      TensorProduct.map φ.linear.toLinearMap LinearMap.id (gravSum EV hP𝒯 hPℳ mass P x t i) := by
    rw [gravSum_eq_sum_units EV hP𝒯 hPℳ mass huℒ hu𝒯 huℳ,
      gravSum_eq_sum_units EV hP𝒯 hPℳ mass huℒ hu𝒯 huℳ, TensorProduct.map_tmul,
      LinearMap.id_apply, map_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; by_cases hij : x j t = x i t
    · simp only [hij, ↓reduceIte, map_zero]
    · have hφij : φ (x j t) ≠ φ (x i t) := fun h ↦ hij (φ.injective h)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hφij, ite_eq_right_iff.mpr fun h ↦ absurd h hij,
        affineEquiv_vsub, dimNorm_linearEquiv_of_inner_eq EV φ.linear hφ, map_smul]; rfl
  rw [gravAcc_def, gravAcc_def, hsum]
  change (TensorProduct.map LinearMap.id _ ∘ₗ TensorProduct.map φ.linear.toLinearMap LinearMap.id)
      _ = (TensorProduct.map φ.linear.toLinearMap LinearMap.id ∘ₗ
      TensorProduct.map LinearMap.id _) _
  simp [← TensorProduct.map_comp]
private lemma gravAcc_comp_time (EV : ThreeDimEuclideanSpace Pℒ V) (hP𝒯 : IsOneDimPosRay P𝒯)
    (hPℳ : IsOneDimPosRay Pℳ) (mass : Particles → {m : ℳ // m ∈ Pℳ})
    (Γ : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim) {N : ℕ} (P : Fin N → Particles)
    (x : Fin N → mathsfT → A) (f : mathsfT → mathsfT) (t : mathsfT) (i : Fin N) :
    gravAcc EV hP𝒯 hPℳ mass Γ P (fun j s ↦ x j (f s)) t i =
      gravAcc EV hP𝒯 hPℳ mass Γ P x (f t) i := by
  have huℒ := EV.posRay_𝒱.nonempty.some_mem; have hu𝒯 := hP𝒯.nonempty.some_mem
  have huℳ := hPℳ.nonempty.some_mem
  rw [gravAcc_def, gravAcc_def, gravSum_eq_sum_units EV hP𝒯 hPℳ mass huℒ hu𝒯 huℳ,
    gravSum_eq_sum_units EV hP𝒯 hPℳ mass huℒ hu𝒯 huℳ]
end EuclideanSymmetries
section AffineTransport
/-- Every affine equivalence is continuous with respect to `canonicalAffineTopology`. -/
theorem continuous_canonicalAffineEquiv {W₁ P₁ W₂ P₂ : Type*} [AddCommGroup W₁] [Module ℝ W₁]
    [AddTorsor W₁ P₁] [AddCommGroup W₂] [Module ℝ W₂] [AddTorsor W₂ P₂] (Φ : P₁ ≃ᵃ[ℝ] P₂) :
    @Continuous P₁ P₂ (canonicalAffineTopology W₁ P₁) (canonicalAffineTopology W₂ P₂) Φ := by
  let a₀ : P₁ := Classical.arbitrary P₁
  have hcont : @Continuous P₁ P₂ (affineTopology W₁ a₀) (affineTopology W₂ (Φ a₀)) Φ := by
    rw [affineTopology_def, affineTopology_def, continuous_induced_rng]
    have hlin := continuous_linearMap_modTop
      (@IsModuleTopology.mk ℝ _ W₁ _ _ (moduleTopology ℝ W₁) rfl)
      (@IsModuleTopology.mk ℝ _ W₂ _ _ (moduleTopology ℝ W₂) rfl) Φ.linear.toLinearMap
    convert hlin.comp (continuous_induced_dom : @Continuous P₁ W₁
      (.induced (· -ᵥ a₀) (moduleTopology ℝ W₁)) (moduleTopology ℝ W₁) (· -ᵥ a₀)) using 1
    ext p; exact affineEquiv_vsub Φ p a₀
  rwa [← canonicalAffineTopology_eq_affineTopology W₁ a₀,
    ← canonicalAffineTopology_eq_affineTopology W₂ (Φ a₀)] at hcont
/-- Endpoint collision limits are invariant under arbitrary spatial and temporal affine
equivalences. -/
theorem endpointCollision_map_iff {V A T mathsfT V' A' T' mathsfT' : Type*}
    [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
    [AddCommGroup T] [Module ℝ T] [AddTorsor T mathsfT]
    [AddCommGroup V'] [Module ℝ V'] [AddTorsor V' A']
    [AddCommGroup T'] [Module ℝ T'] [AddTorsor T' mathsfT']
    {N : ℕ} (φ : A ≃ᵃ[ℝ] A') (ψ : mathsfT ≃ᵃ[ℝ] mathsfT')
    (I : Set mathsfT) (x : Fin N → mathsfT → A) (t_e : mathsfT) :
    EndpointCollisionAt T' V' (ψ '' I) (fun i s ↦ φ (x i (ψ.symm s))) (ψ t_e) ↔
      EndpointCollisionAt T V I x t_e := by
  let _ : TopologicalSpace A := canonicalAffineTopology V A
  let _ : TopologicalSpace mathsfT := canonicalAffineTopology T mathsfT
  let _ : TopologicalSpace A' := canonicalAffineTopology V' A'
  let _ : TopologicalSpace mathsfT' := canonicalAffineTopology T' mathsfT'
  have hfwd (y : mathsfT → A) (p : A)
      (ht : Tendsto y (affNhdsW T mathsfT t_e I) (affNhds V A p)) :
      Tendsto (fun s ↦ φ (y (ψ.symm s))) (affNhdsW T' mathsfT' (ψ t_e) (ψ '' I))
        (affNhds V' A' (φ p)) := by
    have hcont := ((continuous_canonicalAffineEquiv (W₁ := T') (W₂ := T)
      ψ.symm).continuousWithinAt (x := ψ t_e) (s := ψ '' I)).tendsto_nhdsWithin (t := I)
        fun s ⟨u, hu, h⟩ ↦ by simpa [← h] using hu
    rw [ψ.symm_apply_apply] at hcont
    simpa [Function.comp_def] using
      (((continuous_canonicalAffineEquiv (W₁ := V) (W₂ := V') φ).continuousAt
        (x := p)).tendsto.comp ht).comp hcont
  have hbwd (y : mathsfT → A) (p : A')
      (ht : Tendsto (fun s ↦ φ (y (ψ.symm s))) (affNhdsW T' mathsfT' (ψ t_e) (ψ '' I))
        (affNhds V' A' p)) :
      Tendsto y (affNhdsW T mathsfT t_e I) (affNhds V A (φ.symm p)) := by
    have ht' := (((continuous_canonicalAffineEquiv (W₁ := V') (W₂ := V)
      φ.symm).continuousAt (x := p)).tendsto.comp ht).comp
      (((continuous_canonicalAffineEquiv (W₁ := T) (W₂ := T')
        ψ).continuousWithinAt (x := t_e) (s := I)).tendsto_nhdsWithin (t := ψ '' I)
        fun s hs ↦ ⟨s, hs, rfl⟩)
    simpa [Function.comp_def] using ht'
  simp only [endpointCollisionAt_def]
  exact ⟨fun ⟨i, j, hij, p, hi, hj⟩ ↦ ⟨i, j, hij, φ.symm p, hbwd _ p hi, hbwd _ p hj⟩,
    fun ⟨i, j, hij, p, hi, hj⟩ ↦ ⟨i, j, hij, φ p, hfwd _ p hi, hfwd _ p hj⟩⟩
private lemma isContDiffTrajectoryOn_map_affineEquivs_fwd
    {ℒ 𝒯 ℒ' 𝒯' V A T mathsfT V' A' T' mathsfT' : Type*}
    [AddCommGroup ℒ] [Module ℝ ℒ] [AddCommGroup 𝒯] [Module ℝ 𝒯]
    [AddCommGroup ℒ'] [Module ℝ ℒ'] [AddCommGroup 𝒯'] [Module ℝ 𝒯']
    {Pℒ : Set ℒ} {P𝒯 : Set 𝒯} {Pℒ' : Set ℒ'} {P𝒯' : Set 𝒯'}
    [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
    [AddCommGroup T] [Module ℝ T] [AddTorsor T mathsfT]
    [AddCommGroup V'] [Module ℝ V'] [AddTorsor V' A']
    [AddCommGroup T'] [Module ℝ T'] [AddTorsor T' mathsfT']
    (EV : ThreeDimEuclideanSpace Pℒ V) (ET : OneDimEuclideanSpace P𝒯 T)
    (EV' : ThreeDimEuclideanSpace Pℒ' V') (ET' : OneDimEuclideanSpace P𝒯' T')
    (φ : A ≃ᵃ[ℝ] A') (ψ : mathsfT ≃ᵃ[ℝ] mathsfT')
    (n : WithTop ℕ∞) (I : Set mathsfT) (y : mathsfT → A)
    (hy : IsContDiffTrajectoryOn T V n I y) :
    IsContDiffTrajectoryOn T' V' n (ψ '' I) (fun s ↦ φ (y (ψ.symm s))) := by
  have : FiniteDimensional ℝ V := EV.finiteDimensional_of_pos (by decide)
  have : FiniteDimensional ℝ V' := EV'.finiteDimensional_of_pos (by decide)
  obtain ⟨e, he⟩ := @exists_ne T (Module.nontrivial_of_finrank_eq_succ ET.finrank_V) 0
  let b := Classical.choose
    (EV.exists_orthogonal_basis_of_equal_norm EV.posRay_𝒱.nonempty.some_mem)
  let b' := Classical.choose
    (EV'.exists_orthogonal_basis_of_equal_norm EV'.posRay_𝒱.nonempty.some_mem)
  let t₀ : mathsfT := Classical.arbitrary mathsfT
  let a₀ : A := Classical.arbitrary A
  rw [isContDiffTrajectoryOn_iff ET'.finrank_V (ψ t₀) (φ a₀)
    (ψ.linear.map_ne_zero_iff.mpr he) b']
  rw [isContDiffTrajectoryOn_iff ET.finrank_V t₀ a₀ he b] at hy
  have harg (s : ℝ) : ψ.symm (s • ψ.linear e +ᵥ ψ t₀) = s • e +ᵥ t₀ := by
    rw [← map_smul ψ.linear, ← AffineEquiv.map_vadd, ψ.symm_apply_apply]
  have hdom : {s : ℝ | s • ψ.linear e +ᵥ ψ t₀ ∈ ψ '' I} = {s : ℝ | s • e +ᵥ t₀ ∈ I} := by
    ext s
    simp only [Set.mem_ofPred_eq, ← map_smul ψ.linear, ← AffineEquiv.map_vadd,
      ψ.injective.mem_set_image]
  let L := (b'.equivFun.toLinearMap.comp (φ.linear.toLinearMap.comp
    b.equivFun.symm.toLinearMap)).toContinuousLinearMap
  rw [hdom]
  refine (L.contDiff.comp_contDiffOn hy).congr fun s _ ↦ ?_
  simp [L, harg s, affineEquiv_vsub]
/-- `IsContDiffTrajectoryOn` is invariant under arbitrary spatial and temporal affine
equivalences. -/
theorem isContDiffTrajectoryOn_map_affineEquivs
    {ℒ 𝒯 ℒ' 𝒯' V A T mathsfT V' A' T' mathsfT' : Type*}
    [AddCommGroup ℒ] [Module ℝ ℒ] [AddCommGroup 𝒯] [Module ℝ 𝒯]
    [AddCommGroup ℒ'] [Module ℝ ℒ'] [AddCommGroup 𝒯'] [Module ℝ 𝒯']
    {Pℒ : Set ℒ} {P𝒯 : Set 𝒯} {Pℒ' : Set ℒ'} {P𝒯' : Set 𝒯'}
    [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
    [AddCommGroup T] [Module ℝ T] [AddTorsor T mathsfT]
    [AddCommGroup V'] [Module ℝ V'] [AddTorsor V' A']
    [AddCommGroup T'] [Module ℝ T'] [AddTorsor T' mathsfT']
    (EV : ThreeDimEuclideanSpace Pℒ V) (ET : OneDimEuclideanSpace P𝒯 T)
    (EV' : ThreeDimEuclideanSpace Pℒ' V') (ET' : OneDimEuclideanSpace P𝒯' T')
    (φ : A ≃ᵃ[ℝ] A') (ψ : mathsfT ≃ᵃ[ℝ] mathsfT')
    (n : WithTop ℕ∞) (I : Set mathsfT) (y : mathsfT → A) :
    IsContDiffTrajectoryOn T' V' n (ψ '' I) (fun s ↦ φ (y (ψ.symm s))) ↔
      IsContDiffTrajectoryOn T V n I y := by
  refine ⟨fun h ↦ ?_, isContDiffTrajectoryOn_map_affineEquivs_fwd EV ET EV' ET' φ ψ n I y⟩
  have h' := isContDiffTrajectoryOn_map_affineEquivs_fwd EV' ET' EV ET φ.symm ψ.symm n
    (ψ '' I) (fun s ↦ φ (y (ψ.symm s))) h
  simpa [Set.image_image] using h'
private lemma isOneDimPosRay_image_linearEquiv_aux {W W' : Type*} [AddCommGroup W]
    [Module ℝ W] [AddCommGroup W'] [Module ℝ W'] (e : W ≃ₗ[ℝ] W') {P : Set W}
    (hP : IsOneDimPosRay P) : IsOneDimPosRay (e '' P) := by
  obtain ⟨g, hgP, hg0, hgen⟩ := hP.exists_generator
  refine ⟨by rw [← LinearEquiv.finrank_eq e, hP.finrank_eq_one], e g, ⟨g, hgP, rfl⟩,
    fun h0 ↦ hg0 (e.injective (by simpa using h0)), fun w' ↦ ⟨fun ⟨w, hw, hw'⟩ ↦
      let ⟨c, hc, h⟩ := (hgen w).mp hw; ⟨c, hc, hw' ▸ h ▸ map_smul e c g⟩,
      fun ⟨c, hc, hw'⟩ ↦ ⟨c • g, (hgen _).mpr ⟨c, hc, rfl⟩, by rw [map_smul, ← hw']⟩⟩⟩
/-- Image of an open time interval `openTimeInterval PT a b` under a general affine equivalence
`g : M₁ ≃ᵃ[ℝ] M₂`. -/
theorem openTimeInterval_map_affine {T₁ T₂ M₁ M₂ : Type*} [AddCommGroup T₁] [Module ℝ T₁]
    [AddTorsor T₁ M₁] [AddCommGroup T₂] [Module ℝ T₂] [AddTorsor T₂ M₂] (g : M₁ ≃ᵃ[ℝ] M₂)
    (PT : Set T₁) (a : WithBot M₁) (b : WithTop M₁) :
    g '' openTimeInterval PT a b = openTimeInterval (g.linear '' PT)
      (match a with | ⊥ => ⊥ | (t : M₁) => (g t : WithBot M₂))
      (match b with | ⊤ => ⊤ | (t : M₁) => (g t : WithTop M₂)) := by
  ext s; refine ⟨?_, fun hs ↦ ⟨g.symm s, ?_, g.apply_symm_apply s⟩⟩
  · rintro ⟨t, ht, rfl⟩; simp only [mem_openTimeInterval_iff] at ht ⊢; refine ⟨?_, ?_⟩
    · cases a with | bot => trivial | coe t_a =>
      exact ⟨t -ᵥ t_a, ht.1, (affineEquiv_vsub g t t_a).symm⟩
    · cases b with | top => trivial | coe t_b =>
      exact ⟨t_b -ᵥ t, ht.2, (affineEquiv_vsub g t_b t).symm⟩
  · simp only [mem_openTimeInterval_iff] at hs ⊢; refine ⟨?_, ?_⟩
    · cases a with | bot => trivial | coe t_a =>
      obtain ⟨w, hw, hweq⟩ := hs.1
      rw [← g.apply_symm_apply s, affineEquiv_vsub g (g.symm s) t_a] at hweq
      rwa [g.linear.injective hweq] at hw
    · cases b with | top => trivial | coe t_b =>
      obtain ⟨w, hw, hweq⟩ := hs.2
      rw [← g.apply_symm_apply s, affineEquiv_vsub g t_b (g.symm s)] at hweq
      rwa [g.linear.injective hweq] at hw
private lemma isOpenTimeInterval_map_affineEquiv_fwd
    {T mathsfT T' mathsfT' : Type*}
    [AddCommGroup T] [Module ℝ T] [AddTorsor T mathsfT]
    [AddCommGroup T'] [Module ℝ T'] [AddTorsor T' mathsfT']
    (ψ : mathsfT ≃ᵃ[ℝ] mathsfT') (I : Set mathsfT) (hI : IsOpenTimeInterval T I) :
    IsOpenTimeInterval T' (ψ '' I) := by
  rw [isOpenTimeInterval_def] at hI ⊢
  obtain ⟨PT, hPT, hne, a, b, rfl⟩ := hI
  exact ⟨ψ.linear '' PT, isOneDimPosRay_image_linearEquiv_aux ψ.linear hPT, hne.image ψ,
    _, _, openTimeInterval_map_affine ψ PT a b⟩
/-- `IsOpenTimeInterval` is invariant under arbitrary affine equivalences
`ψ : mathsfT ≃ᵃ[ℝ] mathsfT'`. -/
theorem isOpenTimeInterval_map_affineEquiv {T mathsfT T' mathsfT' : Type*}
    [AddCommGroup T] [Module ℝ T] [AddTorsor T mathsfT]
    [AddCommGroup T'] [Module ℝ T'] [AddTorsor T' mathsfT']
    (ψ : mathsfT ≃ᵃ[ℝ] mathsfT') (I : Set mathsfT) :
    IsOpenTimeInterval T' (ψ '' I) ↔ IsOpenTimeInterval T I := by
  refine ⟨fun h ↦ ?_, isOpenTimeInterval_map_affineEquiv_fwd ψ I⟩
  have h' := isOpenTimeInterval_map_affineEquiv_fwd ψ.symm (ψ '' I) h
  simpa [Set.image_image] using h'
private lemma isMaximalCollisionFree_map_affineEquivs_fwd
    {V A T mathsfT V' A' T' mathsfT' : Type*}
    [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
    [AddCommGroup T] [Module ℝ T] [AddTorsor T mathsfT]
    [AddCommGroup V'] [Module ℝ V'] [AddTorsor V' A']
    [AddCommGroup T'] [Module ℝ T'] [AddTorsor T' mathsfT']
    {N : ℕ} (φ : A ≃ᵃ[ℝ] A') (ψ : mathsfT ≃ᵃ[ℝ] mathsfT')
    (I : Set mathsfT) (x : Fin N → mathsfT → A)
    (hmax : IsMaximalCollisionFree T V I x) :
    IsMaximalCollisionFree T' V' (ψ '' I) (fun i s ↦ φ (x i (ψ.symm s))) := by
  rw [isMaximalCollisionFree_def] at hmax ⊢
  intro PT' hPT' a' b' hI
  have him := openTimeInterval_map_affine ψ.symm PT' a' b'
  rw [← hI, Set.image_image] at him
  simp only [AffineEquiv.symm_apply_apply, Set.image_id'] at him
  obtain ⟨ha, hb⟩ := hmax (ψ.symm.linear '' PT')
    (isOneDimPosRay_image_linearEquiv_aux ψ.symm.linear hPT') _ _ him
  refine ⟨?_, ?_⟩
  · cases a' with
    | bot => trivial
    | coe t_a => simpa using (endpointCollision_map_iff φ ψ I x (ψ.symm t_a)).mpr ha
  · cases b' with
    | top => trivial
    | coe t_b => simpa using (endpointCollision_map_iff φ ψ I x (ψ.symm t_b)).mpr hb
/-- `IsMaximalCollisionFree` is invariant under arbitrary spatial and temporal affine
equivalences `φ : A ≃ᵃ[ℝ] A'` and `ψ : mathsfT ≃ᵃ[ℝ] mathsfT'`. -/
theorem isMaximalCollisionFree_map_affineEquivs
    {V A T mathsfT V' A' T' mathsfT' : Type*}
    [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
    [AddCommGroup T] [Module ℝ T] [AddTorsor T mathsfT]
    [AddCommGroup V'] [Module ℝ V'] [AddTorsor V' A']
    [AddCommGroup T'] [Module ℝ T'] [AddTorsor T' mathsfT']
    {N : ℕ} (φ : A ≃ᵃ[ℝ] A') (ψ : mathsfT ≃ᵃ[ℝ] mathsfT')
    (I : Set mathsfT) (x : Fin N → mathsfT → A) :
    IsMaximalCollisionFree T' V' (ψ '' I) (fun i s ↦ φ (x i (ψ.symm s))) ↔
      IsMaximalCollisionFree T V I x := by
  refine ⟨fun h ↦ ?_, isMaximalCollisionFree_map_affineEquivs_fwd φ ψ I x⟩
  have h' := isMaximalCollisionFree_map_affineEquivs_fwd φ.symm ψ.symm
    (ψ '' I) (fun i s ↦ φ (x i (ψ.symm s))) h
  simpa [Set.image_image] using h'
end AffineTransport
section EuclideanSymmetries
variable {ℒ 𝒯 ℳ : Type u} [AddCommGroup ℒ] [Module ℝ ℒ] [AddCommGroup 𝒯] [Module ℝ 𝒯]
  [AddCommGroup ℳ] [Module ℝ ℳ] {Pℒ : Set ℒ} {P𝒯 : Set 𝒯} {Pℳ : Set ℳ}
  {V A T mathsfT Particles : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
  [AddCommGroup T] [Module ℝ T] [AddTorsor T mathsfT]
/-- Map a function `f` over a lower endpoint `WithBot α`, fixing `⊥`. -/
abbrev mapWithBot {α : Type*} (f : α → α) : WithBot α → WithBot α
  | ⊥ => ⊥ | (x : α) => (f x : WithBot α)
/-- Map a function `f` over an upper endpoint `WithTop α`, fixing `⊤`. -/
abbrev mapWithTop {α : Type*} (f : α → α) : WithTop α → WithTop α
  | ⊤ => ⊤ | (x : α) => (f x : WithTop α)
private lemma affineEquiv_symm_linear_smul (ψ : mathsfT ≃ᵃ[ℝ] mathsfT) {c : ℝ} (hc : c ≠ 0)
    (hlin : ∀ w : T, ψ.linear w = c • w) (w : T) : ψ.symm.linear w = c⁻¹ • w := by
  apply ψ.linear.injective; rw [AffineEquiv.linear_symm, ψ.linear.apply_symm_apply, hlin,
    smul_smul, mul_inv_cancel₀ hc, one_smul]
theorem openTimeInterval_image_timeAffine {PT : Set T} (hPT : IsOneDimPosRay PT)
    (ψ : mathsfT ≃ᵃ[ℝ] mathsfT) {c : ℝ} (hc : c ≠ 0) (hlin : ∀ w : T, ψ.linear w = c • w)
    (a : WithBot mathsfT) (b : WithTop mathsfT) :
    ψ '' openTimeInterval PT a b = openTimeInterval (if 0 < c then PT else -PT)
      (mapWithBot ψ a) (mapWithTop ψ b) := by
  have hpos_iff {d : ℝ} (hd : 0 < d) (w : T) : d • w ∈ PT ↔ w ∈ PT :=
    ⟨fun h ↦ by simpa [smul_smul, inv_mul_cancel₀ hd.ne'] using hPT.smul_mem (inv_pos.mpr hd) h,
      fun h ↦ hPT.smul_mem hd h⟩
  have hmem (w : T) : c • w ∈ (if 0 < c then PT else -PT) ↔ w ∈ PT := by
    split_ifs with hcpos
    · exact hpos_iff hcpos w
    · rw [Set.mem_neg, ← neg_smul]
      exact hpos_iff (neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hcpos) hc)) w
  ext s; refine ⟨?_, fun hs ↦ ⟨ψ.symm s, ?_, ψ.apply_symm_apply s⟩⟩
  · rintro ⟨t, ht, rfl⟩; simp only [mem_openTimeInterval_iff] at ht ⊢; refine ⟨?_, ?_⟩
    · cases a with
      | bot => trivial
      | coe t_a =>
        simpa [affineEquiv_vsub, hlin] using (hmem (t -ᵥ t_a)).mpr ht.1
    · cases b with
      | top => trivial
      | coe t_b =>
        simpa [affineEquiv_vsub, hlin] using (hmem (t_b -ᵥ t)).mpr ht.2
  · simp only [mem_openTimeInterval_iff] at hs ⊢; refine ⟨?_, ?_⟩
    · cases a with | bot => trivial | coe t_a =>
      have h1 : ψ (ψ.symm s) -ᵥ ψ t_a ∈ (if 0 < c then PT else -PT) := by simpa using hs.1
      rw [affineEquiv_vsub, hlin] at h1; exact (hmem _).mp (by simpa using h1)
    · cases b with | top => trivial | coe t_b =>
      have h2 : ψ t_b -ᵥ ψ (ψ.symm s) ∈ (if 0 < c then PT else -PT) := by simpa using hs.2
      rw [affineEquiv_vsub, hlin] at h2; exact (hmem _).mp (by simpa using h2)
private lemma isOpenTimeInterval_image_timeAffine (ET : OneDimEuclideanSpace P𝒯 T)
    (ψ : mathsfT ≃ᵃ[ℝ] mathsfT) {c : ℝ} (hc : c ≠ 0) (hlin : ∀ w : T, ψ.linear w = c • w)
    (I : Set mathsfT) : IsOpenTimeInterval T (ψ '' I) ↔ IsOpenTimeInterval T I := by
  obtain ⟨PT, hPT⟩ := exists_timeOrientation ET
  have fwd : ∀ (f : mathsfT ≃ᵃ[ℝ] mathsfT) (d : ℝ) (_ : d ≠ 0)
      (_ : ∀ w : T, f.linear w = d • w) (J : Set mathsfT),
      IsOpenTimeInterval T J → IsOpenTimeInterval T (f '' J) := by
    intro f d hd hf J hJ; rw [isOpenTimeInterval_iff_of_orient hPT] at hJ
    obtain ⟨hne, a, b, rfl⟩ := hJ; have him := openTimeInterval_image_timeAffine hPT f hd hf a b
    split_ifs at him with hdpos
    · exact (isOpenTimeInterval_iff_of_orient hPT _).mpr ⟨hne.image f, _, _, him⟩
    · exact (isOpenTimeInterval_iff_of_orient hPT.neg _).mpr ⟨hne.image f, _, _, him⟩
  refine ⟨fun h ↦ ?_, fwd ψ c hc hlin I⟩; simpa [Set.image_image] using
    fwd ψ.symm c⁻¹ (inv_ne_zero hc) (affineEquiv_symm_linear_smul ψ hc hlin) (ψ '' I) h
theorem satisfiesGravAxiom_map_affineEquivs_iff
    (EV : ThreeDimEuclideanSpace Pℒ V) (ET : OneDimEuclideanSpace P𝒯 T)
    (hPℳ : IsOneDimPosRay Pℳ) (mass : Particles → {m : ℳ // m ∈ Pℳ})
    (φ : A ≃ᵃ[ℝ] A) (ψ : mathsfT ≃ᵃ[ℝ] mathsfT) {c : ℝ} (hc : c ≠ 0)
    (hlin : ∀ w : T, ψ.linear w = c • w) (Γ : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim)
    {N : ℕ} (P' : Fin N → Particles) (I : Set mathsfT) (x : Fin N → mathsfT → A)
    {heom' : Prop} (heom_iff : (∀ t ∈ I, ∀ i,
        accelerationOf ET (fun s ↦ φ (x i (ψ.symm s))) (ψ t) =
          gravAcc EV ET.posRay_𝒱 hPℳ mass Γ P' (fun j s ↦ φ (x j (ψ.symm s))) (ψ t) i) ↔
      heom') :
    SatisfiesGravAxiom EV ET hPℳ mass Γ ⟨N, P', ψ '' I, fun i s ↦ φ (x i (ψ.symm s))⟩ ↔
      1 < N ∧ IsOpenTimeInterval T I ∧
        (∀ i, IsContDiffTrajectoryOn T V (2 : WithTop ℕ∞) I (x i)) ∧
        (∀ t ∈ I, ∀ i j, i ≠ j → x i t ≠ x j t) ∧ heom' ∧ IsMaximalCollisionFree T V I x := by
  rw [satisfiesGravAxiom_def]; dsimp only
  have hop := isOpenTimeInterval_image_timeAffine ET ψ hc hlin I
  have hreg : (∀ i, IsContDiffTrajectoryOn T V (2 : WithTop ℕ∞) (ψ '' I)
        (fun s ↦ φ (x i (ψ.symm s)))) ↔
      (∀ i, IsContDiffTrajectoryOn T V (2 : WithTop ℕ∞) I (x i)) :=
    forall_congr' fun i ↦ isContDiffTrajectoryOn_map_affineEquivs EV ET EV ET φ ψ 2 I (x i)
  have hcoll : (∀ s ∈ ψ '' I, ∀ i j, i ≠ j → φ (x i (ψ.symm s)) ≠ φ (x j (ψ.symm s))) ↔
      (∀ t ∈ I, ∀ i j, i ≠ j → x i t ≠ x j t) := by
    simp only [Set.forall_mem_image, ψ.symm_apply_apply, φ.injective.ne_iff]
  have heom : (∀ s ∈ ψ '' I, ∀ i, accelerationOf ET (fun r ↦ φ (x i (ψ.symm r))) s =
        gravAcc EV ET.posRay_𝒱 hPℳ mass Γ P' (fun j r ↦ φ (x j (ψ.symm r))) s i) ↔ heom' := by
    simpa only [Set.forall_mem_image] using heom_iff
  have hmax := isMaximalCollisionFree_map_affineEquivs φ ψ I x
  exact and_congr_right fun _ ↦ and_congr hop (and_congr hreg (and_congr hcoll
    (and_congr heom hmax)))
/-- **Spatial Euclidean invariance** (`L1399–1401`): `SatisfiesGravAxiom` is invariant under
every spatial affine isometry `φ : A ≃ᵃ[ℝ] A`. -/
theorem satisfiesGravAxiom_map_spaceEquiv (EV : ThreeDimEuclideanSpace Pℒ V)
    (ET : OneDimEuclideanSpace P𝒯 T) (hPℳ : IsOneDimPosRay Pℳ)
    (mass : Particles → {m : ℳ // m ∈ Pℳ}) (φ : A ≃ᵃ[ℝ] A)
    (hφ : ∀ v₁ v₂ : V, EV.inner (φ.linear v₁) (φ.linear v₂) = EV.inner v₁ v₂)
    (Γ : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim)
    (exp : GravitationalExperiment Particles mathsfT A) :
    SatisfiesGravAxiom EV ET hPℳ mass Γ
        ⟨exp.numParticles, exp.particles, exp.timeDomain, fun i t ↦ φ (exp.trajectory i t)⟩ ↔
      SatisfiesGravAxiom EV ET hPℳ mass Γ exp := by
  rcases exp with ⟨N, P, I, x⟩
  let eqv := TensorProduct.congr φ.linear (LinearEquiv.refl ℝ (intTensorPow 𝒯 (-2)))
  rw [show (⟨N, P, I, fun i t ↦ φ (x i t)⟩ : GravitationalExperiment Particles mathsfT A) =
      ⟨N, P, (AffineEquiv.refl ℝ mathsfT) '' I,
        fun i s ↦ φ (x i ((AffineEquiv.refl ℝ mathsfT).symm s))⟩ by simp]
  rw [satisfiesGravAxiom_map_affineEquivs_iff EV ET hPℳ mass φ (.refl ℝ mathsfT) one_ne_zero
      (fun w ↦ by simp) Γ P I x (heom' := ∀ t ∈ I, ∀ i, accelerationOf ET (x i) t =
        gravAcc EV ET.posRay_𝒱 hPℳ mass Γ P x t i)
      (forall₂_congr fun t _ ↦ forall_congr' fun i ↦ by
        simp only [AffineEquiv.coe_refl, AffineEquiv.symm_refl, id_eq]
        rw [accelerationOf_map_spaceEquiv ET φ, gravAcc_map_spaceEquiv EV ET.posRay_𝒱 hPℳ mass φ hφ]
        exact eqv.injective.eq_iff), satisfiesGravAxiom_def]
/-- Spatial translations leave `SatisfiesGravAxiom` invariant. -/
theorem satisfiesGravAxiom_map_spaceTranslate (EV : ThreeDimEuclideanSpace Pℒ V)
    (ET : OneDimEuclideanSpace P𝒯 T) (hPℳ : IsOneDimPosRay Pℳ)
    (mass : Particles → {m : ℳ // m ∈ Pℳ}) (v₀ : V)
    (Γ : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim)
    (exp : GravitationalExperiment Particles mathsfT A) :
    SatisfiesGravAxiom EV ET hPℳ mass Γ
        ⟨exp.numParticles, exp.particles, exp.timeDomain,
          fun i t ↦ v₀ +ᵥ exp.trajectory i t⟩ ↔
      SatisfiesGravAxiom EV ET hPℳ mass Γ exp :=
  satisfiesGravAxiom_map_spaceEquiv EV ET hPℳ mass (AffineEquiv.constVAdd ℝ A v₀)
    (fun _ _ ↦ rfl) Γ exp
/-- Every Euclidean isometry of the one-dimensional time space acts linearly by `+1` or `-1`. -/
theorem timeEquiv_linear_eq_pos_or_neg (ET : OneDimEuclideanSpace P𝒯 T)
    (ψ : mathsfT ≃ᵃ[ℝ] mathsfT)
    (hψ : ∀ t₁ t₂ : T, ET.inner (ψ.linear t₁) (ψ.linear t₂) = ET.inner t₁ t₂) :
    (∀ w : T, ψ.linear w = w) ∨ (∀ w : T, ψ.linear w = -w) := by
  have : Nontrivial T := Module.nontrivial_of_finrank_eq_succ ET.finrank_V
  obtain ⟨e, he⟩ := exists_ne (0 : T); obtain ⟨c, hc⟩ :=
    exists_smul_eq_of_finrank_eq_one ET.finrank_V he (ψ.linear e)
  have hlin (w : T) : ψ.linear w = c • w := by
    obtain ⟨d, rfl⟩ := exists_smul_eq_of_finrank_eq_one ET.finrank_V he w
    rw [map_smul, ← hc, smul_comm]
  have hcc : c * c = 1 := by
    have hee := hψ e e; simp only [hlin, map_smul, LinearMap.smul_apply, smul_smul] at hee
    exact smul_left_injective ℝ ((ET.inner_self_eq_zero_iff).not.mpr he)
      (hee.trans (one_smul ℝ _).symm)
  rcases mul_self_eq_one_iff.mp hcc with rfl | rfl
  · left; intro w; rw [hlin w, one_smul]
  · right; intro w; rw [hlin w, neg_one_smul]
theorem hasDerivAt_smul_arg {W P_sp : Type*} [AddCommGroup W] [Module ℝ W]
    [AddTorsor W P_sp] (y : mathsfT → P_sp) (t : mathsfT) (u : T) (φ : W →ₗ[ℝ] ℝ)
    {k w : ℝ} (hk : k ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ φ (y ((k * s) • u +ᵥ t) -ᵥ y t)) (k * w) 0 ↔
      HasDerivAt (fun s : ℝ ↦ φ (y (s • u +ᵥ t) -ᵥ y t)) w 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 : HasDerivAt (fun s : ℝ ↦ φ (y ((k * s) • u +ᵥ t) -ᵥ y t)) (k * w) (k⁻¹ * 0) := by
      simpa using h
    convert h0.comp 0 (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul k⁻¹) using 1
    · ext s; simp [mul_inv_cancel_left₀ hk]
    · field_simp [hk]
  · have h0 : HasDerivAt (fun s : ℝ ↦ φ (y (s • u +ᵥ t) -ᵥ y t)) w (k * 0) := by simpa using h
    convert h0.comp 0 (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul k) using 1
    · ext s; simp
    · exact mul_comm k w
private lemma hasVelocityAt_comp_timeAffine {W P_sp : Type*} [AddCommGroup W] [Module ℝ W]
    [AddTorsor W P_sp] (ET : OneDimEuclideanSpace P𝒯 T) {PT : Set T} (hPT : IsOneDimPosRay PT)
    (ψ : mathsfT ≃ᵃ[ℝ] mathsfT) {c : ℝ} (hc : c ≠ 0) (hlin : ∀ w : T, ψ.linear w = c • w)
    (x : mathsfT → P_sp) (t : mathsfT) (v : W ⊗[ℝ] Dual ℝ 𝒯) :
    HasVelocityAt ET hPT (fun s ↦ x (ψ.symm s)) (ψ t) v ↔
      HasVelocityAt ET hPT x t (c • v) := by
  have harg (u : T) (s : ℝ) : ψ.symm (s • u +ᵥ ψ t) = (c⁻¹ * s) • u +ᵥ t := by
    apply ψ.injective; rw [ψ.apply_symm_apply, AffineEquiv.map_vadd, hlin, smul_smul,
      mul_inv_cancel_left₀ hc]
  simp only [hasVelocityAt_def, harg, ψ.symm_apply_apply]; refine forall₃_congr fun u𝒯 hu𝒯 φ ↦ ?_
  have h0 := hasDerivAt_smul_arg x t (unitTimeVec ET hPT hu𝒯) φ (inv_ne_zero hc)
    (w := c * φ ((velUnitEquiv W ET.posRay_𝒱 hu𝒯).symm v))
  rw [inv_mul_cancel_left₀ hc] at h0; simpa only [map_smul, smul_eq_mul] using h0
private lemma velocity_comp_timeAffine {W P_sp : Type*} [AddCommGroup W] [Module ℝ W]
    [AddTorsor W P_sp] (ET : OneDimEuclideanSpace P𝒯 T) {PT : Set T} (hPT : IsOneDimPosRay PT)
    (ψ : mathsfT ≃ᵃ[ℝ] mathsfT) {c : ℝ} (hc : c ≠ 0) (hlin : ∀ w : T, ψ.linear w = c • w)
    (x : mathsfT → P_sp) (t : mathsfT) :
    velocity ET hPT (fun s ↦ x (ψ.symm s)) (ψ t) = c⁻¹ • velocity ET hPT x t := by
  classical by_cases hex : ∃ v, HasVelocityAt ET hPT x t v
  · obtain ⟨v, hv⟩ := hex; rw [hv.velocity_eq]
    exact ((hasVelocityAt_comp_timeAffine ET hPT ψ hc hlin x t (c⁻¹ • v)).mpr
      (by rwa [smul_smul, mul_inv_cancel₀ hc, one_smul])).velocity_eq
  · rw [velocity_eq_zero_of_not_exists hex, smul_zero,
      velocity_eq_zero_of_not_exists (x := fun s ↦ x (ψ.symm s)) (t := ψ t)]
    rintro ⟨v, hv⟩; exact hex ⟨c • v, (hasVelocityAt_comp_timeAffine ET hPT ψ hc hlin x t v).mp hv⟩
/-- Under a time-reflection affine equivalence (`ψ.linear = -id`), `velocity` reverses sign,
matching the velocity under reversed time orientation `PT.neg` (`L1325–1328`, `L1401–1402`). -/
theorem velocity_comp_timeReflection {W P_sp : Type*} [AddCommGroup W] [Module ℝ W]
    [AddTorsor W P_sp] (ET : OneDimEuclideanSpace P𝒯 T) {PT : Set T} (hPT : IsOneDimPosRay PT)
    (ψ : mathsfT ≃ᵃ[ℝ] mathsfT) (hlin : ∀ w : T, ψ.linear w = -w) (x : mathsfT → P_sp)
    (t : mathsfT) :
    velocity ET hPT (fun s ↦ x (ψ.symm s)) (ψ t) = -velocity ET hPT x t ∧
      velocity ET hPT (fun s ↦ x (ψ.symm s)) (ψ t) = velocity ET hPT.neg x t := by
  have h1 := velocity_comp_timeAffine ET hPT ψ (neg_ne_zero.mpr one_ne_zero)
    (fun w ↦ by rw [hlin w, neg_one_smul]) x t
  rw [inv_neg, inv_one, neg_one_smul] at h1; exact ⟨h1,
    h1.trans (velocity_neg_orient ET hPT x t).symm⟩
theorem accelerationOf_comp_timeAffine (ET : OneDimEuclideanSpace P𝒯 T)
    (ψ : mathsfT ≃ᵃ[ℝ] mathsfT) {c : ℝ} (hc : c ≠ 0) (hlin : ∀ w : T, ψ.linear w = c • w)
    (x : mathsfT → A) (t : mathsfT) :
    accelerationOf ET (fun s ↦ x (ψ.symm s)) (ψ t) = (c ^ (-2 : ℤ)) • accelerationOf ET x t := by
  obtain ⟨PT, hPT⟩ := exists_timeOrientation ET
  rw [← acceleration_eq_accelerationOf ET hPT, ← acceleration_eq_accelerationOf ET hPT,
    acceleration_def, acceleration_def]
  have hvel : velocity ET hPT (fun s ↦ x (ψ.symm s)) =
      fun s ↦ c⁻¹ • velocity ET hPT x (ψ.symm s) := funext fun s ↦ by
    conv_lhs => rw [← ψ.apply_symm_apply s]
    exact velocity_comp_timeAffine ET hPT ψ hc hlin x (ψ.symm s)
  rw [hvel, velocity_smul ET hPT (inv_ne_zero hc),
    velocity_comp_timeAffine ET hPT ψ hc hlin (velocity ET hPT x) t, map_smul, map_smul,
    smul_smul, zpow_neg, zpow_two, mul_inv]
/-- **Time-reversal and time-translation invariance of `accelerationOf`** (`L1334–1335`,
`L1401–1402`). -/
theorem accelerationOf_comp_timeEquiv (ET : OneDimEuclideanSpace P𝒯 T) (ψ : mathsfT ≃ᵃ[ℝ] mathsfT)
    (hψ : ∀ t₁ t₂ : T, ET.inner (ψ.linear t₁) (ψ.linear t₂) = ET.inner t₁ t₂)
    (x : mathsfT → A) (t : mathsfT) :
    accelerationOf ET (fun s ↦ x (ψ.symm s)) (ψ t) = accelerationOf ET x t := by
  rcases timeEquiv_linear_eq_pos_or_neg ET ψ hψ with hpos | hneg
  · simpa using accelerationOf_comp_timeAffine ET ψ one_ne_zero
      (fun w ↦ by rw [hpos w, one_smul]) x t
  · simpa using accelerationOf_comp_timeAffine ET ψ (neg_ne_zero.mpr one_ne_zero)
      (fun w ↦ by rw [hneg w, neg_one_smul]) x t
/-- **Temporal Euclidean invariance** (`L1401–1402`): `SatisfiesGravAxiom` is invariant under
every temporal affine isometry `ψ : mathsfT ≃ᵃ[ℝ] mathsfT`, including time translations and time
reflections. -/
theorem satisfiesGravAxiom_map_timeEquiv (EV : ThreeDimEuclideanSpace Pℒ V)
    (ET : OneDimEuclideanSpace P𝒯 T) (hPℳ : IsOneDimPosRay Pℳ)
    (mass : Particles → {m : ℳ // m ∈ Pℳ}) (ψ : mathsfT ≃ᵃ[ℝ] mathsfT)
    (hψ : ∀ t₁ t₂ : T, ET.inner (ψ.linear t₁) (ψ.linear t₂) = ET.inner t₁ t₂)
    (Γ : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim)
    (exp : GravitationalExperiment Particles mathsfT A) :
    SatisfiesGravAxiom EV ET hPℳ mass Γ
        ⟨exp.numParticles, exp.particles, ψ '' exp.timeDomain,
          fun i t ↦ exp.trajectory i (ψ.symm t)⟩ ↔
      SatisfiesGravAxiom EV ET hPℳ mass Γ exp := by
  rcases exp with ⟨N, P, I, x⟩; dsimp only
  obtain ⟨c, hc, hlin⟩ : ∃ c : ℝ, c ≠ 0 ∧ ∀ w : T, ψ.linear w = c • w := by
    rcases timeEquiv_linear_eq_pos_or_neg ET ψ hψ with hpos | hneg
    · exact ⟨1, one_ne_zero, fun w ↦ by rw [hpos w, one_smul]⟩
    · exact ⟨-1, neg_ne_zero.mpr one_ne_zero, fun w ↦ by rw [hneg w, neg_one_smul]⟩
  change SatisfiesGravAxiom EV ET hPℳ mass Γ
      ⟨N, P, ψ '' I, fun i s ↦ (AffineEquiv.refl ℝ A) (x i (ψ.symm s))⟩ ↔ _
  rw [satisfiesGravAxiom_map_affineEquivs_iff EV ET hPℳ mass (.refl ℝ A) ψ hc hlin Γ P I x
      (forall₂_congr fun t _ ↦ forall_congr' fun i ↦ by
        simp only [AffineEquiv.coe_refl, id_eq]
        rw [accelerationOf_comp_timeEquiv ET ψ hψ, gravAcc_comp_time, ψ.symm_apply_apply]),
    satisfiesGravAxiom_def]
/-- Time reflections `AffineEquiv.pointReflection t₀` preserve `SatisfiesGravAxiom`. -/
theorem satisfiesGravAxiom_map_timeReflection (EV : ThreeDimEuclideanSpace Pℒ V)
    (ET : OneDimEuclideanSpace P𝒯 T) (hPℳ : IsOneDimPosRay Pℳ)
    (mass : Particles → {m : ℳ // m ∈ Pℳ}) (t₀ : mathsfT)
    (Γ : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim)
    (exp : GravitationalExperiment Particles mathsfT A) :
    SatisfiesGravAxiom EV ET hPℳ mass Γ
        ⟨exp.numParticles, exp.particles, (AffineEquiv.pointReflection ℝ t₀) '' exp.timeDomain,
          fun i t ↦ exp.trajectory i ((AffineEquiv.pointReflection ℝ t₀).symm t)⟩ ↔
      SatisfiesGravAxiom EV ET hPℳ mass Γ exp :=
  satisfiesGravAxiom_map_timeEquiv EV ET hPℳ mass (AffineEquiv.pointReflection ℝ t₀)
    (fun t₁ t₂ ↦ by
      have hl (w : T) : (AffineEquiv.pointReflection ℝ t₀).linear w = -w := by
        rw [← vadd_vsub ((AffineEquiv.pointReflection ℝ t₀).linear w)
            ((AffineEquiv.pointReflection ℝ t₀) t₀), ← AffineEquiv.map_vadd,
          AffineEquiv.pointReflection_apply, AffineEquiv.pointReflection_apply, vsub_self,
          zero_vadd, vsub_vadd_eq_vsub_sub, vsub_self, zero_sub, vadd_vsub]
      simp [hl]) Γ exp
end EuclideanSymmetries
end Papers.arxiv_2404_19305
