module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Soumitra Ghara, Surjit Kumar, and Shailesh
Trivedi, "A short note on similarity of operator-valued multishifts", arXiv:2401.12144 (v1),
https://arxiv.org/abs/2401.12144. Original paper copyright (c) 2024 Soumitra Ghara, Surjit Kumar,
and Shailesh Trivedi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2401_12144/README.md.
-/

public import Papers.arxiv_2401_12144.DiagonalKernel

/-!
# Holomorphic Reproducing Kernel Hilbert Spaces and $\mathcal{U}(d)$-Homogeneity

Concrete holomorphic reproducing kernel Hilbert space realization `DiagonalHolomorphicRKHS`,
Moore–Aronszajn transfer of holomorphicity and polynomial density to arbitrary `RKHS` realizations
with diagonal kernel `diagonalKernel Ω C`, boundedness and unitary equivalence of coordinate
multiplication tuples $\mathscr{M}_z$ with $\mathcal{H}^2(\mathscr{B})$ ($B_\alpha =
C_\alpha^{-1/2}$), and $\mathcal{U}(d)$-homogeneity from $\mathcal{U}(d)$-quasi-invariance on the
open unit ball $\mathbb{B}_d$, corresponding to Section 3 of Ghara–Kumar–Trivedi
(`arXiv:2401.12144v1`).

## Main declarations

* **Concrete diagonal holomorphic model (`RKHS`)**:
  - `RKHS.DiagonalHolomorphicRKHS`, `RKHS.DiagonalHolomorphicRKHS.toWeightedFormalSeries`,
    `RKHS.DiagonalHolomorphicRKHS.instRKHSDiagonalHolomorphicRKHS`,
    `RKHS.DiagonalHolomorphicRKHS.apply_eq_evalPowerSeries`, `RKHS.kernel_diagonalHolomorphicRKHS`:
    concrete `RKHS` realization of $E$-valued holomorphic functions on $\Omega$ with reproducing
    kernel `diagonalKernel Ω C`.
* **Moore–Aronszajn transfer and polynomial density (`RKHS`)**:
  - `RKHS.diagonalSeriesEquiv`, `RKHS.evalPowerSeries_diagonalSeriesEquiv`,
    `RKHS.exists_differentiableOn_eq_of_diagonalKernel`, `RKHS.polynomialSubmodule`,
    `RKHS.polynomialSubmodule_topologicalClosure_of_diagonalKernel`: unitary identification with
    $\mathcal{H}^2(\mathscr{B})$, holomorphicity of every element, and density of $E$-valued
    polynomials.
* **Coordinate multiplication tuples (`RKHS`)**:
  - `RKHS.HasBoundedCoordMul`, `RKHS.coordMulTuple`, `RKHS.coordMulTuple_apply`,
    `RKHS.coordMulTuple_eq`, `RKHS.commute_coordMulTuple`,
    `RKHS.hasBoundedCoordMul_iff_isBoundedCoordMul`,
    `RKHS.areUnitarilyEquivalentTuple_coordMulTuple_diagonalKernel`: coordinate multiplication tuple
    $\mathscr{M}_z$, boundedness characterization, and unitary equivalence with $\mathscr{M}_z$ on
    $\mathcal{H}^2(\mathscr{B})$.
* **$\mathcal{U}(d)$-homogeneity on the open unit ball (`RKHS`)**:
  - `RKHS.IsUnitaryHomogeneous`, `RKHS.IsUnitaryHomogeneous.of_areUnitarilyEquivalentTuple`,
    `RKHS.IsUnitaryQuasiInvariantKernel`,
    `RKHS.isUnitaryHomogeneous_of_isUnitaryQuasiInvariantKernel`: $\mathcal{U}(d)$-homogeneity of
    operator tuples and deduction from $\mathcal{U}(d)$-quasi-invariance of the reproducing kernel.

## Source correspondence

* `main.tex` (`arXiv:2401.12144v1`, Section 3):
  - Lines 313–321 (holomorphic `RKHS` model, polynomial density, and unitary equivalence of
    $\mathscr{M}_z$ on $\mathcal{H}(\kappa)$ with $\mathcal{H}^2(\mathscr{B})$):
    `RKHS.DiagonalHolomorphicRKHS`, `RKHS.kernel_diagonalHolomorphicRKHS`,
    `RKHS.diagonalSeriesEquiv`, `RKHS.exists_differentiableOn_eq_of_diagonalKernel`,
    `RKHS.polynomialSubmodule_topologicalClosure_of_diagonalKernel`,
    `RKHS.hasBoundedCoordMul_iff_isBoundedCoordMul`,
    `RKHS.areUnitarilyEquivalentTuple_coordMulTuple_diagonalKernel`.
  - Lines 476–482 ($\mathcal{U}(d)$-homogeneous multiplication tuples and quasi-invariant kernels
    on the open unit ball $\mathbb{B}_d$):
    `RKHS.IsUnitaryHomogeneous`, `RKHS.IsUnitaryQuasiInvariantKernel`,
    `RKHS.isUnitaryHomogeneous_of_isUnitaryQuasiInvariantKernel`.
-/

public section

noncomputable section

open Filter Finset
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace MatrixOrder Topology

namespace Papers.arxiv_2401_12144

open Papers.arxiv_2401_12144.InnerProductSpace

namespace RKHS

section DiagonalHolomorphicModel

/-- Concrete reproducing kernel Hilbert space realization $\mathcal{H}(\kappa)$ of $E$-valued
holomorphic functions on $\Omega$ for a convergent positive invertible diagonal kernel
$\kappa(z, w) = \sum_{\alpha \in \mathbb{N}^d} C_\alpha z^\alpha \bar{w}^\alpha$. -/
@[ext]
structure DiagonalHolomorphicRKHS {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (Ω : Set (EuclideanSpace ℂ (Fin d)))
    (C : (Fin d → ℕ) → (E ≃L[ℂ] E))
    (hconv : IsConvergentDiagonalKernel Ω C)
    (hpos : ∀ α, (C α : E →L[ℂ] E).IsPositive) where
  /-- The underlying weighted formal power series in $\mathcal{H}^2(\mathscr{B})$ with
  $B_\alpha = C_\alpha^{-1/2}$. -/
  toSeries : WeightedFormalSeries (invSqrtWeights C hpos)

namespace DiagonalHolomorphicRKHS

section Instances

variable {d : ℕ} {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {Ω : Set (EuclideanSpace ℂ (Fin d))}
  {C : (Fin d → ℕ) → (E ≃L[ℂ] E)}
  {hconv : IsConvergentDiagonalKernel Ω C}
  {hpos : ∀ α, (C α : E →L[ℂ] E).IsPositive}

theorem toSeries_injective :
    Function.Injective (DiagonalHolomorphicRKHS.toSeries (Ω := Ω) (C := C)
      (hconv := hconv) (hpos := hpos)) :=
  fun _ _ h ↦ DiagonalHolomorphicRKHS.ext h

instance : Zero (DiagonalHolomorphicRKHS Ω C hconv hpos) := ⟨⟨0⟩⟩
instance : Add (DiagonalHolomorphicRKHS Ω C hconv hpos) := ⟨fun f g ↦ ⟨f.toSeries + g.toSeries⟩⟩
instance : Neg (DiagonalHolomorphicRKHS Ω C hconv hpos) := ⟨fun f ↦ ⟨-f.toSeries⟩⟩
instance : Sub (DiagonalHolomorphicRKHS Ω C hconv hpos) := ⟨fun f g ↦ ⟨f.toSeries - g.toSeries⟩⟩
instance : SMul ℂ (DiagonalHolomorphicRKHS Ω C hconv hpos) := ⟨fun c f ↦ ⟨c • f.toSeries⟩⟩
instance : SMul ℕ (DiagonalHolomorphicRKHS Ω C hconv hpos) := ⟨fun n f ↦ ⟨n • f.toSeries⟩⟩
instance : SMul ℤ (DiagonalHolomorphicRKHS Ω C hconv hpos) := ⟨fun z f ↦ ⟨z • f.toSeries⟩⟩

@[simp] theorem zero_toSeries :
    (0 : DiagonalHolomorphicRKHS Ω C hconv hpos).toSeries = 0 := rfl
@[simp] theorem add_toSeries (f g : DiagonalHolomorphicRKHS Ω C hconv hpos) :
    (f + g).toSeries = f.toSeries + g.toSeries := rfl
@[simp] theorem neg_toSeries (f : DiagonalHolomorphicRKHS Ω C hconv hpos) :
    (-f).toSeries = -f.toSeries := rfl
@[simp] theorem sub_toSeries (f g : DiagonalHolomorphicRKHS Ω C hconv hpos) :
    (f - g).toSeries = f.toSeries - g.toSeries := rfl
@[simp] theorem smul_toSeries (c : ℂ) (f : DiagonalHolomorphicRKHS Ω C hconv hpos) :
    (c • f).toSeries = c • f.toSeries := rfl

instance : AddCommGroup (DiagonalHolomorphicRKHS Ω C hconv hpos) :=
  fast_instance% toSeries_injective.addCommGroup DiagonalHolomorphicRKHS.toSeries
    zero_toSeries add_toSeries neg_toSeries sub_toSeries (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module ℂ (DiagonalHolomorphicRKHS Ω C hconv hpos) :=
  fast_instance% toSeries_injective.module ℂ
    { toFun := DiagonalHolomorphicRKHS.toSeries
      map_zero' := zero_toSeries
      map_add' := add_toSeries }
    smul_toSeries

/-- Underlying $\mathbb{C}$-linear equivalence between `DiagonalHolomorphicRKHS Ω C hconv hpos`
and `WeightedFormalSeries (invSqrtWeights C hpos)`. -/
@[expose]
def toSeriesLin :
    DiagonalHolomorphicRKHS Ω C hconv hpos ≃ₗ[ℂ]
      WeightedFormalSeries (invSqrtWeights C hpos) where
  toFun := DiagonalHolomorphicRKHS.toSeries
  invFun := DiagonalHolomorphicRKHS.mk
  map_add' _ _ := rfl
  map_smul' c f := by simp [RingHom.id_apply]
  left_inv _ := rfl
  right_inv _ := rfl

instance : NormedAddCommGroup (DiagonalHolomorphicRKHS Ω C hconv hpos) :=
  fast_instance% NormedAddCommGroup.induced (DiagonalHolomorphicRKHS Ω C hconv hpos)
    (WeightedFormalSeries (invSqrtWeights C hpos))
    toSeriesLin.toAddMonoidHom toSeriesLin.injective

instance : NormedSpace ℂ (DiagonalHolomorphicRKHS Ω C hconv hpos) where
  norm_smul_le c f := by
    change ‖c • f.toSeries‖ ≤ ‖c‖ * ‖f.toSeries‖
    exact norm_smul_le c f.toSeries

instance : InnerProductSpace ℂ (DiagonalHolomorphicRKHS Ω C hconv hpos) where
  inner f g := ⟪f.toSeries, g.toSeries⟫_ℂ
  norm_sq_eq_re_inner f := norm_sq_eq_re_inner (𝕜 := ℂ) f.toSeries
  conj_inner_symm f g := inner_conj_symm (𝕜 := ℂ) f.toSeries g.toSeries
  add_left f₁ f₂ g := inner_add_left (𝕜 := ℂ) f₁.toSeries f₂.toSeries g.toSeries
  smul_left f g c := inner_smul_left (𝕜 := ℂ) f.toSeries g.toSeries c

/-- Canonical linear isometric equivalence between `DiagonalHolomorphicRKHS Ω C hconv hpos` and
`WeightedFormalSeries (invSqrtWeights C hpos)`. -/
@[expose]
def toWeightedFormalSeries :
    DiagonalHolomorphicRKHS Ω C hconv hpos ≃ₗᵢ[ℂ]
      WeightedFormalSeries (invSqrtWeights C hpos) where
  __ := toSeriesLin
  norm_map' _ := rfl

@[simp]
theorem toWeightedFormalSeries_apply (f : DiagonalHolomorphicRKHS Ω C hconv hpos) :
    toWeightedFormalSeries f = f.toSeries := rfl

@[simp]
theorem toWeightedFormalSeries_symm_apply
    (f : WeightedFormalSeries (invSqrtWeights C hpos)) :
    (toWeightedFormalSeries (Ω := Ω) (C := C) (hconv := hconv) (hpos := hpos)).symm f =
      ⟨f⟩ := rfl

instance : CompleteSpace (DiagonalHolomorphicRKHS Ω C hconv hpos) :=
  (toWeightedFormalSeries (Ω := Ω) (C := C) (hconv := hconv)
    (hpos := hpos)).toIsometryEquiv.completeSpace

end Instances

section RKHSInstance

variable {d : ℕ} {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (Ω : Set (EuclideanSpace ℂ (Fin d)))
  [Fact (IsOpen Ω)] [Fact ((0 : EuclideanSpace ℂ (Fin d)) ∈ Ω)]
  (C : (Fin d → ℕ) → (E ≃L[ℂ] E))
  (hconv : IsConvergentDiagonalKernel Ω C)
  (hpos : ∀ α, (C α : E →L[ℂ] E).IsPositive)

/-- Bounded point-evaluation functional at `z : ↥Ω` on `DiagonalHolomorphicRKHS Ω C hconv hpos`. -/
@[expose]
def evalAt (z : ↥Ω) : DiagonalHolomorphicRKHS Ω C hconv hpos →L[ℂ] E :=
  let K : ℝ :=
    (exists_norm_evalPowerSeries_le (Fact.out : IsOpen Ω) hconv hpos z.2).choose
  have hK : 0 ≤ K ∧ ∀ f : WeightedFormalSeries (invSqrtWeights C hpos),
      ‖evalPowerSeries f z.1‖ ≤ K * ‖f‖ :=
    (exists_norm_evalPowerSeries_le (Fact.out : IsOpen Ω) hconv hpos z.2).choose_spec
  LinearMap.mkContinuous
    { toFun := fun f ↦ evalPowerSeries f.toSeries z.1
      map_add' := fun f₁ f₂ ↦
        evalPowerSeries_add (Fact.out : IsOpen Ω) hconv hpos f₁.toSeries f₂.toSeries z.2
      map_smul' := fun c f ↦
        evalPowerSeries_smul (Fact.out : IsOpen Ω) hconv hpos c f.toSeries z.2 }
    K fun f ↦ hK.2 f.toSeries

/-- `DiagonalHolomorphicRKHS Ω C hconv hpos` is a reproducing kernel Hilbert space over `↥Ω`
with `E`-valued functions given by `evalPowerSeries`. -/
instance instRKHSDiagonalHolomorphicRKHS :
    RKHS ℂ (DiagonalHolomorphicRKHS Ω C hconv hpos) (↥Ω) E where
  coeCLM := ContinuousLinearMap.pi (evalAt Ω C hconv hpos)
  coeCLM_injective := by
    refine (injective_iff_map_eq_zero _).mpr fun f hf ↦ ?_
    have hpt : ∀ z ∈ Ω, evalPowerSeries f.toSeries z = 0 := fun z hz ↦ by
      simpa [evalAt] using congrFun hf ⟨z, hz⟩
    exact DiagonalHolomorphicRKHS.ext
      (eq_zero_of_evalPowerSeries_eq_zero (Fact.out : IsOpen Ω)
        (Fact.out : (0 : EuclideanSpace ℂ (Fin d)) ∈ Ω) hconv hpos hpt)

variable {Ω C hconv hpos}

@[simp]
theorem apply_eq_evalPowerSeries (f : DiagonalHolomorphicRKHS Ω C hconv hpos) (z : ↥Ω) :
    f z = evalPowerSeries f.toSeries z.1 := rfl

end RKHSInstance

end DiagonalHolomorphicRKHS

end DiagonalHolomorphicModel

/-- The submodule of $E$-valued polynomial functions $z \mapsto z^\alpha x$ inside a reproducing
kernel Hilbert space `H` over `↥Ω`. -/
@[expose]
def polynomialSubmodule {d : ℕ} (Ω : Set (EuclideanSpace ℂ (Fin d)))
    (E H : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [RKHS ℂ H (↥Ω) E] : Submodule ℂ H :=
  Submodule.span ℂ
    { f : H | ∃ (α : Fin d → ℕ) (x : E), ∀ z : ↥Ω, f z = (multiIndexMonomial z.1 α) • x }

section Transfer

variable {d : ℕ} {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The reproducing kernel of `DiagonalHolomorphicRKHS Ω C hconv hpos` equals `diagonalKernel Ω C`.
-/
@[simp]
theorem kernel_diagonalHolomorphicRKHS
    (Ω : Set (EuclideanSpace ℂ (Fin d)))
    [Fact (IsOpen Ω)] [Fact ((0 : EuclideanSpace ℂ (Fin d)) ∈ Ω)]
    (C : (Fin d → ℕ) → (E ≃L[ℂ] E))
    (hconv : IsConvergentDiagonalKernel Ω C)
    (hpos : ∀ α, (C α : E →L[ℂ] E).IsPositive) :
    RKHS.kernel (DiagonalHolomorphicRKHS Ω C hconv hpos) = diagonalKernel Ω C := by
  let B := invSqrtWeights C hpos
  have hker_mem : ∀ (w : ↥Ω) (v : E),
      Memℓp (fun α : Fin d → ℕ ↦ B α (star (multiIndexMonomial w.1 α) • C α v)) 2 := by
    intro w v
    have hsumOp : Summable fun α : Fin d → ℕ ↦
        (multiIndexMonomial w.1 α * star (multiIndexMonomial w.1 α)) • (C α : E →L[ℂ] E) :=
      hconv w.1 w.2 w.1 w.2
    have hsumApply : Summable fun α : Fin d → ℕ ↦
        ((multiIndexMonomial w.1 α * star (multiIndexMonomial w.1 α)) •
          (C α : E →L[ℂ] E)) v :=
      (hsumOp.hasSum.map (ContinuousLinearMap.apply ℂ E v).toLinearMap
        (ContinuousLinearMap.apply ℂ E v).continuous).summable
    have hsumInner : Summable fun α : Fin d → ℕ ↦
        RCLike.re ⟪v, ((multiIndexMonomial w.1 α * star (multiIndexMonomial w.1 α)) •
          (C α : E →L[ℂ] E)) v⟫_ℂ :=
      (hsumApply.map (innerSL ℂ v).toLinearMap (innerSL ℂ v).continuous).map
        Complex.reCLM.toLinearMap Complex.reCLM.continuous
    have hnorm_sq : ∀ α : Fin d → ℕ,
        ‖B α (star (multiIndexMonomial w.1 α) • C α v)‖ ^ 2 =
          RCLike.re ⟪v, ((multiIndexMonomial w.1 α * star (multiIndexMonomial w.1 α)) •
            (C α : E →L[ℂ] E)) v⟫_ℂ := fun α ↦ by
      have hBC : B α (C α v) = (B α).symm v := invSqrtWeights_apply_coe C hpos α v
      have hB_norm : ‖B α (star (multiIndexMonomial w.1 α) • C α v)‖ ^ 2 =
          ‖multiIndexMonomial w.1 α‖ ^ 2 * ‖(B α).symm v‖ ^ 2 := by
        rw [map_smul, hBC, norm_smul, norm_star, mul_pow]
      have hC_inner : ⟪v, (C α : E →L[ℂ] E) v⟫_ℂ = ((‖(B α).symm v‖ ^ 2 : ℝ) : ℂ) := by
        have hsq := invSqrtWeights_symm_comp_self C hpos α
        have hadj := adjoint_invSqrtWeights_symm C hpos α
        calc ⟪v, (C α : E →L[ℂ] E) v⟫_ℂ
            = ⟪v, ((B α).symm : E →L[ℂ] E) ((B α).symm v)⟫_ℂ := by
                rw [← hsq]; rfl
          _ = ⟪((B α).symm : E →L[ℂ] E).adjoint v, (B α).symm v⟫_ℂ :=
              (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
          _ = ⟪(B α).symm v, (B α).symm v⟫_ℂ := by rw [hadj]; rfl
          _ = ((‖(B α).symm v‖ ^ 2 : ℝ) : ℂ) := by
              rw [inner_self_eq_norm_sq_to_K]; norm_cast
      have hmon_mul : multiIndexMonomial w.1 α * star (multiIndexMonomial w.1 α) =
          ((‖multiIndexMonomial w.1 α‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [hB_norm, smul_apply, inner_smul_right, hmon_mul, hC_inner]
      norm_cast
    have hsum_sq : Summable fun α : Fin d → ℕ ↦
        ‖B α (star (multiIndexMonomial w.1 α) • C α v)‖ ^ (2 : ℝ≥0∞).toReal := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, hnorm_sq] using hsumInner
    exact (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr hsum_sq
  have hker_eq : ∀ (w : ↥Ω) (v : E),
      RKHS.kerFun (DiagonalHolomorphicRKHS Ω C hconv hpos) w v =
        ⟨⟨fun α ↦ star (multiIndexMonomial w.1 α) • C α v, hker_mem w v⟩⟩ := by
    intro w v
    let g : DiagonalHolomorphicRKHS Ω C hconv hpos :=
      ⟨⟨fun α ↦ star (multiIndexMonomial w.1 α) • C α v, hker_mem w v⟩⟩
    refine ext_inner_left ℂ fun f ↦ ?_
    rw [RKHS.inner_kerFun, DiagonalHolomorphicRKHS.apply_eq_evalPowerSeries]
    change ⟪evalPowerSeries f.toSeries w.1, v⟫_ℂ = ⟪f.toSeries, g.toSeries⟫_ℂ
    have hsum_eval : HasSum (fun α : Fin d → ℕ ↦
        (multiIndexMonomial w.1 α) • f.toSeries.coeff α) (evalPowerSeries f.toSeries w.1) := by
      rw [evalPowerSeries_def]
      exact (summable_evalPowerSeries (Fact.out : IsOpen Ω) hconv hpos f.toSeries w.2).hasSum
    have hsum_lhs : HasSum (fun α : Fin d → ℕ ↦
        ⟪(multiIndexMonomial w.1 α) • f.toSeries.coeff α, v⟫_ℂ)
        ⟪evalPowerSeries f.toSeries w.1, v⟫_ℂ := by
      have h1 := (hsum_eval.map (innerSL ℂ v).toLinearMap (innerSL ℂ v).continuous).map
        Complex.conjCLE.toLinearMap Complex.conjCLE.continuous
      simpa [Function.comp_def, Complex.conjCLE_apply, inner_conj_symm] using h1
    have hsum_rhs : HasSum (fun α : Fin d → ℕ ↦
        ⟪B α (f.toSeries.coeff α), B α (g.toSeries.coeff α)⟫_ℂ)
        ⟪f.toSeries, g.toSeries⟫_ℂ := by
      rw [WeightedFormalSeries.inner_eq_tsum f.toSeries g.toSeries]
      exact (WeightedFormalSeries.summable_inner f.toSeries g.toSeries).hasSum
    refine hsum_lhs.unique ?_
    refine hsum_rhs.congr_fun fun α ↦ ?_
    rw [eq_comm]
    change ⟪B α (f.toSeries.coeff α), B α (star (multiIndexMonomial w.1 α) • C α v)⟫_ℂ =
      ⟪(multiIndexMonomial w.1 α) • f.toSeries.coeff α, v⟫_ℂ
    rw [map_smul, invSqrtWeights_apply_coe C hpos α v, inner_smul_right]
    change star (multiIndexMonomial w.1 α) *
        ⟪(B α : E →L[ℂ] E) (f.toSeries.coeff α), (B α).symm v⟫_ℂ =
      ⟪(multiIndexMonomial w.1 α) • f.toSeries.coeff α, v⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_invSqrtWeights,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply, inner_smul_left,
      Complex.star_def]
  ext z w v
  rw [← RKHS.kerFun_apply, hker_eq w v, DiagonalHolomorphicRKHS.apply_eq_evalPowerSeries,
    diagonalKernel_apply, evalPowerSeries_def]
  have hsumOp : HasSum (fun α : Fin d → ℕ ↦
      (multiIndexMonomial z.1 α * star (multiIndexMonomial w.1 α)) • (C α : E →L[ℂ] E))
      (∑' α : Fin d → ℕ,
        (multiIndexMonomial z.1 α * star (multiIndexMonomial w.1 α)) • (C α : E →L[ℂ] E)) :=
    (hconv z.1 z.2 w.1 w.2).hasSum
  have hsumApply : HasSum (fun α : Fin d → ℕ ↦
      ((multiIndexMonomial z.1 α * star (multiIndexMonomial w.1 α)) • (C α : E →L[ℂ] E)) v)
      ((∑' α : Fin d → ℕ,
        (multiIndexMonomial z.1 α * star (multiIndexMonomial w.1 α)) • (C α : E →L[ℂ] E)) v) :=
    hsumOp.map (ContinuousLinearMap.apply ℂ E v).toLinearMap
      (ContinuousLinearMap.apply ℂ E v).continuous
  rw [← hsumApply.tsum_eq]
  congr 1
  funext α
  simp [smul_smul]

/-- Canonical unitary identification `H ≃ₗᵢ[ℂ] WeightedFormalSeries (invSqrtWeights C hpos)`
for any reproducing kernel Hilbert space `H` over `↥Ω` whose kernel equals `diagonalKernel Ω C`.
-/
@[expose]
def diagonalSeriesEquiv
    {Ω : Set (EuclideanSpace ℂ (Fin d))}
    {C : (Fin d → ℕ) → (E ≃L[ℂ] E)}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [RKHS ℂ H (↥Ω) E]
    (hK : RKHS.kernel H = diagonalKernel Ω C)
    (hΩ : IsOpen Ω) (h0 : (0 : EuclideanSpace ℂ (Fin d)) ∈ Ω)
    (hconv : IsConvergentDiagonalKernel Ω C)
    (hpos : ∀ α, (C α : E →L[ℂ] E).IsPositive) :
    H ≃ₗᵢ[ℂ] WeightedFormalSeries (invSqrtWeights C hpos) :=
  have : Fact (IsOpen Ω) := ⟨hΩ⟩
  have : Fact ((0 : EuclideanSpace ℂ (Fin d)) ∈ Ω) := ⟨h0⟩
  (RKHS.equiv (hK.trans (kernel_diagonalHolomorphicRKHS Ω C hconv hpos).symm)).trans
    DiagonalHolomorphicRKHS.toWeightedFormalSeries

/-- Evaluation of `diagonalSeriesEquiv hK hΩ h0 hconv hpos f` recovers `f` on `↥Ω`. -/
@[simp]
theorem evalPowerSeries_diagonalSeriesEquiv
    {Ω : Set (EuclideanSpace ℂ (Fin d))}
    {C : (Fin d → ℕ) → (E ≃L[ℂ] E)}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [RKHS ℂ H (↥Ω) E]
    (hK : RKHS.kernel H = diagonalKernel Ω C)
    (hΩ : IsOpen Ω) (h0 : (0 : EuclideanSpace ℂ (Fin d)) ∈ Ω)
    (hconv : IsConvergentDiagonalKernel Ω C)
    (hpos : ∀ α, (C α : E →L[ℂ] E).IsPositive)
    (f : H) (z : ↥Ω) :
    evalPowerSeries (diagonalSeriesEquiv hK hΩ h0 hconv hpos f) z.1 = f z := by
  have : Fact (IsOpen Ω) := ⟨hΩ⟩
  have : Fact ((0 : EuclideanSpace ℂ (Fin d)) ∈ Ω) := ⟨h0⟩
  let hEq : RKHS.kernel H = RKHS.kernel (DiagonalHolomorphicRKHS Ω C hconv hpos) :=
    hK.trans (kernel_diagonalHolomorphicRKHS Ω C hconv hpos).symm
  change evalPowerSeries (DiagonalHolomorphicRKHS.toWeightedFormalSeries (RKHS.equiv hEq f)) z.1 =
    f z
  rw [DiagonalHolomorphicRKHS.toWeightedFormalSeries_apply,
    ← DiagonalHolomorphicRKHS.apply_eq_evalPowerSeries, RKHS.coe_equiv]

/-- Every function in a reproducing kernel Hilbert space with diagonal kernel `diagonalKernel Ω C`
agrees on `Ω` with a complex-differentiable (holomorphic) function on `Ω`. -/
theorem exists_differentiableOn_eq_of_diagonalKernel
    {Ω : Set (EuclideanSpace ℂ (Fin d))}
    {C : (Fin d → ℕ) → (E ≃L[ℂ] E)}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [RKHS ℂ H (↥Ω) E]
    (hK : RKHS.kernel H = diagonalKernel Ω C)
    (hΩ : IsOpen Ω) (h0 : (0 : EuclideanSpace ℂ (Fin d)) ∈ Ω)
    (hconv : IsConvergentDiagonalKernel Ω C)
    (hpos : ∀ α, (C α : E →L[ℂ] E).IsPositive)
    (f : H) :
    ∃ g : EuclideanSpace ℂ (Fin d) → E,
      DifferentiableOn ℂ g Ω ∧ ∀ z : ↥Ω, g z.1 = f z :=
  ⟨evalPowerSeries (diagonalSeriesEquiv hK hΩ h0 hconv hpos f),
    differentiableOn_evalPowerSeries hΩ hconv hpos _,
    evalPowerSeries_diagonalSeriesEquiv hK hΩ h0 hconv hpos f⟩

/-- $E$-valued polynomials are dense in any reproducing kernel Hilbert space `H` over `↥Ω` whose
kernel equals `diagonalKernel Ω C`. -/
theorem polynomialSubmodule_topologicalClosure_of_diagonalKernel
    {Ω : Set (EuclideanSpace ℂ (Fin d))}
    {C : (Fin d → ℕ) → (E ≃L[ℂ] E)}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [RKHS ℂ H (↥Ω) E]
    (hK : RKHS.kernel H = diagonalKernel Ω C)
    (hΩ : IsOpen Ω) (h0 : (0 : EuclideanSpace ℂ (Fin d)) ∈ Ω)
    (hconv : IsConvergentDiagonalKernel Ω C)
    (hpos : ∀ α, (C α : E →L[ℂ] E).IsPositive) :
    (polynomialSubmodule Ω E H).topologicalClosure = ⊤ := by
  let U := diagonalSeriesEquiv hK hΩ h0 hconv hpos
  let B := invSqrtWeights C hpos
  rw [eq_top_iff]
  intro f _
  have hsum : HasSum (fun α : Fin d → ℕ ↦
      U.symm (WeightedFormalSeries.monomial B α ((U f).coeff α))) f := by
    have h := (WeightedFormalSeries.hasSum_monomial_coeff (U f)).map
      U.symm.toLinearMap U.symm.continuous
    simpa [Function.comp_def, U.symm_apply_apply] using h
  change f ∈ ((polynomialSubmodule Ω E H).topologicalClosure : Set H)
  rw [Submodule.topologicalClosure_coe]
  refine mem_closure_of_tendsto hsum (Eventually.of_forall fun s ↦ ?_)
  refine Submodule.sum_mem _ fun α _ ↦ Submodule.subset_span ⟨α, (U f).coeff α, fun z ↦ ?_⟩
  rw [← evalPowerSeries_diagonalSeriesEquiv hK hΩ h0 hconv hpos
    (U.symm (WeightedFormalSeries.monomial B α ((U f).coeff α))) z]
  have hU : U (U.symm (WeightedFormalSeries.monomial B α ((U f).coeff α))) =
      WeightedFormalSeries.monomial B α ((U f).coeff α) := U.apply_symm_apply _
  change evalPowerSeries (U (U.symm (WeightedFormalSeries.monomial B α ((U f).coeff α)))) z.1 = _
  rw [hU, evalPowerSeries_monomial]

end Transfer

section CoordMul

variable {d : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin d))} {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Predicate asserting that multiplication by each coordinate function $z \mapsto z_j$ defines a
bounded linear operator on a reproducing kernel Hilbert space `H` over `↥Ω`. -/
@[expose]
def HasBoundedCoordMul (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [RKHS ℂ H (↥Ω) E] : Prop :=
  ∀ j : Fin d, ∃ T : H →L[ℂ] H, ∀ (f : H) (z : ↥Ω), (T f) z = (z.1 j) • f z

/-- Definitional unfolding of `RKHS.HasBoundedCoordMul`. -/
theorem hasBoundedCoordMul_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [RKHS ℂ H (↥Ω) E] :
    HasBoundedCoordMul (Ω := Ω) H ↔
      ∀ j : Fin d, ∃ T : H →L[ℂ] H, ∀ (f : H) (z : ↥Ω), (T f) z = (z.1 j) • f z :=
  Iff.rfl

@[simp, grind =]
theorem hasBoundedCoordMul_iff (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [RKHS ℂ H (↥Ω) E] :
    HasBoundedCoordMul (Ω := Ω) H ↔
      ∀ j : Fin d, ∃ T : H →L[ℂ] H, ∀ (f : H) (z : ↥Ω), (T f) z = (z.1 j) • f z :=
  Iff.rfl

/-- The bounded $d$-tuple of coordinate multiplication operators
$\mathscr{M}_z = (\mathscr{M}_{z_1}, \ldots, \mathscr{M}_{z_d})$ on an `RKHS` `H` over `↥Ω`. -/
@[expose]
def coordMulTuple (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [RKHS ℂ H (↥Ω) E] (hH : HasBoundedCoordMul (Ω := Ω) H) :
    Fin d → (H →L[ℂ] H) :=
  fun j ↦ (hH j).choose

/-- Definitional unfolding of `RKHS.coordMulTuple`. -/
theorem coordMulTuple_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [RKHS ℂ H (↥Ω) E] (hH : HasBoundedCoordMul (Ω := Ω) H) (j : Fin d) :
    coordMulTuple (Ω := Ω) H hH j = (hH j).choose :=
  rfl

@[simp]
theorem coordMulTuple_apply (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [RKHS ℂ H (↥Ω) E] (hH : HasBoundedCoordMul (Ω := Ω) H) (j : Fin d)
    (f : H) (z : ↥Ω) :
    (coordMulTuple (Ω := Ω) H hH j f) z = (z.1 j) • f z :=
  (hH j).choose_spec f z

/-- Uniqueness characterization of `RKHS.coordMulTuple H hH j`. -/
theorem coordMulTuple_eq (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [RKHS ℂ H (↥Ω) E] (hH : HasBoundedCoordMul (Ω := Ω) H) (j : Fin d)
    {T : H →L[ℂ] H} (hT : ∀ (f : H) (z : ↥Ω), (T f) z = (z.1 j) • f z) :
    T = coordMulTuple (Ω := Ω) H hH j := by
  ext f z
  rw [hT f z, coordMulTuple_apply]

/-- The coordinate multiplication operators on a reproducing kernel Hilbert space pairwise commute.
-/
theorem commute_coordMulTuple (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [RKHS ℂ H (↥Ω) E] (hH : HasBoundedCoordMul (Ω := Ω) H) (i j : Fin d) :
    Commute (coordMulTuple (Ω := Ω) H hH i) (coordMulTuple (Ω := Ω) H hH j) := by
  rw [Commute, SemiconjBy]
  ext f z
  change (coordMulTuple (Ω := Ω) H hH i (coordMulTuple (Ω := Ω) H hH j f)) z =
    (coordMulTuple (Ω := Ω) H hH j (coordMulTuple (Ω := Ω) H hH i f)) z
  rw [coordMulTuple_apply, coordMulTuple_apply, coordMulTuple_apply, coordMulTuple_apply,
    smul_smul, smul_smul, mul_comm]

variable [CompleteSpace E]

private lemma add_single_sub_single_aux (α : Fin d → ℕ) (j : Fin d) :
    (α + (Pi.single j 1 : Fin d → ℕ)) - (Pi.single j 1 : Fin d → ℕ) = α := by
  ext i
  by_cases h : i = j
  · subst h; simp
  · simp [h]

private lemma sub_single_add_single_aux {α : Fin d → ℕ} {j : Fin d} (h : α j ≠ 0) :
    (α - (Pi.single j 1 : Fin d → ℕ)) + (Pi.single j 1 : Fin d → ℕ) = α := by
  ext i
  by_cases hij : i = j
  · subst hij
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
    exact Nat.sub_add_cancel (Nat.pos_of_ne_zero h)
  · simp [hij]

private lemma evalPowerSeries_formalCoordMul
    {C : (Fin d → ℕ) → (E ≃L[ℂ] E)}
    (hΩ : IsOpen Ω) (hconv : IsConvergentDiagonalKernel Ω C)
    (hpos : ∀ α, (C α : E →L[ℂ] E).IsPositive)
    (j : Fin d) (f g : WeightedFormalSeries (invSqrtWeights C hpos))
    (hg : ∀ α : Fin d → ℕ, g.coeff α = formalCoordMul j f.coeff α)
    {z : EuclideanSpace ℂ (Fin d)} (hz : z ∈ Ω) :
    evalPowerSeries g z = (z j) • evalPowerSeries f z := by
  rw [evalPowerSeries_def, evalPowerSeries_def]
  have hf_sum : HasSum (fun β : Fin d → ℕ ↦ (multiIndexMonomial z β) • f.coeff β)
      (∑' β : Fin d → ℕ, (multiIndexMonomial z β) • f.coeff β) :=
    (summable_evalPowerSeries hΩ hconv hpos f hz).hasSum
  have hg_sum : HasSum (fun α : Fin d → ℕ ↦ (multiIndexMonomial z α) • g.coeff α)
      (∑' α : Fin d → ℕ, (multiIndexMonomial z α) • g.coeff α) :=
    (summable_evalPowerSeries hΩ hconv hpos g hz).hasSum
  have hz_sum : HasSum (fun β : Fin d → ℕ ↦ (z j) • ((multiIndexMonomial z β) • f.coeff β))
      ((z j) • ∑' β : Fin d → ℕ, (multiIndexMonomial z β) • f.coeff β) :=
    hf_sum.const_smul (z j)
  let e : (Fin d → ℕ) ≃ { α : Fin d → ℕ // α j ≠ 0 } :=
    { toFun := fun β ↦ ⟨β + Pi.single j 1, by simp⟩
      invFun := fun α ↦ α.1 - Pi.single j 1
      left_inv := fun β ↦ add_single_sub_single_aux β j
      right_inv := fun α ↦ Subtype.ext (sub_single_add_single_aux α.2) }
  have hsub_sum : HasSum (fun α : Fin d → ℕ ↦ (multiIndexMonomial z α) • g.coeff α)
      (∑' α : { α : Fin d → ℕ // α j ≠ 0 }, (multiIndexMonomial z α.1) • g.coeff α.1) := by
    have h0 : ∀ α : Fin d → ℕ, α ∉ { α : Fin d → ℕ | α j ≠ 0 } →
        (multiIndexMonomial z α) • g.coeff α = 0 := fun α hα ↦ by
      have hα0 : α j = 0 := by simpa using hα
      rw [hg α, formalCoordMul_apply_zero j f.coeff hα0, smul_zero]
    have hts : (∑' α : Fin d → ℕ, (multiIndexMonomial z α) • g.coeff α) =
        ∑' α : { α : Fin d → ℕ // α j ≠ 0 }, (multiIndexMonomial z α.1) • g.coeff α.1 :=
      (tsum_subtype_eq_of_support_subset (s := { α : Fin d → ℕ | α j ≠ 0 })
        (f := fun α : Fin d → ℕ ↦ (multiIndexMonomial z α) • g.coeff α)
        fun α hα ↦ by by_contra hnot; exact hα (h0 α hnot)).symm
    rw [← hts]
    exact hg_sum
  have he_sum : HasSum (fun β : Fin d → ℕ ↦
      (multiIndexMonomial z (e β).1) • g.coeff (e β).1)
      (∑' α : Fin d → ℕ, (multiIndexMonomial z α) • g.coeff α) := by
    rw [hsub_sum.tsum_eq]
    have hsub := ((summable_evalPowerSeries hΩ hconv hpos g hz).subtype
      (fun α : Fin d → ℕ ↦ α j ≠ 0)).hasSum
    exact (e.hasSum_iff.mpr hsub)
  have hcongr : (fun β : Fin d → ℕ ↦ (multiIndexMonomial z (e β).1) • g.coeff (e β).1) =
      fun β : Fin d → ℕ ↦ (z j) • ((multiIndexMonomial z β) • f.coeff β) := by
    funext β
    dsimp [e]
    rw [hg, formalCoordMul_add_single, multiIndexMonomial_add, multiIndexMonomial_single,
      pow_one, mul_comm _ (z j), smul_smul]
  rw [hcongr] at he_sum
  exact he_sum.unique hz_sum

/-- Boundedness of coordinate multiplication on `H` (with kernel `diagonalKernel Ω C`) is
equivalent to `InnerProductSpace.IsBoundedCoordMul (invSqrtWeights C hpos)`. -/
theorem hasBoundedCoordMul_iff_isBoundedCoordMul
    {C : (Fin d → ℕ) → (E ≃L[ℂ] E)}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [RKHS ℂ H (↥Ω) E]
    (hK : RKHS.kernel H = diagonalKernel Ω C)
    (hΩ : IsOpen Ω) (h0 : (0 : EuclideanSpace ℂ (Fin d)) ∈ Ω)
    (hconv : IsConvergentDiagonalKernel Ω C)
    (hpos : ∀ α, (C α : E →L[ℂ] E).IsPositive) :
    HasBoundedCoordMul (Ω := Ω) H ↔ IsBoundedCoordMul (invSqrtWeights C hpos) := by
  let U := diagonalSeriesEquiv hK hΩ h0 hconv hpos
  let B := invSqrtWeights C hpos
  constructor
  · intro hH j
    obtain ⟨T, hT⟩ := hH j
    let S : WeightedFormalSeries B →L[ℂ] WeightedFormalSeries B :=
      (U : H →L[ℂ] WeightedFormalSeries B) ∘L T ∘L (U.symm : WeightedFormalSeries B →L[ℂ] H)
    have hS_mon : ∀ (β : Fin d → ℕ) (x : E),
        S (WeightedFormalSeries.monomial B β x) =
          WeightedFormalSeries.monomial B (β + Pi.single j 1) x := by
      intro β x
      rw [← sub_eq_zero]
      refine eq_zero_of_evalPowerSeries_eq_zero hΩ h0 hconv hpos fun z hz ↦ ?_
      have hsub : evalPowerSeries
          (S (WeightedFormalSeries.monomial B β x) -
            WeightedFormalSeries.monomial B (β + Pi.single j 1) x) z =
          evalPowerSeries (S (WeightedFormalSeries.monomial B β x)) z -
            evalPowerSeries (WeightedFormalSeries.monomial B (β + Pi.single j 1) x) z := by
        rw [sub_eq_add_neg, evalPowerSeries_add hΩ hconv hpos _ _ hz, ← neg_one_smul ℂ,
          evalPowerSeries_smul hΩ hconv hpos _ _ hz, neg_one_smul, sub_eq_add_neg]
      rw [hsub]
      let g := U.symm (WeightedFormalSeries.monomial B β x)
      have hg_eval : ∀ w : ↥Ω, g w = (multiIndexMonomial w.1 β) • x := fun w ↦ by
        rw [← evalPowerSeries_diagonalSeriesEquiv hK hΩ h0 hconv hpos g w]
        change evalPowerSeries (U (U.symm (WeightedFormalSeries.monomial B β x))) w.1 = _
        rw [U.apply_symm_apply, evalPowerSeries_monomial]
      have hS_eval : evalPowerSeries (S (WeightedFormalSeries.monomial B β x)) z =
          (T g) ⟨z, hz⟩ := by
        change evalPowerSeries (U (T g)) z = _
        exact evalPowerSeries_diagonalSeriesEquiv hK hΩ h0 hconv hpos (T g) ⟨z, hz⟩
      rw [hS_eval, hT g ⟨z, hz⟩, hg_eval ⟨z, hz⟩, evalPowerSeries_monomial,
        multiIndexMonomial_add, multiIndexMonomial_single, pow_one, smul_smul, mul_comm (z j),
        sub_self]
    refine ⟨S, fun f α ↦ ?_⟩
    have hsum_f : HasSum (fun β : Fin d → ℕ ↦
        S (WeightedFormalSeries.monomial B β (f.coeff β))) (S f) :=
      (WeightedFormalSeries.hasSum_monomial_coeff f).map S.toLinearMap S.continuous
    have hsum_coeff : HasSum (fun β : Fin d → ℕ ↦
        (S (WeightedFormalSeries.monomial B β (f.coeff β))).coeff α) ((S f).coeff α) :=
      hsum_f.map (WeightedFormalSeries.evalCoeff B α).toLinearMap
        (WeightedFormalSeries.evalCoeff B α).continuous
    have hterm : (fun β : Fin d → ℕ ↦
        (S (WeightedFormalSeries.monomial B β (f.coeff β))).coeff α) =
        fun β : Fin d → ℕ ↦
          if β + Pi.single j 1 = α then f.coeff β else 0 := by
      funext β
      rw [hS_mon β (f.coeff β), WeightedFormalSeries.monomial_coeff]
      by_cases hβα : α = β + Pi.single j 1
      · simp [hβα]
      · simp [hβα, Ne.symm hβα]
    rw [hterm] at hsum_coeff
    by_cases hα : α j = 0
    · rw [formalCoordMul_apply_zero j _ hα]
      have hall0 : (fun β : Fin d → ℕ ↦
          if β + Pi.single j 1 = α then f.coeff β else 0) = 0 := by
        funext β
        have hne : β + Pi.single j 1 ≠ α := fun h ↦ by
          have hj := congrArg (· j) h
          simp [hα] at hj
        simp [hne]
      rw [hall0] at hsum_coeff
      exact hsum_coeff.unique hasSum_zero
    · rw [formalCoordMul_apply_ne_zero j _ hα]
      let β₀ : Fin d → ℕ := α - Pi.single j 1
      have hall : (fun β : Fin d → ℕ ↦
          if β + Pi.single j 1 = α then f.coeff β else 0) =
          fun β : Fin d → ℕ ↦ if β = β₀ then f.coeff β₀ else 0 := by
        funext β
        by_cases hβ : β = β₀
        · subst hβ
          have heq : β₀ + Pi.single j 1 = α := sub_single_add_single_aux hα
          simp [heq]
        · have hne : β + Pi.single j 1 ≠ α := fun h ↦ hβ <| by
            dsimp only [β₀]
            rw [← h, add_single_sub_single_aux]
          simp [hβ, hne]
      rw [hall] at hsum_coeff
      exact hsum_coeff.unique (hasSum_ite_eq β₀ (f.coeff β₀))
  · intro hB j
    let T : H →L[ℂ] H :=
      (U.symm : WeightedFormalSeries B →L[ℂ] H) ∘L
        InnerProductSpace.coordMulTuple B hB j ∘L (U : H →L[ℂ] WeightedFormalSeries B)
    refine ⟨T, fun f z ↦ ?_⟩
    change (U.symm (InnerProductSpace.coordMulTuple B hB j (U f))) z = (z.1 j) • f z
    rw [← evalPowerSeries_diagonalSeriesEquiv hK hΩ h0 hconv hpos
      (U.symm (InnerProductSpace.coordMulTuple B hB j (U f))) z]
    have hU : U (U.symm (InnerProductSpace.coordMulTuple B hB j (U f))) =
        InnerProductSpace.coordMulTuple B hB j (U f) := U.apply_symm_apply _
    change evalPowerSeries (U (U.symm (InnerProductSpace.coordMulTuple B hB j (U f)))) z.1 = _
    rw [hU, evalPowerSeries_formalCoordMul hΩ hconv hpos j (U f) _
      (InnerProductSpace.coordMulTuple_coeff B hB j (U f)) z.2,
      evalPowerSeries_diagonalSeriesEquiv hK hΩ h0 hconv hpos f z]

/-- The coordinate multiplication tuple $\mathscr{M}_z$ on any `RKHS` `H` over `↥Ω` with
kernel `diagonalKernel Ω C` is unitarily equivalent to $\mathscr{M}_z$ on
$\mathcal{H}^2(\mathscr{B})$ with $B_\alpha = C_\alpha^{-1/2}$. -/
theorem areUnitarilyEquivalentTuple_coordMulTuple_diagonalKernel
    {C : (Fin d → ℕ) → (E ≃L[ℂ] E)}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [RKHS ℂ H (↥Ω) E]
    (hK : RKHS.kernel H = diagonalKernel Ω C)
    (hΩ : IsOpen Ω) (h0 : (0 : EuclideanSpace ℂ (Fin d)) ∈ Ω)
    (hconv : IsConvergentDiagonalKernel Ω C)
    (hpos : ∀ α, (C α : E →L[ℂ] E).IsPositive)
    (hH : HasBoundedCoordMul (Ω := Ω) H) :
    ContinuousLinearMap.AreUnitarilyEquivalentTuple
      (coordMulTuple (Ω := Ω) H hH)
      (InnerProductSpace.coordMulTuple (invSqrtWeights C hpos)
        ((hasBoundedCoordMul_iff_isBoundedCoordMul hK hΩ h0 hconv hpos).mp hH)) := by
  let U := diagonalSeriesEquiv hK hΩ h0 hconv hpos
  let hB := (hasBoundedCoordMul_iff_isBoundedCoordMul hK hΩ h0 hconv hpos).mp hH
  refine ⟨U, fun j ↦ ?_⟩
  ext f α
  change (U (coordMulTuple (Ω := Ω) H hH j f)).coeff α =
    (InnerProductSpace.coordMulTuple (invSqrtWeights C hpos) hB j (U f)).coeff α
  have heval : ∀ z ∈ Ω,
      evalPowerSeries (U (coordMulTuple (Ω := Ω) H hH j f)) z =
        evalPowerSeries (InnerProductSpace.coordMulTuple (invSqrtWeights C hpos) hB j (U f)) z :=
    fun z hz ↦ by
      rw [evalPowerSeries_formalCoordMul hΩ hconv hpos j (U f) _
        (InnerProductSpace.coordMulTuple_coeff (invSqrtWeights C hpos) hB j (U f)) hz,
        evalPowerSeries_diagonalSeriesEquiv hK hΩ h0 hconv hpos (coordMulTuple (Ω := Ω) H hH j f)
          ⟨z, hz⟩,
        coordMulTuple_apply, evalPowerSeries_diagonalSeriesEquiv hK hΩ h0 hconv hpos f ⟨z, hz⟩]
  have hdiff : U (coordMulTuple (Ω := Ω) H hH j f) -
      InnerProductSpace.coordMulTuple (invSqrtWeights C hpos) hB j (U f) = 0 := by
    refine eq_zero_of_evalPowerSeries_eq_zero hΩ h0 hconv hpos fun z hz ↦ ?_
    rw [sub_eq_add_neg, evalPowerSeries_add hΩ hconv hpos _ _ hz, ← neg_one_smul ℂ,
      evalPowerSeries_smul hΩ hconv hpos _ _ hz, neg_one_smul, ← sub_eq_add_neg, heval z hz,
      sub_self]
  exact congrArg (fun g ↦ g.coeff α) (sub_eq_zero.mp hdiff)

end CoordMul

section UnitaryHomogeneity

variable {d : ℕ} {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A $d$-tuple `T` of bounded linear operators on `H` is $\mathcal{U}(d)$-homogeneous
(spherical) if for every unitary matrix $u \in \mathcal{U}(d)$ there exists a unitary operator
$\Gamma(u)$ on `H` satisfying $\Gamma(u) T_j = \left(\sum_{k=1}^d u_{jk} T_k\right) \Gamma(u)$
for all $j$. -/
@[expose]
def IsUnitaryHomogeneous {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : Fin d → (H →L[ℂ] H)) : Prop :=
  ∀ u : Matrix.unitaryGroup (Fin d) ℂ, ∃ Γ : H ≃ₗᵢ[ℂ] H, ∀ j : Fin d,
    (Γ : H →L[ℂ] H) ∘L T j =
      (∑ k : Fin d, (u : Matrix (Fin d) (Fin d) ℂ) j k • T k) ∘L (Γ : H →L[ℂ] H)

/-- Definitional unfolding of `RKHS.IsUnitaryHomogeneous`. -/
theorem isUnitaryHomogeneous_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : Fin d → (H →L[ℂ] H)) :
    IsUnitaryHomogeneous T ↔
      ∀ u : Matrix.unitaryGroup (Fin d) ℂ, ∃ Γ : H ≃ₗᵢ[ℂ] H, ∀ j : Fin d,
        (Γ : H →L[ℂ] H) ∘L T j =
          (∑ k : Fin d, (u : Matrix (Fin d) (Fin d) ℂ) j k • T k) ∘L (Γ : H →L[ℂ] H) :=
  Iff.rfl

@[simp, grind =]
theorem isUnitaryHomogeneous_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : Fin d → (H →L[ℂ] H)) :
    IsUnitaryHomogeneous T ↔
      ∀ u : Matrix.unitaryGroup (Fin d) ℂ, ∃ Γ : H ≃ₗᵢ[ℂ] H, ∀ j : Fin d,
        (Γ : H →L[ℂ] H) ∘L T j =
          (∑ k : Fin d, (u : Matrix (Fin d) (Fin d) ℂ) j k • T k) ∘L (Γ : H →L[ℂ] H) :=
  Iff.rfl

/-- Unitary equivalence of tuples preserves $\mathcal{U}(d)$-homogeneity. -/
theorem IsUnitaryHomogeneous.of_areUnitarilyEquivalentTuple
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {T₁ : Fin d → (H₁ →L[ℂ] H₁)} {T₂ : Fin d → (H₂ →L[ℂ] H₂)}
    (hu : ContinuousLinearMap.AreUnitarilyEquivalentTuple T₁ T₂)
    (hT₁ : IsUnitaryHomogeneous T₁) : IsUnitaryHomogeneous T₂ := by
  obtain ⟨U, hU⟩ := hu
  intro u
  obtain ⟨Γ₁, hΓ₁⟩ := hT₁ u
  refine ⟨(U.symm.trans Γ₁).trans U, fun j ↦ ?_⟩
  have hΓ_coe : ((U.symm.trans Γ₁).trans U : H₂ →L[ℂ] H₂) =
      (U : H₁ →L[ℂ] H₂) ∘L (Γ₁ : H₁ →L[ℂ] H₁) ∘L (U.symm : H₂ →L[ℂ] H₁) := rfl
  have hU_symm : (U.symm : H₂ →L[ℂ] H₁) ∘L T₂ j = T₁ j ∘L (U.symm : H₂ →L[ℂ] H₁) := by
    ext x
    apply U.injective
    have hx := DFunLike.congr_fun (hU j) (U.symm x)
    simpa [ContinuousLinearMap.comp_apply] using hx.symm
  rw [hΓ_coe]
  ext x
  have h1 := DFunLike.congr_fun hU_symm x
  have h2 := DFunLike.congr_fun (hΓ₁ j) (U.symm x)
  simp only [ContinuousLinearMap.comp_apply, sum_apply, smul_apply] at h1 h2 ⊢
  change (Γ₁ : H₁ →L[ℂ] H₁) ((T₁ j) ((U.symm : H₂ →L[ℂ] H₁) x)) =
    ∑ k : Fin d, (u : Matrix (Fin d) (Fin d) ℂ) j k •
      (T₁ k) ((Γ₁ : H₁ →L[ℂ] H₁) ((U.symm : H₂ →L[ℂ] H₁) x)) at h2
  rw [h1, h2, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul]
  have hUk := DFunLike.congr_fun (hU k) (Γ₁ (U.symm x))
  simpa [ContinuousLinearMap.comp_apply] using
    congrArg ((u : Matrix (Fin d) (Fin d) ℂ) j k • ·) hUk

/-- An operator-valued kernel `κ` on `↥(unitBall d)` is $\mathcal{U}(d)$-quasi-invariant if for
each $u \in \mathcal{U}(d)$ there exists a unitary operator $J_u$ on `E` such that
$\kappa(z, w) = J_u \kappa(u \cdot z, u \cdot w) J_u^*$ for all $z, w \in \mathbb{B}_d$. -/
@[expose]
def IsUnitaryQuasiInvariantKernel [CompleteSpace E]
    (κ : Matrix (↥(unitBall d)) (↥(unitBall d)) (E →L[ℂ] E)) : Prop :=
  ∀ u : Matrix.unitaryGroup (Fin d) ℂ, ∃ J : E ≃ₗᵢ[ℂ] E, ∀ z w : ↥(unitBall d),
    κ z w = (J : E →L[ℂ] E) ∘L κ (unitaryBallAct u z) (unitaryBallAct u w) ∘L
      (J : E →L[ℂ] E).adjoint

/-- Definitional unfolding of `RKHS.IsUnitaryQuasiInvariantKernel`. -/
theorem isUnitaryQuasiInvariantKernel_def [CompleteSpace E]
    (κ : Matrix (↥(unitBall d)) (↥(unitBall d)) (E →L[ℂ] E)) :
    IsUnitaryQuasiInvariantKernel κ ↔
      ∀ u : Matrix.unitaryGroup (Fin d) ℂ, ∃ J : E ≃ₗᵢ[ℂ] E, ∀ z w : ↥(unitBall d),
        κ z w = (J : E →L[ℂ] E) ∘L κ (unitaryBallAct u z) (unitaryBallAct u w) ∘L
          (J : E →L[ℂ] E).adjoint :=
  Iff.rfl

@[simp, grind =]
theorem isUnitaryQuasiInvariantKernel_iff [CompleteSpace E]
    (κ : Matrix (↥(unitBall d)) (↥(unitBall d)) (E →L[ℂ] E)) :
    IsUnitaryQuasiInvariantKernel κ ↔
      ∀ u : Matrix.unitaryGroup (Fin d) ℂ, ∃ J : E ≃ₗᵢ[ℂ] E, ∀ z w : ↥(unitBall d),
        κ z w = (J : E →L[ℂ] E) ∘L κ (unitaryBallAct u z) (unitaryBallAct u w) ∘L
          (J : E →L[ℂ] E).adjoint :=
  Iff.rfl

@[ext]
private structure PullbackRKHS (H : Type*)
    (u : Matrix.unitaryGroup (Fin d) ℂ) (J : E ≃ₗᵢ[ℂ] E) where
  toH : H

private def pullbackToH (H : Type*)
    (u : Matrix.unitaryGroup (Fin d) ℂ) (J : E ≃ₗᵢ[ℂ] E) :
    PullbackRKHS H u J ≃ H where
  toFun := PullbackRKHS.toH
  invFun := PullbackRKHS.mk
  left_inv _ := rfl
  right_inv _ := rfl

section PullbackInstances

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {u : Matrix.unitaryGroup (Fin d) ℂ} {J : E ≃ₗᵢ[ℂ] E}

omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] in
private theorem pullback_toH_inj :
    Function.Injective (PullbackRKHS.toH (H := H) (u := u) (J := J)) :=
  (pullbackToH H u J).injective

private instance : Zero (PullbackRKHS H u J) := ⟨⟨0⟩⟩
private instance : Add (PullbackRKHS H u J) := ⟨fun f g ↦ ⟨f.toH + g.toH⟩⟩
private instance : Neg (PullbackRKHS H u J) := ⟨fun f ↦ ⟨-f.toH⟩⟩
private instance : Sub (PullbackRKHS H u J) := ⟨fun f g ↦ ⟨f.toH - g.toH⟩⟩
private instance : SMul ℂ (PullbackRKHS H u J) := ⟨fun c f ↦ ⟨c • f.toH⟩⟩
private instance : SMul ℕ (PullbackRKHS H u J) := ⟨fun n f ↦ ⟨n • f.toH⟩⟩
private instance : SMul ℤ (PullbackRKHS H u J) := ⟨fun z f ↦ ⟨z • f.toH⟩⟩

private instance : AddCommGroup (PullbackRKHS H u J) :=
  fast_instance% pullback_toH_inj.addCommGroup PullbackRKHS.toH rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private instance : Module ℂ (PullbackRKHS H u J) :=
  fast_instance% pullback_toH_inj.module ℂ
    { toFun := PullbackRKHS.toH, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } (fun _ _ ↦ rfl)

private def pullbackLin : PullbackRKHS H u J ≃ₗ[ℂ] H where
  __ := pullbackToH H u J
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private instance : NormedAddCommGroup (PullbackRKHS H u J) :=
  fast_instance% NormedAddCommGroup.induced (PullbackRKHS H u J) H
    pullbackLin.toAddMonoidHom pullbackLin.injective

private instance : NormedSpace ℂ (PullbackRKHS H u J) where
  norm_smul_le c f := by change ‖c • f.toH‖ ≤ ‖c‖ * ‖f.toH‖; exact norm_smul_le c f.toH

private instance : InnerProductSpace ℂ (PullbackRKHS H u J) where
  inner f g := ⟪f.toH, g.toH⟫_ℂ
  norm_sq_eq_re_inner f := norm_sq_eq_re_inner (𝕜 := ℂ) f.toH
  conj_inner_symm f g := inner_conj_symm (𝕜 := ℂ) f.toH g.toH
  add_left f₁ f₂ g := inner_add_left (𝕜 := ℂ) f₁.toH f₂.toH g.toH
  smul_left f g c := inner_smul_left (𝕜 := ℂ) f.toH g.toH c

private def pullbackIso : PullbackRKHS H u J ≃ₗᵢ[ℂ] H where
  __ := pullbackLin
  norm_map' _ := rfl

private instance [CompleteSpace H] : CompleteSpace (PullbackRKHS H u J) :=
  (pullbackIso (H := H) (u := u) (J := J)).toIsometryEquiv.completeSpace

private instance [RKHS ℂ H (↥(unitBall d)) E] :
    RKHS ℂ (PullbackRKHS H u J) (↥(unitBall d)) E where
  coeCLM := ContinuousLinearMap.pi fun z : ↥(unitBall d) ↦
    (J : E →L[ℂ] E) ∘L RKHS.eval H (unitaryBallAct u z) ∘L
      (pullbackIso (H := H) (u := u) (J := J)).toLinearIsometry.toContinuousLinearMap
  coeCLM_injective := by
    refine (injective_iff_map_eq_zero _).mpr fun f hf ↦ ?_
    refine PullbackRKHS.ext (RKHS.ext fun w ↦ ?_)
    have hz := congrFun hf (unitaryBallAct u⁻¹ w)
    rw [ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, RKHS.eval_apply] at hz
    simp only [Pi.zero_apply] at hz
    change J (f.toH (unitaryBallAct u (unitaryBallAct u⁻¹ w))) = 0 at hz
    rw [unitaryBallAct_apply_inv] at hz
    exact J.injective (by simpa [show (0 : PullbackRKHS H u J).toH = 0 from rfl] using hz)

private lemma pullback_apply [RKHS ℂ H (↥(unitBall d)) E]
    (f : PullbackRKHS H u J) (z : ↥(unitBall d)) :
    f z = J (f.toH (unitaryBallAct u z)) := by
  change (RKHS.coeCLM ℂ f) z = _
  change (ContinuousLinearMap.pi (fun z : ↥(unitBall d) ↦
    (J : E →L[ℂ] E) ∘L RKHS.eval H (unitaryBallAct u z) ∘L
      (pullbackIso (H := H) (u := u) (J := J)).toLinearIsometry.toContinuousLinearMap) f) z = _
  rw [ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, RKHS.eval_apply]
  rfl

end PullbackInstances

/-- If the reproducing kernel of `H` over `↥(unitBall d)` is $\mathcal{U}(d)$-quasi-invariant and
coordinate multiplication is bounded on `H`, then `RKHS.coordMulTuple H hH` is
$\mathcal{U}(d)$-homogeneous. -/
theorem isUnitaryHomogeneous_of_isUnitaryQuasiInvariantKernel
    [CompleteSpace E] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [RKHS ℂ H (↥(unitBall d)) E]
    (hH : HasBoundedCoordMul (Ω := unitBall d) H)
    (hqi : IsUnitaryQuasiInvariantKernel (RKHS.kernel H)) :
    IsUnitaryHomogeneous (coordMulTuple (Ω := unitBall d) H hH) := by
  intro u
  obtain ⟨J, hJ⟩ := hqi u
  have hker_eq : RKHS.kernel (PullbackRKHS H u J) = RKHS.kernel H := by
    have hkerFun : ∀ (w : ↥(unitBall d)) (v : E),
        RKHS.kerFun (PullbackRKHS H u J) w v =
          ⟨RKHS.kerFun H (unitaryBallAct u w) ((J : E →L[ℂ] E).adjoint v)⟩ := by
      intro w v
      refine ext_inner_left ℂ fun f ↦ ?_
      rw [RKHS.inner_kerFun, pullback_apply]
      change ⟪(J : E →L[ℂ] E) (f.toH (unitaryBallAct u w)), v⟫_ℂ =
        ⟪f.toH, RKHS.kerFun H (unitaryBallAct u w) ((J : E →L[ℂ] E).adjoint v)⟫_ℂ
      rw [RKHS.inner_kerFun, ← ContinuousLinearMap.adjoint_inner_right]
    ext z w v
    rw [← RKHS.kerFun_apply, hkerFun w v, pullback_apply]
    change J ((RKHS.kerFun H (unitaryBallAct u w) ((J : E →L[ℂ] E).adjoint v))
      (unitaryBallAct u z)) = RKHS.kernel H z w v
    rw [RKHS.kerFun_apply]
    exact (DFunLike.congr_fun (hJ z w) v).symm
  let U : PullbackRKHS H u J ≃ₗᵢ[ℂ] H := RKHS.equiv hker_eq
  let Γ : H ≃ₗᵢ[ℂ] H := pullbackIso.symm.trans U
  have hΓ_apply : ∀ (f : H) (z : ↥(unitBall d)), (Γ f) z = J (f (unitaryBallAct u z)) := by
    intro f z
    change (U ⟨f⟩) z = _
    rw [RKHS.coe_equiv, pullback_apply]
  refine ⟨Γ, fun j ↦ ?_⟩
  ext f z
  change (Γ (coordMulTuple (Ω := unitBall d) H hH j f)) z =
    ((∑ k : Fin d, (u : Matrix (Fin d) (Fin d) ℂ) j k •
      coordMulTuple (Ω := unitBall d) H hH k) (Γ f)) z
  rw [hΓ_apply, coordMulTuple_apply, map_smul, coe_unitaryBallAct,
    Matrix.toEuclideanCLM_apply_apply]
  have hrhs : ((∑ k : Fin d, (u : Matrix (Fin d) (Fin d) ℂ) j k •
      coordMulTuple (Ω := unitBall d) H hH k) (Γ f)) z =
      ∑ k : Fin d, (u : Matrix (Fin d) (Fin d) ℂ) j k • ((z.1 k) • (Γ f) z) := by
    rw [sum_apply, ← RKHS.eval_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [RKHS.eval_apply, smul_apply, coordMulTuple_apply]
  rw [hrhs, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hΓ_apply f z, smul_smul]

end UnitaryHomogeneity

end RKHS

end Papers.arxiv_2401_12144
