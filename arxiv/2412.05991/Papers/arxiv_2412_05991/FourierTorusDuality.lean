module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Sowa, J. Fransson, "Nonlocal coherent
   states in an infinite array of boson sites", arXiv:2412.05991 (v1),
   https://arxiv.org/abs/2412.05991. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnboundedOperator.Multiplication
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions
public import Papers.arxiv_2412_05991.PontryaginQPos
public import Papers.arxiv_2412_05991.FockBosonArray

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries

/-!
# Hardy Space $H^2(\mathbb{T}^\omega)$, Fourier-Dual Boson Operators, and Phase Unitaries

Formalizes the Hardy subspace $H^2(\mathbb{T}^\omega, d\vec{\mu}) \subset
L^2(\mathbb{T}^\omega, d\vec{\mu})$, the commutative orthogonal-projection diagram, the
Fourier-dual and Holstein--Primakoff representations of $\hat{N}_p, \hat{a}_p, \hat{a}_p^\dagger$,
the phase unitary group $U_{\vec{\mu}}$, the unbounded $\ell_1$-functional Fourier formula,
unconditional $L^2$ convergence, and the harmonic-state counterexample, under standard Lean axioms.

## Source correspondence

Corresponds to `arXiv:2412.05991v1`, Subsections 5.1--5.4 (`\label{diagram}`,
`\label{N_p_F_dual}`--`\label{a_p_F_dual}`, lines 776--882).

## Formalization Notes

- In Subsection 5.4 (`\label{FT_via_Umu}`, lines 878–880 of `arXiv:2412.05991v1`), the paper
  writes $(\ell_1 \circ U_{\vec{\mu}})(f) = \hat{f}(\vec{\mu})$ for all
  $f \in \ell_2(\mathbb{N})$. Because $\ell_1$ is unbounded (`l1Functional_unbounded`) and defined
  only on `l1Domain` (`harmonicBosonState_notMem_l1Domain`,
  `not_summable_phaseUnitary_zero_harmonicBosonState`), the formula holds almost everywhere on
  `l1Domain` (`bosonFourier_ae_eq_l1Functional_phaseUnitary`), while the $L^2(\mathbb{T}^\omega)$
  Fourier series converges unconditionally for all $f \in \ell^2(\mathbb{N}_+)$
  (`hasSum_bosonFourier`).
-/

public section
noncomputable section

open Complex Filter Finset Function MeasureTheory Set Submodule
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Topology

namespace Papers.arxiv_2412_05991

private theorem lp_norm_sq_eq_tsum {ι : Type*} (z : lp (fun _ : ι ↦ ℂ) 2) :
    ‖z‖ ^ 2 = ∑' i : ι, ‖z i‖ ^ 2 := by
  rw [← Real.rpow_two]; have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) z
  simp only [ENNReal.toReal_ofNat] at h; exact h.trans (tsum_congr fun _ ↦ Real.rpow_two _)
private theorem sqrt_inv_mul_succ (n : ℕ) :
    ((Real.sqrt (((n + 1 : ℕ) : ℝ)⁻¹) : ℝ) : ℂ) * ((n + 1 : ℕ) : ℂ) =
      (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) := by
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  exact_mod_cast (by
    rw [Real.sqrt_inv, inv_mul_eq_div, div_eq_iff (Real.sqrt_pos.mpr hpos).ne']
    exact (Real.mul_self_sqrt hpos.le).symm :
    Real.sqrt (((n + 1 : ℕ) : ℝ)⁻¹) * ((n + 1 : ℕ) : ℝ) = Real.sqrt ((n + 1 : ℕ) : ℝ))
private noncomputable def restrictPNatL2 (z : lp (fun _ : QPos ↦ ℂ) 2) : BosonFock :=
  ⟨fun k : ℕ+ ↦ z (pnatToQPos k), memℓp_gen <| by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact ((summable_lp_norm_sq z).comp_injective pnatToQPos_injective).congr fun _ ↦ rfl⟩

/-! ### Hardy subspace $H^2(\mathbb{T}^\omega)$ and commutative projection diagram -/

/-- Closed subspace $\ell^2(\mathbb{N}_+) \subset \ell^2(\mathbb{Q}_+)$ supported on $\mathbb{N}_+$.
-/
def qposNatSubmodule : Submodule ℂ (lp (fun _ : QPos ↦ ℂ) 2) where
  carrier := { z | ∀ w ∉ Set.range pnatToQPos, z w = 0 }
  zero_mem' _ _ := rfl
  add_mem' {_ _} hx hy w hw := by rw [lp.coeFn_add, Pi.add_apply, hx w hw, hy w hw, add_zero]
  smul_mem' c {_} hx w hw := by rw [lp.coeFn_smul, Pi.smul_apply, hx w hw, smul_zero]
@[simp] theorem mem_qposNatSubmodule_iff (z : lp (fun _ : QPos ↦ ℂ) 2) :
    z ∈ qposNatSubmodule ↔ ∀ w ∉ Set.range pnatToQPos, z w = 0 := Iff.rfl
/-- `qposNatSubmodule` equals the isometric image of `bosonToQPosL2`. -/
theorem qposNatSubmodule_eq_range_bosonToQPosL2 :
    qposNatSubmodule = LinearMap.range bosonToQPosL2.toLinearMap := by
  ext z; rw [mem_qposNatSubmodule_iff, LinearMap.mem_range]
  refine ⟨fun hz ↦ ⟨restrictPNatL2 z, lp.ext (funext fun w ↦ ?_)⟩,
    fun ⟨v, hv⟩ w hw ↦ hv ▸ bosonToQPosL2_apply_of_notMem_range v hw⟩
  by_cases hw : w ∈ Set.range pnatToQPos
  · rcases hw with ⟨k, rfl⟩; exact bosonToQPosL2_apply_pnat _ k
  · exact (bosonToQPosL2_apply_of_notMem_range _ hw).trans (hz w hw).symm
/-- Closedness of `qposNatSubmodule` in $\ell^2(\mathbb{Q}_+)$. -/
theorem isClosed_qposNatSubmodule :
    IsClosed (qposNatSubmodule : Set (lp (fun _ : QPos ↦ ℂ) 2)) := by
  rw [qposNatSubmodule_eq_range_bosonToQPosL2, Submodule.coe_set_mk]
  exact bosonToQPosL2.isometry.isClosedEmbedding.isClosed_range
/-- Hilbert-space completeness of `qposNatSubmodule`. -/
instance instCompleteSpaceQPosNatSubmodule : CompleteSpace qposNatSubmodule :=
  isClosed_qposNatSubmodule.completeSpace_coe
/-- Orthogonal projection $P_+$ on $\ell^2(\mathbb{Q}_+)$ onto `qposNatSubmodule`. -/
noncomputable def qposPosProj : lp (fun _ : QPos ↦ ℂ) 2 →L[ℂ] lp (fun _ : QPos ↦ ℂ) 2 :=
  qposNatSubmodule.starProjection
/-- Hardy subspace $H^2(\mathbb{T}^\omega) \subset L^2(\mathbb{T}^\omega)$ spanned by integral
Fourier modes. -/
noncomputable def hardyTorusSubmodule : Submodule ℂ (Lp ℂ 2 torusMeasure) :=
  (Submodule.span ℂ (Set.range fun k : ℕ+ ↦ torusCharLp (pnatToQPos k))).topologicalClosure
/-- `hardyTorusSubmodule` is closed in $L^2(\mathbb{T}^\omega, d\vec{\mu})$. -/
theorem isClosed_hardyTorusSubmodule : IsClosed (hardyTorusSubmodule : Set (Lp ℂ 2 torusMeasure)) :=
  Submodule.isClosed_topologicalClosure _
/-- Hilbert-space completeness of `hardyTorusSubmodule`. -/
instance instCompleteSpaceHardyTorusSubmodule : CompleteSpace hardyTorusSubmodule :=
  isClosed_hardyTorusSubmodule.completeSpace_coe
/-- Every integral Fourier mode `torusCharLp (pnatToQPos k)` belongs to `hardyTorusSubmodule`. -/
theorem torusCharLp_pnat_mem_hardyTorusSubmodule (k : ℕ+) :
    torusCharLp (pnatToQPos k) ∈ hardyTorusSubmodule :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)
/-- `hardyTorusSubmodule` equals the image of `qposNatSubmodule` under `qposFourier`. -/
theorem hardyTorusSubmodule_eq_map_qposFourier :
    hardyTorusSubmodule = qposNatSubmodule.map qposFourier.toLinearEquiv.toLinearMap := by
  let S := Submodule.span ℂ (Set.range fun k : ℕ+ ↦ torusCharLp (pnatToQPos k))
  apply le_antisymm
  · have hclosed : IsClosed (qposNatSubmodule.map qposFourier.toLinearEquiv.toLinearMap :
        Set (Lp ℂ 2 torusMeasure)) := by
      rw [Submodule.map_coe]; exact qposFourier.toHomeomorph.isClosedMap _ isClosed_qposNatSubmodule
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hclosed
    rintro _ ⟨k, rfl⟩; refine ⟨bosonToQPosL2 (ket k),
      qposNatSubmodule_eq_range_bosonToQPosL2 ▸ ⟨ket k, rfl⟩, ?_⟩
    change qposFourier (bosonToQPosL2 (ket k)) = _; rw [bosonToQPosL2_ket, qposFourier_single_one]
  · rintro _ ⟨z, hz, rfl⟩
    rw [qposNatSubmodule_eq_range_bosonToQPosL2] at hz; rcases hz with ⟨v, rfl⟩
    let Φ : BosonFock →L[ℂ] Lp ℂ 2 torusMeasure :=
      (qposFourier.toContinuousLinearEquiv : lp (fun _ : QPos ↦ ℂ) 2 →L[ℂ] Lp ℂ 2 torusMeasure).comp
        bosonToQPosL2.toContinuousLinearMap
    have hsum : HasSum (fun k : ℕ+ ↦ v k • torusCharLp (pnatToQPos k))
        (qposFourier (bosonToQPosL2 v)) := ((hasSum_ket_repr v).mapL Φ).congr_fun fun k ↦ by
      symm; change qposFourier (bosonToQPosL2 (v k • ket k)) = _
      rw [map_smul, map_smul, bosonToQPosL2_ket, qposFourier_single_one]
    exact mem_closure_of_tendsto hsum <| Filter.Eventually.of_forall fun F ↦
      S.sum_mem fun k _ ↦ S.smul_mem (v k) (Submodule.subset_span ⟨k, rfl⟩)
/-- Fourier-coefficient characterization of $H^2(\mathbb{T}^\omega, d\vec{\mu})$. -/
theorem mem_hardyTorusSubmodule_iff (f : Lp ℂ 2 torusMeasure) :
    f ∈ hardyTorusSubmodule ↔ ∀ w ∉ Set.range pnatToQPos, ⟪torusCharLp w, f⟫_ℂ = 0 := by
  rw [hardyTorusSubmodule_eq_map_qposFourier]
  refine ⟨?_, fun hf ↦ ⟨qposFourier.symm f, fun w hw ↦ ?_, qposFourier.apply_symm_apply f⟩⟩
  · rintro ⟨z, hz, rfl⟩ w hw; change ⟪torusCharLp w, qposFourier z⟫_ℂ = 0
    rw [← qposFourier_symm_apply, qposFourier.symm_apply_apply]; exact hz w hw
  · rw [qposFourier_symm_apply]; exact hf w hw
/-- Orthogonal projection $P_+$ on $L^2(\mathbb{T}^\omega)$ onto `hardyTorusSubmodule`. -/
noncomputable def torusHardyProj : Lp ℂ 2 torusMeasure →L[ℂ] Lp ℂ 2 torusMeasure :=
  hardyTorusSubmodule.starProjection
/-- Commutative diagram intertwining `qposPosProj` and `torusHardyProj` under `qposFourier`. -/
theorem qposFourier_comp_qposPosProj :
    (qposFourier.toContinuousLinearEquiv : lp (fun _ : QPos ↦ ℂ) 2 →L[ℂ] Lp ℂ 2 torusMeasure).comp
        qposPosProj =
      torusHardyProj.comp (qposFourier.toContinuousLinearEquiv :
        lp (fun _ : QPos ↦ ℂ) 2 →L[ℂ] Lp ℂ 2 torusMeasure) :=
  ContinuousLinearMap.ext fun z ↦ by
    simp only [ContinuousLinearMap.comp_apply]; symm
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (hardyTorusSubmodule_eq_map_qposFourier ▸
        ⟨qposPosProj z, Submodule.starProjection_apply_mem qposNatSubmodule z, rfl⟩) fun g hg ↦ ?_
    rw [hardyTorusSubmodule_eq_map_qposFourier] at hg; rcases hg with ⟨y, hy, rfl⟩
    change ⟪qposFourier z - qposFourier (qposPosProj z), qposFourier y⟫_ℂ = 0
    rw [← map_sub, qposFourier.inner_map_map]
    exact (Submodule.mem_orthogonal' qposNatSubmodule (z - qposPosProj z)).mp
      (Submodule.sub_starProjection_mem_orthogonal z) y hy
/-- Restricted unitary Fourier transform $\mathrm{FT} : \ell^2(\mathbb{N}_+) \simeq_{\ell i}
H^2(\mathbb{T}^\omega, d\vec{\mu})$ sending $|k\rangle \mapsto e^{2\pi i \vec{k}\cdot\vec{\mu}}$. -/
noncomputable def bosonFourier : BosonFock ≃ₗᵢ[ℂ] hardyTorusSubmodule where
  toFun v := ⟨qposFourier (bosonToQPosL2 v), hardyTorusSubmodule_eq_map_qposFourier ▸
    ⟨bosonToQPosL2 v, qposNatSubmodule_eq_range_bosonToQPosL2 ▸ ⟨v, rfl⟩, rfl⟩⟩
  invFun f := restrictPNatL2 (qposFourier.symm (f : Lp ℂ 2 torusMeasure))
  left_inv v := lp.ext <| funext fun k ↦ by
    change qposFourier.symm (qposFourier (bosonToQPosL2 v)) (pnatToQPos k) = v k
    rw [qposFourier.symm_apply_apply, bosonToQPosL2_apply_pnat]
  right_inv f := Subtype.ext <| qposFourier.symm.injective <| lp.ext <| funext fun w ↦ by
    rw [qposFourier.symm_apply_apply]; by_cases hw : w ∈ Set.range pnatToQPos
    · rcases hw with ⟨k, rfl⟩; exact bosonToQPosL2_apply_pnat _ k
    · rw [bosonToQPosL2_apply_of_notMem_range _ hw, qposFourier_symm_apply]
      exact ((mem_hardyTorusSubmodule_iff f.1).mp f.2 w hw).symm
  map_add' _ _ := Subtype.ext (by simp)
  map_smul' _ _ := Subtype.ext (by simp)
  norm_map' v := by
    change ‖qposFourier (bosonToQPosL2 v)‖ = ‖v‖; rw [qposFourier.norm_map, bosonToQPosL2.norm_map]
@[simp] theorem coe_bosonFourier_apply (v : BosonFock) :
    (bosonFourier v : Lp ℂ 2 torusMeasure) = qposFourier (bosonToQPosL2 v) := by rfl
@[simp] theorem bosonFourier_symm_apply (f : hardyTorusSubmodule) (k : ℕ+) :
    bosonFourier.symm f k = ⟪torusCharLp (pnatToQPos k), (f : Lp ℂ 2 torusMeasure)⟫_ℂ :=
  qposFourier_symm_apply (f : Lp ℂ 2 torusMeasure) (pnatToQPos k)
@[simp] theorem bosonFourier_ket (k : ℕ+) :
    bosonFourier (ket k) =
      ⟨torusCharLp (pnatToQPos k), torusCharLp_pnat_mem_hardyTorusSubmodule k⟩ :=
  Subtype.ext (by rw [coe_bosonFourier_apply, bosonToQPosL2_ket, qposFourier_single_one])
/-- $L^2(\mathbb{T}^\omega)$ image of a basis ket $|k\rangle$ under `bosonFourier`. -/
theorem coe_bosonFourier_ket (k : ℕ+) :
    (bosonFourier (ket k) : Lp ℂ 2 torusMeasure) = torusCharLp (pnatToQPos k) := by
  rw [bosonFourier_ket]

/-! ### Integer-spectrum number operators and Holstein--Primakoff identities -/

/-- Unbounded integer-spectrum site number operator $\hat{N}_p$ on $L^2(\mathbb{T}^\omega)$ acting
on `torusCharLp w` with eigenvalue $a_p(w) \in \mathbb{Z}$. -/
noncomputable def torusNumberOp (p : Nat.Primes) :
    Lp ℂ 2 torusMeasure →ₗ.[ℂ] Lp ℂ 2 torusMeasure :=
  LinearPMap.unitaryConj qposFourier
    (MeasureTheory.lpDiagonalOp (fun w : QPos ↦ (qposPrimeExp w p : ℂ)))
theorem torusNumberOp_def (p : Nat.Primes) :
    torusNumberOp p = LinearPMap.unitaryConj qposFourier
      (MeasureTheory.lpDiagonalOp (fun w : QPos ↦ (qposPrimeExp w p : ℂ))) := by rfl
/-- Self-adjointness of `torusNumberOp p` on $L^2(\mathbb{T}^\omega, d\vec{\mu})$. -/
theorem isSelfAdjoint_torusNumberOp (p : Nat.Primes) : IsSelfAdjoint (torusNumberOp p) := by
  rw [torusNumberOp_def]
  exact MeasureTheory.isSelfAdjoint_unitaryConj_lpDiagonalOp_ofReal
    (fun w : QPos ↦ (qposPrimeExp w p : ℝ)) qposFourier
theorem mem_torusNumberOp_domain_iff (p : Nat.Primes) (f : Lp ℂ 2 torusMeasure) :
    f ∈ (torusNumberOp p).domain ↔
      Summable (fun w : QPos ↦ (qposPrimeExp w p : ℝ) ^ 2 * ‖qposFourier.symm f w‖ ^ 2) := by
  rw [torusNumberOp_def, LinearPMap.mem_unitaryConj_domain_iff,
    MeasureTheory.lpDiagonalOp_domain, MeasureTheory.mem_lpDiagonalOpDomain_iff_summable]
  exact summable_congr fun w ↦ by rw [Complex.norm_intCast, sq_abs]
/-- Every Fourier mode `torusCharLp w` belongs to the domain of `torusNumberOp p`. -/
theorem torusCharLp_mem_torusNumberOp_domain (p : Nat.Primes) (w : QPos) :
    torusCharLp w ∈ (torusNumberOp p).domain := by
  rw [torusNumberOp_def, LinearPMap.mem_unitaryConj_domain_iff, qposFourier_symm_torusCharLp]
  exact MeasureTheory.lpDiagonalOp_single_mem _ w 1
/-- Fourier-coefficient action of `torusNumberOp p` multiplying mode $w$ by $a_p(w)$. -/
theorem qposFourier_symm_torusNumberOp_apply (p : Nat.Primes)
    (f : (torusNumberOp p).domain) (w : QPos) :
    qposFourier.symm (torusNumberOp p f) w =
      (qposPrimeExp w p : ℂ) * qposFourier.symm (f : Lp ℂ 2 torusMeasure) w := by
  let g : (LinearPMap.unitaryConj qposFourier
      (MeasureTheory.lpDiagonalOp (fun u : QPos ↦ (qposPrimeExp u p : ℂ)))).domain := ⟨f.1, f.2⟩
  change qposFourier.symm (LinearPMap.unitaryConj qposFourier
      (MeasureTheory.lpDiagonalOp (fun u : QPos ↦ (qposPrimeExp u p : ℂ))) g) w = _
  rw [LinearPMap.unitaryConj_apply, qposFourier.symm_apply_apply, MeasureTheory.lpDiagonalOp_apply]
/-- Subtype-constructor form of `qposFourier_symm_torusNumberOp_apply`. -/
theorem qposFourier_symm_torusNumberOp_mk (p : Nat.Primes) (f : Lp ℂ 2 torusMeasure)
    (hf : f ∈ (torusNumberOp p).domain) (w : QPos) :
    qposFourier.symm (torusNumberOp p ⟨f, hf⟩) w =
      (qposPrimeExp w p : ℂ) * qposFourier.symm f w :=
  qposFourier_symm_torusNumberOp_apply p ⟨f, hf⟩ w
@[simp] theorem torusNumberOp_torusCharLp (p : Nat.Primes) (w : QPos) :
    torusNumberOp p ⟨torusCharLp w, torusCharLp_mem_torusNumberOp_domain p w⟩ =
      (qposPrimeExp w p : ℂ) • torusCharLp w := by
  apply qposFourier.symm.injective; ext u
  rw [qposFourier_symm_torusNumberOp_mk, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    qposFourier_symm_torusCharLp]
  by_cases huw : u = w <;> simp [lp.single_apply, huw]
/-- Domain equivalence between `siteNumberDomain p` and `(torusNumberOp p).domain`. -/
theorem bosonFourier_mem_torusNumberOp_domain_iff (p : Nat.Primes) (v : BosonFock) :
    (bosonFourier v : Lp ℂ 2 torusMeasure) ∈ (torusNumberOp p).domain ↔
      v ∈ siteNumberDomain p := by
  rw [mem_torusNumberOp_domain_iff, mem_siteNumberDomain_iff, coe_bosonFourier_apply,
    qposFourier.symm_apply_apply]
  refine (pnatToQPos_injective.summable_iff
    (f := fun w : QPos ↦ (qposPrimeExp w p : ℝ) ^ 2 * ‖bosonToQPosL2 v w‖ ^ 2)
    fun w hw ↦ by simp [bosonToQPosL2_apply_of_notMem_range v hw]).symm.trans
      (summable_congr fun k ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [bosonToQPosL2_apply_pnat, qposPrimeExp_pnat, Int.cast_natCast, mul_comm]
/-- On `siteNumberDomain p`, `torusNumberOp p` restricts via `bosonFourier` to `siteNumberOp p`. -/
theorem torusNumberOp_bosonFourier (p : Nat.Primes) (v : siteNumberDomain p) :
    torusNumberOp p ⟨(bosonFourier (v : BosonFock) : Lp ℂ 2 torusMeasure),
        (bosonFourier_mem_torusNumberOp_domain_iff p v).mpr v.2⟩ =
      (bosonFourier (siteNumberOp p v) : Lp ℂ 2 torusMeasure) := by
  apply qposFourier.symm.injective; ext w
  rw [qposFourier_symm_torusNumberOp_mk, coe_bosonFourier_apply, coe_bosonFourier_apply,
    qposFourier.symm_apply_apply, qposFourier.symm_apply_apply]
  by_cases hw : w ∈ Set.range pnatToQPos
  · rcases hw with ⟨k, rfl⟩
    rw [bosonToQPosL2_apply_pnat, bosonToQPosL2_apply_pnat, qposPrimeExp_pnat, Int.cast_natCast]
    exact (MeasureTheory.lpDiagonalOp_apply _ v k).symm
  · simp [bosonToQPosL2_apply_of_notMem_range _ hw]

private def mulRightQPosEquiv (u : QPos) : QPos ≃ QPos :=
  ⟨(· * u), (· * u⁻¹), fun w ↦ mul_inv_cancel_right w u, fun w ↦ inv_mul_cancel_right w u⟩
private theorem mulTorusChar_mem_torusNumberOp_domain (p : Nat.Primes) (u : QPos)
    {f : Lp ℂ 2 torusMeasure} (hf : f ∈ (torusNumberOp p).domain) :
    mulTorusChar u f ∈ (torusNumberOp p).domain := by
  rw [mem_torusNumberOp_domain_iff] at hf ⊢; rw [← (mulRightQPosEquiv u).summable_iff]
  have hbase := summable_lp_norm_sq (qposFourier.symm f)
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) (fun w ↦ ?_)
    ((hf.mul_left 2).add (hbase.mul_left (2 * (qposPrimeExp u p : ℝ) ^ 2)))
  simp only [Function.comp_apply, mulRightQPosEquiv, Equiv.coe_fn_mk]
  rw [qposFourier_symm_mulTorusChar, mul_inv_cancel_right, qposPrimeExp_mul, Finsupp.coe_add,
    Pi.add_apply, Int.cast_add]
  have hle : ((qposPrimeExp w p : ℝ) + (qposPrimeExp u p : ℝ)) ^ 2 ≤
      2 * (qposPrimeExp w p : ℝ) ^ 2 + 2 * (qposPrimeExp u p : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((qposPrimeExp w p : ℝ) - (qposPrimeExp u p : ℝ))]
  nlinarith [sq_nonneg ‖qposFourier.symm f w‖]
/-- Domain invariance of `torusNumberOp p` under `mulTorusPrime p`. -/
theorem mulTorusPrime_mem_torusNumberOp_domain (p : Nat.Primes) {f : Lp ℂ 2 torusMeasure}
    (hf : f ∈ (torusNumberOp p).domain) : mulTorusPrime p f ∈ (torusNumberOp p).domain := by
  rw [mulTorusPrime_def]
  exact mulTorusChar_mem_torusNumberOp_domain p (pnatToQPos (p : ℕ+)) hf
/-- Domain invariance of `torusNumberOp p` under `(mulTorusPrime p).symm`. -/
theorem mulTorusPrime_symm_mem_torusNumberOp_domain (p : Nat.Primes) {f : Lp ℂ 2 torusMeasure}
    (hf : f ∈ (torusNumberOp p).domain) : (mulTorusPrime p).symm f ∈ (torusNumberOp p).domain := by
  rw [mulTorusPrime_def, mulTorusChar_symm]
  exact mulTorusChar_mem_torusNumberOp_domain p (pnatToQPos (p : ℕ+))⁻¹ hf
/-- Canonical commutation identity $[\hat{N}_p, e^{2\pi i \mu_p}] f = e^{2\pi i \mu_p} f$ on
$D(\hat{N}_p)$. -/
theorem torusNumberOp_comm_mulTorusPrime (p : Nat.Primes) {f : Lp ℂ 2 torusMeasure}
    (hf : f ∈ (torusNumberOp p).domain) :
    torusNumberOp p ⟨mulTorusPrime p f, mulTorusPrime_mem_torusNumberOp_domain p hf⟩ -
      mulTorusPrime p (torusNumberOp p ⟨f, hf⟩) = mulTorusPrime p f := by
  apply qposFourier.symm.injective; ext w
  rw [map_sub, lp.coeFn_sub, Pi.sub_apply, qposFourier_symm_torusNumberOp_mk, mulTorusPrime_def,
    qposFourier_symm_mulTorusChar, qposFourier_symm_mulTorusChar, qposFourier_symm_torusNumberOp_mk]
  conv_lhs => enter [1, 1]; rw [(inv_mul_cancel_right w (pnatToQPos (p : ℕ+))).symm]
  rw [qposPrimeExp_mul, Finsupp.coe_add, Pi.add_apply, qposPrimeExp_prime, Finsupp.single_eq_same,
    Int.cast_add, Int.cast_one]; ring
/-- Shift conjugation identity $e^{2\pi i \mu_p} (\hat{N}_p + 1) e^{-2\pi i \mu_p} f = \hat{N}_p f$
on $D(\hat{N}_p)$. -/
theorem mulTorusPrime_torusNumberOp_add_one_symm (p : Nat.Primes) {f : Lp ℂ 2 torusMeasure}
    (hf : f ∈ (torusNumberOp p).domain) :
    mulTorusPrime p (torusNumberOp p
        ⟨(mulTorusPrime p).symm f, mulTorusPrime_symm_mem_torusNumberOp_domain p hf⟩ +
      (mulTorusPrime p).symm f) = torusNumberOp p ⟨f, hf⟩ := by
  have hcomm := torusNumberOp_comm_mulTorusPrime p
    (mulTorusPrime_symm_mem_torusNumberOp_domain p hf)
  have hcancel : torusNumberOp p ⟨mulTorusPrime p ((mulTorusPrime p).symm f),
      mulTorusPrime_mem_torusNumberOp_domain p
        (mulTorusPrime_symm_mem_torusNumberOp_domain p hf)⟩ = torusNumberOp p ⟨f, hf⟩ :=
    congrArg (torusNumberOp p) (Subtype.ext ((mulTorusPrime p).apply_symm_apply f))
  rw [hcancel, (mulTorusPrime p).apply_symm_apply] at hcomm
  rw [map_add, (mulTorusPrime p).apply_symm_apply]
  exact (congrArg (_ + ·) hcomm.symm).trans (add_sub_cancel _ _)

private theorem norm_shiftInvSqrt_mul_sq_le (n : ℕ) (z : ℂ) :
    ‖((Real.sqrt (((n + 1 : ℕ) : ℝ)⁻¹) : ℝ) : ℂ) * z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity)]
  exact mul_le_of_le_one_left (sq_nonneg _)
    (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos _))
private noncomputable def shiftInvSqrtVec (p : Nat.Primes) (v : BosonFock) : BosonFock :=
  ⟨fun k : ℕ+ ↦ ((Real.sqrt (((primeExp p k + 1 : ℕ) : ℝ)⁻¹) : ℝ) : ℂ) * v k, memℓp_gen <| by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact (summable_lp_norm_sq v).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun k ↦
      norm_shiftInvSqrt_mul_sq_le (primeExp p k) (v k)⟩
/-- Bounded diagonal operator $(\hat{N}_p + 1)^{-1/2}$ on `BosonFock`. -/
noncomputable def fockNumberShiftInvSqrt (p : Nat.Primes) : BosonFock →L[ℂ] BosonFock :=
  LinearMap.mkContinuous
    { toFun := shiftInvSqrtVec p
      map_add' := fun _ _ ↦ lp.ext <| funext fun _ ↦ mul_add _ _ _
      map_smul' := fun c v ↦ lp.ext <| funext fun k ↦ by
        change _ * (c * v k) = c * (_ * v k); ring }
    1 fun v ↦ by
      rw [one_mul]; refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2
      rw [lp_norm_sq_eq_tsum, lp_norm_sq_eq_tsum]
      exact Summable.tsum_le_tsum (fun k ↦ norm_shiftInvSqrt_mul_sq_le (primeExp p k) (v k))
        (summable_lp_norm_sq (shiftInvSqrtVec p v)) (summable_lp_norm_sq v)
@[simp] theorem fockNumberShiftInvSqrt_apply (p : Nat.Primes) (v : BosonFock) (k : ℕ+) :
    fockNumberShiftInvSqrt p v k =
      ((Real.sqrt (((primeExp p k + 1 : ℕ) : ℝ)⁻¹) : ℝ) : ℂ) * v k := by
  simp [fockNumberShiftInvSqrt, shiftInvSqrtVec]
@[simp] theorem fockNumberShiftInvSqrt_ket (p : Nat.Primes) (k : ℕ+) :
    fockNumberShiftInvSqrt p (ket k) =
      ((Real.sqrt (((primeExp p k + 1 : ℕ) : ℝ)⁻¹) : ℝ) : ℂ) • ket k := by
  ext j; by_cases hjk : j = k <;> simp [fockNumberShiftInvSqrt_apply, ket_apply, hjk]
/-- Bounded Fourier-dual operator $(\hat{N}_p + 1)^{-1/2}$ on `hardyTorusSubmodule`. -/
noncomputable def hardyNumberShiftInvSqrt (p : Nat.Primes) :
    hardyTorusSubmodule →L[ℂ] hardyTorusSubmodule :=
  (bosonFourier.toContinuousLinearEquiv : BosonFock →L[ℂ] hardyTorusSubmodule).comp
    ((fockNumberShiftInvSqrt p).comp
      (bosonFourier.symm.toContinuousLinearEquiv : hardyTorusSubmodule →L[ℂ] BosonFock))
@[simp] theorem hardyNumberShiftInvSqrt_bosonFourier (p : Nat.Primes) (v : BosonFock) :
    hardyNumberShiftInvSqrt p (bosonFourier v) = bosonFourier (fockNumberShiftInvSqrt p v) := by
  simp [hardyNumberShiftInvSqrt]
@[simp] theorem hardyNumberShiftInvSqrt_mode (p : Nat.Primes) (k : ℕ+) :
    hardyNumberShiftInvSqrt p
        ⟨torusCharLp (pnatToQPos k), torusCharLp_pnat_mem_hardyTorusSubmodule k⟩ =
      ((Real.sqrt (((primeExp p k + 1 : ℕ) : ℝ)⁻¹) : ℝ) : ℂ) •
        ⟨torusCharLp (pnatToQPos k), torusCharLp_pnat_mem_hardyTorusSubmodule k⟩ := by
  rw [← bosonFourier_ket, hardyNumberShiftInvSqrt_bosonFourier, fockNumberShiftInvSqrt_ket,
    map_smul, bosonFourier_ket]

private theorem mulTorusPrime_hardy_mem (p : Nat.Primes) (g : hardyTorusSubmodule) :
    mulTorusPrime p (g : Lp ℂ 2 torusMeasure) ∈ hardyTorusSubmodule := by
  rw [mem_hardyTorusSubmodule_iff]; intro w hw
  rw [← qposFourier_symm_apply, mulTorusPrime_def, qposFourier_symm_mulTorusChar]
  by_cases hmem : w * (pnatToQPos (p : ℕ+))⁻¹ ∈ Set.range pnatToQPos
  · rcases hmem with ⟨k, hk⟩
    exact False.elim (hw ⟨k * (p : ℕ+), by rw [map_mul, hk, inv_mul_cancel_right]⟩)
  · rw [qposFourier_symm_apply]; exact (mem_hardyTorusSubmodule_iff g.1).mp g.2 _ hmem
private theorem torusNumberOp_hardy_mem (p : Nat.Primes) (g : hardyTorusSubmodule)
    (hg : (g : Lp ℂ 2 torusMeasure) ∈ (torusNumberOp p).domain) :
    torusNumberOp p ⟨(g : Lp ℂ 2 torusMeasure), hg⟩ ∈ hardyTorusSubmodule := by
  rw [mem_hardyTorusSubmodule_iff]; intro w hw
  rw [← qposFourier_symm_apply, qposFourier_symm_torusNumberOp_mk, qposFourier_symm_apply,
    (mem_hardyTorusSubmodule_iff g.1).mp g.2 w hw, mul_zero]
private noncomputable def hpCreateInner (p : Nat.Primes) :
    hardyTorusSubmodule →ₗ[ℂ] Lp ℂ 2 torusMeasure :=
  (mulTorusPrime p).toLinearEquiv.toLinearMap.comp
    (hardyTorusSubmodule.subtype.comp (hardyNumberShiftInvSqrt p).toLinearMap)
/-- Unbounded Holstein--Primakoff creation operator $\hat{N}_p \circ e^{2\pi i \mu_p} \circ
(\hat{N}_p + 1)^{-1/2}$ on `hardyTorusSubmodule`. -/
noncomputable def holsteinPrimakoffCreate (p : Nat.Primes) :
    hardyTorusSubmodule →ₗ.[ℂ] hardyTorusSubmodule where
  domain := (torusNumberOp p).domain.comap (hpCreateInner p)
  toFun :=
    { toFun := fun f ↦ ⟨torusNumberOp p ⟨hpCreateInner p f.1, f.2⟩,
        torusNumberOp_hardy_mem p ⟨hpCreateInner p f.1,
          mulTorusPrime_hardy_mem p (hardyNumberShiftInvSqrt p f.1)⟩ f.2⟩
      map_add' := fun f g ↦ Subtype.ext <| by
        simp only [Submodule.coe_add, map_add]
        exact (torusNumberOp p).map_add ⟨hpCreateInner p f.1, f.2⟩ ⟨hpCreateInner p g.1, g.2⟩
      map_smul' := fun c f ↦ Subtype.ext <| by
        simp only [Submodule.coe_smul, map_smul, RingHom.id_apply]
        exact (torusNumberOp p).map_smul c ⟨hpCreateInner p f.1, f.2⟩ }

/-- Exact Holstein--Primakoff creation identity `unitaryConj bosonFourier (createSite p) =
holsteinPrimakoffCreate p`. -/
theorem unitaryConj_createSite_eq_holsteinPrimakoff (p : Nat.Primes) :
    LinearPMap.unitaryConj bosonFourier (createSite p) = holsteinPrimakoffCreate p := by
  have hdom : (LinearPMap.unitaryConj bosonFourier (createSite p)).domain =
      (holsteinPrimakoffCreate p).domain := by
    ext f; rw [LinearPMap.mem_unitaryConj_domain_iff, createSite_domain, mem_siteDomain_iff]
    change _ ↔ mulTorusPrime p (hardyNumberShiftInvSqrt p f : Lp ℂ 2 torusMeasure) ∈
      (torusNumberOp p).domain
    rw [mem_torusNumberOp_domain_iff, ← (mulRightQPosEquiv (pnatToQPos (p : ℕ+))).summable_iff]
    let v : BosonFock := bosonFourier.symm f
    have hf_eq : f = bosonFourier v := (bosonFourier.apply_symm_apply f).symm
    rw [hf_eq, bosonFourier.symm_apply_apply, hardyNumberShiftInvSqrt_bosonFourier,
      coe_bosonFourier_apply, mulTorusPrime_def]
    let ψ : QPos → ℝ := fun w ↦ (qposPrimeExp (w * pnatToQPos (p : ℕ+)) p : ℝ) ^ 2 *
      ‖qposFourier.symm (mulTorusChar (pnatToQPos (p : ℕ+))
        (qposFourier (bosonToQPosL2 (fockNumberShiftInvSqrt p v)))) (w * pnatToQPos (p : ℕ+))‖ ^ 2
    change Summable _ ↔ Summable ψ
    rw [← pnatToQPos_injective.summable_iff (f := ψ) fun w hw ↦ by
      dsimp only [ψ]; rw [qposFourier_symm_mulTorusChar, mul_inv_cancel_right,
        qposFourier.symm_apply_apply, bosonToQPosL2_apply_of_notMem_range _ hw, norm_zero,
        sq (0 : ℝ), mul_zero, mul_zero]]
    have hterm : (ψ ∘ pnatToQPos) = fun k : ℕ+ ↦ ‖v k‖ ^ 2 * (primeExp p k : ℝ) + ‖v k‖ ^ 2 := by
      ext k; dsimp only [Function.comp_apply, ψ]
      rw [qposFourier_symm_mulTorusChar, mul_inv_cancel_right, qposFourier.symm_apply_apply,
        bosonToQPosL2_apply_pnat, fockNumberShiftInvSqrt_apply, ← map_mul, qposPrimeExp_pnat,
        primeExp_mul, primeExp_prime, ite_eq_left (rfl : p = p), Int.cast_natCast, norm_mul,
        mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (by positivity)]
      have hne : ((primeExp p k + 1 : ℕ) : ℝ) ≠ 0 :=
        by exact_mod_cast Nat.succ_ne_zero (primeExp p k)
      field_simp [hne]; push_cast; ring
    rw [hterm]
    exact ⟨fun hv ↦ hv.add (summable_lp_norm_sq v),
      fun hsum ↦ by simpa using hsum.sub (summable_lp_norm_sq v)⟩
  refine LinearPMap.ext hdom fun f hf₁ hf₂ ↦ Subtype.ext ?_
  let v : BosonFock := bosonFourier.symm f
  change (LinearPMap.unitaryConj bosonFourier (createSite p) ⟨f, hf₁⟩ : Lp ℂ 2 torusMeasure) =
    torusNumberOp p ⟨mulTorusPrime p (hardyNumberShiftInvSqrt p f : Lp ℂ 2 torusMeasure), hf₂⟩
  rw [LinearPMap.unitaryConj_apply]; apply qposFourier.symm.injective; ext w
  rw [coe_bosonFourier_apply, qposFourier.symm_apply_apply]; erw [qposFourier_symm_torusNumberOp_mk]
  rw [mulTorusPrime_def, qposFourier_symm_mulTorusChar]
  have hv_mem : v ∈ siteDomain p := LinearPMap.mem_unitaryConj_domain_iff.mp hf₁
  have hcreate : createSite p ⟨bosonFourier.symm (⟨f, hf₁⟩ :
      (LinearPMap.unitaryConj bosonFourier (createSite p)).domain), hv_mem⟩ =
      createSite p ⟨v, hv_mem⟩ := rfl
  rw [hcreate, show f = bosonFourier v from (bosonFourier.apply_symm_apply f).symm,
    hardyNumberShiftInvSqrt_bosonFourier, coe_bosonFourier_apply, qposFourier.symm_apply_apply]
  by_cases hw : w ∈ Set.range pnatToQPos
  · rcases hw with ⟨k, rfl⟩; rw [bosonToQPosL2_apply_pnat, qposPrimeExp_pnat, Int.cast_natCast]
    erw [createSite_apply]; dsimp only; by_cases hp : (p : ℕ+) ∣ k
    · have hm : PNat.divExact k p * (p : ℕ+) = k := (mul_comm _ _).trans (PNat.mul_div_exact hp)
      have hw_inv : pnatToQPos k * (pnatToQPos (p : ℕ+))⁻¹ = pnatToQPos (PNat.divExact k p) := by
        conv_lhs => enter [1]; rw [← hm]
        rw [map_mul, mul_inv_cancel_right]
      rw [dite_eq_left hp, hw_inv, bosonToQPosL2_apply_pnat, fockNumberShiftInvSqrt_apply]
      generalize PNat.divExact k p = m at hm ⊢; subst k
      rw [primeExp_mul, primeExp_prime, ite_eq_left (rfl : p = p), ← mul_assoc,
        mul_comm ((primeExp p m + 1 : ℕ) : ℂ), sqrt_inv_mul_succ]
    · have hnot : pnatToQPos k * (pnatToQPos (p : ℕ+))⁻¹ ∉ Set.range pnatToQPos := fun ⟨m, hm⟩ ↦ by
        have hmul := congrArg (· * pnatToQPos (p : ℕ+)) hm
        simp only [← map_mul, inv_mul_cancel_right] at hmul
        exact hp ⟨m, (pnatToQPos_injective hmul).symm.trans (mul_comm m p)⟩
      rw [dite_eq_right hp, bosonToQPosL2_apply_of_notMem_range _ hnot, mul_zero]
  · have hnot : w * (pnatToQPos (p : ℕ+))⁻¹ ∉ Set.range pnatToQPos := fun ⟨m, hm⟩ ↦
      hw ⟨m * (p : ℕ+), by rw [map_mul, hm, inv_mul_cancel_right]⟩
    rw [bosonToQPosL2_apply_of_notMem_range _ hw, bosonToQPosL2_apply_of_notMem_range _ hnot,
      mul_zero]

private theorem mulTorusPrime_symm_torusNumberOp_hardy_mem (p : Nat.Primes)
    (f : hardyTorusSubmodule) (hf : (f : Lp ℂ 2 torusMeasure) ∈ (torusNumberOp p).domain) :
    (mulTorusPrime p).symm (torusNumberOp p ⟨(f : Lp ℂ 2 torusMeasure), hf⟩) ∈
      hardyTorusSubmodule := by
  rw [mem_hardyTorusSubmodule_iff]; intro w hw
  rw [← qposFourier_symm_apply, mulTorusPrime_def, mulTorusChar_symm,
    qposFourier_symm_mulTorusChar, inv_inv, qposFourier_symm_torusNumberOp_mk]
  by_cases hmem : w * pnatToQPos (p : ℕ+) ∈ Set.range pnatToQPos
  · rcases hmem with ⟨k, hk⟩
    have hndvd : ¬ (p : ℕ+) ∣ k := fun ⟨m, hm⟩ ↦ hw ⟨m, by
      have h1 : pnatToQPos ((p : ℕ+) * m) * (pnatToQPos (p : ℕ+))⁻¹ = pnatToQPos m := by
        rw [map_mul, mul_comm (pnatToQPos (p : ℕ+)), mul_inv_cancel_right]
      exact (hm ▸ h1).symm.trans (hk ▸ mul_inv_cancel_right w _)⟩
    rw [← hk, qposPrimeExp_pnat, primeExp_eq_zero_of_not_dvd hndvd, Int.ofNat_zero, Int.cast_zero,
      zero_mul]
  · rw [qposFourier_symm_apply, (mem_hardyTorusSubmodule_iff f.1).mp f.2 _ hmem, mul_zero]
/-- Unbounded Holstein--Primakoff annihilation core operator
$(\hat{N}_p + 1)^{-1/2} \circ e^{-2\pi i \mu_p} \circ \hat{N}_p$ on
$D(\hat{N}_p) \cap H^2(\mathbb{T}^\omega)$. -/
noncomputable def holsteinPrimakoffAnnihilCore (p : Nat.Primes) :
    hardyTorusSubmodule →ₗ.[ℂ] hardyTorusSubmodule where
  domain := (torusNumberOp p).domain.comap hardyTorusSubmodule.subtype
  toFun :=
    { toFun := fun f ↦ hardyNumberShiftInvSqrt p
        ⟨(mulTorusPrime p).symm (torusNumberOp p ⟨f.1.1, f.2⟩),
          mulTorusPrime_symm_torusNumberOp_hardy_mem p f.1 f.2⟩
      map_add' := fun f g ↦ by
        rw [← map_add]; congr 1; apply Subtype.ext
        change (mulTorusPrime p).symm (torusNumberOp p (⟨f.1.1, f.2⟩ + ⟨g.1.1, g.2⟩)) = _
        rw [(torusNumberOp p).map_add, map_add]; rfl
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← map_smul]; congr 1; apply Subtype.ext
        change (mulTorusPrime p).symm (torusNumberOp p (c • ⟨f.1.1, f.2⟩)) = _
        rw [(torusNumberOp p).map_smul, map_smul]; rfl }
@[simp] theorem mem_holsteinPrimakoffAnnihilCore_domain_iff (p : Nat.Primes)
    (f : hardyTorusSubmodule) :
    f ∈ (holsteinPrimakoffAnnihilCore p).domain ↔
      (f : Lp ℂ 2 torusMeasure) ∈ (torusNumberOp p).domain := by rfl
/-- On $D(\hat{N}_p) \cap H^2(\mathbb{T}^\omega)$, `holsteinPrimakoffAnnihilCore p` is a
restriction of `unitaryConj bosonFourier (annihilSite p)`. -/
theorem holsteinPrimakoffAnnihilCore_le_unitaryConj_annihilSite (p : Nat.Primes) :
    holsteinPrimakoffAnnihilCore p ≤ LinearPMap.unitaryConj bosonFourier (annihilSite p) := by
  have hdom : (holsteinPrimakoffAnnihilCore p).domain ≤
      (LinearPMap.unitaryConj bosonFourier (annihilSite p)).domain := fun f hf ↦ by
    rw [LinearPMap.mem_unitaryConj_domain_iff, annihilSite_domain, mem_siteDomain_iff]
    have hv : bosonFourier.symm f ∈ siteNumberDomain p := by
      rw [← bosonFourier_mem_torusNumberOp_domain_iff, bosonFourier.apply_symm_apply]
      exact (mem_holsteinPrimakoffAnnihilCore_domain_iff p f).mp hf
    exact Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun k ↦ mul_le_mul_of_nonneg_left
        (by exact_mod_cast Nat.le_self_pow (by norm_num) (primeExp p k)) (sq_nonneg _))
      ((mem_siteNumberDomain_iff _ _).mp hv)
  refine ⟨hdom, fun f y hfy ↦ Subtype.ext ?_⟩
  let v : BosonFock := bosonFourier.symm f.1
  have hf_eq : f.1 = bosonFourier v := (bosonFourier.apply_symm_apply f.1).symm
  let g : hardyTorusSubmodule := ⟨(mulTorusPrime p).symm (torusNumberOp p ⟨f.1.1, f.2⟩),
    mulTorusPrime_symm_torusNumberOp_hardy_mem p f.1 f.2⟩
  rw [show y = ⟨f.1, hdom f.2⟩ from Subtype.ext hfy.symm]
  change (hardyNumberShiftInvSqrt p g : Lp ℂ 2 torusMeasure) =
    (LinearPMap.unitaryConj bosonFourier (annihilSite p) ⟨f.1, hdom f.2⟩ : Lp ℂ 2 torusMeasure)
  rw [LinearPMap.unitaryConj_apply]
  have hg_symm : ∀ k : ℕ+, bosonFourier.symm g k =
      ((primeExp p k + 1 : ℕ) : ℂ) * v (k * (p : ℕ+)) := fun k ↦ by
    rw [bosonFourier_symm_apply, ← qposFourier_symm_apply]
    change qposFourier.symm ((mulTorusPrime p).symm (torusNumberOp p ⟨f.1.1, f.2⟩))
      (pnatToQPos k) = _
    rw [mulTorusPrime_def, mulTorusChar_symm, qposFourier_symm_mulTorusChar, inv_inv]
    erw [qposFourier_symm_torusNumberOp_mk]
    rw [← map_mul, qposPrimeExp_pnat, primeExp_mul, primeExp_prime, ite_eq_left (rfl : p = p)]
    rw [show f.1.1 = (bosonFourier v : Lp ℂ 2 torusMeasure) from congrArg Subtype.val hf_eq,
      coe_bosonFourier_apply, qposFourier.symm_apply_apply, bosonToQPosL2_apply_pnat]
    push_cast; rfl
  have hv_mem : v ∈ siteDomain p := LinearPMap.mem_unitaryConj_domain_iff.mp (hdom f.2)
  have hann : annihilSite p ⟨bosonFourier.symm (⟨f.1, hdom f.2⟩ :
      (LinearPMap.unitaryConj bosonFourier (annihilSite p)).domain), hv_mem⟩ =
      annihilSite p ⟨v, hv_mem⟩ := rfl
  rw [hann, ← bosonFourier.apply_symm_apply g, hardyNumberShiftInvSqrt_bosonFourier]
  congr 1; apply congrArg bosonFourier; ext k
  rw [fockNumberShiftInvSqrt_apply, hg_symm k, ← mul_assoc, sqrt_inv_mul_succ]
  erw [annihilSite_apply]
/-- Holstein--Primakoff annihilation identity on every integral Fourier mode. -/
theorem holsteinPrimakoffAnnihilCore_mode (p : Nat.Primes) (k : ℕ+) :
    holsteinPrimakoffAnnihilCore p
        ⟨⟨torusCharLp (pnatToQPos k), torusCharLp_pnat_mem_hardyTorusSubmodule k⟩,
          (mem_holsteinPrimakoffAnnihilCore_domain_iff p _).mpr
            (torusCharLp_mem_torusNumberOp_domain p (pnatToQPos k))⟩ =
      LinearPMap.unitaryConj bosonFourier (annihilSite p)
        ⟨bosonFourier (ket k), LinearPMap.map_mem_unitaryConj_domain bosonFourier (annihilSite p)
          ⟨ket k, ket_mem_siteDomain p k⟩⟩ :=
  (holsteinPrimakoffAnnihilCore_le_unitaryConj_annihilSite p).2 (bosonFourier_ket k).symm

private theorem adjoint_unitaryConj_eq {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    (U : H ≃ₗᵢ[ℂ] H') (A : H →ₗ.[ℂ] H) (hdense : Dense (A.domain : Set H)) :
    (LinearPMap.unitaryConj U A)† = LinearPMap.unitaryConj U (A†) := by
  have hdenseU := LinearPMap.dense_unitaryConj_domain U A hdense
  have hfa : (LinearPMap.unitaryConj U A).IsFormalAdjoint (LinearPMap.unitaryConj U (A†)) := by
    intro x y; rw [LinearPMap.unitaryConj_apply, LinearPMap.unitaryConj_apply]
    conv_lhs => rw [← U.apply_symm_apply (y : H'), U.inner_map_map]
    conv_rhs => rw [← U.apply_symm_apply (x : H'), U.inner_map_map]
    exact (LinearPMap.adjoint_isFormalAdjoint hdense).symm
      ⟨U.symm (x : H'), LinearPMap.mem_unitaryConj_domain_iff.mp x.2⟩
      ⟨U.symm (y : H'), LinearPMap.mem_unitaryConj_domain_iff.mp y.2⟩
  refine le_antisymm (LinearPMap.le_of_eqLocus_ge fun w hw ↦ ?_) (hfa.le_adjoint hdenseU)
  have hwit : ∀ u : A.domain,
      ⟪U.symm ((LinearPMap.unitaryConj U A)† ⟨w, hw⟩), (u : H)⟫_ℂ = ⟪U.symm w, A u⟫_ℂ := fun u ↦ by
    have h := LinearPMap.adjoint_isFormalAdjoint (T := LinearPMap.unitaryConj U A) hdenseU ⟨w, hw⟩
      ⟨U (u : H), LinearPMap.map_mem_unitaryConj_domain U A u⟩
    rw [LinearPMap.unitaryConj_apply_map] at h
    rw [← U.inner_map_map _ (u : H), U.apply_symm_apply, h, ← U.inner_map_map (U.symm w) (A u),
      U.apply_symm_apply]
  have hmem : U.symm w ∈ A†.domain := LinearPMap.mem_adjoint_domain_of_exists _ ⟨_, hwit⟩
  refine ⟨hw, (LinearPMap.mem_unitaryConj_domain_iff (U := U) (A := A†)).mpr hmem, ?_⟩
  apply U.symm.injective; rw [LinearPMap.unitaryConj_apply, U.symm_apply_apply]
  exact (LinearPMap.adjoint_apply_eq hdense ⟨U.symm w, hmem⟩ hwit).symm
/-- Exact Holstein--Primakoff annihilation identity on `siteDomain p`: the adjoint of
`holsteinPrimakoffCreate p` equals `unitaryConj bosonFourier (annihilSite p)`. -/
theorem adjoint_holsteinPrimakoffCreate_eq_unitaryConj_annihilSite (p : Nat.Primes) :
    (holsteinPrimakoffCreate p)† = LinearPMap.unitaryConj bosonFourier (annihilSite p) := by
  rw [← unitaryConj_createSite_eq_holsteinPrimakoff,
    adjoint_unitaryConj_eq bosonFourier (createSite p) (dense_siteDomain p),
    adjoint_createSite_eq_annihilSite]

/-! ### Special phase unitary $U_{\vec{\mu}}$ and unbounded $\ell_1$ Fourier representation -/

private noncomputable def phaseUnitaryVec (μ : PrimeTorus) (v : BosonFock) : BosonFock :=
  ⟨fun k : ℕ+ ↦ torusChar (pnatToQPos k) μ * v k, memℓp_gen <| by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact (summable_lp_norm_sq v).congr fun k ↦ by rw [norm_mul, norm_torusChar_apply, one_mul]⟩
/-- Special phase unitary operator $U_{\vec{\mu}} : \ell^2(\mathbb{N}_+) \simeq_{\ell i}
\ell^2(\mathbb{N}_+)$ acting diagonally on $|k\rangle$ by $e^{2\pi i \vec{k}\cdot\vec{\mu}}$. -/
noncomputable def phaseUnitary (μ : PrimeTorus) : BosonFock ≃ₗᵢ[ℂ] BosonFock where
  toFun := phaseUnitaryVec μ
  invFun := phaseUnitaryVec (-μ)
  left_inv v := lp.ext <| funext fun k ↦ by
    dsimp only [phaseUnitaryVec]
    rw [← mul_assoc, ← torusChar_eval_add, neg_add_cancel, torusChar_eval_zero, one_mul]
  right_inv v := lp.ext <| funext fun k ↦ by
    dsimp only [phaseUnitaryVec]
    rw [← mul_assoc, ← torusChar_eval_add, add_neg_cancel, torusChar_eval_zero, one_mul]
  map_add' _ _ := lp.ext <| funext fun _ ↦ mul_add _ _ _
  map_smul' c v := lp.ext <| funext fun k ↦ by
    change torusChar (pnatToQPos k) μ * (c * v k) = c * (torusChar (pnatToQPos k) μ * v k); ring
  norm_map' v := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [lp_norm_sq_eq_tsum, lp_norm_sq_eq_tsum]
    exact tsum_congr fun k ↦ by
      change ‖torusChar (pnatToQPos k) μ * v k‖ ^ 2 = ‖v k‖ ^ 2
      rw [norm_mul, norm_torusChar_apply, one_mul]
@[simp] theorem phaseUnitary_apply (μ : PrimeTorus) (v : BosonFock) (k : ℕ+) :
    phaseUnitary μ v k = torusChar (pnatToQPos k) μ * v k := by rfl
@[simp] theorem phaseUnitary_ket (μ : PrimeTorus) (k : ℕ+) :
    phaseUnitary μ (ket k) = torusChar (pnatToQPos k) μ • ket k := by
  ext j; by_cases hjk : j = k <;> simp [phaseUnitary_apply, ket_apply, hjk]
@[simp] theorem phaseUnitary_zero : phaseUnitary 0 = LinearIsometryEquiv.refl ℂ BosonFock := by
  ext v k; simp [phaseUnitary_apply]
/-- Group homomorphism law $U_{\vec{\mu} + \vec{\nu}} = U_{\vec{\mu}} \circ U_{\vec{\nu}}$. -/
theorem phaseUnitary_add (μ ν : PrimeTorus) :
    phaseUnitary (μ + ν) = (phaseUnitary ν).trans (phaseUnitary μ) := by
  ext v k; change phaseUnitary (μ + ν) v k = phaseUnitary μ (phaseUnitary ν v) k
  rw [phaseUnitary_apply, phaseUnitary_apply, phaseUnitary_apply, torusChar_eval_add, mul_assoc]
theorem phaseUnitary_add_apply (μ ν : PrimeTorus) (v : BosonFock) :
    phaseUnitary (μ + ν) v = phaseUnitary μ (phaseUnitary ν v) := by rw [phaseUnitary_add]; rfl
@[simp] theorem phaseUnitary_neg_eq_symm (μ : PrimeTorus) :
    phaseUnitary (-μ) = (phaseUnitary μ).symm := LinearIsometryEquiv.ext fun _ ↦ rfl

/-- Infinitesimal generator of $t \mapsto U_{t\vec{\theta}}$ on basis kets $|k\rangle$, yielding
$2\pi i \sum_{p \mid k} \theta_p \hat{N}_p |k\rangle$. -/
theorem hasDerivAt_phaseUnitary_ket (θ : Nat.Primes → ℝ) (k : ℕ+) :
    HasDerivAt (fun t : ℝ ↦ phaseUnitary (fun p ↦ ((t * θ p : ℝ) : UnitAddCircle)) (ket k))
      ((2 * Real.pi * Complex.I) • ∑ p ∈ primeFactorFinset k,
        (θ p : ℂ) • siteNumberOp p ⟨ket k, ket_mem_siteNumberDomain p k⟩) 0 := by
  let c : ℂ := 2 * Real.pi * Complex.I * ∑ p ∈ primeFactorFinset k, (θ p : ℂ) * (primeExp p k : ℂ)
  have hchar : ∀ t : ℝ, torusChar (pnatToQPos k) (fun p ↦ ((t * θ p : ℝ) : UnitAddCircle)) =
      Complex.exp (c * t) := fun t ↦ by
    rw [torusChar_apply, support_qposPrimeExp_pnat]
    have hprod : (∏ p ∈ primeFactorFinset k,
        fourier (T := (1 : ℝ)) (qposPrimeExp (pnatToQPos k) p) ((t * θ p : ℝ) : UnitAddCircle)) =
        ∏ p ∈ primeFactorFinset k,
          Complex.exp (2 * Real.pi * Complex.I * ((θ p : ℂ) * (primeExp p k : ℂ)) * t) :=
      Finset.prod_congr rfl fun p _ ↦ by
        rw [qposPrimeExp_pnat, fourier_coe_apply]; congr 1; push_cast; ring
    rw [hprod, ← Complex.exp_sum]; congr 1
    simp only [c, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  have hscalar : HasDerivAt
      (fun t : ℝ ↦ torusChar (pnatToQPos k) (fun p ↦ ((t * θ p : ℝ) : UnitAddCircle))) c 0 := by
    simp_rw [hchar]; simpa [c] using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ)).const_mul c).cexp
  have hket := hscalar.smul_const (ket k); simp_rw [← phaseUnitary_ket] at hket
  refine hket.congr_deriv ?_
  simp only [siteNumberOp_ket, smul_smul, ← Finset.sum_smul, c, Finset.mul_sum, mul_assoc]

/-- Infinitesimal generator of $t \mapsto U_{t\vec{\theta}}$ on any finitely supported state
$v \in \mathrm{span}_{\mathbb{C}}\{|k\rangle\}$ for $\theta$ supported in $F$. -/
theorem hasDerivAt_phaseUnitary_of_mem_span_ket (F : Finset Nat.Primes) (θ : Nat.Primes → ℝ)
    (hθ : ∀ p ∉ F, θ p = 0) {v : BosonFock} (hv : v ∈ Submodule.span ℂ (Set.range ket)) :
    ∃ hvN : ∀ p : Nat.Primes, v ∈ (siteNumberOp p).domain,
      HasDerivAt (fun t : ℝ ↦ phaseUnitary (fun p ↦ ((t * θ p : ℝ) : UnitAddCircle)) v)
        ((2 * Real.pi * Complex.I) • ∑ p ∈ F, (θ p : ℂ) • siteNumberOp p ⟨v, hvN p⟩) 0 := by
  classical
  let K : Submodule ℂ BosonFock := Submodule.span ℂ (Set.range ket)
  let U : ℝ → BosonFock ≃ₗᵢ[ℂ] BosonFock := fun t ↦
    phaseUnitary (fun p ↦ ((t * θ p : ℝ) : UnitAddCircle))
  have hspan_mem : ∀ w ∈ K, ∀ p, w ∈ (siteNumberOp p).domain := fun w hw p ↦
    Submodule.span_le.mpr
      (by rintro _ ⟨k, rfl⟩; rw [siteNumberOp_domain]; exact ket_mem_siteNumberDomain p k) hw
  refine ⟨hspan_mem v hv, ?_⟩; change HasDerivAt (fun t : ℝ ↦ U t v) _ 0
  induction hv using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨k, rfl⟩; refine (hasDerivAt_phaseUnitary_ket θ k).congr_deriv ?_; congr 1
      have h1 : (∑ p ∈ primeFactorFinset k,
          (θ p : ℂ) • siteNumberOp p ⟨ket k, ket_mem_siteNumberDomain p k⟩) =
          ∑ p ∈ primeFactorFinset k ∪ F,
            (θ p : ℂ) • siteNumberOp p ⟨ket k, ket_mem_siteNumberDomain p k⟩ :=
        Finset.sum_subset Finset.subset_union_left fun p _ hp ↦ by
          rw [siteNumberOp_ket, primeExp_eq_zero_of_not_dvd (mem_primeFactorFinset_iff.not.mp hp),
            Nat.cast_zero, zero_smul, smul_zero]
      have h2 : (∑ p ∈ F, (θ p : ℂ) • siteNumberOp p ⟨ket k, ket_mem_siteNumberDomain p k⟩) =
          ∑ p ∈ primeFactorFinset k ∪ F,
            (θ p : ℂ) • siteNumberOp p ⟨ket k, ket_mem_siteNumberDomain p k⟩ :=
        Finset.sum_subset Finset.subset_union_right fun p _ hp ↦ by
          rw [hθ p hp, Complex.ofReal_zero, zero_smul]
      exact (h1.trans h2.symm).trans (Finset.sum_congr rfl fun p _ ↦
        congrArg ((θ p : ℂ) • ·) (congrArg (siteNumberOp p) (Subtype.ext rfl)))
  | zero =>
      rw [show (fun t : ℝ ↦ U t 0) = fun _ ↦ 0 from funext fun t ↦ map_zero (U t)]
      refine (hasDerivAt_const (0 : ℝ) (0 : BosonFock)).congr_deriv ?_
      rw [Finset.sum_eq_zero fun p _ ↦ by
        rw [show (⟨0, hspan_mem 0 K.zero_mem p⟩ : (siteNumberOp p).domain) = 0 from Subtype.ext rfl,
          (siteNumberOp p).map_zero, smul_zero], smul_zero]
  | add x y hx hy ihx ihy =>
      rw [show (fun t : ℝ ↦ U t (x + y)) = fun t ↦ U t x + U t y from
        funext fun t ↦ map_add (U t) x y]
      refine (ihx.add ihy).congr_deriv ?_; rw [← smul_add, ← Finset.sum_add_distrib]; congr 1
      refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [← smul_add]; congr 1
      exact ((siteNumberOp p).map_add ⟨x, hspan_mem x hx p⟩ ⟨y, hspan_mem y hy p⟩).symm
  | smul c x hx ihx =>
      rw [show (fun t : ℝ ↦ U t (c • x)) = fun t ↦ c • U t x from
        funext fun t ↦ map_smul (U t) c x]
      refine (ihx.const_smul c).congr_deriv ?_; rw [smul_comm c, Finset.smul_sum]; congr 1
      refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [smul_comm c]; congr 1
      exact ((siteNumberOp p).map_smul c ⟨x, hspan_mem x hx p⟩).symm

/-- Dense $\ell^1(\mathbb{N}_+)$ domain $\{v \in \ell^2(\mathbb{N}_+) : \sum_k |v_k| < \infty\}$
inside `BosonFock`. -/
def l1Domain : Submodule ℂ BosonFock where
  carrier := { v : BosonFock | Summable (fun k : ℕ+ ↦ ‖v k‖) }
  zero_mem' := by rw [Set.mem_ofPred_eq]; simp
  add_mem' {u v} hu hv := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun k ↦ norm_add_le (u k) (v k)) (hu.add hv)
  smul_mem' c {v} hv := (hv.mul_left ‖c‖).congr fun k ↦ (norm_smul c (v k)).symm
@[simp] theorem mem_l1Domain_iff (v : BosonFock) :
    v ∈ l1Domain ↔ Summable (fun k : ℕ+ ↦ ‖v k‖) := Iff.rfl
/-- Every basis ket $|k\rangle$ belongs to `l1Domain`. -/
theorem ket_mem_l1Domain (k : ℕ+) : ket k ∈ l1Domain :=
  summable_of_ne_finset_zero (s := {k}) fun j hj ↦ by
    rw [Finset.mem_singleton] at hj; simp [ket_apply, hj]
/-- Unbounded linear functional $\ell_1 : D(\ell_1) \to \mathbb{C}$ summing coordinates
$\sum_{k \in \mathbb{N}_+} v_k$. -/
noncomputable def l1Functional : BosonFock →ₗ.[ℂ] ℂ where
  domain := l1Domain
  toFun :=
    { toFun := fun v ↦ ∑' k : ℕ+, (v : BosonFock) k
      map_add' := fun u v ↦ (Summable.of_norm u.2).tsum_add (Summable.of_norm v.2)
      map_smul' := fun c v ↦ by
        rw [RingHom.id_apply, ← (Summable.of_norm v.2).tsum_const_smul c]; rfl }
@[simp] theorem l1Functional_domain : l1Functional.domain = l1Domain := by rfl
@[simp] theorem l1Functional_apply (v : l1Functional.domain) :
    l1Functional v = ∑' k : ℕ+, (v : BosonFock) k := by rfl
/-- Subtype-constructor evaluation formula for `l1Functional`. -/
theorem l1Functional_mk (v : BosonFock) (hv : v ∈ l1Functional.domain) :
    l1Functional ⟨v, hv⟩ = ∑' k : ℕ+, v k := by rfl
/-- The coordinate-sum functional `l1Functional` is unbounded on `BosonFock`. -/
theorem l1Functional_unbounded :
    ∀ C : ℝ, ∃ v : l1Functional.domain, C * ‖(v : BosonFock)‖ < ‖l1Functional v‖ := by
  intro C; let N : ℕ := Nat.ceil (max C 0 ^ 2) + 1; have hNpos : 0 < N := Nat.succ_pos _
  let S : Finset ℕ+ := Finset.univ.map ⟨fun i : Fin N ↦ ⟨i.1 + 1, Nat.succ_pos _⟩,
    fun _ _ h ↦ Fin.ext (Nat.succ.inj (congrArg PNat.val h))⟩
  have hcard : S.card = N := by simp [S]
  let w : BosonFock := ∑ k ∈ S, ket k
  have hw_mem : w ∈ l1Functional.domain :=
    Submodule.sum_mem _ fun k _ ↦ (l1Functional_domain ▸ ket_mem_l1Domain k)
  refine ⟨⟨w, hw_mem⟩, ?_⟩
  have hl1 : l1Functional ⟨w, hw_mem⟩ = (N : ℂ) := by
    have hket_l1 : ∀ k : ℕ+,
        l1Functional.toFun ⟨ket k, l1Functional_domain ▸ ket_mem_l1Domain k⟩ = 1 := fun k ↦ by
      change l1Functional ⟨ket k, l1Functional_domain ▸ ket_mem_l1Domain k⟩ = 1
      rw [l1Functional_mk, tsum_eq_single k (fun j hj ↦ by simp [ket_apply, hj])]; simp [ket_apply]
    have hsum_eq : (⟨w, hw_mem⟩ : l1Functional.domain) =
        ∑ k ∈ S, ⟨ket k, l1Functional_domain ▸ ket_mem_l1Domain k⟩ := Subtype.ext (by simp [w])
    change l1Functional.toFun ⟨w, hw_mem⟩ = _; rw [hsum_eq, map_sum]; simp [hket_l1, hcard]
  have hnorm : ‖w‖ = Real.sqrt (N : ℝ) := by
    have hinner : ⟪w, w⟫_ℂ = (N : ℂ) := by
      simp only [w, sum_inner, inner_sum, inner_ket_ket]
      rw [Finset.sum_congr rfl fun k hk ↦ by rw [Finset.sum_ite_eq', ite_eq_left hk],
        Finset.sum_const, hcard, nsmul_one]
    have hre := congrArg Complex.re hinner; rw [inner_self_eq_norm_sq_to_K] at hre
    have hsq : ‖w‖ ^ 2 = (N : ℝ) := by exact_mod_cast hre
    rw [← hsq, Real.sqrt_sq (norm_nonneg w)]
  rw [hl1, Complex.norm_natCast, show ((⟨w, hw_mem⟩ : l1Functional.domain) : BosonFock) = w from
    rfl, hnorm]
  by_cases hC : C ≤ 0
  · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hC (Real.sqrt_nonneg _))
      (Nat.cast_pos.mpr hNpos)
  · have hCp : 0 < C := not_le.mp hC
    have hC2 : C ^ 2 < (N : ℝ) := by
      have h1 : C ^ 2 ≤ (Nat.ceil (max C 0 ^ 2) : ℝ) := by
        simpa [max_eq_left hCp.le] using Nat.le_ceil (max C 0 ^ 2)
      have h2 : (N : ℝ) = (Nat.ceil (max C 0 ^ 2) : ℝ) + 1 := by simp [N]
      linarith
    exact (mul_lt_mul_of_pos_right ((Real.sqrt_sq hCp.le) ▸ Real.sqrt_lt_sqrt (sq_nonneg C) hC2)
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hNpos))).trans_eq
      (Real.mul_self_sqrt (Nat.cast_nonneg N))
/-- `l1Domain` is invariant under every phase unitary `phaseUnitary μ`. -/
theorem phaseUnitary_mem_l1Domain (μ : PrimeTorus) {f : BosonFock} (hf : f ∈ l1Domain) :
    phaseUnitary μ f ∈ l1Domain :=
  hf.congr fun k ↦ by rw [phaseUnitary_apply, norm_mul, norm_torusChar_apply, one_mul]
/-- Unconditional $L^2(\mathbb{T}^\omega)$ convergence of the Fourier series for every
$f \in \ell^2(\mathbb{N}_+)$. -/
theorem hasSum_bosonFourier (f : BosonFock) :
    HasSum (fun k : ℕ+ ↦ f k • torusCharLp (pnatToQPos k))
      (bosonFourier f : Lp ℂ 2 torusMeasure) := by
  let Φ : BosonFock →L[ℂ] Lp ℂ 2 torusMeasure := hardyTorusSubmodule.subtypeL.comp
    (bosonFourier.toContinuousLinearEquiv : BosonFock →L[ℂ] hardyTorusSubmodule)
  refine ((hasSum_ket_repr f).mapL Φ).congr_fun fun k ↦ ?_
  symm; change (bosonFourier (f k • ket k) : Lp ℂ 2 torusMeasure) = _
  rw [map_smul, Submodule.coe_smul, coe_bosonFourier_ket]
/-- Filter-limit formulation of unconditional $L^2(\mathbb{T}^\omega)$ convergence of finite
Fourier sums for every $f \in \ell^2(\mathbb{N}_+)$. -/
theorem tendsto_finset_sum_bosonFourier (f : BosonFock) :
    Filter.Tendsto (fun F : Finset ℕ+ ↦ ∑ k ∈ F, f k • torusCharLp (pnatToQPos k))
      Filter.atTop (nhds (bosonFourier f : Lp ℂ 2 torusMeasure)) := hasSum_bosonFourier f
/-- Finite coordinate sum of `phaseUnitary μ f` equals the finite trigonometric polynomial at
$\vec{\mu}$. -/
theorem sum_phaseUnitary_apply (μ : PrimeTorus) (f : BosonFock) (F : Finset ℕ+) :
    ∑ k ∈ F, phaseUnitary μ f k = ∑ k ∈ F, f k * torusChar (pnatToQPos k) μ :=
  Finset.sum_congr rfl fun k _ ↦ by rw [phaseUnitary_apply, mul_comm]
/-- Continuity of $\vec{\mu} \mapsto \ell_1(U_{\vec{\mu}} f)$ on `PrimeTorus` for $f \in D(\ell_1)$.
-/
theorem continuous_l1Functional_phaseUnitary {f : BosonFock} (hf : f ∈ l1Domain) :
    Continuous (fun μ : PrimeTorus ↦
      l1Functional ⟨phaseUnitary μ f, l1Functional_domain ▸ phaseUnitary_mem_l1Domain μ hf⟩) := by
  simp only [l1Functional_mk, phaseUnitary_apply]
  exact continuous_tsum (fun k ↦ (torusChar (pnatToQPos k)).continuous.mul continuous_const) hf
    fun k μ ↦ by rw [norm_mul, norm_torusChar_apply, one_mul]
/-- Almost-everywhere Fourier-duality identity $(\mathrm{FT}\, f)(\vec{\mu}) =
(\ell_1 \circ U_{\vec{\mu}})(f)$ for every $f \in D(\ell_1)$. -/
theorem bosonFourier_ae_eq_l1Functional_phaseUnitary {f : BosonFock} (hf : f ∈ l1Domain) :
    (bosonFourier f : Lp ℂ 2 torusMeasure) =ᵐ[torusMeasure] fun μ : PrimeTorus ↦
      l1Functional ⟨phaseUnitary μ f, l1Functional_domain ▸ phaseUnitary_mem_l1Domain μ hf⟩ := by
  have hsumC : Summable (fun k : ℕ+ ↦ f k • torusChar (pnatToQPos k)) :=
    Summable.of_norm_bounded hf fun k ↦ by
      rw [norm_smul]; exact mul_le_of_le_one_right (norm_nonneg _)
        ((ContinuousMap.norm_le _ zero_le_one).mpr fun μ ↦ (norm_torusChar_apply _ μ).le)
  let G : C(PrimeTorus, ℂ) := ∑' k : ℕ+, f k • torusChar (pnatToQPos k)
  let L : C(PrimeTorus, ℂ) →L[ℂ] Lp ℂ 2 torusMeasure :=
    ContinuousMap.toLp (E := ℂ) 2 torusMeasure ℂ
  have hsumL : HasSum (fun k : ℕ+ ↦ f k • torusCharLp (pnatToQPos k)) (L G) :=
    (hsumC.hasSum.mapL L).congr_fun fun k ↦ by symm; rw [map_smul, ← torusCharLp_def]
  rw [(hasSum_bosonFourier f).unique hsumL]
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) torusMeasure (𝕜 := ℂ) G] with μ hμ
  rw [hμ, l1Functional_mk]
  let evalCLM : C(PrimeTorus, ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ μ
  change evalCLM G = _; rw [evalCLM.map_tsum hsumC]
  exact tsum_congr fun k ↦ by simp [evalCLM, phaseUnitary_apply, mul_comm]
/-- Harmonic Fock vector $f_k = 1 / k$ in `BosonFock` witnessing $D(\ell_1) \subsetneq
\ell^2(\mathbb{N}_+)$. -/
noncomputable def harmonicBosonState : BosonFock :=
  ⟨fun k : ℕ+ ↦ (1 : ℂ) / (k : ℕ), memℓp_gen <| by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    have h2 : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    exact (h2.comp_injective PNat.coe_injective).congr fun k ↦ by simp⟩
@[simp] theorem harmonicBosonState_apply (k : ℕ+) :
    harmonicBosonState k = (1 : ℂ) / (k : ℕ) := by rfl
/-- The harmonic state $f_k = 1 / k$ in `BosonFock` does not belong to `l1Domain`. -/
theorem harmonicBosonState_notMem_l1Domain : harmonicBosonState ∉ l1Domain := by
  rw [mem_l1Domain_iff]; intro hsum; apply Real.not_summable_natCast_inv
  refine (PNat.coe_injective.summable_iff (f := fun n : ℕ ↦ (n : ℝ)⁻¹) fun n hn ↦ ?_).mp ?_
  · have hn0 : n = 0 := by_contra fun hne ↦ hn ⟨⟨n, Nat.pos_of_ne_zero hne⟩, rfl⟩
    subst hn0; simp
  · exact hsum.congr fun k ↦ by dsimp only [Function.comp_apply]; simp [harmonicBosonState_apply]
/-- Pointwise divergence of $\sum_{k \in \mathbb{N}_+} (U_0 f_{\mathrm{harm}})_k$ at
$\vec{\mu} = 0$. -/
theorem not_summable_phaseUnitary_zero_harmonicBosonState :
    ¬ Summable (fun k : ℕ+ ↦ phaseUnitary 0 harmonicBosonState k) := by
  intro hsum; apply harmonicBosonState_notMem_l1Domain; rw [mem_l1Domain_iff]
  refine (hsum.hasSum.mapL Complex.reCLM).summable.congr fun k ↦ ?_
  dsimp only [Function.comp_apply, Complex.reCLM_apply]
  rw [phaseUnitary_apply, torusChar_eval_zero, one_mul, harmonicBosonState_apply]
  have hcast : ((1 : ℂ) / (k : ℕ)) = (((k : ℕ) : ℝ)⁻¹ : ℝ) := by push_cast; simp [one_div]
  rw [hcast, Complex.ofReal_re, norm_real, Real.norm_of_nonneg (by positivity)]

end Papers.arxiv_2412_05991
