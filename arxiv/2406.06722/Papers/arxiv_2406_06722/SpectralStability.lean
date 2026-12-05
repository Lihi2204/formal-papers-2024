module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Locke, Dmitry E. Pelinovsky, "On
   smooth and peaked traveling waves in a local model for shallow water waves",
   arXiv:2406.06722, https://arxiv.org/abs/2406.06722. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06722.OrbitalStability
public import TauCeti.Analysis.Semigroups.Group.Resolvent
public import TauCeti.Analysis.Semigroups.Generator.ComplexLinear
public import TauCeti.Analysis.Semigroups.Generator.Similarity

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Complex $C_0$-Group Spectrum on the Imaginary Axis (Remark 6)

Constructs the complex Hilbert space `H1ComplexSpace hc` on $H^1_{\mathrm{per}}(\mathbb{T};
\mathbb{C})$ equipped with the Hermitian shifted Sturm–Liouville pairing `slEnergyPairingComplex`,
conjugates the linearized wave evolution group `linWaveGroup hc` to a complex-linear
strongly continuous group `linWaveComplexGroup hc` with complex generator
`linWaveComplexGenerator hc`, proves the global two-sided quadratic growth bound on all complex
initial data $u_0 \in H^1_{\mathrm{per}}(\mathbb{T}; \mathbb{C})$, and deduces the full
unbounded-operator spectral inclusion $\sigma(A_{\mathrm{lin}}) \subseteq i\mathbb{R}$
(`spec-stab-KdV`, Remark 6, lines 359–367) for Spencer Locke and Dmitry E. Pelinovsky,
*On smooth and peaked traveling waves in a local model for shallow water waves*
(`arXiv:2406.06722`).

## Main declarations
- `slEnergyPairingComplex`, `H1ComplexSpace`, `H1ComplexSpace.toEnergyEquiv`: complex Hermitian
  inner product on $H^1_{\mathrm{per}}(\mathbb{T}; \mathbb{C})$ compatible with `H1EnergySpace`.
- `linWaveComplexGroup`, `linWaveComplexGenerator`, `linWaveComplexGroup_isComplexLinear`,
  `linWaveComplexGroup_complexGenerator_eq`: complex-linear $C_0$-group realization of
  `lin-model` and identification of its complex generator.
- `linWaveGroup_quadratic_growth`, `linWaveComplexGroup_hasGrowthBound`: two-sided quadratic
  orbit bound $\|(U(t) u_0)\|_{H^1} \le C_2 (1 + |t|^2) \|u_0\|_{H^1}$ for all complex
  $u_0 \in H^1_{\mathrm{per}}(\mathbb{T}; \mathbb{C})$ and arbitrary $\omega > 0$ exponential
  growth bounds `(ω, M)` for `linWaveComplexGroup hc`.
- `linWaveComplexGenerator_spectrum_subset_imaginary`,
  `zero_mem_linWaveComplexGenerator_spectrum`: full spectral stability inclusion
  $\sigma(A_{\mathrm{lin}}) \subseteq \{z \in \mathbb{C} : \mathrm{Re}(z) = 0\}$ and
  $0 \in \sigma(A_{\mathrm{lin}})$.

## Source correspondence
- `ToyModelBabenkoFin.tex` (`arXiv:2406.06722`):
  - Remark 6 (`spec-stab-KdV`, lines 359–367) and `lin-model` (eq. 264).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2406_06722

open Set Filter MeasureTheory intervalIntegral TauCeti TauCeti.Semigroups
open scoped Topology InnerProductSpace

local instance instFactTwoPiPosSpec : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### Complex Hermitian Energy Pairing and Complex Hilbert Space -/

private lemma fp_conj_symm_spec (a b : CircleSobolev 0 ℂ) :
    starRingEnd ℂ (fourierPairing a (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0) b)) =
      fourierPairing b (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0) a) := by
  rw [fourierPairing_def, fourierPairing_def, map_mul,
    show starRingEnd ℂ (2 * Real.pi : ℂ) = (2 * Real.pi : ℂ) from by
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.conj_ofReal]]
  have hs := summable_fourierPairing_zero a
    (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0) b)
  have hts : starRingEnd ℂ (∑' n : ℤ, a.coeff n *
      starRingEnd ℂ ((CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0) b).coeff n)) =
      ∑' n : ℤ, starRingEnd ℂ (a.coeff n *
        starRingEnd ℂ ((CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0) b).coeff n)) :=
    (Complex.conjCLE.toContinuousLinearMap.hasSum hs.hasSum).tsum_eq.symm
  rw [hts]
  congr 1; refine tsum_congr fun n ↦ ?_
  simp only [CircleSobolev.coeff_inclusion, map_mul, starRingEnd_self_apply]
  ring

/-- Complex Hermitian shifted Sturm–Liouville energy pairing on
$H^1_{\mathrm{per}}(\mathbb{T}; \mathbb{C})$, conjugate-linear in the first argument and
$\mathbb{C}$-linear in the second argument. -/
@[expose] noncomputable def slEnergyPairingComplex {c : ℝ} (hc : c ∈ Ioo 1 cStar)
    (u v : CircleSobolev 1 ℂ) : ℂ :=
  let hprops := smoothWave_sl_coeff_props hc
  let d0 : CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
    CircleSobolev.derivative (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num)
  let mp : CircleSobolev 0 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
    smoothMulOp (slCoeffP c (smoothWave c)) hprops.2.2.2.1 hprops.2.2.2.2.2.1.continuous
  let mq : CircleSobolev 0 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
    smoothMulOp (slCoeffQ (smoothWave c)) hprops.2.2.2.2.2.2.2.2.1
      hprops.2.2.2.2.2.2.2.2.2.2.1.continuous
  let inc : CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
    CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
  let inc0 : CircleSobolev 0 ℂ →L[ℂ] CircleSobolev (-0) ℂ :=
    CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
  fourierPairing (mp (d0 v)) (inc0 (d0 u)) +
    fourierPairing (mq (inc v) + slShiftMu hc • inc v) (inc0 (inc u))

/-- Conjugate symmetry of `slEnergyPairingComplex`. -/
theorem slEnergyPairingComplex_conj_symm {c : ℝ} (hc : c ∈ Ioo 1 cStar)
    (u v : CircleSobolev 1 ℂ) :
    starRingEnd ℂ (slEnergyPairingComplex hc v u) = slEnergyPairingComplex hc u v := by
  have hprops := smoothWave_sl_coeff_props hc
  simp only [slEnergyPairingComplex, map_add]
  congr 1
  · rw [fp_conj_symm_spec,
      ← fourierPairing_smoothMulOp_symm hprops.2.2.2.1 hprops.2.2.2.2.2.1]
  · rw [fourierPairing_add_left, map_add, fp_conj_symm_spec,
      ← fourierPairing_smoothMulOp_symm hprops.2.2.2.2.2.2.2.2.1
        hprops.2.2.2.2.2.2.2.2.2.2.1,
      fourierPairing_smul_left, map_mul,
      show starRingEnd ℂ (slShiftMu hc : ℂ) = (slShiftMu hc : ℂ) from Complex.conj_ofReal _,
      fp_conj_symm_spec, ← fourierPairing_smul_left, ← fourierPairing_add_left]

/-- Compatibility of `slEnergyPairingComplex` with the real energy pairing `slEnergyPairing`. -/
theorem slEnergyPairingComplex_re {c : ℝ} (hc : c ∈ Ioo 1 cStar)
    (u v : CircleSobolev 1 ℂ) :
    (slEnergyPairingComplex hc u v).re = slEnergyPairing hc u v := by
  rw [← slEnergyPairingComplex_conj_symm hc u v, Complex.conj_re]
  rfl

/-- Complex Hilbert space structure on $H^1_{\mathrm{per}}(\mathbb{T}; \mathbb{C})$ carrying the
same underlying norm as `H1EnergySpace hc`. -/
@[ext]
structure H1ComplexSpace {c : ℝ} (hc : c ∈ Ioo 1 cStar) where
  /-- Underlying real-normed energy Hilbert space element. -/
  toEnergy : H1EnergySpace hc

namespace H1ComplexSpace

variable {c : ℝ} {hc : c ∈ Ioo 1 cStar}

noncomputable instance instAddCommGroup : AddCommGroup (H1ComplexSpace hc) where
  add u v := ⟨u.toEnergy + v.toEnergy⟩
  zero := ⟨0⟩
  neg u := ⟨-u.toEnergy⟩
  sub u v := ⟨u.toEnergy - v.toEnergy⟩
  nsmul n u := ⟨n • u.toEnergy⟩
  zsmul z u := ⟨z • u.toEnergy⟩
  add_assoc u v w := H1ComplexSpace.ext (add_assoc u.toEnergy v.toEnergy w.toEnergy)
  zero_add u := H1ComplexSpace.ext (zero_add u.toEnergy)
  add_zero u := H1ComplexSpace.ext (add_zero u.toEnergy)
  neg_add_cancel u := H1ComplexSpace.ext (neg_add_cancel u.toEnergy)
  add_comm u v := H1ComplexSpace.ext (add_comm u.toEnergy v.toEnergy)
  sub_eq_add_neg u v := H1ComplexSpace.ext (sub_eq_add_neg u.toEnergy v.toEnergy)
  nsmul_zero u := H1ComplexSpace.ext (zero_nsmul u.toEnergy)
  nsmul_succ n u := H1ComplexSpace.ext (succ_nsmul u.toEnergy n)
  zsmul_zero' u := H1ComplexSpace.ext (zero_zsmul u.toEnergy)
  zsmul_succ' n u := H1ComplexSpace.ext (SubNegMonoid.zsmul_succ' n u.toEnergy)
  zsmul_neg' n u := H1ComplexSpace.ext (SubNegMonoid.zsmul_neg' n u.toEnergy)

noncomputable instance instModuleComplex : Module ℂ (H1ComplexSpace hc) where
  smul z u := ⟨⟨z • u.toEnergy.toSobolev⟩⟩
  one_smul u := H1ComplexSpace.ext (H1EnergySpace.ext (one_smul ℂ u.toEnergy.toSobolev))
  mul_smul z w u := H1ComplexSpace.ext (H1EnergySpace.ext (mul_smul z w u.toEnergy.toSobolev))
  smul_zero z := H1ComplexSpace.ext (H1EnergySpace.ext (smul_zero z))
  smul_add z u v := H1ComplexSpace.ext (H1EnergySpace.ext
    (smul_add z u.toEnergy.toSobolev v.toEnergy.toSobolev))
  add_smul z w u := H1ComplexSpace.ext (H1EnergySpace.ext (add_smul z w u.toEnergy.toSobolev))
  zero_smul u := H1ComplexSpace.ext (H1EnergySpace.ext (zero_smul ℂ u.toEnergy.toSobolev))

@[simp] theorem toEnergy_zero : (0 : H1ComplexSpace hc).toEnergy = 0 := rfl
@[simp] theorem toEnergy_add (u v : H1ComplexSpace hc) :
    (u + v).toEnergy = u.toEnergy + v.toEnergy := rfl
@[simp] theorem toEnergy_sub (u v : H1ComplexSpace hc) :
    (u - v).toEnergy = u.toEnergy - v.toEnergy := rfl
@[simp] theorem toEnergy_neg (u : H1ComplexSpace hc) :
    (-u).toEnergy = -u.toEnergy := rfl
@[simp] theorem toSobolev_smul_complex (z : ℂ) (u : H1ComplexSpace hc) :
    (z • u).toEnergy.toSobolev = z • u.toEnergy.toSobolev := rfl

/-- Complex inner-product space core on `H1ComplexSpace hc`. -/
@[expose, instance_reducible]
noncomputable def innerCoreComplex (hc : c ∈ Ioo 1 cStar) :
    InnerProductSpace.Core ℂ (H1ComplexSpace hc) where
  inner u v := slEnergyPairingComplex hc u.toEnergy.toSobolev v.toEnergy.toSobolev
  conj_inner_symm u v :=
    slEnergyPairingComplex_conj_symm hc u.toEnergy.toSobolev v.toEnergy.toSobolev
  re_inner_nonneg u := by
    rw [RCLike.re_to_complex, slEnergyPairingComplex_re, ← H1EnergySpace.norm_sq_eq]
    exact sq_nonneg _
  add_left u₁ u₂ v := by
    simp only [slEnergyPairingComplex, toEnergy_add, H1EnergySpace.toSobolev_add, map_add,
      fourierPairing_add_right]
    ring
  smul_left u v z := by
    simp only [slEnergyPairingComplex, toSobolev_smul_complex, map_smul,
      fourierPairing_csmul_right]
    ring
  definite u h := by
    have hre := congrArg Complex.re h
    rw [slEnergyPairingComplex_re, Complex.zero_re, ← H1EnergySpace.norm_sq_eq] at hre
    exact H1ComplexSpace.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp hre))

noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (H1ComplexSpace hc) :=
  (innerCoreComplex hc).toNormedAddCommGroup

noncomputable instance instInnerProductSpace :
    InnerProductSpace ℂ (H1ComplexSpace hc) :=
  InnerProductSpace.ofCore (innerCoreComplex hc).toCore

@[simp] theorem toEnergy_smul (r : ℝ) (u : H1ComplexSpace hc) :
    (r • u).toEnergy = r • u.toEnergy := by
  apply H1EnergySpace.ext
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), toSobolev_smul_complex,
    H1EnergySpace.toSobolev_smul, ← RCLike.real_smul_eq_coe_smul (K := ℂ)]

theorem norm_eq_toEnergy (u : H1ComplexSpace hc) : ‖u‖ = ‖u.toEnergy‖ := by
  have hsq : ‖u‖ ^ 2 = ‖u.toEnergy‖ ^ 2 := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) u]
    change (slEnergyPairingComplex hc u.toEnergy.toSobolev u.toEnergy.toSobolev).re = _
    rw [slEnergyPairingComplex_re, ← H1EnergySpace.norm_sq_eq]
  exact (sq_eq_sq₀ (norm_nonneg u) (norm_nonneg u.toEnergy)).mp hsq

/-- Isometric $\mathbb{R}$-linear homeomorphism `H1ComplexSpace hc ≃L[ℝ] H1EnergySpace hc`. -/
@[expose] noncomputable def toEnergyEquiv (hc : c ∈ Ioo 1 cStar) :
    H1ComplexSpace hc ≃L[ℝ] H1EnergySpace hc :=
  ContinuousLinearEquiv.equivOfInverse
    (({ toFun := H1ComplexSpace.toEnergy
        map_add' _ _ := rfl
        map_smul' r u := toEnergy_smul r u } :
        H1ComplexSpace hc →ₗ[ℝ] H1EnergySpace hc).mkContinuous 1 fun u ↦ by
      rw [one_mul]; exact (norm_eq_toEnergy u).le)
    (({ toFun := H1ComplexSpace.mk
        map_add' _ _ := rfl
        map_smul' r u := H1ComplexSpace.ext (toEnergy_smul r ⟨u⟩).symm } :
        H1EnergySpace hc →ₗ[ℝ] H1ComplexSpace hc).mkContinuous 1 fun u ↦ by
      rw [one_mul]; exact (norm_eq_toEnergy (⟨u⟩ : H1ComplexSpace hc)).ge)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

noncomputable instance instCompleteSpace : CompleteSpace (H1ComplexSpace hc) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  let E := toEnergyEquiv hc
  have hcu : CauchySeq (fun n ↦ E (u n)) :=
    E.toContinuousLinearMap.uniformContinuous.comp_cauchySeq hu
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcu
  refine ⟨E.symm y, ?_⟩
  have hlim := (E.symm.continuous.tendsto y).comp hy
  simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using hlim

end H1ComplexSpace

/-! ### Complex-Linear $C_0$-Group and Complex Generator -/

/-- Strongly continuous group on `H1ComplexSpace hc` obtained by conjugating `linWaveGroup hc`. -/
@[expose] noncomputable def linWaveComplexGroup {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    StronglyContinuousGroup (H1ComplexSpace hc) where
  toFun t :=
    (H1ComplexSpace.toEnergyEquiv hc).symm.conjContinuousAlgEquiv (linWaveGroup hc t)
  map_zero' := by
    rw [StronglyContinuousGroup.map_zero, ← ContinuousLinearMap.one_def, map_one,
      ContinuousLinearMap.one_def]
  map_add' s t := by
    rw [StronglyContinuousGroup.map_add, ← ContinuousLinearMap.mul_def, map_mul,
      ContinuousLinearMap.mul_def]
  continuousAt_zero' x :=
    (H1ComplexSpace.toEnergyEquiv hc).symm.continuous.continuousAt.comp
      ((linWaveGroup hc).continuousAt_zero' ((H1ComplexSpace.toEnergyEquiv hc) x))

@[simp]
theorem linWaveComplexGroup_apply {c : ℝ} (hc : c ∈ Ioo 1 cStar)
    (t : ℝ) (x : H1ComplexSpace hc) :
    linWaveComplexGroup hc t x = ⟨linWaveGroup hc t x.toEnergy⟩ := rfl

theorem linWaveComplexGroup_toSemigroup_eq {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    (linWaveComplexGroup hc).toSemigroup =
      (linWaveGroup hc).toSemigroup.similar (H1ComplexSpace.toEnergyEquiv hc).symm := by
  refine StronglyContinuousSemigroup.ext (fun t ↦ ContinuousLinearMap.ext fun x ↦ ?_)
  apply H1ComplexSpace.ext
  rw [StronglyContinuousGroup.toSemigroup_apply,
    StronglyContinuousSemigroup.similar_apply_apply,
    StronglyContinuousGroup.toSemigroup_apply, linWaveComplexGroup_apply]
  change linWaveGroup hc (t : ℝ) x.toEnergy =
    (H1ComplexSpace.toEnergyEquiv hc) ((H1ComplexSpace.toEnergyEquiv hc).symm
      (linWaveGroup hc (t : ℝ) (H1ComplexSpace.toEnergyEquiv hc x)))
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

/-- Complex-linear domain $D(A_{\mathrm{lin}}) = H^2_{\mathrm{per}}(\mathbb{T}; \mathbb{C})
\subset H^1_{\mathrm{per}}(\mathbb{T}; \mathbb{C})$. -/
@[expose] noncomputable def linDomainComplex {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    Submodule ℂ (H1ComplexSpace hc) where
  carrier := { u | u.toEnergy ∈ linDomain hc }
  zero_mem' := (linDomain hc).zero_mem
  add_mem' := fun ha hb ↦ (linDomain hc).add_mem ha hb
  smul_mem' := fun z {u} hu ↦ by
    obtain ⟨u₂, hu₂⟩ := mem_linDomain_iff.mp hu
    exact mem_linDomain_iff.mpr ⟨z • u₂, by rw [map_smul, hu₂]; rfl⟩

private lemma inclusion_one_two_injective :
    Function.Injective
      (CircleSobolev.inclusion (E := ℂ) (by norm_num : (1 : ℝ) ≤ 2)) := fun a b h ↦ by
  refine CircleSobolev.ext (funext fun n ↦ ?_)
  have hn := congrArg (fun x : CircleSobolev 1 ℂ ↦ x.coeff n) h
  simpa [CircleSobolev.coeff_inclusion] using hn

/-- Complex-linear partial map $A_{\mathrm{lin}} = -(2c)^{-1} \Pi_0 \partial_u^{-1} \Pi_0
\mathcal{L}$ on `H1ComplexSpace hc`. -/
@[expose] noncomputable def linWaveComplexGenerator {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    H1ComplexSpace hc →ₗ.[ℂ] H1ComplexSpace hc where
  domain := linDomainComplex hc
  toFun :=
    { toFun := fun u ↦
        H1ComplexSpace.mk (H1EnergySpace.mk ((-(2 * c : ℂ)⁻¹) •
          CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ (0 : ℝ) + 1)
            (invDerivZeroMean (slSobolevOp hc (mem_linDomain_iff.mp u.2).choose))))
      map_add' := fun a b ↦ by
        set a₂ := (mem_linDomain_iff.mp a.2).choose
        set b₂ := (mem_linDomain_iff.mp b.2).choose
        have hab : (mem_linDomain_iff.mp (a + b).2).choose = a₂ + b₂ :=
          inclusion_one_two_injective <|
            (mem_linDomain_iff.mp (a + b).2).choose_spec.trans <| by
              rw [map_add, (mem_linDomain_iff.mp a.2).choose_spec,
                (mem_linDomain_iff.mp b.2).choose_spec]
              rfl
        apply H1ComplexSpace.ext
        apply H1EnergySpace.ext
        change ((-(2 * c : ℂ)⁻¹) •
            CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ (0 : ℝ) + 1)
              (invDerivZeroMean (slSobolevOp hc (mem_linDomain_iff.mp (a + b).2).choose))) =
          ((-(2 * c : ℂ)⁻¹) •
            CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ (0 : ℝ) + 1)
              (invDerivZeroMean (slSobolevOp hc a₂))) +
          ((-(2 * c : ℂ)⁻¹) •
            CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ (0 : ℝ) + 1)
              (invDerivZeroMean (slSobolevOp hc b₂)))
        rw [hab, map_add, map_add, map_add, smul_add]
      map_smul' := fun z u ↦ by
        set u₂ := (mem_linDomain_iff.mp u.2).choose
        have hzu : (mem_linDomain_iff.mp (z • u).2).choose = z • u₂ :=
          inclusion_one_two_injective <|
            (mem_linDomain_iff.mp (z • u).2).choose_spec.trans <| by
              rw [map_smul, (mem_linDomain_iff.mp u.2).choose_spec]
              rfl
        apply H1ComplexSpace.ext
        apply H1EnergySpace.ext
        change ((-(2 * c : ℂ)⁻¹) •
            CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ (0 : ℝ) + 1)
              (invDerivZeroMean (slSobolevOp hc (mem_linDomain_iff.mp (z • u).2).choose))) =
          z • ((-(2 * c : ℂ)⁻¹) •
            CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ (0 : ℝ) + 1)
              (invDerivZeroMean (slSobolevOp hc u₂)))
        rw [hzu, map_smul, map_smul, map_smul, smul_comm] }

@[simp]
theorem linWaveComplexGenerator_domain {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    (linWaveComplexGenerator hc).domain = linDomainComplex hc := rfl

theorem linWaveComplexGenerator_apply {c : ℝ} (hc : c ∈ Ioo 1 cStar)
    (u : (linWaveComplexGenerator hc).domain) (u₂ : CircleSobolev 2 ℂ)
    (hu₂ : CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u₂ =
      (u : H1ComplexSpace hc).toEnergy.toSobolev) :
    (linWaveComplexGenerator hc u).toEnergy.toSobolev =
      -(2 * c)⁻¹ • CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ (0 : ℝ) + 1)
        (invDerivZeroMean (slSobolevOp hc u₂)) := by
  have hch : (mem_linDomain_iff.mp u.2).choose = u₂ :=
    inclusion_one_two_injective ((mem_linDomain_iff.mp u.2).choose_spec.trans hu₂.symm)
  change ((-(2 * c : ℂ)⁻¹) • CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ (0 : ℝ) + 1)
      (invDerivZeroMean (slSobolevOp hc (mem_linDomain_iff.mp u.2).choose))) = _
  rw [hch]
  rw [show (-(2 * c : ℂ)⁻¹) = ((-(2 * c : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.coe_smul]

private lemma lpmap_congr_fun {𝕜 E F : Type*} [Ring 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] {A B : E →ₗ.[𝕜] F} (h : A = B) {x : E}
    (hxA : x ∈ A.domain) (hxB : x ∈ B.domain) : A ⟨x, hxA⟩ = B ⟨x, hxB⟩ := by
  subst h; rfl

/-- The real generator of `linWaveComplexGroup hc` is the real scalar restriction of
`linWaveComplexGenerator hc`. -/
theorem linWaveComplexGroup_generator_eq {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    (linWaveComplexGroup hc).generator = (linWaveComplexGenerator hc).restrictScalars ℝ := by
  refine LinearPMap.ext ?_ fun x hx₁ hx₂ ↦ ?_
  · ext x
    rw [StronglyContinuousGroup.generator_domain, StronglyContinuousGroup.domain_def,
      linWaveComplexGroup_toSemigroup_eq, StronglyContinuousSemigroup.mem_similar_domain_iff,
      ContinuousLinearEquiv.symm_symm, ← StronglyContinuousGroup.domain_def,
      LinearPMap.mem_restrictScalars_domain, linWaveComplexGenerator_domain,
      ← (linWaveGroup hc).generator_domain, linWaveGroup_generator_eq hc, linWaveGenerator_domain]
    rfl
  · have hx_dom : x ∈ (linWaveComplexGroup hc).toSemigroup.domain := by
      rw [← (linWaveComplexGroup hc).domain_def, ← (linWaveComplexGroup hc).generator_domain]
      exact hx₁
    have hx_sim : x ∈ ((linWaveGroup hc).toSemigroup.similar
        (H1ComplexSpace.toEnergyEquiv hc).symm).domain := by
      rwa [← linWaveComplexGroup_toSemigroup_eq]
    have hx_E : x.toEnergy ∈ linDomain hc := by
      rwa [LinearPMap.mem_restrictScalars_domain] at hx₂
    obtain ⟨u₂, hu₂⟩ := mem_linDomain_iff.mp hx_E
    have hgen_eq : (linWaveComplexGroup hc).generator =
        ((linWaveGroup hc).toSemigroup.similar
          (H1ComplexSpace.toEnergyEquiv hc).symm).generator := by
      rw [StronglyContinuousGroup.generator_def, linWaveComplexGroup_toSemigroup_eq]
    have h1 : (linWaveComplexGroup hc).generator ⟨x, hx₁⟩ =
        ((linWaveGroup hc).toSemigroup.similar
          (H1ComplexSpace.toEnergyEquiv hc).symm).generator
          ⟨x, by rw [StronglyContinuousSemigroup.generator_domain]; exact hx_sim⟩ :=
      lpmap_congr_fun hgen_eq hx₁ _
    rw [h1, StronglyContinuousSemigroup.similar_generator_apply _ _ hx_sim]
    apply H1ComplexSpace.ext
    apply H1EnergySpace.ext
    have heq_dom : (linWaveGroup hc).toSemigroup.generator
        ⟨((H1ComplexSpace.toEnergyEquiv hc).symm).symm x, by
          rw [(linWaveGroup hc).toSemigroup.generator_domain]
          exact ((linWaveGroup hc).toSemigroup.mem_similar_domain_iff
            (H1ComplexSpace.toEnergyEquiv hc).symm x).mp hx_sim⟩ =
        linWaveGenerator hc ⟨x.toEnergy, by rw [linWaveGenerator_domain]; exact hx_E⟩ :=
      lpmap_congr_fun
        (StronglyContinuousGroup.generator_def (linWaveGroup hc) ▸ linWaveGroup_generator_eq hc)
        _ _
    change ((H1ComplexSpace.toEnergyEquiv hc).symm ((linWaveGroup hc).toSemigroup.generator
        ⟨((H1ComplexSpace.toEnergyEquiv hc).symm).symm x, _⟩)).toEnergy.toSobolev =
      ((linWaveComplexGenerator hc).restrictScalars ℝ ⟨x, hx₂⟩).toEnergy.toSobolev
    rw [heq_dom, LinearPMap.restrictScalars_apply]
    change (linWaveGenerator hc ⟨x.toEnergy, _⟩).toSobolev =
      (linWaveComplexGenerator hc ⟨x, _⟩).toEnergy.toSobolev
    rw [linWaveGenerator_apply hc _ u₂ hu₂, linWaveComplexGenerator_apply hc _ u₂ hu₂]

/-- Complex linearity of the forward $C_0$-semigroup of `linWaveComplexGroup hc`. -/
theorem linWaveComplexGroup_isComplexLinear {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    (linWaveComplexGroup hc).toSemigroup.IsComplexLinear :=
  (linWaveComplexGroup hc).toSemigroup.isComplexLinear_of_generator_eq_restrictScalars
    (StronglyContinuousGroup.generator_def (linWaveComplexGroup hc) ▸
      linWaveComplexGroup_generator_eq hc)

/-- Complex generator identification for `linWaveComplexGroup hc`. -/
theorem linWaveComplexGroup_complexGenerator_eq {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    (linWaveComplexGroup hc).toSemigroup.complexGenerator
      (linWaveComplexGroup_isComplexLinear hc) = linWaveComplexGenerator hc :=
  (linWaveComplexGroup hc).toSemigroup.complexGenerator_eq_of_generator_eq_restrictScalars
    (linWaveComplexGroup_isComplexLinear hc)
    (StronglyContinuousGroup.generator_def (linWaveComplexGroup hc) ▸
      linWaveComplexGroup_generator_eq hc)

/-- Complex linearity of `linWaveComplexGroup hc t` for all real times $t \in \mathbb{R}$. -/
theorem linWaveComplexGroup_map_smul {c : ℝ} (hc : c ∈ Ioo 1 cStar)
    (t : ℝ) (z : ℂ) (x : H1ComplexSpace hc) :
    linWaveComplexGroup hc t (z • x) = z • linWaveComplexGroup hc t x := by
  rcases le_total 0 t with ht | ht
  · have h := (linWaveComplexGroup_isComplexLinear hc).map_smul ⟨t, ht⟩ z x
    have hts : (linWaveComplexGroup hc).toSemigroup ⟨t, ht⟩ = linWaveComplexGroup hc t :=
      StronglyContinuousGroup.toSemigroup_apply (linWaveComplexGroup hc) ⟨t, ht⟩
    calc linWaveComplexGroup hc t (z • x)
        = ((linWaveComplexGroup hc).toSemigroup ⟨t, ht⟩) (z • x) :=
          (congrArg (fun f : H1ComplexSpace hc →L[ℝ] H1ComplexSpace hc ↦
            f (z • x)) hts).symm
      _ = z • ((linWaveComplexGroup hc).toSemigroup ⟨t, ht⟩) x := h
      _ = z • linWaveComplexGroup hc t x :=
          congrArg (fun f : H1ComplexSpace hc →L[ℝ] H1ComplexSpace hc ↦ z • f x) hts
  · have hnt : 0 ≤ -t := neg_nonneg.mpr ht
    have hrefl := ((linWaveComplexGroup hc).reflect_isComplexLinear
      (linWaveComplexGroup_isComplexLinear hc)).map_smul ⟨-t, hnt⟩ z x
    have hts : (linWaveComplexGroup hc).reflect.toSemigroup ⟨-t, hnt⟩ =
        linWaveComplexGroup hc t := by
      have h1 := StronglyContinuousGroup.toSemigroup_apply
        (linWaveComplexGroup hc).reflect ⟨-t, hnt⟩
      rw [StronglyContinuousGroup.reflect_apply] at h1
      exact h1.trans (congrArg (linWaveComplexGroup hc) (neg_neg t))
    calc linWaveComplexGroup hc t (z • x)
        = ((linWaveComplexGroup hc).reflect.toSemigroup ⟨-t, hnt⟩) (z • x) :=
          (congrArg (fun f : H1ComplexSpace hc →L[ℝ] H1ComplexSpace hc ↦
            f (z • x)) hts).symm
      _ = z • ((linWaveComplexGroup hc).reflect.toSemigroup ⟨-t, hnt⟩) x := hrefl
      _ = z • linWaveComplexGroup hc t x :=
          congrArg (fun f : H1ComplexSpace hc →L[ℝ] H1ComplexSpace hc ↦ z • f x) hts

/-! ### Two-Sided Quadratic Growth Bound and Spectrum on $i\mathbb{R}$ -/

/-- The range of `linWaveGenerator hc` lies inside `SobolevConstrainedSpace hc`. -/
theorem linWaveGenerator_mem_sobolevConstrainedSpace {c : ℝ} (hc : c ∈ Ioo 1 cStar)
    (u : (linWaveGenerator hc).domain) :
    SobolevConstrainedSpace hc (linWaveGenerator hc u).toSobolev := by
  obtain ⟨u₂, hu₂⟩ := mem_linDomain_iff.mp u.2
  rw [linWaveGenerator_apply hc u u₂ hu₂, sobolevConstrainedSpace_iff]
  refine ⟨?_, ?_⟩
  · simp [CircleSobolev.coeff_real_smul, CircleSobolev.coeff_inclusion, coeff_invDerivZeroMean]
  · rw [ContinuousLinearMap.map_smul_of_tower, fourierPairing_smul_right]
    have hinc : CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
        (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ (0 : ℝ) + 1)
          (invDerivZeroMean (slSobolevOp hc u₂))) =
        CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ (0 : ℝ) + 1)
          (invDerivZeroMean (slSobolevOp hc u₂)) :=
      CircleSobolev.inclusion_inclusion _ _ _
    have hskew := invDerivZeroMean_fourierPairing_skew
      (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (sobolevEtaDeriv2 hc))
      (slSobolevOp hc u₂)
    have hskew' : fourierPairing
        (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (sobolevEtaDeriv2 hc))
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ (0 : ℝ) + 1)
          (invDerivZeroMean (slSobolevOp hc u₂))) =
        -fourierPairing
          (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ (0 : ℝ) + 1)
            (invDerivZeroMean (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
              (sobolevEtaDeriv2 hc))))
          (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0) (slSobolevOp hc u₂)) :=
      neg_inj.mp (by rw [← hskew, neg_neg])
    rw [hinc, hskew']
    have hinv : CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ (0 : ℝ) + 1)
        (invDerivZeroMean (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
          (sobolevEtaDeriv2 hc))) =
        CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (sobolevEtaDeriv hc) := by
      refine CircleSobolev.ext (funext fun n ↦ ?_)
      have h0 := congrArg (fun a : CircleSobolev 1 ℂ ↦ a.coeff n)
        (invDerivZeroMean_sobolevEtaDeriv2 hc)
      simpa [CircleSobolev.coeff_inclusion] using h0
    have hfp0 : fourierPairing
        (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (sobolevEtaDeriv hc))
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0) (slSobolevOp hc u₂)) = 0 := by
      rw [← starRingEnd_self_apply (fourierPairing _ _), fp_conj_symm_spec]
      have hsymm := fourierPairing_slSobolevOp_symm hc u₂ (sobolevEtaDeriv hc)
      rw [slSobolevOp_sobolevEtaDeriv hc, fourierPairing_zero_left, map_zero] at hsymm
      have heq : fourierPairing (slSobolevOp hc u₂)
          (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0)
            (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (sobolevEtaDeriv hc))) = 0 := by
        convert hsymm using 1
        simp only [fourierPairing_def, CircleSobolev.coeff_inclusion]
      rw [heq, map_zero]
    rw [hinv, hfp0]
    simp

private lemma quadratic_bound_of_h2_real {c : ℝ} (hc : c ∈ Ioo 1 cStar)
    {C₀ : ℝ} (hC₀_nn : 0 ≤ C₀)
    (hC₀ : ∀ w₀ : CircleSobolev 1 ℂ, IsRealValued w₀ → SobolevConstrainedSpace hc w₀ →
      ∀ t : ℝ, ‖(linWaveGroup hc t ⟨w₀⟩).toSobolev‖ ≤ C₀ * (1 + |t|) * ‖w₀‖)
    (e : CircleSobolev 2 ℂ) (he_real : IsRealValued e) :
    ∃ K ≥ 0, ∀ t : ℝ,
      ‖(linWaveGroup hc t ⟨CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) e⟩).toSobolev‖ ≤
        K * (1 + |t| ^ 2) := by
  set x : H1EnergySpace hc := ⟨CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) e⟩
  have hx : x ∈ linDomain hc := mem_linDomain_iff.mpr ⟨e, rfl⟩
  set y : H1EnergySpace hc := linWaveGenerator hc ⟨x, hx⟩
  have hy_real : IsRealValued y.toSobolev := by
    dsimp [y]
    rw [linWaveGenerator_apply hc ⟨x, hx⟩ e rfl]
    exact isRealValued_real_smul _ (isRealValued_inclusion _
      (isRealValued_invDerivZeroMean (isRealValued_slSobolevOp hc he_real)))
  have hy_con : SobolevConstrainedSpace hc y.toSobolev :=
    linWaveGenerator_mem_sobolevConstrainedSpace hc ⟨x, hx⟩
  let E := (H1EnergySpace.toSobolevEquiv hc : H1EnergySpace hc →L[ℝ] CircleSobolev 1 ℂ)
  have hderiv : ∀ s : ℝ, HasDerivAt (fun τ ↦ (linWaveGroup hc τ x).toSobolev)
      (linWaveGroup hc s y).toSobolev s := fun s ↦ by
    have hd := linWaveGroup_hasDerivAt hc hx s
    have hgm := (linWaveGroup hc).generator_map ⟨x, by
      rw [← (linWaveGroup hc).generator_domain, linWaveGroup_generator_eq hc]; exact hx⟩ s
    have hgen_lin : (linWaveGroup hc).generator ⟨linWaveGroup hc s x, by
        rw [(linWaveGroup hc).generator_domain]
        exact (linWaveGroup hc).map_mem_domain ⟨x, by
          rw [← (linWaveGroup hc).generator_domain, linWaveGroup_generator_eq hc]; exact hx⟩ s⟩ =
        linWaveGenerator hc ⟨linWaveGroup hc s x, linWaveGenerator_domain hc ▸
          linWaveGroup_mem_linDomain hc hx s⟩ :=
      lpmap_congr_fun (linWaveGroup_generator_eq hc) _ _
    have hgen_y : (linWaveGroup hc).generator ⟨x, by
        rw [(linWaveGroup hc).generator_domain, ← (linWaveGroup hc).generator_domain,
          linWaveGroup_generator_eq hc]
        exact hx⟩ = y :=
      lpmap_congr_fun (linWaveGroup_generator_eq hc) _ _
    have hcomm : linWaveGenerator hc ⟨linWaveGroup hc s x, linWaveGenerator_domain hc ▸
        linWaveGroup_mem_linDomain hc hx s⟩ = linWaveGroup hc s y := by
      rw [← hgen_lin, hgm, hgen_y]
    rw [hcomm] at hd
    exact (E.hasFDerivAt.comp_hasDerivAt s hd).congr_deriv rfl
  have hcont_y : Continuous fun s : ℝ ↦ (linWaveGroup hc s y).toSobolev :=
    E.continuous.comp ((linWaveGroup hc).continuous_orbit y)
  refine ⟨‖x.toSobolev‖ + 2 * C₀ * ‖y.toSobolev‖, by positivity, fun t ↦ ?_⟩
  have hint : (linWaveGroup hc t x).toSobolev - x.toSobolev =
      ∫ s in (0 : ℝ)..t, (linWaveGroup hc s y).toSobolev := by
    have h0 : (linWaveGroup hc 0 x).toSobolev = x.toSobolev := by
      rw [(linWaveGroup hc).map_zero_apply]
    rw [← h0]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
      (hcont_y.intervalIntegrable 0 t)).symm
  have hbound : ∀ s ∈ Set.uIcc 0 t,
      ‖(linWaveGroup hc s y).toSobolev‖ ≤ C₀ * (1 + |t|) * ‖y.toSobolev‖ := fun s hs ↦ by
    have hs_le : |s| ≤ |t| := by
      rcases le_total 0 t with ht | ht
      · rw [Set.uIcc_of_le ht] at hs
        rw [abs_of_nonneg hs.1, abs_of_nonneg ht]
        exact hs.2
      · rw [Set.uIcc_of_ge ht] at hs
        rw [abs_of_nonpos hs.2, abs_of_nonpos ht]
        linarith [hs.1]
    have hyb := hC₀ y.toSobolev hy_real hy_con s
    have hmul : C₀ * (1 + |s|) * ‖y.toSobolev‖ ≤ C₀ * (1 + |t|) * ‖y.toSobolev‖ := by
      gcongr
    exact hyb.trans hmul
  have hint_le : ‖(linWaveGroup hc t x).toSobolev - x.toSobolev‖ ≤
      C₀ * ‖y.toSobolev‖ * (|t| + |t| ^ 2) := by
    rw [hint]
    have hnb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
      (f := fun s ↦ (linWaveGroup hc s y).toSobolev) (C := C₀ * (1 + |t|) * ‖y.toSobolev‖)
      (fun s hs ↦ hbound s (Set.uIoc_subset_uIcc hs))
    calc ‖∫ s in (0 : ℝ)..t, (linWaveGroup hc s y).toSobolev‖
        ≤ (C₀ * (1 + |t|) * ‖y.toSobolev‖) * |t - 0| := hnb
      _ = C₀ * ‖y.toSobolev‖ * (|t| + |t| ^ 2) := by rw [sub_zero]; ring
  have h1 : ‖(linWaveGroup hc t x).toSobolev‖ ≤
      ‖x.toSobolev‖ + ‖(linWaveGroup hc t x).toSobolev - x.toSobolev‖ := by
    calc ‖(linWaveGroup hc t x).toSobolev‖
        = ‖x.toSobolev + ((linWaveGroup hc t x).toSobolev - x.toSobolev)‖ := by
          rw [add_sub_cancel]
      _ ≤ ‖x.toSobolev‖ + ‖(linWaveGroup hc t x).toSobolev - x.toSobolev‖ := norm_add_le _ _
  have hpoly1 : (1 : ℝ) ≤ 1 + |t| ^ 2 := by linarith [sq_nonneg |t|]
  have hpoly2 : |t| + |t| ^ 2 ≤ 2 * (1 + |t| ^ 2) := by nlinarith [sq_nonneg (|t| - 1)]
  calc ‖(linWaveGroup hc t x).toSobolev‖
      ≤ ‖x.toSobolev‖ + C₀ * ‖y.toSobolev‖ * (|t| + |t| ^ 2) := by linarith
    _ ≤ ‖x.toSobolev‖ * (1 + |t| ^ 2) +
          C₀ * ‖y.toSobolev‖ * (2 * (1 + |t| ^ 2)) := by
        gcongr
        exact le_mul_of_one_le_right (norm_nonneg _) hpoly1
    _ = (‖x.toSobolev‖ + 2 * C₀ * ‖y.toSobolev‖) * (1 + |t| ^ 2) := by ring

private lemma norm_sobolevConj_eq {s : ℝ} (u : CircleSobolev s ℂ) : ‖sobolevConj u‖ = ‖u‖ := by
  have hsq : ‖sobolevConj u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [CircleSobolev.norm_sq_eq_tsum, CircleSobolev.norm_sq_eq_tsum, ← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    simp only [Equiv.neg_apply, coeff_sobolevConj, starRingEnd_apply, norm_star,
      CircleSobolev.weight_neg_right, neg_neg]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Global two-sided quadratic growth bound for `linWaveGroup hc` on all complex initial data
$u_0 \in H^1_{\mathrm{per}}(\mathbb{T}; \mathbb{C})$. -/
theorem linWaveGroup_quadratic_growth {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    ∃ C₂ > 0, ∀ (u₀ : CircleSobolev 1 ℂ) (t : ℝ),
      ‖(linWaveGroup hc t ⟨u₀⟩).toSobolev‖ ≤ C₂ * (1 + |t| ^ 2) * ‖u₀‖ := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := (remark_6_spectral_stability hc).2.1
  set e₁₂ : CircleSobolev 2 ℂ := CircleSobolev.single 0 (1 : ℂ)
  set e₂₂ : CircleSobolev 2 ℂ :=
    sobolevOfSmoothPeriodic₂ (deriv (deriv (smoothWave c)))
      (periodic_deriv_two_pi (deriv_smoothWave_props hc).1)
      (contDiff_top_deriv (deriv_smoothWave_props hc).2.2.1)
  have he₁₂_real : IsRealValued e₁₂ := (isRealValued_iff _).mpr fun n ↦ by
    dsimp [e₁₂]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [CircleSobolev.coeff_single, hn]
  have he₂₂_real : IsRealValued e₂₂ := isRealValued_sobolevOfSmoothPeriodic₂ _ _ _
  have he₁₂_inc : CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) e₁₂ = sobolevConstOne :=
    CircleSobolev.inclusion_single _ 0 1
  have he₂₂_inc : CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) e₂₂ = sobolevEtaDeriv2 hc :=
    (sobolevOfSmoothPeriodic₂_props _ _ _).1
  obtain ⟨K₁, hK₁_nn, hK₁⟩ := quadratic_bound_of_h2_real hc hC₀_pos.le hC₀ e₁₂ he₁₂_real
  obtain ⟨K₂, hK₂_nn, hK₂⟩ := quadratic_bound_of_h2_real hc hC₀_pos.le hC₀ e₂₂ he₂₂_real
  rw [he₁₂_inc] at hK₁
  rw [he₂₂_inc] at hK₂
  set η'' := sobolevEtaDeriv2 hc
  set inc10 : CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
    CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
  set inc1Neg : CircleSobolev 1 ℂ →L[ℂ] CircleSobolev (-0) ℂ :=
    CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1)
  have hη''_ne : inc10 η'' ≠ 0 := by
    intro h0
    have hη''_0 : sobolevEtaDeriv2 hc = 0 := by
      refine CircleSobolev.ext (funext fun n ↦ ?_)
      have hn := congrArg (fun a : CircleSobolev 0 ℂ ↦ a.coeff n) h0
      simpa [inc10, η'', CircleSobolev.coeff_inclusion] using hn
    have hder := invDerivZeroMean_sobolevEtaDeriv2 hc
    rw [hη''_0, map_zero, map_zero, map_zero] at hder
    have hprof : realProfile (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)
        (sobolevEtaDeriv hc)) = fun _ ↦ 0 := funext fun u ↦ by
      rw [← hder, realProfile_zero]
    rw [realProfile_sobolevEtaDeriv] at hprof
    have hpos : 0 < l2InnerPer (deriv (smoothWave c)) (deriv (smoothWave c)) :=
      (deriv_smoothWave_props hc).2.2.2.2.1
    rw [hprof, l2InnerPer_def] at hpos
    simp at hpos
  set norm_η'' : ℝ := (fourierPairing (inc10 η'') (inc1Neg η'')).re
  have hnorm_η''_eq : norm_η'' = (2 * Real.pi) * ‖inc10 η''‖ ^ 2 := by
    dsimp [norm_η'']
    rw [fourierPairing_re_eq_inner (inc10 η'') η'']
    change (2 * Real.pi) * (inner ℂ (inc10 η'') (inc10 η'')).re = _
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (inc10 η''), RCLike.re_to_complex]
  have hnorm_η''_pos : 0 < norm_η'' := by
    rw [hnorm_η''_eq]
    exact mul_pos Real.two_pi_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hη''_ne))
  have hη''_coeff0 : η''.coeff 0 = 0 := by
    change (sobolevOfSmoothPeriodic₁ (deriv (deriv (smoothWave c))) _ _).coeff 0 = 0
    have hd_eq : CircleSobolev.derivative (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num)
        (sobolevOfSmoothPeriodic₁ (deriv (smoothWave c)) (deriv_smoothWave_props hc).1
          (deriv_smoothWave_props hc).2.2.1) =
        CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
          (sobolevOfSmoothPeriodic₁ (deriv (deriv (smoothWave c)))
            (periodic_deriv_two_pi (deriv_smoothWave_props hc).1)
            (contDiff_top_deriv (deriv_smoothWave_props hc).2.2.1)) := by
      rw [derivative_sobolevOfSmoothPeriodic₁]
      refine CircleSobolev.ext (funext fun n ↦ ?_)
      rw [CircleSobolev.coeff_inclusion, coeff_sobolevOfSmoothPeriodic₁,
        CircleSobolev.coeff_ofContinuousMap]
    have hn0 := congrArg (fun a : CircleSobolev 0 ℂ ↦ a.coeff 0) hd_eq
    simp only [CircleSobolev.coeff_derivative, CircleSobolev.coeff_inclusion, smul_eq_mul,
      Int.cast_zero, mul_zero, zero_div, zero_mul] at hn0
    exact hn0.symm
  set Ka₂ : ℝ := (2 * Real.pi) * ‖inc10 η''‖ / norm_η''
  set Kw : ℝ := 1 + ‖sobolevConstOne‖ + Ka₂ * ‖η''‖
  set C_real : ℝ := K₁ + Ka₂ * K₂ + 2 * C₀ * Kw
  have hC_real_pos : 0 < C_real := by positivity
  have hreal_bound : ∀ (u₀ : CircleSobolev 1 ℂ), IsRealValued u₀ → ∀ t : ℝ,
      ‖(linWaveGroup hc t ⟨u₀⟩).toSobolev‖ ≤ C_real * (1 + |t| ^ 2) * ‖u₀‖ := by
    intro u₀ hu₀_real t
    set a₁ : ℝ := (u₀.coeff 0).re
    set a₂ : ℝ := (fourierPairing (inc10 η'') (inc1Neg u₀)).re / norm_η''
    set w₀ : CircleSobolev 1 ℂ := u₀ - a₁ • sobolevConstOne - a₂ • η''
    have ha₁_le : |a₁| ≤ 1 * ‖u₀‖ := by
      rw [one_mul]
      calc |a₁| ≤ ‖u₀.coeff 0‖ := Complex.abs_re_le_norm _
        _ ≤ CircleSobolev.weight (-1) 0 * ‖u₀‖ := CircleSobolev.norm_coeff_le u₀ 0
        _ = ‖u₀‖ := by simp [CircleSobolev.weight_def]
    have ha₂_le : |a₂| ≤ Ka₂ * ‖u₀‖ := by
      dsimp only [a₂, Ka₂]
      rw [abs_div, abs_of_pos hnorm_η''_pos, fourierPairing_re_eq_inner (inc10 η'') u₀]
      have hcs := norm_inner_le_norm (𝕜 := ℂ) (inc10 u₀) (inc10 η'')
      have hre : |(inner ℂ (inc10 u₀) (inc10 η'')).re| ≤
          ‖inner ℂ (inc10 u₀) (inc10 η'')‖ := Complex.abs_re_le_norm _
      have hu_inc : ‖inc10 u₀‖ ≤ ‖u₀‖ := CircleSobolev.norm_inclusion_le _ u₀
      have hnum : |(2 * Real.pi) * (inner ℂ (inc10 u₀) (inc10 η'')).re| ≤
          (2 * Real.pi) * ‖inc10 η''‖ * ‖u₀‖ := by
        rw [abs_mul, abs_of_pos Real.two_pi_pos]
        calc (2 * Real.pi) * |(inner ℂ (inc10 u₀) (inc10 η'')).re|
            ≤ (2 * Real.pi) * (‖inc10 u₀‖ * ‖inc10 η''‖) := by
              gcongr; exact hre.trans hcs
          _ ≤ (2 * Real.pi) * (‖u₀‖ * ‖inc10 η''‖) := by gcongr
          _ = (2 * Real.pi) * ‖inc10 η''‖ * ‖u₀‖ := by ring
      calc |(2 * Real.pi) * (inner ℂ (inc10 u₀) (inc10 η'')).re| / norm_η''
          ≤ ((2 * Real.pi) * ‖inc10 η''‖ * ‖u₀‖) / norm_η'' := by
            gcongr
        _ = (2 * Real.pi) * ‖inc10 η''‖ / norm_η'' * ‖u₀‖ := by ring
    have hw₀_real : IsRealValued w₀ :=
      isRealValued_sub (isRealValued_sub hu₀_real
        (isRealValued_real_smul _ isRealValued_sobolevConstOne))
        (isRealValued_real_smul _ (isRealValued_sobolevEtaDeriv2 hc))
    have hw₀_c0 : w₀.coeff 0 = 0 := by
      have him0 : (u₀.coeff 0).im = 0 := by
        have hs := (isRealValued_iff u₀).mp hu₀_real 0
        rw [neg_zero] at hs
        exact Complex.conj_eq_iff_im.mp hs.symm
      have hu₀0 : u₀.coeff 0 = (a₁ : ℂ) := Complex.ext rfl him0
      dsimp only [w₀]
      simp only [CircleSobolev.coeff_sub, CircleSobolev.coeff_real_smul, Pi.sub_apply,
        Pi.smul_apply, Complex.real_smul, sobolevConstOne_def, CircleSobolev.coeff_single,
        Pi.single_eq_same, hη''_coeff0, mul_zero, hu₀0, mul_one, sub_self]
    have hw₀_con : SobolevConstrainedSpace hc w₀ := by
      refine (sobolevConstrainedSpace_iff hc w₀).mpr ⟨hw₀_c0, ?_⟩
      have him_u : (fourierPairing (inc10 η'') (inc1Neg u₀)).im = 0 :=
        fourierPairing_isRealValued
          (isRealValued_inclusion _ (isRealValued_sobolevEtaDeriv2 hc))
          (isRealValued_inclusion _ hu₀_real)
      have hpair_one : fourierPairing (inc10 η'') (inc1Neg sobolevConstOne) = 0 := by
        rw [fourierPairing_def, tsum_eq_single 0]
        · simp [sobolevConstOne_def, hη''_coeff0, inc10, CircleSobolev.coeff_inclusion]
        · intro n hn
          simp [sobolevConstOne_def, inc1Neg, CircleSobolev.coeff_single, hn]
      have hpair_η'' : fourierPairing (inc10 η'') (inc1Neg η'') = (norm_η'' : ℂ) := by
        have him : (fourierPairing (inc10 η'') (inc1Neg η'')).im = 0 :=
          fourierPairing_isRealValued
            (isRealValued_inclusion _ (isRealValued_sobolevEtaDeriv2 hc))
            (isRealValued_inclusion _ (isRealValued_sobolevEtaDeriv2 hc))
        exact Complex.ext rfl him
      have hu_c : fourierPairing (inc10 η'') (inc1Neg u₀) = ((a₂ * norm_η'' : ℝ) : ℂ) := by
        have hre : (fourierPairing (inc10 η'') (inc1Neg u₀)).re = a₂ * norm_η'' := by
          dsimp [a₂]; rw [div_mul_cancel₀ _ hnorm_η''_pos.ne']
        exact Complex.ext hre him_u
      dsimp only [w₀]
      rw [map_sub, map_sub,
        show inc1Neg u₀ - inc1Neg (a₁ • sobolevConstOne) - inc1Neg (a₂ • η'') =
          (inc1Neg u₀ + (-a₁) • inc1Neg sobolevConstOne) + (-a₂) • inc1Neg η'' by
          rw [ContinuousLinearMap.map_smul_of_tower, ContinuousLinearMap.map_smul_of_tower,
            neg_smul, neg_smul, sub_eq_add_neg, sub_eq_add_neg],
        fourierPairing_add_right, fourierPairing_add_right, fourierPairing_smul_right,
        fourierPairing_smul_right, hpair_one, hpair_η'', hu_c]
      push_cast; ring
    have hw₀_norm : ‖w₀‖ ≤ Kw * ‖u₀‖ := by
      calc ‖w₀‖ ≤ ‖u₀ - a₁ • sobolevConstOne‖ + ‖a₂ • η''‖ := norm_sub_le _ _
        _ ≤ (‖u₀‖ + ‖a₁ • sobolevConstOne‖) + ‖a₂ • η''‖ :=
            add_le_add (norm_sub_le _ _) le_rfl
        _ = ‖u₀‖ + |a₁| * ‖sobolevConstOne‖ + |a₂| * ‖η''‖ := by
            simp only [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖u₀‖ + (1 * ‖u₀‖) * ‖sobolevConstOne‖ + (Ka₂ * ‖u₀‖) * ‖η''‖ := by gcongr
        _ = Kw * ‖u₀‖ := by dsimp [Kw]; ring
    have hu₀_eq : (⟨u₀⟩ : H1EnergySpace hc) =
        a₁ • ⟨sobolevConstOne⟩ + a₂ • ⟨η''⟩ + ⟨w₀⟩ := by
      apply H1EnergySpace.ext
      change u₀ = a₁ • sobolevConstOne + a₂ • η'' + w₀
      dsimp [w₀]; abel
    rw [hu₀_eq, map_add, map_add, map_smul, map_smul, H1EnergySpace.toSobolev_add,
      H1EnergySpace.toSobolev_add, H1EnergySpace.toSobolev_smul, H1EnergySpace.toSobolev_smul]
    have hw_bnd : ‖(linWaveGroup hc t ⟨w₀⟩).toSobolev‖ ≤
        2 * C₀ * (1 + |t| ^ 2) * (Kw * ‖u₀‖) := by
      have h1 : 1 + |t| ≤ 2 * (1 + |t| ^ 2) := by nlinarith [sq_nonneg (|t| - 1)]
      calc ‖(linWaveGroup hc t ⟨w₀⟩).toSobolev‖
          ≤ C₀ * (1 + |t|) * ‖w₀‖ := hC₀ w₀ hw₀_real hw₀_con t
        _ ≤ C₀ * (2 * (1 + |t| ^ 2)) * (Kw * ‖u₀‖) := by gcongr
        _ = 2 * C₀ * (1 + |t| ^ 2) * (Kw * ‖u₀‖) := by ring
    calc ‖a₁ • (linWaveGroup hc t ⟨sobolevConstOne⟩).toSobolev +
            a₂ • (linWaveGroup hc t ⟨η''⟩).toSobolev +
            (linWaveGroup hc t ⟨w₀⟩).toSobolev‖
        ≤ ‖a₁ • (linWaveGroup hc t ⟨sobolevConstOne⟩).toSobolev‖ +
            ‖a₂ • (linWaveGroup hc t ⟨η''⟩).toSobolev‖ +
            ‖(linWaveGroup hc t ⟨w₀⟩).toSobolev‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ = |a₁| * ‖(linWaveGroup hc t ⟨sobolevConstOne⟩).toSobolev‖ +
            |a₂| * ‖(linWaveGroup hc t ⟨η''⟩).toSobolev‖ +
            ‖(linWaveGroup hc t ⟨w₀⟩).toSobolev‖ := by
          simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ (1 * ‖u₀‖) * (K₁ * (1 + |t| ^ 2)) + (Ka₂ * ‖u₀‖) * (K₂ * (1 + |t| ^ 2)) +
            2 * C₀ * (1 + |t| ^ 2) * (Kw * ‖u₀‖) := by
          gcongr
          · exact hK₁ t
          · exact hK₂ t
      _ = C_real * (1 + |t| ^ 2) * ‖u₀‖ := by dsimp [C_real]; ring
  refine ⟨2 * C_real, by positivity, fun u₀ t ↦ ?_⟩
  set uR := realPartSobolev u₀
  set uI := imagPartSobolev u₀
  have huR_norm : ‖uR‖ ≤ ‖u₀‖ := by
    dsimp only [uR]; rw [realPartSobolev_def]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    calc (1 / 2 : ℝ) * ‖u₀ + sobolevConj u₀‖
        ≤ (1 / 2 : ℝ) * (‖u₀‖ + ‖sobolevConj u₀‖) := by gcongr; exact norm_add_le _ _
      _ = ‖u₀‖ := by rw [norm_sobolevConj_eq]; ring
  have huI_norm : ‖uI‖ ≤ ‖u₀‖ := by
    dsimp only [uI]; rw [imagPartSobolev_def]
    rw [norm_smul, norm_neg, show ‖Complex.I / 2‖ = 1 / 2 by
      rw [norm_div, Complex.norm_I, Complex.norm_two]]
    calc (1 / 2 : ℝ) * ‖u₀ - sobolevConj u₀‖
        ≤ (1 / 2 : ℝ) * (‖u₀‖ + ‖sobolevConj u₀‖) := by gcongr; exact norm_sub_le _ _
      _ = ‖u₀‖ := by rw [norm_sobolevConj_eq]; ring
  have hsplit_orb : (linWaveGroup hc t ⟨u₀⟩).toSobolev =
      (linWaveGroup hc t ⟨uR⟩).toSobolev +
        Complex.I • (linWaveGroup hc t ⟨uI⟩).toSobolev := by
    have hcx : (⟨⟨u₀⟩⟩ : H1ComplexSpace hc) =
        ⟨⟨uR⟩⟩ + Complex.I • ⟨⟨uI⟩⟩ := by
      apply H1ComplexSpace.ext; apply H1EnergySpace.ext
      exact (realPartSobolev_add_I_smul_imagPartSobolev u₀).symm
    have hact := congrArg (fun x : H1ComplexSpace hc ↦ x.toEnergy.toSobolev)
      (by rw [hcx, map_add, linWaveComplexGroup_map_smul hc t Complex.I ⟨⟨uI⟩⟩] :
        linWaveComplexGroup hc t ⟨⟨u₀⟩⟩ =
          linWaveComplexGroup hc t ⟨⟨uR⟩⟩ + Complex.I • linWaveComplexGroup hc t ⟨⟨uI⟩⟩)
    simpa [linWaveComplexGroup_apply] using hact
  rw [hsplit_orb]
  calc ‖(linWaveGroup hc t ⟨uR⟩).toSobolev + Complex.I • (linWaveGroup hc t ⟨uI⟩).toSobolev‖
      ≤ ‖(linWaveGroup hc t ⟨uR⟩).toSobolev‖ +
          ‖Complex.I • (linWaveGroup hc t ⟨uI⟩).toSobolev‖ := norm_add_le _ _
    _ = ‖(linWaveGroup hc t ⟨uR⟩).toSobolev‖ + ‖(linWaveGroup hc t ⟨uI⟩).toSobolev‖ := by
        rw [norm_smul, Complex.norm_I, one_mul]
    _ ≤ C_real * (1 + |t| ^ 2) * ‖uR‖ + C_real * (1 + |t| ^ 2) * ‖uI‖ :=
        add_le_add (hreal_bound uR (isRealValued_realPartSobolev u₀) t)
          (hreal_bound uI (isRealValued_imagPartSobolev u₀) t)
    _ ≤ C_real * (1 + |t| ^ 2) * ‖u₀‖ + C_real * (1 + |t| ^ 2) * ‖u₀‖ := by gcongr
    _ = (2 * C_real) * (1 + |t| ^ 2) * ‖u₀‖ := by ring

/-- Subexponential two-sided growth bound for `linWaveComplexGroup hc`: for every growth rate
$\omega > 0$, there exists $M \ge 1$ such that `HasGrowthBound ω M`. -/
theorem linWaveComplexGroup_hasGrowthBound {c : ℝ} (hc : c ∈ Ioo 1 cStar)
    {ω : ℝ} (hω : 0 < ω) :
    ∃ M ≥ 1, (linWaveComplexGroup hc).HasGrowthBound ω M := by
  obtain ⟨C₂, hC₂_pos, hquad⟩ := linWaveGroup_quadratic_growth hc
  let E_sob := H1EnergySpace.toSobolevEquiv hc
  set K_sob : ℝ := ‖(E_sob.symm : CircleSobolev 1 ℂ →L[ℝ] H1EnergySpace hc)‖ *
    ‖(E_sob : H1EnergySpace hc →L[ℝ] CircleSobolev 1 ℂ)‖
  set C_grp : ℝ := C₂ * K_sob
  have hgrp_quad : ∀ (t : ℝ) (x : H1ComplexSpace hc),
      ‖linWaveComplexGroup hc t x‖ ≤ C_grp * (1 + |t| ^ 2) * ‖x‖ := fun t x ↦ by
    rw [H1ComplexSpace.norm_eq_toEnergy, linWaveComplexGroup_apply]
    have h1 : ‖linWaveGroup hc t x.toEnergy‖ ≤
        ‖(E_sob.symm : CircleSobolev 1 ℂ →L[ℝ] H1EnergySpace hc)‖ *
          ‖(linWaveGroup hc t x.toEnergy).toSobolev‖ := by
      have heq : linWaveGroup hc t x.toEnergy =
          E_sob.symm ((linWaveGroup hc t x.toEnergy).toSobolev) :=
        (E_sob.symm_apply_apply _).symm
      calc ‖linWaveGroup hc t x.toEnergy‖
          = ‖E_sob.symm ((linWaveGroup hc t x.toEnergy).toSobolev)‖ := congrArg norm heq
        _ ≤ _ := (E_sob.symm : CircleSobolev 1 ℂ →L[ℝ] H1EnergySpace hc).le_opNorm _
    have h2 : ‖(linWaveGroup hc t x.toEnergy).toSobolev‖ ≤
        C₂ * (1 + |t| ^ 2) * ‖x.toEnergy.toSobolev‖ :=
      hquad x.toEnergy.toSobolev t
    have h3 : ‖x.toEnergy.toSobolev‖ ≤
        ‖(E_sob : H1EnergySpace hc →L[ℝ] CircleSobolev 1 ℂ)‖ * ‖x‖ := by
      rw [H1ComplexSpace.norm_eq_toEnergy]
      exact (E_sob : H1EnergySpace hc →L[ℝ] CircleSobolev 1 ℂ).le_opNorm x.toEnergy
    calc ‖linWaveGroup hc t x.toEnergy‖
        ≤ ‖(E_sob.symm : CircleSobolev 1 ℂ →L[ℝ] H1EnergySpace hc)‖ *
            ‖(linWaveGroup hc t x.toEnergy).toSobolev‖ := h1
      _ ≤ ‖(E_sob.symm : CircleSobolev 1 ℂ →L[ℝ] H1EnergySpace hc)‖ *
            (C₂ * (1 + |t| ^ 2) * ‖x.toEnergy.toSobolev‖) :=
          mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ ≤ ‖(E_sob.symm : CircleSobolev 1 ℂ →L[ℝ] H1EnergySpace hc)‖ *
            (C₂ * (1 + |t| ^ 2) *
              (‖(E_sob : H1EnergySpace hc →L[ℝ] CircleSobolev 1 ℂ)‖ * ‖x‖)) := by gcongr
      _ = C_grp * (1 + |t| ^ 2) * ‖x‖ := by dsimp [C_grp, K_sob]; ring
  set M : ℝ := max 1 (C_grp * (1 + 2 / ω ^ 2))
  refine ⟨M, le_max_left _ _,
    StronglyContinuousGroup.hasGrowthBound_of_bound (le_max_left _ _) fun t ↦ ?_⟩
  have hC_grp_nn : 0 ≤ C_grp := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hexp_1 : (1 : ℝ) ≤ Real.exp (ω * |t|) := Real.one_le_exp (by positivity)
  have hexp_2 : (ω * |t|) ^ 2 / 2 ≤ Real.exp (ω * |t|) :=
    (by linarith [mul_nonneg hω.le (abs_nonneg t)] :
      (ω * |t|) ^ 2 / 2 ≤ 1 + ω * |t| + (ω * |t|) ^ 2 / 2).trans
      (Real.quadratic_le_exp_of_nonneg (mul_nonneg hω.le (abs_nonneg t)))
  have hpoly : 1 + |t| ^ 2 ≤ (1 + 2 / ω ^ 2) * Real.exp (ω * |t|) := by
    have htsq : |t| ^ 2 = (2 / ω ^ 2) * ((ω * |t|) ^ 2 / 2) := by
      field_simp [hω.ne']
    have hmul : |t| ^ 2 ≤ (2 / ω ^ 2) * Real.exp (ω * |t|) := by
      rw [htsq]; exact mul_le_mul_of_nonneg_left hexp_2 (by positivity)
    linarith
  calc ‖linWaveComplexGroup hc t x‖
      ≤ C_grp * (1 + |t| ^ 2) * ‖x‖ := hgrp_quad t x
    _ ≤ C_grp * ((1 + 2 / ω ^ 2) * Real.exp (ω * |t|)) * ‖x‖ := by gcongr
    _ = (C_grp * (1 + 2 / ω ^ 2)) * Real.exp (ω * |t|) * ‖x‖ := by ring
    _ ≤ M * Real.exp (ω * |t|) * ‖x‖ := by gcongr; exact le_max_right _ _

/-- **Remark 6** (full unbounded-operator spectral stability, `spec-stab-KdV`, lines 359–367):
the entire complex spectrum of the linearized wave generator
$A_{\mathrm{lin}} = -(2c)^{-1} \Pi_0 \partial_u^{-1} \Pi_0 \mathcal{L}$ on
$H^1_{\mathrm{per}}(\mathbb{T}; \mathbb{C})$ lies on the imaginary axis
$i\mathbb{R} = \{z \in \mathbb{C} : \mathrm{Re}(z) = 0\}$. -/
theorem linWaveComplexGenerator_spectrum_subset_imaginary {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    LinearPMap.spectrum (linWaveComplexGenerator hc) ⊆ {z : ℂ | z.re = 0} := by
  intro z hz
  by_contra hre
  have hω : 0 < |z.re| / 2 := div_pos (abs_pos.mpr hre) two_pos
  obtain ⟨M, _, hb⟩ := linWaveComplexGroup_hasGrowthBound hc hω
  have hres := (linWaveComplexGroup hc).mem_resolventSet_complexGenerator
    (linWaveComplexGroup_isComplexLinear hc) hb (by linarith : |z.re| / 2 < |z.re|)
  rw [linWaveComplexGroup_complexGenerator_eq hc] at hres
  exact (LinearPMap.mem_spectrum_iff _ z).mp hz hres

/-- The zero eigenvalue associated with the translation mode $\eta'$ lies in the spectrum
of `linWaveComplexGenerator hc`. -/
theorem zero_mem_linWaveComplexGenerator_spectrum {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    (0 : ℂ) ∈ LinearPMap.spectrum (linWaveComplexGenerator hc) := by
  rw [LinearPMap.mem_spectrum_iff]
  intro hres
  let η'₁ : CircleSobolev 1 ℂ :=
    CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (sobolevEtaDeriv hc)
  let x₀ : H1ComplexSpace hc := ⟨⟨η'₁⟩⟩
  have hx₀_dom : x₀ ∈ (linWaveComplexGenerator hc).domain :=
    show x₀.toEnergy ∈ linDomain hc from mem_linDomain_iff.mpr ⟨sobolevEtaDeriv hc, rfl⟩
  have hx₀_apply : linWaveComplexGenerator hc ⟨x₀, hx₀_dom⟩ = 0 := by
    apply H1ComplexSpace.ext
    apply H1EnergySpace.ext
    rw [linWaveComplexGenerator_apply hc ⟨x₀, hx₀_dom⟩ (sobolevEtaDeriv hc) rfl,
      slSobolevOp_sobolevEtaDeriv hc, map_zero, map_zero, smul_zero]
    rfl
  have hinv := LinearPMap.resolvent_smul_sub_apply hres ⟨x₀, hx₀_dom⟩
  rw [zero_smul, hx₀_apply, sub_zero, map_zero] at hinv
  have h0 : η'₁ = 0 := by
    have hn := congrArg (fun x : H1ComplexSpace hc ↦ x.toEnergy.toSobolev) hinv
    exact hn.symm
  have hprof : realProfile η'₁ = fun _ ↦ 0 := funext fun u ↦ by rw [h0, realProfile_zero]
  rw [realProfile_sobolevEtaDeriv] at hprof
  have hpos : 0 < l2InnerPer (deriv (smoothWave c)) (deriv (smoothWave c)) :=
    (deriv_smoothWave_props hc).2.2.2.2.1
  rw [hprof, l2InnerPer_def] at hpos
  simp at hpos

end Papers.arxiv_2406_06722
