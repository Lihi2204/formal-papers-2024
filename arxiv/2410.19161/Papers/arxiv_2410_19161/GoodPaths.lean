module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Falkowski, Carl-Fredrik Lidgren,
   "Conjugating by singular operators: On the boundedness of similarity transforms near singular
   points", arXiv:2410.19161v1, https://arxiv.org/abs/2410.19161. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2410_19161.Defs
public import Papers.arxiv_2410_19161.Preliminaries
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Good Paths, Local Inf-Boundedness Classification, and Dimension of `frakSKer`

This module formalizes Section 2.1 of Falkowski and Lidgren (`arXiv:2410.19161v1`), analyzing
good paths `z + t • e(t)` with simple-pole Laurent inverses `t⁻¹ • c_{-1} + c(t)`, establishing
the equality chain `frakSKer Z = frakSC C_{-1} Z = frakSIdPwCont g.eval = frakSIdCup Z` for bounded
operators admitting a good path, proving the invertible multiplication laws and rank invariance of
`frakSKer Z`, and computing the explicit block structure and dimension `n^2 - m * n + m^2` of
`frakSKer Z` on `ℂ^n`, under standard Lean axioms.

Corollaries in Section 2.1 that invoke the existence of good paths for generalized-index-zero
operators from Section 2.3 are proved in `GeneralizedIndexZero.lean`.

## Main declarations

* `Papers.«arxiv-2410.19161».frakSCSubmodule`,
  `Papers.«arxiv-2410.19161».frakSC_not_mul_closed`,
  `Papers.«arxiv-2410.19161».frakSCDual_not_one_mem_and_not_mul_closed`: `ℂ`-submodule structure
  on the two-sided annihilator set `frakSC c z` together with `End(ℂ³)` counterexamples showing
  that `frakSC` and `frakSCDual` are not in general multiplicatively closed (and `1 ∉ frakSCDual`
  without `c * z = 0`).
* `Papers.«arxiv-2410.19161».frakSKer_subset_frakSC`,
  `Papers.«arxiv-2410.19161».frakSKer_subset_frakSC_of_mul_eq_zero`: inclusion
  `frakSKer Z ⊆ frakSC C Z` when `Z * C = 0`.
* `Papers.«arxiv-2410.19161».GoodPath.mul_cInv`, `Papers.«arxiv-2410.19161».GoodPath.cInv_mul`,
  `Papers.«arxiv-2410.19161».GoodPath.mul_c_zero_add_e_zero_mul`,
  `Papers.«arxiv-2410.19161».GoodPath.c_zero_mul_add_mul_e_zero`: vanishing of `z * c_{-1}` and
  `c_{-1} * z` together with the constant-term Laurent identities `z * c(0) + e(0) * c_{-1} = 1`
  and `c(0) * z + c_{-1} * e(0) = 1`.
* `Papers.«arxiv-2410.19161».GoodPath.frakSC_subset_frakSIdPwCont`,
  `Papers.«arxiv-2410.19161».GoodPath.frakSC_subset_frakSIdCup`,
  `Papers.«arxiv-2410.19161».GoodPath.frakSKer_eq_chain`: pathwise boundedness of `frakSC c_{-1} z`
  along any good path and equality of `frakSKer Z`, `frakSC g.cInv Z`, `frakSIdPwCont g.eval`, and
  `frakSIdCup Z`.
* `Papers.«arxiv-2410.19161».frakSKer_mul_unit`, `Papers.«arxiv-2410.19161».frakSKer_unit_mul`,
  `Papers.«arxiv-2410.19161».frakSKerSubalgebraEquiv`,
  `Papers.«arxiv-2410.19161».exists_units_mul_eq_of_finrank_range_eq`: transformation of
  `frakSKer Z` under left/right unit multiplication and rank invariance on `ℂ^n`.
* `Papers.«arxiv-2410.19161».diagProjMatrix`, `Papers.«arxiv-2410.19161».diagProjOp`,
  `Papers.«arxiv-2410.19161».mem_frakSKer_diagProjOp_iff`,
  `Papers.«arxiv-2410.19161».finrank_frakSKerSubalgebra_diagProjOp`,
  `Papers.«arxiv-2410.19161».finrank_frakSKerSubalgebra`: diagonal rank-`m` projector `D_{n,m}`,
  block characterization of `frakSKer (diagProjOp n m)`, and the dimension formula
  `dim frakSKer(Z) = n^2 - m * n + m^2`.

## Source correspondence

* `definition:frakS_c(z)` (`conjugating-by-singular-operators-v11.tex`, lines 402–405) and dual
  definition (lines 605–607): `frakSCSubmodule`, `frakSC_not_mul_closed`,
  `frakSCDual_not_one_mem_and_not_mul_closed`.
* `lemma:Sker-in-SC` (lines 407–416): `frakSKer_subset_frakSC`,
  `frakSKer_subset_frakSC_of_mul_eq_zero`.
* `prop:general-good-paths-kill-Z` (lines 418–425): `GoodPath.mul_cInv`, `GoodPath.cInv_mul`,
  `GoodPath.cInv_mul_and_mul_cInv`.
* `lemma:good-path-annihilates-coefficient-implies-vee` (lines 431–444):
  `GoodPath.frakSC_subset_frakSIdPwCont`, `GoodPath.frakSC_subset_frakSIdCup`.
* `thm:good-linear-paths-equals-ker-equals-vee` (lines 446–456): `GoodPath.frakSKer_eq_frakSC`,
  `GoodPath.frakSC_eq_frakSIdPwCont`, `GoodPath.frakSIdPwCont_eq_frakSIdCup`,
  `GoodPath.frakSKer_eq_frakSIdCup`, `GoodPath.frakSKer_eq_chain`, `GoodPath.frakSC_cInv_eq`.
* `thm:S-vee-ker-operations` (lines 476–496): `frakSKer_mul_unit`, `frakSKer_unit_mul`,
  `frakSKerSubalgebraEquiv`, `exists_units_mul_eq_of_finrank_range_eq`,
  `frakSKerSubalgebraEquivOfFinrankRangeEq`, `finrank_frakSKerSubalgebra_eq_of_finrank_range_eq`.
* `D_{n,m}` and `prop:Sker(Dnm)-calculation` (lines 504–528): `diagProjMatrix`, `diagProjOp`,
  `mem_frakSKer_diagProjOp_iff`, `finrank_frakSKerSubalgebra_diagProjOp`,
  `finrank_frakSKerSubalgebra`.

## Formalization notes

* In `definition:frakS_c(z)` (lines 402–405), under `z * c = c * z = 0` one always has
  `1 ∈ frakSC c z`, yet `frakSC c z` need not be closed under multiplication (witnessed on
  `End(ℂ³)` by `frakSC_not_mul_closed`). In the unlabelled dual definition at lines 605–607
  (which omits `c * z = 0`), even `1 ∈ frakSCDual c z` can fail alongside multiplicative closure
  (`frakSCDual_not_one_mem_and_not_mul_closed`). Both sets are formalized as `ℂ`-submodules
  (`frakSCSubmodule`, `frakSCDualSubmodule`), and become subalgebras equal to `frakSKer Z`
  (respectively `frakSImg C`) when `C ∈ frakCInv Z` (`Z ∈ frakCInv C`).
-/

@[expose] public section

namespace Papers.arxiv_2410_19161

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

/-! ### Annihilator Submodule and Inclusion from `frakSKer` -/

section AnnihilatorSubmodule

variable {V : Type*} [NormedRing V] [NormedAlgebra ℂ V]

/-- The two-sided annihilator set `frakSC c z = {a : V | z * a * c = 0}` as a `ℂ`-submodule of
`V`. -/
def frakSCSubmodule (c z : V) : Submodule ℂ V where
  carrier := frakSC c z
  zero_mem' := by simp [mem_frakSC_iff]
  add_mem' {a b} ha hb := by
    rw [mem_frakSC_iff] at ha hb ⊢
    rw [mul_add, add_mul, ha, hb, add_zero]
  smul_mem' r {a} ha := by
    rw [mem_frakSC_iff] at ha ⊢
    rw [mul_smul_comm, smul_mul_assoc, ha, smul_zero]

@[simp]
theorem coe_frakSCSubmodule (c z : V) :
    (frakSCSubmodule c z : Set V) = frakSC c z := rfl

@[simp]
theorem mem_frakSCSubmodule (c z a : V) :
    a ∈ frakSCSubmodule c z ↔ a ∈ frakSC c z := Iff.rfl

/-- Even when `Z * C = 0` and `C * Z = 0`, `frakSC C Z` (`definition:frakS_c(z)`) need not be
closed under multiplication: on `End(ℂ³)` with `Z = E₀₀`, `C = E₂₂`, `A = E₀₁`, `B = E₁₂`,
both `A, B ∈ frakSC C Z` yet `A * B = E₀₂ ∉ frakSC C Z`. -/
theorem frakSC_not_mul_closed :
    ∃ Z C A B : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3),
      Z ≠ 0 ∧ C ≠ 0 ∧ Z * C = 0 ∧ C * Z = 0 ∧
      A ∈ frakSC C Z ∧ B ∈ frakSC C Z ∧ A * B ∉ frakSC C Z := by
  let φ := Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ)
  let eMat : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) ℂ := fun i j ↦
    Matrix.of fun r s ↦ if r = i ∧ s = j then 1 else 0
  have hmul_eq : ∀ i j l : Fin 3, eMat i j * eMat j l = eMat i l := by
    intro i j l
    ext r s
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · simp only [eMat, Matrix.of_apply, and_true, true_and]
      by_cases hri : r = i <;> by_cases hsl : s = l <;> simp [hri, hsl]
    · intro m _ hm; simp [eMat, hm]
    · intro hm; exact absurd (Finset.mem_univ j) hm
  have hmul_ne : ∀ {i j k l : Fin 3}, j ≠ k → eMat i j * eMat k l = 0 := by
    intro i j k l hjk
    ext r s
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hmj : m = j
    · subst hmj; simp [eMat, hjk]
    · simp [eMat, hmj]
  let Z := φ (eMat 0 0)
  let C := φ (eMat 2 2)
  let A := φ (eMat 0 1)
  let B := φ (eMat 1 2)
  have hZ : Z ≠ 0 := by
    intro h0
    have h := congrArg (fun M ↦ φ.symm M 0 0) h0
    simp [Z, eMat] at h
  have hC : C ≠ 0 := by
    intro h0
    have h := congrArg (fun M ↦ φ.symm M 2 2) h0
    simp [C, eMat] at h
  have hZC : Z * C = 0 := by
    dsimp [Z, C]
    rw [← map_mul, hmul_ne (by decide), map_zero]
  have hCZ : C * Z = 0 := by
    dsimp [Z, C]
    rw [← map_mul, hmul_ne (by decide), map_zero]
  have hA : A ∈ frakSC C Z := by
    rw [mem_frakSC_iff]
    dsimp [Z, A, C]
    rw [← map_mul, ← map_mul, hmul_eq, hmul_ne (by decide), map_zero]
  have hB : B ∈ frakSC C Z := by
    rw [mem_frakSC_iff]
    dsimp [Z, B, C]
    rw [← map_mul, ← map_mul, hmul_ne (by decide), Matrix.zero_mul, map_zero]
  have hAB : A * B ∉ frakSC C Z := by
    rw [mem_frakSC_iff]
    dsimp [Z, A, B, C]
    rw [← map_mul, ← map_mul, ← map_mul, hmul_eq, hmul_eq, hmul_eq]
    intro h0
    have h := congrArg (fun M ↦ φ.symm M 0 2) h0
    simp [eMat] at h
  exact ⟨Z, C, A, B, hZ, hC, hZC, hCZ, hA, hB, hAB⟩

/-- In the unlabelled dual definition `frakS_c^*(z)` at line 605 (which omits `c * z = 0`),
even `1 ∈ frakSCDual c z` fails in general (`c = z = 1`), and even under `c * z = z * c = 0`,
`frakSCDual c z` need not be closed under multiplication. -/
theorem frakSCDual_not_one_mem_and_not_mul_closed :
    (∃ C Z : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3),
      (1 : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) ∉ frakSCDual C Z) ∧
    (∃ Z C A B : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3),
      Z ≠ 0 ∧ C ≠ 0 ∧ C * Z = 0 ∧ Z * C = 0 ∧
      A ∈ frakSCDual C Z ∧ B ∈ frakSCDual C Z ∧ A * B ∉ frakSCDual C Z) := by
  refine ⟨⟨1, 1, ?_⟩, ?_⟩
  · rw [mem_frakSCDual_iff, one_mul, mul_one]
    intro h0
    have h := congrArg (fun T : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) ↦
      T (EuclideanSpace.single 0 (1 : ℂ)) 0) h0
    simp [EuclideanSpace.single] at h
  · obtain ⟨Z, C, A, B, hZ, hC, hZC, hCZ, hA, hB, hAB⟩ := frakSC_not_mul_closed
    exact ⟨C, Z, A, B, hC, hZ, hZC, hCZ, hA, hB, hAB⟩

end AnnihilatorSubmodule

section KernelInAnnihilator

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- If `Z * C = 0` in `X →L[ℂ] X`, every operator leaving `ker Z` invariant satisfies
`Z * A * C = 0`. -/
theorem frakSKer_subset_frakSC_of_mul_eq_zero {Z C : X →L[ℂ] X} (hZC : Z * C = 0) :
    frakSKer Z ⊆ frakSC C Z := by
  intro A hA
  rw [mem_frakSC_iff]
  ext x
  have hCx : C x ∈ LinearMap.ker (Z : X →ₗ[ℂ] X) := by
    change (Z * C) x = 0
    rw [hZC, zero_apply]
  exact hA hCx

/-- If `Z * C = 0` and `C * Z = 0` in `X →L[ℂ] X`, then `frakSKer Z ⊆ frakSC C Z`. -/
theorem frakSKer_subset_frakSC {Z C : X →L[ℂ] X} (h : Z * C = 0 ∧ C * Z = 0) :
    frakSKer Z ⊆ frakSC C Z :=
  frakSKer_subset_frakSC_of_mul_eq_zero h.1

end KernelInAnnihilator

/-! ### Laurent Coefficient Identities and Pathwise Boundedness Along Good Paths -/

section GoodPathIdentities

variable {V : Type*} [NormedRing V] [NormedAlgebra ℂ V]

private lemma real_smul_eq_complex_smul (t : ℝ) (x : V) : t • x = (t : ℂ) • x := by
  exact (Complex.coe_smul t x).symm

private lemma smul_mul_smul_inv_cancel {t : ℝ} (ht : t ≠ 0) (x y : V) :
    (t • x) * (t⁻¹ • y) = x * y := by
  rw [real_smul_eq_complex_smul, real_smul_eq_complex_smul, smul_mul_assoc, mul_smul_comm,
    smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ ht, Complex.ofReal_one, one_smul]

/-- Along any good path `g` to `z`, the zeroth series coefficient of `g.e` agrees with `g.e 0`. -/
theorem GoodPath.coeff_zero_e {z : V} (g : GoodPath z) :
    g.series.coeff 0 = g.e 0 := by
  simpa using g.hasFPowerSeriesAt.coeff_zero 1

/-- Along any good path `g` to `z`, the zeroth series coefficient of `g.c` agrees with `g.c 0`. -/
theorem GoodPath.coeff_zero_c {z : V} (g : GoodPath z) :
    g.cSeries.coeff 0 = g.c 0 := by
  simpa using g.c_hasFPowerSeriesAt.coeff_zero 1

/-- Continuity of `g.e` along `nhdsWithin 0 (Set.Ioi 0)`. -/
theorem GoodPath.tendsto_e {z : V} (g : GoodPath z) :
    Filter.Tendsto g.e (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (g.e 0)) :=
  g.hasFPowerSeriesAt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- Continuity of `g.c` along `nhdsWithin 0 (Set.Ioi 0)`. -/
theorem GoodPath.tendsto_c {z : V} (g : GoodPath z) :
    Filter.Tendsto g.c (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (g.c 0)) :=
  g.c_hasFPowerSeriesAt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_id_nhdsWithin :
    Filter.Tendsto (fun t : ℝ ↦ t) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
  continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds

/-- Right annihilation of `z` by the principal polar residue `g.cInv`: `z * g.cInv = 0`. -/
theorem GoodPath.mul_cInv {z : V} (g : GoodPath z) :
    z * g.cInv = 0 := by
  have h1 : Filter.Tendsto (fun t : ℝ ↦ (z + t • g.e t) * (g.cInv + t • g.c t))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (z * g.cInv)) :=
    g.tendsto_eval.mul
      (by simpa using tendsto_const_nhds.add (tendsto_id_nhdsWithin.smul g.tendsto_c))
  have heq : (fun t : ℝ ↦ (z + t • g.e t) * (g.cInv + t • g.c t)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      (fun t : ℝ ↦ t • (1 : V)) := by
    filter_upwards [g.mul_inv, self_mem_nhdsWithin] with t ht hpos
    have hsmul : g.cInv + t • g.c t = t • (t⁻¹ • g.cInv + g.c t) := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ (ne_of_gt hpos), one_smul]
    rw [hsmul, real_smul_eq_complex_smul t (t⁻¹ • g.cInv + g.c t), mul_smul_comm, ht,
      ← real_smul_eq_complex_smul]
  have h2 : Filter.Tendsto (fun t : ℝ ↦ (z + t • g.e t) * (g.cInv + t • g.c t))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
    (Filter.tendsto_congr' heq).mpr
      (by simpa using tendsto_id_nhdsWithin.smul (tendsto_const_nhds (x := (1 : V))))
  exact tendsto_nhds_unique h1 h2

/-- Left annihilation of `z` by the principal polar residue `g.cInv`: `g.cInv * z = 0`. -/
theorem GoodPath.cInv_mul {z : V} (g : GoodPath z) :
    g.cInv * z = 0 := by
  have h1 : Filter.Tendsto (fun t : ℝ ↦ (g.cInv + t • g.c t) * (z + t • g.e t))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (g.cInv * z)) := by
    simpa using (tendsto_const_nhds.add (tendsto_id_nhdsWithin.smul g.tendsto_c)).mul g.tendsto_eval
  have heq : (fun t : ℝ ↦ (g.cInv + t • g.c t) * (z + t • g.e t)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      (fun t : ℝ ↦ t • (1 : V)) := by
    filter_upwards [g.inv_mul, self_mem_nhdsWithin] with t ht hpos
    have hsmul : g.cInv + t • g.c t = t • (t⁻¹ • g.cInv + g.c t) := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ (ne_of_gt hpos), one_smul]
    rw [hsmul, real_smul_eq_complex_smul t (t⁻¹ • g.cInv + g.c t), smul_mul_assoc, ht,
      ← real_smul_eq_complex_smul]
  have h2 : Filter.Tendsto (fun t : ℝ ↦ (g.cInv + t • g.c t) * (z + t • g.e t))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
    (Filter.tendsto_congr' heq).mpr
      (by simpa using tendsto_id_nhdsWithin.smul (tendsto_const_nhds (x := (1 : V))))
  exact tendsto_nhds_unique h1 h2

/-- Both products `g.cInv * z` and `z * g.cInv` vanish for any good path `g` to `z`. -/
theorem GoodPath.cInv_mul_and_mul_cInv {z : V} (g : GoodPath z) :
    g.cInv * z = 0 ∧ z * g.cInv = 0 :=
  ⟨g.cInv_mul, g.mul_cInv⟩

/-- Constant-term Laurent right-inverse identity `z * g.c 0 + g.e 0 * g.cInv = 1`. -/
theorem GoodPath.mul_c_zero_add_e_zero_mul {z : V} (g : GoodPath z) :
    z * g.c 0 + g.e 0 * g.cInv = 1 := by
  let f : ℝ → V := fun t ↦ z * g.c t + g.e t * g.cInv + t • (g.e t * g.c t)
  have hf_lim : Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (z * g.c 0 + g.e 0 * g.cInv)) := by
    simpa [f] using
      ((tendsto_const_nhds.mul g.tendsto_c).add (g.tendsto_e.mul tendsto_const_nhds)).add
        (tendsto_id_nhdsWithin.smul (g.tendsto_e.mul g.tendsto_c))
  have hf_eq : f =ᶠ[nhdsWithin 0 (Set.Ioi 0)] fun _ ↦ (1 : V) := by
    filter_upwards [g.mul_inv, self_mem_nhdsWithin] with t ht hpos
    have hexp : (z + t • g.e t) * (t⁻¹ • g.cInv + g.c t) = f t := by
      rw [add_mul, mul_add, mul_add]
      have h1 : z * (t⁻¹ • g.cInv) = 0 := by
        rw [real_smul_eq_complex_smul, mul_smul_comm, g.mul_cInv, smul_zero]
      have h3 : (t • g.e t) * g.c t = t • (g.e t * g.c t) := by
        rw [real_smul_eq_complex_smul, real_smul_eq_complex_smul, smul_mul_assoc]
      rw [h1, zero_add, smul_mul_smul_inv_cancel (ne_of_gt hpos) (g.e t) g.cInv, h3]
      dsimp [f]; abel
    exact hexp.symm.trans ht
  exact tendsto_nhds_unique hf_lim ((Filter.tendsto_congr' hf_eq).mpr tendsto_const_nhds)

/-- Constant-term Laurent left-inverse identity `g.c 0 * z + g.cInv * g.e 0 = 1`. -/
theorem GoodPath.c_zero_mul_add_mul_e_zero {z : V} (g : GoodPath z) :
    g.c 0 * z + g.cInv * g.e 0 = 1 := by
  let f : ℝ → V := fun t ↦ g.c t * z + g.cInv * g.e t + t • (g.c t * g.e t)
  have hf_lim : Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (g.c 0 * z + g.cInv * g.e 0)) := by
    simpa [f] using
      ((g.tendsto_c.mul tendsto_const_nhds).add (tendsto_const_nhds.mul g.tendsto_e)).add
        (tendsto_id_nhdsWithin.smul (g.tendsto_c.mul g.tendsto_e))
  have hf_eq : f =ᶠ[nhdsWithin 0 (Set.Ioi 0)] fun _ ↦ (1 : V) := by
    filter_upwards [g.inv_mul, self_mem_nhdsWithin] with t ht hpos
    have hexp : (t⁻¹ • g.cInv + g.c t) * (z + t • g.e t) = f t := by
      rw [add_mul, mul_add, mul_add]
      have h1 : (t⁻¹ • g.cInv) * z = 0 := by
        rw [real_smul_eq_complex_smul, smul_mul_assoc, g.cInv_mul, smul_zero]
      have h2 : (t⁻¹ • g.cInv) * (t • g.e t) = g.cInv * g.e t := by
        simpa [inv_inv] using smul_mul_smul_inv_cancel (inv_ne_zero (ne_of_gt hpos)) g.cInv (g.e t)
      have h3 : g.c t * (t • g.e t) = t • (g.c t * g.e t) := by
        rw [real_smul_eq_complex_smul, real_smul_eq_complex_smul, mul_smul_comm]
      rw [h1, zero_add, h2, h3]
      dsimp [f]; abel
    exact hexp.symm.trans ht
  exact tendsto_nhds_unique hf_lim ((Filter.tendsto_congr' hf_eq).mpr tendsto_const_nhds)

/-- Every element in `frakSC g.cInv z` has bounded similarity conjugates along `g.eval` as
`t → 0⁺`. -/
theorem GoodPath.frakSC_subset_frakSIdPwCont {z : V} (g : GoodPath z) :
    frakSC g.cInv z ⊆ frakSIdPwCont g.eval := by
  intro a ha
  rw [mem_frakSC_iff] at ha
  rw [mem_frakSIdPwCont_iff]
  let f : ℝ → V := fun t ↦ z * a * g.c t + g.e t * a * g.cInv + t • (g.e t * a * g.c t)
  let L : V := z * a * g.c 0 + g.e 0 * a * g.cInv
  have hf_lim : Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (𝓝 L) := by
    simpa [f, L] using
      ((tendsto_const_nhds.mul g.tendsto_c).add
        ((g.tendsto_e.mul tendsto_const_nhds).mul tendsto_const_nhds)).add
        (tendsto_id_nhdsWithin.smul ((g.tendsto_e.mul tendsto_const_nhds).mul g.tendsto_c))
  have heq : (fun t : ℝ ↦ g.eval t * a * Ring.inverse (g.eval t)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      f := by
    filter_upwards [g.inverse_eval, self_mem_nhdsWithin] with t hinv hpos
    rw [hinv, AdmissiblePath.eval_apply, add_mul, add_mul, mul_add, mul_add]
    have hz0 : z * a * (t⁻¹ • g.cInv) = 0 := by
      rw [real_smul_eq_complex_smul, mul_smul_comm, ha, smul_zero]
    have he0 : (t • g.e t) * a * (t⁻¹ • g.cInv) = g.e t * a * g.cInv := by
      have hsa : (t • g.e t) * a = t • (g.e t * a) := by
        rw [real_smul_eq_complex_smul, real_smul_eq_complex_smul, smul_mul_assoc]
      rw [hsa]
      exact smul_mul_smul_inv_cancel (ne_of_gt hpos) (g.e t * a) g.cInv
    have het : (t • g.e t) * a * g.c t = t • (g.e t * a * g.c t) := by
      rw [real_smul_eq_complex_smul, real_smul_eq_complex_smul, smul_mul_assoc, smul_mul_assoc]
    rw [hz0, zero_add, he0, het]
    dsimp [f]; abel
  have hconv : Filter.Tendsto (fun t : ℝ ↦ ‖g.eval t * a * Ring.inverse (g.eval t)‖)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ‖L‖) :=
    (continuous_norm.continuousAt.tendsto.comp hf_lim).congr'
      (heq.symm.mono fun t ht ↦ congrArg norm ht)
  refine ⟨‖L‖₊ + 1, ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hconv 1 zero_lt_one] with t ht
  rw [← NNReal.coe_le_coe]
  push_cast
  rw [Real.dist_eq] at ht
  linarith [(abs_lt.mp ht).2]

/-- Every element in `frakSC g.cInv z` is inf-bounded at `z`: `frakSC g.cInv z ⊆ frakSIdCup z`. -/
theorem GoodPath.frakSC_subset_frakSIdCup {z : V} (g : GoodPath z) :
    frakSC g.cInv z ⊆ frakSIdCup z :=
  g.frakSC_subset_frakSIdPwCont.trans
    (frakSPwCont_subset_frakSCup (.id ℂ V) g.tendsto_eval g.eventually_isUnit_eval)

end GoodPathIdentities

/-! ### Equality of `frakSKer`, `frakSC`, `frakSIdPwCont`, and `frakSIdCup` -/

section GoodPathClassification

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- For any bounded operator `Z : X →L[ℂ] X` admitting a good path `g`, `frakSKer Z` coincides
with `frakSC g.cInv Z`. -/
theorem GoodPath.frakSKer_eq_frakSC {Z : X →L[ℂ] X} (g : GoodPath Z) :
    frakSKer Z = frakSC g.cInv Z :=
  Set.Subset.antisymm
    (frakSKer_subset_frakSC_of_mul_eq_zero g.mul_cInv)
    (g.frakSC_subset_frakSIdCup.trans (frakSIdCup_subset_frakSKer Z))

/-- For any bounded operator `Z : X →L[ℂ] X` admitting a good path `g`, `frakSC g.cInv Z`
coincides with `frakSIdPwCont g.eval`. -/
theorem GoodPath.frakSC_eq_frakSIdPwCont {Z : X →L[ℂ] X} (g : GoodPath Z) :
    frakSC g.cInv Z = frakSIdPwCont g.eval :=
  Set.Subset.antisymm
    g.frakSC_subset_frakSIdPwCont
    ((frakSPwCont_subset_frakSCup (.id ℂ (X →L[ℂ] X)) g.tendsto_eval
      g.eventually_isUnit_eval).trans
      ((frakSIdCup_subset_frakSKer Z).trans
        (frakSKer_subset_frakSC_of_mul_eq_zero g.mul_cInv)))

/-- For any bounded operator `Z : X →L[ℂ] X` admitting a good path `g`, `frakSIdPwCont g.eval`
coincides with `frakSIdCup Z`. -/
theorem GoodPath.frakSIdPwCont_eq_frakSIdCup {Z : X →L[ℂ] X} (g : GoodPath Z) :
    frakSIdPwCont g.eval = frakSIdCup Z :=
  Set.Subset.antisymm
    (frakSPwCont_subset_frakSCup (.id ℂ (X →L[ℂ] X)) g.tendsto_eval g.eventually_isUnit_eval)
    ((frakSIdCup_subset_frakSKer Z).trans
      ((frakSKer_subset_frakSC_of_mul_eq_zero g.mul_cInv).trans g.frakSC_subset_frakSIdPwCont))

/-- For any bounded operator `Z : X →L[ℂ] X` admitting a good path `g`, `frakSKer Z` coincides
with `frakSIdCup Z`. -/
theorem GoodPath.frakSKer_eq_frakSIdCup {Z : X →L[ℂ] X} (g : GoodPath Z) :
    frakSKer Z = frakSIdCup Z :=
  g.frakSKer_eq_frakSC.trans (g.frakSC_eq_frakSIdPwCont.trans g.frakSIdPwCont_eq_frakSIdCup)

/-- Full classification chain along a good path `g` to `Z : X →L[ℂ] X`:
`frakSKer Z = frakSC g.cInv Z = frakSIdPwCont g.eval = frakSIdCup Z`. -/
theorem GoodPath.frakSKer_eq_chain {Z : X →L[ℂ] X} (g : GoodPath Z) :
    frakSKer Z = frakSC g.cInv Z ∧
      frakSC g.cInv Z = frakSIdPwCont g.eval ∧
      frakSIdPwCont g.eval = frakSIdCup Z :=
  ⟨g.frakSKer_eq_frakSC, g.frakSC_eq_frakSIdPwCont, g.frakSIdPwCont_eq_frakSIdCup⟩

/-- Independence of `frakSC g.cInv Z` from the choice of good path `g` to `Z`. -/
theorem GoodPath.frakSC_cInv_eq {Z : X →L[ℂ] X} (g₁ g₂ : GoodPath Z) :
    frakSC g₁.cInv Z = frakSC g₂.cInv Z :=
  g₁.frakSKer_eq_frakSC.symm.trans g₂.frakSKer_eq_frakSC

/-- For any residue `C ∈ frakCInv Z`, `frakSC C Z = frakSKer Z`. -/
theorem frakSC_eq_frakSKer_of_mem_frakCInv {Z C : X →L[ℂ] X} (hC : C ∈ frakCInv Z) :
    frakSC C Z = frakSKer Z := by
  obtain ⟨g, rfl⟩ := hC
  exact g.frakSKer_eq_frakSC.symm

/-- Whenever `frakCInv Z` is nonempty, `frakSIdCup Z = frakSKer Z`. -/
theorem frakSIdCup_eq_frakSKer_of_nonempty {Z : X →L[ℂ] X} (h : (frakCInv Z).Nonempty) :
    frakSIdCup Z = frakSKer Z := by
  obtain ⟨_, g, rfl⟩ := h
  exact g.frakSKer_eq_frakSIdCup.symm

end GoodPathClassification

/-! ### Operations on `frakSKer` and Rank Invariance -/

section KerOperations

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Right-multiplying `Z` by an invertible operator `M` conjugates `frakSKer Z` by `M⁻¹ * · *
M`. -/
theorem frakSKer_mul_unit (Z : X →L[ℂ] X) (M : (X →L[ℂ] X)ˣ) :
    (fun A ↦ (↑M⁻¹ : X →L[ℂ] X) * A * (M : X →L[ℂ] X)) '' frakSKer Z =
      frakSKer (Z * (M : X →L[ℂ] X)) := by
  ext B
  constructor
  · rintro ⟨A, hA, rfl⟩ x hx
    rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx ⊢
    have hMx : (M : X →L[ℂ] X) x ∈ LinearMap.ker (Z : X →ₗ[ℂ] X) := hx
    have hAMx : A ((M : X →L[ℂ] X) x) ∈ LinearMap.ker (Z : X →ₗ[ℂ] X) := hA hMx
    have hcancel :
        (Z * (M : X →L[ℂ] X)) (((↑M⁻¹ : X →L[ℂ] X) * A * (M : X →L[ℂ] X)) x) =
          Z (A ((M : X →L[ℂ] X) x)) := by
      change (Z * ((M : X →L[ℂ] X) * ↑M⁻¹) * A * (M : X →L[ℂ] X)) x =
        Z (A ((M : X →L[ℂ] X) x))
      rw [Units.mul_inv, mul_one]
      rfl
    change (Z * (M : X →L[ℂ] X)) (((↑M⁻¹ : X →L[ℂ] X) * A * (M : X →L[ℂ] X)) x) = 0
    rw [hcancel]
    exact hAMx
  · intro hB
    refine ⟨(M : X →L[ℂ] X) * B * ↑M⁻¹, ?_, by simp [mul_assoc]⟩
    intro y hy
    have hMy : (↑M⁻¹ : X →L[ℂ] X) y ∈
        (LinearMap.ker ((Z * (M : X →L[ℂ] X) : X →L[ℂ] X) : X →ₗ[ℂ] X) : Set X) := by
      rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      change (Z * ((M : X →L[ℂ] X) * ↑M⁻¹)) y = 0
      rw [Units.mul_inv, mul_one]
      exact hy
    have hBMy := hB hMy
    rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hBMy ⊢
    exact hBMy

/-- Left-multiplying `Z` by an invertible operator `M` leaves `frakSKer Z` unchanged. -/
theorem frakSKer_unit_mul (Z : X →L[ℂ] X) (M : (X →L[ℂ] X)ˣ) :
    frakSKer ((M : X →L[ℂ] X) * Z) = frakSKer Z := by
  have hker :
      LinearMap.ker (((M : X →L[ℂ] X) * Z : X →L[ℂ] X) : X →ₗ[ℂ] X) =
        LinearMap.ker (Z : X →ₗ[ℂ] X) := by
    ext x
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    constructor
    · intro hx
      have h0 : ((↑M⁻¹ : X →L[ℂ] X) * ((M : X →L[ℂ] X) * Z)) x = 0 := by
        change (↑M⁻¹ : X →L[ℂ] X) (((M : X →L[ℂ] X) * Z) x) = 0
        rw [hx, map_zero]
      simpa [← mul_assoc] using h0
    · intro hx
      change (M : X →L[ℂ] X) (Z x) = 0
      rw [hx, map_zero]
  simp only [frakSKer_def, hker]

/-- `ℂ`-algebra isomorphism `frakSKerSubalgebra Z ≃ₐ[ℂ] frakSKerSubalgebra (M * Z * M')` induced
by conjugation `A ↦ M'⁻¹ * A * M'`. -/
def frakSKerSubalgebraEquiv (Z : X →L[ℂ] X) (M M' : (X →L[ℂ] X)ˣ) :
    frakSKerSubalgebra Z ≃ₐ[ℂ]
      frakSKerSubalgebra ((M : X →L[ℂ] X) * Z * (M' : X →L[ℂ] X)) where
  toFun A := ⟨(↑M'⁻¹ : X →L[ℂ] X) * (A : X →L[ℂ] X) * (M' : X →L[ℂ] X), by
    rw [mem_frakSKerSubalgebra, ← frakSKer_mul_unit ((M : X →L[ℂ] X) * Z) M', frakSKer_unit_mul]
    exact ⟨A, A.2, rfl⟩⟩
  invFun B := ⟨(M' : X →L[ℂ] X) * (B : X →L[ℂ] X) * ↑M'⁻¹, by
    have hB : (B : X →L[ℂ] X) ∈ frakSKer ((M : X →L[ℂ] X) * Z * (M' : X →L[ℂ] X)) := B.2
    rw [← frakSKer_mul_unit ((M : X →L[ℂ] X) * Z) M', frakSKer_unit_mul] at hB
    obtain ⟨A, hA, hAB⟩ := hB
    have hA_eq : (M' : X →L[ℂ] X) * (B : X →L[ℂ] X) * ↑M'⁻¹ = A := by
      rw [← hAB]
      simp [mul_assoc]
    rwa [mem_frakSKerSubalgebra, hA_eq]⟩
  left_inv A := Subtype.ext (by simp [mul_assoc])
  right_inv B := Subtype.ext (by simp [mul_assoc])
  map_mul' A₁ A₂ := Subtype.ext <| by
    change (↑M'⁻¹ : X →L[ℂ] X) * ((A₁ : X →L[ℂ] X) * (A₂ : X →L[ℂ] X)) * (M' : X →L[ℂ] X) =
      ((↑M'⁻¹ : X →L[ℂ] X) * (A₁ : X →L[ℂ] X) * (M' : X →L[ℂ] X)) *
        ((↑M'⁻¹ : X →L[ℂ] X) * (A₂ : X →L[ℂ] X) * (M' : X →L[ℂ] X))
    simp [mul_assoc]
  map_add' A₁ A₂ := Subtype.ext <| by
    change (↑M'⁻¹ : X →L[ℂ] X) * ((A₁ : X →L[ℂ] X) + (A₂ : X →L[ℂ] X)) * (M' : X →L[ℂ] X) =
      (↑M'⁻¹ : X →L[ℂ] X) * (A₁ : X →L[ℂ] X) * (M' : X →L[ℂ] X) +
        (↑M'⁻¹ : X →L[ℂ] X) * (A₂ : X →L[ℂ] X) * (M' : X →L[ℂ] X)
    rw [mul_add, add_mul]
  commutes' c := Subtype.ext <| by
    change (↑M'⁻¹ : X →L[ℂ] X) * (algebraMap ℂ (X →L[ℂ] X) c) * (M' : X →L[ℂ] X) =
      algebraMap ℂ (X →L[ℂ] X) c
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, Units.inv_mul]

@[simp]
theorem coe_frakSKerSubalgebraEquiv_apply (Z : X →L[ℂ] X) (M M' : (X →L[ℂ] X)ˣ)
    (A : frakSKerSubalgebra Z) :
    (frakSKerSubalgebraEquiv Z M M' A : X →L[ℂ] X) =
      (↑M'⁻¹ : X →L[ℂ] X) * (A : X →L[ℂ] X) * (M' : X →L[ℂ] X) := rfl

@[simp]
theorem coe_frakSKerSubalgebraEquiv_symm_apply (Z : X →L[ℂ] X) (M M' : (X →L[ℂ] X)ˣ)
    (B : frakSKerSubalgebra ((M : X →L[ℂ] X) * Z * (M' : X →L[ℂ] X))) :
    ((frakSKerSubalgebraEquiv Z M M').symm B : X →L[ℂ] X) =
      (M' : X →L[ℂ] X) * (B : X →L[ℂ] X) * ↑M'⁻¹ := rfl

end KerOperations

/-! ### Finite-Dimensional Rank Invariance and Diagonal Projector Calculation -/

section FiniteDimensionalRank

private def unitOfCLE {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (e : X ≃L[ℂ] X) :
    (X →L[ℂ] X)ˣ where
  val := (e : X →L[ℂ] X)
  inv := (e.symm : X →L[ℂ] X)
  val_inv := by ext x; exact e.apply_symm_apply x
  inv_val := by ext x; exact e.symm_apply_apply x

private def kerOrthEquivRange {n : ℕ}
    (Z : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    (LinearMap.ker (Z : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)))ᗮ ≃ₗ[ℂ]
      LinearMap.range (Z : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) :=
  let K := LinearMap.ker (Z : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n))
  let R := LinearMap.range (Z : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n))
  let f : Kᗮ →ₗ[ℂ] R :=
    (Z.toLinearMap.domRestrict Kᗮ).codRestrict R fun x ↦ LinearMap.mem_range_self _ x.1
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx
    have hx0 : x.1 ∈ K ⊓ Kᗮ := ⟨congrArg Subtype.val hx, x.2⟩
    rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hx0; exact Subtype.ext hx0
  have hfin : Module.finrank ℂ Kᗮ = Module.finrank ℂ R := by
    have h1 := LinearMap.finrank_range_add_finrank_ker
      (Z : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n))
    have h2 := Submodule.finrank_add_finrank_orthogonal K
    dsimp only [K, R] at h1 h2 ⊢; omega
  LinearEquiv.ofInjectiveOfFinrankEq f hinj hfin

private lemma coe_kerOrthEquivRange_apply {n : ℕ}
    (Z : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
    (x : (LinearMap.ker (Z : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)))ᗮ) :
    (kerOrthEquivRange Z x : EuclideanSpace ℂ (Fin n)) = Z (x : EuclideanSpace ℂ (Fin n)) := by
  change ((kerOrthEquivRange Z).toLinearMap x : EuclideanSpace ℂ (Fin n)) = Z x.1
  rw [kerOrthEquivRange, LinearEquiv.coe_ofInjectiveOfFinrankEq]; rfl

/-- Two operators on `EuclideanSpace ℂ (Fin n)` with equal rank are related by left and right
invertible multiplication `Z₂ = M * Z₁ * M'`. -/
theorem exists_units_mul_eq_of_finrank_range_eq {n : ℕ}
    (Z₁ Z₂ : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
    (hrank :
      Module.finrank ℂ
          (LinearMap.range (Z₁ : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n))) =
        Module.finrank ℂ
          (LinearMap.range (Z₂ : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)))) :
    ∃ M M' : (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))ˣ,
      Z₂ = (M : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) * Z₁ *
        (M' : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) := by
  let K₁ := LinearMap.ker (Z₁ : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n))
  let K₂ := LinearMap.ker (Z₂ : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n))
  let R₁ := LinearMap.range (Z₁ : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n))
  let R₂ := LinearMap.range (Z₂ : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n))
  have hker_eq : Module.finrank ℂ K₂ = Module.finrank ℂ K₁ := by
    have h1 := LinearMap.finrank_range_add_finrank_ker
      (Z₁ : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n))
    have h2 := LinearMap.finrank_range_add_finrank_ker
      (Z₂ : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n))
    dsimp only [K₁, K₂] at h1 h2 ⊢; omega
  have horth_eq : Module.finrank ℂ R₁ᗮ = Module.finrank ℂ R₂ᗮ := by
    have h1 := Submodule.finrank_add_finrank_orthogonal R₁
    have h2 := Submodule.finrank_add_finrank_orthogonal R₂
    dsimp only [R₁, R₂] at h1 h2 hrank ⊢; omega
  let eK : K₂ ≃ₗ[ℂ] K₁ := LinearEquiv.ofFinrankEq K₂ K₁ hker_eq
  let eR : R₁ ≃ₗ[ℂ] R₂ := LinearEquiv.ofFinrankEq R₁ R₂ hrank
  let eRo : R₁ᗮ ≃ₗ[ℂ] R₂ᗮ := LinearEquiv.ofFinrankEq R₁ᗮ R₂ᗮ horth_eq
  let f₁ : K₁ᗮ ≃ₗ[ℂ] R₁ := kerOrthEquivRange Z₁
  let f₂ : K₂ᗮ ≃ₗ[ℂ] R₂ := kerOrthEquivRange Z₂
  let hK₁ := Submodule.isCompl_orthogonal K₁; let hK₂ := Submodule.isCompl_orthogonal K₂
  let hR₁ := Submodule.isCompl_orthogonal R₁; let hR₂ := Submodule.isCompl_orthogonal R₂
  let M'ₗ := (Submodule.prodEquivOfIsCompl K₂ K₂ᗮ hK₂).symm.trans
    ((eK.prodCongr (f₂.trans (eR.symm.trans f₁.symm))).trans
      (Submodule.prodEquivOfIsCompl K₁ K₁ᗮ hK₁))
  let Mₗ := (Submodule.prodEquivOfIsCompl R₁ R₁ᗮ hR₁).symm.trans
    ((eR.prodCongr eRo).trans (Submodule.prodEquivOfIsCompl R₂ R₂ᗮ hR₂))
  refine ⟨unitOfCLE Mₗ.toContinuousLinearEquiv, unitOfCLE M'ₗ.toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun x ↦ ?_⟩
  obtain ⟨u, hu, v, hv, rfl⟩ :=
    Submodule.mem_sup.mp (hK₂.sup_eq_top.symm ▸ Submodule.mem_top (x := x))
  change Z₂ (u + v) = Mₗ (Z₁ (M'ₗ (u + v))); rw [map_add, map_add, map_add, map_add]
  have hu_eq : Z₂ u = Mₗ (Z₁ (M'ₗ u)) := by
    have hM'u : M'ₗ u = (eK ⟨u, hu⟩ : EuclideanSpace ℂ (Fin n)) := by
      change (Submodule.prodEquivOfIsCompl K₁ K₁ᗮ hK₁)
        ((eK.prodCongr (f₂.trans (eR.symm.trans f₁.symm)))
          ((Submodule.prodEquivOfIsCompl K₂ K₂ᗮ hK₂).symm u)) = _
      rw [Submodule.prodEquivOfIsCompl_symm_apply_left K₂ K₂ᗮ hK₂ ⟨u, hu⟩]
      simp [Submodule.coe_prodEquivOfIsCompl']
    rw [show Z₂ u = 0 from hu, show Z₁ (M'ₗ u) = 0 from hM'u ▸ (eK ⟨u, hu⟩).2, map_zero]
  have hv_eq : Z₂ v = Mₗ (Z₁ (M'ₗ v)) := by
    let w₁ : K₁ᗮ := f₁.symm (eR.symm (f₂ ⟨v, hv⟩))
    have hM'v : M'ₗ v = (w₁ : EuclideanSpace ℂ (Fin n)) := by
      change (Submodule.prodEquivOfIsCompl K₁ K₁ᗮ hK₁)
        ((eK.prodCongr (f₂.trans (eR.symm.trans f₁.symm)))
          ((Submodule.prodEquivOfIsCompl K₂ K₂ᗮ hK₂).symm v)) = _
      rw [Submodule.prodEquivOfIsCompl_symm_apply_right K₂ K₂ᗮ hK₂ ⟨v, hv⟩]
      simp [w₁, Submodule.coe_prodEquivOfIsCompl']
    have hZ₁v : Z₁ (w₁ : EuclideanSpace ℂ (Fin n)) =
        (eR.symm (f₂ ⟨v, hv⟩) : EuclideanSpace ℂ (Fin n)) := by
      rw [← coe_kerOrthEquivRange_apply Z₁ w₁]
      change (f₁ (f₁.symm (eR.symm (f₂ ⟨v, hv⟩))) : EuclideanSpace ℂ (Fin n)) = _
      rw [LinearEquiv.apply_symm_apply]
    have hM_app : Mₗ (eR.symm (f₂ ⟨v, hv⟩) : EuclideanSpace ℂ (Fin n)) =
        (f₂ ⟨v, hv⟩ : EuclideanSpace ℂ (Fin n)) := by
      change (Submodule.prodEquivOfIsCompl R₂ R₂ᗮ hR₂)
        ((eR.prodCongr eRo)
          ((Submodule.prodEquivOfIsCompl R₁ R₁ᗮ hR₁).symm (eR.symm (f₂ ⟨v, hv⟩)))) = _
      rw [Submodule.prodEquivOfIsCompl_symm_apply_left R₁ R₁ᗮ hR₁ (eR.symm (f₂ ⟨v, hv⟩))]
      simp [Submodule.coe_prodEquivOfIsCompl']
    rw [hM'v, hZ₁v, hM_app, coe_kerOrthEquivRange_apply Z₂ ⟨v, hv⟩]
  rw [hu_eq, hv_eq]

/-- Operators on `EuclideanSpace ℂ (Fin n)` of equal rank have isomorphic `ℂ`-subalgebras
`frakSKerSubalgebra`. -/
def frakSKerSubalgebraEquivOfFinrankRangeEq {n : ℕ}
    (Z₁ Z₂ : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
    (hrank :
      Module.finrank ℂ
          (LinearMap.range (Z₁ : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n))) =
        Module.finrank ℂ
          (LinearMap.range (Z₂ : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)))) :
    frakSKerSubalgebra Z₁ ≃ₐ[ℂ] frakSKerSubalgebra Z₂ := by
  choose M M' hMM' using exists_units_mul_eq_of_finrank_range_eq Z₁ Z₂ hrank
  exact hMM' ▸ frakSKerSubalgebraEquiv Z₁ M M'

/-- On `EuclideanSpace ℂ (Fin n)`, the dimension of `frakSKerSubalgebra Z` depends only on the
rank of `Z`. -/
theorem finrank_frakSKerSubalgebra_eq_of_finrank_range_eq {n : ℕ}
    (Z₁ Z₂ : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
    (hrank :
      Module.finrank ℂ
          (LinearMap.range (Z₁ : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n))) =
        Module.finrank ℂ
          (LinearMap.range (Z₂ : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)))) :
    Module.finrank ℂ (frakSKerSubalgebra Z₁) = Module.finrank ℂ (frakSKerSubalgebra Z₂) :=
  (frakSKerSubalgebraEquivOfFinrankRangeEq Z₁ Z₂ hrank).toLinearEquiv.finrank_eq

/-- Diagonal `n × n` matrix `D_{n,m}` with `1` in its first `m` diagonal entries and `0`
elsewhere. -/
def diagProjMatrix (n m : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun i : Fin n ↦ if (i : ℕ) < m then 1 else 0

theorem diagProjMatrix_def (n m : ℕ) :
    diagProjMatrix n m = Matrix.diagonal fun i : Fin n ↦ if (i : ℕ) < m then 1 else 0 := rfl

@[simp]
theorem diagProjMatrix_apply_same (n m : ℕ) (i : Fin n) :
    diagProjMatrix n m i i = if (i : ℕ) < m then 1 else 0 := by simp [diagProjMatrix]

@[simp]
theorem diagProjMatrix_apply_ne (n m : ℕ) {i j : Fin n} (h : i ≠ j) :
    diagProjMatrix n m i j = 0 := Matrix.diagonal_apply_ne _ h

/-- Continuous linear operator on `EuclideanSpace ℂ (Fin n)` associated to `diagProjMatrix n m`. -/
def diagProjOp (n m : ℕ) : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) (diagProjMatrix n m)

theorem diagProjOp_def (n m : ℕ) :
    diagProjOp n m = (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) (diagProjMatrix n m) := rfl

@[simp]
theorem diagProjOp_apply_coordinate (n m : ℕ) (v : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    diagProjOp n m v i = if (i : ℕ) < m then v i else 0 := by
  rw [diagProjOp_def, Matrix.toEuclideanCLM_apply_apply, Finset.sum_eq_single i]
  · simp [diagProjMatrix]
  · intro j _ hji; rw [diagProjMatrix_apply_ne n m hji.symm, zero_mul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Coordinate characterization of `ker (diagProjOp n m)`: the first `m` coordinates vanish. -/
theorem mem_ker_diagProjOp_iff (n m : ℕ) (v : EuclideanSpace ℂ (Fin n)) :
    v ∈ LinearMap.ker (diagProjOp n m : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) ↔
      ∀ i : Fin n, (i : ℕ) < m → v i = 0 := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  constructor
  · intro hv i hi
    have hcoord : diagProjOp n m v i = 0 := by rw [hv]; rfl
    rwa [diagProjOp_apply_coordinate, ite_eq_left_iff.mpr fun h ↦ absurd hi h] at hcoord
  · intro hv; ext i; rw [diagProjOp_apply_coordinate]
    split_ifs with hi
    · exact hv i hi
    · rfl

/-- When `m ≤ n`, the rank of `diagProjOp n m` equals `m`. -/
theorem finrank_range_diagProjOp {n m : ℕ} (hm : m ≤ n) :
    Module.finrank ℂ
        (LinearMap.range
          (diagProjOp n m : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n))) = m := by
  let K := LinearMap.ker (diagProjOp n m : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n))
  let eK : K ≃ₗ[ℂ] (Fin (n - m) → ℂ) :=
    { toFun := fun v j ↦ v.1 ⟨m + j.1, by have := j.2; omega⟩
      invFun := fun f ↦ ⟨WithLp.toLp 2 (fun i : Fin n ↦
        if hi : m ≤ (i : ℕ) then f ⟨(i : ℕ) - m, by omega⟩ else 0), by
        rw [mem_ker_diagProjOp_iff]; intro i hi; dsimp only [WithLp.ofLp_toLp]
        split_ifs with hge
        · omega
        · rfl⟩
      left_inv := fun v ↦ by
        apply Subtype.ext; ext i; dsimp only [WithLp.ofLp_toLp]
        split_ifs with hge
        · have hidx : (⟨m + ((i : ℕ) - m), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
          rw [hidx]
        · exact ((mem_ker_diagProjOp_iff n m v.1).mp v.2 i (not_le.mp hge)).symm
      right_inv := fun f ↦ by
        ext j; dsimp only [WithLp.ofLp_toLp]
        split_ifs with hge
        · congr 1; exact Fin.ext (by dsimp; omega)
        · omega
      map_add' := fun _ _ ↦ by ext j; rfl
      map_smul' := fun _ _ ↦ by ext j; rfl }
  have hker : Module.finrank ℂ K = n - m := by rw [eK.finrank_eq, Module.finrank_fin_fun]
  have hsum := LinearMap.finrank_range_add_finrank_ker
    (diagProjOp n m : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n))
  dsimp only [K] at hker; rw [hker, finrank_euclideanSpace_fin] at hsum; omega

private lemma toEuclideanLin_symm_eq_toEuclideanCLM_symm {n : ℕ}
    (A : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    Matrix.toEuclideanLin.symm A.toLinearMap =
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm A := by
  apply Matrix.toEuclideanLin.injective
  rw [LinearEquiv.apply_symm_apply, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]; simp

/-- Block-entry characterization of `frakSKer (diagProjOp n m)`: an operator preserves
`ker (diagProjOp n m)` if and only if its top-right `m × (n - m)` matrix block vanishes. -/
theorem mem_frakSKer_diagProjOp_iff (n m : ℕ)
    (A : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    A ∈ frakSKer (diagProjOp n m) ↔
      ∀ i j : Fin n, (i : ℕ) < m → m ≤ (j : ℕ) →
        Matrix.toEuclideanLin.symm A.toLinearMap i j = 0 := by
  let clmEquiv := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
  let M : Matrix (Fin n) (Fin n) ℂ := clmEquiv.symm A
  have hM_eq : Matrix.toEuclideanLin.symm A.toLinearMap = M :=
    toEuclideanLin_symm_eq_toEuclideanCLM_symm A
  have hA_eq : A = clmEquiv M := (clmEquiv.apply_symm_apply A).symm
  rw [hM_eq, mem_frakSKer_iff]
  constructor
  · intro hA i j hi hj
    let v : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single j (1 : ℂ)
    have hv : v ∈ LinearMap.ker
        (diagProjOp n m : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) := by
      rw [mem_ker_diagProjOp_iff]; intro k hk
      have hkj : k ≠ j := fun h ↦ by subst h; omega
      simp [v, EuclideanSpace.single, hkj]
    have hAv := (mem_ker_diagProjOp_iff n m (A v)).mp (hA hv) i hi
    rw [hA_eq, Matrix.toEuclideanCLM_apply_apply, Finset.sum_eq_single j] at hAv
    · simpa [v, EuclideanSpace.single] using hAv
    · intro k _ hkj; simp [v, EuclideanSpace.single, hkj]
    · intro hj'; exact absurd (Finset.mem_univ j) hj'
  · intro hblock v hv
    have hv' := (mem_ker_diagProjOp_iff n m v).mp hv
    refine (mem_ker_diagProjOp_iff n m (A v)).mpr fun i hi ↦ ?_
    rw [hA_eq, Matrix.toEuclideanCLM_apply_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : (k : ℕ) < m
    · rw [hv' k hk, mul_zero]
    · rw [hblock i k hi (not_lt.mp hk), zero_mul]

/-- Dimension of `frakSKerSubalgebra (diagProjOp n m)` for `m ≤ n`. -/
theorem finrank_frakSKerSubalgebra_diagProjOp {n m : ℕ} (hm : m ≤ n) :
    Module.finrank ℂ (frakSKerSubalgebra (diagProjOp n m)) = n ^ 2 - m * n + m ^ 2 := by
  classical
  let P : Fin n × Fin n → Prop := fun p ↦ (p.1 : ℕ) < m ∧ m ≤ (p.2 : ℕ)
  let S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) :=
    { carrier := {M | ∀ i j : Fin n, (i : ℕ) < m → m ≤ (j : ℕ) → M i j = 0}
      zero_mem' := fun _ _ _ _ ↦ rfl
      add_mem' := fun {M₁ M₂} h₁ h₂ i j hi hj ↦ by simp [h₁ i j hi hj, h₂ i j hi hj]
      smul_mem' := fun c {M₁} h₁ i j hi hj ↦ by simp [h₁ i j hi hj] }
  let φ : (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) ≃ₗ[ℂ]
      Matrix (Fin n) (Fin n) ℂ :=
    LinearMap.toContinuousLinearMap.symm.trans Matrix.toEuclideanLin.symm
  have hmap : (frakSKerSubalgebra (diagProjOp n m)).toSubmodule.map φ.toLinearMap = S := by
    ext M
    simp only [Submodule.mem_map, Subalgebra.mem_toSubmodule, mem_frakSKerSubalgebra,
      LinearEquiv.coe_coe, S, Submodule.mem_mk]
    refine ⟨fun ⟨A, hA, hAM⟩ i j hi hj ↦ hAM ▸ (mem_frakSKer_diagProjOp_iff n m A).mp hA i j hi hj,
      fun hM ↦ ⟨φ.symm M, (mem_frakSKer_diagProjOp_iff n m _).mpr fun i j hi hj ↦ ?_,
        φ.apply_symm_apply M⟩⟩
    change φ (φ.symm M) i j = 0
    rw [φ.apply_symm_apply]; exact hM i j hi hj
  have hfin_S : Module.finrank ℂ (frakSKerSubalgebra (diagProjOp n m)) = Module.finrank ℂ S := by
    change Module.finrank ℂ (frakSKerSubalgebra (diagProjOp n m)).toSubmodule = Module.finrank ℂ S
    rw [← hmap]
    exact (Submodule.equivMapOfInjective φ.toLinearMap φ.injective _).finrank_eq
  let eS : S ≃ₗ[ℂ] ({p : Fin n × Fin n // ¬ P p} → ℂ) :=
    { toFun := fun M p ↦ M.1 p.1.1 p.1.2
      invFun := fun f ↦
        ⟨Matrix.of fun i j ↦ if h : ¬ P (i, j) then f ⟨(i, j), h⟩ else 0,
          fun i j hi hj ↦ by have hP : P (i, j) := ⟨hi, hj⟩; simp [hP]⟩
      left_inv := fun M ↦ by
        apply Subtype.ext; ext i j
        change (if h : ¬ P (i, j) then M.1 i j else 0) = M.1 i j
        by_cases h : ¬ P (i, j)
        · simp [h]
        · push Not at h; simp [h, M.2 i j h.1 h.2]
      right_inv := fun f ↦ by
        ext ⟨⟨i, j⟩, hp⟩
        change (if h : ¬ P (i, j) then f ⟨(i, j), h⟩ else 0) = f ⟨(i, j), hp⟩; simp [hp]
      map_add' := fun _ _ ↦ by ext p; rfl
      map_smul' := fun _ _ ↦ by ext p; rfl }
  have hcardP : Fintype.card {p : Fin n × Fin n // P p} = m * (n - m) := by
    let eqv : {p : Fin n × Fin n // P p} ≃ Fin m × Fin (n - m) :=
      { toFun := fun p ↦
          (⟨p.1.1.1, p.2.1⟩, ⟨p.1.2.1 - m, by have := p.1.2.2; have := p.2.2; omega⟩)
        invFun := fun q ↦
          ⟨(⟨q.1.1, q.1.2.trans_le hm⟩, ⟨m + q.2.1, by have := q.2.2; omega⟩),
            ⟨q.1.2, Nat.le_add_right m q.2.1⟩⟩
        left_inv := fun p ↦ Subtype.ext (Prod.ext (Fin.ext rfl)
          (Fin.ext (by dsimp; have := p.2.2; omega)))
        right_inv := fun q ↦ Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp; omega)) }
    rw [Fintype.card_congr eqv, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hcard : Fintype.card {p : Fin n × Fin n // ¬ P p} = n ^ 2 - m * n + m ^ 2 := by
    have hcompl := Fintype.card_subtype_compl P
    have htot : Fintype.card (Fin n × Fin n) = n * n := by simp
    rw [htot, hcardP] at hcompl
    have hle : m * (n - m) ≤ n * n := Nat.mul_le_mul hm (Nat.sub_le n m)
    have hmn : m * n ≤ n ^ 2 := by nlinarith
    exact hcompl.trans (by zify [hle, hm, hmn]; ring)
  rw [hfin_S, eS.finrank_eq, Module.finrank_pi, hcard]

/-- For any operator `Z` on `EuclideanSpace ℂ (Fin n)` of rank `m`, the dimension of
`frakSKerSubalgebra Z` equals `n^2 - m * n + m^2`. -/
theorem finrank_frakSKerSubalgebra {n : ℕ}
    (Z : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    let m := Module.finrank ℂ
      (LinearMap.range (Z : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)))
    Module.finrank ℂ (frakSKerSubalgebra Z) = n ^ 2 - m * n + m ^ 2 := by
  intro m
  have hm : m ≤ n := by
    simpa [m, finrank_euclideanSpace_fin] using Submodule.finrank_le
      (LinearMap.range (Z : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)))
  rw [finrank_frakSKerSubalgebra_eq_of_finrank_range_eq Z (diagProjOp n m)
    (finrank_range_diagProjOp hm).symm]
  exact finrank_frakSKerSubalgebra_diagProjOp hm

/-- Block-sum form `m^2 + m * (n - m) + (n - m)^2` of the dimension of `frakSKerSubalgebra Z` on
`EuclideanSpace ℂ (Fin n)`. -/
theorem finrank_frakSKerSubalgebra_eq_block_sum {n : ℕ}
    (Z : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    let m := Module.finrank ℂ
      (LinearMap.range (Z : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)))
    Module.finrank ℂ (frakSKerSubalgebra Z) = m ^ 2 + m * (n - m) + (n - m) ^ 2 := by
  intro m
  have hm : m ≤ n := by
    simpa [m, finrank_euclideanSpace_fin] using Submodule.finrank_le
      (LinearMap.range (Z : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)))
  have hmn : m * n ≤ n ^ 2 := by nlinarith
  rw [finrank_frakSKerSubalgebra Z]
  change n ^ 2 - m * n + m ^ 2 = m ^ 2 + m * (n - m) + (n - m) ^ 2
  zify [hm, hmn]; ring

end FiniteDimensionalRank

end

end Papers.arxiv_2410_19161
