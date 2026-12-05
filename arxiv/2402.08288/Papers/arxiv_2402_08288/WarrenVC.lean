module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Abdalla, Shahar Mendelson,
   "Covariance estimation with direction dependence accuracy", arXiv:2402.08288,
   https://arxiv.org/abs/2402.08288, DOI: https://doi.org/10.1007/s00440-025-01376-7. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2402.08288/README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.Shattering
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import PaperLib.AlgebraicGeometry.ParahoricFlag.FiniteBezout
import PaperLib.AlgebraicGeometry.ParahoricFlag.JacobianSmooth
import PaperLib.Geometry.RealAlgebraic.SignPatterns
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Components
import TauCeti.RingTheory.Localization.Away.Quotient
import TauCeti.RingTheory.Smooth.Jacobian
import TauCeti.RingTheory.Smooth.KrullDimension
import TauCeti.Topology.Algebra.MvPolynomial.ZeroLocus
import TauCeti.Topology.ConnectedComponents

/-!
# Sharp Warren Sign-Pattern Bound and Lemma 4.7 (VC Dimension of Polynomial Threshold Classes)

Formalization of Lemma 4.7 (`main.tex:988-994`) of Pedro Abdalla and Shahar Mendelson,
*Covariance estimation with direction dependence accuracy* (`arXiv:2402.08288`):

* **Milnor–Thom real algebraic component bound**: for any family
  `q : Fin j → MvPolynomial (Fin n) ℝ` of degree at most `d ≥ 1`, the zero locus
  `TauCeti.affineZeroLocus q` has at most `(2 * d) ^ n` connected components, proved via a
  penalized quadratic perturbation `t ∑ q_r^2 + ∑ x_i^2 - ⟨b, x⟩` with general-position gradient
  and the affine Bézout bound on its regular critical points.
* **Sharp Warren sign-pattern bound**: for `1 ≤ d`, `1 ≤ n ≤ m`, and a family
  `P : Fin m → MvPolynomial (Fin n) ℝ` of degree at most `d`,
  `(Nat.card (MvPolynomial.strictSignPatterns P) : ℝ) ≤ (2 * e * d * m / n) ^ n`.
* **Lemma 4.7 (`warren_vc_dim_polynomials`, `warren_vc_dim_quadratic`)**: any parameterized family
  of real polynomial threshold sets of total degree at most `ℓ ≥ 1` in `k ≥ 1` variables has VC
  dimension at most `⌊2 * k * log_2 (4 * e * ℓ)⌋₊` (and at most `9 * k` for `ℓ = 2`).
-/

@[expose] public section

open PaperLib
open Set Filter Topology Real MvPolynomial ProbabilityTheory
open scoped BigOperators

namespace Papers.arxiv_2402_08288

/-! ### 1. Affine Bézout Bound for Regular Square Polynomial Systems -/

section RegularZeroBound

/-- Over a field `K`, if an `M × M` matrix `A` has nonzero determinant, then for every `s ≤ M`,
its first `s` rows admit an invertible `s × s` minor. -/
private lemma exists_submatrix_det_ne_zero_of_det_ne_zero {K : Type*} [Field K] {M s : ℕ}
    (hs : s ≤ M) (A : Matrix (Fin M) (Fin M) K) (hdet : A.det ≠ 0) :
    ∃ col : Fin s ↪ Fin M,
      (Matrix.of fun (i j : Fin s) ↦ A ⟨j.1, by omega⟩ (col i)).det ≠ 0 := by
  classical
  have hrow_li : LinearIndependent K (fun r : Fin M ↦ A r) :=
    Matrix.linearIndependent_rows_of_det_ne_zero hdet
  let emb : Fin s ↪ Fin M := ⟨fun j ↦ ⟨j.1, by omega⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
  let B : Matrix (Fin s) (Fin M) K := Matrix.of fun j c ↦ A (emb j) c
  have hB_row_li : LinearIndependent K (fun j : Fin s ↦ B j) := hrow_li.comp emb emb.injective
  have hB_surj : Function.Surjective B.mulVecLin := by
    rw [← LinearMap.range_eq_top]
    have hrank : B.rank = s := by
      have hli_rank := B.rank_eq_finrank_span_row
      have hrow_eq : B.row = fun j : Fin s ↦ B j := rfl
      rw [hli_rank, hrow_eq, finrank_span_eq_card hB_row_li, Fintype.card_fin]
    have hfin : Module.finrank K (LinearMap.range B.mulVecLin) =
        Module.finrank K (Fin s → K) := by
      rw [Module.finrank_fin_fun]
      exact hrank
    exact Submodule.eq_top_of_finrank_eq hfin
  have hspan_cols : Submodule.span K (Set.range (fun c : Fin M ↦ B.col c)) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨v, hv⟩ := hB_surj y
    rw [← hv]
    have hmul : B.mulVecLin v = ∑ c : Fin M, v c • B.col c := by
      ext j
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [hmul]
    exact Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)
  obtain ⟨I, hI_sub, hI_span, hI_li⟩ :=
    exists_linearIndependent K (Set.range (fun c : Fin M ↦ B.col c))
  have hI_top : Submodule.span K I = ⊤ := hI_span.trans hspan_cols
  let b : Module.Basis I K (Fin s → K) :=
    Module.Basis.mk hI_li (by rw [Subtype.range_coe, hI_top])
  have _ : Finite I := Module.Finite.finite_basis b
  have hI_card : Nat.card I = s := by
    have := Module.finrank_eq_nat_card_basis b
    rw [Module.finrank_fin_fun] at this
    exact this.symm
  let eI : Fin s ≃ I := (Finite.equivFinOfCardEq hI_card).symm
  have hpick : ∀ i : Fin s, ∃ c : Fin M, B.col c = (eI i).1 := fun i ↦ hI_sub (eI i).2
  choose f hf using hpick
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ hEq
    apply eI.injective
    apply Subtype.ext
    rw [← hf i₁, ← hf i₂, hEq]
  let col : Fin s ↪ Fin M := ⟨f, hf_inj⟩
  refine ⟨col, ?_⟩
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · simp
  have _ : Nonempty (Fin s) := ⟨⟨0, hs_pos⟩⟩
  have hli_cols : LinearIndependent K
      (Matrix.of fun (i j : Fin s) ↦ B j (col i)).row := by
    have hfun : (Matrix.of fun (i j : Fin s) ↦ B j (col i)).row =
        (fun i : Fin s ↦ (eI i).1) := by
      funext i j
      exact congrFun (hf i) j
    rw [hfun]
    exact hI_li.comp eI eI.injective
  exact (Matrix.isUnit_iff_isUnit_det _ |>.mp
    (Matrix.linearIndependent_row_iff_isUnit.mp hli_cols)).ne_zero

/-- If `G : Fin M → MvPolynomial (Fin M) ℝ` has Jacobian determinant `u`, then for every
`s : Fin (M + 1)` the quotient of `Localization.Away u` by the first `s` equations has Krull
dimension at most `M - s`. -/
private lemma ringKrullDim_localizationAway_quotient_le_of_jacobianDet {M : ℕ}
    (G : Fin M → MvPolynomial (Fin M) ℝ) :
    let u : MvPolynomial (Fin M) ℝ := (Matrix.of fun (i j : Fin M) ↦ pderiv j (G i)).det
    ∀ s : Fin (M + 1),
      ringKrullDim (Localization.Away u ⧸ Ideal.span (Set.range fun i : Fin s.1 ↦
        algebraMap (MvPolynomial (Fin M) ℝ) (Localization.Away u) (G ⟨i.1, by omega⟩))) ≤
        ((M - s.1 : ℕ) : WithBot ℕ∞) := by
  classical
  intro u s
  let R := MvPolynomial (Fin M) ℝ
  let L := Localization.Away u
  let gs : Fin s.1 → R := fun i ↦ G ⟨i.1, by omega⟩
  let I : Ideal R := Ideal.span (Set.range gs)
  let S := R ⧸ I
  let IL : Ideal L := I.map (algebraMap R L)
  have hIL_eq : Ideal.span (Set.range fun i : Fin s.1 ↦ algebraMap R L (gs i)) = IL := by
    change Ideal.span (Set.range (algebraMap R L ∘ gs)) = (Ideal.span (Set.range gs)).map _
    rw [Ideal.map_span, Set.range_comp]
  rw [hIL_eq]
  rw [ringKrullDim_le_iff_height_le]
  intro P hP
  let uS : S := Ideal.Quotient.mk I u
  let _ : Algebra S (L ⧸ IL) := Ideal.Quotient.algebraQuotientOfLEComap (Ideal.le_comap_map)
  have _ : IsLocalization.Away uS (L ⧸ IL) := IsLocalization.Away.quotient u I
  let P₀ : Ideal S := P.under S
  have hP₀_prime : P₀.IsPrime := Ideal.IsPrime.comap _
  have huS_notMem : uS ∉ P₀ := by
    intro hmem
    have hunit : IsUnit (algebraMap S (L ⧸ IL) uS) :=
      IsLocalization.Away.algebraMap_isUnit uS
    exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P hmem hunit)
  let q : Ideal R := P₀.comap (Ideal.Quotient.mk I)
  have _ : q.IsPrime := Ideal.IsPrime.comap _
  have hu_notMem : u ∉ q := huS_notMem
  let κ := FractionRing (R ⧸ q)
  let φ : R →+* κ := (algebraMap (R ⧸ q) κ).comp (Ideal.Quotient.mk q)
  have hφ_ker : ∀ r : R, φ r = 0 ↔ r ∈ q := fun r ↦ by
    simp only [φ, RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective (R ⧸ q) κ),
      Ideal.Quotient.eq_zero_iff_mem]
  let A : Matrix (Fin M) (Fin M) κ := Matrix.of fun i j ↦ φ (pderiv j (G i))
  have hA_det : A.det ≠ 0 := by
    have hmap : A.det = φ u := by
      change (Matrix.of fun i j ↦ φ (pderiv j (G i))).det =
        φ (Matrix.of fun i j ↦ pderiv j (G i)).det
      rw [RingHom.map_det]
      rfl
    rw [hmap]
    exact mt (hφ_ker u).mp hu_notMem
  obtain ⟨col, hcol_det⟩ :=
    exists_submatrix_det_ne_zero_of_det_ne_zero (Nat.lt_succ_iff.mp s.2) A hA_det
  have hminor_notMem : AlgebraicGeometry.Parahoric.jacobianMinor gs col ∉ q := by
    have hmap : φ (AlgebraicGeometry.Parahoric.jacobianMinor gs col) =
        (Matrix.of fun (i j : Fin s.1) ↦ A ⟨j.1, by omega⟩ (col i)).det := by
      rw [AlgebraicGeometry.Parahoric.jacobianMinor_def, RingHom.map_det]
      rfl
    intro hmem
    exact hcol_det (hmap.symm.trans ((hφ_ker _).mpr hmem))
  let pres := Algebra.PreSubmersivePresentation.naive (R := ℝ) (v := gs) col col.injective
  have hjac_eq : pres.jacobian =
      Ideal.Quotient.mk I (AlgebraicGeometry.Parahoric.jacobianMinor gs col) := by
    rw [pres.jacobian_eq_jacobiMatrix_det]
    have hmat : pres.jacobiMatrix = Matrix.of fun i j ↦ pderiv (col i) (gs j) :=
      Matrix.ext fun i j ↦
        Algebra.PreSubmersivePresentation.jacobiMatrix_naive
          (R := ℝ) (v := gs) col col.injective _ _ i j
    rw [hmat, ← AlgebraicGeometry.Parahoric.jacobianMinor_def]
    change algebraMap pres.Ring S (AlgebraicGeometry.Parahoric.jacobianMinor gs col) =
      Ideal.Quotient.mk I (AlgebraicGeometry.Parahoric.jacobianMinor gs col)
    rw [pres.algebraMap_eq]
    have haeval : aeval pres.val = Ideal.Quotient.mkₐ ℝ I := by
      ext j
      simp only [aeval_X, Ideal.Quotient.mkₐ_eq_mk]
      rfl
    exact AlgHom.congr_fun haeval (AlgebraicGeometry.Parahoric.jacobianMinor gs col)
  have hjac_notMem : pres.jacobian ∉ P₀ := by
    rw [hjac_eq]
    exact hminor_notMem
  have hdim_pres : pres.dimension = M - s.1 := by
    simp [Algebra.Presentation.dimension]
  have hstd : Algebra.IsStandardSmoothOfRelativeDimension (M - s.1) ℝ
      (Localization.Away pres.jacobian) := by
    rw [← hdim_pres]
    exact pres.isStandardSmoothOfRelativeDimension_localizationAway
      (Localization.Away pres.jacobian)
  have hdisj : Disjoint (Submonoid.powers pres.jacobian : Set S) (P₀ : Set S) := by
    rwa [Ideal.disjoint_powers_iff_notMem_of_isPrime]
  let P₁ : Ideal (Localization.Away pres.jacobian) :=
    P₀.map (algebraMap S (Localization.Away pres.jacobian))
  have hP₁_prime : P₁.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint _ _ P₀ hP₀_prime hdisj
  have _ : Nontrivial (Localization.Away pres.jacobian) := ⟨⟨0, 1, fun h01 ↦
    hP₁_prime.ne_top (Ideal.eq_top_of_isUnit_mem P₁ (h01 ▸ P₁.zero_mem) isUnit_one)⟩⟩
  have hht1 : P.height = P₀.height := (IsLocalization.height_under (Submonoid.powers uS) P).symm
  have hht2 : P₁.height = P₀.height :=
    IsLocalization.height_map_of_disjoint (Submonoid.powers pres.jacobian) P₀ hdisj
  have hht3 : (P₁.height : WithBot ℕ∞) ≤ ringKrullDim (Localization.Away pres.jacobian) :=
    Ideal.height_le_ringKrullDim_of_ne_top hP₁_prime.ne_top
  have hdim_smooth :
      ringKrullDim (Localization.Away pres.jacobian) = ((M - s.1 : ℕ) : WithBot ℕ∞) :=
    TauCeti.ringKrullDim_eq_of_isStandardSmoothOfRelativeDimension ℝ (M - s.1)
  have hht_le : (P.height : WithBot ℕ∞) ≤ ((M - s.1 : ℕ) : WithBot ℕ∞) := by
    rw [hht1, ← hht2]
    exact hht3.trans_eq hdim_smooth
  exact_mod_cast hht_le

/-- A square real polynomial system `G : Fin n → MvPolynomial (Fin n) ℝ` of degree at most `D`
whose Jacobian is surjective at every real zero has at most `D ^ n` real zeros. -/
private lemma card_affineZeroLocus_le_pow {n D : ℕ}
    (G : Fin n → MvPolynomial (Fin n) ℝ) (hdeg : ∀ i, (G i).totalDegree ≤ D)
    (hreg : ∀ y ∈ TauCeti.affineZeroLocus G,
      Function.Surjective (TauCeti.jacobiMatrixAt G y).mulVec) :
    Finite (TauCeti.affineZeroLocus G) ∧
      Nat.card (TauCeti.affineZeroLocus G) ≤ D ^ n := by
  classical
  let u : MvPolynomial (Fin n) ℝ := (Matrix.of fun k l ↦ pderiv l (G k)).det
  let R := MvPolynomial (Fin n) ℝ
  let L := Localization.Away u
  let IL : Ideal L := Ideal.span (Set.range fun k : Fin n ↦ algebraMap R L (G k))
  let A := L ⧸ IL
  have hdim_all := ringKrullDim_localizationAway_quotient_le_of_jacobianDet G
  have hbezout : Nat.card (minimalPrimes A) ≤ ∏ _ : Fin n, D :=
    AlgebraicGeometry.Parahoric.card_minimalPrimes_le_bezout (M := n) (t := n) le_rfl u G
      (fun _ ↦ D) hdeg hdim_all
  rw [Finset.prod_const, Finset.card_fin] at hbezout
  have hdimA : ringKrullDim A ≤ (0 : WithBot ℕ∞) := by
    have hlast := hdim_all (Fin.last n)
    simp only [Fin.val_last, Nat.sub_self, Nat.cast_zero] at hlast
    exact hlast
  have hu_ne : ∀ y : TauCeti.affineZeroLocus G, eval y.1 u ≠ 0 := fun y ↦ by
    have hdet_eq : eval y.1 u = (TauCeti.jacobiMatrixAt G y.1).det := by
      change eval y.1 (Matrix.of fun k l ↦ pderiv l (G k)).det = _
      rw [RingHom.map_det]
      congr 1
      ext k l
      simp [TauCeti.jacobiMatrixAt_apply]
    rw [hdet_eq]
    have hsurj : Function.Surjective (TauCeti.jacobiMatrixAt G y.1).mulVecLin := hreg y.1 y.2
    have hinj : Function.Injective (TauCeti.jacobiMatrixAt G y.1).mulVec :=
      LinearMap.injective_iff_surjective.mpr hsurj
    exact (Matrix.isUnit_iff_isUnit_det _ |>.mp
      (Matrix.mulVec_injective_iff_isUnit.mp hinj)).ne_zero
  let evL : TauCeti.affineZeroLocus G → (L →+* ℝ) := fun y ↦
    IsLocalization.Away.lift u (g := eval y.1) (isUnit_iff_ne_zero.mpr (hu_ne y))
  let evA : TauCeti.affineZeroLocus G → (A →+* ℝ) := fun y ↦
    Ideal.Quotient.lift IL (evL y) fun z hz ↦ by
      have hker : IL ≤ RingHom.ker (evL y) := by
        rw [Ideal.span_le]
        rintro _ ⟨k, rfl⟩
        change evL y (algebraMap R L (G k)) = 0
        rw [IsLocalization.Away.lift_eq]
        exact (TauCeti.mem_affineZeroLocus.mp y.2) k
      exact hker hz
  let φ : TauCeti.affineZeroLocus G → minimalPrimes A := fun y ↦
    ⟨RingHom.ker (evA y), by
      have hsurj : Function.Surjective (evA y) := fun r ↦
        ⟨Ideal.Quotient.mk IL (algebraMap R L (C r)), by
          change evL y (algebraMap R L (C r)) = r
          rw [IsLocalization.Away.lift_eq, eval_C]⟩
      have hmax : (RingHom.ker (evA y)).IsMaximal :=
        RingHom.ker_isMaximal_of_surjective (evA y) hsurj
      refine ⟨⟨hmax.isPrime, bot_le⟩, fun Q hQ hle ↦ ?_⟩
      have hht0 : (RingHom.ker (evA y)).height = 0 := by
        have hle0 : ((RingHom.ker (evA y)).height : WithBot ℕ∞) ≤ 0 :=
          (Ideal.height_le_ringKrullDim_of_ne_top hmax.ne_top).trans hdimA
        have hle0' : (RingHom.ker (evA y)).height ≤ 0 := by exact_mod_cast hle0
        exact le_antisymm hle0' bot_le
      by_contra hnotle
      have hlt : Q < RingHom.ker (evA y) := lt_of_le_of_ne hle fun hEq ↦ hnotle hEq.ge
      have _ : Q.IsPrime := hQ.1
      have _ : (RingHom.ker (evA y)).IsPrime := hmax.isPrime
      have h1 : Q.height < (RingHom.ker (evA y)).height :=
        Ideal.height_strict_mono_of_isPrime hlt
      rw [hht0] at h1
      exact not_lt_bot h1⟩
  have hφ_inj : Function.Injective φ := by
    intro y₁ y₂ hEq
    have hker_eq : RingHom.ker (evA y₁) = RingHom.ker (evA y₂) := congrArg Subtype.val hEq
    apply Subtype.ext
    funext r
    let p : R := X r - C (y₁.1 r)
    have hmem1 : Ideal.Quotient.mk IL (algebraMap R L p) ∈ RingHom.ker (evA y₁) := by
      change evL y₁ (algebraMap R L p) = 0
      rw [IsLocalization.Away.lift_eq]
      simp [p]
    have hmem2 : Ideal.Quotient.mk IL (algebraMap R L p) ∈ RingHom.ker (evA y₂) :=
      hker_eq ▸ hmem1
    change evL y₂ (algebraMap R L p) = 0 at hmem2
    rw [IsLocalization.Away.lift_eq] at hmem2
    simp only [p, map_sub, eval_X, eval_C, sub_eq_zero] at hmem2
    exact hmem2.symm
  have hfin_min : Finite (minimalPrimes A) := by
    have _ : IsNoetherianRing L := IsLocalization.isNoetherianRing (.powers u) L inferInstance
    have _ : IsNoetherianRing A := Ideal.Quotient.isNoetherianRing IL
    exact minimalPrimes.finite_of_isNoetherianRing A
  exact ⟨Finite.of_injective φ hφ_inj, (Nat.card_le_card_of_injective φ hφ_inj).trans hbezout⟩

end RegularZeroBound

/-! ### 2. Milnor–Thom Real Algebraic Component Bound -/

section MilnorThomComponents

/-- Every semialgebraic subset of `Fin n → ℝ` has finitely many connected components. -/
private lemma finite_connectedComponents_of_isSemialgebraic {n : ℕ} {s : Set (Fin n → ℝ)}
    (hs : TauCeti.IsSemialgebraic s) : Finite (ConnectedComponents s) := by
  let j : ConnectedComponents s → Set (Fin n → ℝ) :=
    fun C ↦ connectedComponentIn s (Quotient.out C).val
  have hj : Function.Injective j := by
    intro C D hCD
    have h := (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq
      (Quotient.out C).property (Quotient.out D).property).2 hCD
    exact (Quotient.out_eq' C).symm.trans (h.trans (Quotient.out_eq' D))
  exact (Set.finite_range_iff hj).mp <| hs.finite_image_connectedComponentIn.subset <| by
    rintro _ ⟨C, rfl⟩
    exact ⟨(Quotient.out C).val, (Quotient.out C).property, rfl⟩

/-- **Milnor–Thom real algebraic connected-component bound**: any real affine algebraic set
`TauCeti.affineZeroLocus q ⊆ ℝ^n` defined by polynomials of total degree at most `d ≥ 1` has at
most `(2 * d) ^ n` connected components. -/
private lemma card_connectedComponents_affineZeroLocus_le_two_mul_pow {n j d : ℕ} (hd : 1 ≤ d)
    (q : Fin j → MvPolynomial (Fin n) ℝ) (hdeg : ∀ r, (q r).totalDegree ≤ d) :
    Nat.card (ConnectedComponents (TauCeti.affineZeroLocus q)) ≤ (2 * d) ^ n := by
  classical
  let M : Set (Fin n → ℝ) := TauCeti.affineZeroLocus q
  by_cases hempty : IsEmpty (ConnectedComponents M)
  · simp
  have : Nonempty (ConnectedComponents M) := not_isEmpty_iff.mp hempty
  have hM_eq : M = ⋂ r : Fin j, {x : Fin n → ℝ | eval x (q r) = 0} := by
    ext x; simp [M, TauCeti.mem_affineZeroLocus]
  have hM_closed : IsClosed M := by
    rw [hM_eq]
    exact isClosed_iInter fun r ↦ isClosed_eq (MvPolynomial.continuous_eval (q r)) continuous_const
  have hM_sa : TauCeti.IsSemialgebraic M := by
    rw [hM_eq]
    exact TauCeti.IsSemialgebraic.iInter fun r ↦ TauCeti.isSemialgebraic_eval_eq_zero (q r)
  have : Finite (ConnectedComponents M) := finite_connectedComponents_of_isSemialgebraic hM_sa
  let _ : Fintype (ConnectedComponents M) := Fintype.ofFinite _
  let euc : (Fin n → ℝ) → ℝ := fun z ↦ ∑ i : Fin n, (z i) ^ 2
  have heuc_nonneg : ∀ z, 0 ≤ euc z := fun z ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have heuc_cont : Continuous euc := by
    dsimp only [euc]; fun_prop
  have hnorm_sq_le : ∀ z : Fin n → ℝ, ‖z‖ ^ 2 ≤ euc z := fun z ↦ by
    have hnorm_le : ‖z‖ ≤ Real.sqrt (euc z) := by
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro i
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
    calc ‖z‖ ^ 2 ≤ (Real.sqrt (euc z)) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hnorm_le 2
      _ = euc z := Real.sq_sqrt (heuc_nonneg z)
  let C : ConnectedComponents M → Set (Fin n → ℝ) :=
    fun c ↦ connectedComponentIn M (Quotient.out c).val
  have hC_sub : ∀ c, C c ⊆ M := fun c ↦ connectedComponentIn_subset M _
  have hC_closed : ∀ c, IsClosed (C c) := fun c ↦ hM_closed.connectedComponentIn
  have hC_ne : ∀ c, (C c).Nonempty := fun c ↦
    ⟨(Quotient.out c).val, mem_connectedComponentIn (Quotient.out c).property⟩
  have hC_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (C c₁) (C c₂) := fun c₁ c₂ hne ↦ by
    rw [Set.disjoint_left]
    intro z hz1 hz2
    have h1 : C c₁ = connectedComponentIn M z := connectedComponentIn_eq hz1
    have h2 : C c₂ = connectedComponentIn M z := connectedComponentIn_eq hz2
    have hcc : connectedComponentIn M (Quotient.out c₁).val =
        connectedComponentIn M (Quotient.out c₂).val := h1.trans h2.symm
    have heq := (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq
      (Quotient.out c₁).property (Quotient.out c₂).property).mpr hcc
    exact hne ((Quotient.out_eq' c₁).symm.trans (heq.trans (Quotient.out_eq' c₂)))
  have hC_cover : ∀ z ∈ M, ∃ c : ConnectedComponents M, z ∈ C c := fun z hz ↦ by
    let c : ConnectedComponents M := ConnectedComponents.mk ⟨z, hz⟩
    refine ⟨c, ?_⟩
    have hcc := (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hz
      (Quotient.out c).property).mp (Quotient.out_eq' c).symm
    dsimp only [C]
    rw [← hcc]
    exact mem_connectedComponentIn hz
  -- Pick a point `x c ∈ C c` minimizing `euc` on `C c`.
  have hex_min : ∀ c : ConnectedComponents M, ∃ x₀ ∈ C c, ∀ y ∈ C c, euc x₀ ≤ euc y := fun c ↦ by
    obtain ⟨y₀, hy₀⟩ := hC_ne c
    let r₀ : ℝ := Real.sqrt (euc y₀) + 1
    let S₀ : Set (Fin n → ℝ) := C c ∩ Metric.closedBall 0 r₀
    have hy₀_mem : y₀ ∈ S₀ := by
      refine ⟨hy₀, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : ‖y₀‖ ≤ Real.sqrt (euc y₀) := by
        rw [← Real.sqrt_sq (norm_nonneg y₀)]
        exact Real.sqrt_le_sqrt (hnorm_sq_le y₀)
      linarith
    have hS₀_comp : IsCompact S₀ :=
      (isCompact_closedBall (0 : Fin n → ℝ) r₀).inter_left (hC_closed c)
    obtain ⟨x₀, hx₀_S₀, hx₀_min⟩ := hS₀_comp.exists_isMinOn ⟨y₀, hy₀_mem⟩ heuc_cont.continuousOn
    refine ⟨x₀, hx₀_S₀.1, fun y hy ↦ ?_⟩
    by_cases hyS : y ∈ S₀
    · exact hx₀_min hyS
    · have hnorm_gt : r₀ < ‖y‖ := by
        by_contra hle
        rw [not_lt] at hle
        exact hyS ⟨hy, by rwa [Metric.mem_closedBall, dist_zero_right]⟩
      have hr₀_pos : 0 < r₀ := by positivity
      have hsq : r₀ ^ 2 ≤ euc y :=
        (pow_le_pow_left₀ hr₀_pos.le hnorm_gt.le 2).trans (hnorm_sq_le y)
      have heuc_y₀ : euc y₀ ≤ r₀ ^ 2 := by
        have hsq_rt : Real.sqrt (euc y₀) ^ 2 = euc y₀ := Real.sq_sqrt (heuc_nonneg y₀)
        dsimp only [r₀]
        nlinarith [Real.sqrt_nonneg (euc y₀)]
      exact (hx₀_min hy₀_mem).trans (heuc_y₀.trans hsq)
  choose x hx_mem hx_min using hex_min
  let mc : ConnectedComponents M → ℝ := fun c ↦ euc (x c)
  have hmc_nn : ∀ c, 0 ≤ mc c := fun c ↦ heuc_nonneg (x c)
  let M_max : ℝ := Finset.univ.sup' Finset.univ_nonempty mc
  have hmc_le : ∀ c, mc c ≤ M_max := fun c ↦ Finset.le_sup' mc (Finset.mem_univ c)
  have hM_max_nn : 0 ≤ M_max := by
    obtain ⟨c₀⟩ := ‹Nonempty (ConnectedComponents M)›
    exact (hmc_nn c₀).trans (hmc_le c₀)
  let R : ℝ := Real.sqrt (M_max + 2) + 1
  have hR_pos : 0 < R := by positivity
  have hR_sq : M_max + 2 < R ^ 2 := by
    have h1 : Real.sqrt (M_max + 2) ^ 2 = M_max + 2 := Real.sq_sqrt (by linarith)
    dsimp only [R]
    nlinarith [Real.sqrt_nonneg (M_max + 2)]
  have hx_ball : ∀ c, x c ∈ Metric.ball (0 : Fin n → ℝ) R := fun c ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    have h1 : ‖x c‖ ^ 2 < R ^ 2 := (hnorm_sq_le (x c)).trans_lt (by linarith [hmc_le c])
    nlinarith [norm_nonneg (x c)]
  let K : ConnectedComponents M → Set (Fin n → ℝ) := fun c ↦ C c ∩ Metric.closedBall 0 R
  have hK_comp : ∀ c, IsCompact (K c) :=
    fun c ↦ (isCompact_closedBall (0 : Fin n → ℝ) R).inter_left (hC_closed c)
  have hx_K : ∀ c, x c ∈ K c := fun c ↦ ⟨hx_mem c, Metric.ball_subset_closedBall (hx_ball c)⟩
  have hK_ne : ∀ c, (K c).Nonempty := fun c ↦ ⟨x c, hx_K c⟩
  -- Choose `η > 0` strictly less than `dist p q / 3` across distinct compact sets `K c₁, K c₂`.
  have hη_exists : ∃ η : ℝ, 0 < η ∧ ∀ c₁ c₂, c₁ ≠ c₂ →
      ∀ p ∈ K c₁, ∀ r ∈ K c₂, 3 * η < dist p r := by
    let offDiag : Finset (ConnectedComponents M × ConnectedComponents M) :=
      Finset.univ.filter fun p ↦ p.1 ≠ p.2
    have hpair : ∀ p : offDiag, ∃ d₀ : ℝ, 0 < d₀ ∧
        ∀ a ∈ K p.1.1, ∀ b ∈ K p.1.2, d₀ ≤ dist a b := fun p ↦ by
      have hprod_comp : IsCompact (K p.1.1 ×ˢ K p.1.2) := (hK_comp p.1.1).prod (hK_comp p.1.2)
      have hprod_ne : (K p.1.1 ×ˢ K p.1.2).Nonempty := (hK_ne p.1.1).prod (hK_ne p.1.2)
      obtain ⟨⟨a₀, b₀⟩, ⟨ha₀, hb₀⟩, hmin⟩ :=
        hprod_comp.exists_isMinOn hprod_ne continuous_dist.continuousOn
      have hne_ab : a₀ ≠ b₀ := fun hEq ↦
        Set.disjoint_left.mp (hC_disj p.1.1 p.1.2 (Finset.mem_filter.mp p.2).2) ha₀.1 (hEq ▸ hb₀.1)
      refine ⟨dist a₀ b₀, dist_pos.mpr hne_ab, fun a ha b hb ↦ ?_⟩
      exact hmin (show (a, b) ∈ K p.1.1 ×ˢ K p.1.2 from ⟨ha, hb⟩)
    choose dp hdp_pos hdp_le using hpair
    by_cases hne : (Finset.univ : Finset offDiag).Nonempty
    · obtain ⟨p₀, -, hp₀_min⟩ := Finset.exists_min_image Finset.univ dp hne
      refine ⟨dp p₀ / 4, by linarith [hdp_pos p₀], fun c₁ c₂ hne_c a ha b hb ↦ ?_⟩
      let q₀ : offDiag := ⟨(c₁, c₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_c⟩⟩
      have h1 : dp p₀ ≤ dp q₀ := hp₀_min q₀ (Finset.mem_univ _)
      have h2 : dp q₀ ≤ dist a b := hdp_le q₀ a ha b hb
      linarith [hdp_pos p₀]
    · refine ⟨1, zero_lt_one, fun c₁ c₂ hne_c ↦ ?_⟩
      have hmem : (⟨(c₁, c₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_c⟩⟩ : offDiag) ∈
          (Finset.univ : Finset offDiag) := Finset.mem_univ _
      exact (hne ⟨_, hmem⟩).elim
  obtain ⟨η, hη_pos, hη_sep⟩ := hη_exists
  let U : ConnectedComponents M → Set (Fin n → ℝ) :=
    fun c ↦ {z | Metric.infDist z (K c) < η} ∩ Metric.ball 0 R
  have hU_open : ∀ c, IsOpen (U c) := fun c ↦
    (isOpen_lt (Metric.continuous_infDist_pt (K c)) continuous_const).inter Metric.isOpen_ball
  have hx_U : ∀ c, x c ∈ U c := fun c ↦
    ⟨by simp [Metric.infDist_zero_of_mem (hx_K c), hη_pos], hx_ball c⟩
  have hclU_sub : ∀ c, closure (U c) ⊆
      {z | Metric.infDist z (K c) ≤ η} ∩ Metric.closedBall 0 R := fun c ↦
    closure_minimal
      (fun z hz ↦ ⟨show Metric.infDist z (K c) ≤ η from le_of_lt hz.1,
        Metric.ball_subset_closedBall hz.2⟩)
      ((isClosed_le (Metric.continuous_infDist_pt (K c)) continuous_const).inter
        Metric.isClosed_closedBall)
  have hclU_comp : ∀ c, IsCompact (closure (U c)) := fun c ↦
    (isCompact_closedBall (0 : Fin n → ℝ) R).of_isClosed_subset isClosed_closure
      ((hclU_sub c).trans Set.inter_subset_right)
  have hU_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (U c₁) (U c₂) := fun c₁ c₂ hne ↦ by
    rw [Set.disjoint_left]
    intro z hz1 hz2
    obtain ⟨p₁, hp₁, hd₁⟩ := (hK_comp c₁).exists_infDist_eq_dist (hK_ne c₁) z
    obtain ⟨p₂, hp₂, hd₂⟩ := (hK_comp c₂).exists_infDist_eq_dist (hK_ne c₂) z
    have h1 : dist z p₁ < η := hd₁ ▸ hz1.1
    have h2 : dist z p₂ < η := hd₂ ▸ hz2.1
    have htri : dist p₁ p₂ ≤ dist p₁ z + dist z p₂ := dist_triangle p₁ z p₂
    rw [dist_comm p₁ z] at htri
    linarith [hη_sep c₁ c₂ hne p₁ hp₁ p₂ hp₂]
  -- Every point of `frontier (U c) ∩ M` lies on `‖z‖ = R`, so `euc z > mc c + 2`.
  have hfr_M : ∀ c, ∀ z ∈ frontier (U c), z ∈ M → mc c + 2 < euc z := fun c z hz hzM ↦ by
    have hz_cl : Metric.infDist z (K c) ≤ η ∧ z ∈ Metric.closedBall (0 : Fin n → ℝ) R :=
      hclU_sub c hz.1
    obtain ⟨c', hzc'⟩ := hC_cover z hzM
    have hzKc' : z ∈ K c' := ⟨hzc', hz_cl.2⟩
    have hc'_eq : c' = c := by
      by_contra hne
      obtain ⟨p, hp, hdp⟩ := (hK_comp c).exists_infDist_eq_dist (hK_ne c) z
      have h1 : dist p z ≤ η := by rw [dist_comm, ← hdp]; exact hz_cl.1
      linarith [hη_sep c c' (Ne.symm hne) p hp z hzKc']
    rw [hc'_eq] at hzKc'
    have hinf0 : Metric.infDist z (K c) < η := by
      rw [Metric.infDist_zero_of_mem hzKc']; exact hη_pos
    have hz_notU : z ∉ U c := by
      have hnot := hz.2
      rwa [(hU_open c).interior_eq] at hnot
    have hz_notBall : z ∉ Metric.ball (0 : Fin n → ℝ) R := fun hB ↦ hz_notU ⟨hinf0, hB⟩
    rw [Metric.mem_ball, dist_zero_right, not_lt] at hz_notBall
    have hR2 : R ^ 2 ≤ euc z := (pow_le_pow_left₀ hR_pos.le hz_notBall 2).trans (hnorm_sq_le z)
    linarith [hmc_le c]
  -- Compact boundary region `B_all` where `euc z ≤ mc c + 1/2`, disjoint from `M`.
  let B : ConnectedComponents M → Set (Fin n → ℝ) :=
    fun c ↦ frontier (U c) ∩ {z | euc z ≤ mc c + 1 / 2}
  have hB_comp : ∀ c, IsCompact (B c) := fun c ↦
    (hclU_comp c).of_isClosed_subset
      (isClosed_frontier.inter (isClosed_le heuc_cont continuous_const))
      (Set.inter_subset_left.trans frontier_subset_closure)
  let B_all : Set (Fin n → ℝ) := ⋃ c : ConnectedComponents M, B c
  have hBall_comp : IsCompact B_all := isCompact_iUnion hB_comp
  let fq : (Fin n → ℝ) → ℝ := fun z ↦ ∑ r : Fin j, (eval z (q r)) ^ 2
  have hfq_nn : ∀ z, 0 ≤ fq z := fun z ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hfq_cont : Continuous fq := by
    have : ∀ r : Fin j, Continuous fun z : Fin n → ℝ ↦ eval z (q r) :=
      fun r ↦ MvPolynomial.continuous_eval (q r)
    dsimp only [fq]; fun_prop
  have hfq_pos_Ball : ∀ z ∈ B_all, 0 < fq z := fun z hz ↦ by
    obtain ⟨c, hzB⟩ := Set.mem_iUnion.mp hz
    have hz_notM : z ∉ M := fun hzM ↦ by
      have hle : euc z ≤ mc c + 1 / 2 := hzB.2
      linarith [hfr_M c z hzB.1 hzM]
    have hex : ∃ r : Fin j, eval z (q r) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hz_notM (TauCeti.mem_affineZeroLocus.mpr hall)
    obtain ⟨r, hr⟩ := hex
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hr)
      (Finset.single_le_sum (f := fun r : Fin j ↦ (eval z (q r)) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r))
  have hδ₀_exists : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ z ∈ B_all, δ₀ ≤ fq z := by
    by_cases hne : B_all.Nonempty
    · obtain ⟨z₀, hz₀, hmin⟩ := hBall_comp.exists_isMinOn hne hfq_cont.continuousOn
      exact ⟨fq z₀, hfq_pos_Ball z₀ hz₀, fun z hz ↦ hmin hz⟩
    · exact ⟨1, zero_lt_one, fun z hz ↦ (hne ⟨z, hz⟩).elim⟩
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le⟩ := hδ₀_exists
  let t : ℝ := (M_max + 2) / δ₀ + 1
  have ht_pos : 0 < t := by positivity
  have htδ₀ : M_max + 2 < t * δ₀ := by
    have : t * δ₀ = M_max + 2 + δ₀ := by dsimp only [t]; field_simp [hδ₀_pos.ne']
    linarith
  let ηb : ℝ := 1 / (8 * ((n : ℝ) + 1) * (R + 1))
  have hηb_pos : 0 < ηb := by positivity
  -- Penalized polynomial `P_t` and its gradient `G_t` of degree at most `2 * d - 1`.
  let P_t : MvPolynomial (Fin n) ℝ :=
    MvPolynomial.C t * (∑ r : Fin j, (q r) ^ 2) + ∑ k : Fin n, (X k) ^ 2
  let G_t : Fin n → MvPolynomial (Fin n) ℝ := fun i ↦ pderiv i P_t
  have hGt_deg : ∀ i : Fin n, (G_t i).totalDegree ≤ 2 * d - 1 := fun i ↦ by
    have hpd : G_t i =
        MvPolynomial.C t * (∑ r : Fin j, (q r * pderiv i (q r) + q r * pderiv i (q r))) +
        ∑ k : Fin n, (X k * pderiv i (X k) + X k * pderiv i (X k)) := by
      simp only [G_t, P_t, map_add, Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, add_zero,
        map_sum, sq]
    rw [hpd]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun r _ ↦ ?_)
      have h1 : (q r * pderiv i (q r)).totalDegree ≤ 2 * d - 1 := by
        have hmul := totalDegree_mul (q r) (pderiv i (q r))
        have hp := MvPolynomial.totalDegree_pderiv_le i (q r)
        have hq := hdeg r
        omega
      exact (totalDegree_add _ _).trans (max_le h1 h1)
    · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ ↦ ?_)
      have h1 : (X k * pderiv i (X k : MvPolynomial (Fin n) ℝ)).totalDegree ≤ 2 * d - 1 := by
        have hmul := totalDegree_mul (X k) (pderiv i (X k : MvPolynomial (Fin n) ℝ))
        have hp := MvPolynomial.totalDegree_pderiv_le i (X k : MvPolynomial (Fin n) ℝ)
        rw [totalDegree_X] at hmul hp
        omega
      exact (totalDegree_add _ _).trans (max_le h1 h1)
  obtain ⟨b, hb_lt, hGb_gp⟩ := MvPolynomial.exists_shift_isInGeneralPosition G_t hηb_pos
  let G_b : Fin n → MvPolynomial (Fin n) ℝ := fun i ↦ G_t i - MvPolynomial.C (b i)
  have hGb_deg : ∀ i : Fin n, (G_b i).totalDegree ≤ 2 * d - 1 := fun i ↦
    (totalDegree_sub _ _).trans (max_le (hGt_deg i) (by simp))
  have hb_bound : ∀ z ∈ Metric.closedBall (0 : Fin n → ℝ) R, |∑ i : Fin n, b i * z i| < 1 / 4 := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have hsum_le : |∑ i : Fin n, b i * z i| ≤ (n : ℝ) * (ηb * R) := by
      calc |∑ i : Fin n, b i * z i|
          ≤ ∑ i : Fin n, |b i * z i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin n, ηb * R := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul]
            have hzi : |z i| ≤ R := (norm_le_pi_norm z i).trans hz
            exact mul_le_mul (hb_lt i).le hzi (abs_nonneg _) hηb_pos.le
        _ = (n : ℝ) * (ηb * R) := by simp
    have hlt : (n : ℝ) * (ηb * R) < 1 / 4 := by
      have hden_pos : 0 < 8 * ((n : ℝ) + 1) * (R + 1) := by positivity
      have hnum : (n : ℝ) * R < 2 * ((n : ℝ) + 1) * (R + 1) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      calc (n : ℝ) * (ηb * R) = (n : ℝ) * R / (8 * ((n : ℝ) + 1) * (R + 1)) := by
              dsimp only [ηb]; ring
        _ < 2 * ((n : ℝ) + 1) * (R + 1) / (8 * ((n : ℝ) + 1) * (R + 1)) :=
              div_lt_div_of_pos_right hnum hden_pos
        _ = 1 / 4 := by field_simp [hden_pos.ne']; ring
    exact hsum_le.trans_lt hlt
  -- Perturbed objective `P_tb = P_t - ∑ b_i X_i` has gradient `G_b` and an interior min on `U c`.
  let P_tb : MvPolynomial (Fin n) ℝ := P_t - ∑ k : Fin n, MvPolynomial.C (b k) * X k
  let F : (Fin n → ℝ) → ℝ := fun z ↦ eval z P_tb
  have hF_eq : ∀ z : Fin n → ℝ, F z = t * fq z + euc z - ∑ i : Fin n, b i * z i := fun z ↦ by
    simp [F, P_tb, P_t, fq, euc, map_sub, map_add, map_mul, map_sum, map_pow]
  have hpderiv_Ptb : ∀ i : Fin n, pderiv i P_tb = G_b i := fun i ↦ by
    simp only [P_tb, G_b, G_t, map_sub]
    congr 1
    rw [map_sum, Finset.sum_eq_single i]
    · simp [Derivation.leibniz]
    · intro k _ hki
      simp [Derivation.leibniz, pderiv_X, Pi.single_eq_of_ne hki]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hex_crit : ∀ c : ConnectedComponents M,
      ∃ y ∈ U c, y ∈ TauCeti.affineZeroLocus G_b := fun c ↦ by
    have hxc_cl : x c ∈ closure (U c) := subset_closure (hx_U c)
    obtain ⟨y, hy_cl, hy_min⟩ :=
      (hclU_comp c).exists_isMinOn ⟨x c, hxc_cl⟩ (MvPolynomial.continuous_eval P_tb).continuousOn
    have hF_xc : F (x c) < mc c + 1 / 4 := by
      have hfq0 : fq (x c) = 0 := Finset.sum_eq_zero fun r _ ↦ by
        have hr := (TauCeti.mem_affineZeroLocus.mp (hC_sub c (hx_mem c))) r
        simp [hr]
      have hbx := (abs_lt.mp (hb_bound (x c) (hx_K c).2)).1
      rw [hF_eq, hfq0, mul_zero, zero_add]
      change mc c - ∑ i : Fin n, b i * x c i < mc c + 1 / 4
      linarith
    have hy_notFr : y ∉ frontier (U c) := fun hy_fr ↦ by
      have hF_y_le : F y ≤ F (x c) := hy_min hxc_cl
      have hby := (abs_lt.mp (hb_bound y (hclU_sub c hy_cl).2)).2
      rw [hF_eq] at hF_y_le
      by_cases he : euc y ≤ mc c + 1 / 2
      · have hyB : y ∈ B_all := Set.mem_iUnion.mpr ⟨c, hy_fr, he⟩
        have hfq_y : δ₀ ≤ fq y := hδ₀_le y hyB
        have ht_y : t * δ₀ ≤ t * fq y := mul_le_mul_of_nonneg_left hfq_y ht_pos.le
        linarith [heuc_nonneg y, hmc_le c]
      · push Not at he
        have htfq_nn : 0 ≤ t * fq y := mul_nonneg ht_pos.le (hfq_nn y)
        linarith
    have hy_U : y ∈ U c := by
      have hmem : y ∈ interior (U c) := by
        by_contra hnot
        exact hy_notFr ⟨hy_cl, hnot⟩
      rwa [(hU_open c).interior_eq] at hmem
    have hloc : IsLocalMin F y := by
      rw [IsLocalMin, IsMinFilter, Filter.eventually_iff_exists_mem]
      exact ⟨U c, (hU_open c).mem_nhds hy_U, fun z hz ↦ hy_min (subset_closure hz)⟩
    have hfderiv0 := hloc.hasFDerivAt_eq_zero (P_tb.hasFDerivAt_eval y)
    refine ⟨y, hy_U, TauCeti.mem_affineZeroLocus.mpr fun i ↦ ?_⟩
    have h0 := congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ ↦ L (Pi.single i (1 : ℝ))) hfderiv0
    simp only [zero_apply, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at h0
    rwa [hpderiv_Ptb i] at h0
  choose y hy_U hy_zero using hex_crit
  have hGb_reg : ∀ z ∈ TauCeti.affineZeroLocus G_b,
      Function.Surjective (TauCeti.jacobiMatrixAt G_b z).mulVec := fun z hz w ↦ by
    have hz_univ : z ∈ TauCeti.affineZeroLocus
        (fun i : (Finset.univ : Finset (Fin n)) ↦ G_b i.1) :=
      TauCeti.mem_affineZeroLocus.mpr fun i ↦ (TauCeti.mem_affineZeroLocus.mp hz) i.1
    obtain ⟨v, hv⟩ := hGb_gp Finset.univ z hz_univ (fun i ↦ w i.1)
    refine ⟨v, funext fun i ↦ ?_⟩
    have hi := congrFun hv ⟨i, Finset.mem_univ i⟩
    simpa [Matrix.mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply, G_b] using hi
  obtain ⟨hGb_fin, hGb_card⟩ := card_affineZeroLocus_le_pow G_b hGb_deg hGb_reg
  let ψ : ConnectedComponents M → TauCeti.affineZeroLocus G_b := fun c ↦ ⟨y c, hy_zero c⟩
  have hψ_inj : Function.Injective ψ := fun c₁ c₂ hEq ↦ by
    by_contra hne
    have hy_eq : y c₁ = y c₂ := congrArg Subtype.val hEq
    exact Set.disjoint_left.mp (hU_disj c₁ c₂ hne) (hy_U c₁) (hy_eq ▸ hy_U c₂)
  exact (Nat.card_le_card_of_injective ψ hψ_inj).trans
    (hGb_card.trans (Nat.pow_le_pow_left (by omega) n))

end MilnorThomComponents

/-! ### 3. Sharp Warren Sign-Pattern Bound -/

section SharpWarren

/-- Homeomorphic topological spaces have equivalent types of connected components. -/
private def connectedComponentsEquivOfHomeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) : ConnectedComponents X ≃ ConnectedComponents Y where
  toFun := e.continuous.connectedComponentsMap
  invFun := e.symm.continuous.connectedComponentsMap
  left_inv c := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    change ConnectedComponents.mk (e.symm (e x)) = ConnectedComponents.mk x
    rw [e.symm_apply_apply]
  right_inv c := by
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
    change ConnectedComponents.mk (e (e.symm y)) = ConnectedComponents.mk y
    rw [e.apply_symm_apply]

/-- Elementary binomial tail bound: for `1 ≤ n ≤ m`,
`∑_{j = 0}^n C(m, j) ≤ (e * m / n) ^ n`. -/
private lemma sum_choose_le_exp_div {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    (∑ j ∈ Finset.range (n + 1), (m.choose j : ℝ)) ≤
      (Real.exp 1 * (m : ℝ) / (n : ℝ)) ^ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le hn_pos (Nat.cast_le.mpr hnm)
  set r : ℝ := (n : ℝ) / (m : ℝ)
  have hr_pos : 0 < r := div_pos hn_pos hm_pos
  have hr_le1 : r ≤ 1 := (div_le_one hm_pos).mpr (Nat.cast_le.mpr hnm)
  have h1 : r ^ n * ∑ j ∈ Finset.range (n + 1), (m.choose j : ℝ) ≤
      ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * r ^ j := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun j hj ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right hnm 1))
        fun j _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr_pos.le j))
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr_pos.le hr_le1 hjn) (Nat.cast_nonneg _)
  have hbinom : ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * r ^ j = (r + 1) ^ m := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hexp : (r + 1) ^ m ≤ Real.exp (n : ℝ) := by
    calc (r + 1) ^ m ≤ (Real.exp r) ^ m :=
          pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp r) m
      _ = Real.exp ((m : ℝ) * r) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (n : ℝ) := by
          congr 1
          simp [r, mul_div_cancel₀ _ hm_pos.ne']
  have hprod : r ^ n * ∑ j ∈ Finset.range (n + 1), (m.choose j : ℝ) ≤ Real.exp 1 ^ n := by
    calc r ^ n * ∑ j ∈ Finset.range (n + 1), (m.choose j : ℝ)
        ≤ Real.exp (n : ℝ) := h1.trans (hbinom ▸ hexp)
      _ = Real.exp 1 ^ n := by rw [← Real.exp_nat_mul, mul_one]
  have hrn_pos : 0 < r ^ n := pow_pos hr_pos n
  have hdiv : (∑ j ∈ Finset.range (n + 1), (m.choose j : ℝ)) ≤ Real.exp 1 ^ n / r ^ n :=
    (le_div_iff₀' hrn_pos).mpr hprod
  refine hdiv.trans_eq ?_
  rw [← div_pow]
  congr 1
  simp only [r]
  field_simp [hn_pos.ne', hm_pos.ne']

/-- Strict sign patterns are bounded by the number of connected components of the complement of the
zero locus of a small general-position perturbation `Q i = P i - C (δ i)`. -/
private lemma card_strictSignPatterns_le_components_compl {n m : ℕ}
    (P : Fin m → MvPolynomial (Fin n) ℝ) :
    ∃ δ : Fin m → ℝ, MvPolynomial.IsInGeneralPosition (fun i ↦ P i - C (δ i)) ∧
      Nat.card (MvPolynomial.strictSignPatterns P) ≤
        Nat.card (ConnectedComponents
          (⋂ i : Fin m, {x : Fin n → ℝ | eval x (P i - C (δ i)) ≠ 0})) := by
  classical
  have hfin := MvPolynomial.strictSignPatterns_finite P
  let sigFin := hfin.toFinset
  have hpick : ∀ σ : sigFin,
      ∃ x : Fin n → ℝ, (∀ i, eval x (P i) ≠ 0) ∧ MvPolynomial.strictSignVector P x = σ.1 :=
    fun σ ↦ (MvPolynomial.mem_strictSignPatterns_iff P σ.1).mp (hfin.mem_toFinset.mp σ.2)
  choose wit hwit_ne hwit_sig using hpick
  have hη_exists :
      ∃ η : ℝ, 0 < η ∧ ∀ (σ : sigFin) (i : Fin m), η < |eval (wit σ) (P i)| := by
    by_cases hne : (Finset.univ : Finset (sigFin × Fin m)).Nonempty
    · obtain ⟨p₀, -, hp₀⟩ :=
        Finset.exists_min_image Finset.univ
          (fun p : sigFin × Fin m ↦ |eval (wit p.1) (P p.2)|) hne
      have hpos : 0 < |eval (wit p₀.1) (P p₀.2)| := abs_pos.mpr (hwit_ne p₀.1 p₀.2)
      refine ⟨|eval (wit p₀.1) (P p₀.2)| / 2, by linarith, fun σ i ↦ ?_⟩
      have hle := hp₀ (σ, i) (Finset.mem_univ _)
      linarith
    · refine ⟨1, zero_lt_one, fun σ i ↦ (hne ⟨(σ, i), Finset.mem_univ _⟩).elim⟩
  obtain ⟨η, hη, hη_lt⟩ := hη_exists
  obtain ⟨δ, hδ_lt, hδ_gp⟩ := MvPolynomial.exists_shift_isInGeneralPosition P hη
  refine ⟨δ, hδ_gp, ?_⟩
  let Q : Fin m → MvPolynomial (Fin n) ℝ := fun i ↦ P i - C (δ i)
  let U : Set (Fin n → ℝ) := ⋂ i : Fin m, {x | eval x (Q i) ≠ 0}
  have hsign_eq : ∀ (σ : sigFin) (i : Fin m),
      (0 < eval (wit σ) (Q i) ↔ 0 < eval (wit σ) (P i)) ∧ eval (wit σ) (Q i) ≠ 0 := by
    intro σ i
    have h1 : |δ i| < |eval (wit σ) (P i)| := (hδ_lt i).trans (hη_lt σ i)
    have hval : eval (wit σ) (Q i) = eval (wit σ) (P i) - δ i := by simp [Q]
    rw [hval]
    rcases lt_or_gt_of_ne (hwit_ne σ i) with hlt | hgt
    · have habs : |eval (wit σ) (P i)| = -eval (wit σ) (P i) := abs_of_neg hlt
      have hδb := (abs_lt.mp (habs ▸ h1)).1
      have hneg : eval (wit σ) (P i) - δ i < 0 := by linarith
      exact ⟨by simp [not_lt.mpr hneg.le, not_lt.mpr hlt.le], hneg.ne⟩
    · have habs : |eval (wit σ) (P i)| = eval (wit σ) (P i) := abs_of_pos hgt
      have hδb := (abs_lt.mp (habs ▸ h1)).2
      have hpos : 0 < eval (wit σ) (P i) - δ i := by linarith
      exact ⟨by simp [hpos, hgt], hpos.ne'⟩
  have hU_sa : TauCeti.IsSemialgebraic U :=
    TauCeti.IsSemialgebraic.iInter fun i ↦ TauCeti.isSemialgebraic_eval_ne_zero (Q i)
  have : Finite (ConnectedComponents U) := finite_connectedComponents_of_isSemialgebraic hU_sa
  let φ : sigFin → ConnectedComponents U := fun σ ↦
    ConnectedComponents.mk ⟨wit σ, Set.mem_iInter.mpr fun i ↦ (hsign_eq σ i).2⟩
  have hφ_inj : Function.Injective φ := by
    intro σ₁ σ₂ hEq
    have hcc : connectedComponentIn U (wit σ₁) = connectedComponentIn U (wit σ₂) :=
      (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq
        (Set.mem_iInter.mpr fun i ↦ (hsign_eq σ₁ i).2)
        (Set.mem_iInter.mpr fun i ↦ (hsign_eq σ₂ i).2)).mp hEq
    apply Subtype.ext
    rw [← hwit_sig σ₁, ← hwit_sig σ₂]
    funext i
    rw [MvPolynomial.strictSignVector_apply, MvPolynomial.strictSignVector_apply]
    have hpre : IsPreconnected (connectedComponentIn U (wit σ₁)) :=
      isPreconnected_connectedComponentIn
    have hmem1 : wit σ₁ ∈ connectedComponentIn U (wit σ₁) :=
      mem_connectedComponentIn (Set.mem_iInter.mpr fun j ↦ (hsign_eq σ₁ j).2)
    have hmem2 : wit σ₂ ∈ connectedComponentIn U (wit σ₁) := by
      rw [hcc]
      exact mem_connectedComponentIn (Set.mem_iInter.mpr fun j ↦ (hsign_eq σ₂ j).2)
    have hiff : 0 < eval (wit σ₁) (Q i) ↔ 0 < eval (wit σ₂) (Q i) := by
      have hcont : ContinuousOn (fun x : Fin n → ℝ ↦ eval x (Q i))
          (connectedComponentIn U (wit σ₁)) := (continuous_eval (Q i)).continuousOn
      have hne_all : ∀ x ∈ connectedComponentIn U (wit σ₁), eval x (Q i) ≠ 0 := fun x hx ↦
        (Set.mem_iInter.mp (connectedComponentIn_subset U (wit σ₁) hx)) i
      constructor
      · intro h1
        by_contra h2
        have h2' : eval (wit σ₂) (Q i) < 0 := lt_of_le_of_ne (not_lt.mp h2) (hsign_eq σ₂ i).2
        obtain ⟨z, hz, hz0⟩ := hpre.intermediate_value hmem2 hmem1 hcont ⟨h2'.le, h1.le⟩
        exact hne_all z hz hz0
      · intro h2
        by_contra h1
        have h1' : eval (wit σ₁) (Q i) < 0 := lt_of_le_of_ne (not_lt.mp h1) (hsign_eq σ₁ i).2
        obtain ⟨z, hz, hz0⟩ := hpre.intermediate_value hmem1 hmem2 hcont ⟨h1'.le, h2.le⟩
        exact hne_all z hz hz0
    have hiffP : 0 < eval (wit σ₁) (P i) ↔ 0 < eval (wit σ₂) (P i) :=
      (hsign_eq σ₁ i).1.symm.trans (hiff.trans (hsign_eq σ₂ i).1)
    by_cases h1 : 0 < eval (wit σ₁) (P i)
    · simp [h1, hiffP.mp h1]
    · simp [h1, mt hiffP.mpr h1]
  have hcard_eq : Nat.card (MvPolynomial.strictSignPatterns P) = Nat.card sigFin := by
    refine Nat.card_congr
      { toFun := fun ⟨σ, hσ⟩ ↦ ⟨σ, hfin.mem_toFinset.mpr hσ⟩
        invFun := fun ⟨σ, hσ⟩ ↦ ⟨σ, hfin.mem_toFinset.mp hσ⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hcard_eq]
  exact Nat.card_le_card_of_injective φ hφ_inj

/-- Specialization of `MvPolynomial.card_components_sdiff_finset_le` to `S = ∅`, `T = Finset.univ`:
for a family `Q : Fin m → MvPolynomial (Fin n) ℝ` in general position, the complement
`⋂ i, {Q i ≠ 0}` has at most `∑_{|S| ≤ n} b₀(M_S)` connected components. -/
private lemma card_components_compl_le_sum_subfamilies {n m : ℕ}
    {Q : Fin m → MvPolynomial (Fin n) ℝ} (hQ : MvPolynomial.IsInGeneralPosition Q) :
    Nat.card (ConnectedComponents (⋂ i : Fin m, {x : Fin n → ℝ | eval x (Q i) ≠ 0})) ≤
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun S ↦ S.card ≤ n),
        Nat.card (ConnectedComponents (TauCeti.affineZeroLocus (fun i : S ↦ Q i.1))) := by
  have h := MvPolynomial.card_components_sdiff_finset_le hQ Finset.univ ∅
    (Finset.disjoint_empty_left _)
  have hlhs : TauCeti.affineZeroLocus (fun i : (∅ : Finset (Fin m)) ↦ Q i.1) ∩
      ⋂ i ∈ (Finset.univ : Finset (Fin m)), {x : Fin n → ℝ | eval x (Q i) ≠ 0} =
      ⋂ i : Fin m, {x : Fin n → ℝ | eval x (Q i) ≠ 0} := by
    ext x
    simp [TauCeti.mem_affineZeroLocus]
  rw [hlhs] at h
  have hpow : (Finset.univ : Finset (Fin m)).powerset = Finset.univ := by ext S; simp
  rw [hpow] at h
  have hsimp : ∀ S : Finset (Fin m),
      Nat.card (ConnectedComponents
        (TauCeti.affineZeroLocus (fun i : (∅ ∪ S : Finset (Fin m)) ↦ Q i.1))) =
      Nat.card (ConnectedComponents (TauCeti.affineZeroLocus (fun i : S ↦ Q i.1))) := fun S ↦ by
    congr 1
    exact congrArg (fun A : Finset (Fin m) ↦
      ConnectedComponents (TauCeti.affineZeroLocus (fun i : A ↦ Q i.1))) (Finset.empty_union S)
  simp_rw [hsimp] at h
  refine h.trans_eq ?_
  symm
  refine Finset.sum_subset (Finset.filter_subset (fun S : Finset (Fin m) ↦ S.card ≤ n) Finset.univ)
    fun S _ hS_gt ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hS_gt
  have hempty : IsEmpty (TauCeti.affineZeroLocus (fun i : S ↦ Q i.1)) := by
    refine ⟨fun ⟨x, hx⟩ ↦ ?_⟩
    have hsurj : Function.Surjective (TauCeti.jacobiMatrixAt (fun i : S ↦ Q i.1) x).mulVecLin :=
      hQ S x hx
    have hle : Module.finrank ℝ (S → ℝ) ≤ Module.finrank ℝ (Fin n → ℝ) :=
      LinearMap.finrank_le_finrank_of_surjective hsurj
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_fin] at hle
    omega
  have _ : IsEmpty (ConnectedComponents (TauCeti.affineZeroLocus (fun i : S ↦ Q i.1))) :=
    ⟨fun C ↦ let ⟨x, _⟩ := ConnectedComponents.surjective_coe C; hempty.false x⟩
  exact Nat.card_eq_zero.mpr (Or.inl ‹_›)

/-- **Sharp Warren sign-pattern bound**: for `1 ≤ d`, `1 ≤ n ≤ m`, and
`P : Fin m → MvPolynomial (Fin n) ℝ` with `∀ i, (P i).totalDegree ≤ d`, the number of strict sign
patterns satisfies
`(Nat.card (MvPolynomial.strictSignPatterns P) : ℝ) ≤ (2 * Real.exp 1 * d * m / n) ^ n`. -/
private lemma card_strictSignPatterns_le_sharp_warren {n m d : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hnm : n ≤ m) (P : Fin m → MvPolynomial (Fin n) ℝ) (hdeg : ∀ i, (P i).totalDegree ≤ d) :
    (Nat.card (MvPolynomial.strictSignPatterns P) : ℝ) ≤
      (2 * Real.exp 1 * (d : ℝ) * (m : ℝ) / (n : ℝ)) ^ n := by
  classical
  obtain ⟨δ, hgp, hcard⟩ := card_strictSignPatterns_le_components_compl P
  let Q : Fin m → MvPolynomial (Fin n) ℝ := fun i ↦ P i - C (δ i)
  have hQ_deg : ∀ i, (Q i).totalDegree ≤ d := fun i ↦
    (totalDegree_sub _ _).trans (max_le (hdeg i) (by simp))
  have hcut := card_components_compl_le_sum_subfamilies hgp
  have hsub : ∀ S : Finset (Fin m),
      Nat.card (ConnectedComponents (TauCeti.affineZeroLocus (fun i : S ↦ Q i.1))) ≤
        (2 * d) ^ n := by
    intro S
    let e : S ≃ Fin S.card := (Fintype.equivFin S).trans (finCongr (Fintype.card_coe S))
    let qS : Fin S.card → MvPolynomial (Fin n) ℝ := fun k ↦ Q (e.symm k).1
    have hset : TauCeti.affineZeroLocus (fun i : S ↦ Q i.1) = TauCeti.affineZeroLocus qS := by
      ext x
      simp only [TauCeti.mem_affineZeroLocus, qS]
      exact ⟨fun h k ↦ h (e.symm k), fun h i ↦ by simpa using h (e i)⟩
    have hbound := card_connectedComponents_affineZeroLocus_le_two_mul_pow hd qS
      (fun k ↦ hQ_deg (e.symm k).1)
    have hcard_eq :
        Nat.card (ConnectedComponents (TauCeti.affineZeroLocus (fun i : S ↦ Q i.1))) =
          Nat.card (ConnectedComponents (TauCeti.affineZeroLocus qS)) :=
      Nat.card_congr (connectedComponentsEquivOfHomeomorph (Homeomorph.setCongr hset))
    rwa [hcard_eq]
  have hsum_le :
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun S ↦ S.card ≤ n),
        Nat.card (ConnectedComponents (TauCeti.affineZeroLocus (fun i : S ↦ Q i.1))) ≤
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun S ↦ S.card ≤ n),
        (2 * d) ^ n :=
    Finset.sum_le_sum fun S _ ↦ hsub S
  have hgroup :
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun S ↦ S.card ≤ n),
        (2 * d) ^ n =
      ∑ j ∈ Finset.range (n + 1), m.choose j * (2 * d) ^ n := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (n + 1))
      fun S hS ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hS).2)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hfilt : ((Finset.univ : Finset (Finset (Fin m))).filter (fun S ↦ S.card ≤ n)).filter
        (fun S ↦ S.card = j) = (Finset.univ : Finset (Fin m)).powersetCard j := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hjn, h⟩⟩
    rw [Finset.sum_const, hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  have hnat : Nat.card (MvPolynomial.strictSignPatterns P) ≤
      ∑ j ∈ Finset.range (n + 1), m.choose j * (2 * d) ^ n :=
    hcard.trans (hcut.trans (hsum_le.trans_eq hgroup))
  have hreal : (Nat.card (MvPolynomial.strictSignPatterns P) : ℝ) ≤
      (2 * (d : ℝ)) ^ n * ∑ j ∈ Finset.range (n + 1), (m.choose j : ℝ) := by
    have h1 : (Nat.card (MvPolynomial.strictSignPatterns P) : ℝ) ≤
        ∑ j ∈ Finset.range (n + 1), (m.choose j : ℝ) * (2 * (d : ℝ)) ^ n := by
      exact_mod_cast hnat
    refine h1.trans_eq ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have h3 : (2 * (d : ℝ)) ^ n * ∑ j ∈ Finset.range (n + 1), (m.choose j : ℝ) ≤
      (2 * (d : ℝ)) ^ n * (Real.exp 1 * (m : ℝ) / (n : ℝ)) ^ n :=
    mul_le_mul_of_nonneg_left (sum_choose_le_exp_div hn hnm) (by positivity)
  refine (hreal.trans h3).trans_eq ?_
  rw [← mul_pow]
  congr 1
  ring

end SharpWarren

/-! ### 4. Warren's Lemma for Polynomial Threshold Classes (Lemma 4.7) -/

section WarrenVC

/-- Negating a multivariate polynomial does not increase its total degree. -/
lemma totalDegree_neg_le {σ R : Type*} [CommRing R] (p : MvPolynomial σ R) :
    (-p).totalDegree ≤ p.totalDegree := by
  rw [show -p = MvPolynomial.C (-1 : R) * p by simp]
  exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, zero_add])

/-- Finite sum of multivariate polynomials has total degree at most `n` if every summand does. -/
lemma totalDegree_finset_sum_le {ι σ R : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → MvPolynomial σ R) {n : ℕ} (hf : ∀ i ∈ s, (f i).totalDegree ≤ n) :
    (∑ i ∈ s, f i).totalDegree ≤ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- Shifting by a tiny positive constant embeds non-strict polynomial threshold patterns
`fun i ↦ decide (0 ≤ eval θ (P i))` injectively into `MvPolynomial.strictBoolSignPatterns`. -/
private lemma card_nonneg_boolSignPatterns_le_warren {k m d : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    (hkm : k ≤ m) (P : Fin m → MvPolynomial (Fin k) ℝ) (hdeg : ∀ i, (P i).totalDegree ≤ d) :
    let _ := Classical.propDecidable
    let S : Finset (Fin m → Bool) := Finset.univ.filter fun γ ↦
      ∃ θ : Fin k → ℝ, ∀ i : Fin m, decide (0 ≤ MvPolynomial.eval θ (P i)) = γ i
    (S.card : ℝ) ≤ (2 * Real.exp 1 * (d : ℝ) * (m : ℝ) / (k : ℝ)) ^ k := by
  classical
  intro _ S
  have hpick : ∀ γ : S, ∃ θ : Fin k → ℝ,
      ∀ i : Fin m, decide (0 ≤ MvPolynomial.eval θ (P i)) = γ.1 i :=
    fun γ ↦ (Finset.mem_filter.mp γ.2).2
  choose wit hwit using hpick
  let negPairs : Finset (S × Fin m) :=
    Finset.univ.filter fun p : S × Fin m ↦ MvPolynomial.eval (wit p.1) (P p.2) < 0
  have hδ : ∃ δ : ℝ, 0 < δ ∧
      ∀ (γ : S) (i : Fin m), MvPolynomial.eval (wit γ) (P i) < 0 →
        δ < -MvPolynomial.eval (wit γ) (P i) := by
    by_cases hne : negPairs.Nonempty
    · obtain ⟨p₀, hp₀_mem, hp₀_min⟩ :=
        Finset.exists_min_image negPairs (fun p : S × Fin m ↦ -MvPolynomial.eval (wit p.1) (P p.2))
          hne
      have hneg : MvPolynomial.eval (wit p₀.1) (P p₀.2) < 0 := (Finset.mem_filter.mp hp₀_mem).2
      refine ⟨(-MvPolynomial.eval (wit p₀.1) (P p₀.2)) / 2, by linarith, fun γ i hlt ↦ ?_⟩
      have hmem : (γ, i) ∈ negPairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      have hle := hp₀_min (γ, i) hmem
      linarith
    · refine ⟨1, zero_lt_one, fun γ i hlt ↦ ?_⟩
      exact (hne ⟨(γ, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩).elim
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := hδ
  let Q : Fin m → MvPolynomial (Fin k) ℝ := fun i ↦ P i + MvPolynomial.C δ
  have hQ_deg : ∀ i, (Q i).totalDegree ≤ d := fun i ↦
    (MvPolynomial.totalDegree_add _ _).trans (max_le (hdeg i) (by simp))
  have hQ_eval : ∀ (γ : S) (i : Fin m),
      MvPolynomial.eval (wit γ) (Q i) ≠ 0 ∧
      decide (0 < MvPolynomial.eval (wit γ) (Q i)) = γ.1 i := fun γ i ↦ by
    have hev : MvPolynomial.eval (wit γ) (Q i) = MvPolynomial.eval (wit γ) (P i) + δ := by
      simp [Q]
    rw [hev, ← hwit γ i]
    by_cases hnn : 0 ≤ MvPolynomial.eval (wit γ) (P i)
    · have hpos : 0 < MvPolynomial.eval (wit γ) (P i) + δ := by linarith
      exact ⟨hpos.ne', by simp [hnn, hpos]⟩
    · have hlt : MvPolynomial.eval (wit γ) (P i) < 0 := not_le.mp hnn
      have hneg : MvPolynomial.eval (wit γ) (P i) + δ < 0 := by linarith [hδ_lt γ i hlt]
      exact ⟨hneg.ne, by simp [hnn, not_lt.mpr hneg.le]⟩
  have hsub : (S : Set (Fin m → Bool)) ⊆ MvPolynomial.strictBoolSignPatterns Q := fun γ hγ ↦ by
    rw [MvPolynomial.mem_strictBoolSignPatterns_iff]
    exact ⟨wit ⟨γ, hγ⟩, fun i ↦ (hQ_eval ⟨γ, hγ⟩ i).1, funext fun i ↦ (hQ_eval ⟨γ, hγ⟩ i).2⟩
  have hfin : Finite (MvPolynomial.strictBoolSignPatterns Q) := by
    have : Finite (MvPolynomial.strictSignPatterns Q) :=
      (MvPolynomial.strictSignPatterns_finite Q).to_subtype
    exact Finite.of_equiv _ (MvPolynomial.strictSignPatternsEquivBool Q)
  have hcard_le : S.card ≤ Nat.card (MvPolynomial.strictBoolSignPatterns Q) := by
    let φ : S → MvPolynomial.strictBoolSignPatterns Q := fun γ ↦ ⟨γ.1, hsub γ.2⟩
    have hφ : Function.Injective φ := fun a b h ↦
      Subtype.ext (congrArg (Subtype.val : MvPolynomial.strictBoolSignPatterns Q → _) h)
    simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective φ hφ
  rw [MvPolynomial.natCard_strictBoolSignPatterns] at hcard_le
  exact (Nat.cast_le.mpr hcard_le).trans
    (card_strictSignPatterns_le_sharp_warren hd hk hkm Q hQ_deg)

/-- Taking set complements preserves `HasVCDimLe`. -/
private lemma hasVCDimLe_compl {β : Type*} {𝒞 : Set (Set β)} {d : ℕ} (hvc : HasVCDimLe 𝒞 d) :
    HasVCDimLe (compl '' 𝒞) d := by
  intro S hS hshat
  refine hvc S hS fun T hTS ↦ ?_
  have hdiff : (S : Set β) \ T ⊆ (S : Set β) := Set.sdiff_subset
  obtain ⟨_, ⟨C, hC, rfl⟩, hSC⟩ := hshat hdiff
  refine ⟨C, hC, ?_⟩
  ext x
  have h1 := Set.ext_iff.mp hSC x
  simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff] at h1 ⊢
  tauto

/-- Elementary real inequality: if `2 ^ x ≤ A * x` with `A > 0` and `x > 0`, then
`x < 2 * logb 2 (2 * A)`. -/
private lemma lt_two_mul_logb_of_two_rpow_le {x A : ℝ} (hx : 0 < x) (hA : 0 < A)
    (hle : (2 : ℝ) ^ x ≤ A * x) :
    x < 2 * Real.logb 2 (2 * A) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : x * Real.log 2 ≤ Real.log A + Real.log x := by
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos two_pos x) hle
    rw [Real.log_rpow two_pos, Real.log_mul hA.ne' hx.ne'] at hlog
    exact hlog
  have h2 : Real.log ((Real.log 2 / 2) * x) ≤ (Real.log 2 / 2) * x - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_mul (by positivity) hx.ne'] at h2
  have h3 : (Real.log 2 / 2) * x ≤ Real.log (2 * A / (Real.exp 1 * Real.log 2)) := by
    have hlog_eq : Real.log (2 * A / (Real.exp 1 * Real.log 2)) =
        Real.log A - 1 - Real.log (Real.log 2 / 2) := by
      rw [Real.log_div (by positivity) (by positivity),
        Real.log_mul (Real.exp_ne_zero 1) hlog2_pos.ne', Real.log_exp,
        Real.log_mul two_ne_zero hA.ne', Real.log_div hlog2_pos.ne' two_ne_zero]; ring
    linarith
  have he_log2 : 1 < Real.exp 1 * Real.log 2 := by
    have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hl : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith
  have h4 : Real.log (2 * A / (Real.exp 1 * Real.log 2)) < Real.log (2 * A) := by
    refine Real.log_lt_log (by positivity) ?_; rw [div_lt_iff₀ (by positivity)]; nlinarith
  have h5 : (Real.log 2 / 2) * x < Real.log (2 * A) := lt_of_le_of_lt h3 h4
  rw [Real.logb]
  have h6 : x * Real.log 2 < 2 * Real.log (2 * A) := by linarith
  calc x = x * Real.log 2 / Real.log 2 := by field_simp [hlog2_pos.ne']
    _ < 2 * Real.log (2 * A) / Real.log 2 := div_lt_div_of_pos_right h6 hlog2_pos
    _ = 2 * (Real.log (2 * A) / Real.log 2) := by ring

/-- Non-strict half of Lemma 4.7 (`main.tex:988-994`). -/
private lemma warren_vc_dim_polynomials_nonneg {β : Type*} {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    (P : β → MvPolynomial (Fin k) ℝ) (hdeg : ∀ a, (P a).totalDegree ≤ ℓ) :
    HasVCDimLe {C : Set β | ∃ θ : Fin k → ℝ, C = {a | 0 ≤ MvPolynomial.eval θ (P a)}}
      ⌊2 * (k : ℝ) * Real.logb 2 (4 * Real.exp 1 * (ℓ : ℝ))⌋₊ := by
  classical
  set D : ℕ := ⌊2 * (k : ℝ) * Real.logb 2 (4 * Real.exp 1 * (ℓ : ℝ))⌋₊
  have hA_ge : (2 : ℝ) ≤ 4 * Real.exp 1 * (ℓ : ℝ) := by
    have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := Nat.one_le_cast.mpr hℓ
    nlinarith [Real.one_lt_exp_iff.mpr zero_lt_one]
  have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 (4 * Real.exp 1 * (ℓ : ℝ)) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity), Real.rpow_one]; exact hA_ge
  have hk_le_D : k ≤ D + 1 := by
    have h1 : (k : ℝ) ≤ 2 * (k : ℝ) * Real.logb 2 (4 * Real.exp 1 * (ℓ : ℝ)) := by
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; nlinarith
    have h2 : (k : ℝ) < (D : ℝ) + 1 := lt_of_le_of_lt h1 (Nat.lt_floor_add_one _)
    exact_mod_cast h2.le
  intro S hS hshat
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let Q : Fin S.card → MvPolynomial (Fin k) ℝ := fun i ↦ P (e i).1
  have hall : ∀ γ : Fin S.card → Bool,
      ∃ θ : Fin k → ℝ, ∀ i : Fin S.card, decide (0 ≤ MvPolynomial.eval θ (Q i)) = γ i := fun γ ↦ by
    let T : Set β := {a | ∃ h : a ∈ (S : Set β), γ (e.symm ⟨a, h⟩) = true}
    obtain ⟨C, ⟨θ, rfl⟩, hSC⟩ := hshat (fun _ ⟨h, _⟩ ↦ h : T ⊆ (S : Set β))
    refine ⟨θ, fun i ↦ ?_⟩
    have hiS : (e i).1 ∈ (S : Set β) := (e i).2
    have hmem : (e i).1 ∈ (S : Set β) ∩ {a | 0 ≤ MvPolynomial.eval θ (P a)} ↔
        (e i).1 ∈ T := by rw [hSC]
    have hlhs : ((e i).1 ∈ (S : Set β) ∩ {a | 0 ≤ MvPolynomial.eval θ (P a)}) ↔
        0 ≤ MvPolynomial.eval θ (Q i) := by simp [Q, hiS]
    have hrhs : ((e i).1 ∈ T) ↔ γ i = true :=
      ⟨fun ⟨_, hg⟩ ↦ by simpa using hg, fun hg ↦ ⟨hiS, by simpa using hg⟩⟩
    have hiff : 0 ≤ MvPolynomial.eval θ (Q i) ↔ γ i = true := hlhs.symm.trans (hmem.trans hrhs)
    cases hγ : γ i <;> simp_all
  have hbd_raw := card_nonneg_boolSignPatterns_le_warren hℓ hk (hS ▸ hk_le_D) Q (fun i ↦ hdeg _)
  dsimp only at hbd_raw
  have hbd : (2 : ℝ) ^ S.card ≤ (2 * Real.exp 1 * (ℓ : ℝ) * (S.card : ℝ) / (k : ℝ)) ^ k := by
    have hfilt : (Finset.univ.filter fun γ : Fin S.card → Bool ↦
        ∃ θ : Fin k → ℝ, ∀ i : Fin S.card, decide (0 ≤ MvPolynomial.eval θ (Q i)) = γ i) =
        Finset.univ := Finset.eq_univ_iff_forall.mpr fun γ ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ γ, hall γ⟩
    have hnat : (Finset.univ.filter fun γ : Fin S.card → Bool ↦
        ∃ θ : Fin k → ℝ, ∀ i : Fin S.card, decide (0 ≤ MvPolynomial.eval θ (Q i)) = γ i).card =
        2 ^ S.card := by
      rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hcard_eq : (2 : ℝ) ^ S.card = ((Finset.univ.filter fun γ : Fin S.card → Bool ↦
        ∃ θ : Fin k → ℝ, ∀ i : Fin S.card, decide (0 ≤ MvPolynomial.eval θ (Q i)) = γ i).card :
        ℝ) := by exact_mod_cast hnat.symm
    rw [hcard_eq]; convert hbd_raw using 2; congr 1; ext γ; simp
  set B : ℝ := 2 * Real.exp 1 * (ℓ : ℝ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (by omega : 0 < S.card)
  have hB_pos : 0 < B := by positivity
  set x : ℝ := (S.card : ℝ) / (k : ℝ)
  have hx_pos : 0 < x := div_pos hm_pos hk_pos
  have h2x : (2 : ℝ) ^ x ≤ B * x := by
    have hpow : ((2 : ℝ) ^ x) ^ (k : ℝ) ≤ (B * x) ^ (k : ℝ) := by
      rw [← Real.rpow_mul zero_le_two, show x * (k : ℝ) = (S.card : ℝ) by
        dsimp only [x]; field_simp [hk_pos.ne'], Real.rpow_natCast, Real.rpow_natCast]
      simpa [x, B, mul_div_assoc] using hbd
    have hroot := Real.rpow_le_rpow (Real.rpow_nonneg (Real.rpow_nonneg zero_le_two x) (k : ℝ))
      hpow (inv_nonneg.mpr hk_pos.le)
    rw [← Real.rpow_mul (Real.rpow_nonneg zero_le_two _),
      ← Real.rpow_mul (mul_nonneg hB_pos.le hx_pos.le),
      mul_inv_cancel₀ hk_pos.ne', Real.rpow_one, Real.rpow_one] at hroot
    exact hroot
  have hlt := lt_two_mul_logb_of_two_rpow_le hx_pos hB_pos h2x
  have hm_lt : (S.card : ℝ) < 2 * (k : ℝ) * Real.logb 2 (2 * B) := by
    have hmul := mul_lt_mul_of_pos_left hlt hk_pos
    have hkx : (k : ℝ) * x = (S.card : ℝ) := by dsimp only [x]; field_simp [hk_pos.ne']
    linarith
  have hD_lt : 2 * (k : ℝ) * Real.logb 2 (4 * Real.exp 1 * (ℓ : ℝ)) < (S.card : ℝ) := by
    rw [hS]; push_cast
    exact Nat.lt_floor_add_one (2 * (k : ℝ) * Real.logb 2 (4 * Real.exp 1 * (ℓ : ℝ)))
  rw [show 2 * B = 4 * Real.exp 1 * (ℓ : ℝ) by dsimp only [B]; ring] at hm_lt
  linarith

/-- **Lemma 4.7 (`main.tex:988-994`, general degree `ℓ`, parameterized family form)**:
any family of sets `{ {a | 0 ≤ eval θ (P a)} | θ : Fin k → ℝ }` where each `P a` is a real
polynomial of total degree at most `ℓ ≥ 1` in `k ≥ 1` variables has VC dimension at most
`⌊2 * k * log_2 (4 * e * ℓ)⌋₊`. The same bound holds for strict inequalities `0 < eval θ (P a)`. -/
theorem warren_vc_dim_polynomials {β : Type*} {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    (P : β → MvPolynomial (Fin k) ℝ) (hdeg : ∀ a, (P a).totalDegree ≤ ℓ) :
    HasVCDimLe {C : Set β | ∃ θ : Fin k → ℝ, C = {a | 0 ≤ MvPolynomial.eval θ (P a)}}
      ⌊2 * (k : ℝ) * Real.logb 2 (4 * Real.exp 1 * (ℓ : ℝ))⌋₊ ∧
    HasVCDimLe {C : Set β | ∃ θ : Fin k → ℝ, C = {a | 0 < MvPolynomial.eval θ (P a)}}
      ⌊2 * (k : ℝ) * Real.logb 2 (4 * Real.exp 1 * (ℓ : ℝ))⌋₊ := by
  refine ⟨warren_vc_dim_polynomials_nonneg hk hℓ P hdeg, ?_⟩
  refine (hasVCDimLe_compl (warren_vc_dim_polynomials_nonneg hk hℓ (fun a ↦ -P a) fun a ↦
    (totalDegree_neg_le (P a)).trans (hdeg a))).mono_left ?_
  rintro _ ⟨θ, rfl⟩
  exact ⟨{a | 0 ≤ MvPolynomial.eval θ (-P a)}, ⟨θ, rfl⟩, by
    ext a; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, map_neg, Left.nonneg_neg_iff, not_le]⟩

/-- Quadratic specialization (`ℓ = 2`) of Warren's Lemma (`main.tex:1005`):
for quadratic polynomials in `k ≥ 1` variables, the VC dimension is at most `9 * k`. -/
theorem warren_vc_dim_quadratic {β : Type*} {k : ℕ} (hk : 1 ≤ k)
    (P : β → MvPolynomial (Fin k) ℝ) (hdeg : ∀ a, (P a).totalDegree ≤ 2) :
    HasVCDimLe {C : Set β | ∃ θ : Fin k → ℝ, C = {a | 0 ≤ MvPolynomial.eval θ (P a)}} (9 * k) ∧
    HasVCDimLe {C : Set β | ∃ θ : Fin k → ℝ, C = {a | 0 < MvPolynomial.eval θ (P a)}} (9 * k) := by
  have h := warren_vc_dim_polynomials hk (by decide : 1 ≤ 2) P hdeg
  have hle : ⌊2 * (k : ℝ) * Real.logb 2 (4 * Real.exp 1 * ((2 : ℕ) : ℝ))⌋₊ ≤ 9 * k := by
    refine Nat.floor_le_of_le ?_
    have hlog : Real.logb 2 (4 * Real.exp 1 * (2 : ℝ)) ≤ 9 / 2 := by
      rw [Real.logb_le_iff_le_rpow one_lt_two (by positivity)]
      have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      have hsq : (4 * Real.exp 1 * (2 : ℝ)) ^ (2 : ℕ) ≤ ((2 : ℝ) ^ (9 / 2 : ℝ)) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (9 / 2 : ℝ)) 2, ← Real.rpow_mul zero_le_two]
        norm_num; nlinarith [Real.exp_pos 1]
      have h1 : 0 ≤ 4 * Real.exp 1 * (2 : ℝ) := by positivity
      have h2 : 0 ≤ (2 : ℝ) ^ (9 / 2 : ℝ) := by positivity
      nlinarith [sq_nonneg (4 * Real.exp 1 * (2 : ℝ) - (2 : ℝ) ^ (9 / 2 : ℝ))]
    simp only [Nat.cast_ofNat, Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ))).trans_eq
      (by ring)
  exact ⟨h.1.mono_dim hle, h.2.mono_dim hle⟩

end WarrenVC

end Papers.arxiv_2402_08288
