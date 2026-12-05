module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenrui Yu, Qiongxiu Li, Milan
   Lopuhaä-Zwakenberg, Mads Græsbøll Christensen, Richard Heusdens, "Provable Privacy Advantages
   of Decentralized Federated Learning via Distributed Optimization", arXiv:2407.09324 (v1),
   https://arxiv.org/abs/2407.09324v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2407_09324.Protocol

import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Probability.Independence.Integration

/-!
# Honest-Edge Hilbert Space Decomposition for Gaussian Perturbations

Constructs the orthogonal decomposition of honest-edge auxiliary noise vectors into antisymmetric
(difference) and symmetric parts, the incidence operator onto honest vertices, and the orthogonal
complement of component-constant gradient vectors supporting Theorem 1(b) (`\label{thm_pas2}` and
`\label{pf.thm_pas2}`) from `main.tex` under standard Lean axioms.

## Source correspondence

* `\label{thm_pas2}` `(b)` / `\label{pf.thm_pas2}` / `\label{rm.graNoisy}`
  (`main.tex:398-426, 751-760`): `honestEdgeEquiv`, `EhSpace`, `VhSpace`, `ehVecOfDir`,
  `hasLaw_ehVecOfDir_stdGaussian`, `ehDiffSubspace`, `ehSymSubspace`, `ehDiff_orthogonal_ehSym`,
  `ehDiffFromProj`, `ehDiffFromProj_eq`, `ehSymInc`, `rNode_eq_ehSymInc_add_diff`,
  `ehConstSubspace`, `range_ehSymInc_eq_orthogonal`, `ehSymRestriction`, `ehSymPerpEquiv`,
  `ehCompSumsOfK`, `ehKOfCompSums`, `ehKOfCompSums_compSumsOfK_eq_proj`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace Papers.arxiv_2407_09324

section HonestEdgeSpace

/-- Directed edges (`G.Dart`) with both endpoints in `honest` oriented from smaller to larger
vertex. -/
abbrev HonestPosEdge {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (honest : Finset V) : Type _ :=
  { e : G.Dart // e ∈ honestEdges G honest ∧ e.fst < e.snd }

/-- Directed edges (`G.Dart`) with both endpoints in `honest`. -/
abbrev HonestEdge {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (honest : Finset V) : Type _ :=
  { e : G.Dart // e ∈ honestEdges G honest }

/-- Equivalence pairing oriented honest edges and a direction bit with all directed honest
edges. -/
def honestEdgeEquiv {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (honest : Finset V) :
    (HonestPosEdge G honest × Bool) ≃ HonestEdge G honest where
  toFun p := if p.2 then ⟨p.1.1.symm, by
      rw [mem_honestEdges]
      have h := (mem_honestEdges G honest).mp p.1.2.1
      exact ⟨h.2, h.1⟩⟩
    else ⟨p.1.1, p.1.2.1⟩
  invFun e := if h : e.1.fst < e.1.snd then (⟨e.1, e.2, h⟩, false)
    else (⟨e.1.symm, by
        rw [mem_honestEdges]
        have hm := (mem_honestEdges G honest).mp e.2
        exact ⟨hm.2, hm.1⟩,
        lt_of_le_of_ne (not_lt.mp h) (G.ne_of_adj e.1.adj).symm⟩, true)
  left_inv p := by
    rcases p with ⟨⟨e, he, hlt⟩, b⟩
    rcases b with _ | _
    · dsimp only
      simp only [Bool.false_eq_true, ↓reduceIte]
      simp only [hlt, ↓reduceDIte]
    · dsimp only
      simp only [↓reduceIte]
      have hnot : ¬e.symm.fst < e.symm.snd := not_lt.mpr hlt.le
      simp only [hnot, ↓reduceDIte]
      exact Prod.ext (Subtype.ext (SimpleGraph.Dart.symm_symm e)) rfl
  right_inv e := by
    dsimp only
    by_cases h : e.1.fst < e.1.snd
    · simp only [h, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
    · simp only [h, ↓reduceDIte, ↓reduceIte]
      exact Subtype.ext (SimpleGraph.Dart.symm_symm e.1)

/-- Directed edge extracted from `(e, dir)` via `honestEdgeEquiv`. -/
def honestEdgeToDir {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (honest : Finset V) (p : HonestPosEdge G honest × Bool) : G.Dart :=
  (honestEdgeEquiv G honest p).1

/-- Definition of `honestEdgeToDir`. -/
theorem honestEdgeToDir_def {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (honest : Finset V) :
    honestEdgeToDir G honest = fun p ↦ (honestEdgeEquiv G honest p).1 := by rfl

/-- Injectivity of `honestEdgeToDir`. -/
theorem honestEdgeToDir_injective {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (honest : Finset V) :
    Function.Injective (honestEdgeToDir G honest) := fun _ _ h ↦
  (honestEdgeEquiv G honest).injective (Subtype.ext h)

/-- Euclidean space indexing `Fin u` coordinates along all directed honest edges. -/
abbrev EhSpace {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (honest : Finset V) (u : ℕ) : Type _ :=
  EuclideanSpace ℝ ((HonestPosEdge G honest × Bool) × Fin u)

/-- Euclidean space indexing `Fin u` coordinates at all honest vertices. -/
abbrev VhSpace {V : Type*} (honest : Finset V) (u : ℕ) : Type _ :=
  EuclideanSpace ℝ ({ j : V // j ∈ honest } × Fin u)

/-- Reindexing an edge vector field into `EhSpace G honest u`. -/
def ehVecOfDir {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (honest : Finset V) {u : ℕ}
    (z : G.Dart → EuclideanSpace ℝ (Fin u)) : EhSpace G honest u :=
  WithLp.toLp 2 fun p ↦ z (honestEdgeToDir G honest p.1) p.2

/-- Definition of `ehVecOfDir`. -/
theorem ehVecOfDir_def {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (honest : Finset V) {u : ℕ} :
    ehVecOfDir G honest (u := u) =
      fun z ↦ WithLp.toLp 2 fun p ↦ z (honestEdgeToDir G honest p.1) p.2 := by rfl

/-- Coordinate evaluation of `ehVecOfDir`. -/
@[simp] theorem ehVecOfDir_apply {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (honest : Finset V) {u : ℕ}
    (z : G.Dart → EuclideanSpace ℝ (Fin u)) (p : (HonestPosEdge G honest × Bool) × Fin u) :
    ehVecOfDir G honest z p = z (honestEdgeToDir G honest p.1) p.2 := by rfl

/-- Measurability of `ehVecOfDir`. -/
@[fun_prop] theorem measurable_ehVecOfDir {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (honest : Finset V) {u : ℕ} :
    Measurable (ehVecOfDir G honest (u := u)) := by
  rw [ehVecOfDir_def]
  exact (PiLp.continuous_toLp 2
      (fun _ : (HonestPosEdge G honest × Bool) × Fin u ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun p ↦ (continuous_apply p.2 |>.comp (PiLp.continuous_ofLp 2
      (fun _ : Fin u ↦ ℝ))).measurable.comp (measurable_pi_apply (honestEdgeToDir G honest p.1)))

/-- Independent standard Gaussian vectors along directed edges yield a standard Gaussian vector
in `EhSpace G honest u`. -/
theorem hasLaw_ehVecOfDir_stdGaussian {Ω V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (honest : Finset V) {u : ℕ} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Z_unit : Ω → G.Dart → EuclideanSpace ℝ (Fin u)}
    (hZ_meas : Measurable Z_unit)
    (hZ_indep : iIndepFun (fun e ω ↦ Z_unit ω e) P)
    (hZ_law : ∀ e : G.Dart,
      HasLaw (fun ω ↦ Z_unit ω e) (stdGaussian (EuclideanSpace ℝ (Fin u))) P) :
    HasLaw (fun ω ↦ ehVecOfDir G honest (Z_unit ω)) (stdGaussian (EhSpace G honest u)) P := by
  have hmeas : Measurable fun ω ↦ ehVecOfDir G honest (Z_unit ω) :=
    (measurable_ehVecOfDir G honest).comp hZ_meas
  refine ⟨hmeas.aemeasurable, Measure.ext_of_charFun (funext fun t ↦ ?_)⟩
  have hchar_meas : Measurable fun x : EhSpace G honest u ↦
      Complex.exp ((⟪x, t⟫ : ℝ) * Complex.I) :=
    Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp
        (continuous_id.inner continuous_const).measurable).mul measurable_const)
  rw [charFun_stdGaussian, charFun_apply, integral_map hmeas.aemeasurable
    hchar_meas.aestronglyMeasurable]
  let tq : (HonestPosEdge G honest × Bool) → EuclideanSpace ℝ (Fin u) :=
    fun q ↦ WithLp.toLp 2 fun k : Fin u ↦ t (q, k)
  have hinner : ∀ ω, (⟪ehVecOfDir G honest (Z_unit ω), t⟫ : ℝ) * Complex.I =
      ∑ q : HonestPosEdge G honest × Bool,
        (⟪Z_unit ω (honestEdgeToDir G honest q), tq q⟫ : ℝ) * Complex.I := fun ω ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ehVecOfDir_apply, tq]
    rw [Fintype.sum_prod_type (f := fun p : (HonestPosEdge G honest × Bool) × Fin u ↦
      t.ofLp p * (Z_unit ω (honestEdgeToDir G honest p.1)).ofLp p.2)]
    push_cast
    rw [Finset.sum_mul]
  simp_rw [hinner, Complex.exp_sum]
  have hind_q : iIndepFun (fun q ω ↦ Z_unit ω (honestEdgeToDir G honest q)) P :=
    hZ_indep.precomp (honestEdgeToDir_injective G honest)
  have hq_meas : ∀ q : HonestPosEdge G honest × Bool,
      AEStronglyMeasurable
        (fun x : EuclideanSpace ℝ (Fin u) ↦ Complex.exp ((⟪x, tq q⟫ : ℝ) * Complex.I))
        (P.map fun ω ↦ Z_unit ω (honestEdgeToDir G honest q)) := fun q ↦
    (Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp
        (continuous_id.inner continuous_const).measurable).mul measurable_const)
      ).aestronglyMeasurable
  have hint_prod := hind_q.integral_fun_prod_comp (fun q ↦
      ((measurable_pi_apply (honestEdgeToDir G honest q)).comp hZ_meas).aemeasurable) hq_meas
  rw [hint_prod]
  have hfac : ∀ q : HonestPosEdge G honest × Bool,
      ∫ ω, Complex.exp ((⟪Z_unit ω (honestEdgeToDir G honest q), tq q⟫ : ℝ) * Complex.I) ∂P =
        Complex.exp (-‖tq q‖ ^ 2 / 2) := fun q ↦ by
    have hlaw := hZ_law (honestEdgeToDir G honest q)
    rw [← integral_map hlaw.aemeasurable (hq_meas q),
      hlaw.map_eq, ← charFun_apply, charFun_stdGaussian]
  simp_rw [hfac, ← Complex.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib]
  congr 1; congr 1; congr 1
  have hnorm_sq : ‖t‖ ^ 2 = ∑ q : HonestPosEdge G honest × Bool, ‖tq q‖ ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq, tq]
    rw [Fintype.sum_prod_type]
  exact_mod_cast hnorm_sq.symm

end HonestEdgeSpace

section OrthogonalSubspaces

/-- Antisymmetric subspace of `EhSpace G honest u` (`z(e, false) + z(e, true) = 0`). -/
def ehDiffSubspace {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (honest : Finset V) (u : ℕ) : Submodule ℝ (EhSpace G honest u) where
  carrier := { x | ∀ e k, x ((e, false), k) + x ((e, true), k) = 0 }
  add_mem' hx hy e k := by
    simp only [PiLp.add_apply]
    linarith [hx e k, hy e k]
  zero_mem' e k := by simp
  smul_mem' c x hx e k := by
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [← mul_add, hx e k, mul_zero]

/-- Membership characterization for `ehDiffSubspace`. -/
@[simp] theorem mem_ehDiffSubspace_iff {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (honest : Finset V) {u : ℕ}
    (x : EhSpace G honest u) :
    x ∈ ehDiffSubspace G honest u ↔ ∀ e k, x ((e, false), k) + x ((e, true), k) = 0 := Iff.rfl

/-- Symmetric subspace of `EhSpace G honest u` (`z(e, false) = z(e, true)`). -/
def ehSymSubspace {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (honest : Finset V) (u : ℕ) : Submodule ℝ (EhSpace G honest u) where
  carrier := { x | ∀ e k, x ((e, false), k) = x ((e, true), k) }
  add_mem' hx hy e k := by simp [hx e k, hy e k]
  zero_mem' e k := by simp
  smul_mem' c x hx e k := by simp [hx e k]

/-- Membership characterization for `ehSymSubspace`. -/
@[simp] theorem mem_ehSymSubspace_iff {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (honest : Finset V) {u : ℕ}
    (x : EhSpace G honest u) :
    x ∈ ehSymSubspace G honest u ↔ ∀ e k, x ((e, false), k) = x ((e, true), k) := Iff.rfl

/-- `ehDiffSubspace` and `ehSymSubspace` are mutually orthogonal submodules. -/
theorem ehDiff_orthogonal_ehSym {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (honest : Finset V) (u : ℕ) :
    ehDiffSubspace G honest u ⟂ ehSymSubspace G honest u := by
  intro x hx y hy
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  rw [Fintype.sum_bool, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hd := (mem_ehDiffSubspace_iff G honest x).mp hx e k
  have hs := (mem_ehSymSubspace_iff G honest y).mp hy e k
  rw [← hs, ← add_mul, add_comm, hd, zero_mul]

private lemma ehDiff_add_ehSym_eq {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (honest : Finset V) {u : ℕ} (x : EhSpace G honest u) :
    let xd : EhSpace G honest u := WithLp.toLp 2 fun p ↦
      (1 / 2 : ℝ) * (x ((p.1.1, p.1.2), p.2) - x ((p.1.1, !p.1.2), p.2))
    let xs : EhSpace G honest u := WithLp.toLp 2 fun p ↦
      (1 / 2 : ℝ) * (x ((p.1.1, p.1.2), p.2) + x ((p.1.1, !p.1.2), p.2))
    xd ∈ ehDiffSubspace G honest u ∧ xs ∈ ehSymSubspace G honest u ∧ xd + xs = x := by
  intro xd xs
  refine ⟨fun e k ↦ ?_, fun e k ↦ ?_, ?_⟩
  · dsimp [xd]; simp only [Bool.not_false, Bool.not_true]; ring
  · dsimp [xs]; simp only [Bool.not_false, Bool.not_true]; ring
  · ext ⟨⟨e, b⟩, k⟩; dsimp [xd, xs]; ring

/-- Closed-form coordinate evaluation of the orthogonal projection onto `ehSymSubspace`. -/
theorem ehSym_proj_apply {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (honest : Finset V) {u : ℕ} (x : EhSpace G honest u)
    (e : HonestPosEdge G honest) (b : Bool) (k : Fin u) :
    ((ehSymSubspace G honest u).orthogonalProjectionOnto x : EhSpace G honest u) ((e, b), k) =
      (1 / 2 : ℝ) * (x ((e, false), k) + x ((e, true), k)) := by
  obtain ⟨hxd, hxs, hsum⟩ := ehDiff_add_ehSym_eq G honest x
  set xs : EhSpace G honest u := WithLp.toLp 2 fun p ↦
    (1 / 2 : ℝ) * (x ((p.1.1, p.1.2), p.2) + x ((p.1.1, !p.1.2), p.2))
  set xd : EhSpace G honest u := WithLp.toLp 2 fun p ↦
    (1 / 2 : ℝ) * (x ((p.1.1, p.1.2), p.2) - x ((p.1.1, !p.1.2), p.2))
  have hperp : xd ∈ (ehSymSubspace G honest u)ᗮ := fun y hy ↦
    ehDiff_orthogonal_ehSym G honest u hxd y hy
  have hproj : (ehSymSubspace G honest u).starProjection x = xs :=
    Submodule.eq_starProjection_of_mem_orthogonal' hxs hperp (by rw [← hsum, add_comm])
  change ((ehSymSubspace G honest u).starProjection x) ((e, b), k) = _
  rw [hproj]; dsimp only [xs]; cases b <;> simp [add_comm]

/-- Closed-form coordinate evaluation of the orthogonal projection onto `ehDiffSubspace`. -/
theorem ehDiff_proj_apply {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (honest : Finset V) {u : ℕ} (x : EhSpace G honest u)
    (e : HonestPosEdge G honest) (b : Bool) (k : Fin u) :
    ((ehDiffSubspace G honest u).orthogonalProjectionOnto x : EhSpace G honest u) ((e, b), k) =
      (1 / 2 : ℝ) * (x ((e, b), k) - x ((e, !b), k)) := by
  obtain ⟨hxd, hxs, hsum⟩ := ehDiff_add_ehSym_eq G honest x
  set xd : EhSpace G honest u := WithLp.toLp 2 fun p ↦
    (1 / 2 : ℝ) * (x ((p.1.1, p.1.2), p.2) - x ((p.1.1, !p.1.2), p.2))
  set xs : EhSpace G honest u := WithLp.toLp 2 fun p ↦
    (1 / 2 : ℝ) * (x ((p.1.1, p.1.2), p.2) + x ((p.1.1, !p.1.2), p.2))
  have hperp : xs ∈ (ehDiffSubspace G honest u)ᗮ := fun y hy ↦ by
    rw [real_inner_comm]; exact ehDiff_orthogonal_ehSym G honest u hy xs hxs
  have hproj : (ehDiffSubspace G honest u).starProjection x = xd :=
    Submodule.eq_starProjection_of_mem_orthogonal' hxd hperp hsum.symm
  change ((ehDiffSubspace G honest u).starProjection x) ((e, b), k) = _
  rw [hproj]

/-- Reconstruction of edge differences `z(e) - z(e.symm)` from the projection onto
`ehDiffSubspace`. -/
def ehDiffFromProj {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (honest : Finset V) {u : ℕ}
    (xd : ehDiffSubspace G honest u) (e : HonestEdge G honest) : EuclideanSpace ℝ (Fin u) :=
  let q := (honestEdgeEquiv G honest).symm e
  WithLp.toLp 2 fun k ↦ (2 : ℝ) * xd.1 (q, k)

/-- Definition of `ehDiffFromProj`. -/
theorem ehDiffFromProj_def {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (honest : Finset V) {u : ℕ} :
    ehDiffFromProj G honest (u := u) = fun xd e ↦
      WithLp.toLp 2 fun k ↦ (2 : ℝ) * xd.1 ((honestEdgeEquiv G honest).symm e, k) := by rfl

/-- Measurability of `ehDiffFromProj`. -/
@[fun_prop] theorem measurable_ehDiffFromProj {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (honest : Finset V) {u : ℕ} :
    Measurable (ehDiffFromProj G honest (u := u)) := by
  rw [ehDiffFromProj_def]
  refine measurable_pi_iff.mpr fun e ↦ (PiLp.continuous_toLp 2 (fun _ : Fin u ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun k ↦ ?_)
  exact measurable_const.mul ((continuous_apply ((honestEdgeEquiv G honest).symm e, k) |>.comp
    (PiLp.continuous_ofLp 2 (fun _ : (HonestPosEdge G honest × Bool) × Fin u ↦ ℝ))).measurable.comp
      continuous_subtype_val.measurable)

/-- Correctness of `ehDiffFromProj`: recovers `z e - z e.symm` from the projection onto
`ehDiffSubspace`. -/
theorem ehDiffFromProj_eq {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (honest : Finset V) {u : ℕ}
    (z : G.Dart → EuclideanSpace ℝ (Fin u)) (e : HonestEdge G honest) :
    ehDiffFromProj G honest ((ehDiffSubspace G honest u).orthogonalProjectionOnto
      (ehVecOfDir G honest z)) e = z e.1 - z e.1.symm := by
  ext k; dsimp only [ehDiffFromProj]
  set q := (honestEdgeEquiv G honest).symm e
  have hq_pair : q = (q.1, q.2) := rfl
  nth_rw 1 [hq_pair]
  rw [ehDiff_proj_apply]
  have hq : honestEdgeToDir G honest (q.1, q.2) = e.1 := by
    simp [q, honestEdgeToDir, (honestEdgeEquiv G honest).apply_symm_apply e]
  have hq' : honestEdgeToDir G honest (q.1, !q.2) = e.1.symm := by
    have hsw : honestEdgeEquiv G honest (q.1, !q.2) =
        ⟨(honestEdgeEquiv G honest q).1.symm, by
          rw [mem_honestEdges]
          have hm := (mem_honestEdges G honest).mp ((honestEdgeEquiv G honest q).2)
          exact ⟨hm.2, hm.1⟩⟩ := by
      rcases q with ⟨ep, b⟩; cases b
      · rfl
      · exact Subtype.ext (SimpleGraph.Dart.symm_symm ep.1).symm
    have hsw' := congrArg Subtype.val hsw
    rw [(honestEdgeEquiv G honest).apply_symm_apply e] at hsw'
    exact hsw'
  simp only [ehVecOfDir_apply, PiLp.sub_apply, hq, hq']
  ring

end OrthogonalSubspaces

section IncidenceAndKernel

/-- Signed incidence operator mapping symmetric honest-edge noise to vertex sums in `VhSpace`. -/
def ehSymInc {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (honest : Finset V) (u : ℕ) :
    ehSymSubspace G honest u →ₗ[ℝ] VhSpace honest u where
  toFun y := WithLp.toLp 2 fun jc ↦ ∑ k ∈ honestNeighbors G honest jc.1.1,
    if hk : G.Adj jc.1.1 k ∧ k ∈ honest then
      let e : HonestEdge G honest :=
        ⟨⟨(jc.1.1, k), hk.1⟩, (mem_honestEdges G honest).mpr ⟨jc.1.2, hk.2⟩⟩
      edgeSign jc.1.1 k * y.1 ((((honestEdgeEquiv G honest).symm e).1, false), jc.2)
    else 0
  map_add' y₁ y₂ := by
    ext ⟨j, c⟩
    simp only [PiLp.add_apply, Submodule.coe_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> [ring; simp]
  map_smul' r y := by
    ext ⟨j, c⟩
    simp only [PiLp.smul_apply, Submodule.coe_smul, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> [ring; simp]

/-- Coordinate evaluation of `ehSymInc`. -/
@[simp] theorem ehSymInc_apply {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (honest : Finset V) (u : ℕ) (y : ehSymSubspace G honest u)
    (j : { j : V // j ∈ honest }) (c : Fin u) :
    ehSymInc G honest u y (j, c) = ∑ k ∈ honestNeighbors G honest j.1,
      if hk : G.Adj j.1 k ∧ k ∈ honest then
        let e : HonestEdge G honest :=
          ⟨⟨(j.1, k), hk.1⟩, (mem_honestEdges G honest).mpr ⟨j.2, hk.2⟩⟩
        edgeSign j.1 k * y.1 ((((honestEdgeEquiv G honest).symm e).1, false), c)
      else 0 := by rfl

/-- Decomposition of the vertex-wise honest noise sum into the image of `ehSymInc` on the
symmetric projection plus the antisymmetric difference contribution. -/
theorem rNode_eq_ehSymInc_add_diff {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (honest : Finset V) {u : ℕ}
    (z : G.Dart → EuclideanSpace ℝ (Fin u)) (j : { j : V // j ∈ honest }) (c : Fin u) :
    (∑ k ∈ honestNeighbors G honest j.1,
        edgeSign j.1 k •
          (if hk : G.Adj j.1 k then z ⟨(j.1, k), hk⟩ else 0)) c =
      ehSymInc G honest u ((ehSymSubspace G honest u).orthogonalProjectionOnto
        (ehVecOfDir G honest z)) (j, c) +
      (1 / 2 : ℝ) * ∑ k ∈ honestNeighbors G honest j.1,
        if hk : G.Adj j.1 k ∧ k ∈ honest then
          edgeSign j.1 k * (z ⟨(j.1, k), hk.1⟩ c - z ⟨(k, j.1), G.adj_symm hk.1⟩ c)
        else 0 := by
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [ehSymInc_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hnb := (mem_honestNeighbors G honest).mp hk
  simp only [PiLp.smul_apply, smul_eq_mul, hnb.1, hnb.2, and_self, ↓reduceDIte]
  set e : HonestEdge G honest :=
    ⟨⟨(j.1, k), hnb.1⟩, (mem_honestEdges G honest).mpr ⟨j.2, hnb.2⟩⟩
  set q := (honestEdgeEquiv G honest).symm e
  rw [ehSym_proj_apply]
  have heq_e : honestEdgeEquiv G honest q = e := (honestEdgeEquiv G honest).apply_symm_apply e
  have hfalse : honestEdgeToDir G honest (q.1, false) =
      if q.2 then e.1.symm else e.1 := by
    rcases hqb : q.2 with _ | _
    · have hq : (q.1, false) = q := Prod.ext rfl hqb.symm
      simp only [Bool.false_eq_true, ↓reduceIte, honestEdgeToDir, hq, heq_e]
    · have hq : q = (q.1, true) := Prod.ext rfl hqb
      have hqt : honestEdgeEquiv G honest (q.1, true) = e := hq ▸ heq_e
      have hsw : honestEdgeToDir G honest (q.1, false) =
          (honestEdgeEquiv G honest (q.1, true)).1.symm := by
        simp [honestEdgeToDir, honestEdgeEquiv]
      simp only [↓reduceIte, hsw, hqt]
  have htrue : honestEdgeToDir G honest (q.1, true) =
      if q.2 then e.1 else e.1.symm := by
    rcases hqb : q.2 with _ | _
    · have hq : q = (q.1, false) := Prod.ext rfl hqb
      have hqf : honestEdgeEquiv G honest (q.1, false) = e := hq ▸ heq_e
      have hsw : honestEdgeToDir G honest (q.1, true) =
          (honestEdgeEquiv G honest (q.1, false)).1.symm := by
        simp [honestEdgeToDir, honestEdgeEquiv]
      simp only [Bool.false_eq_true, ↓reduceIte, hsw, hqf]
    · have hq : (q.1, true) = q := Prod.ext rfl hqb.symm
      simp only [↓reduceIte, honestEdgeToDir, hq, heq_e]
  simp only [ehVecOfDir_apply, hfalse, htrue]
  rcases q.2 with _ | _ <;>
    simp only [Bool.false_eq_true, ↓reduceIte, e, SimpleGraph.Dart.symm_mk,
      Prod.swap_prod_mk] <;> ring

private def honestEdgeSigmaEquiv {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (honest : Finset V) :
    HonestEdge G honest ≃ Σ j : { j : V // j ∈ honest },
      { k : V // k ∈ honestNeighbors G honest j.1 } where
  toFun e := ⟨⟨e.1.fst, ((mem_honestEdges G honest).mp e.2).1⟩,
    ⟨e.1.snd, (mem_honestNeighbors G honest).mpr
      ⟨e.1.adj, ((mem_honestEdges G honest).mp e.2).2⟩⟩⟩
  invFun p := ⟨⟨(p.1.1, p.2.1), ((mem_honestNeighbors G honest).mp p.2.2).1⟩,
    (mem_honestEdges G honest).mpr ⟨p.1.2, ((mem_honestNeighbors G honest).mp p.2.2).2⟩⟩
  left_inv e := by ext <;> rfl
  right_inv p := by rcases p with ⟨⟨j, hj⟩, ⟨k, hk⟩⟩; rfl

/-- Subspace of `VhSpace honest u` consisting of vectors constant on each connected component
of `honestSubgraph G honest`. -/
def ehConstSubspace {V : Type*} (G : SimpleGraph V) (honest : Finset V) (u : ℕ) :
    Submodule ℝ (VhSpace honest u) where
  carrier := { y | ∀ (j₁ j₂ : { j : V // j ∈ honest }),
    (honestSubgraph G honest).Adj j₁ j₂ → ∀ c : Fin u, y (j₁, c) = y (j₂, c) }
  add_mem' hy₁ hy₂ j₁ j₂ hadj c := by simp [hy₁ j₁ j₂ hadj c, hy₂ j₁ j₂ hadj c]
  zero_mem' _ _ _ _ := by simp
  smul_mem' r y hy j₁ j₂ hadj c := by simp [hy j₁ j₂ hadj c]

/-- Membership characterization for `ehConstSubspace`. -/
@[simp] theorem mem_ehConstSubspace_iff {V : Type*} (G : SimpleGraph V) (honest : Finset V)
    {u : ℕ} (y : VhSpace honest u) :
    y ∈ ehConstSubspace G honest u ↔ ∀ (j₁ j₂ : { j : V // j ∈ honest }),
      (honestSubgraph G honest).Adj j₁ j₂ → ∀ c : Fin u, y (j₁, c) = y (j₂, c) := Iff.rfl

/-- Elements of `ehConstSubspace` are constant along reachable honest vertices. -/
theorem ehConst_eq_of_reachable {V : Type*} {G : SimpleGraph V} {honest : Finset V} {u : ℕ}
    {y : VhSpace honest u} (hy : y ∈ ehConstSubspace G honest u)
    {j₁ j₂ : { j : V // j ∈ honest }} (hr : (honestSubgraph G honest).Reachable j₁ j₂)
    (c : Fin u) : y (j₁, c) = y (j₂, c) := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact ((mem_ehConstSubspace_iff G honest y).mp hy _ _ hadj c).trans ih

/-- Orthogonality to `ehConstSubspace` holds iff each honest-component coordinate sum vanishes. -/
theorem mem_ehConst_orthogonal_iff {V : Type*} (G : SimpleGraph V) (honest : Finset V)
    [DecidableEq (HonestComponent G honest)] {u : ℕ} (z : VhSpace honest u) :
    z ∈ (ehConstSubspace G honest u)ᗮ ↔
      ∀ (C : HonestComponent G honest) (c : Fin u),
        ∑ j ∈ Finset.univ.filter (fun j : { j : V // j ∈ honest } ↦
          (honestSubgraph G honest).connectedComponentMk ⟨j.1, j.2⟩ = C), z (j, c) = 0 := by
  classical
  let compOf : { j : V // j ∈ honest } → HonestComponent G honest := fun j ↦
    (honestSubgraph G honest).connectedComponentMk ⟨j.1, j.2⟩
  rw [Submodule.mem_orthogonal]
  refine ⟨fun hz C c₀ ↦ ?_, fun hsum y hy ↦ ?_⟩
  · let y₀ : VhSpace honest u := WithLp.toLp 2 fun p ↦ if compOf p.1 = C ∧ p.2 = c₀ then 1 else 0
    have hy₀ : y₀ ∈ ehConstSubspace G honest u := fun j₁ j₂ hadj c ↦ by
      simp [y₀, compOf, SimpleGraph.ConnectedComponent.sound hadj.reachable]
    have h0 := hz y₀ hy₀
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, y₀] at h0
    rw [Fintype.sum_prod_type, Finset.sum_comm] at h0
    have hswap : (∑ c : Fin u, ∑ j : { j : V // j ∈ honest },
        z (j, c) * if compOf j = C ∧ c = c₀ then 1 else 0) =
        ∑ j ∈ Finset.univ.filter (fun j ↦ compOf j = C), z (j, c₀) := by
      rw [Finset.sum_eq_single c₀]
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hC : compOf j = C <;> simp [hC]
      · intro c _ hne; refine Finset.sum_eq_zero fun j _ ↦ ?_; simp [hne]
      · intro hm; exact absurd (Finset.mem_univ c₀) hm
    rw [← hswap, ← h0]
  · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    rw [← Finset.sum_fiberwise Finset.univ compOf fun j ↦ z (j, c) * y (j, c)]
    refine Finset.sum_eq_zero fun C _ ↦ ?_
    obtain ⟨j₀, hj₀⟩ := C.exists_rep
    have hconst : ∀ j ∈ Finset.univ.filter (fun j : { j : V // j ∈ honest } ↦ compOf j = C),
        y (j, c) = y (⟨j₀.1, j₀.2⟩, c) := fun j hj ↦ by
      have hmk : (honestSubgraph G honest).connectedComponentMk ⟨j.1, j.2⟩ =
          (honestSubgraph G honest).connectedComponentMk ⟨j₀.1, j₀.2⟩ :=
        (Finset.mem_filter.mp hj).2.trans hj₀.symm
      exact ehConst_eq_of_reachable hy (SimpleGraph.ConnectedComponent.exact hmk) c
    have hcongr : ∑ j ∈ Finset.univ.filter (fun j ↦ compOf j = C), z (j, c) * y (j, c) =
        (∑ j ∈ Finset.univ.filter (fun j ↦ compOf j = C), z (j, c)) *
          y (⟨j₀.1, j₀.2⟩, c) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ by rw [hconst j hj]
    rw [hcongr, hsum C c, zero_mul]

private lemma inner_ehSymInc_eq {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (honest : Finset V) {u : ℕ} (y : VhSpace honest u)
    (x : ehSymSubspace G honest u) :
    ⟪y, ehSymInc G honest u x⟫ =
      ∑ e : HonestPosEdge G honest, ∑ c : Fin u,
        x.1 ((e, false), c) *
          (y (⟨e.1.fst, ((mem_honestEdges G honest).mp e.2.1).1⟩, c) -
           y (⟨e.1.snd, ((mem_honestEdges G honest).mp e.2.1).2⟩, c)) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [ehSymInc_apply]
  have h1 : ∀ c : Fin u,
      (∑ j : { j : V // j ∈ honest },
        (∑ k ∈ honestNeighbors G honest j.1,
          if hk : G.Adj j.1 k ∧ k ∈ honest then
            edgeSign j.1 k *
              x.1 ((((honestEdgeEquiv G honest).symm
                ⟨⟨(j.1, k), hk.1⟩, (mem_honestEdges G honest).mpr ⟨j.2, hk.2⟩⟩).1, false), c)
          else 0) * y (j, c)) =
      ∑ e : HonestEdge G honest,
        edgeSign e.1.fst e.1.snd * x.1 ((((honestEdgeEquiv G honest).symm e).1, false), c) *
          y (⟨e.1.fst, ((mem_honestEdges G honest).mp e.2).1⟩, c) := fun c ↦ by
    simp_rw [Finset.sum_mul]
    have hsig : (∑ j : { j : V // j ∈ honest },
        ∑ k : { k : V // k ∈ honestNeighbors G honest j.1 },
          edgeSign j.1 k.1 * x.1 ((((honestEdgeEquiv G honest).symm
            (honestEdgeSigmaEquiv G honest |>.symm ⟨j, k⟩)).1, false), c) * y (j, c)) =
        ∑ j : { j : V // j ∈ honest }, ∑ k ∈ honestNeighbors G honest j.1,
          (if hk : G.Adj j.1 k ∧ k ∈ honest then
            edgeSign j.1 k * x.1 ((((honestEdgeEquiv G honest).symm
              ⟨⟨(j.1, k), hk.1⟩, (mem_honestEdges G honest).mpr ⟨j.2, hk.2⟩⟩).1, false), c)
          else 0) * y (j, c) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_coe_sort (honestNeighbors G honest j.1)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk_pair := (mem_honestNeighbors G honest).mp k.2
      simp only [hk_pair]; rfl
    have hsig' :
        (∑ p : Σ j : { j : V // j ∈ honest },
            { k : V // k ∈ honestNeighbors G honest j.1 },
          edgeSign p.1.1 p.2.1 * x.1 ((((honestEdgeEquiv G honest).symm
            (honestEdgeSigmaEquiv G honest |>.symm p)).1, false), c) * y (p.1, c)) =
        ∑ j : { j : V // j ∈ honest },
          ∑ k : { k : V // k ∈ honestNeighbors G honest j.1 },
            edgeSign j.1 k.1 * x.1 ((((honestEdgeEquiv G honest).symm
              (honestEdgeSigmaEquiv G honest |>.symm ⟨j, k⟩)).1, false), c) * y (j, c) :=
      Fintype.sum_sigma _
    rw [← hsig, ← hsig']
    exact (Fintype.sum_equiv (honestEdgeSigmaEquiv G honest) _ _ fun e ↦ by
      simp [honestEdgeSigmaEquiv]).symm
  simp_rw [h1]
  have h2 : ∀ c : Fin u,
      (∑ e : HonestEdge G honest,
        edgeSign e.1.fst e.1.snd * x.1 ((((honestEdgeEquiv G honest).symm e).1, false), c) *
          y (⟨e.1.fst, ((mem_honestEdges G honest).mp e.2).1⟩, c)) =
      ∑ e : HonestPosEdge G honest,
        x.1 ((e, false), c) *
          (y (⟨e.1.fst, ((mem_honestEdges G honest).mp e.2.1).1⟩, c) -
           y (⟨e.1.snd, ((mem_honestEdges G honest).mp e.2.1).2⟩, c)) := fun c ↦ by
    have hequiv :
        (∑ e : HonestEdge G honest,
          edgeSign e.1.fst e.1.snd * x.1 ((((honestEdgeEquiv G honest).symm e).1, false), c) *
            y (⟨e.1.fst, ((mem_honestEdges G honest).mp e.2).1⟩, c)) =
        ∑ q : HonestPosEdge G honest × Bool,
          edgeSign (honestEdgeEquiv G honest q).1.fst (honestEdgeEquiv G honest q).1.snd *
            x.1 ((q.1, false), c) *
            y (⟨(honestEdgeEquiv G honest q).1.fst,
              ((mem_honestEdges G honest).mp (honestEdgeEquiv G honest q).2).1⟩, c) :=
      (Fintype.sum_equiv (honestEdgeEquiv G honest)
        (fun q ↦ edgeSign (honestEdgeEquiv G honest q).1.fst
          (honestEdgeEquiv G honest q).1.snd * x.1 ((q.1, false), c) *
          y (⟨(honestEdgeEquiv G honest q).1.fst,
            ((mem_honestEdges G honest).mp (honestEdgeEquiv G honest q).2).1⟩, c))
        (fun e ↦ edgeSign e.1.fst e.1.snd *
          x.1 ((((honestEdgeEquiv G honest).symm e).1, false), c) *
          y (⟨e.1.fst, ((mem_honestEdges G honest).mp e.2).1⟩, c))
        fun q ↦ by simp only [Equiv.symm_apply_apply]).symm
    rw [hequiv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Fintype.sum_bool]
    have hsym_snd : e.1.symm.snd = e.1.fst := rfl
    simp only [honestEdgeEquiv, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte,
      SimpleGraph.Dart.fst_symm, hsym_snd]
    rw [edgeSign_of_lt e.2.2, edgeSign_of_gt e.2.2]
    ring
  simp_rw [h2]
  exact Finset.sum_comm

/-- The range of `ehSymInc` equals `(ehConstSubspace G honest u)ᗮ`. -/
theorem range_ehSymInc_eq_orthogonal {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (honest : Finset V) (u : ℕ) :
    LinearMap.range (ehSymInc G honest u) = (ehConstSubspace G honest u)ᗮ := by
  have horth : (LinearMap.range (ehSymInc G honest u))ᗮ = ehConstSubspace G honest u := by
    ext y
    rw [Submodule.mem_orthogonal]
    refine ⟨fun hy j₁ j₂ hadj c ↦ ?_, fun hy _ ⟨x, hx⟩ ↦ ?_⟩
    · have hadj' : G.Adj j₁.1 j₂.1 := (honestSubgraph_adj G honest j₁ j₂).mp hadj
      rcases lt_or_gt_of_ne hadj'.ne with hlt | hgt
      · let e₀ : HonestPosEdge G honest :=
          ⟨⟨(j₁.1, j₂.1), hadj'⟩, (mem_honestEdges G honest).mpr ⟨j₁.2, j₂.2⟩, hlt⟩
        let x₀Vec : EhSpace G honest u := WithLp.toLp 2 fun p ↦
          if p.1.1 = e₀ ∧ p.2 = c then 1 else 0
        have hx₀ : x₀Vec ∈ ehSymSubspace G honest u := fun e k ↦ by simp [x₀Vec]
        have h0 := hy (ehSymInc G honest u ⟨x₀Vec, hx₀⟩) ⟨⟨x₀Vec, hx₀⟩, rfl⟩
        rw [real_inner_comm, inner_ehSymInc_eq] at h0
        have hsum : (∑ e : HonestPosEdge G honest, ∑ k : Fin u,
            x₀Vec ((e, false), k) *
              (y (⟨e.1.fst, ((mem_honestEdges G honest).mp e.2.1).1⟩, k) -
               y (⟨e.1.snd, ((mem_honestEdges G honest).mp e.2.1).2⟩, k))) =
            y (j₁, c) - y (j₂, c) := by
          rw [Finset.sum_eq_single e₀]
          · rw [Finset.sum_eq_single c]
            · simp [x₀Vec, e₀]
            · intro k _ hk; simp [x₀Vec, hk]
            · intro hm; exact absurd (Finset.mem_univ c) hm
          · intro e _ he; refine Finset.sum_eq_zero fun k _ ↦ ?_; simp [x₀Vec, he]
          · intro hm; exact absurd (Finset.mem_univ e₀) hm
        rw [hsum] at h0; exact sub_eq_zero.mp h0
      · let e₀ : HonestPosEdge G honest :=
          ⟨⟨(j₂.1, j₁.1), hadj'.symm⟩, (mem_honestEdges G honest).mpr ⟨j₂.2, j₁.2⟩, hgt⟩
        let x₀Vec : EhSpace G honest u := WithLp.toLp 2 fun p ↦
          if p.1.1 = e₀ ∧ p.2 = c then 1 else 0
        have hx₀ : x₀Vec ∈ ehSymSubspace G honest u := fun e k ↦ by simp [x₀Vec]
        have h0 := hy (ehSymInc G honest u ⟨x₀Vec, hx₀⟩) ⟨⟨x₀Vec, hx₀⟩, rfl⟩
        rw [real_inner_comm, inner_ehSymInc_eq] at h0
        have hsum : (∑ e : HonestPosEdge G honest, ∑ k : Fin u,
            x₀Vec ((e, false), k) *
              (y (⟨e.1.fst, ((mem_honestEdges G honest).mp e.2.1).1⟩, k) -
               y (⟨e.1.snd, ((mem_honestEdges G honest).mp e.2.1).2⟩, k))) =
            y (j₂, c) - y (j₁, c) := by
          rw [Finset.sum_eq_single e₀]
          · rw [Finset.sum_eq_single c]
            · simp [x₀Vec, e₀]
            · intro k _ hk; simp [x₀Vec, hk]
            · intro hm; exact absurd (Finset.mem_univ c) hm
          · intro e _ he; refine Finset.sum_eq_zero fun k _ ↦ ?_; simp [x₀Vec, he]
          · intro hm; exact absurd (Finset.mem_univ e₀) hm
        rw [hsum] at h0; exact (sub_eq_zero.mp h0).symm
    · rw [← hx, real_inner_comm, inner_ehSymInc_eq]
      refine Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
      have hadj : (honestSubgraph G honest).Adj
          ⟨e.1.fst, ((mem_honestEdges G honest).mp e.2.1).1⟩
          ⟨e.1.snd, ((mem_honestEdges G honest).mp e.2.1).2⟩ :=
        (honestSubgraph_adj G honest _ _).mpr e.1.adj
      rw [hy _ _ hadj c, sub_self, mul_zero]
  rw [← horth, Submodule.orthogonal_orthogonal]

/-- Every vector in the range of `ehSymInc` is orthogonal to `ehConstSubspace`. -/
theorem rSym_mem_ehConst_orthogonal {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (honest : Finset V) {u : ℕ}
    (x : ehSymSubspace G honest u) :
    ehSymInc G honest u x ∈ (ehConstSubspace G honest u)ᗮ := by
  rw [← range_ehSymInc_eq_orthogonal]; exact ⟨x, rfl⟩

/-- Codomain-restricted incidence map `ehSymSubspace G honest u →ₗ[ℝ] (ehConstSubspace)ᗮ`. -/
def ehSymRestriction {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (honest : Finset V) (u : ℕ) :
    ehSymSubspace G honest u →ₗ[ℝ] (ehConstSubspace G honest u)ᗮ :=
  (ehSymInc G honest u).codRestrict (ehConstSubspace G honest u)ᗮ
    (rSym_mem_ehConst_orthogonal G honest)

/-- Definition of `ehSymRestriction`. -/
theorem ehSymRestriction_def {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (honest : Finset V) (u : ℕ) :
    ehSymRestriction G honest u = (ehSymInc G honest u).codRestrict
      (ehConstSubspace G honest u)ᗮ (rSym_mem_ehConst_orthogonal G honest) := by rfl

/-- Value coercion of `ehSymRestriction`. -/
@[simp] theorem ehSymRestriction_coe {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (honest : Finset V) (u : ℕ) (x : ehSymSubspace G honest u) :
    (ehSymRestriction G honest u x : VhSpace honest u) = ehSymInc G honest u x := by rfl

/-- Surjectivity of `ehSymRestriction`. -/
theorem ehSymRestriction_surjective {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (honest : Finset V) (u : ℕ) :
    Function.Surjective (ehSymRestriction G honest u) := by
  intro ⟨y, hy⟩
  rw [← range_ehSymInc_eq_orthogonal G honest u] at hy
  obtain ⟨x, hx⟩ := hy
  exact ⟨x, Subtype.ext hx⟩

/-- Continuity of `ehSymRestriction`. -/
theorem continuous_ehSymRestriction {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (honest : Finset V) (u : ℕ) :
    Continuous (ehSymRestriction G honest u) :=
  (ehSymRestriction G honest u).continuous_of_finiteDimensional

/-- Measurability of `ehSymRestriction`. -/
@[fun_prop] theorem measurable_ehSymRestriction {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (honest : Finset V) (u : ℕ) :
    Measurable (ehSymRestriction G honest u) :=
  (continuous_ehSymRestriction G honest u).measurable

/-- Continuous linear equivalence between `(ker (ehSymRestriction))ᗮ` and `(ehConstSubspace)ᗮ`. -/
def ehSymPerpEquiv {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (honest : Finset V) (u : ℕ) :
    (LinearMap.ker (ehSymRestriction G honest u))ᗮ ≃L[ℝ] (ehConstSubspace G honest u)ᗮ :=
  (LinearEquiv.ofBijective
    ((ehSymRestriction G honest u).comp (LinearMap.ker (ehSymRestriction G honest u))ᗮ.subtype)
    (by
      refine ⟨LinearMap.ker_eq_bot.mp ?_, fun z ↦ ?_⟩
      · rw [Submodule.eq_bot_iff]; intro x hx
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply,
          ← LinearMap.mem_ker] at hx
        exact Subtype.ext (inner_self_eq_zero.mp (x.2 x.1 hx))
      · obtain ⟨x, rfl⟩ := ehSymRestriction_surjective G honest u z
        let Kker := LinearMap.ker (ehSymRestriction G honest u)
        refine ⟨⟨Kkerᗮ.starProjection x, Submodule.starProjection_apply_mem _ _⟩, ?_⟩
        apply Subtype.ext
        have hdecomp := Kker.starProjection_add_starProjection_orthogonal x
        have hxker : ehSymRestriction G honest u (Kker.starProjection x) = 0 :=
          LinearMap.mem_ker.mp (Submodule.starProjection_apply_mem Kker x)
        calc (ehSymRestriction G honest u (Kkerᗮ.starProjection x)).1
            = (ehSymRestriction G honest u (Kker.starProjection x + Kkerᗮ.starProjection x)).1 :=
              by rw [map_add, hxker, zero_add]
          _ = (ehSymRestriction G honest u x).1 := by rw [hdecomp])).toContinuousLinearEquiv

/-- Applying `(ehSymPerpEquiv G honest u).symm ∘ ehSymRestriction` recovers orthogonal projection
onto `(ker (ehSymRestriction G honest u))ᗮ`. -/
theorem ehSymPerpEquiv_symm_restriction_eq {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (honest : Finset V) (u : ℕ)
    (x : ehSymSubspace G honest u) :
    (ehSymPerpEquiv G honest u).symm (ehSymRestriction G honest u x) =
      (LinearMap.ker (ehSymRestriction G honest u))ᗮ.orthogonalProjectionOnto x := by
  apply (ehSymPerpEquiv G honest u).injective
  rw [(ehSymPerpEquiv G honest u).apply_symm_apply]
  apply Subtype.ext
  let Kker := LinearMap.ker (ehSymRestriction G honest u)
  have hd := Kker.starProjection_add_starProjection_orthogonal x
  have h0 : ehSymRestriction G honest u (Kker.starProjection x) = 0 :=
    LinearMap.mem_ker.mp (Submodule.starProjection_apply_mem Kker x)
  symm
  change (ehSymRestriction G honest u (Kkerᗮ.starProjection x)).1 =
    (ehSymRestriction G honest u x).1
  calc (ehSymRestriction G honest u (Kkerᗮ.starProjection x)).1
      = (ehSymRestriction G honest u (Kker.starProjection x + Kkerᗮ.starProjection x)).1 := by
        rw [map_add, h0, zero_add]
    _ = (ehSymRestriction G honest u x).1 := by rw [hd]

/-- Component-wise vertex sum of `y : VhSpace honest u`. -/
def ehCompSumsOfK {V : Type*} (G : SimpleGraph V) (honest : Finset V)
    [DecidableEq (HonestComponent G honest)] (u : ℕ)
    (y : VhSpace honest u) (C : HonestComponent G honest) : EuclideanSpace ℝ (Fin u) :=
  WithLp.toLp 2 fun c ↦ ∑ j ∈ Finset.univ.filter (fun j : { j : V // j ∈ honest } ↦
    (honestSubgraph G honest).connectedComponentMk ⟨j.1, j.2⟩ = C), y (j, c)

/-- Definition of `ehCompSumsOfK`. -/
theorem ehCompSumsOfK_def {V : Type*} (G : SimpleGraph V) (honest : Finset V)
    [DecidableEq (HonestComponent G honest)] (u : ℕ) :
    ehCompSumsOfK G honest u = fun y C ↦ WithLp.toLp 2 fun c ↦
      ∑ j ∈ Finset.univ.filter (fun j : { j : V // j ∈ honest } ↦
        (honestSubgraph G honest).connectedComponentMk ⟨j.1, j.2⟩ = C), y (j, c) := by rfl

/-- Coordinate evaluation of `ehCompSumsOfK`. -/
@[simp] theorem ehCompSumsOfK_apply {V : Type*} (G : SimpleGraph V) (honest : Finset V)
    [DecidableEq (HonestComponent G honest)] (u : ℕ)
    (y : VhSpace honest u) (C : HonestComponent G honest) (c : Fin u) :
    ehCompSumsOfK G honest u y C c = ∑ j ∈ Finset.univ.filter (fun j : { j : V // j ∈ honest } ↦
      (honestSubgraph G honest).connectedComponentMk ⟨j.1, j.2⟩ = C), y (j, c) := by rfl

/-- Measurability of `ehCompSumsOfK`. -/
@[fun_prop] theorem measurable_ehCompSumsOfK {V : Type*} (G : SimpleGraph V) (honest : Finset V)
    [DecidableEq (HonestComponent G honest)] (u : ℕ) :
    Measurable (ehCompSumsOfK G honest u) := by
  rw [ehCompSumsOfK_def]
  exact measurable_pi_iff.mpr fun C ↦ (PiLp.continuous_toLp 2 (fun _ : Fin u ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun c ↦ Finset.measurable_sum _ fun j _ ↦
      (continuous_apply (j, c) |>.comp (PiLp.continuous_ofLp 2
        (fun _ : { j : V // j ∈ honest } × Fin u ↦ ℝ))).measurable)

/-- Component-wise averaging lift from component sums back into `ehConstSubspace G honest u`. -/
def ehKOfCompSums {V : Type*} (G : SimpleGraph V) (honest : Finset V)
    [DecidableEq (HonestComponent G honest)] (u : ℕ)
    (s : HonestComponent G honest → EuclideanSpace ℝ (Fin u)) : ehConstSubspace G honest u :=
  ⟨WithLp.toLp 2 fun jc ↦
    let C := (honestSubgraph G honest).connectedComponentMk ⟨jc.1.1, jc.1.2⟩
    let nC := (Finset.univ.filter (fun j : { j : V // j ∈ honest } ↦
      (honestSubgraph G honest).connectedComponentMk ⟨j.1, j.2⟩ = C)).card
    (nC : ℝ)⁻¹ * s C jc.2, fun j₁ j₂ hadj c ↦ by
      have hc : (honestSubgraph G honest).connectedComponentMk ⟨j₁.1, j₁.2⟩ =
          (honestSubgraph G honest).connectedComponentMk ⟨j₂.1, j₂.2⟩ :=
        SimpleGraph.ConnectedComponent.sound hadj.reachable
      simp only [hc]⟩

/-- Coordinate evaluation of `ehKOfCompSums`. -/
@[simp] theorem ehKOfCompSums_apply {V : Type*} (G : SimpleGraph V) (honest : Finset V)
    [DecidableEq (HonestComponent G honest)] (u : ℕ)
    (s : HonestComponent G honest → EuclideanSpace ℝ (Fin u))
    (j : { j : V // j ∈ honest }) (c : Fin u) :
    (ehKOfCompSums G honest u s).1 (j, c) =
      let C := (honestSubgraph G honest).connectedComponentMk ⟨j.1, j.2⟩
      let nC := (Finset.univ.filter (fun j' : { j' : V // j' ∈ honest } ↦
        (honestSubgraph G honest).connectedComponentMk ⟨j'.1, j'.2⟩ = C)).card
      (nC : ℝ)⁻¹ * s C c := by rfl

/-- Measurability of `ehKOfCompSums`. -/
@[fun_prop] theorem measurable_ehKOfCompSums {V : Type*} (G : SimpleGraph V) (honest : Finset V)
    [DecidableEq (HonestComponent G honest)] (u : ℕ) :
    Measurable (ehKOfCompSums G honest u) := by
  refine continuous_induced_rng.mpr ?_ |>.measurable
  refine (PiLp.continuous_toLp 2 (fun _ : { j : V // j ∈ honest } × Fin u ↦ ℝ)).comp ?_
  refine continuous_pi fun jc ↦ continuous_const.mul ?_
  exact (continuous_apply jc.2 |>.comp (PiLp.continuous_ofLp 2 (fun _ : Fin u ↦ ℝ))).comp
    (continuous_apply ((honestSubgraph G honest).connectedComponentMk ⟨jc.1.1, jc.1.2⟩))

/-- `ehKOfCompSums (ehCompSumsOfK y)` recovers the orthogonal projection of `y` onto
`ehConstSubspace`. -/
theorem ehKOfCompSums_compSumsOfK_eq_proj {V : Type*} (G : SimpleGraph V)
    (honest : Finset V) [DecidableEq (HonestComponent G honest)] (u : ℕ) (y : VhSpace honest u) :
    ehKOfCompSums G honest u (ehCompSumsOfK G honest u y) =
      (ehConstSubspace G honest u).orthogonalProjectionOnto y := by
  classical
  let Kconst := ehConstSubspace G honest u
  let compOf : { j : V // j ∈ honest } → HonestComponent G honest := fun j ↦
    (honestSubgraph G honest).connectedComponentMk ⟨j.1, j.2⟩
  have hcomp_sum_proj : ∀ (C : HonestComponent G honest),
      ehCompSumsOfK G honest u (Kconst.orthogonalProjectionOnto y).1 C =
        ehCompSumsOfK G honest u y C := fun C ↦ by
    ext c; simp only [ehCompSumsOfK_apply]
    have hperp : y - Kconst.starProjection y ∈ Kconstᗮ :=
      Submodule.sub_starProjection_mem_orthogonal (K := Kconst) y
    have hz := (mem_ehConst_orthogonal_iff G honest _).mp hperp C c
    rw [← sub_eq_zero]
    have hsub : (∑ j ∈ Finset.univ.filter (fun j ↦ compOf j = C),
        (Kconst.orthogonalProjectionOnto y : VhSpace honest u) (j, c)) -
        (∑ j ∈ Finset.univ.filter (fun j ↦ compOf j = C), y (j, c)) =
        -(∑ j ∈ Finset.univ.filter (fun j ↦ compOf j = C),
          (y - Kconst.starProjection y) (j, c)) := by
      change (∑ j ∈ Finset.univ.filter (fun j ↦ compOf j = C),
          (Kconst.starProjection y) (j, c)) -
        (∑ j ∈ Finset.univ.filter (fun j ↦ compOf j = C), y (j, c)) = _
      simp only [PiLp.sub_apply, Finset.sum_sub_distrib]; ring
    rw [hsub, hz, neg_zero]
  apply Subtype.ext; ext ⟨j, c⟩
  rw [ehKOfCompSums_apply]
  let C := compOf j
  let fC := Finset.univ.filter (fun j' : { j' : V // j' ∈ honest } ↦ compOf j' = C)
  have hjC : j ∈ fC := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hcard : (0 : ℝ) < (fC.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨j, hjC⟩)
  have hcs : ehCompSumsOfK G honest u y C c =
      (fC.card : ℝ) * (Kconst.orthogonalProjectionOnto y : VhSpace honest u) (j, c) := by
    rw [← hcomp_sum_proj C]; simp only [ehCompSumsOfK_apply]
    have hconst : ∀ j' ∈ fC,
        (Kconst.orthogonalProjectionOnto y : VhSpace honest u) (j', c) =
          (Kconst.orthogonalProjectionOnto y : VhSpace honest u) (j, c) := fun j' hj' ↦ by
      have hmk : compOf j' = compOf j := (Finset.mem_filter.mp hj').2
      exact ehConst_eq_of_reachable (Kconst.orthogonalProjectionOnto y).2
        (SimpleGraph.ConnectedComponent.exact hmk) c
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  dsimp only
  rw [hcs, ← mul_assoc, inv_mul_cancel₀ hcard.ne', one_mul]

end IncidenceAndKernel

end Papers.arxiv_2407_09324
