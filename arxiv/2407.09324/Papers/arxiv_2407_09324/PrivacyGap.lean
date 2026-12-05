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
public import Papers.arxiv_2407_09324.GaussianAWGN
public import Papers.arxiv_2407_09324.GraphGaussianSpace
public import Papers.arxiv_2407_09324.PrivacyBounds

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gaussian.Projection

/-!
# Gaussian Asymptotic Privacy Upper Bound and Convergence (`thm_pas2`)

Formalizes the finite-variance Gaussian AWGN mutual-information upper bound and large-variance
limit `I(X_i; O_DFL^inter(Z_v)) → I(X_i; O_lower)` as `v → ∞` for Theorem 1(b) on arbitrary
finite graphs
under standard Lean axioms.

## Source correspondence

* `\label{thm_pas2}` `(b)` AWGN bound and `\sigma_Z^2 \to \infty` limit,
  `\label{rm.graNoisy}` (`main.tex:398-426, 751-760`): `thm_pas2_gaussian_upper_bound`,
  `thm_pas2_tendsto_lower_gaussian`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2407_09324

section GraphGaussianHelpers

private def evalBasis {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E) : E ≃L[ℝ] (Fin d → ℝ) :=
  b.repr.toContinuousLinearEquiv.trans (EuclideanSpace.equiv (Fin d) ℝ)

private def scaledEdgeNoise {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] {u : ℕ}
    (v : ℝ≥0) (z : G.Dart → EuclideanSpace ℝ (Fin u)) :
    ℕ → V → V → EuclideanSpace ℝ (Fin u) :=
  fun _ a b ↦ if h : G.Adj a b then √(v : ℝ) • z ⟨(a, b), h⟩ else 0

@[fun_prop] private lemma measurable_scaledEdgeNoise {Ω V : Type*} [MeasurableSpace Ω]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u : ℕ} (v : ℝ≥0)
    {Z_unit : Ω → G.Dart → EuclideanSpace ℝ (Fin u)} (hZ : Measurable Z_unit) :
    Measurable fun ω ↦ scaledEdgeNoise G v (Z_unit ω) := by
  refine measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun a ↦
    measurable_pi_iff.mpr fun b ↦ ?_
  dsimp only [scaledEdgeNoise]
  split_ifs with h
  · exact ((measurable_pi_apply ⟨(a, b), h⟩).comp hZ).const_smul (√(v : ℝ))
  · exact measurable_const

private abbrev MidBase (V D : Type*) (honest : Finset V) (tMax u : ℕ) : Type _ :=
  ({ j : V // j ∉ honest } → D) ×
    (Fin (tMax + 1) → V → EuclideanSpace ℝ (Fin u)) ×
    (Fin (tMax + 1) → { j : V // j ∉ honest } → EuclideanSpace ℝ (Fin u)) ×
    (Fin tMax → { j : V // j ∈ honest } → EuclideanSpace ℝ (Fin u))

private def bMidOf {V D : Type*} (honest : Finset V) (tMax u : ℕ)
    (X : V → D) (W gradVal : ℕ → V → EuclideanSpace ℝ (Fin u)) :
    MidBase V D honest tMax u :=
  (fun j ↦ X j.1, fun t j ↦ W t.1 j, fun t j ↦ gradVal t.1 j.1,
    fun t j ↦ gradVal (t.1 + 1) j.1 - gradVal t.1 j.1)

@[fun_prop] private lemma measurable_bMidOf {V D : Type*} (honest : Finset V) (tMax u : ℕ)
    [MeasurableSpace D] :
    Measurable (fun p : (V → D) × (ℕ → V → EuclideanSpace ℝ (Fin u)) ×
        (ℕ → V → EuclideanSpace ℝ (Fin u)) ↦
      bMidOf honest tMax u p.1 p.2.1 p.2.2) := by
  dsimp only [bMidOf]; fun_prop

private abbrev MidRest {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Type*) (honest : Finset V) (tMax u : ℕ) : Type _ :=
  MidBase V D honest tMax u ×
    ({ e : G.Dart // e ∈ honestEdges G honest } → EuclideanSpace ℝ (Fin u)) ×
    ({ j : V // j ∈ honest } → EuclideanSpace ℝ (Fin u))

private def g0Vec {V : Type*} (honest : Finset V) {u : ℕ}
    (gradVal : ℕ → V → EuclideanSpace ℝ (Fin u)) : VhSpace honest u :=
  WithLp.toLp 2 fun p ↦ gradVal 0 p.1.1 p.2

@[fun_prop] private lemma measurable_g0Vec {V : Type*} (honest : Finset V) {u : ℕ} :
    Measurable (g0Vec (V := V) honest (u := u)) :=
  (PiLp.continuous_toLp 2 (fun _ : { j : V // j ∈ honest } × Fin u ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun p ↦
      (continuous_apply p.2 |>.comp (PiLp.continuous_ofLp 2 (fun _ : Fin u ↦ ℝ))).measurable.comp
        ((measurable_pi_apply p.1.1).comp (measurable_pi_apply 0)))

private def rdiffFn {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (honest : Finset V) {u : ℕ}
    (d : { e : G.Dart // e ∈ honestEdges G honest } → EuclideanSpace ℝ (Fin u))
    (j : { j : V // j ∈ honest }) (c : Fin u) : ℝ :=
  (1 / 2 : ℝ) * ∑ k ∈ honestNeighbors G honest j.1,
    if hk : G.Adj j.1 k ∧ k ∈ honest then
      edgeSign j.1 k * d ⟨⟨(j.1, k), hk.1⟩, (mem_honestEdges G honest).mpr ⟨j.2, hk.2⟩⟩ c
    else 0

@[fun_prop] private lemma measurable_rdiffFn {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (honest : Finset V) {u : ℕ} :
    Measurable (rdiffFn G honest (u := u)) := by
  refine measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun c ↦ ?_
  dsimp only [rdiffFn]
  refine Measurable.const_mul (Finset.measurable_sum _ fun k _ ↦ ?_) _
  by_cases hk : G.Adj j.1 k ∧ k ∈ honest
  · simp only [hk]
    exact Measurable.const_mul
      ((continuous_apply c |>.comp (PiLp.continuous_ofLp 2 (fun _ : Fin u ↦ ℝ))).measurable.comp
        (measurable_pi_apply _)) _
  · simp only [hk]; exact measurable_const

private lemma sum_diff_add_zero' {E : Type*} [AddCommGroup E] {tMax : ℕ}
    (f : ℕ → E) (t : Fin (tMax + 1)) :
    f 0 + ∑ τ ∈ Finset.univ.filter (fun τ : Fin tMax ↦ τ.1 < t.1),
      (f (τ.1 + 1) - f τ.1) = f t.1 := by
  have hrec : ∀ m ≤ tMax, f 0 + ∑ τ ∈ Finset.univ.filter (fun τ : Fin tMax ↦ τ.1 < m),
      (f (τ.1 + 1) - f τ.1) = f m := by
    intro m hm; induction m with
    | zero => simp
    | succ m ih =>
      let τ₀ : Fin tMax := ⟨m, hm⟩
      have hfilt : Finset.univ.filter (fun τ : Fin tMax ↦ τ.1 < m + 1) =
          insert τ₀ (Finset.univ.filter (fun τ : Fin tMax ↦ τ.1 < m)) := by
        ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, τ₀]; omega
      rw [hfilt, Finset.sum_insert (by simp [τ₀]), add_comm (f (m + 1) - f m), ← add_assoc,
        ih (Nat.le_of_lt hm), add_sub_cancel]
  exact hrec t.1 (Nat.le_of_lt_succ t.isLt)

private lemma hasLaw_N_unit {Ω V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (honest : Finset V) {u : ℕ} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Z_unit : Ω → G.Dart → EuclideanSpace ℝ (Fin u)}
    (hZ : Measurable Z_unit) (hZ_indep : iIndepFun (fun e ω ↦ Z_unit ω e) P)
    (hZ_law : ∀ e : G.Dart,
      HasLaw (fun ω ↦ Z_unit ω e) (stdGaussian (EuclideanSpace ℝ (Fin u))) P) :
    let Kker := LinearMap.ker (ehSymRestriction G honest u)
    let d := Module.finrank ℝ Kkerᗮ
    let b := stdOrthonormalBasis ℝ Kkerᗮ
    let N_unit : Ω → Fin d → ℝ := fun ω ↦
      evalBasis b (Kkerᗮ.orthogonalProjectionOnto
        ((ehSymSubspace G honest u).orthogonalProjectionOnto (ehVecOfDir G honest (Z_unit ω))))
    Measurable N_unit ∧ HasLaw N_unit (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) P := by
  intro Kker d b N_unit
  have hZ_eh_meas : Measurable fun ω ↦ ehVecOfDir G honest (Z_unit ω) :=
    (measurable_ehVecOfDir G honest).comp hZ
  have hZ_eh_law : HasLaw (fun ω ↦ ehVecOfDir G honest (Z_unit ω))
      (stdGaussian (EhSpace G honest u)) P :=
    hasLaw_ehVecOfDir_stdGaussian G honest hZ hZ_indep hZ_law
  have hproj_meas : Measurable fun ω ↦ Kkerᗮ.orthogonalProjectionOnto
      ((ehSymSubspace G honest u).orthogonalProjectionOnto (ehVecOfDir G honest (Z_unit ω))) :=
    Kkerᗮ.orthogonalProjectionOnto.continuous.measurable.comp
      ((ehSymSubspace G honest u).orthogonalProjectionOnto.continuous.measurable.comp hZ_eh_meas)
  have hN_meas : Measurable N_unit := (evalBasis b).continuous.measurable.comp hproj_meas
  refine ⟨hN_meas, ⟨hN_meas.aemeasurable, ?_⟩⟩
  have hlaw1 : HasLaw (fun ω ↦ (ehSymSubspace G honest u).orthogonalProjectionOnto
      (ehVecOfDir G honest (Z_unit ω))) (stdGaussian (ehSymSubspace G honest u)) P :=
    hZ_eh_law.orthogonalProjectionOnto_stdGaussian _
  have hlaw2 : HasLaw (fun ω ↦ Kkerᗮ.orthogonalProjectionOnto
      ((ehSymSubspace G honest u).orthogonalProjectionOnto (ehVecOfDir G honest (Z_unit ω))))
      (stdGaussian Kkerᗮ) P := hlaw1.orthogonalProjectionOnto_stdGaussian _
  have hlinB : Measurable fun x : Fin d → ℝ ↦ ∑ i, x i • b i :=
    Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).smul_const _
  change Measure.map ((evalBasis b) ∘ fun ω ↦ Kkerᗮ.orthogonalProjectionOnto
    ((ehSymSubspace G honest u).orthogonalProjectionOnto (ehVecOfDir G honest (Z_unit ω)))) P = _
  rw [← Measure.map_map (evalBasis b).continuous.measurable hproj_meas,
    hlaw2.map_eq, stdGaussian_eq_map_pi_orthonormalBasis b,
    Measure.map_map (evalBasis b).continuous.measurable hlinB]
  have hid : (evalBasis b) ∘ (fun (x : Fin d → ℝ) ↦ ∑ i, x i • b i) = id := by
    ext x k
    simp only [Function.comp_apply, id_eq, evalBasis, ContinuousLinearEquiv.trans_apply,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, map_sum, map_smul, b.repr_self]
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp [Pi.smul_apply, smul_eq_mul, EuclideanSpace.single]
    · intro j _ hj
      simp [Pi.smul_apply, smul_eq_mul, EuclideanSpace.single, hj.symm]
    · intro hm; exact absurd (Finset.mem_univ k) hm
  rw [hid, Measure.map_id]

private lemma indep_ec_eh {Ω V D : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (honest : Finset V) {u : ℕ} [MeasurableSpace Ω] [MeasurableSpace D]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → V → D} {W gradVal : Ω → ℕ → V → EuclideanSpace ℝ (Fin u)}
    {Z_unit : Ω → G.Dart → EuclideanSpace ℝ (Fin u)}
    (hX : Measurable X) (hW : Measurable W) (hg : Measurable gradVal) (hZ : Measurable Z_unit)
    (hZ_indep : iIndepFun (fun e ω ↦ Z_unit ω e) P)
    (hZ_data : Z_unit ⟂ᵢ[P] (fun ω ↦ (X ω, W ω, gradVal ω))) :
    (fun ω (e : { e : G.Dart // e ∈ corruptEdges G honest }) ↦ Z_unit ω e.1) ⟂ᵢ[P]
      (fun ω ↦ (X ω, W ω, gradVal ω, ehVecOfDir G honest (Z_unit ω))) := by
  have hdisj : Disjoint (corruptEdges G honest) (honestEdges G honest) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    rw [mem_corruptEdges] at h1; rw [mem_honestEdges] at h2; tauto
  have hind_eh_ec :
      (fun ω (e : corruptEdges G honest) ↦ Z_unit ω e.1) ⟂ᵢ[P]
        (fun ω (e : honestEdges G honest) ↦ Z_unit ω e.1) :=
    hZ_indep.indepFun_finset (corruptEdges G honest) (honestEdges G honest) hdisj
      fun e ↦ (measurable_pi_apply e).comp hZ
  have hdata_pair :
      (fun ω ↦ (fun e : corruptEdges G honest ↦ Z_unit ω e.1,
         fun e : honestEdges G honest ↦ Z_unit ω e.1)) ⟂ᵢ[P]
        (fun ω ↦ (X ω, W ω, gradVal ω)) := by
    let split : (G.Dart → EuclideanSpace ℝ (Fin u)) →
        ((corruptEdges G honest → EuclideanSpace ℝ (Fin u)) ×
         (honestEdges G honest → EuclideanSpace ℝ (Fin u))) :=
      fun z ↦ (fun e ↦ z e.1, fun e ↦ z e.1)
    have hsplit : Measurable split :=
      (measurable_pi_iff.mpr fun e ↦ measurable_pi_apply e.1).prodMk
        (measurable_pi_iff.mpr fun e ↦ measurable_pi_apply e.1)
    exact hZ_data.comp hsplit measurable_id
  have hind_raw := indepFun_snd_prod_of_indepFun
    (measurable_pi_iff.mpr fun (e : { e : G.Dart // e ∈ honestEdges G honest }) ↦
      (measurable_pi_apply e.1).comp hZ).aemeasurable
    (measurable_pi_iff.mpr fun (e : { e : G.Dart // e ∈ corruptEdges G honest }) ↦
      (measurable_pi_apply e.1).comp hZ).aemeasurable
    (hX.prodMk (hW.prodMk hg)).aemeasurable hind_eh_ec.symm
    (hdata_pair.comp measurable_swap measurable_id)
  let wrap : (honestEdges G honest → EuclideanSpace ℝ (Fin u)) ×
      ((V → D) × (ℕ → V → EuclideanSpace ℝ (Fin u)) × (ℕ → V → EuclideanSpace ℝ (Fin u))) →
      (V → D) × (ℕ → V → EuclideanSpace ℝ (Fin u)) × (ℕ → V → EuclideanSpace ℝ (Fin u)) ×
        EhSpace G honest u := fun p ↦
    (p.2.1, p.2.2.1, p.2.2.2, WithLp.toLp 2 fun q ↦ p.1 (honestEdgeEquiv G honest q.1) q.2)
  have hwrap : Measurable wrap := by
    refine (measurable_fst.comp measurable_snd).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
        ((measurable_snd.comp (measurable_snd.comp measurable_snd)).prodMk ?_))
    exact (PiLp.continuous_toLp 2
      (fun _ : (HonestPosEdge G honest × Bool) × Fin u ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun q ↦ (continuous_apply q.2 |>.comp (PiLp.continuous_ofLp 2
        (fun _ : Fin u ↦ ℝ))).measurable.comp
        ((measurable_pi_apply (honestEdgeEquiv G honest q.1)).comp measurable_fst))
  have hcompR : wrap ∘ (fun ω ↦ (fun (e : honestEdges G honest) ↦ Z_unit ω e.1,
      (X ω, W ω, gradVal ω))) =
      fun ω ↦ (X ω, W ω, gradVal ω, ehVecOfDir G honest (Z_unit ω)) := by
    refine funext fun ω ↦ Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
    ext p
    simp only [Function.comp_apply, wrap, ehVecOfDir_apply, honestEdgeToDir_def, PiLp.toLp_apply]
  rw [← hcompR]
  exact hind_raw.comp measurable_id hwrap

private lemma indep_diff_sym {Ω V D : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (honest : Finset V) {u : ℕ} [MeasurableSpace Ω] [MeasurableSpace D]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → V → D} {W gradVal : Ω → ℕ → V → EuclideanSpace ℝ (Fin u)}
    {Z_unit : Ω → G.Dart → EuclideanSpace ℝ (Fin u)}
    (hX : Measurable X) (hW : Measurable W) (hg : Measurable gradVal) (hZ : Measurable Z_unit)
    (hZ_indep : iIndepFun (fun e ω ↦ Z_unit ω e) P)
    (hZ_law : ∀ e : G.Dart,
      HasLaw (fun ω ↦ Z_unit ω e) (stdGaussian (EuclideanSpace ℝ (Fin u))) P)
    (hZ_data : Z_unit ⟂ᵢ[P] (fun ω ↦ (X ω, W ω, gradVal ω))) :
    let Z_eh : Ω → EhSpace G honest u := fun ω ↦ ehVecOfDir G honest (Z_unit ω)
    (fun ω ↦ (ehDiffSubspace G honest u).orthogonalProjectionOnto (Z_eh ω)) ⟂ᵢ[P]
      (fun ω ↦ (X ω, W ω, gradVal ω,
        (ehSymSubspace G honest u).orthogonalProjectionOnto (Z_eh ω))) := by
  intro Z_eh
  let projDiff := (ehDiffSubspace G honest u).orthogonalProjectionOnto
  let projSym := (ehSymSubspace G honest u).orthogonalProjectionOnto
  have hZ_eh_meas : Measurable Z_eh := (measurable_ehVecOfDir G honest).comp hZ
  have hZ_eh_law : HasLaw Z_eh (stdGaussian (EhSpace G honest u)) P :=
    hasLaw_ehVecOfDir_stdGaussian G honest hZ hZ_indep hZ_law
  let Kpair : Bool → Submodule ℝ (EhSpace G honest u) := fun b ↦
    if b then ehSymSubspace G honest u else ehDiffSubspace G honest u
  have hKpair : Pairwise fun b₁ b₂ ↦ Kpair b₁ ⟂ Kpair b₂ := by
    intro b₁ b₂ hne
    cases b₁ <;> cases b₂ <;> simp only [Kpair, ↓reduceIte] at *
    · exact absurd rfl hne
    · exact ehDiff_orthogonal_ehSym G honest u
    · exact (ehDiff_orthogonal_ehSym G honest u).symm
    · exact absurd rfl hne
  have hind_proj :=
    (hZ_eh_law.iIndepFun_orthogonalProjectionOnto_stdGaussian Kpair hKpair).indepFun
      (i := false) (j := true) (by decide)
  have hZeh_data : Z_eh ⟂ᵢ[P] (fun ω ↦ (X ω, W ω, gradVal ω)) :=
    hZ_data.comp (measurable_ehVecOfDir G honest) measurable_id
  have hpair_data :
      (fun ω ↦ (projSym (Z_eh ω), projDiff (Z_eh ω))) ⟂ᵢ[P]
        (fun ω ↦ (X ω, W ω, gradVal ω)) :=
    hZeh_data.comp (projSym.continuous.measurable.prodMk projDiff.continuous.measurable)
      measurable_id
  have hind_raw := indepFun_snd_prod_of_indepFun
    (projSym.continuous.measurable.comp hZ_eh_meas).aemeasurable
    (projDiff.continuous.measurable.comp hZ_eh_meas).aemeasurable
    (hX.prodMk (hW.prodMk hg)).aemeasurable hind_proj.symm hpair_data
  let reassoc : ehSymSubspace G honest u ×
      ((V → D) × (ℕ → V → EuclideanSpace ℝ (Fin u)) × (ℕ → V → EuclideanSpace ℝ (Fin u))) →
      (V → D) × (ℕ → V → EuclideanSpace ℝ (Fin u)) × (ℕ → V → EuclideanSpace ℝ (Fin u)) ×
        ehSymSubspace G honest u := fun p ↦ (p.2.1, p.2.2.1, p.2.2.2, p.1)
  have hreassoc : Measurable reassoc :=
    (measurable_fst.comp measurable_snd).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
        ((measurable_snd.comp (measurable_snd.comp measurable_snd)).prodMk measurable_fst))
  exact hind_raw.comp measurable_id hreassoc

private lemma gaussian_r_split {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (honest : Finset V) {u : ℕ} (v : ℝ≥0)
    (z : G.Dart → EuclideanSpace ℝ (Fin u)) (j : { j : V // j ∈ honest }) (c : Fin u) :
    (∑ k ∈ honestNeighbors G honest j.1,
        edgeSign j.1 k • scaledEdgeNoise G v z 0 j.1 k) c =
      (ehSymRestriction G honest u (√(v : ℝ) •
        (ehSymSubspace G honest u).orthogonalProjectionOnto (ehVecOfDir G honest z))).1 (j, c) +
      rdiffFn G honest (fun e ↦ scaledEdgeNoise G v z 0 e.1.fst e.1.snd -
        scaledEdgeNoise G v z 0 e.1.snd e.1.fst) j c := by
  have hsplit := rNode_eq_ehSymInc_add_diff G honest (fun e ↦ √(v : ℝ) • z e) j c
  have hvec : ehVecOfDir G honest (fun e ↦ √(v : ℝ) • z e) =
      √(v : ℝ) • ehVecOfDir G honest z := by ext ⟨p, k⟩; simp [ehVecOfDir_apply]
  have hproj_smul : (ehSymSubspace G honest u).orthogonalProjectionOnto (√(v : ℝ) •
      ehVecOfDir G honest z) =
      √(v : ℝ) • (ehSymSubspace G honest u).orthogonalProjectionOnto (ehVecOfDir G honest z) :=
    map_smul _ _ _
  have hlhs : (∑ k ∈ honestNeighbors G honest j.1,
      edgeSign j.1 k • scaledEdgeNoise G v z 0 j.1 k) c =
      (∑ k ∈ honestNeighbors G honest j.1, edgeSign j.1 k •
        if hk : G.Adj j.1 k then √(v : ℝ) • z ⟨(j.1, k), hk⟩ else 0) c := rfl
  have hrhs1 : (ehSymRestriction G honest u (√(v : ℝ) •
      (ehSymSubspace G honest u).orthogonalProjectionOnto (ehVecOfDir G honest z))).1 (j, c) =
      ehSymInc G honest u ((ehSymSubspace G honest u).orthogonalProjectionOnto
        (ehVecOfDir G honest (fun e ↦ √(v : ℝ) • z e))) (j, c) := by
    rw [hvec, hproj_smul, ehSymRestriction_coe]
  have hrhs2 : rdiffFn G honest (fun e ↦ scaledEdgeNoise G v z 0 e.1.fst e.1.snd -
      scaledEdgeNoise G v z 0 e.1.snd e.1.fst) j c =
      (1 / 2 : ℝ) * ∑ k ∈ honestNeighbors G honest j.1,
        if hk : G.Adj j.1 k ∧ k ∈ honest then
          edgeSign j.1 k * ((√(v : ℝ) • z ⟨(j.1, k), hk.1⟩) c -
            (√(v : ℝ) • z ⟨(k, j.1), G.adj_symm hk.1⟩) c)
        else 0 := by
    dsimp only [rdiffFn]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk
    · simp only [scaledEdgeNoise, hk.1, G.adj_symm hk.1, ↓reduceDIte, PiLp.sub_apply]
    · rfl
  rw [hlhs, hsplit, hrhs1, hrhs2]

private lemma gaussian_stepA1_eq {Ω V D : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (honest : Finset V) (tMax u : ℕ) [MeasurableSpace Ω] [MeasurableSpace D]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → V → D} {W gradVal : Ω → ℕ → V → EuclideanSpace ℝ (Fin u)}
    {Zv : Ω → ℕ → V → V → EuclideanSpace ℝ (Fin u)}
    (hX : Measurable X) (hW : Measurable W) (hg : Measurable gradVal) (hZv : Measurable Zv)
    (i : V) :
    let diffZ0Eh : Ω → { e : G.Dart // e ∈ honestEdges G honest } →
        EuclideanSpace ℝ (Fin u) :=
      fun ω e ↦ Zv ω 0 e.1.fst e.1.snd - Zv ω 0 e.1.snd e.1.fst
    let R : Ω → { j : V // j ∈ honest } → EuclideanSpace ℝ (Fin u) := fun ω j ↦
      ∑ k ∈ honestNeighbors G honest j.1, edgeSign j.1 k • Zv ω 0 j.1 k
    let Z0Ec : Ω → { e : G.Dart // e ∈ corruptEdges G honest } →
        EuclideanSpace ℝ (Fin u) :=
      fun ω e ↦ Zv ω 0 e.1.fst e.1.snd
    mutualInfoRV (fun ω ↦ X ω i)
        (fun ω ↦ dflInterObs G honest tMax (X ω) (W ω) (gradVal ω) (Zv ω)) P =
      mutualInfoRV (fun ω ↦ X ω i)
        (fun ω ↦ ((bMidOf honest tMax u (X ω) (W ω) (gradVal ω), diffZ0Eh ω,
          fun j ↦ gradVal ω 0 j.1 + R ω j), Z0Ec ω)) P := by
  intro diffZ0Eh R Z0Ec
  let MidA := MidRest G D honest tMax u ×
    ({ e : G.Dart // e ∈ corruptEdges G honest } → EuclideanSpace ℝ (Fin u))
  let midA : Ω → MidA := fun ω ↦
    ((bMidOf honest tMax u (X ω) (W ω) (gradVal ω), diffZ0Eh ω,
      fun j ↦ gradVal ω 0 j.1 + R ω j), Z0Ec ω)
  have hmidA : Measurable midA := by dsimp only [midA, diffZ0Eh, R, Z0Ec]; fun_prop
  let f1 : DflInterObsSpace G D (EuclideanSpace ℝ (Fin u)) honest tMax → MidA := fun d ↦
    (((d.1, d.2.2.1, d.2.2.2.1, fun t j ↦ d.2.2.2.2.2 t.succ j - d.2.2.2.2.2 t.castSucc j),
      d.2.2.2.2.1, fun j ↦ d.2.2.2.2.2 0 j), d.2.1)
  let g1 : MidA → DflInterObsSpace G D (EuclideanSpace ℝ (Fin u)) honest tMax := fun q ↦
    (q.1.1.1, q.2, q.1.1.2.1, q.1.1.2.2.1, q.1.2.1, fun t j ↦ q.1.2.2 j +
      ∑ τ ∈ Finset.univ.filter (fun τ : Fin tMax ↦ τ.1 < t.1), q.1.1.2.2.2 τ j)
  have hf1 : Measurable f1 := by dsimp only [f1]; fun_prop
  have hg1 : Measurable g1 := by
    dsimp only [g1]
    refine (measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.prodMk ((measurable_fst.comp (measurable_snd.comp (measurable_fst.comp
        measurable_fst))).prodMk ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
          (measurable_fst.comp measurable_fst)))).prodMk ((measurable_fst.comp (measurable_snd.comp
            measurable_fst)).prodMk (measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun j ↦
              ((measurable_pi_apply j).comp (measurable_snd.comp (measurable_snd.comp
                measurable_fst))).add (Finset.measurable_sum _ fun τ _ ↦
                  (measurable_pi_apply j).comp ((measurable_pi_apply τ).comp (measurable_snd.comp
                    (measurable_snd.comp (measurable_snd.comp
                      (measurable_fst.comp measurable_fst)))))))))))
  refine mutualInfoRV_eq_of_ae_factors ((measurable_pi_apply i).comp hX).aemeasurable
    hmidA.aemeasurable
    (Measurable.dflInterObs (G := G) (honest := honest) (tMax := tMax) hX hW hg hZv).aemeasurable
    hg1 hf1 (Filter.Eventually.of_forall fun ω ↦ ?_)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  · dsimp only [Function.comp_apply, g1, midA, bMidOf, diffZ0Eh, R, Z0Ec]
    rw [dflInterObs_def]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))))
    ext t j; dsimp only; rw [add_right_comm, sum_diff_add_zero' (fun s ↦ gradVal ω s j.1) t]
  · dsimp only [Function.comp_apply, f1, midA, bMidOf, diffZ0Eh, R, Z0Ec]
    rw [dflInterObs_def]
    refine Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)))
      (Prod.ext rfl (by ext j; rfl))) rfl
    ext t j c; simp only [PiLp.sub_apply, PiLp.add_apply, Fin.val_succ, Fin.val_castSucc]; ring

private lemma gaussian_stepA2_eq {Ω V D : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (honest : Finset V) (tMax u : ℕ) [MeasurableSpace Ω] [MeasurableSpace D]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → V → D} {W gradVal : Ω → ℕ → V → EuclideanSpace ℝ (Fin u)}
    {Z_unit : Ω → G.Dart → EuclideanSpace ℝ (Fin u)}
    (hX : Measurable X) (hW : Measurable W) (hg : Measurable gradVal) (hZ : Measurable Z_unit)
    (hZ_indep : iIndepFun (fun e ω ↦ Z_unit ω e) P)
    (hZ_data : Z_unit ⟂ᵢ[P] (fun ω ↦ (X ω, W ω, gradVal ω)))
    (v : ℝ≥0) (i : V) :
    let Zv := fun ω ↦ scaledEdgeNoise G v (Z_unit ω)
    let diffZ0Eh : Ω → { e : G.Dart // e ∈ honestEdges G honest } →
        EuclideanSpace ℝ (Fin u) :=
      fun ω e ↦ Zv ω 0 e.1.fst e.1.snd - Zv ω 0 e.1.snd e.1.fst
    let R : Ω → { j : V // j ∈ honest } → EuclideanSpace ℝ (Fin u) := fun ω j ↦
      ∑ k ∈ honestNeighbors G honest j.1, edgeSign j.1 k • Zv ω 0 j.1 k
    let Z0Ec : Ω → { e : G.Dart // e ∈ corruptEdges G honest } →
        EuclideanSpace ℝ (Fin u) :=
      fun ω e ↦ Zv ω 0 e.1.fst e.1.snd
    mutualInfoRV (fun ω ↦ X ω i)
        (fun ω ↦ ((bMidOf honest tMax u (X ω) (W ω) (gradVal ω), diffZ0Eh ω,
          fun j ↦ gradVal ω 0 j.1 + R ω j), Z0Ec ω)) P =
      mutualInfoRV (fun ω ↦ X ω i)
        (fun ω ↦ (bMidOf honest tMax u (X ω) (W ω) (gradVal ω), diffZ0Eh ω,
          fun j ↦ gradVal ω 0 j.1 + R ω j)) P := by
  intro Zv diffZ0Eh R Z0Ec
  have hind_ec_eh := indep_ec_eh G honest hX hW hg hZ hZ_indep hZ_data
  have hZv : Measurable Zv := measurable_scaledEdgeNoise G v hZ
  let fEc : (corruptEdges G honest → EuclideanSpace ℝ (Fin u)) →
      (corruptEdges G honest → EuclideanSpace ℝ (Fin u)) :=
    fun z e ↦ √(v : ℝ) • z e
  let fRest : (V → D) × (ℕ → V → EuclideanSpace ℝ (Fin u)) ×
      (ℕ → V → EuclideanSpace ℝ (Fin u)) × EhSpace G honest u →
      D × MidRest G D honest tMax u := fun p ↦
    (p.1 i, (bMidOf honest tMax u p.1 p.2.1 p.2.2.1,
      fun e ↦ √(v : ℝ) • ehDiffFromProj G honest
        ((ehDiffSubspace G honest u).orthogonalProjectionOnto p.2.2.2) e,
      fun j ↦ p.2.2.1 0 j.1 + WithLp.toLp 2 fun c ↦
        (ehSymRestriction G honest u (√(v : ℝ) •
          (ehSymSubspace G honest u).orthogonalProjectionOnto p.2.2.2)).1 (j, c) +
        rdiffFn G honest (fun e ↦ √(v : ℝ) • ehDiffFromProj G honest
          ((ehDiffSubspace G honest u).orthogonalProjectionOnto p.2.2.2) e) j c))
  have hfEc : Measurable fEc := by dsimp only [fEc]; fun_prop
  have hfRest : Measurable fRest := by
    dsimp only [fRest]
    have hdiff_m : Measurable fun p : (V → D) × (ℕ → V → EuclideanSpace ℝ (Fin u)) ×
        (ℕ → V → EuclideanSpace ℝ (Fin u)) × EhSpace G honest u ↦
        fun e ↦ √(v : ℝ) • ehDiffFromProj G honest
          ((ehDiffSubspace G honest u).orthogonalProjectionOnto p.2.2.2) e :=
      measurable_pi_iff.mpr fun e ↦
        ((measurable_pi_apply e).comp ((measurable_ehDiffFromProj G honest).comp
          ((ehDiffSubspace G honest u).orthogonalProjectionOnto.continuous.measurable.comp
            (measurable_snd.comp (measurable_snd.comp measurable_snd))))).const_smul (√(v : ℝ))
    have hsym_m : Measurable fun p : (V → D) × (ℕ → V → EuclideanSpace ℝ (Fin u)) ×
        (ℕ → V → EuclideanSpace ℝ (Fin u)) × EhSpace G honest u ↦
        ehSymRestriction G honest u (√(v : ℝ) •
          (ehSymSubspace G honest u).orthogonalProjectionOnto p.2.2.2) :=
      (measurable_ehSymRestriction G honest u).comp
        (((ehSymSubspace G honest u).orthogonalProjectionOnto.continuous.measurable.comp
          (measurable_snd.comp (measurable_snd.comp measurable_snd))).const_smul (√(v : ℝ)))
    refine ((measurable_pi_apply i).comp measurable_fst).prodMk
      (((measurable_bMidOf honest tMax u).comp (measurable_fst.prodMk
        ((measurable_fst.comp measurable_snd).prodMk
          (measurable_fst.comp (measurable_snd.comp measurable_snd))))).prodMk
        (hdiff_m.prodMk (measurable_pi_iff.mpr fun j ↦ ?_)))
    have hrhs : Measurable fun p : (V → D) × (ℕ → V → EuclideanSpace ℝ (Fin u)) ×
        (ℕ → V → EuclideanSpace ℝ (Fin u)) × EhSpace G honest u ↦
        (WithLp.toLp 2 fun c ↦
          (ehSymRestriction G honest u (√(v : ℝ) •
            (ehSymSubspace G honest u).orthogonalProjectionOnto p.2.2.2)).1 (j, c) +
          rdiffFn G honest (fun e ↦ √(v : ℝ) • ehDiffFromProj G honest
            ((ehDiffSubspace G honest u).orthogonalProjectionOnto p.2.2.2) e) j c :
          EuclideanSpace ℝ (Fin u)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin u ↦ ℝ)).measurable.comp
        (measurable_pi_iff.mpr fun c ↦
          ((continuous_apply (j, c) |>.comp (PiLp.continuous_ofLp 2
            (fun _ : { j : V // j ∈ honest } × Fin u ↦ ℝ))).measurable.comp
              (continuous_subtype_val.measurable.comp hsym_m)).add
            ((measurable_pi_apply c).comp ((measurable_pi_apply j).comp
              ((measurable_rdiffFn G honest).comp hdiff_m))))
    have hlhs : Measurable fun p : (V → D) × (ℕ → V → EuclideanSpace ℝ (Fin u)) ×
        (ℕ → V → EuclideanSpace ℝ (Fin u)) × EhSpace G honest u ↦ p.2.2.1 0 j.1 := by fun_prop
    exact hlhs.add hrhs
  have hcompR : fRest ∘ (fun ω ↦ (X ω, W ω, gradVal ω, ehVecOfDir G honest (Z_unit ω))) =
      fun ω ↦ (X ω i, (bMidOf honest tMax u (X ω) (W ω) (gradVal ω), diffZ0Eh ω,
        fun j ↦ gradVal ω 0 j.1 + R ω j)) := by
    refine funext fun ω ↦ Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
    · ext e c
      have hsw := ehDiffFromProj_eq G honest (Z_unit ω) e
      have hsym : e.1.symm = ⟨(e.1.snd, e.1.fst), G.adj_symm e.1.adj⟩ := rfl
      simp only [Function.comp_apply, fRest, diffZ0Eh, Zv, scaledEdgeNoise, hsw, hsym,
        PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, e.1.adj, G.adj_symm e.1.adj, ↓reduceDIte]
      ring
    · ext j c
      simp only [Function.comp_apply, fRest, PiLp.add_apply]
      congr 1
      rw [gaussian_r_split G honest v (Z_unit ω) j c]
      simp only [ehDiffFromProj_eq G honest (Z_unit ω)]
      congr 1; congr 1
      ext e c'
      have hsym : e.1.symm = ⟨(e.1.snd, e.1.fst), G.adj_symm e.1.adj⟩ := rfl
      simp only [scaledEdgeNoise, hsym, e.1.adj, G.adj_symm e.1.adj, ↓reduceDIte,
        PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
  have hcompL : fEc ∘ (fun ω (e : corruptEdges G honest) ↦ Z_unit ω e.1) = Z0Ec := by
    ext ω e c; simp [fEc, Z0Ec, Zv, scaledEdgeNoise]
  have hind_Z0Ec : Z0Ec ⟂ᵢ[P] fun ω ↦ (X ω i, (bMidOf honest tMax u (X ω) (W ω) (gradVal ω),
      diffZ0Eh ω, fun j ↦ gradVal ω 0 j.1 + R ω j)) := by
    rw [← hcompL, ← hcompR]; exact hind_ec_eh.comp hfEc hfRest
  exact mutualInfoRV_prod_eq_left_of_indepFun ((measurable_pi_apply i).comp hX).aemeasurable
    (by dsimp only [diffZ0Eh, R]; fun_prop : Measurable fun ω ↦
      (bMidOf honest tMax u (X ω) (W ω) (gradVal ω), diffZ0Eh ω,
        fun j ↦ gradVal ω 0 j.1 + R ω j)).aemeasurable
    (by dsimp only [Z0Ec]; fun_prop : Measurable Z0Ec).aemeasurable hind_Z0Ec

private lemma gaussian_stepA3_eq {Ω V D : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (honest : Finset V) (tMax u : ℕ) [MeasurableSpace Ω] [MeasurableSpace D]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → V → D} {W gradVal : Ω → ℕ → V → EuclideanSpace ℝ (Fin u)}
    {Z_unit : Ω → G.Dart → EuclideanSpace ℝ (Fin u)}
    (hX : Measurable X) (hW : Measurable W) (hg : Measurable gradVal) (hZ : Measurable Z_unit)
    (hZ_indep : iIndepFun (fun e ω ↦ Z_unit ω e) P)
    (hZ_law : ∀ e : G.Dart,
      HasLaw (fun ω ↦ Z_unit ω e) (stdGaussian (EuclideanSpace ℝ (Fin u))) P)
    (hZ_data : Z_unit ⟂ᵢ[P] (fun ω ↦ (X ω, W ω, gradVal ω)))
    (v : ℝ≥0) (i : V) :
    let Zv := fun ω ↦ scaledEdgeNoise G v (Z_unit ω)
    let diffZ0Eh : Ω → { e : G.Dart // e ∈ honestEdges G honest } →
        EuclideanSpace ℝ (Fin u) :=
      fun ω e ↦ Zv ω 0 e.1.fst e.1.snd - Zv ω 0 e.1.snd e.1.fst
    let R : Ω → { j : V // j ∈ honest } → EuclideanSpace ℝ (Fin u) := fun ω j ↦
      ∑ k ∈ honestNeighbors G honest j.1, edgeSign j.1 k • Zv ω 0 j.1 k
    let Rsym : Ω → (ehConstSubspace G honest u)ᗮ := fun ω ↦ ehSymRestriction G honest u
      (√(v : ℝ) • (ehSymSubspace G honest u).orthogonalProjectionOnto
        (ehVecOfDir G honest (Z_unit ω)))
    mutualInfoRV (fun ω ↦ X ω i)
        (fun ω ↦ (bMidOf honest tMax u (X ω) (W ω) (gradVal ω), diffZ0Eh ω,
          fun j ↦ gradVal ω 0 j.1 + R ω j)) P =
      mutualInfoRV (fun ω ↦ X ω i)
        (fun ω ↦ (bMidOf honest tMax u (X ω) (W ω) (gradVal ω),
          fun j c ↦ gradVal ω 0 j.1 c + (Rsym ω).1 (j, c))) P := by
  intro Zv diffZ0Eh R Rsym
  have hZv : Measurable Zv := measurable_scaledEdgeNoise G v hZ
  have hZeh : Measurable fun ω ↦ ehVecOfDir G honest (Z_unit ω) :=
    (measurable_ehVecOfDir G honest).comp hZ
  have hRsym : Measurable Rsym := (measurable_ehSymRestriction G honest u).comp
    (((ehSymSubspace G honest u).orthogonalProjectionOnto.continuous.measurable.comp
      hZeh).const_smul (√(v : ℝ)))
  let MidB := MidBase V D honest tMax u × ({ j : V // j ∈ honest } → Fin u → ℝ)
  let midB : Ω → MidB := fun ω ↦
    (bMidOf honest tMax u (X ω) (W ω) (gradVal ω),
      fun j c ↦ gradVal ω 0 j.1 c + (Rsym ω).1 (j, c))
  have hmidB : Measurable midB := (by fun_prop : Measurable fun ω ↦
      bMidOf honest tMax u (X ω) (W ω) (gradVal ω)).prodMk
    (measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun c ↦
      ((continuous_apply c |>.comp (PiLp.continuous_ofLp 2 (fun _ : Fin u ↦ ℝ))).measurable.comp
        ((measurable_pi_apply j.1).comp ((measurable_pi_apply 0).comp hg))).add
        ((continuous_apply (j, c) |>.comp (PiLp.continuous_ofLp 2
          (fun _ : { j : V // j ∈ honest } × Fin u ↦ ℝ))).measurable.comp
            (continuous_subtype_val.measurable.comp hRsym)))
  let f2 : MidRest G D honest tMax u →
      MidB × ({ e : G.Dart // e ∈ honestEdges G honest } → EuclideanSpace ℝ (Fin u)) :=
    fun q ↦ ((q.1, fun j c ↦ (q.2.2 j c) - rdiffFn G honest q.2.1 j c), q.2.1)
  let g2 : MidB × ({ e : G.Dart // e ∈ honestEdges G honest } → EuclideanSpace ℝ (Fin u)) →
      MidRest G D honest tMax u :=
    fun p ↦ (p.1.1, p.2, fun j ↦ WithLp.toLp 2 fun c ↦ p.1.2 j c + rdiffFn G honest p.2 j c)
  have hf2 : Measurable f2 := (measurable_fst.prodMk (measurable_pi_iff.mpr fun j ↦
      measurable_pi_iff.mpr fun c ↦
        ((continuous_apply c |>.comp (PiLp.continuous_ofLp 2 (fun _ : Fin u ↦ ℝ))).measurable.comp
          ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd))).sub
          ((measurable_pi_apply c).comp ((measurable_pi_apply j).comp
            ((measurable_rdiffFn G honest).comp (measurable_fst.comp measurable_snd)))))).prodMk
    (measurable_fst.comp measurable_snd)
  have hg2 : Measurable g2 := (measurable_fst.comp measurable_fst).prodMk (measurable_snd.prodMk
    (measurable_pi_iff.mpr fun j ↦
      (PiLp.continuous_toLp 2 (fun _ : Fin u ↦ ℝ)).measurable.comp
        (measurable_pi_iff.mpr fun c ↦ ((measurable_pi_apply c).comp ((measurable_pi_apply j).comp
          (measurable_snd.comp measurable_fst))).add
          ((measurable_pi_apply c).comp ((measurable_pi_apply j).comp
            ((measurable_rdiffFn G honest).comp measurable_snd))))))
  have hdiffZ0Eh : Measurable diffZ0Eh := by dsimp only [diffZ0Eh]; fun_prop
  have heq_f2 :
      mutualInfoRV (fun ω ↦ X ω i) (fun ω ↦ (bMidOf honest tMax u (X ω) (W ω) (gradVal ω),
          diffZ0Eh ω, fun j ↦ gradVal ω 0 j.1 + R ω j)) P =
        mutualInfoRV (fun ω ↦ X ω i) (fun ω ↦ (midB ω, diffZ0Eh ω)) P := by
    refine mutualInfoRV_eq_of_ae_factors ((measurable_pi_apply i).comp hX).aemeasurable
      (hmidB.prodMk hdiffZ0Eh).aemeasurable
      (by dsimp only [diffZ0Eh, R]; fun_prop : Measurable fun ω ↦
        (bMidOf honest tMax u (X ω) (W ω) (gradVal ω), diffZ0Eh ω,
          fun j ↦ gradVal ω 0 j.1 + R ω j)).aemeasurable
      hg2 hf2 (Filter.Eventually.of_forall fun ω ↦ ?_) (Filter.Eventually.of_forall fun ω ↦ ?_)
    · symm
      refine Prod.ext rfl (Prod.ext rfl (funext fun j ↦ ?_))
      ext c; simp only [Function.comp_apply, g2, midB, PiLp.add_apply, PiLp.toLp_apply]
      rw [add_assoc]; congr 1
      exact (gaussian_r_split G honest v (Z_unit ω) j c).symm
    · symm
      refine Prod.ext (Prod.ext rfl (funext fun j ↦ funext fun c ↦ ?_)) rfl
      simp only [Function.comp_apply, f2, midB, PiLp.add_apply]
      dsimp only [R, Rsym, diffZ0Eh, Zv]
      rw [gaussian_r_split G honest v (Z_unit ω) j c]
      ring
  have hind_ds := indep_diff_sym G honest hX hW hg hZ hZ_indep hZ_law hZ_data
  let mapD : ehDiffSubspace G honest u →
      ({ e : G.Dart // e ∈ honestEdges G honest } → EuclideanSpace ℝ (Fin u)) :=
    fun xd e ↦ √(v : ℝ) • ehDiffFromProj G honest xd e
  let mapR : (V → D) × (ℕ → V → EuclideanSpace ℝ (Fin u)) ×
      (ℕ → V → EuclideanSpace ℝ (Fin u)) × ehSymSubspace G honest u → D × MidB := fun p ↦
    (p.1 i, (bMidOf honest tMax u p.1 p.2.1 p.2.2.1,
      fun j c ↦ p.2.2.1 0 j.1 c + (ehSymRestriction G honest u (√(v : ℝ) • p.2.2.2)).1 (j, c)))
  have hmapD : Measurable mapD := by
    dsimp only [mapD]
    exact measurable_pi_iff.mpr fun e ↦
      ((measurable_pi_apply e).comp (measurable_ehDiffFromProj G honest)).const_smul (√(v : ℝ))
  have hmapR : Measurable mapR := ((measurable_pi_apply i).comp measurable_fst).prodMk
    (((measurable_bMidOf honest tMax u).comp (measurable_fst.prodMk
      ((measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_snd))))).prodMk
      (measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun c ↦
        ((continuous_apply c |>.comp (PiLp.continuous_ofLp 2 (fun _ : Fin u ↦ ℝ))).measurable.comp
          ((measurable_pi_apply j.1).comp ((measurable_pi_apply 0).comp
            (measurable_fst.comp (measurable_snd.comp measurable_snd))))).add
          ((continuous_apply (j, c) |>.comp (PiLp.continuous_ofLp 2
            (fun _ : { j : V // j ∈ honest } × Fin u ↦ ℝ))).measurable.comp
            (continuous_subtype_val.measurable.comp ((measurable_ehSymRestriction G honest u).comp
              ((measurable_snd.comp (measurable_snd.comp measurable_snd)).const_smul
                (√(v : ℝ))))))))
  have hcL : mapD ∘ (fun ω ↦ (ehDiffSubspace G honest u).orthogonalProjectionOnto
      (ehVecOfDir G honest (Z_unit ω))) = diffZ0Eh := by
    ext ω e c
    have hsw := ehDiffFromProj_eq G honest (Z_unit ω) e
    have hsym : e.1.symm = ⟨(e.1.snd, e.1.fst), G.adj_symm e.1.adj⟩ := rfl
    simp only [Function.comp_apply, mapD, diffZ0Eh, Zv, scaledEdgeNoise, hsw, hsym,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, e.1.adj, G.adj_symm e.1.adj, ↓reduceDIte]
    ring
  have hcR : mapR ∘ (fun ω ↦ (X ω, W ω, gradVal ω,
      (ehSymSubspace G honest u).orthogonalProjectionOnto (ehVecOfDir G honest (Z_unit ω)))) =
      fun ω ↦ (X ω i, midB ω) := by
    ext ω <;> rfl
  have hind_diff_midB : diffZ0Eh ⟂ᵢ[P] fun ω ↦ (X ω i, midB ω) := by
    rw [← hcL, ← hcR]; exact hind_ds.comp hmapD hmapR
  have hXi_m : Measurable fun ω ↦ X ω i := (measurable_pi_apply i).comp hX
  rw [heq_f2, mutualInfoRV_prod_eq_left_of_indepFun hXi_m.aemeasurable
    hmidB.aemeasurable hdiffZ0Eh.aemeasurable hind_diff_midB]

private lemma gaussian_stepA4_eq {Ω V D : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (honest : Finset V) (tMax u : ℕ) [MeasurableSpace Ω] [MeasurableSpace D]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → V → D} {W gradVal : Ω → ℕ → V → EuclideanSpace ℝ (Fin u)}
    {Z_unit : Ω → G.Dart → EuclideanSpace ℝ (Fin u)}
    (hX : Measurable X) (hW : Measurable W) (hg : Measurable gradVal) (hZ : Measurable Z_unit)
    (v : ℝ≥0) (i : V) :
    let Kconst := ehConstSubspace G honest u
    let Kker := LinearMap.ker (ehSymRestriction G honest u)
    let d := Module.finrank ℝ Kkerᗮ
    let b := stdOrthonormalBasis ℝ Kkerᗮ
    let L_equiv : Kconstᗮ ≃L[ℝ] (Fin d → ℝ) := (ehSymPerpEquiv G honest u).symm.trans (evalBasis b)
    let S_coord : Ω → Fin d → ℝ := fun ω ↦ L_equiv (Kconstᗮ.orthogonalProjectionOnto
      (g0Vec honest (gradVal ω)))
    let N_unit : Ω → Fin d → ℝ := fun ω ↦ evalBasis b (Kkerᗮ.orthogonalProjectionOnto
      ((ehSymSubspace G honest u).orthogonalProjectionOnto (ehVecOfDir G honest (Z_unit ω))))
    let Rsym : Ω → Kconstᗮ := fun ω ↦ ehSymRestriction G honest u
      (√(v : ℝ) • (ehSymSubspace G honest u).orthogonalProjectionOnto
        (ehVecOfDir G honest (Z_unit ω)))
    mutualInfoRV (fun ω ↦ X ω i)
        (fun ω ↦ (bMidOf honest tMax u (X ω) (W ω) (gradVal ω),
          fun j c ↦ gradVal ω 0 j.1 c + (Rsym ω).1 (j, c))) P =
      mutualInfoRV (fun ω ↦ X ω i)
        (fun ω ↦ (dflLowerObs G honest tMax (X ω) (W ω) (gradVal ω),
          fun k ↦ S_coord ω k + √(v : ℝ) * N_unit ω k)) P := by
  classical
  intro Kconst Kker d b L_equiv S_coord N_unit Rsym
  have hZeh : Measurable fun ω ↦ ehVecOfDir G honest (Z_unit ω) :=
    (measurable_ehVecOfDir G honest).comp hZ
  have hRsym : Measurable Rsym := (measurable_ehSymRestriction G honest u).comp
    (((ehSymSubspace G honest u).orthogonalProjectionOnto.continuous.measurable.comp
      hZeh).const_smul (√(v : ℝ)))
  have hS_coord : Measurable S_coord :=
    (L_equiv.continuous.measurable.comp Kconstᗮ.orthogonalProjectionOnto.continuous.measurable).comp
      ((measurable_g0Vec honest).comp hg)
  have hN_unit : Measurable N_unit := (evalBasis b).continuous.measurable.comp
    (Kkerᗮ.orthogonalProjectionOnto.continuous.measurable.comp
      ((ehSymSubspace G honest u).orthogonalProjectionOnto.continuous.measurable.comp hZeh))
  let B_low := fun ω ↦ dflLowerObs G honest tMax (X ω) (W ω) (gradVal ω)
  have hB_low : Measurable B_low := Measurable.dflLowerObs hX hW hg
  let midB : Ω → MidBase V D honest tMax u × ({ j : V // j ∈ honest } → Fin u → ℝ) := fun ω ↦
    (bMidOf honest tMax u (X ω) (W ω) (gradVal ω),
      fun j c ↦ gradVal ω 0 j.1 c + (Rsym ω).1 (j, c))
  have hmidB : Measurable midB := (by fun_prop : Measurable fun ω ↦
      bMidOf honest tMax u (X ω) (W ω) (gradVal ω)).prodMk
    (measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun c ↦
      ((continuous_apply c |>.comp (PiLp.continuous_ofLp 2 (fun _ : Fin u ↦ ℝ))).measurable.comp
        ((measurable_pi_apply j.1).comp ((measurable_pi_apply 0).comp hg))).add
        ((continuous_apply (j, c) |>.comp (PiLp.continuous_ofLp 2
          (fun _ : { j : V // j ∈ honest } × Fin u ↦ ℝ))).measurable.comp
            (continuous_subtype_val.measurable.comp hRsym)))
  let compOf : { j : V // j ∈ honest } → HonestComponent G honest := fun j ↦
    (honestSubgraph G honest).connectedComponentMk ⟨j.1, j.2⟩
  let hlow_to_mid : MidBase V D honest tMax u × ({ j : V // j ∈ honest } → Fin u → ℝ) →
      DflLowerObsSpace G D (EuclideanSpace ℝ (Fin u)) honest tMax × (Fin d → ℝ) := fun p ↦
    let y : VhSpace honest u := WithLp.toLp 2 fun jc ↦ p.2 jc.1 jc.2
    ((p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2, fun (t : Fin (tMax + 1)) C ↦
      ehCompSumsOfK G honest u y C + ∑ j ∈ honestComponentNodes G honest C,
        ∑ τ ∈ Finset.univ.filter (fun τ : Fin tMax ↦ τ.1 < t.1),
          if hj : j ∈ honest then p.1.2.2.2 τ ⟨j, hj⟩ else 0),
     L_equiv (Kconstᗮ.orthogonalProjectionOnto y))
  let hmid_to_low :
      DflLowerObsSpace G D (EuclideanSpace ℝ (Fin u)) honest tMax × (Fin d → ℝ) →
      MidBase V D honest tMax u × ({ j : V // j ∈ honest } → Fin u → ℝ) := fun q ↦
    ((q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2.1), fun j c ↦
      ((ehKOfCompSums G honest u (fun C ↦ q.1.2.2.2.2 0 C)).1 + (L_equiv.symm q.2).1) (j, c))
  have hm_low_to_mid : Measurable hlow_to_mid := by
    have hy : Measurable fun p : MidBase V D honest tMax u ×
        ({ j : V // j ∈ honest } → Fin u → ℝ) ↦
        (WithLp.toLp 2 fun jc ↦ p.2 jc.1 jc.2 : VhSpace honest u) :=
      (PiLp.continuous_toLp 2
        (fun _ : { j : V // j ∈ honest } × Fin u ↦ ℝ)).measurable.comp
        (measurable_pi_iff.mpr fun jc ↦ (measurable_pi_apply jc.2).comp
          ((measurable_pi_apply jc.1).comp measurable_snd))
    refine ((measurable_fst.comp measurable_fst).prodMk ((measurable_fst.comp
      (measurable_snd.comp measurable_fst)).prodMk ((measurable_fst.comp
        (measurable_snd.comp (measurable_snd.comp measurable_fst))).prodMk
          ((measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
            measurable_fst))).prodMk (measurable_pi_iff.mpr fun t ↦
              measurable_pi_iff.mpr fun C ↦ Measurable.add
                ((measurable_pi_apply C).comp ((measurable_ehCompSumsOfK G honest u).comp hy))
                (Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun τ _ ↦ by
                  by_cases hj : j ∈ honest <;> simp only [hj, ↓reduceDIte] <;> fun_prop)))))).prodMk
      (L_equiv.continuous.measurable.comp
        (Kconstᗮ.orthogonalProjectionOnto.continuous.measurable.comp hy))
  have hm_mid_to_low : Measurable hmid_to_low := by
    refine (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))).comp
        measurable_fst |>.prodMk ?_
    refine measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun c ↦ Measurable.add ?_ ?_
    · exact (continuous_apply (j, c) |>.comp (PiLp.continuous_ofLp 2
        (fun _ : { j : V // j ∈ honest } × Fin u ↦ ℝ))).measurable.comp
        (continuous_subtype_val.measurable.comp ((measurable_ehKOfCompSums G honest u).comp
          (measurable_pi_iff.mpr fun C ↦ (measurable_pi_apply C).comp
            ((measurable_pi_apply (0 : Fin (tMax + 1))).comp (measurable_snd.comp
              (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))))))))
    · exact (continuous_apply (j, c) |>.comp (PiLp.continuous_ofLp 2
        (fun _ : { j : V // j ∈ honest } × Fin u ↦ ℝ))).measurable.comp
        (continuous_subtype_val.measurable.comp
          (L_equiv.symm.continuous.measurable.comp measurable_snd))
  have hcoord_sym : ∀ ω k, L_equiv (Rsym ω) k = √(v : ℝ) * N_unit ω k := fun ω k ↦ by
    have hRs : Rsym ω = √(v : ℝ) • ehSymRestriction G honest u
        ((ehSymSubspace G honest u).orthogonalProjectionOnto (ehVecOfDir G honest (Z_unit ω))) :=
      map_smul (ehSymRestriction G honest u) _ _
    rw [hRs, map_smul, Pi.smul_apply, smul_eq_mul]
    congr 1
    exact congrFun (congrArg (fun x ↦ evalBasis b x) (ehSymPerpEquiv_symm_restriction_eq G honest u
      ((ehSymSubspace G honest u).orthogonalProjectionOnto (ehVecOfDir G honest (Z_unit ω))))) k
  have hL_ortho : ∀ ω,
      L_equiv (Kconstᗮ.orthogonalProjectionOnto
        (WithLp.toLp 2 fun jc ↦ gradVal ω 0 jc.1.1 jc.2 + (Rsym ω).1 jc)) =
      fun k ↦ S_coord ω k + √(v : ℝ) * N_unit ω k := fun ω ↦ by
    have hadd : (WithLp.toLp 2 fun jc ↦ gradVal ω 0 jc.1.1 jc.2 + (Rsym ω).1 jc) =
        g0Vec honest (gradVal ω) + (Rsym ω).1 := by ext jc; rfl
    rw [hadd, map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (Rsym ω), map_add]
    ext k; simp only [Pi.add_apply, S_coord, hcoord_sym ω k]
  have hS_add : Measurable fun ω k ↦ S_coord ω k + √(v : ℝ) * N_unit ω k :=
    measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply k |>.comp hS_coord).add
      ((measurable_pi_apply k |>.comp hN_unit).const_smul (√(v : ℝ)))
  refine (mutualInfoRV_eq_of_ae_factors ((measurable_pi_apply i).comp hX).aemeasurable
    hmidB.aemeasurable (hB_low.prodMk hS_add).aemeasurable
    hm_low_to_mid hm_mid_to_low (Filter.Eventually.of_forall fun ω ↦ ?_)
    (Filter.Eventually.of_forall fun ω ↦ ?_)).symm
  · symm
    refine Prod.ext ?_ (hL_ortho ω)
    dsimp only [B_low, bMidOf]; rw [dflLowerObs_def]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)))
    refine funext fun t ↦ funext fun C ↦ ?_
    have h0_sum : ehCompSumsOfK G honest u (WithLp.toLp 2 fun jc ↦
        gradVal ω 0 jc.1.1 jc.2 + (Rsym ω).1 jc) C =
        ∑ j ∈ honestComponentNodes G honest C, gradVal ω 0 j := by
      ext c
      change (ehCompSumsOfK G honest u _ C).ofLp c =
        (∑ j ∈ honestComponentNodes G honest C, gradVal ω 0 j).ofLp c
      rw [WithLp.ofLp_sum, Finset.sum_apply, ehCompSumsOfK_apply]
      have hperp0 := (mem_ehConst_orthogonal_iff G honest (Rsym ω).1).mp (Rsym ω).2 C c
      rw [Finset.sum_add_distrib, hperp0, add_zero]
      refine Finset.sum_nbij Subtype.val
        (fun j hj ↦ (mem_honestComponentNodes G honest C).mpr ⟨j.2, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun j hj ↦ let ⟨h1, h2⟩ := (mem_honestComponentNodes G honest C).mp hj
          ⟨⟨j, h1⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩), rfl⟩)
        (fun _ _ ↦ rfl)
    dsimp only [Function.comp_apply, hlow_to_mid, midB]
    rw [h0_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjh := ((mem_honestComponentNodes G honest C).mp hj).1
    simp only [hjh, ↓reduceDIte]
    exact sum_diff_add_zero' (fun s ↦ gradVal ω s j) t
  · symm
    refine Prod.ext ?_ (funext fun j ↦ funext fun c ↦ ?_)
    · dsimp only [Function.comp_apply, hmid_to_low, midB, B_low, bMidOf]; rw [dflLowerObs_def]
    have hcomp_eq : (fun C ↦ (B_low ω).2.2.2.2 0 C) =
        ehCompSumsOfK G honest u (g0Vec honest (gradVal ω)) := by
      ext C c'
      dsimp only [B_low]; rw [dflLowerObs_def]
      change (∑ x ∈ honestComponentNodes G honest C, gradVal ω 0 x).ofLp c' = _
      rw [WithLp.ofLp_sum, Finset.sum_apply, ehCompSumsOfK_apply]
      symm
      refine Finset.sum_nbij Subtype.val
        (fun j hj ↦ (mem_honestComponentNodes G honest C).mpr ⟨j.2, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun j hj ↦ let ⟨h1, h2⟩ := (mem_honestComponentNodes G honest C).mp hj
          ⟨⟨j, h1⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩), rfl⟩)
        (fun _ _ ↦ rfl)
    have hcoord_sum : (fun k ↦ S_coord ω k + √(v : ℝ) * N_unit ω k) =
        L_equiv (Kconstᗮ.orthogonalProjectionOnto (g0Vec honest (gradVal ω)) + Rsym ω) := by
      ext k; rw [map_add, Pi.add_apply]; simp only [S_coord, hcoord_sym ω k]
    dsimp only [Function.comp_apply, hmid_to_low]
    rw [hcomp_eq, ehKOfCompSums_compSumsOfK_eq_proj, hcoord_sum, L_equiv.symm_apply_apply]
    have hsum_k : (Kconst.orthogonalProjectionOnto (g0Vec honest (gradVal ω))).1 +
        ((Kconstᗮ.orthogonalProjectionOnto (g0Vec honest (gradVal ω))).1 + (Rsym ω).1) =
        g0Vec honest (gradVal ω) + (Rsym ω).1 := by
      have hdec := Kconst.starProjection_add_starProjection_orthogonal (g0Vec honest (gradVal ω))
      change Kconst.starProjection (g0Vec honest (gradVal ω)) +
          (Kconstᗮ.starProjection (g0Vec honest (gradVal ω)) + (Rsym ω).1) = _
      rw [← add_assoc, hdec]
    dsimp only [midB]; rw [PiLp.add_apply, Submodule.coe_add]
    change ((Kconst.orthogonalProjectionOnto (g0Vec honest (gradVal ω))).1 +
      ((Kconstᗮ.orthogonalProjectionOnto (g0Vec honest (gradVal ω))).1 + (Rsym ω).1)).ofLp
        (j, c) = _
    rw [hsum_k]; rfl

private abbrev RawLowSpace (V D : Type*) (honest : Finset V) (tMax u k : ℕ) : Type _ :=
  ({ j : V // j ∉ honest } → D) × (Fin (tMax + 1) → V → Fin u → ℝ) ×
    (Fin (tMax + 1) → { j : V // j ∉ honest } → Fin u → ℝ) ×
    (Fin tMax → { j : V // j ∈ honest } → Fin u → ℝ) ×
    (Fin (tMax + 1) → Fin k → Fin u → ℝ)

end GraphGaussianHelpers

section GraphGaussianBounds

/-- Finite-variance Gaussian AWGN bound for `dflInterObs` (Theorem 1(b) / Remark `rm.graNoisy`):
for any finite graph `G`, honest subset `honest`, dimension `u`, and independent i.i.d. unit
Gaussian edge noise `Z_unit` scaled by `√v`, `I(X_i; dflInterObs(Z_v))` exceeds
`I(X_i; dflLowerObs)` by at most `(d / 2) * log (1 + M / v)` for every `v ≠ 0`. -/
theorem thm_pas2_gaussian_upper_bound {Ω V D : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (honest : Finset V) (tMax u : ℕ)
    [MeasurableSpace Ω] [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → V → D} {W gradVal : Ω → ℕ → V → EuclideanSpace ℝ (Fin u)}
    {Z_unit : Ω → G.Dart → EuclideanSpace ℝ (Fin u)}
    (hX : Measurable X) (hW : Measurable W) (hg : Measurable gradVal) (hZ : Measurable Z_unit)
    (hZ_indep : iIndepFun (fun e ω ↦ Z_unit ω e) P)
    (hZ_law : ∀ e : G.Dart,
      HasLaw (fun ω ↦ Z_unit ω e) (stdGaussian (EuclideanSpace ℝ (Fin u))) P)
    (hZ_data : Z_unit ⟂ᵢ[P] (fun ω ↦ (X ω, W ω, gradVal ω)))
    (hgrad_mem : ∀ j : { j : V // j ∈ honest }, ∀ c : Fin u,
      MemLp (fun ω ↦ gradVal ω 0 j.1 c) 2 P)
    (i : V) :
    ∃ (d : ℕ) (M : ℝ), 0 ≤ M ∧
      ∀ v : ℝ≥0, v ≠ 0 →
        let Zv : Ω → ℕ → V → V → EuclideanSpace ℝ (Fin u) := fun ω _ a b ↦
          if h : G.Adj a b then √(v : ℝ) • Z_unit ω ⟨(a, b), h⟩ else 0
        mutualInfoRV (fun ω ↦ X ω i)
            (fun ω ↦ dflInterObs G honest tMax (X ω) (W ω) (gradVal ω) (Zv ω)) P ≤
          mutualInfoRV (fun ω ↦ X ω i)
            (fun ω ↦ dflLowerObs G honest tMax (X ω) (W ω) (gradVal ω)) P +
            ENNReal.ofReal ((d : ℝ) / 2 * Real.log (1 + M / (v : ℝ))) := by
  classical
  let Kconst := ehConstSubspace G honest u
  let Kker := LinearMap.ker (ehSymRestriction G honest u)
  let d := Module.finrank ℝ Kkerᗮ
  let b := stdOrthonormalBasis ℝ Kkerᗮ
  let L_equiv : Kconstᗮ ≃L[ℝ] (Fin d → ℝ) := (ehSymPerpEquiv G honest u).symm.trans (evalBasis b)
  let S_coord : Ω → Fin d → ℝ := fun ω ↦ L_equiv (Kconstᗮ.orthogonalProjectionOnto
    (g0Vec honest (gradVal ω)))
  have hS_coord : Measurable S_coord :=
    (L_equiv.continuous.measurable.comp Kconstᗮ.orthogonalProjectionOnto.continuous.measurable).comp
      ((measurable_g0Vec honest).comp hg)
  have hS_mem : ∀ k : Fin d, MemLp (fun ω ↦ S_coord ω k) 2 P := fun k ↦ by
    let ψk : VhSpace honest u →ₗ[ℝ] ℝ :=
      { toFun := fun v ↦ L_equiv (Kconstᗮ.orthogonalProjectionOnto v) k
        map_add' := fun v₁ v₂ ↦ by simp
        map_smul' := fun r v ↦ by simp }
    have hsum : (fun ω ↦ S_coord ω k) =
        fun ω ↦ ∑ p : { j : V // j ∈ honest } × Fin u,
          gradVal ω 0 p.1.1 p.2 * ψk (EuclideanSpace.single p 1) := by
      ext ω
      have hrep : g0Vec honest (gradVal ω) = ∑ p : { j : V // j ∈ honest } × Fin u,
          gradVal ω 0 p.1.1 p.2 • EuclideanSpace.single p (1 : ℝ) := by
        ext q
        change (g0Vec honest (gradVal ω)).ofLp q =
          (∑ p : { j : V // j ∈ honest } × Fin u,
            gradVal ω 0 p.1.1 p.2 • EuclideanSpace.single p (1 : ℝ)).ofLp q
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        simp [g0Vec, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply]
      calc S_coord ω k = ψk (g0Vec honest (gradVal ω)) := rfl
        _ = ψk (∑ p, gradVal ω 0 p.1.1 p.2 • EuclideanSpace.single p 1) := by rw [hrep]
        _ = ∑ p, gradVal ω 0 p.1.1 p.2 * ψk (EuclideanSpace.single p 1) := by
            rw [map_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [map_smul, smul_eq_mul]
    rw [hsum]
    exact memLp_finsetSum _ fun p _ ↦ (hgrad_mem p.1 p.2).mul_const _
  let M : ℝ := ∑ k : Fin d, Var[fun ω ↦ S_coord ω k; P]
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ variance_nonneg _ _
  have hS_var : ∀ k : Fin d, Var[fun ω ↦ S_coord ω k; P] ≤ M := fun k ↦
    Finset.single_le_sum (f := fun k ↦ Var[fun ω ↦ S_coord ω k; P])
      (fun j _ ↦ variance_nonneg _ _) (Finset.mem_univ k)
  refine ⟨d, M, hM, fun v hv ↦ ?_⟩
  let B_low := fun ω ↦ dflLowerObs G honest tMax (X ω) (W ω) (gradVal ω)
  have hB_low : Measurable B_low := Measurable.dflLowerObs hX hW hg
  have hXi : Measurable fun ω ↦ X ω i := (measurable_pi_apply i).comp hX
  let N_unit : Ω → Fin d → ℝ := fun ω ↦ evalBasis b (Kkerᗮ.orthogonalProjectionOnto
    ((ehSymSubspace G honest u).orthogonalProjectionOnto (ehVecOfDir G honest (Z_unit ω))))
  obtain ⟨hN_unit_meas, hN_unit_law⟩ := hasLaw_N_unit G honest hZ hZ_indep hZ_law
  have hind_N_data : N_unit ⟂ᵢ[P] (fun ω ↦ (X ω i, B_low ω, S_coord ω)) := by
    have hZeh_data : (fun ω ↦ ehVecOfDir G honest (Z_unit ω)) ⟂ᵢ[P]
        (fun ω ↦ (X ω, W ω, gradVal ω)) :=
      hZ_data.comp (measurable_ehVecOfDir G honest) measurable_id
    let fN : EhSpace G honest u → Fin d → ℝ := fun z ↦ evalBasis b
      (Kkerᗮ.orthogonalProjectionOnto ((ehSymSubspace G honest u).orthogonalProjectionOnto z))
    have hfN : Measurable fN := (evalBasis b).continuous.measurable.comp
      (Kkerᗮ.orthogonalProjectionOnto.continuous.measurable.comp
        (ehSymSubspace G honest u).orthogonalProjectionOnto.continuous.measurable)
    let fData : (V → D) × (ℕ → V → EuclideanSpace ℝ (Fin u)) ×
        (ℕ → V → EuclideanSpace ℝ (Fin u)) →
        D × DflLowerObsSpace G D (EuclideanSpace ℝ (Fin u)) honest tMax × (Fin d → ℝ) := fun p ↦
      (p.1 i, dflLowerObs G honest tMax p.1 p.2.1 p.2.2,
        L_equiv (Kconstᗮ.orthogonalProjectionOnto (g0Vec honest p.2.2)))
    have hfData : Measurable fData :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_dflLowerObs G honest tMax).prodMk
          ((L_equiv.continuous.measurable.comp
            Kconstᗮ.orthogonalProjectionOnto.continuous.measurable).comp
              ((measurable_g0Vec honest).comp (measurable_snd.comp measurable_snd))))
    exact hZeh_data.comp hfN hfData
  have hZv_meas : Measurable fun ω ↦ scaledEdgeNoise G v (Z_unit ω) :=
    measurable_scaledEdgeNoise G v hZ
  have heq_inter :
      mutualInfoRV (fun ω ↦ X ω i) (fun ω ↦ dflInterObs G honest tMax (X ω) (W ω) (gradVal ω)
          (scaledEdgeNoise G v (Z_unit ω))) P =
        mutualInfoRV (fun ω ↦ X ω i)
          (fun ω ↦ (B_low ω, fun k ↦ S_coord ω k + √(v : ℝ) * N_unit ω k)) P :=
    (gaussian_stepA1_eq G honest tMax u hX hW hg hZv_meas i).trans
      ((gaussian_stepA2_eq G honest tMax u hX hW hg hZ hZ_indep hZ_data v i).trans
        ((gaussian_stepA3_eq G honest tMax u hX hW hg hZ hZ_indep hZ_law hZ_data v i).trans
          (gaussian_stepA4_eq G honest tMax u hX hW hg hZ v i)))
  let Nv : Ω → Fin d → ℝ := fun ω k ↦ √(v : ℝ) * N_unit ω k
  have hNv : Measurable Nv := by dsimp only [Nv]; fun_prop
  have hSNv : Measurable fun ω ↦ S_coord ω + Nv ω := hS_coord.add hNv
  let _ : Fintype (HonestComponent G honest) := Fintype.ofFinite (HonestComponent G honest)
  let kC := Fintype.card (HonestComponent G honest)
  let eC : HonestComponent G honest ≃ Fin kC := Fintype.equivFin (HonestComponent G honest)
  let toRaw : DflLowerObsSpace G D (EuclideanSpace ℝ (Fin u)) honest tMax →
      RawLowSpace V D honest tMax u kC := fun q ↦
    (q.1, fun t j c ↦ q.2.1 t j c, fun t j c ↦ q.2.2.1 t j c,
     fun t j c ↦ q.2.2.2.1 t j c, fun t idx c ↦ q.2.2.2.2 t (eC.symm idx) c)
  let ofRaw : RawLowSpace V D honest tMax u kC →
      DflLowerObsSpace G D (EuclideanSpace ℝ (Fin u)) honest tMax := fun r ↦
    (r.1, fun t j ↦ WithLp.toLp 2 (r.2.1 t j), fun t j ↦ WithLp.toLp 2 (r.2.2.1 t j),
     fun t j ↦ WithLp.toLp 2 (r.2.2.2.1 t j), fun t C ↦ WithLp.toLp 2 (r.2.2.2.2 t (eC C)))
  have hm_of : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin u) → Fin u → ℝ) :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin u ↦ ℝ)).measurable
  have hm_to : Measurable (WithLp.toLp 2 : (Fin u → ℝ) → EuclideanSpace ℝ (Fin u)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin u ↦ ℝ)).measurable
  have hm_toRaw : Measurable toRaw := by
    refine measurable_fst.prodMk ((measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun j ↦
      hm_of.comp ((measurable_pi_apply j).comp ((measurable_pi_apply t).comp
        (measurable_fst.comp measurable_snd)))).prodMk
      ((measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun j ↦ hm_of.comp
        ((measurable_pi_apply j).comp ((measurable_pi_apply t).comp
          (measurable_fst.comp (measurable_snd.comp measurable_snd))))).prodMk
        ((measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun j ↦ hm_of.comp
          ((measurable_pi_apply j).comp ((measurable_pi_apply t).comp
            (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
              measurable_snd)))))).prodMk
          (measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun idx ↦ hm_of.comp
            ((measurable_pi_apply (eC.symm idx)).comp ((measurable_pi_apply t).comp
              (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
                measurable_snd)))))))))
  have hm_ofRaw : Measurable ofRaw := by
    refine measurable_fst.prodMk ((measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun j ↦
      hm_to.comp ((measurable_pi_apply j).comp ((measurable_pi_apply t).comp
        (measurable_fst.comp measurable_snd)))).prodMk
      ((measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun j ↦ hm_to.comp
        ((measurable_pi_apply j).comp ((measurable_pi_apply t).comp
          (measurable_fst.comp (measurable_snd.comp measurable_snd))))).prodMk
        ((measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun j ↦ hm_to.comp
          ((measurable_pi_apply j).comp ((measurable_pi_apply t).comp
            (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
              measurable_snd)))))).prodMk
          (measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun C ↦ hm_to.comp
            ((measurable_pi_apply (eC C)).comp ((measurable_pi_apply t).comp
              (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
                measurable_snd)))))))))
  let B_raw : Ω → RawLowSpace V D honest tMax u kC := fun ω ↦ toRaw (B_low ω)
  have hB_raw : Measurable B_raw := hm_toRaw.comp hB_low
  have h_inv1 : Function.LeftInverse ofRaw toRaw := fun q ↦ by
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · ext; rfl
    · ext; rfl
    · ext; rfl
    · ext t C c; simp [toRaw, ofRaw]
  have hlow_eq : mutualInfoRV (fun ω ↦ X ω i) B_raw P =
      mutualInfoRV (fun ω ↦ X ω i) B_low P :=
    mutualInfoRV_comp_right_eq hXi.aemeasurable hB_low.aemeasurable hm_toRaw hm_ofRaw h_inv1
  have hswap : (fun ω ↦ (B_low ω, fun k ↦ S_coord ω k + √(v : ℝ) * N_unit ω k)) =
      Prod.swap ∘ (Prod.map (id : (Fin d → ℝ) → Fin d → ℝ) ofRaw) ∘
        (fun ω ↦ (S_coord ω + Nv ω, B_raw ω)) :=
    funext fun ω ↦ Prod.ext (h_inv1 (B_low ω)).symm rfl
  have hpair_eq :
      mutualInfoRV (fun ω ↦ X ω i)
          (fun ω ↦ (B_low ω, fun k ↦ S_coord ω k + √(v : ℝ) * N_unit ω k)) P =
        mutualInfoRV (fun ω ↦ X ω i) (fun ω ↦ (S_coord ω + Nv ω, B_raw ω)) P := by
    rw [hswap]
    have h_invR : Function.LeftInverse (Prod.map (id : (Fin d → ℝ) → Fin d → ℝ) toRaw)
        (Prod.map (id : (Fin d → ℝ) → Fin d → ℝ) ofRaw) := fun r ↦
      Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl
        (funext fun t ↦ funext fun idx ↦ funext fun c ↦ by simp [toRaw, ofRaw])))))
    have h1 :
        mutualInfoRV (fun ω ↦ X ω i)
            ((Prod.map (id : (Fin d → ℝ) → Fin d → ℝ) ofRaw) ∘
              fun ω ↦ (S_coord ω + Nv ω, B_raw ω)) P =
          mutualInfoRV (fun ω ↦ X ω i) (fun ω ↦ (S_coord ω + Nv ω, B_raw ω)) P :=
      mutualInfoRV_comp_right_eq hXi.aemeasurable (hSNv.prodMk hB_raw).aemeasurable
        (measurable_id.prodMap hm_ofRaw) (measurable_id.prodMap hm_toRaw) h_invR
    have h2 := mutualInfoRV_comp_right_eq (P := P) hXi.aemeasurable
      ((measurable_id.prodMap hm_ofRaw).comp (hSNv.prodMk hB_raw)).aemeasurable
      measurable_swap measurable_swap Prod.swap_leftInverse
    exact h2.trans h1
  change mutualInfoRV (fun ω ↦ X ω i) (fun ω ↦ dflInterObs G honest tMax (X ω) (W ω) (gradVal ω)
      (scaledEdgeNoise G v (Z_unit ω))) P ≤ _
  rw [heq_inter, hpair_eq,
    mutualInfoRV_prod_right_eq_add hXi.aemeasurable hSNv.aemeasurable hB_raw.aemeasurable, hlow_eq]
  have hlaw_v : HasLaw Nv (Measure.pi fun _ : Fin d ↦ gaussianReal 0 v) P :=
    hasLaw_smul_pi_gaussianReal hN_unit_meas hN_unit_law v
  have hind_v : Nv ⟂ᵢ[P] fun ω ↦ (X ω i, B_raw ω, S_coord ω) := by
    have hcompL : Nv = (fun x k ↦ √(v : ℝ) * x k) ∘ N_unit := rfl
    have hcompR : (fun ω ↦ (X ω i, B_raw ω, S_coord ω)) =
        (fun p : D × DflLowerObsSpace G D (EuclideanSpace ℝ (Fin u)) honest tMax × (Fin d → ℝ) ↦
          (p.1, toRaw p.2.1, p.2.2)) ∘ (fun ω ↦ (X ω i, B_low ω, S_coord ω)) := rfl
    rw [hcompL, hcompR]
    exact hind_N_data.comp (by fun_prop)
      (measurable_fst.prodMk ((hm_toRaw.comp (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd)))
  have _ : StandardBorelSpace (Fin u → ℝ) := inferInstance
  have hsb_raw1 : StandardBorelSpace ({ j : V // j ∉ honest } → D) := inferInstance
  have hsb_raw2 : StandardBorelSpace (Fin (tMax + 1) → V → Fin u → ℝ) := inferInstance
  have hsb_raw3 :
      StandardBorelSpace (Fin (tMax + 1) → { j : V // j ∉ honest } → Fin u → ℝ) :=
    inferInstance
  have hsb_raw4 : StandardBorelSpace (Fin tMax → { j : V // j ∈ honest } → Fin u → ℝ) :=
    inferInstance
  have hsb_raw5 : StandardBorelSpace (Fin (tMax + 1) → Fin kC → Fin u → ℝ) := inferInstance
  have _ : StandardBorelSpace (RawLowSpace V D honest tMax u kC) :=
    @StandardBorelSpace.prod _ _ _ _ hsb_raw1
      (@StandardBorelSpace.prod _ _ _ _ hsb_raw2
        (@StandardBorelSpace.prod _ _ _ _ hsb_raw3
          (@StandardBorelSpace.prod _ _ _ _ hsb_raw4 hsb_raw5)))
  have hcmi :=
    condMutualInfoRV_add_gaussian_le hXi hB_raw hS_coord hNv hind_v hv hlaw_v hM hS_mem hS_var
  rw [Fintype.card_fin] at hcmi
  exact add_le_add_right hcmi (mutualInfoRV (fun ω ↦ X ω i) B_low P)

/-- **Gaussian large-variance limit for Theorem 1(b)** (`thm_pas2`): as the Gaussian edge-noise
variance `v → ∞`, `I(X_i; dflInterObs(Z_v)) → I(X_i; dflLowerObs)` on any finite graph. -/
theorem thm_pas2_tendsto_lower_gaussian {Ω V D : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (honest : Finset V) (tMax u : ℕ)
    [MeasurableSpace Ω] [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → V → D} {W gradVal : Ω → ℕ → V → EuclideanSpace ℝ (Fin u)}
    {Z_unit : Ω → G.Dart → EuclideanSpace ℝ (Fin u)}
    (hX : Measurable X) (hW : Measurable W) (hg : Measurable gradVal) (hZ : Measurable Z_unit)
    (hZ_indep : iIndepFun (fun e ω ↦ Z_unit ω e) P)
    (hZ_law : ∀ e : G.Dart,
      HasLaw (fun ω ↦ Z_unit ω e) (stdGaussian (EuclideanSpace ℝ (Fin u))) P)
    (hZ_data : Z_unit ⟂ᵢ[P] (fun ω ↦ (X ω, W ω, gradVal ω)))
    (hgrad_mem : ∀ j : { j : V // j ∈ honest }, ∀ c : Fin u,
      MemLp (fun ω ↦ gradVal ω 0 j.1 c) 2 P)
    (i : V) :
    Tendsto (fun v : ℝ≥0 ↦
        let Zv : Ω → ℕ → V → V → EuclideanSpace ℝ (Fin u) := fun ω _ a b ↦
          if h : G.Adj a b then √(v : ℝ) • Z_unit ω ⟨(a, b), h⟩ else 0
        mutualInfoRV (fun ω ↦ X ω i)
          (fun ω ↦ dflInterObs G honest tMax (X ω) (W ω) (gradVal ω) (Zv ω)) P)
      atTop (𝓝 (mutualInfoRV (fun ω ↦ X ω i)
        (fun ω ↦ dflLowerObs G honest tMax (X ω) (W ω) (gradVal ω)) P)) := by
  obtain ⟨d, M, _, hbound⟩ :=
    thm_pas2_gaussian_upper_bound G honest tMax u hX hW hg hZ hZ_indep hZ_law hZ_data hgrad_mem i
  let low : ℝ≥0∞ := mutualInfoRV (fun ω ↦ X ω i)
    (fun ω ↦ dflLowerObs G honest tMax (X ω) (W ω) (gradVal ω)) P
  let upper : ℝ≥0 → ℝ≥0∞ := fun v ↦ low + ENNReal.ofReal ((d : ℝ) / 2 * Real.log (1 + M / (v : ℝ)))
  have hle_low : ∀ v : ℝ≥0, low ≤
      mutualInfoRV (fun ω ↦ X ω i)
        (fun ω ↦ dflInterObs G honest tMax (X ω) (W ω) (gradVal ω)
          (scaledEdgeNoise G v (Z_unit ω))) P := fun v ↦
    thm_pas2_inter_ge_lower G honest tMax hX hW hg (measurable_scaledEdgeNoise G v hZ) i
  have hle_high : ∀ᶠ v : ℝ≥0 in atTop,
      mutualInfoRV (fun ω ↦ X ω i)
        (fun ω ↦ dflInterObs G honest tMax (X ω) (W ω) (gradVal ω)
          (scaledEdgeNoise G v (Z_unit ω))) P ≤ upper v :=
    Filter.eventually_atTop.2 ⟨(1 : ℝ≥0), fun v hv1 ↦
      hbound v (ne_of_gt (lt_of_lt_of_le one_pos hv1))⟩
  have hlog : Tendsto (fun v : ℝ≥0 ↦
      ENNReal.ofReal ((d : ℝ) / 2 * Real.log (1 + M / (v : ℝ)))) atTop (𝓝 0) := by
    have hcoe : Tendsto (fun v : ℝ≥0 ↦ (v : ℝ)) atTop atTop :=
      NNReal.tendsto_coe_atTop.mpr tendsto_id
    have hdiv : Tendsto (fun v : ℝ≥0 ↦ M / (v : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hcoe
    have harg : Tendsto (fun v : ℝ≥0 ↦ 1 + M / (v : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hdiv
    have hln : Tendsto (fun v : ℝ≥0 ↦ Real.log (1 + M / (v : ℝ))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp harg
    have hmul : Tendsto (fun v : ℝ≥0 ↦ (d : ℝ) / 2 * Real.log (1 + M / (v : ℝ))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hln
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hmul
  have hup_tend : Tendsto upper atTop (𝓝 low) := by
    simpa [upper] using tendsto_const_nhds.add hlog
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_tend
    (Filter.Eventually.of_forall hle_low) hle_high

end GraphGaussianBounds

end Papers.arxiv_2407_09324
