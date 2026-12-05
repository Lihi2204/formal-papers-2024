module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manas Bhatnagar, Robin Young, "A Convergent
   Front Tracking Scheme", arXiv:2411.09086, https://arxiv.org/abs/2411.09086. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09086.InitBounds
public import Papers.arxiv_2411_09086.CenteredWave
public import Papers.arxiv_2411_09086.WaveBookkeeping
public import Papers.arxiv_2411_09086.BVPartition
public import Papers.arxiv_2411_09086.WeakStar

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Wave-Sequence Reconstruction and BV Equivalence

Section 5.1 reconstruction $U(x, t) = u_0 + u^d(x, t) + \sum_k u_k^c(x, t)$ (`\eqref{nokol}`)
from Manas Bhatnagar and Robin Young, *Weak\* solutions III: A convergent
front tracking scheme* (`arXiv:2411.09086`), formalized under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2411_09086

open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Section 5.1 Reconstruction Definitions -/

section ReconstructionDefs

variable {N : ℕ}

/-- Non-overlapping same-family condition `\eqref{nokol}`. -/
def HasNoSameFamilyOverlap (L : ConservationLaw N) (Γ : WaveSequence N) (t : ℝ) : Prop :=
  ∀ j' j : Fin Γ.count, j' < j → (Γ.waves j').family = (Γ.waves j).family →
    (∀ i : Fin Γ.count, j' < i → i < j → (Γ.waves i).family ≠ (Γ.waves j).family) →
    (Γ.waves j').rightEdge L t ≤ (Γ.waves j).leftEdge L t

theorem hasNoSameFamilyOverlap_def (L : ConservationLaw N) (Γ : WaveSequence N) (t : ℝ) :
    HasNoSameFamilyOverlap L Γ t ↔ ∀ j' j : Fin Γ.count, j' < j →
      (Γ.waves j').family = (Γ.waves j).family →
      (∀ i : Fin Γ.count, j' < i → i < j → (Γ.waves i).family ≠ (Γ.waves j).family) →
      (Γ.waves j').rightEdge L t ≤ (Γ.waves j).leftEdge L t := Iff.rfl

/-- Left and right support endpoints of a wave front at time $t$. -/
noncomputable def waveSupportLeft (L : ConservationLaw N) (γ : WaveFront N) (t : ℝ) : ℝ :=
  if 0 < γ.width ∧ 0 < γ.widthAt t then γ.leftEdge L t else γ.pos t

theorem waveSupportLeft_def (L : ConservationLaw N) (γ : WaveFront N) (t : ℝ) :
    waveSupportLeft L γ t =
      if 0 < γ.width ∧ 0 < γ.widthAt t then γ.leftEdge L t else γ.pos t := by rw [waveSupportLeft]

/-- Right support endpoint of a wave front at time $t$. -/
noncomputable def waveSupportRight (L : ConservationLaw N) (γ : WaveFront N) (t : ℝ) : ℝ :=
  if 0 < γ.width ∧ 0 < γ.widthAt t then γ.rightEdge L t else γ.pos t

theorem waveSupportRight_def (L : ConservationLaw N) (γ : WaveFront N) (t : ℝ) :
    waveSupportRight L γ t =
      if 0 < γ.width ∧ 0 < γ.widthAt t then γ.rightEdge L t else γ.pos t := by
  rw [waveSupportRight]

/-- Discontinuous part $u^d(x, t) := \sum_{j'} (u_{j'} - u_{j'-1}) H(x - x_{j'}^p(t))$. -/
noncomputable def reconDiscont (Γ : WaveSequence N) (t x : ℝ) : EuclideanSpace ℝ (Fin N) :=
  ∑ j : Fin Γ.count, if (Γ.waves j).width ≤ 0 ∨ (Γ.waves j).widthAt t ≤ 0 then
    heavisideMidpoint (x - (Γ.waves j).pos t) • ((Γ.waves j).rightLevel - (Γ.waves j).leftLevel)
  else 0

theorem reconDiscont_def (Γ : WaveSequence N) (t x : ℝ) : reconDiscont Γ t x =
    ∑ j : Fin Γ.count, if (Γ.waves j).width ≤ 0 ∨ (Γ.waves j).widthAt t ≤ 0 then
      heavisideMidpoint (x - (Γ.waves j).pos t) •
        ((Γ.waves j).rightLevel - (Γ.waves j).leftLevel) else 0 := by rw [reconDiscont]

/-- Smoothed Heaviside profile $\Phi_j(x)$ of a simple wave $\gamma$ at time $t$
(`\eqref{4942}`). -/
noncomputable def smoothedHeaviside {L : ConservationLaw N} (W : WaveCurveFamily L)
    (γ : WaveFront N) (t x : ℝ) : EuclideanSpace ℝ (Fin N) :=
  centeredWaveInitial W γ.family γ.leftLevel γ.strength
    (γ.rightEdge L t - γ.leftEdge L t) (x - γ.leftEdge L t) - γ.leftLevel

theorem smoothedHeaviside_def {L : ConservationLaw N} (W : WaveCurveFamily L)
    (γ : WaveFront N) (t x : ℝ) :
    smoothedHeaviside W γ t x = centeredWaveInitial W γ.family γ.leftLevel γ.strength
      (γ.rightEdge L t - γ.leftEdge L t) (x - γ.leftEdge L t) - γ.leftLevel := by
  rw [smoothedHeaviside]

theorem smoothedHeaviside_of_le_leftEdge {L : ConservationLaw N} (W : WaveCurveFamily L)
    (γ : WaveFront N) (t : ℝ) {x : ℝ} (hx : x ≤ γ.leftEdge L t) :
    smoothedHeaviside W γ t x = 0 := by
  rw [smoothedHeaviside_def, centeredWaveInitial_def]
  have hx0 : x - γ.leftEdge L t ≤ 0 := sub_nonpos.mpr hx
  by_cases hζ : γ.strength = 0
  · simp [hζ]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hζ),
      ite_eq_left_iff.mpr (fun h ↦ absurd hx0 h), sub_self]

theorem smoothedHeaviside_of_ge_rightEdge {L : ConservationLaw N} (W : WaveCurveFamily L)
    (γ : WaveFront N) (t : ℝ) (huL : γ.leftLevel ∈ L.domain)
    (hR : γ.rightLevel = W.simpleCurve γ.family γ.leftLevel γ.strength)
    (hlt : γ.leftEdge L t < γ.rightEdge L t) {x : ℝ} (hx : γ.rightEdge L t ≤ x) :
    smoothedHeaviside W γ t x = γ.rightLevel - γ.leftLevel := by
  rw [smoothedHeaviside_def, centeredWaveInitial_def]
  by_cases hζ : γ.strength = 0
  · simp [hζ, hR, W.simpleCurve_zero γ.family γ.leftLevel huL]
  · have hx0 : ¬ x - γ.leftEdge L t ≤ 0 := not_le.mpr (sub_pos.mpr (hlt.trans_le hx))
    have hxw : γ.rightEdge L t - γ.leftEdge L t ≤ x - γ.leftEdge L t := sub_le_sub_right hx _
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hζ), ite_eq_right_iff.mpr (fun h ↦ absurd h hx0),
      ite_eq_left_iff.mpr (fun h ↦ absurd hxw h), hR]

theorem smoothedHeaviside_eq_centeredSimpleWave {L : ConservationLaw N} (W : WaveCurveFamily L)
    (γ : WaveFront N) (t x : ℝ) :
    smoothedHeaviside W γ t x = centeredSimpleWave W γ.family γ.leftLevel γ.strength
      (γ.rightEdge L t - γ.leftEdge L t) 0 (x - γ.leftEdge L t) - γ.leftLevel := by
  rw [smoothedHeaviside_def, centeredSimpleWave_zero]

private lemma eVariationOn_shift_sub {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) (a : ℝ)
    (c : E) : eVariationOn (fun x ↦ f (x - a) - c) Set.univ = eVariationOn f Set.univ := by
  have himg : (fun x ↦ x - a) '' Set.univ = Set.univ :=
    Set.ext fun y ↦ ⟨fun _ ↦ mem_univ y, fun _ ↦ ⟨y + a, mem_univ _, by ring⟩⟩
  have hcomp := eVariationOn.comp_eq_of_monotoneOn (t := Set.univ) f (fun x ↦ x - a)
    (fun _ _ _ _ h ↦ sub_le_sub_right h _)
  rw [Set.image_univ, ← Set.image_univ, himg] at hcomp
  have h1 : LipschitzWith 1 (fun u : E ↦ u - c) :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by simp [dist_eq_norm]
  have h2 : LipschitzWith 1 (fun u : E ↦ u + c) :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by simp [dist_eq_norm]
  rw [Function.comp_def] at hcomp
  refine le_antisymm ?_ ?_
  · calc eVariationOn (fun x ↦ f (x - a) - c) Set.univ
        ≤ eVariationOn (fun x ↦ f (x - a)) Set.univ := by
          simpa only [Function.comp_def, ENNReal.coe_one, one_mul] using
            h1.lipschitzOnWith.comp_eVariationOn_le (g := fun x ↦ f (x - a)) (s := Set.univ)
              (mapsTo_univ _ _)
      _ = eVariationOn f Set.univ := hcomp
  · calc eVariationOn f Set.univ
        = eVariationOn (fun x ↦ f (x - a)) Set.univ := hcomp.symm
      _ ≤ eVariationOn (fun x ↦ f (x - a) - c) Set.univ := by
          simpa only [Function.comp_def, sub_add_cancel, ENNReal.coe_one, one_mul] using
            h2.lipschitzOnWith.comp_eVariationOn_le (g := fun x ↦ f (x - a) - c) (s := Set.univ)
              (mapsTo_univ _ _)

theorem eVariationOn_smoothedHeaviside_le {L : ConservationLaw N} (W : WaveCurveFamily L)
    (γ : WaveFront N) (t : ℝ) (hgnl : L.IsGenuinelyNonlinear γ.family)
    (huL : γ.leftLevel ∈ L.domain) (hζ : γ.strength ∈ W.simpleDomain γ.family γ.leftLevel)
    (hlt : γ.strength ≠ 0 → γ.leftEdge L t < γ.rightEdge L t) {Mr : ℝ} (hMr0 : 0 ≤ Mr)
    (hMr : ∀ ζ ∈ uIcc 0 γ.strength,
      ‖L.eigenvec γ.family (W.simpleCurve γ.family γ.leftLevel ζ)‖ ≤ Mr) :
    eVariationOn (smoothedHeaviside W γ t) Set.univ ≤ ENNReal.ofReal (Mr * |γ.strength|) := by
  by_cases hζ0 : γ.strength = 0
  · have h0 : smoothedHeaviside W γ t = fun _ ↦ 0 := funext fun x ↦ by
      simp [smoothedHeaviside_def, centeredWaveInitial_def, hζ0]
    rw [h0, eVariationOn.constant_on (f := fun _ ↦ (0 : EuclideanSpace ℝ (Fin N)))
      (fun _ hx _ hy ↦ by rcases hx with ⟨_, _, rfl⟩; rcases hy with ⟨_, _, rfl⟩; rfl)]
    exact zero_le
  · rw [show smoothedHeaviside W γ t = fun x ↦ centeredWaveInitial W γ.family γ.leftLevel γ.strength
        (γ.rightEdge L t - γ.leftEdge L t) (x - γ.leftEdge L t) - γ.leftLevel from
      funext (smoothedHeaviside_def W γ t), eVariationOn_shift_sub]
    exact eVariationOn_centeredWaveInitial_le W hgnl huL hζ (sub_pos.mpr (hlt hζ0)) hMr0 hMr

/-- Continuous $k$-family profile $u_k^c(x, t) := \sum_{j, k_j = k, \text{simple}} \Phi_j(x)$. -/
noncomputable def reconContFamily {L : ConservationLaw N} (W : WaveCurveFamily L)
    (Γ : WaveSequence N) (k : Fin N) (t x : ℝ) : EuclideanSpace ℝ (Fin N) :=
  ∑ j : Fin Γ.count,
    if (Γ.waves j).family = k ∧ 0 < (Γ.waves j).width ∧ 0 < (Γ.waves j).widthAt t then
      smoothedHeaviside W (Γ.waves j) t x else 0

theorem reconContFamily_def {L : ConservationLaw N} (W : WaveCurveFamily L)
    (Γ : WaveSequence N) (k : Fin N) (t x : ℝ) : reconContFamily W Γ k t x = ∑ j : Fin Γ.count,
      if (Γ.waves j).family = k ∧ 0 < (Γ.waves j).width ∧ 0 < (Γ.waves j).widthAt t then
        smoothedHeaviside W (Γ.waves j) t x else 0 := by rw [reconContFamily]

/-- Combined $k$-family summand $g_k(x, t)$ from `\label{lem:recon}`. -/
noncomputable def reconFamilyComponent {L : ConservationLaw N} (W : WaveCurveFamily L)
    (Γ : WaveSequence N) (k : Fin N) (t x : ℝ) : EuclideanSpace ℝ (Fin N) :=
  reconContFamily W Γ k t x + ∑ j : Fin Γ.count,
    if (Γ.waves j).family = k ∧ ((Γ.waves j).width ≤ 0 ∨ (Γ.waves j).widthAt t ≤ 0) then
      heavisideMidpoint (x - (Γ.waves j).pos t) •
        ((Γ.waves j).rightLevel - (Γ.waves j).leftLevel) else 0

theorem reconFamilyComponent_def {L : ConservationLaw N} (W : WaveCurveFamily L)
    (Γ : WaveSequence N) (k : Fin N) (t x : ℝ) :
    reconFamilyComponent W Γ k t x = reconContFamily W Γ k t x + ∑ j : Fin Γ.count,
      if (Γ.waves j).family = k ∧ ((Γ.waves j).width ≤ 0 ∨ (Γ.waves j).widthAt t ≤ 0) then
        heavisideMidpoint (x - (Γ.waves j).pos t) •
          ((Γ.waves j).rightLevel - (Γ.waves j).leftLevel) else 0 := by rw [reconFamilyComponent]

/-- Full reconstructed BV profile $U(x, t) := u_0 + u^d(x, t) + \sum_{k=1}^N u_k^c(x, t)$. -/
noncomputable def reconstructWaveSeq {L : ConservationLaw N} (W : WaveCurveFamily L)
    (uLeft : EuclideanSpace ℝ (Fin N)) (Γ : WaveSequence N) (t x : ℝ) :
    EuclideanSpace ℝ (Fin N) :=
  uLeft + reconDiscont Γ t x + ∑ k : Fin N, reconContFamily W Γ k t x

theorem reconstructWaveSeq_def {L : ConservationLaw N} (W : WaveCurveFamily L)
    (uLeft : EuclideanSpace ℝ (Fin N)) (Γ : WaveSequence N) (t x : ℝ) :
    reconstructWaveSeq W uLeft Γ t x =
      uLeft + reconDiscont Γ t x + ∑ k : Fin N, reconContFamily W Γ k t x := by
  rw [reconstructWaveSeq]

theorem reconstructWaveSeq_eq_add_sum_familyComponent {L : ConservationLaw N}
    (W : WaveCurveFamily L) (uLeft : EuclideanSpace ℝ (Fin N)) (Γ : WaveSequence N)
    (t x : ℝ) :
    reconstructWaveSeq W uLeft Γ t x = uLeft + ∑ k : Fin N, reconFamilyComponent W Γ k t x := by
  rw [reconstructWaveSeq_def]; simp_rw [reconFamilyComponent_def, Finset.sum_add_distrib]
  have hsum_d : reconDiscont Γ t x = ∑ k : Fin N, ∑ j : Fin Γ.count,
      if (Γ.waves j).family = k ∧ ((Γ.waves j).width ≤ 0 ∨ (Γ.waves j).widthAt t ≤ 0) then
        heavisideMidpoint (x - (Γ.waves j).pos t) •
          ((Γ.waves j).rightLevel - (Γ.waves j).leftLevel) else 0 := by
    rw [reconDiscont_def, Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hd : (Γ.waves j).width ≤ 0 ∨ (Γ.waves j).widthAt t ≤ 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hd h)]
      rw [Finset.sum_congr rfl fun k _ ↦ if_congr (and_iff_left hd) rfl rfl]
      rw [Finset.sum_ite_eq Finset.univ (Γ.waves j).family,
        ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ _) h)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd)]
      exact (Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.2 hd).symm
  rw [hsum_d]; abel

end ReconstructionDefs

/-! ### 3. Lemma `lem:recon`: Upper Bound and Two-Sided BV Equivalence -/

section ReconBVEquivalence

variable {N : ℕ}

private lemma eVariationOn_add_const_left {E : Type*} [NormedAddCommGroup E] (f : ℝ → E)
    (c : E) : eVariationOn (fun x ↦ c + f x) Set.univ = eVariationOn f Set.univ := by
  simpa [sub_neg_eq_add, add_comm] using eVariationOn_shift_sub f 0 (-c)

private lemma eVariationOn_finset_sum_le {E : Type*} [NormedAddCommGroup E] {ι : Type*}
    (s : Finset ι) (f : ι → ℝ → E) :
    eVariationOn (fun x ↦ ∑ i ∈ s, f i x) Set.univ ≤ ∑ i ∈ s, eVariationOn (f i) Set.univ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (eVariationOn.constant_on (f := fun _ ↦ (0 : E))
      (fun _ hx _ hy ↦ by rcases hx with ⟨_, _, rfl⟩; rcases hy with ⟨_, _, rfl⟩; rfl)).le
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]; exact eVariationOn.add_le.trans (add_le_add le_rfl ih)

private lemma sum_ite_eq_equiv {n m : ℕ} {M : Type*} [AddCommMonoid M] (P : Fin n → Prop)
    [DecidablePred P] (idx : Fin m ≃ {j : Fin n // P j}) (f : Fin n → M) :
    (∑ j : Fin n, if P j then f j else 0) = ∑ a : Fin m, f (idx a).1 := by
  rw [← Finset.sum_filter (p := P), ← Finset.sum_coe_sort]
  exact (Equiv.sum_comp (idx.trans (Equiv.subtypeEquivRight fun j ↦ by simp))
    (fun j ↦ f j.1)).symm

private noncomputable def waveTerm {L : ConservationLaw N} (W : WaveCurveFamily L)
    (γ : WaveFront N) (t x : ℝ) : EuclideanSpace ℝ (Fin N) :=
  if 0 < γ.width ∧ 0 < γ.widthAt t then smoothedHeaviside W γ t x
  else heavisideMidpoint (x - γ.pos t) • (γ.rightLevel - γ.leftLevel)

private lemma reconFamilyComponent_eq_waveTerm {L : ConservationLaw N} (W : WaveCurveFamily L)
    (Γ : WaveSequence N) (k : Fin N) (t x : ℝ) :
    reconFamilyComponent W Γ k t x = (0 : EuclideanSpace ℝ (Fin N)) +
      ∑ j : Fin Γ.count, if (Γ.waves j).family = k then waveTerm W (Γ.waves j) t x else 0 := by
  rw [reconFamilyComponent_def, reconContFamily_def, zero_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hf : (Γ.waves j).family = k
  · by_cases hs : 0 < (Γ.waves j).width ∧ 0 < (Γ.waves j).widthAt t
    · have hns : ¬ ((Γ.waves j).width ≤ 0 ∨ (Γ.waves j).widthAt t ≤ 0) := by
        rintro (h | h) <;> linarith [hs.1, hs.2]
      dsimp only [waveTerm]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hf, hs⟩ h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hns), add_zero,
        ite_eq_left_iff.mpr (fun h ↦ absurd hf h), ite_eq_left_iff.mpr (fun h ↦ absurd hs h)]
    · have hns : (Γ.waves j).width ≤ 0 ∨ (Γ.waves j).widthAt t ≤ 0 :=
        (le_or_gt (Γ.waves j).width 0).elim Or.inl fun h ↦ Or.inr (not_lt.mp fun h2 ↦ hs ⟨h, h2⟩)
      dsimp only [waveTerm]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hs), zero_add,
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hf, hns⟩ h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hf h), ite_eq_right_iff.mpr (fun h ↦ absurd h hs)]
  · simp [hf]

private lemma reconstructWaveSeq_eq_waveTerm {L : ConservationLaw N} (W : WaveCurveFamily L)
    (uLeft : EuclideanSpace ℝ (Fin N)) (Γ : WaveSequence N) (t x : ℝ) :
    reconstructWaveSeq W uLeft Γ t x =
      uLeft + ∑ j : Fin Γ.count, waveTerm W (Γ.waves j) t x := by
  rw [reconstructWaveSeq_eq_add_sum_familyComponent]; simp_rw [reconFamilyComponent_eq_waveTerm,
    zero_add]
  congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_ite_eq Finset.univ (Γ.waves j).family,
    ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ _) h]

private lemma eVariationOn_waveSum_le {L : ConservationLaw N} (W : WaveCurveFamily L)
    {Γ : WaveSequence N} {t : ℝ} (hcons : IsConsistentWaveSequence L W Γ t)
    (uLeft : EuclideanSpace ℝ (Fin N)) (P : Fin Γ.count → Prop) [DecidablePred P]
    {Mr Ce : ℝ} (hMr0 : 0 ≤ Mr) (_hCe0 : 0 ≤ Ce)
    (hMr_j : ∀ j : Fin Γ.count, P j → 0 < (Γ.waves j).width → 0 < (Γ.waves j).widthAt t →
      ∀ s ∈ uIcc 0 (Γ.waves j).strength,
        ‖L.eigenvec (Γ.waves j).family (W.simpleCurve (Γ.waves j).family (Γ.waves j).leftLevel s)‖ ≤
          Mr)
    (hEdge : ∀ j : Fin Γ.count, P j → 0 < (Γ.waves j).width → 0 < (Γ.waves j).widthAt t →
      (Γ.waves j).strength ≠ 0 → (Γ.waves j).leftEdge L t < (Γ.waves j).rightEdge L t)
    (hElem : ∀ j : Fin Γ.count, P j → (Γ.waves j).width ≤ 0 ∨ (Γ.waves j).widthAt t ≤ 0 →
      ‖(Γ.waves j).rightLevel - (Γ.waves j).leftLevel‖ ≤ Ce * |(Γ.waves j).strength|) :
    eVariationOn (fun x ↦ uLeft + ∑ j : Fin Γ.count,
        if P j then waveTerm W (Γ.waves j) t x else 0) Set.univ ≤
      ENNReal.ofReal (max Mr Ce * ∑ j : Fin Γ.count,
        if P j then |(Γ.waves j).strength| else 0) := by
  have hc := (isConsistentWaveSequence_def L W Γ t).mp hcons
  rw [eVariationOn_add_const_left]; refine (eVariationOn_finset_sum_le Finset.univ _).trans ?_
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by split_ifs <;> positivity)]
  refine Finset.sum_le_sum fun j _ ↦ ?_; split_ifs with hj
  · by_cases hs : 0 < (Γ.waves j).width ∧ 0 < (Γ.waves j).widthAt t
    · simp only [waveTerm, ite_eq_left hs]
      rcases hc.2.2.2.2.1 j with h0 | hsim
      · exact absurd hs.1 h0.1.not_gt
      · exact (eVariationOn_smoothedHeaviside_le W (Γ.waves j) t hsim.2.1 (hc.2.1 j).1 hsim.2.2.1
          (hEdge j hj hs.1 hs.2) hMr0 (hMr_j j hj hs.1 hs.2)).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)))
    · have hns : (Γ.waves j).width ≤ 0 ∨ (Γ.waves j).widthAt t ≤ 0 :=
        (le_or_gt (Γ.waves j).width 0).elim Or.inl fun h ↦ Or.inr (not_lt.mp fun h2 ↦ hs ⟨h, h2⟩)
      have hfun : (fun x ↦ waveTerm W (Γ.waves j) t x) =
          piecewiseStepSum (0 : EuclideanSpace ℝ (Fin N)) (fun _ : Fin 1 ↦ (Γ.waves j).pos t)
            (fun _ : Fin 1 ↦ (Γ.waves j).rightLevel - (Γ.waves j).leftLevel) := funext fun x ↦ by
        dsimp only [waveTerm]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs]
        simp [piecewiseStepSum_def]
      rw [hfun]; refine (eVariationOn_piecewiseStepSum_le _ _ _).trans ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((hElem j hj hns).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)))
  · rw [eVariationOn.constant_on (f := fun _ ↦ (0 : EuclideanSpace ℝ (Fin N)))
      (fun _ hx _ hy ↦ by rcases hx with ⟨_, _, rfl⟩; rcases hy with ⟨_, _, rfl⟩; rfl)]
    exact zero_le

/-- Unconditional upper BV bound on `reconContFamily` uniform over wave sequences and times,
depending only on `L` and compact `K`. -/
theorem eVariationOn_reconContFamily_le {L : ConservationLaw N} (W : WaveCurveFamily L)
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K) (hKU : K ⊆ L.domain) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (Γ : WaveSequence N) (t : ℝ),
      IsConsistentWaveSequence L W Γ t →
      (∀ j : Fin Γ.count, 0 < (Γ.waves j).width → 0 < (Γ.waves j).widthAt t →
        ∀ s ∈ uIcc 0 (Γ.waves j).strength,
          W.simpleCurve (Γ.waves j).family (Γ.waves j).leftLevel s ∈ K) →
      (∀ j : Fin Γ.count, 0 < (Γ.waves j).width → 0 < (Γ.waves j).widthAt t →
        (Γ.waves j).strength ≠ 0 → (Γ.waves j).leftEdge L t < (Γ.waves j).rightEdge L t) →
      ∀ k : Fin N,
        eVariationOn (reconContFamily W Γ k t) Set.univ ≤
          ENNReal.ofReal (C' * ∑ j : Fin Γ.count,
            if (Γ.waves j).family = k ∧ 0 < (Γ.waves j).width ∧ 0 < (Γ.waves j).widthAt t then
              |(Γ.waves j).strength| else 0) := by
  classical
  obtain ⟨_, Mr, _, _, _, hMr0, _, _, hMr, _, _⟩ := compact_eigenvec_bounds L hK hKU
  refine ⟨Mr + 1, by linarith, fun Γ t hcons hK_simple hEdge k ↦ ?_⟩
  let P : Fin Γ.count → Prop := fun j ↦
    (Γ.waves j).family = k ∧ 0 < (Γ.waves j).width ∧ 0 < (Γ.waves j).widthAt t
  rw [show reconContFamily W Γ k t = fun x ↦ (0 : EuclideanSpace ℝ (Fin N)) +
      ∑ j : Fin Γ.count, if P j then waveTerm W (Γ.waves j) t x else 0 from funext fun x ↦ by
    rw [reconContFamily_def, zero_add]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : P j
    · dsimp only [waveTerm]; rw [ite_eq_left_iff.mpr (fun h' ↦ absurd h h'),
        ite_eq_left_iff.mpr (fun h' ↦ absurd h h'), ite_eq_left_iff.mpr (fun h' ↦ absurd h.2 h')]
    · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h),
        ite_eq_right_iff.mpr (fun h' ↦ absurd h' h)]]
  refine (eVariationOn_waveSum_le W hcons 0 P hMr0 le_rfl
    (fun j _ h1 h2 s hs ↦ (hMr _ _ (hK_simple j h1 h2 s hs)).2)
    (fun j _ h1 h2 hζ ↦ hEdge j h1 h2 hζ)
    (fun j hj hns ↦ by rcases hns with h | h <;> [linarith [hj.2.1]; linarith [hj.2.2]])).trans ?_
  rw [max_eq_left hMr0]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith)
    (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity))

/-- Unconditional upper BV bound on `reconstructWaveSeq` via $U = u_0 + \sum_k g_k$, uniform over
left states, wave sequences, and times. -/
theorem eVariationOn_reconstructWaveSeq_le {L : ConservationLaw N} (W : WaveCurveFamily L)
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K) (hKU : K ⊆ L.domain)
    {Ce : ℝ} (hCe0 : 0 ≤ Ce) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (uLeft : EuclideanSpace ℝ (Fin N)) (Γ : WaveSequence N) (t : ℝ),
      IsConsistentWaveSequence L W Γ t →
      (∀ j : Fin Γ.count, 0 < (Γ.waves j).width → 0 < (Γ.waves j).widthAt t →
        ∀ s ∈ uIcc 0 (Γ.waves j).strength,
          W.simpleCurve (Γ.waves j).family (Γ.waves j).leftLevel s ∈ K) →
      (∀ j : Fin Γ.count, 0 < (Γ.waves j).width → 0 < (Γ.waves j).widthAt t →
        (Γ.waves j).strength ≠ 0 → (Γ.waves j).leftEdge L t < (Γ.waves j).rightEdge L t) →
      (∀ j : Fin Γ.count, (Γ.waves j).width ≤ 0 ∨ (Γ.waves j).widthAt t ≤ 0 →
        ‖(Γ.waves j).rightLevel - (Γ.waves j).leftLevel‖ ≤ Ce * |(Γ.waves j).strength|) →
      eVariationOn (reconstructWaveSeq W uLeft Γ t) Set.univ ≤
        ENNReal.ofReal (C' * Γ.variation) := by
  classical
  obtain ⟨_, Mr, _, _, _, hMr0, _, _, hMr, _, _⟩ := compact_eigenvec_bounds L hK hKU
  refine ⟨max Mr Ce + 1, by positivity, fun uLeft Γ t hcons hK_simple hEdge hElem ↦ ?_⟩
  rw [show reconstructWaveSeq W uLeft Γ t = fun x ↦ uLeft + ∑ j : Fin Γ.count,
      if True then waveTerm W (Γ.waves j) t x else 0 from
    funext fun x ↦ by simp [reconstructWaveSeq_eq_waveTerm]]
  refine (eVariationOn_waveSum_le W hcons uLeft (fun _ ↦ True) hMr0 hCe0
    (fun j _ h1 h2 s hs ↦ (hMr _ _ (hK_simple j h1 h2 s hs)).2)
    (fun j _ h1 h2 hζ ↦ hEdge j h1 h2 hζ) (fun j _ ↦ hElem j)).trans ?_
  rw [WaveSequence.variation_def]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul (by linarith) (by simp)
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity))

/-- Separated-support predicate on a subset `P : Fin Γ.count → Prop` at time `t`. -/
def SeparatedSubsetSupports (L : ConservationLaw N) (Γ : WaveSequence N) (t : ℝ)
    (P : Fin Γ.count → Prop) : Prop :=
  (∀ j : Fin Γ.count, P j → waveSupportLeft L (Γ.waves j) t ≤ waveSupportRight L (Γ.waves j) t) ∧
  (∀ j : Fin Γ.count, P j → 0 < (Γ.waves j).width → 0 < (Γ.waves j).widthAt t →
    (Γ.waves j).strength ≠ 0 → (Γ.waves j).leftEdge L t < (Γ.waves j).rightEdge L t) ∧
  ∀ j' j : Fin Γ.count, P j' → P j → j' < j →
    if (0 < (Γ.waves j').width ∧ 0 < (Γ.waves j').widthAt t) ∧
       (0 < (Γ.waves j).width ∧ 0 < (Γ.waves j).widthAt t) then
      (Γ.waves j').rightEdge L t ≤ (Γ.waves j).leftEdge L t
    else waveSupportRight L (Γ.waves j') t < waveSupportLeft L (Γ.waves j) t

/-- Definitional characterization of `SeparatedSubsetSupports`. -/
theorem separatedSubsetSupports_def (L : ConservationLaw N) (Γ : WaveSequence N) (t : ℝ)
    (P : Fin Γ.count → Prop) :
    SeparatedSubsetSupports L Γ t P ↔
      (∀ j : Fin Γ.count, P j →
        waveSupportLeft L (Γ.waves j) t ≤ waveSupportRight L (Γ.waves j) t) ∧
      (∀ j : Fin Γ.count, P j → 0 < (Γ.waves j).width → 0 < (Γ.waves j).widthAt t →
        (Γ.waves j).strength ≠ 0 → (Γ.waves j).leftEdge L t < (Γ.waves j).rightEdge L t) ∧
      ∀ j' j : Fin Γ.count, P j' → P j → j' < j →
        if (0 < (Γ.waves j').width ∧ 0 < (Γ.waves j').widthAt t) ∧
           (0 < (Γ.waves j).width ∧ 0 < (Γ.waves j).widthAt t) then
          (Γ.waves j').rightEdge L t ≤ (Γ.waves j).leftEdge L t
        else waveSupportRight L (Γ.waves j') t < waveSupportLeft L (Γ.waves j) t :=
  Iff.rfl

/-- Separated-support predicate on the waves of family `k` at time `t`. -/
def SeparatedFamilySupports (L : ConservationLaw N) (Γ : WaveSequence N) (k : Fin N)
    (t : ℝ) : Prop := SeparatedSubsetSupports L Γ t fun j ↦ (Γ.waves j).family = k

/-- Definitional characterization of `SeparatedFamilySupports`. -/
theorem separatedFamilySupports_def (L : ConservationLaw N) (Γ : WaveSequence N) (k : Fin N)
    (t : ℝ) :
    SeparatedFamilySupports L Γ k t ↔
      SeparatedSubsetSupports L Γ t fun j ↦ (Γ.waves j).family = k :=
  Iff.rfl

/-- Global separated-support predicate across all waves of `Γ` at time `t`. -/
def SeparatedWaveSupports (L : ConservationLaw N) (Γ : WaveSequence N) (t : ℝ) : Prop :=
  SeparatedSubsetSupports L Γ t fun _ ↦ True

/-- Definitional characterization of `SeparatedWaveSupports`. -/
theorem separatedWaveSupports_def (L : ConservationLaw N) (Γ : WaveSequence N) (t : ℝ) :
    SeparatedWaveSupports L Γ t ↔ SeparatedSubsetSupports L Γ t fun _ ↦ True :=
  Iff.rfl

private lemma build_sep_endpoints {L : ConservationLaw N} {Γ : WaveSequence N} {t : ℝ}
    {P : Fin Γ.count → Prop} (hsep : SeparatedSubsetSupports L Γ t P) :
    ∃ (m : ℕ) (idx : Fin m ≃ {j : Fin Γ.count // P j}) (l r : Fin m → ℝ),
      (∀ a, l a ≤ r a) ∧ (∀ a b : Fin m, a < b → r a ≤ l b) ∧
      (∀ a, ¬ (0 < (Γ.waves (idx a).1).width ∧ 0 < (Γ.waves (idx a).1).widthAt t) →
        l a < (Γ.waves (idx a).1).pos t ∧ (Γ.waves (idx a).1).pos t < r a) ∧
      (∀ a, 0 < (Γ.waves (idx a).1).width ∧ 0 < (Γ.waves (idx a).1).widthAt t →
        l a = (Γ.waves (idx a).1).leftEdge L t ∧ r a = (Γ.waves (idx a).1).rightEdge L t) := by
  classical
  let S := Finset.univ.filter P; let idx0 := S.orderIsoOfFin rfl
  let idx : Fin S.card ≃ {j : Fin Γ.count // P j} :=
    idx0.toEquiv.trans (Equiv.subtypeEquivRight fun j ↦ by simp [S])
  have hsm : StrictMono fun a : Fin S.card ↦ (idx a).1 := fun a b hab ↦ idx0.strictMono hab
  let isSim : Fin S.card → Prop := fun a ↦
    0 < (Γ.waves (idx a).1).width ∧ 0 < (Γ.waves (idx a).1).widthAt t
  let l : Fin S.card → ℝ := fun a ↦ if isSim a then (Γ.waves (idx a).1).leftEdge L t
    else if h0 : a.val = 0 then (Γ.waves (idx a).1).pos t - 1
    else (waveSupportRight L (Γ.waves (idx ⟨a.val - 1, by omega⟩).1) t +
      (Γ.waves (idx a).1).pos t) / 2
  let r : Fin S.card → ℝ := fun a ↦ if isSim a then (Γ.waves (idx a).1).rightEdge L t
    else if h1 : a.val + 1 = S.card then (Γ.waves (idx a).1).pos t + 1
    else ((Γ.waves (idx a).1).pos t + waveSupportLeft L (Γ.waves (idx ⟨a.val +
      1, by omega⟩).1) t) / 2
  have hdis_lr : ∀ a, ¬ isSim a →
    l a < (Γ.waves (idx a).1).pos t ∧ (Γ.waves (idx a).1).pos t < r a := by
    intro a ha; dsimp only [l, r]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha,
      ite_eq_right_iff.mpr fun h ↦ absurd h ha]
    constructor
    · split_ifs with h0
      · linarith
      · have hlt := hsep.2.2 _ _ (idx ⟨a.val -
        1, by omega⟩).2 (idx a).2 (hsm (Fin.lt_def.mpr (by dsimp; omega)))
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 ha, waveSupportLeft_def,
          ite_eq_right_iff.mpr fun h ↦ absurd h ha] at hlt; linarith
    · split_ifs with h1
      · linarith
      · have hlt := hsep.2.2 _ _ (idx a).2 (idx ⟨a.val +
        1, by omega⟩).2 (hsm (Fin.lt_def.mpr (by dsimp; omega)))
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 ha, waveSupportRight_def,
          ite_eq_right_iff.mpr fun h ↦ absurd h ha] at hlt; linarith
  have hle : ∀ a, l a ≤ r a := fun a ↦ by
    by_cases ha : isSim a
    · dsimp only [l, r]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ha h,
      ite_eq_left_iff.mpr fun h ↦ absurd ha h]
      have h1 := hsep.1 _ (idx a).2; rwa [waveSupportLeft_def, waveSupportRight_def,
        ite_eq_left_iff.mpr fun h ↦ absurd ha h, ite_eq_left_iff.mpr fun h ↦ absurd ha h] at h1
    · exact ((hdis_lr a ha).1.trans (hdis_lr a ha).2).le
  have hstep : ∀ (i : ℕ) (hi : i + 1 < S.card), r ⟨i, by omega⟩ ≤ l ⟨i + 1, hi⟩ := fun i hi ↦ by
    let a : Fin S.card := ⟨i, by omega⟩; let b : Fin S.card := ⟨i + 1, hi⟩
    have hlt := hsep.2.2 _ _ (idx a).2 (idx b).2 (hsm (Fin.lt_def.mpr (by dsimp [a, b]; omega)))
    have hp1 : (⟨a.val + 1, by dsimp [a]; omega⟩ : Fin S.card) = b := Fin.ext (by dsimp [a, b])
    have hp2 : (⟨b.val - 1, by dsimp [b]; omega⟩ : Fin S.card) = a :=
      Fin.ext (by change i + 1 - 1 = i; omega)
    dsimp only [l, r]
    by_cases ha : isSim a <;> by_cases hb : isSim b
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ha h, ite_eq_left_iff.mpr fun h ↦ absurd hb h]
      rwa [ite_eq_left_iff.mpr fun h ↦ absurd ⟨ha, hb⟩ h] at hlt
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ha h, ite_eq_right_iff.mpr fun h ↦ absurd h hb,
        dite_eq_right (show b.val ≠ 0 by dsimp [b]; omega), hp2]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hb, waveSupportLeft_def,
        ite_eq_right_iff.mpr fun h ↦ absurd h hb] at hlt
      rw [waveSupportRight_def, ite_eq_left_iff.mpr fun h ↦ absurd ha h] at hlt ⊢; linarith
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha, ite_eq_left_iff.mpr fun h ↦ absurd hb h,
        dite_eq_right (show a.val + 1 ≠ S.card by dsimp [a]; omega), hp1]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 ha, waveSupportRight_def,
        ite_eq_right_iff.mpr fun h ↦ absurd h ha] at hlt
      rw [waveSupportLeft_def, ite_eq_left_iff.mpr fun h ↦ absurd hb h] at hlt ⊢; linarith
    · have hr_eq : ((Γ.waves (idx a).1).pos t +
          waveSupportLeft L (Γ.waves (idx ⟨a.val + 1, by dsimp [a]; omega⟩).1) t) / 2 =
          ((Γ.waves (idx a).1).pos t + waveSupportLeft L (Γ.waves (idx b).1) t) / 2 := by
        rw [hp1]
      have hl_eq : (waveSupportRight L (Γ.waves (idx ⟨b.val - 1, by dsimp [b]; omega⟩).1) t +
          (Γ.waves (idx b).1).pos t) / 2 =
          (waveSupportRight L (Γ.waves (idx a).1) t + (Γ.waves (idx b).1).pos t) / 2 := by
        rw [hp2]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha, ite_eq_right_iff.mpr fun h ↦ absurd h hb,
        dite_eq_right (show a.val + 1 ≠ S.card by dsimp [a]; omega),
        dite_eq_right (show b.val ≠ 0 by dsimp [b]; omega), hr_eq, hl_eq,
        waveSupportLeft_def, waveSupportRight_def,
        ite_eq_right_iff.mpr fun h ↦ absurd h hb, ite_eq_right_iff.mpr fun h ↦ absurd h ha]
  have hsep_lr : ∀ a b : Fin S.card, a < b → r a ≤ l b := fun a b hab ↦ by
    have hind : ∀ d j : ℕ, a.val + d + 1 = j → (hjb : j < S.card) → r a ≤ l ⟨j, hjb⟩ := fun d ↦
      Nat.rec (fun j hj hjb ↦ (hstep a.val (by omega)).trans_eq (congrArg l (Fin.ext (by omega))))
        (fun d ih j hj hjb ↦ (ih (a.val + d + 1) rfl (by omega)).trans ((hle _).trans
          ((hstep (a.val + d + 1) (by omega)).trans_eq (congrArg l (Fin.ext (by omega)))))) d
    exact hind (b.val - a.val - 1) b.val (by have : a.val < b.val := hab; omega) b.isLt
  refine ⟨S.card, idx, l, r, hle, hsep_lr, hdis_lr, fun a ha ↦ by
    dsimp only [l, r]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ha h,
      ite_eq_left_iff.mpr fun h ↦ absurd ha h]; exact ⟨rfl, rfl⟩⟩

private lemma sep_waveSum_diff {L : ConservationLaw N} (W : WaveCurveFamily L)
    (Γ : WaveSequence N) (t : ℝ) (uLeft : EuclideanSpace ℝ (Fin N)) (P : Fin Γ.count → Prop)
    [DecidablePred P] (hdom : ∀ j : Fin Γ.count, P j → (Γ.waves j).leftLevel ∈ L.domain)
    (hR_sim : ∀ j : Fin Γ.count, P j → 0 < (Γ.waves j).width → 0 < (Γ.waves j).widthAt t →
      (Γ.waves j).rightLevel = W.simpleCurve (Γ.waves j).family (Γ.waves j).leftLevel
        (Γ.waves j).strength)
    (hsep : SeparatedSubsetSupports L Γ t P) :
    ∃ (m : ℕ) (idx : Fin m ≃ {j : Fin Γ.count // P j}) (l r : Fin m → ℝ),
      (∀ a, l a ≤ r a) ∧ (∀ a b : Fin m, a < b → r a ≤ l b) ∧
      (∀ a, ¬ (0 < (Γ.waves (idx a).1).width ∧ 0 < (Γ.waves (idx a).1).widthAt t) →
        l a < (Γ.waves (idx a).1).pos t ∧ (Γ.waves (idx a).1).pos t < r a) ∧
      (∀ a, 0 < (Γ.waves (idx a).1).width ∧ 0 < (Γ.waves (idx a).1).widthAt t →
        l a = (Γ.waves (idx a).1).leftEdge L t ∧ r a = (Γ.waves (idx a).1).rightEdge L t) ∧
      ∀ a : Fin m,
        (uLeft + ∑ j : Fin Γ.count, if P j then waveTerm W (Γ.waves j) t (r a) else 0) -
        (uLeft + ∑ j : Fin Γ.count, if P j then waveTerm W (Γ.waves j) t (l a) else 0) =
        (Γ.waves (idx a).1).rightLevel - (Γ.waves (idx a).1).leftLevel := by
  classical
  obtain ⟨m, idx, l, r, hle, hsep_lr, hlr_dis, hlr_sim⟩ := build_sep_endpoints hsep
  refine ⟨m, idx, l, r, hle, hsep_lr, hlr_dis, hlr_sim, fun a ↦ ?_⟩
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single (idx a).1 ?_ (fun h ↦ absurd (Finset.mem_univ _) h)]
  · simp only [ite_eq_left (idx a).2]; dsimp only [waveTerm]
    by_cases hs : 0 < (Γ.waves (idx a).1).width ∧ 0 < (Γ.waves (idx a).1).widthAt t
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hs h, ite_eq_left_iff.mpr fun h ↦ absurd hs h]
      obtain ⟨hla, hra⟩ := hlr_sim a hs
      rw [hla, hra, smoothedHeaviside_of_le_leftEdge _ _ _ le_rfl, sub_zero]
      by_cases hζ : (Γ.waves (idx a).1).strength = 0
      · rw [hR_sim _ (idx a).2 hs.1 hs.2, hζ, W.simpleCurve_zero _ _ (hdom _ (idx a).2),
          sub_self, smoothedHeaviside_def, centeredWaveInitial_def]; simp [hζ]
      · exact smoothedHeaviside_of_ge_rightEdge W _ t (hdom _ (idx a).2)
          (hR_sim _ (idx a).2 hs.1 hs.2) (hsep.2.1 _ (idx a).2 hs.1 hs.2 hζ) le_rfl
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs, ite_eq_right_iff.mpr fun h ↦ absurd h hs]
      obtain ⟨hlp, hrp⟩ := hlr_dis a hs
      rw [heavisideMidpoint_of_pos (sub_pos.mpr hrp), heavisideMidpoint_of_neg (sub_neg.mpr hlp),
        one_smul, zero_smul, sub_zero]
  · intro j _ hj_ne; by_cases hj : P j
    · obtain ⟨b, hb⟩ := idx.surjective ⟨j, hj⟩
      have hba : b ≠ a := fun h ↦ hj_ne (congrArg Subtype.val (hb.symm.trans (congrArg idx h)))
      have hjb : j = (idx b).1 := congrArg Subtype.val hb.symm; subst hjb
      simp only [ite_eq_left hj]; dsimp only [waveTerm]
      rcases lt_or_gt_of_ne hba with hlt | hgt
      · by_cases hs : 0 < (Γ.waves (idx b).1).width ∧ 0 < (Γ.waves (idx b).1).widthAt t
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hs h, ite_eq_left_iff.mpr fun h ↦ absurd hs h]
          have hre : (Γ.waves (idx b).1).rightEdge L t ≤ l a :=
            (hlr_sim b hs).2.symm.trans_le (hsep_lr b a hlt)
          by_cases hζ : (Γ.waves (idx b).1).strength = 0
          · simp [smoothedHeaviside_def, centeredWaveInitial_def, hζ]
          · have hlt_b := hsep.2.1 _ (idx b).2 hs.1 hs.2 hζ
            rw [smoothedHeaviside_of_ge_rightEdge W _ t (hdom _ (idx b).2)
              (hR_sim _ (idx b).2 hs.1 hs.2) hlt_b (hre.trans (hle a)),
              smoothedHeaviside_of_ge_rightEdge W _ t (hdom _ (idx b).2)
              (hR_sim _ (idx b).2 hs.1 hs.2) hlt_b hre, sub_self]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs, ite_eq_right_iff.mpr fun h ↦ absurd h hs]
          have hp : (Γ.waves (idx b).1).pos t < l a := (hlr_dis b hs).2.trans_le (hsep_lr b a hlt)
          rw [heavisideMidpoint_of_pos (sub_pos.mpr (hp.trans_le (hle a))),
            heavisideMidpoint_of_pos (sub_pos.mpr hp), sub_self]
      · by_cases hs : 0 < (Γ.waves (idx b).1).width ∧ 0 < (Γ.waves (idx b).1).widthAt t
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hs h, ite_eq_left_iff.mpr fun h ↦ absurd hs h]
          have hle_b : r a ≤ (Γ.waves (idx b).1).leftEdge L t :=
            (hsep_lr a b hgt).trans_eq (hlr_sim b hs).1
          rw [smoothedHeaviside_of_le_leftEdge _ _ _ hle_b,
            smoothedHeaviside_of_le_leftEdge _ _ _ ((hle a).trans hle_b), sub_self]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs, ite_eq_right_iff.mpr fun h ↦ absurd h hs]
          have hp : r a < (Γ.waves (idx b).1).pos t := (hsep_lr a b hgt).trans_lt (hlr_dis b hs).1
          rw [heavisideMidpoint_of_neg (sub_neg.mpr hp),
            heavisideMidpoint_of_neg (sub_neg.mpr ((hle a).trans_lt hp)), sub_self]
    · simp [hj]

private lemma sum_norm_sub_le_eVariationOn_of_intervals {E : Type*} [NormedAddCommGroup E]
    (f : ℝ → E) {m : ℕ} (l r : Fin m → ℝ) (hle : ∀ a, l a ≤ r a)
    (hsep : ∀ a b : Fin m, a < b → r a ≤ l b) :
    ∑ a : Fin m, ‖f (r a) - f (l a)‖ₑ ≤ eVariationOn f Set.univ := by
  classical
  let s : Finset (Fin m) := Finset.univ.filter fun a ↦ l a < r a
  rcases Finset.eq_empty_or_nonempty s with hs_empty | ⟨a0, ha0⟩
  · have hz : ∀ a : Fin m, l a = r a := fun a ↦ le_antisymm (hle a) (not_lt.mp fun h ↦ by
      have hm : a ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩
      rw [hs_empty] at hm; exact Finset.notMem_empty a hm)
    simp [hz]
  · let iso := s.orderIsoOfFin rfl
    let A := l (iso ⟨0, Finset.card_pos.mpr ⟨a0, ha0⟩⟩)
    let B := r (iso ⟨s.card - 1, Nat.sub_lt (Finset.card_pos.mpr ⟨a0, ha0⟩) zero_lt_one⟩)
    have hAB : ∀ i : Fin s.card, A ≤ l (iso i) ∧ l (iso i) < r (iso i) ∧ r (iso i) ≤ B :=
      fun i ↦ ⟨(eq_or_lt_of_le (Nat.zero_le i.val)).elim
        (fun h0 ↦ le_of_eq (congrArg (fun k ↦ l (iso k)) (Fin.ext h0)))
        (fun h0 ↦ (hle _).trans (hsep _ _ (iso.strictMono (Fin.lt_def.mpr h0)))),
        (Finset.mem_filter.mp (iso i).2).2,
        (eq_or_lt_of_le (Nat.le_sub_one_of_lt i.isLt)).elim
          (fun hl ↦ le_of_eq (congrArg (fun k ↦ r (iso k)) (Fin.ext hl)))
          (fun hl ↦ (hsep _ _ (iso.strictMono (Fin.lt_def.mpr hl))).trans (hle _))⟩
    have hsum_icc := sum_eVariationOn_Icc_le f A B (fun i ↦ l (iso i)) (fun i ↦ r (iso i)) hAB
      fun i j hij ↦ hsep _ _ (iso.strictMono hij)
    have hsum_eq : ∑ a : Fin m, ‖f (r a) - f (l a)‖ₑ =
        ∑ i : Fin s.card, ‖f (r (iso i)) - f (l (iso i))‖ₑ := by
      have hf : ∑ a : Fin m, ‖f (r a) - f (l a)‖ₑ = ∑ a ∈ s, ‖f (r a) - f (l a)‖ₑ := by
        rw [← Finset.sum_subset (Finset.filter_subset (fun a ↦ l a < r a) Finset.univ)]
        intro a _ ha; have heq : l a = r a := le_antisymm (hle a)
          (not_lt.mp fun h ↦ ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩)); simp [heq]
      rw [hf, ← s.sum_coe_sort (fun a ↦ ‖f (r a) - f (l a)‖ₑ), ← Equiv.sum_comp iso.toEquiv]; rfl
    rw [hsum_eq]
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans
      (hsum_icc.trans (eVariationOn.mono f (subset_univ _)))
    rw [← eDist_eq_eNorm_sub]
    exact eVariationOn.edist_le f ⟨(hAB i).2.1.le, le_rfl⟩ ⟨le_rfl, (hAB i).2.1.le⟩

private lemma bv_equiv_of_bounds_with {E : Type*} [NormedAddCommGroup E] (f : ℝ → E)
    {V cl Cu C' : ℝ} (hV : 0 ≤ V) (hcl : 0 < cl) (hCu : 0 < Cu)
    (hC' : 0 < C') (hC'l : 1 / cl ≤ C') (hC'u : Cu ≤ C')
    (hlow : ENNReal.ofReal (cl * V) ≤ eVariationOn f Set.univ)
    (hup : eVariationOn f Set.univ ≤ ENNReal.ofReal (Cu * V)) :
    BoundedVariationOn f Set.univ ∧
      (1 / C') * (eVariationOn f Set.univ).toReal ≤ V ∧ V ≤ C' * (eVariationOn f Set.univ).toReal ∧
      (1 / C') * V ≤ (eVariationOn f Set.univ).toReal ∧
        (eVariationOn f Set.univ).toReal ≤ C' * V := by
  have hbv : BoundedVariationOn f Set.univ := ne_top_of_le_ne_top ENNReal.coe_ne_top hup
  have hrl := (ENNReal.ofReal_le_iff_le_toReal hbv).mp hlow
  have hru := ENNReal.toReal_le_of_le_ofReal (mul_nonneg hCu.le hV) hup
  refine ⟨hbv, ?_, ?_,
    (mul_le_mul_of_nonneg_right ((one_div_le hC' hcl).mpr hC'l) hV).trans hrl,
    hru.trans (mul_le_mul_of_nonneg_right hC'u hV)⟩
  · calc (1 / C') * (eVariationOn f Set.univ).toReal ≤ (1 / C') * (Cu * V) :=
          mul_le_mul_of_nonneg_left hru (one_div_nonneg.mpr hC'.le)
      _ = (Cu / C') * V := by ring
      _ ≤ 1 * V := mul_le_mul_of_nonneg_right ((div_le_one hC').mpr hC'u) hV
      _ = V := one_mul _
  · calc V = (1 / cl) * (cl * V) := by field_simp [hcl.ne']
      _ ≤ C' * (eVariationOn f Set.univ).toReal :=
        mul_le_mul hC'l hrl (mul_nonneg hcl.le hV) hC'.le

/-- **Per-family two-sided BV equivalence**, with constant $C' > 0$ uniform
across wave sequences, times, and wave families. -/
theorem reconFamilyComponent_bv_equiv {L : ConservationLaw N} (W : WaveCurveFamily L)
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K) (hKU : K ⊆ L.domain)
    {cl cu : ℝ} (hcl : 0 < cl) (hcu : 0 < cu) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (Γ : WaveSequence N) (t : ℝ) (k : Fin N),
      IsConsistentWaveSequence L W Γ t →
      SeparatedFamilySupports L Γ k t →
      (∀ j : Fin Γ.count, (Γ.waves j).family = k →
        0 < (Γ.waves j).width → 0 < (Γ.waves j).widthAt t →
        ∀ s ∈ uIcc 0 (Γ.waves j).strength,
          W.simpleCurve (Γ.waves j).family (Γ.waves j).leftLevel s ∈ K) →
      (∀ j : Fin Γ.count, (Γ.waves j).family = k →
        cl * |(Γ.waves j).strength| ≤ ‖(Γ.waves j).rightLevel - (Γ.waves j).leftLevel‖) →
      (∀ j : Fin Γ.count, (Γ.waves j).family = k →
        (Γ.waves j).width ≤ 0 ∨ (Γ.waves j).widthAt t ≤ 0 →
        ‖(Γ.waves j).rightLevel - (Γ.waves j).leftLevel‖ ≤ cu * |(Γ.waves j).strength|) →
      let S_k := ∑ j : Fin Γ.count, if (Γ.waves j).family = k then |(Γ.waves j).strength| else 0
      BoundedVariationOn (reconFamilyComponent W Γ k t) Set.univ ∧
      (1 / C') * S_k ≤ (eVariationOn (reconFamilyComponent W Γ k t) Set.univ).toReal ∧
      (eVariationOn (reconFamilyComponent W Γ k t) Set.univ).toReal ≤ C' * S_k := by
  classical
  obtain ⟨_, Mr, _, _, _, hMr0, _, _, hMr, _, _⟩ := compact_eigenvec_bounds L hK hKU
  let Cu := max Mr cu + 1
  have hCu : 0 < Cu := by positivity
  let C' := max (1 / cl) (max Cu 1)
  have hC' : 0 < C' := lt_of_lt_of_le (one_div_pos.mpr hcl) (le_max_left _ _)
  refine ⟨C', hC', fun Γ t k hcons hsep hK_simple hlow hup ↦ ?_⟩
  have hc := (isConsistentWaveSequence_def L W Γ t).mp hcons
  let S_k := ∑ j : Fin Γ.count, if (Γ.waves j).family = k then |(Γ.waves j).strength| else 0
  let g := reconFamilyComponent W Γ k t
  have heq : g = fun x ↦ (0 : EuclideanSpace ℝ (Fin N)) +
      ∑ j : Fin Γ.count, if (Γ.waves j).family = k then waveTerm W (Γ.waves j) t x else 0 :=
    funext (reconFamilyComponent_eq_waveTerm W Γ k t)
  obtain ⟨m, idx, l, r, hle, hsep_lr, _, _, hdiff⟩ := sep_waveSum_diff W Γ t 0
    (fun j ↦ (Γ.waves j).family = k) (fun j _ ↦ (hc.2.1 j).1)
    (fun j _ h1 _ ↦ by
      rcases hc.2.2.2.2.1 j with h0 | hsim
      · exact absurd h1 h0.1.not_gt
      · exact hsim.2.2.2) hsep
  have hlow_en : ENNReal.ofReal (cl * S_k) ≤ eVariationOn g Set.univ := by
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by split_ifs <;> positivity)]
    have hif : ∑ j : Fin Γ.count,
        ENNReal.ofReal (cl * if (Γ.waves j).family = k then |(Γ.waves j).strength| else 0) =
        ∑ a : Fin m, ENNReal.ofReal (cl * |(Γ.waves (idx a).1).strength|) := by
      simp only [mul_ite, mul_zero]
      rw [← sum_ite_eq_equiv (fun j ↦ (Γ.waves j).family = k) idx
        (fun j ↦ ENNReal.ofReal (cl * |(Γ.waves j).strength|))]
      exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
    rw [hif]
    refine (Finset.sum_le_sum fun a _ ↦ ?_).trans
      (sum_norm_sub_le_eVariationOn_of_intervals g l r hle hsep_lr)
    rw [show g (r a) - g (l a) = (Γ.waves (idx a).1).rightLevel - (Γ.waves (idx a).1).leftLevel
      from by simpa [heq] using hdiff a, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hlow _ (idx a).2)
  have hup_en : eVariationOn g Set.univ ≤ ENNReal.ofReal (Cu * S_k) := by
    rw [heq]
    refine (eVariationOn_waveSum_le W hcons 0 (fun j ↦ (Γ.waves j).family = k) hMr0 hcu.le
      (fun j hj h1 h2 s hs ↦ (hMr _ _ (hK_simple j hj h1 h2 s hs)).2)
      (fun j hj h1 h2 hζ ↦ hsep.2.1 j hj h1 h2 hζ) hup).trans ?_
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith)
      (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity))
  obtain ⟨hbv, _, _, h1, h2⟩ := bv_equiv_of_bounds_with g (Finset.sum_nonneg fun _ _ ↦ by
    split_ifs <;> positivity) hcl hCu hC' (le_max_left _ _)
    ((le_max_left _ _).trans (le_max_right _ _)) hlow_en hup_en
  exact ⟨hbv, h1, h2⟩

/-- **Full two-sided BV equivalence under separated wave supports**, with
constant $C' > 0$ uniform across left states, wave sequences, and times. -/
theorem reconstructWaveSeq_bv_equiv_of_separated {L : ConservationLaw N} (W : WaveCurveFamily L)
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K) (hKU : K ⊆ L.domain)
    {cl cu : ℝ} (hcl : 0 < cl) (hcu : 0 < cu) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (uLeft : EuclideanSpace ℝ (Fin N)) (Γ : WaveSequence N) (t : ℝ),
      IsConsistentWaveSequence L W Γ t →
      SeparatedWaveSupports L Γ t →
      (∀ j : Fin Γ.count, 0 < (Γ.waves j).width → 0 < (Γ.waves j).widthAt t →
        ∀ s ∈ uIcc 0 (Γ.waves j).strength,
          W.simpleCurve (Γ.waves j).family (Γ.waves j).leftLevel s ∈ K) →
      (∀ j : Fin Γ.count,
        cl * |(Γ.waves j).strength| ≤ ‖(Γ.waves j).rightLevel - (Γ.waves j).leftLevel‖) →
      (∀ j : Fin Γ.count, (Γ.waves j).width ≤ 0 ∨ (Γ.waves j).widthAt t ≤ 0 →
        ‖(Γ.waves j).rightLevel - (Γ.waves j).leftLevel‖ ≤ cu * |(Γ.waves j).strength|) →
      BoundedVariationOn (reconstructWaveSeq W uLeft Γ t) Set.univ ∧
      (1 / C') * (eVariationOn (reconstructWaveSeq W uLeft Γ t) Set.univ).toReal ≤ Γ.variation ∧
      Γ.variation ≤ C' * (eVariationOn (reconstructWaveSeq W uLeft Γ t) Set.univ).toReal := by
  classical
  obtain ⟨Cu, hCu, hupper_all⟩ := eVariationOn_reconstructWaveSeq_le W hK hKU hcu.le
  let C' := max (1 / cl) (max Cu 1)
  have hC' : 0 < C' := lt_of_lt_of_le (one_div_pos.mpr hcl) (le_max_left _ _)
  refine ⟨C', hC', fun uLeft Γ t hcons hsep hK_simple hlow hup ↦ ?_⟩
  have hc := (isConsistentWaveSequence_def L W Γ t).mp hcons
  have hupper := hupper_all uLeft Γ t hcons hK_simple
    (fun j h1 h2 hζ ↦ hsep.2.1 j trivial h1 h2 hζ) hup
  obtain ⟨m, idx, l, r, hle, hsep_lr, _, _, hdiff⟩ := sep_waveSum_diff W Γ t uLeft (fun _ ↦ True)
    (fun j _ ↦ (hc.2.1 j).1) (fun j _ h1 _ ↦ by
      rcases hc.2.2.2.2.1 j with h0 | hsim
      · exact absurd h1 h0.1.not_gt
      · exact hsim.2.2.2) hsep
  have hlow_en : ENNReal.ofReal (cl * Γ.variation) ≤
      eVariationOn (reconstructWaveSeq W uLeft Γ t) Set.univ := by
    rw [WaveSequence.variation_def, Finset.mul_sum,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
    have hs1 : ∑ j : Fin Γ.count, ENNReal.ofReal (cl * |(Γ.waves j).strength|) =
        ∑ a : Fin m, ENNReal.ofReal (cl * |(Γ.waves (idx a).1).strength|) := by
      simpa using sum_ite_eq_equiv (fun _ : Fin Γ.count ↦ True) idx
        (fun j ↦ ENNReal.ofReal (cl * |(Γ.waves j).strength|))
    rw [hs1]
    refine (Finset.sum_le_sum fun a _ ↦ ?_).trans
      (sum_norm_sub_le_eVariationOn_of_intervals (reconstructWaveSeq W uLeft Γ t) l r hle hsep_lr)
    rw [show reconstructWaveSeq W uLeft Γ t (r a) - reconstructWaveSeq W uLeft Γ t (l a) =
      (Γ.waves (idx a).1).rightLevel - (Γ.waves (idx a).1).leftLevel from by
      simpa [reconstructWaveSeq_eq_waveTerm] using hdiff a, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hlow _)
  obtain ⟨hbv, h1, h2, _, _⟩ := bv_equiv_of_bounds_with
    (reconstructWaveSeq W uLeft Γ t) Γ.variation_nonneg hcl hCu hC' (le_max_left _ _)
    ((le_max_left _ _).trans (le_max_right _ _)) hlow_en hupper
  exact ⟨hbv, h1, h2⟩

private lemma grid_triangle_sum_le {E : Type*} [NormedAddCommGroup E] (g : ℝ → E)
    {M m : ℕ} (p : Fin M → ℝ) (hp : StrictMono p) {l r : Fin m → ℝ}
    (hle : ∀ a, l a ≤ r a) (hsep : ∀ a b : Fin m, a < b → r a ≤ l b)
    (hl_mem : ∀ a, l a ∈ Set.range p) (hr_mem : ∀ a, r a ∈ Set.range p) :
    ∑ a : Fin m, ‖g (r a) - g (l a)‖ ≤
      ∑ i : Fin (M - 1), ‖g (p ⟨i.val + 1, by omega⟩) - g (p ⟨i.val, by omega⟩)‖ := by
  classical
  let ia : Fin m → Fin M := fun a ↦ (hl_mem a).choose
  let ib : Fin m → Fin M := fun a ↦ (hr_mem a).choose
  have hia_eq : ∀ a, p (ia a) = l a := fun a ↦ (hl_mem a).choose_spec
  have hib_eq : ∀ a, p (ib a) = r a := fun a ↦ (hr_mem a).choose_spec
  have hle_ab : ∀ a, (ia a).val ≤ (ib a).val := fun a ↦
    hp.le_iff_le.mp (by rw [hia_eq, hib_eq]; exact hle a)
  have hsep_ab : ∀ a b : Fin m, a < b → (ib a).val ≤ (ia b).val := fun a b hab ↦
    hp.le_iff_le.mp (by rw [hib_eq, hia_eq]; exact hsep a b hab)
  let F : ℕ → E := fun k ↦ if hk : k < M then g (p ⟨k, hk⟩) else 0
  have htri : ∀ a : Fin m, ‖g (r a) - g (l a)‖ ≤
      ∑ i ∈ Finset.Ico (ia a).val (ib a).val, ‖F (i + 1) - F i‖ := fun a ↦ by
    have hdiff : g (r a) - g (l a) = ∑ i ∈ Finset.Ico (ia a).val (ib a).val, (F (i + 1) - F i) := by
      rw [sum_Ico_sub_eq F (hle_ab a)]; simp [F, (ia a).isLt, (ib a).isLt, hia_eq a, hib_eq a]
    rw [hdiff]; exact norm_sum_le _ _
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m))
      (fun a ↦ Finset.Ico (ia a).val (ib a).val) :=
        fun a _ b _ hab ↦ Finset.disjoint_left.mpr fun i ha hb ↦
    (lt_or_gt_of_ne hab).elim
      (fun h1 ↦ absurd (Finset.mem_Ico.mp hb).1
        (not_le.mpr ((Finset.mem_Ico.mp ha).2.trans_le (hsep_ab a b h1))))
      (fun h2 ↦ absurd (Finset.mem_Ico.mp ha).1
        (not_le.mpr ((Finset.mem_Ico.mp hb).2.trans_le (hsep_ab b a h2))))
  have hsub : (Finset.univ : Finset (Fin m)).biUnion (fun a ↦ Finset.Ico (ia a).val (ib a).val) ⊆
      Finset.range (M - 1) := fun i hi ↦ by
    obtain ⟨a, _, hai⟩ := Finset.mem_biUnion.mp hi
    exact Finset.mem_range.mpr
      (lt_of_lt_of_le (Finset.mem_Ico.mp hai).2 (Nat.le_sub_one_of_lt (ib a).isLt))
  calc ∑ a : Fin m, ‖g (r a) - g (l a)‖
      ≤ ∑ a : Fin m, ∑ i ∈ Finset.Ico (ia a).val (ib a).val, ‖F (i + 1) - F i‖ :=
        Finset.sum_le_sum fun a _ ↦ htri a
    _ = ∑ i ∈ (Finset.univ : Finset (Fin m)).biUnion (fun a ↦ Finset.Ico (ia a).val (ib a).val),
        ‖F (i + 1) - F i‖ := (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ i ∈ Finset.range (M - 1), ‖F (i + 1) - F i‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _
    _ = ∑ i : Fin (M - 1), ‖g (p ⟨i.val + 1, by omega⟩) - g (p ⟨i.val, by omega⟩)‖ := by
        rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi0 : i.val < M := by omega
        have hi1 : i.val + 1 < M := by omega
        simp [F, hi0, hi1]

/-- **Full two-sided BV equivalence under cross-family uniform coercivity**, with constant $C' >
0$ uniform across left states, wave sequences, and
times. -/
theorem reconstructWaveSeq_bv_equiv_of_coercive {L : ConservationLaw N} (W : WaveCurveFamily L)
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K) (hKU : K ⊆ L.domain)
    {cl cu cCross : ℝ} (hcl : 0 < cl) (hcu : 0 < cu) (hcCross : 0 < cCross) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (uLeft : EuclideanSpace ℝ (Fin N)) (Γ : WaveSequence N) (t : ℝ),
      IsConsistentWaveSequence L W Γ t →
      (∀ k : Fin N, SeparatedFamilySupports L Γ k t) →
      (∀ j : Fin Γ.count, 0 < (Γ.waves j).width → 0 < (Γ.waves j).widthAt t →
        ∀ s ∈ uIcc 0 (Γ.waves j).strength,
          W.simpleCurve (Γ.waves j).family (Γ.waves j).leftLevel s ∈ K) →
      (∀ j : Fin Γ.count,
        cl * |(Γ.waves j).strength| ≤ ‖(Γ.waves j).rightLevel - (Γ.waves j).leftLevel‖) →
      (∀ j : Fin Γ.count, (Γ.waves j).width ≤ 0 ∨ (Γ.waves j).widthAt t ≤ 0 →
        ‖(Γ.waves j).rightLevel - (Γ.waves j).leftLevel‖ ≤ cu * |(Γ.waves j).strength|) →
      (∀ x y : ℝ, cCross * ∑ k : Fin N,
        ‖reconFamilyComponent W Γ k t y - reconFamilyComponent W Γ k t x‖ ≤
        ‖∑ k : Fin N, (reconFamilyComponent W Γ k t y - reconFamilyComponent W Γ k t x)‖) →
      BoundedVariationOn (reconstructWaveSeq W uLeft Γ t) Set.univ ∧
      (1 / C') * (eVariationOn (reconstructWaveSeq W uLeft Γ t) Set.univ).toReal ≤ Γ.variation ∧
      Γ.variation ≤ C' * (eVariationOn (reconstructWaveSeq W uLeft Γ t) Set.univ).toReal := by
  classical
  obtain ⟨Cu, hCu, hupper_all⟩ := eVariationOn_reconstructWaveSeq_le W hK hKU hcu.le
  let C' := max (1 / (cCross * cl)) (max Cu 1)
  have hC' : 0 < C' := lt_of_lt_of_le (one_div_pos.mpr (mul_pos hcCross hcl)) (le_max_left _ _)
  refine ⟨C', hC', fun uLeft Γ t hcons hsep hK_simple hlow hup hcoerc ↦ ?_⟩
  have hc := (isConsistentWaveSequence_def L W Γ t).mp hcons
  have hupper := hupper_all uLeft Γ t hcons hK_simple
    (fun j h1 h2 hζ ↦ (hsep (Γ.waves j).family).2.1 j rfl h1 h2 hζ) hup
  choose mk idxk lk rk hlek hsepk _ _ hdiffk using fun k : Fin N ↦
    sep_waveSum_diff W Γ t 0 (fun j ↦ (Γ.waves j).family = k) (fun j _ ↦ (hc.2.1 j).1)
      (fun j _ h1 _ ↦ by
        rcases hc.2.2.2.2.1 j with h0 | hsim
        · exact absurd h1 h0.1.not_gt
        · exact hsim.2.2.2)
      (hsep k)
  let S : Finset ℝ :=
    Finset.univ.biUnion fun k : Fin N ↦ Finset.univ.image (lk k) ∪ Finset.univ.image (rk k)
  let p : Fin S.card → ℝ := S.orderEmbOfFin rfl
  have hp_sm : StrictMono p := (S.orderEmbOfFin rfl).strictMono
  have hp_mem : ∀ x ∈ S, x ∈ Set.range p := fun x hx ↦
    ⟨(S.orderIsoOfFin rfl).symm ⟨x, hx⟩,
      congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨x, hx⟩)⟩
  have hsum_k : ∀ k : Fin N,
      (∑ j : Fin Γ.count, if (Γ.waves j).family = k then cl * |(Γ.waves j).strength| else 0) ≤
      ∑ i : Fin (S.card - 1), ‖reconFamilyComponent W Γ k t (p ⟨i.val + 1, by omega⟩) -
        reconFamilyComponent W Γ k t (p ⟨i.val, by omega⟩)‖ := fun k ↦ by
    rw [sum_ite_eq_equiv (fun j ↦ (Γ.waves j).family =
      k) (idxk k) (fun j ↦ cl * |(Γ.waves j).strength|)]
    refine (Finset.sum_le_sum fun a _ ↦ ?_).trans
      (grid_triangle_sum_le (reconFamilyComponent W Γ k t) p hp_sm (hlek k) (hsepk k)
        (fun a ↦ hp_mem _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k,
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))⟩))
        (fun a ↦ hp_mem _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k,
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))⟩)))
    rw [show reconFamilyComponent W Γ k t (rk k a) - reconFamilyComponent W Γ k t (lk k a) =
      (Γ.waves (idxk k a).1).rightLevel - (Γ.waves (idxk k a).1).leftLevel from by
      simpa [reconFamilyComponent_eq_waveTerm] using hdiffk k a]
    exact hlow _
  have hvar_p : ∑ i : Fin (S.card - 1),
      ‖reconstructWaveSeq W uLeft Γ t (p ⟨i.val + 1, by omega⟩) -
        reconstructWaveSeq W uLeft Γ t (p ⟨i.val, by omega⟩)‖ₑ ≤
      eVariationOn (reconstructWaveSeq W uLeft Γ t) Set.univ :=
    sum_norm_sub_le_eVariationOn_of_intervals (reconstructWaveSeq W uLeft Γ t)
      (fun i : Fin (S.card - 1) ↦ p ⟨i.val, by omega⟩)
      (fun i : Fin (S.card - 1) ↦ p ⟨i.val + 1, by omega⟩)
      (fun i ↦ hp_sm.monotone (Fin.le_def.mpr (by dsimp; omega)))
      (fun a b hab ↦ hp_sm.monotone (Fin.le_def.mpr (by dsimp; have : a.val < b.val := hab; omega)))
  have hlow_en : ENNReal.ofReal (cCross * cl * Γ.variation) ≤
      eVariationOn (reconstructWaveSeq W uLeft Γ t) Set.univ := by
    have h1 : cCross * cl * Γ.variation = cCross * ∑ k : Fin N, ∑ j : Fin Γ.count,
        if (Γ.waves j).family = k then cl * |(Γ.waves j).strength| else 0 := by
      rw [WaveSequence.variation_def, mul_assoc, Finset.mul_sum, Finset.sum_comm]; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_ite_eq Finset.univ (Γ.waves j).family,
        ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ _) h]
    have hle_r : cCross * cl * Γ.variation ≤ ∑ i : Fin (S.card - 1),
        ‖reconstructWaveSeq W uLeft Γ t (p ⟨i.val + 1, by omega⟩) -
          reconstructWaveSeq W uLeft Γ t (p ⟨i.val, by omega⟩)‖ := by
      rw [h1]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hsum_k k) hcCross.le).trans ?_
      rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [show reconstructWaveSeq W uLeft Γ t (p ⟨i.val + 1, by omega⟩) -
          reconstructWaveSeq W uLeft Γ t (p ⟨i.val, by omega⟩) =
          ∑ k : Fin N, (reconFamilyComponent W Γ k t (p ⟨i.val + 1, by omega⟩) -
            reconFamilyComponent W Γ k t (p ⟨i.val, by omega⟩)) by
        simp only [reconstructWaveSeq_eq_add_sum_familyComponent, add_sub_add_left_eq_sub,
          Finset.sum_sub_distrib]]
      exact hcoerc _ _
    refine le_trans (ENNReal.ofReal_le_ofReal hle_r) ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)]
    simpa only [ofReal_norm] using hvar_p
  obtain ⟨hbv, h1, h2, _, _⟩ := bv_equiv_of_bounds_with
    (reconstructWaveSeq W uLeft Γ t) Γ.variation_nonneg (mul_pos hcCross hcl) hCu hC'
    (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)) hlow_en hupper
  exact ⟨hbv, h1, h2⟩

private noncomputable def waveParam {L : ConservationLaw N} (W : WaveCurveFamily L)
    (γ : WaveFront N) (t x : ℝ) : ℝ :=
  if 0 < γ.width ∧ 0 < γ.widthAt t then
    if γ.strength = 0 then 0 else if x ≤ γ.leftEdge L t then 0
    else if γ.rightEdge L t ≤ x then γ.strength
    else let uR := W.simpleCurve γ.family γ.leftLevel γ.strength
      let w := γ.rightEdge L t - γ.leftEdge L t
      eigenvalSimpleInv W γ.family γ.leftLevel
        ((simpleWaveCenterPos L γ.family γ.leftLevel uR w - (x - γ.leftEdge L t)) /
          simpleWaveCenterTime L γ.family γ.leftLevel uR w)
  else heavisideMidpoint (x - γ.pos t) * γ.strength

private lemma waveParam_le_left {L : ConservationLaw N} (W : WaveCurveFamily L) (γ : WaveFront N)
    (t x : ℝ) (hx : x ≤ waveSupportLeft L γ t)
    (hdis : ¬ (0 < γ.width ∧ 0 < γ.widthAt t) → x < γ.pos t) : waveParam W γ t x = 0 := by
  by_cases hs : 0 < γ.width ∧ 0 < γ.widthAt t
  · rw [waveSupportLeft_def, ite_eq_left_iff.mpr fun h ↦ absurd hs h] at hx
    rw [waveParam, ite_eq_left hs]
    by_cases h1 : γ.strength = 0
    · rw [ite_eq_left h1]
    · rw [ite_eq_right h1, ite_eq_left hx]
  · rw [waveParam, ite_eq_right hs, heavisideMidpoint_of_neg (sub_neg.mpr (hdis hs)), zero_mul]

private lemma waveParam_ge_right {L : ConservationLaw N} (W : WaveCurveFamily L) (γ : WaveFront N)
    (t x : ℝ) (hx : waveSupportRight L γ t ≤ x)
    (hdis : ¬ (0 < γ.width ∧ 0 < γ.widthAt t) → γ.pos t < x)
    (hlt : 0 < γ.width ∧ 0 < γ.widthAt t → γ.strength ≠ 0 → γ.leftEdge L t < γ.rightEdge L t) :
    waveParam W γ t x = γ.strength := by
  by_cases hs : 0 < γ.width ∧ 0 < γ.widthAt t
  · rw [waveSupportRight_def, ite_eq_left_iff.mpr fun h ↦ absurd hs h] at hx
    rw [waveParam, ite_eq_left hs]
    by_cases h1 : γ.strength = 0
    · rw [ite_eq_left h1, h1]
    · have hlt' : γ.leftEdge L t < γ.rightEdge L t := hlt hs h1
      have hnx : ¬ x ≤ γ.leftEdge L t := not_le.mpr (hlt'.trans_le hx)
      rw [ite_eq_right h1, ite_eq_right hnx, ite_eq_left hx]
  · rw [waveParam, ite_eq_right hs, heavisideMidpoint_of_pos (sub_pos.mpr (hdis hs)), one_mul]

private lemma waveParam_mem_and_smoothedHeaviside {L : ConservationLaw N} (W : WaveCurveFamily L)
    {γ : WaveFront N} {t : ℝ} (hgnl : L.IsGenuinelyNonlinear γ.family)
      (huL : γ.leftLevel ∈ L.domain)
    (hζ : γ.strength ∈ W.simpleDomain γ.family γ.leftLevel)
    (hs : 0 < γ.width ∧ 0 < γ.widthAt t) (hlt : γ.strength ≠ 0 → γ.leftEdge L t < γ.rightEdge L t)
    (x : ℝ) :
    waveParam W γ t x ∈ uIcc 0 γ.strength ∧
    smoothedHeaviside W γ t x =
      W.simpleCurve γ.family γ.leftLevel (waveParam W γ t x) - γ.leftLevel := by
  by_cases hζ0 : γ.strength = 0
  · have hwp : waveParam W γ t x = 0 := by rw [waveParam, ite_eq_left hs, ite_eq_left hζ0]
    rw [hwp, smoothedHeaviside_def, centeredWaveInitial_def, ite_eq_left hζ0,
      W.simpleCurve_zero γ.family γ.leftLevel huL, sub_self]
    exact ⟨left_mem_uIcc, rfl⟩
  · have hw : 0 < γ.rightEdge L t - γ.leftEdge L t := sub_pos.mpr (hlt hζ0)
    by_cases hxL : x ≤ γ.leftEdge L t
    · have hwp : waveParam W γ t x = 0 := by
        rw [waveParam, ite_eq_left hs, ite_eq_right hζ0, ite_eq_left hxL]
      rw [hwp, smoothedHeaviside_of_le_leftEdge W γ t hxL,
        W.simpleCurve_zero γ.family γ.leftLevel huL, sub_self]
      exact ⟨left_mem_uIcc, rfl⟩
    · by_cases hxR : γ.rightEdge L t ≤ x
      · have h1 : ¬ x - γ.leftEdge L t ≤ 0 := not_le.mpr (sub_pos.mpr (not_le.mp hxL))
        have h2 : γ.rightEdge L t - γ.leftEdge L t ≤ x - γ.leftEdge L t := sub_le_sub_right hxR _
        have hwp : waveParam W γ t x = γ.strength := by
          rw [waveParam, ite_eq_left hs, ite_eq_right hζ0, ite_eq_right hxL, ite_eq_left hxR]
        rw [hwp, smoothedHeaviside_def, centeredWaveInitial_def, ite_eq_right hζ0, ite_eq_right h1,
          ite_eq_left h2]
        exact ⟨right_mem_uIcc, rfl⟩
      · have hx_mem : x - γ.leftEdge L t ∈ Icc 0 (γ.rightEdge L t - γ.leftEdge L t) :=
          ⟨sub_nonneg.mpr (not_le.mp hxL).le, sub_le_sub_right (not_le.mp hxR).le _⟩
        obtain ⟨ζ', hζ'm, hζ'eq⟩ := (bijOn_charFocusMap W hgnl huL hζ hζ0 hw).surjOn hx_mem
        have hsub := (W.ordConnected_simpleDomain γ.family γ.leftLevel huL).uIcc_subset
          (W.zero_mem_simpleDomain γ.family γ.leftLevel huL) hζ
        have htc_ne := simpleWaveCenterTime_ne_zero W hgnl huL hζ hζ0 hw
        have hq : (simpleWaveCenterPos L γ.family γ.leftLevel
            (W.simpleCurve γ.family γ.leftLevel γ.strength) (γ.rightEdge L t - γ.leftEdge L t) -
            (x - γ.leftEdge L t)) /
            simpleWaveCenterTime L γ.family γ.leftLevel
              (W.simpleCurve γ.family γ.leftLevel γ.strength) (γ.rightEdge L t - γ.leftEdge L t) =
            L.eigenval γ.family (W.simpleCurve γ.family γ.leftLevel ζ') := by
          rw [← hζ'eq, charFocusMap_def]; field_simp; ring
        have hinv : waveParam W γ t x = ζ' := by
          rw [waveParam, ite_eq_left hs, ite_eq_right hζ0, ite_eq_right hxL, ite_eq_right hxR]
          dsimp only
          rw [hq, eigenvalSimpleInv_apply_eigenval W hgnl huL (hsub hζ'm)]
        rw [hinv]; refine ⟨hζ'm, ?_⟩
        rw [smoothedHeaviside_def, ← hζ'eq,
          centeredWaveInitial_charFocusMap W hgnl huL hζ hζ0 hw hζ'm]

/-- **Full two-sided BV equivalence from `compact_eigenvec_bounds` on $K$**, with radius $\rho >
0$ and equivalence constant $C' > 0$ uniform across
left states, wave sequences, and times. -/
theorem reconstructWaveSeq_bv_equiv_of_compact {L : ConservationLaw N} (W : WaveCurveFamily L)
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K) (hKU : K ⊆ L.domain)
    {uStar : EuclideanSpace ℝ (Fin N)} (huStar : uStar ∈ K) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ C' : ℝ, 0 < C' ∧
      ∀ (uLeft : EuclideanSpace ℝ (Fin N)) (Γ : WaveSequence N) (t : ℝ),
        IsConsistentWaveSequence L W Γ t →
        (∀ k : Fin N, SeparatedFamilySupports L Γ k t) →
        (∀ j : Fin Γ.count, 0 < (Γ.waves j).width → 0 < (Γ.waves j).widthAt t →
          ∀ s ∈ uIcc 0 (Γ.waves j).strength,
            W.simpleCurve (Γ.waves j).family (Γ.waves j).leftLevel s ∈ K) →
        (∀ j : Fin Γ.count, 0 < (Γ.waves j).width → 0 < (Γ.waves j).widthAt t →
          ∀ s ∈ uIcc 0 (Γ.waves j).strength,
            ‖W.simpleCurve (Γ.waves j).family (Γ.waves j).leftLevel s - uStar‖ ≤ ρ) →
        (∀ j : Fin Γ.count, (Γ.waves j).width ≤ 0 ∨ (Γ.waves j).widthAt t ≤ 0 →
          ‖((Γ.waves j).rightLevel - (Γ.waves j).leftLevel) -
            (Γ.waves j).strength • L.eigenvec (Γ.waves j).family uStar‖ ≤
              ρ * |(Γ.waves j).strength|) →
        BoundedVariationOn (reconstructWaveSeq W uLeft Γ t) Set.univ ∧
        (1 / C') * (eVariationOn (reconstructWaveSeq W uLeft Γ t) Set.univ).toReal ≤ Γ.variation ∧
        Γ.variation ≤ C' * (eVariationOn (reconstructWaveSeq W uLeft Γ t) Set.univ).toReal := by
  classical
  obtain ⟨_, Mr, cEig, Lr, _, hMr0, hcEig, hLr0, hMr, hcoerc, hLr⟩ :=
    compact_eigenvec_bounds L hK hKU
  let ρ := min (cEig / (3 * (Lr + 1))) (cEig / 3)
  have hρ : 0 < ρ := lt_min (div_pos hcEig (by positivity)) (by linarith)
  obtain ⟨Cu, hCu, hupper_all⟩ :=
    eVariationOn_reconstructWaveSeq_le W hK hKU (by positivity : 0 ≤ Mr + ρ)
  let C' := max (1 / (2 * cEig / 3)) (max Cu 1)
  have hC' : 0 < C' :=
    lt_of_lt_of_le (one_div_pos.mpr (by positivity : 0 < 2 * cEig / 3)) (le_max_left _ _)
  refine ⟨ρ, hρ, C', hC', fun uLeft Γ t hcons hsep hK_simple hclose_s hclose_e ↦ ?_⟩
  have hc := (isConsistentWaveSequence_def L W Γ t).mp hcons
  have hElem_up : ∀ j : Fin Γ.count, (Γ.waves j).width ≤ 0 ∨ (Γ.waves j).widthAt t ≤ 0 →
      ‖(Γ.waves j).rightLevel - (Γ.waves j).leftLevel‖ ≤ (Mr + ρ) * |(Γ.waves j).strength| :=
        fun j hj ↦ by
    have h2 : ‖(Γ.waves j).strength • L.eigenvec (Γ.waves j).family uStar‖ ≤
      Mr * |(Γ.waves j).strength| := by
      rw [norm_smul, Real.norm_eq_abs,
        mul_comm]; exact mul_le_mul_of_nonneg_right (hMr _ _ huStar).2 (abs_nonneg _)
    calc ‖(Γ.waves j).rightLevel - (Γ.waves j).leftLevel‖
        = ‖((Γ.waves j).rightLevel - (Γ.waves j).leftLevel -
            (Γ.waves j).strength • L.eigenvec (Γ.waves j).family uStar) +
            (Γ.waves j).strength • L.eigenvec (Γ.waves j).family uStar‖ := by abel_nf
      _ ≤ ‖((Γ.waves j).rightLevel - (Γ.waves j).leftLevel) -
            (Γ.waves j).strength • L.eigenvec (Γ.waves j).family uStar‖ +
          ‖(Γ.waves j).strength • L.eigenvec (Γ.waves j).family uStar‖ := norm_add_le _ _
      _ ≤ ρ * |(Γ.waves j).strength| + Mr * |(Γ.waves j).strength| := add_le_add (hclose_e j hj) h2
      _ = (Mr + ρ) * |(Γ.waves j).strength| := by ring
  have hupper := hupper_all uLeft Γ t hcons hK_simple
    (fun j h1 h2 hζ ↦ (hsep (Γ.waves j).family).2.1 j rfl h1 h2 hζ) hElem_up
  choose mk idxk lk rk hlek hsepk hdis_k hsim_k using fun k : Fin N ↦ build_sep_endpoints (hsep k)
  let S : Finset ℝ :=
    Finset.univ.biUnion fun k : Fin N ↦ Finset.univ.image (lk k) ∪ Finset.univ.image (rk k)
  let p : Fin S.card → ℝ := S.orderEmbOfFin rfl
  have hp_sm : StrictMono p := (S.orderEmbOfFin rfl).strictMono
  have hp_mem : ∀ x ∈ S, x ∈ Set.range p := fun x hx ↦
    ⟨(S.orderIsoOfFin rfl).symm ⟨x, hx⟩,
      congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨x, hx⟩)⟩
  have hLrρ : Lr * ρ ≤ cEig / 3 := by
    calc Lr * ρ ≤ Lr * (cEig / (3 * (Lr + 1))) := mul_le_mul_of_nonneg_left (min_le_left _ _) hLr0
      _ = (Lr / (Lr + 1)) * (cEig / 3) := by
          have hLr1 : Lr + 1 ≠ 0 := by linarith
          field_simp [hLr1]
      _ ≤ 1 * (cEig / 3) :=
        mul_le_mul_of_nonneg_right ((div_le_one (by linarith)).mpr (by linarith)) (by linarith)
      _ = cEig / 3 := one_mul _
  have hwave_err : ∀ (j : Fin Γ.count) {x y : ℝ}, x ≤ y →
      ‖(waveTerm W (Γ.waves j) t y - waveTerm W (Γ.waves j) t x) -
        (waveParam W (Γ.waves j) t y -
          waveParam W (Γ.waves j) t x) • L.eigenvec (Γ.waves j).family uStar‖ ≤
        (cEig / 3) * |waveParam W (Γ.waves j) t y - waveParam W (Γ.waves j) t x| := by
    intro j x y hxy; by_cases hs : 0 < (Γ.waves j).width ∧ 0 < (Γ.waves j).widthAt t
    · rcases hc.2.2.2.2.1 j with h0 | hsim
      · exact absurd hs.1 h0.1.not_gt
      · have huL := (hc.2.1 j).1; have hlt := (hsep (Γ.waves j).family).2.1 j rfl
        obtain ⟨hzx, hshx⟩ :=
          waveParam_mem_and_smoothedHeaviside W hsim.2.1 huL hsim.2.2.1 hs (hlt hs.1 hs.2) x
        obtain ⟨hzy, hshy⟩ :=
          waveParam_mem_and_smoothedHeaviside W hsim.2.1 huL hsim.2.2.1 hs (hlt hs.1 hs.2) y
        simp only [waveTerm, ite_eq_left hs, hshy, hshx, sub_sub_sub_cancel_right]
        have hsubD := (W.ordConnected_simpleDomain _ _ huL).uIcc_subset
          (W.zero_mem_simpleDomain _ _ huL) hsim.2.2.1
        have hsub_zy := ordConnected_uIcc.uIcc_subset hzx hzy
        have hcont : ContinuousOn (fun s ↦ L.eigenvec (Γ.waves j).family
            (W.simpleCurve (Γ.waves j).family (Γ.waves j).leftLevel s))
            (uIcc (waveParam W (Γ.waves j) t x) (waveParam W (Γ.waves j) t y)) :=
          (L.contDiffOn_eigenvec _).continuousOn.comp
            (fun s hs' ↦ (W.hasDerivAt_simpleCurve _ _ huL s
              (hsubD (hsub_zy hs'))).continuousAt.continuousWithinAt)
            (fun s hs' ↦ W.simpleCurve_mem_domain _ _ huL s (hsubD (hsub_zy hs')))
        have hint := (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s hs' ↦ W.hasDerivAt_simpleCurve _ _ huL s (hsubD (hsub_zy hs')))
          hcont.intervalIntegrable).symm
        rw [hint, show (waveParam W (Γ.waves j) t y - waveParam W (Γ.waves j) t x) •
            L.eigenvec (Γ.waves j).family uStar =
            ∫ _ in (waveParam W (Γ.waves j) t x)..(waveParam W (Γ.waves j) t y),
              L.eigenvec (Γ.waves j).family uStar from by simp,
          ← intervalIntegral.integral_sub hcont.intervalIntegrable intervalIntegrable_const]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C :=
          Lr * ρ) fun s hs' ↦ ?_).trans ?_
        · exact (hLr _ _ (hK_simple j hs.1 hs.2 s
              (hsub_zy (uIoc_subset_uIcc hs'))) _ huStar).trans
            (mul_le_mul_of_nonneg_left
              (hclose_s j hs.1 hs.2 s (hsub_zy (uIoc_subset_uIcc hs'))) hLr0)
        · exact mul_le_mul_of_nonneg_right hLrρ (abs_nonneg _)
    · have hns : (Γ.waves j).width ≤ 0 ∨ (Γ.waves j).widthAt t ≤ 0 :=
        (le_or_gt (Γ.waves j).width 0).elim Or.inl fun h ↦ Or.inr (not_lt.mp fun h2 ↦ hs ⟨h, h2⟩)
      simp only [waveTerm, waveParam, ite_eq_right hs]
      set α := heavisideMidpoint (y - (Γ.waves j).pos t) - heavisideMidpoint (x - (Γ.waves j).pos t)
      have hα0 : 0 ≤ α := sub_nonneg.mpr (monotone_heavisideMidpoint (sub_le_sub_right hxy _))
      have heq1 : α • (Γ.waves j).rightLevel - α • (Γ.waves j).leftLevel -
          (heavisideMidpoint (y - (Γ.waves j).pos t) * (Γ.waves j).strength -
            heavisideMidpoint (x - (Γ.waves j).pos t) * (Γ.waves j).strength) •
            L.eigenvec (Γ.waves j).family uStar =
          α • (((Γ.waves j).rightLevel - (Γ.waves j).leftLevel) -
            (Γ.waves j).strength • L.eigenvec (Γ.waves j).family uStar) := by simp only [α]; module
      rw [← sub_smul, smul_sub, heq1, norm_smul, Real.norm_of_nonneg hα0]
      calc α * ‖((Γ.waves j).rightLevel - (Γ.waves j).leftLevel) -
              (Γ.waves j).strength • L.eigenvec (Γ.waves j).family uStar‖
          ≤ α * (ρ * |(Γ.waves j).strength|) := mul_le_mul_of_nonneg_left (hclose_e j hns) hα0
        _ ≤ α * ((cEig / 3) * |(Γ.waves j).strength|) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)) hα0
        _ = (cEig / 3) * |heavisideMidpoint (y - (Γ.waves j).pos t) * (Γ.waves j).strength -
              heavisideMidpoint (x - (Γ.waves j).pos t) * (Γ.waves j).strength| := by
            rw [← sub_mul, abs_mul, abs_of_nonneg hα0]; ring
  have hstep_coerc : ∀ i : Fin (S.card - 1),
      (2 * cEig / 3) * ∑ k : Fin N, ∑ a : Fin (mk k),
        |waveParam W (Γ.waves (idxk k a).1) t (p ⟨i.val + 1, by omega⟩) -
          waveParam W (Γ.waves (idxk k a).1) t (p ⟨i.val, by omega⟩)| ≤
      ‖reconstructWaveSeq W uLeft Γ t (p ⟨i.val + 1, by omega⟩) -
        reconstructWaveSeq W uLeft Γ t (p ⟨i.val, by omega⟩)‖ := fun i ↦ by
    let x := p ⟨i.val, by omega⟩; let y := p ⟨i.val + 1, by omega⟩
    have hxy : x ≤ y := hp_sm.monotone (Fin.le_def.mpr (by dsimp; omega))
    let c : Fin N → ℝ := fun k ↦ ∑ a : Fin (mk k),
      (waveParam W (Γ.waves (idxk k a).1) t y - waveParam W (Γ.waves (idxk k a).1) t x)
    have huniq_k : ∀ k : Fin N, (∃ a0 : Fin (mk k), ∀ a ≠ a0,
        waveParam W (Γ.waves (idxk k a).1) t y - waveParam W (Γ.waves (idxk k a).1) t x = 0) ∨
        (∀ a : Fin (mk k),
          waveParam W (Γ.waves (idxk k a).1) t y - waveParam W (Γ.waves (idxk k a).1) t x = 0) := by
      intro k
      have hzero_out : ∀ a : Fin (mk k), rk k a ≤ x ∨ y ≤ lk k a →
          waveParam W (Γ.waves (idxk k a).1) t y - waveParam W (Γ.waves (idxk k a).1) t x = 0 := by
        intro a ha; have hlt_a := (hsep k).2.1 _ (idxk k a).2
        rcases ha with hrx | hyl
        · have hwr : ∀ z, rk k a ≤ z → waveSupportRight L (Γ.waves (idxk k a).1) t ≤ z ∧
              (¬ (0 < (Γ.waves (idxk k a).1).width ∧ 0 < (Γ.waves (idxk k a).1).widthAt t) →
                (Γ.waves (idxk k a).1).pos t < z) := fun z hz ↦ by
            by_cases hs : 0 < (Γ.waves (idxk k a).1).width ∧ 0 < (Γ.waves (idxk k a).1).widthAt t
            · rw [waveSupportRight_def, ite_eq_left_iff.mpr fun h ↦ absurd hs h,
              ← (hsim_k k a hs).2]
              exact ⟨hz, fun h ↦ absurd hs h⟩
            · rw [waveSupportRight_def, ite_eq_right_iff.mpr fun h ↦ absurd h hs]
              have hp := (hdis_k k a hs).2.trans_le hz; exact ⟨hp.le, fun _ ↦ hp⟩
          rw [waveParam_ge_right W _ t y (hwr y (hrx.trans hxy)).1 (hwr y (hrx.trans hxy)).2
              (fun hs' ↦ hlt_a hs'.1 hs'.2),
            waveParam_ge_right W _ t x (hwr x hrx).1 (hwr x hrx).2 (fun hs' ↦ hlt_a hs'.1 hs'.2),
            sub_self]
        · have hwl : ∀ z, z ≤ lk k a → z ≤ waveSupportLeft L (Γ.waves (idxk k a).1) t ∧
              (¬ (0 < (Γ.waves (idxk k a).1).width ∧ 0 < (Γ.waves (idxk k a).1).widthAt t) →
                z < (Γ.waves (idxk k a).1).pos t) := fun z hz ↦ by
            by_cases hs : 0 < (Γ.waves (idxk k a).1).width ∧ 0 < (Γ.waves (idxk k a).1).widthAt t
            · rw [waveSupportLeft_def, ite_eq_left_iff.mpr fun h ↦ absurd hs h, ← (hsim_k k a hs).1]
              exact ⟨hz, fun h ↦ absurd hs h⟩
            · rw [waveSupportLeft_def, ite_eq_right_iff.mpr fun h ↦ absurd h hs]
              have hp := hz.trans_lt (hdis_k k a hs).1; exact ⟨hp.le, fun _ ↦ hp⟩
          rw [waveParam_le_left W _ t y (hwl y hyl).1 (hwl y hyl).2,
            waveParam_le_left W _ t x (hwl x (hxy.trans hyl)).1 (hwl x (hxy.trans hyl)).2, sub_self]
      have htrich : ∀ a : Fin (mk k), rk k a ≤ x ∨ y ≤ lk k a ∨ (lk k a ≤ x ∧ y ≤ rk k a) := by
        intro a
        have hno_in : ∀ z ∈ S, z ≤ x ∨ y ≤ z := fun z hz ↦ by
          obtain ⟨j, hj⟩ := hp_mem z hz; rw [← hj]
          exact (le_or_gt j.val i.val).elim (fun h1 ↦ Or.inl (hp_sm.monotone (Fin.le_def.mpr h1)))
            (fun _ ↦ Or.inr (hp_sm.monotone (Fin.le_def.mpr (by dsimp; omega))))
        have hl_in : lk k a ∈ S := Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k,
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))⟩
        have hr_in : rk k a ∈ S := Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k,
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))⟩
        rcases hno_in (rk k a) hr_in with h1 | h2
        · exact Or.inl h1
        · rcases hno_in (lk k a) hl_in with h3 | h4
          · exact Or.inr (Or.inr ⟨h3, h2⟩)
          · exact Or.inr (Or.inl h4)
      by_cases hex : ∃ a0 : Fin (mk k), lk k a0 ≤ x ∧ y ≤ rk k a0
      · obtain ⟨a0, ha0L, ha0R⟩ := hex; left; refine ⟨a0, fun a ha ↦ hzero_out a ?_⟩
        rcases htrich a with h1 | h2 | ⟨h3, h4⟩
        · exact Or.inl h1
        · exact Or.inr h2
        · have hlt_xy : x < y := hp_sm (Fin.lt_def.mpr (by dsimp; omega))
          rcases lt_or_gt_of_ne ha with h | h <;>
            [linarith [hsepk k a a0 h]; linarith [hsepk k a0 a h]]
      · right; intro a; rcases htrich a with h1 | h2 | h3
        · exact hzero_out a (Or.inl h1)
        · exact hzero_out a (Or.inr h2)
        · exact absurd ⟨a, h3⟩ hex
    have hsum_abs_eq : ∀ k : Fin N, ∑ a : Fin (mk k),
        |waveParam W (Γ.waves (idxk k a).1) t y - waveParam W (Γ.waves (idxk k a).1) t x| =
          |c k| := by
      intro k; rcases huniq_k k with ⟨a0, ha0⟩ | hall
      · rw [Finset.sum_eq_single a0 (fun a _ ha ↦ by simp [ha0 a ha])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
        dsimp only [c]
        rw [Finset.sum_eq_single a0 (fun a _ ha ↦ ha0 a ha) (fun h ↦ absurd (Finset.mem_univ _) h)]
      · dsimp only [c]; simp only [hall, abs_zero, Finset.sum_const_zero]
    have hU_eq : reconstructWaveSeq W uLeft Γ t y - reconstructWaveSeq W uLeft Γ t x =
        ∑ k : Fin N, ∑ a : Fin (mk k),
          (waveTerm W (Γ.waves (idxk k a).1) t y - waveTerm W (Γ.waves (idxk k a).1) t x) := by
      simp only [reconstructWaveSeq_eq_add_sum_familyComponent, add_sub_add_left_eq_sub,
        reconFamilyComponent_eq_waveTerm, zero_add, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsub_ite : ∀ j : Fin Γ.count,
          (if (Γ.waves j).family = k then waveTerm W (Γ.waves j) t y else 0) -
            (if (Γ.waves j).family = k then waveTerm W (Γ.waves j) t x else 0) =
          if (Γ.waves j).family = k then
            waveTerm W (Γ.waves j) t y - waveTerm W (Γ.waves j) t x else 0 := fun j ↦ by
        by_cases hj : (Γ.waves j).family = k <;> simp [hj]
      rw [Finset.sum_congr rfl fun j _ ↦ hsub_ite j]
      exact sum_ite_eq_equiv (fun j ↦ (Γ.waves j).family = k) (idxk k)
        (fun j ↦ waveTerm W (Γ.waves j) t y - waveTerm W (Γ.waves j) t x)
    have herr_sum : ‖(reconstructWaveSeq W uLeft Γ t y - reconstructWaveSeq W uLeft Γ t x) -
        ∑ k : Fin N, c k • L.eigenvec k uStar‖ ≤ (cEig / 3) * ∑ k : Fin N, |c k| := by
      rw [hU_eq]; simp_rw [c, Finset.sum_smul, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans
        ((Finset.sum_le_sum fun k _ ↦ ?_).trans_eq (Finset.mul_sum _ _ _).symm)
      rw [← hsum_abs_eq k, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
      have hfam : (Γ.waves (idxk k a).1).family = k := (idxk k a).2
      simpa only [hfam] using hwave_err (idxk k a).1 hxy
    have hlin := hcoerc uStar huStar c
    have htri : ‖∑ k : Fin N, c k • L.eigenvec k uStar‖ ≤
        ‖(reconstructWaveSeq W uLeft Γ t y - reconstructWaveSeq W uLeft Γ t x) -
          ∑ k : Fin N, c k • L.eigenvec k uStar‖ +
        ‖reconstructWaveSeq W uLeft Γ t y - reconstructWaveSeq W uLeft Γ t x‖ := by
      calc ‖∑ k : Fin N, c k • L.eigenvec k uStar‖
          = ‖(∑ k : Fin N, c k • L.eigenvec k uStar -
              (reconstructWaveSeq W uLeft Γ t y - reconstructWaveSeq W uLeft Γ t x)) +
              (reconstructWaveSeq W uLeft Γ t y - reconstructWaveSeq W uLeft Γ t x)‖ := by
            abel_nf
        _ ≤ ‖∑ k : Fin N, c k • L.eigenvec k uStar -
              (reconstructWaveSeq W uLeft Γ t y - reconstructWaveSeq W uLeft Γ t x)‖ +
            ‖reconstructWaveSeq W uLeft Γ t y - reconstructWaveSeq W uLeft Γ t x‖ :=
            norm_add_le _ _
        _ = _ := by rw [norm_sub_rev]
    have hmul : (2 * cEig / 3) * (∑ k : Fin N, |c k|) =
        cEig * (∑ k : Fin N, |c k|) - (cEig / 3) * (∑ k : Fin N, |c k|) := by ring
    simp_rw [← hsum_abs_eq] at hlin herr_sum hmul; linarith
  have hvar_p : ∑ i : Fin (S.card - 1),
      ‖reconstructWaveSeq W uLeft Γ t (p ⟨i.val + 1, by omega⟩) -
        reconstructWaveSeq W uLeft Γ t (p ⟨i.val, by omega⟩)‖ₑ ≤
      eVariationOn (reconstructWaveSeq W uLeft Γ t) Set.univ :=
    sum_norm_sub_le_eVariationOn_of_intervals (reconstructWaveSeq W uLeft Γ t)
      (fun i : Fin (S.card - 1) ↦ p ⟨i.val, by omega⟩)
      (fun i : Fin (S.card - 1) ↦ p ⟨i.val + 1, by omega⟩)
      (fun i ↦ hp_sm.monotone (Fin.le_def.mpr (by dsimp; omega)))
      (fun a b hab ↦ hp_sm.monotone (Fin.le_def.mpr (by dsimp; have : a.val < b.val := hab; omega)))
  have htel : ∀ k : Fin N, ∀ a : Fin (mk k), |(Γ.waves (idxk k a).1).strength| ≤
      ∑ i : Fin (S.card - 1),
        |waveParam W (Γ.waves (idxk k a).1) t (p ⟨i.val + 1, by omega⟩) -
          waveParam W (Γ.waves (idxk k a).1) t (p ⟨i.val, by omega⟩)| := fun k a ↦ by
    obtain ⟨ia, hia⟩ := hp_mem _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k,
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))⟩)
    obtain ⟨ib, hib⟩ := hp_mem _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k,
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))⟩)
    have hle_ab : ia.val ≤ ib.val := hp_sm.le_iff_le.mp (by rw [hia, hib]; exact hlek k a)
    let F : ℕ → ℝ :=
      fun i ↦ if hi : i < S.card then waveParam W (Γ.waves (idxk k a).1) t (p ⟨i, hi⟩) else 0
    have hsum_sub : ∑ i ∈ Finset.Ico ia.val ib.val, (F (i + 1) - F i) =
      (Γ.waves (idxk k a).1).strength := by
      rw [sum_Ico_sub_eq F hle_ab]; simp only [F, ia.isLt, ib.isLt, ↓reduceDIte, hia, hib]
      have hlt_a := (hsep k).2.1 _ (idxk k a).2
      by_cases hs : 0 < (Γ.waves (idxk k a).1).width ∧ 0 < (Γ.waves (idxk k a).1).widthAt t
      · rw [waveParam_ge_right W _ t (rk k a) (by rw [waveSupportRight_def,
          ite_eq_left_iff.mpr fun h ↦ absurd hs h, (hsim_k k a hs).2]) (fun h ↦ absurd hs h)
          (fun hs' ↦ hlt_a hs'.1 hs'.2),
          waveParam_le_left W _ t (lk k a) (by rw [waveSupportLeft_def,
          ite_eq_left_iff.mpr fun h ↦ absurd hs h, (hsim_k k a hs).1]) (fun h ↦ absurd hs h),
            sub_zero]
      · have hdis := hdis_k k a hs
        have hge_pos : waveSupportRight L (Γ.waves (idxk k a).1) t ≤ rk k a := by
          rw [waveSupportRight_def, ite_eq_right hs]; exact hdis.2.le
        have hle_pos : lk k a ≤ waveSupportLeft L (Γ.waves (idxk k a).1) t := by
          rw [waveSupportLeft_def, ite_eq_right hs]; exact hdis.1.le
        rw [waveParam_ge_right W _ t (rk k a) hge_pos (fun _ ↦ hdis.2)
          (fun hs' ↦ absurd hs' hs),
          waveParam_le_left W _ t (lk k a) hle_pos (fun _ ↦ hdis.1), sub_zero]
    have hsub_rng : Finset.Ico ia.val ib.val ⊆ Finset.range (S.card - 1) := fun i hi ↦
      Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 (Nat.le_sub_one_of_lt ib.isLt))
    calc |(Γ.waves (idxk k a).1).strength|
        = |∑ i ∈ Finset.Ico ia.val ib.val, (F (i + 1) - F i)| := by rw [hsum_sub]
      _ ≤ ∑ i ∈ Finset.Ico ia.val ib.val, |F (i + 1) - F i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (S.card - 1), |F (i + 1) - F i| :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_rng fun _ _ _ ↦ abs_nonneg _
      _ = ∑ i : Fin (S.card - 1),
            |waveParam W (Γ.waves (idxk k a).1) t (p ⟨i.val + 1, by omega⟩) -
              waveParam W (Γ.waves (idxk k a).1) t (p ⟨i.val, by omega⟩)| := by
          rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hi0 : i.val < S.card := by omega
          have hi1 : i.val + 1 < S.card := by omega
          simp [F, hi0, hi1]
  have hlow_en : ENNReal.ofReal ((2 * cEig / 3) * Γ.variation) ≤
      eVariationOn (reconstructWaveSeq W uLeft Γ t) Set.univ := by
    have hvar_eq : Γ.variation =
      ∑ k : Fin N, ∑ a : Fin (mk k), |(Γ.waves (idxk k a).1).strength| := by
      rw [WaveSequence.variation_def]
      rw [show (∑ j : Fin Γ.count, |(Γ.waves j).strength|) = ∑ j : Fin Γ.count, ∑ k : Fin N,
          if (Γ.waves j).family = k then |(Γ.waves j).strength| else 0 from
        Finset.sum_congr rfl fun j _ ↦ by
          rw [Finset.sum_ite_eq Finset.univ (Γ.waves j).family,
            ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ _) h]]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦
        sum_ite_eq_equiv (fun j ↦ (Γ.waves j).family = k) (idxk k) _
    have hle_r : (2 * cEig / 3) * Γ.variation ≤ ∑ i : Fin (S.card - 1),
        ‖reconstructWaveSeq W uLeft Γ t (p ⟨i.val + 1, by omega⟩) -
          reconstructWaveSeq W uLeft Γ t (p ⟨i.val, by omega⟩)‖ := by
      calc (2 * cEig / 3) * Γ.variation
          ≤ (2 * cEig / 3) * ∑ k : Fin N, ∑ a : Fin (mk k), ∑ i : Fin (S.card - 1),
              |waveParam W (Γ.waves (idxk k a).1) t (p ⟨i.val + 1, by omega⟩) -
                waveParam W (Γ.waves (idxk k a).1) t (p ⟨i.val, by omega⟩)| := by
            rw [hvar_eq]; exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
              Finset.sum_le_sum fun a _ ↦ htel k a) (by positivity)
        _ = ∑ i : Fin (S.card - 1), (2 * cEig / 3) * ∑ k : Fin N, ∑ a : Fin (mk k),
              |waveParam W (Γ.waves (idxk k a).1) t (p ⟨i.val + 1, by omega⟩) -
                waveParam W (Γ.waves (idxk k a).1) t (p ⟨i.val, by omega⟩)| := by
            have hsum_comm :
                (∑ k : Fin N, ∑ a : Fin (mk k), ∑ i : Fin (S.card - 1),
                  |waveParam W (Γ.waves (idxk k a).1) t (p ⟨i.val + 1, by omega⟩) -
                    waveParam W (Γ.waves (idxk k a).1) t (p ⟨i.val, by omega⟩)|) =
                ∑ i : Fin (S.card - 1), ∑ k : Fin N, ∑ a : Fin (mk k),
                  |waveParam W (Γ.waves (idxk k a).1) t (p ⟨i.val + 1, by omega⟩) -
                    waveParam W (Γ.waves (idxk k a).1) t (p ⟨i.val, by omega⟩)| := by
              have hswap : ∀ k : Fin N,
                  (∑ a : Fin (mk k), ∑ i : Fin (S.card - 1),
                    |waveParam W (Γ.waves (idxk k a).1) t (p ⟨i.val + 1, by omega⟩) -
                      waveParam W (Γ.waves (idxk k a).1) t (p ⟨i.val, by omega⟩)|) =
                  ∑ i : Fin (S.card - 1), ∑ a : Fin (mk k),
                    |waveParam W (Γ.waves (idxk k a).1) t (p ⟨i.val + 1, by omega⟩) -
                      waveParam W (Γ.waves (idxk k a).1) t (p ⟨i.val, by omega⟩)| :=
                fun k ↦ Finset.sum_comm
              simp_rw [hswap]
              exact Finset.sum_comm
            rw [hsum_comm, Finset.mul_sum]
        _ ≤ _ := Finset.sum_le_sum fun i _ ↦ hstep_coerc i
    refine le_trans (ENNReal.ofReal_le_ofReal hle_r) ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)]
    simpa only [ofReal_norm] using hvar_p
  obtain ⟨hbv, h1, h2, _, _⟩ := bv_equiv_of_bounds_with
    (reconstructWaveSeq W uLeft Γ t) Γ.variation_nonneg (by positivity : 0 < 2 * cEig / 3) hCu
    hC' (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)) hlow_en hupper
  exact ⟨hbv, h1, h2⟩

end ReconBVEquivalence

end Papers.arxiv_2411_09086
