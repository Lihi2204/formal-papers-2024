module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: U. R. Olimov, U. A. Rozikov, "Dynamical
   systems of an infinite-dimensional non-linear operator", arXiv:2402.15479,
   https://arxiv.org/abs/2402.15479v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.FixedPoint.MonotoneMap.DancerHess
public import PaperLib.Dynamics.FixedPoint.MonotoneMap.OrthantOrder
public import Papers.arxiv_2402_15479.ConeOrder

import Papers.arxiv_2402_15479.DiagDynamics
import Papers.arxiv_2402_15479.FixedPoints
import Papers.arxiv_2402_15479.OffDiagDynamics

/-!
# Limit Points, Monotone Order Intervals, and South-East Comparison

Formalization of the first half of Section 3.4.4 (`arXiv:2402.15479v1`, lines 899–996) of
U. R. Olimov and U. A. Rozikov, *Dynamical systems of an infinite-dimensional non-linear operator*,
proved under standard Lean axioms (the nullcline characterization and basin classification in lines
1007–1542 continue in `Papers.arxiv_2402_15479.BasinClassification`; cone-order definitions and
the general bundle proof live in `Papers.arxiv_2402_15479.ConeOrder`):

- The Kulenović–Merino order-interval theorem for general closed salient cones on $\mathbb{R}^n$
  (`theorem4_part1`–`theorem4_part4`, plus orthant and planar South-East specializations), and the
  Dancer–Hess basin trichotomy (`proposition4_orthant`, `proposition4_southEast`).
- South-East monotonicity of $W$ (`opWSym_sub_factor`, `lemma8_isCompetitiveOn`,
  `lemma8_strictSouthEast`, Lemma 8) and South-East/North-East cone comparison
  around fixed points (`opWSym_sub_fixedPt_factor`, `proposition5_part1`–`proposition5_part4c'`,
  Proposition 5).
-/

public section

namespace Papers.arxiv_2402_15479

open Filter Topology Set Function PaperLib

/-! ### Theorem 4: Kulenović–Merino Order-Interval Theorem -/

section RelativeStabilityAndTheorem4


/-- Theorem 4(i) (line 913): for a partial order `ConeLE P` induced by a closed
pointed convex cone `P` on `Fin n → ℝ`, if `T` is `P`-monotone on `coneInterval P a b`, `a ≤_P b`,
`a ≤_P T a`, and `T b ≤_P b`, then `coneInterval P a b` is forward-invariant under `T`. -/
theorem theorem4_part1 {n : ℕ} (P : ProperCone ℝ (Fin n → ℝ)) {a b : Fin n → ℝ}
    {T : (Fin n → ℝ) → (Fin n → ℝ)} (hmono : IsConeMonotoneOn P T (coneInterval P a b))
    (hab : ConeLT P a b) (ha : ConeLE P a (T a)) (hb : ConeLE P (T b) b) :
    IsInvariantSet T (coneInterval P a b) :=
  (isInvariantSet_iff _ _).mpr fun _ hz ↦
    ⟨coneLE_trans ha (hmono ⟨coneLE_refl P a, hab.1⟩ hz hz.1),
     coneLE_trans (hmono hz ⟨hab.1, coneLE_refl P b⟩ hz.2) hb⟩

/-- Theorem 4(ii) (line 914): for a closed salient pointed convex cone `P` on
`Fin n → ℝ`, if `T` is continuous and `P`-monotone on `coneInterval P a b` with `a <_P b`,
`a ≤_P T a`, and `T b ≤_P b`, then `T` admits at least one fixed point in `coneInterval P a b`. -/
theorem theorem4_part2 {n : ℕ} (P : ProperCone ℝ (Fin n → ℝ)) (hsal : ∀ x ∈ P, -x ∈ P → x = 0)
    {a b : Fin n → ℝ} {T : (Fin n → ℝ) → (Fin n → ℝ)}
    (hcont : ContinuousOn T (coneInterval P a b))
    (hmono : IsConeMonotoneOn P T (coneInterval P a b))
    (hab : ConeLT P a b) (ha : ConeLE P a (T a)) (hb : ConeLE P (T b) b) :
    ∃ p ∈ coneInterval P a b, IsFixedPt T p :=
  (theorem4_cone_bundle P hsal hcont hmono hab ha hb).2.1

/-- Theorem 4(iii) (line 915): if `T` is continuous and strongly `P`-order-preserving
on `coneInterval P a b` with `a <_P b`, `a ≤_P T a`, and `T b ≤_P b`, then there exists a fixed
point in `coneInterval P a b` that is stable relative to `coneInterval P a b`. -/
theorem theorem4_part3 {n : ℕ} (P : ProperCone ℝ (Fin n → ℝ)) (hsal : ∀ x ∈ P, -x ∈ P → x = 0)
    {a b : Fin n → ℝ} {T : (Fin n → ℝ) → (Fin n → ℝ)}
    (hcont : ContinuousOn T (coneInterval P a b))
    (hstrong : IsStronglyConeMonotoneOn P T (coneInterval P a b))
    (hab : ConeLT P a b) (ha : ConeLE P a (T a)) (hb : ConeLE P (T b) b) :
    ∃ p ∈ coneInterval P a b, IsRelativelyStableFixedPt T (coneInterval P a b) p :=
  (theorem4_cone_bundle P hsal hcont hstrong.isConeMonotoneOn hab ha hb).2.2.1 hstrong

/-- Theorem 4(iv) (line 916): if `T` is continuous and `P`-monotone on
`coneInterval P a b` with `a <_P b`, `a ≤_P T a`, `T b ≤_P b`, and `T` has a unique fixed point
`pStar` in `coneInterval P a b`, then `pStar` is asymptotically stable relative to
`coneInterval P a b` and attracts every point of `coneInterval P a b`. -/
theorem theorem4_part4 {n : ℕ} (P : ProperCone ℝ (Fin n → ℝ)) (hsal : ∀ x ∈ P, -x ∈ P → x = 0)
    {a b : Fin n → ℝ} {T : (Fin n → ℝ) → (Fin n → ℝ)}
    (hcont : ContinuousOn T (coneInterval P a b))
    (hmono : IsConeMonotoneOn P T (coneInterval P a b))
    (hab : ConeLT P a b) (ha : ConeLE P a (T a)) (hb : ConeLE P (T b) b)
    (huniq : ∃! pStar, pStar ∈ coneInterval P a b ∧ IsFixedPt T pStar) :
    ∃ pStar ∈ coneInterval P a b, IsFixedPt T pStar ∧
      IsRelativelyAsymptoticallyStableFixedPt T (coneInterval P a b) pStar ∧
      ∀ z ∈ coneInterval P a b, Tendsto (fun k ↦ T^[k] z) atTop (nhds pStar) :=
  (theorem4_cone_bundle P hsal hcont hmono hab ha hb).2.2.2 huniq

private lemma theorem4_orthant_bundle {n : ℕ} (σ : Fin n → Bool) {a b : Fin n → ℝ}
    {T : (Fin n → ℝ) → (Fin n → ℝ)} (hcont : ContinuousOn T (Dynamics.orthantInterval σ a b))
    (hmono : Dynamics.IsOrthantMonotoneOn σ T (Dynamics.orthantInterval σ a b))
    (hab : Dynamics.OrthantLT σ a b) (ha : Dynamics.OrthantLE σ a (T a))
    (hb : Dynamics.OrthantLE σ (T b) b) :
    IsInvariantSet T (Dynamics.orthantInterval σ a b) ∧
      (∃ p ∈ Dynamics.orthantInterval σ a b, IsFixedPt T p) ∧
      (Dynamics.IsStronglyOrthantMonotoneOn σ T (Dynamics.orthantInterval σ a b) →
        ∃ p ∈ Dynamics.orthantInterval σ a b,
          IsRelativelyStableFixedPt T (Dynamics.orthantInterval σ a b) p) ∧
      ((∃! pStar, pStar ∈ Dynamics.orthantInterval σ a b ∧ IsFixedPt T pStar) →
        ∃ pStar ∈ Dynamics.orthantInterval σ a b, IsFixedPt T pStar ∧
          IsRelativelyAsymptoticallyStableFixedPt T (Dynamics.orthantInterval σ a b) pStar ∧
          ∀ z ∈ Dynamics.orthantInterval σ a b, Tendsto (fun k ↦ T^[k] z) atTop (nhds pStar)) :=
  theorem4_cone_bundle (orthantProperCone σ) (orthantProperCone_salient σ)
    hcont hmono hab ha hb

/-- Orthant specialization of Theorem 4(i): forward-invariance of `orthantInterval σ a b`
under a `σ`-order-preserving map `T`. -/
theorem theorem4_orthant_part1 {n : ℕ} (σ : Fin n → Bool) {a b : Fin n → ℝ}
    {T : (Fin n → ℝ) → (Fin n → ℝ)} (hcont : ContinuousOn T (Dynamics.orthantInterval σ a b))
    (hmono : Dynamics.IsOrthantMonotoneOn σ T (Dynamics.orthantInterval σ a b))
    (hab : Dynamics.OrthantLT σ a b) (ha : Dynamics.OrthantLE σ a (T a))
    (hb : Dynamics.OrthantLE σ (T b) b) :
    IsInvariantSet T (Dynamics.orthantInterval σ a b) :=
  (theorem4_orthant_bundle σ hcont hmono hab ha hb).1

/-- Orthant specialization of Theorem 4(ii): existence of a fixed point in
`Dynamics.orthantInterval σ a b`. -/
theorem theorem4_orthant_part2 {n : ℕ} (σ : Fin n → Bool) {a b : Fin n → ℝ}
    {T : (Fin n → ℝ) → (Fin n → ℝ)} (hcont : ContinuousOn T (Dynamics.orthantInterval σ a b))
    (hmono : Dynamics.IsOrthantMonotoneOn σ T (Dynamics.orthantInterval σ a b))
    (hab : Dynamics.OrthantLT σ a b) (ha : Dynamics.OrthantLE σ a (T a))
    (hb : Dynamics.OrthantLE σ (T b) b) :
    ∃ p ∈ Dynamics.orthantInterval σ a b, IsFixedPt T p :=
  (theorem4_orthant_bundle σ hcont hmono hab ha hb).2.1

/-- Orthant specialization of Theorem 4(iii): if `T` is strongly `σ`-order-preserving on
`Dynamics.orthantInterval σ a b`, then there exists a fixed point in `orthantInterval σ a b`
that is stable relative to `orthantInterval σ a b`. -/
theorem theorem4_orthant_part3 {n : ℕ} (σ : Fin n → Bool) {a b : Fin n → ℝ}
    {T : (Fin n → ℝ) → (Fin n → ℝ)} (hcont : ContinuousOn T (Dynamics.orthantInterval σ a b))
    (hstrong : Dynamics.IsStronglyOrthantMonotoneOn σ T (Dynamics.orthantInterval σ a b))
    (hab : Dynamics.OrthantLT σ a b) (ha : Dynamics.OrthantLE σ a (T a))
    (hb : Dynamics.OrthantLE σ (T b) b) :
    ∃ p ∈ Dynamics.orthantInterval σ a b,
      IsRelativelyStableFixedPt T (Dynamics.orthantInterval σ a b) p :=
  (theorem4_orthant_bundle σ hcont hstrong.isOrthantMonotoneOn hab ha hb).2.2.1 hstrong

/-- Orthant specialization of Theorem 4(iv): if `T` has a unique fixed point `pStar` in
`Dynamics.orthantInterval σ a b`, then `pStar` is asymptotically stable relative to
`orthantInterval σ a b` and attracts every point of `orthantInterval σ a b`. -/
theorem theorem4_orthant_part4 {n : ℕ} (σ : Fin n → Bool) {a b : Fin n → ℝ}
    {T : (Fin n → ℝ) → (Fin n → ℝ)} (hcont : ContinuousOn T (Dynamics.orthantInterval σ a b))
    (hmono : Dynamics.IsOrthantMonotoneOn σ T (Dynamics.orthantInterval σ a b))
    (hab : Dynamics.OrthantLT σ a b) (ha : Dynamics.OrthantLE σ a (T a))
    (hb : Dynamics.OrthantLE σ (T b) b)
    (huniq : ∃! pStar, pStar ∈ Dynamics.orthantInterval σ a b ∧ IsFixedPt T pStar) :
    ∃ pStar ∈ Dynamics.orthantInterval σ a b, IsFixedPt T pStar ∧
      IsRelativelyAsymptoticallyStableFixedPt T (Dynamics.orthantInterval σ a b) pStar ∧
      ∀ z ∈ Dynamics.orthantInterval σ a b, Tendsto (fun k ↦ T^[k] z) atTop (nhds pStar) :=
  (theorem4_orthant_bundle σ hcont hmono hab ha hb).2.2.2 huniq

private lemma theorem4_southEast_bundle {a b : ℝ × ℝ} {T : ℝ × ℝ → ℝ × ℝ}
    (hcont : ContinuousOn T (Dynamics.southEastInterval a b))
    (hcomp : Dynamics.IsCompetitiveOn T (Dynamics.southEastInterval a b))
    (hab_le : Dynamics.SouthEastLE a b) (hab_ne : a ≠ b)
    (ha : Dynamics.SouthEastLE a (T a)) (hb : Dynamics.SouthEastLE (T b) b) :
    IsInvariantSet T (Dynamics.southEastInterval a b) ∧
      (∃ p ∈ Dynamics.southEastInterval a b, IsFixedPt T p) ∧
      ((∃! pStar, pStar ∈ Dynamics.southEastInterval a b ∧ IsFixedPt T pStar) →
        ∃ pStar ∈ Dynamics.southEastInterval a b, IsFixedPt T pStar ∧
          IsRelativelyAsymptoticallyStableFixedPt T (Dynamics.southEastInterval a b) pStar ∧
          ∀ z ∈ Dynamics.southEastInterval a b, Tendsto (fun k ↦ T^[k] z) atTop (nhds pStar)) := by
  let Φ := Dynamics.planarVecEquiv
  let aVec : Fin 2 → ℝ := Φ.symm a
  let bVec : Fin 2 → ℝ := Φ.symm b
  let TVec : (Fin 2 → ℝ) → (Fin 2 → ℝ) := Φ.symm ∘ T ∘ Φ
  have himg : Φ '' Dynamics.orthantInterval ![true, false] aVec bVec =
      Dynamics.southEastInterval a b := by
    rw [Dynamics.planarVecEquiv_image_orthantInterval_true_false, Φ.apply_symm_apply,
      Φ.apply_symm_apply]
  have hmaps_to : MapsTo Φ (Dynamics.orthantInterval ![true, false] aVec bVec)
      (Dynamics.southEastInterval a b) :=
    himg ▸ Set.mapsTo_image Φ _
  have hcontVec : ContinuousOn TVec (Dynamics.orthantInterval ![true, false] aVec bVec) :=
    Φ.symm.continuous.comp_continuousOn (hcont.comp Φ.continuous.continuousOn hmaps_to)
  have hmonoVec : Dynamics.IsOrthantMonotoneOn ![true, false] TVec
      (Dynamics.orthantInterval ![true, false] aVec bVec) := fun u hu v hv huv ↦ by
    exact Dynamics.southEastLE_iff_orthantLE_true_false.mp
      (hcomp (hmaps_to hu) (hmaps_to hv) (Dynamics.orthantLE_true_false_iff_southEastLE.mp huv))
  have habVec : Dynamics.OrthantLT ![true, false] aVec bVec :=
    ⟨Dynamics.southEastLE_iff_orthantLE_true_false.mp hab_le,
     fun h ↦ hab_ne (Φ.symm.injective h)⟩
  have haVec : Dynamics.OrthantLE ![true, false] aVec (TVec aVec) := by
    simpa [TVec, aVec, Φ] using Dynamics.southEastLE_iff_orthantLE_true_false.mp ha
  have hbVec : Dynamics.OrthantLE ![true, false] (TVec bVec) bVec := by
    simpa [TVec, bVec, Φ] using Dynamics.southEastLE_iff_orthantLE_true_false.mp hb
  have hsemiconj : Function.Semiconj Φ TVec T := fun v ↦ by simp [TVec, Φ]
  obtain ⟨hinv', hp', _, hasymp'⟩ :=
    theorem4_orthant_bundle ![true, false] hcontVec hmonoVec habVec haVec hbVec
  refine ⟨?_, ?_, ?_⟩
  · rw [isInvariantSet_iff] at hinv'
    rw [isInvariantSet_iff]
    intro z hz
    rw [← himg] at hz ⊢
    rcases hz with ⟨v, hv, rfl⟩
    exact ⟨TVec v, hinv' v hv, (hsemiconj v).symm⟩
  · obtain ⟨pVec, hpVec_mem, hpVec_fix⟩ := hp'
    refine ⟨Φ pVec, hmaps_to hpVec_mem, ?_⟩
    simpa [Function.IsFixedPt] using (hsemiconj pVec).symm.trans (congr_arg Φ hpVec_fix.eq)
  · rintro ⟨pStar, ⟨hpStar_mem, hpStar_fix⟩, huniq⟩
    have huniqVec : ∃! vStar,
        vStar ∈ Dynamics.orthantInterval ![true, false] aVec bVec ∧ IsFixedPt TVec vStar := by
      refine ⟨Φ.symm pStar, ⟨?_, ?_⟩, ?_⟩
      · rw [Dynamics.mem_orthantInterval_iff, Dynamics.orthantLE_true_false_iff_southEastLE,
          Dynamics.orthantLE_true_false_iff_southEastLE, Φ.apply_symm_apply]
        exact hpStar_mem
      · change Φ.symm (T (Φ (Φ.symm pStar))) = Φ.symm pStar
        rw [Φ.apply_symm_apply, hpStar_fix.eq]
      · rintro v ⟨hv_mem, hv_fix⟩
        have hv_fix' : IsFixedPt T (Φ v) := by
          simpa [Function.IsFixedPt] using (hsemiconj v).symm.trans (congr_arg Φ hv_fix.eq)
        have heq := huniq (Φ v) ⟨hmaps_to hv_mem, hv_fix'⟩
        exact Φ.injective (heq.trans (Φ.apply_symm_apply pStar).symm)
    obtain ⟨vStar, hvStar_mem, hvStar_fix, hvStar_asymp, hvStar_tend⟩ := hasymp' huniqVec
    have hv_eq : Φ vStar = pStar := huniq (Φ vStar) ⟨hmaps_to hvStar_mem,
      by simpa [Function.IsFixedPt] using (hsemiconj vStar).symm.trans (congr_arg Φ hvStar_fix.eq)⟩
    refine ⟨pStar, hpStar_mem, hpStar_fix, ⟨⟨hpStar_mem, hpStar_fix, fun U hU ↦ ?_⟩,
      Set.univ, Filter.univ_mem, fun z hz ↦ ?_⟩, fun z hz ↦ ?_⟩
    · have hU' : Φ ⁻¹' U ∈ nhds vStar := Φ.continuous.continuousAt (by rw [hv_eq]; exact hU)
      obtain ⟨V', hV', hV'_sub⟩ := hvStar_asymp.1.2.2 (Φ ⁻¹' U) hU'
      refine ⟨Φ.symm ⁻¹' V', Φ.symm.continuous.continuousAt
        (by rw [← hv_eq, Φ.symm_apply_apply]; exact hV'), fun z hz k ↦ ?_⟩
      have hv_mem : Φ.symm z ∈ Dynamics.orthantInterval ![true, false] aVec bVec := by
        rw [Dynamics.mem_orthantInterval_iff, Dynamics.orthantLE_true_false_iff_southEastLE,
          Dynamics.orthantLE_true_false_iff_southEastLE, Φ.apply_symm_apply]
        exact hz.1
      have hk := hV'_sub (Φ.symm z) ⟨hv_mem, hz.2⟩ k
      have hiter : T^[k] z = Φ (TVec^[k] (Φ.symm z)) := by
        simpa using (hsemiconj.iterate_right k (Φ.symm z)).symm
      rwa [Set.mem_preimage, ← hiter] at hk
    · have ht := (Φ.continuous.tendsto vStar).comp (hvStar_tend (Φ.symm z) (by
        rw [Dynamics.mem_orthantInterval_iff, Dynamics.orthantLE_true_false_iff_southEastLE,
          Dynamics.orthantLE_true_false_iff_southEastLE, Φ.apply_symm_apply]
        exact hz.1))
      have hiter : (fun k ↦ Φ (TVec^[k] (Φ.symm z))) = fun k ↦ T^[k] z := funext fun k ↦ by
        rw [hsemiconj.iterate_right k (Φ.symm z), Φ.apply_symm_apply]
      have ht' : Tendsto (fun k ↦ Φ (TVec^[k] (Φ.symm z))) atTop (nhds (Φ vStar)) := ht
      rwa [hiter, hv_eq] at ht'
    · have ht := (Φ.continuous.tendsto vStar).comp (hvStar_tend (Φ.symm z) (by
        rw [Dynamics.mem_orthantInterval_iff, Dynamics.orthantLE_true_false_iff_southEastLE,
          Dynamics.orthantLE_true_false_iff_southEastLE, Φ.apply_symm_apply]
        exact hz))
      have hiter : (fun k ↦ Φ (TVec^[k] (Φ.symm z))) = fun k ↦ T^[k] z := funext fun k ↦ by
        rw [hsemiconj.iterate_right k (Φ.symm z), Φ.apply_symm_apply]
      have ht' : Tendsto (fun k ↦ Φ (TVec^[k] (Φ.symm z))) atTop (nhds (Φ vStar)) := ht
      rwa [hiter, hv_eq] at ht'

/-- Planar South-East specialization of Theorem 4(i): forward-invariance of `southEastInterval a b`
under a competitive planar map `T` with `a ≤_se T a` and `T b ≤_se b`. -/
theorem theorem4_southEast_part1 {a b : ℝ × ℝ} {T : ℝ × ℝ → ℝ × ℝ}
    (hcont : ContinuousOn T (Dynamics.southEastInterval a b))
    (hcomp : Dynamics.IsCompetitiveOn T (Dynamics.southEastInterval a b))
    (hab_le : Dynamics.SouthEastLE a b) (hab_ne : a ≠ b)
    (ha : Dynamics.SouthEastLE a (T a)) (hb : Dynamics.SouthEastLE (T b) b) :
    IsInvariantSet T (Dynamics.southEastInterval a b) :=
  (theorem4_southEast_bundle hcont hcomp hab_le hab_ne ha hb).1

/-- Planar South-East specialization of Theorem 4(ii): existence of a fixed point in
`southEastInterval a b`. -/
theorem theorem4_southEast_part2 {a b : ℝ × ℝ} {T : ℝ × ℝ → ℝ × ℝ}
    (hcont : ContinuousOn T (Dynamics.southEastInterval a b))
    (hcomp : Dynamics.IsCompetitiveOn T (Dynamics.southEastInterval a b))
    (hab_le : Dynamics.SouthEastLE a b) (hab_ne : a ≠ b)
    (ha : Dynamics.SouthEastLE a (T a)) (hb : Dynamics.SouthEastLE (T b) b) :
    ∃ p ∈ Dynamics.southEastInterval a b, IsFixedPt T p :=
  (theorem4_southEast_bundle hcont hcomp hab_le hab_ne ha hb).2.1

/-- Planar South-East specialization of Theorem 4(iv): global attraction and relative asymptotic
stability on `southEastInterval a b` when the fixed point in `southEastInterval a b` is unique. -/
theorem theorem4_southEast_part4 {a b : ℝ × ℝ} {T : ℝ × ℝ → ℝ × ℝ}
    (hcont : ContinuousOn T (Dynamics.southEastInterval a b))
    (hcomp : Dynamics.IsCompetitiveOn T (Dynamics.southEastInterval a b))
    (hab_le : Dynamics.SouthEastLE a b) (hab_ne : a ≠ b)
    (ha : Dynamics.SouthEastLE a (T a)) (hb : Dynamics.SouthEastLE (T b) b)
    (huniq : ∃! pStar, pStar ∈ Dynamics.southEastInterval a b ∧ IsFixedPt T pStar) :
    ∃ pStar ∈ Dynamics.southEastInterval a b, IsFixedPt T pStar ∧
      IsRelativelyAsymptoticallyStableFixedPt T (Dynamics.southEastInterval a b) pStar ∧
      ∀ z ∈ Dynamics.southEastInterval a b, Tendsto (fun k ↦ T^[k] z) atTop (nhds pStar) :=
  (theorem4_southEast_bundle hcont hcomp hab_le hab_ne ha hb).2.2 huniq

end RelativeStabilityAndTheorem4

/-! ### Proposition 4: Dancer–Hess Order-Interval Trichotomy -/

section Proposition4DancerHess

/-- Proposition 4 (lines 923–924), generalized-quadrant form: if `T` is continuous
and `σ`-order-preserving on `orthantInterval σ u₁ u₂` with no fixed points in
`orthantInterval σ u₁ u₂` other than `u₁` and `u₂`, then `interior (orthantInterval σ u₁ u₂)`
lies in `discreteBasin T u₁` or in `discreteBasin T u₂`. -/
theorem proposition4_orthant {n : ℕ} (σ : Fin n → Bool) {u₁ u₂ : Fin n → ℝ}
    (hle : Dynamics.OrthantLE σ u₁ u₂) {T : (Fin n → ℝ) → (Fin n → ℝ)}
    (hcont : ContinuousOn T (Dynamics.orthantInterval σ u₁ u₂))
    (hmono : Dynamics.IsOrthantMonotoneOn σ T (Dynamics.orthantInterval σ u₁ u₂))
    (hu₁ : IsFixedPt T u₁) (hu₂ : IsFixedPt T u₂)
    (hfix : ∀ z ∈ Dynamics.orthantInterval σ u₁ u₂, IsFixedPt T z → z = u₁ ∨ z = u₂) :
    interior (Dynamics.orthantInterval σ u₁ u₂) ⊆ Dynamics.discreteBasin T u₁ ∨
      interior (Dynamics.orthantInterval σ u₁ u₂) ⊆ Dynamics.discreteBasin T u₂ :=
  Dynamics.interior_orthantInterval_subset_discreteBasin_or σ hle hcont hmono hu₁ hu₂ hfix

/-- Proposition 4 (lines 923–924), planar South-East form: if `T` is continuous
and competitive on `southEastInterval u₁ u₂` with no fixed points in `southEastInterval u₁ u₂`
other than `u₁` and `u₂`, then `interior (southEastInterval u₁ u₂)` lies in `discreteBasin T u₁`
or in `discreteBasin T u₂`. -/
theorem proposition4_southEast {u₁ u₂ : ℝ × ℝ}
    (hle : Dynamics.SouthEastLE u₁ u₂) {T : ℝ × ℝ → ℝ × ℝ}
    (hcont : ContinuousOn T (Dynamics.southEastInterval u₁ u₂))
    (hcomp : Dynamics.IsCompetitiveOn T (Dynamics.southEastInterval u₁ u₂))
    (hu₁ : IsFixedPt T u₁) (hu₂ : IsFixedPt T u₂)
    (hfix : ∀ z ∈ Dynamics.southEastInterval u₁ u₂, IsFixedPt T z → z = u₁ ∨ z = u₂) :
    interior (Dynamics.southEastInterval u₁ u₂) ⊆ Dynamics.discreteBasin T u₁ ∨
      interior (Dynamics.southEastInterval u₁ u₂) ⊆ Dynamics.discreteBasin T u₂ :=
  Dynamics.interior_southEastInterval_subset_discreteBasin_or hle hcont hcomp hu₁ hu₂ hfix

end Proposition4DancerHess

/-! ### Lemma 8 and Proposition 5 -/

section Lemma8AndProposition5

/-- Algebraic difference factorization (Eq. (3.11), lines 940–945) for `opWSym θ L` on
`ℝ²≥₀`. -/
theorem opWSym_sub_factor {θ L x₁ y₁ x₂ y₂ : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (h1 : (x₁, y₁) ∈ R2Nonneg) (h2 : (x₂, y₂) ∈ R2Nonneg) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      (opWSym θ L (x₁, y₁)).1 - (opWSym θ L (x₂, y₂)).1 =
        A * ((θ + y₂) * (x₁ - x₂) + (1 + x₂) * (y₂ - y₁)) ∧
      (opWSym θ L (x₁, y₁)).2 - (opWSym θ L (x₂, y₂)).2 =
        B * ((1 + y₂) * (x₂ - x₁) + (θ + x₂) * (y₁ - y₂)) := by
  rw [mem_r2Nonneg_iff] at h1 h2
  let D₁ := 1 + θ + x₁ + y₁
  let D₂ := 1 + θ + x₂ + y₂
  have hD₁ : 0 < D₁ := by dsimp [D₁]; linarith [h1.1, h1.2]
  have hD₂ : 0 < D₂ := by dsimp [D₂]; linarith [h2.1, h2.2]
  let A := (L / (D₁ * D₂)) * ((1 + x₁) / D₁ + (1 + x₂) / D₂)
  let B := (L / (D₁ * D₂)) * ((1 + y₁) / D₁ + (1 + y₂) / D₂)
  have hA : 0 < A := mul_pos (div_pos hL (mul_pos hD₁ hD₂))
    (add_pos (div_pos (by linarith [h1.1]) hD₁) (div_pos (by linarith [h2.1]) hD₂))
  have hB : 0 < B := mul_pos (div_pos hL (mul_pos hD₁ hD₂))
    (add_pos (div_pos (by linarith [h1.2]) hD₁) (div_pos (by linarith [h2.2]) hD₂))
  refine ⟨A, B, hA, hB, ?_, ?_⟩
  · simp only [opWSym_fst, div_pow]
    dsimp [A, D₁, D₂]
    field_simp [show 1 + θ + x₁ + y₁ ≠ 0 from hD₁.ne', show 1 + θ + x₂ + y₂ ≠ 0 from hD₂.ne']
    ring
  · simp only [opWSym_snd, div_pow]
    dsimp [B, D₁, D₂]
    field_simp [show 1 + θ + x₁ + y₁ ≠ 0 from hD₁.ne', show 1 + θ + x₂ + y₂ ≠ 0 from hD₂.ne']
    ring

/-- Lemma 8 (lines 930–932): for `θ > 0` and `L > 0`, `opWSym θ L` is competitive
(monotone with respect to the South-East ordering) on `R2Nonneg`. -/
theorem lemma8_isCompetitiveOn_r2Nonneg {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L) :
    Dynamics.IsCompetitiveOn (opWSym θ L) R2Nonneg := by
  rintro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 hse
  obtain ⟨A, B, hA, hB, hX, hY⟩ := @opWSym_sub_factor θ L x₁ y₁ x₂ y₂ hθ hL h1 h2
  rw [mem_r2Nonneg_iff] at h2
  rw [Dynamics.southEastLE_iff] at hse ⊢
  have h1' : (θ + y₂) * (x₁ - x₂) + (1 + x₂) * (y₂ - y₁) ≤ 0 := by
    nlinarith [h2.1, h2.2, hse.1, hse.2]
  have h2' : 0 ≤ (1 + y₂) * (x₂ - x₁) + (θ + x₂) * (y₁ - y₂) := by
    nlinarith [h2.1, h2.2, hse.1, hse.2]
  exact ⟨by nlinarith, by nlinarith⟩

/-- Lemma 8 (lines 930–932) on `R2Pos`: `opWSym θ L` is competitive on `R2Pos`. -/
theorem lemma8_isCompetitiveOn {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L) :
    Dynamics.IsCompetitiveOn (opWSym θ L) R2Pos := by
  intro z₁ h1 z₂ h2 hse
  rw [mem_r2Pos_iff] at h1 h2
  exact lemma8_isCompetitiveOn_r2Nonneg hθ hL
    ((mem_r2Nonneg_iff _).mpr ⟨h1.1.le, h1.2.le⟩)
    ((mem_r2Nonneg_iff _).mpr ⟨h2.1.le, h2.2.le⟩) hse

/-- Strict South-East monotonicity of `opWSym θ L` on `R2Pos`: if `z₁ ≤_se z₂` and `z₁ ≠ z₂`,
then `(W z₁).1 < (W z₂).1` and `(W z₂).2 < (W z₁).2`. -/
theorem lemma8_strictSouthEast {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    {z₁ z₂ : ℝ × ℝ} (h1 : z₁ ∈ R2Pos) (h2 : z₂ ∈ R2Pos)
    (hse : Dynamics.SouthEastLE z₁ z₂) (hne : z₁ ≠ z₂) :
    (opWSym θ L z₁).1 < (opWSym θ L z₂).1 ∧ (opWSym θ L z₂).2 < (opWSym θ L z₁).2 := by
  rcases z₁ with ⟨x₁, y₁⟩
  rcases z₂ with ⟨x₂, y₂⟩
  rw [mem_r2Pos_iff] at h1 h2
  obtain ⟨A, B, hA, hB, hX, hY⟩ := @opWSym_sub_factor θ L x₁ y₁ x₂ y₂ hθ hL
    ((mem_r2Nonneg_iff _).mpr ⟨h1.1.le, h1.2.le⟩)
    ((mem_r2Nonneg_iff _).mpr ⟨h2.1.le, h2.2.le⟩)
  rw [Dynamics.southEastLE_iff] at hse
  have hstrict : x₁ < x₂ ∨ y₂ < y₁ := by
    by_contra hall
    push Not at hall
    exact hne (Prod.ext (le_antisymm hse.1 hall.1) (le_antisymm hall.2 hse.2))
  rcases hstrict with hx | hy
  · have h1' : (θ + y₂) * (x₁ - x₂) + (1 + x₂) * (y₂ - y₁) < 0 := by nlinarith [h2.1, h2.2, hse.2]
    have h2' : 0 < (1 + y₂) * (x₂ - x₁) + (θ + x₂) * (y₁ - y₂) := by nlinarith [h2.1, h2.2, hse.2]
    exact ⟨by nlinarith, by nlinarith⟩
  · have h1' : (θ + y₂) * (x₁ - x₂) + (1 + x₂) * (y₂ - y₁) < 0 := by nlinarith [h2.1, h2.2, hse.1]
    have h2' : 0 < (1 + y₂) * (x₂ - x₁) + (θ + x₂) * (y₁ - y₂) := by nlinarith [h2.1, h2.2, hse.1]
    exact ⟨by nlinarith, by nlinarith⟩

/-- Fixed-point difference factorization (Eq. (3.12), lines 999–1003) for `opWSym θ L`. -/
theorem opWSym_sub_fixedPt_factor {θ L a b x y : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hab : (a, b) ∈ R2Pos) (hfix : IsFixedPt (opWSym θ L) (a, b)) (hxy : (x, y) ∈ R2Pos) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      (opWSym θ L (x, y)).1 - a = A * ((θ + b) * (x - a) + (1 + a) * (b - y)) ∧
      (opWSym θ L (x, y)).2 - b = -B * ((1 + b) * (x - a) + (θ + a) * (b - y)) := by
  rw [mem_r2Pos_iff] at hab hxy
  obtain ⟨A, B, hA, hB, hX, hY⟩ := @opWSym_sub_factor θ L x y a b hθ hL
    ((mem_r2Nonneg_iff _).mpr ⟨hxy.1.le, hxy.2.le⟩)
    ((mem_r2Nonneg_iff _).mpr ⟨hab.1.le, hab.2.le⟩)
  rw [congr_arg Prod.fst hfix] at hX
  rw [congr_arg Prod.snd hfix] at hY
  refine ⟨A, B, hA, hB, hX, ?_⟩
  linear_combination hY

/-- Sharp diagonal fixed-point difference factorization for `opWSym θ L`: at a diagonal fixed
point `(x₁, x₁) ∈ R2Pos`, the positive multipliers `A, B` satisfy `A < B` whenever `x < y`. -/
theorem opWSym_sub_diag_fixedPt_factor {θ L x₁ x y : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hx₁ : 0 < x₁) (hfix : IsFixedPt (opWSym θ L) (x₁, x₁)) (hxy : (x, y) ∈ R2Pos) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ (x < y → A < B) ∧
      (opWSym θ L (x, y)).1 - x₁ = A * ((θ + x₁) * (x - x₁) - (1 + x₁) * (y - x₁)) ∧
      (opWSym θ L (x, y)).2 - x₁ = B * ((θ + x₁) * (y - x₁) - (1 + x₁) * (x - x₁)) := by
  rw [mem_r2Pos_iff] at hxy
  generalize hD₁_eq : 1 + θ + x + y = D₁
  generalize hD₂_eq : 1 + θ + x₁ + x₁ = D₂
  have hD₁ : 0 < D₁ := by linarith [hxy.1, hxy.2]
  have hD₂ : 0 < D₂ := by linarith
  let A := (L / (D₁ * D₂)) * ((1 + x) / D₁ + (1 + x₁) / D₂)
  let B := (L / (D₁ * D₂)) * ((1 + y) / D₁ + (1 + x₁) / D₂)
  have hA : 0 < A := mul_pos (div_pos hL (mul_pos hD₁ hD₂))
    (add_pos (div_pos (by linarith [hxy.1]) hD₁) (div_pos (by linarith) hD₂))
  have hB : 0 < B := mul_pos (div_pos hL (mul_pos hD₁ hD₂))
    (add_pos (div_pos (by linarith [hxy.2]) hD₁) (div_pos (by linarith) hD₂))
  have hAB : x < y → A < B := fun hlt ↦
    mul_lt_mul_of_pos_left
      (add_lt_add_left (div_lt_div_of_pos_right (show 1 + x < 1 + y by linarith) hD₁)
        ((1 + x₁) / D₂))
      (div_pos hL (mul_pos hD₁ hD₂))
  refine ⟨A, B, hA, hB, hAB, ?_, ?_⟩
  · rw [show (opWSym θ L (x, y)).1 - x₁ =
        (opWSym θ L (x, y)).1 - (opWSym θ L (x₁, x₁)).1 by rw [congr_arg Prod.fst hfix]]
    simp only [opWSym_fst, hD₁_eq, hD₂_eq, div_pow]
    dsimp [A]
    field_simp [hD₁.ne', hD₂.ne']
    rw [← hD₁_eq, ← hD₂_eq]
    ring
  · rw [show (opWSym θ L (x, y)).2 - x₁ =
        (opWSym θ L (x, y)).2 - (opWSym θ L (x₁, x₁)).2 by rw [congr_arg Prod.snd hfix]]
    simp only [opWSym_snd, hD₁_eq, hD₂_eq, div_pow]
    dsimp [B]
    field_simp [hD₁.ne', hD₂.ne']
    rw [← hD₁_eq, ← hD₂_eq]
    ring

private lemma slope_ge_of_ge_one {θ a b : ℝ} (hθ0 : 0 < θ) (hθ1 : 1 ≤ θ)
    (ha : 0 < a) (hb : 0 < b) :
    (1 + b) / (θ + a) ≤ (θ + b) / (1 + a) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma slope_lt_of_lt_one {θ a b : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (ha : 0 < a) (hb : 0 < b) :
    (θ + b) / (1 + a) < (1 + b) / (θ + a) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Proposition 5(1) (line 955). -/
theorem proposition5_part1 {θ L a b x y : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hab : (a, b) ∈ R2Pos) (hfix : IsFixedPt (opWSym θ L) (a, b)) (hxy : (x, y) ∈ R2Pos)
    (hse : Dynamics.SouthEastLE (x, y) (a, b)) :
    Dynamics.SouthEastLE (opWSym θ L (x, y)) (a, b) := by
  simpa only [hfix.eq] using lemma8_isCompetitiveOn hθ hL hxy hab hse

/-- Proposition 5(2) (line 956). -/
theorem proposition5_part2 {θ L a b x y : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hab : (a, b) ∈ R2Pos) (hfix : IsFixedPt (opWSym θ L) (a, b)) (hxy : (x, y) ∈ R2Pos)
    (hse : Dynamics.SouthEastLE (a, b) (x, y)) :
    Dynamics.SouthEastLE (a, b) (opWSym θ L (x, y)) := by
  simpa only [hfix.eq] using lemma8_isCompetitiveOn hθ hL hab hxy hse

/-- Proposition 5(3a) (lines 959–960). -/
theorem proposition5_part3a {θ L a b x y : ℝ} (hθ : 1 ≤ θ) (hL : 0 < L)
    (hab : (a, b) ∈ R2Pos) (hfix : IsFixedPt (opWSym θ L) (a, b)) (hxy : (x, y) ∈ R2Pos)
    (_hne : Dynamics.NorthEastLE (x, y) (a, b))
    (hlo : b - (θ + b) / (1 + a) * (a - x) ≤ y)
    (hhi : y ≤ b - (1 + b) / (θ + a) * (a - x)) :
    Dynamics.NorthEastLE (opWSym θ L (x, y)) (a, b) := by
  obtain ⟨A, B, hA, hB, hX, hY⟩ := opWSym_sub_fixedPt_factor (by linarith) hL hab hfix hxy
  rw [mem_r2Pos_iff] at hab
  rw [Dynamics.northEastLE_iff]
  have hd1 : b - y ≤ (θ + b) / (1 + a) * (a - x) := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 1 + a)] at hd1
  have hd2 : (1 + b) / (θ + a) * (a - x) ≤ b - y := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < θ + a)] at hd2
  have h1 : (θ + b) * (x - a) + (1 + a) * (b - y) ≤ 0 := by nlinarith
  have h2 : 0 ≤ (1 + b) * (x - a) + (θ + a) * (b - y) := by nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

private lemma opWSym_fixedPt_ge_one_setup {θ L a b x y : ℝ} (hθ : 1 ≤ θ) (hL : 0 < L)
    (hab : (a, b) ∈ R2Pos) (hfix : IsFixedPt (opWSym θ L) (a, b)) (hxy : (x, y) ∈ R2Pos) :
    0 < a ∧ 0 < b ∧ (1 + b) / (θ + a) ≤ (θ + b) / (1 + a) ∧
      ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
        (opWSym θ L (x, y)).1 - a = A * ((θ + b) * (x - a) + (1 + a) * (b - y)) ∧
        (opWSym θ L (x, y)).2 - b = -B * ((1 + b) * (x - a) + (θ + a) * (b - y)) := by
  have hθ0 : 0 < θ := by linarith
  obtain ⟨ha, hb⟩ := (mem_r2Pos_iff _).mp hab
  exact ⟨ha, hb, slope_ge_of_ge_one hθ0 hθ ha hb,
    opWSym_sub_fixedPt_factor hθ0 hL hab hfix hxy⟩

/-- Proposition 5(3b) (lines 961–963). -/
theorem proposition5_part3b {θ L a b x y : ℝ} (hθ : 1 ≤ θ) (hL : 0 < L)
    (hab : (a, b) ∈ R2Pos) (hfix : IsFixedPt (opWSym θ L) (a, b)) (hxy : (x, y) ∈ R2Pos)
    (hne : Dynamics.NorthEastLE (x, y) (a, b))
    (hlo : y ≤ b - (θ + b) / (1 + a) * (a - x)) :
    Dynamics.SouthEastLE (a, b) (opWSym θ L (x, y)) := by
  obtain ⟨ha, hb, hsl, A, B, hA, hB, hX, hY⟩ :=
    opWSym_fixedPt_ge_one_setup hθ hL hab hfix hxy
  rw [Dynamics.northEastLE_iff] at hne; rw [Dynamics.southEastLE_iff]
  have hd1 : (θ + b) / (1 + a) * (a - x) ≤ b - y := by linarith
  have hd2 : (1 + b) / (θ + a) * (a - x) ≤ b - y := by nlinarith [hne.1]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < 1 + a)] at hd1
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < θ + a)] at hd2
  have h1 : 0 ≤ (θ + b) * (x - a) + (1 + a) * (b - y) := by nlinarith
  have h2 : 0 ≤ (1 + b) * (x - a) + (θ + a) * (b - y) := by nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

/-- Proposition 5(3c) (lines 964–966). -/
theorem proposition5_part3c {θ L a b x y : ℝ} (hθ : 1 ≤ θ) (hL : 0 < L)
    (hab : (a, b) ∈ R2Pos) (hfix : IsFixedPt (opWSym θ L) (a, b)) (hxy : (x, y) ∈ R2Pos)
    (hne : Dynamics.NorthEastLE (x, y) (a, b))
    (hhi : b - (1 + b) / (θ + a) * (a - x) ≤ y) :
    Dynamics.SouthEastLE (opWSym θ L (x, y)) (a, b) := by
  obtain ⟨ha, hb, hsl, A, B, hA, hB, hX, hY⟩ :=
    opWSym_fixedPt_ge_one_setup hθ hL hab hfix hxy
  rw [Dynamics.northEastLE_iff] at hne; rw [Dynamics.southEastLE_iff]
  have hd2 : b - y ≤ (1 + b) / (θ + a) * (a - x) := by linarith
  have hd1 : b - y ≤ (θ + b) / (1 + a) * (a - x) := by nlinarith [hne.1]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 1 + a)] at hd1
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < θ + a)] at hd2
  have h1 : (θ + b) * (x - a) + (1 + a) * (b - y) ≤ 0 := by nlinarith
  have h2 : (1 + b) * (x - a) + (θ + a) * (b - y) ≤ 0 := by nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

/-- Proposition 5(3a') (lines 967–968). -/
theorem proposition5_part3a' {θ L a b x y : ℝ} (hθ : 1 ≤ θ) (hL : 0 < L)
    (hab : (a, b) ∈ R2Pos) (hfix : IsFixedPt (opWSym θ L) (a, b)) (hxy : (x, y) ∈ R2Pos)
    (_hne : Dynamics.NorthEastLE (a, b) (x, y))
    (hlo : b + (1 + b) / (θ + a) * (x - a) ≤ y)
    (hhi : y ≤ b + (θ + b) / (1 + a) * (x - a)) :
    Dynamics.NorthEastLE (a, b) (opWSym θ L (x, y)) := by
  obtain ⟨A, B, hA, hB, hX, hY⟩ := opWSym_sub_fixedPt_factor (by linarith) hL hab hfix hxy
  rw [mem_r2Pos_iff] at hab
  rw [Dynamics.northEastLE_iff]
  have hd1 : y - b ≤ (θ + b) / (1 + a) * (x - a) := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 1 + a)] at hd1
  have hd2 : (1 + b) / (θ + a) * (x - a) ≤ y - b := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < θ + a)] at hd2
  have h1 : 0 ≤ (θ + b) * (x - a) + (1 + a) * (b - y) := by nlinarith
  have h2 : (1 + b) * (x - a) + (θ + a) * (b - y) ≤ 0 := by nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

/-- Proposition 5(3b') (lines 969–971). -/
theorem proposition5_part3b' {θ L a b x y : ℝ} (hθ : 1 ≤ θ) (hL : 0 < L)
    (hab : (a, b) ∈ R2Pos) (hfix : IsFixedPt (opWSym θ L) (a, b)) (hxy : (x, y) ∈ R2Pos)
    (hne : Dynamics.NorthEastLE (a, b) (x, y))
    (hlo : y ≤ b + (1 + b) / (θ + a) * (x - a)) :
    Dynamics.SouthEastLE (a, b) (opWSym θ L (x, y)) := by
  obtain ⟨ha, hb, hsl, A, B, hA, hB, hX, hY⟩ :=
    opWSym_fixedPt_ge_one_setup hθ hL hab hfix hxy
  rw [Dynamics.northEastLE_iff] at hne; rw [Dynamics.southEastLE_iff]
  have hd2 : y - b ≤ (1 + b) / (θ + a) * (x - a) := by linarith
  have hd1 : y - b ≤ (θ + b) / (1 + a) * (x - a) := by nlinarith [hne.1]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 1 + a)] at hd1
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < θ + a)] at hd2
  have h1 : 0 ≤ (θ + b) * (x - a) + (1 + a) * (b - y) := by nlinarith
  have h2 : 0 ≤ (1 + b) * (x - a) + (θ + a) * (b - y) := by nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

/-- Proposition 5(3c') (lines 972–974). -/
theorem proposition5_part3c' {θ L a b x y : ℝ} (hθ : 1 ≤ θ) (hL : 0 < L)
    (hab : (a, b) ∈ R2Pos) (hfix : IsFixedPt (opWSym θ L) (a, b)) (hxy : (x, y) ∈ R2Pos)
    (hne : Dynamics.NorthEastLE (a, b) (x, y))
    (hhi : b + (θ + b) / (1 + a) * (x - a) ≤ y) :
    Dynamics.SouthEastLE (opWSym θ L (x, y)) (a, b) := by
  obtain ⟨ha, hb, hsl, A, B, hA, hB, hX, hY⟩ :=
    opWSym_fixedPt_ge_one_setup hθ hL hab hfix hxy
  rw [Dynamics.northEastLE_iff] at hne; rw [Dynamics.southEastLE_iff]
  have hd1 : (θ + b) / (1 + a) * (x - a) ≤ y - b := by linarith
  have hd2 : (1 + b) / (θ + a) * (x - a) ≤ y - b := by nlinarith [hne.1]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < 1 + a)] at hd1
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < θ + a)] at hd2
  have h1 : (θ + b) * (x - a) + (1 + a) * (b - y) ≤ 0 := by nlinarith
  have h2 : (1 + b) * (x - a) + (θ + a) * (b - y) ≤ 0 := by nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

/-- Proposition 5(4a) (lines 978–979). -/
theorem proposition5_part4a {θ L a b x y : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hL : 0 < L)
    (hab : (a, b) ∈ R2Pos) (hfix : IsFixedPt (opWSym θ L) (a, b)) (hxy : (x, y) ∈ R2Pos)
    (_hne : Dynamics.NorthEastLE (x, y) (a, b))
    (hlo : b - (1 + b) / (θ + a) * (a - x) ≤ y)
    (hhi : y ≤ b - (θ + b) / (1 + a) * (a - x)) :
    Dynamics.NorthEastLE (a, b) (opWSym θ L (x, y)) := by
  obtain ⟨A, B, hA, hB, hX, hY⟩ := opWSym_sub_fixedPt_factor hθ0 hL hab hfix hxy
  rw [mem_r2Pos_iff] at hab
  rw [Dynamics.northEastLE_iff]
  have hd1 : (θ + b) / (1 + a) * (a - x) ≤ b - y := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < 1 + a)] at hd1
  have hd2 : b - y ≤ (1 + b) / (θ + a) * (a - x) := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < θ + a)] at hd2
  have h1 : 0 ≤ (θ + b) * (x - a) + (1 + a) * (b - y) := by nlinarith
  have h2 : (1 + b) * (x - a) + (θ + a) * (b - y) ≤ 0 := by nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

private lemma opWSym_fixedPt_lt_one_setup {θ L a b x y : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hL : 0 < L) (hab : (a, b) ∈ R2Pos) (hfix : IsFixedPt (opWSym θ L) (a, b))
    (hxy : (x, y) ∈ R2Pos) :
    0 < a ∧ 0 < b ∧ (θ + b) / (1 + a) < (1 + b) / (θ + a) ∧
      ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
        (opWSym θ L (x, y)).1 - a = A * ((θ + b) * (x - a) + (1 + a) * (b - y)) ∧
        (opWSym θ L (x, y)).2 - b = -B * ((1 + b) * (x - a) + (θ + a) * (b - y)) := by
  obtain ⟨ha, hb⟩ := (mem_r2Pos_iff _).mp hab
  exact ⟨ha, hb, slope_lt_of_lt_one hθ0 hθ1 ha hb,
    opWSym_sub_fixedPt_factor hθ0 hL hab hfix hxy⟩

/-- Proposition 5(4b) (lines 980–982). -/
theorem proposition5_part4b {θ L a b x y : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hL : 0 < L)
    (hab : (a, b) ∈ R2Pos) (hfix : IsFixedPt (opWSym θ L) (a, b)) (hxy : (x, y) ∈ R2Pos)
    (hne : Dynamics.NorthEastLE (x, y) (a, b))
    (hlo : y ≤ b - (1 + b) / (θ + a) * (a - x)) :
    Dynamics.SouthEastLE (a, b) (opWSym θ L (x, y)) := by
  obtain ⟨ha, hb, hsl, A, B, hA, hB, hX, hY⟩ :=
    opWSym_fixedPt_lt_one_setup hθ0 hθ1 hL hab hfix hxy
  rw [Dynamics.northEastLE_iff] at hne; rw [Dynamics.southEastLE_iff]
  have hd2 : (1 + b) / (θ + a) * (a - x) ≤ b - y := by linarith
  have hd1 : (θ + b) / (1 + a) * (a - x) ≤ b - y := by nlinarith [hne.1]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < 1 + a)] at hd1
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < θ + a)] at hd2
  have h1 : 0 ≤ (θ + b) * (x - a) + (1 + a) * (b - y) := by nlinarith
  have h2 : 0 ≤ (1 + b) * (x - a) + (θ + a) * (b - y) := by nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

/-- Proposition 5(4c) (lines 983–985). -/
theorem proposition5_part4c {θ L a b x y : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hL : 0 < L)
    (hab : (a, b) ∈ R2Pos) (hfix : IsFixedPt (opWSym θ L) (a, b)) (hxy : (x, y) ∈ R2Pos)
    (hne : Dynamics.NorthEastLE (x, y) (a, b))
    (hhi : b - (θ + b) / (1 + a) * (a - x) ≤ y) :
    Dynamics.SouthEastLE (opWSym θ L (x, y)) (a, b) := by
  obtain ⟨ha, hb, hsl, A, B, hA, hB, hX, hY⟩ :=
    opWSym_fixedPt_lt_one_setup hθ0 hθ1 hL hab hfix hxy
  rw [Dynamics.northEastLE_iff] at hne; rw [Dynamics.southEastLE_iff]
  have hd1 : b - y ≤ (θ + b) / (1 + a) * (a - x) := by linarith
  have hd2 : b - y ≤ (1 + b) / (θ + a) * (a - x) := by nlinarith [hne.1]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 1 + a)] at hd1
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < θ + a)] at hd2
  have h1 : (θ + b) * (x - a) + (1 + a) * (b - y) ≤ 0 := by nlinarith
  have h2 : (1 + b) * (x - a) + (θ + a) * (b - y) ≤ 0 := by nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

/-- Proposition 5(4a') (lines 986–987). -/
theorem proposition5_part4a' {θ L a b x y : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hL : 0 < L)
    (hab : (a, b) ∈ R2Pos) (hfix : IsFixedPt (opWSym θ L) (a, b)) (hxy : (x, y) ∈ R2Pos)
    (_hne : Dynamics.NorthEastLE (a, b) (x, y))
    (hlo : b + (θ + b) / (1 + a) * (x - a) ≤ y)
    (hhi : y ≤ b + (1 + b) / (θ + a) * (x - a)) :
    Dynamics.NorthEastLE (opWSym θ L (x, y)) (a, b) := by
  obtain ⟨A, B, hA, hB, hX, hY⟩ := opWSym_sub_fixedPt_factor hθ0 hL hab hfix hxy
  rw [mem_r2Pos_iff] at hab
  rw [Dynamics.northEastLE_iff]
  have hd1 : (θ + b) / (1 + a) * (x - a) ≤ y - b := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < 1 + a)] at hd1
  have hd2 : y - b ≤ (1 + b) / (θ + a) * (x - a) := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < θ + a)] at hd2
  have h1 : (θ + b) * (x - a) + (1 + a) * (b - y) ≤ 0 := by nlinarith
  have h2 : 0 ≤ (1 + b) * (x - a) + (θ + a) * (b - y) := by nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

/-- Proposition 5(4b') (lines 988–990). -/
theorem proposition5_part4b' {θ L a b x y : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hL : 0 < L)
    (hab : (a, b) ∈ R2Pos) (hfix : IsFixedPt (opWSym θ L) (a, b)) (hxy : (x, y) ∈ R2Pos)
    (hne : Dynamics.NorthEastLE (a, b) (x, y))
    (hlo : y ≤ b + (θ + b) / (1 + a) * (x - a)) :
    Dynamics.SouthEastLE (a, b) (opWSym θ L (x, y)) := by
  obtain ⟨ha, hb, hsl, A, B, hA, hB, hX, hY⟩ :=
    opWSym_fixedPt_lt_one_setup hθ0 hθ1 hL hab hfix hxy
  rw [Dynamics.northEastLE_iff] at hne; rw [Dynamics.southEastLE_iff]
  have hd1 : y - b ≤ (θ + b) / (1 + a) * (x - a) := by linarith
  have hd2 : y - b ≤ (1 + b) / (θ + a) * (x - a) := by nlinarith [hne.1]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 1 + a)] at hd1
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < θ + a)] at hd2
  have h1 : 0 ≤ (θ + b) * (x - a) + (1 + a) * (b - y) := by nlinarith
  have h2 : 0 ≤ (1 + b) * (x - a) + (θ + a) * (b - y) := by nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

/-- Proposition 5(4c') (lines 991–993). -/
theorem proposition5_part4c' {θ L a b x y : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hL : 0 < L)
    (hab : (a, b) ∈ R2Pos) (hfix : IsFixedPt (opWSym θ L) (a, b)) (hxy : (x, y) ∈ R2Pos)
    (hne : Dynamics.NorthEastLE (a, b) (x, y))
    (hhi : b + (1 + b) / (θ + a) * (x - a) ≤ y) :
    Dynamics.SouthEastLE (opWSym θ L (x, y)) (a, b) := by
  obtain ⟨ha, hb, hsl, A, B, hA, hB, hX, hY⟩ :=
    opWSym_fixedPt_lt_one_setup hθ0 hθ1 hL hab hfix hxy
  rw [Dynamics.northEastLE_iff] at hne; rw [Dynamics.southEastLE_iff]
  have hd2 : (1 + b) / (θ + a) * (x - a) ≤ y - b := by linarith
  have hd1 : (θ + b) / (1 + a) * (x - a) ≤ y - b := by nlinarith [hne.1]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < 1 + a)] at hd1
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < θ + a)] at hd2
  have h1 : (θ + b) * (x - a) + (1 + a) * (b - y) ≤ 0 := by nlinarith
  have h2 : (1 + b) * (x - a) + (θ + a) * (b - y) ≤ 0 := by nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

end Lemma8AndProposition5

end Papers.arxiv_2402_15479
