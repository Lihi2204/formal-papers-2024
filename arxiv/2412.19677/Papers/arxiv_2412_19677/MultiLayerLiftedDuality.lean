module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Deep ReLU networks --
   injectivity capacity upper bounds", arXiv:2412.19677 (v1), https://arxiv.org/abs/2412.19677v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19677.MultiLayerRandomDuality
public import Papers.arxiv_2412_19677.LagrangianDuality
public import Papers.arxiv_2412_19677.LiftedRandomDuality
import Mathlib.Probability.Moments.IntegrableExpMul

/-!
# Multi-Layer Partially Lifted Random Duality Comparison and Asymptotic Injectivity

Formalizes the `(d + 2)`-layer partially lifted constant-radius slice minimax functionals
`fRpLiftedMultiAtRBall` and `fRdLiftedMultiAtRBall`, dual potentials `liftedDualPotMulti` and
`phiBar0_MultiScaledBall`, slice compactness, Lipschitz regularity, MGF integrability, lifted
Gordon comparison, and multi-radius grid bridge to typical injectivity from Mihailo Stojnic,
*"Deep ReLU networks -- injectivity capacity upper bounds"*, `arXiv:2412.19677v1` (Section 4.2).

## Source Correspondence

- `fRpLiftedMultiAtRBall`, `fRdLiftedMultiAtRBall`, `liftedDualPotMulti`,
  `phiBar0_MultiScaledBall`: Multi-layer `(eq:plta16)` and `(eq:plhrd6)`.
- `integral_exp_neg_fRpLiftedMultiAtRBall_le`,
  `isTypicallyInjectiveByMode_multi_of_phiBar0_MultiScaledBall_pos`: Multi-layer Theorem 2.
-/

namespace Papers.arxiv_2412_19677

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology Matrix

/-! ### Part 1: Slice Functionals, Potentials, Compactness, and Nonnegativity -/

public section

/-- Ball-regularized `(d + 2)`-layer partially lifted primal minimax objective at fixed active
hidden-layer norms `Rslice`. -/
noncomputable def fRpLiftedMultiAtRBall (mode : InjectivityMode) {d : ℕ} (R : Fin (d + 2) → ℝ)
    (dims : Fin (d + 3) → ℕ)
    (W : (l : Fin (d + 2)) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ)
    (Rslice : Fin (d + 1) → ℝ) : ℝ :=
  sInf {v : ℝ | ∃ s : (j : Fin (d + 3)) → Fin (dims j) → ℝ, euclNorm (s 0) = 1 ∧
    (∀ j : Fin (d + 2), euclNorm (s j.succ) ≤ R j * √(dims 0 : ℝ) ^ (j.val + 1)) ∧
    (∀ i : Fin (d + 1), euclNorm (reluVec (s i.castSucc.succ)) = Rslice i) ∧
    fInj mode (dims 0) (s (Fin.last (d + 2))) < 0 ∧
    v = sSup {w : ℝ | ∃ y ∈ innerSetMulti dims, w = phiRpMulti dims W s y}}

/-- Unfolding lemma for `fRpLiftedMultiAtRBall`. -/
theorem fRpLiftedMultiAtRBall_def (mode : InjectivityMode) {d : ℕ} (R : Fin (d + 2) → ℝ)
    (dims : Fin (d + 3) → ℕ)
    (W : (l : Fin (d + 2)) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ)
    (Rslice : Fin (d + 1) → ℝ) : fRpLiftedMultiAtRBall mode R dims W Rslice =
      sInf {v : ℝ | ∃ s : (j : Fin (d + 3)) → Fin (dims j) → ℝ, euclNorm (s 0) = 1 ∧
        (∀ j : Fin (d + 2), euclNorm (s j.succ) ≤ R j * √(dims 0 : ℝ) ^ (j.val + 1)) ∧
        (∀ i : Fin (d + 1), euclNorm (reluVec (s i.castSucc.succ)) = Rslice i) ∧
        fInj mode (dims 0) (s (Fin.last (d + 2))) < 0 ∧
        v = sSup {w : ℝ | ∃ y ∈ innerSetMulti dims, w = phiRpMulti dims W s y}} := by
  unfold fRpLiftedMultiAtRBall; rfl

/-- Ball-regularized `(d + 2)`-layer partially lifted random dual minimax objective at fixed
active hidden-layer norms `Rslice`. -/
noncomputable def fRdLiftedMultiAtRBall (mode : InjectivityMode) {d : ℕ} (R : Fin (d + 2) → ℝ)
    (dims : Fin (d + 3) → ℕ) (G : GaussianDualMulti dims) (Rslice : Fin (d + 1) → ℝ) : ℝ :=
  sInf {v : ℝ | ∃ s : (j : Fin (d + 3)) → Fin (dims j) → ℝ, euclNorm (s 0) = 1 ∧
    (∀ j : Fin (d + 2), euclNorm (s j.succ) ≤ R j * √(dims 0 : ℝ) ^ (j.val + 1)) ∧
    (∀ i : Fin (d + 1), euclNorm (reluVec (s i.castSucc.succ)) = Rslice i) ∧
    fInj mode (dims 0) (s (Fin.last (d + 2))) < 0 ∧
    v = sSup {w : ℝ | ∃ y ∈ innerSetMulti dims, w = phiRdMulti dims G s y}}

/-- Unfolding lemma for `fRdLiftedMultiAtRBall`. -/
theorem fRdLiftedMultiAtRBall_def (mode : InjectivityMode) {d : ℕ} (R : Fin (d + 2) → ℝ)
    (dims : Fin (d + 3) → ℕ) (G : GaussianDualMulti dims) (Rslice : Fin (d + 1) → ℝ) :
    fRdLiftedMultiAtRBall mode R dims G Rslice =
      sInf {v : ℝ | ∃ s : (j : Fin (d + 3)) → Fin (dims j) → ℝ, euclNorm (s 0) = 1 ∧
        (∀ j : Fin (d + 2), euclNorm (s j.succ) ≤ R j * √(dims 0 : ℝ) ^ (j.val + 1)) ∧
        (∀ i : Fin (d + 1), euclNorm (reluVec (s i.castSucc.succ)) = Rslice i) ∧
        fInj mode (dims 0) (s (Fin.last (d + 2))) < 0 ∧
        v = sSup {w : ℝ | ∃ y ∈ innerSetMulti dims, w = phiRdMulti dims G s y}} := by
  unfold fRdLiftedMultiAtRBall; rfl

/-- Finite-`n` `(d + 2)`-layer partially lifted dual potential under proportional scaling. -/
noncomputable def liftedDualPotMulti (mode : InjectivityMode) {d : ℕ} (R : Fin (d + 2) → ℝ)
    (c₃ : ℝ) (rHid : Fin (d + 1) → ℝ) (m : ℕ → Fin (d + 3) → ℕ) (n : ℕ) : ℝ :=
  (c₃ / 2) * (1 + ∑ i : Fin (d + 1), rHid i ^ 2) - (c₃ * (n : ℝ))⁻¹ * Real.log (∫ G,
    Real.exp (-c₃ * √(n : ℝ) * fRdLiftedMultiAtRBall mode R (m n) G
      (fun i ↦ rHid i * √(n : ℝ) ^ (i.val + 1))) ∂(gaussianDualMultiMeasure (m n)))

/-- Unfolding lemma for `liftedDualPotMulti`. -/
theorem liftedDualPotMulti_def (mode : InjectivityMode) {d : ℕ} (R : Fin (d + 2) → ℝ)
    (c₃ : ℝ) (rHid : Fin (d + 1) → ℝ) (m : ℕ → Fin (d + 3) → ℕ) (n : ℕ) :
    liftedDualPotMulti mode R c₃ rHid m n = (c₃ / 2) * (1 + ∑ i : Fin (d + 1), rHid i ^ 2) -
      (c₃ * (n : ℝ))⁻¹ * Real.log (∫ G, Real.exp (-c₃ * √(n : ℝ) * fRdLiftedMultiAtRBall mode R
        (m n) G (fun i ↦ rHid i * √(n : ℝ) ^ (i.val + 1))) ∂(gaussianDualMultiMeasure (m n))) :=
  by unfold liftedDualPotMulti; rfl

/-- Asymptotic `(d + 2)`-layer partially lifted random dual potential `φ̄₀(c₃)` over
normalized hidden-layer radii `0 < r_i ≤ R_i`. -/
noncomputable def phiBar0_MultiScaledBall (mode : InjectivityMode) {d : ℕ}
    (R : Fin (d + 2) → ℝ) (m : ℕ → Fin (d + 3) → ℕ) (c₃ : ℝ) : ℝ :=
  sInf {val : ℝ | ∃ rHid : Fin (d + 1) → ℝ, (∀ i, 0 < rHid i ∧ rHid i ≤ R i.castSucc) ∧
    val = limUnder atTop (liftedDualPotMulti mode R c₃ rHid m)}

/-- Unfolding lemma for `phiBar0_MultiScaledBall`. -/
theorem phiBar0_MultiScaledBall_def (mode : InjectivityMode) {d : ℕ} (R : Fin (d + 2) → ℝ)
    (m : ℕ → Fin (d + 3) → ℕ) (c₃ : ℝ) : phiBar0_MultiScaledBall mode R m c₃ =
      sInf {val : ℝ | ∃ rHid : Fin (d + 1) → ℝ, (∀ i, 0 < rHid i ∧ rHid i ≤ R i.castSucc) ∧
        val = limUnder atTop (liftedDualPotMulti mode R c₃ rHid m)} := by
  unfold phiBar0_MultiScaledBall; rfl

/-- Constant-active-radii slice of `outerSetMulti` for `(d + 2)`-layer lifted Gordon comparison.
-/
def sliceSetMulti (mode : InjectivityMode) {d : ℕ} (R : Fin (d + 2) → ℝ)
    (dims : Fin (d + 3) → ℕ) (Rslice : Fin (d + 1) → ℝ) :
    Set ((j : Fin (d + 3)) → Fin (dims j) → ℝ) :=
  {s | euclNorm (s 0) = 1 ∧
    (∀ j : Fin (d + 2), euclNorm (s j.succ) ≤ R j * √(dims 0 : ℝ) ^ (j.val + 1)) ∧
    (∀ i : Fin (d + 1), euclNorm (reluVec (s i.castSucc.succ)) = Rslice i) ∧
    fInj mode (dims 0) (s (Fin.last (d + 2))) < 0}

/-- Membership characterization for `sliceSetMulti`. -/
theorem mem_sliceSetMulti_iff (mode : InjectivityMode) {d : ℕ} (R : Fin (d + 2) → ℝ)
    (dims : Fin (d + 3) → ℕ) (Rslice : Fin (d + 1) → ℝ)
    (s : (j : Fin (d + 3)) → Fin (dims j) → ℝ) :
    s ∈ sliceSetMulti mode R dims Rslice ↔ euclNorm (s 0) = 1 ∧
      (∀ j : Fin (d + 2), euclNorm (s j.succ) ≤ R j * √(dims 0 : ℝ) ^ (j.val + 1)) ∧
      (∀ i : Fin (d + 1), euclNorm (reluVec (s i.castSucc.succ)) = Rslice i) ∧
      fInj mode (dims 0) (s (Fin.last (d + 2))) < 0 := Iff.rfl

/-- Compactness and nonemptiness of `sliceSetMulti mode R dims Rslice`. -/
theorem sliceMulti_compact_nonempty (mode : InjectivityMode) {d : ℕ} {R : Fin (d + 2) → ℝ}
    (hR_last : 0 ≤ R (Fin.last (d + 1))) (dims : Fin (d + 3) → ℕ) [∀ j, NeZero (dims j)]
    {Rslice : Fin (d + 1) → ℝ} (hRs_nn : ∀ i, 0 ≤ Rslice i)
    (hRs_le : ∀ i, Rslice i ≤ R i.castSucc * √(dims 0 : ℝ) ^ (i.val + 1)) :
    CompactSpace ↥(sliceSetMulti mode R dims Rslice) ∧
      Nonempty ↥(sliceSetMulti mode R dims Rslice) := by
  have hsn : 0 < √(dims 0 : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos (dims 0)))
  obtain ⟨hc, _⟩ := outerMulti_compact_nonempty mode (Fin.lastCases hR_last fun i ↦
    nonneg_of_mul_nonneg_left ((hRs_nn i).trans (hRs_le i)) (pow_pos hsn _)) dims
  have hsub : sliceSetMulti mode R dims Rslice = outerSetMulti mode R dims ∩
      ⋂ i : Fin (d + 1), {s | euclNorm (reluVec (s i.castSucc.succ)) = Rslice i} := by
    ext s; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      mem_sliceSetMulti_iff, mem_outerSetMulti_iff]; tauto
  let s₀ : (j : Fin (d + 3)) → Fin (dims j) → ℝ :=
    Fin.cases ((1 : ℝ) • Pi.single 0 1) (Fin.lastCases 0 fun i ↦ Rslice i • Pi.single 0 1)
  have hrv (i : Fin (d + 1)) : reluVec (s₀ i.castSucc.succ) = s₀ i.castSucc.succ := by
    ext k; simp only [s₀, Fin.cases_succ, Fin.lastCases_castSucc, reluVec_apply, Pi.smul_apply,
      smul_eq_mul]
    exact relu_of_nonneg (mul_nonneg (hRs_nn i) (by by_cases hk : k = 0 <;> simp [hk]))
  refine ⟨isCompact_iff_compactSpace.mp (hsub ▸ (isCompact_iff_compactSpace.mpr hc).inter_right
    (isClosed_iInter fun i ↦ isClosed_eq ((continuous_euclNorm _).comp
      ((continuous_reluVec _).comp (continuous_apply _))) continuous_const)),
    ⟨⟨s₀, (mem_sliceSetMulti_iff _ _ _ _ _).mpr ⟨euclNorm_single_eq zero_le_one,
      Fin.lastCases (by
        change euclNorm (s₀ (Fin.last (d + 1)).succ) ≤ _
        simp only [s₀, Fin.cases_succ, Fin.lastCases_last, euclNorm_zero]
        exact mul_nonneg hR_last (pow_nonneg hsn.le _))
        fun i ↦ by simpa [s₀, euclNorm_single_eq (hRs_nn i)] using hRs_le i,
      fun i ↦ by rw [hrv i]; simpa [s₀] using euclNorm_single_eq (hRs_nn i), by
        change fInj mode (dims 0) (s₀ (Fin.last (d + 1)).succ) < 0
        simp only [s₀, Fin.cases_succ, Fin.lastCases_last]; exact fInj_zero_lt_zero mode _ _⟩⟩⟩⟩

/-- Nonnegativity `0 ≤ fRpLiftedMultiAtRBall mode R dims W Rslice` for positive dimensions. -/
theorem fRpLiftedMultiAtRBall_nonneg (mode : InjectivityMode) {d : ℕ} {R : Fin (d + 2) → ℝ}
    (hR_last : 0 ≤ R (Fin.last (d + 1))) (dims : Fin (d + 3) → ℕ) [∀ j, NeZero (dims j)]
    {Rslice : Fin (d + 1) → ℝ} (hRs_nn : ∀ i, 0 ≤ Rslice i)
    (hRs_le : ∀ i, Rslice i ≤ R i.castSucc * √(dims 0 : ℝ) ^ (i.val + 1))
    (W : (l : Fin (d + 2)) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ) :
    0 ≤ fRpLiftedMultiAtRBall mode R dims W Rslice := by
  obtain ⟨_, ⟨⟨s₀, hs₀⟩⟩⟩ := sliceMulti_compact_nonempty mode hR_last dims hRs_nn hRs_le
  rw [mem_sliceSetMulti_iff] at hs₀; rw [fRpLiftedMultiAtRBall_def]
  exact le_csInf ⟨_, s₀, hs₀.1, hs₀.2.1, hs₀.2.2.1, hs₀.2.2.2, rfl⟩ fun v ⟨s, _, _, _, _, h⟩ ↦
    by simp only [h, mem_innerSetMulti_iff, sSup_phiRpMulti_eq]
       exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (euclNorm_nonneg _)

end

/-! ### Part 2: Measurability, Lipschitz Regularity, MGF Integrability, and Lifted Gordon -/

private def liftedLayerIn {d : ℕ} {dims : Fin (d + 3) → ℕ}
    (s : (j : Fin (d + 3)) → Fin (dims j) → ℝ) (l : Fin (d + 2)) : Fin (dims l.castSucc) → ℝ :=
  if l.val = 0 then s l.castSucc else reluVec (s l.castSucc)

private noncomputable def liftedLayerScale (n : ℕ) {d : ℕ} (l : Fin (d + 2)) : ℝ :=
  ((√(n : ℝ))⁻¹) ^ l.val

private noncomputable def liftedPrimalCoeff {d : ℕ} {dims : Fin (d + 3) → ℕ}
    (s : (j : Fin (d + 3)) → Fin (dims j) → ℝ) (y : (l : Fin (d + 2)) → Fin (dims l.succ) → ℝ)
    (a : PrimalMultiIdx dims) : ℝ := layerReluPrimalCoeff (liftedLayerIn s a.1) (y a.1) a.2

private noncomputable def liftedDualCoeff {d : ℕ} {dims : Fin (d + 3) → ℕ}
    (s : (j : Fin (d + 3)) → Fin (dims j) → ℝ) (y : (l : Fin (d + 2)) → Fin (dims l.succ) → ℝ) :
    DualMultiIdx dims → ℝ :=
  Sum.elim (fun p ↦ layerReluDualCoeff (liftedLayerScale (dims 0) p.1) (liftedLayerIn s p.1)
    (y p.1) (.inl p.2)) (fun p ↦ layerReluDualCoeff (liftedLayerScale (dims 0) p.1)
    (liftedLayerIn s p.1) (y p.1) (.inr p.2))

private lemma sliceMulti_rHid_compact_nonempty (mode : InjectivityMode) {d : ℕ}
    {R : Fin (d + 2) → ℝ} (hR_last : 0 ≤ R (Fin.last (d + 1))) {rHid : Fin (d + 1) → ℝ}
    (hr_nn : ∀ i, 0 ≤ rHid i) (hr_le : ∀ i, rHid i ≤ R i.castSucc)
    (dims : Fin (d + 3) → ℕ) [∀ j, NeZero (dims j)] :
    CompactSpace ↥(sliceSetMulti mode R dims (fun i ↦ rHid i * √(dims 0 : ℝ) ^ (i.val + 1))) ∧
      Nonempty ↥(sliceSetMulti mode R dims (fun i ↦ rHid i * √(dims 0 : ℝ) ^ (i.val + 1))) :=
  sliceMulti_compact_nonempty mode hR_last dims (fun i ↦ mul_nonneg (hr_nn i) (by positivity))
    fun i ↦ mul_le_mul_of_nonneg_right (hr_le i) (by positivity)

private lemma sInf_sSup_slice_eq (mode : InjectivityMode) {d : ℕ} (R : Fin (d + 2) → ℝ)
    (dims : Fin (d + 3) → ℕ) (Rslice : Fin (d + 1) → ℝ)
    (Φ : ((j : Fin (d + 3)) → Fin (dims j) → ℝ) →
      ((l : Fin (d + 2)) → Fin (dims l.succ) → ℝ) → ℝ) :
    sInf {v : ℝ | ∃ s, euclNorm (s 0) = 1 ∧
      (∀ j : Fin (d + 2), euclNorm (s j.succ) ≤ R j * √(dims 0 : ℝ) ^ (j.val + 1)) ∧
      (∀ i : Fin (d + 1), euclNorm (reluVec (s i.castSucc.succ)) = Rslice i) ∧
      fInj mode (dims 0) (s (Fin.last (d + 2))) < 0 ∧
      v = sSup {w : ℝ | ∃ y ∈ innerSetMulti dims, w = Φ s y}} =
      ⨅ p : ↥(sliceSetMulti mode R dims Rslice), ⨆ q : ↥(innerSetMulti dims), Φ p.1 q.1 := by
  rw [← sInf_sSup_subtype_eq (sliceSetMulti mode R dims Rslice) (innerSetMulti dims) Φ]
  congr 1; ext v; simp only [Set.mem_ofPred_eq, mem_sliceSetMulti_iff, and_assoc]

private lemma fRpLiftedMultiAtRBall_primalMultiMeasEquiv_eq (mode : InjectivityMode) {d : ℕ}
    (R : Fin (d + 2) → ℝ) (dims : Fin (d + 3) → ℕ) (Rslice : Fin (d + 1) → ℝ)
    (g : PrimalMultiIdx dims → ℝ) :
    fRpLiftedMultiAtRBall mode R dims (primalMultiMeasEquiv dims g) Rslice =
      (1 : ℝ) * ⨅ p : ↥(sliceSetMulti mode R dims Rslice), ⨆ q : ↥(innerSetMulti dims),
        ((∑ a, liftedPrimalCoeff p.1 q.1 a * g a) +
          -(∑ l : Fin (d + 2), ∑ i : Fin (dims l.succ), q.1 l i * p.1 l.succ i)) := by
  rw [one_mul, primalMultiMeasEquiv_apply, fRpLiftedMultiAtRBall_def, sInf_sSup_slice_eq]
  exact iInf_congr fun p ↦ iSup_congr fun q ↦ phiRpMulti_primalMultiOfFlat_eq p.1 q.1 g

private lemma fRdLiftedMultiAtRBall_dualMultiMeasEquiv_eq (mode : InjectivityMode) {d : ℕ}
    (R : Fin (d + 2) → ℝ) (dims : Fin (d + 3) → ℕ) (Rslice : Fin (d + 1) → ℝ)
    (h : DualMultiIdx dims → ℝ) :
    fRdLiftedMultiAtRBall mode R dims (dualMultiMeasEquiv dims h) Rslice =
      (1 : ℝ) * ⨅ p : ↥(sliceSetMulti mode R dims Rslice), ⨆ q : ↥(innerSetMulti dims),
        ((∑ b, liftedDualCoeff p.1 q.1 b * h b) +
          -(∑ l : Fin (d + 2), ∑ i : Fin (dims l.succ), q.1 l i * p.1 l.succ i)) := by
  rw [one_mul, dualMultiMeasEquiv_apply, fRdLiftedMultiAtRBall_def, sInf_sSup_slice_eq]
  exact iInf_congr fun p ↦ iSup_congr fun q ↦
    phiRdMulti_dualMultiOfFlat_eq ((mem_sliceSetMulti_iff mode R dims Rslice p.1).mp p.2).1 q.1 h

private lemma sum_dual_split_slice {d : ℕ} {dims : Fin (d + 3) → ℕ} (f : DualMultiIdx dims → ℝ)
    (g : (l : Fin (d + 2)) → Fin (dims l.succ) ⊕ Fin (dims l.castSucc) → ℝ)
    (hl : ∀ l i, f (.inl ⟨l, i⟩) = g l (.inl i)) (hr : ∀ l a, f (.inr ⟨l, a⟩) = g l (.inr a)) :
    (∑ b : DualMultiIdx dims, f b) =
      ∑ l : Fin (d + 2), ∑ u : Fin (dims l.succ) ⊕ Fin (dims l.castSucc), g l u := by
  rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ by
    simp [Fintype.sum_sum_type, hl l, hr l]

private lemma scale_mul_euclNorm_liftedLayerIn {d : ℕ} {R : Fin (d + 2) → ℝ}
    {rHid : Fin (d + 1) → ℝ} {dims : Fin (d + 3) → ℕ} [NeZero (dims 0)]
    {mode : InjectivityMode} {s : (j : Fin (d + 3)) → Fin (dims j) → ℝ}
    (hs : s ∈ sliceSetMulti mode R dims (fun i ↦ rHid i * √(dims 0 : ℝ) ^ (i.val + 1))) :
    liftedLayerScale (dims 0) (0 : Fin (d + 2)) * euclNorm (liftedLayerIn s (0 : Fin (d + 2))) = 1
      ∧ ∀ i : Fin (d + 1),
        liftedLayerScale (dims 0) i.succ * euclNorm (liftedLayerIn s i.succ) = rHid i := by
  have hm := (mem_sliceSetMulti_iff mode R dims _ s).mp hs
  have hsn : √(dims 0 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos _))).ne'
  refine ⟨by simp [liftedLayerScale, liftedLayerIn, hm.1], fun i ↦ ?_⟩
  simp only [liftedLayerScale, liftedLayerIn, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero,
    and_false, ↓reduceIte]
  rw [show i.succ.castSucc = i.castSucc.succ from rfl, hm.2.2.1 i, inv_pow]; field_simp [hsn]

private lemma sliceMulti_gordon_hypotheses (mode : InjectivityMode) {d : ℕ}
    (R : Fin (d + 2) → ℝ) (rHid : Fin (d + 1) → ℝ) (dims : Fin (d + 3) → ℕ) [NeZero (dims 0)] :
    let X := ↥(sliceSetMulti mode R dims (fun i ↦ rHid i * √(dims 0 : ℝ) ^ (i.val + 1)))
    let Y := ↥(innerSetMulti dims); let V := 1 + ∑ i : Fin (d + 1), rHid i ^ 2
    let A : X → Y → PrimalMultiIdx dims → ℝ := fun p q ↦ liftedPrimalCoeff p.1 q.1
    let B : X → Y → DualMultiIdx dims → ℝ := fun p q ↦ liftedDualCoeff p.1 q.1
    let det : X → Y → ℝ := fun p q ↦
      -(∑ l : Fin (d + 2), ∑ i : Fin (dims l.succ), q.1 l i * p.1 l.succ i)
    (∀ a, Continuous (Function.uncurry fun p q ↦ A p q a)) ∧
      (∀ b, Continuous (Function.uncurry fun p q ↦ B p q b)) ∧ Continuous (Function.uncurry det) ∧
      (∀ p p' : X, ∀ q q' : Y, (∑ b, B p q b * B p' q' b) - (∑ a, A p q a * A p' q' a) ≤ V) ∧
      (∀ p : X, ∀ q : Y, V ≤ (∑ b, B p q b ^ 2) - (∑ a, A p q a ^ 2)) ∧
      (∀ p : X, ∀ q q' : Y, ∑ b, (B p q b - B p q' b) ^ 2 ≤ ∑ a, (A p q a - A p q' a) ^ 2) ∧
      (∀ p : X, ∀ q : Y, ∑ a, A p q a ^ 2 ≤ V) ∧ (∀ p : X, ∀ q : Y, ∑ b, B p q b ^ 2 ≤ 2 * V) := by
  intro X Y V A B det; let c : Fin (d + 2) → ℝ := liftedLayerScale (dims 0)
  let dc (p : X) (q : Y) (l : Fin (d + 2)) := layerReluDualCoeff (c l) (liftedLayerIn p.1 l) (q.1 l)
  have hp (j) : Continuous (fun pq : X × Y ↦ pq.1.1 j) :=
    (continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)
  have hq (l) : Continuous (fun pq : X × Y ↦ pq.2.1 l) :=
    (continuous_apply l).comp (continuous_subtype_val.comp continuous_snd)
  have hIn (l : Fin (d + 2)) : Continuous (fun pq : X × Y ↦ liftedLayerIn pq.1.1 l) := by
    by_cases hl : l.val = 0 <;> simp only [liftedLayerIn, hl, ↓reduceIte]
    exacts [hp l.castSucc, (continuous_reluVec _).comp (hp l.castSucc)]
  have hqn (q : Y) (l) : euclNorm (q.1 l) = c l := (mem_innerSetMulti_iff dims q.1).mp q.2 l
  have hvar (p : X) : (∑ l, c l ^ 2 * euclNorm (liftedLayerIn p.1 l) ^ 2) = V := by
    obtain ⟨h0, hs⟩ := scale_mul_euclNorm_liftedLayerIn p.2
    rw [Fin.sum_univ_succ, ← mul_pow, h0, one_pow]
    exact congrArg (1 + ·) (Finset.sum_congr rfl fun i _ ↦ by rw [← mul_pow, hs i])
  refine ⟨fun ⟨l, ⟨i, k⟩⟩ ↦ by simp only [A, liftedPrimalCoeff, layerReluPrimalCoeff_apply]; exact
      ((continuous_apply i).comp (hq l)).mul ((continuous_apply k).comp (hIn l)), ?_,
    (continuous_finsetSum _ fun l _ ↦ continuous_finsetSum _ fun i _ ↦
      ((continuous_apply i).comp (hq l)).mul ((continuous_apply i).comp (hp l.succ))).neg,
    fun p p' q q' ↦ ?_, fun p q ↦ ?_, fun p q q' ↦ ?_, fun p q ↦ ?_, fun p q ↦ ?_⟩
  · rintro (⟨l, i⟩ | ⟨l, k⟩) <;> simp only [B, liftedDualCoeff, Sum.elim_inl, Sum.elim_inr,
      layerReluDualCoeff_def]
    exacts [((continuous_euclNorm _).comp (hIn l)).mul ((continuous_apply i).comp (hq l)),
      continuous_const.mul ((continuous_apply k).comp (hIn l))]
  · rw [sum_dual_split_slice (fun b ↦ B p q b * B p' q' b)
        (fun l u ↦ dc p q l u * dc p' q' l u) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl),
      Fintype.sum_sigma, ← Finset.sum_sub_distrib]
    refine (Finset.sum_le_sum fun l _ ↦ layerRelu_cov_sub_le _ _ (hqn q l) (hqn q' l)).trans_eq ?_
    obtain ⟨h0, hs⟩ := scale_mul_euclNorm_liftedLayerIn p.2
    obtain ⟨h0', hs'⟩ := scale_mul_euclNorm_liftedLayerIn p'.2
    simp_rw [show ∀ l : Fin (d + 2), c l ^ 2 * euclNorm (liftedLayerIn p.1 l) *
      euclNorm (liftedLayerIn p'.1 l) = (c l * euclNorm (liftedLayerIn p.1 l)) *
        (c l * euclNorm (liftedLayerIn p'.1 l)) from fun _ ↦ by ring]
    rw [Fin.sum_univ_succ, h0, h0', mul_one]
    exact congrArg (1 + ·) (Finset.sum_congr rfl fun i _ ↦ by rw [hs i, hs' i, sq])
  · rw [sum_dual_split_slice (fun b ↦ B p q b ^ 2) (fun l u ↦ dc p q l u ^ 2)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl),
      Fintype.sum_sigma, ← Finset.sum_sub_distrib, ← hvar p]
    exact le_of_eq (Finset.sum_congr rfl fun l _ ↦ by dsimp only [A, liftedPrimalCoeff]; rw [
      layerRelu_dual_var_eq _ (hqn q l), layerRelu_primal_var_eq _ (hqn q l)]; ring).symm
  · rw [Fintype.sum_sigma, sum_dual_split_slice (fun b ↦ (B p q b - B p q' b) ^ 2)
        (fun l u ↦ (dc p q l u - dc p q' l u) ^ 2) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)]
    exact Finset.sum_le_sum fun l _ ↦ le_of_eq (sub_eq_zero.mp
      (layerRelu_increment_sub_eq_zero_of_eq (liftedLayerIn p.1 l) (hqn q l) (hqn q' l)))
  · rw [Fintype.sum_sigma, ← hvar p]; dsimp only [A, liftedPrimalCoeff]
    exact le_of_eq (Finset.sum_congr rfl fun l _ ↦ layerRelu_primal_var_eq _ (hqn q l))
  · rw [sum_dual_split_slice (fun b ↦ B p q b ^ 2) (fun l u ↦ dc p q l u ^ 2)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl),
      ← hvar p, Finset.mul_sum]
    exact le_of_eq (Finset.sum_congr rfl fun l _ ↦ by
      rw [layerRelu_dual_var_eq _ (hqn q l), mul_assoc])

public section

/-- Measurability of `W ↦ fRpLiftedMultiAtRBall mode R dims W (fun i ↦ rHid i * √(dims 0)^(i+1))`.
-/
theorem measurable_fRpLiftedMultiAtRBall (mode : InjectivityMode) {d : ℕ}
    {R : Fin (d + 2) → ℝ} (hR_last : 0 ≤ R (Fin.last (d + 1)))
    {rHid : Fin (d + 1) → ℝ} (hr_nn : ∀ i, 0 ≤ rHid i) (hr_le : ∀ i, rHid i ≤ R i.castSucc)
    (dims : Fin (d + 3) → ℕ) [∀ j, NeZero (dims j)] :
    Measurable (fun W : (l : Fin (d + 2)) →
        Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ ↦
      fRpLiftedMultiAtRBall mode R dims W (fun i ↦ rHid i * √(dims 0 : ℝ) ^ (i.val + 1))) := by
  obtain ⟨_, _⟩ := sliceMulti_rHid_compact_nonempty mode hR_last hr_nn hr_le dims
  obtain ⟨_, _⟩ := innerMulti_compact_nonempty dims
  obtain ⟨_, _, hdet, _, _, _, hAbnd, _⟩ := sliceMulti_gordon_hypotheses mode R rHid dims
  refine measurable_of_flat_equiv (primalMultiMeasEquiv dims) ?_
  rw [show ((fun W : (l : Fin (d + 2)) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ ↦
      fRpLiftedMultiAtRBall mode R dims W (fun i ↦ rHid i * √(dims 0 : ℝ) ^ (i.val + 1))) ∘
      ⇑(primalMultiMeasEquiv dims)) = _ from
    funext (fRpLiftedMultiAtRBall_primalMultiMeasEquiv_eq mode R dims _)]
  exact continuous_scaled_iInf_iSup_flat
    (fun (p : ↥(sliceSetMulti mode R dims _)) (q : ↥(innerSetMulti dims)) ↦
      liftedPrimalCoeff p.1 q.1) _ hdet zero_le_one (by positivity) hAbnd

/-- Euclidean Lipschitz regularity of
`u ↦ fRdLiftedMultiAtRBall mode R dims (dualMultiOfFlat u.ofLp) Rslice`. -/
theorem lipschitzWith_fRdLiftedMultiAtRBall (mode : InjectivityMode) {d : ℕ}
    {R : Fin (d + 2) → ℝ} (hR_last : 0 ≤ R (Fin.last (d + 1)))
    {rHid : Fin (d + 1) → ℝ} (hr_nn : ∀ i, 0 ≤ rHid i) (hr_le : ∀ i, rHid i ≤ R i.castSucc)
    (dims : Fin (d + 3) → ℕ) [∀ j, NeZero (dims j)] :
    LipschitzWith (⟨√(2 * (1 + ∑ i : Fin (d + 1), rHid i ^ 2)), by positivity⟩ : ℝ≥0)
      (fun u : EuclideanSpace ℝ (DualMultiIdx dims) ↦
        fRdLiftedMultiAtRBall mode R dims (dualMultiOfFlat u.ofLp)
          (fun i ↦ rHid i * √(dims 0 : ℝ) ^ (i.val + 1))) := by
  obtain ⟨_, _⟩ := sliceMulti_rHid_compact_nonempty mode hR_last hr_nn hr_le dims
  obtain ⟨_, _⟩ := innerMulti_compact_nonempty dims
  obtain ⟨_, _, hdet, _, _, _, _, hBbnd⟩ := sliceMulti_gordon_hypotheses mode R rHid dims
  have hconst : (⟨1 * √(2 * (1 + ∑ i : Fin (d + 1), rHid i ^ 2)), by positivity⟩ : ℝ≥0) =
      ⟨√(2 * (1 + ∑ i : Fin (d + 1), rHid i ^ 2)), by positivity⟩ := by ext; simp
  rw [show (fun u : EuclideanSpace ℝ (DualMultiIdx dims) ↦ fRdLiftedMultiAtRBall mode R dims
      (dualMultiOfFlat u.ofLp) _) = _ from funext fun u ↦ by
      rw [← dualMultiMeasEquiv_apply dims u.ofLp, fRdLiftedMultiAtRBall_dualMultiMeasEquiv_eq],
    ← hconst]
  exact lipschitzWith_iInf_iSup_linear
    (fun (p : ↥(sliceSetMulti mode R dims _)) (q : ↥(innerSetMulti dims)) ↦
      liftedDualCoeff p.1 q.1) _ hdet zero_le_one (by positivity) hBbnd

/-- Integrability and strict positivity of the lifted dual MGF in `liftedDualPotMulti`. -/
theorem integrable_exp_neg_fRdLiftedMultiAtRBall (mode : InjectivityMode) {d : ℕ}
    {R : Fin (d + 2) → ℝ} (hR_last : 0 ≤ R (Fin.last (d + 1))) {c₃ : ℝ}
    {rHid : Fin (d + 1) → ℝ} (hr_nn : ∀ i, 0 ≤ rHid i) (hr_le : ∀ i, rHid i ≤ R i.castSucc)
    (dims : Fin (d + 3) → ℕ) [∀ j, NeZero (dims j)] :
    Integrable (fun G : GaussianDualMulti dims ↦ Real.exp (-c₃ * √(dims 0 : ℝ) *
        fRdLiftedMultiAtRBall mode R dims G (fun i ↦ rHid i * √(dims 0 : ℝ) ^ (i.val + 1))))
        (gaussianDualMultiMeasure dims) ∧
      0 < ∫ G : GaussianDualMulti dims, Real.exp (-c₃ * √(dims 0 : ℝ) *
          fRdLiftedMultiAtRBall mode R dims G (fun i ↦ rHid i * √(dims 0 : ℝ) ^ (i.val + 1)))
        ∂(gaussianDualMultiMeasure dims) := by
  let Rslice : Fin (d + 1) → ℝ := fun i ↦ rHid i * √(dims 0 : ℝ) ^ (i.val + 1)
  let f : (DualMultiIdx dims → ℝ) → ℝ :=
    fun h ↦ fRdLiftedMultiAtRBall mode R dims (dualMultiOfFlat h) Rslice
  let K : ℝ := √(2 * (1 + ∑ i : Fin (d + 1), rHid i ^ 2)); let c := c₃ * √(dims 0 : ℝ)
  have hlip := lipschitzWith_fRdLiftedMultiAtRBall mode hR_last hr_nn hr_le dims
  have hint_flat : Integrable (fun h ↦ Real.exp (-c * f h))
      (Measure.pi fun _ : DualMultiIdx dims ↦ gaussianReal 0 1) := by
    refine ((Integrable.fintype_prod (f := fun _ : DualMultiIdx dims ↦ fun x : ℝ ↦
      Real.exp (|c| * K * |x|)) fun _ ↦ integrable_exp_mul_abs (integrable_exp_mul_gaussianReal _)
      (integrable_exp_mul_gaussianReal _)).const_mul (Real.exp (|c| * |f 0|))).mono'
      (Real.continuous_exp.measurable.comp (measurable_const.mul
        (hlip.continuous.comp (PiLp.continuous_toLp 2 _)).measurable)).aestronglyMeasurable
      (ae_of_all _ fun h ↦ ?_)
    have hnorm : ‖WithLp.toLp 2 h‖ ≤ ∑ b, |h b| := (EuclideanSpace.norm_eq _).trans_le
      (Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, by
        simpa [Real.norm_eq_abs, sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg
          (s := Finset.univ) (f := fun b : DualMultiIdx dims ↦ |h b|) fun _ _ ↦ abs_nonneg _⟩)
    have h0 : |f h - f 0| ≤ K * ‖WithLp.toLp 2 h‖ := by
      have h1 := hlip.dist_le_mul (WithLp.toLp 2 h) (0 : EuclideanSpace ℝ (DualMultiIdx dims))
      rwa [Real.dist_eq, dist_zero_right] at h1
    have hbd : |f h| ≤ |f 0| + K * ∑ b, |h b| := by
      linarith [abs_sub_abs_le_abs_sub (f h) (f 0),
        mul_le_mul_of_nonneg_left hnorm (show 0 ≤ K by positivity)]
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_sum, ← Real.exp_add, Real.exp_le_exp]
    calc -c * f h ≤ |c| * |f h| := by rw [← abs_neg c, ← abs_mul]; exact le_abs_self _
      _ ≤ |c| * (|f 0| + K * ∑ b, |h b|) := mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
      _ = |c| * |f 0| + ∑ b, |c| * K * |h b| := by rw [mul_add, ← mul_assoc, Finset.mul_sum]
  have hint_G : Integrable (fun G : GaussianDualMulti dims ↦ Real.exp (-c₃ * √(dims 0 : ℝ) *
      fRdLiftedMultiAtRBall mode R dims G Rslice)) (gaussianDualMultiMeasure dims) := by
    refine ((measurePreserving_dualMultiMeasEquiv dims).integrable_comp_emb
      (dualMultiMeasEquiv dims).measurableEmbedding).mp
      (hint_flat.congr (Eventually.of_forall fun h ↦ ?_))
    dsimp [Function.comp_def, f, c]; rw [dualMultiMeasEquiv_apply]; congr 2; ring
  exact ⟨hint_G, (integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun _ ↦
    (Real.exp_pos _).le) hint_G).mpr (by rw [show Function.support _ = Set.univ from
      Set.eq_univ_iff_forall.mpr fun _ ↦ (Real.exp_pos _).ne']; simp)⟩

/-- **Multi-Layer Continuum Lifted Gordon MGF Comparison**:
`𝔼[exp(-c₃ √n f̄_{rp}^{ball})] ≤ exp(-c₃² n (1 + ∑ i, r_i²) / 2) 𝔼[exp(-c₃ √n f̄_{rd}^{ball})]`.
-/
theorem integral_exp_neg_fRpLiftedMultiAtRBall_le (mode : InjectivityMode) {d : ℕ}
    {R : Fin (d + 2) → ℝ} (hR_last : 0 ≤ R (Fin.last (d + 1))) {c₃ : ℝ} (hc₃ : 0 ≤ c₃)
    {rHid : Fin (d + 1) → ℝ} (hr_nn : ∀ i, 0 ≤ rHid i) (hr_le : ∀ i, rHid i ≤ R i.castSucc)
    (dims : Fin (d + 3) → ℕ) [∀ j, NeZero (dims j)] :
    ∫ W, Real.exp (-c₃ * √(dims 0 : ℝ) *
        fRpLiftedMultiAtRBall mode R dims W (fun i ↦ rHid i * √(dims 0 : ℝ) ^ (i.val + 1)))
        ∂(matrixChainMeasure dims (fun _ ↦ 1)) ≤
      Real.exp (-c₃ ^ 2 * (dims 0 : ℝ) * (1 + ∑ i : Fin (d + 1), rHid i ^ 2) / 2) *
        ∫ G, Real.exp (-c₃ * √(dims 0 : ℝ) *
          fRdLiftedMultiAtRBall mode R dims G (fun i ↦ rHid i * √(dims 0 : ℝ) ^ (i.val + 1)))
          ∂(gaussianDualMultiMeasure dims) := by
  let Rslice : Fin (d + 1) → ℝ := fun i ↦ rHid i * √(dims 0 : ℝ) ^ (i.val + 1)
  obtain ⟨_, _⟩ := sliceMulti_rHid_compact_nonempty mode hR_last hr_nn hr_le dims
  obtain ⟨_, _⟩ := innerMulti_compact_nonempty dims
  obtain ⟨hAc, hBc, hdet, hcov, hdiag, hrow, _, _⟩ := sliceMulti_gordon_hypotheses mode R rHid dims
  have hcmp := integral_exp_neg_scaled_le_mul_exp_of_gordon (primalMultiMeasEquiv dims)
    (dualMultiMeasEquiv dims) (measurePreserving_primalMultiMeasEquiv dims)
    (measurePreserving_dualMultiMeasEquiv dims) _ _ _ zero_le_one
    (1 + ∑ i : Fin (d + 1), rHid i ^ 2) (c₃ * √(dims 0 : ℝ)) (mul_nonneg hc₃ (Real.sqrt_nonneg _))
    (fun W ↦ fRpLiftedMultiAtRBall mode R dims W Rslice)
    (fun G ↦ fRdLiftedMultiAtRBall mode R dims G Rslice)
    (fRpLiftedMultiAtRBall_primalMultiMeasEquiv_eq mode R dims Rslice)
    (fRdLiftedMultiAtRBall_dualMultiMeasEquiv_eq mode R dims Rslice) hAc hBc hdet hcov hdiag hrow
  refine Eq.trans_le (integral_congr_ae (Eventually.of_forall fun _ ↦ congrArg Real.exp (by ring)))
    (hcmp.trans_eq (congrArg₂ (· * ·) (congrArg Real.exp (by
      rw [mul_one, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring))
      (integral_congr_ae (Eventually.of_forall fun _ ↦ congrArg Real.exp (by ring)))))

/-- Markov tail bound from `liftedDualPotMulti`: if `b ≤ liftedDualPotMulti mode R c₃ rHid m n`,
then `ℙ(f̄_{rp}^{ball}(r_i √n^{i+1}) ≤ a √n) ≤ exp(-c₃ (b - a) n)`. -/
theorem measureReal_fRpLiftedMultiAtRBall_le_of_liftedDualPotMulti (mode : InjectivityMode) {d : ℕ}
    {R : Fin (d + 2) → ℝ} (hR_last : 0 ≤ R (Fin.last (d + 1))) {c₃ : ℝ} (hc₃ : 0 < c₃)
    {rHid : Fin (d + 1) → ℝ} (hr_nn : ∀ i, 0 ≤ rHid i) (hr_le : ∀ i, rHid i ≤ R i.castSucc)
    {a b : ℝ} {m : ℕ → Fin (d + 3) → ℕ} {n : ℕ} (hn : 1 ≤ n) (hm0 : m n 0 = n)
    (hm_pos : ∀ j, 0 < m n j) (hb : b ≤ liftedDualPotMulti mode R c₃ rHid m n) :
    (matrixChainMeasure (m n) (fun _ ↦ 1)).real
        {W | fRpLiftedMultiAtRBall mode R (m n) W
          (fun i ↦ rHid i * √(n : ℝ) ^ (i.val + 1)) ≤ a * √(n : ℝ)} ≤
      Real.exp (-c₃ * (b - a) * (n : ℝ)) := by
  have : ∀ j, NeZero (m n j) := fun j ↦ ⟨(hm_pos j).ne'⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let μP := matrixChainMeasure (m n) (fun _ ↦ 1)
  let Rslice : Fin (d + 1) → ℝ := fun i ↦ rHid i * √(n : ℝ) ^ (i.val + 1)
  have hRs : (fun i : Fin (d + 1) ↦ rHid i * √(m n 0 : ℝ) ^ (i.val + 1)) = Rslice := by
    simp [Rslice, hm0]
  let F := fun W ↦ Real.exp (-c₃ * √(n : ℝ) * fRpLiftedMultiAtRBall mode R (m n) W Rslice)
  have hF_int : Integrable F μP := Integrable.of_bound (Real.continuous_exp.measurable.comp
    (measurable_const.mul (by
      simpa only [hm0] using
        measurable_fRpLiftedMultiAtRBall mode hR_last hr_nn hr_le (m n)))).aestronglyMeasurable 1
    (Eventually.of_forall fun W ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith [hc₃, Real.sqrt_nonneg (n : ℝ)])
        (hRs ▸ fRpLiftedMultiAtRBall_nonneg mode hR_last (m n) (fun i ↦ mul_nonneg (hr_nn i)
          (by positivity)) (fun i ↦ mul_le_mul_of_nonneg_right (hr_le i) (by positivity)) W))
  let t := Real.exp (-c₃ * a * (n : ℝ))
  let E := ∫ G, Real.exp (-c₃ * √(n : ℝ) * fRdLiftedMultiAtRBall mode R (m n) G Rslice)
    ∂(gaussianDualMultiMeasure (m n))
  have hgordon' : ∫ W, F W ∂μP ≤
      Real.exp (-c₃ ^ 2 * (n : ℝ) * (1 + ∑ i : Fin (d + 1), rHid i ^ 2) / 2) * E := by
    simpa [F, μP, E, hm0, hRs] using
      integral_exp_neg_fRpLiftedMultiAtRBall_le mode hR_last hc₃.le hr_nn hr_le (m n)
  have hlog_le : Real.log E ≤
      c₃ ^ 2 * (n : ℝ) * (1 + ∑ i : Fin (d + 1), rHid i ^ 2) / 2 - c₃ * b * (n : ℝ) := by
    rw [liftedDualPotMulti_def] at hb; have hcn : 0 < c₃ * (n : ℝ) := mul_pos hc₃ hn_pos
    linarith [(mul_le_mul_of_nonneg_left (show (c₃ * (n : ℝ))⁻¹ * Real.log E ≤
      (c₃ / 2) * (1 + ∑ i : Fin (d + 1), rHid i ^ 2) - b by linarith) hcn.le).trans_eq'
      (mul_inv_cancel_left₀ hcn.ne' _), show c₃ * (n : ℝ) * ((c₃ / 2) *
      (1 + ∑ i : Fin (d + 1), rHid i ^ 2) - b) = c₃ ^ 2 * (n : ℝ) *
      (1 + ∑ i : Fin (d + 1), rHid i ^ 2) / 2 - c₃ * b * (n : ℝ) by ring]
  have hD_le : E ≤ Real.exp (c₃ ^ 2 * (n : ℝ) * (1 + ∑ i : Fin (d + 1), rHid i ^ 2) / 2 -
      c₃ * b * (n : ℝ)) :=
    (Real.exp_log (by simpa [E, hm0, hRs] using (integrable_exp_neg_fRdLiftedMultiAtRBall mode
      hR_last (c₃ := c₃) hr_nn hr_le (m n)).2)).symm.trans_le (Real.exp_le_exp.mpr hlog_le)
  have hmeas_le : t * μP.real {W | fRpLiftedMultiAtRBall mode R (m n) W Rslice ≤ a * √(n : ℝ)} ≤
      Real.exp (-c₃ * b * (n : ℝ)) := by
    refine (mul_le_mul_of_nonneg_left (measureReal_mono fun W hW ↦ Real.exp_le_exp.mpr ?_)
      (Real.exp_pos _).le).trans ((mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦
      (Real.exp_pos _).le) hF_int t).trans ((hgordon'.trans
      (mul_le_mul_of_nonneg_left hD_le (Real.exp_pos _).le)).trans_eq
      (by rw [← Real.exp_add]; exact congrArg Real.exp (by ring))))
    calc -c₃ * a * (n : ℝ) = -c₃ * √(n : ℝ) * (a * √(n : ℝ)) := by
          nth_rw 1 [← Real.mul_self_sqrt hn_pos.le]; ring
      _ ≤ -c₃ * √(n : ℝ) * fRpLiftedMultiAtRBall mode R (m n) W Rslice :=
          mul_le_mul_of_nonpos_left hW (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc₃.le)
            (Real.sqrt_nonneg _))
  rw [← le_div_iff₀' (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg] at hmeas_le
  exact hmeas_le.trans_eq (by rw [← Real.exp_add]; exact congrArg Real.exp (by ring))

end

/-! ### Part 3: Multi-Radius Grid Perturbation and Asymptotic Injectivity Bridge -/

private lemma radius_pos_of_bounds_lift {d : ℕ} {α : Fin (d + 3) → ℝ} {R : Fin (d + 2) → ℝ}
    (hR0 : 2 * (√(α 1) + 1) < R 0) (hRsucc : ∀ i : Fin (d + 1),
      2 * R i.castSucc * (√(α i.succ.succ) + √(α i.succ.castSucc)) < R i.succ) :
    ∀ j : Fin (d + 2), 0 < R j := fun j ↦ Fin.induction (by nlinarith [Real.sqrt_nonneg (α 1)])
  (fun i hi ↦ by
    have := add_nonneg (Real.sqrt_nonneg (α i.succ.succ)) (Real.sqrt_nonneg (α i.succ.castSucc))
    nlinarith [hRsucc i]) j

private lemma fRpMultiBall_gt_of_slice_grid (mode : InjectivityMode) {d : ℕ}
    {R : Fin (d + 2) → ℝ} (hR_pos : ∀ j, 0 < R j) (dims : Fin (d + 3) → ℕ) [∀ j, NeZero (dims j)]
    {B : Fin (d + 2) → ℝ} {δ : Fin (d + 1) → ℝ} (hδ_pos : ∀ i, 0 < δ i)
    (h2δ : ∀ i, 2 * δ i < R i.castSucc) {φ : ℝ} (hφ : 0 < φ)
    (hδ_err : (∑ i : Fin (d + 1), (4 + 2 * B i.succ) * δ i) ≤ φ / 8)
    (hmb : ∀ i : Fin (d + 1), (R i.castSucc / δ i) ^ 2 ≤ (dims i.castSucc.succ : ℝ))
    (W : (l : Fin (d + 2)) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ)
    (hWop : ∀ l : Fin (d + 2), ‖(W l).toEuclideanLin.toContinuousLinearMap‖ ≤ B l * √(dims 0 : ℝ))
    (hWgrid : ∀ k : (i : Fin (d + 1)) → Fin ⌊R i.castSucc / δ i⌋₊,
      (5 * φ / 8) * √(dims 0 : ℝ) < fRpLiftedMultiAtRBall mode R dims W
        (fun i ↦ (((k i).val : ℝ) + 1) * δ i * √(dims 0 : ℝ) ^ (i.val + 1))) :
    φ / 4 < fRpMultiBall mode R dims W := by
  have hsn : 0 < √(dims 0 : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos (dims 0)))
  rw [fRpMultiBall_eq_sInf_norm]
  let s₀ : (j : Fin (d + 3)) → Fin (dims j) → ℝ := Fin.cases ((1 : ℝ) • Pi.single 0 1) (fun _ ↦ 0)
  refine lt_of_lt_of_le (by linarith) ((show φ / 2 = (√(dims 0 : ℝ))⁻¹ *
    ((φ / 2) * √(dims 0 : ℝ)) by field_simp [hsn.ne']).symm ▸
    mul_le_mul_of_nonneg_left (le_csInf ?_ ?_) (by positivity))
  · exact ⟨_, s₀, euclNorm_single_eq zero_le_one,
      fun j ↦ by simp [s₀, mul_nonneg (hR_pos j).le (pow_nonneg hsn.le _)],
      by change fInj mode (dims 0) (s₀ (Fin.last (d + 1)).succ) < 0
         simp only [s₀, Fin.cases_succ]; exact fInj_zero_lt_zero mode _ _, rfl⟩
  · rintro v ⟨s, hs0, hsb, hfi, rfl⟩
    choose k z' _ _ hz'_le hz'_rv hz'_diff hrv_diff using fun i : Fin (d + 1) ↦
      exists_grid_relu_norm_perturbation (pow_pos hsn _) (hδ_pos i) (h2δ i) (hmb i)
        (s i.castSucc.succ) (hsb i.castSucc)
    let s' : (j : Fin (d + 3)) → Fin (dims j) → ℝ :=
      Fin.cases (s 0) (Fin.lastCases (s (Fin.last (d + 1)).succ) z')
    have hs'_last : s' (Fin.last (d + 2)) = s (Fin.last (d + 2)) := by
      change s' (Fin.last (d + 1)).succ = s (Fin.last (d + 1)).succ
      simp only [s', Fin.cases_succ, Fin.lastCases_last]
    have hslice_ge : (5 * φ / 8) * √(dims 0 : ℝ) < ∑ l : Fin (d + 2),
        ((√(dims 0 : ℝ))⁻¹) ^ l.val * euclNorm ((W l).mulVec (liftedLayerIn s' l) - s' l.succ) := by
      have hk := hWgrid k; rw [fRpLiftedMultiAtRBall_def] at hk
      refine hk.trans_le (csInf_le ⟨0, fun _ ⟨_, _, _, _, _, h⟩ ↦ by
        simp only [h, mem_innerSetMulti_iff, sSup_phiRpMulti_eq]
        exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (euclNorm_nonneg _)⟩
        ⟨s', by simpa [s'] using hs0, Fin.lastCases (by
          change euclNorm (s' (Fin.last (d + 2))) ≤ _
          simpa [hs'_last] using hsb (Fin.last (d + 1))) fun i ↦ by simpa [s'] using hz'_le i,
        fun i ↦ by simpa [s'] using hz'_rv i, hs'_last ▸ hfi,
        by simp only [mem_innerSetMulti_iff, sSup_phiRpMulti_eq]; rfl⟩)
    have hsum_cmp : (∑ l : Fin (d + 2), ((√(dims 0 : ℝ))⁻¹) ^ l.val *
        euclNorm ((W l).mulVec (liftedLayerIn s' l) - s' l.succ)) ≤
        (∑ l : Fin (d + 2), ((√(dims 0 : ℝ))⁻¹) ^ l.val *
          euclNorm ((W l).mulVec (liftedLayerIn s l) - s l.succ)) +
        ((∑ l : Fin (d + 2), ((√(dims 0 : ℝ))⁻¹) ^ l.val *
            euclNorm ((W l).mulVec (liftedLayerIn s' l - liftedLayerIn s l))) +
          (∑ l : Fin (d + 2), ((√(dims 0 : ℝ))⁻¹) ^ l.val * euclNorm (s' l.succ - s l.succ))) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      have h1 : (W l).mulVec (liftedLayerIn s' l) - s' l.succ = ((W l).mulVec (liftedLayerIn s l) -
          s l.succ) + ((W l).mulVec (liftedLayerIn s' l - liftedLayerIn s l) -
          (s' l.succ - s l.succ)) := by rw [Matrix.mulVec_sub]; abel
      have htri : euclNorm ((W l).mulVec (liftedLayerIn s' l) - s' l.succ) ≤
          euclNorm ((W l).mulVec (liftedLayerIn s l) - s l.succ) +
          (euclNorm ((W l).mulVec (liftedLayerIn s' l - liftedLayerIn s l)) +
           euclNorm (s' l.succ - s l.succ)) := by
        rw [h1, euclNorm_eq_norm_toLp, euclNorm_eq_norm_toLp, euclNorm_eq_norm_toLp,
          euclNorm_eq_norm_toLp, WithLp.toLp_add]
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [WithLp.toLp_sub]
        exact norm_sub_le _ _
      exact (mul_le_mul_of_nonneg_left htri (by positivity)).trans_eq (by ring)
    have hls (u : (j : Fin (d + 3)) → Fin (dims j) → ℝ) (i : Fin (d + 1)) :
        liftedLayerIn u i.succ = reluVec (u i.castSucc.succ) := by
      simp only [liftedLayerIn, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte]; rfl
    have hin_err : (∑ l : Fin (d + 2), ((√(dims 0 : ℝ))⁻¹) ^ l.val *
        euclNorm ((W l).mulVec (liftedLayerIn s' l - liftedLayerIn s l))) ≤
        ∑ i : Fin (d + 1), 2 * B i.succ * δ i * √(dims 0 : ℝ) := by
      rw [Fin.sum_univ_succ,
        show liftedLayerIn s' 0 = liftedLayerIn s 0 by simp [liftedLayerIn, s'],
        sub_self, Matrix.mulVec_zero, euclNorm_zero, mul_zero, zero_add]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [hls s' i, hls s i, show s' i.castSucc.succ = z' i by simp [s']]
      exact (mul_le_mul_of_nonneg_left ((euclNorm_mulVec_le_of_opNorm _ _).trans (mul_le_mul
        (hWop i.succ) (hrv_diff i) (euclNorm_nonneg _) ((norm_nonneg _).trans (hWop i.succ))))
        (by positivity)).trans_eq (by
        simp only [Fin.val_succ, Fin.val_castSucc, inv_pow]; field_simp [hsn.ne'])
    have hout_err : (∑ l : Fin (d + 2), ((√(dims 0 : ℝ))⁻¹) ^ l.val *
        euclNorm (s' l.succ - s l.succ)) ≤ ∑ i : Fin (d + 1), 4 * δ i * √(dims 0 : ℝ) := by
      rw [Fin.sum_univ_castSucc, show ((√(dims 0 : ℝ))⁻¹) ^ (Fin.last (d + 1)).val *
        euclNorm (s' (Fin.last (d + 1)).succ - s (Fin.last (d + 1)).succ) = 0 from by
          change _ * euclNorm (s' (Fin.last (d + 2)) - s (Fin.last (d + 2))) = 0
          rw [hs'_last, sub_self, euclNorm_zero, mul_zero], add_zero]
      refine Finset.sum_le_sum fun i _ ↦ (mul_le_mul_of_nonneg_left (show euclNorm
        (s' i.castSucc.succ - s i.castSucc.succ) ≤ 4 * δ i * √(dims 0 : ℝ) ^ (i.val + 1) by
          simpa [s'] using hz'_diff i) (by positivity)).trans_eq (by
        simp only [Fin.val_castSucc, pow_succ, inv_pow]; field_simp [hsn.ne'])
    have htot : (∑ i : Fin (d + 1), 2 * B i.succ * δ i * √(dims 0 : ℝ)) +
        (∑ i : Fin (d + 1), 4 * δ i * √(dims 0 : ℝ)) ≤ (φ / 8) * √(dims 0 : ℝ) := by
      rw [← Finset.sum_add_distrib, show (∑ i : Fin (d + 1), (2 * B i.succ * δ i * √(dims 0 : ℝ) +
        4 * δ i * √(dims 0 : ℝ))) = (∑ i : Fin (d + 1), (4 + 2 * B i.succ) * δ i) * √(dims 0 : ℝ)
        by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      exact mul_le_mul_of_nonneg_right hδ_err hsn.le
    have hmain : (5 * φ / 8) * √(dims 0 : ℝ) < (∑ l : Fin (d + 2), ((√(dims 0 : ℝ))⁻¹) ^ l.val *
        euclNorm ((W l).mulVec (liftedLayerIn s l) - s l.succ)) + (φ / 8) * √(dims 0 : ℝ) := by
      linarith
    dsimp only [liftedLayerIn] at hmain; linarith

public section

/-- **Multi-Layer Lifted Probability Bridge:** if `φ > 0` and `3 * φ / 4 ≤ liftedDualPotMulti`
holds eventually for every normalized hidden-layer radius vector `rHid` with `0 < rHid i ≤ R i`,
then `ℙ(φ / 4 < fRpMultiBall) → 1` along the proportional regime `m`. -/
theorem tendsto_measureReal_fRpMultiBall_gt_of_liftedDualPotMulti (mode : InjectivityMode)
    {d : ℕ} {α : Fin (d + 3) → ℝ} {R : Fin (d + 2) → ℝ} (hα : ∀ j, 0 < α j)
    (hR0 : 2 * (√(α 1) + 1) < R 0)
    (hRsucc : ∀ i : Fin (d + 1),
      2 * R i.castSucc * (√(α i.succ.succ) + √(α i.succ.castSucc)) < R i.succ)
    {c₃ φ : ℝ} (hc₃ : 0 < c₃) (hφ : 0 < φ)
    {m : ℕ → Fin (d + 3) → ℕ} (hprop : IsProportionalRegime m α)
    (hlift : ∀ rHid : Fin (d + 1) → ℝ, (∀ i, 0 < rHid i ∧ rHid i ≤ R i.castSucc) →
      ∀ᶠ n : ℕ in atTop, 3 * φ / 4 ≤ liftedDualPotMulti mode R c₃ rHid m n) :
    Tendsto (fun n ↦ (matrixChainMeasure (m n) (fun _ ↦ 1)).real
      {W | φ / 4 < fRpMultiBall mode R (m n) W}) atTop (nhds 1) := by
  classical
  have hR_pos := radius_pos_of_bounds_lift hR0 hRsucc
  obtain ⟨hm0, hα0, hlim⟩ := (isProportionalRegime_iff m α).mp hprop
  let B : Fin (d + 2) → ℝ := Fin.cases (R 0 / 2) fun i ↦ R i.succ / (2 * R i.castSucc)
  have hB_gt : ∀ l : Fin (d + 2), √(α l.succ) + √(α l.castSucc) < B l := Fin.cases
    (by simp [B, hα0]; linarith) fun i ↦ by
      simp only [B, Fin.cases_succ]; rw [lt_div_iff₀ (mul_pos zero_lt_two (hR_pos i.castSucc))]
      nlinarith [hRsucc i]
  let Cpert (i : Fin (d + 1)) := 4 + 2 * B i.succ
  have hCpert (i) : 0 < Cpert i := by
    linarith [add_nonneg (Real.sqrt_nonneg (α i.succ.succ)) (Real.sqrt_nonneg (α i.succ.castSucc)),
      hB_gt i.succ]
  let δ (i : Fin (d + 1)) := min (R i.castSucc / 4) (φ / (8 * (((d : ℝ) + 1) * Cpert i)))
  have hδ_pos (i) : 0 < δ i := lt_min (div_pos (hR_pos i.castSucc) (by norm_num))
    (div_pos hφ (mul_pos (by norm_num) (mul_pos (by positivity) (hCpert i))))
  have h2δ (i) : 2 * δ i < R i.castSucc := by
    linarith [min_le_left (R i.castSucc / 4) (φ / (8 * (((d : ℝ) + 1) * Cpert i))),
      hR_pos i.castSucc]
  have hδ_err : (∑ i : Fin (d + 1), Cpert i * δ i) ≤ φ / 8 :=
    (Finset.sum_le_sum fun i _ ↦ (mul_le_mul_of_nonneg_left (min_le_right _ _)
      (hCpert i).le).trans_eq (show Cpert i * (φ / (8 * (((d : ℝ) + 1) * Cpert i))) =
        φ / (8 * ((d : ℝ) + 1)) by field_simp [(hCpert i).ne'])).trans_eq (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one]; field_simp [(by positivity : ((d : ℝ) + 1) ≠ 0)])
  let K (i : Fin (d + 1)) := ⌊R i.castSucc / δ i⌋₊; let GridIdx := (i : Fin (d + 1)) → Fin (K i)
  let rGrid (k : GridIdx) (i : Fin (d + 1)) := (((k i).val : ℝ) + 1) * δ i
  have hrGrid_pos (k : GridIdx) (i) : 0 < rGrid k i := mul_pos (by positivity) (hδ_pos i)
  have hrGrid_le (k : GridIdx) (i) : rGrid k i ≤ R i.castSucc :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (k i).isLt : ((k i).val : ℝ) + 1 ≤ (K i : ℝ))
      (hδ_pos i).le).trans ((mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg
      (hR_pos i.castSucc).le (hδ_pos i).le)) (hδ_pos i).le).trans_eq (div_mul_cancel₀ _
      (hδ_pos i).ne'))
  let μ := fun n ↦ matrixChainMeasure (m n) (fun _ ↦ 1)
  let S_op (l : Fin (d + 2)) (n : ℕ) :=
    {W : (k : Fin (d + 2)) → Matrix (Fin (m n k.succ)) (Fin (m n k.castSucc)) ℝ |
      ‖(W l).toEuclideanLin.toContinuousLinearMap‖ ≤ B l * √(n : ℝ)}
  have hS_op_m (l) (n) : MeasurableSet (S_op l n) :=
    (measurableSet_opNorm_le _ _ _).preimage (measurable_pi_apply l)
  have hS_op_t (l) : Tendsto (fun n ↦ (μ n).real (S_op l n)) atTop (nhds 1) :=
    (tendsto_measureReal_opNorm_le (hlim l.succ) (hlim l.castSucc) (hB_gt l)).congr fun n ↦ by
      have hμ_eq : μ n = Measure.pi fun k : Fin (d + 2) ↦
          stdGaussianMatrix (m n k.succ) (m n k.castSucc) := by
        dsimp only [μ]; rw [matrixChainMeasure_def]; simp_rw [scaledGaussianMatrix_one]
      exact ((hμ_eq ▸ MeasureTheory.measurePreserving_eval (fun k : Fin (d + 2) ↦
        stdGaussianMatrix (m n k.succ) (m n k.castSucc)) l).measureReal_preimage
        (measurableSet_opNorm_le _ _ _).nullMeasurableSet).symm
  let S_grid (n : ℕ) := ⋂ k : GridIdx,
    {W : (l : Fin (d + 2)) → Matrix (Fin (m n l.succ)) (Fin (m n l.castSucc)) ℝ |
      (5 * φ / 8) * √(n : ℝ) < fRpLiftedMultiAtRBall mode R (m n) W
        (fun i ↦ rGrid k i * √(n : ℝ) ^ (i.val + 1))}
  have hm_big : ∀ᶠ n in atTop, ∀ i : Fin (d + 1), (R i.castSucc / δ i) ^ 2 ≤
      (m n i.castSucc.succ : ℝ) := Filter.eventually_all.mpr fun i ↦ ((Filter.Tendsto.pos_mul_atTop
    (hα i.castSucc.succ) (hlim i.castSucc.succ) tendsto_natCast_atTop_atTop).congr' (by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega)))).eventually_ge_atTop _
  have hgrid_all : ∀ᶠ n in atTop, ∀ k : GridIdx, 3 * φ / 4 ≤ liftedDualPotMulti mode R c₃
      (rGrid k) m n :=
    Filter.eventually_all.mpr fun k ↦ hlift (rGrid k) fun i ↦ ⟨hrGrid_pos k i, hrGrid_le k i⟩
  let Good (n) := (⋂ l : Fin (d + 2), S_op l n) ∩ S_grid n; let rate := c₃ * (φ / 8)
  let err (n : ℕ) := (∑ l : Fin (d + 2), (1 - (μ n).real (S_op l n))) +
    (Fintype.card GridIdx : ℝ) * Real.exp (-rate * (n : ℝ))
  have herr_t : Tendsto err atTop (nhds 0) := by
    simpa [err] using (tendsto_finsetSum Finset.univ fun l _ ↦
      (tendsto_const_nhds (x := (1 : ℝ))).sub (hS_op_t l)).add ((Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (by positivity : 0 < rate))
        tendsto_natCast_atTop_atTop)).const_mul _)
  have hGood_t : Tendsto (fun n ↦ (μ n).real (Good n)) atTop (nhds 1) := by
    refine tendsto_measureReal_one_of_one_sub_le μ Good err herr_t ?_
    filter_upwards [Filter.eventually_ge_atTop 1, eventually_dimsMulti_pos hα hprop,
      hgrid_all] with n hn1 hd hpot
    have : ∀ j, NeZero (m n j) := fun j ↦ ⟨(hd j).ne'⟩
    have hSgrid_m : MeasurableSet (S_grid n) := MeasurableSet.iInter fun k ↦ measurableSet_lt
      measurable_const (by
        simpa only [hm0 n] using measurable_fRpLiftedMultiAtRBall mode
          (hR_pos (Fin.last (d + 1))).le (fun i ↦ (hrGrid_pos k i).le) (hrGrid_le k) (m n))
    have hGrid_compl : (μ n).real (S_grid n)ᶜ ≤ (Fintype.card GridIdx : ℝ) *
        Real.exp (-rate * (n : ℝ)) := by
      rw [Set.compl_iInter]
      refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun k _ ↦ by
        simpa only [Set.compl_ofPred, Set.mem_ofPred_eq, not_lt, show -c₃ *
          (3 * φ / 4 - 5 * φ / 8) * (n : ℝ) = -rate * (n : ℝ) by dsimp [rate]; ring] using
          measureReal_fRpLiftedMultiAtRBall_le_of_liftedDualPotMulti mode
            (hR_pos (Fin.last (d + 1))).le hc₃ (fun i ↦ (hrGrid_pos k i).le) (hrGrid_le k)
            (a := 5 * φ / 8) (b := 3 * φ / 4) hn1 (hm0 n) hd (hpot k)).trans_eq (by simp))
    have hle := (show (Good n)ᶜ = (⋃ l : Fin (d + 2), (S_op l n)ᶜ) ∪ (S_grid n)ᶜ by
      dsimp only [Good]; rw [Set.compl_inter, Set.compl_iInter]) ▸ (measureReal_union_le _ _).trans
      (add_le_add (measureReal_iUnion_fintype_le (μ := μ n) fun l ↦ (S_op l n)ᶜ) hGrid_compl)
    rw [probReal_compl_eq_one_sub ((MeasurableSet.iInter fun l ↦ hS_op_m l n).inter hSgrid_m)]
      at hle
    simp_rw [fun l ↦ probReal_compl_eq_one_sub (μ := μ n) (hS_op_m l n)] at hle
    dsimp only [err]; linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hGood_t tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [eventually_dimsMulti_pos hα hprop, hm_big] with n hd hmb
  have : ∀ j, NeZero (m n j) := fun j ↦ ⟨(hd j).ne'⟩
  refine measureReal_mono fun W ⟨hWop, hWgrid⟩ ↦ ?_
  simp only [Set.mem_iInter, S_op, S_grid, Set.mem_ofPred_eq] at hWop hWgrid
  exact fRpMultiBall_gt_of_slice_grid mode hR_pos (m n) hδ_pos h2δ hφ hδ_err hmb W
    (fun l ↦ by simpa only [hm0 n] using hWop l) (fun k ↦ by simpa only [hm0 n] using hWgrid k)

/-- Transfer from `3 * φ / 4 ≤ liftedDualPotMulti` (`∀ rHid ∈ (0, R]`) to typical injectivity
of `(d + 2)`-layer Gaussian ReLU networks. -/
theorem isTypicallyInjectiveByMode_multi_of_liftedDualPotMulti_pos (mode : InjectivityMode)
    {d : ℕ} {α : Fin (d + 3) → ℝ} {R : Fin (d + 2) → ℝ} (hα : ∀ j, 0 < α j)
    (hR0 : 2 * (√(α 1) + 1) < R 0)
    (hRsucc : ∀ i : Fin (d + 1),
      2 * R i.castSucc * (√(α i.succ.succ) + √(α i.succ.castSucc)) < R i.succ)
    {c₃ φ : ℝ} (hc₃ : 0 < c₃) (hφ : 0 < φ)
    {m : ℕ → Fin (d + 3) → ℕ} (hprop : IsProportionalRegime m α)
    (hPrev : IsTypicallyInjectiveByMode mode (fun n j ↦ m n j.castSucc))
    (hlift : ∀ rHid : Fin (d + 1) → ℝ, (∀ i, 0 < rHid i ∧ rHid i ≤ R i.castSucc) →
      ∀ᶠ n : ℕ in atTop, 3 * φ / 4 ≤ liftedDualPotMulti mode R c₃ rHid m n) :
    IsTypicallyInjectiveByMode mode m :=
  isTypicallyInjectiveByMode_succ_of_fRpMulti_pos mode ((isProportionalRegime_iff m α).mp hprop).1
    hPrev (tendsto_measureReal_fRpMulti_pos_of_ball mode (by positivity : 0 < φ / 4) hα hR0 hRsucc
      hprop (tendsto_measureReal_fRpMultiBall_gt_of_liftedDualPotMulti mode hα hR0 hRsucc hc₃ hφ
        hprop hlift))

/-- Multi-layer Theorem 2 primal probability implication: if `0 < phiBar0_MultiScaledBall` and
`liftedDualPotMulti` converges for every `rHid ∈ (0, R]`, then `ℙ(0 < fRpMulti) → 1`. -/
theorem tendsto_measureReal_fRpMulti_pos_of_phiBar0_MultiScaledBall_pos (mode : InjectivityMode)
    {d : ℕ} {α : Fin (d + 3) → ℝ} {R : Fin (d + 2) → ℝ} (hα : ∀ j, 0 < α j)
    (hR0 : 2 * (√(α 1) + 1) < R 0)
    (hRsucc : ∀ i : Fin (d + 1),
      2 * R i.castSucc * (√(α i.succ.succ) + √(α i.succ.castSucc)) < R i.succ)
    {c₃ : ℝ} (hc₃ : 0 < c₃) {m : ℕ → Fin (d + 3) → ℕ} (hprop : IsProportionalRegime m α)
    (hconv : ∀ rHid : Fin (d + 1) → ℝ, (∀ i, 0 < rHid i ∧ rHid i ≤ R i.castSucc) →
      ∃ L : ℝ, Tendsto (liftedDualPotMulti mode R c₃ rHid m) atTop (𝓝 L))
    (hphi : 0 < phiBar0_MultiScaledBall mode R m c₃) :
    Tendsto (fun n ↦ (matrixChainMeasure (m n) (fun _ ↦ 1)).real
      {W | 0 < fRpMulti mode (m n) W}) atTop (nhds 1) := by
  let φ := phiBar0_MultiScaledBall mode R m c₃
  have hS_bdd : BddBelow {val | ∃ rHid : Fin (d + 1) → ℝ,
      (∀ i, 0 < rHid i ∧ rHid i ≤ R i.castSucc) ∧
      val = limUnder atTop (liftedDualPotMulti mode R c₃ rHid m)} := by
    by_contra hnb
    linarith [phiBar0_MultiScaledBall_def mode R m c₃ ▸ Real.sInf_of_not_bddBelow hnb]
  refine tendsto_measureReal_fRpMulti_pos_of_ball mode (by positivity : 0 < φ / 4) hα hR0 hRsucc
    hprop (tendsto_measureReal_fRpMultiBall_gt_of_liftedDualPotMulti mode hα hR0 hRsucc hc₃ hphi
      hprop fun rHid hr ↦ ?_)
  obtain ⟨L, hL⟩ := hconv rHid hr
  have hL_ge : φ ≤ L := by
    rw [← hL.limUnder_eq]; dsimp [φ]; rw [phiBar0_MultiScaledBall_def]
    exact csInf_le hS_bdd ⟨rHid, hr, rfl⟩
  exact (hL.eventually (lt_mem_nhds (by linarith : 3 * φ / 4 < L))).mono fun _ h ↦ h.le

/-- **Multi-Layer Partially Lifted Random Duality Theorem (Theorem 2 at depth `d + 2`)**: if
`0 < phiBar0_MultiScaledBall` with convergent `liftedDualPotMulti` and a typically injective
`(d + 1)`-layer prefix, then the `(d + 2)`-layer Gaussian ReLU network is typically injective in
`mode`. -/
theorem isTypicallyInjectiveByMode_multi_of_phiBar0_MultiScaledBall_pos (mode : InjectivityMode)
    {d : ℕ} {α : Fin (d + 3) → ℝ} {R : Fin (d + 2) → ℝ} (hα : ∀ j, 0 < α j)
    (hR0 : 2 * (√(α 1) + 1) < R 0)
    (hRsucc : ∀ i : Fin (d + 1),
      2 * R i.castSucc * (√(α i.succ.succ) + √(α i.succ.castSucc)) < R i.succ)
    {c₃ : ℝ} (hc₃ : 0 < c₃) {m : ℕ → Fin (d + 3) → ℕ} (hprop : IsProportionalRegime m α)
    (hPrev : IsTypicallyInjectiveByMode mode (fun n j ↦ m n j.castSucc))
    (hconv : ∀ rHid : Fin (d + 1) → ℝ, (∀ i, 0 < rHid i ∧ rHid i ≤ R i.castSucc) →
      ∃ L : ℝ, Tendsto (liftedDualPotMulti mode R c₃ rHid m) atTop (𝓝 L))
    (hphi : 0 < phiBar0_MultiScaledBall mode R m c₃) :
    IsTypicallyInjectiveByMode mode m :=
  isTypicallyInjectiveByMode_succ_of_fRpMulti_pos mode ((isProportionalRegime_iff m α).mp hprop).1
    hPrev (tendsto_measureReal_fRpMulti_pos_of_phiBar0_MultiScaledBall_pos mode hα hR0 hRsucc hc₃
      hprop hconv hphi)

end

end Papers.arxiv_2412_19677
