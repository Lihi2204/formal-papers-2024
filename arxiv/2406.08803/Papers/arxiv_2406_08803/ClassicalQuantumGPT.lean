module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ananya Chakraborty, Sahil Gopalkrishna
   Naik, Samrat Sen, Ram Krishna Patra, Pratik Ghosal, Mir Alimuddin, Manik Banik, "Asymptotic
   Birkhoff-Violation in Operational Theories: Thermodynamic Implications and Information
   Processing", arXiv:2406.08803 (v1), https://arxiv.org/abs/2406.08803. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.SchurConcave
public import PaperLib.Analysis.OperatorSpace.LindbladGenerator
public import PaperLib.InformationTheory.Entropy.Tsallis
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.LinearAlgebra.Matrix.Majorization.Basic
public import Mathlib.Analysis.Convex.Birkhoff
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Papers.arxiv_2406_08803.GPTFramework
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.Analysis.Matrix.Spectrum
/-! # Classical Simplex and Finite-Dimensional Quantum GPT Instances
Instantiates `GPT` on classical `d`-simplices and `d`-level quantum state spaces (`Manuscript.tex`
`arXiv:2406.08803v1`, lines 65-71, 213, 224, 237-241; errata: None). -/
public noncomputable section
namespace Papers.arxiv_2406_08803
open scoped ComplexOrder Matrix
/-! ### Part 1: Classical `d`-Simplex GPT -/
/-- The unit effect `u(ω) = ∑ i, ω i` on `Fin d → ℝ`. -/
def classicalUnitEffect (d : ℕ) : Module.Dual ℝ (Fin d → ℝ) := ∑ i : Fin d, LinearMap.proj i
@[simp] lemma classicalUnitEffect_apply (d : ℕ) (ω : Fin d → ℝ) :
    classicalUnitEffect d ω = ∑ i : Fin d, ω i := by simp [classicalUnitEffect]
/-- The fiducial `d`-outcome coordinate measurement `i ↦ (ω ↦ ω i)` on `Fin d → ℝ`. -/
def classicalFiducialMeasurement (d : ℕ) : Fin d → Module.Dual ℝ (Fin d → ℝ) := LinearMap.proj
@[simp] lemma classicalFiducialMeasurement_apply (d : ℕ) (i : Fin d) (ω : Fin d → ℝ) :
    classicalFiducialMeasurement d i ω = ω i := by rfl
/-- The uniform mixed state `(1/d, ..., 1/d)` of the `d`-level classical system. -/
def classicalMixedState (d : ℕ) : Fin d → ℝ := fun _ ↦ (d : ℝ)⁻¹
@[simp] lemma classicalMixedState_apply (d : ℕ) (i : Fin d) :
    classicalMixedState d i = (d : ℝ)⁻¹ := by rfl
private lemma pi_eq_sum_single {d : ℕ} (ω : Fin d → ℝ) :
    ω = ∑ i : Fin d, ω i • Pi.single i (1 : ℝ) := by ext j; simp [Pi.single_apply]
private lemma dual_eq_sum_proj {d : ℕ} (e : Module.Dual ℝ (Fin d → ℝ)) : e = ∑ i : Fin d, e
    (Pi.single i 1) • LinearMap.proj i := by
  apply LinearMap.ext; intro ω; (conv_lhs => rw [pi_eq_sum_single ω]); simp [map_sum, mul_comm]
private lemma mem_Icc_probVec {d : ℕ} {ω : Fin d → ℝ} (hω : ω ∈ TauCeti.probVecSet d) (i : Fin d) :
    ω i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [TauCeti.mem_probVecSet_iff] at hω
  exact ⟨hω.1 i, hω.2 ▸ Finset.single_le_sum (fun j _ ↦ hω.1 j) (Finset.mem_univ i)⟩
private lemma probVecSet_eq_convexHull (d : ℕ) : TauCeti.probVecSet d = convexHull ℝ (Set.range fun
    i : Fin d ↦ Pi.single i (1 : ℝ)) := by
  refine Set.Subset.antisymm (fun ω hω ↦ ?_)
    (convexHull_min (by rintro _ ⟨i, rfl⟩; exact TauCeti.pi_single_one_mem_probVecSet i)
    TauCeti.convex_probVecSet)
  rw [TauCeti.mem_probVecSet_iff] at hω; rw [convexHull_eq]
  exact ⟨Fin d, Finset.univ, ω, fun i ↦ Pi.single i 1, fun i _ ↦ hω.1 i, hω.2, fun i _ ↦ ⟨i, rfl⟩,
    (Finset.centerMass_eq_of_sum_1 _ _ hω.2).trans (pi_eq_sum_single ω).symm⟩
/-- The `d`-level classical GPT on the probability simplex `TauCeti.probVecSet d`. -/
def classicalGPT (d : ℕ) [NeZero d] : GPT (Fin d → ℝ) where
  states := TauCeti.probVecSet d
  convex_states := TauCeti.convex_probVecSet
  compact_states := probVecSet_eq_convexHull d ▸ (Set.finite_range _).isCompact_convexHull (𝕜 := ℝ)
  nonempty_states := ⟨Pi.single 0 1, TauCeti.pi_single_one_mem_probVecSet 0⟩
  unitEffect := classicalUnitEffect d
  unitEffect_eq_one _ hω := by rw [TauCeti.mem_probVecSet_iff] at hω; simp [hω.2]
  effects := {e | ∀ ω ∈ TauCeti.probVecSet d, e ω ∈ Set.Icc (0 : ℝ) 1}
  convex_effects _ he₁ _ he₂ _ _ ha hb hab ω hω := convex_Icc 0 1 (he₁ ω hω) (he₂ ω hω) ha hb hab
  zero_mem_effects _ _ := by simp
  unitEffect_mem_effects _ hω := by rw [TauCeti.mem_probVecSet_iff] at hω; simp [hω.2]
  effect_mem_Icc _ he := he
  sub_mem_effects e he ω hω := by
    have h := he ω hω; rw [TauCeti.mem_probVecSet_iff] at hω
    change classicalUnitEffect d ω - e ω ∈ Set.Icc (0 : ℝ) 1
    rw [classicalUnitEffect_apply, hω.2]; exact ⟨by linarith [h.2], by linarith [h.1]⟩
@[simp] lemma classicalGPT_states (d : ℕ) [NeZero d] :
    (classicalGPT d).states = TauCeti.probVecSet d := by rfl
@[simp] lemma classicalGPT_unitEffect (d : ℕ) [NeZero d] :
    (classicalGPT d).unitEffect = classicalUnitEffect d := by rfl
/-- `classicalGPT d` satisfies the no-restriction hypothesis. -/
theorem classicalGPT_isNoRestriction (d : ℕ) [NeZero d] : (classicalGPT d).IsNoRestriction :=
  (GPT.isNoRestriction_iff _).mpr fun _ ↦ Iff.rfl
/-- The uniform mixed state belongs to `(classicalGPT d).states`. -/
lemma classicalMixedState_mem_states (d : ℕ) [NeZero d] :
    classicalMixedState d ∈ (classicalGPT d).states :=
  TauCeti.mem_probVecSet_iff.mpr ⟨fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg d),
    by simp [classicalMixedState, Nat.cast_ne_zero.mpr (NeZero.ne d)]⟩
/-- Vertex characterization of allowed classical effects on `classicalGPT d`. -/
theorem mem_classicalEffects_iff (d : ℕ) [NeZero d] {e : Module.Dual ℝ (Fin d → ℝ)} : e ∈
    (classicalGPT d).effects ↔ ∀ i : Fin d, e (Pi.single i 1) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨fun he i ↦ he _ (TauCeti.pi_single_one_mem_probVecSet i), fun hi ω hω ↦ ?_⟩
  rw [TauCeti.mem_probVecSet_iff] at hω; rw [pi_eq_sum_single ω, map_sum]
  simp only [map_smul, smul_eq_mul]
  exact ⟨Finset.sum_nonneg fun i _ ↦ mul_nonneg (hω.1 i) (hi i).1,
    (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hi i).2 (hω.1 i)).trans_eq
    (by simpa using hω.2)⟩
private lemma mem_cCone_iff (d : ℕ) [NeZero d] {f : Module.Dual ℝ (Fin d → ℝ)} : f ∈ (classicalGPT
    d).effectCone ↔ ∀ i : Fin d, 0 ≤ f (Pi.single i 1) := by
  refine ⟨fun hf i ↦ (GPT.mem_dualEffectCone_iff _).mp ((classicalGPT
    d).effectCone_subset_dualEffectCone hf) _ (TauCeti.pi_single_one_mem_probVecSet i), fun hf ↦
    ?_⟩
  rw [GPT.mem_effectCone_iff]; let R : ℝ := 1 + ∑ i : Fin d, f (Pi.single i 1)
  have hR : 0 < R := by dsimp [R]; linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hf i]
  refine ⟨R, le_of_lt hR, R⁻¹ • f, (mem_classicalEffects_iff d).mpr fun i ↦ ?_,
    by simp [ne_of_gt hR]⟩
  simp only [LinearMap.smul_apply, smul_eq_mul]
  exact ⟨mul_nonneg (inv_nonneg.mpr (le_of_lt hR)) (hf i), (inv_mul_le_iff₀ hR).mpr (by
    dsimp [R]; linarith [Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) ↦ hf j) (Finset.mem_univ
      i)])⟩
private lemma cCone_ray {d : ℕ} [NeZero d] {i : Fin d} {c : ℝ} (hc : 0 < c) {f g : Module.Dual ℝ
    (Fin d → ℝ)} (hf : f ∈ (classicalGPT d).effectCone) (hg : g ∈ (classicalGPT d).effectCone)
    (hsum : c • LinearMap.proj i = f + g) : ∃ r : ℝ, 0 ≤ r ∧ f = r • (c • LinearMap.proj i) := by
  have hf_nn := (mem_cCone_iff d).mp hf; have hg_nn := (mem_cCone_iff d).mp hg
  refine ⟨f (Pi.single i 1) / c, div_nonneg (hf_nn i) (le_of_lt hc), ?_⟩
  conv_lhs => rw [dual_eq_sum_proj f]
  rw [Finset.sum_eq_single i (fun j _ hj ↦ ?_) (by simp), smul_smul,
    div_mul_cancel₀ _ (ne_of_gt hc)]
  have h := LinearMap.congr_fun hsum (Pi.single j 1)
  simp only [LinearMap.smul_apply, LinearMap.proj_apply, LinearMap.add_apply, Pi.single_apply,
    hj.symm, ↓reduceIte, mul_zero, smul_eq_mul] at h
  simp [show f (Pi.single j 1) = 0 by linarith [hf_nn j, hg_nn j]]
private lemma cGPT_rayExtreme_iff (d : ℕ) [NeZero d] {e : Module.Dual ℝ (Fin d → ℝ)} :
    (classicalGPT d).IsRayExtreme e ↔ ∃ (i : Fin d) (c : ℝ), 0 < c ∧ c ≤ 1 ∧ e = c • LinearMap.proj
    i := by
  rw [GPT.isRayExtreme_iff]; constructor
  · rintro ⟨he, hne, hray⟩; have hex : ∃ i : Fin d, 0 < e (Pi.single i 1) := by
      by_contra! hall; apply hne; rw [dual_eq_sum_proj e]
      exact Finset.sum_eq_zero fun i _ ↦
        by simp [le_antisymm (hall i) ((mem_classicalEffects_iff d).mp he i).1]
    rcases hex with ⟨i, hi_pos⟩
    let f : Module.Dual ℝ (Fin d → ℝ) := e (Pi.single i 1) • LinearMap.proj i
    have hf : f ∈ (classicalGPT d).effectCone := (mem_cCone_iff d).mpr fun j ↦ by
      simp only [f, LinearMap.smul_apply, LinearMap.proj_apply, Pi.single_apply, smul_eq_mul]
      split_ifs <;> linarith
    have hg : e - f ∈ (classicalGPT d).effectCone := (mem_cCone_iff d).mpr fun j ↦ by
      simp only [f, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.proj_apply,
        Pi.single_apply, smul_eq_mul]
      split_ifs with hji
      · subst hji; linarith
      · linarith [((mem_classicalEffects_iff d).mp he j).1]
    obtain ⟨_, ⟨b, _, hbg⟩⟩ := hray f hf (e - f) hg (add_sub_cancel f e).symm
    have hb0 : b = 0 := by
      have h := LinearMap.congr_fun hbg (Pi.single i 1)
      simp only [f, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.proj_apply,
        Pi.single_eq_same, smul_eq_mul, mul_one, sub_self] at h; nlinarith
    exact ⟨i, e (Pi.single i 1), hi_pos, ((mem_classicalEffects_iff d).mp he i).2,
      by simpa [hbg, hb0] using (add_sub_cancel f e).symm⟩
  · rintro ⟨i, c, hc_pos, hc_le, rfl⟩
    refine ⟨(mem_classicalEffects_iff d).mpr fun j ↦ ?_, fun h0 ↦ ?_, fun f hf g hg hsum ↦
      ⟨cCone_ray hc_pos hf hg hsum, cCone_ray hc_pos hg hf (add_comm f g ▸ hsum)⟩⟩
    · simp only [LinearMap.smul_apply, LinearMap.proj_apply, Pi.single_apply, smul_eq_mul]
      split_ifs <;> exact ⟨by linarith, by linarith⟩
    · have h := LinearMap.congr_fun h0 (Pi.single i 1); simp [ne_of_gt hc_pos] at h
private lemma cGPT_fg_iff (d : ℕ) [NeZero d] {m : ℕ} {M : Fin m → Module.Dual ℝ (Fin d → ℝ)} :
    (classicalGPT d).IsFineGrained M ↔ (classicalGPT d).IsMeasurement M ∧ ∀ a, (classicalGPT
      d).IsRayExtreme (M a) :=
  (classicalGPT d).isFineGrained_iff_all_rayExtreme (classicalGPT_isNoRestriction d)
/-- The `d`-outcome coordinate measurement `classicalFiducialMeasurement d` is fine-grained. -/
theorem classicalFiducialMeasurement_isFineGrained (d : ℕ) [NeZero d] : (classicalGPT
    d).IsFineGrained (classicalFiducialMeasurement d) := by
  rw [cGPT_fg_iff, GPT.isMeasurement_iff]
  refine ⟨⟨fun i ↦ (mem_classicalEffects_iff d).mpr fun j ↦ ?_, rfl⟩, fun i ↦
    (cGPT_rayExtreme_iff d).mpr ⟨i, 1, zero_lt_one, le_rfl, by simp [classicalFiducialMeasurement]⟩⟩
  simp only [classicalFiducialMeasurement_apply, Pi.single_apply]; split_ifs <;> norm_num
private lemma eq_single_of_eq_one {d : ℕ} {ω : Fin d → ℝ} (hω : ω ∈ TauCeti.probVecSet d) {i : Fin
    d} (hi : ω i = 1) : ω = Pi.single i 1 := by
  rw [TauCeti.mem_probVecSet_iff] at hω; have hsum := hω.2
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi] at hsum
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hω.1 j).mp (by linarith)
  ext j; by_cases hj : j = i
  · subst hj; simp [hi]
  · simp [hj, hzero j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)]
/-- The extreme points of `(classicalGPT d).states` are the `d` vertices `Pi.single i 1`. -/
theorem classicalGPT_extremePoints_eq (d : ℕ) [NeZero d] : (classicalGPT d).states.extremePoints ℝ
    = Set.range (fun i : Fin d ↦ Pi.single i (1 : ℝ)) := by
  refine Set.Subset.antisymm (by
    rw [classicalGPT_states, probVecSet_eq_convexHull]; exact extremePoints_convexHull_subset) ?_
  rintro _ ⟨i, rfl⟩; rw [mem_extremePoints_iff_left, classicalGPT_states]
  refine ⟨TauCeti.pi_single_one_mem_probVecSet i, fun u hu v hv ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
  have hi := congrFun hcomb i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same] at hi
  exact eq_single_of_eq_one hu
    (by nlinarith [(mem_Icc_probVec hu i).2, (mem_Icc_probVec hv i).2])
/-- Operational purity in `classicalGPT d` coincides with geometric extremality of the simplex. -/
theorem classicalGPT_isPureState_iff_extremePoint (d : ℕ) [NeZero d] {ω : Fin d → ℝ} :
    (classicalGPT d).IsPureState ω ↔ ω ∈ (classicalGPT d).states.extremePoints ℝ := by
  rw [GPT.isPureState_iff, classicalGPT_extremePoints_eq, classicalGPT_states]; constructor
  · rintro ⟨hω, k, M, hfg, a, ha⟩
    obtain ⟨i, c, hc_pos, hc_le, hMa⟩ := (cGPT_rayExtreme_iff d).mp ((cGPT_fg_iff d).mp hfg |>.2 a)
    rw [hMa] at ha; simp only [LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul] at ha
    have hωi := mem_Icc_probVec hω i
    exact ⟨i, (eq_single_of_eq_one hω (by nlinarith [hωi.1, hωi.2])).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨TauCeti.pi_single_one_mem_probVecSet i, d, classicalFiducialMeasurement d,
      classicalFiducialMeasurement_isFineGrained d, i, by simp⟩
/-- Equivalence between classical bistochastic channels and `d × d` doubly stochastic matrices. -/
theorem classicalGPT_biSto_iff_doublyStochastic (d : ℕ) [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ} :
    Matrix.toLin' A ∈ (classicalGPT d).biStoChannels (classicalMixedState d) ↔ A ∈ doublyStochastic
    ℝ (Fin d) := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [GPT.mem_biStoChannels_iff, GPT.mem_channels_iff, mem_doublyStochastic_iff_sum]; constructor
  · rintro ⟨hmaps, hfix⟩
    have hcol := fun j : Fin d ↦ hmaps (TauCeti.pi_single_one_mem_probVecSet j)
    refine ⟨fun i j ↦ by simpa using (TauCeti.mem_probVecSet_iff.mp (hcol j)).1 i, fun i ↦ ?_,
      fun j ↦ by simpa using (TauCeti.mem_probVecSet_iff.mp (hcol j)).2⟩
    have hi := congrFun hfix i
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, classicalMixedState_apply] at hi
    rw [← Finset.sum_mul] at hi; exact mul_right_cancel₀ (inv_ne_zero hd) (by simpa using hi)
  · rintro ⟨hnn, hrow, hcol⟩; refine ⟨fun ω hω ↦ ?_, ?_⟩
    · rw [classicalGPT_states, TauCeti.mem_probVecSet_iff] at hω ⊢
      simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
      refine ⟨fun i ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hnn i j) (hω.1 j), ?_⟩
      rw [Finset.sum_comm]
      exact (Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm).trans
        (by simp [hcol, hω.2])
    · ext i; simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, classicalMixedState_apply]
      rw [← Finset.sum_mul, hrow i, one_mul]
private lemma permMatrix_mem_rev (d : ℕ) [NeZero d] (σ : Equiv.Perm (Fin d)) :
    Matrix.toLin' (σ.permMatrix ℝ) ∈ (classicalGPT d).reversibleChannels := by
  have hds := fun τ : Equiv.Perm (Fin d) ↦ (GPT.mem_channels_iff _).mp
    (((GPT.mem_biStoChannels_iff _).mp ((classicalGPT_biSto_iff_doublyStochastic d).mpr
      (permMatrix_mem_doublyStochastic (σ := τ)))).1)
  refine (GPT.mem_reversibleChannels_iff _).mpr ⟨LinearEquiv.ofLinearMap
    (Matrix.toLin' (σ.permMatrix ℝ)) (Matrix.toLin' (σ⁻¹.permMatrix ℝ)) ?_ ?_,
    rfl, hds σ, hds σ⁻¹⟩ <;> rw [← Matrix.toLin'_mul, ← Matrix.permMatrix_mul] <;> simp
private lemma cGPT_rev_fixes_mixed (d : ℕ) [NeZero d] {R : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)}
    (hR : R ∈ (classicalGPT d).reversibleChannels) :
    R (classicalMixedState d) = classicalMixedState d := by
  rw [GPT.mem_reversibleChannels_iff] at hR; rcases hR with ⟨e, rfl, he, he_symm⟩
  have hmap : ∀ j : Fin d, ∃ i : Fin d, e (Pi.single j 1) = Pi.single i 1 := fun j ↦ by
    obtain ⟨hj_mem, hj_ext⟩ := mem_extremePoints_iff_left.mp
      (by rw [classicalGPT_extremePoints_eq]; exact ⟨j, rfl⟩ :
        Pi.single j (1 : ℝ) ∈ (classicalGPT d).states.extremePoints ℝ)
    have himg : e (Pi.single j 1) ∈ (classicalGPT d).states.extremePoints ℝ :=
      mem_extremePoints_iff_left.mpr ⟨he hj_mem, fun u hu v hv ⟨a, b, ha, hb, hab, hcomb⟩ ↦ by
        simpa using congrArg e (hj_ext _ (he_symm hu) _ (he_symm hv)
          ⟨a, b, ha, hb, hab, e.injective (by simp [map_add, map_smul, hcomb])⟩)⟩
    rw [classicalGPT_extremePoints_eq] at himg; rcases himg with ⟨i, hi⟩; exact ⟨i, hi.symm⟩
  choose τ hτ using hmap
  have hτ_inj : Function.Injective τ := fun j₁ j₂ h ↦ by
    have hsingle := e.injective (show e (Pi.single j₁ 1) = e (Pi.single j₂ 1) by
      rw [hτ j₁, hτ j₂, h])
    by_contra hne; have hval := congrFun hsingle j₁
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne hne, one_ne_zero] at hval
  let σ : Equiv.Perm (Fin d) := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτ_inj)
  rw [pi_eq_sum_single (classicalMixedState d), map_sum]; simp only [LinearEquiv.coe_coe, map_smul,
    classicalMixedState_apply, hτ]; ext i; simpa [σ, Pi.single_apply] using (Equiv.sum_comp σ fun k
    : Fin d ↦ (d : ℝ)⁻¹ * (Pi.single k (1 : ℝ) : Fin d → ℝ) i)
/-- Classical Birkhoff-von Neumann theorem in GPT form (`RaRe = BiSto`). -/
theorem classicalGPT_raRe_eq_biSto (d : ℕ) [NeZero d] :
    (classicalGPT d).raReChannels = (classicalGPT d).biStoChannels (classicalMixedState d) := by
  refine Set.Subset.antisymm ((classicalGPT d).raReChannels_subset_biStoChannels fun R hR ↦
    cGPT_rev_fixes_mixed d hR) fun T hT ↦ ?_
  let A : Matrix (Fin d) (Fin d) ℝ := LinearMap.toMatrix' T
  have hTA : Matrix.toLin' A = T := Matrix.toLin'_toMatrix' T
  have hA_ds : A ∈ (doublyStochastic ℝ (Fin d) : Set (Matrix (Fin d) (Fin d) ℝ)) := by
    rwa [SetLike.mem_coe, ← classicalGPT_biSto_iff_doublyStochastic d, hTA]
  rw [doublyStochastic_eq_convexHull_permMatrix] at hA_ds
  let f : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ((Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) :=
    Matrix.toLin'.toLinearMap
  have himg : f A ∈ convexHull ℝ (f '' {σ.permMatrix ℝ | σ : Equiv.Perm (Fin d)}) :=
    f.image_convexHull _ ▸ ⟨A, hA_ds, rfl⟩
  rw [← hTA, GPT.raReChannels_def]
  exact convexHull_mono (by rintro _ ⟨_, ⟨σ, rfl⟩, rfl⟩; exact permMatrix_mem_rev d σ) himg
private lemma sum_negMulLog_le {d m : ℕ} {w : Fin d → ℝ} (hw : ∀ k, 0 ≤ w k) {c : Fin m → ℝ}
    (hc_pos : ∀ a, 0 < c a) (hc_le : ∀ a, c a ≤ 1) {p : Fin m → Fin d → ℝ} (hp_nn : ∀ a k, 0 ≤ p a
    k) (hp_row : ∀ a, ∑ k, p a k = 1) (hp_col : ∀ k, ∑ a, c a * p a k = 1) {out : Fin m → ℝ} (hout
    : ∀ a, out a = c a * ∑ k, p a k * w k) : ∑ k : Fin d, Real.negMulLog (w k) ≤ ∑ a : Fin m,
    Real.negMulLog (out a) := by
  calc ∑ k : Fin d, Real.negMulLog (w k)
      = ∑ k : Fin d, (∑ a : Fin m, c a * p a k) * Real.negMulLog (w k) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [hp_col k, one_mul]
    _ = ∑ a : Fin m, c a * (∑ k : Fin d, p a k * Real.negMulLog (w k)) := by
        simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
    _ ≤ ∑ a : Fin m, c a * Real.negMulLog (∑ k : Fin d, p a k * w k) :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (by
          simpa [smul_eq_mul] using Real.concaveOn_negMulLog.le_map_sum (fun k _ ↦ hp_nn a k)
            (hp_row a) (fun k _ ↦ hw k)) (le_of_lt (hc_pos a))
    _ ≤ ∑ a : Fin m, Real.negMulLog (out a) := Finset.sum_le_sum fun a _ ↦ by
        rw [hout a, Real.negMulLog_mul]
        have hq : 0 ≤ ∑ k, p a k * w k := Finset.sum_nonneg fun k _ ↦ mul_nonneg (hp_nn a k) (hw k)
        linarith [mul_nonneg hq (Real.negMulLog_nonneg (le_of_lt (hc_pos a)) (hc_le a))]
/-- Operational Short-Wehner measurement entropy on `classicalGPT d` equals Shannon entropy. -/
theorem classicalGPT_measurementEntropy_eq_shannon (d : ℕ) [NeZero d] {ω : Fin d → ℝ}
    (hω : ω ∈ (classicalGPT d).states) :
    (classicalGPT d).measurementEntropy ω = InformationTheory.finiteShannonEntropy ω := by
  rw [InformationTheory.finiteShannonEntropy_eq_sum_negMulLog]
  have hmem : (∑ i : Fin d, Real.negMulLog (ω i)) ∈ (classicalGPT d).fineGrainedOutcomeEntropies ω
    := (GPT.mem_fineGrainedOutcomeEntropies_iff _).mpr ⟨d, classicalFiducialMeasurement d,
    classicalFiducialMeasurement_isFineGrained d, rfl⟩
  rw [GPT.measurementEntropy_def]; refine le_antisymm (csInf_le ((classicalGPT
    d).bddBelow_fineGrainedOutcomeEntropies hω) hmem) (le_csInf ⟨_, hmem⟩ fun s hs ↦ ?_)
  rw [GPT.mem_fineGrainedOutcomeEntropies_iff] at hs; rcases hs with ⟨m, M, hfg, rfl⟩; choose π c
    hc_pos hc_le hMc using fun a ↦ (cGPT_rayExtreme_iff d).mp ((cGPT_fg_iff d).mp hfg |>.2 a)
  have hmeas := (GPT.isMeasurement_iff _).mp ((cGPT_fg_iff d).mp hfg).1
  refine sum_negMulLog_le (TauCeti.mem_probVecSet_iff.mp hω).1 hc_pos hc_le
    (p := fun a k ↦ if π a = k then 1 else 0)
    (fun a k ↦ by split_ifs <;> norm_num) (fun a ↦ by simp) (fun k ↦ ?_) (fun a ↦ by simp [hMc a])
  have hu := LinearMap.congr_fun hmeas.2 (Pi.single k 1)
  simp only [LinearMap.sum_apply, classicalGPT_unitEffect, classicalUnitEffect_apply,
    Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hu
  exact (Finset.sum_congr rfl fun a _ ↦ by simp [hMc a, Pi.single_apply]).trans hu
/-- Classical Shannon entropy is a non-decreasing monotone under bistochastic evolutions. -/
theorem classicalGPT_shannonEntropy_monotone (d : ℕ) [NeZero d] : (classicalGPT
    d).IsNonDecreasingMonotone ((classicalGPT d).biStoChannels (classicalMixedState d))
      InformationTheory.finiteShannonEntropy := by
  rw [GPT.isNonDecreasingMonotone_iff]; rintro ω hω ω' hω' ⟨T, hT, rfl⟩
  simp only [InformationTheory.finiteShannonEntropy_eq_sum_negMulLog]
  let A := LinearMap.toMatrix' T
  have hA_ds : A ∈ doublyStochastic ℝ (Fin d) :=
    (classicalGPT_biSto_iff_doublyStochastic d).mp (by simpa [A] using hT)
  exact (TauCeti.isSchurConcaveOn_iff.mp (Real.concaveOn_negMulLog.isSchurConcaveOn_sum (n := d)))
    (TauCeti.mem_probVecSet_iff.mp hω').1 (TauCeti.mem_probVecSet_iff.mp hω).1
    (TauCeti.majorizedBy_iff_exists_doublyStochastic.mpr ⟨A, hA_ds, by simp [A]⟩)

/-! ### Part 2: Quantum `d`-Level GPT -/
local notation "MatC(" d ")" => Matrix (Fin d) (Fin d) ℂ
local notation "Herm(" d ")" => selfAdjoint (Matrix (Fin d) (Fin d) ℂ)
/-- Real linear functional `ρ ↦ Re Tr(E ρ)` associated to a self-adjoint `d × d` matrix `E`. -/
def quantumEffect {d : ℕ} (E : Herm(d)) : Module.Dual ℝ (Herm(d)) where
  toFun ρ := RCLike.re ((E : MatC(d)) * (ρ : MatC(d))).trace
  map_add' _ _ := by simp [mul_add, Matrix.trace_add]
  map_smul' _ _ := by simp [Matrix.trace_smul, Complex.real_smul]
@[simp] lemma quantumEffect_apply {d : ℕ} (E ρ : Herm(d)) :
    quantumEffect E ρ = RCLike.re ((E : MatC(d)) * (ρ : MatC(d))).trace := by rfl
@[simp] lemma quantumEffect_zero {d : ℕ} : quantumEffect (0 : Herm(d)) = 0 := by
  apply LinearMap.ext; intro _; simp
@[simp] lemma quantumEffect_add {d : ℕ} (A B : Herm(d)) : quantumEffect (A + B) = quantumEffect A +
    quantumEffect B := by apply LinearMap.ext; intro _; simp [add_mul, Matrix.trace_add]
@[simp] lemma quantumEffect_smul {d : ℕ} (c : ℝ) (A : Herm(d)) : quantumEffect (c • A) = c •
    quantumEffect A := by
  apply LinearMap.ext; intro ρ
  change RCLike.re (Matrix.trace ((c • (A : MatC(d))) * (ρ : MatC(d)))) = _
  simp [Matrix.trace_smul, Complex.real_smul]
private def qEffLin (d : ℕ) : Herm(d) →ₗ[ℝ] Module.Dual ℝ (Herm(d)) :=
  ⟨⟨quantumEffect, quantumEffect_add⟩, quantumEffect_smul⟩
/-- Canonical real linear equivalence between `Herm(d)` and its dual via `ρ ↦ Re Tr(E ρ)`. -/
def quantumDualEquiv (d : ℕ) : Herm(d) ≃ₗ[ℝ] Module.Dual ℝ (Herm(d)) := by
  let subEqv : selfAdjoint.submodule ℝ (MatC(d)) ≃ₗ[ℝ] Herm(d) :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have : FiniteDimensional ℝ (Herm(d)) := subEqv.finiteDimensional
  have hinj : Function.Injective (qEffLin d) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro E hE
    have h0 : quantumEffect E E = 0 := LinearMap.congr_fun hE E
    have hH : (E : MatC(d))ᴴ = (E : MatC(d)) := (Matrix.isHermitian_iff_isSelfAdjoint.mpr E.2).eq
    have h0' : RCLike.re ((E : MatC(d))ᴴ * (E : MatC(d))).trace = 0 := by rwa [hH]
    exact Subtype.ext (Matrix.conjTranspose_mul_self_eq_zero.mp
      (((Matrix.posSemidef_conjTranspose_mul_self _).re_trace_eq_zero_iff).mp h0'))
  exact LinearEquiv.ofBijective (qEffLin d) ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).mp
    hinj⟩
@[simp] lemma quantumDualEquiv_apply (d : ℕ) (E : Herm(d)) :
    quantumDualEquiv d E = quantumEffect E := by rfl
private abbrev qEqv (d : ℕ) := quantumDualEquiv d
/-- Rank-1 outer-product matrix `|v⟩⟨v| = vecMulVec v (star v)` of a vector `v : Fin d → ℂ`. -/
def pureDensityMatrix {d : ℕ} (v : Fin d → ℂ) : MatC(d) := Matrix.vecMulVec v (star v)
local notation "P(" v ")" => pureDensityMatrix v
@[simp] lemma pureDensityMatrix_apply {d : ℕ} (v : Fin d → ℂ) (i j : Fin d) :
    P(v) i j = v i * star (v j) := by rfl
private lemma psd_P {d : ℕ} (v : Fin d → ℂ) : P(v).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star v
private lemma tr_P {d : ℕ} (v : Fin d → ℂ) : P(v).trace = star v ⬝ᵥ v := by
  simp [pureDensityMatrix, Matrix.trace, Matrix.vecMulVec_apply, dotProduct, mul_comm]
/-- A normalized vector `star v ⬝ᵥ v = 1` defines a rank-1 density matrix `pureDensityMatrix v`. -/
lemma isDensityMatrix_pureDensityMatrix {d : ℕ} {v : Fin d → ℂ} (hv : star v ⬝ᵥ v = 1) :
    P(v).IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr ⟨psd_P v, by rw [tr_P, hv]⟩
private lemma P_mul_self {d : ℕ} (v : Fin d → ℂ) : P(v) * P(v) = (star v ⬝ᵥ v) • P(v) := by
  ext i j; simp only [Matrix.mul_apply, pureDensityMatrix_apply, Matrix.smul_apply, smul_eq_mul,
    dotProduct, Pi.star_apply, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Expectation identity `Tr(A |v⟩⟨v|) = ⟨v, A v⟩` for rank-1 outer products. -/
lemma trace_mul_pureDensityMatrix {d : ℕ} (A : MatC(d)) (v : Fin d → ℂ) : (A * P(v)).trace = star v
    ⬝ᵥ (A *ᵥ v) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureDensityMatrix_apply,
    dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma P_mul_mul_P {d : ℕ} (A : MatC(d)) (v : Fin d → ℂ) : P(v) * (A * P(v)) = (A *
    P(v)).trace • P(v) := by
  ext i j; rw [trace_mul_pureDensityMatrix]
  simp only [Matrix.mul_apply, pureDensityMatrix_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
    Matrix.mulVec, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma psd_re_tr_nonneg {d : ℕ} {A : MatC(d)} (hA : A.PosSemidef) : 0 ≤ RCLike.re A.trace
    := by simpa using (Complex.nonneg_iff.mp hA.trace_nonneg).1
/-- Self-adjoint wrapper for a rank-1 projector `|v⟩⟨v|`. -/
def pureDensitySelfAdjoint {d : ℕ} (v : Fin d → ℂ) : Herm(d) :=
  ⟨P(v), Matrix.isHermitian_iff_isSelfAdjoint.mp (psd_P v).isHermitian⟩
local notation "Psa(" v ")" => pureDensitySelfAdjoint v
@[simp] lemma coe_pureDensitySelfAdjoint {d : ℕ} (v : Fin d → ℂ) :
    (Psa(v) : MatC(d)) = P(v) := by rfl
/-- The maximally mixed quantum state `I / d` in `selfAdjoint (Matrix (Fin d) (Fin d) ℂ)`. -/
def quantumMixedState (d : ℕ) : Herm(d) :=
  ⟨(d : ℝ)⁻¹ • (1 : MatC(d)), by
    rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]; simp [Matrix.conjTranspose_smul]⟩
@[simp] lemma coe_quantumMixedState (d : ℕ) :
    (quantumMixedState d : MatC(d)) = (d : ℝ)⁻¹ • 1 := by rfl
/-- The unit effect `ρ ↦ Re Tr(ρ)` on `selfAdjoint (Matrix (Fin d) (Fin d) ℂ)`. -/
def quantumUnitEffect (d : ℕ) : Module.Dual ℝ (Herm(d)) := quantumEffect 1
@[simp] lemma quantumUnitEffect_apply (d : ℕ) (ρ : Herm(d)) :
    quantumUnitEffect d ρ = RCLike.re (ρ : MatC(d)).trace := by simp [quantumUnitEffect]
private lemma isCompact_quantumDensityStates (d : ℕ) :
    IsCompact {ρ : Herm(d) | (ρ : MatC(d)).IsDensityMatrix} := by
  let S : Set (MatC(d)) := {A | A.PosSemidef ∧ A.trace = 1}
  let B1 : Set (MatC(d)) := Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Metric.closedBall (0 : ℂ) 1
  have hK : IsCompact B1 :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 1
  have hS_cl : IsClosed S := isClosed_setOfPred_posSemidef.inter
    (isClosed_eq (show Continuous fun A : MatC(d) ↦ ∑ i, A i i by fun_prop) continuous_const)
  have hS_sub : S ⊆ B1 := by
    rintro A ⟨hpsd, htrA⟩ i _ j _; simp only [Metric.mem_closedBall, dist_zero_right]
    have hH := hpsd.isHermitian; have heig_nn := hH.posSemidef_iff_eigenvalues_nonneg.mp hpsd
    have heig_sum : ∑ k : Fin d, hH.eigenvalues k = 1 := Complex.ofReal_injective
      (by have h := hH.trace_eq_sum_eigenvalues; rw [htrA] at h; simpa using h.symm)
    let U : MatC(d) := hH.eigenvectorUnitary
    have hentry : ∀ p k : Fin d, ‖U p k‖ ≤ 1 := fun p k ↦ by
      have h1 := PiLp.norm_apply_le (hH.eigenvectorBasis k) p
      rwa [hH.eigenvectorBasis.orthonormal.1 k] at h1
    rw [hH.apply_eq_sum_eigenvalues i j]
    calc ‖∑ k : Fin d, (hH.eigenvalues k : ℂ) * U i k * star (U j k)‖
        ≤ ∑ k : Fin d, ‖(hH.eigenvalues k : ℂ) * U i k * star (U j k)‖ := norm_sum_le _ _
      _ ≤ ∑ k : Fin d, hH.eigenvalues k := Finset.sum_le_sum fun k _ ↦ by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (heig_nn k), norm_star,
            mul_assoc]
          simpa using mul_le_mul_of_nonneg_left (show ‖U i k‖ * ‖U j k‖ ≤ 1 by
            nlinarith [hentry i k, hentry j k, norm_nonneg (U i k), norm_nonneg (U j k)])
            (heig_nn k)
      _ = 1 := heig_sum
  have : CompactSpace S := isCompact_iff_compactSpace.mp (hK.of_isClosed_subset hS_cl hS_sub)
  let emb : S → Herm(d) := fun x ↦ ⟨x.1, Matrix.isHermitian_iff_isSelfAdjoint.mp x.2.1.isHermitian⟩
  have hrange : Set.range emb = {ρ : Herm(d) | (ρ : MatC(d)).IsDensityMatrix} := by
    ext ρ; simp only [Set.mem_range, Set.mem_ofPred_eq, Matrix.isDensityMatrix_iff]
    exact ⟨fun ⟨⟨_, hA⟩, h⟩ ↦ h ▸ hA, fun hρ ↦ ⟨⟨ρ.1, hρ⟩, by ext; rfl⟩⟩
  exact hrange ▸ isCompact_range (Continuous.subtype_mk continuous_subtype_val _)
/-- The `d`-level quantum GPT on `selfAdjoint (Matrix (Fin d) (Fin d) ℂ)`. -/
def quantumGPT (d : ℕ) [NeZero d] : GPT (Herm(d)) where
  states := {ρ | (ρ : MatC(d)).IsDensityMatrix}
  convex_states _ hρ₁ _ hρ₂ _ _ ha hb hab := Matrix.convex_setOf_isDensityMatrix hρ₁ hρ₂ ha hb hab
  compact_states := isCompact_quantumDensityStates d
  nonempty_states := ⟨quantumMixedState d, by
    simpa [Fintype.card_fin] using (Matrix.isDensityMatrix_inv_card_smul_one (m := Fin d) (𝕜 := ℂ))⟩
  unitEffect := quantumUnitEffect d
  unitEffect_eq_one _ hρ := by simpa [quantumUnitEffect] using hρ.re_trace
  effects := {e | ∀ ρ : Herm(d), (ρ : MatC(d)).IsDensityMatrix → e ρ ∈ Set.Icc (0 : ℝ) 1}
  convex_effects _ he₁ _ he₂ _ _ ha hb hab ρ hρ := convex_Icc 0 1 (he₁ ρ hρ) (he₂ ρ hρ) ha hb hab
  zero_mem_effects _ _ := by simp
  unitEffect_mem_effects ρ hρ := by rw [quantumUnitEffect_apply, hρ.re_trace]; norm_num
  effect_mem_Icc _ he := he
  sub_mem_effects e he ρ hρ := by
    have h := he ρ hρ; change quantumUnitEffect d ρ - e ρ ∈ Set.Icc (0 : ℝ) 1
    rw [quantumUnitEffect_apply, hρ.re_trace]; exact ⟨by linarith [h.2], by linarith [h.1]⟩
@[simp] lemma quantumGPT_states (d : ℕ) [NeZero d] :
    (quantumGPT d).states = {ρ : Herm(d) | (ρ : MatC(d)).IsDensityMatrix} := by rfl
@[simp] lemma quantumGPT_unitEffect (d : ℕ) [NeZero d] :
    (quantumGPT d).unitEffect = quantumUnitEffect d := by rfl
/-- `quantumGPT d` satisfies the no-restriction hypothesis. -/
theorem quantumGPT_isNoRestriction (d : ℕ) [NeZero d] : (quantumGPT d).IsNoRestriction :=
  (GPT.isNoRestriction_iff _).mpr fun _ ↦ Iff.rfl
/-- `quantumMixedState d` is a normalized state of `quantumGPT d`. -/
lemma quantumMixedState_mem_states (d : ℕ) [NeZero d] :
    quantumMixedState d ∈ (quantumGPT d).states := by
  simpa [Fintype.card_fin] using (Matrix.isDensityMatrix_inv_card_smul_one (m := Fin d) (𝕜 := ℂ))
/-- Restriction of a CPTP map `Φ` to self-adjoint matrices. -/
def quantumChannelOfCPTP {d : ℕ} (Φ : Module.End ℂ (MatC(d))) (hΦ : Matrix.IsCPTP Φ) :
    Herm(d) →ₗ[ℝ] Herm(d) where
  toFun ρ := ⟨Φ (ρ : MatC(d)), Matrix.isHermitian_iff_isSelfAdjoint.mp (((Matrix.isCPTP_def Φ).mp
    hΦ).1.isHermitian (Matrix.isHermitian_iff_isSelfAdjoint.mpr ρ.2))⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp [Complex.real_smul]
@[simp] lemma coe_quantumChannelOfCPTP_apply {d : ℕ} (Φ : Module.End ℂ (MatC(d)))
    (hΦ : Matrix.IsCPTP Φ) (ρ : Herm(d)) :
    (quantumChannelOfCPTP Φ hΦ ρ : MatC(d)) = Φ (ρ : MatC(d)) := by rfl
/-- Every CPTP quantum superoperator restricts to a channel in `(quantumGPT d).channels`. -/
theorem quantumChannelOfCPTP_mem_channels {d : ℕ} [NeZero d] (Φ : Module.End ℂ (MatC(d)))
    (hΦ : Matrix.IsCPTP Φ) : quantumChannelOfCPTP Φ hΦ ∈ (quantumGPT d).channels := by
  obtain ⟨hcp, htp⟩ := (Matrix.isCPTP_def Φ).mp hΦ; rw [GPT.mem_channels_iff]; intro ρ hρ
  rw [quantumGPT_states, Set.mem_ofPred_eq, Matrix.isDensityMatrix_iff] at hρ ⊢
  exact ⟨hcp.posSemidef hρ.1, ((Matrix.isTracePreserving_def Φ).mp htp _).trans hρ.2⟩
/-- Unitary conjugation `ρ ↦ U ρ Uᴴ` on `selfAdjoint (Matrix (Fin d) (Fin d) ℂ)`. -/
def quantumUnitaryChannel {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) : Herm(d) →ₗ[ℝ] Herm(d) where
  toFun ρ := ⟨(U : MatC(d)) * (ρ : MatC(d)) * (U : MatC(d))ᴴ, by
    rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]; simp [Matrix.conjTranspose_mul,
      (Matrix.isHermitian_iff_isSelfAdjoint.mpr ρ.2).eq, Matrix.mul_assoc]⟩
  map_add' _ _ := by ext; simp [mul_add, add_mul]
  map_smul' _ _ := by ext; simp
@[simp] lemma coe_quantumUnitaryChannel_apply {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (ρ : Herm(d)) :
    (quantumUnitaryChannel U ρ : MatC(d)) = (U : MatC(d)) * (ρ : MatC(d)) * (U : MatC(d))ᴴ := by rfl
/-- Every unitary conjugation `ρ ↦ U ρ Uᴴ` is both reversible and bistochastic in `quantumGPT d`. -/
theorem quantumUnitaryChannel_mem_reversible_and_biSto {d : ℕ} [NeZero d]
    (U : Matrix.unitaryGroup (Fin d) ℂ) :
    quantumUnitaryChannel U ∈ (quantumGPT d).reversibleChannels ∧
      quantumUnitaryChannel U ∈ (quantumGPT d).biStoChannels (quantumMixedState d) := by
  have hmaps : ∀ W : Matrix.unitaryGroup (Fin d) ℂ,
      Set.MapsTo (quantumUnitaryChannel W) (quantumGPT d).states (quantumGPT d).states :=
    fun W _ hρ ↦ hρ.conj_of_conjTranspose_mul_self
      (by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp W.2)
  have hcomp : ∀ W₁ W₂ : Matrix.unitaryGroup (Fin d) ℂ,
      (quantumUnitaryChannel W₁).comp (quantumUnitaryChannel W₂) =
        quantumUnitaryChannel (W₁ * W₂) := fun _ _ ↦ by
    apply LinearMap.ext; intro _; apply Subtype.ext
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hid : quantumUnitaryChannel (1 : Matrix.unitaryGroup (Fin d) ℂ) = LinearMap.id := by
    apply LinearMap.ext; intro _; apply Subtype.ext; simp
  refine ⟨(GPT.mem_reversibleChannels_iff _).mpr ⟨LinearEquiv.ofLinearMap (quantumUnitaryChannel U)
    (quantumUnitaryChannel U⁻¹) (by rw [hcomp, mul_inv_cancel, hid])
    (by rw [hcomp, inv_mul_cancel, hid]), rfl, hmaps U, hmaps U⁻¹⟩,
    (GPT.mem_biStoChannels_iff _).mpr ⟨(GPT.mem_channels_iff _).mpr (hmaps U), Subtype.ext ?_⟩⟩
  change (U : MatC(d)) * ((d : ℝ)⁻¹ • (1 : MatC(d))) * (U : MatC(d))ᴴ = (d : ℝ)⁻¹ • (1 : MatC(d))
  rw [Matrix.mul_smul, Matrix.smul_mul, mul_one,
    show (U : MatC(d)) * (U : MatC(d))ᴴ = 1 by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2]

/-! ### Spectral Projectors, Ray-Extreme Effects, Purity, and von Neumann Entropy -/
private def eVec {d : ℕ} {A : MatC(d)} (hA : A.IsHermitian) (k : Fin d) : Fin d → ℂ :=
  fun i ↦ (hA.eigenvectorBasis k).ofLp i
private lemma eVec_ortho {d : ℕ} {A : MatC(d)} (hA : A.IsHermitian) (k l : Fin d) :
    star (eVec hA k) ⬝ᵥ eVec hA l = if k = l then 1 else 0 := by
  simpa [eVec, dotProduct, Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun
    (Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2) k) l
private lemma mulVec_eVec {d : ℕ} {A : MatC(d)} (hA : A.IsHermitian) (k : Fin d) :
    A *ᵥ eVec hA k = (hA.eigenvalues k : ℂ) • eVec hA k := by
  ext i; exact congrFun (congrArg WithLp.ofLp (hA.toEuclideanLin_eigenvectorBasis k)) i
private lemma sum_eProj {d : ℕ} {A : MatC(d)} (hA : A.IsHermitian) :
    ∑ k : Fin d, P(eVec hA k) = 1 := by
  ext i j; simpa [pureDensityMatrix, eVec, Matrix.vecMulVec_apply, Matrix.sum_apply,
    Matrix.mul_apply] using congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp
    hA.eigenvectorUnitary.2) i) j
private lemma spectral_decomp {d : ℕ} {A : MatC(d)} (hA : A.IsHermitian) :
    A = ∑ k : Fin d, hA.eigenvalues k • P(eVec hA k) := by
  ext i j; rw [hA.apply_eq_sum_eigenvalues i j, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp [pureDensityMatrix, eVec, Matrix.vecMulVec_apply, Complex.real_smul, mul_assoc]
private lemma re_tr_mul_eProj {d : ℕ} {A : MatC(d)} (hA : A.IsHermitian) (k : Fin d) :
    RCLike.re (A * P(eVec hA k)).trace = hA.eigenvalues k := by
  rw [trace_mul_pureDensityMatrix, mulVec_eVec, dotProduct_smul, eVec_ortho]; simp
private lemma sum_eig_one {d : ℕ} {ρ : MatC(d)} (hρ : ρ.IsDensityMatrix) :
    ∑ k : Fin d, hρ.isHermitian.eigenvalues k = 1 := by
  have htr := hρ.isHermitian.trace_eq_sum_eigenvalues; rw [hρ.trace] at htr
  exact Complex.ofReal_injective (by simpa using htr.symm)
private lemma sub_smul_psd {d : ℕ} {M : MatC(d)} (hM : M.IsHermitian) {c : ℝ}
    (hle : ∀ k : Fin d, c * hM.eigenvalues k ≤ 1) : (1 - c • M).PosSemidef := by
  have hdecomp : 1 - c • M = ∑ k : Fin d, (1 - c * hM.eigenvalues k) • P(eVec hM k) := by
    calc 1 - c • M = (∑ k, P(eVec hM k)) - c • ∑ k, hM.eigenvalues k • P(eVec hM k) := by
          rw [sum_eProj hM, ← spectral_decomp hM]
      _ = _ := by
          rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_smul, sub_smul, one_smul]
  rw [hdecomp]; exact Matrix.posSemidef_sum _ fun k _ ↦ (psd_P _).smul (by linarith [hle k])
/-- Operator-interval characterization of quantum effects: `0 ≤ E ≤ I`. -/
theorem mem_quantumEffects_iff_posSemidef (d : ℕ) [NeZero d] {E : Herm(d)} :
    quantumEffect E ∈ (quantumGPT d).effects ↔
      (E : MatC(d)).PosSemidef ∧ (1 - (E : MatC(d))).PosSemidef := by
  let M : MatC(d) := E; have hM : M.IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr E.2
  constructor
  · intro he
    have heig : ∀ k : Fin d, hM.eigenvalues k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ by
      have hm := he Psa(eVec hM k) (isDensityMatrix_pureDensityMatrix (by simp [eVec_ortho]))
      rwa [quantumEffect_apply, coe_pureDensitySelfAdjoint, re_tr_mul_eProj hM k] at hm
    exact ⟨hM.posSemidef_iff_eigenvalues_nonneg.mpr fun k ↦ (heig k).1,
      by simpa using sub_smul_psd hM (c := 1) fun k ↦ by simpa using (heig k).2⟩
  · rintro ⟨hpos, hsub⟩ ρ hρ; rw [quantumEffect_apply]
    obtain ⟨B, hB⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hρ.posSemidef
    have h1 : RCLike.re (M * (ρ : MatC(d))).trace = RCLike.re (B * M * Bᴴ).trace := by
      rw [hB, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    have h2 : 1 - RCLike.re (M * (ρ : MatC(d))).trace = RCLike.re (B * (1 - M) * Bᴴ).trace := by
      have hc : (B * (1 - M) * Bᴴ).trace = (B * Bᴴ).trace - (B * M * Bᴴ).trace := by
        simp [mul_sub, sub_mul, Matrix.trace_sub]
      rw [congrArg RCLike.re hc, map_sub, Matrix.trace_mul_comm B, ← hB, hρ.re_trace, h1]
    exact ⟨h1 ▸ psd_re_tr_nonneg (hpos.mul_mul_conjTranspose_same B),
      by linarith [psd_re_tr_nonneg (hsub.mul_mul_conjTranspose_same B)]⟩
private lemma mem_qCone_iff (d : ℕ) [NeZero d] {E : Herm(d)} :
    quantumEffect E ∈ (quantumGPT d).effectCone ↔ (E : MatC(d)).PosSemidef := by
  rw [GPT.mem_effectCone_iff]; constructor
  · rintro ⟨r, hr, f, hf, heq⟩; let E₀ := (qEqv d).symm f
    have hf_eq : f = quantumEffect E₀ := ((qEqv d).apply_symm_apply f).symm; rw [hf_eq] at hf heq
    have hE_eq : E = r • E₀ := (qEqv d).injective (by simpa using heq)
    rw [hE_eq]; exact (((mem_quantumEffects_iff_posSemidef d).mp hf).1).smul hr
  · intro hpsd
    have hH := hpsd.isHermitian; have hnn := hH.posSemidef_iff_eigenvalues_nonneg.mp hpsd
    have hre : ((E : MatC(d)).trace).re = ∑ k : Fin d, hH.eigenvalues k := by
      simpa [Complex.re_sum] using congrArg Complex.re hH.trace_eq_sum_eigenvalues
    let R : ℝ := 1 + ((E : MatC(d)).trace).re; have hR : 0 < R := by
      dsimp [R]; rw [hre]; linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ hnn k]
    refine ⟨R, le_of_lt hR, quantumEffect (R⁻¹ • E), (mem_quantumEffects_iff_posSemidef d).mpr
      ⟨hpsd.smul (inv_nonneg.mpr (le_of_lt hR)), sub_smul_psd hH fun k ↦ ?_⟩,
      by rw [quantumEffect_smul, smul_smul, mul_inv_cancel₀ (ne_of_gt hR), one_smul]⟩
    rw [inv_mul_le_iff₀ hR, mul_one]; dsimp [R]; rw [hre]
    linarith [Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) ↦ hnn j) (Finset.mem_univ k)]
private lemma psd_re_tr_mul_pure {d : ℕ} {F : MatC(d)} (hF : F.PosSemidef) {v : Fin d → ℂ}
    (hv : star v ⬝ᵥ v = 1) :
    RCLike.re (F * P(v)).trace ≤ RCLike.re F.trace ∧
      (RCLike.re (F * P(v)).trace = RCLike.re F.trace → F = RCLike.re F.trace • P(v)) := by
  let Q : MatC(d) := 1 - P(v); have hP_sa : P(v)ᴴ = P(v) := (psd_P v).isHermitian.eq
  have hQ_sa : Qᴴ = Q := by simp [Q, Matrix.conjTranspose_sub, hP_sa]
  have hQ_idem : Q * Q = Q := by simp [Q, sub_mul, mul_sub, P_mul_self, hv]
  obtain ⟨B, hFB⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hF
  have htrQ : RCLike.re ((B * Q)ᴴ * (B * Q)).trace =
      RCLike.re F.trace - RCLike.re (F * P(v)).trace := by
    have hc : ((B * Q)ᴴ * (B * Q)).trace = F.trace - (F * P(v)).trace := by
      calc ((B * Q)ᴴ * (B * Q)).trace
          = (Q * (F * Q)).trace := by simp [hFB, Matrix.conjTranspose_mul, hQ_sa, Matrix.mul_assoc]
        _ = (F * (Q * Q)).trace := by rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
        _ = F.trace - (F * P(v)).trace := by rw [hQ_idem]; simp [Q, mul_sub, Matrix.trace_sub]
    rw [hc, map_sub]
  have hpsdQ := Matrix.posSemidef_conjTranspose_mul_self (B * Q)
  refine ⟨by linarith [psd_re_tr_nonneg hpsdQ], fun heq ↦ ?_⟩
  have hFQ : F * Q = 0 := by
    rw [hFB, Matrix.mul_assoc, Matrix.conjTranspose_mul_self_eq_zero.mp
      (hpsdQ.re_trace_eq_zero_iff.mp (by linarith)), mul_zero]
  have hFP : F = F * P(v) := sub_eq_zero.mp (by simpa [Q, mul_sub] using hFQ)
  have hPF : F = P(v) * F := by
    simpa [Matrix.conjTranspose_mul, hP_sa, hF.isHermitian.eq] using congrArg (·ᴴ) hFP
  have htr_real : F.trace = (RCLike.re F.trace : ℂ) :=
    Complex.ext rfl ((Complex.nonneg_iff.mp hF.trace_nonneg).2.symm)
  exact (hPF.trans (congrArg (P(v) * ·) hFP)).trans ((P_mul_mul_P F v).trans
    (by rw [← hFP, htr_real]; ext i j; simp [Complex.real_smul]))
private lemma qCone_ray {d : ℕ} [NeZero d] {c : ℝ} {v : Fin d → ℂ} (hc : 0 < c)
    (hv : star v ⬝ᵥ v = 1) {f g : Module.Dual ℝ (Herm(d))} (hf : f ∈ (quantumGPT d).effectCone)
    (hg : g ∈ (quantumGPT d).effectCone) (hsum : c • quantumEffect Psa(v) = f + g) :
    ∃ r : ℝ, 0 ≤ r ∧ f = r • (c • quantumEffect Psa(v)) := by
  let F := (qEqv d).symm f; let G := (qEqv d).symm g
  have hf_eq : f = quantumEffect F := ((qEqv d).apply_symm_apply f).symm
  have hg_eq : g = quantumEffect G := ((qEqv d).apply_symm_apply g).symm
  have hF_psd := (mem_qCone_iff d).mp (hf_eq ▸ hf); have hG_psd := (mem_qCone_iff d).mp (hg_eq ▸ hg)
  have hmat : (F : MatC(d)) + (G : MatC(d)) = c • P(v) := (congrArg Subtype.val ((qEqv d).injective
    (show qEqv d (c • Psa(v)) = qEqv d (F + G) by simpa [← hf_eq, ← hg_eq] using hsum))).symm
  have htr_sum : RCLike.re (F : MatC(d)).trace + RCLike.re (G : MatC(d)).trace = c := by
    simpa [Matrix.trace_add, Matrix.trace_smul, tr_P, hv, Complex.real_smul] using
      congrArg (fun X ↦ RCLike.re X.trace) hmat
  have htr_mul : RCLike.re ((F : MatC(d)) * P(v)).trace + RCLike.re ((G : MatC(d)) * P(v)).trace =
      c := by
    simpa [add_mul, Matrix.smul_mul, P_mul_self, Matrix.trace_add, Matrix.trace_smul, tr_P, hv,
      Complex.real_smul] using congrArg (fun X ↦ RCLike.re (X * P(v)).trace) hmat
  have hF_ov := psd_re_tr_mul_pure hF_psd hv; have hG_ov := psd_re_tr_mul_pure hG_psd hv
  refine ⟨RCLike.re (F : MatC(d)).trace / c, div_nonneg (psd_re_tr_nonneg hF_psd) (le_of_lt hc), ?_⟩
  have hF_sa : F = (RCLike.re (F : MatC(d)).trace / c) • (c • Psa(v)) := Subtype.ext (by
    change (F : MatC(d)) = _ • c • P(v); rw [smul_smul, div_mul_cancel₀ _ (ne_of_gt hc)]
    exact hF_ov.2 (by linarith [hF_ov.1, hG_ov.1]))
  rw [hf_eq, ← quantumEffect_smul, ← quantumEffect_smul, ← hF_sa]
private lemma qGPT_rayExtreme_iff (d : ℕ) [NeZero d] {e : Module.Dual ℝ (Herm(d))} :
    (quantumGPT d).IsRayExtreme e ↔ ∃ (c : ℝ) (v : Fin d → ℂ),
      0 < c ∧ c ≤ 1 ∧ star v ⬝ᵥ v = 1 ∧ e = c • quantumEffect Psa(v) := by
  rw [GPT.isRayExtreme_iff]; constructor
  · rintro ⟨he, hne, hray⟩; let E := (qEqv d).symm e
    have he_eq : e = quantumEffect E := ((qEqv d).apply_symm_apply e).symm
    rw [he_eq] at he hne hray; obtain ⟨hpsd, _⟩ := (mem_quantumEffects_iff_posSemidef d).mp he
    have hH := hpsd.isHermitian; have heig_nn := hH.posSemidef_iff_eigenvalues_nonneg.mp hpsd
    have hex : ∃ k : Fin d, 0 < hH.eigenvalues k := by
      by_contra! hall; apply hne
      have hE0 : E = 0 := Subtype.ext (by
        rw [spectral_decomp hH]; simp [fun k ↦ le_antisymm (hall k) (heig_nn k)])
      rw [hE0, quantumEffect_zero]
    rcases hex with ⟨k₀, hk₀_pos⟩; let Pk0 := Psa(eVec hH k₀)
    have hk₀_le : hH.eigenvalues k₀ ≤ 1 := by
      have hm := he Pk0 (isDensityMatrix_pureDensityMatrix (by simp [eVec_ortho]))
      rw [quantumEffect_apply, coe_pureDensitySelfAdjoint, re_tr_mul_eProj hH k₀] at hm; exact hm.2
    let F : Herm(d) := hH.eigenvalues k₀ • Pk0; let G : Herm(d) := E - F
    have hF_psd : (F : MatC(d)).PosSemidef := (psd_P _).smul (le_of_lt hk₀_pos)
    have hG_psd : (G : MatC(d)).PosSemidef := by
      have h := spectral_decomp hH; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)] at h
      rw [show (G : MatC(d)) = ∑ k ∈ Finset.univ.erase k₀, hH.eigenvalues k • P(eVec hH k) from
        sub_eq_of_eq_add' h]
      exact Matrix.posSemidef_sum _ fun k _ ↦ (psd_P _).smul (heig_nn k)
    have hsum_eff : quantumEffect E = quantumEffect F + quantumEffect G := by
      rw [← quantumEffect_add, add_sub_cancel]
    obtain ⟨_, ⟨b, _, hbg⟩⟩ := hray (quantumEffect F) ((mem_qCone_iff d).mpr hF_psd)
      (quantumEffect G) ((mem_qCone_iff d).mpr hG_psd) hsum_eff
    have hEk0 : quantumEffect E Pk0 = hH.eigenvalues k₀ := re_tr_mul_eProj hH k₀
    have hFk0 : quantumEffect F Pk0 = hH.eigenvalues k₀ := by
      have hk0_norm : star (eVec hH k₀) ⬝ᵥ eVec hH k₀ = 1 := by simp [eVec_ortho]
      simp [F, Pk0, P_mul_self, tr_P, hk0_norm]
    have hb0 : b = 0 := by
      have h1 := LinearMap.congr_fun hbg Pk0; have h2 := LinearMap.congr_fun hsum_eff Pk0
      simp only [LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul, hEk0, hFk0] at h1 h2
      nlinarith
    have hEF : E = hH.eigenvalues k₀ • Pk0 :=
      sub_eq_zero.mp ((qEqv d).injective (by simpa [hb0] using hbg))
    exact ⟨hH.eigenvalues k₀, eVec hH k₀, hk₀_pos, hk₀_le, by simp [eVec_ortho],
      he_eq.trans ((congrArg quantumEffect hEF).trans (quantumEffect_smul _ _))⟩
  · rintro ⟨c, v, hc_pos, hc_le, hv, rfl⟩; refine ⟨fun ρ hρ ↦ ?_, fun h0 ↦ ?_, fun f hf g hg hsum ↦
      ⟨qCone_ray hc_pos hv hf hg hsum, qCone_ray hc_pos hv hg hf (add_comm f g ▸ hsum)⟩⟩
    · simp only [LinearMap.smul_apply, quantumEffect_apply, coe_pureDensitySelfAdjoint, smul_eq_mul]
      have hnn : 0 ≤ RCLike.re (P(v) * (ρ : MatC(d))).trace := by
        rw [Matrix.trace_mul_comm, trace_mul_pureDensityMatrix]
        exact hρ.posSemidef.re_dotProduct_nonneg v
      have hle := (psd_re_tr_mul_pure hρ.posSemidef hv).1
      rw [hρ.re_trace, Matrix.trace_mul_comm] at hle
      exact ⟨mul_nonneg (le_of_lt hc_pos) hnn, by nlinarith⟩
    · have h := LinearMap.congr_fun h0 Psa(v); simp [P_mul_self, tr_P, hv, ne_of_gt hc_pos] at h
private lemma qGPT_fg_iff (d : ℕ) [NeZero d] {m : ℕ} {M : Fin m → Module.Dual ℝ (Herm(d))} :
    (quantumGPT d).IsFineGrained M ↔
      (quantumGPT d).IsMeasurement M ∧ ∀ a, (quantumGPT d).IsRayExtreme (M a) :=
  (quantumGPT d).isFineGrained_iff_all_rayExtreme (quantumGPT_isNoRestriction d)
private lemma eigenMeas_fg {d : ℕ} [NeZero d] {A : MatC(d)} (hA : A.IsHermitian) :
    (quantumGPT d).IsFineGrained (fun k : Fin d ↦ quantumEffect Psa(eVec hA k)) := by
  rw [qGPT_fg_iff, GPT.isMeasurement_iff]
  have hray : ∀ k : Fin d, (quantumGPT d).IsRayExtreme (quantumEffect Psa(eVec hA k)) := fun k ↦
    (qGPT_rayExtreme_iff d).mpr ⟨1, eVec hA k, zero_lt_one, le_rfl, by simp [eVec_ortho], by simp⟩
  refine ⟨⟨fun k ↦ ((GPT.isRayExtreme_iff _).mp (hray k)).1, ?_⟩, hray⟩
  have h1 : (∑ k : Fin d, Psa(eVec hA k)) = 1 := Subtype.ext (by simpa using sum_eProj hA)
  change ∑ k : Fin d, qEffLin d Psa(eVec hA k) = qEffLin d 1; rw [← map_sum, h1]
/-- The extreme points of `(quantumGPT d).states` are the rank-1 pure density matrices. -/
theorem quantumGPT_extremePoints_eq (d : ℕ) [NeZero d] :
    (quantumGPT d).states.extremePoints ℝ =
      {ρ | ∃ v : Fin d → ℂ, star v ⬝ᵥ v = 1 ∧ ρ = Psa(v)} := by
  let Pset : Set (Herm(d)) := {ρ | ∃ v : Fin d → ℂ, star v ⬝ᵥ v = 1 ∧ ρ = Psa(v)}
  have hstates_eq : (quantumGPT d).states = convexHull ℝ Pset := by
    refine Set.Subset.antisymm (fun ρ hρ ↦ ?_)
      (convexHull_min (by rintro _ ⟨v, hv, rfl⟩; exact isDensityMatrix_pureDensityMatrix hv)
      (quantumGPT d).convex_states)
    have hH := hρ.isHermitian; have hsum := sum_eig_one hρ; rw [convexHull_eq]
    refine ⟨Fin d, Finset.univ, hH.eigenvalues, fun k ↦ Psa(eVec hH k),
      fun k _ ↦ hH.posSemidef_iff_eigenvalues_nonneg.mp hρ.posSemidef k, hsum,
      fun k _ ↦ ⟨eVec hH k, by simp [eVec_ortho], rfl⟩,
      (Finset.centerMass_eq_of_sum_1 _ _ hsum).trans
        (Subtype.ext (by simpa using (spectral_decomp hH).symm))⟩
  refine Set.Subset.antisymm (by rw [hstates_eq]; exact extremePoints_convexHull_subset) ?_
  rintro _ ⟨v, hv, rfl⟩; rw [mem_extremePoints_iff_left]
  refine ⟨isDensityMatrix_pureDensityMatrix hv, fun ρ₁ hρ₁ ρ₂ hρ₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
  have hmul : a * RCLike.re ((ρ₁ : MatC(d)) * P(v)).trace +
      b * RCLike.re ((ρ₂ : MatC(d)) * P(v)).trace = 1 := by
    simpa [add_mul, Matrix.smul_mul, P_mul_self, Matrix.trace_add, Matrix.trace_smul, tr_P, hv,
      Complex.real_smul] using congrArg (fun X : MatC(d) ↦ RCLike.re (X * P(v)).trace)
      (congrArg Subtype.val hcomb)
  have hov1 := psd_re_tr_mul_pure hρ₁.posSemidef hv; rw [hρ₁.re_trace, one_smul] at hov1
  have hov2 := psd_re_tr_mul_pure hρ₂.posSemidef hv; rw [hρ₂.re_trace] at hov2
  exact Subtype.ext (hov1.2 (by nlinarith [hov1.1, hov2.1]))
/-- Operational purity in `quantumGPT d` coincides with geometric extremality of the state space. -/
theorem quantumGPT_isPureState_iff_extremePoint (d : ℕ) [NeZero d] {ρ : Herm(d)} :
    (quantumGPT d).IsPureState ρ ↔ ρ ∈ (quantumGPT d).states.extremePoints ℝ := by
  rw [GPT.isPureState_iff, quantumGPT_extremePoints_eq]; constructor
  · rintro ⟨hρ, k, M, hfg, a, ha⟩
    obtain ⟨c, v, hc_pos, hc_le, hv, hMa⟩ :=
      (qGPT_rayExtreme_iff d).mp ((qGPT_fg_iff d).mp hfg |>.2 a)
    rw [hMa] at ha; simp only [LinearMap.smul_apply, quantumEffect_apply,
      coe_pureDensitySelfAdjoint, smul_eq_mul, Matrix.trace_mul_comm P(v)] at ha
    have hov := psd_re_tr_mul_pure hρ.posSemidef hv; rw [hρ.re_trace, one_smul] at hov
    have hnn : 0 ≤ RCLike.re ((ρ : MatC(d)) * P(v)).trace := by
      rw [trace_mul_pureDensityMatrix]; exact hρ.posSemidef.re_dotProduct_nonneg v
    exact ⟨v, hv, Subtype.ext (hov.2 (by nlinarith [hov.1]))⟩
  · rintro ⟨v, hv, rfl⟩; have hρ : P(v).IsDensityMatrix := isDensityMatrix_pureDensityMatrix hv
    have hH := hρ.isHermitian; obtain ⟨k₀, _, hk₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (by rw [sum_eig_one hρ]; exact one_ne_zero)
    have hidem : (hH.eigenvalues k₀ : ℂ) • eVec hH k₀ =
        ((hH.eigenvalues k₀ : ℂ) * (hH.eigenvalues k₀ : ℂ)) • eVec hH k₀ := by
      calc (hH.eigenvalues k₀ : ℂ) • eVec hH k₀
          = (P(v) * P(v)) *ᵥ eVec hH k₀ := by rw [P_mul_self, hv, one_smul, mulVec_eVec]
        _ = _ := by
            rw [← Matrix.mulVec_mulVec, mulVec_eVec, Matrix.mulVec_smul, mulVec_eVec, smul_smul]
    have hsq : hH.eigenvalues k₀ = hH.eigenvalues k₀ * hH.eigenvalues k₀ := Complex.ofReal_injective
      (by simpa [dotProduct_smul, eVec_ortho] using congrArg (star (eVec hH k₀) ⬝ᵥ ·) hidem)
    have hk₀_one : hH.eigenvalues k₀ = 1 := mul_left_cancel₀ hk₀_ne (by linarith)
    refine ⟨hρ, d, fun k ↦ quantumEffect Psa(eVec hH k), eigenMeas_fg hH, k₀, ?_⟩
    rw [quantumEffect_apply, coe_pureDensitySelfAdjoint, coe_pureDensitySelfAdjoint,
      Matrix.trace_mul_comm, re_tr_mul_eProj hH k₀, hk₀_one]
/-- Operational Short-Wehner measurement entropy on `quantumGPT d` equals von Neumann entropy. -/
theorem quantumGPT_measurementEntropy_eq_vonNeumann (d : ℕ) [NeZero d] {ρ : Herm(d)} (hρ : ρ ∈
    (quantumGPT d).states) : (quantumGPT d).measurementEntropy ρ = Matrix.vonNeumannEntropy (ρ :
    MatC(d)) := by
  have hH : (ρ : MatC(d)).IsHermitian := hρ.isHermitian
  have hvn := hH.vonNeumannEntropy_eq_sum_negMulLog; have hmem : Matrix.vonNeumannEntropy (ρ :
    MatC(d)) ∈ (quantumGPT d).fineGrainedOutcomeEntropies ρ := by
    rw [GPT.mem_fineGrainedOutcomeEntropies_iff]
    refine ⟨d, fun k ↦ quantumEffect Psa(eVec hH k), eigenMeas_fg hH, ?_⟩
    rw [hvn]; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [quantumEffect_apply, coe_pureDensitySelfAdjoint, Matrix.trace_mul_comm, re_tr_mul_eProj
        hH k]
  rw [GPT.measurementEntropy_def]; refine le_antisymm (csInf_le ((quantumGPT
    d).bddBelow_fineGrainedOutcomeEntropies hρ) hmem) (le_csInf ⟨_, hmem⟩ fun s hs ↦ ?_)
  rw [GPT.mem_fineGrainedOutcomeEntropies_iff] at hs; rcases hs with ⟨m, M, hfg, rfl⟩; choose c ψ
    hc_pos hc_le hψ hMa using fun a ↦ (qGPT_rayExtreme_iff d).mp ((qGPT_fg_iff d).mp hfg |>.2 a)
  have hmeas := (GPT.isMeasurement_iff _).mp ((qGPT_fg_iff d).mp hfg).1
  have hres_one : ∑ a : Fin m, c a • P(ψ a) = 1 := by
    have h1 : ∑ a : Fin m, qEqv d (c a • Psa(ψ a)) = qEqv d 1 :=
      (Finset.sum_congr rfl fun a _ ↦ by simp [← hMa a]).trans hmeas.2
    rw [← map_sum] at h1; simpa using congrArg Subtype.val ((qEqv d).injective h1)
  let p : Fin m → Fin d → ℝ := fun a k ↦ RCLike.re (P(ψ a) * P(eVec hH k)).trace; rw [hvn]
  refine sum_negMulLog_le (hH.posSemidef_iff_eigenvalues_nonneg.mp hρ.posSemidef) hc_pos hc_le (p
    := p) (fun a k ↦ ?_) (fun a ↦ ?_) (fun k ↦ ?_) (fun a ↦ ?_)
  · dsimp [p]; rw [trace_mul_pureDensityMatrix]; exact (psd_P (ψ a)).re_dotProduct_nonneg _
  · have htr : ((P(ψ a) * ∑ k, P(eVec hH k)).trace).re = 1 := by
      rw [sum_eProj hH, mul_one, tr_P, hψ a, Complex.one_re]
    simpa [p, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum] using htr
  · have hk_norm : star (eVec hH k) ⬝ᵥ eVec hH k = 1 := by simp [eVec_ortho]
    have htr : (((∑ a, c a • P(ψ a)) * P(eVec hH k)).trace).re = 1 := by
      rw [hres_one, one_mul, tr_P, hk_norm, Complex.one_re]
    simpa [p, Finset.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul,
      Complex.real_smul, Complex.re_sum, Complex.mul_re] using htr
  · rw [hMa a]
    simp only [LinearMap.smul_apply, quantumEffect_apply, coe_pureDensitySelfAdjoint, smul_eq_mul]
    congr 1; rw [congrArg (fun X ↦ RCLike.re (P(ψ a) * X).trace) (spectral_decomp hH)]
    simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
      Complex.real_smul, RCLike.re_eq_complex_re, Complex.re_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp [p]; simp [Complex.mul_re, mul_comm]

end Papers.arxiv_2406_08803
