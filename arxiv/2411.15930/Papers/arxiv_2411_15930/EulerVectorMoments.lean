module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael B. Giles, "Strong convergence of
   path sensitivities", arXiv:2411.15930, https://arxiv.org/abs/2411.15930. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2411_15930.VectorMoments

/-!
# Uniform-in-$h$ Euler–Maruyama $L^p$ Moment Bounds for Vector SDEs and Sensitivities

Establishes timestep-independent $L^p$ running-supremum moment bounds on $[0, T]$ for the
continuous Euler–Maruyama discretizations of Section 4.1 (`Vector SDEs and vector parameters`,
`SDE_analysis.tex:478-490`) in Michael B. Giles, *Strong convergence of path sensitivities*
(`arXiv:2411.15930v1`):
1. `eulerVectorStateSDE_memLp_and_rpow_sSup_le`: uniform $L^p$ moment bound for the Euler vector
   state $\widehat{S}_t \in \mathbb{R}^d$.
2. `eulerVectorFirstSensitivitySDE_memLp_and_rpow_sSup_le`: uniform $L^p$ moment bound for the
   Euler Jacobian sensitivity matrix $\widehat{J}_{i,j}(t) \in \mathbb{R}^{d \times r}$.
3. `eulerVectorSecondSensitivitySDE_memLp_and_rpow_sSup_le`: uniform $L^p$ moment bound for the
   Euler Hessian sensitivity tensor $\widehat{H}_{i,j,k}(t) \in \mathbb{R}^{d \times r \times r}$.

## Main declarations

* `Papers.«arxiv-2411.15930».eulerVectorStateSDE_memLp_and_rpow_sSup_le`.
* `Papers.«arxiv-2411.15930».eulerVectorFirstSensitivitySDE_memLp_and_rpow_sSup_le`.
* `Papers.«arxiv-2411.15930».eulerVectorSecondSensitivitySDE_memLp_and_rpow_sSup_le`.

## Source correspondence

* `SDE_analysis.tex` (`arXiv:2411.15930v1`):
  * Section 4.1 (`SDE_analysis.tex:478-490`): uniform-in-$h$ $L^p$ running-supremum moment bounds
    for Euler–Maruyama vector state, Jacobian first-sensitivity, and Hessian second-sensitivity
    processes.

-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset Real TauCeti TauCeti.Probability
open scoped BigOperators NNReal ENNReal Topology

namespace Papers.arxiv_2411_15930

section EulerVectorMomentBounds

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

private lemma integral_add5_eq {f₁ f₂ f₃ f₄ f₅ : Ω → ℝ}
    (h₁ : Integrable f₁ P) (h₂ : Integrable f₂ P) (h₃ : Integrable f₃ P)
    (h₄ : Integrable f₄ P) (h₅ : Integrable f₅ P) :
    (∫ ω, (f₁ ω + f₂ ω + f₃ ω + f₄ ω + f₅ ω) ∂P) =
      ∫ ω, f₁ ω ∂P + ∫ ω, f₂ ω ∂P + ∫ ω, f₃ ω ∂P + ∫ ω, f₄ ω ∂P + ∫ ω, f₅ ω ∂P := by
  have h₁₂ : Integrable (fun ω ↦ f₁ ω + f₂ ω) P := h₁.add h₂
  have h₁₂₃ : Integrable (fun ω ↦ f₁ ω + f₂ ω + f₃ ω) P := h₁₂.add h₃
  have h₁₂₃₄ : Integrable (fun ω ↦ f₁ ω + f₂ ω + f₃ ω + f₄ ω) P := h₁₂₃.add h₄
  rw [integral_add h₁₂₃₄ h₅, integral_add h₁₂₃ h₄, integral_add h₁₂ h₃, integral_add h₁ h₂]

/-- **Uniform-in-$h$ $L^p$ running-supremum moment bound for the Euler vector state SDE**
(`SDE_analysis.tex:128-131, 480-489`). -/
theorem eulerVectorStateSDE_memLp_and_rpow_sSup_le [IsProbabilityMeasure P]
    {d m r : ℕ} {W : ℝ≥0 → Ω → Fin m → ℝ}
    (hW : ∀ l : Fin m, IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω l) P)
    (hc : ∀ l : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω l))
    {a : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → ℝ}
    {b : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → ℝ}
    {θ : Fin r → ℝ} {L_a L_b : ℝ} (hLa : 0 ≤ L_a) (hLb : 0 ≤ L_b)
    (ha_lip : ∀ x y i, |a θ x i - a θ y i| ≤ L_a * ∑ q : Fin d, |x q - y q|)
    (hb_lip : ∀ x y i l, |b θ x i l - b θ y i l| ≤ L_b * ∑ q : Fin d, |x q - y q|)
    (T : ℝ≥0) {p : ℝ} (hp : 2 ≤ p)
    {S₀ : Ω → Fin d → ℝ} (hS₀_lp : ∀ i : Fin d, MemLp (fun ω ↦ S₀ ω i) (ENNReal.ofReal p) P)
    {h : ℝ≥0} {Shat : ℝ≥0 → Ω → Fin d → ℝ}
    (hShat : IsEulerVectorStateSDE hW a b θ h S₀ Shat) :
    (∀ i : Fin d, MemLp (fun ω ↦ sSup ((fun t ↦ |Shat t ω i|) '' Set.Icc 0 T))
        (ENNReal.ofReal p) P) ∧
      ∃ c₁_hat : ℝ, 0 ≤ c₁_hat ∧
        ∀ (h' : ℝ≥0) (Shat' : ℝ≥0 → Ω → Fin d → ℝ),
          IsEulerVectorStateSDE hW a b θ h' S₀ Shat' →
          ∑ i : Fin d, ∫ ω, (sSup ((fun t ↦ |Shat' t ω i|) '' Set.Icc 0 T)) ^ p ∂P ≤ c₁_hat := by
  let A₀ (i : Fin d) (ω : Ω) : ℝ := |a θ 0 i| + L_a * ∑ q : Fin d, |S₀ ω q|
  let B₀ (i : Fin d) (l : Fin m) (ω : Ω) : ℝ := |b θ 0 i l| + L_b * ∑ q : Fin d, |S₀ ω q|
  have hsumS₀_lp : MemLp (fun ω ↦ ∑ q : Fin d, |S₀ ω q|) (ENNReal.ofReal p) P :=
    memLp_sum_finset Finset.univ fun q _ ↦ (hS₀_lp q).norm
  have hA₀_lp (i : Fin d) : MemLp (A₀ i) (ENNReal.ofReal p) P :=
    (memLp_const |a θ 0 i|).add (hsumS₀_lp.const_mul L_a)
  have hB₀_lp (i : Fin d) (l : Fin m) : MemLp (B₀ i l) (ENNReal.ofReal p) P :=
    (memLp_const |b θ 0 i l|).add (hsumS₀_lp.const_mul L_b)
  let c_init : ℝ := ∑ i : Fin d, ∫ ω, |S₀ ω i| ^ p ∂P
  let c_A : ℝ := ∑ i : Fin d, ∫ ω, |A₀ i ω| ^ p ∂P
  let c_B : ℝ := ∑ i : Fin d, ∑ l : Fin m, ∫ ω, |B₀ i l ω| ^ p ∂P
  have hc_init_nn : 0 ≤ c_init := Finset.sum_nonneg fun _ _ ↦
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hc_A_nn : 0 ≤ c_A := Finset.sum_nonneg fun _ _ ↦
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hc_B_nn : 0 ≤ c_B := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  let c₁_hat : ℝ := (2 : ℝ) ^ (p - 1) * c_init +
    (2 : ℝ) ^ (p - 1) * multiConstShortTimeConst (Fintype.card (Fin d)) m p L_a L_b 0 T c_A c_B *
      (T : ℝ) ^ (p / 2)
  have hc₁_nn : 0 ≤ c₁_hat := by
    dsimp [c₁_hat]
    have := multiConstShortTimeConst_nonneg (N := Fintype.card (Fin d)) (m := m) hp hLa hLb
      (zero_le : (0 : ℝ≥0) ≤ T) hc_A_nn hc_B_nn
    positivity
  have hstep (h' : ℝ≥0) (Shat' : ℝ≥0 → Ω → Fin d → ℝ)
      (hShat' : IsEulerVectorStateSDE hW a b θ h' S₀ Shat') :
      (∀ i : Fin d, MemLp (fun ω ↦ sSup ((fun t ↦ |Shat' t ω i|) '' Set.Icc 0 T))
          (ENNReal.ofReal p) P) ∧
        ∑ i : Fin d, ∫ ω, (sSup ((fun t ↦ |Shat' t ω i|) '' Set.Icc 0 T)) ^ p ∂P ≤ c₁_hat := by
    have hproc (i : Fin d) := (isEulerVectorStateSDE_iff hW a b θ h' S₀ Shat').mp hShat' i
    have hμ_b (i : Fin d) : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T,
        |a θ (Shat' (floorStep h' s) ω) i| ≤ |A₀ i ω| +
          L_a * ∑ q : Fin d, sSup ((fun u ↦ |Shat' u ω q - Shat' 0 ω q|) '' Set.Icc 0 s) := by
      filter_upwards [ae_all_iff.mpr fun q : Fin d ↦ (hproc q).ae_continuous,
        ae_all_iff.mpr fun q : Fin d ↦ (hproc q).zero_ae_eq hc] with ω hcS h0 s _
      have h1 : |a θ (Shat' (floorStep h' s) ω) i| ≤
          |a θ 0 i| + |a θ (Shat' (floorStep h' s) ω) i - a θ 0 i| := by
        simpa using abs_add_le (a θ 0 i) (a θ (Shat' (floorStep h' s) ω) i - a θ 0 i)
      have h2 : |a θ (Shat' (floorStep h' s) ω) i - a θ 0 i| ≤
          L_a * ∑ q : Fin d, (|S₀ ω q| +
            sSup ((fun u ↦ |Shat' u ω q - Shat' 0 ω q|) '' Set.Icc 0 s)) := by
        refine (ha_lip _ 0 i).trans (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun q _ ↦ ?_) hLa)
        simp only [Pi.zero_apply, sub_zero]
        calc |Shat' (floorStep h' s) ω q|
            ≤ |Shat' 0 ω q| + |Shat' (floorStep h' s) ω q - Shat' 0 ω q| := by
              simpa using abs_add_le (Shat' 0 ω q) (Shat' (floorStep h' s) ω q - Shat' 0 ω q)
          _ = |S₀ ω q| + |Shat' (floorStep h' s) ω q - Shat' 0 ω q| :=
              congr_arg (· + _) (congr_arg abs (h0 q))
          _ ≤ _ := add_le_add le_rfl
              (le_csSup (isCompact_Icc.image ((hcS q).sub continuous_const).abs).bddAbove
                ⟨floorStep h' s, ⟨zero_le, floorStep_le h' s⟩, rfl⟩)
      rw [Finset.sum_add_distrib, mul_add] at h2
      have hA_nn : 0 ≤ A₀ i ω :=
        add_nonneg (abs_nonneg _) (mul_nonneg hLa (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
      rw [abs_of_nonneg hA_nn]; dsimp only [A₀]; linarith
    have hσ_b (i : Fin d) (l : Fin m) : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T,
        |b θ (Shat' (floorStep h' s) ω) i l| ≤ |B₀ i l ω| +
          L_b * ∑ q : Fin d, sSup ((fun u ↦ |Shat' u ω q - Shat' 0 ω q|) '' Set.Icc 0 s) := by
      filter_upwards [ae_all_iff.mpr fun q : Fin d ↦ (hproc q).ae_continuous,
        ae_all_iff.mpr fun q : Fin d ↦ (hproc q).zero_ae_eq hc] with ω hcS h0 s _
      have h1 : |b θ (Shat' (floorStep h' s) ω) i l| ≤
          |b θ 0 i l| + |b θ (Shat' (floorStep h' s) ω) i l - b θ 0 i l| := by
        simpa using abs_add_le (b θ 0 i l) (b θ (Shat' (floorStep h' s) ω) i l - b θ 0 i l)
      have h2 : |b θ (Shat' (floorStep h' s) ω) i l - b θ 0 i l| ≤
          L_b * ∑ q : Fin d, (|S₀ ω q| +
            sSup ((fun u ↦ |Shat' u ω q - Shat' 0 ω q|) '' Set.Icc 0 s)) := by
        refine (hb_lip _ 0 i l).trans (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun q _ ↦ ?_) hLb)
        simp only [Pi.zero_apply, sub_zero]
        calc |Shat' (floorStep h' s) ω q|
            ≤ |Shat' 0 ω q| + |Shat' (floorStep h' s) ω q - Shat' 0 ω q| := by
              simpa using abs_add_le (Shat' 0 ω q) (Shat' (floorStep h' s) ω q - Shat' 0 ω q)
          _ = |S₀ ω q| + |Shat' (floorStep h' s) ω q - Shat' 0 ω q| :=
              congr_arg (· + _) (congr_arg abs (h0 q))
          _ ≤ _ := add_le_add le_rfl
              (le_csSup (isCompact_Icc.image ((hcS q).sub continuous_const).abs).bddAbove
                ⟨floorStep h' s, ⟨zero_le, floorStep_le h' s⟩, rfl⟩)
      rw [Finset.sum_add_distrib, mul_add] at h2
      have hB_nn : 0 ≤ B₀ i l ω :=
        add_nonneg (abs_nonneg _) (mul_nonneg hLb (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
      rw [abs_of_nonneg hB_nn]; dsimp only [B₀]; linarith
    exact localized_multiItoSystem_sSup_le hW hc hproc T hp hS₀_lp hc_init_nn le_rfl hLa hLb
      hc_A_nn hc_B_nn hA₀_lp hB₀_lp le_rfl le_rfl hμ_b hσ_b
  exact ⟨(hstep h Shat hShat).1, c₁_hat, hc₁_nn, fun h' Shat' hh' ↦ (hstep h' Shat' hh').2⟩

/-- **Uniform-in-$h$ $L^p$ running-supremum moment bound for the Euler Jacobian sensitivity matrix**
$\widehat{J}_{i,j}(t)$ (`SDE_analysis.tex:484`). -/
theorem eulerVectorFirstSensitivitySDE_memLp_and_rpow_sSup_le [IsProbabilityMeasure P]
    {d m r : ℕ} {W : ℝ≥0 → Ω → Fin m → ℝ}
    (hW : ∀ l : Fin m, IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω l) P)
    (hc : ∀ l : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω l))
    {a' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin d → ℝ}
    {da : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin r → ℝ}
    {b' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin d → ℝ}
    {db : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin r → ℝ}
    {θ : Fin r → ℝ} {L_a L_b : ℝ} (hLa : 0 ≤ L_a) (hLb : 0 ≤ L_b)
    (ha'_bdd : ∀ x i q, |a' θ x i q| ≤ L_a) (hda_bdd : ∀ x i j, |da θ x i j| ≤ L_a)
    (hb'_bdd : ∀ x i l q, |b' θ x i l q| ≤ L_b) (hdb_bdd : ∀ x i l j, |db θ x i l j| ≤ L_b)
    (T : ℝ≥0) {p : ℝ} (hp : 2 ≤ p)
    {J₀ : Ω → Fin d → Fin r → ℝ}
    (hJ₀_lp : ∀ (i : Fin d) (j : Fin r), MemLp (fun ω ↦ J₀ ω i j) (ENNReal.ofReal p) P)
    {h : ℝ≥0} {Shat : ℝ≥0 → Ω → Fin d → ℝ} {Jhat : ℝ≥0 → Ω → Fin d → Fin r → ℝ}
    (hJhat : IsEulerVectorFirstSensitivitySDE hW a' da b' db θ h Shat J₀ Jhat) :
    (∀ (i : Fin d) (j : Fin r),
      MemLp (fun ω ↦ sSup ((fun t ↦ |Jhat t ω i j|) '' Set.Icc 0 T)) (ENNReal.ofReal p) P) ∧
      ∃ c₁_hat : ℝ, 0 ≤ c₁_hat ∧
        ∀ (h' : ℝ≥0) (Shat' : ℝ≥0 → Ω → Fin d → ℝ) (Jhat' : ℝ≥0 → Ω → Fin d → Fin r → ℝ),
          IsEulerVectorFirstSensitivitySDE hW a' da b' db θ h' Shat' J₀ Jhat' →
          ∑ x : Fin d × Fin r,
            ∫ ω, (sSup ((fun t ↦ |Jhat' t ω x.1 x.2|) '' Set.Icc 0 T)) ^ p ∂P ≤ c₁_hat := by
  let A₀ (x : Fin d × Fin r) (ω : Ω) : ℝ := L_a + L_a * ∑ q : Fin d, |J₀ ω q x.2|
  let B₀ (x : Fin d × Fin r) (_ : Fin m) (ω : Ω) : ℝ := L_b + L_b * ∑ q : Fin d, |J₀ ω q x.2|
  have hA₀_lp (x : Fin d × Fin r) : MemLp (A₀ x) (ENNReal.ofReal p) P :=
    (memLp_const L_a).add
      ((memLp_sum_finset Finset.univ fun q _ ↦ (hJ₀_lp q x.2).norm).const_mul L_a)
  have hB₀_lp (x : Fin d × Fin r) (l : Fin m) : MemLp (B₀ x l) (ENNReal.ofReal p) P :=
    (memLp_const L_b).add
      ((memLp_sum_finset Finset.univ fun q _ ↦ (hJ₀_lp q x.2).norm).const_mul L_b)
  let c_init : ℝ := ∑ x : Fin d × Fin r, ∫ ω, |J₀ ω x.1 x.2| ^ p ∂P
  let c_A : ℝ := ∑ x : Fin d × Fin r, ∫ ω, |A₀ x ω| ^ p ∂P
  let c_B : ℝ := ∑ x : Fin d × Fin r, ∑ l : Fin m, ∫ ω, |B₀ x l ω| ^ p ∂P
  have hc_init_nn : 0 ≤ c_init := Finset.sum_nonneg fun _ _ ↦
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hc_A_nn : 0 ≤ c_A := Finset.sum_nonneg fun _ _ ↦
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hc_B_nn : 0 ≤ c_B := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  let c₁_hat : ℝ := (2 : ℝ) ^ (p - 1) * c_init +
    (2 : ℝ) ^ (p - 1) *
      multiConstShortTimeConst (Fintype.card (Fin d × Fin r)) m p L_a L_b 0 T c_A c_B *
      (T : ℝ) ^ (p / 2)
  have hc₁_nn : 0 ≤ c₁_hat := by
    dsimp [c₁_hat]
    have := multiConstShortTimeConst_nonneg (N := Fintype.card (Fin d × Fin r)) (m := m) hp hLa hLb
      (zero_le : (0 : ℝ≥0) ≤ T) hc_A_nn hc_B_nn
    positivity
  have hstep (h' : ℝ≥0) (Shat' : ℝ≥0 → Ω → Fin d → ℝ)
      (Jhat' : ℝ≥0 → Ω → Fin d → Fin r → ℝ)
      (hJhat' : IsEulerVectorFirstSensitivitySDE hW a' da b' db θ h' Shat' J₀ Jhat') :
      (∀ x : Fin d × Fin r,
        MemLp (fun ω ↦ sSup ((fun t ↦ |Jhat' t ω x.1 x.2|) '' Set.Icc 0 T))
          (ENNReal.ofReal p) P) ∧
        ∑ x : Fin d × Fin r,
          ∫ ω, (sSup ((fun t ↦ |Jhat' t ω x.1 x.2|) '' Set.Icc 0 T)) ^ p ∂P ≤ c₁_hat := by
    have hproc (x : Fin d × Fin r) :=
      (isEulerVectorFirstSensitivitySDE_iff hW a' da b' db θ h' Shat' J₀ Jhat').mp hJhat' x.1 x.2
    have hμ_b (x : Fin d × Fin r) : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T,
        |da θ (Shat' (floorStep h' s) ω) x.1 x.2 +
          ∑ q : Fin d, a' θ (Shat' (floorStep h' s) ω) x.1 q *
            Jhat' (floorStep h' s) ω q x.2| ≤
          |A₀ x ω| + L_a * ∑ y : Fin d × Fin r,
            sSup ((fun u ↦ |Jhat' u ω y.1 y.2 - Jhat' 0 ω y.1 y.2|) '' Set.Icc 0 s) := by
      filter_upwards [ae_all_iff.mpr fun y : Fin d × Fin r ↦ (hproc y).ae_continuous,
        ae_all_iff.mpr fun y : Fin d × Fin r ↦ (hproc y).zero_ae_eq hc] with ω hcJ h0 s _
      have h1 := (abs_add_le (da θ (Shat' (floorStep h' s) ω) x.1 x.2)
          (∑ q : Fin d, a' θ (Shat' (floorStep h' s) ω) x.1 q *
            Jhat' (floorStep h' s) ω q x.2)).trans
        (add_le_add (hda_bdd _ x.1 x.2) (Finset.abs_sum_le_sum_abs _ Finset.univ))
      have h2 : (∑ q : Fin d, |a' θ (Shat' (floorStep h' s) ω) x.1 q *
            Jhat' (floorStep h' s) ω q x.2|) ≤
          L_a * ∑ q : Fin d, (|J₀ ω q x.2| +
            sSup ((fun u ↦ |Jhat' u ω q x.2 - Jhat' 0 ω q x.2|) '' Set.Icc 0 s)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun q _ ↦ ?_
        rw [abs_mul]
        refine mul_le_mul (ha'_bdd _ x.1 q) ?_ (abs_nonneg _) hLa
        calc |Jhat' (floorStep h' s) ω q x.2|
            ≤ |Jhat' 0 ω q x.2| + |Jhat' (floorStep h' s) ω q x.2 - Jhat' 0 ω q x.2| := by
              simpa using abs_add_le (Jhat' 0 ω q x.2)
                (Jhat' (floorStep h' s) ω q x.2 - Jhat' 0 ω q x.2)
          _ = |J₀ ω q x.2| + |Jhat' (floorStep h' s) ω q x.2 - Jhat' 0 ω q x.2| :=
              congr_arg (· + _) (congr_arg abs (h0 (q, x.2)))
          _ ≤ _ := add_le_add le_rfl
              (le_csSup (isCompact_Icc.image ((hcJ (q, x.2)).sub continuous_const).abs).bddAbove
                ⟨floorStep h' s, ⟨zero_le, floorStep_le h' s⟩, rfl⟩)
      rw [Finset.sum_add_distrib, mul_add] at h2
      have hslice := sum_slice_prod_le_vec
        (f := fun y : Fin d × Fin r ↦
          sSup ((fun u ↦ |Jhat' u ω y.1 y.2 - Jhat' 0 ω y.1 y.2|) '' Set.Icc 0 s))
        (fun y ↦ sSup_abs_Icc_nonneg_vec zero_le ((hcJ y).sub continuous_const)) x.2
      have hA_nn : 0 ≤ A₀ x ω :=
        add_nonneg hLa (mul_nonneg hLa (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
      rw [abs_of_nonneg hA_nn]; dsimp only [A₀]
      linarith [mul_le_mul_of_nonneg_left hslice hLa]
    have hσ_b (x : Fin d × Fin r) (l : Fin m) : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T,
        |db θ (Shat' (floorStep h' s) ω) x.1 l x.2 +
          ∑ q : Fin d, b' θ (Shat' (floorStep h' s) ω) x.1 l q *
            Jhat' (floorStep h' s) ω q x.2| ≤
          |B₀ x l ω| + L_b * ∑ y : Fin d × Fin r,
            sSup ((fun u ↦ |Jhat' u ω y.1 y.2 - Jhat' 0 ω y.1 y.2|) '' Set.Icc 0 s) := by
      filter_upwards [ae_all_iff.mpr fun y : Fin d × Fin r ↦ (hproc y).ae_continuous,
        ae_all_iff.mpr fun y : Fin d × Fin r ↦ (hproc y).zero_ae_eq hc] with ω hcJ h0 s _
      have h1 := (abs_add_le (db θ (Shat' (floorStep h' s) ω) x.1 l x.2)
          (∑ q : Fin d, b' θ (Shat' (floorStep h' s) ω) x.1 l q *
            Jhat' (floorStep h' s) ω q x.2)).trans
        (add_le_add (hdb_bdd _ x.1 l x.2) (Finset.abs_sum_le_sum_abs _ Finset.univ))
      have h2 : (∑ q : Fin d, |b' θ (Shat' (floorStep h' s) ω) x.1 l q *
            Jhat' (floorStep h' s) ω q x.2|) ≤
          L_b * ∑ q : Fin d, (|J₀ ω q x.2| +
            sSup ((fun u ↦ |Jhat' u ω q x.2 - Jhat' 0 ω q x.2|) '' Set.Icc 0 s)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun q _ ↦ ?_
        rw [abs_mul]
        refine mul_le_mul (hb'_bdd _ x.1 l q) ?_ (abs_nonneg _) hLb
        calc |Jhat' (floorStep h' s) ω q x.2|
            ≤ |Jhat' 0 ω q x.2| + |Jhat' (floorStep h' s) ω q x.2 - Jhat' 0 ω q x.2| := by
              simpa using abs_add_le (Jhat' 0 ω q x.2)
                (Jhat' (floorStep h' s) ω q x.2 - Jhat' 0 ω q x.2)
          _ = |J₀ ω q x.2| + |Jhat' (floorStep h' s) ω q x.2 - Jhat' 0 ω q x.2| :=
              congr_arg (· + _) (congr_arg abs (h0 (q, x.2)))
          _ ≤ _ := add_le_add le_rfl
              (le_csSup (isCompact_Icc.image ((hcJ (q, x.2)).sub continuous_const).abs).bddAbove
                ⟨floorStep h' s, ⟨zero_le, floorStep_le h' s⟩, rfl⟩)
      rw [Finset.sum_add_distrib, mul_add] at h2
      have hslice := sum_slice_prod_le_vec
        (f := fun y : Fin d × Fin r ↦
          sSup ((fun u ↦ |Jhat' u ω y.1 y.2 - Jhat' 0 ω y.1 y.2|) '' Set.Icc 0 s))
        (fun y ↦ sSup_abs_Icc_nonneg_vec zero_le ((hcJ y).sub continuous_const)) x.2
      have hB_nn : 0 ≤ B₀ x l ω :=
        add_nonneg hLb (mul_nonneg hLb (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
      rw [abs_of_nonneg hB_nn]; dsimp only [B₀]
      linarith [mul_le_mul_of_nonneg_left hslice hLb]
    exact localized_multiItoSystem_sSup_le hW hc hproc T hp (fun x ↦ hJ₀_lp x.1 x.2)
      hc_init_nn le_rfl hLa hLb hc_A_nn hc_B_nn hA₀_lp hB₀_lp le_rfl le_rfl hμ_b hσ_b
  exact ⟨fun i j ↦ (hstep h Shat Jhat hJhat).1 (i, j), c₁_hat, hc₁_nn,
    fun h' Shat' Jhat' hh' ↦ (hstep h' Shat' Jhat' hh').2⟩

/-- **Uniform-in-$h$ $L^p$ running-supremum moment bound for the Euler Hessian sensitivity tensor**
$\widehat{H}_{i,j,k}(t)$ (`SDE_analysis.tex:485, 523-525`). -/
theorem eulerVectorSecondSensitivitySDE_memLp_and_rpow_sSup_le [IsProbabilityMeasure P]
    {d m r : ℕ} {W : ℝ≥0 → Ω → Fin m → ℝ}
    (hW : ∀ l : Fin m, IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω l) P)
    (hc : ∀ l : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω l))
    {a' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin d → ℝ}
    {a'' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ}
    {da' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin d → Fin r → ℝ}
    {dda : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin r → Fin r → ℝ}
    {b' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin d → ℝ}
    {b'' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin d → Fin d → ℝ}
    {db' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin d → Fin r → ℝ}
    {ddb : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin r → Fin r → ℝ}
    {θ : Fin r → ℝ} {L_a L_b : ℝ} (hLa : 0 ≤ L_a) (hLb : 0 ≤ L_b)
    (ha'_bdd : ∀ x i q, |a' θ x i q| ≤ L_a)
    (ha''_bdd : ∀ x i p' q, |a'' θ x i p' q| ≤ L_a)
    (hda'_bdd : ∀ x i q j, |da' θ x i q j| ≤ L_a)
    (hdda_bdd : ∀ x i j k, |dda θ x i j k| ≤ L_a)
    (hb'_bdd : ∀ x i l q, |b' θ x i l q| ≤ L_b)
    (hb''_bdd : ∀ x i l p' q, |b'' θ x i l p' q| ≤ L_b)
    (hdb'_bdd : ∀ x i l q j, |db' θ x i l q j| ≤ L_b)
    (hddb_bdd : ∀ x i l j k, |ddb θ x i l j k| ≤ L_b)
    (T : ℝ≥0) {p : ℝ} (hp : 2 ≤ p)
    {c_Jhat2 : ℝ} (hc_Jhat2 : 0 ≤ c_Jhat2)
    {H₀ : Ω → Fin d → Fin r → Fin r → ℝ}
    (hH₀_lp : ∀ (i : Fin d) (j k : Fin r), MemLp (fun ω ↦ H₀ ω i j k) (ENNReal.ofReal p) P)
    {h : ℝ≥0} {Shat : ℝ≥0 → Ω → Fin d → ℝ}
    {Jhat : ℝ≥0 → Ω → Fin d → Fin r → ℝ}
    (hJhat_cont : ∀ (i : Fin d) (j : Fin r), ∀ᵐ ω ∂P, Continuous (fun t ↦ Jhat t ω i j))
    (hMJhat_lp2 : ∀ (i : Fin d) (j : Fin r),
      MemLp (fun ω ↦ sSup ((fun t ↦ |Jhat t ω i j|) '' Set.Icc 0 T))
        (ENNReal.ofReal (2 * p)) P)
    (hMJhat_bound : ∑ x : Fin d × Fin r,
      ∫ ω, (sSup ((fun t ↦ |Jhat t ω x.1 x.2|) '' Set.Icc 0 T)) ^ (2 * p) ∂P ≤ c_Jhat2)
    {Hhat : ℝ≥0 → Ω → Fin d → Fin r → Fin r → ℝ}
    (hHhat : IsEulerVectorSecondSensitivitySDE hW a' a'' da' dda b' b'' db' ddb θ h
      Shat Jhat H₀ Hhat) :
    (∀ (i : Fin d) (j k : Fin r),
      MemLp (fun ω ↦ sSup ((fun t ↦ |Hhat t ω i j k|) '' Set.Icc 0 T)) (ENNReal.ofReal p) P) ∧
      ∃ c₁_hat : ℝ, 0 ≤ c₁_hat ∧
        ∀ (h' : ℝ≥0) (Shat' : ℝ≥0 → Ω → Fin d → ℝ)
          (Jhat' : ℝ≥0 → Ω → Fin d → Fin r → ℝ)
          (Hhat' : ℝ≥0 → Ω → Fin d → Fin r → Fin r → ℝ),
          (∀ (i : Fin d) (j : Fin r), ∀ᵐ ω ∂P, Continuous (fun t ↦ Jhat' t ω i j)) →
          (∀ (i : Fin d) (j : Fin r),
            MemLp (fun ω ↦ sSup ((fun t ↦ |Jhat' t ω i j|) '' Set.Icc 0 T))
              (ENNReal.ofReal (2 * p)) P) →
          (∑ x : Fin d × Fin r,
            ∫ ω, (sSup ((fun t ↦ |Jhat' t ω x.1 x.2|) '' Set.Icc 0 T)) ^ (2 * p) ∂P ≤ c_Jhat2) →
          IsEulerVectorSecondSensitivitySDE hW a' a'' da' dda b' b'' db' ddb θ h'
            Shat' Jhat' H₀ Hhat' →
          ∑ x : Fin d × Fin r × Fin r,
            ∫ ω, (sSup ((fun t ↦ |Hhat' t ω x.1 x.2.1 x.2.2|) '' Set.Icc 0 T)) ^ p ∂P ≤
              c₁_hat := by
  have hp0 : 0 < p := zero_lt_two.trans_le hp
  have hp1 : 1 ≤ p := one_le_two.trans hp
  have h2p1 : 1 ≤ 2 * p := by linarith
  have hp_le_2p : ENNReal.ofReal p ≤ ENNReal.ofReal (2 * p) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  let N₃ := Fintype.card (Fin d × Fin r × Fin r)
  let c_init : ℝ := ∑ x : Fin d × Fin r × Fin r, ∫ ω, |H₀ ω x.1 x.2.1 x.2.2| ^ p ∂P
  have hc_init_nn : 0 ≤ c_init := Finset.sum_nonneg fun _ _ ↦
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  let K_J : ℝ := (max 1 (d : ℝ)) ^ (2 * p - 1) * c_Jhat2
  let c_F (L : ℝ) : ℝ := (5 : ℝ) ^ (p - 1) *
    ((N₃ : ℝ) * (L ^ p + 2 * L ^ p * (1 + K_J) + L ^ p * K_J) +
      L ^ p * ∑ x : Fin d × Fin r × Fin r, ∫ ω, (∑ q : Fin d, |H₀ ω q x.2.1 x.2.2|) ^ p ∂P)
  have hcF_nn {L : ℝ} (hL : 0 ≤ L) : 0 ≤ c_F L := by
    dsimp [c_F, K_J]
    have hd1 : 0 < max 1 (d : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hsum_nn : 0 ≤ ∑ x : Fin d × Fin r × Fin r,
        ∫ ω, (∑ q : Fin d, |H₀ ω q x.2.1 x.2.2|) ^ p ∂P :=
      Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦
        Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) _
    positivity
  let c₁_hat : ℝ := (2 : ℝ) ^ (p - 1) * c_init +
    (2 : ℝ) ^ (p - 1) *
      multiConstShortTimeConst N₃ m p L_a L_b 0 T (c_F L_a) ((m : ℝ) * c_F L_b) *
      (T : ℝ) ^ (p / 2)
  have hc₁_nn : 0 ≤ c₁_hat := by
    dsimp [c₁_hat]
    have := hcF_nn hLa; have := hcF_nn hLb
    have := multiConstShortTimeConst_nonneg (N := N₃) (m := m) hp hLa hLb
      (zero_le : (0 : ℝ≥0) ≤ T) (hcF_nn hLa) (mul_nonneg (Nat.cast_nonneg m) (hcF_nn hLb))
    positivity
  have hstep (h' : ℝ≥0) (Shat' : ℝ≥0 → Ω → Fin d → ℝ)
      (Jhat' : ℝ≥0 → Ω → Fin d → Fin r → ℝ)
          (Hhat' : ℝ≥0 → Ω → Fin d → Fin r → Fin r → ℝ)
      (hJc' : ∀ (i : Fin d) (j : Fin r), ∀ᵐ ω ∂P, Continuous (fun t ↦ Jhat' t ω i j))
      (hJlp' : ∀ (i : Fin d) (j : Fin r),
        MemLp (fun ω ↦ sSup ((fun t ↦ |Jhat' t ω i j|) '' Set.Icc 0 T))
          (ENNReal.ofReal (2 * p)) P)
      (hJb' : ∑ x : Fin d × Fin r,
        ∫ ω, (sSup ((fun t ↦ |Jhat' t ω x.1 x.2|) '' Set.Icc 0 T)) ^ (2 * p) ∂P ≤ c_Jhat2)
      (hHhat' : IsEulerVectorSecondSensitivitySDE hW a' a'' da' dda b' b'' db' ddb θ h'
        Shat' Jhat' H₀ Hhat') :
      (∀ x : Fin d × Fin r × Fin r,
        MemLp (fun ω ↦ sSup ((fun t ↦ |Hhat' t ω x.1 x.2.1 x.2.2|) '' Set.Icc 0 T))
          (ENNReal.ofReal p) P) ∧
        ∑ x : Fin d × Fin r × Fin r,
          ∫ ω, (sSup ((fun t ↦ |Hhat' t ω x.1 x.2.1 x.2.2|) '' Set.Icc 0 T)) ^ p ∂P ≤
            c₁_hat := by
    have hproc (x : Fin d × Fin r × Fin r) :=
      (isEulerVectorSecondSensitivitySDE_iff hW a' a'' da' dda b' b'' db' ddb θ h'
        Shat' Jhat' H₀ Hhat').mp hHhat' x.1 x.2.1 x.2.2
    let SJ (j : Fin r) (ω : Ω) : ℝ :=
      ∑ q : Fin d, sSup ((fun u ↦ |Jhat' u ω q j|) '' Set.Icc 0 T)
    have hSJ_lp2 (j : Fin r) : MemLp (SJ j) (ENNReal.ofReal (2 * p)) P :=
      memLp_sum_finset Finset.univ fun q _ ↦ hJlp' q j
    have hSJ_lp (j : Fin r) : MemLp (SJ j) (ENNReal.ofReal p) P :=
      (hSJ_lp2 j).mono_exponent hp_le_2p
    have hSJ_prod (j k : Fin r) : MemLp (fun ω ↦ SJ k ω * SJ j ω) (ENNReal.ofReal p) P ∧
        ∫ ω, |SJ k ω * SJ j ω| ^ p ∂P ≤
          (∫ ω, |SJ k ω| ^ (2 * p) ∂P) ^ ((1 : ℝ) / 2) *
            (∫ ω, |SJ j ω| ^ (2 * p) ∂P) ^ ((1 : ℝ) / 2) :=
      memLp_mul_of_memLp_two_mul_vec hp0 (hSJ_lp2 k) (hSJ_lp2 j)
    have hSJ_2p_le (j : Fin r) : ∫ ω, |SJ j ω| ^ (2 * p) ∂P ≤ K_J := by
      have hpt : ∀ᵐ ω ∂P, |SJ j ω| ^ (2 * p) ≤
          (max 1 (d : ℝ)) ^ (2 * p - 1) *
            ∑ q : Fin d, (sSup ((fun u ↦ |Jhat' u ω q j|) '' Set.Icc 0 T)) ^ (2 * p) := by
        filter_upwards [ae_all_iff.mpr fun q : Fin d ↦ hJc' q j] with ω hcJ
        have hnn : ∀ q : Fin d, 0 ≤ sSup ((fun u ↦ |Jhat' u ω q j|) '' Set.Icc 0 T) :=
          fun q ↦ sSup_abs_Icc_nonneg_vec zero_le (hcJ q)
        rw [abs_of_nonneg (Finset.sum_nonneg fun q _ ↦ hnn q)]
        rcases (Finset.univ : Finset (Fin d)).eq_empty_or_nonempty with hemp | hne
        · simp [hemp, Real.zero_rpow (by linarith : (2 : ℝ) * p ≠ 0)]
        · have h1 := rpow_sum_le (Finset.univ : Finset (Fin d)) hne (fun q _ ↦ hnn q) h2p1
          have hd_ge : (1 : ℝ) ≤ (d : ℝ) := by
            have := hne.card_pos; rw [Finset.card_univ, Fintype.card_fin] at this
            exact_mod_cast this
          rw [Finset.card_univ, Fintype.card_fin] at h1
          rwa [max_eq_right hd_ge]
      have hq_int (q : Fin d) : Integrable (fun ω ↦
          (sSup ((fun u ↦ |Jhat' u ω q j|) '' Set.Icc 0 T)) ^ (2 * p)) P := by
        refine (integrable_rpow_of_memLp_abs_vec (by linarith) (hJlp' q j)).congr ?_
        filter_upwards [hJc' q j] with ω hcJ
        rw [abs_of_nonneg (sSup_abs_Icc_nonneg_vec zero_le hcJ)]
      have hsum_int : Integrable (fun ω ↦ ∑ q : Fin d,
          (sSup ((fun u ↦ |Jhat' u ω q j|) '' Set.Icc 0 T)) ^ (2 * p)) P :=
        integrable_sum_finset Finset.univ fun q _ ↦ hq_int q
      calc ∫ ω, |SJ j ω| ^ (2 * p) ∂P
          ≤ ∫ ω, (max 1 (d : ℝ)) ^ (2 * p - 1) *
              (∑ q : Fin d, (sSup ((fun u ↦ |Jhat' u ω q j|) '' Set.Icc 0 T)) ^ (2 * p)) ∂P :=
            integral_mono_ae (integrable_rpow_of_memLp_abs_vec (by linarith) (hSJ_lp2 j))
              (hsum_int.const_mul _) hpt
        _ = (max 1 (d : ℝ)) ^ (2 * p - 1) *
              ∑ q : Fin d, ∫ ω, (sSup ((fun u ↦ |Jhat' u ω q j|) '' Set.Icc 0 T)) ^ (2 * p) ∂P := by
            rw [integral_const_mul, integral_sum_finset Finset.univ fun q _ ↦ hq_int q]
        _ ≤ K_J := by
            dsimp [K_J]
            have hd1 : 0 < max 1 (d : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
            refine mul_le_mul_of_nonneg_left ((sum_slice_prod_le_vec
              (f := fun y : Fin d × Fin r ↦
                ∫ ω, (sSup ((fun u ↦ |Jhat' u ω y.1 y.2|) '' Set.Icc 0 T)) ^ (2 * p) ∂P)
              (fun y ↦ integral_nonneg_of_ae ((hJc' y.1 y.2).mono fun _ hcJ ↦
                Real.rpow_nonneg (sSup_abs_Icc_nonneg_vec zero_le hcJ) _)) j).trans hJb')
              (by positivity)
    have hSJ_p_le (j : Fin r) : ∫ ω, |SJ j ω| ^ p ∂P ≤ 1 + K_J := by
      have hpt : ∀ ω, |SJ j ω| ^ p ≤ 1 + |SJ j ω| ^ (2 * p) := fun ω ↦ by
        rcases le_total |SJ j ω| 1 with hle1 | hge1
        · exact (Real.rpow_le_one (abs_nonneg _) hle1 hp0.le).trans
            (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
        · exact (Real.rpow_le_rpow_of_exponent_le hge1 (by linarith : p ≤ 2 * p)).trans
            (le_add_of_nonneg_left zero_le_one)
      calc ∫ ω, |SJ j ω| ^ p ∂P
          ≤ ∫ ω, (1 + |SJ j ω| ^ (2 * p)) ∂P :=
            integral_mono (integrable_rpow_of_memLp_abs_vec hp0 (hSJ_lp j))
              ((integrable_const 1).add
                (integrable_rpow_of_memLp_abs_vec (by linarith) (hSJ_lp2 j))) hpt
        _ = 1 + ∫ ω, |SJ j ω| ^ (2 * p) ∂P := by
            rw [integral_add (integrable_const 1)
              (integrable_rpow_of_memLp_abs_vec (by linarith) (hSJ_lp2 j)),
              integral_const, probReal_univ, one_smul]
        _ ≤ 1 + K_J := add_le_add le_rfl (hSJ_2p_le j)
    have hSJ_prod_le (j k : Fin r) : ∫ ω, |SJ k ω * SJ j ω| ^ p ∂P ≤ K_J := by
      have hKJ_nn : 0 ≤ K_J := by
        dsimp [K_J]
        have : 0 < max 1 (d : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        positivity
      calc ∫ ω, |SJ k ω * SJ j ω| ^ p ∂P
          ≤ (∫ ω, |SJ k ω| ^ (2 * p) ∂P) ^ ((1 : ℝ) / 2) *
              (∫ ω, |SJ j ω| ^ (2 * p) ∂P) ^ ((1 : ℝ) / 2) := (hSJ_prod j k).2
        _ ≤ K_J ^ ((1 : ℝ) / 2) * K_J ^ ((1 : ℝ) / 2) :=
            mul_le_mul
              (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
                (hSJ_2p_le k) (by norm_num))
              (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
                (hSJ_2p_le j) (by norm_num))
              (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
              (Real.rpow_nonneg hKJ_nn _)
        _ = K_J := by
            rw [← Real.rpow_add' hKJ_nn (by norm_num : (1 : ℝ) / 2 + 1 / 2 ≠ 0)]
            norm_num
    let F_env (L : ℝ) (x : Fin d × Fin r × Fin r) (ω : Ω) : ℝ :=
      L + L * SJ x.2.2 ω + L * SJ x.2.1 ω + L * (SJ x.2.2 ω * SJ x.2.1 ω) +
        L * ∑ q : Fin d, |H₀ ω q x.2.1 x.2.2|
    have hF_lp (L : ℝ) (x : Fin d × Fin r × Fin r) :
        MemLp (F_env L x) (ENNReal.ofReal p) P :=
      ((((memLp_const L).add ((hSJ_lp x.2.2).const_mul L)).add
        ((hSJ_lp x.2.1).const_mul L)).add (((hSJ_prod x.2.1 x.2.2).1).const_mul L)).add
        ((memLp_sum_finset Finset.univ fun q _ ↦
          (hH₀_lp q x.2.1 x.2.2).norm).const_mul L)
    have hF_sum_le {L : ℝ} (hL : 0 ≤ L) :
        ∑ x : Fin d × Fin r × Fin r, ∫ ω, |F_env L x ω| ^ p ∂P ≤ c_F L := by
      have hx_le (x : Fin d × Fin r × Fin r) :
          ∫ ω, |F_env L x ω| ^ p ∂P ≤ (5 : ℝ) ^ (p - 1) *
            (L ^ p + 2 * L ^ p * (1 + K_J) + L ^ p * K_J +
              L ^ p * ∫ ω, (∑ q : Fin d, |H₀ ω q x.2.1 x.2.2|) ^ p ∂P) := by
        have hSH0_lp := memLp_sum_finset Finset.univ fun q _ ↦
          (hH₀_lp q x.2.1 x.2.2).norm
        have hSH0_int : Integrable (fun ω ↦ (∑ q : Fin d, |H₀ ω q x.2.1 x.2.2|) ^ p) P := by
          refine (integrable_rpow_of_memLp_abs_vec hp0 hSH0_lp).congr (.of_forall fun ω ↦ ?_)
          dsimp only; simp_rw [Real.norm_eq_abs]
          rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
        have i1 : Integrable (fun _ : Ω ↦ L ^ p) P := integrable_const _
        have i2 := (integrable_rpow_of_memLp_abs_vec hp0 (hSJ_lp x.2.2)).const_mul (L ^ p)
        have i3 := (integrable_rpow_of_memLp_abs_vec hp0 (hSJ_lp x.2.1)).const_mul (L ^ p)
        have i4 := (integrable_rpow_of_memLp_abs_vec hp0 (hSJ_prod x.2.1 x.2.2).1).const_mul (L ^ p)
        have i5 := hSH0_int.const_mul (L ^ p)
        have hrhs_int := ((((i1.add i2).add i3).add i4).add i5).const_mul ((5 : ℝ) ^ (p - 1))
        have hpt : ∀ᵐ ω ∂P, |F_env L x ω| ^ p ≤ (5 : ℝ) ^ (p - 1) *
            (L ^ p + L ^ p * |SJ x.2.2 ω| ^ p + L ^ p * |SJ x.2.1 ω| ^ p +
              L ^ p * |SJ x.2.2 ω * SJ x.2.1 ω| ^ p +
              L ^ p * (∑ q : Fin d, |H₀ ω q x.2.1 x.2.2|) ^ p) := by
          filter_upwards [ae_all_iff.mpr fun q : Fin d ↦ hJc' q x.2.1,
            ae_all_iff.mpr fun q : Fin d ↦ hJc' q x.2.2] with ω hc1 hc2
          have hnn1 : 0 ≤ SJ x.2.1 ω :=
            Finset.sum_nonneg fun q _ ↦ sSup_abs_Icc_nonneg_vec zero_le (hc1 q)
          have hnn2 : 0 ≤ SJ x.2.2 ω :=
            Finset.sum_nonneg fun q _ ↦ sSup_abs_Icc_nonneg_vec zero_le (hc2 q)
          have hnnH : 0 ≤ ∑ q : Fin d, |H₀ ω q x.2.1 x.2.2| :=
            Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
          have hFnn : 0 ≤ F_env L x ω := by dsimp [F_env]; positivity
          rw [abs_of_nonneg hFnn, abs_of_nonneg hnn2, abs_of_nonneg hnn1,
            abs_of_nonneg (mul_nonneg hnn2 hnn1)]
          have h5 := rpow_add5_le hL (mul_nonneg hL hnn2) (mul_nonneg hL hnn1)
            (mul_nonneg hL (mul_nonneg hnn2 hnn1)) (mul_nonneg hL hnnH) hp1
          rw [Real.mul_rpow hL hnn2, Real.mul_rpow hL hnn1,
            Real.mul_rpow hL (mul_nonneg hnn2 hnn1), Real.mul_rpow hL hnnH] at h5
          exact h5
        have hint := integral_mono_ae (integrable_rpow_of_memLp_abs_vec hp0 (hF_lp L x))
          hrhs_int hpt
        dsimp only [Pi.add_apply] at hint
        rw [integral_const_mul, integral_add5_eq i1 i2 i3 i4 i5,
          integral_const, probReal_univ, one_smul,
          integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at hint
        refine hint.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        have b2 := mul_le_mul_of_nonneg_left (hSJ_p_le x.2.2) (Real.rpow_nonneg hL p)
        have b3 := mul_le_mul_of_nonneg_left (hSJ_p_le x.2.1) (Real.rpow_nonneg hL p)
        have b4 := mul_le_mul_of_nonneg_left (hSJ_prod_le x.2.1 x.2.2) (Real.rpow_nonneg hL p)
        linarith
      have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d × Fin r × Fin r)))
        fun x _ ↦ hx_le x
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, ← Finset.mul_sum] at hsum
      dsimp [c_F, N₃]; linarith
    let A₀ (x : Fin d × Fin r × Fin r) : Ω → ℝ := F_env L_a x
    let B₀ (x : Fin d × Fin r × Fin r) (_ : Fin m) : Ω → ℝ := F_env L_b x
    have hB_sum_le :
        ∑ x : Fin d × Fin r × Fin r, ∑ l : Fin m, ∫ ω, |B₀ x l ω| ^ p ∂P ≤
          (m : ℝ) * c_F L_b := by
      dsimp only [B₀]
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hF_sum_le hLb) (Nat.cast_nonneg m)
    have hμ_b (x : Fin d × Fin r × Fin r) : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T,
        |vectorSecondSensitivityDrift a' a'' da' dda θ
          (Shat' (floorStep h' s) ω) (Jhat' (floorStep h' s) ω) (Hhat' (floorStep h' s) ω)
          x.1 x.2.1 x.2.2| ≤
          |A₀ x ω| + L_a * ∑ y : Fin d × Fin r × Fin r,
            sSup ((fun u ↦ |Hhat' u ω y.1 y.2.1 y.2.2 - Hhat' 0 ω y.1 y.2.1 y.2.2|) ''
              Set.Icc 0 s) := by
      filter_upwards [ae_all_iff.mpr fun q : Fin d ↦ ae_all_iff.mpr fun j : Fin r ↦ hJc' q j,
        ae_all_iff.mpr fun y : Fin d × Fin r × Fin r ↦ (hproc y).ae_continuous,
        ae_all_iff.mpr fun y : Fin d × Fin r × Fin r ↦ (hproc y).zero_ae_eq hc] with
        ω hcJ hcH h0 s hs
      have hd := abs_vectorSecondDrift_le hLa ha'_bdd ha''_bdd hda'_bdd hdda_bdd
        (Shat' (floorStep h' s) ω) (Jhat' (floorStep h' s) ω) (Hhat' (floorStep h' s) ω)
        x.1 x.2.1 x.2.2
      have hJs (j : Fin r) : (∑ q : Fin d, |Jhat' (floorStep h' s) ω q j|) ≤ SJ j ω :=
        Finset.sum_le_sum fun q _ ↦
          le_csSup (isCompact_Icc.image (hcJ q j).abs).bddAbove
            ⟨floorStep h' s, ⟨zero_le, (floorStep_le h' s).trans hs.2⟩, rfl⟩
      have hSJ_nn (j : Fin r) : 0 ≤ SJ j ω :=
        Finset.sum_nonneg fun q _ ↦ sSup_abs_Icc_nonneg_vec zero_le (hcJ q j)
      have hHs : (∑ q : Fin d, |Hhat' (floorStep h' s) ω q x.2.1 x.2.2|) ≤
          (∑ q : Fin d, |H₀ ω q x.2.1 x.2.2|) +
          ∑ y : Fin d × Fin r × Fin r,
            sSup ((fun u ↦ |Hhat' u ω y.1 y.2.1 y.2.2 - Hhat' 0 ω y.1 y.2.1 y.2.2|) ''
              Set.Icc 0 s) := by
        have h1 : (∑ q : Fin d, |Hhat' (floorStep h' s) ω q x.2.1 x.2.2|) ≤
            (∑ q : Fin d, |H₀ ω q x.2.1 x.2.2|) +
            ∑ q : Fin d, sSup ((fun u ↦ |Hhat' u ω q x.2.1 x.2.2 -
              Hhat' 0 ω q x.2.1 x.2.2|) '' Set.Icc 0 s) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun q _ ↦ ?_
          calc |Hhat' (floorStep h' s) ω q x.2.1 x.2.2|
              ≤ |Hhat' 0 ω q x.2.1 x.2.2| +
                  |Hhat' (floorStep h' s) ω q x.2.1 x.2.2 - Hhat' 0 ω q x.2.1 x.2.2| := by
                simpa using abs_add_le (Hhat' 0 ω q x.2.1 x.2.2)
                  (Hhat' (floorStep h' s) ω q x.2.1 x.2.2 - Hhat' 0 ω q x.2.1 x.2.2)
            _ = |H₀ ω q x.2.1 x.2.2| +
                  |Hhat' (floorStep h' s) ω q x.2.1 x.2.2 - Hhat' 0 ω q x.2.1 x.2.2| :=
                congr_arg (· + _) (congr_arg abs (h0 (q, x.2.1, x.2.2)))
            _ ≤ _ := add_le_add le_rfl
                (le_csSup (isCompact_Icc.image
                  ((hcH (q, x.2.1, x.2.2)).sub continuous_const).abs).bddAbove
                  ⟨floorStep h' s, ⟨zero_le, floorStep_le h' s⟩, rfl⟩)
        exact h1.trans (add_le_add le_rfl (sum_slice_triple_le_vec
          (f := fun y : Fin d × Fin r × Fin r ↦
            sSup ((fun u ↦ |Hhat' u ω y.1 y.2.1 y.2.2 - Hhat' 0 ω y.1 y.2.1 y.2.2|) ''
              Set.Icc 0 s))
          (fun y ↦ sSup_abs_Icc_nonneg_vec zero_le ((hcH y).sub continuous_const))
          x.2.1 x.2.2))
      have hpJ := mul_le_mul (hJs x.2.2) (hJs x.2.1)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (hSJ_nn x.2.2)
      have hA_nn : 0 ≤ A₀ x ω := by
        dsimp [A₀, F_env]
        have := hSJ_nn x.2.1; have := hSJ_nn x.2.2
        have : 0 ≤ ∑ q : Fin d, |H₀ ω q x.2.1 x.2.2| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        positivity
      rw [abs_of_nonneg hA_nn]; dsimp only [A₀, F_env]
      rw [mul_assoc L_a (∑ p', _) (∑ q, _)] at hd
      have hHm := mul_le_mul_of_nonneg_left hHs hLa
      rw [mul_add] at hHm
      linarith [mul_le_mul_of_nonneg_left (hJs x.2.2) hLa,
        mul_le_mul_of_nonneg_left (hJs x.2.1) hLa,
        mul_le_mul_of_nonneg_left hpJ hLa, hHm]
    have hσ_b (x : Fin d × Fin r × Fin r) (l : Fin m) : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T,
        |vectorSecondSensitivityDiff b' b'' db' ddb θ
          (Shat' (floorStep h' s) ω) (Jhat' (floorStep h' s) ω) (Hhat' (floorStep h' s) ω)
          x.1 l x.2.1 x.2.2| ≤
          |B₀ x l ω| + L_b * ∑ y : Fin d × Fin r × Fin r,
            sSup ((fun u ↦ |Hhat' u ω y.1 y.2.1 y.2.2 - Hhat' 0 ω y.1 y.2.1 y.2.2|) ''
              Set.Icc 0 s) := by
      filter_upwards [ae_all_iff.mpr fun q : Fin d ↦ ae_all_iff.mpr fun j : Fin r ↦ hJc' q j,
        ae_all_iff.mpr fun y : Fin d × Fin r × Fin r ↦ (hproc y).ae_continuous,
        ae_all_iff.mpr fun y : Fin d × Fin r × Fin r ↦ (hproc y).zero_ae_eq hc] with
        ω hcJ hcH h0 s hs
      have hd := abs_vectorSecondDrift_le (a' := fun θ' y i q ↦ b' θ' y i l q)
        (a'' := fun θ' y i p' q ↦ b'' θ' y i l p' q)
        (da' := fun θ' y i q j ↦ db' θ' y i l q j)
        (dda := fun θ' y i j k ↦ ddb θ' y i l j k)
        hLb (fun y i q ↦ hb'_bdd y i l q) (fun y i p' q ↦ hb''_bdd y i l p' q)
        (fun y i q j ↦ hdb'_bdd y i l q j) (fun y i j k ↦ hddb_bdd y i l j k)
        (Shat' (floorStep h' s) ω) (Jhat' (floorStep h' s) ω) (Hhat' (floorStep h' s) ω)
        x.1 x.2.1 x.2.2
      simp only [vectorSecondSensitivityDrift_apply, ← vectorSecondSensitivityDiff_apply] at hd
      have hJs (j : Fin r) : (∑ q : Fin d, |Jhat' (floorStep h' s) ω q j|) ≤ SJ j ω :=
        Finset.sum_le_sum fun q _ ↦
          le_csSup (isCompact_Icc.image (hcJ q j).abs).bddAbove
            ⟨floorStep h' s, ⟨zero_le, (floorStep_le h' s).trans hs.2⟩, rfl⟩
      have hSJ_nn (j : Fin r) : 0 ≤ SJ j ω :=
        Finset.sum_nonneg fun q _ ↦ sSup_abs_Icc_nonneg_vec zero_le (hcJ q j)
      have hHs : (∑ q : Fin d, |Hhat' (floorStep h' s) ω q x.2.1 x.2.2|) ≤
          (∑ q : Fin d, |H₀ ω q x.2.1 x.2.2|) +
          ∑ y : Fin d × Fin r × Fin r,
            sSup ((fun u ↦ |Hhat' u ω y.1 y.2.1 y.2.2 - Hhat' 0 ω y.1 y.2.1 y.2.2|) ''
              Set.Icc 0 s) := by
        have h1 : (∑ q : Fin d, |Hhat' (floorStep h' s) ω q x.2.1 x.2.2|) ≤
            (∑ q : Fin d, |H₀ ω q x.2.1 x.2.2|) +
            ∑ q : Fin d, sSup ((fun u ↦ |Hhat' u ω q x.2.1 x.2.2 -
              Hhat' 0 ω q x.2.1 x.2.2|) '' Set.Icc 0 s) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun q _ ↦ ?_
          calc |Hhat' (floorStep h' s) ω q x.2.1 x.2.2|
              ≤ |Hhat' 0 ω q x.2.1 x.2.2| +
                  |Hhat' (floorStep h' s) ω q x.2.1 x.2.2 - Hhat' 0 ω q x.2.1 x.2.2| := by
                simpa using abs_add_le (Hhat' 0 ω q x.2.1 x.2.2)
                  (Hhat' (floorStep h' s) ω q x.2.1 x.2.2 - Hhat' 0 ω q x.2.1 x.2.2)
            _ = |H₀ ω q x.2.1 x.2.2| +
                  |Hhat' (floorStep h' s) ω q x.2.1 x.2.2 - Hhat' 0 ω q x.2.1 x.2.2| :=
                congr_arg (· + _) (congr_arg abs (h0 (q, x.2.1, x.2.2)))
            _ ≤ _ := add_le_add le_rfl
                (le_csSup (isCompact_Icc.image
                  ((hcH (q, x.2.1, x.2.2)).sub continuous_const).abs).bddAbove
                  ⟨floorStep h' s, ⟨zero_le, floorStep_le h' s⟩, rfl⟩)
        exact h1.trans (add_le_add le_rfl (sum_slice_triple_le_vec
          (f := fun y : Fin d × Fin r × Fin r ↦
            sSup ((fun u ↦ |Hhat' u ω y.1 y.2.1 y.2.2 - Hhat' 0 ω y.1 y.2.1 y.2.2|) ''
              Set.Icc 0 s))
          (fun y ↦ sSup_abs_Icc_nonneg_vec zero_le ((hcH y).sub continuous_const))
          x.2.1 x.2.2))
      have hpJ := mul_le_mul (hJs x.2.2) (hJs x.2.1)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (hSJ_nn x.2.2)
      have hB_nn : 0 ≤ B₀ x l ω := by
        dsimp [B₀, F_env]
        have := hSJ_nn x.2.1; have := hSJ_nn x.2.2
        have : 0 ≤ ∑ q : Fin d, |H₀ ω q x.2.1 x.2.2| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        positivity
      rw [abs_of_nonneg hB_nn]; dsimp only [B₀, F_env]
      rw [mul_assoc L_b (∑ p', _) (∑ q, _)] at hd
      have hHm := mul_le_mul_of_nonneg_left hHs hLb
      rw [mul_add] at hHm
      linarith [mul_le_mul_of_nonneg_left (hJs x.2.2) hLb,
        mul_le_mul_of_nonneg_left (hJs x.2.1) hLb,
        mul_le_mul_of_nonneg_left hpJ hLb, hHm]
    exact localized_multiItoSystem_sSup_le hW hc hproc T hp (fun x ↦ hH₀_lp x.1 x.2.1 x.2.2)
      hc_init_nn le_rfl hLa hLb (hcF_nn hLa) (mul_nonneg (Nat.cast_nonneg m) (hcF_nn hLb))
      (fun x ↦ hF_lp L_a x) (fun x _ ↦ hF_lp L_b x) (hF_sum_le hLa) hB_sum_le hμ_b hσ_b
  exact
    ⟨fun i j k ↦ (hstep h Shat Jhat Hhat hJhat_cont hMJhat_lp2 hMJhat_bound hHhat).1 (i, j, k),
      c₁_hat, hc₁_nn,
      fun h' Shat' Jhat' Hhat' hc' hlp' hb' hh' ↦
        (hstep h' Shat' Jhat' Hhat' hc' hlp' hb' hh').2⟩

end EulerVectorMomentBounds

end Papers.arxiv_2411_15930

end
end
