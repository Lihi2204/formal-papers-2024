module

public import Papers.arxiv_2404_17577.LocalAlgebra
public import Papers.arxiv_2404_17577.Setup
public import Papers.arxiv_2404_17577.SpinSystem
public import TauCeti.Analysis.CStarAlgebra.State.Space

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric B. Roon, Robert Sims, "On
   Quasi-Locality and Decay of Correlations for Long-Range Models of Open Quantum Spin Systems",
   arXiv:2404.17577, https://arxiv.org/abs/2404.17577, DOI:
   https://doi.org/10.1088/1751-8121/ad8609. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-!
# Spatially Decaying States and Dynamic Correlations (`arxiv-2404.17577`)

Section 3.1 definitions and general dynamic correlation bound:
- `HasSpatialCorrelationsGovernedBy` (`def:spatiallydecayingstate`, `(925)`), `IsProductState`,
  `pureBasisState`, and the normalized trace product state `normalizedTraceState`.
- `corrGen` (`C_{A,B}^Λ(r, t)`, `(946)-(947)`) and repaired `corrGenDecoupled`.
- `thm_g_decaying` and `thm_g_decaying_product_state`: sharp repair of `thm:g_decaying` `(942)`
  using `corrGenDecoupled` (see `SpatiallyDecayingCounterexample.lean` for the literal `(942)`
  refutation).

## Source correspondence

Cites `RoonSims_26.04.2024.tex` (`arXiv:2404.17577`):
- `\label{def:spatiallydecayingstate}`, `(925)`: `HasSpatialCorrelationsGovernedBy`.
- `\label{thm:g_decaying}`, `(942)-(948)`: `corrGen`, `corrGenDecoupled`,
  `thm_g_decaying`, `thm_g_decaying_product_state`.

## Formalization Notes

In `thm:g_decaying` (`(942)` and `(946)-(947)`), the proof invokes `T_t^{(X ∪ Y)(r)}(AB) =
T_t^{X(r)}(A) T_t^{Y(r)}(B)` (L961), which fails when `ℒ` contains interactions bridging `X(r)`
and `Y(r)` inside `(X ∪ Y)(r) = X(r) ∪ Y(r)`. `SpatiallyDecayingCounterexample.lean` refutes
literal `(942)` on a 2-qutrit system; `thm_g_decaying` here establishes the sharp repair using
`corrGenDecoupled`.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder MatrixOrder

namespace Papers.arxiv_2404_17577

/-! ### 1. Spatially decaying states, product states, and normalized trace state -/

lemma disjoint_of_setDist_pos {Γ : Type*} [MetricSpace Γ] {X Y : Finset Γ}
    (h : 0 < setDist X Y) :
    Disjoint X Y := by
  rw [Finset.disjoint_left]
  intro x hxX hxY
  have hle : setDist X Y ≤ dist x x := setDist_le hxX hxY
  rw [dist_self] at hle
  linarith

section SpatiallyDecayingStates

variable {Γ : Type*} [DecidableEq Γ] {S : Γ → Type*}
  [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]

private lemma norm_localInclusion_le' {X Λ : Finset Γ} (h : X ⊆ Λ) (A : LocalAlg S X) :
    ‖localInclusion h A‖ ≤ ‖A‖ :=
  NonUnitalStarAlgHom.norm_apply_le (localInclusion h) A

/-- **Definition (`def:spatiallydecayingstate`, `(925)`)**: a state `ω` on `LocalAlg S Λ` has
spatial correlations governed by `G : ℝ → ℝ → ℝ → ℝ` if `G` maps `[0, ∞)^3` into `[0, 2]`, is
non-increasing in the distance argument, and bounds `|ω(AB) - ω(A)ω(B)|` by
`‖A‖ ‖B‖ G(|X|, |Y|, d(X, Y))`. -/
structure HasSpatialCorrelationsGovernedBy [MetricSpace Γ] (Λ : Finset Γ)
    (ω : WeakDual ℂ (LocalAlg S Λ)) (G : ℝ → ℝ → ℝ → ℝ) : Prop where
  isState : ω ∈ TauCeti.stateSpace (LocalAlg S Λ)
  mem_Icc : ∀ x y d : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ d → G x y d ∈ Set.Icc (0 : ℝ) 2
  antitone_dist : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → AntitoneOn (fun d ↦ G x y d) (Set.Ici 0)
  corr_le : ∀ {X Y : Finset Γ} (hX : X ⊆ Λ) (hY : Y ⊆ Λ)
    (A : LocalAlg S X) (B : LocalAlg S Y),
    ‖ω (localInclusion hX A * localInclusion hY B) -
        ω (localInclusion hX A) * ω (localInclusion hY B)‖ ≤
      ‖A‖ * ‖B‖ * G (X.card : ℝ) (Y.card : ℝ) (setDist X Y)

/-- A state `ω` on `LocalAlg S Λ` is a **product state** if it factorizes on products of
observables supported on disjoint subsets `X, Y ⊆ Λ`. -/
def IsProductState (Λ : Finset Γ) (ω : WeakDual ℂ (LocalAlg S Λ)) : Prop :=
  ω ∈ TauCeti.stateSpace (LocalAlg S Λ) ∧
    ∀ {X Y : Finset Γ} (hX : X ⊆ Λ) (hY : Y ⊆ Λ), Disjoint X Y →
      ∀ (A : LocalAlg S X) (B : LocalAlg S Y),
        ω (localInclusion hX A * localInclusion hY B) =
          ω (localInclusion hX A) * ω (localInclusion hY B)

lemma isProductState_def (Λ : Finset Γ) (ω : WeakDual ℂ (LocalAlg S Λ)) :
    IsProductState Λ ω =
      (ω ∈ TauCeti.stateSpace (LocalAlg S Λ) ∧
        ∀ {X Y : Finset Γ} (hX : X ⊆ Λ) (hY : Y ⊆ Λ), Disjoint X Y →
          ∀ (A : LocalAlg S X) (B : LocalAlg S Y),
            ω (localInclusion hX A * localInclusion hY B) =
              ω (localInclusion hX A) * ω (localInclusion hY B)) := (rfl)

@[simp]
lemma isProductState_iff (Λ : Finset Γ) (ω : WeakDual ℂ (LocalAlg S Λ)) :
    IsProductState Λ ω ↔
      ω ∈ TauCeti.stateSpace (LocalAlg S Λ) ∧
        ∀ {X Y : Finset Γ} (hX : X ⊆ Λ) (hY : Y ⊆ Λ), Disjoint X Y →
          ∀ (A : LocalAlg S X) (B : LocalAlg S Y),
            ω (localInclusion hX A * localInclusion hY B) =
              ω (localInclusion hX A) * ω (localInclusion hY B) := Iff.rfl

private lemma state_corr_le_two {Λ : Finset Γ} {ω : WeakDual ℂ (LocalAlg S Λ)}
    (hω : ω ∈ TauCeti.stateSpace (LocalAlg S Λ)) {X Y : Finset Γ}
    (hX : X ⊆ Λ) (hY : Y ⊆ Λ) (A : LocalAlg S X) (B : LocalAlg S Y) :
    ‖ω (localInclusion hX A * localInclusion hY B) -
        ω (localInclusion hX A) * ω (localInclusion hY B)‖ ≤
      ‖A‖ * ‖B‖ * 2 := by
  have h1 : ‖ω (localInclusion hX A * localInclusion hY B)‖ ≤ ‖A‖ * ‖B‖ := by
    calc ‖ω (localInclusion hX A * localInclusion hY B)‖
        ≤ ‖localInclusion hX A * localInclusion hY B‖ :=
          TauCeti.norm_apply_le_of_mem_stateSpace hω _
      _ ≤ ‖localInclusion hX A‖ * ‖localInclusion hY B‖ := norm_mul_le _ _
      _ ≤ ‖A‖ * ‖B‖ := mul_le_mul (norm_localInclusion_le' hX A) (norm_localInclusion_le' hY B)
          (norm_nonneg _) (norm_nonneg _)
  have h2 : ‖ω (localInclusion hX A) * ω (localInclusion hY B)‖ ≤ ‖A‖ * ‖B‖ := by
    rw [norm_mul]
    exact mul_le_mul
      ((TauCeti.norm_apply_le_of_mem_stateSpace hω _).trans (norm_localInclusion_le' hX A))
      ((TauCeti.norm_apply_le_of_mem_stateSpace hω _).trans (norm_localInclusion_le' hY B))
      (norm_nonneg _) (norm_nonneg _)
  exact (norm_sub_le _ _).trans (by linarith)

/-- Every state on `LocalAlg S Λ` has spatial correlations governed by the constant function `2`. -/
lemma hasSpatialCorrelationsGovernedBy_const_two [MetricSpace Γ] {Λ : Finset Γ}
    {ω : WeakDual ℂ (LocalAlg S Λ)} (hω : ω ∈ TauCeti.stateSpace (LocalAlg S Λ)) :
    HasSpatialCorrelationsGovernedBy Λ ω (fun _ _ _ ↦ 2) where
  isState := hω
  mem_Icc _ _ _ _ _ _ := ⟨by norm_num, le_rfl⟩
  antitone_dist _ _ _ _ _ _ _ _ _ := le_rfl
  corr_le hX hY A B := state_corr_le_two hω hX hY A B

/-- Every product state has spatial correlations governed by `d ↦ if 0 < d then 0 else 2`. -/
lemma IsProductState.hasSpatialCorrelationsGovernedBy [MetricSpace Γ] {Λ : Finset Γ}
    {ω : WeakDual ℂ (LocalAlg S Λ)} (hprod : IsProductState Λ ω) :
    HasSpatialCorrelationsGovernedBy Λ ω (fun _ _ d ↦ if 0 < d then 0 else 2) where
  isState := hprod.1
  mem_Icc _ _ _ _ _ _ := by split_ifs <;> constructor <;> norm_num
  antitone_dist _ _ _ _ a _ b _ hab := by dsimp only; split_ifs <;> linarith
  corr_le hX hY A B := by
    split_ifs with hpos
    · rw [hprod.2 hX hY (disjoint_of_setDist_pos hpos) A B, sub_self, norm_zero, mul_zero]
    · exact state_corr_le_two hprod.1 hX hY A B

private lemma localInclusion_mul_diag {X Y Λ : Finset Γ}
    (hX : X ⊆ Λ) (hY : Y ⊆ Λ) (hdisj : Disjoint X Y)
    (A : LocalAlg S X) (B : LocalAlg S Y) (σ : Config S Λ) :
    (localInclusion hX A * localInclusion hY B) σ σ =
      A (Finset.restrict₂ hX σ) (Finset.restrict₂ hX σ) *
        B (Finset.restrict₂ hY σ) (Finset.restrict₂ hY σ) := by
  rw [CStarMatrix.mul_apply, Finset.sum_eq_single σ]
  · simp [localInclusion_apply]
  · intro ρ _ hne
    simp only [localInclusion_apply]
    by_cases h1 : (configEquiv hX σ).2 = (configEquiv hX ρ).2
    · by_cases h2 : (configEquiv hY ρ).2 = (configEquiv hY σ).2
      · exfalso
        apply hne
        funext i
        rw [configEquiv_snd_eq_iff] at h1 h2
        by_cases hiX : i.1 ∈ X
        · exact h2 i (Finset.disjoint_left.mp hdisj hiX)
        · exact (h1 i hiX).symm
      · simp [h2]
    · simp [h1]
  · intro h; exact absurd (Finset.mem_univ σ) h

omit [∀ x, DecidableEq (S x)] in
private lemma diag_nonneg_of_nonneg {Λ : Finset Γ} {A : LocalAlg S Λ}
    (hA : 0 ≤ A) (σ : Config S Λ) :
    0 ≤ A σ σ := by
  classical
  let v : Config S Λ → ℂ := Pi.single σ (1 : ℂ)
  have h := (CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hA) v
  have hsum : (∑ i : Config S Λ, ∑ j : Config S Λ,
      star (v i) * A i j * v j) = A σ σ := by
    rw [Finset.sum_eq_single σ]
    · rw [Finset.sum_eq_single σ]
      · simp [v]
      · intro j _ hj; simp [v, Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ σ) h
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [v, Pi.single_eq_of_ne hi]
    · intro h; exact absurd (Finset.mem_univ σ) h
  rwa [hsum] at h

omit [DecidableEq Γ] [∀ x, DecidableEq (S x)] in
/-- Pure computational-basis state `M ↦ M σ₀ σ₀` on `LocalAlg S Λ`. -/
def pureBasisState (Λ : Finset Γ) (σ₀ : Config S Λ) : WeakDual ℂ (LocalAlg S Λ) :=
  have : FiniteDimensional ℂ (LocalAlg S Λ) := finiteDimensional_localAlg S Λ
  let f : LocalAlg S Λ →ₗ[ℂ] ℂ :=
    { toFun := fun A ↦ A σ₀ σ₀
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  StrongDual.toWeakDual (LinearMap.toContinuousLinearMap f)

omit [DecidableEq Γ] [∀ x, DecidableEq (S x)] in
@[simp]
lemma pureBasisState_apply (Λ : Finset Γ) (σ₀ : Config S Λ) (A : LocalAlg S Λ) :
    pureBasisState Λ σ₀ A = A σ₀ σ₀ := by
  unfold pureBasisState
  rfl

omit [∀ x, DecidableEq (S x)] in
lemma pureBasisState_mem_stateSpace (Λ : Finset Γ) (σ₀ : Config S Λ) :
    pureBasisState Λ σ₀ ∈ TauCeti.stateSpace (LocalAlg S Λ) := by
  classical
  rw [TauCeti.mem_stateSpace_iff_map_one]
  refine ⟨fun A hA ↦ ?_, ?_⟩
  · rw [pureBasisState_apply]
    exact diag_nonneg_of_nonneg hA σ₀
  · simp [pureBasisState_apply]

lemma pureBasisState_isProductState (Λ : Finset Γ) (σ₀ : Config S Λ) :
    IsProductState Λ (pureBasisState Λ σ₀) := by
  refine ⟨pureBasisState_mem_stateSpace Λ σ₀, fun hX hY hdisj A B ↦ ?_⟩
  simp only [pureBasisState_apply, localInclusion_mul_diag hX hY hdisj, localInclusion_apply,
    ↓reduceIte]

omit [∀ x, DecidableEq (S x)] in
/-- Normalized trace state `A ↦ (dim ℋ_Λ)⁻¹ Tr(A)` on `LocalAlg S Λ`. -/
def normalizedTraceState (Λ : Finset Γ) :
    WeakDual ℂ (LocalAlg S Λ) :=
  have : FiniteDimensional ℂ (LocalAlg S Λ) := finiteDimensional_localAlg S Λ
  let f : LocalAlg S Λ →ₗ[ℂ] ℂ :=
    { toFun := fun A ↦ ((Fintype.card (Config S Λ) : ℂ)⁻¹) * ∑ σ : Config S Λ, A σ σ
      map_add' := fun A B ↦ by
        simp only [CStarMatrix.add_apply, Finset.sum_add_distrib, mul_add]
      map_smul' := fun c A ↦ by
        simp only [CStarMatrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]
        ring }
  StrongDual.toWeakDual (LinearMap.toContinuousLinearMap f)

omit [∀ x, DecidableEq (S x)] in
@[simp]
lemma normalizedTraceState_apply (Λ : Finset Γ) (A : LocalAlg S Λ) :
    normalizedTraceState Λ A =
      ((Fintype.card (Config S Λ) : ℂ)⁻¹) * ∑ σ : Config S Λ, A σ σ := by
  unfold normalizedTraceState
  rfl

omit [∀ x, DecidableEq (S x)] in
lemma normalizedTraceState_eq_trace (Λ : Finset Γ) (A : LocalAlg S Λ) :
    normalizedTraceState Λ A =
      ((Fintype.card (Config S Λ) : ℂ)⁻¹) * (CStarMatrix.ofMatrix.symm A).trace := by
  rw [normalizedTraceState_apply]
  rfl

omit [∀ x, DecidableEq (S x)] in
lemma normalizedTraceState_mem_stateSpace [∀ x, Nonempty (S x)] (Λ : Finset Γ) :
    normalizedTraceState (S := S) Λ ∈ TauCeti.stateSpace (LocalAlg S Λ) := by
  classical
  rw [TauCeti.mem_stateSpace_iff_map_one]
  have hcard_pos : (0 : ℝ) < (Fintype.card (Config S Λ) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨fun A hA ↦ ?_, ?_⟩
  · rw [normalizedTraceState_apply]
    have hinv_nn : (0 : ℂ) ≤ ((Fintype.card (Config S Λ) : ℂ)⁻¹) := by
      have : ((Fintype.card (Config S Λ) : ℂ)⁻¹) =
          (((Fintype.card (Config S Λ) : ℝ)⁻¹ : ℝ) : ℂ) := by
        simp
      rw [this]
      exact Complex.zero_le_real.mpr (inv_nonneg.mpr hcard_pos.le)
    have hsum_nn : (0 : ℂ) ≤ ∑ σ : Config S Λ, A σ σ :=
      Finset.sum_nonneg fun σ _ ↦ diag_nonneg_of_nonneg hA σ
    exact mul_nonneg hinv_nn hsum_nn
  · rw [normalizedTraceState_apply]
    have hones : ∑ σ : Config S Λ, (1 : LocalAlg S Λ) σ σ = (Fintype.card (Config S Λ) : ℂ) := by
      simp
    rw [hones, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')]

/-- The normalized trace state on `LocalAlg S Λ` is a product state. -/
theorem normalizedTraceState_isProductState [∀ x, Nonempty (S x)] (Λ : Finset Γ) :
    IsProductState Λ (normalizedTraceState (S := S) Λ) := by
  refine ⟨normalizedTraceState_mem_stateSpace Λ, fun {X Y} hX hY hdisj A B ↦ ?_⟩
  let Rest := ∀ i : {i : Λ // i.1 ∉ X ∧ i.1 ∉ Y}, S i.1
  let e : Config S Λ ≃ Config S X × Config S Y × Rest :=
    { toFun := fun σ ↦
        (Finset.restrict₂ hX σ, Finset.restrict₂ hY σ, fun i ↦ σ i.1)
      invFun := fun p i ↦
        if hiX : i.1 ∈ X then p.1 ⟨i.1, hiX⟩
        else if hiY : i.1 ∈ Y then p.2.1 ⟨i.1, hiY⟩
        else p.2.2 ⟨i, ⟨hiX, hiY⟩⟩
      left_inv := fun σ ↦ by
        funext i
        by_cases hiX : i.1 ∈ X
        · simp [hiX, Finset.restrict₂]
        · by_cases hiY : i.1 ∈ Y
          · simp [hiX, hiY, Finset.restrict₂]
          · simp [hiX, hiY]
      right_inv := fun ⟨σX, σY, σR⟩ ↦ by
        ext i
        · simp [Finset.restrict₂, i.2]
        · have hiX : i.1 ∉ X := Finset.disjoint_right.mp hdisj i.2
          simp [Finset.restrict₂, hiX, i.2]
        · simp [i.2.1, i.2.2] }
  have hcard : Fintype.card (Config S Λ) =
      Fintype.card (Config S X) * Fintype.card (Config S Y) * Fintype.card Rest := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, mul_assoc]
  have hsumAB : (∑ σ : Config S Λ, (localInclusion hX A * localInclusion hY B) σ σ) =
      (Fintype.card Rest : ℂ) * (∑ σX : Config S X, A σX σX) *
        (∑ σY : Config S Y, B σY σY) := by
    calc (∑ σ : Config S Λ, (localInclusion hX A * localInclusion hY B) σ σ)
        = ∑ σ : Config S Λ, A (e σ).1 (e σ).1 * B (e σ).2.1 (e σ).2.1 :=
          Finset.sum_congr rfl fun σ _ ↦ localInclusion_mul_diag hX hY hdisj A B σ
      _ = ∑ p : Config S X × Config S Y × Rest, A p.1 p.1 * B p.2.1 p.2.1 :=
          Fintype.sum_equiv e _ _ fun _ ↦ rfl
      _ = ∑ σX : Config S X, ∑ σY : Config S Y, ∑ _ : Rest, A σX σX * B σY σY := by
          rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _]
      _ = ∑ σX : Config S X, ∑ σY : Config S Y,
            (Fintype.card Rest : ℂ) * (A σX σX * B σY σY) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (Fintype.card Rest : ℂ) * (∑ σX : Config S X, A σX σX) *
            (∑ σY : Config S Y, B σY σY) := by
          simp only [← Finset.mul_sum]
          rw [← Finset.sum_mul, ← mul_assoc]
  have hsumA : (∑ σ : Config S Λ, (localInclusion hX A) σ σ) =
      (Fintype.card (Config S Y) : ℂ) * (Fintype.card Rest : ℂ) *
        (∑ σX : Config S X, A σX σX) := by
    calc (∑ σ : Config S Λ, (localInclusion hX A) σ σ)
        = ∑ σ : Config S Λ, A (e σ).1 (e σ).1 :=
          Finset.sum_congr rfl fun σ _ ↦ by simp [localInclusion_apply, e]
      _ = ∑ p : Config S X × Config S Y × Rest, A p.1 p.1 :=
          Fintype.sum_equiv e _ _ fun _ ↦ rfl
      _ = ∑ σX : Config S X, ∑ _ : Config S Y, ∑ _ : Rest, A σX σX := by
          rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _]
      _ = (Fintype.card (Config S Y) : ℂ) * (Fintype.card Rest : ℂ) *
            (∑ σX : Config S X, A σX σX) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
          ring
  have hsumB : (∑ σ : Config S Λ, (localInclusion hY B) σ σ) =
      (Fintype.card (Config S X) : ℂ) * (Fintype.card Rest : ℂ) *
        (∑ σY : Config S Y, B σY σY) := by
    calc (∑ σ : Config S Λ, (localInclusion hY B) σ σ)
        = ∑ σ : Config S Λ, B (e σ).2.1 (e σ).2.1 :=
          Finset.sum_congr rfl fun σ _ ↦ by simp [localInclusion_apply, e]
      _ = ∑ p : Config S X × Config S Y × Rest, B p.2.1 p.2.1 :=
          Fintype.sum_equiv e _ _ fun _ ↦ rfl
      _ = ∑ _ : Config S X, ∑ σY : Config S Y, ∑ _ : Rest, B σY σY := by
          rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _]
      _ = (Fintype.card (Config S X) : ℂ) * (Fintype.card Rest : ℂ) *
            (∑ σY : Config S Y, B σY σY) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
          ring
  have hXne : (Fintype.card (Config S X) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hYne : (Fintype.card (Config S Y) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hRne : (Fintype.card Rest : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp only [normalizedTraceState_apply, hsumAB, hsumA, hsumB, hcard, Nat.cast_mul]
  field_simp [hXne, hYne, hRne]

end SpatiallyDecayingStates

/-! ### 2. Dynamic correlation quantities and sharp repair of `thm:g_decaying` -/

section DynamicCorrelations

variable {Γ : Type*} [MetricSpace Γ] [DecidableEq Γ] {S : Γ → Type*}
  [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]

/-- Literal dynamic correlation error `C_{A,B}^Λ(r, t)` defined in `(946)-(947)`, using the
coupled inflation semigroup `T_t^{(X ∪ Y)(r)}(AB)`. -/
def corrGen (ℒ : DissipativeInteraction S) {X Y Λ : Finset Γ}
    (hX : X ⊆ Λ) (hY : Y ⊆ Λ) (A : LocalAlg S X) (B : LocalAlg S Y)
    (r t : ℝ) (hr : 0 ≤ r) : ℝ :=
  ‖A‖ * ‖qdsSemigroup ℒ Λ t (localInclusion hY B) -
      localInclusion localInflation_subset
        (qdsSemigroup ℒ (localInflation Λ Y r) t
          (localInclusion (subset_localInflation hY hr) B))‖ +
  ‖B‖ * ‖qdsSemigroup ℒ Λ t (localInclusion hX A) -
      localInclusion localInflation_subset
        (qdsSemigroup ℒ (localInflation Λ X r) t
          (localInclusion (subset_localInflation hX hr) A))‖ +
  ‖qdsSemigroup ℒ Λ t (localInclusion hX A * localInclusion hY B) -
      localInclusion localInflation_subset
        (qdsSemigroup ℒ (localInflation Λ (X ∪ Y) r) t
          (localInclusion (subset_localInflation (Finset.union_subset hX hY) hr)
            (localInclusion Finset.subset_union_left A *
              localInclusion Finset.subset_union_right B)))‖

lemma corrGen_def (ℒ : DissipativeInteraction S) {X Y Λ : Finset Γ}
    (hX : X ⊆ Λ) (hY : Y ⊆ Λ) (A : LocalAlg S X) (B : LocalAlg S Y)
    (r t : ℝ) (hr : 0 ≤ r) :
    corrGen ℒ hX hY A B r t hr =
      ‖A‖ * ‖qdsSemigroup ℒ Λ t (localInclusion hY B) -
          localInclusion localInflation_subset
            (qdsSemigroup ℒ (localInflation Λ Y r) t
              (localInclusion (subset_localInflation hY hr) B))‖ +
      ‖B‖ * ‖qdsSemigroup ℒ Λ t (localInclusion hX A) -
          localInclusion localInflation_subset
            (qdsSemigroup ℒ (localInflation Λ X r) t
              (localInclusion (subset_localInflation hX hr) A))‖ +
      ‖qdsSemigroup ℒ Λ t (localInclusion hX A * localInclusion hY B) -
          localInclusion localInflation_subset
            (qdsSemigroup ℒ (localInflation Λ (X ∪ Y) r) t
              (localInclusion (subset_localInflation (Finset.union_subset hX hY) hr)
                (localInclusion Finset.subset_union_left A *
                  localInclusion Finset.subset_union_right B)))‖ := (rfl)

/-- Repaired decoupled dynamic correlation error `C̃_{A,B}^Λ(r, t)`, replacing
`T_t^{(X ∪ Y)(r)}(AB)` by the factorized product `T_t^{X(r)}(A) T_t^{Y(r)}(B)`. -/
def corrGenDecoupled (ℒ : DissipativeInteraction S) {X Y Λ : Finset Γ}
    (hX : X ⊆ Λ) (hY : Y ⊆ Λ) (A : LocalAlg S X) (B : LocalAlg S Y)
    (r t : ℝ) (hr : 0 ≤ r) : ℝ :=
  ‖A‖ * ‖qdsSemigroup ℒ Λ t (localInclusion hY B) -
      localInclusion localInflation_subset
        (qdsSemigroup ℒ (localInflation Λ Y r) t
          (localInclusion (subset_localInflation hY hr) B))‖ +
  ‖B‖ * ‖qdsSemigroup ℒ Λ t (localInclusion hX A) -
      localInclusion localInflation_subset
        (qdsSemigroup ℒ (localInflation Λ X r) t
          (localInclusion (subset_localInflation hX hr) A))‖ +
  ‖qdsSemigroup ℒ Λ t (localInclusion hX A * localInclusion hY B) -
      localInclusion localInflation_subset
        (qdsSemigroup ℒ (localInflation Λ X r) t
          (localInclusion (subset_localInflation hX hr) A)) *
      localInclusion localInflation_subset
        (qdsSemigroup ℒ (localInflation Λ Y r) t
          (localInclusion (subset_localInflation hY hr) B))‖

lemma corrGenDecoupled_def (ℒ : DissipativeInteraction S) {X Y Λ : Finset Γ}
    (hX : X ⊆ Λ) (hY : Y ⊆ Λ) (A : LocalAlg S X) (B : LocalAlg S Y)
    (r t : ℝ) (hr : 0 ≤ r) :
    corrGenDecoupled ℒ hX hY A B r t hr =
      ‖A‖ * ‖qdsSemigroup ℒ Λ t (localInclusion hY B) -
          localInclusion localInflation_subset
            (qdsSemigroup ℒ (localInflation Λ Y r) t
              (localInclusion (subset_localInflation hY hr) B))‖ +
      ‖B‖ * ‖qdsSemigroup ℒ Λ t (localInclusion hX A) -
          localInclusion localInflation_subset
            (qdsSemigroup ℒ (localInflation Λ X r) t
              (localInclusion (subset_localInflation hX hr) A))‖ +
      ‖qdsSemigroup ℒ Λ t (localInclusion hX A * localInclusion hY B) -
          localInclusion localInflation_subset
            (qdsSemigroup ℒ (localInflation Λ X r) t
              (localInclusion (subset_localInflation hX hr) A)) *
          localInclusion localInflation_subset
            (qdsSemigroup ℒ (localInflation Λ Y r) t
              (localInclusion (subset_localInflation hY hr) B))‖ := (rfl)

/-- **Sharp repair of Theorem (`thm:g_decaying`, `(942)`)**: dynamic correlation bound using the
decoupled error quantity `corrGenDecoupled`, holding for all `t ≥ 0` and `r ≥ 0`. -/
theorem thm_g_decaying (ℒ : DissipativeInteraction S) {Λ X Y : Finset Γ}
    (hX : X ⊆ Λ) (hY : Y ⊆ Λ) {ω : WeakDual ℂ (LocalAlg S Λ)} {G : ℝ → ℝ → ℝ → ℝ}
    (hω : HasSpatialCorrelationsGovernedBy Λ ω G) (A : LocalAlg S X) (B : LocalAlg S Y)
    {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) :
    ‖ω (qdsSemigroup ℒ Λ t (localInclusion hX A * localInclusion hY B)) -
        ω (qdsSemigroup ℒ Λ t (localInclusion hX A)) *
          ω (qdsSemigroup ℒ Λ t (localInclusion hY B))‖ ≤
      ‖A‖ * ‖B‖ * G ((localInflation Λ X r).card : ℝ) ((localInflation Λ Y r).card : ℝ)
          (setDist (localInflation Λ X r) (localInflation Λ Y r)) +
        corrGenDecoupled ℒ hX hY A B r t hr := by
  let Xr := localInflation Λ X r
  let Yr := localInflation Λ Y r
  let Ar0 : LocalAlg S Xr := qdsSemigroup ℒ Xr t (localInclusion (subset_localInflation hX hr) A)
  let Br0 : LocalAlg S Yr := qdsSemigroup ℒ Yr t (localInclusion (subset_localInflation hY hr) B)
  let Ar : LocalAlg S Λ := localInclusion localInflation_subset Ar0
  let Br : LocalAlg S Λ := localInclusion localInflation_subset Br0
  let At : LocalAlg S Λ := qdsSemigroup ℒ Λ t (localInclusion hX A)
  let Bt : LocalAlg S Λ := qdsSemigroup ℒ Λ t (localInclusion hY B)
  let ABt : LocalAlg S Λ := qdsSemigroup ℒ Λ t (localInclusion hX A * localInclusion hY B)
  have hAr0_norm : ‖Ar0‖ ≤ ‖A‖ :=
    (norm_qdsSemigroup_apply_le ℒ Xr ht _).trans (norm_localInclusion_le' _ A)
  have hBr0_norm : ‖Br0‖ ≤ ‖B‖ :=
    (norm_qdsSemigroup_apply_le ℒ Yr ht _).trans (norm_localInclusion_le' _ B)
  have hAr_norm : ‖Ar‖ ≤ ‖A‖ := (norm_localInclusion_le' _ Ar0).trans hAr0_norm
  have hBt_norm : ‖Bt‖ ≤ ‖B‖ :=
    (norm_qdsSemigroup_apply_le ℒ Λ ht _).trans (norm_localInclusion_le' hY B)
  have hsplit : ω ABt - ω At * ω Bt =
      (ω (Ar * Br) - ω Ar * ω Br) +
      ω Ar * (ω Br - ω Bt) +
      (ω ABt - ω (Ar * Br)) +
      (ω Ar - ω At) * ω Bt := by ring
  have hG_nn : 0 ≤ G (Xr.card : ℝ) (Yr.card : ℝ) (setDist Xr Yr) :=
    (hω.mem_Icc _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (setDist_nonneg Xr Yr)).1
  have h1 : ‖ω (Ar * Br) - ω Ar * ω Br‖ ≤
      ‖A‖ * ‖B‖ * G (Xr.card : ℝ) (Yr.card : ℝ) (setDist Xr Yr) := by
    refine (hω.corr_le localInflation_subset localInflation_subset Ar0 Br0).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hAr0_norm hBr0_norm (norm_nonneg _) (norm_nonneg _)) hG_nn
  have h2 : ‖ω Ar * (ω Br - ω Bt)‖ ≤ ‖A‖ * ‖Bt - Br‖ := by
    rw [norm_mul, ← map_sub]
    calc ‖ω Ar‖ * ‖ω (Br - Bt)‖
        ≤ ‖A‖ * ‖Br - Bt‖ :=
          mul_le_mul ((TauCeti.norm_apply_le_of_mem_stateSpace hω.isState Ar).trans hAr_norm)
            (TauCeti.norm_apply_le_of_mem_stateSpace hω.isState (Br - Bt))
            (norm_nonneg _) (norm_nonneg _)
      _ = ‖A‖ * ‖Bt - Br‖ := by rw [norm_sub_rev]
  have h3 : ‖ω ABt - ω (Ar * Br)‖ ≤ ‖ABt - Ar * Br‖ := by
    rw [← map_sub]
    exact TauCeti.norm_apply_le_of_mem_stateSpace hω.isState (ABt - Ar * Br)
  have h4 : ‖(ω Ar - ω At) * ω Bt‖ ≤ ‖B‖ * ‖At - Ar‖ := by
    rw [norm_mul, ← map_sub, mul_comm]
    calc ‖ω Bt‖ * ‖ω (Ar - At)‖
        ≤ ‖B‖ * ‖Ar - At‖ :=
          mul_le_mul ((TauCeti.norm_apply_le_of_mem_stateSpace hω.isState Bt).trans hBt_norm)
            (TauCeti.norm_apply_le_of_mem_stateSpace hω.isState (Ar - At))
            (norm_nonneg _) (norm_nonneg _)
      _ = ‖B‖ * ‖At - Ar‖ := by rw [norm_sub_rev]
  have htri : ‖ω ABt - ω At * ω Bt‖ ≤
      ‖ω (Ar * Br) - ω Ar * ω Br‖ + ‖ω Ar * (ω Br - ω Bt)‖ +
        ‖ω ABt - ω (Ar * Br)‖ + ‖(ω Ar - ω At) * ω Bt‖ := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
  calc ‖ω ABt - ω At * ω Bt‖
      ≤ ‖ω (Ar * Br) - ω Ar * ω Br‖ + ‖ω Ar * (ω Br - ω Bt)‖ +
          ‖ω ABt - ω (Ar * Br)‖ + ‖(ω Ar - ω At) * ω Bt‖ := htri
    _ ≤ ‖A‖ * ‖B‖ * G (Xr.card : ℝ) (Yr.card : ℝ) (setDist Xr Yr) +
          ‖A‖ * ‖Bt - Br‖ + ‖ABt - Ar * Br‖ + ‖B‖ * ‖At - Ar‖ :=
        add_le_add (add_le_add (add_le_add h1 h2) h3) h4
    _ = ‖A‖ * ‖B‖ * G (Xr.card : ℝ) (Yr.card : ℝ) (setDist Xr Yr) +
          (‖A‖ * ‖Bt - Br‖ + ‖B‖ * ‖At - Ar‖ + ‖ABt - Ar * Br‖) := by ring
    _ = ‖A‖ * ‖B‖ * G (Xr.card : ℝ) (Yr.card : ℝ) (setDist Xr Yr) +
          corrGenDecoupled ℒ hX hY A B r t hr := rfl

/-- Product-state corollary of `thm_g_decaying` (`(984)`): when `ω` is a product state and
`2 * r < setDist X Y`, the static correlation term vanishes. -/
theorem thm_g_decaying_product_state (ℒ : DissipativeInteraction S) {Λ X Y : Finset Γ}
    (hX : X ⊆ Λ) (hY : Y ⊆ Λ) {ω : WeakDual ℂ (LocalAlg S Λ)}
    (hprod : IsProductState Λ ω) (A : LocalAlg S X) (B : LocalAlg S Y)
    {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) (hdist : 2 * r < setDist X Y) :
    ‖ω (qdsSemigroup ℒ Λ t (localInclusion hX A * localInclusion hY B)) -
        ω (qdsSemigroup ℒ Λ t (localInclusion hX A)) *
          ω (qdsSemigroup ℒ Λ t (localInclusion hY B))‖ ≤
      corrGenDecoupled ℒ hX hY A B r t hr := by
  have hpos_d : 0 < setDist X Y := by linarith
  have hXY_ne : (X ×ˢ Y).Nonempty := by
    by_contra hne
    simp [setDist_def, hne] at hpos_d
  have hXne : X.Nonempty := ⟨hXY_ne.choose.1, (Finset.mem_product.mp hXY_ne.choose_spec).1⟩
  have hYne : Y.Nonempty := ⟨hXY_ne.choose.2, (Finset.mem_product.mp hXY_ne.choose_spec).2⟩
  have hXr_ne : (localInflation Λ X r).Nonempty := hXne.mono (subset_localInflation hX hr)
  have hYr_ne : (localInflation Λ Y r).Nonempty := hYne.mono (subset_localInflation hY hr)
  have hdisj_r : Disjoint (localInflation Λ X r) (localInflation Λ Y r) :=
    disjoint_localInflation_of_two_mul_lt_setDist hdist
  have hd_pos : 0 < setDist (localInflation Λ X r) (localInflation Λ Y r) :=
    setDist_pos_of_disjoint hXr_ne hYr_ne hdisj_r
  have h := thm_g_decaying ℒ hX hY hprod.hasSpatialCorrelationsGovernedBy A B ht hr
  simpa [hd_pos] using h

end DynamicCorrelations

end Papers.arxiv_2404_17577
