module

public import PaperLib.Analysis.OperatorSpace.LindbladGenerator
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2404_17577.DecayBounds
public import Papers.arxiv_2404_17577.LocalAlgebra
public import Papers.arxiv_2404_17577.Setup
public import TauCeti.Analysis.CStarAlgebra.State.Space
public import TauCeti.Analysis.Normed.Operator.Exponential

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
# Dissipative Spin-System Interactions, UCP Semigroups, and Interaction Norms (`arxiv-2404.17577`)

Section 2.1 dissipative interactions, Heisenberg-picture quantum dynamical semigroups, Duhamel
identities, and interaction norms:
- Heisenberg-picture GKLS generators `heisenbergLindblad` (`(197)`) and `DissipativeInteraction`.
- Finite-volume generators `subGen`, `finVolGen` (`ℒ^Λ`), and `finRangeGen` (`ℒ^{Λ, R}`),
  and tensor-extension compatibility (`extendMap_heisenbergLindblad`,
  `subGen_localInclusion_of_subset`).
- Quantum dynamical semigroups `qdsSubSemigroup`, `qdsSemigroup` (`T_t^Λ`), and
  `qdsApproxSemigroup` (`T_t^{Λ, R}`): complete positivity, unitality, and complete contractivity
  `‖T_t‖_{cb} ≤ 1` proved via trace-adjoint duality with `Matrix.gklsGenerator`, Kraus
  representation, and Paulsen's CB norm theorem.
- Duhamel and variation-of-constants integral formulas (`(361)`, `(533)`, `(783)`).
- Doubly anchored `F`-norm `HasFiniteFNorm` / `fNormInteraction` (`‖ℒ‖_F`), uniform norm
  `IsUniformlyBounded` / `infNormInteraction` (`‖ℒ‖_∞`), and finite-range saturation `(434)`.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder MatrixOrder
open Filter MeasureTheory

namespace Papers.arxiv_2404_17577

/-! ### 1. Heisenberg Lindbladians `(197)` and tensor extensions -/

section Lindblad

variable {Γ : Type*} [DecidableEq Γ] {S : Γ → Type*}
  [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]

/-- Linear Heisenberg-picture GKLS map `(197)` on `LocalAlg S Z`:
`A ↦ i [H, A] + ∑ j, (K_j^* A K_j - (1/2) {K_j^* K_j, A})`. -/
def heisenbergLindbladLinear {Z : Finset Γ} (H : LocalAlg S Z) {ι : Type*} [Fintype ι]
    (K : ι → LocalAlg S Z) : Module.End ℂ (LocalAlg S Z) where
  toFun A := Complex.I • (H * A - A * H) +
    ∑ j : ι, (star (K j) * A * K j -
      (1 / 2 : ℂ) • (star (K j) * K j * A + A * (star (K j) * K j)))
  map_add' A B := by
    have h1 : Complex.I • (H * (A + B) - (A + B) * H) =
        Complex.I • (H * A - A * H) + Complex.I • (H * B - B * H) := by
      simp only [mul_add, add_mul, smul_sub, smul_add]
      abel
    have h2 : (∑ j : ι, (star (K j) * (A + B) * K j -
          (1 / 2 : ℂ) • (star (K j) * K j * (A + B) + (A + B) * (star (K j) * K j)))) =
        (∑ j : ι, (star (K j) * A * K j -
          (1 / 2 : ℂ) • (star (K j) * K j * A + A * (star (K j) * K j)))) +
        ∑ j : ι, (star (K j) * B * K j -
          (1 / 2 : ℂ) • (star (K j) * K j * B + B * (star (K j) * K j))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [mul_add, add_mul, smul_add]
      abel
    rw [h1, h2]
    abel
  map_smul' c A := by
    simp only [mul_smul_comm, smul_mul_assoc, smul_sub, smul_add, RingHom.id_apply,
      Finset.smul_sum, smul_comm Complex.I c, smul_comm (1 / 2 : ℂ) c]

lemma heisenbergLindbladLinear_apply {Z : Finset Γ} (H : LocalAlg S Z) {ι : Type*} [Fintype ι]
    (K : ι → LocalAlg S Z) (A : LocalAlg S Z) :
    heisenbergLindbladLinear H K A = Complex.I • (H * A - A * H) +
      ∑ j : ι, (star (K j) * A * K j -
        (1 / 2 : ℂ) • (star (K j) * K j * A + A * (star (K j) * K j))) := (rfl)

/-- Heisenberg-picture GKLS map `(197)` bundled as a `CompletelyBoundedMap` on `LocalAlg S Z`. -/
def heisenbergLindblad {Z : Finset Γ} (H : LocalAlg S Z) {ι : Type*} [Fintype ι]
    (K : ι → LocalAlg S Z) : CompletelyBoundedMap ℂ (LocalAlg S Z) (LocalAlg S Z) :=
  toCB (heisenbergLindbladLinear H K)

@[simp]
lemma heisenbergLindblad_apply {Z : Finset Γ} (H : LocalAlg S Z) {ι : Type*} [Fintype ι]
    (K : ι → LocalAlg S Z) (A : LocalAlg S Z) :
    heisenbergLindblad H K A = Complex.I • (H * A - A * H) +
      ∑ j : ι, (star (K j) * A * K j -
        (1 / 2 : ℂ) • (star (K j) * K j * A + A * (star (K j) * K j))) := by
  rw [heisenbergLindblad, toCB_apply, heisenbergLindbladLinear_apply]

lemma heisenbergLindblad_one {Z : Finset Γ} (H : LocalAlg S Z) {ι : Type*} [Fintype ι]
    (K : ι → LocalAlg S Z) :
    heisenbergLindblad H K 1 = 0 := by
  rw [heisenbergLindblad_apply, mul_one, one_mul, sub_self, smul_zero, zero_add]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [mul_one, mul_one, one_mul, ← two_smul ℂ (star (K j) * K j), smul_smul]
  norm_num

lemma isCBZero_heisenbergLindblad {Z : Finset Γ} (H : LocalAlg S Z) {ι : Type*} [Fintype ι]
    (K : ι → LocalAlg S Z) :
    IsCBZero (heisenbergLindblad H K) :=
  (isCBZero_iff _).mpr (heisenbergLindblad_one H K)

private lemma blockSplitEquiv_localInclusion {Z Λ : Finset Γ} (h : Z ⊆ Λ) (B : LocalAlg S Z)
    (ζ₁ ζ₂ : ConfigComp S Z Λ) :
    blockSplitEquiv h (localInclusion h B) ζ₁ ζ₂ = if ζ₁ = ζ₂ then B else 0 := by
  ext σ₀ τ₀
  rw [blockSplitEquiv_apply, localInclusion_apply]
  have h1 : (configEquiv h ((configEquiv h).symm (σ₀, ζ₁))).2 = ζ₁ := by simp
  have h2 : (configEquiv h ((configEquiv h).symm (τ₀, ζ₂))).2 = ζ₂ := by simp
  rw [h1, h2]
  split_ifs with hζ
  · congr 1 <;> ext i <;> simp [Finset.restrict₂, i.2]
  · rfl

private lemma blockSplitEquiv_mul_localInclusion_left {Z Λ : Finset Γ} (h : Z ⊆ Λ)
    (B : LocalAlg S Z) (X : LocalAlg S Λ) (ζ₁ ζ₂ : ConfigComp S Z Λ) :
    blockSplitEquiv h (localInclusion h B * X) ζ₁ ζ₂ = B * blockSplitEquiv h X ζ₁ ζ₂ := by
  rw [map_mul, CStarMatrix.mul_apply, Finset.sum_eq_single ζ₁]
  · rw [blockSplitEquiv_localInclusion, ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne]
  · intro ζ _ hζ
    rw [blockSplitEquiv_localInclusion,
      ite_eq_right_iff.mpr fun heq ↦ absurd heq.symm hζ, zero_mul]
  · intro hmem
    exact absurd (Finset.mem_univ ζ₁) hmem

private lemma blockSplitEquiv_mul_localInclusion_right {Z Λ : Finset Γ} (h : Z ⊆ Λ)
    (X : LocalAlg S Λ) (B : LocalAlg S Z) (ζ₁ ζ₂ : ConfigComp S Z Λ) :
    blockSplitEquiv h (X * localInclusion h B) ζ₁ ζ₂ = blockSplitEquiv h X ζ₁ ζ₂ * B := by
  rw [map_mul, CStarMatrix.mul_apply, Finset.sum_eq_single ζ₂]
  · rw [blockSplitEquiv_localInclusion, ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne]
  · intro ζ _ hζ
    rw [blockSplitEquiv_localInclusion,
      ite_eq_right_iff.mpr fun heq ↦ absurd heq hζ, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ ζ₂) hmem

lemma extendMap_heisenbergLindblad {Z Λ : Finset Γ} (h : Z ⊆ Λ)
    (H : LocalAlg S Z) {ι : Type*} [Fintype ι] (K : ι → LocalAlg S Z) :
    extendMap h (heisenbergLindblad H K) =
      heisenbergLindblad (localInclusion h H) (fun j ↦ localInclusion h (K j)) := by
  refine CompletelyBoundedMap.ext fun X ↦ ?_
  rw [heisenbergLindblad_apply, extendMap_apply]
  have hinj : Function.Injective (blockSplitEquiv (S := S) h) := (blockSplitEquiv h).injective
  apply hinj
  rw [StarAlgEquiv.apply_symm_apply]
  have hadd : ∀ A B : LocalAlg S Λ,
      blockSplitEquiv h (A + B) = blockSplitEquiv h A + blockSplitEquiv h B :=
    fun _ _ ↦ map_add _ _ _
  have hsub : ∀ A B : LocalAlg S Λ,
      blockSplitEquiv h (A - B) = blockSplitEquiv h A - blockSplitEquiv h B :=
    fun _ _ ↦ map_sub _ _ _
  have hsmul : ∀ (c : ℂ) (A : LocalAlg S Λ),
      blockSplitEquiv h (c • A) = c • blockSplitEquiv h A :=
    fun _ _ ↦ map_smul _ _ _
  have hsum : ∀ (f : ι → LocalAlg S Λ),
      blockSplitEquiv h (∑ j : ι, f j) = ∑ j : ι, blockSplitEquiv h (f j) :=
    fun _ ↦ map_sum _ _ _
  rw [hadd, hsmul, hsub, hsum]
  have hterm (j : ι) :
      blockSplitEquiv h (star (localInclusion h (K j)) * X * localInclusion h (K j) -
        (1 / 2 : ℂ) • (star (localInclusion h (K j)) * localInclusion h (K j) * X +
          X * (star (localInclusion h (K j)) * localInclusion h (K j)))) =
      blockSplitEquiv h (localInclusion h (star (K j)) * (X * localInclusion h (K j))) -
        (1 / 2 : ℂ) • (blockSplitEquiv h (localInclusion h (star (K j) * K j) * X) +
          blockSplitEquiv h (X * localInclusion h (star (K j) * K j))) := by
    rw [hsub, hsmul, hadd, ← map_star (localInclusion h), ← map_mul (localInclusion h),
      mul_assoc (localInclusion h (star (K j))) X (localInclusion h (K j))]
  simp_rw [hterm]
  ext ζ₁ ζ₂ σ₀ τ₀
  rw [CStarMatrix.map_apply, heisenbergLindblad_apply]
  simp only [CStarMatrix.add_apply, CStarMatrix.smul_apply, CStarMatrix.sub_apply,
    CStarMatrix.sum_apply, blockSplitEquiv_mul_localInclusion_left,
    blockSplitEquiv_mul_localInclusion_right, mul_assoc]

end Lindblad

/-! ### 2. Dissipative interactions and finite-volume generators -/

section Interactions

/-- A dissipative interaction `ℒ = {L_Z}` on `(Γ, S)` consisting of `CompletelyBoundedMap`s
`L_Z` on `LocalAlg S Z` in Heisenberg-picture Lindblad form `(197)`. -/
@[ext]
structure DissipativeInteraction {Γ : Type*} [DecidableEq Γ] (S : Γ → Type*)
    [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)] where
  /-- Local Lindblad generator on finite support `Z`. -/
  L : ∀ Z : Finset Γ, CompletelyBoundedMap ℂ (LocalAlg S Z) (LocalAlg S Z)
  isLindblad : ∀ Z : Finset Γ, ∃ (H : LocalAlg S Z) (ℓ : ℕ) (K : Fin ℓ → LocalAlg S Z),
    IsSelfAdjoint H ∧ L Z = heisenbergLindblad H K

variable {Γ : Type*} [DecidableEq Γ] {S : Γ → Type*}
  [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]

lemma DissipativeInteraction.map_one (ℒ : DissipativeInteraction S) (Z : Finset Γ) :
    ℒ.L Z 1 = 0 := by
  obtain ⟨H, ℓ, K, _, hL⟩ := ℒ.isLindblad Z
  rw [hL, heisenbergLindblad_one]

lemma DissipativeInteraction.isCBZero (ℒ : DissipativeInteraction S) (Z : Finset Γ) :
    IsCBZero (ℒ.L Z) :=
  (isCBZero_iff _).mpr (ℒ.map_one Z)

lemma DissipativeInteraction.L_empty (ℒ : DissipativeInteraction S) : ℒ.L ∅ = 0 := by
  obtain ⟨H, ℓ, K, _, hL⟩ := ℒ.isLindblad ∅
  rw [hL]
  refine CompletelyBoundedMap.ext fun A ↦ ?_
  rw [heisenbergLindblad_apply, CompletelyBoundedMap.zero_apply]
  have hsub : ∀ σ τ : Config S ∅, σ = τ :=
    fun σ τ ↦ funext fun i ↦ False.elim (Finset.notMem_empty i.1 i.2)
  have hmul : ∀ X Y : LocalAlg S ∅, X * Y = Y * X := fun X Y ↦ by
    ext σ τ
    simp only [CStarMatrix.mul_apply]
    rw [Finset.sum_eq_single σ (fun ρ _ hne ↦ absurd (hsub ρ σ) hne)
        (fun hmem ↦ absurd (Finset.mem_univ σ) hmem),
      Finset.sum_eq_single σ (fun ρ _ hne ↦ absurd (hsub ρ σ) hne)
        (fun hmem ↦ absurd (Finset.mem_univ σ) hmem),
      hsub τ σ]
    exact mul_comm _ _
  rw [sub_eq_zero.mpr (hmul H A), smul_zero, zero_add]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hk1 : star (K j) * A * K j = star (K j) * K j * A := by
    rw [mul_assoc, hmul A (K j), ← mul_assoc]
  have hk2 : A * (star (K j) * K j) = star (K j) * K j * A := hmul A _
  rw [hk1, hk2, ← two_smul ℂ (star (K j) * K j * A), smul_smul]
  norm_num

/-- Generator `∑_{Z ∈ s, Z ⊆ Λ} L_Z ⊗ id_{Λ \ Z}` associated to a finite family `s` of interaction
supports inside `Λ`. -/
def subGen (ℒ : DissipativeInteraction S) (Λ : Finset Γ) (s : Finset (Finset Γ)) :
    CompletelyBoundedMap ℂ (LocalAlg S Λ) (LocalAlg S Λ) :=
  ∑ Z ∈ s, if h : Z ⊆ Λ then extendMap h (ℒ.L Z) else 0

lemma subGen_def (ℒ : DissipativeInteraction S) (Λ : Finset Γ) (s : Finset (Finset Γ)) :
    subGen ℒ Λ s = ∑ Z ∈ s, if h : Z ⊆ Λ then extendMap h (ℒ.L Z) else 0 := (rfl)

/-- Total finite-volume generator `ℒ^Λ = ∑_{Z ⊆ Λ} L_Z` from `(200)` / `(315)`. -/
def finVolGen (ℒ : DissipativeInteraction S) (Λ : Finset Γ) :
    CompletelyBoundedMap ℂ (LocalAlg S Λ) (LocalAlg S Λ) :=
  subGen ℒ Λ Λ.powerset

lemma finVolGen_def (ℒ : DissipativeInteraction S) (Λ : Finset Γ) :
    finVolGen ℒ Λ = subGen ℒ Λ Λ.powerset := (rfl)

/-- Finite-range approximate generator `ℒ^{Λ, R} = ∑_{Z ⊆ Λ, diam(Z) ≤ R} L_Z` from `(319)`. -/
def finRangeGen [MetricSpace Γ] (ℒ : DissipativeInteraction S) (Λ : Finset Γ) (R : ℝ) :
    CompletelyBoundedMap ℂ (LocalAlg S Λ) (LocalAlg S Λ) :=
  subGen ℒ Λ (Λ.powerset.filter fun Z ↦ setDiam Z ≤ R)

lemma finRangeGen_def [MetricSpace Γ] (ℒ : DissipativeInteraction S) (Λ : Finset Γ) (R : ℝ) :
    finRangeGen ℒ Λ R = subGen ℒ Λ (Λ.powerset.filter fun Z ↦ setDiam Z ≤ R) := (rfl)

private lemma finset_sum_cb_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [OperatorSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [OperatorSpace ℂ F]
    {α : Type*} (s : Finset α) (g : α → CompletelyBoundedMap ℂ E F) (x : E) :
    (∑ a ∈ s, g a) x = ∑ a ∈ s, g a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (g a + ∑ b ∈ s, g b) x = g a x + ∑ b ∈ s, g b x
    exact congrArg (g a x + ·) ih

@[simp]
lemma subGen_apply (ℒ : DissipativeInteraction S) (Λ : Finset Γ) (s : Finset (Finset Γ))
    (A : LocalAlg S Λ) :
    subGen ℒ Λ s A = ∑ Z ∈ s, if h : Z ⊆ Λ then extendMap h (ℒ.L Z) A else 0 := by
  rw [subGen_def, finset_sum_cb_apply]
  refine Finset.sum_congr rfl fun Z _ ↦ ?_
  split_ifs <;> rfl

omit [∀ x, DecidableEq (S x)] in
@[simp]
lemma extendMap_zero {Z Λ : Finset Γ} (h : Z ⊆ Λ) :
    extendMap (S := S) h 0 = 0 := by
  refine CompletelyBoundedMap.ext fun X ↦ ?_
  rw [extendMap_apply, CompletelyBoundedMap.zero_apply]
  have hmap : (blockSplitEquiv h X).map
      (0 : CompletelyBoundedMap ℂ (LocalAlg S Z) (LocalAlg S Z)) = 0 := by
    ext ζ₁ ζ₂ σ₀ τ₀
    simp
  rw [hmap, map_zero]

lemma extendMap_one_eq_zero {Z Λ : Finset Γ} (h : Z ⊆ Λ)
    (Φ : CompletelyBoundedMap ℂ (LocalAlg S Z) (LocalAlg S Z)) (h0 : Φ 1 = 0) :
    extendMap h Φ 1 = 0 := by
  rw [← map_one (localInclusion h), extendMap_localInclusion_self, h0, map_zero]

lemma subGen_one (ℒ : DissipativeInteraction S) (Λ : Finset Γ) (s : Finset (Finset Γ)) :
    subGen ℒ Λ s 1 = 0 := by
  rw [subGen_apply]
  refine Finset.sum_eq_zero fun Z _ ↦ ?_
  split_ifs with h
  · exact extendMap_one_eq_zero h (ℒ.L Z) (ℒ.map_one Z)
  · rfl

lemma subGen_sdiff_eq {ℒ : DissipativeInteraction S} {Λ : Finset Γ}
    {s₁ s₂ : Finset (Finset Γ)} (hs : s₂ ⊆ s₁) :
    subGen ℒ Λ s₁ - subGen ℒ Λ s₂ = subGen ℒ Λ (s₁ \ s₂) := by
  simp only [subGen_def]
  exact (Finset.sum_sdiff_eq_sub hs).symm

lemma subGen_filter_subset_eq (ℒ : DissipativeInteraction S) (Λ : Finset Γ)
    (s : Finset (Finset Γ)) :
    subGen ℒ Λ s = subGen ℒ Λ (s.filter fun Z ↦ Z ⊆ Λ) := by
  classical
  simp only [subGen_def]
  rw [← Finset.sum_filter_add_sum_filter_not s (fun Z ↦ Z ⊆ Λ)]
  have hzero : (∑ Z ∈ s.filter (fun Z ↦ ¬ Z ⊆ Λ),
      if h : Z ⊆ Λ then extendMap h (ℒ.L Z) else 0) = 0 := by
    refine Finset.sum_eq_zero fun Z hZ ↦ ?_
    have hnot : ¬ Z ⊆ Λ := (Finset.mem_filter.mp hZ).2
    simp [hnot]
  rw [hzero, add_zero]

lemma subGen_localInclusion_of_subset (ℒ : DissipativeInteraction S)
    {Λ₀ Λ : Finset Γ} (hΛ₀ : Λ₀ ⊆ Λ) {s : Finset (Finset Γ)} (hs : ∀ Z ∈ s, Z ⊆ Λ₀)
    (M : LocalAlg S Λ₀) :
    subGen ℒ Λ s (localInclusion hΛ₀ M) = localInclusion hΛ₀ (subGen ℒ Λ₀ s M) := by
  simp only [subGen_apply, map_sum]
  refine Finset.sum_congr rfl fun Z hZ ↦ ?_
  have hZ0 : Z ⊆ Λ₀ := hs Z hZ
  have hZL : Z ⊆ Λ := hZ0.trans hΛ₀
  simp only [hZ0, hZL, ↓reduceDIte]
  exact extendMap_localInclusion_of_subset hZ0 hΛ₀ (ℒ.L Z) M

lemma commute_subGen_extendMap (ℒ : DissipativeInteraction S) {Λ Y : Finset Γ}
    (hY : Y ⊆ Λ) {s : Finset (Finset Γ)} (hs : ∀ Z ∈ s, Disjoint Z Y)
    (K : CompletelyBoundedMap ℂ (LocalAlg S Y) (LocalAlg S Y)) (A : LocalAlg S Λ) :
    extendMap hY K (subGen ℒ Λ s A) = subGen ℒ Λ s (extendMap hY K A) := by
  simp only [subGen_apply, map_sum]
  refine Finset.sum_congr rfl fun Z hZ ↦ ?_
  split_ifs with hZL
  · exact (commute_extendMap hZL hY (hs Z hZ) (ℒ.L Z) K A).symm
  · simp

lemma commute_extendMap_subGen (ℒ : DissipativeInteraction S) {Λ Y : Finset Γ}
    (hY : Y ⊆ Λ) {s : Finset (Finset Γ)} (hs : ∀ Z ∈ s, Disjoint Z Y)
    (K : CompletelyBoundedMap ℂ (LocalAlg S Y) (LocalAlg S Y)) :
    (extendMap hY K).comp (subGen ℒ Λ s) = (subGen ℒ Λ s).comp (extendMap hY K) :=
  CompletelyBoundedMap.ext fun A ↦ commute_subGen_extendMap ℒ hY hs K A

lemma norm_subGen_diff_apply_le (ℒ : DissipativeInteraction S)
    {Λ : Finset Γ} {s₁ s₂ : Finset (Finset Γ)} (hs : s₂ ⊆ s₁) (A : LocalAlg S Λ) :
    ‖(subGen ℒ Λ s₁ - subGen ℒ Λ s₂) A‖ ≤
      ∑ Z ∈ s₁ \ s₂, if h : Z ⊆ Λ then ‖extendMap h (ℒ.L Z) A‖ else 0 := by
  rw [subGen_sdiff_eq hs, subGen_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun Z _ ↦ ?_)
  split_ifs <;> simp

end Interactions

/-! ### 3. Quantum dynamical semigroups, UCP contractivity, and Duhamel formulas -/

section Semigroups

variable {Γ : Type*} [DecidableEq Γ] {S : Γ → Type*}
  [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]

omit [∀ x, DecidableEq (S x)] in
private def evalCB {Λ : Finset Γ} (A : LocalAlg S Λ) :
    CompletelyBoundedMap ℂ (LocalAlg S Λ) (LocalAlg S Λ) →L[ℂ] LocalAlg S Λ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ u A
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    ‖A‖ fun u ↦ by
      change ‖u.toContinuousLinearMap A‖ ≤ ‖A‖ * ‖u‖
      calc ‖u.toContinuousLinearMap A‖
          ≤ ‖u.toContinuousLinearMap‖ * ‖A‖ := u.toContinuousLinearMap.le_opNorm A
        _ ≤ ‖u‖ * ‖A‖ :=
          mul_le_mul_of_nonneg_right (CompletelyBoundedMap.norm_coe_le_norm u) (norm_nonneg A)
        _ = ‖A‖ * ‖u‖ := mul_comm _ _

omit [∀ x, DecidableEq (S x)] in
@[simp]
private lemma evalCB_apply {Λ : Finset Γ} (A : LocalAlg S Λ)
    (u : CompletelyBoundedMap ℂ (LocalAlg S Λ) (LocalAlg S Λ)) :
    evalCB A u = u A := rfl

/-- Quantum dynamical semigroup `t ↦ exp(t · subGen ℒ Λ s)` generated by a subset of
interactions inside `Λ`. -/
def qdsSubSemigroup (ℒ : DissipativeInteraction S) (Λ : Finset Γ) (s : Finset (Finset Γ))
    (t : ℝ) : CompletelyBoundedMap ℂ (LocalAlg S Λ) (LocalAlg S Λ) :=
  NormedSpace.exp ((t : ℂ) • subGen ℒ Λ s)

lemma qdsSubSemigroup_def (ℒ : DissipativeInteraction S) (Λ : Finset Γ) (s : Finset (Finset Γ))
    (t : ℝ) :
    qdsSubSemigroup ℒ Λ s t = NormedSpace.exp ((t : ℂ) • subGen ℒ Λ s) := (rfl)

/-- Finite-volume dynamics `T_t^Λ = exp(t ℒ^Λ)` (`(203)`, `(315)`). -/
def qdsSemigroup (ℒ : DissipativeInteraction S) (Λ : Finset Γ) (t : ℝ) :
    CompletelyBoundedMap ℂ (LocalAlg S Λ) (LocalAlg S Λ) :=
  qdsSubSemigroup ℒ Λ Λ.powerset t

lemma qdsSemigroup_def (ℒ : DissipativeInteraction S) (Λ : Finset Γ) (t : ℝ) :
    qdsSemigroup ℒ Λ t = qdsSubSemigroup ℒ Λ Λ.powerset t := (rfl)

/-- Finite-range approximate dynamics `T_t^{Λ, R} = exp(t ℒ^{Λ, R})` (`(319)`). -/
def qdsApproxSemigroup [MetricSpace Γ] (ℒ : DissipativeInteraction S) (Λ : Finset Γ)
    (R t : ℝ) : CompletelyBoundedMap ℂ (LocalAlg S Λ) (LocalAlg S Λ) :=
  qdsSubSemigroup ℒ Λ (Λ.powerset.filter fun Z ↦ setDiam Z ≤ R) t

lemma qdsApproxSemigroup_def [MetricSpace Γ] (ℒ : DissipativeInteraction S) (Λ : Finset Γ)
    (R t : ℝ) :
    qdsApproxSemigroup ℒ Λ R t =
      qdsSubSemigroup ℒ Λ (Λ.powerset.filter fun Z ↦ setDiam Z ≤ R) t := (rfl)

@[simp]
lemma qdsSubSemigroup_zero (ℒ : DissipativeInteraction S) (Λ : Finset Γ)
    (s : Finset (Finset Γ)) :
    qdsSubSemigroup ℒ Λ s 0 = 1 := by
  rw [qdsSubSemigroup_def, Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero]

lemma qdsSubSemigroup_add (ℒ : DissipativeInteraction S) (Λ : Finset Γ)
    (s : Finset (Finset Γ)) (t₁ t₂ : ℝ) :
    qdsSubSemigroup ℒ Λ s (t₁ + t₂) =
      (qdsSubSemigroup ℒ Λ s t₁) * (qdsSubSemigroup ℒ Λ s t₂) := by
  let +nondep : NormedAlgebra ℚ (CompletelyBoundedMap ℂ (LocalAlg S Λ) (LocalAlg S Λ)) :=
    .restrictScalars ℚ ℂ _
  have hcomm : Commute ((t₁ : ℂ) • subGen ℒ Λ s) ((t₂ : ℂ) • subGen ℒ Λ s) :=
    ((Commute.refl _).smul_left _).smul_right _
  rw [qdsSubSemigroup_def, qdsSubSemigroup_def, qdsSubSemigroup_def,
    Complex.ofReal_add, add_smul, NormedSpace.exp_add_of_commute hcomm]

lemma qdsSubSemigroup_add_apply (ℒ : DissipativeInteraction S) (Λ : Finset Γ)
    (s : Finset (Finset Γ)) (t₁ t₂ : ℝ) (A : LocalAlg S Λ) :
    qdsSubSemigroup ℒ Λ s (t₁ + t₂) A =
      qdsSubSemigroup ℒ Λ s t₁ (qdsSubSemigroup ℒ Λ s t₂ A) := by
  rw [qdsSubSemigroup_add, CompletelyBoundedMap.mul_apply]

lemma qdsSubSemigroup_one (ℒ : DissipativeInteraction S) (Λ : Finset Γ)
    (s : Finset (Finset Γ)) (t : ℝ) :
    qdsSubSemigroup ℒ Λ s t 1 = 1 := by
  let L := subGen ℒ Λ s
  have hpow : ∀ k : ℕ, (((t : ℂ) • L) ^ k) 1 = if k = 0 then (1 : LocalAlg S Λ) else 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', CompletelyBoundedMap.mul_apply, ih]
      by_cases hk : k = 0
      · subst hk
        simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero]
        change ((t : ℂ) • L) 1 = 0
        rw [CompletelyBoundedMap.smul_apply, subGen_one, smul_zero]
      · simp [hk]
  have hsum :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) • L)).mapL (evalCB (1 : LocalAlg S Λ))
  have hcongr : (fun k : ℕ ↦ evalCB (1 : LocalAlg S Λ)
        ((k.factorial⁻¹ : ℂ) • ((t : ℂ) • L) ^ k)) =
      fun k : ℕ ↦ if k = 0 then (1 : LocalAlg S Λ) else 0 := by
    ext k
    simp only [evalCB_apply, CompletelyBoundedMap.smul_apply, hpow k]
    split_ifs with hk
    · subst hk; simp
    · simp
  rw [hcongr] at hsum
  exact hsum.unique (hasSum_ite_eq 0 (1 : LocalAlg S Λ))

private lemma subGen_eq_heisenbergLindblad (ℒ : DissipativeInteraction S) (Λ : Finset Γ)
    (s : Finset (Finset Γ)) :
    ∃ (H : LocalAlg S Λ) (n : ℕ) (K : Fin n → LocalAlg S Λ),
      IsSelfAdjoint H ∧ subGen ℒ Λ s = heisenbergLindblad H K := by
  classical
  let s' := s.filter fun Z ↦ Z ⊆ Λ
  have hs' : ∀ Z : s', Z.1 ⊆ Λ := fun Z ↦ (Finset.mem_filter.mp Z.2).2
  let H_Z : ∀ Z : s', LocalAlg S Z.1 := fun Z ↦ Classical.choose (ℒ.isLindblad Z.1)
  let ℓ_Z : ∀ Z : s', ℕ := fun Z ↦ Classical.choose (Classical.choose_spec (ℒ.isLindblad Z.1))
  let K_Z : ∀ Z : s', Fin (ℓ_Z Z) → LocalAlg S Z.1 :=
    fun Z ↦ Classical.choose (Classical.choose_spec (Classical.choose_spec (ℒ.isLindblad Z.1)))
  have hspec (Z : s') : IsSelfAdjoint (H_Z Z) ∧ ℒ.L Z.1 = heisenbergLindblad (H_Z Z) (K_Z Z) :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (ℒ.isLindblad Z.1)))
  let H : LocalAlg S Λ := ∑ Z : s', localInclusion (hs' Z) (H_Z Z)
  let e := Fintype.equivFin (Σ Z : s', Fin (ℓ_Z Z))
  let K : Fin (Fintype.card (Σ Z : s', Fin (ℓ_Z Z))) → LocalAlg S Λ :=
    fun i ↦ localInclusion (hs' (e.symm i).1) (K_Z (e.symm i).1 (e.symm i).2)
  refine ⟨H, _, K, ?_, ?_⟩
  · rw [IsSelfAdjoint, star_sum]
    exact Finset.sum_congr rfl fun Z _ ↦ ((hspec Z).1.map (localInclusion (hs' Z))).star_eq
  · rw [subGen_filter_subset_eq ℒ Λ s]
    refine CompletelyBoundedMap.ext fun A ↦ ?_
    rw [subGen_apply, heisenbergLindblad_apply, ← Finset.sum_coe_sort s']
    have hterm (Z : s') :
        (if h : Z.1 ⊆ Λ then extendMap h (ℒ.L Z.1) A else 0) =
          heisenbergLindblad (localInclusion (hs' Z) (H_Z Z))
            (fun j ↦ localInclusion (hs' Z) (K_Z Z j)) A := by
      split_ifs with h'
      · rw [(hspec Z).2, extendMap_heisenbergLindblad h' (H_Z Z) (K_Z Z)]
      · exact absurd (hs' Z) h'
    simp_rw [hterm, heisenbergLindblad_apply, Finset.sum_add_distrib, ← Finset.smul_sum]
    congr 1
    · congr 1
      simp only [H, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
    · rw [Fintype.sum_equiv e.symm _ (fun p ↦ star (localInclusion (hs' p.1) (K_Z p.1 p.2)) * A *
        localInclusion (hs' p.1) (K_Z p.1 p.2) - (1 / 2 : ℂ) • (star (localInclusion (hs' p.1)
        (K_Z p.1 p.2)) * localInclusion (hs' p.1) (K_Z p.1 p.2) * A + A * (star (localInclusion
        (hs' p.1) (K_Z p.1 p.2)) * localInclusion (hs' p.1) (K_Z p.1 p.2)))) (fun _ ↦ rfl)]
      rw [Fintype.sum_sigma]

section Duality
open scoped Matrix Matrix.Norms.Frobenius

private lemma trace_heisenberg_gkls_duality {n ι : Type*} [Fintype n] [Fintype ι]
    (H : Matrix n n ℂ) (K : ι → Matrix n n ℂ) (A ρ : Matrix n n ℂ) :
    (((Complex.I • (H * A - A * H) +
        ∑ j : ι, ((K j)ᴴ * A * K j -
          (1 / 2 : ℂ) • ((K j)ᴴ * K j * A + A * ((K j)ᴴ * K j)))) * ρ).trace) =
      (A * Matrix.gklsGenerator H K ρ).trace := by
  rw [Matrix.gklsGenerator_apply, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add,
    Matrix.trace_add]
  congr 1
  · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub]
    have h1 : (H * A * ρ).trace = (A * (ρ * H)).trace := by
      rw [Matrix.mul_assoc H A ρ, Matrix.trace_mul_comm H (A * ρ), Matrix.mul_assoc A ρ H]
    have h2 : (A * H * ρ).trace = (A * (H * ρ)).trace := by rw [Matrix.mul_assoc A H ρ]
    rw [h1, h2, smul_eq_mul, smul_eq_mul]
    ring
  · rw [Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add]
    have h1 : ((K j)ᴴ * A * K j * ρ).trace = (A * (K j * ρ * (K j)ᴴ)).trace := by
      calc ((K j)ᴴ * A * K j * ρ).trace
          = ((K j)ᴴ * (A * K j * ρ)).trace := by simp [Matrix.mul_assoc]
        _ = ((A * K j * ρ) * (K j)ᴴ).trace := Matrix.trace_mul_comm _ _
        _ = (A * (K j * ρ * (K j)ᴴ)).trace := by simp [Matrix.mul_assoc]
    have h2 : ((K j)ᴴ * K j * A * ρ).trace = (A * (ρ * ((K j)ᴴ * K j))).trace := by
      calc ((K j)ᴴ * K j * A * ρ).trace
          = (((K j)ᴴ * K j) * (A * ρ)).trace := by simp [Matrix.mul_assoc]
        _ = ((A * ρ) * ((K j)ᴴ * K j)).trace := Matrix.trace_mul_comm _ _
        _ = (A * (ρ * ((K j)ᴴ * K j))).trace := by simp [Matrix.mul_assoc]
    have h3 : (A * ((K j)ᴴ * K j) * ρ).trace = (A * ((K j)ᴴ * K j * ρ)).trace := by
      simp [Matrix.mul_assoc]
    rw [h1, h2, h3, add_comm ((A * (ρ * ((K j)ᴴ * K j))).trace)]
    simp [Matrix.mul_assoc]

private lemma heisenbergLindblad_duality {Λ : Finset Γ} (H : LocalAlg S Λ)
    {ι : Type*} [Fintype ι] (K : ι → LocalAlg S Λ) (A : LocalAlg S Λ)
    (ρ : Matrix (Config S Λ) (Config S Λ) ℂ) :
    (CStarMatrix.ofMatrix.symm (heisenbergLindblad H K A) * ρ).trace =
      (CStarMatrix.ofMatrix.symm A *
        Matrix.gklsGenerator (CStarMatrix.ofMatrix.symm H)
          (fun j ↦ CStarMatrix.ofMatrix.symm (K j)) ρ).trace := by
  let e : LocalAlg S Λ ≃ₗ[ℂ] Matrix (Config S Λ) (Config S Λ) ℂ :=
    (CStarMatrix.ofMatrixₗ (R := ℂ)).symm
  change (e (heisenbergLindblad H K A) * ρ).trace = _
  rw [heisenbergLindblad_apply, map_add, map_smul, map_sub]
  have hcomm : e (H * A) - e (A * H) =
      CStarMatrix.ofMatrix.symm H * CStarMatrix.ofMatrix.symm A -
        CStarMatrix.ofMatrix.symm A * CStarMatrix.ofMatrix.symm H := rfl
  have hsum : e
        (∑ j : ι, (star (K j) * A * K j -
          (1 / 2 : ℂ) • (star (K j) * K j * A + A * (star (K j) * K j)))) =
      ∑ j : ι, (((CStarMatrix.ofMatrix.symm (K j))ᴴ * CStarMatrix.ofMatrix.symm A *
          CStarMatrix.ofMatrix.symm (K j)) -
        (1 / 2 : ℂ) • (((CStarMatrix.ofMatrix.symm (K j))ᴴ *
            CStarMatrix.ofMatrix.symm (K j) * CStarMatrix.ofMatrix.symm A) +
          (CStarMatrix.ofMatrix.symm A *
            ((CStarMatrix.ofMatrix.symm (K j))ᴴ * CStarMatrix.ofMatrix.symm (K j))))) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [map_sub, map_smul, map_add]
    rfl
  rw [hcomm, hsum]
  exact trace_heisenberg_gkls_duality _ _ _ ρ

omit [∀ x, DecidableEq (S x)] in
private lemma exp_duality_of_duality {Λ : Finset Γ}
    (L : CompletelyBoundedMap ℂ (LocalAlg S Λ) (LocalAlg S Λ))
    (ℒ : Module.End ℂ (Matrix (Config S Λ) (Config S Λ) ℂ))
    (hdual : ∀ (A : LocalAlg S Λ) (ρ : Matrix (Config S Λ) (Config S Λ) ℂ),
      (CStarMatrix.ofMatrix.symm (L A) * ρ).trace =
        (CStarMatrix.ofMatrix.symm A * ℒ ρ).trace)
    (t : ℝ) (A : LocalAlg S Λ) (ρ : Matrix (Config S Λ) (Config S Λ) ℂ) :
    (CStarMatrix.ofMatrix.symm (NormedSpace.exp ((t : ℂ) • L) A) * ρ).trace =
      (CStarMatrix.ofMatrix.symm A * Matrix.superopExp t ℒ ρ).trace := by
  classical
  have : FiniteDimensional ℂ (LocalAlg S Λ) := finiteDimensional_localAlg S Λ
  have : CompleteSpace (Matrix (Config S Λ) (Config S Λ) ℂ →L[ℂ]
      Matrix (Config S Λ) (Config S Λ) ℂ) := ContinuousLinearMap.instCompleteSpace
  let e : LocalAlg S Λ ≃ₗ[ℂ] Matrix (Config S Λ) (Config S Λ) ℂ :=
    (CStarMatrix.ofMatrixₗ (R := ℂ)).symm
  have hpow (k : ℕ) (A : LocalAlg S Λ) (ρ : Matrix (Config S Λ) (Config S Λ) ℂ) :
      (CStarMatrix.ofMatrix.symm ((((t : ℂ) • L) ^ k) A) * ρ).trace =
        (CStarMatrix.ofMatrix.symm A *
          (((t • LinearMap.toContinuousLinearMap ℒ) ^ k) ρ)).trace := by
    induction k generalizing A ρ with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ, CompletelyBoundedMap.mul_apply]
      change (e ((t : ℂ) • L ((((t : ℂ) • L) ^ k) A)) * ρ).trace =
        (CStarMatrix.ofMatrix.symm A *
          (((t • LinearMap.toContinuousLinearMap ℒ) ^ k)
            ((t • LinearMap.toContinuousLinearMap ℒ) ρ))).trace
      rw [map_smul, Matrix.smul_mul, Matrix.trace_smul]
      change (t : ℂ) • (CStarMatrix.ofMatrix.symm (L ((((t : ℂ) • L) ^ k) A)) * ρ).trace = _
      rw [hdual, ih A (ℒ ρ), smul_apply]
      change (t : ℂ) • (CStarMatrix.ofMatrix.symm A *
          (((t • LinearMap.toContinuousLinearMap ℒ) ^ k) (ℒ ρ))).trace =
        (CStarMatrix.ofMatrix.symm A *
          (((t • LinearMap.toContinuousLinearMap ℒ) ^ k) (t • ℒ ρ))).trace
      have hsc : t • ℒ ρ = (t : ℂ) • ℒ ρ := by
        ext a b
        simp [Complex.real_smul]
      rw [hsc, map_smul, Matrix.mul_smul, Matrix.trace_smul]
  let trL : LocalAlg S Λ →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X ↦ (e X * ρ).trace
        map_add' := fun X Y ↦ by rw [map_add, Matrix.add_mul, Matrix.trace_add]
        map_smul' := fun c X ↦ by rw [map_smul, Matrix.smul_mul, Matrix.trace_smul]; rfl }
  let trR : Matrix (Config S Λ) (Config S Λ) ℂ →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun Y ↦ (CStarMatrix.ofMatrix.symm A * Y).trace
        map_add' := fun Y₁ Y₂ ↦ by rw [Matrix.mul_add, Matrix.trace_add]
        map_smul' := fun c Y ↦ by rw [Matrix.mul_smul, Matrix.trace_smul]; rfl }
  let evR : (Matrix (Config S Λ) (Config S Λ) ℂ →L[ℂ] Matrix (Config S Λ) (Config S Λ) ℂ) →L[ℂ]
      Matrix (Config S Λ) (Config S Λ) ℂ :=
    ContinuousLinearMap.apply ℂ (Matrix (Config S Λ) (Config S Λ) ℂ) ρ
  have hsumL :=
    ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) • L)).mapL (evalCB A)).mapL trL
  have hsumR :=
    ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ)
      (t • LinearMap.toContinuousLinearMap ℒ)).mapL evR).mapL trR
  have hcongr : (fun k : ℕ ↦ trL (evalCB A ((k.factorial⁻¹ : ℂ) • ((t : ℂ) • L) ^ k))) =
      fun k : ℕ ↦
        trR (evR ((k.factorial⁻¹ : ℂ) • (t • LinearMap.toContinuousLinearMap ℒ) ^ k)) := by
    ext k
    simp only [evalCB_apply, ContinuousLinearMap.apply_apply, map_smul, trL, trR, evR,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    change (k.factorial⁻¹ : ℂ) • (CStarMatrix.ofMatrix.symm ((((t : ℂ) • L) ^ k) A) * ρ).trace =
      (k.factorial⁻¹ : ℂ) • (CStarMatrix.ofMatrix.symm A *
        (((t • LinearMap.toContinuousLinearMap ℒ) ^ k) ρ)).trace
    rw [hpow k A ρ]
  rw [hcongr] at hsumL
  exact hsumL.unique hsumR

lemma qdsSubSemigroup_isCompletelyPositive (ℒ : DissipativeInteraction S) (Λ : Finset Γ)
    (s : Finset (Finset Γ)) {t : ℝ} (ht : 0 ≤ t) :
    ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) (LocalAlg S Λ)),
      0 ≤ M → 0 ≤ M.map (qdsSubSemigroup ℒ Λ s t) := by
  classical
  obtain ⟨H, n, K, hH_sa, hsub⟩ := subGen_eq_heisenbergLindblad ℒ Λ s
  let H_M := CStarMatrix.ofMatrix.symm H
  let K_M : Fin n → Matrix (Config S Λ) (Config S Λ) ℂ := fun j ↦ CStarMatrix.ofMatrix.symm (K j)
  have hH_herm : H_M.IsHermitian := by
    rw [Matrix.IsHermitian, ← CStarMatrix.ofMatrix_symm_star, hH_sa.star_eq]
  have hqds : Matrix.IsQDSGenerator (Matrix.gklsGenerator H_M K_M) :=
    Matrix.isQDSGenerator_gklsGenerator hH_herm K_M
  obtain ⟨Kr, hKr⟩ :=
    (Matrix.isCompletelyPositive_iff_exists_kraus _).mp (hqds t ht).1
  let eL : Matrix (Config S Λ) (Config S Λ) ℂ ≃ₗ[ℂ] LocalAlg S Λ :=
    CStarMatrix.ofMatrixₗ (R := ℂ)
  let T_M : Module.End ℂ (Matrix (Config S Λ) (Config S Λ) ℂ) :=
    { toFun := fun A ↦ eL.symm (qdsSubSemigroup ℒ Λ s t (eL A))
      map_add' := fun A₁ A₂ ↦ by rw [map_add, map_add, map_add]
      map_smul' := fun c A ↦ by rw [map_smul, map_smul, map_smul]; rfl }
  have hT_kraus : ∀ A : Matrix (Config S Λ) (Config S Λ) ℂ,
      T_M A = ∑ p : Config S Λ × Config S Λ, (Kr p)ᴴ * A * ((Kr p)ᴴ)ᴴ := by
    intro A
    ext i j
    have hdual : (CStarMatrix.ofMatrix.symm (qdsSubSemigroup ℒ Λ s t (CStarMatrix.ofMatrix A)) *
          Matrix.single j i (1 : ℂ)).trace =
        (A * Matrix.superopExp t (Matrix.gklsGenerator H_M K_M) (Matrix.single j i 1)).trace := by
      have hd := exp_duality_of_duality (subGen ℒ Λ s) (Matrix.gklsGenerator H_M K_M)
        (fun X ρ ↦ by rw [hsub]; exact heisenbergLindblad_duality H K X ρ)
        t (CStarMatrix.ofMatrix A) (Matrix.single j i 1)
      rw [← qdsSubSemigroup_def] at hd
      simpa only [Equiv.symm_apply_apply] using hd
    have hlhs : (CStarMatrix.ofMatrix.symm (qdsSubSemigroup ℒ Λ s t (CStarMatrix.ofMatrix A)) *
          Matrix.single j i (1 : ℂ)).trace = T_M A i j := by
      change ((T_M A) * Matrix.single j i (1 : ℂ)).trace = T_M A i j
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk; simp [hk.symm]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro l _ hl
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        simp [Ne.symm hl]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hrhs : (A * Matrix.superopExp t (Matrix.gklsGenerator H_M K_M)
          (Matrix.single j i (1 : ℂ))).trace =
        (∑ p : Config S Λ × Config S Λ, (Kr p)ᴴ * A * ((Kr p)ᴴ)ᴴ) i j := by
      rw [hKr (Matrix.single j i 1), Matrix.mul_sum, Matrix.trace_sum]
      have hterm (p : Config S Λ × Config S Λ) :
          (A * (Kr p * Matrix.single j i (1 : ℂ) * (Kr p)ᴴ)).trace =
            ((Kr p)ᴴ * A * Kr p * Matrix.single j i (1 : ℂ)).trace := by
        calc (A * (Kr p * Matrix.single j i (1 : ℂ) * (Kr p)ᴴ)).trace
            = ((A * Kr p * Matrix.single j i (1 : ℂ)) * (Kr p)ᴴ).trace := by
              rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
          _ = ((Kr p)ᴴ * (A * Kr p * Matrix.single j i (1 : ℂ))).trace :=
              Matrix.trace_mul_comm _ _
          _ = ((Kr p)ᴴ * A * Kr p * Matrix.single j i (1 : ℂ)).trace := by
              rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
      simp_rw [hterm, ← Matrix.trace_sum, ← Finset.sum_mul, Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk; simp [hk.symm]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro l _ hl
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        simp [Ne.symm hl]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [← hlhs, ← hrhs, hdual]
  have hT_cp : Matrix.IsCompletelyPositive T_M :=
    Matrix.isCompletelyPositive_of_eq_sum_mul_conjTranspose (fun p ↦ (Kr p)ᴴ) hT_kraus
  intro k M hM
  have hmap : M.map (Matrix.toCStarMatrixEnd T_M) = M.map (qdsSubSemigroup ℒ Λ s t) := by
    refine CStarMatrix.ext fun i j ↦ ?_
    rw [CStarMatrix.map_apply, CStarMatrix.map_apply, Matrix.toCStarMatrixEnd_apply]
    change CStarMatrix.ofMatrix
        (eL.symm (qdsSubSemigroup ℒ Λ s t (eL (CStarMatrix.ofMatrix.symm (M i j))))) = _
    have h1 : eL (CStarMatrix.ofMatrix.symm (M i j)) = M i j :=
      CStarMatrix.ofMatrix.apply_symm_apply (M i j)
    rw [h1]
    exact CStarMatrix.ofMatrix.apply_symm_apply _
  rw [← hmap]
  exact hT_cp k M hM

end Duality

/-- Complete boundedness norm contraction `‖T_t‖_{cb} ≤ 1` (`(203)`, `(206)`) via Paulsen's
theorem for unital completely positive maps. -/
lemma norm_qdsSubSemigroup_le_one (ℒ : DissipativeInteraction S) (Λ : Finset Γ)
    (s : Finset (Finset Γ)) {t : ℝ} (ht : 0 ≤ t) :
    ‖qdsSubSemigroup ℒ Λ s t‖ ≤ 1 := by
  have hchoi : 0 ≤ CStarMatrix.choiMatrix (qdsSubSemigroup ℒ Λ s t).toLinearMap :=
    (CStarMatrix.forall_map_cstarMatrix_nonneg_iff_choiMatrix_nonneg _).mp
      (qdsSubSemigroup_isCompletelyPositive ℒ Λ s ht)
  let φ : LocalAlg S Λ →CP LocalAlg S Λ :=
    CompletelyPositiveMap.ofChoiNonneg (qdsSubSemigroup ℒ Λ s t).toLinearMap hchoi
  have h1 : φ 1 = 1 := by
    change qdsSubSemigroup ℒ Λ s t 1 = 1
    exact qdsSubSemigroup_one ℒ Λ s t
  have hcb : ‖φ.toCompletelyBoundedMap‖ ≤ 1 :=
    φ.norm_toCompletelyBoundedMap_le_one_of_map_one h1
  have heq : φ.toCompletelyBoundedMap = qdsSubSemigroup ℒ Λ s t :=
    CompletelyBoundedMap.ext fun _ ↦ rfl
  rwa [heq] at hcb

lemma norm_qdsSubSemigroup_apply_le (ℒ : DissipativeInteraction S) (Λ : Finset Γ)
    (s : Finset (Finset Γ)) {t : ℝ} (ht : 0 ≤ t) (A : LocalAlg S Λ) :
    ‖qdsSubSemigroup ℒ Λ s t A‖ ≤ ‖A‖ := by
  calc ‖qdsSubSemigroup ℒ Λ s t A‖
      ≤ ‖(qdsSubSemigroup ℒ Λ s t).toContinuousLinearMap‖ * ‖A‖ :=
        (qdsSubSemigroup ℒ Λ s t).toContinuousLinearMap.le_opNorm A
    _ ≤ ‖qdsSubSemigroup ℒ Λ s t‖ * ‖A‖ :=
        mul_le_mul_of_nonneg_right (CompletelyBoundedMap.norm_coe_le_norm _) (norm_nonneg A)
    _ ≤ 1 * ‖A‖ := mul_le_mul_of_nonneg_right (norm_qdsSubSemigroup_le_one ℒ Λ s ht) (norm_nonneg A)
    _ = ‖A‖ := one_mul ‖A‖

lemma norm_qdsSemigroup_apply_le (ℒ : DissipativeInteraction S) (Λ : Finset Γ)
    {t : ℝ} (ht : 0 ≤ t) (A : LocalAlg S Λ) :
    ‖qdsSemigroup ℒ Λ t A‖ ≤ ‖A‖ :=
  norm_qdsSubSemigroup_apply_le ℒ Λ Λ.powerset ht A

lemma norm_qdsApproxSemigroup_apply_le [MetricSpace Γ] (ℒ : DissipativeInteraction S)
    (Λ : Finset Γ) (R : ℝ) {t : ℝ} (ht : 0 ≤ t) (A : LocalAlg S Λ) :
    ‖qdsApproxSemigroup ℒ Λ R t A‖ ≤ ‖A‖ :=
  norm_qdsSubSemigroup_apply_le ℒ Λ _ ht A

lemma qdsSubSemigroup_localInclusion_of_subset (ℒ : DissipativeInteraction S)
    {Λ₀ Λ : Finset Γ} (hΛ₀ : Λ₀ ⊆ Λ) {s : Finset (Finset Γ)} (hs : ∀ Z ∈ s, Z ⊆ Λ₀)
    (t : ℝ) (M : LocalAlg S Λ₀) :
    qdsSubSemigroup ℒ Λ s t (localInclusion hΛ₀ M) =
      localInclusion hΛ₀ (qdsSubSemigroup ℒ Λ₀ s t M) := by
  have hpow (k : ℕ) :
      (((t : ℂ) • subGen ℒ Λ s) ^ k) (localInclusion hΛ₀ M) =
        localInclusion hΛ₀ ((((t : ℂ) • subGen ℒ Λ₀ s) ^ k) M) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ', CompletelyBoundedMap.mul_apply, CompletelyBoundedMap.mul_apply, ih]
      change ((t : ℂ) • subGen ℒ Λ s) (localInclusion hΛ₀ _) =
        localInclusion hΛ₀ (((t : ℂ) • subGen ℒ Λ₀ s) _)
      rw [CompletelyBoundedMap.smul_apply, CompletelyBoundedMap.smul_apply,
        subGen_localInclusion_of_subset ℒ hΛ₀ hs, map_smul]
  let inc : LocalAlg S Λ₀ →L[ℂ] LocalAlg S Λ :=
    (localInclusion hΛ₀).toNonUnitalStarAlgHom.toContinuousLinearMap
  have hsumL := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ)
    ((t : ℂ) • subGen ℒ Λ s)).mapL (evalCB (localInclusion hΛ₀ M))
  have hsumR := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ)
    ((t : ℂ) • subGen ℒ Λ₀ s)).mapL (evalCB M)).mapL inc
  have hcongr : (fun k : ℕ ↦ evalCB (localInclusion hΛ₀ M)
        ((k.factorial⁻¹ : ℂ) • ((t : ℂ) • subGen ℒ Λ s) ^ k)) =
      fun k : ℕ ↦ inc (evalCB M ((k.factorial⁻¹ : ℂ) • ((t : ℂ) • subGen ℒ Λ₀ s) ^ k)) := by
    ext k
    simp only [evalCB_apply, hpow k, map_smul, inc, NonUnitalStarAlgHom.toContinuousLinearMap_apply]
    rfl
  rw [hcongr] at hsumL
  exact hsumL.unique hsumR

lemma commute_extendMap_qdsSubSemigroup (ℒ : DissipativeInteraction S) {Λ Y : Finset Γ}
    (hY : Y ⊆ Λ) {s : Finset (Finset Γ)} (hs : ∀ Z ∈ s, Disjoint Z Y)
    (K : CompletelyBoundedMap ℂ (LocalAlg S Y) (LocalAlg S Y)) (t : ℝ) (A : LocalAlg S Λ) :
    extendMap hY K (qdsSubSemigroup ℒ Λ s t A) = qdsSubSemigroup ℒ Λ s t (extendMap hY K A) := by
  have hpow (k : ℕ) :
      extendMap hY K ((((t : ℂ) • subGen ℒ Λ s) ^ k) A) =
        (((t : ℂ) • subGen ℒ Λ s) ^ k) (extendMap hY K A) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', CompletelyBoundedMap.mul_apply, CompletelyBoundedMap.mul_apply, ← ih]
      change extendMap hY K (((t : ℂ) • subGen ℒ Λ s) _) = ((t : ℂ) • subGen ℒ Λ s) _
      rw [CompletelyBoundedMap.smul_apply, CompletelyBoundedMap.smul_apply, map_smul,
        commute_subGen_extendMap ℒ hY hs K]
  have hsumL := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ)
    ((t : ℂ) • subGen ℒ Λ s)).mapL (evalCB A)).mapL (extendMap hY K).toContinuousLinearMap
  have hsumR := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ)
    ((t : ℂ) • subGen ℒ Λ s)).mapL (evalCB (extendMap hY K A))
  have hcongr : (fun k : ℕ ↦ (extendMap hY K).toContinuousLinearMap
        (evalCB A ((k.factorial⁻¹ : ℂ) • ((t : ℂ) • subGen ℒ Λ s) ^ k))) =
      fun k : ℕ ↦ evalCB (extendMap hY K A)
        ((k.factorial⁻¹ : ℂ) • ((t : ℂ) • subGen ℒ Λ s) ^ k) := by
    ext k
    simp only [evalCB_apply, CompletelyBoundedMap.coe_toContinuousLinearMap, map_smul, hpow k]
  rw [hcongr] at hsumL
  exact hsumL.unique hsumR

lemma hasDerivAt_qdsSubSemigroup (ℒ : DissipativeInteraction S) (Λ : Finset Γ)
    (s : Finset (Finset Γ)) (t : ℝ) (A : LocalAlg S Λ) :
    HasDerivAt (fun u : ℝ ↦ qdsSubSemigroup ℒ Λ s u A)
      (qdsSubSemigroup ℒ Λ s t (subGen ℒ Λ s A)) t := by
  let L := subGen ℒ Λ s
  have hd : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((u : ℂ) • L))
      (NormedSpace.exp ((t : ℂ) • L) * L) t := by
    have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) L t
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_) |>.congr_deriv ?_
    · congr 1
    · congr 1
  exact ((evalCB A).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hd

lemma hasDerivAt_qdsSubSemigroup_left (ℒ : DissipativeInteraction S) (Λ : Finset Γ)
    (s : Finset (Finset Γ)) (t : ℝ) (A : LocalAlg S Λ) :
    HasDerivAt (fun u : ℝ ↦ qdsSubSemigroup ℒ Λ s u A)
      (subGen ℒ Λ s (qdsSubSemigroup ℒ Λ s t A)) t := by
  let L := subGen ℒ Λ s
  have hd : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((u : ℂ) • L))
      (L * NormedSpace.exp ((t : ℂ) • L)) t := by
    have h1 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) L t
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_) |>.congr_deriv ?_
    · congr 1
    · congr 1
  exact ((evalCB A).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hd

lemma continuous_qdsSubSemigroup (ℒ : DissipativeInteraction S) (Λ : Finset Γ)
    (s : Finset (Finset Γ)) :
    Continuous fun u : ℝ ↦ qdsSubSemigroup ℒ Λ s u := by
  have hc : Continuous fun u : ℝ ↦ NormedSpace.exp (u • subGen ℒ Λ s) :=
    (differentiable_exp_smul_const (𝕂 := ℝ) (subGen ℒ Λ s)).continuous
  refine hc.congr fun u ↦ ?_
  rw [qdsSubSemigroup_def]
  congr 1

lemma eq_qdsSubSemigroup_add_integral_of_hasDerivAt (ℒ : DissipativeInteraction S) (Λ : Finset Γ)
    (s : Finset (Finset Γ)) {f g : ℝ → LocalAlg S Λ}
    (hf : ∀ u : ℝ, HasDerivAt f (subGen ℒ Λ s (f u) + g u) u) (hg : Continuous g) (t : ℝ) :
    f t = qdsSubSemigroup ℒ Λ s t (f 0) +
      ∫ u in (0 : ℝ)..t, qdsSubSemigroup ℒ Λ s (t - u) (g u) := by
  let L := subGen ℒ Λ s
  let Φ : ℝ → CompletelyBoundedMap ℂ (LocalAlg S Λ) (LocalAlg S Λ) :=
    fun u ↦ qdsSubSemigroup ℒ Λ s (t - u)
  have hΦ_deriv : ∀ u : ℝ, HasDerivAt Φ (-(Φ u * L)) u := fun u ↦ by
    have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) L (t - u)).scomp u
      ((hasDerivAt_const u t).sub (hasDerivAt_id u))
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦ ?_) |>.congr_deriv ?_
    · simp only [Φ, qdsSubSemigroup_def]
      congr 1
    · change (0 - 1 : ℝ) • (NormedSpace.exp ((t - u : ℝ) • L) * L) = -(Φ u * L)
      rw [zero_sub, neg_one_smul]
      simp only [Φ, qdsSubSemigroup_def]
      congr 2
  let evalB : CompletelyBoundedMap ℂ (LocalAlg S Λ) (LocalAlg S Λ) × LocalAlg S Λ →
      LocalAlg S Λ := fun p ↦ p.1 p.2
  have hb : IsBoundedBilinearMap ℂ evalB :=
    { add_left := fun _ _ _ ↦ rfl
      smul_left := fun _ _ _ ↦ rfl
      add_right := fun x _ _ ↦ map_add x _ _
      smul_right := fun c x y ↦ map_smul x c y
      bound := ⟨1, one_pos, fun x y ↦ by
        rw [one_mul]
        exact (x.toContinuousLinearMap.le_opNorm y).trans
          (mul_le_mul_of_nonneg_right (CompletelyBoundedMap.norm_coe_le_norm x) (norm_nonneg y))⟩ }
  have hψ_deriv : ∀ u ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun u ↦ qdsSubSemigroup ℒ Λ s (t - u) (f u))
        (qdsSubSemigroup ℒ Λ s (t - u) (g u)) u := fun u _ ↦ by
    have hpair := (hΦ_deriv u).hasFDerivAt.prodMk (hf u).hasFDerivAt
    have hc := (((hb.hasFDerivAt (Φ u, f u)).restrictScalars ℝ).comp u hpair).hasDerivAt
    refine hc.congr_deriv ?_
    change (hb.deriv (Φ u, f u))
        (((ContinuousLinearMap.toSpanSingleton ℝ (-(Φ u * L))).prod
          (ContinuousLinearMap.toSpanSingleton ℝ (subGen ℒ Λ s (f u) + g u))) 1) =
      Φ u (g u)
    rw [ContinuousLinearMap.prod_apply, ContinuousLinearMap.toSpanSingleton_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul, one_smul, hb.deriv_apply]
    change Φ u (L (f u) + g u) + (-(Φ u * L)) (f u) = Φ u (g u)
    rw [map_add, CompletelyBoundedMap.neg_apply, CompletelyBoundedMap.mul_apply]
    abel
  have hcont : Continuous fun u : ℝ ↦ qdsSubSemigroup ℒ Λ s (t - u) (g u) :=
    hb.continuous.comp
      (((continuous_qdsSubSemigroup ℒ Λ s).comp (continuous_const.sub continuous_id)).prodMk hg)
  have hint :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hψ_deriv (hcont.intervalIntegrable 0 t)
  simp only [sub_self, qdsSubSemigroup_zero, CompletelyBoundedMap.one_apply, sub_zero] at hint
  rw [hint]
  abel

/-- Duhamel difference identity (`(533)` / `(783)`):
`T_t^{s₁}(A) - T_t^{s₂}(A) = ∫_0^t T_{t - u}^{s₁}((L^{s₁} - L^{s₂})(T_u^{s₂}(A))) du`. -/
lemma qdsSubSemigroup_sub_eq_integral (ℒ : DissipativeInteraction S) (Λ : Finset Γ)
    (s₁ s₂ : Finset (Finset Γ)) (t : ℝ) (A : LocalAlg S Λ) :
    qdsSubSemigroup ℒ Λ s₁ t A - qdsSubSemigroup ℒ Λ s₂ t A =
      ∫ u in (0 : ℝ)..t,
        qdsSubSemigroup ℒ Λ s₁ (t - u)
          ((subGen ℒ Λ s₁ - subGen ℒ Λ s₂) (qdsSubSemigroup ℒ Λ s₂ u A)) := by
  let f : ℝ → LocalAlg S Λ := fun u ↦ qdsSubSemigroup ℒ Λ s₂ u A
  let g : ℝ → LocalAlg S Λ := fun u ↦ (subGen ℒ Λ s₁ - subGen ℒ Λ s₂) (f u)
  have hf : ∀ u : ℝ, HasDerivAt f (subGen ℒ Λ s₁ (f u) - g u) u := fun u ↦ by
    have hd := hasDerivAt_qdsSubSemigroup_left ℒ Λ s₂ u A
    refine hd.congr_deriv ?_
    simp [f, g, CompletelyBoundedMap.sub_apply]
  have hg : Continuous fun u : ℝ ↦ -g u := by
    have hf_cont : Continuous f :=
      ((evalCB A).continuous.comp (continuous_qdsSubSemigroup ℒ Λ s₂))
    exact (((subGen ℒ Λ s₁ - subGen ℒ Λ s₂).toContinuousLinearMap.continuous).comp hf_cont).neg
  have heq := eq_qdsSubSemigroup_add_integral_of_hasDerivAt ℒ Λ s₁
    (fun u ↦ by simpa [sub_eq_add_neg] using hf u) hg t
  have hf0 : f 0 = A := by simp [f]
  rw [hf0] at heq
  have hint :
      (∫ u in (0 : ℝ)..t, qdsSubSemigroup ℒ Λ s₁ (t - u) (-g u)) =
        -(∫ u in (0 : ℝ)..t, qdsSubSemigroup ℒ Λ s₁ (t - u) (g u)) := by
    simp_rw [map_neg, intervalIntegral.integral_neg]
  rw [hint] at heq
  calc qdsSubSemigroup ℒ Λ s₁ t A - qdsSubSemigroup ℒ Λ s₂ t A
      = qdsSubSemigroup ℒ Λ s₁ t A - f t := rfl
    _ = ∫ u in (0 : ℝ)..t, qdsSubSemigroup ℒ Λ s₁ (t - u) (g u) := by
        rw [heq]
        abel

end Semigroups

/-! ### 4. Doubly anchored `F`-norm, uniform norm, and finite-range saturation -/

section InteractionNorms

variable {Γ : Type*} [MetricSpace Γ] [DecidableEq Γ] {S : Γ → Type*}
  [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]

/-- Explicit summability and bounding witness for the doubly anchored `F`-norm `(248)-(249)`
of a dissipative interaction `ℒ`. -/
structure HasFiniteFNorm (ℒ : DissipativeInteraction S) (F : ℝ → ℝ) : Prop where
  summable_pair : ∀ x y : Γ,
    Summable fun Z : Finset Γ ↦ if x ∈ Z ∧ y ∈ Z then ‖ℒ.L Z‖ else 0
  bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x y : Γ,
    (∑' Z : Finset Γ, if x ∈ Z ∧ y ∈ Z then ‖ℒ.L Z‖ else 0) ≤ M * F (dist x y)

/-- The doubly anchored interaction norm `‖ℒ‖_F` defined in `(248)-(249)`. -/
def fNormInteraction (ℒ : DissipativeInteraction S) (F : ℝ → ℝ) : ℝ :=
  sInf { M : ℝ | 0 ≤ M ∧ ∀ x y : Γ,
    (∑' Z : Finset Γ, if x ∈ Z ∧ y ∈ Z then ‖ℒ.L Z‖ else 0) ≤ M * F (dist x y) }

lemma fNormInteraction_def (ℒ : DissipativeInteraction S) (F : ℝ → ℝ) :
    fNormInteraction ℒ F = sInf { M : ℝ | 0 ≤ M ∧ ∀ x y : Γ,
      (∑' Z : Finset Γ, if x ∈ Z ∧ y ∈ Z then ‖ℒ.L Z‖ else 0) ≤ M * F (dist x y) } := (rfl)

lemma fNormInteraction_nonneg (ℒ : DissipativeInteraction S) (F : ℝ → ℝ) :
    0 ≤ fNormInteraction ℒ F := by
  by_cases hne : ({ M : ℝ | 0 ≤ M ∧ ∀ x y : Γ,
      (∑' Z : Finset Γ, if x ∈ Z ∧ y ∈ Z then ‖ℒ.L Z‖ else 0) ≤ M * F (dist x y) }).Nonempty
  · exact le_csInf hne fun M hM ↦ hM.1
  · rw [fNormInteraction_def, Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

lemma tsum_pair_le_fNormInteraction [Countable Γ] {ℒ : DissipativeInteraction S} {F : ℝ → ℝ}
    (hF : IsFFunction (Γ := Γ) F) (hfin : HasFiniteFNorm ℒ F) (x y : Γ) :
    (∑' Z : Finset Γ, if x ∈ Z ∧ y ∈ Z then ‖ℒ.L Z‖ else 0) ≤
      fNormInteraction ℒ F * F (dist x y) := by
  have hFxy : 0 < F (dist x y) := hF.pos dist_nonneg
  have hne : ({ M : ℝ | 0 ≤ M ∧ ∀ x' y' : Γ,
      (∑' Z : Finset Γ, if x' ∈ Z ∧ y' ∈ Z then ‖ℒ.L Z‖ else 0) ≤
        M * F (dist x' y') }).Nonempty :=
    ⟨hfin.bdd.choose, hfin.bdd.choose_spec⟩
  rw [← div_le_iff₀ hFxy]
  refine le_csInf hne fun M hM ↦ ?_
  exact (div_le_iff₀ hFxy).mpr (hM.2 x y)

lemma sum_pair_le_fNormInteraction [Countable Γ] {ℒ : DissipativeInteraction S} {F : ℝ → ℝ}
    (hF : IsFFunction (Γ := Γ) F) (hfin : HasFiniteFNorm ℒ F)
    (x y : Γ) (s : Finset (Finset Γ)) (hs : ∀ Z ∈ s, x ∈ Z ∧ y ∈ Z) :
    ∑ Z ∈ s, ‖ℒ.L Z‖ ≤ fNormInteraction ℒ F * F (dist x y) := by
  have hsub : ∑ Z ∈ s, ‖ℒ.L Z‖ = ∑ Z ∈ s, (if x ∈ Z ∧ y ∈ Z then ‖ℒ.L Z‖ else 0) :=
    Finset.sum_congr rfl fun Z hZ ↦ by simp [hs Z hZ]
  rw [hsub]
  calc ∑ Z ∈ s, (if x ∈ Z ∧ y ∈ Z then ‖ℒ.L Z‖ else 0)
      ≤ ∑' Z : Finset Γ, (if x ∈ Z ∧ y ∈ Z then ‖ℒ.L Z‖ else 0) :=
        (hfin.summable_pair x y).sum_le_tsum s (fun Z _ ↦ by split_ifs <;> positivity)
    _ ≤ fNormInteraction ℒ F * F (dist x y) := tsum_pair_le_fNormInteraction hF hfin x y

lemma fNormInteraction_le_of_admissible {ℒ : DissipativeInteraction S} {F : ℝ → ℝ}
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x y : Γ,
      (∑' Z : Finset Γ, if x ∈ Z ∧ y ∈ Z then ‖ℒ.L Z‖ else 0) ≤ M * F (dist x y)) :
    fNormInteraction ℒ F ≤ M :=
  csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hM0, hM⟩

/-- Uniform boundedness `(438)`: `sup_{Z ∈ P_0(Γ)} ‖L_Z‖_{cb} < ∞`. -/
def IsUniformlyBounded (ℒ : DissipativeInteraction S) : Prop :=
  BddAbove (Set.range fun Z : Finset Γ ↦ ‖ℒ.L Z‖)

omit [MetricSpace Γ] in
lemma isUniformlyBounded_def (ℒ : DissipativeInteraction S) :
    IsUniformlyBounded ℒ = BddAbove (Set.range fun Z : Finset Γ ↦ ‖ℒ.L Z‖) := (rfl)

omit [MetricSpace Γ] in
@[simp]
lemma isUniformlyBounded_iff (ℒ : DissipativeInteraction S) :
    IsUniformlyBounded ℒ ↔ BddAbove (Set.range fun Z : Finset Γ ↦ ‖ℒ.L Z‖) := Iff.rfl

/-- Uniform norm `‖ℒ‖_∞ = sup_{Z ∈ P_0(Γ)} ‖L_Z‖_{cb}` from `(438)`. -/
def infNormInteraction (ℒ : DissipativeInteraction S) : ℝ :=
  ⨆ Z : Finset Γ, ‖ℒ.L Z‖

omit [MetricSpace Γ] in
lemma infNormInteraction_def (ℒ : DissipativeInteraction S) :
    infNormInteraction ℒ = ⨆ Z : Finset Γ, ‖ℒ.L Z‖ := (rfl)

omit [MetricSpace Γ] in
lemma infNormInteraction_nonneg (ℒ : DissipativeInteraction S) : 0 ≤ infNormInteraction ℒ :=
  Real.iSup_nonneg fun _ ↦ norm_nonneg _

omit [MetricSpace Γ] in
lemma norm_L_le_infNormInteraction {ℒ : DissipativeInteraction S} (hbdd : IsUniformlyBounded ℒ)
    (Z : Finset Γ) :
    ‖ℒ.L Z‖ ≤ infNormInteraction ℒ :=
  le_ciSup hbdd Z

/-- Finite-range condition `(431)` with range `R₀`: `L_Z = 0` whenever `setDiam Z > R₀`. -/
def IsFiniteRange (ℒ : DissipativeInteraction S) (R₀ : ℝ) : Prop :=
  ∀ Z : Finset Γ, R₀ < setDiam Z → ℒ.L Z = 0

lemma isFiniteRange_def (ℒ : DissipativeInteraction S) (R₀ : ℝ) :
    IsFiniteRange ℒ R₀ = (∀ Z : Finset Γ, R₀ < setDiam Z → ℒ.L Z = 0) := (rfl)

@[simp]
lemma isFiniteRange_iff (ℒ : DissipativeInteraction S) (R₀ : ℝ) :
    IsFiniteRange ℒ R₀ ↔ ∀ Z : Finset Γ, R₀ < setDiam Z → ℒ.L Z = 0 := Iff.rfl

lemma finRangeGen_eq_finVolGen_of_isFiniteRange {ℒ : DissipativeInteraction S} {R₀ R : ℝ}
    (hfr : IsFiniteRange ℒ R₀) (hR : R₀ ≤ R) (Λ : Finset Γ) :
    finRangeGen ℒ Λ R = finVolGen ℒ Λ := by
  rw [finRangeGen_def, finVolGen_def, subGen_def, subGen_def]
  rw [← Finset.sum_filter_add_sum_filter_not Λ.powerset (fun Z ↦ setDiam Z ≤ R)]
  have hzero : (∑ Z ∈ Λ.powerset.filter (fun Z ↦ ¬ setDiam Z ≤ R),
      if h : Z ⊆ Λ then extendMap h (ℒ.L Z) else 0) = 0 := by
    refine Finset.sum_eq_zero fun Z hZ ↦ ?_
    have hgt : R < setDiam Z := lt_of_not_ge (Finset.mem_filter.mp hZ).2
    have hL : ℒ.L Z = 0 := hfr Z (lt_of_le_of_lt hR hgt)
    split_ifs <;> simp [hL]
  rw [hzero, add_zero]

lemma qdsApproxSemigroup_eq_qdsSemigroup_of_isFiniteRange {ℒ : DissipativeInteraction S}
    {R₀ R : ℝ} (hfr : IsFiniteRange ℒ R₀) (hR : R₀ ≤ R) (Λ : Finset Γ) (t : ℝ) :
    qdsApproxSemigroup ℒ Λ R t = qdsSemigroup ℒ Λ t := by
  rw [qdsApproxSemigroup_def, qdsSemigroup_def, qdsSubSemigroup_def, qdsSubSemigroup_def]
  change NormedSpace.exp ((t : ℂ) • finRangeGen ℒ Λ R) =
    NormedSpace.exp ((t : ℂ) • finVolGen ℒ Λ)
  rw [finRangeGen_eq_finVolGen_of_isFiniteRange hfr hR Λ]

end InteractionNorms

end Papers.arxiv_2404_17577
