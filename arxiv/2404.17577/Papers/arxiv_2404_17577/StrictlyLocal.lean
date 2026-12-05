module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2404_17577.FiniteRangeLRB
public import Papers.arxiv_2404_17577.LocalAlgebra
public import Papers.arxiv_2404_17577.Setup
public import Papers.arxiv_2404_17577.SpinSystem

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
# Strictly Local Approximations (`arxiv-2404.17577`)

Section 2.4 strictly local approximation estimates for general finite `F`-norm interactions:
- Surface sets `surfaceSets` (`S_X^Λ`) and restricted interaction `restrictInteraction` with
  disjoint-support semigroup factorization.
- `lem_NOS_general` and `lem_NOS` (`lem:NOS`, `(742)`): combinatorial surface-set sum estimate.
- `thm_gen_sl_app` (`thm:gen_sl_app`, `(776)`): strictly local approximation of `T_t^Λ(A)` by
  `T_t^{X(r)}(A)`.
- `thm_gen_sl_app_decoupled`: decoupled strictly local approximation of `T_t^Λ(AB)` by
  `T_t^{X(r)}(A) T_t^{Y(r)}(B)` when `X(r)` and `Y(r)` are disjoint.

## Source correspondence

Cites `RoonSims_26.04.2024.tex` (`arXiv:2404.17577`):
- `(736)`: `surfaceSets`.
- `\label{lem:NOS}`, `(742)`: `lem_NOS`.
- `\label{thm:gen_sl_app}`, `(776)`: `thm_gen_sl_app`.

## Formalization Notes

None in `lem:NOS` or `thm:gen_sl_app`.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder MatrixOrder
open Filter MeasureTheory
open scoped Topology

namespace Papers.arxiv_2404_17577

/-! ### 1. Surface sets, restricted interactions, and disjoint factorization -/

section SurfaceAndRestriction

variable {Γ : Type*} [DecidableEq Γ] {S : Γ → Type*}
  [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]

/-- The family of `X`-surface sets in `Λ`: subsets `Z ⊆ Λ` intersecting both `X` and `Λ \ X`
(`(736)`). -/
def surfaceSets (Λ X : Finset Γ) : Finset (Finset Γ) :=
  Λ.powerset.filter fun Z ↦ (Z ∩ X).Nonempty ∧ (Z ∩ (Λ \ X)).Nonempty

lemma surfaceSets_def (Λ X : Finset Γ) :
    surfaceSets Λ X =
      Λ.powerset.filter fun Z ↦ (Z ∩ X).Nonempty ∧ (Z ∩ (Λ \ X)).Nonempty := (rfl)

@[simp]
lemma mem_surfaceSets {Λ X Z : Finset Γ} :
    Z ∈ surfaceSets Λ X ↔ Z ⊆ Λ ∧ (Z ∩ X).Nonempty ∧ (Z ∩ (Λ \ X)).Nonempty := by
  simp [surfaceSets_def]

lemma qdsSubSemigroup_powerset_localInclusion (ℒ : DissipativeInteraction S)
    {Y Λ : Finset Γ} (hsub : Y ⊆ Λ) (t : ℝ) (B : LocalAlg S Y) :
    qdsSubSemigroup ℒ Λ Y.powerset t (localInclusion hsub B) =
      localInclusion hsub (qdsSemigroup ℒ Y t B) := by
  rw [qdsSemigroup_def]
  exact qdsSubSemigroup_localInclusion_of_subset ℒ hsub
    (fun Z hZ ↦ Finset.mem_powerset.mp hZ) t B

lemma qdsSubSemigroup_powerset_filter_localInclusion [MetricSpace Γ]
    (ℒ : DissipativeInteraction S) {Y Λ : Finset Γ} (hsub : Y ⊆ Λ) (R t : ℝ)
    (B : LocalAlg S Y) :
    qdsSubSemigroup ℒ Λ (Y.powerset.filter fun Z ↦ setDiam Z ≤ R) t (localInclusion hsub B) =
      localInclusion hsub (qdsApproxSemigroup ℒ Y R t B) := by
  rw [qdsApproxSemigroup_def]
  exact qdsSubSemigroup_localInclusion_of_subset ℒ hsub
    (fun Z hZ ↦ Finset.mem_powerset.mp (Finset.mem_filter.mp hZ).1) t B

/-- Restriction of a dissipative interaction `ℒ` to supports satisfying a decidable predicate `P`,
setting `L_Z = 0` whenever `¬ P Z`. -/
def restrictInteraction (ℒ : DissipativeInteraction S) (P : Finset Γ → Prop)
    [DecidablePred P] : DissipativeInteraction S where
  L Z := if P Z then ℒ.L Z else 0
  isLindblad Z := by
    by_cases hP : P Z
    · simpa [hP] using ℒ.isLindblad Z
    · refine ⟨0, 0, fun i ↦ Fin.elim0 i, IsSelfAdjoint.zero _, ?_⟩
      simp only [hP, ↓reduceIte]
      refine CompletelyBoundedMap.ext fun A ↦ ?_
      simp [heisenbergLindblad_apply]

@[simp]
lemma restrictInteraction_L (ℒ : DissipativeInteraction S) (P : Finset Γ → Prop)
    [DecidablePred P] (Z : Finset Γ) :
    (restrictInteraction ℒ P).L Z = if P Z then ℒ.L Z else 0 := (rfl)

lemma HasFiniteFNorm.restrict [MetricSpace Γ] {ℒ : DissipativeInteraction S} {F : ℝ → ℝ}
    (hfin : HasFiniteFNorm ℒ F) (P : Finset Γ → Prop) [DecidablePred P] :
    HasFiniteFNorm (restrictInteraction ℒ P) F where
  summable_pair x y := by
    refine Summable.of_nonneg_of_le (fun Z ↦ by split_ifs <;> positivity) (fun Z ↦ ?_)
      (hfin.summable_pair x y)
    by_cases hxy : x ∈ Z ∧ y ∈ Z
    · simp only [hxy, restrictInteraction_L]
      split_ifs <;> simp [norm_nonneg]
    · simp [hxy]
  bdd := by
    obtain ⟨M, hM0, hM⟩ := hfin.bdd
    refine ⟨M, hM0, fun x y ↦ ?_⟩
    have hle : (∑' Z : Finset Γ, if x ∈ Z ∧ y ∈ Z then ‖(restrictInteraction ℒ P).L Z‖ else 0) ≤
        ∑' Z : Finset Γ, if x ∈ Z ∧ y ∈ Z then ‖ℒ.L Z‖ else 0 := by
      refine Summable.tsum_le_tsum (fun Z ↦ ?_)
        ((Summable.of_nonneg_of_le (fun Z ↦ by split_ifs <;> positivity) (fun Z ↦ by
          by_cases hxy : x ∈ Z ∧ y ∈ Z
          · simp only [hxy, restrictInteraction_L]
            split_ifs <;> simp [norm_nonneg]
          · simp [hxy]) (hfin.summable_pair x y)))
        (hfin.summable_pair x y)
      by_cases hxy : x ∈ Z ∧ y ∈ Z
      · simp only [hxy, restrictInteraction_L]
        split_ifs <;> simp [norm_nonneg]
      · simp [hxy]
    exact hle.trans (hM x y)

lemma fNormInteraction_restrict_le [MetricSpace Γ] {ℒ : DissipativeInteraction S} {F : ℝ → ℝ}
    (hfin : HasFiniteFNorm ℒ F) (P : Finset Γ → Prop) [DecidablePred P] :
    fNormInteraction (restrictInteraction ℒ P) F ≤ fNormInteraction ℒ F := by
  have hne : ({ M : ℝ | 0 ≤ M ∧ ∀ x y : Γ,
      (∑' Z : Finset Γ, if x ∈ Z ∧ y ∈ Z then ‖ℒ.L Z‖ else 0) ≤ M * F (dist x y) }).Nonempty :=
    ⟨hfin.bdd.choose, hfin.bdd.choose_spec⟩
  rw [fNormInteraction_def, fNormInteraction_def]
  refine csInf_le_csInf ⟨0, fun _ h ↦ h.1⟩ hne fun M hM ↦ ⟨hM.1, fun x y ↦ ?_⟩
  have hle : (∑' Z : Finset Γ, if x ∈ Z ∧ y ∈ Z then ‖(restrictInteraction ℒ P).L Z‖ else 0) ≤
      ∑' Z : Finset Γ, if x ∈ Z ∧ y ∈ Z then ‖ℒ.L Z‖ else 0 := by
    refine Summable.tsum_le_tsum (fun Z ↦ ?_) ((hfin.restrict P).summable_pair x y)
      (hfin.summable_pair x y)
    by_cases hxy : x ∈ Z ∧ y ∈ Z
    · simp only [hxy, restrictInteraction_L]
      split_ifs <;> simp [norm_nonneg]
    · simp [hxy]
  exact hle.trans (hM.2 x y)

lemma finVolGen_restrictInteraction_eq_subGen (ℒ : DissipativeInteraction S) (Λ : Finset Γ)
    (P : Finset Γ → Prop) [DecidablePred P] :
    finVolGen (restrictInteraction ℒ P) Λ = subGen ℒ Λ (Λ.powerset.filter P) := by
  rw [finVolGen_def, subGen_def, subGen_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun Z hZ ↦ ?_
  have hZsub : Z ⊆ Λ := Finset.mem_powerset.mp hZ
  by_cases hP : P Z
  · simp [hZsub, hP]
  · simp [hZsub, hP, extendMap_zero]

lemma qdsSemigroup_restrictInteraction_eq_qdsSubSemigroup (ℒ : DissipativeInteraction S)
    (Λ : Finset Γ) (P : Finset Γ → Prop) [DecidablePred P] (t : ℝ) :
    qdsSemigroup (restrictInteraction ℒ P) Λ t =
      qdsSubSemigroup ℒ Λ (Λ.powerset.filter P) t := by
  rw [qdsSemigroup_def, qdsSubSemigroup_def, qdsSubSemigroup_def, ← finVolGen_def,
    finVolGen_restrictInteraction_eq_subGen]

private lemma subGen_mul_localInclusion_of_disjoint (ℒ : DissipativeInteraction S)
    {Y Λ : Finset Γ} (hY : Y ⊆ Λ) {s : Finset (Finset Γ)} (hs : ∀ Z ∈ s, Disjoint Z Y)
    (C : LocalAlg S Λ) (B : LocalAlg S Y) :
    subGen ℒ Λ s (C * localInclusion hY B) = subGen ℒ Λ s C * localInclusion hY B := by
  rw [subGen_apply, subGen_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun Z hZ ↦ ?_
  split_ifs with hZΛ
  · exact extendMap_mul_localInclusion_of_disjoint hY hZΛ (hs Z hZ).symm (ℒ.L Z) C B
  · simp

private lemma subGen_localInclusion_mul_of_disjoint (ℒ : DissipativeInteraction S)
    {Y Λ : Finset Γ} (hY : Y ⊆ Λ) {s : Finset (Finset Γ)} (hs : ∀ Z ∈ s, Disjoint Z Y)
    (B : LocalAlg S Y) (C : LocalAlg S Λ) :
    subGen ℒ Λ s (localInclusion hY B * C) = localInclusion hY B * subGen ℒ Λ s C := by
  rw [subGen_apply, subGen_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Z hZ ↦ ?_
  split_ifs with hZΛ
  · exact extendMap_localInclusion_mul_of_disjoint hY hZΛ (hs Z hZ).symm (ℒ.L Z) B C
  · simp

omit [∀ x, DecidableEq (S x)] in
private def evalCBLocal {Λ : Finset Γ} (M : LocalAlg S Λ) :
    CompletelyBoundedMap ℂ (LocalAlg S Λ) (LocalAlg S Λ) →L[ℂ] LocalAlg S Λ :=
  LinearMap.mkContinuous
    { toFun := fun Φ ↦ Φ M
      map_add' := fun Φ Ψ ↦ CompletelyBoundedMap.add_apply Φ Ψ M
      map_smul' := fun c Φ ↦ CompletelyBoundedMap.smul_apply c Φ M }
    ‖M‖
    (fun Φ ↦ by
      change ‖Φ.toContinuousLinearMap M‖ ≤ ‖M‖ * ‖Φ‖
      calc ‖Φ.toContinuousLinearMap M‖
          ≤ ‖Φ.toContinuousLinearMap‖ * ‖M‖ := Φ.toContinuousLinearMap.le_opNorm M
        _ ≤ ‖Φ‖ * ‖M‖ :=
          mul_le_mul_of_nonneg_right (CompletelyBoundedMap.norm_coe_le_norm Φ) (norm_nonneg M)
        _ = ‖M‖ * ‖Φ‖ := mul_comm _ _)

lemma qdsSubSemigroup_mul_localInclusion_of_disjoint (ℒ : DissipativeInteraction S)
    {Y Λ : Finset Γ} (hY : Y ⊆ Λ) {s : Finset (Finset Γ)} (hs : ∀ Z ∈ s, Disjoint Z Y)
    (t : ℝ) (C : LocalAlg S Λ) (B : LocalAlg S Y) :
    qdsSubSemigroup ℒ Λ s t (C * localInclusion hY B) =
      qdsSubSemigroup ℒ Λ s t C * localInclusion hY B := by
  have hpow (k : ℕ) :
      (((t : ℂ) • subGen ℒ Λ s) ^ k) (C * localInclusion hY B) =
        ((((t : ℂ) • subGen ℒ Λ s) ^ k) C) * localInclusion hY B := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', CompletelyBoundedMap.mul_apply, CompletelyBoundedMap.mul_apply, ih]
      change ((t : ℂ) • subGen ℒ Λ s) (_ * localInclusion hY B) =
        (((t : ℂ) • subGen ℒ Λ s) _) * localInclusion hY B
      rw [CompletelyBoundedMap.smul_apply, CompletelyBoundedMap.smul_apply,
        subGen_mul_localInclusion_of_disjoint ℒ hY hs, smul_mul_assoc]
  let mulR : LocalAlg S Λ →L[ℂ] LocalAlg S Λ :=
    LinearMap.mkContinuous
      { toFun := fun M ↦ M * localInclusion hY B
        map_add' := fun _ _ ↦ add_mul _ _ _
        map_smul' := fun _ _ ↦ smul_mul_assoc _ _ _ }
      ‖localInclusion hY B‖
      (fun M ↦ by
        change ‖M * localInclusion hY B‖ ≤ ‖localInclusion hY B‖ * ‖M‖
        rw [mul_comm]; exact norm_mul_le M _)
  have hsumL := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ)
    ((t : ℂ) • subGen ℒ Λ s)).mapL (evalCBLocal (C * localInclusion hY B))
  have hsumR := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ)
    ((t : ℂ) • subGen ℒ Λ s)).mapL (evalCBLocal C)).mapL mulR
  have hcongr :
      (fun k : ℕ ↦ evalCBLocal (C * localInclusion hY B)
        ((k.factorial⁻¹ : ℂ) • ((t : ℂ) • subGen ℒ Λ s) ^ k)) =
      fun k : ℕ ↦ mulR (evalCBLocal C ((k.factorial⁻¹ : ℂ) • ((t : ℂ) • subGen ℒ Λ s) ^ k)) := by
    funext k
    change ((k.factorial⁻¹ : ℂ) • (((t : ℂ) • subGen ℒ Λ s) ^ k)) (C * localInclusion hY B) =
      (((k.factorial⁻¹ : ℂ) • (((t : ℂ) • subGen ℒ Λ s) ^ k)) C) * localInclusion hY B
    rw [CompletelyBoundedMap.smul_apply, CompletelyBoundedMap.smul_apply, hpow k, smul_mul_assoc]
  rw [hcongr] at hsumL
  rw [qdsSubSemigroup_def]
  exact hsumL.unique hsumR

lemma qdsSubSemigroup_localInclusion_mul_of_disjoint (ℒ : DissipativeInteraction S)
    {Y Λ : Finset Γ} (hY : Y ⊆ Λ) {s : Finset (Finset Γ)} (hs : ∀ Z ∈ s, Disjoint Z Y)
    (t : ℝ) (B : LocalAlg S Y) (C : LocalAlg S Λ) :
    qdsSubSemigroup ℒ Λ s t (localInclusion hY B * C) =
      localInclusion hY B * qdsSubSemigroup ℒ Λ s t C := by
  have hpow (k : ℕ) :
      (((t : ℂ) • subGen ℒ Λ s) ^ k) (localInclusion hY B * C) =
        localInclusion hY B * ((((t : ℂ) • subGen ℒ Λ s) ^ k) C) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', CompletelyBoundedMap.mul_apply, CompletelyBoundedMap.mul_apply, ih]
      change ((t : ℂ) • subGen ℒ Λ s) (localInclusion hY B * _) =
        localInclusion hY B * (((t : ℂ) • subGen ℒ Λ s) _)
      rw [CompletelyBoundedMap.smul_apply, CompletelyBoundedMap.smul_apply,
        subGen_localInclusion_mul_of_disjoint ℒ hY hs, mul_smul_comm]
  let mulL : LocalAlg S Λ →L[ℂ] LocalAlg S Λ :=
    LinearMap.mkContinuous
      { toFun := fun M ↦ localInclusion hY B * M
        map_add' := fun _ _ ↦ mul_add _ _ _
        map_smul' := fun _ _ ↦ mul_smul_comm _ _ _ }
      ‖localInclusion hY B‖
      (fun M ↦ norm_mul_le _ M)
  have hsumL := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ)
    ((t : ℂ) • subGen ℒ Λ s)).mapL (evalCBLocal (localInclusion hY B * C))
  have hsumR := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ)
    ((t : ℂ) • subGen ℒ Λ s)).mapL (evalCBLocal C)).mapL mulL
  have hcongr :
      (fun k : ℕ ↦ evalCBLocal (localInclusion hY B * C)
        ((k.factorial⁻¹ : ℂ) • ((t : ℂ) • subGen ℒ Λ s) ^ k)) =
      fun k : ℕ ↦ mulL (evalCBLocal C ((k.factorial⁻¹ : ℂ) • ((t : ℂ) • subGen ℒ Λ s) ^ k)) := by
    funext k
    change ((k.factorial⁻¹ : ℂ) • (((t : ℂ) • subGen ℒ Λ s) ^ k)) (localInclusion hY B * C) =
      localInclusion hY B * (((k.factorial⁻¹ : ℂ) • (((t : ℂ) • subGen ℒ Λ s) ^ k)) C)
    rw [CompletelyBoundedMap.smul_apply, CompletelyBoundedMap.smul_apply, hpow k, mul_smul_comm]
  rw [hcongr] at hsumL
  rw [qdsSubSemigroup_def]
  exact hsumL.unique hsumR

private lemma commute_subGen_of_disjoint (ℒ : DissipativeInteraction S) (Λ : Finset Γ)
    {s₁ s₂ : Finset (Finset Γ)} (hdisj : ∀ Z₁ ∈ s₁, ∀ Z₂ ∈ s₂, Disjoint Z₁ Z₂) :
    Commute (subGen ℒ Λ s₁) (subGen ℒ Λ s₂) := by
  change subGen ℒ Λ s₁ * subGen ℒ Λ s₂ = subGen ℒ Λ s₂ * subGen ℒ Λ s₁
  refine CompletelyBoundedMap.ext fun A ↦ ?_
  rw [CompletelyBoundedMap.mul_apply, CompletelyBoundedMap.mul_apply]
  simp only [subGen_apply, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Z₁ hZ₁ ↦ Finset.sum_congr rfl fun Z₂ hZ₂ ↦ ?_
  split_ifs with h1 h2
  · exact commute_extendMap h1 h2 (hdisj Z₁ hZ₁ Z₂ hZ₂) (ℒ.L Z₁) (ℒ.L Z₂) A
  · simp
  · simp
  · simp

lemma subGen_union_powerset_of_disjoint (ℒ : DissipativeInteraction S)
    {Y₁ Y₂ Λ : Finset Γ} (hdisj : Disjoint Y₁ Y₂) :
    subGen ℒ Λ (Y₁.powerset ∪ Y₂.powerset) =
      subGen ℒ Λ Y₁.powerset + subGen ℒ Λ Y₂.powerset := by
  rw [subGen_def, subGen_def, subGen_def]
  have hinter : Y₁.powerset ∩ Y₂.powerset = {∅} := by
    ext Z
    simp only [Finset.mem_inter, Finset.mem_powerset, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      exact Finset.subset_empty.mp (Finset.disjoint_iff_inter_eq_empty.mp hdisj ▸
        Finset.subset_inter h1 h2)
    · rintro rfl; exact ⟨Finset.empty_subset _, Finset.empty_subset _⟩
  have hsum := Finset.sum_union_inter (s₁ := Y₁.powerset) (s₂ := Y₂.powerset)
    (f := fun Z ↦ if h : Z ⊆ Λ then extendMap h (ℒ.L Z) else 0)
  rw [hinter, Finset.sum_singleton] at hsum
  have hempty : (if h : (∅ : Finset Γ) ⊆ Λ then extendMap h (ℒ.L ∅) else 0) = 0 := by
    simp [ℒ.L_empty, extendMap_zero]
  rw [hempty, add_zero] at hsum
  exact hsum

/-- Disjoint-support semigroup factorization: restricting an interaction to supports contained in
`Y₁` or `Y₂` (with `Disjoint Y₁ Y₂`) yields a semigroup that factorizes on products `A * B` with
`A ∈ LocalAlg S Y₁` and `B ∈ LocalAlg S Y₂`. -/
lemma qdsSemigroup_restrictInteraction_disjoint_mul (ℒ : DissipativeInteraction S)
    {Y₁ Y₂ Λ : Finset Γ} (hdisj : Disjoint Y₁ Y₂) (h₁ : Y₁ ⊆ Λ) (h₂ : Y₂ ⊆ Λ)
    (t : ℝ) (A : LocalAlg S Y₁) (B : LocalAlg S Y₂) :
    qdsSemigroup (restrictInteraction ℒ (fun Z ↦ Z ⊆ Y₁ ∨ Z ⊆ Y₂)) Λ t
        (localInclusion h₁ A * localInclusion h₂ B) =
      localInclusion h₁ (qdsSemigroup ℒ Y₁ t A) *
        localInclusion h₂ (qdsSemigroup ℒ Y₂ t B) := by
  let +nondep : NormedAlgebra ℚ (CompletelyBoundedMap ℂ (LocalAlg S Λ) (LocalAlg S Λ)) :=
    .restrictScalars ℚ ℂ _
  have hfilter : Λ.powerset.filter (fun Z ↦ Z ⊆ Y₁ ∨ Z ⊆ Y₂) = Y₁.powerset ∪ Y₂.powerset := by
    ext Z
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_union]
    constructor
    · exact fun h ↦ h.2
    · rintro (hZ | hZ)
      · exact ⟨hZ.trans h₁, Or.inl hZ⟩
      · exact ⟨hZ.trans h₂, Or.inr hZ⟩
  rw [qdsSemigroup_restrictInteraction_eq_qdsSubSemigroup, hfilter, qdsSubSemigroup_def,
    subGen_union_powerset_of_disjoint ℒ hdisj, smul_add]
  have hcomm : Commute ((t : ℂ) • subGen ℒ Λ Y₁.powerset) ((t : ℂ) • subGen ℒ Λ Y₂.powerset) :=
    (commute_subGen_of_disjoint ℒ Λ fun Z₁ hZ₁ Z₂ hZ₂ ↦
      hdisj.mono (Finset.mem_powerset.mp hZ₁) (Finset.mem_powerset.mp hZ₂)).smul_left _
      |>.smul_right _
  rw [NormedSpace.exp_add_of_commute hcomm, CompletelyBoundedMap.mul_apply,
    ← qdsSubSemigroup_def, ← qdsSubSemigroup_def]
  rw [qdsSubSemigroup_localInclusion_mul_of_disjoint ℒ h₁
      (fun Z hZ ↦ (hdisj.mono_right (Finset.mem_powerset.mp hZ)).symm),
    qdsSubSemigroup_powerset_localInclusion ℒ h₂,
    qdsSubSemigroup_mul_localInclusion_of_disjoint ℒ h₂
      (fun Z hZ ↦ hdisj.mono_left (Finset.mem_powerset.mp hZ)),
    qdsSubSemigroup_powerset_localInclusion ℒ h₁]

end SurfaceAndRestriction

/-! ### 2. `lem:NOS`: Combinatorial surface-set estimate -/

section NOSLemma

variable {Γ : Type*} [MetricSpace Γ] [Countable Γ] [DecidableEq Γ]
  {S : Γ → Type*} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]

/-- Generalized Nachtergaele–Ogata–Sims combinatorial estimate (`(742)`): holds for any subfamily
`ℱ ⊆ Λ.powerset` of sets disjoint from `X` and not contained in `X(r)`. -/
theorem lem_NOS_general {F : ℝ → ℝ} (hF : IsFFunction (Γ := Γ) F)
    {ℒ : DissipativeInteraction S} (hfin : HasFiniteFNorm ℒ F)
    {X Λ : Finset Γ} {x : Γ} {r : ℝ}
    {ℱ : Finset (Finset Γ)} (hℱ_sub : ℱ ⊆ Λ.powerset)
    (hℱ : ∀ Z ∈ ℱ, Disjoint Z X ∧ ¬ Z ⊆ localInflation Λ X r) :
    ∑ Z ∈ ℱ, ‖ℒ.L Z‖ * ∑ z ∈ Z, F (dist x z) ≤
      fNormInteraction ℒ F * (convConst (Γ := Γ) F + fNorm (Γ := Γ) F) *
        ∑ y ∈ Λ \ localInflation Λ X r, F (dist x y) := by
  have : Nonempty Γ := ⟨x⟩
  let Xr := localInflation Λ X r
  have hsplit : ∑ Z ∈ ℱ, ‖ℒ.L Z‖ * ∑ z ∈ Z, F (dist x z) =
      (∑ Z ∈ ℱ, ‖ℒ.L Z‖ * ∑ z ∈ Z ∩ Xr, F (dist x z)) +
        ∑ Z ∈ ℱ, ‖ℒ.L Z‖ * ∑ z ∈ Z ∩ (Λ \ Xr), F (dist x z) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun Z hZ ↦ ?_
    rw [← mul_add]
    congr 1
    have hZsub : Z ⊆ Λ := Finset.mem_powerset.mp (hℱ_sub hZ)
    have hunion : Z ∩ Xr ∪ Z ∩ (Λ \ Xr) = Z := by
      ext z
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · rintro (⟨hz, _⟩ | ⟨hz, _, _⟩) <;> exact hz
      · intro hz
        by_cases hzr : z ∈ Xr
        · exact Or.inl ⟨hz, hzr⟩
        · exact Or.inr ⟨hz, hZsub hz, hzr⟩
    have hdisj : Disjoint (Z ∩ Xr) (Z ∩ (Λ \ Xr)) :=
      Finset.disjoint_left.mpr fun z hz1 hz2 ↦
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz2).2).2 (Finset.mem_inter.mp hz1).2
    rw [← Finset.sum_union hdisj, hunion]
  have hclose : ∑ Z ∈ ℱ, ‖ℒ.L Z‖ * ∑ z ∈ Z ∩ Xr, F (dist x z) ≤
      fNormInteraction ℒ F * convConst (Γ := Γ) F * ∑ y ∈ Λ \ Xr, F (dist x y) := by
    have h1 : ∑ Z ∈ ℱ, ‖ℒ.L Z‖ * ∑ z ∈ Z ∩ Xr, F (dist x z) ≤
        ∑ Z ∈ ℱ, ∑ y ∈ Z ∩ (Λ \ Xr), ∑ z ∈ Z ∩ (Xr \ X), ‖ℒ.L Z‖ * F (dist x z) := by
      refine Finset.sum_le_sum fun Z hZ ↦ ?_
      have hZsub : Z ⊆ Λ := Finset.mem_powerset.mp (hℱ_sub hZ)
      have hZdisj : Disjoint Z X := (hℱ Z hZ).1
      have hZnot : ¬ Z ⊆ Xr := (hℱ Z hZ).2
      have heq_sdiff : Z ∩ Xr = Z ∩ (Xr \ X) := by
        ext z
        simp only [Finset.mem_inter, Finset.mem_sdiff]
        exact ⟨fun ⟨hz, hzr⟩ ↦ ⟨hz, hzr, Finset.disjoint_left.mp hZdisj hz⟩,
          fun ⟨hz, hzr, _⟩ ↦ ⟨hz, hzr⟩⟩
      rw [heq_sdiff, Finset.mul_sum]
      obtain ⟨y₀, hy₀Z, hy₀not⟩ := Finset.not_subset.mp hZnot
      have hy₀ : y₀ ∈ Z ∩ (Λ \ Xr) :=
        Finset.mem_inter.mpr ⟨hy₀Z, Finset.mem_sdiff.mpr ⟨hZsub hy₀Z, hy₀not⟩⟩
      exact Finset.single_le_sum (f := fun _ ↦ ∑ z ∈ Z ∩ (Xr \ X), ‖ℒ.L Z‖ * F (dist x z))
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (norm_nonneg _) (hF.pos dist_nonneg).le) hy₀
    have h2 : ∑ Z ∈ ℱ, ∑ y ∈ Z ∩ (Λ \ Xr), ∑ z ∈ Z ∩ (Xr \ X), ‖ℒ.L Z‖ * F (dist x z) =
        ∑ y ∈ Λ \ Xr, ∑ z ∈ Xr \ X,
          F (dist x z) * ∑ Z ∈ ℱ.filter (fun Z ↦ z ∈ Z ∧ y ∈ Z), ‖ℒ.L Z‖ := by
      calc ∑ Z ∈ ℱ, ∑ y ∈ Z ∩ (Λ \ Xr), ∑ z ∈ Z ∩ (Xr \ X), ‖ℒ.L Z‖ * F (dist x z)
          = ∑ Z ∈ ℱ, ∑ y ∈ Λ \ Xr, ∑ z ∈ Xr \ X,
              if z ∈ Z ∧ y ∈ Z then ‖ℒ.L Z‖ * F (dist x z) else 0 := by
            refine Finset.sum_congr rfl fun Z _ ↦ ?_
            have hfy : (Λ \ Xr).filter (fun y ↦ y ∈ Z) = Z ∩ (Λ \ Xr) := by
              ext y; simp [and_comm]
            have hfz : (Xr \ X).filter (fun z ↦ z ∈ Z) = Z ∩ (Xr \ X) := by
              ext z; simp [and_comm]
            rw [← hfy, Finset.sum_filter]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            by_cases hyZ : y ∈ Z
            · rw [ite_eq_left_iff.mpr fun h ↦ absurd hyZ h, ← hfz, Finset.sum_filter]
              refine Finset.sum_congr rfl fun z _ ↦ by simp [hyZ]
            · simp [hyZ]
        _ = ∑ y ∈ Λ \ Xr, ∑ z ∈ Xr \ X, ∑ Z ∈ ℱ,
              if z ∈ Z ∧ y ∈ Z then ‖ℒ.L Z‖ * F (dist x z) else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm
        _ = ∑ y ∈ Λ \ Xr, ∑ z ∈ Xr \ X,
              F (dist x z) * ∑ Z ∈ ℱ.filter (fun Z ↦ z ∈ Z ∧ y ∈ Z), ‖ℒ.L Z‖ := by
            refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
            rw [Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl fun Z _ ↦ ?_
            split_ifs <;> ring
    have h3 : ∑ y ∈ Λ \ Xr, ∑ z ∈ Xr \ X,
          F (dist x z) * ∑ Z ∈ ℱ.filter (fun Z ↦ z ∈ Z ∧ y ∈ Z), ‖ℒ.L Z‖ ≤
        fNormInteraction ℒ F * convConst (Γ := Γ) F * ∑ y ∈ Λ \ Xr, F (dist x y) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      calc ∑ z ∈ Xr \ X, F (dist x z) * ∑ Z ∈ ℱ.filter (fun Z ↦ z ∈ Z ∧ y ∈ Z), ‖ℒ.L Z‖
          ≤ ∑ z ∈ Xr \ X, F (dist x z) * (fNormInteraction ℒ F * F (dist z y)) := by
            refine Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left
              (sum_pair_le_fNormInteraction hF hfin z y _ fun Z hZ ↦ (Finset.mem_filter.mp hZ).2)
              (hF.pos dist_nonneg).le
        _ = fNormInteraction ℒ F * ∑ z ∈ Xr \ X, F (dist x z) * F (dist z y) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ ↦ by ring
        _ ≤ fNormInteraction ℒ F * ∑' z : Γ, F (dist x z) * F (dist z y) := by
            refine mul_le_mul_of_nonneg_left ?_ (fNormInteraction_nonneg ℒ F)
            exact (summable_mul_dist hF x y).sum_le_tsum (Xr \ X)
              fun z _ ↦ mul_nonneg (hF.pos dist_nonneg).le (hF.pos dist_nonneg).le
        _ ≤ fNormInteraction ℒ F * (convConst (Γ := Γ) F * F (dist x y)) :=
            mul_le_mul_of_nonneg_left (tsum_mul_le_convConst hF x y)
              (fNormInteraction_nonneg ℒ F)
        _ = fNormInteraction ℒ F * convConst (Γ := Γ) F * F (dist x y) := by ring
    exact h1.trans (h2.le.trans h3)
  have hfar : ∑ Z ∈ ℱ, ‖ℒ.L Z‖ * ∑ z ∈ Z ∩ (Λ \ Xr), F (dist x z) ≤
      fNormInteraction ℒ F * fNorm (Γ := Γ) F * ∑ y ∈ Λ \ Xr, F (dist x y) := by
    have hswap : ∑ Z ∈ ℱ, ‖ℒ.L Z‖ * ∑ z ∈ Z ∩ (Λ \ Xr), F (dist x z) =
        ∑ z ∈ Λ \ Xr, F (dist x z) * ∑ Z ∈ ℱ.filter (fun Z ↦ z ∈ Z), ‖ℒ.L Z‖ := by
      calc ∑ Z ∈ ℱ, ‖ℒ.L Z‖ * ∑ z ∈ Z ∩ (Λ \ Xr), F (dist x z)
          = ∑ Z ∈ ℱ, ∑ z ∈ Λ \ Xr, if z ∈ Z then ‖ℒ.L Z‖ * F (dist x z) else 0 := by
            refine Finset.sum_congr rfl fun Z _ ↦ ?_
            have hfz : (Λ \ Xr).filter (fun z ↦ z ∈ Z) = Z ∩ (Λ \ Xr) := by
              ext z; simp [and_comm]
            rw [Finset.mul_sum, ← hfz, Finset.sum_filter]
        _ = ∑ z ∈ Λ \ Xr, ∑ Z ∈ ℱ, if z ∈ Z then ‖ℒ.L Z‖ * F (dist x z) else 0 :=
            Finset.sum_comm
        _ = ∑ z ∈ Λ \ Xr, F (dist x z) * ∑ Z ∈ ℱ.filter (fun Z ↦ z ∈ Z), ‖ℒ.L Z‖ := by
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl fun Z _ ↦ ?_
            split_ifs <;> ring
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    have hpair : ∑ Z ∈ ℱ.filter (fun Z ↦ z ∈ Z), ‖ℒ.L Z‖ ≤
        fNormInteraction ℒ F * F (dist z z) :=
      sum_pair_le_fNormInteraction hF hfin z z _ fun Z hZ ↦
        ⟨(Finset.mem_filter.mp hZ).2, (Finset.mem_filter.mp hZ).2⟩
    rw [dist_self] at hpair
    calc F (dist x z) * ∑ Z ∈ ℱ.filter (fun Z ↦ z ∈ Z), ‖ℒ.L Z‖
        ≤ F (dist x z) * (fNormInteraction ℒ F * F 0) :=
          mul_le_mul_of_nonneg_left hpair (hF.pos dist_nonneg).le
      _ ≤ F (dist x z) * (fNormInteraction ℒ F * fNorm (Γ := Γ) F) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (F_zero_le_fNorm hF) (fNormInteraction_nonneg ℒ F))
            (hF.pos dist_nonneg).le
      _ = fNormInteraction ℒ F * fNorm (Γ := Γ) F * F (dist x z) := by ring
  rw [hsplit]
  linarith

/-- **Lemma (`lem:NOS`, `(742)`)**: combinatorial bound for surface sets of `X(r)` disjoint
from `X`. -/
theorem lem_NOS {F : ℝ → ℝ} (hF : IsFFunction (Γ := Γ) F)
    {ℒ : DissipativeInteraction S} (hfin : HasFiniteFNorm ℒ F)
    {X Λ : Finset Γ} (_hX : X ⊆ Λ) {x : Γ} (_hx : x ∈ X) {r : ℝ} (_hr : 0 ≤ r) :
    ∑ Z ∈ (surfaceSets Λ (localInflation Λ X r)).filter (fun Z ↦ Disjoint Z X),
        ‖ℒ.L Z‖ * ∑ z ∈ Z, F (dist x z) ≤
      fNormInteraction ℒ F * (convConst (Γ := Γ) F + fNorm (Γ := Γ) F) *
        ∑ y ∈ Λ \ localInflation Λ X r, F (dist x y) := by
  refine lem_NOS_general hF hfin
    (fun Z hZ ↦ Finset.mem_powerset.mpr (mem_surfaceSets.mp (Finset.mem_filter.mp hZ).1).1)
    fun Z hZ ↦ ?_
  obtain ⟨hsurf, hdisj⟩ := Finset.mem_filter.mp hZ
  refine ⟨hdisj, fun hsub ↦ ?_⟩
  obtain ⟨y, hy⟩ := (mem_surfaceSets.mp hsurf).2.2
  exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hy).2).2 (hsub (Finset.mem_inter.mp hy).1)

end NOSLemma

/-! ### 3. `thm:gen_sl_app`: Strictly local approximation & decoupled variant -/

section StrictlyLocalApprox

variable {Γ : Type*} [MetricSpace Γ] [Countable Γ] [DecidableEq Γ]
  {S : Γ → Type*} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]

omit [MetricSpace Γ] [Countable Γ] in
private lemma norm_localInclusion_le {X Λ : Finset Γ} (h : X ⊆ Λ) (A : LocalAlg S X) :
    ‖localInclusion h A‖ ≤ ‖A‖ :=
  NonUnitalStarAlgHom.norm_apply_le (localInclusion h) A

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s t : Finset α}
    {f : α → ℝ} (hf : ∀ a ∈ s ∩ t, 0 ≤ f a) :
    ∑ a ∈ s ∪ t, f a ≤ ∑ a ∈ s, f a + ∑ a ∈ t, f a := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ a ∈ s ∩ t, f a := Finset.sum_nonneg hf
  linarith

private lemma sum_norm_L_of_inter_not_subset {F : ℝ → ℝ} (hF : IsFFunction (Γ := Γ) F)
    {ℒ : DissipativeInteraction S} (hfin : HasFiniteFNorm ℒ F)
    {X Λ : Finset Γ} {r : ℝ} {ℱ : Finset (Finset Γ)} (hℱ_sub : ℱ ⊆ Λ.powerset)
    (hℱ : ∀ Z ∈ ℱ, (Z ∩ X).Nonempty ∧ ¬ Z ⊆ localInflation Λ X r) :
    ∑ Z ∈ ℱ, ‖ℒ.L Z‖ ≤
      fNormInteraction ℒ F * ∑ x ∈ X, ∑ y ∈ Λ \ localInflation Λ X r, F (dist x y) := by
  let Xr := localInflation Λ X r
  have h1 : ∑ Z ∈ ℱ, ‖ℒ.L Z‖ ≤
      ∑ Z ∈ ℱ, ∑ x ∈ Z ∩ X, ∑ y ∈ Z ∩ (Λ \ Xr), ‖ℒ.L Z‖ := by
    refine Finset.sum_le_sum fun Z hZ ↦ ?_
    have hZsub : Z ⊆ Λ := Finset.mem_powerset.mp (hℱ_sub hZ)
    obtain ⟨x₀, hx₀⟩ := (hℱ Z hZ).1
    obtain ⟨y₀, hy₀Z, hy₀not⟩ := Finset.not_subset.mp (hℱ Z hZ).2
    have hy₀ : y₀ ∈ Z ∩ (Λ \ Xr) :=
      Finset.mem_inter.mpr ⟨hy₀Z, Finset.mem_sdiff.mpr ⟨hZsub hy₀Z, hy₀not⟩⟩
    calc ‖ℒ.L Z‖
        ≤ ∑ y ∈ Z ∩ (Λ \ Xr), ‖ℒ.L Z‖ :=
          Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) hy₀
      _ ≤ ∑ x ∈ Z ∩ X, ∑ y ∈ Z ∩ (Λ \ Xr), ‖ℒ.L Z‖ :=
          Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hx₀
  have h2 : ∑ Z ∈ ℱ, ∑ x ∈ Z ∩ X, ∑ y ∈ Z ∩ (Λ \ Xr), ‖ℒ.L Z‖ =
      ∑ x ∈ X, ∑ y ∈ Λ \ Xr, ∑ Z ∈ ℱ.filter (fun Z ↦ x ∈ Z ∧ y ∈ Z), ‖ℒ.L Z‖ := by
    calc ∑ Z ∈ ℱ, ∑ x ∈ Z ∩ X, ∑ y ∈ Z ∩ (Λ \ Xr), ‖ℒ.L Z‖
        = ∑ Z ∈ ℱ, ∑ x ∈ X, ∑ y ∈ Λ \ Xr, if x ∈ Z ∧ y ∈ Z then ‖ℒ.L Z‖ else 0 := by
          refine Finset.sum_congr rfl fun Z _ ↦ ?_
          have hfx : X.filter (fun x ↦ x ∈ Z) = Z ∩ X := by ext x; simp [and_comm]
          have hfy : (Λ \ Xr).filter (fun y ↦ y ∈ Z) = Z ∩ (Λ \ Xr) := by ext y; simp [and_comm]
          rw [← hfx, Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          by_cases hxZ : x ∈ Z
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hxZ h, ← hfy, Finset.sum_filter]
            refine Finset.sum_congr rfl fun y _ ↦ by simp [hxZ]
          · simp [hxZ]
      _ = ∑ x ∈ X, ∑ y ∈ Λ \ Xr, ∑ Z ∈ ℱ, if x ∈ Z ∧ y ∈ Z then ‖ℒ.L Z‖ else 0 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
      _ = ∑ x ∈ X, ∑ y ∈ Λ \ Xr, ∑ Z ∈ ℱ.filter (fun Z ↦ x ∈ Z ∧ y ∈ Z), ‖ℒ.L Z‖ := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.sum_filter]
  have h3 : ∑ x ∈ X, ∑ y ∈ Λ \ Xr, ∑ Z ∈ ℱ.filter (fun Z ↦ x ∈ Z ∧ y ∈ Z), ‖ℒ.L Z‖ ≤
      fNormInteraction ℒ F * ∑ x ∈ X, ∑ y ∈ Λ \ Xr, F (dist x y) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ ↦
      sum_pair_le_fNormInteraction hF hfin x y _ fun Z hZ ↦ (Finset.mem_filter.mp hZ).2
  exact h1.trans (h2.le.trans h3)

omit [MetricSpace Γ] [Countable Γ] [∀ x, DecidableEq (S x)] in
private def cbToCLM {Λ : Finset Γ} :
    CompletelyBoundedMap ℂ (LocalAlg S Λ) (LocalAlg S Λ) →L[ℂ]
      (LocalAlg S Λ →L[ℂ] LocalAlg S Λ) :=
  LinearMap.mkContinuous
    { toFun := fun Φ ↦ Φ.toContinuousLinearMap
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
    1
    (fun Φ ↦ by simpa using CompletelyBoundedMap.norm_coe_le_norm Φ)

omit [MetricSpace Γ] [Countable Γ] in
private lemma continuous_duhamel_integrand (ℒ : DissipativeInteraction S) (Λ : Finset Γ)
    (s₁ s₂ : Finset (Finset Γ)) (t : ℝ) (M : LocalAlg S Λ) :
    Continuous fun u : ℝ ↦
      qdsSubSemigroup ℒ Λ s₁ (t - u)
        ((subGen ℒ Λ s₁ - subGen ℒ Λ s₂) (qdsSubSemigroup ℒ Λ s₂ u M)) := by
  let g : ℝ → LocalAlg S Λ := fun u ↦
    (subGen ℒ Λ s₁ - subGen ℒ Λ s₂) (qdsSubSemigroup ℒ Λ s₂ u M)
  have hg : Continuous g :=
    (subGen ℒ Λ s₁ - subGen ℒ Λ s₂).toContinuousLinearMap.continuous.comp
      ((evalCBLocal M).continuous.comp (continuous_qdsSubSemigroup ℒ Λ s₂))
  have hF_op : Continuous fun u : ℝ ↦
      (qdsSubSemigroup ℒ Λ s₁ (t - u)).toContinuousLinearMap :=
    (cbToCLM (S := S) (Λ := Λ)).continuous.comp
      ((continuous_qdsSubSemigroup ℒ Λ s₁).comp (continuous_const.sub continuous_id))
  exact hF_op.clm_apply hg

/-- **Theorem (`thm:gen_sl_app`, `(776)`)**: strictly local approximation of the finite-volume
semigroup `T_t^Λ(A)` by `T_t^{X(r)}(A)` for any dissipative interaction with finite `F`-norm,
holding for all `t ≥ 0` and `r ≥ 0` (in particular all `r ≥ 1`). -/
theorem thm_gen_sl_app {F : ℝ → ℝ} (hF : IsFFunction (Γ := Γ) F)
    {ℒ : DissipativeInteraction S} (hfin : HasFiniteFNorm ℒ F)
    {X Λ : Finset Γ} (hX : X ⊆ Λ) (A : LocalAlg S X) {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) :
    ‖qdsSemigroup ℒ Λ t (localInclusion hX A) -
        localInclusion localInflation_subset
          (qdsSemigroup ℒ (localInflation Λ X r) t
            (localInclusion (subset_localInflation hX hr) A))‖ ≤
      ‖A‖ * fNormInteraction ℒ F *
        (t + (convConst (Γ := Γ) F + fNorm (Γ := Γ) F) / convConst (Γ := Γ) F *
          ∫ s in (0 : ℝ)..t,
            (Real.exp (fNormInteraction ℒ F * convConst (Γ := Γ) F * s) - 1)) *
        ∑ x ∈ X, ∑ y ∈ Λ \ localInflation Λ X r, F (dist x y) := by
  let Xr := localInflation Λ X r
  let hXr : Xr ⊆ Λ := localInflation_subset
  let hXXr : X ⊆ Xr := subset_localInflation hX hr
  by_cases hXne : X.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hXne; subst hXne
    have hA := localAlg_empty_eq_smul_one A
    have hinc1 : localInclusion hX A = (A default default) • (1 : LocalAlg S Λ) := by
      have : localInclusion hX A = localInclusion hX ((A default default) • (1 : LocalAlg S ∅)) :=
        congrArg (localInclusion hX) hA
      simpa [map_smul, map_one] using this
    have hinc2 : localInclusion hXXr A = (A default default) • (1 : LocalAlg S Xr) := by
      have : localInclusion hXXr A =
          localInclusion hXXr ((A default default) • (1 : LocalAlg S ∅)) :=
        congrArg (localInclusion hXXr) hA
      simpa [map_smul, map_one] using this
    rw [hinc1, hinc2, map_smul, qdsSemigroup_def, qdsSubSemigroup_one,
      map_smul, qdsSemigroup_def, qdsSubSemigroup_one, map_smul, map_one, sub_self, norm_zero]
    simp
  obtain ⟨x₀, hx₀⟩ := hXne
  have : Nonempty Γ := ⟨x₀⟩
  have hCF_pos : 0 < convConst (Γ := Γ) F := convConst_pos hF
  let v : ℝ := fNormInteraction ℒ F * convConst (Γ := Γ) F
  let Ssum : ℝ := ∑ x ∈ X, ∑ y ∈ Λ \ Xr, F (dist x y)
  have hSsum_nonneg : 0 ≤ Ssum :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ (hF.pos dist_nonneg).le
  have hloc_eq :
      localInclusion hXr (qdsSemigroup ℒ Xr t (localInclusion hXXr A)) =
        qdsSubSemigroup ℒ Λ Xr.powerset t (localInclusion hX A) := by
    rw [← qdsSubSemigroup_powerset_localInclusion ℒ hXr t (localInclusion hXXr A),
      localInclusion_trans]
  rw [hloc_eq, qdsSemigroup_def,
    qdsSubSemigroup_sub_eq_integral ℒ Λ Λ.powerset Xr.powerset t (localInclusion hX A)]
  let ℒ' := restrictInteraction ℒ (fun Z ↦ Z ⊆ Xr)
  have hfin' : HasFiniteFNorm ℒ' F := hfin.restrict _
  have hfNorm' : fNormInteraction ℒ' F ≤ fNormInteraction ℒ F :=
    fNormInteraction_restrict_le hfin _
  have hfilter' : Λ.powerset.filter (fun Z ↦ Z ⊆ Xr) = Xr.powerset := by
    ext Z; simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.trans hXr, h⟩⟩
  have hT'_eq : ∀ u : ℝ, qdsSubSemigroup ℒ Λ Xr.powerset u = qdsSemigroup ℒ' Λ u := fun u ↦ by
    rw [qdsSemigroup_restrictInteraction_eq_qdsSubSemigroup, hfilter']
  let S₁ := (surfaceSets Λ Xr).filter (fun Z ↦ ¬ Disjoint Z X)
  let S₂ := (surfaceSets Λ Xr).filter (fun Z ↦ Disjoint Z X)
  let b : ℝ → ℝ := fun u ↦
    ‖A‖ * fNormInteraction ℒ F * Ssum +
      ‖A‖ * fNormInteraction ℒ F * ((convConst (Γ := Γ) F + fNorm (Γ := Γ) F) /
        convConst (Γ := Γ) F) * Ssum * (Real.exp (v * u) - 1)
  have hpointwise : ∀ u ∈ Set.Icc (0 : ℝ) t,
      ‖qdsSubSemigroup ℒ Λ Λ.powerset (t - u)
          ((subGen ℒ Λ Λ.powerset - subGen ℒ Λ Xr.powerset)
            (qdsSubSemigroup ℒ Λ Xr.powerset u (localInclusion hX A)))‖ ≤ b u := by
    intro u hu
    have hu0 : 0 ≤ u := hu.1
    have htu : 0 ≤ t - u := sub_nonneg.mpr hu.2
    let M_u := qdsSubSemigroup ℒ Λ Xr.powerset u (localInclusion hX A)
    have hM_u_loc : M_u = localInclusion hXr (qdsSemigroup ℒ Xr u (localInclusion hXXr A)) := by
      dsimp [M_u]
      rw [← qdsSubSemigroup_powerset_localInclusion ℒ hXr u (localInclusion hXXr A),
        localInclusion_trans]
    have hM_u_norm : ‖M_u‖ ≤ ‖A‖ :=
      (norm_qdsSubSemigroup_apply_le ℒ Λ Xr.powerset hu0 _).trans (norm_localInclusion_le hX A)
    have hstep1 :
        ‖qdsSubSemigroup ℒ Λ Λ.powerset (t - u)
            ((subGen ℒ Λ Λ.powerset - subGen ℒ Λ Xr.powerset) M_u)‖ ≤
          ∑ Z ∈ surfaceSets Λ Xr,
            if hZ : Z ⊆ Λ then ‖extendMap hZ (ℒ.L Z) M_u‖ else 0 := by
      refine (norm_qdsSubSemigroup_apply_le ℒ Λ Λ.powerset htu _).trans ?_
      have hpow_sub : Xr.powerset ⊆ Λ.powerset := Finset.powerset_mono.mpr hXr
      refine (norm_subGen_diff_apply_le ℒ hpow_sub M_u).trans ?_
      have hsub_surf : surfaceSets Λ Xr ⊆ Λ.powerset \ Xr.powerset := by
        intro Z hZ
        obtain ⟨hZΛ, _, hy⟩ := mem_surfaceSets.mp hZ
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_powerset.mpr hZΛ, ?_⟩
        rw [Finset.mem_powerset]
        intro hZXr
        obtain ⟨y, hy⟩ := hy
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hy).2).2
          (hZXr (Finset.mem_inter.mp hy).1)
      have hzero_out : ∀ Z ∈ Λ.powerset \ Xr.powerset, Z ∉ surfaceSets Λ Xr →
          (if hZ : Z ⊆ Λ then ‖extendMap hZ (ℒ.L Z) M_u‖ else 0) = 0 := by
        intro Z hZ hZnot
        have hZΛ : Z ⊆ Λ := Finset.mem_powerset.mp (Finset.mem_sdiff.mp hZ).1
        have hZnotXr : ¬ Z ⊆ Xr := fun h ↦ (Finset.mem_sdiff.mp hZ).2 (Finset.mem_powerset.mpr h)
        have hZ_out : (Z ∩ (Λ \ Xr)).Nonempty := by
          obtain ⟨y, hyZ, hyXr⟩ := Finset.not_subset.mp hZnotXr
          exact ⟨y, Finset.mem_inter.mpr ⟨hyZ, Finset.mem_sdiff.mpr ⟨hZΛ hyZ, hyXr⟩⟩⟩
        have hZdisj : Disjoint Xr Z := by
          rw [Finset.disjoint_iff_inter_eq_empty]
          by_contra hne
          have hne' : (Z ∩ Xr).Nonempty := by
            rw [Finset.inter_comm]; exact Finset.nonempty_iff_ne_empty.mpr hne
          exact hZnot (mem_surfaceSets.mpr ⟨hZΛ, hne', hZ_out⟩)
        simp only [hZΛ, ↓reduceDIte]
        rw [hM_u_loc,
          extendMap_localInclusion_eq_zero_of_disjoint hXr hZΛ hZdisj (ℒ.L Z) (ℒ.map_one Z),
          norm_zero]
      exact (Finset.sum_subset hsub_surf hzero_out).symm.le
    have hsplit_surf :
        (∑ Z ∈ surfaceSets Λ Xr, if hZ : Z ⊆ Λ then ‖extendMap hZ (ℒ.L Z) M_u‖ else 0) =
          (∑ Z ∈ S₁, if hZ : Z ⊆ Λ then ‖extendMap hZ (ℒ.L Z) M_u‖ else 0) +
            ∑ Z ∈ S₂, if hZ : Z ⊆ Λ then ‖extendMap hZ (ℒ.L Z) M_u‖ else 0 := by
      have h := Finset.sum_filter_add_sum_filter_not (surfaceSets Λ Xr)
        (fun Z ↦ Disjoint Z X) (fun Z ↦ if hZ : Z ⊆ Λ then ‖extendMap hZ (ℒ.L Z) M_u‖ else 0)
      linarith
    have hS₁ : (∑ Z ∈ S₁, if hZ : Z ⊆ Λ then ‖extendMap hZ (ℒ.L Z) M_u‖ else 0) ≤
        ‖A‖ * fNormInteraction ℒ F * Ssum := by
      calc (∑ Z ∈ S₁, if hZ : Z ⊆ Λ then ‖extendMap hZ (ℒ.L Z) M_u‖ else 0)
          ≤ ∑ Z ∈ S₁, ‖A‖ * ‖ℒ.L Z‖ := by
            refine Finset.sum_le_sum fun Z hZ ↦ ?_
            have hZΛ : Z ⊆ Λ := (mem_surfaceSets.mp (Finset.mem_filter.mp hZ).1).1
            simp only [hZΛ, ↓reduceDIte]
            exact (norm_extendMap_apply_le hZΛ (ℒ.L Z) M_u).trans
              ((mul_le_mul_of_nonneg_left hM_u_norm (norm_nonneg _)).trans_eq (mul_comm _ _))
        _ = ‖A‖ * ∑ Z ∈ S₁, ‖ℒ.L Z‖ := (Finset.mul_sum _ _ _).symm
        _ ≤ ‖A‖ * (fNormInteraction ℒ F * Ssum) := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg A)
            refine sum_norm_L_of_inter_not_subset hF hfin
              (fun Z hZ ↦ Finset.mem_powerset.mpr
                (mem_surfaceSets.mp (Finset.mem_filter.mp hZ).1).1)
              fun Z hZ ↦ ?_
            obtain ⟨hsurf, hndisj⟩ := Finset.mem_filter.mp hZ
            refine ⟨Finset.nonempty_iff_ne_empty.mpr
              (Finset.disjoint_iff_inter_eq_empty.not.mp hndisj), fun hsub ↦ ?_⟩
            obtain ⟨y, hy⟩ := (mem_surfaceSets.mp hsurf).2.2
            exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hy).2).2
              (hsub (Finset.mem_inter.mp hy).1)
        _ = ‖A‖ * fNormInteraction ℒ F * Ssum := by ring
    have hS₂ : (∑ Z ∈ S₂, if hZ : Z ⊆ Λ then ‖extendMap hZ (ℒ.L Z) M_u‖ else 0) ≤
        ‖A‖ * fNormInteraction ℒ F *
          ((convConst (Γ := Γ) F + fNorm (Γ := Γ) F) / convConst (Γ := Γ) F) *
          Ssum * (Real.exp (v * u) - 1) := by
      have hterm : ∀ Z ∈ S₂, (if hZ : Z ⊆ Λ then ‖extendMap hZ (ℒ.L Z) M_u‖ else 0) ≤
          ‖A‖ / convConst (Γ := Γ) F * (Real.exp (v * u) - 1) *
            (‖ℒ.L Z‖ * ∑ x ∈ X, ∑ z ∈ Z, F (dist x z)) := by
        intro Z hZ
        obtain ⟨hsurf, hdisj⟩ := Finset.mem_filter.mp hZ
        have hZΛ : Z ⊆ Λ := (mem_surfaceSets.mp hsurf).1
        simp only [hZΛ, ↓reduceDIte]
        have hM' : M_u = qdsSemigroup ℒ' Λ u (localInclusion hX A) := by
          dsimp [M_u]; rw [hT'_eq u]
        rw [hM']
        have hlrb := thm_NVZ_LRB hF hfin' hdisj.symm hX hZΛ A (ℒ.L Z) (ℒ.isCBZero Z) hu0
        have hv' : fNormInteraction ℒ' F * convConst (Γ := Γ) F * u ≤ v * u :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hfNorm' hCF_pos.le) hu0
        have hexp_le :
            Real.exp (fNormInteraction ℒ' F * convConst (Γ := Γ) F * u) - 1 ≤
              Real.exp (v * u) - 1 :=
          sub_le_sub_right (Real.exp_le_exp.mpr hv') 1
        have hsum_nn : 0 ≤ ∑ x ∈ X, ∑ z ∈ Z, F (dist x z) :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ (hF.pos dist_nonneg).le
        have hpre := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp_le
            (div_nonneg (mul_nonneg (norm_nonneg (ℒ.L Z)) (norm_nonneg A)) hCF_pos.le))
          hsum_nn
        exact (hlrb.trans hpre).trans_eq (by ring)
      calc (∑ Z ∈ S₂, if hZ : Z ⊆ Λ then ‖extendMap hZ (ℒ.L Z) M_u‖ else 0)
          ≤ ∑ Z ∈ S₂, ‖A‖ / convConst (Γ := Γ) F * (Real.exp (v * u) - 1) *
              (‖ℒ.L Z‖ * ∑ x ∈ X, ∑ z ∈ Z, F (dist x z)) := Finset.sum_le_sum hterm
        _ = ‖A‖ / convConst (Γ := Γ) F * (Real.exp (v * u) - 1) *
              ∑ x ∈ X, ∑ Z ∈ S₂, ‖ℒ.L Z‖ * ∑ z ∈ Z, F (dist x z) := by
            rw [← Finset.mul_sum]
            congr 1
            calc ∑ Z ∈ S₂, ‖ℒ.L Z‖ * ∑ x ∈ X, ∑ z ∈ Z, F (dist x z)
                = ∑ Z ∈ S₂, ∑ x ∈ X, ‖ℒ.L Z‖ * ∑ z ∈ Z, F (dist x z) :=
                  Finset.sum_congr rfl fun Z _ ↦ Finset.mul_sum _ _ _
              _ = ∑ x ∈ X, ∑ Z ∈ S₂, ‖ℒ.L Z‖ * ∑ z ∈ Z, F (dist x z) := Finset.sum_comm
        _ ≤ ‖A‖ / convConst (Γ := Γ) F * (Real.exp (v * u) - 1) *
              ∑ x ∈ X, fNormInteraction ℒ F * (convConst (Γ := Γ) F + fNorm (Γ := Γ) F) *
                ∑ y ∈ Λ \ Xr, F (dist x y) := by
            have hfac_nn : 0 ≤ ‖A‖ / convConst (Γ := Γ) F * (Real.exp (v * u) - 1) :=
              mul_nonneg (div_nonneg (norm_nonneg A) hCF_pos.le)
                (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg
                  (mul_nonneg (fNormInteraction_nonneg ℒ F) hCF_pos.le) hu0)))
            refine mul_le_mul_of_nonneg_left ?_ hfac_nn
            exact Finset.sum_le_sum fun x hx ↦ lem_NOS hF hfin hX hx hr
        _ = ‖A‖ * fNormInteraction ℒ F *
              ((convConst (Γ := Γ) F + fNorm (Γ := Γ) F) / convConst (Γ := Γ) F) *
              Ssum * (Real.exp (v * u) - 1) := by
            rw [← Finset.mul_sum]; dsimp [Ssum]; ring
    exact hstep1.trans (by rw [hsplit_surf]; linarith)
  have hint_norm : IntervalIntegrable
      (fun u ↦ ‖qdsSubSemigroup ℒ Λ Λ.powerset (t - u)
        ((subGen ℒ Λ Λ.powerset - subGen ℒ Λ Xr.powerset)
          (qdsSubSemigroup ℒ Λ Xr.powerset u (localInclusion hX A)))‖) volume 0 t :=
    (continuous_duhamel_integrand ℒ Λ Λ.powerset Xr.powerset t
      (localInclusion hX A)).norm.intervalIntegrable 0 t
  have hint_b : IntervalIntegrable b volume 0 t := by
    have hcont : Continuous b := by
      dsimp [b]
      exact continuous_const.add
        (continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
          continuous_const))
    exact hcont.intervalIntegrable 0 t
  have hnorm_le : ‖∫ u in (0 : ℝ)..t,
        qdsSubSemigroup ℒ Λ Λ.powerset (t - u)
          ((subGen ℒ Λ Λ.powerset - subGen ℒ Λ Xr.powerset)
            (qdsSubSemigroup ℒ Λ Xr.powerset u (localInclusion hX A)))‖ ≤
      ∫ u in (0 : ℝ)..t, b u :=
    (intervalIntegral.norm_integral_le_integral_norm ht).trans
      (intervalIntegral.integral_mono_on ht hint_norm hint_b hpointwise)
  have hb_int : (∫ u in (0 : ℝ)..t, b u) =
      ‖A‖ * fNormInteraction ℒ F *
        (t + (convConst (Γ := Γ) F + fNorm (Γ := Γ) F) / convConst (Γ := Γ) F *
          ∫ s in (0 : ℝ)..t, (Real.exp (v * s) - 1)) * Ssum := by
    dsimp [b]
    have hce : IntervalIntegrable (fun u : ℝ ↦ Real.exp (v * u) - 1) volume 0 t :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
        continuous_const).intervalIntegrable 0 t
    rw [intervalIntegral.integral_add intervalIntegrable_const (hce.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, sub_zero, smul_eq_mul]
    ring
  exact hnorm_le.trans_eq hb_int

/-- Decoupled strictly local approximation for products `A * B` with `A ∈ LocalAlg S X`,
`B ∈ LocalAlg S Y`, when the `r`-inflations `X(r)` and `Y(r)` are disjoint. -/
theorem thm_gen_sl_app_decoupled {F : ℝ → ℝ} (hF : IsFFunction (Γ := Γ) F)
    {ℒ : DissipativeInteraction S} (hfin : HasFiniteFNorm ℒ F)
    {X Y Λ : Finset Γ} (hX : X ⊆ Λ) (hY : Y ⊆ Λ) {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r)
    (hdisj : Disjoint (localInflation Λ X r) (localInflation Λ Y r))
    (A : LocalAlg S X) (B : LocalAlg S Y) :
    ‖qdsSemigroup ℒ Λ t (localInclusion hX A * localInclusion hY B) -
        localInclusion localInflation_subset
          (qdsSemigroup ℒ (localInflation Λ X r) t
            (localInclusion (subset_localInflation hX hr) A)) *
        localInclusion localInflation_subset
          (qdsSemigroup ℒ (localInflation Λ Y r) t
            (localInclusion (subset_localInflation hY hr) B))‖ ≤
      ‖A‖ * ‖B‖ * fNormInteraction ℒ F *
        (t + (convConst (Γ := Γ) F + fNorm (Γ := Γ) F) / convConst (Γ := Γ) F *
          ∫ s in (0 : ℝ)..t,
            (Real.exp (fNormInteraction ℒ F * convConst (Γ := Γ) F * s) - 1)) *
        (∑ x ∈ X, ∑ y ∈ Λ \ localInflation Λ X r, F (dist x y) +
          ∑ y ∈ Y, ∑ x ∈ Λ \ localInflation Λ Y r, F (dist x y)) := by
  let Xr := localInflation Λ X r
  let Yr := localInflation Λ Y r
  let hXr : Xr ⊆ Λ := localInflation_subset
  let hYr : Yr ⊆ Λ := localInflation_subset
  let hXXr : X ⊆ Xr := subset_localInflation hX hr
  let hYYr : Y ⊆ Yr := subset_localInflation hY hr
  let hXY : X ∪ Y ⊆ Λ := Finset.union_subset hX hY
  let AB : LocalAlg S (X ∪ Y) :=
    localInclusion Finset.subset_union_left A * localInclusion Finset.subset_union_right B
  have hAB_inc : localInclusion hXY AB = localInclusion hX A * localInclusion hY B := by
    simp only [AB, map_mul, localInclusion_trans]
  have hAB_norm : ‖AB‖ ≤ ‖A‖ * ‖B‖ :=
    (norm_mul_le _ _).trans (mul_le_mul (norm_localInclusion_le _ A)
      (norm_localInclusion_le _ B) (norm_nonneg _) (norm_nonneg _))
  by_cases hXYne : (X ∪ Y).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty] at hXYne
    rcases hXYne with ⟨rfl, rfl⟩
    let σ₀ : Config S (∅ : Finset Γ) := fun i ↦ False.elim (Finset.notMem_empty i.1 i.2)
    let cA : ℂ := A σ₀ σ₀
    let cB : ℂ := B σ₀ σ₀
    have hA : A = cA • (1 : LocalAlg S ∅) := localAlg_empty_eq_smul_one A
    have hB : B = cB • (1 : LocalAlg S ∅) := localAlg_empty_eq_smul_one B
    have hincA : localInclusion hX A = cA • (1 : LocalAlg S Λ) := by rw [hA, map_smul, map_one]
    have hincB : localInclusion hY B = cB • (1 : LocalAlg S Λ) := by rw [hB, map_smul, map_one]
    have hincAX : localInclusion hXXr A = cA • (1 : LocalAlg S Xr) := by rw [hA, map_smul, map_one]
    have hincBY : localInclusion hYYr B = cB • (1 : LocalAlg S Yr) := by rw [hB, map_smul, map_one]
    rw [hincA, hincB, hincAX, hincBY]
    simp only [smul_mul_smul_comm, mul_one, map_smul, qdsSemigroup_def, qdsSubSemigroup_one,
      map_one, sub_self, norm_zero]
    simp
  obtain ⟨w₀, hw₀⟩ := hXYne
  have : Nonempty Γ := ⟨w₀⟩
  have hCF_pos : 0 < convConst (Γ := Γ) F := convConst_pos hF
  let v : ℝ := fNormInteraction ℒ F * convConst (Γ := Γ) F
  let Ssum : ℝ := ∑ x ∈ X, ∑ y ∈ Λ \ Xr, F (dist x y) + ∑ y ∈ Y, ∑ x ∈ Λ \ Yr, F (dist x y)
  have hSsum_nonneg : 0 ≤ Ssum :=
    add_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ (hF.pos dist_nonneg).le)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ (hF.pos dist_nonneg).le)
  let ℒ' := restrictInteraction ℒ (fun Z ↦ Z ⊆ Xr ∨ Z ⊆ Yr)
  have hfin' : HasFiniteFNorm ℒ' F := hfin.restrict _
  have hfNorm' : fNormInteraction ℒ' F ≤ fNormInteraction ℒ F :=
    fNormInteraction_restrict_le hfin _
  let s₂ : Finset (Finset Γ) := Xr.powerset ∪ Yr.powerset
  have hfilter' : Λ.powerset.filter (fun Z ↦ Z ⊆ Xr ∨ Z ⊆ Yr) = s₂ := by
    ext Z; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_union, s₂]
    constructor
    · exact fun h ↦ h.2
    · rintro (hZ | hZ)
      · exact ⟨hZ.trans hXr, Or.inl hZ⟩
      · exact ⟨hZ.trans hYr, Or.inr hZ⟩
  have hT'_eq : ∀ u : ℝ, qdsSubSemigroup ℒ Λ s₂ u = qdsSemigroup ℒ' Λ u := fun u ↦ by
    rw [qdsSemigroup_restrictInteraction_eq_qdsSubSemigroup, hfilter']
  have hprod_eq :
      localInclusion hXr (qdsSemigroup ℒ Xr t (localInclusion hXXr A)) *
          localInclusion hYr (qdsSemigroup ℒ Yr t (localInclusion hYYr B)) =
        qdsSubSemigroup ℒ Λ s₂ t (localInclusion hX A * localInclusion hY B) := by
    rw [hT'_eq t, ← localInclusion_trans hXXr hXr A, ← localInclusion_trans hYYr hYr B]
    exact (qdsSemigroup_restrictInteraction_disjoint_mul ℒ hdisj hXr hYr t
      (localInclusion hXXr A) (localInclusion hYYr B)).symm
  rw [hprod_eq, qdsSemigroup_def,
    qdsSubSemigroup_sub_eq_integral ℒ Λ Λ.powerset s₂ t (localInclusion hX A * localInclusion hY B)]
  let D := Λ.powerset \ s₂
  let S₁ := D.filter (fun Z ↦ ¬ Disjoint Z (X ∪ Y))
  let S₂ := D.filter (fun Z ↦ Disjoint Z (X ∪ Y))
  let b : ℝ → ℝ := fun u ↦
    ‖A‖ * ‖B‖ * fNormInteraction ℒ F * Ssum +
      ‖A‖ * ‖B‖ * fNormInteraction ℒ F * ((convConst (Γ := Γ) F + fNorm (Γ := Γ) F) /
        convConst (Γ := Γ) F) * Ssum * (Real.exp (v * u) - 1)
  have hpointwise : ∀ u ∈ Set.Icc (0 : ℝ) t,
      ‖qdsSubSemigroup ℒ Λ Λ.powerset (t - u)
          ((subGen ℒ Λ Λ.powerset - subGen ℒ Λ s₂)
            (qdsSubSemigroup ℒ Λ s₂ u (localInclusion hX A * localInclusion hY B)))‖ ≤ b u := by
    intro u hu
    have hu0 : 0 ≤ u := hu.1
    have htu : 0 ≤ t - u := sub_nonneg.mpr hu.2
    let M_u := qdsSubSemigroup ℒ Λ s₂ u (localInclusion hX A * localInclusion hY B)
    have hM_u_norm : ‖M_u‖ ≤ ‖A‖ * ‖B‖ := by
      calc ‖M_u‖ ≤ ‖localInclusion hX A * localInclusion hY B‖ :=
            norm_qdsSubSemigroup_apply_le ℒ Λ s₂ hu0 _
        _ = ‖localInclusion hXY AB‖ := by rw [hAB_inc]
        _ ≤ ‖AB‖ := norm_localInclusion_le hXY AB
        _ ≤ ‖A‖ * ‖B‖ := hAB_norm
    have hs₂_sub : s₂ ⊆ Λ.powerset :=
      Finset.union_subset (Finset.powerset_mono.mpr hXr) (Finset.powerset_mono.mpr hYr)
    have hstep1 :
        ‖qdsSubSemigroup ℒ Λ Λ.powerset (t - u)
            ((subGen ℒ Λ Λ.powerset - subGen ℒ Λ s₂) M_u)‖ ≤
          ∑ Z ∈ D, if hZ : Z ⊆ Λ then ‖extendMap hZ (ℒ.L Z) M_u‖ else 0 :=
      (norm_qdsSubSemigroup_apply_le ℒ Λ Λ.powerset htu _).trans
        (norm_subGen_diff_apply_le ℒ hs₂_sub M_u)
    have hsplit_D :
        (∑ Z ∈ D, if hZ : Z ⊆ Λ then ‖extendMap hZ (ℒ.L Z) M_u‖ else 0) =
          (∑ Z ∈ S₁, if hZ : Z ⊆ Λ then ‖extendMap hZ (ℒ.L Z) M_u‖ else 0) +
            ∑ Z ∈ S₂, if hZ : Z ⊆ Λ then ‖extendMap hZ (ℒ.L Z) M_u‖ else 0 := by
      have h := Finset.sum_filter_add_sum_filter_not D
        (fun Z ↦ Disjoint Z (X ∪ Y)) (fun Z ↦ if hZ : Z ⊆ Λ then ‖extendMap hZ (ℒ.L Z) M_u‖ else 0)
      linarith
    have hS₁ : (∑ Z ∈ S₁, if hZ : Z ⊆ Λ then ‖extendMap hZ (ℒ.L Z) M_u‖ else 0) ≤
        ‖A‖ * ‖B‖ * fNormInteraction ℒ F * Ssum := by
      let S₁X := S₁.filter (fun Z ↦ ¬ Disjoint Z X)
      let S₁Y := S₁.filter (fun Z ↦ ¬ Disjoint Z Y)
      have hcov : S₁ ⊆ S₁X ∪ S₁Y := by
        intro Z hZ
        have hnd := (Finset.mem_filter.mp hZ).2
        rw [Finset.disjoint_union_right, not_and_or] at hnd
        exact Finset.mem_union.mpr (hnd.imp (fun h ↦ Finset.mem_filter.mpr ⟨hZ, h⟩)
          (fun h ↦ Finset.mem_filter.mpr ⟨hZ, h⟩))
      have hS₁_sum : ∑ Z ∈ S₁, ‖ℒ.L Z‖ ≤ ∑ Z ∈ S₁X, ‖ℒ.L Z‖ + ∑ Z ∈ S₁Y, ‖ℒ.L Z‖ :=
        (Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦ norm_nonneg _).trans
          (sum_union_le_of_nonneg fun _ _ ↦ norm_nonneg _)
      have hS₁X_bd : ∑ Z ∈ S₁X, ‖ℒ.L Z‖ ≤
          fNormInteraction ℒ F * ∑ x ∈ X, ∑ y ∈ Λ \ Xr, F (dist x y) := by
        refine sum_norm_L_of_inter_not_subset hF hfin
          (fun Z hZ ↦ (Finset.mem_sdiff.mp (Finset.mem_filter.mp
            (Finset.mem_filter.mp hZ).1).1).1)
          fun Z hZ ↦ ?_
        have hZ1 := (Finset.mem_filter.mp hZ).1
        have hZD := (Finset.mem_filter.mp hZ1).1
        have hndX := (Finset.mem_filter.mp hZ).2
        refine ⟨Finset.nonempty_iff_ne_empty.mpr
          (Finset.disjoint_iff_inter_eq_empty.not.mp hndX), fun hsub ↦ ?_⟩
        exact (Finset.mem_sdiff.mp hZD).2
          (Finset.mem_union_left _ (Finset.mem_powerset.mpr hsub))
      have hS₁Y_bd : ∑ Z ∈ S₁Y, ‖ℒ.L Z‖ ≤
          fNormInteraction ℒ F * ∑ y ∈ Y, ∑ x ∈ Λ \ Yr, F (dist x y) := by
        have h := sum_norm_L_of_inter_not_subset hF hfin (X := Y) (Λ := Λ) (r := r) (ℱ := S₁Y)
          (fun Z hZ ↦ (Finset.mem_sdiff.mp (Finset.mem_filter.mp
            (Finset.mem_filter.mp hZ).1).1).1)
          fun Z hZ ↦ ?_
        · refine h.trans_eq ?_
          congr 1
          exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by rw [dist_comm]
        · have hZ1 := (Finset.mem_filter.mp hZ).1
          have hZD := (Finset.mem_filter.mp hZ1).1
          have hndY := (Finset.mem_filter.mp hZ).2
          refine ⟨Finset.nonempty_iff_ne_empty.mpr
            (Finset.disjoint_iff_inter_eq_empty.not.mp hndY), fun hsub ↦ ?_⟩
          exact (Finset.mem_sdiff.mp hZD).2
            (Finset.mem_union_right _ (Finset.mem_powerset.mpr hsub))
      calc (∑ Z ∈ S₁, if hZ : Z ⊆ Λ then ‖extendMap hZ (ℒ.L Z) M_u‖ else 0)
          ≤ ∑ Z ∈ S₁, ‖A‖ * ‖B‖ * ‖ℒ.L Z‖ := by
            refine Finset.sum_le_sum fun Z hZ ↦ ?_
            have hZΛ : Z ⊆ Λ :=
              Finset.mem_powerset.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hZ).1).1
            simp only [hZΛ, ↓reduceDIte]
            exact (norm_extendMap_apply_le hZΛ (ℒ.L Z) M_u).trans
              ((mul_le_mul_of_nonneg_left hM_u_norm (norm_nonneg _)).trans_eq (by ring))
        _ = ‖A‖ * ‖B‖ * ∑ Z ∈ S₁, ‖ℒ.L Z‖ := (Finset.mul_sum _ _ _).symm
        _ ≤ ‖A‖ * ‖B‖ * (fNormInteraction ℒ F * Ssum) := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg A) (norm_nonneg B))
            dsimp [Ssum]; linarith
        _ = ‖A‖ * ‖B‖ * fNormInteraction ℒ F * Ssum := by ring
    have hS₂ : (∑ Z ∈ S₂, if hZ : Z ⊆ Λ then ‖extendMap hZ (ℒ.L Z) M_u‖ else 0) ≤
        ‖A‖ * ‖B‖ * fNormInteraction ℒ F *
          ((convConst (Γ := Γ) F + fNorm (Γ := Γ) F) / convConst (Γ := Γ) F) *
          Ssum * (Real.exp (v * u) - 1) := by
      have hterm : ∀ Z ∈ S₂, (if hZ : Z ⊆ Λ then ‖extendMap hZ (ℒ.L Z) M_u‖ else 0) ≤
          ‖A‖ * ‖B‖ / convConst (Γ := Γ) F * (Real.exp (v * u) - 1) *
            (‖ℒ.L Z‖ * ∑ x ∈ X, ∑ z ∈ Z, F (dist x z) +
              ‖ℒ.L Z‖ * ∑ y ∈ Y, ∑ z ∈ Z, F (dist y z)) := by
        intro Z hZ
        obtain ⟨hZD, hdisjZ⟩ := Finset.mem_filter.mp hZ
        have hZΛ : Z ⊆ Λ := Finset.mem_powerset.mp (Finset.mem_sdiff.mp hZD).1
        simp only [hZΛ, ↓reduceDIte]
        have hM' : M_u = qdsSemigroup ℒ' Λ u (localInclusion hXY AB) := by
          dsimp [M_u]; rw [hT'_eq u, hAB_inc]
        rw [hM']
        have hlrb := thm_NVZ_LRB hF hfin' hdisjZ.symm hXY hZΛ AB (ℒ.L Z) (ℒ.isCBZero Z) hu0
        have hv' : fNormInteraction ℒ' F * convConst (Γ := Γ) F * u ≤ v * u :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hfNorm' hCF_pos.le) hu0
        have hexp_le :
            Real.exp (fNormInteraction ℒ' F * convConst (Γ := Γ) F * u) - 1 ≤
              Real.exp (v * u) - 1 :=
          sub_le_sub_right (Real.exp_le_exp.mpr hv') 1
        have hexp_nn : 0 ≤ Real.exp (v * u) - 1 :=
          sub_nonneg.mpr (Real.one_le_exp (mul_nonneg
            (mul_nonneg (fNormInteraction_nonneg ℒ F) hCF_pos.le) hu0))
        have hsum_union :
            ∑ w ∈ X ∪ Y, ∑ z ∈ Z, F (dist w z) ≤
              (∑ x ∈ X, ∑ z ∈ Z, F (dist x z)) + ∑ y ∈ Y, ∑ z ∈ Z, F (dist y z) :=
          sum_union_le_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ (hF.pos dist_nonneg).le
        have hsum_nn : 0 ≤ ∑ w ∈ X ∪ Y, ∑ z ∈ Z, F (dist w z) :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ (hF.pos dist_nonneg).le
        calc ‖extendMap hZΛ (ℒ.L Z) (qdsSemigroup ℒ' Λ u (localInclusion hXY AB))‖
            ≤ ‖ℒ.L Z‖ * ‖AB‖ / convConst (Γ := Γ) F *
                (Real.exp (fNormInteraction ℒ' F * convConst (Γ := Γ) F * u) - 1) *
                ∑ w ∈ X ∪ Y, ∑ z ∈ Z, F (dist w z) := hlrb
          _ ≤ ‖ℒ.L Z‖ * (‖A‖ * ‖B‖) / convConst (Γ := Γ) F *
                (Real.exp (v * u) - 1) *
                ((∑ x ∈ X, ∑ z ∈ Z, F (dist x z)) + ∑ y ∈ Y, ∑ z ∈ Z, F (dist y z)) := by
              refine mul_le_mul ?_ hsum_union hsum_nn ?_
              · refine mul_le_mul
                  (div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hAB_norm (norm_nonneg _)) hCF_pos.le)
                  hexp_le
                  (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg
                    (mul_nonneg (fNormInteraction_nonneg ℒ' F) hCF_pos.le) hu0)))
                  (div_nonneg (mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _)
                    (norm_nonneg _))) hCF_pos.le)
              · exact mul_nonneg (div_nonneg (mul_nonneg (norm_nonneg _)
                  (mul_nonneg (norm_nonneg _) (norm_nonneg _))) hCF_pos.le) hexp_nn
          _ = ‖A‖ * ‖B‖ / convConst (Γ := Γ) F * (Real.exp (v * u) - 1) *
                (‖ℒ.L Z‖ * ∑ x ∈ X, ∑ z ∈ Z, F (dist x z) +
                  ‖ℒ.L Z‖ * ∑ y ∈ Y, ∑ z ∈ Z, F (dist y z)) := by ring
      have hS₂_sub : S₂ ⊆ Λ.powerset :=
        fun Z hZ ↦ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hZ).1).1
      have hS₂_X : ∀ Z ∈ S₂, Disjoint Z X ∧ ¬ Z ⊆ Xr := fun Z hZ ↦ by
        obtain ⟨hZD, hdisjZ⟩ := Finset.mem_filter.mp hZ
        refine ⟨(Finset.disjoint_union_right.mp hdisjZ).1, fun hsub ↦
          (Finset.mem_sdiff.mp hZD).2 (Finset.mem_union_left _ (Finset.mem_powerset.mpr hsub))⟩
      have hS₂_Y : ∀ Z ∈ S₂, Disjoint Z Y ∧ ¬ Z ⊆ Yr := fun Z hZ ↦ by
        obtain ⟨hZD, hdisjZ⟩ := Finset.mem_filter.mp hZ
        refine ⟨(Finset.disjoint_union_right.mp hdisjZ).2, fun hsub ↦
          (Finset.mem_sdiff.mp hZD).2 (Finset.mem_union_right _ (Finset.mem_powerset.mpr hsub))⟩
      have hfac_nn : 0 ≤ ‖A‖ * ‖B‖ / convConst (Γ := Γ) F * (Real.exp (v * u) - 1) :=
        mul_nonneg (div_nonneg (mul_nonneg (norm_nonneg A) (norm_nonneg B)) hCF_pos.le)
          (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg
            (mul_nonneg (fNormInteraction_nonneg ℒ F) hCF_pos.le) hu0)))
      calc (∑ Z ∈ S₂, if hZ : Z ⊆ Λ then ‖extendMap hZ (ℒ.L Z) M_u‖ else 0)
          ≤ ∑ Z ∈ S₂, ‖A‖ * ‖B‖ / convConst (Γ := Γ) F * (Real.exp (v * u) - 1) *
              (‖ℒ.L Z‖ * ∑ x ∈ X, ∑ z ∈ Z, F (dist x z) +
                ‖ℒ.L Z‖ * ∑ y ∈ Y, ∑ z ∈ Z, F (dist y z)) := Finset.sum_le_sum hterm
        _ = ‖A‖ * ‖B‖ / convConst (Γ := Γ) F * (Real.exp (v * u) - 1) *
              ((∑ x ∈ X, ∑ Z ∈ S₂, ‖ℒ.L Z‖ * ∑ z ∈ Z, F (dist x z)) +
                ∑ y ∈ Y, ∑ Z ∈ S₂, ‖ℒ.L Z‖ * ∑ z ∈ Z, F (dist y z)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
            congr 1
            congr 1
            · calc ∑ Z ∈ S₂, ‖ℒ.L Z‖ * ∑ x ∈ X, ∑ z ∈ Z, F (dist x z)
                  = ∑ Z ∈ S₂, ∑ x ∈ X, ‖ℒ.L Z‖ * ∑ z ∈ Z, F (dist x z) :=
                    Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
                _ = ∑ x ∈ X, ∑ Z ∈ S₂, ‖ℒ.L Z‖ * ∑ z ∈ Z, F (dist x z) := Finset.sum_comm
            · calc ∑ Z ∈ S₂, ‖ℒ.L Z‖ * ∑ y ∈ Y, ∑ z ∈ Z, F (dist y z)
                  = ∑ Z ∈ S₂, ∑ y ∈ Y, ‖ℒ.L Z‖ * ∑ z ∈ Z, F (dist y z) :=
                    Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
                _ = ∑ y ∈ Y, ∑ Z ∈ S₂, ‖ℒ.L Z‖ * ∑ z ∈ Z, F (dist y z) := Finset.sum_comm
        _ ≤ ‖A‖ * ‖B‖ / convConst (Γ := Γ) F * (Real.exp (v * u) - 1) *
              ((∑ x ∈ X, fNormInteraction ℒ F * (convConst (Γ := Γ) F + fNorm (Γ := Γ) F) *
                  ∑ y ∈ Λ \ Xr, F (dist x y)) +
                ∑ y ∈ Y, fNormInteraction ℒ F * (convConst (Γ := Γ) F + fNorm (Γ := Γ) F) *
                  ∑ x ∈ Λ \ Yr, F (dist x y)) := by
            refine mul_le_mul_of_nonneg_left (add_le_add
              (Finset.sum_le_sum fun _ _ ↦ lem_NOS_general hF hfin hS₂_sub hS₂_X)
              (Finset.sum_le_sum fun _ _ ↦
                (lem_NOS_general hF hfin hS₂_sub hS₂_Y).trans_eq
                  (by congr 1; exact Finset.sum_congr rfl fun x _ ↦ by rw [dist_comm])))
              hfac_nn
        _ = ‖A‖ * ‖B‖ * fNormInteraction ℒ F *
              ((convConst (Γ := Γ) F + fNorm (Γ := Γ) F) / convConst (Γ := Γ) F) *
              Ssum * (Real.exp (v * u) - 1) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]; dsimp [Ssum]; ring
    exact hstep1.trans (by rw [hsplit_D]; linarith)
  have hint_norm : IntervalIntegrable
      (fun u ↦ ‖qdsSubSemigroup ℒ Λ Λ.powerset (t - u)
        ((subGen ℒ Λ Λ.powerset - subGen ℒ Λ s₂)
          (qdsSubSemigroup ℒ Λ s₂ u (localInclusion hX A * localInclusion hY B)))‖) volume 0 t :=
    (continuous_duhamel_integrand ℒ Λ Λ.powerset s₂ t
      (localInclusion hX A * localInclusion hY B)).norm.intervalIntegrable 0 t
  have hint_b : IntervalIntegrable b volume 0 t := by
    have hcont : Continuous b := by
      dsimp [b]
      exact continuous_const.add
        (continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
          continuous_const))
    exact hcont.intervalIntegrable 0 t
  have hnorm_le : ‖∫ u in (0 : ℝ)..t,
        qdsSubSemigroup ℒ Λ Λ.powerset (t - u)
          ((subGen ℒ Λ Λ.powerset - subGen ℒ Λ s₂)
            (qdsSubSemigroup ℒ Λ s₂ u (localInclusion hX A * localInclusion hY B)))‖ ≤
      ∫ u in (0 : ℝ)..t, b u :=
    (intervalIntegral.norm_integral_le_integral_norm ht).trans
      (intervalIntegral.integral_mono_on ht hint_norm hint_b hpointwise)
  have hb_int : (∫ u in (0 : ℝ)..t, b u) =
      ‖A‖ * ‖B‖ * fNormInteraction ℒ F *
        (t + (convConst (Γ := Γ) F + fNorm (Γ := Γ) F) / convConst (Γ := Γ) F *
          ∫ s in (0 : ℝ)..t, (Real.exp (v * s) - 1)) * Ssum := by
    dsimp [b]
    have hce : IntervalIntegrable (fun u : ℝ ↦ Real.exp (v * u) - 1) volume 0 t :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
        continuous_const).intervalIntegrable 0 t
    rw [intervalIntegral.integral_add intervalIntegrable_const (hce.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, sub_zero, smul_eq_mul]
    ring
  exact hnorm_le.trans_eq hb_int

end StrictlyLocalApprox

end Papers.arxiv_2404_17577
