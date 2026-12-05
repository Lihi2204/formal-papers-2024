module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Blatt, Uta Freiberg, Vladimir
   Shikhman, "Mathematics of Family Planning in Talmud", arXiv:2408.09387 (v1),
   https://arxiv.org/abs/2408.09387. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09387.Expectations
public import Mathlib.Probability.ConditionalExpectation

/-!
# Mathematical Induction Proof of Theorem 1 (`arXiv:2408.09387v1`, Section 2.1)

This module formalizes Section 2.1 of the paper:
1. **Base step**: `B(0, 1, p) = p / (1 - p)`, `G(0, 1, p) = 1`, `r(0, 1, p) = p / (1 - p)`,
   and by gender-swap symmetry `r(1, 0, p) = p / (1 - p)`.
2. **Conditional expectation decomposition at `T = T_{n,k}`**: partitioning into
   `E₁ = {G_T ≥ k + 1}` (probability `p₁`, where `T_{n,k+1} = T`) and
   `E₂ = {G_T = k}` (probability `p₂`, where post-`T` births form an independent birth process
   requiring one additional girl with increments `(b₃, g₃) = (B(0, 1, p), G(0, 1, p))`):
   `B(n, k + 1, p) = p₁ b₁ + p₂ (b₂ + b₃)`, `B(n, k, p) = p₁ b₁ + p₂ b₂`,
   `G(n, k + 1, p) = p₁ g₁ + p₂ (g₂ + g₃)`, `G(n, k, p) = p₁ g₁ + p₂ g₂`.
3. **Induction step**: `r(n, k, p) = p / (1 - p) → r(n, k + 1, p) = p / (1 - p)` and,
   by gender symmetry, `r(n + 1, k, p) = p / (1 - p)`, establishing Theorem 1 for all
   `(n, k) ≠ (0, 0)`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2408_09387

section BaseCases

/-- Base case `(0, 1, p)` in Section 2.1: `B(0, 1, p) = ∑_{ℓ=1}^∞ ℓ p^ℓ (1 - p) = p / (1 - p)`. -/
theorem IsBirthProcess.expectedBoys_zero_one
    {Ω : Type*} {m0 : MeasurableSpace Ω} {p : ℝ} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess p ξ μ) :
    expectedBoys μ ξ 0 1 = p / (1 - p) := by
  rw [h.expectedBoys_eq_tsum (Or.inr Nat.one_ne_zero)]
  have hterm : ∀ ℓ : ℕ, boysStepPmf p 0 1 ℓ = ((ℓ : ℝ) * p ^ ℓ) * (1 - p) := by
    intro ℓ
    rw [boysStepPmf_def]
    simp
  simp_rw [hterm]
  have hp_abs : |p| < 1 := abs_lt.mpr ⟨by linarith [h.pos], h.lt_one⟩
  have hsum := hasSum_coe_mul_geometric_of_norm_lt_one (by rw [Real.norm_eq_abs]; exact hp_abs)
  rw [tsum_mul_right, hsum.tsum_eq]
  have h1p0 : 1 - p ≠ 0 := (sub_pos.mpr h.lt_one).ne'
  field_simp [h1p0]

/-- Base case `(0, 1, p)` in Section 2.1: `G(0, 1, p) = 1`. -/
theorem IsBirthProcess.expectedGirls_zero_one
    {Ω : Type*} {m0 : MeasurableSpace Ω} {p : ℝ} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess p ξ μ) :
    expectedGirls μ ξ 0 1 = 1 := by
  rw [h.expectedGirls_eq_tsum (Or.inr Nat.one_ne_zero)]
  have hterm : ∀ ℓ : ℕ, girlsStepPmf p 0 1 ℓ = p ^ ℓ * (1 - p) := by
    intro ℓ
    rw [girlsStepPmf_def]
    simp
  simp_rw [hterm]
  rw [tsum_mul_right, tsum_geometric_of_lt_one h.pos.le h.lt_one]
  have h1p0 : 1 - p ≠ 0 := (sub_pos.mpr h.lt_one).ne'
  exact inv_mul_cancel₀ h1p0

/-- Base case `(0, 1, p)` of Theorem 1 in Section 2.1: `r(0, 1, p) = p / (1 - p)`. -/
theorem IsBirthProcess.genderRatio_zero_one
    {Ω : Type*} {m0 : MeasurableSpace Ω} {p : ℝ} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess p ξ μ) :
    genderRatio μ ξ 0 1 = p / (1 - p) := by
  rw [genderRatio_def, h.expectedBoys_zero_one, h.expectedGirls_zero_one, div_one]

/-- Base case `(1, 0, p)` in Section 2.1: `B(1, 0, p) = 1`. -/
theorem IsBirthProcess.expectedBoys_one_zero
    {Ω : Type*} {m0 : MeasurableSpace Ω} {p : ℝ} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess p ξ μ) :
    expectedBoys μ ξ 1 0 = 1 := by
  rw [h.expectedBoys_eq_tsum (Or.inl Nat.one_ne_zero)]
  have hterm : ∀ ℓ : ℕ, boysStepPmf p 1 0 ℓ = p * (1 - p) ^ ℓ := by
    intro ℓ
    rw [boysStepPmf_def]
    simp
  simp_rw [hterm]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (sub_nonneg.mpr h.lt_one.le) (sub_lt_self 1 h.pos)]
  have hp0 : p ≠ 0 := h.pos.ne'
  have hsub : 1 - (1 - p) = p := by ring
  rw [hsub]
  exact mul_inv_cancel₀ hp0

/-- Base case `(1, 0, p)` in Section 2.1 (by gender symmetry): `G(1, 0, p) = (1 - p) / p`. -/
theorem IsBirthProcess.expectedGirls_one_zero
    {Ω : Type*} {m0 : MeasurableSpace Ω} {p : ℝ} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess p ξ μ) :
    expectedGirls μ ξ 1 0 = (1 - p) / p := by
  rw [h.expectedGirls_eq_expectedBoys_swap 1 0,
    (isBirthProcess_canonical (sub_pos.mpr h.lt_one) (sub_lt_self 1 h.pos)).expectedBoys_zero_one]
  ring

/-- Base case `(1, 0, p)` of Theorem 1 in Section 2.1: `r(1, 0, p) = p / (1 - p)`. -/
theorem IsBirthProcess.genderRatio_one_zero
    {Ω : Type*} {m0 : MeasurableSpace Ω} {p : ℝ} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess p ξ μ) :
    genderRatio μ ξ 1 0 = p / (1 - p) := by
  rw [genderRatio_def, h.expectedBoys_one_zero, h.expectedGirls_one_zero]
  have hp0 : p ≠ 0 := h.pos.ne'
  have h1p0 : 1 - p ≠ 0 := (sub_pos.mpr h.lt_one).ne'
  field_simp [hp0, h1p0]

end BaseCases

section PostStoppingShift

variable {Ω : Type*}

/-- The shifted birth sequence `j ↦ ξ (m + j)` after time `m`. -/
def shiftedSeq (ξ : ℕ → Ω → Bool) (m j : ℕ) (ω : Ω) : Bool :=
  ξ (m + j) ω

@[simp]
lemma shiftedSeq_apply (ξ : ℕ → Ω → Bool) (m j : ℕ) (ω : Ω) :
    shiftedSeq ξ m j ω = ξ (m + j) ω := by
  unfold shiftedSeq
  rfl

/-- If `ξ` is an i.i.d. `Bernoulli(p)` birth process, so is `shiftedSeq ξ m` for any `m : ℕ`. -/
theorem IsBirthProcess.isBirthProcess_shiftedSeq
    {m0 : MeasurableSpace Ω} {p : ℝ} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess p ξ μ) (m : ℕ) :
    IsBirthProcess p (shiftedSeq ξ m) μ :=
  h.precomp fun _ _ ↦ Nat.add_left_cancel

private lemma boysCount_add (ξ : ℕ → Ω → Bool) (m r : ℕ) (ω : Ω) :
    boysCount ξ (m + r) ω = boysCount ξ m ω + boysCount (shiftedSeq ξ m) r ω := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← Nat.add_assoc, boysCount_succ, ih, boysCount_succ, shiftedSeq_apply, Nat.add_assoc]

private lemma girlsCount_add (ξ : ℕ → Ω → Bool) (m r : ℕ) (ω : Ω) :
    girlsCount ξ (m + r) ω = girlsCount ξ m ω + girlsCount (shiftedSeq ξ m) r ω := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← Nat.add_assoc, girlsCount_succ, ih, girlsCount_succ, shiftedSeq_apply, Nat.add_assoc]

/-- Case 1 at time `T = T_{n,k}`: if `G_T ≥ k + 1`, then `T_{n,k+1} = T`. -/
private lemma familyStoppingTime_succ_eq_of_ge (ξ : ℕ → Ω → Bool) {n k m : ℕ} {ω : Ω}
    (hT : familyStoppingTime ξ n k ω = (m : ℕ∞)) (hG : k + 1 ≤ girlsCount ξ m ω) :
    familyStoppingTime ξ n (k + 1) ω = (m : ℕ∞) := by
  have hB : n ≤ boysCount ξ m ω :=
    (boysCount_and_girlsCount_of_familyStoppingTime_eq_coe hT).1
  refine le_antisymm ((familyStoppingTime_le_coe_iff ξ n (k + 1) m ω).mpr ⟨hB, hG⟩) ?_
  have hle : familyStoppingTime ξ n k ω ≤ familyStoppingTime ξ n (k + 1) ω := by
    rw [familyStoppingTime_def, familyStoppingTime_def]
    refine sInf_le_sInf fun t ht ↦ ?_
    cases t with
    | top => simp at ht
    | coe t =>
      rcases ht with ⟨m₀, hm₀, hB0, hG0⟩
      exact ⟨m₀, hm₀, hB0, Nat.le_of_succ_le hG0⟩
  rwa [hT] at hle

/-- Case 2 at time `T = T_{n,k}`: if `G_T = k`, then `T_{n,k+1} = T + T_{0,1}(shiftedSeq ξ m)`. -/
private lemma familyStoppingTime_succ_eq_add_of_eq (ξ : ℕ → Ω → Bool) {n k m : ℕ} {ω : Ω}
    (hT : familyStoppingTime ξ n k ω = (m : ℕ∞)) (hG : girlsCount ξ m ω = k) :
    familyStoppingTime ξ n (k + 1) ω =
      (m : ℕ∞) + familyStoppingTime (shiftedSeq ξ m) 0 1 ω := by
  have hB : n ≤ boysCount ξ m ω :=
    (boysCount_and_girlsCount_of_familyStoppingTime_eq_coe hT).1
  have hgt_m : ((m : ℕ∞) < familyStoppingTime ξ n (k + 1) ω) := by
    by_contra hle
    rw [not_lt, familyStoppingTime_le_coe_iff] at hle
    omega
  cases hpost : familyStoppingTime (shiftedSeq ξ m) 0 1 ω with
  | top =>
    rw [add_top]
    by_contra hne
    lift familyStoppingTime ξ n (k + 1) ω to ℕ using hne with t ht
    have hlt : m < t := Nat.cast_lt.mp hgt_m
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hlt.le
    have hsat := (familyStoppingTime_le_coe_iff ξ n (k + 1) (m + r) ω).mp (ht ▸ le_rfl)
    rw [girlsCount_add, hG] at hsat
    have hpost_le : familyStoppingTime (shiftedSeq ξ m) 0 1 ω ≤ (r : ℕ∞) :=
      (familyStoppingTime_le_coe_iff (shiftedSeq ξ m) 0 1 r ω).mpr ⟨Nat.zero_le _, by omega⟩
    rw [hpost] at hpost_le
    simp at hpost_le
  | coe r =>
    norm_cast
    refine le_antisymm ?_ ?_
    · rw [familyStoppingTime_le_coe_iff]
      have hpost_sat := (familyStoppingTime_le_coe_iff (shiftedSeq ξ m) 0 1 r ω).mp
        (hpost ▸ le_rfl)
      rw [boysCount_add, girlsCount_add, hG]
      exact ⟨le_trans hB (Nat.le_add_right _ _), by omega⟩
    · by_contra hlt
      rw [not_le] at hlt
      have hm_lt : m < m + r := Nat.cast_lt.mp (lt_of_lt_of_le hgt_m (by exact_mod_cast hlt.le))
      have hle_pred : familyStoppingTime ξ n (k + 1) ω ≤ ((m + r - 1 : ℕ) : ℕ∞) := by
        cases hval : familyStoppingTime ξ n (k + 1) ω with
        | top => rw [hval] at hlt; simp at hlt
        | coe t =>
          rw [hval] at hlt
          have ht : t < m + r := Nat.cast_lt.mp hlt
          exact Nat.cast_le.mpr (by omega)
      have heq_sub : m + (r - 1) = m + r - 1 := by omega
      rw [← heq_sub, familyStoppingTime_le_coe_iff, girlsCount_add, hG] at hle_pred
      have hpost_le : familyStoppingTime (shiftedSeq ξ m) 0 1 ω ≤ ((r - 1 : ℕ) : ℕ∞) :=
        (familyStoppingTime_le_coe_iff (shiftedSeq ξ m) 0 1 (r - 1) ω).mpr
          ⟨Nat.zero_le _, by omega⟩
      rw [hpost] at hpost_le
      have hr1 : r ≤ r - 1 := Nat.cast_le.mp hpost_le
      have hr0 : r = 0 := by omega
      subst hr0
      have hsat0 := (familyStoppingTime_le_coe_iff (shiftedSeq ξ m) 0 1 0 ω).mp
        (hpost ▸ le_rfl)
      simp at hsat0

/-- The tail σ-algebra `⨆ i ≥ m, σ(ξ i)` is independent of `birthFiltration ξ h.measurable m`. -/
private lemma indep_tail_birthFiltration
    {m0 : MeasurableSpace Ω} {p : ℝ} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess p ξ μ) (m : ℕ) :
    Indep (⨆ (i : ℕ) (_ : m ≤ i), MeasurableSpace.comap (ξ i) inferInstance)
      (birthFiltration ξ h.measurable m) μ := by
  have hind := indep_iSup_of_disjoint (fun i ↦ (h.measurable i).comap_le) h.iIndepFun
    (S := Set.Ici m) (T := {i : ℕ | i < m}) (by
      rw [Set.disjoint_left]
      intro i hi1 hi2
      simp only [Set.mem_Ici, Set.mem_ofPred_eq] at hi1 hi2
      omega)
  refine indep_of_indep_of_le_right hind ?_
  refine birthFiltration_le ξ h.measurable m _ fun i him ↦ ?_
  exact le_iSup₂_of_le i (show i ∈ {j : ℕ | j < m} from him) le_rfl

private lemma measurable_shiftedSeq_tail (ξ : ℕ → Ω → Bool) (m j : ℕ) :
    Measurable[⨆ (i : ℕ) (_ : m ≤ i), MeasurableSpace.comap (ξ i) inferInstance]
      (shiftedSeq ξ m j) := by
  refine (comap_measurable (ξ (m + j))).mono ?_ le_rfl
  exact le_iSup₂_of_le (m + j) (Nat.le_add_right m j) le_rfl

private lemma measurable_eval_nat_real
    {m' : MeasurableSpace Ω}
    {f : ℕ → Ω → ℕ} (hf : ∀ t : ℕ, Measurable[m'] (f t))
    {τ : Ω → ℕ} (hτ : Measurable[m'] τ) :
    Measurable[m'] (fun ω ↦ (f (τ ω) ω : ℝ)) := by
  refine measurable_from_top.comp fun s _ ↦ ?_
  have hpre : (fun ω ↦ f (τ ω) ω) ⁻¹' s = ⋃ t : ℕ, {ω | τ ω = t} ∩ f t ⁻¹' s := by
    ext ω
    simp
  rw [hpre]
  exact MeasurableSet.iUnion fun t ↦
    (measurableSet_eq_fun hτ measurable_const).inter (hf t .of_discrete)

end PostStoppingShift

section InductionDecomposition

/-- The Case 1 event `{T_{n,k} < ∞ ∧ k + 1 ≤ G_{T_{n,k}}}` where the `(n, k + 1, p)`-rule
is already satisfied at time `T = T_{n,k}` (Section 2.1, line 394). -/
def ruleSuccAlreadyEvent {Ω : Type*} (ξ : ℕ → Ω → Bool) (n k : ℕ) : Set Ω :=
  {ω | familyStoppingTime ξ n k ω ≠ ⊤ ∧
    k + 1 ≤ girlsCount ξ (familyStoppingTime ξ n k ω).toNat ω}

/-- The Case 2 event `{T_{n,k} < ∞ ∧ G_{T_{n,k}} = k}` where one additional girl is still
needed after time `T = T_{n,k}` (Section 2.1, line 394). -/
def ruleSuccWaitEvent {Ω : Type*} (ξ : ℕ → Ω → Bool) (n k : ℕ) : Set Ω :=
  {ω | familyStoppingTime ξ n k ω ≠ ⊤ ∧
    girlsCount ξ (familyStoppingTime ξ n k ω).toNat ω = k}

private lemma measurableSet_familyStoppingTime_eq_coe
    {Ω : Type*} {m0 : MeasurableSpace Ω} (ξ : ℕ → Ω → Bool)
    (hξ : ∀ i, Measurable (ξ i)) (n k m : ℕ) :
    MeasurableSet[birthFiltration ξ hξ m] {ω | familyStoppingTime ξ n k ω = (m : ℕ∞)} := by
  have hτ := isStoppingTime_familyStoppingTime ξ hξ n k
  cases m with
  | zero =>
    have heq : {ω | familyStoppingTime ξ n k ω = ((0 : ℕ) : ℕ∞)} =
        {ω | familyStoppingTime ξ n k ω ≤ ((0 : ℕ) : ℕ∞)} := by
      ext ω
      simp
    rw [heq]
    exact hτ 0
  | succ m =>
    have heq : {ω | familyStoppingTime ξ n k ω = ((m + 1 : ℕ) : ℕ∞)} =
        {ω | familyStoppingTime ξ n k ω ≤ ((m + 1 : ℕ) : ℕ∞)} \
        {ω | familyStoppingTime ξ n k ω ≤ (m : ℕ∞)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_le]
      constructor
      · intro h; rw [h]; exact ⟨le_rfl, Nat.cast_lt.mpr (Nat.lt_succ_self m)⟩
      · rintro ⟨h1, h2⟩
        cases hval : familyStoppingTime ξ n k ω with
        | top => rw [hval] at h1; simp at h1
        | coe t =>
          rw [hval] at h1 h2
          have ht1 : t ≤ m + 1 := Nat.cast_le.mp h1
          have ht2 : m < t := Nat.cast_lt.mp h2
          have : t = m + 1 := by omega
          rw [this]
    rw [heq]
    exact (hτ (m + 1)).diff ((birthFiltration ξ hξ).mono (Nat.le_succ m) _ (hτ m))

private lemma measurableSet_ruleSuccSlice
    {Ω : Type*} {m0 : MeasurableSpace Ω} (ξ : ℕ → Ω → Bool)
    (hξ : ∀ i, Measurable (ξ i)) (n k m : ℕ) :
    MeasurableSet[birthFiltration ξ hξ m]
      {ω | familyStoppingTime ξ n k ω = (m : ℕ∞) ∧ girlsCount ξ m ω = k} := by
  have h1 := measurableSet_familyStoppingTime_eq_coe ξ hξ n k m
  have h2 : MeasurableSet[birthFiltration ξ hξ m] {ω | girlsCount ξ m ω = k} :=
    measurableSet_eq_fun (measurable_birthFiltration_girlsCount ξ hξ m) measurable_const
  exact h1.inter h2

private lemma measurableSet_ruleSuccAlreadyEvent
    {Ω : Type*} {m0 : MeasurableSpace Ω} (ξ : ℕ → Ω → Bool)
    (hξ : ∀ i, Measurable (ξ i)) (n k : ℕ) :
    MeasurableSet (ruleSuccAlreadyEvent ξ n k) := by
  have hunion : ruleSuccAlreadyEvent ξ n k = ⋃ m : ℕ,
      {ω | familyStoppingTime ξ n k ω = (m : ℕ∞) ∧ k + 1 ≤ girlsCount ξ m ω} := by
    ext ω
    simp only [ruleSuccAlreadyEvent, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨hne, hG⟩
      lift familyStoppingTime ξ n k ω to ℕ using hne with m hm
      exact ⟨m, rfl, by simpa using hG⟩
    · rintro ⟨m, hm, hG⟩
      refine ⟨by rw [hm]; exact ENat.natCast_ne_top m, ?_⟩
      simpa [hm] using hG
  rw [hunion]
  refine MeasurableSet.iUnion fun m ↦ ?_
  have h1 := (birthFiltration ξ hξ).le m _ (measurableSet_familyStoppingTime_eq_coe ξ hξ n k m)
  have h2 : MeasurableSet {ω | k + 1 ≤ girlsCount ξ m ω} :=
    measurableSet_le measurable_const (measurable_girlsCount ξ hξ m)
  exact h1.inter h2

private lemma measurableSet_ruleSuccWaitEvent
    {Ω : Type*} {m0 : MeasurableSpace Ω} (ξ : ℕ → Ω → Bool)
    (hξ : ∀ i, Measurable (ξ i)) (n k : ℕ) :
    MeasurableSet (ruleSuccWaitEvent ξ n k) := by
  have hunion : ruleSuccWaitEvent ξ n k = ⋃ m : ℕ,
      {ω | familyStoppingTime ξ n k ω = (m : ℕ∞) ∧ girlsCount ξ m ω = k} := by
    ext ω
    simp only [ruleSuccWaitEvent, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨hne, hG⟩
      lift familyStoppingTime ξ n k ω to ℕ using hne with m hm
      exact ⟨m, rfl, by simpa using hG⟩
    · rintro ⟨m, hm, hG⟩
      refine ⟨by rw [hm]; exact ENat.natCast_ne_top m, ?_⟩
      simpa [hm] using hG
  rw [hunion]
  exact MeasurableSet.iUnion fun m ↦
    (birthFiltration ξ hξ).le m _ (measurableSet_ruleSuccSlice ξ hξ n k m)

/-- **Exact conditional expectation decomposition in Section 2.1 (lines 398–404)**:
at `T = T_{n,k}`, with `p₁ = ℙ(G_T ≥ k + 1)`, `p₂ = ℙ(G_T = k)`, conditional expectations
`(b₁, g₁)` on `{G_T ≥ k + 1}` and `(b₂, g₂)` on `{G_T = k}`, and post-`T` independent
waiting expectations `b₃ = B(0, 1, p)` and `g₃ = G(0, 1, p)`:
- `B(n, k + 1, p) = p₁ b₁ + p₂ (b₂ + b₃)` and `B(n, k, p) = p₁ b₁ + p₂ b₂`,
- `G(n, k + 1, p) = p₁ g₁ + p₂ (g₂ + g₃)` and `G(n, k, p) = p₁ g₁ + p₂ g₂`. -/
theorem IsBirthProcess.expected_succ_girl_decomposition
    {Ω : Type*} {m0 : MeasurableSpace Ω} {p : ℝ} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess p ξ μ) (n k : ℕ) :
    let E₁ := ruleSuccAlreadyEvent ξ n k
    let E₂ := ruleSuccWaitEvent ξ n k
    let p₁ := μ.real E₁
    let p₂ := μ.real E₂
    let b₁ := p₁⁻¹ * ∫ ω in E₁, (boysCount ξ (familyStoppingTime ξ n k ω).toNat ω : ℝ) ∂μ
    let g₁ := p₁⁻¹ * ∫ ω in E₁, (girlsCount ξ (familyStoppingTime ξ n k ω).toNat ω : ℝ) ∂μ
    let b₂ := p₂⁻¹ * ∫ ω in E₂, (boysCount ξ (familyStoppingTime ξ n k ω).toNat ω : ℝ) ∂μ
    let g₂ := p₂⁻¹ * ∫ ω in E₂, (girlsCount ξ (familyStoppingTime ξ n k ω).toNat ω : ℝ) ∂μ
    let b₃ := expectedBoys μ ξ 0 1
    let g₃ := expectedGirls μ ξ 0 1
    expectedBoys μ ξ n (k + 1) = p₁ * b₁ + p₂ * (b₂ + b₃) ∧
    expectedBoys μ ξ n k = p₁ * b₁ + p₂ * b₂ ∧
    expectedGirls μ ξ n (k + 1) = p₁ * g₁ + p₂ * (g₂ + g₃) ∧
    expectedGirls μ ξ n k = p₁ * g₁ + p₂ * g₂ := by
  intro E₁ E₂ p₁ p₂ b₁ g₁ b₂ g₂ b₃ g₃
  have : IsProbabilityMeasure μ := h.isProbabilityMeasure
  have hmE₁ : MeasurableSet E₁ := measurableSet_ruleSuccAlreadyEvent ξ h.measurable n k
  have hmE₂ : MeasurableSet E₂ := measurableSet_ruleSuccWaitEvent ξ h.measurable n k
  have hdisj_E : Disjoint E₁ E₂ := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    dsimp [E₁, E₂, ruleSuccAlreadyEvent, ruleSuccWaitEvent] at h1 h2
    omega
  have hunion_ae : E₁ ∪ E₂ =ᵐ[μ] Set.univ := by
    filter_upwards [h.ae_familyStoppingTime_ne_top n k] with ω hne
    simp only [Set.mem_union, E₁, E₂, ruleSuccAlreadyEvent, ruleSuccWaitEvent,
      Set.mem_ofPred_eq, Set.mem_univ]
    lift familyStoppingTime ξ n k ω to ℕ using hne with m hm
    have hG := (boysCount_and_girlsCount_of_familyStoppingTime_eq_coe hm.symm).2
    simp only [ENat.toNat_natCast, ENat.natCast_ne_top, ne_eq, not_false_eq_true, true_and,
      iff_true]
    omega
  have hmul_cancel : ∀ (S : Set Ω) (f : Ω → ℝ), μ.real S * ((μ.real S)⁻¹ * ∫ ω in S, f ω ∂μ) =
      ∫ ω in S, f ω ∂μ := by
    intro S f
    by_cases hp : μ.real S = 0
    · have hμ0 : μ S = 0 := (measureReal_eq_zero_iff).mp hp
      rw [hp, zero_mul, setIntegral_measure_zero f hμ0]
    · rw [← mul_assoc, mul_inv_cancel₀ hp, one_mul]
  have hp₁b₁ : p₁ * b₁ = ∫ ω in E₁, (boysCount ξ (familyStoppingTime ξ n k ω).toNat ω : ℝ) ∂μ :=
    hmul_cancel E₁ _
  have hp₁g₁ : p₁ * g₁ = ∫ ω in E₁, (girlsCount ξ (familyStoppingTime ξ n k ω).toNat ω : ℝ) ∂μ :=
    hmul_cancel E₁ _
  have hp₂b₂ : p₂ * b₂ = ∫ ω in E₂, (boysCount ξ (familyStoppingTime ξ n k ω).toNat ω : ℝ) ∂μ :=
    hmul_cancel E₂ _
  have hp₂g₂ : p₂ * g₂ = ∫ ω in E₂, (girlsCount ξ (familyStoppingTime ξ n k ω).toNat ω : ℝ) ∂μ :=
    hmul_cancel E₂ _
  have hsplit_int : ∀ (f : Ω → ℝ), Integrable f μ →
      (∫ ω, f ω ∂μ) = (∫ ω in E₁, f ω ∂μ) + (∫ ω in E₂, f ω ∂μ) := by
    intro f hf
    rw [← setIntegral_univ, ← setIntegral_congr_set hunion_ae,
      setIntegral_union hdisj_E hmE₂ hf.integrableOn hf.integrableOn]
  have hB_nk : expectedBoys μ ξ n k = p₁ * b₁ + p₂ * b₂ := by
    rw [expectedBoys_def, hsplit_int _ (h.integrable_boysCount_stopped n k), hp₁b₁, hp₂b₂]
  have hG_nk : expectedGirls μ ξ n k = p₁ * g₁ + p₂ * g₂ := by
    rw [expectedGirls_def, hsplit_int _ (h.integrable_girlsCount_stopped n k), hp₁g₁, hp₂g₂]
  have hE₁_boys : (∫ ω in E₁, (boysCount ξ (familyStoppingTime ξ n (k + 1) ω).toNat ω : ℝ) ∂μ) =
      p₁ * b₁ := by
    rw [hp₁b₁]
    refine setIntegral_congr_fun hmE₁ fun ω hω ↦ ?_
    dsimp [E₁, ruleSuccAlreadyEvent] at hω
    lift familyStoppingTime ξ n k ω to ℕ using hω.1 with m hm
    have hT1 := familyStoppingTime_succ_eq_of_ge ξ hm.symm (by simpa using hω.2)
    rw [hT1]
  have hE₁_girls : (∫ ω in E₁, (girlsCount ξ (familyStoppingTime ξ n (k + 1) ω).toNat ω : ℝ) ∂μ) =
      p₁ * g₁ := by
    rw [hp₁g₁]
    refine setIntegral_congr_fun hmE₁ fun ω hω ↦ ?_
    dsimp [E₁, ruleSuccAlreadyEvent] at hω
    lift familyStoppingTime ξ n k ω to ℕ using hω.1 with m hm
    have hT1 := familyStoppingTime_succ_eq_of_ge ξ hm.symm (by simpa using hω.2)
    rw [hT1]
  let A : ℕ → Set Ω :=
    fun m ↦ {ω | familyStoppingTime ξ n k ω = (m : ℕ∞) ∧ girlsCount ξ m ω = k}
  have hmA_filt : ∀ m : ℕ, MeasurableSet[birthFiltration ξ h.measurable m] (A m) :=
    measurableSet_ruleSuccSlice ξ h.measurable n k
  have hmA : ∀ m : ℕ, MeasurableSet (A m) := fun m ↦
    (birthFiltration ξ h.measurable).le m _ (hmA_filt m)
  have hdisjA : Pairwise fun m₁ m₂ ↦ Disjoint (A m₁) (A m₂) := by
    intro m₁ m₂ hne
    rw [Set.disjoint_left]
    intro ω h1 h2
    dsimp [A] at h1 h2
    have hcast : ((m₁ : ℕ∞) = (m₂ : ℕ∞)) := h1.1.symm.trans h2.1
    exact hne (ENat.natCast_inj.mp hcast)
  have hE₂_union : E₂ = ⋃ m : ℕ, A m := by
    ext ω
    simp only [E₂, ruleSuccWaitEvent, A, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨hne, hG⟩
      lift familyStoppingTime ξ n k ω to ℕ using hne with m hm
      exact ⟨m, rfl, by simpa using hG⟩
    · rintro ⟨m, hm, hG⟩
      refine ⟨by rw [hm]; exact ENat.natCast_ne_top m, ?_⟩
      simpa [hm] using hG
  have hp₂_sum : HasSum (fun m : ℕ ↦ μ.real (A m)) p₂ := by
    have hmeas_union : μ E₂ = ∑' m : ℕ, μ (A m) := by
      rw [hE₂_union, measure_iUnion hdisjA hmA]
    have hsumm : Summable (fun m : ℕ ↦ μ.real (A m)) :=
      ENNReal.summable_toReal (by rw [← hmeas_union]; exact measure_ne_top μ E₂)
    have htsum : (∑' m : ℕ, μ.real (A m)) = p₂ := by
      dsimp [p₂]
      simp only [measureReal_def]
      rw [hmeas_union, ENNReal.tsum_toReal_eq (fun m ↦ measure_ne_top μ (A m))]
    exact htsum ▸ hsumm.hasSum
  have hslice_boys : ∀ m : ℕ,
      (∫ ω in A m, (boysCount ξ (familyStoppingTime ξ n (k + 1) ω).toNat ω : ℝ) ∂μ) =
        (∫ ω in A m, (boysCount ξ (familyStoppingTime ξ n k ω).toNat ω : ℝ) ∂μ) +
          μ.real (A m) * b₃ := by
    intro m
    let m_tail : MeasurableSpace Ω :=
      ⨆ (i : ℕ) (_ : m ≤ i), MeasurableSpace.comap (ξ i) inferInstance
    have hle_tail_m0 : m_tail ≤ m0 := iSup₂_le fun i _ ↦ (h.measurable i).comap_le
    let Bpost : Ω → ℝ := fun ω ↦
      (boysCount (shiftedSeq ξ m) (familyStoppingTime (shiftedSeq ξ m) 0 1 ω).toNat ω : ℝ)
    have hae_add : ∀ᵐ ω ∂(μ.restrict (A m)),
        (boysCount ξ (familyStoppingTime ξ n (k + 1) ω).toNat ω : ℝ) =
        (boysCount ξ (familyStoppingTime ξ n k ω).toNat ω : ℝ) + Bpost ω := by
      have hae_post := (h.isBirthProcess_shiftedSeq m).ae_familyStoppingTime_ne_top 0 1
      rw [ae_restrict_iff' (hmA m)]
      filter_upwards [hae_post] with ω hpost hωA
      dsimp [A] at hωA
      have hT1 := familyStoppingTime_succ_eq_add_of_eq ξ hωA.1 hωA.2
      lift familyStoppingTime (shiftedSeq ξ m) 0 1 ω to ℕ using hpost with r hr
      dsimp [Bpost]
      rw [hT1, hωA.1, ← hr, ← Nat.cast_add, ENat.toNat_natCast, ENat.toNat_natCast,
        ENat.toNat_natCast, boysCount_add, Nat.cast_add]
    rw [setIntegral_congr_ae (hmA m) (by
      rw [ae_restrict_iff' (hmA m)] at hae_add; exact hae_add),
      integral_add (h.integrable_boysCount_stopped n k).integrableOn
        ((h.isBirthProcess_shiftedSeq m).integrable_boysCount_stopped 0 1).integrableOn]
    congr 1
    have hmeas_tail_B : Measurable[m_tail] Bpost :=
      measurable_eval_nat_real
        (measurable_boysCount (shiftedSeq ξ m) (measurable_shiftedSeq_tail ξ m))
        (measurable_familyStoppingTime_toNat (shiftedSeq ξ m)
          (measurable_shiftedSeq_tail ξ m) 0 1)
    have hmeas_Bpost : StronglyMeasurable[MeasurableSpace.comap Bpost inferInstance] Bpost :=
      (comap_measurable Bpost).stronglyMeasurable
    have hint_Bpost : Integrable Bpost μ :=
      (h.isBirthProcess_shiftedSeq m).integrable_boysCount_stopped 0 1
    have hle_Bpost : MeasurableSpace.comap Bpost inferInstance ≤ m0 :=
      le_trans hmeas_tail_B.comap_le hle_tail_m0
    have hindep_Bpost : Indep (MeasurableSpace.comap Bpost inferInstance)
        (birthFiltration ξ h.measurable m) μ :=
      indep_of_indep_of_le_left (indep_tail_birthFiltration h m) hmeas_tail_B.comap_le
    have hce := MeasureTheory.condExp_indep_eq hle_Bpost
      ((birthFiltration ξ h.measurable).le m) hmeas_Bpost hindep_Bpost
    rw [← setIntegral_condExp ((birthFiltration ξ h.measurable).le m) hint_Bpost (hmA_filt m),
      setIntegral_congr_ae (hmA m) (hce.mono fun ω hω _ ↦ hω),
      setIntegral_const, smul_eq_mul]
    congr 1
    have hmean : (∫ ω, Bpost ω ∂μ) = b₃ := by
      have heq_b3 : b₃ = expectedBoys μ (shiftedSeq ξ m) 0 1 := by
        dsimp [b₃]
        rw [h.expectedBoys_zero_one, (h.isBirthProcess_shiftedSeq m).expectedBoys_zero_one]
      rw [heq_b3, expectedBoys_def]
    exact hmean
  have hslice_girls : ∀ m : ℕ,
      (∫ ω in A m, (girlsCount ξ (familyStoppingTime ξ n (k + 1) ω).toNat ω : ℝ) ∂μ) =
        (∫ ω in A m, (girlsCount ξ (familyStoppingTime ξ n k ω).toNat ω : ℝ) ∂μ) +
          μ.real (A m) * g₃ := by
    intro m
    let m_tail : MeasurableSpace Ω :=
      ⨆ (i : ℕ) (_ : m ≤ i), MeasurableSpace.comap (ξ i) inferInstance
    have hle_tail_m0 : m_tail ≤ m0 := iSup₂_le fun i _ ↦ (h.measurable i).comap_le
    let Gpost : Ω → ℝ := fun ω ↦
      (girlsCount (shiftedSeq ξ m) (familyStoppingTime (shiftedSeq ξ m) 0 1 ω).toNat ω : ℝ)
    have hae_add : ∀ᵐ ω ∂(μ.restrict (A m)),
        (girlsCount ξ (familyStoppingTime ξ n (k + 1) ω).toNat ω : ℝ) =
        (girlsCount ξ (familyStoppingTime ξ n k ω).toNat ω : ℝ) + Gpost ω := by
      have hae_post := (h.isBirthProcess_shiftedSeq m).ae_familyStoppingTime_ne_top 0 1
      rw [ae_restrict_iff' (hmA m)]
      filter_upwards [hae_post] with ω hpost hωA
      dsimp [A] at hωA
      have hT1 := familyStoppingTime_succ_eq_add_of_eq ξ hωA.1 hωA.2
      lift familyStoppingTime (shiftedSeq ξ m) 0 1 ω to ℕ using hpost with r hr
      dsimp [Gpost]
      rw [hT1, hωA.1, ← hr, ← Nat.cast_add, ENat.toNat_natCast, ENat.toNat_natCast,
        ENat.toNat_natCast, girlsCount_add, Nat.cast_add]
    rw [setIntegral_congr_ae (hmA m) (by
      rw [ae_restrict_iff' (hmA m)] at hae_add; exact hae_add),
      integral_add (h.integrable_girlsCount_stopped n k).integrableOn
        ((h.isBirthProcess_shiftedSeq m).integrable_girlsCount_stopped 0 1).integrableOn]
    congr 1
    have hmeas_tail_G : Measurable[m_tail] Gpost :=
      measurable_eval_nat_real
        (measurable_girlsCount (shiftedSeq ξ m) (measurable_shiftedSeq_tail ξ m))
        (measurable_familyStoppingTime_toNat (shiftedSeq ξ m)
          (measurable_shiftedSeq_tail ξ m) 0 1)
    have hmeas_Gpost : StronglyMeasurable[MeasurableSpace.comap Gpost inferInstance] Gpost :=
      (comap_measurable Gpost).stronglyMeasurable
    have hint_Gpost : Integrable Gpost μ :=
      (h.isBirthProcess_shiftedSeq m).integrable_girlsCount_stopped 0 1
    have hle_Gpost : MeasurableSpace.comap Gpost inferInstance ≤ m0 :=
      le_trans hmeas_tail_G.comap_le hle_tail_m0
    have hindep_Gpost : Indep (MeasurableSpace.comap Gpost inferInstance)
        (birthFiltration ξ h.measurable m) μ :=
      indep_of_indep_of_le_left (indep_tail_birthFiltration h m) hmeas_tail_G.comap_le
    have hce := MeasureTheory.condExp_indep_eq hle_Gpost
      ((birthFiltration ξ h.measurable).le m) hmeas_Gpost hindep_Gpost
    rw [← setIntegral_condExp ((birthFiltration ξ h.measurable).le m) hint_Gpost (hmA_filt m),
      setIntegral_congr_ae (hmA m) (hce.mono fun ω hω _ ↦ hω),
      setIntegral_const, smul_eq_mul]
    congr 1
    have hmean : (∫ ω, Gpost ω ∂μ) = g₃ := by
      have heq_g3 : g₃ = expectedGirls μ (shiftedSeq ξ m) 0 1 := by
        dsimp [g₃]
        rw [h.expectedGirls_zero_one, (h.isBirthProcess_shiftedSeq m).expectedGirls_zero_one]
      rw [heq_g3, expectedGirls_def]
    exact hmean
  have hE₂_boys : (∫ ω in E₂, (boysCount ξ (familyStoppingTime ξ n (k + 1) ω).toNat ω : ℝ) ∂μ) =
      p₂ * (b₂ + b₃) := by
    have hsum1 := hasSum_integral_iUnion hmA hdisjA
      (h.integrable_boysCount_stopped n (k + 1)).integrableOn
    have hsum2 := hasSum_integral_iUnion hmA hdisjA
      (h.integrable_boysCount_stopped n k).integrableOn
    have hsum3 := hp₂_sum.mul_right b₃
    have hsum_tot := hsum2.add hsum3
    have heq_terms : (fun m ↦ ∫ ω in A m,
        (boysCount ξ (familyStoppingTime ξ n (k + 1) ω).toNat ω : ℝ) ∂μ) =
        (fun m ↦ (∫ ω in A m, (boysCount ξ (familyStoppingTime ξ n k ω).toNat ω : ℝ) ∂μ) +
          μ.real (A m) * b₃) := funext hslice_boys
    rw [heq_terms] at hsum1
    have huniq := hsum1.unique hsum_tot
    rw [hE₂_union, huniq, ← hE₂_union, ← hp₂b₂, mul_add]
  have hE₂_girls : (∫ ω in E₂, (girlsCount ξ (familyStoppingTime ξ n (k + 1) ω).toNat ω : ℝ) ∂μ) =
      p₂ * (g₂ + g₃) := by
    have hsum1 := hasSum_integral_iUnion hmA hdisjA
      (h.integrable_girlsCount_stopped n (k + 1)).integrableOn
    have hsum2 := hasSum_integral_iUnion hmA hdisjA
      (h.integrable_girlsCount_stopped n k).integrableOn
    have hsum3 := hp₂_sum.mul_right g₃
    have hsum_tot := hsum2.add hsum3
    have heq_terms : (fun m ↦ ∫ ω in A m,
        (girlsCount ξ (familyStoppingTime ξ n (k + 1) ω).toNat ω : ℝ) ∂μ) =
        (fun m ↦ (∫ ω in A m, (girlsCount ξ (familyStoppingTime ξ n k ω).toNat ω : ℝ) ∂μ) +
          μ.real (A m) * g₃) := funext hslice_girls
    rw [heq_terms] at hsum1
    have huniq := hsum1.unique hsum_tot
    rw [hE₂_union, huniq, ← hE₂_union, ← hp₂g₂, mul_add]
  refine ⟨?_, hB_nk, ?_, hG_nk⟩
  · rw [expectedBoys_def, hsplit_int _ (h.integrable_boysCount_stopped n (k + 1)),
      hE₁_boys, hE₂_boys]
  · rw [expectedGirls_def, hsplit_int _ (h.integrable_girlsCount_stopped n (k + 1)),
      hE₁_girls, hE₂_girls]

/-- Induction step `(n, k) → (n, k + 1)` in Section 2.1 (lines 405–417):
if `(n, k) ≠ (0, 0)` and `r(n, k, p) = p / (1 - p)`, then `r(n, k + 1, p) = p / (1 - p)`. -/
theorem IsBirthProcess.genderRatio_step_right
    {Ω : Type*} {m0 : MeasurableSpace Ω} {p : ℝ} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess p ξ μ) {n k : ℕ} (hnk : n ≠ 0 ∨ k ≠ 0)
    (ih : genderRatio μ ξ n k = p / (1 - p)) :
    genderRatio μ ξ n (k + 1) = p / (1 - p) := by
  obtain ⟨hB1, hB0, hG1, hG0⟩ := h.expected_succ_girl_decomposition n k
  have h1p0 : 1 - p ≠ 0 := (sub_pos.mpr h.lt_one).ne'
  have hG_pos : expectedGirls μ ξ n k ≠ 0 := (h.expectedGirls_pos hnk).ne'
  have hG1_pos : expectedGirls μ ξ n (k + 1) ≠ 0 :=
    (h.expectedGirls_pos (Or.inr (Nat.succ_ne_zero k))).ne'
  have hih_cross : expectedBoys μ ξ n k * (1 - p) = p * expectedGirls μ ξ n k := by
    rw [genderRatio_def, div_eq_div_iff hG_pos h1p0] at ih
    exact ih
  have hb3g3 : expectedBoys μ ξ 0 1 * (1 - p) = p * expectedGirls μ ξ 0 1 := by
    rw [h.expectedBoys_zero_one, h.expectedGirls_zero_one, mul_one, div_mul_cancel₀ _ h1p0]
  rw [genderRatio_def, div_eq_div_iff hG1_pos h1p0, hB1, hG1]
  rw [hB0, hG0] at hih_cross
  linear_combination hih_cross + μ.real (ruleSuccWaitEvent ξ n k) * hb3g3

/-- Symmetric induction step `(n, k) → (n + 1, k)` in Section 2.1 (line 390):
if `(n, k) ≠ (0, 0)` and `r(n, k, p) = p / (1 - p)`, then `r(n + 1, k, p) = p / (1 - p)`. -/
theorem IsBirthProcess.genderRatio_step_left
    {Ω : Type*} {m0 : MeasurableSpace Ω} {p : ℝ} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess p ξ μ) {n k : ℕ} (hnk : n ≠ 0 ∨ k ≠ 0)
    (ih : genderRatio μ ξ n k = p / (1 - p)) :
    genderRatio μ ξ (n + 1) k = p / (1 - p) := by
  let hswap := isBirthProcess_canonical (sub_pos.mpr h.lt_one) (sub_lt_self 1 h.pos)
  have hp0 : p ≠ 0 := h.pos.ne'
  have h1p0 : 1 - p ≠ 0 := (sub_pos.mpr h.lt_one).ne'
  have hsub : 1 - (1 - p) = p := by ring
  have hswap_kn : genderRatio
      (canonicalBirthMeasure (1 - p) (sub_nonneg.mpr h.lt_one.le) (sub_le_self 1 h.pos.le))
      canonicalBirthSeq k n = (1 - p) / (1 - (1 - p)) := by
    rw [hsub]
    have hB_swap := h.expectedGirls_eq_expectedBoys_swap n k
    have hG_swap := hswap.expectedGirls_eq_expectedBoys_swap k n
    have hsub_meas : (canonicalBirthMeasure (1 - (1 - p))
        (sub_nonneg.mpr (sub_lt_self 1 h.pos).le)
        (sub_le_self 1 (sub_pos.mpr h.lt_one).le)) =
        canonicalBirthMeasure p h.pos.le h.lt_one.le := by
      congr 1
    rw [hsub_meas] at hG_swap
    have hB_can : expectedBoys μ ξ n k =
        expectedBoys (canonicalBirthMeasure p h.pos.le h.lt_one.le) canonicalBirthSeq n k := by
      rw [h.expectedBoys_eq_tsum hnk,
        (isBirthProcess_canonical h.pos h.lt_one).expectedBoys_eq_tsum hnk]
    rw [genderRatio_def, div_eq_div_iff
      ((hswap.expectedGirls_pos hnk.symm).ne') hp0, hG_swap, ← hB_can, ← hB_swap]
    rw [genderRatio_def, div_eq_div_iff ((h.expectedGirls_pos hnk).ne') h1p0] at ih
    linarith
  have hswap_step := hswap.genderRatio_step_right hnk.symm hswap_kn
  rw [hsub] at hswap_step
  have hB1_swap := h.expectedGirls_eq_expectedBoys_swap (n + 1) k
  have hG1_swap := hswap.expectedGirls_eq_expectedBoys_swap k (n + 1)
  have hsub_meas : (canonicalBirthMeasure (1 - (1 - p))
      (sub_nonneg.mpr (sub_lt_self 1 h.pos).le)
      (sub_le_self 1 (sub_pos.mpr h.lt_one).le)) =
      canonicalBirthMeasure p h.pos.le h.lt_one.le := by
    congr 1
  rw [hsub_meas] at hG1_swap
  have hB1_can : expectedBoys μ ξ (n + 1) k =
      expectedBoys (canonicalBirthMeasure p h.pos.le h.lt_one.le) canonicalBirthSeq (n + 1) k := by
    rw [h.expectedBoys_eq_tsum (Or.inl (Nat.succ_ne_zero n)),
      (isBirthProcess_canonical h.pos h.lt_one).expectedBoys_eq_tsum (Or.inl (Nat.succ_ne_zero n))]
  rw [genderRatio_def, div_eq_div_iff
    ((h.expectedGirls_pos (Or.inl (Nat.succ_ne_zero n))).ne') h1p0]
  rw [genderRatio_def, div_eq_div_iff
    ((hswap.expectedGirls_pos (Or.inr (Nat.succ_ne_zero n))).ne') hp0,
    hG1_swap, ← hB1_can, ← hB1_swap] at hswap_step
  linarith

/-- **Theorem 1 by mathematical induction (Section 2.1)**:
for any family planning `(n, k, p)`-rule with `p ∈ (0, 1)` and `(n, k) ≠ (0, 0)`,
`r(n, k, p) = p / (1 - p)`. -/
theorem IsBirthProcess.genderRatio_eq_of_induction
    {Ω : Type*} {m0 : MeasurableSpace Ω} {p : ℝ} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess p ξ μ) {n k : ℕ} (hnk : n ≠ 0 ∨ k ≠ 0) :
    genderRatio μ ξ n k = p / (1 - p) := by
  induction n generalizing k with
  | zero =>
    have hk : k ≠ 0 := hnk.resolve_left (not_not.mpr rfl)
    clear hnk
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    induction k' with
    | zero => exact h.genderRatio_zero_one
    | succ k' ih =>
      exact h.genderRatio_step_right (Or.inr (Nat.succ_ne_zero k')) (ih (Nat.succ_ne_zero k'))
  | succ n ih_n =>
    clear hnk
    have h0 : genderRatio μ ξ (n + 1) 0 = p / (1 - p) := by
      cases n with
      | zero => exact h.genderRatio_one_zero
      | succ n' =>
        exact h.genderRatio_step_left (Or.inl (Nat.succ_ne_zero n'))
          (ih_n (Or.inl (Nat.succ_ne_zero n')))
    clear ih_n
    induction k with
    | zero => exact h0
    | succ k ih_k =>
      exact h.genderRatio_step_right (Or.inl (Nat.succ_ne_zero n)) ih_k

end InductionDecomposition

end Papers.arxiv_2408_09387
