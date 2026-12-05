module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Grand-Clément, Nian Si, Shengbo
   Wang, "Dynamic Programming-Compatible Uncertainty Sets in Robust Markov Decision Processes",
   arXiv:2411.08435v1, https://arxiv.org/abs/2411.08435v1, DOI:
   https://doi.org/10.1287/moor.2024.0760. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.RobustMDP.Duality

/-!
# Example 3: Generalized Rectangular Model Not `(s + r)`-Rectangular

Formalization of Section 4.1.2 Example 3 (`\label{ex:part 2 generalization 2}`) and Figure 3
(`\label{fig:mixing r-rec s-rec part 2}`) of Julien Grand-Clément, Nian Si, and Shengbo Wang,
*Dynamic Programming–Compatible Uncertainty Sets in Robust Markov Decision Processes*
(`arXiv:2411.08435v1`, `moor_arxiv.tex`), proved under standard Lean
axioms over `PaperLib.Probability.Decision.RobustMDP.{Basic,Bellman,Compatibility,Duality}`.

## Main declarations

- Example 3 (`\label{ex:part 2 generalization 2}`):
  `Papers.arxiv_2411_08435.exGenRectKernel`, `Papers.arxiv_2411_08435.exGenRectReward`,
  `Papers.arxiv_2411_08435.exGenRectSet`,
  `Papers.arxiv_2411_08435.isGeneralizedRectangular_exGenRectSet`,
  `Papers.arxiv_2411_08435.hasWeakSSSP_exGenRectSet`,
  `Papers.arxiv_2411_08435.isWeaklySDPCompatible_exGenRectSet`,
  `Papers.arxiv_2411_08435.not_isSRectangular_exGenRectSet`,
  `Papers.arxiv_2411_08435.not_hasWeakSASSP_exGenRectSet`,
  `Papers.arxiv_2411_08435.exGenRectOptPolicy`,
  `Papers.arxiv_2411_08435.rmdpSOptValue_exGenRectSet_zero`,
  `Papers.arxiv_2411_08435.rmdpSAOptValue_exGenRectSet_zero`,
  `Papers.arxiv_2411_08435.optimal_stationaryPolicy_exGenRectSet_eq_half`,
  `Papers.arxiv_2411_08435.not_isWeaklySADPCompatible_exGenRectSet`,
  `Papers.arxiv_2411_08435.not_isRRectangular_exGenRectSet`,
  `Papers.arxiv_2411_08435.not_isGeneralizedRRectangular_exGenRectSet`,
  `Papers.arxiv_2411_08435.not_isSPlusRRectangular_exGenRectSet`.

## Source correspondence

Corresponds to `moor_arxiv.tex` Section 4.1.2 Example 3
(`\label{ex:part 2 generalization 2}`, `moor_arxiv.tex` lines 832–862).
-/

public section

namespace Papers.arxiv_2411_08435

open scoped BigOperators
open Finset ProbabilityTheory

/-! ### Private Compactness, Convexity, and Infimum Helpers -/

section PrivateHelpers

private lemma csInf_image_eq_of_forall_ge {α : Type*} {s : Set α} {f : α → ℝ} {v : ℝ}
    (hge : ∀ x ∈ s, v ≤ f x) (hatt : ∃ x ∈ s, f x = v) : sInf (f '' s) = v := by
  obtain ⟨x₀, hx₀, rfl⟩ := hatt
  exact le_antisymm (csInf_le ⟨f x₀, fun _ ⟨y, hy, h⟩ ↦ h ▸ hge y hy⟩ ⟨x₀, hx₀, rfl⟩)
    (le_csInf ⟨f x₀, x₀, hx₀, rfl⟩ fun _ ⟨y, hy, h⟩ ↦ h ▸ hge y hy)

private lemma isCompact_affine2 {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (K : ℝ → ℝ → E) (haff : ∀ ξ p, K ξ p = K 0 0 + ξ • (K 1 0 - K 0 0) + p • (K 0 1 - K 0 0)) :
    IsCompact {P | ∃ ξ ∈ Set.Icc (0 : ℝ) 1, ∃ p ∈ Set.Icc (0 : ℝ) 1, P = K ξ p} := by
  have heq : {P | ∃ ξ ∈ Set.Icc (0 : ℝ) 1, ∃ p ∈ Set.Icc (0 : ℝ) 1, P = K ξ p} =
      (fun xp : ℝ × ℝ ↦ K 0 0 + xp.1 • (K 1 0 - K 0 0) + xp.2 • (K 0 1 - K 0 0)) ''
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    ext P; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Prod.exists, ← haff]
    exact ⟨fun ⟨ξ, hξ, p, hp, hP⟩ ↦ ⟨ξ, p, ⟨hξ, hp⟩, hP.symm⟩,
      fun ⟨ξ, p, ⟨hξ, hp⟩, hP⟩ ↦ ⟨ξ, hξ, p, hp, hP.symm⟩⟩
  rw [heq]
  exact (isCompact_Icc.prod isCompact_Icc).image
    ((continuous_const.add (continuous_fst.smul continuous_const)).add
      (continuous_snd.smul continuous_const))

private lemma convex_affine2 {E : Type*} [AddCommGroup E] [Module ℝ E]
    (K : ℝ → ℝ → E) (haff : ∀ ξ p, K ξ p = K 0 0 + ξ • (K 1 0 - K 0 0) + p • (K 0 1 - K 0 0)) :
    Convex ℝ {P | ∃ ξ ∈ Set.Icc (0 : ℝ) 1, ∃ p ∈ Set.Icc (0 : ℝ) 1, P = K ξ p} := by
  rintro _ ⟨ξ₁, hξ₁, p₁, hp₁, rfl⟩ _ ⟨ξ₂, hξ₂, p₂, hp₂, rfl⟩ x y hx hy hxy
  refine ⟨x * ξ₁ + y * ξ₂, convex_Icc (0 : ℝ) 1 hξ₁ hξ₂ hx hy hxy,
    x * p₁ + y * p₂, convex_Icc (0 : ℝ) 1 hp₁ hp₂ hx hy hxy, ?_⟩
  calc x • K ξ₁ p₁ + y • K ξ₂ p₂
      = (x + y) • K 0 0 + (x * ξ₁ + y * ξ₂) • (K 1 0 - K 0 0) +
          (x * p₁ + y * p₂) • (K 0 1 - K 0 0) := by
          rw [haff ξ₁ p₁, haff ξ₂ p₂]; simp only [smul_add, smul_smul, add_smul]; abel
    _ = K (x * ξ₁ + y * ξ₂) (x * p₁ + y * p₂) := by rw [hxy, one_smul, ← haff]

end PrivateHelpers

/-! ### Example 3: Generalized Rectangular Model Not `(s + r)`-Rectangular -/

section ExampleThree

/-- Transition kernel for Example 3 (`\label{ex:part 2 generalization 2}`): 4 states (`0=a`,
`1=b`, `2=c`, `3=d`) and 3 actions (`0=a₁`, `1=a₂`, `2=a₃`), parametrized by `ξ, p ∈ [0, 1]`. -/
def exGenRectKernel (ξ p : ℝ) (s : Fin 4) (a : Fin 3) (s' : Fin 4) : ℝ :=
  if s = 0 then
    if a = 0 then (if s' = 1 then ξ else if s' = 2 then 1 - ξ else 0)
    else if a = 1 then (if s' = 1 then 1 - ξ else if s' = 2 then ξ else 0)
    else (if s' = 0 then p else if s' = 3 then 1 - p else 0)
  else if s = 1 then (if s' = 1 then 1 else 0)
  else if s = 2 then (if s' = 2 then 1 else 0)
  else if a = 2 then (if s' = 0 then p else if s' = 3 then 1 - p else 0)
  else (if s' = 3 then 1 else 0)

/-- Unfolding formula for `exGenRectKernel`. -/
lemma exGenRectKernel_def (ξ p : ℝ) : exGenRectKernel ξ p = fun s a s' ↦
    if s = 0 then
      if a = 0 then (if s' = 1 then ξ else if s' = 2 then 1 - ξ else 0)
      else if a = 1 then (if s' = 1 then 1 - ξ else if s' = 2 then ξ else 0)
      else (if s' = 0 then p else if s' = 3 then 1 - p else 0)
    else if s = 1 then (if s' = 1 then 1 else 0)
    else if s = 2 then (if s' = 2 then 1 else 0)
    else if a = 2 then (if s' = 0 then p else if s' = 3 then 1 - p else 0)
    else (if s' = 3 then 1 else 0) := by rfl

/-- Evaluation formula for `exGenRectKernel`. -/
@[simp, grind =] lemma exGenRectKernel_apply (ξ p : ℝ) (s : Fin 4) (a : Fin 3) (s' : Fin 4) :
    exGenRectKernel ξ p s a s' =
      if s = 0 then
        if a = 0 then (if s' = 1 then ξ else if s' = 2 then 1 - ξ else 0)
        else if a = 1 then (if s' = 1 then 1 - ξ else if s' = 2 then ξ else 0)
        else (if s' = 0 then p else if s' = 3 then 1 - p else 0)
      else if s = 1 then (if s' = 1 then 1 else 0)
      else if s = 2 then (if s' = 2 then 1 else 0)
      else if a = 2 then (if s' = 0 then p else if s' = 3 then 1 - p else 0)
      else (if s' = 3 then 1 else 0) := by rfl

/-- State-action reward for Example 3: `1` at state `1` (`b`) and `0` elsewhere. -/
def exGenRectReward (s : Fin 4) (_ : Fin 3) : ℝ := if s = 1 then 1 else 0

/-- Unfolding formula for `exGenRectReward`. -/
lemma exGenRectReward_def :
    exGenRectReward = fun (s : Fin 4) (_ : Fin 3) ↦ if s = 1 then 1 else 0 := by rfl

/-- Evaluation formula for `exGenRectReward`. -/
@[simp, grind =] lemma exGenRectReward_apply (s : Fin 4) (a : Fin 3) :
    exGenRectReward s a = if s = 1 then 1 else 0 := by rfl

/-- The generalized rectangular uncertainty set of Example 3. -/
def exGenRectSet : Set (Fin 4 → Fin 3 → Fin 4 → ℝ) :=
  {P | ∃ ξ ∈ Set.Icc (0 : ℝ) 1, ∃ p ∈ Set.Icc (0 : ℝ) 1, P = exGenRectKernel ξ p}

/-- Unfolding formula for `exGenRectSet`. -/
lemma exGenRectSet_def : exGenRectSet =
    {P | ∃ ξ ∈ Set.Icc (0 : ℝ) 1, ∃ p ∈ Set.Icc (0 : ℝ) 1, P = exGenRectKernel ξ p} := by rfl

/-- Membership characterization for `exGenRectSet`. -/
@[simp, grind =] lemma mem_exGenRectSet_iff {P : Fin 4 → Fin 3 → Fin 4 → ℝ} :
    P ∈ exGenRectSet ↔
      ∃ ξ ∈ Set.Icc (0 : ℝ) 1, ∃ p ∈ Set.Icc (0 : ℝ) 1, P = exGenRectKernel ξ p := by rfl

private lemma exGenRectKernel_affine (ξ p : ℝ) :
    exGenRectKernel ξ p = exGenRectKernel 0 0 + ξ • (exGenRectKernel 1 0 - exGenRectKernel 0 0) +
      p • (exGenRectKernel 0 1 - exGenRectKernel 0 0) := by
  ext s a s'; fin_cases s <;> fin_cases a <;> fin_cases s' <;> simp <;> ring

/-- For `ξ, p ∈ [0, 1]`, `exGenRectKernel ξ p` is a valid MDP transition kernel. -/
theorem isMDPTransitionKernel_exGenRectKernel {ξ p : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : IsMDPTransitionKernel (exGenRectKernel ξ p) :=
  isMDPTransitionKernel_iff_forall_isProbDist.mpr fun s a ↦ isProbDist_iff.mpr
    ⟨fun s' ↦ by fin_cases s <;> fin_cases a <;> fin_cases s' <;> simp <;> linarith,
      by fin_cases s <;> fin_cases a <;> simp [Fin.sum_univ_four]⟩

/-- Every kernel in `exGenRectSet` is a valid MDP transition kernel. -/
theorem isMDPKernelSet_exGenRectSet : IsMDPKernelSet exGenRectSet := by
  rintro _ ⟨ξ, ⟨hξ0, hξ1⟩, p, ⟨hp0, hp1⟩, rfl⟩
  exact isMDPTransitionKernel_exGenRectKernel hξ0 hξ1 hp0 hp1

/-- `exGenRectSet` is nonempty. -/
theorem nonempty_exGenRectSet : exGenRectSet.Nonempty :=
  ⟨exGenRectKernel 0 0, 0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩

/-- `exGenRectSet` is compact. -/
theorem isCompact_exGenRectSet : IsCompact exGenRectSet :=
  isCompact_affine2 exGenRectKernel exGenRectKernel_affine

/-- `exGenRectSet` is convex over `ℝ`. -/
theorem convex_exGenRectSet : Convex ℝ exGenRectSet :=
  convex_affine2 exGenRectKernel exGenRectKernel_affine

/-- Example 3: `exGenRectSet` is generalized rectangular with 4 factor sets. -/
theorem isGeneralizedRectangular_exGenRectSet : IsGeneralizedRectangular exGenRectSet := by
  let δ : Fin 4 → Fin 4 → ℝ := fun i s' ↦ if s' = i then 1 else 0
  let w₃ : ℝ → Fin 4 → ℝ := fun p s' ↦ if s' = 0 then p else if s' = 3 then 1 - p else 0
  let W : Fin 4 → Set (Fin 4 → ℝ) := fun i ↦
    if i = 0 then {δ 1} else if i = 1 then {δ 2} else if i = 2 then w₃ '' Set.Icc (0 : ℝ) 1
    else {δ 3}
  let u₀ : ℝ → Fin 3 → Fin 4 → ℝ := fun ξ a i ↦
    if a = 0 then (if i = 0 then ξ else if i = 1 then 1 - ξ else 0)
    else if a = 1 then (if i = 0 then 1 - ξ else if i = 1 then ξ else 0) else δ 2 i
  let u₃ : Fin 3 → Fin 4 → ℝ := fun a ↦ if a = 2 then δ 2 else δ 3
  let U : Fin 4 → Set (Fin 3 → Fin 4 → ℝ) := fun s ↦
    if s = 0 then u₀ '' Set.Icc (0 : ℝ) 1 else if s = 1 then {fun _ ↦ δ 0}
    else if s = 2 then {fun _ ↦ δ 1} else {u₃}
  refine ⟨4, by decide, W, U, fun i ↦ ?_, fun s ↦ ?_, ?_⟩
  · fin_cases i
    · exact ⟨Set.singleton_subset_iff.mpr (mem_probDistSet_iff.mpr (isProbDist_ite_eq 1)),
        isCompact_singleton⟩
    · exact ⟨Set.singleton_subset_iff.mpr (mem_probDistSet_iff.mpr (isProbDist_ite_eq 2)),
        isCompact_singleton⟩
    · exact ⟨fun _ ⟨p, ⟨hp0, hp1⟩, hp⟩ ↦ hp ▸ mem_probDistSet_iff.mpr (isProbDist_iff.mpr
          ⟨fun s' ↦ by fin_cases s' <;> simp [w₃] <;> linarith, by simp [w₃, Fin.sum_univ_four]⟩),
        isCompact_Icc.image (continuous_pi fun s' ↦ by dsimp only [w₃]; split_ifs <;> fun_prop)⟩
    · exact ⟨Set.singleton_subset_iff.mpr (mem_probDistSet_iff.mpr (isProbDist_ite_eq 3)),
        isCompact_singleton⟩
  · fin_cases s
    · exact ⟨fun _ ⟨ξ, ⟨hξ0, hξ1⟩, hξ⟩ a ↦ hξ ▸ isProbDist_iff.mpr ⟨fun i ↦ by
          fin_cases a <;> fin_cases i <;> simp [u₀, δ] <;> linarith,
          by fin_cases a <;> simp [u₀, δ, Fin.sum_univ_four]⟩,
        isCompact_Icc.image (continuous_pi fun a ↦ continuous_pi fun i ↦ by
          dsimp only [u₀, δ]; split_ifs <;> fun_prop)⟩
    · exact ⟨Set.singleton_subset_iff.mpr fun _ ↦ isProbDist_ite_eq 0, isCompact_singleton⟩
    · exact ⟨Set.singleton_subset_iff.mpr fun _ ↦ isProbDist_ite_eq 1, isCompact_singleton⟩
    · exact ⟨Set.singleton_subset_iff.mpr fun a ↦ by fin_cases a <;> exact isProbDist_ite_eq _,
        isCompact_singleton⟩
  · ext P; simp only [mem_exGenRectSet_iff, mem_genRectSet_iff, Set.mem_univ_pi]; constructor
    · rintro ⟨ξ, hξ, p, hp, rfl⟩
      let w : Fin 4 → Fin 4 → ℝ := fun i ↦
        if i = 0 then δ 1 else if i = 1 then δ 2 else if i = 2 then w₃ p else δ 3
      let u : Fin 4 → Fin 3 → Fin 4 → ℝ := fun s ↦
        if s = 0 then u₀ ξ else if s = 1 then (fun _ ↦ δ 0)
        else if s = 2 then (fun _ ↦ δ 1) else u₃
      refine ⟨w, fun i ↦ ?_, u, fun s ↦ ?_, fun s a s' ↦ ?_⟩
      · fin_cases i
        · simp [w, W]
        · simp [w, W]
        · change w₃ p ∈ w₃ '' Set.Icc (0 : ℝ) 1; exact ⟨p, hp, rfl⟩
        · simp [w, W]
      · fin_cases s
        · change u₀ ξ ∈ u₀ '' Set.Icc (0 : ℝ) 1; exact ⟨ξ, hξ, rfl⟩
        · simp [u, U]
        · simp [u, U]
        · simp [u, U]
      · fin_cases s <;> fin_cases a <;> fin_cases s' <;>
          simp [w, u, u₀, u₃, w₃, δ, Fin.sum_univ_four]
    · rintro ⟨w, hw, u, hu, hP⟩
      have hw0 : w 0 = δ 1 := by simpa [W] using hw 0
      have hw1 : w 1 = δ 2 := by simpa [W] using hw 1
      obtain ⟨p, hp, hw2⟩ := by simpa [W] using hw 2
      have hw3 : w 3 = δ 3 := by simpa [W] using hw 3
      obtain ⟨ξ, hξ, hu0⟩ := by simpa [U] using hu 0
      have hu1 : u 1 = fun _ ↦ δ 0 := by simpa [U] using hu 1
      have hu2 : u 2 = fun _ ↦ δ 1 := by simpa [U] using hu 2
      have hu3 : u 3 = u₃ := by simpa [U] using hu 3
      refine ⟨ξ, hξ, p, hp, ?_⟩
      ext s a s'; rw [hP s a s', Fin.sum_univ_four, hw0, hw1, ← hw2, hw3]
      rcases (by fin_cases s <;> simp : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) with
        rfl | rfl | rfl | rfl
      · rw [← hu0]; fin_cases a <;> fin_cases s' <;> simp [u₀, w₃, δ]
      · rw [hu1]; fin_cases a <;> fin_cases s' <;> simp [δ]
      · rw [hu2]; fin_cases a <;> fin_cases s' <;> simp [δ]
      · rw [hu3]; fin_cases a <;> fin_cases s' <;> simp [u₃, w₃, δ]

/-- Example 3: `exGenRectSet` satisfies weak `s`-SSP. -/
theorem hasWeakSSSP_exGenRectSet : HasWeakSSSP exGenRectSet :=
  isGeneralizedRectangular_exGenRectSet.hasWeakSSSP nonempty_exGenRectSet

/-- Example 3: `exGenRectSet` is weakly `s`-DP-compatible. -/
theorem isWeaklySDPCompatible_exGenRectSet : IsWeaklySDPCompatible exGenRectSet :=
  isGeneralizedRectangular_exGenRectSet.isWeaklySDPCompatible nonempty_exGenRectSet

/-- Example 3: `exGenRectSet` is not `s`-rectangular because `(0, 2)` and `(3, 2)` share `p`. -/
theorem not_isSRectangular_exGenRectSet : ¬ IsSRectangular exGenRectSet := by
  intro hrec
  let Pmix : Fin 4 → Fin 3 → Fin 4 → ℝ :=
    fun s ↦ if s = 0 then exGenRectKernel 0 0 0 else exGenRectKernel 0 1 s
  have hmem : Pmix ∈ sRectExt exGenRectSet := mem_sRectExt_iff.mpr fun s ↦ by
    by_cases hs : s = 0
    · subst hs; exact mem_sMarginal_iff.mpr ⟨exGenRectKernel 0 0,
        ⟨0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩, by simp [Pmix]⟩
    · exact mem_sMarginal_iff.mpr ⟨exGenRectKernel 0 1,
        ⟨0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, rfl⟩, by simp [Pmix, hs]⟩
  obtain ⟨ξ, _, p, _, heq⟩ := mem_exGenRectSet_iff.mp ((isSRectangular_iff_subset.mp hrec) hmem)
  have h0 := congrFun (congrFun (congrFun heq 0) 2) 0
  have h3 := congrFun (congrFun (congrFun heq 3) 2) 0
  simp [Pmix] at h0 h3; linarith

/-- Example 3: `exGenRectSet` does not satisfy weak `(s, a)`-SSP. -/
theorem not_hasWeakSASSP_exGenRectSet : ¬ HasWeakSASSP exGenRectSet := by
  intro hSSP
  obtain ⟨P, hP⟩ := hSSP (fun s' : Fin 4 ↦ if s' = 1 then 1 else 0)
  have h00 := mem_sArgMin_iff.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hP 0) 0)
  have h01 := mem_sArgMin_iff.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hP 0) 1)
  obtain ⟨ξ, ⟨hξ0, _⟩, p, _, rfl⟩ := mem_exGenRectSet_iff.mp h00.1
  have hle0 := h00.2 (exGenRectKernel 0 0)
    ⟨0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hle1 := h01.2 (exGenRectKernel 1 0)
    ⟨1, ⟨zero_le_one, le_rfl⟩, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  simp at hle0 hle1; linarith

private lemma rmdpNominalValue_exGenRectKernel_nonneg {π : Fin 4 → Fin 3 → ℝ}
    (hπ : IsStationaryPolicy π) {ξ p : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ rmdpNominalValue (stateActionReward exGenRectReward) (1 / 2) π (exGenRectKernel ξ p) := by
  have hKer := isMDPTransitionKernel_exGenRectKernel hξ0 hξ1 hp0 hp1
  refine le_rmdpNominalValue_of_le_op (stateActionReward exGenRectReward) hπ hKer
    (by norm_num) (by norm_num) fun s ↦ ?_
  rw [rmdpNominalBellmanOp_stateActionReward hKer]
  exact sum_nonneg fun a _ ↦ mul_nonneg (hπ.nonneg s a) (by fin_cases s <;> simp)

private lemma rmdpNominalValue_exGenRectKernel_one {π : Fin 4 → Fin 3 → ℝ}
    (hπ : IsStationaryPolicy π) {ξ p : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    rmdpNominalValue (stateActionReward exGenRectReward) (1 / 2) π (exGenRectKernel ξ p) 1 = 2 := by
  have hKer := isMDPTransitionKernel_exGenRectKernel hξ0 hξ1 hp0 hp1
  have hfix := congr_fun (rmdpNominalBellmanOp_rmdpNominalValue (stateActionReward exGenRectReward)
    hπ hKer (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)) 1
  rw [rmdpNominalBellmanOp_stateActionReward hKer] at hfix
  have hπ1 : π 1 0 + π 1 1 + π 1 2 = 1 := by simpa [Fin.sum_univ_three] using hπ.sum_eq_one 1
  simp only [Fin.sum_univ_three, Fin.sum_univ_four, exGenRectReward_apply, exGenRectKernel_apply,
    Fin.isValue] at hfix
  norm_num at hfix
  have hfact : (π 1 0 + π 1 1 + π 1 2) * (1 + 1 / 2 *
      rmdpNominalValue (stateActionReward exGenRectReward) (1 / 2) π (exGenRectKernel ξ p) 1) =
      rmdpNominalValue (stateActionReward exGenRectReward) (1 / 2) π (exGenRectKernel ξ p) 1 := by
    linarith
  rw [hπ1, one_mul] at hfact; linarith

/-- Lower bound on `rmdpNominalValue` at state `0` in Example 3 at `γ = 1 / 2`. -/
theorem rmdpNominalValue_exGenRectKernel_zero_ge {π : Fin 4 → Fin 3 → ℝ}
    (hπ : IsStationaryPolicy π) {ξ p : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    π 0 0 * ξ + π 0 1 * (1 - ξ) ≤
      rmdpNominalValue (stateActionReward exGenRectReward) (1 / 2) π (exGenRectKernel ξ p) 0 := by
  have hKer := isMDPTransitionKernel_exGenRectKernel hξ0 hξ1 hp0 hp1
  have hfix := congr_fun (rmdpNominalBellmanOp_rmdpNominalValue (stateActionReward exGenRectReward)
    hπ hKer (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)) 0
  rw [rmdpNominalBellmanOp_stateActionReward hKer] at hfix
  have h1 := rmdpNominalValue_exGenRectKernel_one hπ hξ0 hξ1 hp0 hp1
  have hnn := rmdpNominalValue_exGenRectKernel_nonneg hπ hξ0 hξ1 hp0 hp1
  let v := rmdpNominalValue (stateActionReward exGenRectReward) (1 / 2) π (exGenRectKernel ξ p)
  have ht0 : 0 ≤ π 0 0 * (1 / 2 * ((1 - ξ) * v 2)) :=
    mul_nonneg (hπ.nonneg 0 0) (mul_nonneg (by norm_num) (mul_nonneg (by linarith) (hnn 2)))
  have ht1 : 0 ≤ π 0 1 * (1 / 2 * (ξ * v 2)) :=
    mul_nonneg (hπ.nonneg 0 1) (mul_nonneg (by norm_num) (mul_nonneg hξ0 (hnn 2)))
  have ht2 : 0 ≤ π 0 2 * (1 / 2 * (p * v 0 + (1 - p) * v 3)) :=
    mul_nonneg (hπ.nonneg 0 2) (mul_nonneg (by norm_num)
      (add_nonneg (mul_nonneg hp0 (hnn 0)) (mul_nonneg (by linarith) (hnn 3))))
  simp only [Fin.sum_univ_three, Fin.sum_univ_four, exGenRectReward_apply, exGenRectKernel_apply,
    Fin.isValue] at hfix
  norm_num [h1] at hfix
  change _ ≤ v 0; linarith

/-- Closed-form nominal policy value for Example 3 at `p = 0` and `γ = 1 / 2`. -/
theorem rmdpNominalValue_exGenRectKernel_p_zero {π : Fin 4 → Fin 3 → ℝ}
    (hπ : IsStationaryPolicy π) {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) :
    rmdpNominalValue (stateActionReward exGenRectReward) (1 / 2) π (exGenRectKernel ξ 0) =
      fun s ↦ if s = 0 then π 0 0 * ξ + π 0 1 * (1 - ξ) else if s = 1 then 2 else 0 := by
  have hKer := isMDPTransitionKernel_exGenRectKernel hξ0 hξ1 le_rfl zero_le_one
  refine (eq_rmdpNominalValue_of_fixedPt (stateActionReward exGenRectReward) hπ hKer
    (by norm_num) (by norm_num) ?_).symm
  ext s; rw [rmdpNominalBellmanOp_stateActionReward hKer]
  have hπ1 : π 1 0 + π 1 1 + π 1 2 = 1 := by simpa [Fin.sum_univ_three] using hπ.sum_eq_one 1
  fin_cases s <;> simp [Fin.sum_univ_three, Fin.sum_univ_four] <;> linarith

/-- Exact worst-case `s`-value at state `0` in Example 3 at `γ = 1 / 2`: `min (π 0 0) (π 0 1)`.
-/
theorem sInf_rmdpNominalValue_exGenRectSet_zero {π : Fin 4 → Fin 3 → ℝ}
    (hπ : IsStationaryPolicy π) :
    sInf ((fun P ↦ rmdpNominalValue (stateActionReward exGenRectReward) (1 / 2) π P 0) ''
        exGenRectSet) = min (π 0 0) (π 0 1) := by
  refine csInf_image_eq_of_forall_ge ?_ ?_
  · rintro _ ⟨ξ, ⟨hξ0, hξ1⟩, p, ⟨hp0, hp1⟩, rfl⟩
    have hge := rmdpNominalValue_exGenRectKernel_zero_ge hπ hξ0 hξ1 hp0 hp1
    have hmin : min (π 0 0) (π 0 1) ≤ π 0 0 * ξ + π 0 1 * (1 - ξ) := by
      nlinarith [min_le_left (π 0 0) (π 0 1), min_le_right (π 0 0) (π 0 1)]
    exact hmin.trans hge
  · by_cases hle : π 0 0 ≤ π 0 1
    · refine ⟨exGenRectKernel 1 0, ⟨1, ⟨zero_le_one, le_rfl⟩, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩, ?_⟩
      rw [rmdpNominalValue_exGenRectKernel_p_zero hπ zero_le_one le_rfl]
      simp [min_eq_left hle]
    · refine ⟨exGenRectKernel 0 0, ⟨0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩, ?_⟩
      rw [rmdpNominalValue_exGenRectKernel_p_zero hπ le_rfl zero_le_one]
      simp [min_eq_right (le_of_not_ge hle)]

/-- Exact `s`-rectangular policy value at state `0` in Example 3 at `γ = 1 / 2`. -/
theorem rmdpSValue_exGenRectSet_zero {π : Fin 4 → Fin 3 → ℝ} (hπ : IsStationaryPolicy π) :
    rmdpSValue exGenRectSet (stateActionReward exGenRectReward) (1 / 2) π 0 =
      min (π 0 0) (π 0 1) := by
  let δ : Fin 4 → ℝ := fun s ↦ if s = 0 then 1 else 0
  have hcomp := isWeaklySDPCompatible_exGenRectSet π exGenRectReward (1 / 2) δ hπ
    (by norm_num) (by norm_num) (isProbDist_ite_eq 0)
  have hrhs : ((fun P ↦ ∑ s : Fin 4, δ s *
        rmdpNominalValue (stateActionReward exGenRectReward) (1 / 2) π P s) '' exGenRectSet) =
      ((fun P ↦ rmdpNominalValue (stateActionReward exGenRectReward) (1 / 2) π P 0) ''
        exGenRectSet) := by ext y; simp [δ]
  have hlhs : sInf ((fun P ↦ ∑ s : Fin 4, δ s *
        rmdpNominalValue (stateActionReward exGenRectReward) (1 / 2) π P s) '' exGenRectSet) =
      min (π 0 0) (π 0 1) := by
    rw [hrhs, sInf_rmdpNominalValue_exGenRectSet_zero hπ]
  have hrhs' : ∑ s : Fin 4, δ s *
        rmdpSValue exGenRectSet (stateActionReward exGenRectReward) (1 / 2) π s =
      rmdpSValue exGenRectSet (stateActionReward exGenRectReward) (1 / 2) π 0 := by simp [δ]
  rw [hlhs, hrhs'] at hcomp
  exact hcomp.symm

/-- Every deterministic stationary policy attains robust `s`-value `0` at state `0` in Example 3
at `γ = 1 / 2`. -/
theorem rmdpSValue_exGenRectSet_det_zero (d : Fin 4 → Fin 3) :
    rmdpSValue exGenRectSet (stateActionReward exGenRectReward) (1 / 2)
      (detStationaryPolicy d) 0 = 0 := by
  rw [rmdpSValue_exGenRectSet_zero (isStationaryPolicy_detStationaryPolicy d)]
  by_cases h0 : d 0 = 0
  · simp [detStationaryPolicy_apply, h0]
  · simp only [detStationaryPolicy_apply, h0, ↓reduceIte]
    exact min_eq_left (by split_ifs <;> norm_num)

/-- The randomized optimal stationary policy `a₁` (`1/2`), `a₂` (`1/2`), `a₃` (`0`) for Example 3.
-/
noncomputable def exGenRectOptPolicy : Fin 4 → Fin 3 → ℝ :=
  fun _ a ↦ if a = 2 then 0 else 1 / 2

/-- Unfolding formula for `exGenRectOptPolicy`. -/
lemma exGenRectOptPolicy_def :
    exGenRectOptPolicy = fun (_ : Fin 4) (a : Fin 3) ↦ if a = 2 then (0 : ℝ) else 1 / 2 := by
  rfl

/-- Evaluation formula for `exGenRectOptPolicy`. -/
@[simp, grind =] lemma exGenRectOptPolicy_apply (s : Fin 4) (a : Fin 3) :
    exGenRectOptPolicy s a = if a = 2 then 0 else 1 / 2 := by rfl

/-- `exGenRectOptPolicy` is a valid stationary policy. -/
theorem isStationaryPolicy_exGenRectOptPolicy : IsStationaryPolicy exGenRectOptPolicy := fun _ ↦
  isProbDist_iff.mpr ⟨fun a ↦ by fin_cases a <;> norm_num,
    by simp [Fin.sum_univ_three]; norm_num⟩

/-- `exGenRectOptPolicy` achieves robust `s`-value `1 / 2` at state `0` in Example 3. -/
theorem rmdpSValue_exGenRectOptPolicy_zero :
    rmdpSValue exGenRectSet (stateActionReward exGenRectReward) (1 / 2) exGenRectOptPolicy 0 =
      1 / 2 := by
  rw [rmdpSValue_exGenRectSet_zero isStationaryPolicy_exGenRectOptPolicy]; norm_num

/-- In Example 3 at `γ = 1 / 2`, `rmdpSOptValue` at state `0` equals `1 / 2`. -/
theorem rmdpSOptValue_exGenRectSet_zero :
    rmdpSOptValue exGenRectSet (stateActionReward exGenRectReward) (1 / 2) 0 = 1 / 2 := by
  obtain ⟨πstar, hπstar, _, hval, _⟩ := exists_stationary_rmdpSValue_eq_rmdpSOptValue
    nonempty_exGenRectSet isMDPKernelSet_exGenRectSet (stateActionReward exGenRectReward)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hle : rmdpSOptValue exGenRectSet (stateActionReward exGenRectReward) (1 / 2) 0 ≤ 1 / 2 := by
    rw [← hval, rmdpSValue_exGenRectSet_zero hπstar]
    have hsum : πstar 0 0 + πstar 0 1 + πstar 0 2 = 1 := by
      simpa [Fin.sum_univ_three] using hπstar.sum_eq_one 0
    have h2 : 0 ≤ πstar 0 2 := hπstar.nonneg 0 2
    linarith [min_le_left (πstar 0 0) (πstar 0 1), min_le_right (πstar 0 0) (πstar 0 1)]
  have hge :
      (1 / 2 : ℝ) ≤ rmdpSOptValue exGenRectSet (stateActionReward exGenRectReward) (1 / 2) 0 := by
    have hle' := rmdpSValue_le_rmdpSOptValue nonempty_exGenRectSet
      isMDPKernelSet_exGenRectSet (stateActionReward exGenRectReward)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      isStationaryPolicy_exGenRectOptPolicy 0
    rwa [rmdpSValue_exGenRectOptPolicy_zero] at hle'
  exact le_antisymm hle hge

/-- In Example 3 at `γ = 1 / 2`, `rmdpSAOptValue` at state `0` equals `0`. -/
theorem rmdpSAOptValue_exGenRectSet_zero :
    rmdpSAOptValue exGenRectSet (stateActionReward exGenRectReward) (1 / 2) 0 = 0 := by
  obtain ⟨dstar, _, hval, _⟩ := exists_det_rmdpSAValue_eq_rmdpSAOptValue
    nonempty_exGenRectSet isMDPKernelSet_exGenRectSet (stateActionReward exGenRectReward)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  rw [← hval, ← rmdpSValue_detStationaryPolicy_eq_rmdpSAValue, rmdpSValue_exGenRectSet_det_zero]

/-- In Example 3 at `γ = 1 / 2`, any stationary policy optimal from state `0` must satisfy
`π 0 0 = 1 / 2`, `π 0 1 = 1 / 2`, and `π 0 2 = 0`. -/
theorem optimal_stationaryPolicy_exGenRectSet_eq_half {π : Fin 4 → Fin 3 → ℝ}
    (hπ : IsStationaryPolicy π)
    (hopt : rmdpSValue exGenRectSet (stateActionReward exGenRectReward) (1 / 2) π 0 =
      rmdpSOptValue exGenRectSet (stateActionReward exGenRectReward) (1 / 2) 0) :
    π 0 0 = 1 / 2 ∧ π 0 1 = 1 / 2 ∧ π 0 2 = 0 := by
  rw [rmdpSValue_exGenRectSet_zero hπ, rmdpSOptValue_exGenRectSet_zero] at hopt
  have h1 : (1 / 2 : ℝ) ≤ π 0 0 := hopt ▸ min_le_left _ _
  have h2 : (1 / 2 : ℝ) ≤ π 0 1 := hopt ▸ min_le_right _ _
  have h3 : 0 ≤ π 0 2 := hπ.nonneg 0 2
  have hsum : π 0 0 + π 0 1 + π 0 2 = 1 := by
    simpa [Fin.sum_univ_three] using hπ.sum_eq_one 0
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Example 3: `exGenRectSet` is not weakly `(s, a)`-DP-compatible. -/
theorem not_isWeaklySADPCompatible_exGenRectSet : ¬ IsWeaklySADPCompatible exGenRectSet := by
  intro hCompat
  have heq := congr_fun (rmdpSAOptValue_eq_rmdpSOptValue_of_isWeaklySADPCompatible hCompat
    (isStateActionReward_stateActionReward exGenRectReward) (1 / 2)) 0
  rw [rmdpSAOptValue_exGenRectSet_zero, rmdpSOptValue_exGenRectSet_zero] at heq
  norm_num at heq

/-- Example 3: `exGenRectSet` is not `r`-rectangular. -/
theorem not_isRRectangular_exGenRectSet : ¬ IsRRectangular exGenRectSet := fun hrec ↦
  not_hasWeakSASSP_exGenRectSet (hrec.hasWeakSASSP nonempty_exGenRectSet isCompact_exGenRectSet)

/-- Example 3: `exGenRectSet` is not generalized `r`-rectangular. -/
theorem not_isGeneralizedRRectangular_exGenRectSet :
    ¬ IsGeneralizedRRectangular exGenRectSet := fun hrec ↦
  not_hasWeakSASSP_exGenRectSet (hrec.hasWeakSASSP nonempty_exGenRectSet)

/-- Example 3: `exGenRectSet` is not `(s + r)`-rectangular. -/
theorem not_isSPlusRRectangular_exGenRectSet : ¬ IsSPlusRRectangular exGenRectSet := by
  rintro ⟨S₁, M, r, hr, u, W, _, hu, hW, hPs_eq⟩
  have hnot_in : ∀ s₀ ∈ S₁, s₀ = 0 ∨ s₀ = 3 → False := fun s₀ hs₀ h03 ↦ by
    let Pmix : Fin 4 → Fin 3 → Fin 4 → ℝ :=
      fun s ↦ if s = s₀ then exGenRectKernel 0 0 s₀ else exGenRectKernel 0 1 s
    have hK00 := mem_sPlusRRectSet_iff.mp (hPs_eq ▸ mem_exGenRectSet_iff.mpr
      ⟨0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
    obtain ⟨hK01_1, w, hw, hK01_2⟩ := mem_sPlusRRectSet_iff.mp (hPs_eq ▸ mem_exGenRectSet_iff.mpr
      ⟨0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
    have hPmix : Pmix ∈ exGenRectSet := hPs_eq ▸ mem_sPlusRRectSet_iff.mpr ⟨fun s hs ↦ by
        by_cases hss : s = s₀
        · subst hss; simpa [Pmix] using hK00.1 s hs₀
        · simpa [Pmix, hss] using hK01_1 s hs,
      w, hw, fun s hs a s' ↦ by
        have hss : s ≠ s₀ := fun h ↦ hs (h ▸ hs₀)
        simpa [Pmix, hss] using hK01_2 s hs a s'⟩
    obtain ⟨ξ, _, p, _, heq⟩ := mem_exGenRectSet_iff.mp hPmix
    have e0 := congrFun (congrFun (congrFun heq 0) 2) 0
    have e3 := congrFun (congrFun (congrFun heq 3) 2) 0
    rcases h03 with rfl | rfl <;> simp [Pmix] at e0 e3 <;> linarith
  by_cases h0 : (0 : Fin 4) ∈ S₁
  · exact hnot_in 0 h0 (Or.inl rfl)
  · let V : Fin 4 → ℝ := fun s' ↦ if s' = 1 then 1 else 0
    have hP₀_sr := mem_sPlusRRectSet_iff.mp (hPs_eq ▸ mem_exGenRectSet_iff.mpr
      ⟨0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
    obtain ⟨w₀, hw₀, _⟩ := hP₀_sr.2
    have hexW : ∀ i : Fin r, ∃ wi ∈ W i, ∀ q ∈ W i, ∑ s', wi s' * V s' ≤ ∑ s', q s' * V s' :=
      fun i ↦ (hW i).2.exists_isMinOn ⟨w₀ i, hw₀ i trivial⟩
        (by fun_prop : Continuous (fun q : Fin 4 → ℝ ↦ ∑ s', q s' * V s')).continuousOn
    let wstar : Fin r → Fin 4 → ℝ := fun i ↦ (hexW i).choose
    classical
    let Pstar : Fin 4 → Fin 3 → Fin 4 → ℝ :=
      fun s ↦ if s ∈ S₁ then exGenRectKernel 0 0 s else fun a s' ↦ ∑ i, u s a i * wstar i s'
    have hPstar : Pstar ∈ exGenRectSet := hPs_eq ▸ mem_sPlusRRectSet_iff.mpr
      ⟨fun s hs ↦ by simpa [Pstar, hs] using hP₀_sr.1 s hs,
        wstar, fun i _ ↦ (hexW i).choose_spec.1, fun s hs a s' ↦ by simp [Pstar, hs]⟩
    have hmin0 : ∀ Q ∈ exGenRectSet, ∀ a : Fin 3,
        ∑ s', Pstar 0 a s' * V s' ≤ ∑ s', Q 0 a s' * V s' := fun Q hQ a ↦ by
      obtain ⟨_, w, hw, hw_eq⟩ := mem_sPlusRRectSet_iff.mp (hPs_eq ▸ hQ)
      have hcalc : ∀ w' : Fin r → Fin 4 → ℝ,
          ∑ s', (∑ i, u 0 a i * w' i s') * V s' = ∑ i, u 0 a i * ∑ s', w' i s' * V s' :=
        fun w' ↦ by
          simp_rw [sum_mul]; rw [sum_comm]
          exact sum_congr rfl fun i _ ↦ by rw [mul_sum]; exact sum_congr rfl fun s' _ ↦ by ring
      simp only [Pstar, h0, ↓reduceIte]
      rw [hcalc wstar, show (∑ s', Q 0 a s' * V s') = ∑ i, u 0 a i * ∑ s', w i s' * V s' by
        rw [← hcalc w]; exact sum_congr rfl fun s' _ ↦ by rw [hw_eq 0 h0 a s']]
      exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        ((hexW i).choose_spec.2 (w i) (hw i trivial)) ((hu 0 h0 a).nonneg i)
    obtain ⟨ξ, ⟨hξ0, _⟩, p, _, heq⟩ := mem_exGenRectSet_iff.mp hPstar
    have hle0 := hmin0 (exGenRectKernel 0 0)
      ⟨0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ 0
    have hle1 := hmin0 (exGenRectKernel 1 0)
      ⟨1, ⟨zero_le_one, le_rfl⟩, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ 1
    rw [heq] at hle0 hle1; simp [V] at hle0 hle1; linarith

end ExampleThree

end Papers.arxiv_2411_08435
