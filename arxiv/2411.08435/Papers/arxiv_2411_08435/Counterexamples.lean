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

public import PaperLib.Probability.Decision.RobustMDP.Compatibility

/-!
# Counterexample for Strong Duality (Appendix E)

Formalization of Appendix E (`\label{app:counterexample strong duality}`, Proposition 5
`\label{prop:duality gap}`, Figure 6 `\label{fig:counterexample strong duality}`) of Julien
Grand-Clément, Nian Si, and Shengbo Wang, *Dynamic Programming–Compatible Uncertainty Sets in
Robust Markov Decision Processes* (`arXiv:2411.08435v1`,
`moor_arxiv.tex`), proved under standard Lean axioms over
`PaperLib.Probability.Decision.RobustMDP.{Basic,Bellman,Compatibility}`.

## Main declarations

- Appendix E strong-duality counterexample (`Fin 8`, `Fin 2`, `γ = 1 / 2`):
  `Papers.arxiv_2411_08435.dualityGapKernel`, `Papers.arxiv_2411_08435.dualityGapReward`,
  `Papers.arxiv_2411_08435.dualityGapUncertaintySet`,
  `Papers.arxiv_2411_08435.dualityGapPolicy`,
  `Papers.arxiv_2411_08435.dualityGapNormalizedReturn`,
  `Papers.arxiv_2411_08435.rmdpNominalValue_dualityGap`,
  `Papers.arxiv_2411_08435.dualityGapNormalizedReturn_eq`,
  `Papers.arxiv_2411_08435.sInf_dualityGapNormalizedReturn_eq`,
  `Papers.arxiv_2411_08435.dualityGap_normalized_maximin_eq`,
  `Papers.arxiv_2411_08435.dualityGap_normalized_minimax_eq`,
  `Papers.arxiv_2411_08435.dualityGap_normalized_maximin_lt_minimax`,
  `Papers.arxiv_2411_08435.dualityGap_maximin_eq`,
  `Papers.arxiv_2411_08435.dualityGap_minimax_eq`,
  `Papers.arxiv_2411_08435.dualityGap_maximin_lt_minimax`,
  `Papers.arxiv_2411_08435.literalFig6Reward`,
  `Papers.arxiv_2411_08435.rmdpNominalValue_literalFig6`,
  `Papers.arxiv_2411_08435.literalFig6_maximin_eq`,
  `Papers.arxiv_2411_08435.literalFig6_minimax_eq`,
  `Papers.arxiv_2411_08435.literalFig6_strong_duality_holds`,
  `Papers.arxiv_2411_08435.not_hasWeakSSSP_dualityGapUncertaintySet`,
  `Papers.arxiv_2411_08435.not_isWeaklySDPCompatible_dualityGapUncertaintySet`,
  `Papers.arxiv_2411_08435.not_isStronglySDPCompatible_dualityGapUncertaintySet`,
  `Papers.arxiv_2411_08435.not_isSRectangular_dualityGapUncertaintySet`.

## Source correspondence

Corresponds to `moor_arxiv.tex` Appendix E
(`\label{app:counterexample strong duality}`), Figure 6
(`\label{fig:counterexample strong duality}`), and Proposition 5 (`\label{prop:duality gap}`,
`moor_arxiv.tex` lines 1064–1106).

## Formalization notes

1. In Appendix E Figure 6 (`figures/counterexample_duality_gap_{a1,a2}.pdf`), the arc `e → f` is
   labeled `1; 1` (reward `1`) instead of `1; 0` (reward `0`), which would cancel the `ξ(1 - ξ)`
   concavity term and collapse both maximin and minimax to `5 / 16` (`5 / 32` normalized), as
   verified by `literalFig6_strong_duality_holds`. Reward `1` at `d` and `g` only (`e → f: 1; 0`)
   recovers the displayed `R(β, ξ)` on `moor_arxiv.tex` line 1083.
2. In Appendix E (`moor_arxiv.tex` line 1083 and Proposition 5 lines 1091–1092), the displayed
   expression `R(β, ξ) = (1 / 4) * (ξ * (1 - ξ) + (1 / 4) * (β * ξ + (1 - β) * (1 - ξ)))` is the
   `(1 - γ)`-normalized discounted return `(1 - γ) * v^{π, P}_a` (matching `(1 - γ) R(π, P)` in
   Appendix G line 1160), whereas unnormalized `v^{π, P}_a` from equation `(2)` (`moor_arxiv.tex`
   line 196) equals `2 * R(β, ξ)` (`1 / 16 < 1 / 8` vs `1 / 32 < 1 / 16`). Both the normalized
   (`dualityGapNormalizedReturn`) and unnormalized (`rmdpNominalValue`) bounds are proved below.
-/

public section

namespace Papers.arxiv_2411_08435

open scoped BigOperators
open Finset ProbabilityTheory

/-! ### Private Distribution, Geometry, and Optimization Helpers -/

section PrivateHelpers

private def twoPointDist {S : Type*} [DecidableEq S] (p : ℝ) (x y : S) (s' : S) : ℝ :=
  if s' = x then p else if s' = y then 1 - p else 0

private def pointMassDist {S : Type*} [DecidableEq S] (x : S) (s' : S) : ℝ :=
  if s' = x then 1 else 0

private lemma isProbDist_twoPointDist {S : Type*} [Fintype S] [DecidableEq S] {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) {x y : S} (hxy : x ≠ y) :
    IsProbDist (twoPointDist p x y) := by
  rw [isProbDist_iff]
  refine ⟨fun s' ↦ by dsimp [twoPointDist]; split_ifs <;> linarith [hp.1, hp.2], ?_⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩)]
  have hrest : ∑ z ∈ (Finset.univ.erase x).erase y, twoPointDist p x y z = 0 :=
    Finset.sum_eq_zero fun z hz ↦ by
      have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
      have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
      simp [twoPointDist, hzx, hzy]
  rw [hrest]; simp [twoPointDist, hxy.symm]

private lemma isProbDist_pointMassDist {S : Type*} [Fintype S] [DecidableEq S] (x : S) :
    IsProbDist (pointMassDist x) := by
  rw [isProbDist_iff]
  refine ⟨fun s' ↦ by dsimp [pointMassDist]; split_ifs <;> norm_num, ?_⟩
  simp [pointMassDist]

private lemma sum_twoPointDist_mul {S : Type*} [Fintype S] [DecidableEq S] (p : ℝ)
    {x y : S} (hxy : x ≠ y) (v : S → ℝ) :
    ∑ s' : S, twoPointDist p x y s' * v s' = p * v x + (1 - p) * v y := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩)]
  have hrest : ∑ z ∈ (Finset.univ.erase x).erase y, twoPointDist p x y z * v z = 0 :=
    Finset.sum_eq_zero fun z hz ↦ by
      have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
      have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
      simp [twoPointDist, hzx, hzy]
  rw [hrest]; simp [twoPointDist, hxy.symm]

private lemma sum_pointMassDist_mul {S : Type*} [Fintype S] [DecidableEq S] (x : S) (v : S → ℝ) :
    ∑ s' : S, pointMassDist x s' * v s' = v x := by
  simp [pointMassDist]

private lemma twoPointDist_affine {S : Type*} [DecidableEq S] (p : ℝ) (x y : S) (s' : S) :
    twoPointDist p x y s' =
      twoPointDist 0 x y s' + p * (twoPointDist 1 x y s' - twoPointDist 0 x y s') := by
  dsimp [twoPointDist]; split_ifs <;> ring

private lemma twoPointDist_one_sub_affine {S : Type*} [DecidableEq S] (p : ℝ) (x y : S) (s' : S) :
    twoPointDist (1 - p) x y s' =
      twoPointDist 1 x y s' + p * (twoPointDist 0 x y s' - twoPointDist 1 x y s') := by
  dsimp [twoPointDist]; split_ifs <;> ring

private lemma csInf_image_eq_of_forall_ge {α : Type*} {s : Set α} {f : α → ℝ} {v : ℝ}
    (hge : ∀ x ∈ s, v ≤ f x) (hatt : ∃ x ∈ s, f x = v) : sInf (f '' s) = v := by
  obtain ⟨x₀, hx₀, rfl⟩ := hatt
  exact le_antisymm (csInf_le ⟨f x₀, fun _ ⟨y, hy, h⟩ ↦ h ▸ hge y hy⟩ ⟨x₀, hx₀, rfl⟩)
    (le_csInf ⟨f x₀, x₀, hx₀, rfl⟩ fun _ ⟨y, hy, h⟩ ↦ h ▸ hge y hy)

private lemma csSup_image_eq_of_forall_le {α : Type*} {s : Set α} {f : α → ℝ} {v : ℝ}
    (hle : ∀ x ∈ s, f x ≤ v) (hatt : ∃ x ∈ s, f x = v) : sSup (f '' s) = v := by
  obtain ⟨x₀, hx₀, rfl⟩ := hatt
  exact le_antisymm (csSup_le ⟨f x₀, x₀, hx₀, rfl⟩ fun _ ⟨y, hy, h⟩ ↦ h ▸ hle y hy)
    (le_csSup ⟨f x₀, fun _ ⟨y, hy, h⟩ ↦ h ▸ hle y hy⟩ ⟨x₀, hx₀, rfl⟩)

private lemma isCompact_image_Icc_affine {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (K : ℝ → E) (haff : ∀ p : ℝ, K p = K 0 + p • (K 1 - K 0)) :
    IsCompact (K '' Set.Icc (0 : ℝ) 1) := by
  have hcont : Continuous K := by
    rw [funext haff]; exact continuous_const.add (continuous_id.smul continuous_const)
  exact isCompact_Icc.image hcont

private lemma convex_image_Icc_affine {E : Type*} [AddCommGroup E] [Module ℝ E]
    (K : ℝ → E) (haff : ∀ p : ℝ, K p = K 0 + p • (K 1 - K 0)) :
    Convex ℝ (K '' Set.Icc (0 : ℝ) 1) := by
  rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ a b ha hb hab
  refine ⟨a * p₁ + b * p₂, convex_Icc (0 : ℝ) 1 hp₁ hp₂ ha hb hab, ?_⟩
  have hk : a • K 0 + b • K 0 = K 0 := by rw [← add_smul, hab, one_smul]
  rw [haff (a * p₁ + b * p₂), haff p₁, haff p₂, smul_add, smul_add, add_add_add_comm, hk,
    smul_smul, smul_smul, ← add_smul]

end PrivateHelpers

/-! ### Appendix E: Counterexample for Strong Duality -/

section DualityGapCounterexample

/-- Parametric transition kernel on eight states `Fin 8` (`0=a, 1=b, 2=c, 3=d, 4=e, 5=f, 6=g, 7=h`)
and two actions `Fin 2` (`0=a₁, 1=a₂`) for the strong-duality counterexample. -/
def dualityGapKernel (ξ : ℝ) (s : Fin 8) (a : Fin 2) (s' : Fin 8) : ℝ :=
  if s = 0 then twoPointDist ξ 1 2 s'
  else if s = 1 then twoPointDist (1 - ξ) 3 4 s'
  else if s = 2 then twoPointDist ξ 3 4 s'
  else if s = 3 then pointMassDist 5 s'
  else if s = 4 then pointMassDist 5 s'
  else if s = 5 then
    if a = 0 then twoPointDist ξ 6 7 s' else twoPointDist (1 - ξ) 6 7 s'
  else if s = 6 then pointMassDist 6 s'
  else pointMassDist 7 s'

/-- Unfolding formula for `dualityGapKernel`. -/
lemma dualityGapKernel_def (ξ : ℝ) :
    dualityGapKernel ξ = fun s a s' ↦
      if s = 0 then (if s' = 1 then ξ else if s' = 2 then 1 - ξ else 0)
      else if s = 1 then (if s' = 3 then 1 - ξ else if s' = 4 then ξ else 0)
      else if s = 2 then (if s' = 3 then ξ else if s' = 4 then 1 - ξ else 0)
      else if s = 3 then (if s' = 5 then 1 else 0)
      else if s = 4 then (if s' = 5 then 1 else 0)
      else if s = 5 then
        if a = 0 then (if s' = 6 then ξ else if s' = 7 then 1 - ξ else 0)
        else (if s' = 6 then 1 - ξ else if s' = 7 then ξ else 0)
      else if s = 6 then (if s' = 6 then 1 else 0)
      else (if s' = 7 then 1 else 0) := by
  ext s a s'
  fin_cases s <;> fin_cases a <;>
    simp only [dualityGapKernel, twoPointDist, pointMassDist, sub_sub_cancel]

/-- Entrywise evaluation of `dualityGapKernel`. -/
@[simp, grind =] lemma dualityGapKernel_apply (ξ : ℝ) (s : Fin 8) (a : Fin 2) (s' : Fin 8) :
    dualityGapKernel ξ s a s' =
      if s = 0 then (if s' = 1 then ξ else if s' = 2 then 1 - ξ else 0)
      else if s = 1 then (if s' = 3 then 1 - ξ else if s' = 4 then ξ else 0)
      else if s = 2 then (if s' = 3 then ξ else if s' = 4 then 1 - ξ else 0)
      else if s = 3 then (if s' = 5 then 1 else 0)
      else if s = 4 then (if s' = 5 then 1 else 0)
      else if s = 5 then
        if a = 0 then (if s' = 6 then ξ else if s' = 7 then 1 - ξ else 0)
        else (if s' = 6 then 1 - ξ else if s' = 7 then ξ else 0)
      else if s = 6 then (if s' = 6 then 1 else 0)
      else (if s' = 7 then 1 else 0) :=
  congrFun (congrFun (congrFun (dualityGapKernel_def ξ) s) a) s'

/-- State-action reward table on `Fin 8 × Fin 2` assigning unit reward at states `3` (`d`) and
`6` (`g`), and zero elsewhere. -/
def dualityGapReward (s : Fin 8) (_ : Fin 2) : ℝ :=
  if s = 3 ∨ s = 6 then 1 else 0

/-- Unfolding formula for `dualityGapReward`. -/
lemma dualityGapReward_def :
    dualityGapReward = fun s _ ↦ if s = 3 ∨ s = 6 then 1 else 0 := by rfl

/-- Entrywise evaluation of `dualityGapReward`. -/
@[simp, grind =] lemma dualityGapReward_apply (s : Fin 8) (a : Fin 2) :
    dualityGapReward s a = if s = 3 ∨ s = 6 then 1 else 0 := by rfl

/-- One-parameter uncertainty set `{dualityGapKernel ξ | ξ ∈ [0, 1]}` on `Fin 8` and `Fin 2`. -/
def dualityGapUncertaintySet : Set (Fin 8 → Fin 2 → Fin 8 → ℝ) :=
  dualityGapKernel '' Set.Icc (0 : ℝ) 1

/-- Unfolding formula for `dualityGapUncertaintySet`. -/
lemma dualityGapUncertaintySet_def :
    dualityGapUncertaintySet = dualityGapKernel '' Set.Icc (0 : ℝ) 1 := by rfl

/-- Membership characterization for `dualityGapUncertaintySet`. -/
@[simp, grind =] lemma mem_dualityGapUncertaintySet_iff {P : Fin 8 → Fin 2 → Fin 8 → ℝ} :
    P ∈ dualityGapUncertaintySet ↔ ∃ ξ ∈ Set.Icc (0 : ℝ) 1, dualityGapKernel ξ = P := by rfl

/-- Stationary policy on `Fin 8` and `Fin 2` playing action `0` with probability `β` at state `5`
(`f`) and deterministically playing action `0` at all other states. -/
def dualityGapPolicy (β : ℝ) (s : Fin 8) (a : Fin 2) : ℝ :=
  if s = 5 then (if a = 0 then β else 1 - β) else (if a = 0 then 1 else 0)

/-- Unfolding formula for `dualityGapPolicy`. -/
lemma dualityGapPolicy_def (β : ℝ) :
    dualityGapPolicy β = fun s a ↦
      if s = 5 then (if a = 0 then β else 1 - β) else (if a = 0 then 1 else 0) := by rfl

/-- Entrywise evaluation of `dualityGapPolicy`. -/
@[simp, grind =] lemma dualityGapPolicy_apply (β : ℝ) (s : Fin 8) (a : Fin 2) :
    dualityGapPolicy β s a =
      if s = 5 then (if a = 0 then β else 1 - β) else (if a = 0 then 1 else 0) := by rfl

/-- For `β ∈ [0, 1]`, `dualityGapPolicy β` is a valid stationary policy. -/
theorem isStationaryPolicy_dualityGapPolicy {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    IsStationaryPolicy (dualityGapPolicy β) := by
  rw [isStationaryPolicy_iff]; intro s; rw [isProbDist_iff]
  refine ⟨fun a ↦ by dsimp [dualityGapPolicy]; split_ifs <;> linarith [hβ.1, hβ.2], ?_⟩
  rw [Fin.sum_univ_two]; dsimp [dualityGapPolicy]; split_ifs <;> ring

/-- The parameterization `dualityGapKernel` is injective on `ℝ`. -/
theorem dualityGapKernel_injective : Function.Injective dualityGapKernel := by
  intro ξ₁ ξ₂ h
  simpa using congrFun (congrFun (congrFun h 0) 0) 1

private lemma dualityGapKernel_affine (ξ : ℝ) :
    dualityGapKernel ξ =
      dualityGapKernel 0 + ξ • (dualityGapKernel 1 - dualityGapKernel 0) := by
  ext s a s'
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  fin_cases s <;> fin_cases a <;> dsimp [dualityGapKernel] <;> norm_num
  all_goals first
    | exact twoPointDist_affine ξ _ _ s'
    | exact twoPointDist_one_sub_affine ξ _ _ s'

/-- For `ξ ∈ [0, 1]`, `dualityGapKernel ξ` is a valid MDP transition kernel. -/
theorem isMDPTransitionKernel_dualityGapKernel {ξ : ℝ} (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) :
    IsMDPTransitionKernel (dualityGapKernel ξ) := by
  have h1m : 1 - ξ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hξ.2], by linarith [hξ.1]⟩
  rw [isMDPTransitionKernel_iff_forall_isProbDist]; intro s a
  fin_cases s <;> fin_cases a <;> dsimp [dualityGapKernel]
  all_goals first
    | exact isProbDist_twoPointDist hξ (by decide)
    | exact isProbDist_twoPointDist h1m (by decide)
    | exact isProbDist_pointMassDist _

/-- Every element of `dualityGapUncertaintySet` is a valid MDP transition kernel. -/
theorem isMDPKernelSet_dualityGapUncertaintySet : IsMDPKernelSet dualityGapUncertaintySet := by
  rintro P ⟨ξ, hξ, rfl⟩; exact isMDPTransitionKernel_dualityGapKernel hξ

/-- The uncertainty set `dualityGapUncertaintySet` is nonempty. -/
theorem nonempty_dualityGapUncertaintySet : dualityGapUncertaintySet.Nonempty :=
  ⟨dualityGapKernel 0, 0, by norm_num, rfl⟩

/-- The uncertainty set `dualityGapUncertaintySet` is compact. -/
theorem isCompact_dualityGapUncertaintySet : IsCompact dualityGapUncertaintySet :=
  isCompact_image_Icc_affine dualityGapKernel dualityGapKernel_affine

/-- The uncertainty set `dualityGapUncertaintySet` is convex over `ℝ`. -/
theorem convex_dualityGapUncertaintySet : Convex ℝ dualityGapUncertaintySet :=
  convex_image_Icc_affine dualityGapKernel dualityGapKernel_affine

/-- Closed-form nominal value at initial state `0` (`a`) for any stationary policy `π` and
`ξ ∈ [0, 1]` at discount factor `γ = 1 / 2`. -/
theorem rmdpNominalValue_dualityGap {π : Fin 8 → Fin 2 → ℝ} (hπ : IsStationaryPolicy π)
    {ξ : ℝ} (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) :
    rmdpNominalValue (stateActionReward dualityGapReward) (1 / 2) π (dualityGapKernel ξ) 0 =
      (1 / 2) * (ξ * (1 - ξ) + (1 / 4) * (π 5 0 * ξ + (1 - π 5 0) * (1 - ξ))) := by
  let q := π 5 0 * ξ + (1 - π 5 0) * (1 - ξ)
  let v : Fin 8 → ℝ := fun s ↦
    if s = 0 then (1 / 2) * (ξ * (1 - ξ) + (1 / 4) * q)
    else if s = 1 then (1 / 2) * (1 - ξ) + (1 / 4) * q
    else if s = 2 then (1 / 2) * ξ + (1 / 4) * q
    else if s = 3 then 1 + (1 / 2) * q
    else if s = 4 then (1 / 2) * q
    else if s = 5 then q
    else if s = 6 then 2
    else 0
  have hsum : ∀ s : Fin 8, π s 1 = 1 - π s 0 := fun s ↦ by
    have h1 := hπ.sum_eq_one s; rw [Fin.sum_univ_two] at h1; linarith
  have hfp : rmdpNominalBellmanOp (stateActionReward dualityGapReward) (1 / 2) π
      (dualityGapKernel ξ) v = v := by
    ext s
    rw [rmdpNominalBellmanOp_stateActionReward (isMDPTransitionKernel_dualityGapKernel hξ),
      Fin.sum_univ_two, hsum s]
    fin_cases s <;> dsimp [dualityGapKernel, dualityGapReward] <;> norm_num only
    all_goals simp (discharger := decide) only [sum_twoPointDist_mul, sum_pointMassDist_mul]
    all_goals (dsimp [v, q]; norm_num only; ring)
  have hv := eq_rmdpNominalValue_of_fixedPt (stateActionReward dualityGapReward) hπ
    (isMDPTransitionKernel_dualityGapKernel hξ) (by norm_num) (by norm_num) hfp
  exact (congrFun hv 0).symm

/-- Normalized `(1 - γ)` discounted return `(1 / 2) * v^{π, P}_0` at initial state `0` (`a`) in
the eight-state strong-duality counterexample. -/
noncomputable def dualityGapNormalizedReturn (π : Fin 8 → Fin 2 → ℝ)
    (P : Fin 8 → Fin 2 → Fin 8 → ℝ) : ℝ :=
  (1 - 1 / 2) * rmdpNominalValue (stateActionReward dualityGapReward) (1 / 2) π P 0

/-- Unfolding formula for `dualityGapNormalizedReturn`. -/
lemma dualityGapNormalizedReturn_def (π : Fin 8 → Fin 2 → ℝ) (P : Fin 8 → Fin 2 → Fin 8 → ℝ) :
    dualityGapNormalizedReturn π P =
      (1 - 1 / 2) * rmdpNominalValue (stateActionReward dualityGapReward) (1 / 2) π P 0 := by rfl

/-- Evaluation formula for `dualityGapNormalizedReturn`. -/
@[simp, grind =] lemma dualityGapNormalizedReturn_apply (π : Fin 8 → Fin 2 → ℝ)
    (P : Fin 8 → Fin 2 → Fin 8 → ℝ) :
    dualityGapNormalizedReturn π P =
      (1 - 1 / 2) * rmdpNominalValue (stateActionReward dualityGapReward) (1 / 2) π P 0 := by rfl

/-- Closed-form normalized return `R(β, ξ) = (1 / 4) * (ξ * (1 - ξ) + (1 / 4) * (β * ξ +
(1 - β) * (1 - ξ)))` for any stationary policy `π` with `β = π 5 0` and `ξ ∈ [0, 1]`. -/
theorem dualityGapNormalizedReturn_eq {π : Fin 8 → Fin 2 → ℝ} (hπ : IsStationaryPolicy π)
    {ξ : ℝ} (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) :
    dualityGapNormalizedReturn π (dualityGapKernel ξ) =
      (1 / 4) * (ξ * (1 - ξ) + (1 / 4) * (π 5 0 * ξ + (1 - π 5 0) * (1 - ξ))) := by
  rw [dualityGapNormalizedReturn_apply, rmdpNominalValue_dualityGap hπ hξ]; ring

/-- Worst-case normalized return `(1 / 16) * min β (1 - β)` over `ξ ∈ [0, 1]` for any stationary
policy `π` with `β = π 5 0`. -/
theorem sInf_dualityGapNormalizedReturn_eq {π : Fin 8 → Fin 2 → ℝ} (hπ : IsStationaryPolicy π) :
    sInf ((fun P ↦ dualityGapNormalizedReturn π P) '' dualityGapUncertaintySet) =
      (1 / 16) * min (π 5 0) (1 - π 5 0) := by
  refine csInf_image_eq_of_forall_ge ?_ ?_
  · rintro _ ⟨ξ, hξ, rfl⟩
    rw [dualityGapNormalizedReturn_eq hπ hξ]
    have hq : min (π 5 0) (1 - π 5 0) ≤ π 5 0 * ξ + (1 - π 5 0) * (1 - ξ) := by
      have hm1 : min (π 5 0) (1 - π 5 0) ≤ π 5 0 := min_le_left _ _
      have hm2 : min (π 5 0) (1 - π 5 0) ≤ 1 - π 5 0 := min_le_right _ _
      nlinarith [hξ.1, hξ.2]
    have hconc : 0 ≤ ξ * (1 - ξ) := mul_nonneg hξ.1 (by linarith [hξ.2])
    linarith
  · by_cases hle : π 5 0 ≤ 1 - π 5 0
    · refine ⟨dualityGapKernel 1, ⟨1, by norm_num, rfl⟩, ?_⟩
      rw [dualityGapNormalizedReturn_eq hπ (by norm_num), min_eq_left hle]; ring
    · refine ⟨dualityGapKernel 0, ⟨0, by norm_num, rfl⟩, ?_⟩
      rw [dualityGapNormalizedReturn_eq hπ (by norm_num), min_eq_right (le_of_not_ge hle)]; ring

/-- Maximin normalized return `max_{π ∈ Π_S} min_{P ∈ Ps} R(π, P) = 1 / 32`, attained at
`β = 1 / 2`. -/
theorem dualityGap_normalized_maximin_eq :
    sSup ((fun π ↦ sInf ((fun P ↦ dualityGapNormalizedReturn π P) '' dualityGapUncertaintySet)) ''
        stationaryPolicySet (Fin 8) (Fin 2)) = 1 / 32 := by
  refine csSup_image_eq_of_forall_le ?_ ?_
  · intro π hπ
    rw [sInf_dualityGapNormalizedReturn_eq hπ]
    have hm1 : min (π 5 0) (1 - π 5 0) ≤ π 5 0 := min_le_left _ _
    have hm2 : min (π 5 0) (1 - π 5 0) ≤ 1 - π 5 0 := min_le_right _ _
    linarith
  · refine ⟨dualityGapPolicy (1 / 2), isStationaryPolicy_dualityGapPolicy (by norm_num), ?_⟩
    rw [sInf_dualityGapNormalizedReturn_eq (isStationaryPolicy_dualityGapPolicy (by norm_num))]
    norm_num [dualityGapPolicy]

/-- Best-response normalized return `max_{π ∈ Π_S} R(π, P_ξ)` for `ξ ∈ [0, 1]`. -/
theorem sSup_dualityGapNormalizedReturn_eq {ξ : ℝ} (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) :
    sSup ((fun π ↦ dualityGapNormalizedReturn π (dualityGapKernel ξ)) ''
        stationaryPolicySet (Fin 8) (Fin 2)) =
      (1 / 4) * (ξ * (1 - ξ) + (1 / 4) * max ξ (1 - ξ)) := by
  refine csSup_image_eq_of_forall_le ?_ ?_
  · intro π hπ
    rw [dualityGapNormalizedReturn_eq hπ hξ]
    have hb := hπ.mem_Icc 5 0
    have hmx1 : ξ ≤ max ξ (1 - ξ) := le_max_left _ _
    have hmx2 : 1 - ξ ≤ max ξ (1 - ξ) := le_max_right _ _
    have hq : π 5 0 * ξ + (1 - π 5 0) * (1 - ξ) ≤ max ξ (1 - ξ) := by
      nlinarith [hb.1, hb.2]
    linarith
  · by_cases hhalf : 1 - ξ ≤ ξ
    · refine ⟨dualityGapPolicy 1, isStationaryPolicy_dualityGapPolicy (by norm_num), ?_⟩
      rw [dualityGapNormalizedReturn_eq (isStationaryPolicy_dualityGapPolicy (by norm_num)) hξ,
        max_eq_left hhalf]
      norm_num [dualityGapPolicy]
    · refine ⟨dualityGapPolicy 0, isStationaryPolicy_dualityGapPolicy (by norm_num), ?_⟩
      rw [dualityGapNormalizedReturn_eq (isStationaryPolicy_dualityGapPolicy (by norm_num)) hξ,
        max_eq_right (le_of_not_ge hhalf)]
      norm_num [dualityGapPolicy]

/-- Minimax normalized return `min_{P ∈ Ps} max_{π ∈ Π_S} R(π, P) = 1 / 16`, attained at `ξ = 0`
and `ξ = 1`. -/
theorem dualityGap_normalized_minimax_eq :
    sInf ((fun P ↦ sSup ((fun π ↦ dualityGapNormalizedReturn π P) ''
        stationaryPolicySet (Fin 8) (Fin 2))) '' dualityGapUncertaintySet) = 1 / 16 := by
  refine csInf_image_eq_of_forall_ge ?_ ?_
  · rintro _ ⟨ξ, hξ, rfl⟩
    rw [sSup_dualityGapNormalizedReturn_eq hξ]
    by_cases hhalf : (1 / 2 : ℝ) ≤ ξ
    · rw [max_eq_left (by linarith)]
      have hquad : 0 ≤ (ξ - 1 / 2) * (1 - ξ) := mul_nonneg (by linarith) (by linarith [hξ.2])
      nlinarith [hξ.2]
    · rw [max_eq_right (by linarith)]
      have hquad : 0 ≤ ξ * (1 / 2 - ξ) := mul_nonneg hξ.1 (by linarith)
      nlinarith [hξ.1]
  · refine ⟨dualityGapKernel 0, ⟨0, by norm_num, rfl⟩, ?_⟩
    rw [sSup_dualityGapNormalizedReturn_eq (by norm_num)]; norm_num

/-- Strict strong-duality gap `1 / 32 < 1 / 16` for the normalized return in the eight-state
counterexample. -/
theorem dualityGap_normalized_maximin_lt_minimax :
    sSup ((fun π ↦ sInf ((fun P ↦ dualityGapNormalizedReturn π P) '' dualityGapUncertaintySet)) ''
        stationaryPolicySet (Fin 8) (Fin 2)) <
      sInf ((fun P ↦ sSup ((fun π ↦ dualityGapNormalizedReturn π P) ''
        stationaryPolicySet (Fin 8) (Fin 2))) '' dualityGapUncertaintySet) := by
  rw [dualityGap_normalized_maximin_eq, dualityGap_normalized_minimax_eq]; norm_num

/-- Unnormalized maximin value `max_{π ∈ Π_S} min_{P ∈ Ps} v^{π, P}_0 = 1 / 16`. -/
theorem dualityGap_maximin_eq :
    sSup ((fun π ↦ sInf ((fun P ↦
        rmdpNominalValue (stateActionReward dualityGapReward) (1 / 2) π P 0) ''
        dualityGapUncertaintySet)) '' stationaryPolicySet (Fin 8) (Fin 2)) = 1 / 16 := by
  refine csSup_image_eq_of_forall_le ?_ ?_
  · intro π hπ
    have hbdd : BddBelow ((fun P ↦
        rmdpNominalValue (stateActionReward dualityGapReward) (1 / 2) π P 0) ''
        dualityGapUncertaintySet) := ⟨0, by
      rintro _ ⟨_, ⟨ξ, hξ, rfl⟩, rfl⟩; dsimp only; rw [rmdpNominalValue_dualityGap hπ hξ]
      have hb := hπ.mem_Icc 5 0; nlinarith [hb.1, hb.2, hξ.1, hξ.2]⟩
    by_cases hle : π 5 0 ≤ 1 - π 5 0
    · have h1 := csInf_le hbdd ⟨dualityGapKernel 1, ⟨1, by norm_num, rfl⟩, rfl⟩
      dsimp only at h1; rw [rmdpNominalValue_dualityGap hπ (by norm_num)] at h1; linarith
    · have h0 := csInf_le hbdd ⟨dualityGapKernel 0, ⟨0, by norm_num, rfl⟩, rfl⟩
      dsimp only at h0; rw [rmdpNominalValue_dualityGap hπ (by norm_num)] at h0; linarith
  · refine ⟨dualityGapPolicy (1 / 2), isStationaryPolicy_dualityGapPolicy (by norm_num), ?_⟩
    refine csInf_image_eq_of_forall_ge ?_ ?_
    · rintro _ ⟨ξ, hξ, rfl⟩
      rw [rmdpNominalValue_dualityGap (isStationaryPolicy_dualityGapPolicy (by norm_num)) hξ]
      have hconc : 0 ≤ ξ * (1 - ξ) := mul_nonneg hξ.1 (by linarith [hξ.2])
      dsimp [dualityGapPolicy]; norm_num only; linarith
    · refine ⟨dualityGapKernel 0, ⟨0, by norm_num, rfl⟩, ?_⟩
      rw [rmdpNominalValue_dualityGap (isStationaryPolicy_dualityGapPolicy (by norm_num))
        (by norm_num)]
      dsimp [dualityGapPolicy]; norm_num

/-- Unnormalized minimax value `min_{P ∈ Ps} max_{π ∈ Π_S} v^{π, P}_0 = 1 / 8`. -/
theorem dualityGap_minimax_eq :
    sInf ((fun P ↦ sSup ((fun π ↦
        rmdpNominalValue (stateActionReward dualityGapReward) (1 / 2) π P 0) ''
        stationaryPolicySet (Fin 8) (Fin 2))) '' dualityGapUncertaintySet) = 1 / 8 := by
  refine csInf_image_eq_of_forall_ge ?_ ?_
  · rintro _ ⟨ξ, hξ, rfl⟩
    have hbdd : BddAbove ((fun π ↦
        rmdpNominalValue (stateActionReward dualityGapReward) (1 / 2) π
          (dualityGapKernel ξ) 0) '' stationaryPolicySet (Fin 8) (Fin 2)) := ⟨1, by
      rintro _ ⟨π, hπ, rfl⟩; dsimp only; rw [rmdpNominalValue_dualityGap hπ hξ]
      have hb := hπ.mem_Icc 5 0; nlinarith [hb.1, hb.2, hξ.1, hξ.2]⟩
    by_cases hhalf : (1 / 2 : ℝ) ≤ ξ
    · have h1 := le_csSup hbdd
        ⟨dualityGapPolicy 1, isStationaryPolicy_dualityGapPolicy (by norm_num), rfl⟩
      dsimp only at h1
      rw [rmdpNominalValue_dualityGap (isStationaryPolicy_dualityGapPolicy (by norm_num)) hξ] at h1
      dsimp [dualityGapPolicy] at h1; norm_num only at h1
      have hquad : 0 ≤ (ξ - 1 / 2) * (1 - ξ) := mul_nonneg (by linarith) (by linarith [hξ.2])
      nlinarith [hξ.2]
    · have h0 := le_csSup hbdd
        ⟨dualityGapPolicy 0, isStationaryPolicy_dualityGapPolicy (by norm_num), rfl⟩
      dsimp only at h0
      rw [rmdpNominalValue_dualityGap (isStationaryPolicy_dualityGapPolicy (by norm_num)) hξ] at h0
      dsimp [dualityGapPolicy] at h0; norm_num only at h0
      have hquad : 0 ≤ ξ * (1 / 2 - ξ) := mul_nonneg hξ.1 (by linarith)
      nlinarith [hξ.1]
  · refine ⟨dualityGapKernel 0, ⟨0, by norm_num, rfl⟩, ?_⟩
    refine csSup_image_eq_of_forall_le ?_ ?_
    · intro π hπ; rw [rmdpNominalValue_dualityGap hπ (by norm_num)]
      have hb := hπ.mem_Icc 5 0; linarith [hb.1]
    · refine ⟨dualityGapPolicy 0, isStationaryPolicy_dualityGapPolicy (by norm_num), ?_⟩
      rw [rmdpNominalValue_dualityGap (isStationaryPolicy_dualityGapPolicy (by norm_num))
        (by norm_num)]
      dsimp [dualityGapPolicy]; norm_num

/-- Strict strong-duality gap `1 / 16 < 1 / 8` for unnormalized `rmdpNominalValue` at initial
state `0` (`a`). -/
theorem dualityGap_maximin_lt_minimax :
    sSup ((fun π ↦ sInf ((fun P ↦
        rmdpNominalValue (stateActionReward dualityGapReward) (1 / 2) π P 0) ''
        dualityGapUncertaintySet)) '' stationaryPolicySet (Fin 8) (Fin 2)) <
      sInf ((fun P ↦ sSup ((fun π ↦
        rmdpNominalValue (stateActionReward dualityGapReward) (1 / 2) π P 0) ''
        stationaryPolicySet (Fin 8) (Fin 2))) '' dualityGapUncertaintySet) := by
  rw [dualityGap_maximin_eq, dualityGap_minimax_eq]; norm_num

/-- Literal Figure 6 reward table assigning `1` on `d → f`, `e → f` (`s = 4`), and `g → g`. -/
def literalFig6Reward (s : Fin 8) (_ : Fin 2) : ℝ :=
  if s = 3 ∨ s = 4 ∨ s = 6 then 1 else 0

/-- Unfolding formula for `literalFig6Reward`. -/
lemma literalFig6Reward_def :
    literalFig6Reward = fun s _ ↦ if s = 3 ∨ s = 4 ∨ s = 6 then 1 else 0 := by rfl

/-- Entrywise evaluation of `literalFig6Reward`. -/
@[simp, grind =] lemma literalFig6Reward_apply (s : Fin 8) (a : Fin 2) :
    literalFig6Reward s a = if s = 3 ∨ s = 4 ∨ s = 6 then 1 else 0 := by rfl

/-- Under the literal Figure 6 edge label `e → f: 1; 1`, the `ξ(1 - ξ)` concavity vanishes and
`v^{π, P_ξ}_0` becomes affine in `ξ`. -/
theorem rmdpNominalValue_literalFig6 {π : Fin 8 → Fin 2 → ℝ} (hπ : IsStationaryPolicy π)
    {ξ : ℝ} (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) :
    rmdpNominalValue (stateActionReward literalFig6Reward) (1 / 2) π (dualityGapKernel ξ) 0 =
      1 / 4 + (1 / 8) * (π 5 0 * ξ + (1 - π 5 0) * (1 - ξ)) := by
  let q := π 5 0 * ξ + (1 - π 5 0) * (1 - ξ)
  let v : Fin 8 → ℝ := fun s ↦
    if s = 0 then 1 / 4 + (1 / 8) * q else if s = 1 then 1 / 2 + (1 / 4) * q
    else if s = 2 then 1 / 2 + (1 / 4) * q else if s = 3 then 1 + (1 / 2) * q
    else if s = 4 then 1 + (1 / 2) * q else if s = 5 then q
    else if s = 6 then 2 else 0
  have hsum : ∀ s : Fin 8, π s 1 = 1 - π s 0 := fun s ↦ by
    have h1 := hπ.sum_eq_one s; rw [Fin.sum_univ_two] at h1; linarith
  have hfp : rmdpNominalBellmanOp (stateActionReward literalFig6Reward) (1 / 2) π
      (dualityGapKernel ξ) v = v := by
    ext s
    rw [rmdpNominalBellmanOp_stateActionReward (isMDPTransitionKernel_dualityGapKernel hξ),
      Fin.sum_univ_two, hsum s]
    fin_cases s <;> dsimp [dualityGapKernel, literalFig6Reward] <;> norm_num only
    all_goals simp (discharger := decide) only [sum_twoPointDist_mul, sum_pointMassDist_mul]
    all_goals (dsimp [v, q]; norm_num only; ring)
  exact (congrFun (eq_rmdpNominalValue_of_fixedPt _ hπ
    (isMDPTransitionKernel_dualityGapKernel hξ) (by norm_num) (by norm_num) hfp) 0).symm

/-- Maximin value `5 / 16` under the literal Figure 6 label `e → f: 1; 1`. -/
theorem literalFig6_maximin_eq :
    sSup ((fun π ↦ sInf ((fun P ↦
        rmdpNominalValue (stateActionReward literalFig6Reward) (1 / 2) π P 0) ''
        dualityGapUncertaintySet)) '' stationaryPolicySet (Fin 8) (Fin 2)) = 5 / 16 := by
  refine csSup_image_eq_of_forall_le ?_ ?_
  · intro π hπ
    have hbdd : BddBelow ((fun P ↦
        rmdpNominalValue (stateActionReward literalFig6Reward) (1 / 2) π P 0) ''
        dualityGapUncertaintySet) := ⟨0, by
      rintro _ ⟨_, ⟨ξ, hξ, rfl⟩, rfl⟩; dsimp only; rw [rmdpNominalValue_literalFig6 hπ hξ]
      have hb := hπ.mem_Icc 5 0; nlinarith [hb.1, hb.2, hξ.1, hξ.2]⟩
    have hhalf := csInf_le hbdd ⟨dualityGapKernel (1 / 2), ⟨1 / 2, by norm_num, rfl⟩, rfl⟩
    dsimp only at hhalf; rw [rmdpNominalValue_literalFig6 hπ (by norm_num)] at hhalf; linarith
  · refine ⟨dualityGapPolicy (1 / 2), isStationaryPolicy_dualityGapPolicy (by norm_num), ?_⟩
    refine csInf_image_eq_of_forall_ge ?_ ?_
    · rintro _ ⟨ξ, hξ, rfl⟩
      rw [rmdpNominalValue_literalFig6 (isStationaryPolicy_dualityGapPolicy (by norm_num)) hξ]
      dsimp [dualityGapPolicy]; norm_num only; linarith
    · refine ⟨dualityGapKernel 0, ⟨0, by norm_num, rfl⟩, ?_⟩
      rw [rmdpNominalValue_literalFig6 (isStationaryPolicy_dualityGapPolicy (by norm_num))
        (by norm_num)]
      dsimp [dualityGapPolicy]; norm_num

/-- Minimax value `5 / 16` under the literal Figure 6 label `e → f: 1; 1`. -/
theorem literalFig6_minimax_eq :
    sInf ((fun P ↦ sSup ((fun π ↦
        rmdpNominalValue (stateActionReward literalFig6Reward) (1 / 2) π P 0) ''
        stationaryPolicySet (Fin 8) (Fin 2))) '' dualityGapUncertaintySet) = 5 / 16 := by
  refine csInf_image_eq_of_forall_ge ?_ ?_
  · rintro _ ⟨ξ, hξ, rfl⟩
    have hbdd : BddAbove ((fun π ↦
        rmdpNominalValue (stateActionReward literalFig6Reward) (1 / 2) π
          (dualityGapKernel ξ) 0) '' stationaryPolicySet (Fin 8) (Fin 2)) := ⟨1, by
      rintro _ ⟨π, hπ, rfl⟩; dsimp only; rw [rmdpNominalValue_literalFig6 hπ hξ]
      have hb := hπ.mem_Icc 5 0; nlinarith [hb.1, hb.2, hξ.1, hξ.2]⟩
    have h0 := le_csSup hbdd
      ⟨dualityGapPolicy (1 / 2), isStationaryPolicy_dualityGapPolicy (by norm_num), rfl⟩
    dsimp only at h0
    rw [rmdpNominalValue_literalFig6 (isStationaryPolicy_dualityGapPolicy (by norm_num)) hξ] at h0
    dsimp [dualityGapPolicy] at h0; norm_num only at h0; linarith
  · refine ⟨dualityGapKernel (1 / 2), ⟨1 / 2, by norm_num, rfl⟩, ?_⟩
    refine csSup_image_eq_of_forall_le ?_ ?_
    · intro π hπ; rw [rmdpNominalValue_literalFig6 hπ (by norm_num)]; linarith
    · refine ⟨dualityGapPolicy 0, isStationaryPolicy_dualityGapPolicy (by norm_num), ?_⟩
      rw [rmdpNominalValue_literalFig6 (isStationaryPolicy_dualityGapPolicy (by norm_num))
        (by norm_num)]
      dsimp [dualityGapPolicy]; norm_num

/-- Under the literal Figure 6 `e → f: 1; 1` edge label, strong duality holds (`5 / 16 = 5 / 16`),
confirming that the duality gap requires `e → f` to have reward `0` (`1; 0`). -/
theorem literalFig6_strong_duality_holds :
    sSup ((fun π ↦ sInf ((fun P ↦
        rmdpNominalValue (stateActionReward literalFig6Reward) (1 / 2) π P 0) ''
        dualityGapUncertaintySet)) '' stationaryPolicySet (Fin 8) (Fin 2)) =
      sInf ((fun P ↦ sSup ((fun π ↦
        rmdpNominalValue (stateActionReward literalFig6Reward) (1 / 2) π P 0) ''
        stationaryPolicySet (Fin 8) (Fin 2))) '' dualityGapUncertaintySet) :=
  literalFig6_maximin_eq.trans literalFig6_minimax_eq.symm

/-- The uncertainty set `dualityGapUncertaintySet` violates the weak `s`-simultaneous solvability
property. -/
theorem not_hasWeakSSSP_dualityGapUncertaintySet : ¬ HasWeakSSSP dualityGapUncertaintySet := by
  intro hSSP
  let π := detStationaryPolicy (fun _ : Fin 8 ↦ (0 : Fin 2))
  let V : Fin 8 → ℝ := fun s ↦ if s = 3 then 1 else 0
  obtain ⟨P, hP⟩ := hasWeakSSSP_iff.mp hSSP π V (isStationaryPolicy_detStationaryPolicy _)
  have h1 := Set.mem_iInter.mp hP 1
  have h2 := Set.mem_iInter.mp hP 2
  obtain ⟨⟨ξ, _, rfl⟩, hmin1⟩ := mem_sArgMin_iff.mp h1
  obtain ⟨_, hmin2⟩ := mem_sArgMin_iff.mp h2
  have hle1 := hmin1 (dualityGapKernel 1) ⟨1, by norm_num, rfl⟩
  have hle2 := hmin2 (dualityGapKernel 0) ⟨0, by norm_num, rfl⟩
  simp only [π, V, Fin.sum_univ_two, detStationaryPolicy_apply, dualityGapKernel,
    twoPointDist, ↓reduceIte] at hle1 hle2
  norm_num at hle1 hle2
  linarith

/-- The uncertainty set `dualityGapUncertaintySet` is not weakly `s`-DP-compatible. -/
theorem not_isWeaklySDPCompatible_dualityGapUncertaintySet :
    ¬ IsWeaklySDPCompatible dualityGapUncertaintySet := by
  have htfae := (tfae_isWeaklySDPCompatible nonempty_dualityGapUncertaintySet
    isCompact_dualityGapUncertaintySet isMDPKernelSet_dualityGapUncertaintySet).out 1 3
  exact fun h ↦ not_hasWeakSSSP_dualityGapUncertaintySet (htfae.mp h)

/-- The uncertainty set `dualityGapUncertaintySet` is not strongly `s`-DP-compatible. -/
theorem not_isStronglySDPCompatible_dualityGapUncertaintySet :
    ¬ IsStronglySDPCompatible dualityGapUncertaintySet :=
  fun h ↦ not_isWeaklySDPCompatible_dualityGapUncertaintySet h.isWeaklySDPCompatible

/-- The uncertainty set `dualityGapUncertaintySet` is not `s`-rectangular. -/
theorem not_isSRectangular_dualityGapUncertaintySet :
    ¬ IsSRectangular dualityGapUncertaintySet :=
  fun h ↦ not_hasWeakSSSP_dualityGapUncertaintySet
    (h.hasStrongSSSP nonempty_dualityGapUncertaintySet isCompact_dualityGapUncertaintySet
      |>.hasWeakSSSP)

end DualityGapCounterexample

end Papers.arxiv_2411_08435
