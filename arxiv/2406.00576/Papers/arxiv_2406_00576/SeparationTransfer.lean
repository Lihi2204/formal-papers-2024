module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phillip Kerger, Marco Molinaro, Hongyi
   Jiang, Amitabh Basu, "A Universal Transfer Theorem for Convex Optimization Algorithms Using
   Inexact First-order Oracles", arXiv:2406.00576, https://arxiv.org/abs/2406.00576v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00576.Defs

import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Online Separation Extensibility, Constrained Transfer, and `(δ, L)`-Oracles (`arXiv:2406.00576v1`)

Online hyperplane-rotation procedure converting `η`-approximate separation responses into
convex-extensible exact separation responses, black-box transfer theorems for constrained convex
optimization with approximate first-order and separation oracles, and two-way comparisons with the
Devolder–Glineur–Nesterov `(δ, L)`-inexact first-order oracle model for Phillip Kerger, Marco
Molinaro, Hongyi Jiang, and Amitabh Basu, *A Universal Transfer Theorem for Convex Optimization
Algorithms Using Inexact First-order Oracles* (`arXiv:2406.00576v1`), formalized under standard
Lean axioms.

## Main declarations

- **Online separation filter and convex extensibility**: `convExtKt`, `convExtFeasBar`,
  `convExtResps`, `convExtFilter`, `lemma_KConvExt`, `thm_cvxExt`.
- **Deep-interior objective bound and constrained black-box transfer**:
  `exists_deepInterior_apply_le_optVal_add`, `approxToExactConstrAlg`,
  `approxToExactConstrAlg_guarantee_I`, `approxToExactConstrAlg_guarantee_IDeepFeas`,
  `approxToExactConstrAlg_guarantee_IStar`, `thm_approxSep`, `thm_approxSep_general_deepFeas`,
  `thm_approxSep_general`.
- **Devolder–Glineur–Nesterov `(δ, L)`-oracle comparisons**: `devolder_of_approxFOO_smooth`,
  `devolder_of_approxFOO_lipschitz`, `approxFOO_of_devolder_univ`, `approxFOO_of_devolder_ball`,
  `isDevolderOracleOn_of_isApproxFirstOrderOracleOn_smooth`,
  `isDevolderOracleOn_of_isApproxFirstOrderOracleOn_lipschitz`,
  `isApproxFirstOrderOracleOn_of_isDevolderOracle_univ`,
  `isApproxFirstOrderOracleOn_of_isDevolderOracleOn_ball`.

## Source correspondence

Read against `arXiv:2406.00576v1`:
- `main.tex`: `\label{thm:approxSep}` (`thm_approxSep`,
  `approxToExactConstrAlg_guarantee_I`), `\label{thm:approxSep-general}`
  (`thm_approxSep_general_deepFeas`, `thm_approxSep_general`,
  `approxToExactConstrAlg_guarantee_IDeepFeas`, `approxToExactConstrAlg_guarantee_IStar`).
- `supplementals_ext.tex`: `\label{thm:cvxExt}` (`thm_cvxExt`),
  `\label{proc:constrained optimization}` (`approxToExactConstrAlg`), Basu (2023) deep-interior
  objective bound (`exists_deepInterior_apply_le_optVal_add`), `\label{proc:convExt}`
  (`convExtFilter`, `convExtKt`, `convExtFeasBar`, `convExtResps`), `\label{lemma:KConvExt}`
  (`lemma_KConvExt`).
- `supplementals_ext.tex`: smooth reduction
  (`devolder_of_approxFOO_smooth`), Lipschitz reduction (`devolder_of_approxFOO_lipschitz`), and
  reverse `(δ, L)`-to-`η` reductions (`approxFOO_of_devolder_univ`, `approxFOO_of_devolder_ball`).

## Formalization Notes

Two statement discrepancies in the compiled source are repaired here (with counterexamples in
`Papers/arxiv_2406_00576/Counterexamples.lean` and details in `README.md#formalization-notes`):
1. In `thm:approxSep-general` (`main.tex:314-319`), the auxiliary instance `(F, K)` is guaranteed
   to belong to `InClassIDeepFeas Z (M + η_f / (2 * R)) R (ρ - η_C)` (matching the proof sketch at
   `supplementals_ext.tex:376`), whereas its minimizer over `K ∩ Z` need not lie in
   `deepInterior K (ρ - η_C)`. Both `thm_approxSep_general_deepFeas` (for algorithms with exact
   guarantee over `InClassIDeepFeas`) and `thm_approxSep_general` (when `Z` is closed and contained
   in `deepInterior C ρ`) are provided.
2. In `supplementals_ext.tex:520-524`, converting an `η`-approximate first-order pair `(fHat, gHat)`
   of an `M`-Lipschitz convex function on `closedBall 0 R` to a `(δ, L)`-pair requires shifting by
   `2 * η` with `δ = 4 * η + 2 * M ^ 2 / L` (`devolder_of_approxFOO_lipschitz`), and converting a
   ball-restricted `(δ, L)`-pair at `y` to an `η`-approximate pair requires interior slack
   `δ ≤ (L / 2) * (R - ‖y‖) ^ 2` (`approxFOO_of_devolder_ball`) or the global `(δ, L)` inequality on
   `Set.univ` (`approxFOO_of_devolder_univ`, matching Devolder–Glineur–Nesterov 2014 eq. (8)).
-/

public section
noncomputable section

open Metric Set
open scoped InnerProductSpace

namespace Papers.arxiv_2406_00576

local notation "Euc " d:arg => EuclideanSpace ℝ (Fin d)

/-! ### 1. Online Convex-Extensible Separation Filter -/

/-- Admissible unit outer normals at `x` whose closed halfspace contains every previously certified
feasible point in `feasBar`. -/
private def admUnitNormals {d : ℕ} (feasBar : Set (Euc d)) (x : Euc d) : Set (Euc d) :=
  {g : Euc d | ‖g‖ = 1 ∧ feasBar ⊆ sepHalfspace g x}

private lemma isCompact_admUnitNormals {d : ℕ} (feasBar : Set (Euc d)) (x : Euc d) :
    IsCompact (admUnitNormals feasBar x) := by
  have heq : admUnitNormals feasBar x =
      Metric.sphere (0 : Euc d) 1 ∩ ⋂ y ∈ feasBar, {g : Euc d | ⟪g, y⟫_ℝ ≤ ⟪g, x⟫_ℝ} := by
    ext g
    simp [admUnitNormals, Set.subset_def, mem_sepHalfspace_iff]
  rw [heq]
  refine (isCompact_sphere (0 : Euc d) 1).inter_right ?_
  exact isClosed_biInter fun y _ ↦
    isClosed_le (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)

private lemma exists_min_admUnitNormals {d : ℕ} {feasBar : Set (Euc d)} {x gTil : Euc d}
    (hne : (admUnitNormals feasBar x).Nonempty) :
    ∃ gHat ∈ admUnitNormals feasBar x,
      IsMinOn (fun g : Euc d ↦ ‖g - gTil‖) (admUnitNormals feasBar x) gHat :=
  (isCompact_admUnitNormals feasBar x).exists_isMinOn hne
    (continuous_id.sub continuous_const).norm.continuousOn

/-- Causal single-step transition of the online separation-response rotation procedure. -/
private def convExtStep {d : ℕ} (Kprev feasBar : Set (Euc d)) (x : Euc d)
    (rt : SepResponse d) : Set (Euc d) × Set (Euc d) × SepResponse d :=
  match rt.1 with
  | .feasible =>
    @dite _ (x ∈ Kprev) (Classical.propDecidable _)
      (fun _ ↦ (Kprev, insert x feasBar, (.feasible, 0)))
      (fun _ ↦
        let gHat : Euc d :=
          @dite _ (∃ g : Euc d, ‖g‖ = 1 ∧ Kprev ⊆ sepHalfspace g x) (Classical.propDecidable _)
            (fun h ↦ Classical.choose h) (fun _ ↦ 0)
        (Kprev, feasBar, (.infeasible, gHat)))
  | .infeasible =>
    let S := admUnitNormals feasBar x
    let gHat : Euc d :=
      @dite _ (∃ g ∈ S, IsMinOn (fun u ↦ ‖u - rt.2‖) S g) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ ↦ rt.2)
    (Kprev ∩ sepHalfspace gHat x, feasBar, (.infeasible, gHat))

/-- Iterative causal execution of the online hyperplane-rotation procedure over `m` queries. -/
private def convExtRun {d : ℕ} :
    (m : ℕ) → (Fin m → Euc d) → (Fin m → SepResponse d) →
      Set (Euc d) × Set (Euc d) × (Fin m → SepResponse d)
  | 0, _, _ => (Set.univ, ∅, Fin.elim0)
  | m + 1, xs, raw =>
    let prev := convExtRun m (fun i ↦ xs i.castSucc) (fun i ↦ raw i.castSucc)
    let x := xs (Fin.last m)
    let rt := raw (Fin.last m)
    @dite _ (∃ i : Fin m, xs i.castSucc = x) (Classical.propDecidable _)
      (fun hrep ↦ (prev.1, prev.2.1, Fin.snoc prev.2.2 (prev.2.2 (Classical.choose hrep))))
      (fun _ ↦
        let step := convExtStep prev.1 prev.2.1 x rt
        (step.1, step.2.1, Fin.snoc prev.2.2 step.2.2))

/-- Polyhedral outer set `K_m` maintained after `m` steps of the online separation procedure. -/
def convExtKt {d m : ℕ} (xs : Fin m → Euc d) (raw : Fin m → SepResponse d) : Set (Euc d) :=
  (convExtRun m xs raw).1

/-- Set of certified feasible query points maintained after `m` steps of the online separation
procedure. -/
def convExtFeasBar {d m : ℕ} (xs : Fin m → Euc d) (raw : Fin m → SepResponse d) : Set (Euc d) :=
  (convExtRun m xs raw).2.1

/-- Sequence of modified separation responses produced over `m` steps of the online separation
procedure. -/
def convExtResps {d m : ℕ} (xs : Fin m → Euc d) (raw : Fin m → SepResponse d) :
    Fin m → SepResponse d :=
  (convExtRun m xs raw).2.2

/-- Causal online separation filter transforming prefix queries and raw separation responses into
convex-extensible separation responses. -/
def convExtFilter (d T : ℕ) : OnlineSepFilter d T :=
  fun t xs raw ↦ convExtResps xs raw (Fin.last t.val)

theorem convExtFilter_def (d T : ℕ) (t : Fin T) (xs : Fin (t.val + 1) → Euc d)
    (raw : Fin (t.val + 1) → SepResponse d) :
    convExtFilter d T t xs raw = convExtResps xs raw (Fin.last t.val) := by rfl
theorem convExtKt_zero {d : ℕ} (xs : Fin 0 → Euc d) (raw : Fin 0 → SepResponse d) :
    convExtKt xs raw = Set.univ := by rfl
theorem convExtFeasBar_zero {d : ℕ} (xs : Fin 0 → Euc d) (raw : Fin 0 → SepResponse d) :
    convExtFeasBar xs raw = ∅ := by rfl

private lemma eq_last_or_castSucc {m : ℕ} (u : Fin (m + 1)) :
    u = Fin.last m ∨ ∃ i : Fin m, u = i.castSucc :=
  Fin.lastCases (Or.inl rfl) (fun i ↦ Or.inr ⟨i, rfl⟩) u

private lemma convExt_succ_of_rep {d m : ℕ} {xs : Fin (m + 1) → Euc d}
    {raw : Fin (m + 1) → SepResponse d} (hrep : ∃ i : Fin m, xs i.castSucc = xs (Fin.last m)) :
    let xs' : Fin m → Euc d := fun i ↦ xs i.castSucc
    let raw' : Fin m → SepResponse d := fun i ↦ raw i.castSucc
    convExtKt xs raw = convExtKt xs' raw' ∧
      convExtFeasBar xs raw = convExtFeasBar xs' raw' ∧
      convExtResps xs raw =
        Fin.snoc (convExtResps xs' raw') (convExtResps xs' raw' (Classical.choose hrep)) := by
  dsimp only [convExtKt, convExtFeasBar, convExtResps, convExtRun]
  rw [dite_eq_left_of_eq_true (eq_true hrep)]
  exact ⟨rfl, rfl, rfl⟩

private lemma convExt_succ_of_not_rep {d m : ℕ} {xs : Fin (m + 1) → Euc d}
    {raw : Fin (m + 1) → SepResponse d}
    (hrep : ¬ ∃ i : Fin m, xs i.castSucc = xs (Fin.last m)) :
    let xs' : Fin m → Euc d := fun i ↦ xs i.castSucc
    let raw' : Fin m → SepResponse d := fun i ↦ raw i.castSucc
    let step := convExtStep (convExtKt xs' raw') (convExtFeasBar xs' raw')
      (xs (Fin.last m)) (raw (Fin.last m))
    convExtKt xs raw = step.1 ∧
      convExtFeasBar xs raw = step.2.1 ∧
      convExtResps xs raw = Fin.snoc (convExtResps xs' raw') step.2.2 := by
  dsimp only [convExtKt, convExtFeasBar, convExtResps, convExtRun]
  rw [dite_eq_right_of_eq_false (eq_false hrep)]
  exact ⟨rfl, rfl, rfl⟩

private lemma convExtResps_castSucc {d m : ℕ} (xs : Fin (m + 1) → Euc d)
    (raw : Fin (m + 1) → SepResponse d) (i : Fin m) :
    convExtResps xs raw i.castSucc =
      convExtResps (fun j ↦ xs j.castSucc) (fun j ↦ raw j.castSucc) i := by
  by_cases hrep : ∃ k : Fin m, xs k.castSucc = xs (Fin.last m)
  · rw [(convExt_succ_of_rep hrep).2.2, Fin.snoc_castSucc]
  · rw [(convExt_succ_of_not_rep hrep).2.2, Fin.snoc_castSucc]

private lemma convExtResps_prefix {d : ℕ} {j m : ℕ} (hjm : j ≤ m) (xs : Fin m → Euc d)
    (raw : Fin m → SepResponse d) (i : Fin j) :
    convExtResps xs raw ⟨i.val, Nat.lt_of_lt_of_le i.isLt hjm⟩ =
      convExtResps (fun k : Fin j ↦ xs ⟨k.val, Nat.lt_of_lt_of_le k.isLt hjm⟩)
        (fun k : Fin j ↦ raw ⟨k.val, Nat.lt_of_lt_of_le k.isLt hjm⟩) i := by
  induction m with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hjm
    exact Fin.elim0 i
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hjm with rfl | hlt
    · rfl
    · have hle : j ≤ m := Nat.le_of_lt_succ hlt
      have heq : (⟨i.val, Nat.lt_of_lt_of_le i.isLt hjm⟩ : Fin (m + 1)) =
          (⟨i.val, Nat.lt_of_lt_of_le i.isLt hle⟩ : Fin m).castSucc := rfl
      rw [heq, convExtResps_castSucc]
      exact ih hle (fun k ↦ xs k.castSucc) (fun k ↦ raw k.castSucc)

/-- Evaluating `convExtFilter d T` causally at step `t` matches step `t` of `convExtResps`. -/
theorem convExtFilter_eq_convExtResps {d T : ℕ} (xs : Fin T → Euc d)
    (raw : Fin T → SepResponse d) (t : Fin T) :
    convExtFilter d T t (fun j ↦ xs ⟨j.val, Nat.lt_of_lt_of_le j.isLt t.isLt⟩)
      (fun j ↦ raw ⟨j.val, Nat.lt_of_lt_of_le j.isLt t.isLt⟩) = convExtResps xs raw t := by
  rw [convExtFilter_def]
  exact (convExtResps_prefix t.isLt xs raw (Fin.last t.val)).symm

/-- On a single infeasible query with a unit outer normal, `convExtKt` is the corresponding closed
separating halfspace. -/
theorem convExtKt_one_infeasible {d : ℕ} (xs : Fin 1 → Euc d) (raw : Fin 1 → SepResponse d)
    (hflag : (raw 0).1 = .infeasible) (hnorm : ‖(raw 0).2‖ = 1) :
    convExtKt xs raw = sepHalfspace (raw 0).2 (xs 0) := by
  have hnotrep : ¬ ∃ i : Fin 0, xs i.castSucc = xs (Fin.last 0) := fun ⟨i, _⟩ ↦ Fin.elim0 i
  rw [(convExt_succ_of_not_rep hnotrep).1, convExtKt_zero, convExtFeasBar_zero]
  change (convExtStep Set.univ ∅ (xs 0) (raw 0)).1 = _
  dsimp only [convExtStep]
  split
  · rename_i heq
    rw [hflag] at heq
    cases heq
  · have hmem : (raw 0).2 ∈ admUnitNormals ∅ (xs 0) := ⟨hnorm, Set.empty_subset _⟩
    have hmin : IsMinOn (fun u : Euc d ↦ ‖u - (raw 0).2‖) (admUnitNormals ∅ (xs 0)) (raw 0).2 :=
      fun _ _ ↦ by simp
    have hex : ∃ g ∈ admUnitNormals ∅ (xs 0),
        IsMinOn (fun u ↦ ‖u - (raw 0).2‖) (admUnitNormals ∅ (xs 0)) g := ⟨(raw 0).2, hmem, hmin⟩
    have hchoose : Classical.choose hex = (raw 0).2 := by
      have hspec : ‖Classical.choose hex - (raw 0).2‖ ≤ ‖(raw 0).2 - (raw 0).2‖ :=
        isMinOn_iff.mp (Classical.choose_spec hex).2 (raw 0).2 hmem
      rw [sub_self, norm_zero] at hspec
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hspec)
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hex), hchoose, Set.univ_inter]

/-- Repeated queries receive identical modified separation responses under `convExtResps`. -/
theorem convExtResps_eq_of_query_eq {d m : ℕ} (xs : Fin m → Euc d) (raw : Fin m → SepResponse d)
    {s t : Fin m} (hst : xs s = xs t) : convExtResps xs raw s = convExtResps xs raw t := by
  induction m with
  | zero => exact Fin.elim0 s
  | succ m ih =>
    let xs' : Fin m → Euc d := fun i ↦ xs i.castSucc
    let raw' : Fin m → SepResponse d := fun i ↦ raw i.castSucc
    have ih' : ∀ i j : Fin m, xs' i = xs' j →
        convExtResps xs' raw' i = convExtResps xs' raw' j := fun i j hij ↦ ih xs' raw' hij
    rcases eq_last_or_castSucc s with rfl | ⟨i, rfl⟩ <;>
    rcases eq_last_or_castSucc t with rfl | ⟨j, rfl⟩
    · rfl
    · have hrep : ∃ k : Fin m, xs k.castSucc = xs (Fin.last m) := ⟨j, hst.symm⟩
      rw [(convExt_succ_of_rep hrep).2.2, Fin.snoc_last, Fin.snoc_castSucc]
      exact ih' (Classical.choose hrep) j ((Classical.choose_spec hrep).trans hst)
    · have hrep : ∃ k : Fin m, xs k.castSucc = xs (Fin.last m) := ⟨i, hst⟩
      rw [(convExt_succ_of_rep hrep).2.2, Fin.snoc_castSucc, Fin.snoc_last]
      exact ih' i (Classical.choose hrep) (hst.trans (Classical.choose_spec hrep).symm)
    · rw [convExtResps_castSucc, convExtResps_castSucc]
      exact ih' i j hst

/-- The polyhedral set `convExtKt xs raw` is always closed and convex. -/
theorem isClosed_and_convex_convExtKt {d m : ℕ} (xs : Fin m → Euc d)
    (raw : Fin m → SepResponse d) :
    IsClosed (convExtKt xs raw) ∧ Convex ℝ (convExtKt xs raw) := by
  classical
  induction m with
  | zero => exact ⟨isClosed_univ, convex_univ⟩
  | succ m ih =>
    obtain ⟨hcl, hcv⟩ := ih (fun i ↦ xs i.castSucc) (fun i ↦ raw i.castSucc)
    by_cases hrep : ∃ i : Fin m, xs i.castSucc = xs (Fin.last m)
    · rw [(convExt_succ_of_rep hrep).1]
      exact ⟨hcl, hcv⟩
    · rw [(convExt_succ_of_not_rep hrep).1]
      dsimp only [convExtStep]
      cases (raw (Fin.last m)).1 with
      | feasible =>
        dsimp only
        by_cases hxK :
            xs (Fin.last m) ∈ convExtKt (fun i ↦ xs i.castSucc) (fun i ↦ raw i.castSucc)
        · rw [dite_eq_left_of_eq_true (eq_true hxK)]; exact ⟨hcl, hcv⟩
        · rw [dite_eq_right_of_eq_false (eq_false hxK)]; exact ⟨hcl, hcv⟩
      | infeasible =>
        exact ⟨hcl.inter (isClosed_sepHalfspace _ _), hcv.inter (convex_sepHalfspace _ _)⟩

theorem isClosed_convExtKt {d m : ℕ} (xs : Fin m → Euc d) (raw : Fin m → SepResponse d) :
    IsClosed (convExtKt xs raw) := (isClosed_and_convex_convExtKt xs raw).1

theorem convex_convExtKt {d m : ℕ} (xs : Fin m → Euc d) (raw : Fin m → SepResponse d) :
    Convex ℝ (convExtKt xs raw) := (isClosed_and_convex_convExtKt xs raw).2

private lemma deepInterior_subset_sepHalfspace_of_close {d : ℕ} {C : Set (Euc d)} {R η : ℝ}
    {x g gHat : Euc d} (hR : 0 < R) (hη : 0 ≤ η) (hC_ball : C ⊆ Metric.closedBall 0 R)
    (hx_ball : x ∈ Metric.closedBall 0 R) (hg_unit : ‖g‖ = 1) (hg_sep : C ⊆ sepHalfspace g x)
    (hdist : ‖gHat - g‖ ≤ η / (2 * R)) :
    deepInterior C η ⊆ sepHalfspace gHat x := by
  intro z hz
  rw [mem_deepInterior_iff] at hz
  obtain ⟨hzC, hz_ball⟩ := hz
  have hwC : z + η • g ∈ C := by
    refine hz_ball ?_
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hη, hg_unit, mul_one]
  have hw_sep : ⟪g, z + η • g⟫_ℝ ≤ ⟪g, x⟫_ℝ := mem_sepHalfspace_iff.mp (hg_sep hwC)
  have hgg : ⟪g, g⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hg_unit, one_pow]
  have hgz : ⟪g, z - x⟫_ℝ ≤ -η := by
    rw [inner_add_right, real_inner_smul_right, hgg, mul_one] at hw_sep
    have hsub : ⟪g, z - x⟫_ℝ = ⟪g, z⟫_ℝ - ⟪g, x⟫_ℝ := inner_sub_right (𝕜 := ℝ) g z x
    linarith
  have hzx_norm : ‖z - x‖ ≤ 2 * R := by
    have hz_norm : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hC_ball hzC
    have hx_norm : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx_ball
    linarith [norm_sub_le z x]
  have hdiff_inner : ⟪gHat - g, z - x⟫_ℝ ≤ η := by
    calc ⟪gHat - g, z - x⟫_ℝ
        ≤ ‖gHat - g‖ * ‖z - x‖ := real_inner_le_norm _ _
      _ ≤ (η / (2 * R)) * (2 * R) :=
          mul_le_mul hdist hzx_norm (norm_nonneg _) (div_nonneg hη (by positivity))
      _ = η := by field_simp [hR.ne']
  rw [mem_sepHalfspace_iff]
  have hsplit : ⟪gHat, z⟫_ℝ - ⟪gHat, x⟫_ℝ = ⟪g, z - x⟫_ℝ + ⟪gHat - g, z - x⟫_ℝ := by
    rw [← inner_sub_right (𝕜 := ℝ), ← inner_add_left (𝕜 := ℝ), add_sub_cancel]
  linarith

private lemma convExt_invariant {d m : ℕ} {C : Set (Euc d)} {R η : ℝ}
    {xs : Fin m → Euc d} {raw : Fin m → SepResponse d}
    (hR : 0 < R) (hη : 0 ≤ η) (hC_ball : C ⊆ Metric.closedBall 0 R)
    (hdeep_ne : (deepInterior C η).Nonempty)
    (hxs : ∀ i : Fin m, xs i ∈ Metric.closedBall 0 R)
    (hraw : ∀ i : Fin m, IsApproxSepResponse C R η (xs i) (raw i)) :
    deepInterior C η ⊆ convExtKt xs raw ∧
      convExtFeasBar xs raw ⊆ convExtKt xs raw ∩ C ∧
      (∀ i : Fin m, (convExtResps xs raw i).1 = .feasible → xs i ∈ convExtFeasBar xs raw) ∧
      (∀ i : Fin m, IsExactSepResponse (convExtKt xs raw ∩ C) (xs i) (convExtResps xs raw i)) := by
  classical
  induction m with
  | zero =>
    exact ⟨subset_univ _, empty_subset _, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    let xs' : Fin m → Euc d := fun i ↦ xs i.castSucc
    let raw' : Fin m → SepResponse d := fun i ↦ raw i.castSucc
    obtain ⟨hdeep_prev, hF_prev, hfeas_prev, hexact_prev⟩ :=
      ih (fun i ↦ hxs i.castSucc) (fun i ↦ hraw i.castSucc)
    let Kprev := convExtKt xs' raw'
    let Fprev := convExtFeasBar xs' raw'
    let rprev := convExtResps xs' raw'
    let x := xs (Fin.last m)
    let rt := raw (Fin.last m)
    have hx_ball : x ∈ Metric.closedBall 0 R := hxs (Fin.last m)
    have hrt : IsApproxSepResponse C R η x rt := hraw (Fin.last m)
    by_cases hrep : ∃ i : Fin m, xs i.castSucc = x
    · obtain ⟨hK_eq, hF_eq, hr_eq⟩ := convExt_succ_of_rep (raw := raw) hrep
      rw [hK_eq, hF_eq, hr_eq]
      refine ⟨hdeep_prev, hF_prev, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun j hj ↦
          hfeas_prev j (by simpa [Fin.snoc_castSucc] using hj)) i
        rw [Fin.snoc_last]; intro hf
        have hi₀ := hfeas_prev (Classical.choose hrep) hf
        rwa [Classical.choose_spec hrep] at hi₀
      · intro i
        refine Fin.lastCases ?_ (fun j ↦ by simpa [Fin.snoc_castSucc] using hexact_prev j) i
        rw [Fin.snoc_last]
        have hex₀ := hexact_prev (Classical.choose hrep)
        rwa [Classical.choose_spec hrep] at hex₀
    · obtain ⟨hK_eq, hF_eq, hr_eq⟩ := convExt_succ_of_not_rep (raw := raw) hrep
      rw [hK_eq, hF_eq, hr_eq]
      change deepInterior C η ⊆ (convExtStep Kprev Fprev x rt).1 ∧
        (convExtStep Kprev Fprev x rt).2.1 ⊆ (convExtStep Kprev Fprev x rt).1 ∩ C ∧
        (∀ i : Fin (m + 1),
          (Fin.snoc (α := fun _ ↦ SepResponse d) rprev
            (convExtStep Kprev Fprev x rt).2.2 i).1 = SepFlag.feasible →
            xs i ∈ (convExtStep Kprev Fprev x rt).2.1) ∧
        (∀ i : Fin (m + 1),
          IsExactSepResponse ((convExtStep Kprev Fprev x rt).1 ∩ C) (xs i)
            (Fin.snoc (α := fun _ ↦ SepResponse d) rprev
              (convExtStep Kprev Fprev x rt).2.2 i))
      dsimp only [convExtStep]
      cases hflag : rt.1 with
      | feasible =>
        dsimp only
        have hxC : x ∈ C := hrt.feasible_iff.mp hflag
        by_cases hxK : x ∈ Kprev
        · rw [dite_eq_left_of_eq_true (eq_true hxK)]
          dsimp only
          refine ⟨hdeep_prev, Set.insert_subset ⟨hxK, hxC⟩ hF_prev, ?_, ?_⟩
          · intro i
            refine Fin.lastCases (fun _ ↦ Set.mem_insert x Fprev) (fun j hj ↦
              Set.mem_insert_of_mem x (hfeas_prev j (by simpa [Fin.snoc_castSucc] using hj))) i
          · intro i
            refine Fin.lastCases ?_ (fun j ↦ by simpa [Fin.snoc_castSucc] using hexact_prev j) i
            rw [Fin.snoc_last, isExactSepResponse_iff]
            exact ⟨fun _ ↦ rfl, fun hnx ↦ (hnx ⟨hxK, hxC⟩).elim⟩
        · rw [dite_eq_right_of_eq_false (eq_false hxK)]
          dsimp only
          have hK_ne : Kprev.Nonempty := hdeep_ne.mono hdeep_prev
          have hsep_ex : ∃ g : Euc d, ‖g‖ = 1 ∧ Kprev ⊆ sepHalfspace g x :=
            exists_unit_sepHalfspace_of_notMem hK_ne (isClosed_convExtKt xs' raw')
              (convex_convExtKt xs' raw') hxK
          refine ⟨hdeep_prev, hF_prev, ?_, ?_⟩
          · intro i
            refine Fin.lastCases ?_ (fun j hj ↦
              hfeas_prev j (by simpa [Fin.snoc_castSucc] using hj)) i
            rw [Fin.snoc_last]; intro hf; exact SepFlag.noConfusion hf
          · intro i
            refine Fin.lastCases ?_ (fun j ↦ by simpa [Fin.snoc_castSucc] using hexact_prev j) i
            rw [Fin.snoc_last, dite_eq_left_of_eq_true (eq_true hsep_ex)]
            obtain ⟨hg_unit, hg_sub⟩ := Classical.choose_spec hsep_ex
            rw [isExactSepResponse_iff]
            exact ⟨fun hxKC ↦ (hxK hxKC.1).elim,
              fun _ ↦ ⟨rfl, hg_unit, Set.inter_subset_left.trans hg_sub⟩⟩
      | infeasible =>
        dsimp only
        have hx_notC : x ∉ C := hrt.infeasible_iff.mp hflag
        obtain ⟨_, _, g, hg_unit, hg_sep, hg_dist⟩ := hrt.2 hx_notC
        let S := admUnitNormals Fprev x
        have hg_memS : g ∈ S :=
          ⟨hg_unit, (hF_prev.trans Set.inter_subset_right).trans hg_sep⟩
        have hmin_ex := exists_min_admUnitNormals (gTil := rt.2) ⟨g, hg_memS⟩
        let gHat : Euc d :=
          if h : ∃ u ∈ S, IsMinOn (fun v ↦ ‖v - rt.2‖) S u then Classical.choose h else rt.2
        have hgHat_eq : gHat = Classical.choose hmin_ex :=
          dite_eq_left_of_eq_true (eq_true hmin_ex)
        obtain ⟨⟨hgHat_unit, hgHat_F⟩, hgHat_min⟩ := Classical.choose_spec hmin_ex
        rw [← hgHat_eq] at hgHat_unit hgHat_F hgHat_min
        have hgHat_rt : ‖gHat - rt.2‖ ≤ η / (4 * R) := by
          have hle : ‖gHat - rt.2‖ ≤ ‖g - rt.2‖ := hgHat_min hg_memS
          rw [norm_sub_rev g rt.2] at hle
          exact hle.trans hg_dist
        have hgHat_g : ‖gHat - g‖ ≤ η / (2 * R) := by
          calc ‖gHat - g‖
              ≤ ‖gHat - rt.2‖ + ‖rt.2 - g‖ := norm_sub_le_norm_sub_add_norm_sub gHat rt.2 g
            _ ≤ η / (4 * R) + η / (4 * R) := add_le_add hgHat_rt hg_dist
            _ = η / (2 * R) := by ring
        have hdeep_new : deepInterior C η ⊆ Kprev ∩ sepHalfspace gHat x :=
          subset_inter hdeep_prev
            (deepInterior_subset_sepHalfspace_of_close hR hη hC_ball hx_ball hg_unit hg_sep
              hgHat_g)
        have hF_new : Fprev ⊆ (Kprev ∩ sepHalfspace gHat x) ∩ C :=
          subset_inter (subset_inter (hF_prev.trans Set.inter_subset_left) hgHat_F)
            (hF_prev.trans Set.inter_subset_right)
        refine ⟨hdeep_new, hF_new, ?_, ?_⟩
        · intro i
          refine Fin.lastCases ?_ (fun j hj ↦
            hfeas_prev j (by simpa [Fin.snoc_castSucc] using hj)) i
          rw [Fin.snoc_last]; intro hf; exact SepFlag.noConfusion hf
        · intro i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · rw [Fin.snoc_last, isExactSepResponse_iff]
            exact ⟨fun hxKC ↦ (hx_notC hxKC.2).elim,
              fun _ ↦ ⟨rfl, hgHat_unit, Set.inter_subset_left.trans Set.inter_subset_right⟩⟩
          · rw [Fin.snoc_castSucc]
            have hex_j := hexact_prev j
            rw [isExactSepResponse_iff] at hex_j ⊢
            refine ⟨fun hxj ↦ hex_j.1 ⟨hxj.1.1, hxj.2⟩, fun hnxj ↦ ?_⟩
            have hnot_prev : xs' j ∉ Kprev ∩ C := fun hprev ↦
              hnxj (hF_new (hfeas_prev j (hex_j.1 hprev)))
            obtain ⟨hinf, hunit, hsub⟩ := hex_j.2 hnot_prev
            exact ⟨hinf, hunit,
              (Set.inter_subset_inter_left C Set.inter_subset_left).trans hsub⟩

/-- At every step `m`, under `η`-approximate separation responses at queries in `closedBall 0 R`
with `(deepInterior C η).Nonempty`, the set `convExtKt xs raw ∩ C` is a convex separation extension
of `convExtResps xs raw` and `deepInterior C η ⊆ convExtKt xs raw`. -/
theorem lemma_KConvExt {d m : ℕ} {C : Set (Euc d)} {R η : ℝ}
    {xs : Fin m → Euc d} {raw : Fin m → SepResponse d}
    (hR : 0 < R) (hη : 0 ≤ η) (hC_conv : Convex ℝ C) (hC_ball : C ⊆ Metric.closedBall 0 R)
    (hdeep : (deepInterior C η).Nonempty)
    (hxs : ∀ i : Fin m, xs i ∈ Metric.closedBall 0 R)
    (hraw : ∀ i : Fin m, IsApproxSepResponse C R η (xs i) (raw i)) :
    deepInterior C η ⊆ convExtKt xs raw ∧
      IsConvexSepExtension xs (convExtResps xs raw) (convExtKt xs raw ∩ C) := by
  obtain ⟨hdeep_sub, -, -, hexact⟩ := convExt_invariant hR hη hC_ball hdeep hxs hraw
  have hK_ne : (convExtKt xs raw ∩ C).Nonempty :=
    hdeep.mono (subset_inter hdeep_sub (deepInterior_subset C η))
  refine ⟨hdeep_sub, ?_⟩
  rw [isConvexSepExtension_iff]
  exact ⟨hK_ne, (convex_convExtKt xs raw).inter hC_conv, hexact⟩

/-- Online convex extensibility of separation responses: for any convex set `C ⊆ closedBall 0 R`
with `(deepInterior C η).Nonempty`, queries `xs : Fin T → Euc d` in `closedBall 0 R`, and raw
`η`-approximate separation responses `raw`, the causal online filter `convExtFilter d T` produces
responses `resps` admitting the convex extension `K = convExtKt xs raw ∩ C` satisfying
`deepInterior C η ⊆ K ⊆ C`, closedness when `C` is closed, and consistency on repeated queries. -/
theorem thm_cvxExt {d T : ℕ} {C : Set (Euc d)} {R η : ℝ}
    {xs : Fin T → Euc d} {raw : Fin T → SepResponse d}
    (hR : 0 < R) (hη : 0 ≤ η) (hC_conv : Convex ℝ C) (hC_ball : C ⊆ Metric.closedBall 0 R)
    (hdeep : (deepInterior C η).Nonempty)
    (hxs : ∀ t : Fin T, xs t ∈ Metric.closedBall 0 R)
    (hraw : ∀ t : Fin T, IsApproxSepResponse C R η (xs t) (raw t)) :
    let resps : Fin T → SepResponse d := fun t ↦
      convExtFilter d T t (fun j ↦ xs ⟨j.val, Nat.lt_of_lt_of_le j.isLt t.isLt⟩)
        (fun j ↦ raw ⟨j.val, Nat.lt_of_lt_of_le j.isLt t.isLt⟩)
    ∃ K : Set (Euc d),
      IsConvexSepExtension xs resps K ∧
      deepInterior C η ⊆ K ∧
      K ⊆ C ∧
      (IsClosed C → IsClosed K) ∧
      (∀ s t : Fin T, xs s = xs t → resps s = resps t) := by
  have hresps_eq : (fun t : Fin T ↦
      convExtFilter d T t (fun j ↦ xs ⟨j.val, Nat.lt_of_lt_of_le j.isLt t.isLt⟩)
        (fun j ↦ raw ⟨j.val, Nat.lt_of_lt_of_le j.isLt t.isLt⟩)) = convExtResps xs raw :=
    funext (convExtFilter_eq_convExtResps xs raw)
  obtain ⟨hdeep_sub, hext⟩ := lemma_KConvExt hR hη hC_conv hC_ball hdeep hxs hraw
  refine ⟨convExtKt xs raw ∩ C, ?_, subset_inter hdeep_sub (deepInterior_subset C η),
    Set.inter_subset_right, fun hC_closed ↦ (isClosed_convExtKt xs raw).inter hC_closed, ?_⟩
  · rwa [hresps_eq]
  · intro s t hst
    simpa only [convExtFilter_eq_convExtResps] using convExtResps_eq_of_query_eq xs raw hst

/-! ### 2. Deep-Interior Objective Bound and Constrained Black-Box Transfer -/

/-- Deep-interior near-optimality bound: for every constrained instance `(f, C)` in
`InClassI M R ρ f C` with `0 ≤ M`, `0 < ρ`, and `0 ≤ ηC ≤ ρ`, there exists a point
`x ∈ deepInterior C ηC` such that `f x ≤ optVal C f + 2 * ηC * M * R / ρ`. -/
theorem exists_deepInterior_apply_le_optVal_add {d : ℕ} {f : Euc d → ℝ} {C : Set (Euc d)}
    {M R ρ ηC : ℝ} (hFC : InClassI M R ρ f C) (hM : 0 ≤ M) (hρ : 0 < ρ)
    (hηC : 0 ≤ ηC) (hηρ : ηC ≤ ρ) :
    ∃ x ∈ deepInterior C ηC, f x ≤ optVal C f + 2 * ηC * M * R / ρ := by
  have hFC' := hFC
  rw [inClassI_iff] at hFC'
  obtain ⟨_, hf_lip, _, hC_conv, hC_ball, c₀, hc₀_ball⟩ := hFC'
  obtain ⟨xStar, hxStarC, hmin⟩ := hFC.exists_isMinOn hρ.le
  have hopt : optVal C f = f xStar := optVal_eq_of_isMinOn hxStarC hmin
  let α : ℝ := ηC / ρ
  have hα_nonneg : 0 ≤ α := div_nonneg hηC hρ.le
  have hα_le_one : α ≤ 1 := (div_le_one hρ).mpr hηρ
  have h1α_nonneg : 0 ≤ 1 - α := sub_nonneg.mpr hα_le_one
  have hc₀C : c₀ ∈ C := hc₀_ball (Metric.mem_closedBall_self hρ.le)
  let x : Euc d := (1 - α) • xStar + α • c₀
  have hxC : x ∈ C := hC_conv hxStarC hc₀C h1α_nonneg hα_nonneg (sub_add_cancel 1 α)
  have hx_deep : x ∈ deepInterior C ηC := by
    rw [mem_deepInterior_iff]
    refine ⟨hxC, fun z hz ↦ ?_⟩
    rcases eq_or_lt_of_le hηC with rfl | hη_pos
    · have hz_eq : z = x := by simpa [Metric.mem_closedBall] using hz
      exact hz_eq ▸ hxC
    · let u := z - x
      have hu_norm : ‖u‖ ≤ ηC := by simpa [u, Metric.mem_closedBall, dist_eq_norm] using hz
      let w := c₀ + (ρ / ηC) • u
      have hwC : w ∈ C := by
        refine hc₀_ball ?_
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (div_nonneg hρ.le hη_pos.le)]
        calc (ρ / ηC) * ‖u‖ ≤ (ρ / ηC) * ηC :=
            mul_le_mul_of_nonneg_left hu_norm (div_nonneg hρ.le hη_pos.le)
          _ = ρ := div_mul_cancel₀ ρ hη_pos.ne'
      have hz_comb : (1 - α) • xStar + α • w = z := by
        have hmul : α * (ρ / ηC) = 1 := by
          dsimp only [α]; field_simp [hρ.ne', hη_pos.ne']
        dsimp only [w, x, u]
        rw [smul_add, smul_smul, hmul, one_smul]
        abel
      exact hz_comb ▸ hC_conv hxStarC hwC h1α_nonneg hα_nonneg (sub_add_cancel 1 α)
  refine ⟨x, hx_deep, ?_⟩
  have hdiff : x - xStar = α • (c₀ - xStar) := by
    dsimp only [x]; rw [sub_smul, one_smul, smul_sub]; abel
  have hc₀_norm : ‖c₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hC_ball hc₀C
  have hxS_norm : ‖xStar‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hC_ball hxStarC
  have hcs_norm : ‖c₀ - xStar‖ ≤ 2 * R := by linarith [norm_sub_le c₀ xStar]
  have hx_norm : ‖x - xStar‖ ≤ α * (2 * R) := by
    rw [hdiff, norm_smul, Real.norm_of_nonneg hα_nonneg]
    exact mul_le_mul_of_nonneg_left hcs_norm hα_nonneg
  have hlip_bound : f x - f xStar ≤ M * ‖x - xStar‖ := by
    have h := hf_lip.mono le_rfl x xStar
    rw [isMLipschitz_iff] at hf_lip
    exact (le_abs_self _).trans (hf_lip x xStar)
  have hprod : M * ‖x - xStar‖ ≤ 2 * ηC * M * R / ρ := by
    calc M * ‖x - xStar‖
        ≤ M * ((ηC / ρ) * (2 * R)) := mul_le_mul_of_nonneg_left hx_norm hM
      _ = 2 * ηC * M * R / ρ := by ring
  linarith [hopt]

/-- Causal online downward-shifted max-affine first-order state over `m + 1` queries. -/
def foShiftRunPos {d : ℕ} :
    (k : ℕ) → (Fin (k + 1) → Euc d) → (Fin (k + 1) → FirstOrderPair d) →
      (Euc d → ℝ) × (Fin (k + 1) → FirstOrderPair d)
  | 0, xs, raw =>
    let x₀ := xs 0
    let r₀ := raw 0
    (fun z ↦ r₀.1 + ⟪r₀.2, z - x₀⟫_ℝ, fun _ ↦ r₀)
  | k + 1, xs, raw =>
    let prev := foShiftRunPos k (fun i ↦ xs i.castSucc) (fun i ↦ raw i.castSucc)
    let x := xs (Fin.last (k + 1))
    let rt := raw (Fin.last (k + 1))
    @dite _ (∃ i : Fin (k + 1), xs i.castSucc = x) (Classical.propDecidable _)
      (fun hrep ↦ (prev.1, Fin.snoc prev.2 (prev.2 (Classical.choose hrep))))
      (fun _ ↦
        let ell : Euc d → ℝ := fun z ↦ rt.1 + ⟪rt.2, z - x⟫_ℝ
        let sStar : ℝ := Finset.sup' Finset.univ Finset.univ_nonempty
          (fun i : Fin (k + 1) ↦ max (0 : ℝ) (ell (xs i.castSucc) - prev.1 (xs i.castSucc)))
        let Fnew : Euc d → ℝ := fun z ↦ max (prev.1 z) (ell z - sStar)
        let gHat : Euc d :=
          @dite _ (prev.1 x ≤ ell x - sStar) (Classical.propDecidable _)
            (fun _ ↦ rt.2)
            (fun _ ↦
              @dite _ (∃ v, v ∈ Optimization.hilbertSubdiff prev.1 x) (Classical.propDecidable _)
                (fun hne ↦ Classical.choose hne) (fun _ ↦ rt.2))
        (Fnew, Fin.snoc prev.2 (Fnew x, gHat)))

/-- Causal online first-order filter returning the step-`t` modified first-order pair of
`foShiftRunPos`. -/
def foShiftFilter (d T : ℕ) : OnlineFirstOrderFilter d T :=
  fun t xs raw ↦ (foShiftRunPos t.val xs raw).2 (Fin.last t.val)

private lemma foShiftRunPos_castSucc {d k : ℕ} (xs : Fin (k + 2) → Euc d)
    (raw : Fin (k + 2) → FirstOrderPair d) (i : Fin (k + 1)) :
    (foShiftRunPos (k + 1) xs raw).2 i.castSucc =
      (foShiftRunPos k (fun j ↦ xs j.castSucc) (fun j ↦ raw j.castSucc)).2 i := by
  dsimp only [foShiftRunPos]
  by_cases hrep : ∃ j : Fin (k + 1), xs j.castSucc = xs (Fin.last (k + 1))
  · rw [dite_eq_left_of_eq_true (eq_true hrep)]; dsimp only; rw [Fin.snoc_castSucc]
  · rw [dite_eq_right_of_eq_false (eq_false hrep)]; dsimp only; rw [Fin.snoc_castSucc]

private lemma foShiftRunPos_prefix {d : ℕ} {j k : ℕ} (hjk : j ≤ k)
    (xs : Fin (k + 1) → Euc d) (raw : Fin (k + 1) → FirstOrderPair d) (i : Fin (j + 1)) :
    (foShiftRunPos k xs raw).2 ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_succ hjk)⟩ =
      (foShiftRunPos j
        (fun m : Fin (j + 1) ↦ xs ⟨m.val, Nat.lt_of_lt_of_le m.isLt (Nat.succ_le_succ hjk)⟩)
        (fun m : Fin (j + 1) ↦ raw ⟨m.val, Nat.lt_of_lt_of_le m.isLt (Nat.succ_le_succ hjk)⟩)).2
        i := by
  induction k with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hjk
    rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · rfl
    · have hle : j ≤ k := Nat.le_of_lt_succ hlt
      have heq : (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_succ hjk)⟩ : Fin (k + 2)) =
          (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_succ hle)⟩ : Fin (k + 1)).castSucc := rfl
      rw [heq, foShiftRunPos_castSucc]
      exact ih hle (fun m ↦ xs m.castSucc) (fun m ↦ raw m.castSucc)

private lemma affine_convexOn_and_lipschitz {d : ℕ} (c : ℝ) (g x₀ : Euc d) {M' : ℝ}
    (hg : ‖g‖ ≤ M') :
    ConvexOn ℝ Set.univ (fun z : Euc d ↦ c + ⟪g, z - x₀⟫_ℝ) ∧
      IsMLipschitz M' (fun z : Euc d ↦ c + ⟪g, z - x₀⟫_ℝ) := by
  refine ⟨?_, ?_⟩
  · refine ⟨convex_univ, fun u _ v _ a b _ _ hab ↦ ?_⟩
    dsimp only [smul_eq_mul]
    have hlin : a • u + b • v - x₀ = a • (u - x₀) + b • (v - x₀) := by
      calc a • u + b • v - x₀
          = a • u + b • v - (a + b) • x₀ := by rw [hab, one_smul]
        _ = a • (u - x₀) + b • (v - x₀) := by rw [add_smul, smul_sub, smul_sub]; abel
    rw [hlin, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    linarith [show c = (a + b) * c by rw [hab, one_mul]]
  · rw [isMLipschitz_iff]
    intro u v
    have hdiff : (c + ⟪g, u - x₀⟫_ℝ) - (c + ⟪g, v - x₀⟫_ℝ) = ⟪g, u - v⟫_ℝ := by
      have hsub : ⟪g, u - x₀⟫_ℝ - ⟪g, v - x₀⟫_ℝ = ⟪g, u - v⟫_ℝ := by
        rw [← inner_sub_right (𝕜 := ℝ)]
        congr 1; abel
      linarith
    rw [hdiff]
    exact (abs_real_inner_le_norm g (u - v)).trans
      (mul_le_mul_of_nonneg_right hg (norm_nonneg _))

private lemma approxFO_linear_le {d : ℕ} {f : Euc d → ℝ} {R η : ℝ} {x z : Euc d}
    {rt : FirstOrderPair d} {g : Euc d} (hR : 0 < R) (hη : 0 ≤ η)
    (hx : x ∈ Metric.closedBall 0 R) (hz : z ∈ Metric.closedBall 0 R)
    (hg_sub : g ∈ Optimization.hilbertSubdiff f x) (hg_dist : ‖rt.2 - g‖ ≤ η / (2 * R)) :
    rt.1 + ⟪rt.2, z - x⟫_ℝ ≤ f z + (rt.1 - f x) + η := by
  have hzx : ‖z - x‖ ≤ 2 * R := by
    have hz_n : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hx_n : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    linarith [norm_sub_le z x]
  have hsub_z : f x + ⟪g, z - x⟫_ℝ ≤ f z := Optimization.mem_hilbertSubdiff_iff.mp hg_sub z
  have herr_z : ⟪rt.2 - g, z - x⟫_ℝ ≤ η := by
    calc ⟪rt.2 - g, z - x⟫_ℝ
        ≤ ‖rt.2 - g‖ * ‖z - x‖ := real_inner_le_norm _ _
      _ ≤ (η / (2 * R)) * (2 * R) :=
          mul_le_mul hg_dist hzx (norm_nonneg _) (div_nonneg hη (by positivity))
      _ = η := by field_simp [hR.ne']
  have hsplit : ⟪rt.2, z - x⟫_ℝ = ⟪g, z - x⟫_ℝ + ⟪rt.2 - g, z - x⟫_ℝ := by
    rw [← inner_add_left (𝕜 := ℝ), add_sub_cancel]
  linarith

private lemma foShiftRunPos_step_distinct {d k : ℕ} {f Fprev : Euc d → ℝ} {M R η : ℝ}
    {xs : Fin (k + 2) → Euc d} {rprev : Fin (k + 1) → FirstOrderPair d} {rt : FirstOrderPair d}
    (hR : 0 < R) (hM : 0 ≤ M) (hη : 0 ≤ η) (hf_lip : IsMLipschitz M f)
    (hxs : ∀ i : Fin (k + 2), xs i ∈ Metric.closedBall 0 R)
    (hrt : IsApproxFirstOrderPair f R η (xs (Fin.last (k + 1))) rt)
    (hrep : ¬ ∃ i : Fin (k + 1), xs i.castSucc = xs (Fin.last (k + 1)))
    (hconv_prev : ConvexOn ℝ Set.univ Fprev)
    (hlip_prev : IsMLipschitz (M + η / (2 * R)) Fprev)
    (hpairs_prev : ∀ j : Fin (k + 1),
      Fprev (xs j.castSucc) = (rprev j).1 ∧
        (rprev j).2 ∈ Optimization.hilbertSubdiff Fprev (xs j.castSucc))
    (hup_prev : ∀ z ∈ Metric.closedBall 0 R, Fprev z ≤ f z + 2 * η * (k + 1 : ℝ))
    (hlow_prev : ∀ j : Fin (k + 1), f (xs j.castSucc) - 2 * η * (k + 1 : ℝ) ≤ Fprev (xs j.castSucc))
    (hrep_prev : ∀ i j : Fin (k + 1), xs i.castSucc = xs j.castSucc → rprev i = rprev j) :
    let x := xs (Fin.last (k + 1))
    let ell : Euc d → ℝ := fun z ↦ rt.1 + ⟪rt.2, z - x⟫_ℝ
    let sStar : ℝ := Finset.sup' Finset.univ Finset.univ_nonempty
      (fun i : Fin (k + 1) ↦ max (0 : ℝ) (ell (xs i.castSucc) - Fprev (xs i.castSucc)))
    let Fnew : Euc d → ℝ := fun z ↦ max (Fprev z) (ell z - sStar)
    let gHat : Euc d :=
      @dite _ (Fprev x ≤ ell x - sStar) (Classical.propDecidable _)
        (fun _ ↦ rt.2)
        (fun _ ↦
          @dite _ (∃ v, v ∈ Optimization.hilbertSubdiff Fprev x) (Classical.propDecidable _)
            (fun hne ↦ Classical.choose hne) (fun _ ↦ rt.2))
    IsLipschitzExtension (M + η / (2 * R)) xs
        (Fin.snoc (α := fun _ ↦ FirstOrderPair d) rprev (Fnew x, gHat)) Fnew ∧
      (∀ z ∈ Metric.closedBall 0 R, Fnew z ≤ f z + 2 * η * (↑(k + 1) + 1)) ∧
      (∀ i : Fin (k + 2), f (xs i) - 2 * η * (↑(k + 1) + 1) ≤ Fnew (xs i)) ∧
      (∀ i j : Fin (k + 2), xs i = xs j →
        Fin.snoc (α := fun _ ↦ FirstOrderPair d) rprev (Fnew x, gHat) i =
          Fin.snoc (α := fun _ ↦ FirstOrderPair d) rprev (Fnew x, gHat) j) := by
  let x := xs (Fin.last (k + 1))
  let ell : Euc d → ℝ := fun z ↦ rt.1 + ⟪rt.2, z - x⟫_ℝ
  let sStar : ℝ := Finset.sup' Finset.univ Finset.univ_nonempty
    (fun i : Fin (k + 1) ↦ max (0 : ℝ) (ell (xs i.castSucc) - Fprev (xs i.castSucc)))
  let Fnew : Euc d → ℝ := fun z ↦ max (Fprev z) (ell z - sStar)
  let gHat : Euc d :=
    @dite _ (Fprev x ≤ ell x - sStar) (Classical.propDecidable _)
      (fun _ ↦ rt.2)
      (fun _ ↦
        @dite _ (∃ v, v ∈ Optimization.hilbertSubdiff Fprev x) (Classical.propDecidable _)
          (fun hne ↦ Classical.choose hne) (fun _ ↦ rt.2))
  rw [isApproxFirstOrderPair_iff] at hrt
  obtain ⟨hv_t, gt, hgt_sub, hgt_dist⟩ := hrt
  have hgt_norm : ‖gt‖ ≤ M := norm_le_of_mem_hilbertSubdiff_of_isMLipschitz hf_lip hM hgt_sub
  have hrt_norm : ‖rt.2‖ ≤ M + η / (2 * R) := by
    linarith [norm_sub_rev rt.2 gt, norm_le_norm_add_norm_sub' rt.2 gt]
  obtain ⟨hell_conv, hell_lip⟩ := affine_convexOn_and_lipschitz (rt.1 - sStar) rt.2 x hrt_norm
  have hell_eq : (fun z ↦ ell z - sStar) = (fun z ↦ (rt.1 - sStar) + ⟪rt.2, z - x⟫_ℝ) := by
    funext z; dsimp only [ell]; ring
  have hsStar_ge : ∀ i : Fin (k + 1), ell (xs i.castSucc) - sStar ≤ Fprev (xs i.castSucc) := by
    intro i
    have hle := le_trans (le_max_right 0 _)
      (Finset.le_sup' (fun j : Fin (k + 1) ↦
        max (0 : ℝ) (ell (xs j.castSucc) - Fprev (xs j.castSucc))) (Finset.mem_univ i))
    linarith
  have hell_bound : ∀ z ∈ Metric.closedBall 0 R, ell z ≤ f z + (rt.1 - f x) + η := fun z hz ↦
    approxFO_linear_le hR hη (hxs (Fin.last (k + 1))) hz hgt_sub hgt_dist
  have hsStar_le : sStar ≤ max 0 ((rt.1 - f x) + 2 * η * (k + 1 + 1 : ℝ)) := by
    refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ max_le (le_max_left _ _) ?_
    refine le_trans ?_ (le_max_right 0 _)
    linarith [hell_bound (xs i.castSucc) (hxs i.castSucc), hlow_prev i]
  have hgHat_sub : gHat ∈ Optimization.hilbertSubdiff Fnew x := by
    by_cases hcase : Fprev x ≤ ell x - sStar
    · have hg_eq : gHat = rt.2 := dite_eq_left_of_eq_true (eq_true hcase)
      rw [hg_eq, Optimization.mem_hilbertSubdiff_iff]; intro z
      rw [show Fnew x = ell x - sStar from max_eq_right hcase]
      refine le_trans ?_ (le_max_right (Fprev z) (ell z - sStar))
      dsimp only [ell]; simp only [sub_self, inner_zero_right, add_zero]; linarith
    · obtain ⟨v₀, hv₀⟩ := nonempty_hilbertSubdiff_of_convexOn hconv_prev x
      have hne_sub : ∃ v, v ∈ Optimization.hilbertSubdiff Fprev x := ⟨v₀, hv₀⟩
      have hg_eq : gHat = Classical.choose hne_sub := by
        dsimp only [gHat]
        rw [dite_eq_right_of_eq_false (eq_false hcase), dite_eq_left_of_eq_true (eq_true hne_sub)]
      rw [hg_eq, Optimization.mem_hilbertSubdiff_iff]; intro z
      rw [show Fnew x = Fprev x from max_eq_left (le_of_not_ge hcase)]
      exact (Optimization.mem_hilbertSubdiff_iff.mp (Classical.choose_spec hne_sub) z).trans
        (le_max_left (Fprev z) (ell z - sStar))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isLipschitzExtension_iff]
    refine ⟨hconv_prev.sup (hell_eq ▸ hell_conv), hlip_prev.max (hell_eq ▸ hell_lip), fun i ↦ ?_⟩
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [Fin.snoc_last]; exact ⟨rfl, hgHat_sub⟩
    · rw [Fin.snoc_castSucc]
      have hFj : Fnew (xs j.castSucc) = Fprev (xs j.castSucc) := max_eq_left (hsStar_ge j)
      refine ⟨hFj.trans (hpairs_prev j).1, Optimization.mem_hilbertSubdiff_iff.mpr fun z ↦ ?_⟩
      change Fnew (xs j.castSucc) + ⟪(rprev j).2, z - xs j.castSucc⟫_ℝ ≤ Fnew z
      rw [hFj]
      exact (Optimization.mem_hilbertSubdiff_iff.mp (hpairs_prev j).2 z).trans (le_max_left _ _)
  · intro z hz
    refine max_le (by have h1 := hup_prev z hz; push_cast; linarith) ?_
    have hs0 : 0 ≤ sStar := le_trans (le_max_left 0 _)
      (Finset.le_sup' (fun i : Fin (k + 1) ↦
        max (0 : ℝ) (ell (xs i.castSucc) - Fprev (xs i.castSucc))) (Finset.mem_univ 0))
    have h1 := hell_bound z hz
    have h2 : rt.1 - f x ≤ η := (abs_le.mp hv_t).2
    have h3 : 0 ≤ 2 * η * (k : ℝ) + 2 * η := by positivity
    push_cast; linarith
  · intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · refine le_trans ?_ (le_max_right (Fprev x) (ell x - sStar))
      have hex : ell x = rt.1 := by dsimp only [ell]; simp
      rw [hex]
      have hlow_rt : f x - η ≤ rt.1 := by linarith [(abs_le.mp hv_t).1]
      rcases le_total 0 ((rt.1 - f x) + 2 * η * (k + 1 + 1 : ℝ)) with hm | hm
      · rw [max_eq_right hm] at hsStar_le; push_cast; linarith
      · rw [max_eq_left hm] at hsStar_le
        have hpos : 0 ≤ 2 * η * (k : ℝ) + 3 * η := by positivity
        push_cast; linarith
    · refine le_trans ?_ (le_max_left (Fprev (xs j.castSucc)) _)
      have hlj := hlow_prev j; push_cast; linarith
  · intro u v huv
    rcases eq_last_or_castSucc u with rfl | ⟨i, rfl⟩ <;>
    rcases eq_last_or_castSucc v with rfl | ⟨j, rfl⟩
    · rfl
    · exact (hrep ⟨j, huv.symm⟩).elim
    · exact (hrep ⟨i, huv⟩).elim
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hrep_prev i j huv

private lemma foShiftRunPos_invariant {d k : ℕ} {f : Euc d → ℝ} {M R η : ℝ}
    {xs : Fin (k + 1) → Euc d} {raw : Fin (k + 1) → FirstOrderPair d}
    (hR : 0 < R) (hM : 0 ≤ M) (hη : 0 ≤ η)
    (hf_lip : IsMLipschitz M f)
    (hxs : ∀ i : Fin (k + 1), xs i ∈ Metric.closedBall 0 R)
    (hraw : ∀ i : Fin (k + 1), IsApproxFirstOrderPair f R η (xs i) (raw i)) :
    let out := foShiftRunPos k xs raw
    IsLipschitzExtension (M + η / (2 * R)) xs out.2 out.1 ∧
      (∀ z ∈ Metric.closedBall 0 R, out.1 z ≤ f z + 2 * η * (k + 1 : ℝ)) ∧
      (∀ i : Fin (k + 1), f (xs i) - 2 * η * (k + 1 : ℝ) ≤ out.1 (xs i)) ∧
      (∀ i j : Fin (k + 1), xs i = xs j → out.2 i = out.2 j) := by
  induction k with
  | zero =>
    dsimp only [foShiftRunPos]
    have hr₀ := hraw 0; rw [isApproxFirstOrderPair_iff] at hr₀
    obtain ⟨hv₀, g₀, hg₀_sub, hg₀_dist⟩ := hr₀
    have hg₀_norm : ‖g₀‖ ≤ M := norm_le_of_mem_hilbertSubdiff_of_isMLipschitz hf_lip hM hg₀_sub
    have hraw_norm : ‖(raw 0).2‖ ≤ M + η / (2 * R) := by
      linarith [norm_sub_rev (raw 0).2 g₀, norm_le_norm_add_norm_sub' (raw 0).2 g₀]
    obtain ⟨hF_conv, hF_lip⟩ := affine_convexOn_and_lipschitz (raw 0).1 (raw 0).2 (xs 0) hraw_norm
    refine ⟨?_, ?_, ?_, fun _ _ _ ↦ rfl⟩
    · rw [isLipschitzExtension_iff]
      refine ⟨hF_conv, hF_lip, fun i ↦ ?_⟩
      obtain rfl : i = 0 := by ext; rw [Fin.val_zero]; exact Nat.lt_one_iff.mp i.isLt
      exact ⟨by simp, Optimization.mem_hilbertSubdiff_iff.mpr fun z ↦ by simp⟩
    · intro z hz
      have hlin := approxFO_linear_le hR hη (hxs 0) hz hg₀_sub hg₀_dist
      simp only [Nat.cast_zero, zero_add, mul_one]
      linarith [(abs_le.mp hv₀).2]
    · intro i
      obtain rfl : i = 0 := by ext; rw [Fin.val_zero]; exact Nat.lt_one_iff.mp i.isLt
      simp only [sub_self, inner_zero_right, add_zero, Nat.cast_zero, zero_add, mul_one]
      linarith [(abs_le.mp hv₀).1]
  | succ k ih =>
    obtain ⟨hext_prev, hup_prev, hlow_prev, hrep_prev⟩ :=
      ih (fun i ↦ hxs i.castSucc) (fun i ↦ hraw i.castSucc)
    rw [isLipschitzExtension_iff] at hext_prev
    obtain ⟨hconv_prev, hlip_prev, hpairs_prev⟩ := hext_prev
    dsimp only [foShiftRunPos]
    by_cases hrep : ∃ i : Fin (k + 1), xs i.castSucc = xs (Fin.last (k + 1))
    · rw [dite_eq_left_of_eq_true (eq_true hrep)]
      dsimp only
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [isLipschitzExtension_iff]
        refine ⟨hconv_prev, hlip_prev, fun i ↦ ?_⟩
        refine Fin.lastCases ?_ (fun j ↦ by simpa [Fin.snoc_castSucc] using hpairs_prev j) i
        rw [Fin.snoc_last]
        have hp₀ := hpairs_prev (Classical.choose hrep)
        rwa [Classical.choose_spec hrep] at hp₀
      · intro z hz; have hprev_z := hup_prev z hz; push_cast; linarith
      · intro i
        refine Fin.lastCases ?_ (fun j ↦ by have hlj := hlow_prev j; push_cast; linarith) i
        have hl₀ := hlow_prev (Classical.choose hrep)
        rw [Classical.choose_spec hrep] at hl₀
        push_cast; linarith
      · intro u v huv
        rcases eq_last_or_castSucc u with rfl | ⟨i, rfl⟩ <;>
        rcases eq_last_or_castSucc v with rfl | ⟨j, rfl⟩
        · rfl
        · rw [Fin.snoc_last, Fin.snoc_castSucc]
          exact hrep_prev (Classical.choose hrep) j ((Classical.choose_spec hrep).trans huv)
        · rw [Fin.snoc_castSucc, Fin.snoc_last]
          exact hrep_prev i (Classical.choose hrep) (huv.trans (Classical.choose_spec hrep).symm)
        · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hrep_prev i j huv
    · rw [dite_eq_right_of_eq_false (eq_false hrep)]
      dsimp only
      exact foShiftRunPos_step_distinct hR hM hη hf_lip hxs (hraw (Fin.last (k + 1))) hrep
        hconv_prev hlip_prev hpairs_prev hup_prev hlow_prev hrep_prev

private lemma foShiftFilter_spec {d T : ℕ} {f : Euc d → ℝ} {M R η : ℝ}
    {xs : Fin T → Euc d} {raw : Fin T → FirstOrderPair d}
    (hR : 0 < R) (hM : 0 ≤ M) (hη : 0 ≤ η) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_lip : IsMLipschitz M f)
    (hxs : ∀ t : Fin T, xs t ∈ Metric.closedBall 0 R)
    (hraw : ∀ t : Fin T, IsApproxFirstOrderPair f R η (xs t) (raw t)) :
    let pairs : Fin T → FirstOrderPair d := fun t ↦
      foShiftFilter d T t (fun j ↦ xs ⟨j.val, Nat.lt_of_lt_of_le j.isLt t.isLt⟩)
        (fun j ↦ raw ⟨j.val, Nat.lt_of_lt_of_le j.isLt t.isLt⟩)
    ∃ F : Euc d → ℝ,
      IsLipschitzExtension (M + η / (2 * R)) xs pairs F ∧
      (∀ z ∈ Metric.closedBall 0 R, |F z - f z| ≤ 2 * η * (T : ℝ)) ∧
      (∀ s t : Fin T, xs s = xs t → pairs s = pairs t) := by
  rcases T with _ | k
  · refine ⟨f, ?_, fun z _ ↦ by simp, fun s ↦ Fin.elim0 s⟩
    rw [isLipschitzExtension_iff]
    exact ⟨hf_conv, hf_lip.mono (by linarith [div_nonneg hη (mul_nonneg zero_le_two hR.le)]),
      fun t ↦ Fin.elim0 t⟩
  · have hpairs_eq : (fun t : Fin (k + 1) ↦
        foShiftFilter d (k + 1) t (fun j ↦ xs ⟨j.val, Nat.lt_of_lt_of_le j.isLt t.isLt⟩)
          (fun j ↦ raw ⟨j.val, Nat.lt_of_lt_of_le j.isLt t.isLt⟩)) =
        (foShiftRunPos k xs raw).2 := by
      funext t
      exact (foShiftRunPos_prefix (Nat.le_of_lt_succ t.isLt) xs raw (Fin.last t.val)).symm
    obtain ⟨hext, hup, hlow, hrep⟩ := foShiftRunPos_invariant hR hM hη hf_lip hxs hraw
    let FT := (foShiftRunPos k xs raw).1
    let F : Euc d → ℝ := fun z ↦ max (FT z) (f z - 2 * η * (k + 1 : ℝ))
    rw [isLipschitzExtension_iff] at hext
    obtain ⟨hFT_conv, hFT_lip, hFT_pairs⟩ := hext
    have hf_shift_conv : ConvexOn ℝ Set.univ (fun z ↦ f z - 2 * η * (k + 1 : ℝ)) :=
      ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ by
        have h := hf_conv.2 (mem_univ u) (mem_univ v) ha hb hab
        simp only [smul_eq_mul] at h ⊢
        linarith [show (a + b) * (2 * η * (k + 1 : ℝ)) = 2 * η * (k + 1 : ℝ) by rw [hab, one_mul]]⟩
    have hf_shift_lip : IsMLipschitz (M + η / (2 * R)) (fun z ↦ f z - 2 * η * (k + 1 : ℝ)) :=
      (hf_lip.sub_const _).mono (by linarith [div_nonneg hη (mul_nonneg zero_le_two hR.le)])
    refine ⟨F, ?_, ?_, ?_⟩
    · rw [hpairs_eq, isLipschitzExtension_iff]
      refine ⟨hFT_conv.sup hf_shift_conv, hFT_lip.max hf_shift_lip, fun t ↦ ?_⟩
      have hFt : F (xs t) = FT (xs t) := max_eq_left (hlow t)
      refine ⟨hFt.trans (hFT_pairs t).1, Optimization.mem_hilbertSubdiff_iff.mpr fun z ↦ ?_⟩
      rw [hFt]
      exact (Optimization.mem_hilbertSubdiff_iff.mp (hFT_pairs t).2 z).trans (le_max_left _ _)
    · intro z hz
      rw [abs_le]
      have h1 : f z - 2 * η * (k + 1 : ℝ) ≤ F z := le_max_right _ _
      have hnonneg : 0 ≤ 2 * η * (k + 1 : ℝ) := by positivity
      have h2 : F z ≤ f z + 2 * η * (k + 1 : ℝ) := max_le (hup z hz) (by linarith)
      push_cast at h1 h2 ⊢
      exact ⟨by linarith, by linarith⟩
    · intro s t hst
      exact ((congrFun hpairs_eq s).trans (hrep s t hst)).trans (congrFun hpairs_eq t).symm

/-- Black-box Approximate-to-Exact-Constr wrapper combining the causal online Lipschitz first-order
filter and the causal online convex separation filter. -/
def approxToExactConstrAlg {d T : ℕ} (alg : ConstrainedFirstOrderAlg d T) :
    ConstrainedFirstOrderAlg d T :=
  alg.wrapOnline (foShiftFilter d T) (convExtFilter d T)

theorem approxToExactConstrAlg_def {d T : ℕ} (alg : ConstrainedFirstOrderAlg d T) :
    approxToExactConstrAlg alg = alg.wrapOnline (foShiftFilter d T) (convExtFilter d T) := by rfl

/-- Core auxiliary-instance construction for `approxToExactConstrAlg`: running against approximate
oracles on `(f, C)` is observationally equivalent to running `alg` against exact oracles on a
valid instance `(F, K)` in `InClassI (M + ηf / (2 * R)) R (ρ - ηC)`. -/
private lemma approxToExactConstrAlg_aux {d T : ℕ} {f : Euc d → ℝ} {C : Set (Euc d)}
    {M R ρ ηf ηC : ℝ} {alg : ConstrainedFirstOrderAlg d T}
    {approxFO : Euc d → FirstOrderPair d} {approxSep : Euc d → SepResponse d}
    (hR : 0 < R) (hM : 0 ≤ M) (hηf : 0 ≤ ηf) (hηC : 0 ≤ ηC) (hηρ : ηC ≤ ρ)
    (hq : ConstrainedQueriesInBall R alg) (hFC : InClassI M R ρ f C)
    (hFO : IsApproxFirstOrderOracleOn (Metric.closedBall 0 R) f R ηf approxFO)
    (hSep : IsApproxSepOracle C R ηC approxSep) :
    ∃ (F : Euc d → ℝ) (K : Set (Euc d)) (exactFO : Euc d → FirstOrderPair d)
      (exactSep : Euc d → SepResponse d),
      InClassI (M + ηf / (2 * R)) R (ρ - ηC) F K ∧
      deepInterior C ηC ⊆ K ∧
      K ⊆ C ∧
      (∀ z ∈ Metric.closedBall 0 R, |F z - f z| ≤ 2 * ηf * (T : ℝ)) ∧
      IsExactFirstOrderOracle F exactFO ∧
      IsExactSepOracle K exactSep ∧
      (approxToExactConstrAlg alg).runWithOracles approxFO approxSep =
        alg.runWithOracles exactFO exactSep := by
  let alg' := approxToExactConstrAlg alg
  let xs : Fin T → Euc d := alg'.queriesWithOracles approxFO approxSep
  have hxs : ∀ t : Fin T, xs t ∈ Metric.closedBall 0 R :=
    (hq.wrapOnline (foShiftFilter d T) (convExtFilter d T)).queriesWithOracles_mem
      approxFO approxSep
  have hFC' := hFC; rw [inClassI_iff] at hFC'
  obtain ⟨hf_conv, hf_lip, hC_comp, hC_conv, hC_ball, c₀, hc₀_ball⟩ := hFC'
  rw [isApproxFirstOrderOracleOn_iff] at hFO
  rw [isApproxSepOracle_iff] at hSep
  obtain ⟨F, hF_ext, hF_close, hF_rep⟩ :=
    foShiftFilter_spec hR hM hηf hf_conv hf_lip hxs (fun t ↦ hFO (xs t) (hxs t))
  obtain ⟨exactFO, hexactFO, hFO_agree⟩ :=
    exists_exactFirstOrderOracle_of_isLipschitzExtension hF_ext hF_rep
  have hc₀_deep : Metric.closedBall c₀ (ρ - ηC) ⊆ deepInterior C ηC :=
    closedBall_subset_deepInterior hηC hc₀_ball
  have hdeep_ne : (deepInterior C ηC).Nonempty :=
    ⟨c₀, hc₀_deep (Metric.mem_closedBall_self (sub_nonneg.mpr hηρ))⟩
  obtain ⟨K, hK_ext, hdeep_K, hK_sub_C, hK_closed_imp, hK_rep⟩ :=
    thm_cvxExt hR hηC hC_conv hC_ball hdeep_ne hxs (fun t ↦ hSep (xs t) (hxs t))
  have hK_closed : IsClosed K := hK_closed_imp hC_comp.isClosed
  have hK_comp : IsCompact K := hC_comp.of_isClosed_subset hK_closed hK_sub_C
  obtain ⟨exactSep, hexactSep, hSep_agree⟩ :=
    exists_exactSepOracle_of_isConvexSepExtension hK_ext hK_closed hK_rep
  have hF_ext' := hF_ext; rw [isLipschitzExtension_iff] at hF_ext'
  have hK_ext' := hK_ext; rw [isConvexSepExtension_iff] at hK_ext'
  have hInI : InClassI (M + ηf / (2 * R)) R (ρ - ηC) F K := by
    rw [inClassI_iff]
    exact ⟨hF_ext'.1, hF_ext'.2.1, hK_comp, hK_ext'.2.1, hK_sub_C.trans hC_ball,
      c₀, hc₀_deep.trans hdeep_K⟩
  have hrun : alg'.runWithOracles approxFO approxSep =
      alg.runWithOracles exactFO exactSep := by
    refine ConstrainedFirstOrderAlg.runWithOracles_wrapOnline_eq alg (foShiftFilter d T)
      (convExtFilter d T) approxFO exactFO approxSep exactSep ?_ ?_
    · intro t; rw [ConstrainedFirstOrderAlg.wrappedPairs_apply]; exact hFO_agree t
    · intro t; rw [ConstrainedFirstOrderAlg.wrappedPairs_apply]; exact hSep_agree t
  exact ⟨F, K, exactFO, exactSep, hInI, hdeep_K, hK_sub_C, hF_close, hexactFO, hexactSep, hrun⟩

/-- Explicit wrapper transfer guarantee over `InClassI M R ρ` (`Z = ℝ^d`): if `alg` queries inside
`closedBall 0 R` and achieves error `errM'` on `InClassI (M + ηf / (2 * R)) R (ρ - ηC)`, then
`approxToExactConstrAlg alg` returns a point in `C` with objective error at most
`errM' + 4 * ηf * T + 2 * ηC * M * R / ρ`. -/
theorem approxToExactConstrAlg_guarantee_I {d T : ℕ} {f : Euc d → ℝ} {C : Set (Euc d)}
    {M R ρ ηf ηC errM' : ℝ} {alg : ConstrainedFirstOrderAlg d T}
    {approxFO : Euc d → FirstOrderPair d} {approxSep : Euc d → SepResponse d}
    (hR : 0 < R) (hM : 0 ≤ M) (hρ : 0 < ρ) (hηf : 0 ≤ ηf) (hηC : 0 ≤ ηC) (hηρ : ηC ≤ ρ)
    (hq : ConstrainedQueriesInBall R alg)
    (halg : HasExactGuaranteeI (M + ηf / (2 * R)) R (ρ - ηC) errM' alg)
    (hFC : InClassI M R ρ f C)
    (hFO : IsApproxFirstOrderOracleOn (Metric.closedBall 0 R) f R ηf approxFO)
    (hSep : IsApproxSepOracle C R ηC approxSep) :
    let xBar := (approxToExactConstrAlg alg).runWithOracles approxFO approxSep
    xBar ∈ C ∧ f xBar ≤ optVal C f + errM' + 4 * ηf * (T : ℝ) + 2 * ηC * M * R / ρ := by
  obtain ⟨F, K, exactFO, exactSep, hFK, hdeep_K, hK_sub_C, hF_close, hexFO, hexSep, hrun⟩ :=
    approxToExactConstrAlg_aux hR hM hηf hηC hηρ hq hFC hFO hSep
  rw [hasExactGuaranteeI_iff] at halg
  rw [isExactFirstOrderOracle_iff] at hexFO
  rw [isExactSepOracle_iff] at hexSep
  obtain ⟨hxBar_K, hF_xBar⟩ := halg F K hFK exactFO hexFO exactSep hexSep
  have hxBar_C : alg.runWithOracles exactFO exactSep ∈ C := hK_sub_C hxBar_K
  have hC_ball : C ⊆ Metric.closedBall 0 R := by
    have h := hFC; rw [inClassI_iff] at h; exact h.2.2.2.2.1
  have hclose_xBar : f (alg.runWithOracles exactFO exactSep) ≤
      F (alg.runWithOracles exactFO exactSep) + 2 * ηf * (T : ℝ) := by
    linarith [(abs_le.mp (hF_close _ (hC_ball hxBar_C))).1]
  obtain ⟨y, hy_deep, hfy⟩ := exists_deepInterior_apply_le_optVal_add hFC hM hρ hηC hηρ
  have hyK : y ∈ K := hdeep_K hy_deep
  have hopt_KF : optVal K F ≤ F y := optVal_le_of_mem hFK.bddBelow_image hyK
  have hFy : F y ≤ f y + 2 * ηf * (T : ℝ) := by
    linarith [(abs_le.mp (hF_close y (hC_ball (hK_sub_C hyK)))).2]
  dsimp only
  rw [hrun]
  exact ⟨hxBar_C, by linarith⟩

/-- Black-box constrained transfer theorem for `InClassI M R ρ` (`Z = ℝ^d`): given any `T`-step
constrained algorithm querying in `closedBall 0 R` with exact guarantee `errM'` on
`InClassI (M + ηf / (2 * R)) R (ρ - ηC)`, there exists a `T`-step constrained algorithm querying in
`closedBall 0 R` that, using any `ηf`-approximate first-order oracle on `closedBall 0 R` and
`ηC`-approximate separation oracle (`0 ≤ ηC ≤ ρ`), outputs `xBar ∈ C` with
`f xBar ≤ optVal C f + errM' + 4 * ηf * T + 2 * ηC * M * R / ρ`. -/
theorem thm_approxSep {d T : ℕ} {M R ρ ηf ηC errM' : ℝ}
    (alg : ConstrainedFirstOrderAlg d T)
    (hR : 0 < R) (hM : 0 ≤ M) (hρ : 0 < ρ) (hηf : 0 ≤ ηf) (hηC : 0 ≤ ηC) (hηρ : ηC ≤ ρ)
    (hq : ConstrainedQueriesInBall R alg)
    (halg : HasExactGuaranteeI (M + ηf / (2 * R)) R (ρ - ηC) errM' alg) :
    ∃ alg' : ConstrainedFirstOrderAlg d T,
      ConstrainedQueriesInBall R alg' ∧
      ∀ f C, InClassI M R ρ f C →
        ∀ approxFO, IsApproxFirstOrderOracleOn (Metric.closedBall 0 R) f R ηf approxFO →
        ∀ approxSep, IsApproxSepOracle C R ηC approxSep →
          let xBar := alg'.runWithOracles approxFO approxSep
          xBar ∈ C ∧ f xBar ≤ optVal C f + errM' + 4 * ηf * (T : ℝ) + 2 * ηC * M * R / ρ :=
  ⟨approxToExactConstrAlg alg, hq.wrapOnline (foShiftFilter d T) (convExtFilter d T),
    fun _ _ hFC _ hFO _ hSep ↦
      approxToExactConstrAlg_guarantee_I hR hM hρ hηf hηC hηρ hq halg hFC hFO hSep⟩

private lemma mem_deepInterior_of_subset {d : ℕ} {C K : Set (Euc d)} {ρ ηC : ℝ} {x : Euc d}
    (hηC : 0 ≤ ηC) (hηρ : ηC ≤ ρ) (hdeep_K : deepInterior C ηC ⊆ K)
    (hx : x ∈ deepInterior C ρ) : x ∈ deepInterior K (ρ - ηC) := by
  rw [mem_deepInterior_iff] at hx
  have hsub : Metric.closedBall x (ρ - ηC) ⊆ K :=
    (closedBall_subset_deepInterior hηC hx.2).trans hdeep_K
  rw [mem_deepInterior_iff]
  exact ⟨hsub (Metric.mem_closedBall_self (sub_nonneg.mpr hηρ)), hsub⟩

/-- Explicit wrapper transfer guarantee over `InClassIStar Z M R ρ` when `alg` has exact guarantee
over `InClassIDeepFeas Z (M + ηf / (2 * R)) R (ρ - ηC)`: `approxToExactConstrAlg alg` returns a
point in `C ∩ Z` with objective error at most `errM' + 4 * ηf * T`. -/
theorem approxToExactConstrAlg_guarantee_IDeepFeas {d T : ℕ} {Z : Set (Euc d)}
    {f : Euc d → ℝ} {C : Set (Euc d)} {M R ρ ηf ηC errM' : ℝ}
    {alg : ConstrainedFirstOrderAlg d T}
    {approxFO : Euc d → FirstOrderPair d} {approxSep : Euc d → SepResponse d}
    (hR : 0 < R) (hM : 0 ≤ M) (hηf : 0 ≤ ηf) (hηC : 0 ≤ ηC) (hηρ : ηC ≤ ρ)
    (hq : ConstrainedQueriesInBall R alg)
    (halg : HasExactGuaranteeIDeepFeas Z (M + ηf / (2 * R)) R (ρ - ηC) errM' alg)
    (hFC : InClassIStar Z M R ρ f C)
    (hFO : IsApproxFirstOrderOracleOn (Metric.closedBall 0 R) f R ηf approxFO)
    (hSep : IsApproxSepOracle C R ηC approxSep) :
    let xBar := (approxToExactConstrAlg alg).runWithOracles approxFO approxSep
    xBar ∈ C ∩ Z ∧ f xBar ≤ optVal (C ∩ Z) f + errM' + 4 * ηf * (T : ℝ) := by
  have hFC' := hFC
  rw [inClassIStar_iff] at hFC'
  obtain ⟨hI, xStar, ⟨hxStar_deep, hxStar_Z⟩, hmin⟩ := hFC'
  obtain ⟨F, K, exactFO, exactSep, hFK, hdeep_K, hK_sub_C, hF_close, hexFO, hexSep, hrun⟩ :=
    approxToExactConstrAlg_aux hR hM hηf hηC hηρ hq hI hFO hSep
  have hxStar_Kdeep : xStar ∈ deepInterior K (ρ - ηC) :=
    mem_deepInterior_of_subset hηC hηρ hdeep_K hxStar_deep
  have hxStar_K : xStar ∈ K := by
    have h := hxStar_Kdeep; rw [mem_deepInterior_iff] at h; exact h.1
  have hFK_deep : InClassIDeepFeas Z (M + ηf / (2 * R)) R (ρ - ηC) F K := by
    rw [inClassIDeepFeas_iff]
    exact ⟨hFK, ⟨xStar, hxStar_Kdeep, hxStar_Z⟩, hFK.bddBelow_image_inter Z⟩
  rw [hasExactGuaranteeIDeepFeas_iff] at halg
  rw [isExactFirstOrderOracle_iff] at hexFO
  rw [isExactSepOracle_iff] at hexSep
  obtain ⟨⟨hxBar_K, hxBar_Z⟩, hF_xBar⟩ := halg F K hFK_deep exactFO hexFO exactSep hexSep
  have hxBar_C : alg.runWithOracles exactFO exactSep ∈ C := hK_sub_C hxBar_K
  have hC_ball : C ⊆ Metric.closedBall 0 R := by
    have h := hI; rw [inClassI_iff] at h; exact h.2.2.2.2.1
  have hclose_xBar : f (alg.runWithOracles exactFO exactSep) ≤
      F (alg.runWithOracles exactFO exactSep) + 2 * ηf * (T : ℝ) := by
    linarith [(abs_le.mp (hF_close _ (hC_ball hxBar_C))).1]
  have hopt_KZF : optVal (K ∩ Z) F ≤ F xStar :=
    optVal_le_of_mem (hFK.bddBelow_image_inter Z) ⟨hxStar_K, hxStar_Z⟩
  have hxStar_C : xStar ∈ C := hK_sub_C hxStar_K
  have hF_xStar : F xStar ≤ f xStar + 2 * ηf * (T : ℝ) := by
    linarith [(abs_le.mp (hF_close xStar (hC_ball hxStar_C))).2]
  have hopt_CZf : optVal (C ∩ Z) f = f xStar :=
    optVal_eq_of_isMinOn ⟨hxStar_C, hxStar_Z⟩ hmin
  dsimp only
  rw [hrun]
  exact ⟨⟨hxBar_C, hxBar_Z⟩, by linarith⟩

/-- Explicit wrapper transfer guarantee over `InClassIStar Z M R ρ` when `alg` only has exact
guarantee over `InClassIStar Z (M + ηf / (2 * R)) R (ρ - ηC)` and `Z` is closed with
`C ∩ Z ⊆ deepInterior C ρ` (so every feasible point in `K ∩ Z`, including the auxiliary minimizer,
remains `(ρ - ηC)`-deep in `K`). -/
theorem approxToExactConstrAlg_guarantee_IStar {d T : ℕ} {Z : Set (Euc d)}
    {f : Euc d → ℝ} {C : Set (Euc d)} {M R ρ ηf ηC errM' : ℝ}
    {alg : ConstrainedFirstOrderAlg d T}
    {approxFO : Euc d → FirstOrderPair d} {approxSep : Euc d → SepResponse d}
    (hR : 0 < R) (hM : 0 ≤ M) (hηf : 0 ≤ ηf) (hηC : 0 ≤ ηC) (hηρ : ηC ≤ ρ)
    (hZ_closed : IsClosed Z) (hZ_deep : C ∩ Z ⊆ deepInterior C ρ)
    (hq : ConstrainedQueriesInBall R alg)
    (halg : HasExactGuaranteeIStar Z (M + ηf / (2 * R)) R (ρ - ηC) errM' alg)
    (hFC : InClassIStar Z M R ρ f C)
    (hFO : IsApproxFirstOrderOracleOn (Metric.closedBall 0 R) f R ηf approxFO)
    (hSep : IsApproxSepOracle C R ηC approxSep) :
    let xBar := (approxToExactConstrAlg alg).runWithOracles approxFO approxSep
    xBar ∈ C ∩ Z ∧ f xBar ≤ optVal (C ∩ Z) f + errM' + 4 * ηf * (T : ℝ) := by
  have hFC' := hFC
  rw [inClassIStar_iff] at hFC'
  obtain ⟨hI, xStar, ⟨hxStar_deep, hxStar_Z⟩, hmin⟩ := hFC'
  obtain ⟨F, K, exactFO, exactSep, hFK, hdeep_K, hK_sub_C, hF_close, hexFO, hexSep, hrun⟩ :=
    approxToExactConstrAlg_aux hR hM hηf hηC hηρ hq hI hFO hSep
  have hxStar_Kdeep : xStar ∈ deepInterior K (ρ - ηC) :=
    mem_deepInterior_of_subset hηC hηρ hdeep_K hxStar_deep
  have hxStar_K : xStar ∈ K := by
    have h := hxStar_Kdeep; rw [mem_deepInterior_iff] at h; exact h.1
  have hFK' := hFK; rw [inClassI_iff] at hFK'
  have hKZ_comp : IsCompact (K ∩ Z) := hFK'.2.2.1.inter_right hZ_closed
  obtain ⟨yStar, ⟨hyStar_K, hyStar_Z⟩, hyStar_min⟩ :=
    hKZ_comp.exists_isMinOn ⟨xStar, hxStar_K, hxStar_Z⟩ hFK'.2.1.continuous.continuousOn
  have hyStar_Kdeep : yStar ∈ deepInterior K (ρ - ηC) :=
    mem_deepInterior_of_subset hηC hηρ hdeep_K (hZ_deep ⟨hK_sub_C hyStar_K, hyStar_Z⟩)
  have hFK_star : InClassIStar Z (M + ηf / (2 * R)) R (ρ - ηC) F K := by
    rw [inClassIStar_iff]
    exact ⟨hFK, yStar, ⟨hyStar_Kdeep, hyStar_Z⟩, hyStar_min⟩
  rw [hasExactGuaranteeIStar_iff] at halg
  rw [isExactFirstOrderOracle_iff] at hexFO
  rw [isExactSepOracle_iff] at hexSep
  obtain ⟨⟨hxBar_K, hxBar_Z⟩, hF_xBar⟩ := halg F K hFK_star exactFO hexFO exactSep hexSep
  have hxBar_C : alg.runWithOracles exactFO exactSep ∈ C := hK_sub_C hxBar_K
  have hC_ball : C ⊆ Metric.closedBall 0 R := by
    have h := hI; rw [inClassI_iff] at h; exact h.2.2.2.2.1
  have hclose_xBar : f (alg.runWithOracles exactFO exactSep) ≤
      F (alg.runWithOracles exactFO exactSep) + 2 * ηf * (T : ℝ) := by
    linarith [(abs_le.mp (hF_close _ (hC_ball hxBar_C))).1]
  have hopt_KZF : optVal (K ∩ Z) F ≤ F xStar :=
    optVal_le_of_mem (hFK.bddBelow_image_inter Z) ⟨hxStar_K, hxStar_Z⟩
  have hxStar_C : xStar ∈ C := hK_sub_C hxStar_K
  have hF_xStar : F xStar ≤ f xStar + 2 * ηf * (T : ℝ) := by
    linarith [(abs_le.mp (hF_close xStar (hC_ball hxStar_C))).2]
  have hopt_CZf : optVal (C ∩ Z) f = f xStar :=
    optVal_eq_of_isMinOn ⟨hxStar_C, hxStar_Z⟩ hmin
  dsimp only
  rw [hrun]
  exact ⟨⟨hxBar_C, hxBar_Z⟩, by linarith⟩

/-- Repaired general-`Z` black-box constrained transfer theorem over `InClassIStar Z M R ρ`: given
any `T`-step constrained algorithm querying in `closedBall 0 R` with exact guarantee `errM'` over
the deeply feasible class `InClassIDeepFeas Z (M + ηf / (2 * R)) R (ρ - ηC)`, there exists a
`T`-step constrained algorithm querying in `closedBall 0 R` that, using any `ηf`-approximate
first-order oracle on `closedBall 0 R` and `ηC`-approximate separation oracle (`0 ≤ ηC ≤ ρ`),
outputs `xBar ∈ C ∩ Z` with `f xBar ≤ optVal (C ∩ Z) f + errM' + 4 * ηf * T`. -/
theorem thm_approxSep_general_deepFeas {d T : ℕ} {Z : Set (Euc d)} {M R ρ ηf ηC errM' : ℝ}
    (alg : ConstrainedFirstOrderAlg d T)
    (hR : 0 < R) (hM : 0 ≤ M) (hηf : 0 ≤ ηf) (hηC : 0 ≤ ηC) (hηρ : ηC ≤ ρ)
    (hq : ConstrainedQueriesInBall R alg)
    (halg : HasExactGuaranteeIDeepFeas Z (M + ηf / (2 * R)) R (ρ - ηC) errM' alg) :
    ∃ alg' : ConstrainedFirstOrderAlg d T,
      ConstrainedQueriesInBall R alg' ∧
      ∀ f C, InClassIStar Z M R ρ f C →
        ∀ approxFO, IsApproxFirstOrderOracleOn (Metric.closedBall 0 R) f R ηf approxFO →
        ∀ approxSep, IsApproxSepOracle C R ηC approxSep →
          let xBar := alg'.runWithOracles approxFO approxSep
          xBar ∈ C ∩ Z ∧ f xBar ≤ optVal (C ∩ Z) f + errM' + 4 * ηf * (T : ℝ) :=
  ⟨approxToExactConstrAlg alg, hq.wrapOnline (foShiftFilter d T) (convExtFilter d T),
    fun _ _ hFC _ hFO _ hSep ↦
      approxToExactConstrAlg_guarantee_IDeepFeas hR hM hηf hηC hηρ hq halg hFC hFO hSep⟩

/-- General-`Z` black-box constrained transfer theorem for algorithms whose exact guarantee holds
only on `InClassIStar Z (M + ηf / (2 * R)) R (ρ - ηC)`, under closedness of `Z` and universal
`ρ`-deepness `C ∩ Z ⊆ deepInterior C ρ` on tested instances. -/
theorem thm_approxSep_general {d T : ℕ} {Z : Set (Euc d)} {M R ρ ηf ηC errM' : ℝ}
    (alg : ConstrainedFirstOrderAlg d T)
    (hR : 0 < R) (hM : 0 ≤ M) (hηf : 0 ≤ ηf) (hηC : 0 ≤ ηC) (hηρ : ηC ≤ ρ)
    (hZ_closed : IsClosed Z) (hq : ConstrainedQueriesInBall R alg)
    (halg : HasExactGuaranteeIStar Z (M + ηf / (2 * R)) R (ρ - ηC) errM' alg) :
    ∃ alg' : ConstrainedFirstOrderAlg d T,
      ConstrainedQueriesInBall R alg' ∧
      ∀ f C, InClassIStar Z M R ρ f C → C ∩ Z ⊆ deepInterior C ρ →
        ∀ approxFO, IsApproxFirstOrderOracleOn (Metric.closedBall 0 R) f R ηf approxFO →
        ∀ approxSep, IsApproxSepOracle C R ηC approxSep →
          let xBar := alg'.runWithOracles approxFO approxSep
          xBar ∈ C ∩ Z ∧ f xBar ≤ optVal (C ∩ Z) f + errM' + 4 * ηf * (T : ℝ) :=
  ⟨approxToExactConstrAlg alg, hq.wrapOnline (foShiftFilter d T) (convExtFilter d T),
    fun _ _ hFC hZ_deep _ hFO _ hSep ↦
      approxToExactConstrAlg_guarantee_IStar hR hM hηf hηC hηρ hZ_closed hZ_deep hq halg hFC
        hFO hSep⟩

/-! ### 3. Two-Way Comparisons with Devolder–Glineur–Nesterov `(δ, L)`-Oracles -/

private lemma abs_inner_sub_le_eta_on_ball {d : ℕ} {R η : ℝ} {x y g gHat : Euc d}
    (hR : 0 < R) (hη : 0 ≤ η) (hx : x ∈ Metric.closedBall 0 R) (hy : y ∈ Metric.closedBall 0 R)
    (hdist : ‖gHat - g‖ ≤ η / (2 * R)) : |⟪gHat - g, x - y⟫_ℝ| ≤ η := by
  have hxy_norm : ‖x - y‖ ≤ 2 * R := by
    have hx_n : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hy_n : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    linarith [norm_sub_le x y]
  calc |⟪gHat - g, x - y⟫_ℝ|
      ≤ ‖gHat - g‖ * ‖x - y‖ := abs_real_inner_le_norm _ _
    _ ≤ (η / (2 * R)) * (2 * R) :=
        mul_le_mul hdist hxy_norm (norm_nonneg _) (div_nonneg hη (by positivity))
    _ = η := by field_simp [hR.ne']

/-- Smooth approximate-to-Devolder reduction: for any `L`-smooth function `f`, radius `R > 0`,
accuracy `η ≥ 0`, query point `y ∈ closedBall 0 R`, and `η`-approximate first-order pair
`(fHat, gHat)` at `y`, the downward-shifted pair `(fHat - 2 * η, gHat)` is a `(4 * η, L)`-pair for
`f` on `closedBall 0 R`. -/
theorem devolder_of_approxFOO_smooth {d : ℕ} {f : Euc d → ℝ} {R η L fHat : ℝ} {y gHat : Euc d}
    (hf_smooth : IsAlphaSmooth L f) (hR : 0 < R) (hη : 0 ≤ η)
    (hy : y ∈ Metric.closedBall 0 R) (hp : IsApproxFirstOrderPair f R η y (fHat, gHat)) :
    IsDevolderPairOn (Metric.closedBall 0 R) f (4 * η) L y (fHat - 2 * η, gHat) := by
  rw [isApproxFirstOrderPair_iff] at hp
  obtain ⟨hv, g, hg_sub, hg_dist⟩ := hp
  have hd_y : DifferentiableAt ℝ f y := by
    have hs := hf_smooth; rw [isAlphaSmooth_iff] at hs; exact hs.1 y
  have hg_eq : g = gradient f y := eq_gradient_of_mem_hilbertSubdiff hd_y hg_sub
  rw [hg_eq] at hg_sub hg_dist
  rw [isDevolderPairOn_iff]
  intro x hx
  have herr_abs := abs_inner_sub_le_eta_on_ball hR hη hx hy hg_dist
  have hsplit : ⟪gHat, x - y⟫_ℝ = ⟪gradient f y, x - y⟫_ℝ + ⟪gHat - gradient f y, x - y⟫_ℝ := by
    rw [← inner_add_left (𝕜 := ℝ), add_sub_cancel]
  have hlow_f : f y + ⟪gradient f y, x - y⟫_ℝ ≤ f x :=
    Optimization.mem_hilbertSubdiff_iff.mp hg_sub x
  have hup_f : f x ≤ f y + ⟪gradient f y, x - y⟫_ℝ + (L / 2) * ‖x - y‖ ^ 2 :=
    apply_le_add_inner_add_half_sq_of_isAlphaSmooth hf_smooth y x
  obtain ⟨hv_l, hv_u⟩ := abs_le.mp hv
  obtain ⟨he_l, he_u⟩ := abs_le.mp herr_abs
  exact ⟨by dsimp only; linarith, by dsimp only; linarith⟩

/-- Oracle-level smooth approximate-to-Devolder reduction on `closedBall 0 R`. -/
theorem isDevolderOracleOn_of_isApproxFirstOrderOracleOn_smooth {d : ℕ} {f : Euc d → ℝ}
    {R η L : ℝ} {oracle : Euc d → FirstOrderPair d}
    (hf_smooth : IsAlphaSmooth L f) (hR : 0 < R) (hη : 0 ≤ η)
    (ho : IsApproxFirstOrderOracleOn (Metric.closedBall 0 R) f R η oracle) :
    IsDevolderOracleOn (Metric.closedBall 0 R) f (4 * η) L
      (fun y ↦ ((oracle y).1 - 2 * η, (oracle y).2)) := by
  rw [isApproxFirstOrderOracleOn_iff] at ho
  rw [isDevolderOracleOn_iff]
  exact fun y hy ↦ devolder_of_approxFOO_smooth hf_smooth hR hη hy (ho y hy)

/-- Nonsmooth Lipschitz approximate-to-Devolder reduction: for any `M`-Lipschitz function `f`
(`M ≥ 0`), `R > 0`, `η ≥ 0`, `L > 0`, `y ∈ closedBall 0 R`, and `η`-approximate first-order pair
`(fHat, gHat)` at `y`, the downward-shifted pair `(fHat - 2 * η, gHat)` is a
`(4 * η + 2 * M ^ 2 / L, L)`-pair for `f` on `closedBall 0 R`. -/
theorem devolder_of_approxFOO_lipschitz {d : ℕ} {f : Euc d → ℝ} {M R η L fHat : ℝ}
    {y gHat : Euc d} (hf_lip : IsMLipschitz M f) (hM : 0 ≤ M) (hR : 0 < R)
    (hη : 0 ≤ η) (hL : 0 < L) (hy : y ∈ Metric.closedBall 0 R)
    (hp : IsApproxFirstOrderPair f R η y (fHat, gHat)) :
    IsDevolderPairOn (Metric.closedBall 0 R) f (4 * η + 2 * M ^ 2 / L) L y
      (fHat - 2 * η, gHat) := by
  rw [isApproxFirstOrderPair_iff] at hp
  obtain ⟨hv, g, hg_sub, hg_dist⟩ := hp
  have hg_norm : ‖g‖ ≤ M := norm_le_of_mem_hilbertSubdiff_of_isMLipschitz hf_lip hM hg_sub
  rw [isDevolderPairOn_iff]
  intro x hx
  have herr_abs := abs_inner_sub_le_eta_on_ball hR hη hx hy hg_dist
  have hsplit : ⟪gHat, x - y⟫_ℝ = ⟪g, x - y⟫_ℝ + ⟪gHat - g, x - y⟫_ℝ := by
    rw [← inner_add_left (𝕜 := ℝ), add_sub_cancel]
  have hlow_f : f y + ⟪g, x - y⟫_ℝ ≤ f x := Optimization.mem_hilbertSubdiff_iff.mp hg_sub x
  have hfx_fy : f x - f y ≤ M * ‖x - y‖ := by
    have hlip := hf_lip; rw [isMLipschitz_iff] at hlip
    exact (le_abs_self _).trans (hlip x y)
  have hg_xy : -⟪g, x - y⟫_ℝ ≤ M * ‖x - y‖ := by
    calc -⟪g, x - y⟫_ℝ
        ≤ |⟪g, x - y⟫_ℝ| := neg_le_abs _
      _ ≤ ‖g‖ * ‖x - y‖ := abs_real_inner_le_norm g (x - y)
      _ ≤ M * ‖x - y‖ := mul_le_mul_of_nonneg_right hg_norm (norm_nonneg _)
  have hamgm : 2 * M * ‖x - y‖ ≤ (L / 2) * ‖x - y‖ ^ 2 + 2 * M ^ 2 / L := by
    have hsq : 0 ≤ (L * ‖x - y‖ - 2 * M) ^ 2 / (2 * L) :=
      div_nonneg (sq_nonneg _) (by positivity)
    have hid : (L / 2) * ‖x - y‖ ^ 2 + 2 * M ^ 2 / L - 2 * M * ‖x - y‖ =
        (L * ‖x - y‖ - 2 * M) ^ 2 / (2 * L) := by
      field_simp [hL.ne']; ring
    linarith
  obtain ⟨hv_l, hv_u⟩ := abs_le.mp hv
  obtain ⟨he_l, he_u⟩ := abs_le.mp herr_abs
  exact ⟨by dsimp only; linarith, by dsimp only; linarith⟩

/-- Oracle-level nonsmooth Lipschitz approximate-to-Devolder reduction on `closedBall 0 R`. -/
theorem isDevolderOracleOn_of_isApproxFirstOrderOracleOn_lipschitz {d : ℕ} {f : Euc d → ℝ}
    {M R η L : ℝ} {oracle : Euc d → FirstOrderPair d}
    (hf_lip : IsMLipschitz M f) (hM : 0 ≤ M) (hR : 0 < R) (hη : 0 ≤ η) (hL : 0 < L)
    (ho : IsApproxFirstOrderOracleOn (Metric.closedBall 0 R) f R η oracle) :
    IsDevolderOracleOn (Metric.closedBall 0 R) f (4 * η + 2 * M ^ 2 / L) L
      (fun y ↦ ((oracle y).1 - 2 * η, (oracle y).2)) := by
  rw [isApproxFirstOrderOracleOn_iff] at ho
  rw [isDevolderOracleOn_iff]
  exact fun y hy ↦ devolder_of_approxFOO_lipschitz hf_lip hM hR hη hL hy (ho y hy)

private lemma approxFOO_of_devolder_closedBall_sub {d : ℕ} {s : Set (Euc d)} {f : Euc d → ℝ}
    {R δ L ρ fTil : ℝ} {y gTil : Euc d}
    (hf_conv : ConvexOn ℝ Set.univ f) (hR : 0 < R) (hδ : 0 ≤ δ) (hL : 0 < L) (hρ : 0 < ρ)
    (hball : Metric.closedBall y ρ ⊆ s) (hδ_le : δ ≤ (L / 2) * ρ ^ 2)
    (hdev : IsDevolderPairOn s f δ L y (fTil, gTil)) :
    IsApproxFirstOrderPair f R (max δ (2 * R * Real.sqrt (2 * δ * L))) y (fTil, gTil) := by
  rw [isDevolderPairOn_iff] at hdev
  have hy_mem : y ∈ s := hball (Metric.mem_closedBall_self hρ.le)
  have hy_dev := hdev y hy_mem
  simp only [sub_self, inner_zero_right, add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero] at hy_dev
  have hf_val : |fTil - f y| ≤ max δ (2 * R * Real.sqrt (2 * δ * L)) :=
    (abs_le.mpr ⟨by linarith [hy_dev.2], by linarith [hy_dev.1]⟩).trans (le_max_left _ _)
  obtain ⟨g, hg_sub⟩ := nonempty_hilbertSubdiff_of_convexOn hf_conv y
  have hgnorm : ‖gTil - g‖ ≤ Real.sqrt (2 * δ * L) := by
    let v := g - gTil
    rw [norm_sub_rev]
    change ‖v‖ ≤ Real.sqrt (2 * δ * L)
    by_cases hv0 : v = 0
    · simp only [hv0, norm_zero]; exact Real.sqrt_nonneg _
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      have hstep : ∀ t : ℝ, 0 ≤ t → t * ‖v‖ ≤ ρ →
          t * ‖v‖ ^ 2 ≤ (L / 2) * (t * ‖v‖) ^ 2 + δ := by
        intro t ht htv
        let x := y + t • v
        have hx_mem : x ∈ s := by
          refine hball ?_
          rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg ht]
          exact htv
        have hx_dev := (hdev x hx_mem).2
        have hx_sub := Optimization.mem_hilbertSubdiff_iff.mp hg_sub x
        have hxy : x - y = t • v := add_sub_cancel_left y (t • v)
        have hnorm_xy : ‖x - y‖ = t * ‖v‖ := by rw [hxy, norm_smul, Real.norm_of_nonneg ht]
        have hinner_v : ⟪g, x - y⟫_ℝ - ⟪gTil, x - y⟫_ℝ = t * ‖v‖ ^ 2 := by
          rw [← inner_sub_left (𝕜 := ℝ), hxy, real_inner_smul_right]
          dsimp only [v]; rw [real_inner_self_eq_norm_sq]
        rw [hnorm_xy] at hx_dev
        dsimp only [Prod.fst, Prod.snd] at hx_dev hy_dev
        linarith [hy_dev.1]
      rcases eq_or_lt_of_le hδ with rfl | hδ_pos
      · let t := min (ρ / ‖v‖) (1 / L)
        have ht_pos : 0 < t := lt_min (div_pos hρ hv_pos) (one_div_pos.mpr hL)
        have htv : t * ‖v‖ ≤ ρ := by
          calc t * ‖v‖ ≤ (ρ / ‖v‖) * ‖v‖ :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) hv_pos.le
            _ = ρ := div_mul_cancel₀ ρ hv_pos.ne'
        have htL : t * L ≤ 1 := by
          calc t * L ≤ (1 / L) * L := mul_le_mul_of_nonneg_right (min_le_right _ _) hL.le
            _ = 1 := one_div_mul_cancel hL.ne'
        have hineq := hstep t ht_pos.le htv
        have hprod_pos : 0 < t * ‖v‖ ^ 2 := mul_pos ht_pos (sq_pos_of_pos hv_pos)
        have hquad : (L / 2) * (t * ‖v‖) ^ 2 ≤ (1 / 2) * (t * ‖v‖ ^ 2) := by
          calc (L / 2) * (t * ‖v‖) ^ 2 = (t * L / 2) * (t * ‖v‖ ^ 2) := by ring
            _ ≤ (1 / 2) * (t * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_right (by linarith) hprod_pos.le
        linarith
      · let r := Real.sqrt (2 * δ / L)
        have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos (by positivity) hL)
        have hr_sq : r ^ 2 = 2 * δ / L := Real.sq_sqrt (div_nonneg (by positivity) hL.le)
        have hr_le_ρ : r ≤ ρ := by
          refine le_of_sq_le_sq ?_ hρ.le
          rw [hr_sq]; exact (div_le_iff₀ hL).mpr (by linarith)
        have htv : (r / ‖v‖) * ‖v‖ = r := div_mul_cancel₀ r hv_pos.ne'
        have hineq := hstep (r / ‖v‖) (div_nonneg hr_pos.le hv_pos.le) (htv.le.trans hr_le_ρ)
        have hr_mul_v : r * ‖v‖ ≤ 2 * δ := by
          have h1 : (r / ‖v‖) * ‖v‖ ^ 2 = r * ‖v‖ := by
            calc (r / ‖v‖) * ‖v‖ ^ 2 = ((r / ‖v‖) * ‖v‖) * ‖v‖ := by ring
              _ = r * ‖v‖ := by rw [htv]
          have h2 : (L / 2) * r ^ 2 + δ = 2 * δ := by rw [hr_sq]; field_simp [hL.ne']; ring
          rw [h1, htv, h2] at hineq; exact hineq
        have hsq_le : ‖v‖ ^ 2 ≤ 2 * δ * L := by
          have hsq1 : (r * ‖v‖) ^ 2 ≤ (2 * δ) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg hr_pos.le hv_pos.le) hr_mul_v 2
          have hsq2 : (2 * δ / L) * ‖v‖ ^ 2 ≤ 4 * δ ^ 2 := by
            calc (2 * δ / L) * ‖v‖ ^ 2 = r ^ 2 * ‖v‖ ^ 2 := by rw [hr_sq]
              _ = (r * ‖v‖) ^ 2 := by ring
              _ ≤ (2 * δ) ^ 2 := hsq1
              _ = 4 * δ ^ 2 := by ring
          have hmul := mul_le_mul_of_nonneg_right hsq2 hL.le
          have hlhs : (2 * δ / L) * ‖v‖ ^ 2 * L = 2 * δ * ‖v‖ ^ 2 := by field_simp [hL.ne']
          rw [hlhs] at hmul
          exact le_of_mul_le_mul_left (show (2 * δ) * ‖v‖ ^ 2 ≤ (2 * δ) * (2 * δ * L) by linarith)
            (by positivity)
        exact Real.le_sqrt_of_sq_le hsq_le
  rw [isApproxFirstOrderPair_iff]
  refine ⟨hf_val, g, hg_sub, hgnorm.trans ?_⟩
  calc Real.sqrt (2 * δ * L)
      = (2 * R * Real.sqrt (2 * δ * L)) / (2 * R) := by field_simp [hR.ne']
    _ ≤ max δ (2 * R * Real.sqrt (2 * δ * L)) / (2 * R) :=
        div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Global Devolder-to-approximate reduction: for any globally convex `f`, `R > 0`, `δ ≥ 0`, and
`L > 0`, every global `(δ, L)`-inexact first-order pair `(fTil, gTil)` at `y` is an `η`-approximate
first-order pair for `f` at `y` with `η = max δ (2 * R * √(2 * δ * L))`. -/
theorem approxFOO_of_devolder_univ {d : ℕ} {f : Euc d → ℝ} {R δ L fTil : ℝ} {y gTil : Euc d}
    (hf_conv : ConvexOn ℝ Set.univ f) (hR : 0 < R) (hδ : 0 ≤ δ) (hL : 0 < L)
    (hdev : IsDevolderPair f δ L y (fTil, gTil)) :
    IsApproxFirstOrderPair f R (max δ (2 * R * Real.sqrt (2 * δ * L))) y (fTil, gTil) := by
  let ρ := max 1 (Real.sqrt (2 * δ / L))
  have hρ_pos : 0 < ρ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hδ_le : δ ≤ (L / 2) * ρ ^ 2 := by
    have hsq : 2 * δ / L ≤ ρ ^ 2 := by
      calc 2 * δ / L = (Real.sqrt (2 * δ / L)) ^ 2 :=
            (Real.sq_sqrt (div_nonneg (by positivity) hL.le)).symm
        _ ≤ ρ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
    have hmul := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ L / 2 by positivity)
    have hlhs : (L / 2) * (2 * δ / L) = δ := by field_simp [hL.ne']
    linarith
  exact approxFOO_of_devolder_closedBall_sub hf_conv hR hδ hL hρ_pos (subset_univ _) hδ_le
    (isDevolderPairOn_univ_iff.mpr hdev)

/-- Oracle-level global Devolder-to-approximate reduction. -/
theorem isApproxFirstOrderOracleOn_of_isDevolderOracle_univ {d : ℕ} {s : Set (Euc d)}
    {f : Euc d → ℝ} {R δ L : ℝ} {oracle : Euc d → FirstOrderPair d}
    (hf_conv : ConvexOn ℝ Set.univ f) (hR : 0 < R) (hδ : 0 ≤ δ) (hL : 0 < L)
    (ho : IsDevolderOracleOn Set.univ f δ L oracle) :
    IsApproxFirstOrderOracleOn s f R (max δ (2 * R * Real.sqrt (2 * δ * L))) oracle := by
  rw [isDevolderOracleOn_iff] at ho
  rw [isApproxFirstOrderOracleOn_iff]
  exact fun y _ ↦ approxFOO_of_devolder_univ hf_conv hR hδ hL
    (isDevolderPairOn_univ_iff.mp (ho y (mem_univ y)))

/-- Ball-restricted Devolder-to-approximate reduction: for any globally convex `f`, `R > 0`,
`δ ≥ 0`, `L > 0`, and interior query point `y ∈ ball 0 R` satisfying the boundary-slack condition
`δ ≤ (L / 2) * (R - ‖y‖) ^ 2`, every `(δ, L)`-pair `(fTil, gTil)` on `closedBall 0 R` at `y` is an
`η`-approximate first-order pair with `η = max δ (2 * R * √(2 * δ * L))`. -/
theorem approxFOO_of_devolder_ball {d : ℕ} {f : Euc d → ℝ} {R δ L fTil : ℝ} {y gTil : Euc d}
    (hf_conv : ConvexOn ℝ Set.univ f) (hR : 0 < R) (hδ : 0 ≤ δ) (hL : 0 < L)
    (hy : y ∈ Metric.ball 0 R) (hδ_le : δ ≤ (L / 2) * (R - ‖y‖) ^ 2)
    (hdev : IsDevolderPairOn (Metric.closedBall 0 R) f δ L y (fTil, gTil)) :
    IsApproxFirstOrderPair f R (max δ (2 * R * Real.sqrt (2 * δ * L))) y (fTil, gTil) := by
  have hy_lt : ‖y‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hy
  have hρ_pos : 0 < R - ‖y‖ := sub_pos.mpr hy_lt
  have hball : Metric.closedBall y (R - ‖y‖) ⊆ Metric.closedBall 0 R := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    linarith [norm_le_norm_add_norm_sub' z y]
  exact approxFOO_of_devolder_closedBall_sub hf_conv hR hδ hL hρ_pos hball hδ_le hdev

/-- Oracle-level ball-restricted Devolder-to-approximate reduction on a concentric subball
`closedBall 0 r` (`r < R`) whenever `δ ≤ (L / 2) * (R - r) ^ 2`. -/
theorem isApproxFirstOrderOracleOn_of_isDevolderOracleOn_ball {d : ℕ} {f : Euc d → ℝ}
    {R r δ L : ℝ} {oracle : Euc d → FirstOrderPair d}
    (hf_conv : ConvexOn ℝ Set.univ f) (hR : 0 < R) (hrR : r < R) (hδ : 0 ≤ δ)
    (hL : 0 < L) (hδ_le : δ ≤ (L / 2) * (R - r) ^ 2)
    (ho : IsDevolderOracleOn (Metric.closedBall 0 R) f δ L oracle) :
    IsApproxFirstOrderOracleOn (Metric.closedBall 0 r) f R
      (max δ (2 * R * Real.sqrt (2 * δ * L))) oracle := by
  rw [isDevolderOracleOn_iff] at ho
  rw [isApproxFirstOrderOracleOn_iff]
  intro y hy
  have hy_norm : ‖y‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
  have hy_ball : y ∈ Metric.ball 0 R := by rw [Metric.mem_ball, dist_zero_right]; linarith
  have hy_R : y ∈ Metric.closedBall 0 R := Metric.ball_subset_closedBall hy_ball
  have hδ_y : δ ≤ (L / 2) * (R - ‖y‖) ^ 2 := by
    refine hδ_le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  exact approxFOO_of_devolder_ball hf_conv hR hδ hL hy_ball hδ_y (ho y hy_R)

end Papers.arxiv_2406_00576
