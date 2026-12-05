module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Guigues, Jiaming Liang, Renato D.
   C. Monteiro, "Universal subgradient and proximal bundle methods for convex and strongly
   convex hybrid composite optimization", arXiv:2407.10073 (v4),
   https://arxiv.org/abs/2407.10073. Original paper copyright (c) 2024-2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10073.BundleOuter

import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Executable Multi-Cut Universal Proximal Bundle Method and Hybrid Benchmark

Concrete parameter-free multiple-cuts (`(E2)`) realization of the Universal Proximal Bundle
(`U-PB`) method on `EuclideanSpace ℝ (Fin n)`, connecting the concrete inner-step recurrence to
`IsUPBCycle` and `IsUPBExecution` to establish universal termination with primal inner-iteration
complexity `upbComplexityBound`, together with a multi-dimensional non-degenerate hybrid benchmark
jointly inhabiting the hypotheses of both `U-CS` and `U-PB`:

1. **Concrete multi-cut inner cycle**: cutting-plane bundle sets `upbMultiCutBundle`, piecewise
   affine models `upbMultiCutModel`, proximal subproblem iterates `upbMultiCutIter`, global
   subproblem optimality, `(E2)` bundle-update validity `isBundleUpdate_upbMultiCutModel`, and
   `isUPBCycle_upbMultiCut`.
2. **Global inner-iteration trajectory of multi-cut `U-PB`**: active prox-centers
   `upbMultiCutCenter`, stepsizes `upbMultiCutLam`, within-cycle counters `upbMultiCutCycleIdx`,
   Step-1 proximal iterates `upbMultiCutGlobalIter`, and Step-2 best candidates
   `upbMultiCutGlobalBest`, with explicit null, reset, and serious transition equations.
3. **Executable complexity and universal termination**: extraction of `IsUPBExecution` prefixes
   (`exists_isUPBExecution_upbMultiCut`), constant-stepsize regime
   `upbMultiCutLam_const_of_lam₀_le`, uniform stepsize lower bounds
   (`upbMultiCutLam_ge_upbLamLowerBound`, `upbMultiCutLam_ge_div_upbU`), non-terminating
   inner-step bound `upbMultiCut_nonterminating_steps_le`, and universal `εBar`-optimal termination
   `exists_upbMultiCut_eps_solution`.
4. **Intended-domain hybrid strongly-convex benchmark**:
   `exists_nontrivial_hybrid_composite_benchmark` on `EuclideanSpace ℝ (Fin 2)` with `0 < Mf`,
   `0 < Lf`, `0 < D`, `0 < intrinsicConvexity h < intrinsicConvexity (f + h)`,
   `0 < initOptDist (f + h) x₀`, `0 < χ < 1`, and `2 ≤ NBar`.

## Main declarations

* `upbMultiCutBundle`, `upbMultiCutBundle_nonempty`, `upbMultiCutModel`, `upbMultiCutIter`,
  `upbMultiCutIter_isMin`, `isBundleUpdate_upbMultiCutModel`, `isUPBCycle_upbMultiCut`.
* `upbMultiCutCenter`, `upbMultiCutLam`, `upbMultiCutCycleIdx`, `upbMultiCutGlobalIter`,
  `upbMultiCutGlobalBest`.
* `exists_isUPBExecution_upbMultiCut`, `upbMultiCutLam_const_of_lam₀_le`,
  `upbMultiCutLam_ge_upbLamLowerBound`, `upbMultiCutLam_ge_div_upbU`,
  `exists_pos_le_upbMultiCutLam`, `upbMultiCut_nonterminating_steps_le`,
  `exists_upbMultiCut_eps_solution`.
* `exists_nontrivial_hybrid_composite_benchmark`.

## Source correspondence

Read against `version4-JOTA_revision.tex` (`arXiv:2407.10073v4`):

* `\label{sec:bundle}` (lines 1146–1273 & 1407–1429): concrete multiple-cuts bundle update `(E2)`
  (`upbMultiCutBundle`, `upbMultiCutModel`, `upbMultiCutIter`, `isBundleUpdate_upbMultiCutModel`),
  executable `U-PB` loop (`upbMultiCutCenter`, `upbMultiCutLam`, `upbMultiCutCycleIdx`,
  `upbMultiCutGlobalIter`, `upbMultiCutGlobalBest`), and Theorem `\label{complprimal-2U-PBt}`
  (`upbMultiCut_nonterminating_steps_le`, `exists_upbMultiCut_eps_solution`).
* `\label{sec:proofupb}` (lines 2360–2565): executable specializations of Lemma `\label{lemserious}`
  (`upbMultiCutLam_const_of_lam₀_le`) and Propositions `\label{lem1:U-PB}`–`\label{lem1:U-PB1}`
  (`exists_isUPBExecution_upbMultiCut`, `upbMultiCutLam_ge_upbLamLowerBound`,
  `upbMultiCutLam_ge_div_upbU`, `exists_pos_le_upbMultiCutLam`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_10073

open Filter PaperLib.Optimization Set Topology
open scoped NNReal InnerProductSpace RealInnerProductSpace

/-! ### Concrete multiple-cuts (`(E2)`) inner cycle -/

section MultiCutInnerCycle

variable {n : ℕ}

private def upbMultiCutBundleAux (f h : EuclideanSpace ℝ (Fin n) → EReal)
    (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xc : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    ℕ → { B : Finset (EuclideanSpace ℝ (Fin n)) // B.Nonempty }
  | 0 => ⟨{xc}, Finset.singleton_nonempty xc⟩
  | k + 1 => by
    classical
    let prev := upbMultiCutBundleAux f h f' xc lam k
    let mf := multiCutModel f f' prev.1 prev.2
    let x := if hlam : 0 < lam then
        VariationalAnalysis.proximalOp (mf + h) ⟨lam, hlam.le⟩ xc
      else xc
    exact ⟨insert x prev.1, Finset.insert_nonempty x prev.1⟩

/-- Finite bundle set $B_k$ maintained at inner iteration `k` of a multiple-cuts (`(E2)`) `U-PB`
cycle starting from $B_0 = \{x^c\}$ and adjoining each proximal iterate $x_k$. -/
def upbMultiCutBundle (f h : EuclideanSpace ℝ (Fin n) → EReal)
    (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xc : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (k : ℕ) :
    Finset (EuclideanSpace ℝ (Fin n)) :=
  (upbMultiCutBundleAux f h f' xc lam k).1

/-- Nonemptiness of `upbMultiCutBundle f h f' xc lam k` for every `k : ℕ`. -/
theorem upbMultiCutBundle_nonempty (f h : EuclideanSpace ℝ (Fin n) → EReal)
    (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xc : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (k : ℕ) :
    (upbMultiCutBundle f h f' xc lam k).Nonempty :=
  (upbMultiCutBundleAux f h f' xc lam k).2

/-- Cutting-plane model $f_k(u) = m_f(u; B_k)$ at inner iteration `k` of a multiple-cuts `U-PB`
cycle. -/
def upbMultiCutModel (f h : EuclideanSpace ℝ (Fin n) → EReal)
    (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xc : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) → EReal :=
  multiCutModel f f' (upbMultiCutBundle f h f' xc lam k)
    (upbMultiCutBundle_nonempty f h f' xc lam k)

/-- Definitional unfolding of `upbMultiCutModel`. -/
theorem upbMultiCutModel_def (f h : EuclideanSpace ℝ (Fin n) → EReal)
    (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xc : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (k : ℕ) :
    upbMultiCutModel f h f' xc lam k =
      multiCutModel f f' (upbMultiCutBundle f h f' xc lam k)
        (upbMultiCutBundle_nonempty f h f' xc lam k) := by rfl

/-- Proximal bundle iterate $x_k = \mathrm{prox}_{\lambda(f_k + h)}(x^c)$ computed in Step 1 of an
inner cycle of multiple-cuts `U-PB` (defaulting to `xc` when `lam ≤ 0`). -/
def upbMultiCutIter (f h : EuclideanSpace ℝ (Fin n) → EReal)
    (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xc : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  if hlam : 0 < lam then
    VariationalAnalysis.proximalOp (upbMultiCutModel f h f' xc lam k + h) ⟨lam, hlam.le⟩ xc
  else xc

/-- Definitional unfolding of `upbMultiCutIter`. -/
theorem upbMultiCutIter_def (f h : EuclideanSpace ℝ (Fin n) → EReal)
    (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xc : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (k : ℕ) :
    upbMultiCutIter f h f' xc lam k =
      if hlam : 0 < lam then
        VariationalAnalysis.proximalOp (upbMultiCutModel f h f' xc lam k + h) ⟨lam, hlam.le⟩ xc
      else xc := by rfl

/-- For `0 < lam`, `upbMultiCutIter` evaluates `VariationalAnalysis.proximalOp` on
`upbMultiCutModel f h f' xc lam k + h`. -/
theorem upbMultiCutIter_of_pos (f h : EuclideanSpace ℝ (Fin n) → EReal)
    (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xc : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    upbMultiCutIter f h f' xc lam k =
      VariationalAnalysis.proximalOp (upbMultiCutModel f h f' xc lam k + h) ⟨lam, hlam.le⟩ xc := by
  simp only [upbMultiCutIter_def, hlam, ↓reduceDIte]

/-- Initial bundle `upbMultiCutBundle f h f' xc lam 0 = {xc}`. -/
@[simp]
theorem upbMultiCutBundle_zero (f h : EuclideanSpace ℝ (Fin n) → EReal)
    (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xc : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    upbMultiCutBundle f h f' xc lam 0 = {xc} := by rfl

/-- Initial model `upbMultiCutModel f h f' xc lam 0` coincides with the exact linearization of `f`
at `xc`. -/
@[simp]
theorem upbMultiCutModel_zero_apply (f h : EuclideanSpace ℝ (Fin n) → EReal)
    (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xc : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    upbMultiCutModel f h f' xc lam 0 u = ((linearization f (f' xc) xc u : ℝ) : EReal) := by
  simp [upbMultiCutModel_def, multiCutModel_apply]

/-- Set-level recurrence `(upbMultiCutBundle ... (k + 1) : Set _) =
Set.insert (upbMultiCutIter ... k) (upbMultiCutBundle ... k : Set _)`. -/
theorem coe_upbMultiCutBundle_succ (f h : EuclideanSpace ℝ (Fin n) → EReal)
    (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xc : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (k : ℕ) :
    (upbMultiCutBundle f h f' xc lam (k + 1) : Set (EuclideanSpace ℝ (Fin n))) =
      Set.insert (upbMultiCutIter f h f' xc lam k)
        (upbMultiCutBundle f h f' xc lam k : Set (EuclideanSpace ℝ (Fin n))) := by
  classical
  ext z
  simp only [upbMultiCutBundle, upbMultiCutBundleAux, Finset.mem_coe, Finset.mem_insert]
  rfl

private lemma isClosedProperConvex_upbMultiCutComposite
    (f : EuclideanSpace ℝ (Fin n) → EReal)
    {h : EuclideanSpace ℝ (Fin n) → EReal} (hh : IsClosedProperConvex h)
    (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xc : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (k : ℕ) :
    IsClosedProperConvex (upbMultiCutModel f h f' xc lam k + h) := by
  obtain ⟨z₀, hz₀⟩ := hh.exists_ne_top
  refine (isClosedProperConvex_multiCutModel f f' _ _).add hh ⟨z₀, ?_, hz₀⟩
  rw [multiCutModel_apply]
  exact EReal.coe_ne_top _

/-- For closed proper convex `h` and `0 < lam`, `upbMultiCutIter f h f' xc lam k` lies in `dom h`
and globally minimizes `u ↦ (upbMultiCutModel f h f' xc lam k + h) u + ‖u - xc‖^2 / (2 * lam)`. -/
theorem upbMultiCutIter_isMin (f : EuclideanSpace ℝ (Fin n) → EReal)
    {h : EuclideanSpace ℝ (Fin n) → EReal} (hh : IsClosedProperConvex h)
    (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xc : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    h (upbMultiCutIter f h f' xc lam k) ≠ ⊤ ∧
      ∀ u : EuclideanSpace ℝ (Fin n),
        (upbMultiCutModel f h f' xc lam k + h) (upbMultiCutIter f h f' xc lam k) +
            ((‖upbMultiCutIter f h f' xc lam k - xc‖ ^ 2 / (2 * lam) : ℝ) : EReal) ≤
          (upbMultiCutModel f h f' xc lam k + h) u +
            ((‖u - xc‖ ^ 2 / (2 * lam) : ℝ) : EReal) := by
  have hΓ := isClosedProperConvex_upbMultiCutComposite f hh f' xc lam k
  have hprop : VariationalAnalysis.IsProperPotential (upbMultiCutModel f h f' xc lam k + h) :=
    VariationalAnalysis.isProperPotential_iff.mpr ⟨hΓ.ne_bot, hΓ.exists_ne_top⟩
  let τ : ℝ≥0 := ⟨lam, hlam.le⟩
  have hτ : (0 : ℝ≥0) < τ := NNReal.coe_pos.mp hlam
  let x := VariationalAnalysis.proximalOp (upbMultiCutModel f h f' xc lam k + h) τ xc
  have hx_eq : upbMultiCutIter f h f' xc lam k = x := upbMultiCutIter_of_pos f h f' xc hlam k
  rw [hx_eq]
  refine ⟨?_, fun u ↦ ?_⟩
  · have htop : (upbMultiCutModel f h f' xc lam k + h) x ≠ ⊤ :=
      VariationalAnalysis.apply_proximalOp_ne_top hprop hΓ.convex_epigraph
        hΓ.lowerSemicontinuous hτ xc
    intro hhtop
    apply htop
    change upbMultiCutModel f h f' xc lam k x + h x = ⊤
    rw [hhtop, upbMultiCutModel_def, multiCutModel_apply, EReal.coe_add_top]
  · have hmem : x ∈ TauCeti.moreauYosidaResolvent (upbMultiCutModel f h f' xc lam k + h) τ xc :=
      VariationalAnalysis.proximalOp_mem_moreauYosidaResolvent hprop
        hΓ.convex_epigraph hΓ.lowerSemicontinuous hτ xc
    have hmin := TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent hτ hmem u
    rwa [dist_eq_norm, dist_eq_norm, norm_sub_rev xc x, norm_sub_rev xc u] at hmin

private lemma upbMultiCutBundle_subset_dom
    {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hh : IsClosedProperConvex h)
    {xc : EuclideanSpace ℝ (Fin n)} (hxc : h xc ≠ ⊤)
    {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    (upbMultiCutBundle f h f' xc lam k : Set (EuclideanSpace ℝ (Fin n))) ⊆ {z | h z ≠ ⊤} := by
  induction k with
  | zero =>
    intro z hz
    simp only [upbMultiCutBundle_zero, Finset.coe_singleton, Set.mem_singleton_iff] at hz
    exact hz ▸ hxc
  | succ k ih =>
    rw [coe_upbMultiCutBundle_succ]
    rintro z (rfl | hz)
    · exact (upbMultiCutIter_isMin f hh f' xc hlam k).1
    · exact ih hz

/-- Every model transition `upbMultiCutModel ... k → upbMultiCutModel ... (k + 1)` satisfies the
bundle update condition `IsBundleUpdate` when `IsSubgradOracleOn f h f'`, `h xc ≠ ⊤`, and
`0 < lam`. -/
theorem isBundleUpdate_upbMultiCutModel {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (horacle : IsSubgradOracleOn f h f')
    {xc : EuclideanSpace ℝ (Fin n)} (hxc : h xc ≠ ⊤)
    {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    IsBundleUpdate f h f' xc (upbMultiCutIter f h f' xc lam k)
      (upbMultiCutModel f h f' xc lam k) (upbMultiCutModel f h f' xc lam (k + 1)) lam := by
  have hh := (isSubgradOracleOn_iff.mp horacle).2.1
  rw [upbMultiCutModel_def, upbMultiCutModel_def]
  refine isBundleUpdate_multiCutModel horacle hlam
    (upbMultiCutBundle_nonempty f h f' xc lam k)
    (upbMultiCutBundle_nonempty f h f' xc lam (k + 1))
    (upbMultiCutBundle_subset_dom hh hxc hlam k)
    (upbMultiCutIter_isMin f hh f' xc hlam k).2 ?_ ?_
  · rw [coe_upbMultiCutBundle_succ]
    rintro z (hz | rfl)
    · exact Set.mem_insert_of_mem _ (activeCutSet_subset f f' _ _ _ hz)
    · exact Set.mem_insert _ _
  · rw [coe_upbMultiCutBundle_succ]
    rintro z (rfl | hz)
    · exact Or.inr (Set.mem_singleton _)
    · exact Or.inl hz

/-- Any prefix `0, ..., m` of the concrete multiple-cuts sequence whose strict null-step condition
`(1 - χ) * εBar / 2 < tGap k` holds for all `k < m` forms a valid `IsUPBCycle`. -/
theorem isUPBCycle_upbMultiCut {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (horacle : IsSubgradOracleOn f h f')
    {xc : EuclideanSpace ℝ (Fin n)} (hxc : h xc ≠ ⊤)
    {lam χ εBar : ℝ} (hlam : 0 < lam) (hχ0 : 0 ≤ χ) (hχ1 : χ < 1) (hε : 0 < εBar) {m : ℕ}
    (hnull : ∀ k < m,
      (1 - χ) * εBar / 2 <
        tGap f h xc lam χ (upbMultiCutModel f h f' xc lam) (upbMultiCutIter f h f' xc lam) k) :
    IsUPBCycle f h f' xc lam χ εBar m
      (upbMultiCutModel f h f' xc lam) (upbMultiCutIter f h f' xc lam) := by
  have hh := (isSubgradOracleOn_iff.mp horacle).2.1
  rw [isUPBCycle_iff]
  refine ⟨hxc, hlam, hχ0, hχ1, hε,
    isClosedProperConvex_multiCutModel f f' _ _,
    fun u ↦ by rw [upbMultiCutModel_zero_apply],
    multiCutModel_le horacle (upbMultiCutBundle_nonempty f h f' xc lam 0)
      (upbMultiCutBundle_subset_dom hh hxc hlam 0),
    fun k _ u ↦ (upbMultiCutIter_isMin f hh f' xc hlam k).2 u,
    fun k hk ↦ ⟨hnull k hk, isBundleUpdate_upbMultiCutModel horacle hxc hlam k⟩⟩

end MultiCutInnerCycle

/-! ### Global inner-iteration execution of multiple-cuts `U-PB` -/

section GlobalMultiCutUPB

variable {n : ℕ}

private def upbMultiCutConfig (f h : EuclideanSpace ℝ (Fin n) → EReal)
    (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (χ εBar : ℝ) (NBar : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (lam₀ : ℝ) :
    ℕ → EuclideanSpace ℝ (Fin n) × ℝ × ℕ
  | 0 => (x₀, lam₀, 0)
  | t + 1 => by
    classical
    let cfg := upbMultiCutConfig f h f' χ εBar NBar x₀ lam₀ t
    let xc := cfg.1
    let lam := cfg.2.1
    let idx := cfg.2.2
    let gap := tGap f h xc lam χ (upbMultiCutModel f h f' xc lam)
      (upbMultiCutIter f h f' xc lam) idx
    exact if (1 - χ) * εBar / 2 < gap then
      if idx + 1 < NBar then (xc, lam, idx + 1)
      else (xc, lam / 2, 0)
    else (upbMultiCutIter f h f' xc lam idx, lam, 0)

/-- Active prox-center $\hat{x}_{k-1}$ at global inner iteration `t` of multiple-cuts `U-PB`. -/
def upbMultiCutCenter (f h : EuclideanSpace ℝ (Fin n) → EReal)
    (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (χ εBar : ℝ) (NBar : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (lam₀ : ℝ) (t : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  (upbMultiCutConfig f h f' χ εBar NBar x₀ lam₀ t).1

/-- Active proximal stepsize $\lambda$ at global inner iteration `t` of multiple-cuts `U-PB`. -/
def upbMultiCutLam (f h : EuclideanSpace ℝ (Fin n) → EReal)
    (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (χ εBar : ℝ) (NBar : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (lam₀ : ℝ) (t : ℕ) : ℝ :=
  (upbMultiCutConfig f h f' χ εBar NBar x₀ lam₀ t).2.1

/-- Within-cycle inner-iteration index $N \in \{0, \dots, \overline{N} - 1\}$ at global inner
iteration `t` of multiple-cuts `U-PB`. -/
def upbMultiCutCycleIdx (f h : EuclideanSpace ℝ (Fin n) → EReal)
    (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (χ εBar : ℝ) (NBar : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (lam₀ : ℝ) (t : ℕ) : ℕ :=
  (upbMultiCutConfig f h f' χ εBar NBar x₀ lam₀ t).2.2

/-- Step-1 proximal trial iterate $x_{t+1}$ evaluated at global inner iteration `t` of multiple-cuts
`U-PB`. -/
def upbMultiCutGlobalIter (f h : EuclideanSpace ℝ (Fin n) → EReal)
    (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (χ εBar : ℝ) (NBar : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (lam₀ : ℝ) (t : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  upbMultiCutIter f h f'
    (upbMultiCutCenter f h f' χ εBar NBar x₀ lam₀ t)
    (upbMultiCutLam f h f' χ εBar NBar x₀ lam₀ t)
    (upbMultiCutCycleIdx f h f' χ εBar NBar x₀ lam₀ t)

/-- Definitional unfolding of `upbMultiCutGlobalIter`. -/
theorem upbMultiCutGlobalIter_def (f h : EuclideanSpace ℝ (Fin n) → EReal)
    (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (χ εBar : ℝ) (NBar : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (lam₀ : ℝ) (t : ℕ) :
    upbMultiCutGlobalIter f h f' χ εBar NBar x₀ lam₀ t =
      upbMultiCutIter f h f'
        (upbMultiCutCenter f h f' χ εBar NBar x₀ lam₀ t)
        (upbMultiCutLam f h f' χ εBar NBar x₀ lam₀ t)
        (upbMultiCutCycleIdx f h f' χ εBar NBar x₀ lam₀ t) := by rfl

/-- Step-2 best candidate $y_{t+1}$ maintained at global inner iteration `t` of multiple-cuts
`U-PB`. -/
def upbMultiCutGlobalBest (f h : EuclideanSpace ℝ (Fin n) → EReal)
    (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (χ εBar : ℝ) (NBar : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (lam₀ : ℝ) (t : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  let xc := upbMultiCutCenter f h f' χ εBar NBar x₀ lam₀ t
  let lam := upbMultiCutLam f h f' χ εBar NBar x₀ lam₀ t
  yIter f h xc lam χ (upbMultiCutIter f h f' xc lam)
    (upbMultiCutCycleIdx f h f' χ εBar NBar x₀ lam₀ t)

/-- Definitional unfolding of `upbMultiCutGlobalBest`. -/
theorem upbMultiCutGlobalBest_def (f h : EuclideanSpace ℝ (Fin n) → EReal)
    (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (χ εBar : ℝ) (NBar : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (lam₀ : ℝ) (t : ℕ) :
    upbMultiCutGlobalBest f h f' χ εBar NBar x₀ lam₀ t =
      yIter f h (upbMultiCutCenter f h f' χ εBar NBar x₀ lam₀ t)
        (upbMultiCutLam f h f' χ εBar NBar x₀ lam₀ t) χ
        (upbMultiCutIter f h f' (upbMultiCutCenter f h f' χ εBar NBar x₀ lam₀ t)
          (upbMultiCutLam f h f' χ εBar NBar x₀ lam₀ t))
        (upbMultiCutCycleIdx f h f' χ εBar NBar x₀ lam₀ t) := by rfl

@[simp]
theorem upbMultiCutCenter_zero (f h : EuclideanSpace ℝ (Fin n) → EReal)
    (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (χ εBar : ℝ) (NBar : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (lam₀ : ℝ) :
    upbMultiCutCenter f h f' χ εBar NBar x₀ lam₀ 0 = x₀ := by rfl

@[simp]
theorem upbMultiCutLam_zero (f h : EuclideanSpace ℝ (Fin n) → EReal)
    (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (χ εBar : ℝ) (NBar : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (lam₀ : ℝ) :
    upbMultiCutLam f h f' χ εBar NBar x₀ lam₀ 0 = lam₀ := by rfl

@[simp]
theorem upbMultiCutCycleIdx_zero (f h : EuclideanSpace ℝ (Fin n) → EReal)
    (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (χ εBar : ℝ) (NBar : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (lam₀ : ℝ) :
    upbMultiCutCycleIdx f h f' χ εBar NBar x₀ lam₀ 0 = 0 := by rfl

/-- Step 3.a (null update) transition of multiple-cuts `U-PB`. -/
theorem upbMultiCut_succ_of_null {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {χ εBar : ℝ} {NBar : ℕ} {x₀ : EuclideanSpace ℝ (Fin n)} {lam₀ : ℝ} {t : ℕ}
    (hgap : (1 - χ) * εBar / 2 <
      tGap f h (upbMultiCutCenter f h f' χ εBar NBar x₀ lam₀ t)
        (upbMultiCutLam f h f' χ εBar NBar x₀ lam₀ t) χ
        (upbMultiCutModel f h f' (upbMultiCutCenter f h f' χ εBar NBar x₀ lam₀ t)
          (upbMultiCutLam f h f' χ εBar NBar x₀ lam₀ t))
        (upbMultiCutIter f h f' (upbMultiCutCenter f h f' χ εBar NBar x₀ lam₀ t)
          (upbMultiCutLam f h f' χ εBar NBar x₀ lam₀ t))
        (upbMultiCutCycleIdx f h f' χ εBar NBar x₀ lam₀ t))
    (hidx : upbMultiCutCycleIdx f h f' χ εBar NBar x₀ lam₀ t + 1 < NBar) :
    upbMultiCutCenter f h f' χ εBar NBar x₀ lam₀ (t + 1) =
        upbMultiCutCenter f h f' χ εBar NBar x₀ lam₀ t ∧
      upbMultiCutLam f h f' χ εBar NBar x₀ lam₀ (t + 1) =
        upbMultiCutLam f h f' χ εBar NBar x₀ lam₀ t ∧
      upbMultiCutCycleIdx f h f' χ εBar NBar x₀ lam₀ (t + 1) =
        upbMultiCutCycleIdx f h f' χ εBar NBar x₀ lam₀ t + 1 := by
  dsimp only [upbMultiCutCenter, upbMultiCutLam, upbMultiCutCycleIdx,
    upbMultiCutConfig] at hgap hidx ⊢
  simp only [hgap, hidx, ↓reduceIte, and_self]

/-- Step 3.b (reset update) transition of multiple-cuts `U-PB`. -/
theorem upbMultiCut_succ_of_reset {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {χ εBar : ℝ} {NBar : ℕ} {x₀ : EuclideanSpace ℝ (Fin n)} {lam₀ : ℝ} {t : ℕ}
    (hgap : (1 - χ) * εBar / 2 <
      tGap f h (upbMultiCutCenter f h f' χ εBar NBar x₀ lam₀ t)
        (upbMultiCutLam f h f' χ εBar NBar x₀ lam₀ t) χ
        (upbMultiCutModel f h f' (upbMultiCutCenter f h f' χ εBar NBar x₀ lam₀ t)
          (upbMultiCutLam f h f' χ εBar NBar x₀ lam₀ t))
        (upbMultiCutIter f h f' (upbMultiCutCenter f h f' χ εBar NBar x₀ lam₀ t)
          (upbMultiCutLam f h f' χ εBar NBar x₀ lam₀ t))
        (upbMultiCutCycleIdx f h f' χ εBar NBar x₀ lam₀ t))
    (hidx : ¬ upbMultiCutCycleIdx f h f' χ εBar NBar x₀ lam₀ t + 1 < NBar) :
    upbMultiCutCenter f h f' χ εBar NBar x₀ lam₀ (t + 1) =
        upbMultiCutCenter f h f' χ εBar NBar x₀ lam₀ t ∧
      upbMultiCutLam f h f' χ εBar NBar x₀ lam₀ (t + 1) =
        upbMultiCutLam f h f' χ εBar NBar x₀ lam₀ t / 2 ∧
      upbMultiCutCycleIdx f h f' χ εBar NBar x₀ lam₀ (t + 1) = 0 := by
  dsimp only [upbMultiCutCenter, upbMultiCutLam, upbMultiCutCycleIdx,
    upbMultiCutConfig] at hgap hidx ⊢
  simp only [hgap, hidx, ↓reduceIte, and_self]

/-- Step 3.c (serious update) transition of multiple-cuts `U-PB`. -/
theorem upbMultiCut_succ_of_serious {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {χ εBar : ℝ} {NBar : ℕ} {x₀ : EuclideanSpace ℝ (Fin n)} {lam₀ : ℝ} {t : ℕ}
    (hgap : tGap f h (upbMultiCutCenter f h f' χ εBar NBar x₀ lam₀ t)
        (upbMultiCutLam f h f' χ εBar NBar x₀ lam₀ t) χ
        (upbMultiCutModel f h f' (upbMultiCutCenter f h f' χ εBar NBar x₀ lam₀ t)
          (upbMultiCutLam f h f' χ εBar NBar x₀ lam₀ t))
        (upbMultiCutIter f h f' (upbMultiCutCenter f h f' χ εBar NBar x₀ lam₀ t)
          (upbMultiCutLam f h f' χ εBar NBar x₀ lam₀ t))
        (upbMultiCutCycleIdx f h f' χ εBar NBar x₀ lam₀ t) ≤ (1 - χ) * εBar / 2) :
    upbMultiCutCenter f h f' χ εBar NBar x₀ lam₀ (t + 1) =
        upbMultiCutGlobalIter f h f' χ εBar NBar x₀ lam₀ t ∧
      upbMultiCutLam f h f' χ εBar NBar x₀ lam₀ (t + 1) =
        upbMultiCutLam f h f' χ εBar NBar x₀ lam₀ t ∧
      upbMultiCutCycleIdx f h f' χ εBar NBar x₀ lam₀ (t + 1) = 0 := by
  have hnot : ¬ (1 - χ) * εBar / 2 <
      tGap f h (upbMultiCutCenter f h f' χ εBar NBar x₀ lam₀ t)
        (upbMultiCutLam f h f' χ εBar NBar x₀ lam₀ t) χ
        (upbMultiCutModel f h f' (upbMultiCutCenter f h f' χ εBar NBar x₀ lam₀ t)
          (upbMultiCutLam f h f' χ εBar NBar x₀ lam₀ t))
        (upbMultiCutIter f h f' (upbMultiCutCenter f h f' χ εBar NBar x₀ lam₀ t)
          (upbMultiCutLam f h f' χ εBar NBar x₀ lam₀ t))
        (upbMultiCutCycleIdx f h f' χ εBar NBar x₀ lam₀ t) := not_lt.mpr hgap
  rw [upbMultiCutGlobalIter_def]
  dsimp only [upbMultiCutCenter, upbMultiCutLam, upbMultiCutCycleIdx, upbMultiCutConfig] at hnot ⊢
  simp only [hnot, ↓reduceIte, and_self]

/-- **Outer `IsUPBExecution` extraction for concrete multiple-cuts `U-PB`.** At every global inner
iteration `t : ℕ`, the completed serious and reset cycles up to step `t` form a valid
`IsUPBExecution` starting at `xHat 0 = x₀`, followed by `rTail` trailing reset cycles and
`upbMultiCutCycleIdx ... t < NBar` null steps in the ongoing cycle, with exact inner-step
accounting `(∑ k ∈ Icc 1 K, (mSeq k + 1)) + ((∑ k ∈ Icc 1 K, rSeq k) + rTail) * NBar + idx = t`. -/
theorem exists_isUPBExecution_upbMultiCut {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (horacle : IsSubgradOracleOn f h f')
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : h x₀ ≠ ⊤)
    {χ εBar lam₀ : ℝ} (hχ0 : 0 ≤ χ) (hχ1 : χ < 1) (hlam₀ : 0 < lam₀) (hε : 0 < εBar)
    {NBar : ℕ} (hN : 1 ≤ NBar) (t : ℕ) :
    ∃ (K rTail : ℕ) (xHat yHat : ℕ → EuclideanSpace ℝ (Fin n))
      (ΓHat : ℕ → EuclideanSpace ℝ (Fin n) → EReal)
      (lamSeq : ℕ → ℝ) (rSeq mSeq : ℕ → ℕ),
      IsUPBExecution f h f' χ εBar lam₀ NBar K xHat yHat ΓHat lamSeq rSeq mSeq ∧
      xHat 0 = x₀ ∧
      upbMultiCutCenter f h f' χ εBar NBar x₀ lam₀ t = xHat K ∧
      upbMultiCutLam f h f' χ εBar NBar x₀ lam₀ t = lamSeq K / (2 : ℝ) ^ rTail ∧
      upbMultiCutCycleIdx f h f' χ εBar NBar x₀ lam₀ t < NBar ∧
      (∀ j < upbMultiCutCycleIdx f h f' χ εBar NBar x₀ lam₀ t,
        (1 - χ) * εBar / 2 <
          tGap f h (xHat K) (upbMultiCutLam f h f' χ εBar NBar x₀ lam₀ t) χ
            (upbMultiCutModel f h f' (xHat K) (upbMultiCutLam f h f' χ εBar NBar x₀ lam₀ t))
            (upbMultiCutIter f h f' (xHat K) (upbMultiCutLam f h f' χ εBar NBar x₀ lam₀ t)) j ∧
        ∃ s < t, upbMultiCutIter f h f' (xHat K) (upbMultiCutLam f h f' χ εBar NBar x₀ lam₀ t) j =
          upbMultiCutGlobalIter f h f' χ εBar NBar x₀ lam₀ s) ∧
      (∀ q < rTail, ∃ (fRes : ℕ → EuclideanSpace ℝ (Fin n) → EReal)
          (xRes : ℕ → EuclideanSpace ℝ (Fin n)),
        IsUPBCycle f h f' (xHat K) (lamSeq K / (2 : ℝ) ^ q) χ εBar (NBar - 1) fRes xRes ∧
        ∀ j < NBar,
          (1 - χ) * εBar / 2 < tGap f h (xHat K) (lamSeq K / (2 : ℝ) ^ q) χ fRes xRes j) ∧
      (∀ k ∈ Finset.Icc 1 K,
        ∃ s < t, yHat k = upbMultiCutGlobalIter f h f' χ εBar NBar x₀ lam₀ s) ∧
      (∑ k ∈ Finset.Icc 1 K, (mSeq k + 1)) +
        ((∑ k ∈ Finset.Icc 1 K, rSeq k) + rTail) * NBar +
        upbMultiCutCycleIdx f h f' χ εBar NBar x₀ lam₀ t = t := by
  induction t with
  | zero =>
    refine ⟨0, 0, fun _ ↦ x₀, fun _ ↦ x₀, fun _ ↦ f + h, fun _ ↦ lam₀, fun _ ↦ 0, fun _ ↦ 0,
      ?_, rfl, rfl, by simp, hN, ?_, ?_, ?_, by simp⟩
    · rw [isUPBExecution_iff]
      exact ⟨hx₀, hχ0, hχ1, hlam₀, hε, hN, rfl, fun k hk ↦ by simp at hk⟩
    · intro j hj; simp at hj
    · intro q hq; exact False.elim (Nat.not_lt_zero q hq)
    · intro k hk; simp at hk
  | succ t ih =>
    obtain ⟨K, rTail, xHat, yHat, ΓHat, lamSeq, rSeq, mSeq, hexec, hx0, hxc_eq, hlam_eq,
      hidx_lt, hong, htail, hy_prev, hcount⟩ := ih
    set xc := upbMultiCutCenter f h f' χ εBar NBar x₀ lam₀ t
    set lam := upbMultiCutLam f h f' χ εBar NBar x₀ lam₀ t
    set idx := upbMultiCutCycleIdx f h f' χ εBar NBar x₀ lam₀ t
    have hlamK_pos : 0 < lamSeq K := by
      rw [hexec.lamSeq_eq_div_pow le_rfl]; positivity
    have hlam_pos : 0 < lam := by
      rw [hlam_eq]; positivity
    have hxK_dom : h (xHat K) ≠ ⊤ := by
      rcases Nat.eq_zero_or_pos K with rfl | hK_pos
      · exact (isUPBExecution_iff.mp hexec).1
      · obtain ⟨_, _, _, fSer, xSer, hcyc, _, hxk, _, _⟩ :=
          (isUPBExecution_iff.mp hexec).2.2.2.2.2.2.2 K
            (Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt hK_pos, le_rfl⟩)
        rw [hxk]
        exact hcyc.xIter_ne_top horacle le_rfl
    set gap := tGap f h xc lam χ (upbMultiCutModel f h f' xc lam)
      (upbMultiCutIter f h f' xc lam) idx
    by_cases hgap : (1 - χ) * εBar / 2 < gap
    · by_cases hidx : idx + 1 < NBar
      · obtain ⟨hc1, hl1, hi1⟩ := upbMultiCut_succ_of_null hgap hidx
        refine ⟨K, rTail, xHat, yHat, ΓHat, lamSeq, rSeq, mSeq, hexec, hx0,
          hc1.trans hxc_eq, hl1.trans hlam_eq, hi1.symm ▸ hidx, ?_, htail,
          fun k hk ↦ let ⟨s, hs, hy⟩ := hy_prev k hk; ⟨s, Nat.lt_succ_of_lt hs, hy⟩,
          by rw [hi1]; omega⟩
        rw [hi1, hl1]
        intro j hj
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj_lt | rfl
        · obtain ⟨hg, s, hs, heq⟩ := hong j hj_lt
          exact ⟨hg, s, Nat.lt_succ_of_lt hs, heq⟩
        · refine ⟨by simpa only [← hxc_eq] using hgap, t, Nat.lt_succ_self t, ?_⟩
          rw [upbMultiCutGlobalIter_def, ← hxc_eq]
      · obtain ⟨hc1, hl1, hi1⟩ := upbMultiCut_succ_of_reset hgap hidx
        have hidx_eq : idx + 1 = NBar := by omega
        have hall_cur : ∀ j < NBar, (1 - χ) * εBar / 2 <
            tGap f h (xHat K) lam χ (upbMultiCutModel f h f' (xHat K) lam)
              (upbMultiCutIter f h f' (xHat K) lam) j := fun j hj ↦ by
          rcases lt_or_eq_of_le (show j ≤ idx by omega) with hj_lt | rfl
          · exact (hong j hj_lt).1
          · simpa only [← hxc_eq] using hgap
        refine ⟨K, rTail + 1, xHat, yHat, ΓHat, lamSeq, rSeq, mSeq, hexec, hx0,
          hc1.trans hxc_eq,
          by rw [hl1]; change lam / 2 = _; rw [hlam_eq, pow_succ, div_div],
          by rw [hi1]; exact hN,
          fun j hj ↦ by rw [hi1] at hj; exact False.elim (Nat.not_lt_zero j hj),
          ?_,
          fun k hk ↦ let ⟨s, hs, hy⟩ := hy_prev k hk; ⟨s, Nat.lt_succ_of_lt hs, hy⟩,
          by rw [hi1]; calc
            (∑ k ∈ Finset.Icc 1 K, (mSeq k + 1)) +
                ((∑ k ∈ Finset.Icc 1 K, rSeq k) + (rTail + 1)) * NBar + 0
              = (∑ k ∈ Finset.Icc 1 K, (mSeq k + 1)) +
                  ((∑ k ∈ Finset.Icc 1 K, rSeq k) + rTail) * NBar + NBar := by ring
            _ = (∑ k ∈ Finset.Icc 1 K, (mSeq k + 1)) +
                  ((∑ k ∈ Finset.Icc 1 K, rSeq k) + rTail) * NBar + (idx + 1) := by rw [hidx_eq]
            _ = t + 1 := by omega⟩
        intro q hq
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hq) with hq_lt | rfl
        · exact htail q hq_lt
        · rw [← hlam_eq]
          exact ⟨upbMultiCutModel f h f' (xHat K) lam, upbMultiCutIter f h f' (xHat K) lam,
            isUPBCycle_upbMultiCut horacle hxK_dom hlam_pos hχ0 hχ1 hε
              (fun k hk ↦ hall_cur k (by omega)),
            hall_cur⟩
    · have hgap_le : gap ≤ (1 - χ) * εBar / 2 := le_of_not_gt hgap
      obtain ⟨hc1, hl1, hi1⟩ := upbMultiCut_succ_of_serious hgap_le
      let xNext := upbMultiCutGlobalIter f h f' χ εBar NBar x₀ lam₀ t
      let yNext := yIter f h (xHat K) lam χ (upbMultiCutIter f h f' (xHat K) lam) idx
      let ΓNext := upbMultiCutModel f h f' (xHat K) lam idx + h
      let xHat' : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ if k ≤ K then xHat k else xNext
      let yHat' : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ if k ≤ K then yHat k else yNext
      let ΓHat' : ℕ → EuclideanSpace ℝ (Fin n) → EReal := fun k ↦ if k ≤ K then ΓHat k else ΓNext
      let lamSeq' : ℕ → ℝ := fun k ↦ if k ≤ K then lamSeq k else lam
      let rSeq' : ℕ → ℕ := fun k ↦ if k = K + 1 then rTail else rSeq k
      let mSeq' : ℕ → ℕ := fun k ↦ if k = K + 1 then idx else mSeq k
      have hcyc_ser : IsUPBCycle f h f' (xHat K) lam χ εBar idx
          (upbMultiCutModel f h f' (xHat K) lam) (upbMultiCutIter f h f' (xHat K) lam) :=
        isUPBCycle_upbMultiCut horacle hxK_dom hlam_pos hχ0 hχ1 hε fun k hk ↦ (hong k hk).1
      have hexec' : IsUPBExecution f h f' χ εBar lam₀ NBar (K + 1)
          xHat' yHat' ΓHat' lamSeq' rSeq' mSeq' := by
        obtain ⟨_, _, _, _, _, _, hlam0, hsteps⟩ := isUPBExecution_iff.mp hexec
        rw [isUPBExecution_iff]
        refine ⟨by simp [xHat', hx0, hx₀], hχ0, hχ1, hlam₀, hε, hN,
          by simp [lamSeq', hlam0], fun k hk ↦ ?_⟩
        obtain ⟨hk1, hk_le⟩ := Finset.mem_Icc.mp hk
        rcases lt_or_eq_of_le hk_le with hk_lt | rfl
        · have hkK : k ≤ K := Nat.le_of_lt_succ hk_lt
          simp only [xHat', yHat', ΓHat', lamSeq', rSeq', mSeq',
            show k ≠ K + 1 by omega, hkK, show k - 1 ≤ K by omega, ↓reduceIte]
          exact hsteps k (Finset.mem_Icc.mpr ⟨hk1, hkK⟩)
        · simp only [xHat', yHat', ΓHat', lamSeq', rSeq', mSeq',
            Nat.add_sub_cancel, le_rfl, show ¬ K + 1 ≤ K by omega, ↓reduceIte]
          refine ⟨htail, hlam_eq, hidx_lt, upbMultiCutModel f h f' (xHat K) lam,
            upbMultiCutIter f h f' (xHat K) lam, hcyc_ser,
            by simpa only [← hxc_eq] using hgap_le,
            by dsimp only [xNext]; rw [upbMultiCutGlobalIter_def]
               change upbMultiCutIter f h f' xc lam idx = _; rw [hxc_eq],
            rfl, rfl⟩
      refine ⟨K + 1, 0, xHat', yHat', ΓHat', lamSeq', rSeq', mSeq', hexec',
        by simp [xHat', hx0],
        by simp [hc1, xHat', xNext],
        by simp [hl1, lamSeq', lam],
        by rw [hi1]; exact hN,
        fun j hj ↦ by rw [hi1] at hj; exact False.elim (Nat.not_lt_zero j hj),
        fun q hq ↦ False.elim (Nat.not_lt_zero q hq),
        ?_, ?_⟩
      · intro k hk
        obtain ⟨hk1, hk_le⟩ := Finset.mem_Icc.mp hk
        rcases lt_or_eq_of_le hk_le with hk_lt | rfl
        · have hkK : k ≤ K := Nat.le_of_lt_succ hk_lt
          simp only [yHat', hkK, ↓reduceIte]
          obtain ⟨s, hs, hy⟩ := hy_prev k (Finset.mem_Icc.mpr ⟨hk1, hkK⟩)
          exact ⟨s, Nat.lt_succ_of_lt hs, hy⟩
        · simp only [yHat', show ¬ K + 1 ≤ K by omega, ↓reduceIte]
          obtain ⟨j, hj_le, hy_eq⟩ :=
            (yIter_mem_image_and_isMin f h (xHat K) lam χ
              (upbMultiCutIter f h f' (xHat K) lam) idx).1
          rcases lt_or_eq_of_le hj_le with hj_lt | rfl
          · obtain ⟨_, s, hs, heq⟩ := hong j hj_lt
            exact ⟨s, Nat.lt_succ_of_lt hs, hy_eq.trans heq⟩
          · refine ⟨t, Nat.lt_succ_self t, ?_⟩
            dsimp only [yNext]
            rw [hy_eq, upbMultiCutGlobalIter_def]
            change _ = upbMultiCutIter f h f' xc lam idx
            rw [hxc_eq]
      · rw [hi1, add_zero, add_zero, Finset.sum_Icc_succ_top (Nat.le_add_left 1 K),
          Finset.sum_Icc_succ_top (Nat.le_add_left 1 K)]
        have hsum_m : ∑ k ∈ Finset.Icc 1 K, (mSeq' k + 1) =
            ∑ k ∈ Finset.Icc 1 K, (mSeq k + 1) :=
          Finset.sum_congr rfl fun k hk ↦ by
            simp only [mSeq', show k ≠ K + 1 by linarith [(Finset.mem_Icc.mp hk).2], ↓reduceIte]
        have hsum_r : ∑ k ∈ Finset.Icc 1 K, rSeq' k = ∑ k ∈ Finset.Icc 1 K, rSeq k :=
          Finset.sum_congr rfl fun k hk ↦ by
            simp only [rSeq', show k ≠ K + 1 by linarith [(Finset.mem_Icc.mp hk).2], ↓reduceIte]
        simp only [mSeq', rSeq', ↓reduceIte, hsum_m, hsum_r]
        omega

/-- **Constant-stepsize regime of executable multiple-cuts `U-PB`.** Whenever `lam₀` lies below the
serious-cycle threshold `(1 - χ)^2 * NBar * εBar / (2 * (Mf^2 + εBar * Lf) * upbB Mf Lf D NBar)`,
`upbMultiCutLam` remains identically equal to `lam₀` across all inner iterations `t : ℕ`. -/
theorem upbMultiCutLam_const_of_lam₀_le {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Mf Lf D : ℝ}
    (horacle : IsSubgradOracleOn f h f') (hhyb : IsHybridOracleOn h f' Mf Lf)
    (hMf : 0 < Mf) (hdom : HasDomDiameter h D)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : h x₀ ≠ ⊤)
    {χ εBar lam₀ : ℝ} (hχ0 : 0 ≤ χ) (hχ1 : χ < 1) (hlam₀ : 0 < lam₀) (hε : 0 < εBar)
    {NBar : ℕ} (hN : 1 ≤ NBar)
    (hlam₀_le : lam₀ ≤ (1 - χ) ^ 2 * (NBar : ℝ) * εBar /
      (2 * (Mf ^ 2 + εBar * Lf) * upbB Mf Lf D NBar)) (t : ℕ) :
    upbMultiCutLam f h f' χ εBar NBar x₀ lam₀ t = lam₀ := by
  obtain ⟨K, rTail, xHat, yHat, ΓHat, lamSeq, rSeq, mSeq, hexec, _, _, hlam_eq, _, _, htail,
      _, _⟩ := exists_isUPBExecution_upbMultiCut horacle hx₀ hχ0 hχ1 hlam₀ hε hN t
  obtain ⟨hlam_const, _, hrTail0⟩ :=
    hexec.no_reset_and_const_lam_of_lam₀_le horacle hhyb hMf hdom hlam₀_le htail
  rw [hlam_eq, hlam_const K le_rfl, hrTail0, pow_zero, div_one]

/-- **Uniform stepsize lower bound along executable multiple-cuts `U-PB`.** At every global inner
iteration `t : ℕ`, `upbLamLowerBound χ lam₀ Mf Lf D NBar εBar ≤ upbMultiCutLam ... t`. -/
theorem upbMultiCutLam_ge_upbLamLowerBound {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Mf Lf D : ℝ}
    (horacle : IsSubgradOracleOn f h f') (hhyb : IsHybridOracleOn h f' Mf Lf)
    (hMf : 0 < Mf) (hdom : HasDomDiameter h D)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : h x₀ ≠ ⊤)
    {χ εBar lam₀ : ℝ} (hχ0 : 0 ≤ χ) (hχ1 : χ < 1) (hlam₀ : 0 < lam₀) (hε : 0 < εBar)
    {NBar : ℕ} (hN : 1 ≤ NBar) (t : ℕ) :
    upbLamLowerBound χ lam₀ Mf Lf D NBar εBar ≤
      upbMultiCutLam f h f' χ εBar NBar x₀ lam₀ t := by
  obtain ⟨K, rTail, xHat, yHat, ΓHat, lamSeq, rSeq, mSeq, hexec, _, _, hlam_eq, _, _, htail,
      _, _⟩ := exists_isUPBExecution_upbMultiCut horacle hx₀ hχ0 hχ1 hlam₀ hε hN t
  rw [hlam_eq]
  rcases Nat.eq_zero_or_pos rTail with rfl | hrt_pos
  · rw [pow_zero, div_one]
    exact hexec.lamSeq_ge_upbLamLowerBound horacle hhyb hMf hdom le_rfl
  · obtain ⟨fRes, xRes, hcyc, hall⟩ := htail (rTail - 1) (Nat.sub_lt hrt_pos zero_lt_one)
    have hgt : (1 - χ) ^ 2 * (NBar : ℝ) * εBar /
        (2 * (Mf ^ 2 + εBar * Lf) * upbB Mf Lf D NBar) < lamSeq K / (2 : ℝ) ^ (rTail - 1) := by
      by_contra hle; push Not at hle
      exact not_forall_lt_tGap_of_isUPBCycle_of_lam_le horacle hhyb hMf hdom hN hcyc hle hall
    have hhalf : lamSeq K / (2 : ℝ) ^ rTail = (lamSeq K / (2 : ℝ) ^ (rTail - 1)) / 2 := by
      rw [div_div, ← pow_succ, Nat.sub_add_cancel hrt_pos]
    rw [upbLamLowerBound_def, hhalf]
    refine (min_le_left _ _).trans ?_
    have hdiv2 : ((1 - χ) ^ 2 * (NBar : ℝ) * εBar /
          (2 * (Mf ^ 2 + εBar * Lf) * upbB Mf Lf D NBar)) / 2 =
        (1 - χ) ^ 2 * (NBar : ℝ) * εBar /
          (4 * (Mf ^ 2 + εBar * Lf) * upbB Mf Lf D NBar) := by
      rw [div_div]; congr 1; ring
    linarith

/-- **`upbU`-based stepsize lower bound along executable multiple-cuts `U-PB`.** -/
theorem upbMultiCutLam_ge_div_upbU {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Mf Lf D : ℝ}
    (horacle : IsSubgradOracleOn f h f') (hhyb : IsHybridOracleOn h f' Mf Lf)
    (hMf : 0 < Mf) (hdom : HasDomDiameter h D)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : h x₀ ≠ ⊤)
    {χ εBar lam₀ : ℝ} (hχ0 : 0 ≤ χ) (hχ1 : χ < 1) (hlam₀ : 0 < lam₀) (hε : 0 < εBar)
    {NBar : ℕ} (hN : 1 ≤ NBar) (t : ℕ) :
    (NBar : ℝ) * εBar / upbU χ lam₀ Mf Lf D NBar εBar ≤
      upbMultiCutLam f h f' χ εBar NBar x₀ lam₀ t :=
  (mul_div_upbU_le_upbLamLowerBound hχ1 hlam₀ hMf hhyb.2.1 hε hN).trans
    (upbMultiCutLam_ge_upbLamLowerBound horacle hhyb hMf hdom hx₀ hχ0 hχ1 hlam₀ hε hN t)

/-- **Uniform positive stepsize lower bound along the infinite executable multiple-cuts `U-PB`
trajectory for arbitrary `0 ≤ Mf`.** Under `IsSubgradOracleOn f h f'`,
`IsHybridOracleOn h f' Mf Lf`, and `HasDomDiameter h D` (including smooth instances with `Mf = 0`),
there exists `0 < lamLow` independent of `t` such that
`lamLow ≤ upbMultiCutLam f h f' χ εBar NBar x₀ lam₀ t` for every global inner iteration `t : ℕ`. -/
theorem exists_pos_le_upbMultiCutLam {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Mf Lf D : ℝ}
    (horacle : IsSubgradOracleOn f h f') (hhyb : IsHybridOracleOn h f' Mf Lf)
    (hdom : HasDomDiameter h D)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : h x₀ ≠ ⊤)
    {χ εBar lam₀ : ℝ} (hχ0 : 0 ≤ χ) (hχ1 : χ < 1) (hlam₀ : 0 < lam₀) (hε : 0 < εBar)
    {NBar : ℕ} (hN : 1 ≤ NBar) :
    ∃ lamLow : ℝ, 0 < lamLow ∧
      ∀ t : ℕ, lamLow ≤ upbMultiCutLam f h f' χ εBar NBar x₀ lam₀ t := by
  obtain ⟨_, hLf0, hlip⟩ := isHybridOracleOn_iff.mp hhyb
  let Mf' : ℝ := max Mf 1
  have hMf'_pos : 0 < Mf' := lt_max_of_lt_right zero_lt_one
  have hhyb' : IsHybridOracleOn h f' Mf' Lf := by
    refine isHybridOracleOn_iff.mpr ⟨hMf'_pos.le, hLf0, fun x y hx hy ↦ ?_⟩
    have h1 := hlip x y hx hy
    have h2 : Mf ≤ Mf' := le_max_left Mf 1
    linarith
  exact ⟨(NBar : ℝ) * εBar / upbU χ lam₀ Mf' Lf D NBar εBar,
    div_pos (mul_pos (Nat.cast_pos.mpr hN) hε) (upbU_pos hlam₀ hLf0 hε hN χ Mf' D),
    fun t ↦ upbMultiCutLam_ge_div_upbU horacle hhyb' hMf'_pos hdom hx₀ hχ0 hχ1 hlam₀ hε hN t⟩

/-- **Non-terminating inner-step bound for executable multiple-cuts `U-PB`.** Whenever none of the
first `T` Step-1 iterates `0, ..., T - 1` has achieved `εBar`-optimality, the total inner-iteration
count `T + 1` (including step `T`) is bounded above by `upbComplexityBound`. -/
theorem upbMultiCut_nonterminating_steps_le {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Mf Lf D : ℝ}
    (horacle : IsSubgradOracleOn f h f') (hhyb : IsHybridOracleOn h f' Mf Lf)
    (hMf : 0 < Mf) (hopt : (optSolutionSet (f + h)).Nonempty) (hdom : HasDomDiameter h D)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : h x₀ ≠ ⊤)
    {χ εBar lam₀ : ℝ} (hχ0 : 0 ≤ χ) (hχ1 : χ < 1) (hlam₀ : 0 < lam₀) (hε : 0 < εBar)
    {NBar T : ℕ} (hN : 1 ≤ NBar)
    (hnot_stop : ∀ s < T,
      εBar < ((f + h) (upbMultiCutGlobalIter f h f' χ εBar NBar x₀ lam₀ s)).toReal -
        optValue (f + h)) :
    ((T + 1 : ℕ) : ℝ) ≤ upbComplexityBound χ lam₀ Mf Lf D NBar
      (intrinsicConvexity (f + h)) (intrinsicConvexity h) (initOptDist (f + h) x₀) εBar := by
  obtain ⟨K, rTail, xHat, yHat, ΓHat, lamSeq, rSeq, mSeq, hexec, hx0, _, _, hidx_lt, _, htail,
      hy_prev, hcount⟩ :=
    exists_isUPBExecution_upbMultiCut horacle hx₀ hχ0 hχ1 hlam₀ hε hN T
  have hnot_yHat : ∀ k ∈ Finset.Icc 1 K,
      εBar < ((f + h) (yHat k)).toReal - optValue (f + h) := fun k hk ↦ by
    obtain ⟨s, hs, hy_eq⟩ := hy_prev k hk
    rw [hy_eq]
    exact hnot_stop s hs
  have hbound := hexec.nonterminating_inner_steps_le horacle hhyb hMf hopt hdom hnot_yHat htail
    (nOngoing := upbMultiCutCycleIdx f h f' χ εBar NBar x₀ lam₀ T + 1)
    (Nat.succ_le_of_lt hidx_lt)
  dsimp only at hbound
  have htot : (∑ k ∈ Finset.Icc 1 K, (mSeq k + 1)) +
      ((∑ k ∈ Finset.Icc 1 K, rSeq k) + rTail) * NBar +
      (upbMultiCutCycleIdx f h f' χ εBar NBar x₀ lam₀ T + 1) = T + 1 := by omega
  rwa [htot, hx0] at hbound

/-- **Universal termination and primal iteration-complexity bound for executable multiple-cuts
`U-PB`.** Under `IsSubgradOracleOn f h f'`, `IsHybridOracleOn h f' Mf Lf`, `0 < Mf`, nonempty
`optSolutionSet (f + h)`, and `HasDomDiameter h D`, from any initial prox-center `x₀ ∈ dom h`,
damping `χ ∈ [0, 1)`, stepsize `0 < lam₀`, tolerance `0 < εBar`, and cycle cap `1 ≤ NBar`,
multiple-cuts `U-PB` attains an `εBar`-optimal Step-1 iterate at some inner iteration `T : ℕ` whose
1-based inner-iteration count `T + 1` satisfies `((T + 1 : ℕ) : ℝ) ≤ upbComplexityBound`. -/
theorem exists_upbMultiCut_eps_solution {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Mf Lf D : ℝ}
    (horacle : IsSubgradOracleOn f h f') (hhyb : IsHybridOracleOn h f' Mf Lf)
    (hMf : 0 < Mf) (hopt : (optSolutionSet (f + h)).Nonempty) (hdom : HasDomDiameter h D)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : h x₀ ≠ ⊤)
    {χ εBar lam₀ : ℝ} (hχ0 : 0 ≤ χ) (hχ1 : χ < 1) (hlam₀ : 0 < lam₀) (hε : 0 < εBar)
    {NBar : ℕ} (hN : 1 ≤ NBar) :
    ∃ T : ℕ,
      ((T + 1 : ℕ) : ℝ) ≤ upbComplexityBound χ lam₀ Mf Lf D NBar
          (intrinsicConvexity (f + h)) (intrinsicConvexity h) (initOptDist (f + h) x₀) εBar ∧
        ((f + h) (upbMultiCutGlobalIter f h f' χ εBar NBar x₀ lam₀ T)).toReal -
          optValue (f + h) ≤ εBar := by
  classical
  let P : ℕ → Prop := fun t ↦
    ((f + h) (upbMultiCutGlobalIter f h f' χ εBar NBar x₀ lam₀ t)).toReal -
      optValue (f + h) ≤ εBar
  have hex : ∃ t : ℕ, P t := by
    by_contra hnone; push Not at hnone
    obtain ⟨M, hM⟩ := exists_nat_gt (upbComplexityBound χ lam₀ Mf Lf D NBar
      (intrinsicConvexity (f + h)) (intrinsicConvexity h) (initOptDist (f + h) x₀) εBar)
    have hle := upbMultiCut_nonterminating_steps_le horacle hhyb hMf hopt hdom hx₀
      hχ0 hχ1 hlam₀ hε hN (T := M) fun s _ ↦ lt_of_not_ge (hnone s)
    have hlt : (M : ℝ) < ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self M
    linarith
  let T := Nat.find hex
  refine ⟨T, upbMultiCut_nonterminating_steps_le horacle hhyb hMf hopt hdom hx₀
    hχ0 hχ1 hlam₀ hε hN (T := T) (fun s hs ↦ lt_of_not_ge (Nat.find_min hex hs)),
    Nat.find_spec hex⟩

end GlobalMultiCutUPB

/-! ### Multi-dimensional non-degenerate hybrid strongly-convex benchmark -/

section HybridBenchmark

private lemma isClosedProperStronglyConvex_one_half_norm_sq {n : ℕ} :
    IsClosedProperStronglyConvex 1
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)) := by
  rw [isClosedProperStronglyConvex_iff]
  refine ⟨TauCeti.isProper_coe _, ?_, ?_⟩
  · exact (continuous_coe_real_ereal.comp
      ((continuous_norm.pow 2).div_const 2)).lowerSemicontinuous
  · rw [TauCeti.isStrongConvexEReal_iff]
    refine ⟨fun _ ↦ EReal.coe_ne_bot _, ?_, fun x _ y _ a b _ _ hab ↦ ?_⟩
    · have huniv : {x : EuclideanSpace ℝ (Fin n) | ((‖x‖ ^ 2 / 2 : ℝ) : EReal) ≠ ⊤} =
          Set.univ := by
        ext u; simp
      rw [huniv]
      exact convex_univ
    · simp only [EReal.toReal_coe, smul_eq_mul]
      have hadd := norm_add_sq_real (a • x) (b • y)
      rw [norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
        Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs] at hadd
      have hsub := norm_sub_sq_real x y
      have hb_eq : b = 1 - a := by linarith
      have hident : a * (‖x‖ ^ 2 / 2) + b * (‖y‖ ^ 2 / 2) - ‖a • x + b • y‖ ^ 2 / 2 =
          1 * a * b * ‖x - y‖ ^ 2 / 2 := by
        rw [hadd, hsub, hb_eq]
        ring
      linarith

/-- **Non-degenerate hybrid composite benchmark on `EuclideanSpace ℝ (Fin 2)`.** Constructs a
nonsmooth-plus-smooth strongly convex objective $f(x) = \|x\| + \frac{1}{2}\|x\|^2$ with hybrid
subgradient oracle $f'(x) = (\|x\|^{-1} x \text{ if } x \neq 0 \text{ else } 0) + x$ and strongly
convex ball-constrained regularizer $h(x) = \frac{1}{2}\|x\|^2 + \delta_{\overline{B}(0, 1)}(x)$
jointly inhabiting all hypotheses of `exists_ucsIterState_eps_solution_of_pos`,
`exists_upbMultiCut_eps_solution`, and `upbComplexityBound_of_pos_pos` with strictly positive
hybrid moduli `0 < Mf`, `0 < Lf`, `0 < D`, `0 < intrinsicConvexity h < intrinsicConvexity (f + h)`,
`0 < initOptDist (f + h) x₀`, `0 < χ < 1`, and `2 ≤ NBar`. -/
theorem exists_nontrivial_hybrid_composite_benchmark :
    ∃ (f h : EuclideanSpace ℝ (Fin 2) → EReal)
      (f' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x₀ : EuclideanSpace ℝ (Fin 2)) (Mf Lf D χ lam₀ εBar : ℝ) (NBar : ℕ),
      IsSubgradOracleOn f h f' ∧
      IsHybridOracleOn h f' Mf Lf ∧
      (optSolutionSet (f + h)).Nonempty ∧
      HasDomDiameter h D ∧
      h x₀ ≠ ⊤ ∧
      0 < Mf ∧ 0 < Lf ∧ 0 < D ∧
      0 < intrinsicConvexity h ∧
      intrinsicConvexity h < intrinsicConvexity (f + h) ∧
      0 < initOptDist (f + h) x₀ ∧
      0 < χ ∧ χ < 1 ∧ 0 < lam₀ ∧ 0 < εBar ∧ 2 ≤ NBar := by
  classical
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  let q : EuclideanSpace ℝ (Fin 2) → EReal := fun x ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)
  let fn : EuclideanSpace ℝ (Fin 2) → EReal := fun x ↦ ((‖x‖ : ℝ) : EReal)
  let hind : EuclideanSpace ℝ (Fin 2) → EReal := fun x ↦ if x ∈ Ω then ((0 : ℝ) : EReal) else ⊤
  let f : EuclideanSpace ℝ (Fin 2) → EReal := fn + q
  let h : EuclideanSpace ℝ (Fin 2) → EReal := hind + q
  let gnorm : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ if x = 0 then 0 else ‖x‖⁻¹ • x
  let f' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ gnorm x + x
  have hfn_cpc : IsClosedProperConvex fn := by
    rw [← isClosedProperStronglyConvex_zero_iff, isClosedProperStronglyConvex_iff]
    exact ⟨TauCeti.isProper_coe _,
      (continuous_coe_real_ereal.comp continuous_norm).lowerSemicontinuous,
      TauCeti.isStrongConvexEReal_coe (strongConvexOn_zero.mpr convexOn_univ_norm)⟩
  have hq_sc : IsClosedProperStronglyConvex 1 q := isClosedProperStronglyConvex_one_half_norm_sq
  have hhind_lsc : LowerSemicontinuous hind := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro a
    by_cases ha_top : a = ⊤
    · subst ha_top; convert isClosed_univ; ext x; simp
    · by_cases ha0 : (0 : EReal) ≤ a
      · convert (Metric.isClosed_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (ε := 1))
        ext x; simp only [Set.mem_preimage, Set.mem_Iic, hind, EReal.coe_zero]
        split_ifs with hx
        · exact iff_of_true ha0 hx
        · exact iff_of_false (by rwa [top_le_iff]) hx
      · convert isClosed_empty
        ext x
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, hind,
          EReal.coe_zero]
        split_ifs with hx
        · exact ha0
        · rwa [top_le_iff]
  have hhind_cpc : IsClosedProperConvex hind :=
    ⟨TauCeti.isProper_iff.mpr ⟨TauCeti.ite_ne_bot, 0, by simp [hind, Ω]⟩, hhind_lsc,
      TauCeti.convexOn_iff_convex_epigraph_ite.mp
        (convexOn_const (0 : ℝ) (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1))⟩
  have hf_sc : IsClosedProperStronglyConvex 1 f := by
    simpa only [zero_add] using
      (isClosedProperStronglyConvex_zero_iff.mpr hfn_cpc).add hq_sc
        ⟨0, EReal.coe_ne_top _, EReal.coe_ne_top _⟩
  have hh_sc : IsClosedProperStronglyConvex 1 h := by
    simpa only [zero_add] using
      (isClosedProperStronglyConvex_zero_iff.mpr hhind_cpc).add hq_sc
        ⟨0, by simp [hind, Ω], EReal.coe_ne_top _⟩
  have hf_cpc : IsClosedProperConvex f := hf_sc.isClosedProperConvex zero_le_one
  have hh_cpc : IsClosedProperConvex h := hh_sc.isClosedProperConvex zero_le_one
  have hfh_sc : IsClosedProperStronglyConvex 2 (f + h) := by
    simpa only [one_add_one_eq_two] using
      hf_sc.add hh_sc ⟨0, EReal.add_ne_top (EReal.coe_ne_top _) (EReal.coe_ne_top _),
        EReal.add_ne_top (by simp [hind, Ω]) (EReal.coe_ne_top _)⟩
  have hfh_cpc : IsClosedProperConvex (f + h) := hfh_sc.isClosedProperConvex (by norm_num)
  have hh_dom_iff : ∀ x, h x ≠ ⊤ ↔ x ∈ Ω := fun x ↦ by
    simp only [h, Pi.add_apply, hind, q]
    split_ifs with hx
    · simp [hx]
    · simp [hx]
  have hf_eq : ∀ x, f x = ((‖x‖ + ‖x‖ ^ 2 / 2 : ℝ) : EReal) := fun x ↦ by
    simp only [f, fn, q, Pi.add_apply, EReal.coe_add]
  have hgnorm_le : ∀ x, ‖gnorm x‖ ≤ 1 := fun x ↦ by
    dsimp only [gnorm]
    split_ifs with hx
    · simp
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have horacle : IsSubgradOracleOn f h f' := by
    refine ⟨hf_cpc, hh_cpc,
      fun x _ ↦ by simp only [Set.mem_ofPred_eq, hf_eq]; exact EReal.coe_ne_top _,
      fun x _ ↦ ?_⟩
    have hf_fun : f = fun z ↦ ((‖z‖ + ‖z‖ ^ 2 / 2 : ℝ) : EReal) := funext hf_eq
    rw [hf_fun, TauCeti.mem_subdifferential_coe_iff]
    intro u
    rw [innerₗ_apply_apply, real_inner_comm]
    have h1 : ⟪gnorm x, u - x⟫_ℝ ≤ ‖u‖ - ‖x‖ := by
      dsimp only [gnorm]
      split_ifs with hx
      · subst hx; simp
      · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
        rw [inner_sub_right, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
        have hcs := real_inner_le_norm x u
        have hmul := mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hnx.le)
        have h1' : ‖x‖⁻¹ * (‖x‖ * ‖u‖) = ‖u‖ := by field_simp [hnx.ne']
        have h2' : ‖x‖⁻¹ * ‖x‖ ^ 2 = ‖x‖ := by field_simp [hnx.ne']
        linarith
    have h2 : ⟪x, u - x⟫_ℝ ≤ ‖u‖ ^ 2 / 2 - ‖x‖ ^ 2 / 2 := by
      have hsq := norm_sub_sq_real u x
      rw [real_inner_comm x u] at hsq
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
      have hnn : 0 ≤ ‖u - x‖ ^ 2 := sq_nonneg _
      linarith
    have hsplit : ⟪f' x, u - x⟫_ℝ = ⟪gnorm x, u - x⟫_ℝ + ⟪x, u - x⟫_ℝ := by
      dsimp only [f']; rw [inner_add_left]
    linarith
  have hhyb : IsHybridOracleOn h f' 1 1 := by
    refine ⟨zero_le_one, zero_le_one, fun x y _ _ ↦ ?_⟩
    calc ‖f' x - f' y‖
        = ‖(gnorm x - gnorm y) + (x - y)‖ := by dsimp only [f']; congr 1; abel
      _ ≤ ‖gnorm x - gnorm y‖ + ‖x - y‖ := norm_add_le _ _
      _ ≤ (‖gnorm x‖ + ‖gnorm y‖) + ‖x - y‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ 2 * 1 + 1 * ‖x - y‖ := by linarith [hgnorm_le x, hgnorm_le y]
  have hdom : HasDomDiameter h 2 := by
    refine ⟨by norm_num, fun x y hx hy ↦ ?_⟩
    have hxΩ : ‖x‖ ≤ 1 := by
      simpa [Ω, Metric.mem_closedBall, dist_zero_right] using (hh_dom_iff x).mp hx
    have hyΩ : ‖y‖ ≤ 1 := by
      simpa [Ω, Metric.mem_closedBall, dist_zero_right] using (hh_dom_iff y).mp hy
    calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ 1 + 1 := add_le_add hxΩ hyΩ
      _ = 2 := by norm_num
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [e₀]
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at he₀_norm; norm_num at he₀_norm
  have he₀_dom : h e₀ ≠ ⊤ := (hh_dom_iff e₀).mpr (by
    rw [Metric.mem_closedBall, dist_zero_right, he₀_norm])
  have h0_dom : h 0 ≠ ⊤ := (hh_dom_iff 0).mpr (by simp [Ω])
  have hnt_h : {x | h x ≠ ⊤}.Nontrivial := ⟨e₀, he₀_dom, 0, h0_dom, he₀_ne⟩
  have hnt_fh : {x | (f + h) x ≠ ⊤}.Nontrivial :=
    ⟨e₀, EReal.add_ne_top (by rw [hf_eq]; exact EReal.coe_ne_top _) he₀_dom,
      0, EReal.add_ne_top (by rw [hf_eq]; exact EReal.coe_ne_top _) h0_dom, he₀_ne⟩
  have hμh_ge : 1 ≤ intrinsicConvexity h :=
    (le_intrinsicConvexity_iff hh_cpc.ne_bot hh_cpc.convex_epigraph hnt_h).mp
      hh_sc.isStrongConvexEReal
  have hμh_le : intrinsicConvexity h ≤ 1 := by
    have hsc := isStrongConvexEReal_intrinsicConvexity hh_cpc.ne_bot hh_cpc.convex_epigraph
    have hmid := (TauCeti.isStrongConvexEReal_iff.mp hsc).2.2 he₀_dom h0_dom
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by ring)
    dsimp only at hmid
    have hm_eq : (1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 2)) =
        (1 / 2 : ℝ) • e₀ := by simp
    have hm_Ω : (1 / 2 : ℝ) • e₀ ∈ Ω := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, he₀_norm]; norm_num
    have he₀_Ω : e₀ ∈ Ω := by rw [Metric.mem_closedBall, dist_zero_right, he₀_norm]
    have h0_Ω : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Ω := by simp [Ω]
    have hval_e₀ : (h e₀).toReal = 1 / 2 := by
      simp [h, hind, q, he₀_Ω, he₀_norm]
    have hval_0 : (h 0).toReal = 0 := by simp [h, hind, q, h0_Ω]
    have hval_m : (h ((1 / 2 : ℝ) • e₀)).toReal = 1 / 8 := by
      have hnm : ‖(1 / 2 : ℝ) • e₀‖ = 1 / 2 := by rw [norm_smul, he₀_norm]; norm_num
      simp only [h, Pi.add_apply, hind, hm_Ω, ↓reduceIte, q, hnm, ← EReal.coe_add,
        EReal.toReal_coe]
      norm_num
    rw [hm_eq, sub_zero, he₀_norm, hval_e₀, hval_0, hval_m] at hmid
    simp only [smul_eq_mul] at hmid
    linarith
  have hμfh_ge : 2 ≤ intrinsicConvexity (f + h) :=
    (le_intrinsicConvexity_iff hfh_cpc.ne_bot hfh_cpc.convex_epigraph hnt_fh).mp
      hfh_sc.isStrongConvexEReal
  have h0_opt : (0 : EuclideanSpace ℝ (Fin 2)) ∈ optSolutionSet (f + h) := by
    rw [mem_optSolutionSet_iff]
    refine ⟨EReal.add_ne_top (by rw [hf_eq]; exact EReal.coe_ne_top _) h0_dom, fun u ↦ ?_⟩
    by_cases hu : u ∈ Ω
    · have h0_val : (f + h) 0 = ((0 : ℝ) : EReal) := by
        simp [f, h, fn, hind, q, Ω]
      have hu_val : (f + h) u = ((‖u‖ + ‖u‖ ^ 2 : ℝ) : EReal) := by
        simp only [Pi.add_apply, hf_eq, h, hind, hu, ↓reduceIte, q, ← EReal.coe_add]
        congr 1; ring
      rw [h0_val, hu_val, EReal.coe_le_coe_iff]
      positivity
    · have hu_top : h u = ⊤ := by simp [h, hind, hu, q]
      simp only [Pi.add_apply, hf_eq, hu_top, EReal.coe_add_top, le_top]
  have hopt : (optSolutionSet (f + h)).Nonempty := ⟨0, h0_opt⟩
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
  have hx₀_sq : ‖x₀‖ ^ 2 = 1 / 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [x₀]; norm_num
  have hx₀_Ω : x₀ ∈ Ω := by
    rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith [norm_nonneg x₀]
  have hx₀_dom : h x₀ ≠ ⊤ := (hh_dom_iff x₀).mpr hx₀_Ω
  obtain ⟨xStar, hxStar, hd₀_eq⟩ :=
    exists_mem_optSolutionSet_norm_sub_eq_initOptDist hfh_cpc hopt x₀
  have hxStar_zero : xStar = 0 := by
    by_contra hnz
    have hpos : 0 < ‖xStar‖ := norm_pos_iff.mpr hnz
    have hxStar_Ω : xStar ∈ Ω := (hh_dom_iff xStar).mp fun ht ↦
      hxStar.1 (by simp only [Pi.add_apply, hf_eq, ht, EReal.coe_add_top])
    have hle0 := hxStar.2 0
    have h0_val : (f + h) 0 = ((0 : ℝ) : EReal) := by simp [f, h, fn, hind, q, Ω]
    have hs_val : (f + h) xStar = ((‖xStar‖ + ‖xStar‖ ^ 2 : ℝ) : EReal) := by
      simp only [Pi.add_apply, hf_eq, h, hind, hxStar_Ω, ↓reduceIte, q, ← EReal.coe_add]
      congr 1; ring
    rw [hs_val, h0_val, EReal.coe_le_coe_iff] at hle0
    nlinarith
  have hd₀_pos : 0 < initOptDist (f + h) x₀ := by
    rw [← hd₀_eq, hxStar_zero, zero_sub, norm_neg]
    exact norm_pos_iff.mpr fun h0 ↦ by rw [h0, norm_zero] at hx₀_sq; norm_num at hx₀_sq
  exact ⟨f, h, f', x₀, 1, 1, 2, 1 / 2, 1, 1 / 10, 2,
    horacle, hhyb, hopt, hdom, hx₀_dom,
    zero_lt_one, zero_lt_one, by norm_num,
    by linarith, by linarith, hd₀_pos,
    by norm_num, by norm_num, zero_lt_one, by norm_num, le_rfl⟩

end HybridBenchmark

end Papers.arxiv_2407_10073

end

end
